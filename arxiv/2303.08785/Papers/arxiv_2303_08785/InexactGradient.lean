/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris S. Mordukhovich, Dat
   Ba Tran, "A New Inexact Gradient Descent Method with Applications to Nonsmooth Convex
   Optimization", arXiv:2303.08785, https://arxiv.org/abs/2303.08785. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_08785/README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.HighOrder.Taylor
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2303_08785.KLDescent

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Inexact Gradient Descent Method and Convergence Theory

Formalization of Section 3 of Pham Duy Khanh, Boris S. Mordukhovich, and Dat Ba Tran,
*A New Inexact Gradient Descent Method with Applications to Nonsmooth Convex Optimization*
(`arXiv:2303.08785`), developing the Inexact Gradient Descent (`IGD`) method for `C^{1,1}`
optimization, backtracking step-index termination and logarithmic complexity bounds, derivative-free
forward and centered finite-difference gradient approximations, Moreau envelope approximate gradient
estimates, and global stationarity and Kurdyka–Łojasiewicz (`KL`) convergence rates under relative
gradient error conditions.

All Hilbert-space results are formulated on an arbitrary real Hilbert space
`{E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]`, while coordinate
finite-difference operators are formulated on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

* `IsIGDStepAccept`, `igdBacktrackIndex`, `IsIGDSequence`,
  `igdState`, `exists_isIGDSequence_of_approx`,
  `exists_isIGDSequence_of_step_invariant`: step-acceptance predicate, minimal
  backtracking exponent, iterative `IGD` trajectories, and constructive oracle-driven runs.
* `exists_isIGDStepAccept_of_forall_norm_sub_le`,
  `eq_zero_of_lt_inv_add_one_mul_norm_gradient`,
  `le_logb_add_one_of_inv_add_one_mul_norm_gradient_le`,
  `igdBacktrackIndex_eq_zero_of_lt`, `igdBacktrackIndex_le_logb_add_one`,
  `sqrt_one_sub_inv_sq_mul_lt_inner_of_isIGDStepAccept`,
  `inner_gradient_pos_of_isIGDStepAccept`: finite backtracking termination, exact
  `i_k = 0` and `i_k ≤ log_θ (‖∇ f x_k‖ / (ε_k * (μ + 1))) + 1` bounds, and acute-angle descent.
* `forwardFiniteDiff`, `norm_forwardFiniteDiff_sub_gradient_le`,
  `centeredFiniteDiff`, `norm_centeredFiniteDiff_sub_gradient_le`,
  `HasLipschitzIteratedFDeriv.norm_centeredFiniteDiff_sub_gradient_le`: forward and
  centered finite-difference approximations on `EuclideanSpace ℝ (Fin n)` with `O(δ)` and
  `O(δ ^ 2)` error bounds.
* `norm_smul_sub_sub_gradient_moreauEnvelope_le`,
  `norm_smul_sub_sub_gradient_moreauEnvelope_le_of_toReal`: `ε`-accurate gradient
  approximation of `TauCeti.moreauEnvelope` from `(τ * ε ^ 2 / 2)`-suboptimal proximal points.
* `inexactGradient_convergence_of_eventually_relError`,
  `inexactGradient_convergence_dichotomy`,
  `tendsto_gradient_zero_of_relError_descent`,
  `tendsto_of_relError_descent_of_hasAbsilKLAt`,
  `convergesRLinearlyTo_of_relError_descent_of_hasAbsilKLPowerAt`,
  `isBigO_of_relError_descent_of_hasAbsilKLPowerAt`,
  `inexactGradient_convergence_of_gradRelError`: global gradient convergence, iterate
  convergence under `HasAbsilKLAt`, and linear/polynomial `KL` convergence rates under relative
  gradient error.
* `igd_convergence_dichotomy`, `igd_tendsto_error_and_gradient_zero`,
  `igd_isStationaryPoint_of_mapClusterPt`, `igd_tendsto_of_hasAbsilKLAt`,
  `igd_rates_of_hasAbsilKLPowerAt`: global convergence, monotone error decay `ε_k ↓ 0`,
  stationarity of accumulation points, and `KL` convergence rates for `IGD` with `μ > 2`.
* `exists_euclidean_igd_forwardFiniteDiff_witness`: concrete non-vacuity benchmark on
  `EuclideanSpace ℝ (Fin 2)` driving `IGD` constructively via `forwardFiniteDiff`.

## Source correspondence

From `main.tex` (`arXiv:2303.08785`), Section 3
(`\label{sec Stationarity of accumulation points}`, lines 277–500):

* Algorithm 1 (`\label{al gd inexact}`, lines 285–299):
  `IsIGDStepAccept`, `igdBacktrackIndex`, `IsIGDSequence`,
  `igdState`, `exists_isIGDSequence_of_approx`,
  `exists_isIGDSequence_of_step_invariant`.
* Remark 3.1 (`\label{remark IGD}`, lines 303–357):
  `exists_isIGDStepAccept_of_forall_norm_sub_le`,
  `isIGDStepAccept_zero_of_lt_inv_add_one_mul_norm_gradient`,
  `eq_zero_of_lt_inv_add_one_mul_norm_gradient`,
  `le_logb_add_one_of_inv_add_one_mul_norm_gradient_le`,
  `isIGDStepAccept_igdBacktrackIndex`,
  `not_isIGDStepAccept_of_lt_igdBacktrackIndex`,
  `igdBacktrackIndex_eq_zero_of_lt`,
  `igdBacktrackIndex_le_logb_add_one`,
  `IsIGDSequence.norm_sub_gradient_le_error_succ`,
  `IsIGDSequence.mul_error_succ_lt_norm`,
  `sqrt_one_sub_inv_sq_mul_lt_inner_of_isIGDStepAccept`,
  `inner_gradient_pos_of_isIGDStepAccept`,
  `IsIGDSequence.inner_gradient_pos`.
* Example 1 (`\label{example 1}`, lines 366–389):
  `forwardFiniteDiff`, `norm_forwardFiniteDiff_sub_gradient_le`,
  `norm_forwardFiniteDiff_sub_gradient_le_of_mem_Ioc`,
  `norm_forwardFiniteDiff_sub_gradient_le_of_mem_Ioo`,
  `centeredFiniteDiff`,
  `HasLipschitzIteratedFDeriv.norm_centeredFiniteDiff_sub_gradient_le`,
  `norm_centeredFiniteDiff_sub_gradient_le`,
  `norm_centeredFiniteDiff_sub_gradient_le_of_mem_Ioc`,
  `norm_centeredFiniteDiff_sub_gradient_le_of_mem_Ioo`.
* Example 2 (`\label{minimize proximal}`, lines 393–403):
  `norm_smul_sub_sub_gradient_moreauEnvelope_le`,
  `norm_smul_sub_sub_gradient_moreauEnvelope_le_of_toReal`.
* Relative error bounds (`\label{norm condition 1}`, lines 408–423) and
  Remark 3.3 (lines 488–490): `IsIGDSequence.norm_sub_gradient_le_inv_mul_norm`,
  `IsIGDSequence.norm_sub_gradient_le_inv_sub_one_mul_norm_gradient`,
  `norm_sub_gradient_le_div_mul_norm_of_le_mul_norm_gradient`,
  `inexactGradient_convergence_of_gradRelError`.
* Theorem 3.2 (`\label{theo norm con}`, lines 426–486):
  `apply_sub_smul_le_sub_div_norm_sq`,
  `inexactGradient_convergence_of_eventually_relError`,
  `inexactGradient_convergence_dichotomy`,
  `tendsto_gradient_zero_of_relError_descent`,
  `isStationaryPoint_of_relError_descent_of_mapClusterPt`,
  `tendsto_of_relError_descent_of_hasAbsilKLAt`,
  `convergesRLinearlyTo_of_relError_descent_of_hasAbsilKLPowerAt`,
  `isBigO_of_relError_descent_of_hasAbsilKLPowerAt`.
* Theorem 3.4 (`\label{convergence constant}`, lines 494–499):
  `igd_convergence_dichotomy`, `igd_tendsto_error_and_gradient_zero`,
  `igd_isStationaryPoint_of_mapClusterPt`, `igd_tendsto_of_hasAbsilKLAt`,
  `igd_rates_of_hasAbsilKLPowerAt`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped Asymptotics Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2303_08785

open Optimization

/-! ### Inexact gradient descent step acceptance, backtracking bounds, and trajectories -/

section IGDAlgorithm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Step-acceptance condition of the inexact gradient descent method at iterate `x_k` with current
error tolerance `ε_k`, reduction factor `θ`, and scaling factor `μ`:
`‖g_k - ∇ f x_k‖ ≤ θ ^ i_k * ε_k` and `μ * (θ ^ i_k * ε_k) < ‖g_k‖`. -/
def IsIGDStepAccept (f : E → ℝ) (θ μ ε_k : ℝ) (x_k g_k : E) (i_k : ℕ) : Prop :=
  ‖g_k - ∇ f x_k‖ ≤ θ ^ i_k * ε_k ∧ μ * (θ ^ i_k * ε_k) < ‖g_k‖

/-- Definitional unfolding of `IsIGDStepAccept`. -/
theorem isIGDStepAccept_def (f : E → ℝ) (θ μ ε_k : ℝ) (x_k g_k : E) (i_k : ℕ) :
    IsIGDStepAccept f θ μ ε_k x_k g_k i_k =
      (‖g_k - ∇ f x_k‖ ≤ θ ^ i_k * ε_k ∧ μ * (θ ^ i_k * ε_k) < ‖g_k‖) := rfl

@[simp, grind =]
theorem isIGDStepAccept_iff {f : E → ℝ} {θ μ ε_k : ℝ} {x_k g_k : E} {i_k : ℕ} :
    IsIGDStepAccept f θ μ ε_k x_k g_k i_k ↔
      ‖g_k - ∇ f x_k‖ ≤ θ ^ i_k * ε_k ∧ μ * (θ ^ i_k * ε_k) < ‖g_k‖ := Iff.rfl

/-- Any accepted step with `0 < θ` forces the current error tolerance `ε_k` to be nonnegative. -/
theorem nonneg_of_isIGDStepAccept {f : E → ℝ} {θ μ ε_k : ℝ} {x_k g_k : E} {i_k : ℕ}
    (hθ : 0 < θ) (hacc : IsIGDStepAccept f θ μ ε_k x_k g_k i_k) : 0 ≤ ε_k :=
  nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hacc.1) (pow_pos hθ i_k)

/-- Any accepted step with `0 ≤ μ` produces a strictly nonzero approximate gradient `0 < ‖g_k‖`. -/
theorem norm_pos_of_isIGDStepAccept {f : E → ℝ} {θ μ ε_k : ℝ} {x_k g_k : E} {i_k : ℕ}
    (hμ : 0 ≤ μ) (hacc : IsIGDStepAccept f θ μ ε_k x_k g_k i_k) : 0 < ‖g_k‖ :=
  lt_of_le_of_lt (mul_nonneg hμ ((norm_nonneg _).trans hacc.1)) hacc.2

/-- Any accepted step with `1 ≤ μ` certifies that `x_k` is not a stationary point of `f`. -/
theorem not_isStationaryPoint_of_isIGDStepAccept {f : E → ℝ} {θ μ ε_k : ℝ} {x_k g_k : E}
    {i_k : ℕ} (hμ : 1 ≤ μ) (hacc : IsIGDStepAccept f θ μ ε_k x_k g_k i_k) :
    ¬ IsStationaryPoint f x_k := by
  intro hstat
  rw [isStationaryPoint_iff] at hstat
  have h1 : ‖g_k‖ ≤ θ ^ i_k * ε_k := by simpa [hstat] using hacc.1
  linarith [hacc.2, le_mul_of_one_le_left ((norm_nonneg _).trans h1) hμ]

/-- Sharp cosine lower bound for accepted steps (`1 < μ`):
`√(1 - μ⁻¹ ^ 2) * (‖∇ f x_k‖ * ‖g_k‖) < ⟪∇ f x_k, g_k⟫`, quantifying how the angle between
`∇ f x_k` and `g_k` shrinks toward `0` as `μ` increases. -/
theorem sqrt_one_sub_inv_sq_mul_lt_inner_of_isIGDStepAccept {f : E → ℝ} {θ μ ε_k : ℝ}
    {x_k g_k : E} {i_k : ℕ} (hμ : 1 < μ) (hacc : IsIGDStepAccept f θ μ ε_k x_k g_k i_k) :
    Real.sqrt (1 - μ⁻¹ ^ 2) * (‖∇ f x_k‖ * ‖g_k‖) < ⟪∇ f x_k, g_k⟫ := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  have hsub_pos : 0 < 1 - μ⁻¹ ^ 2 := by nlinarith [inv_lt_one_of_one_lt₀ hμ, inv_pos.2 hμ_pos]
  have herr_lt : ‖g_k - ∇ f x_k‖ < μ⁻¹ * ‖g_k‖ :=
    hacc.1.trans_lt ((lt_inv_mul_iff₀ hμ_pos).2 hacc.2)
  have hsq_lt : ‖g_k - ∇ f x_k‖ ^ 2 < μ⁻¹ ^ 2 * ‖g_k‖ ^ 2 := by
    nlinarith [norm_nonneg (g_k - ∇ f x_k), show 0 ≤ μ⁻¹ * ‖g_k‖ by positivity]
  have hexp : ‖g_k - ∇ f x_k‖ ^ 2 = ‖g_k‖ ^ 2 - 2 * ⟪∇ f x_k, g_k⟫ + ‖∇ f x_k‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  nlinarith [sq_nonneg (Real.sqrt (1 - μ⁻¹ ^ 2) * ‖g_k‖ - ‖∇ f x_k‖), Real.sq_sqrt hsub_pos.le]

/-- Acute-angle descent property for accepted steps (`1 < μ`): `0 < ⟪∇ f x_k, g_k⟫`, ensuring that
`-g_k` is a strict descent direction of `f` at `x_k`. -/
theorem inner_gradient_pos_of_isIGDStepAccept {f : E → ℝ} {θ μ ε_k : ℝ} {x_k g_k : E} {i_k : ℕ}
    (hμ : 1 < μ) (hacc : IsIGDStepAccept f θ μ ε_k x_k g_k i_k) : 0 < ⟪∇ f x_k, g_k⟫ := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  have hsub_pos : 0 < 1 - μ⁻¹ ^ 2 := by nlinarith [inv_lt_one_of_one_lt₀ hμ, inv_pos.2 hμ_pos]
  have hgrad_ne : ∇ f x_k ≠ 0 := by
    simpa [isStationaryPoint_iff] using not_isStationaryPoint_of_isIGDStepAccept hμ.le hacc
  exact lt_trans (mul_pos (Real.sqrt_pos.2 hsub_pos)
    (mul_pos (norm_pos_iff.2 hgrad_ne) (norm_pos_of_isIGDStepAccept hμ_pos.le hacc)))
    (sqrt_one_sub_inv_sq_mul_lt_inner_of_isIGDStepAccept hμ hacc)

/-- When `ε_k < (μ + 1)⁻¹ * ‖∇ f x_k‖` (`0 ≤ μ`), every vector `g_k` satisfying
`‖g_k - ∇ f x_k‖ ≤ ε_k` is immediately accepted at exponent `i_k = 0`. -/
theorem isIGDStepAccept_zero_of_lt_inv_add_one_mul_norm_gradient {f : E → ℝ} (θ : ℝ)
    {μ ε_k : ℝ} {x_k g_k : E} (hμ : 0 ≤ μ) (hε : ε_k < (μ + 1)⁻¹ * ‖∇ f x_k‖)
    (herr : ‖g_k - ∇ f x_k‖ ≤ ε_k) : IsIGDStepAccept f θ μ ε_k x_k g_k 0 := by
  rw [isIGDStepAccept_iff, pow_zero, one_mul]
  refine ⟨herr, ?_⟩
  have hmul : (μ + 1) * ε_k < ‖∇ f x_k‖ := (lt_inv_mul_iff₀ (by linarith)).1 hε
  have htri : ‖∇ f x_k‖ ≤ ‖g_k‖ + ‖g_k - ∇ f x_k‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le g_k (g_k - ∇ f x_k)
  linarith

/-- **Finite termination of the backtracking loop at nonstationary points**: if `θ ∈ (0, 1)`,
`¬ IsStationaryPoint f x_k`, and `‖gTrial i - ∇ f x_k‖ ≤ θ ^ i * ε_k` for all `i : ℕ`, then
`IsIGDStepAccept` holds at some `i`. -/
theorem exists_isIGDStepAccept_of_forall_norm_sub_le {f : E → ℝ} {θ μ ε_k : ℝ} {x_k : E}
    {gTrial : ℕ → E} (hθ : θ ∈ Set.Ioo 0 1) (hstat : ¬ IsStationaryPoint f x_k)
    (htrial : ∀ i : ℕ, ‖gTrial i - ∇ f x_k‖ ≤ θ ^ i * ε_k) :
    ∃ i : ℕ, IsIGDStepAccept f θ μ ε_k x_k (gTrial i) i := by
  by_contra hnone; push Not at hnone
  have hrej : ∀ i : ℕ, ‖gTrial i‖ ≤ μ * (θ ^ i * ε_k) := fun i ↦ by
    have hi := hnone i; rw [isIGDStepAccept_iff, not_and, not_lt] at hi; exact hi (htrial i)
  have hε_nn : 0 ≤ ε_k := by simpa using (norm_nonneg _).trans (htrial 0)
  let C : ℝ := (1 + max μ 0) * ε_k
  have hbound : ∀ i : ℕ, ‖∇ f x_k‖ ≤ C * θ ^ i := fun i ↦ by
    have htri : ‖∇ f x_k‖ ≤ ‖gTrial i‖ + ‖gTrial i - ∇ f x_k‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (gTrial i) (gTrial i - ∇ f x_k)
    have hμ_le : μ * (θ ^ i * ε_k) ≤ max μ 0 * (θ ^ i * ε_k) :=
      mul_le_mul_of_nonneg_right (le_max_left μ 0) (mul_nonneg (pow_nonneg hθ.1.le i) hε_nn)
    linarith [htri, hrej i, htrial i,
      show max μ 0 * (θ ^ i * ε_k) + θ ^ i * ε_k = C * θ ^ i by dsimp [C]; ring]
  have hlim : Tendsto (fun i : ℕ ↦ C * θ ^ i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).const_mul C
  exact hstat (isStationaryPoint_iff.2 (norm_le_zero_iff.1
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbound)))

/-- **Small-error zero-backtracking bound**: if `ε_k < (μ + 1)⁻¹ * ‖∇ f x_k‖` (`0 ≤ μ`) and every
exponent `j < i_k` admits a rejected `θ ^ j * ε_k`-accurate gradient approximation, then
`i_k = 0`. -/
theorem eq_zero_of_lt_inv_add_one_mul_norm_gradient {f : E → ℝ} {θ μ ε_k : ℝ} {x_k : E} {i_k : ℕ}
    (hμ : 0 ≤ μ) (hε : ε_k < (μ + 1)⁻¹ * ‖∇ f x_k‖)
    (hmin : ∀ j < i_k, ∃ g_j : E, ‖g_j - ∇ f x_k‖ ≤ θ ^ j * ε_k ∧ ‖g_j‖ ≤ μ * (θ ^ j * ε_k)) :
    i_k = 0 := by
  by_contra hne
  obtain ⟨g₀, hg₀_err, hg₀_norm⟩ := hmin 0 (Nat.pos_of_ne_zero hne)
  rw [pow_zero, one_mul] at hg₀_err hg₀_norm
  have hacc := isIGDStepAccept_zero_of_lt_inv_add_one_mul_norm_gradient θ hμ hε hg₀_err
  rw [isIGDStepAccept_iff, pow_zero, one_mul] at hacc
  linarith [hacc.2]

/-- **Large-error logarithmic backtracking bound**: if `θ ∈ (0, 1)`, `0 ≤ μ`, `0 < ε_k`,
`¬ IsStationaryPoint f x_k`, `(μ + 1)⁻¹ * ‖∇ f x_k‖ ≤ ε_k`, and every exponent `j < i_k` admits a
rejected `θ ^ j * ε_k`-accurate gradient approximation, then
`(i_k : ℝ) ≤ Real.logb θ (‖∇ f x_k‖ / (ε_k * (μ + 1))) + 1`. -/
theorem le_logb_add_one_of_inv_add_one_mul_norm_gradient_le {f : E → ℝ} {θ μ ε_k : ℝ} {x_k : E}
    {i_k : ℕ} (hθ : θ ∈ Set.Ioo 0 1) (hμ : 0 ≤ μ) (hε_pos : 0 < ε_k)
    (hstat : ¬ IsStationaryPoint f x_k) (hε_ge : (μ + 1)⁻¹ * ‖∇ f x_k‖ ≤ ε_k)
    (hmin : ∀ j < i_k, ∃ g_j : E, ‖g_j - ∇ f x_k‖ ≤ θ ^ j * ε_k ∧ ‖g_j‖ ≤ μ * (θ ^ j * ε_k)) :
    (i_k : ℝ) ≤ Real.logb θ (‖∇ f x_k‖ / (ε_k * (μ + 1))) + 1 := by
  have hgrad_pos : 0 < ‖∇ f x_k‖ := norm_pos_iff.2 (by simpa [isStationaryPoint_iff] using hstat)
  have hμ1_pos : 0 < μ + 1 := by linarith
  have hden_pos : 0 < ε_k * (μ + 1) := mul_pos hε_pos hμ1_pos
  set r : ℝ := ‖∇ f x_k‖ / (ε_k * (μ + 1))
  have hr_pos : 0 < r := div_pos hgrad_pos hden_pos
  have hr_le_one : r ≤ 1 := by
    rw [div_le_one hden_pos]
    have hmul := mul_le_mul_of_nonneg_left hε_ge hμ1_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hμ1_pos.ne', one_mul] at hmul; linarith
  have hlog_nn : 0 ≤ Real.logb θ r := Real.logb_nonneg_of_base_lt_one hθ.1 hθ.2 hr_pos hr_le_one
  by_contra hgt; push Not at hgt
  have hi_gt_one : (1 : ℝ) < (i_k : ℝ) := by linarith
  have hi_pos : 1 ≤ i_k := (Nat.one_lt_cast.1 hi_gt_one).le
  let j : ℕ := i_k - 1
  have hj_lt : j < i_k := Nat.sub_lt hi_pos zero_lt_one
  have hj_log : Real.logb θ r < (j : ℝ) := by
    have hj_cast : (j : ℝ) = (i_k : ℝ) - 1 := by simp [j, Nat.cast_sub hi_pos]
    linarith
  have hpow_lt : θ ^ j < r := by
    rw [← Real.rpow_natCast θ j]
    exact (Real.logb_lt_iff_lt_rpow_of_base_lt_one hθ.1 hθ.2 hr_pos).1 hj_log
  have htol_lt : θ ^ j * ε_k < (μ + 1)⁻¹ * ‖∇ f x_k‖ := by
    have hmul := mul_lt_mul_of_pos_right hpow_lt hε_pos
    rwa [show r * ε_k = (μ + 1)⁻¹ * ‖∇ f x_k‖ by
      dsimp [r]; field_simp [hε_pos.ne', hμ1_pos.ne']] at hmul
  obtain ⟨g_j, hgj_err, hgj_norm⟩ := hmin j hj_lt
  have hacc := isIGDStepAccept_zero_of_lt_inv_add_one_mul_norm_gradient θ hμ htol_lt hgj_err
  rw [isIGDStepAccept_iff, pow_zero, one_mul] at hacc
  linarith [hacc.2]

/-- Constructive minimal backtracking exponent `i_k : ℕ` along a trial sequence `gTrial : ℕ → E`,
returning the smallest `i` satisfying `IsIGDStepAccept f θ μ ε_k x_k (gTrial i) i` when one exists
and `0` otherwise. -/
def igdBacktrackIndex (f : E → ℝ) (θ μ ε_k : ℝ) (x_k : E) (gTrial : ℕ → E) : ℕ :=
  by classical exact
    if h : ∃ i : ℕ, IsIGDStepAccept f θ μ ε_k x_k (gTrial i) i then Nat.find h else 0

/-- Definitional unfolding of `igdBacktrackIndex`. -/
theorem igdBacktrackIndex_def (f : E → ℝ) (θ μ ε_k : ℝ) (x_k : E) (gTrial : ℕ → E) :
    igdBacktrackIndex f θ μ ε_k x_k gTrial =
      (by classical exact
        if h : ∃ i : ℕ, IsIGDStepAccept f θ μ ε_k x_k (gTrial i) i then Nat.find h else 0) :=
  rfl

/-- At a nonstationary point `x_k` with `θ ∈ (0, 1)`, `igdBacktrackIndex` selects an accepted trial
step whenever `∀ i, ‖gTrial i - ∇ f x_k‖ ≤ θ ^ i * ε_k`. -/
theorem isIGDStepAccept_igdBacktrackIndex {f : E → ℝ} {θ μ ε_k : ℝ} {x_k : E}
    {gTrial : ℕ → E} (hθ : θ ∈ Set.Ioo 0 1) (hstat : ¬ IsStationaryPoint f x_k)
    (htrial : ∀ i : ℕ, ‖gTrial i - ∇ f x_k‖ ≤ θ ^ i * ε_k) :
    IsIGDStepAccept f θ μ ε_k x_k (gTrial (igdBacktrackIndex f θ μ ε_k x_k gTrial))
      (igdBacktrackIndex f θ μ ε_k x_k gTrial) := by
  classical
  have hex := exists_isIGDStepAccept_of_forall_norm_sub_le (μ := μ) hθ hstat htrial
  rw [igdBacktrackIndex_def]
  split_ifs
  exact Nat.find_spec hex

/-- Minimality of `igdBacktrackIndex`: every strictly smaller exponent `j` fails
`IsIGDStepAccept`. -/
theorem not_isIGDStepAccept_of_lt_igdBacktrackIndex {f : E → ℝ} {θ μ ε_k : ℝ} {x_k : E}
    {gTrial : ℕ → E} {j : ℕ} (hj : j < igdBacktrackIndex f θ μ ε_k x_k gTrial) :
    ¬ IsIGDStepAccept f θ μ ε_k x_k (gTrial j) j := by
  classical
  rw [igdBacktrackIndex_def] at hj
  split_ifs at hj with hex
  · exact Nat.find_min hex hj
  · exact (Nat.not_lt_zero j hj).elim

/-- When `ε_k < (μ + 1)⁻¹ * ‖∇ f x_k‖` (`0 ≤ μ`) and `‖gTrial 0 - ∇ f x_k‖ ≤ ε_k`,
`igdBacktrackIndex f θ μ ε_k x_k gTrial = 0`. -/
theorem igdBacktrackIndex_eq_zero_of_lt {f : E → ℝ} {θ μ ε_k : ℝ} {x_k : E} {gTrial : ℕ → E}
    (hμ : 0 ≤ μ) (hε : ε_k < (μ + 1)⁻¹ * ‖∇ f x_k‖) (h0 : ‖gTrial 0 - ∇ f x_k‖ ≤ ε_k) :
    igdBacktrackIndex f θ μ ε_k x_k gTrial = 0 := by
  by_contra hne
  exact not_isIGDStepAccept_of_lt_igdBacktrackIndex (Nat.pos_of_ne_zero hne)
    (isIGDStepAccept_zero_of_lt_inv_add_one_mul_norm_gradient θ hμ hε h0)

/-- Logarithmic upper bound on `igdBacktrackIndex` when `(μ + 1)⁻¹ * ‖∇ f x_k‖ ≤ ε_k`. -/
theorem igdBacktrackIndex_le_logb_add_one {f : E → ℝ} {θ μ ε_k : ℝ} {x_k : E} {gTrial : ℕ → E}
    (hθ : θ ∈ Set.Ioo 0 1) (hμ : 0 ≤ μ) (hε_pos : 0 < ε_k) (hstat : ¬ IsStationaryPoint f x_k)
    (hε_ge : (μ + 1)⁻¹ * ‖∇ f x_k‖ ≤ ε_k)
    (htrial : ∀ j : ℕ, ‖gTrial j - ∇ f x_k‖ ≤ θ ^ j * ε_k) :
    (igdBacktrackIndex f θ μ ε_k x_k gTrial : ℝ) ≤
      Real.logb θ (‖∇ f x_k‖ / (ε_k * (μ + 1))) + 1 := by
  refine le_logb_add_one_of_inv_add_one_mul_norm_gradient_le hθ hμ hε_pos hstat hε_ge fun j hj ↦ ?_
  have hnot := not_isIGDStepAccept_of_lt_igdBacktrackIndex hj
  rw [isIGDStepAccept_iff, not_and, not_lt] at hnot
  exact ⟨gTrial j, htrial j, hnot (htrial j)⟩

/-- An iterative trajectory `(x, g, ε, iSeq)` is generated by the Inexact Gradient Descent (`IGD`)
method for `f : E → ℝ` with smoothness parameter `L`, error reduction factor `θ`, and error scaling
factor `μ` if `0 < L`, `θ ∈ (0, 1)`, `1 < μ`, and at every iteration `k : ℕ`:
`IsIGDStepAccept f θ μ (ε k) (x k) (g k) (iSeq k)`, `x (k + 1) = x k - L⁻¹ • g k`, and
`ε (k + 1) = θ ^ iSeq k * ε k`. -/
def IsIGDSequence (f : E → ℝ) (L θ μ : ℝ) (x g : ℕ → E) (ε : ℕ → ℝ) (iSeq : ℕ → ℕ) : Prop :=
  0 < L ∧ θ ∈ Set.Ioo 0 1 ∧ 1 < μ ∧
    ∀ k : ℕ, IsIGDStepAccept f θ μ (ε k) (x k) (g k) (iSeq k) ∧
      x (k + 1) = x k - L⁻¹ • g k ∧ ε (k + 1) = θ ^ iSeq k * ε k

/-- Definitional unfolding of `IsIGDSequence`. -/
theorem isIGDSequence_def (f : E → ℝ) (L θ μ : ℝ) (x g : ℕ → E) (ε : ℕ → ℝ) (iSeq : ℕ → ℕ) :
    IsIGDSequence f L θ μ x g ε iSeq =
      (0 < L ∧ θ ∈ Set.Ioo 0 1 ∧ 1 < μ ∧
        ∀ k : ℕ, IsIGDStepAccept f θ μ (ε k) (x k) (g k) (iSeq k) ∧
          x (k + 1) = x k - L⁻¹ • g k ∧ ε (k + 1) = θ ^ iSeq k * ε k) := rfl

@[simp, grind =]
theorem isIGDSequence_iff {f : E → ℝ} {L θ μ : ℝ} {x g : ℕ → E} {ε : ℕ → ℝ} {iSeq : ℕ → ℕ} :
    IsIGDSequence f L θ μ x g ε iSeq ↔
      0 < L ∧ θ ∈ Set.Ioo 0 1 ∧ 1 < μ ∧
        ∀ k : ℕ, IsIGDStepAccept f θ μ (ε k) (x k) (g k) (iSeq k) ∧
          x (k + 1) = x k - L⁻¹ • g k ∧ ε (k + 1) = θ ^ iSeq k * ε k := Iff.rfl

/-- Every error value `ε k` along an `IsIGDSequence` is nonnegative. -/
theorem IsIGDSequence.error_nonneg {f : E → ℝ} {L θ μ : ℝ} {x g : ℕ → E} {ε : ℕ → ℝ}
    {iSeq : ℕ → ℕ} (higd : IsIGDSequence f L θ μ x g ε iSeq) (k : ℕ) : 0 ≤ ε k :=
  nonneg_of_isIGDStepAccept higd.2.1.1 (higd.2.2.2 k).1

/-- If `0 < ε 0`, then `0 < ε k` holds for every `k` along an `IsIGDSequence`. -/
theorem IsIGDSequence.error_pos_of_pos {f : E → ℝ} {L θ μ : ℝ} {x g : ℕ → E} {ε : ℕ → ℝ}
    {iSeq : ℕ → ℕ} (higd : IsIGDSequence f L θ μ x g ε iSeq) (hε₀ : 0 < ε 0) (k : ℕ) :
    0 < ε k := by
  induction k with
  | zero => exact hε₀
  | succ k ih => rw [(higd.2.2.2 k).2.2]; exact mul_pos (pow_pos higd.2.1.1 (iSeq k)) ih

/-- The error sequence `ε` along an `IsIGDSequence` is nonincreasing (`Antitone ε`). -/
theorem IsIGDSequence.antitone_error {f : E → ℝ} {L θ μ : ℝ} {x g : ℕ → E} {ε : ℕ → ℝ}
    {iSeq : ℕ → ℕ} (higd : IsIGDSequence f L θ μ x g ε iSeq) : Antitone ε :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [(higd.2.2.2 k).2.2]
    exact mul_le_of_le_one_left (higd.error_nonneg k) (pow_le_one₀ higd.2.1.1.le higd.2.1.2.le)

/-- Along an `IsIGDSequence`, `‖g k - ∇ f (x k)‖ ≤ ε (k + 1)` for every `k : ℕ`. -/
theorem IsIGDSequence.norm_sub_gradient_le_error_succ {f : E → ℝ} {L θ μ : ℝ} {x g : ℕ → E}
    {ε : ℕ → ℝ} {iSeq : ℕ → ℕ} (higd : IsIGDSequence f L θ μ x g ε iSeq) (k : ℕ) :
    ‖g k - ∇ f (x k)‖ ≤ ε (k + 1) := by
  rw [(higd.2.2.2 k).2.2]; exact (higd.2.2.2 k).1.1

/-- Along an `IsIGDSequence`, `μ * ε (k + 1) < ‖g k‖` for every `k : ℕ`. -/
theorem IsIGDSequence.mul_error_succ_lt_norm {f : E → ℝ} {L θ μ : ℝ} {x g : ℕ → E} {ε : ℕ → ℝ}
    {iSeq : ℕ → ℕ} (higd : IsIGDSequence f L θ μ x g ε iSeq) (k : ℕ) :
    μ * ε (k + 1) < ‖g k‖ := by
  rw [(higd.2.2.2 k).2.2]; exact (higd.2.2.2 k).1.2

/-- Every iterate `x k` along an `IsIGDSequence` is nonstationary. -/
theorem IsIGDSequence.not_isStationaryPoint {f : E → ℝ} {L θ μ : ℝ} {x g : ℕ → E} {ε : ℕ → ℝ}
    {iSeq : ℕ → ℕ} (higd : IsIGDSequence f L θ μ x g ε iSeq) (k : ℕ) :
    ¬ IsStationaryPoint f (x k) :=
  not_isStationaryPoint_of_isIGDStepAccept higd.2.2.1.le (higd.2.2.2 k).1

/-- Strict descent-direction inner product `0 < ⟪∇ f (x k), g k⟫` at every `IGD` iterate. -/
theorem IsIGDSequence.inner_gradient_pos {f : E → ℝ} {L θ μ : ℝ} {x g : ℕ → E} {ε : ℕ → ℝ}
    {iSeq : ℕ → ℕ} (higd : IsIGDSequence f L θ μ x g ε iSeq) (k : ℕ) :
    0 < ⟪∇ f (x k), g k⟫ :=
  inner_gradient_pos_of_isIGDStepAccept higd.2.2.1 (higd.2.2.2 k).1

/-- Constructive state `(x_k, ε_k)` of the `IGD` method driven by an inexact gradient oracle
`approx : E → ℝ → E` starting from `(x₀, ε₀)`. -/
def igdState (f : E → ℝ) (approx : E → ℝ → E) (L θ μ : ℝ) (x₀ : E) (ε₀ : ℝ) : ℕ → E × ℝ
  | 0 => (x₀, ε₀)
  | k + 1 =>
    let st := igdState f approx L θ μ x₀ ε₀ k
    let i_k := igdBacktrackIndex f θ μ st.2 st.1 (fun j ↦ approx st.1 (θ ^ j * st.2))
    (st.1 - L⁻¹ • approx st.1 (θ ^ i_k * st.2), θ ^ i_k * st.2)

@[simp, grind =]
theorem igdState_zero (f : E → ℝ) (approx : E → ℝ → E) (L θ μ : ℝ) (x₀ : E) (ε₀ : ℝ) :
    igdState f approx L θ μ x₀ ε₀ 0 = (x₀, ε₀) := rfl

/-- Any oracle `approx` satisfying `‖approx y δ - ∇ f y‖ ≤ δ` for all `δ > 0` generates a valid
`IsIGDSequence` from `(x₀, ε₀)` (`0 < ε₀`) whenever `(igdState f approx L θ μ x₀ ε₀ k).1` is
nonstationary for all `k`. -/
theorem exists_isIGDSequence_of_approx {f : E → ℝ} {approx : E → ℝ → E} {L θ μ : ℝ} {x₀ : E}
    {ε₀ : ℝ} (hL : 0 < L) (hθ : θ ∈ Set.Ioo 0 1) (hμ : 1 < μ) (hε₀ : 0 < ε₀)
    (happrox : ∀ y : E, ∀ δ > 0, ‖approx y δ - ∇ f y‖ ≤ δ)
    (hstat : ∀ k : ℕ, ¬ IsStationaryPoint f (igdState f approx L θ μ x₀ ε₀ k).1) :
    ∃ (x g : ℕ → E) (ε : ℕ → ℝ) (iSeq : ℕ → ℕ),
      x 0 = x₀ ∧ ε 0 = ε₀ ∧ (∀ k, g k = approx (x k) (θ ^ iSeq k * ε k)) ∧
      IsIGDSequence f L θ μ x g ε iSeq := by
  let x : ℕ → E := fun k ↦ (igdState f approx L θ μ x₀ ε₀ k).1
  let ε : ℕ → ℝ := fun k ↦ (igdState f approx L θ μ x₀ ε₀ k).2
  let iSeq : ℕ → ℕ := fun k ↦
    igdBacktrackIndex f θ μ (ε k) (x k) (fun j ↦ approx (x k) (θ ^ j * ε k))
  let g : ℕ → E := fun k ↦ approx (x k) (θ ^ iSeq k * ε k)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by
    induction k with
    | zero => exact hε₀
    | succ k ih => exact mul_pos (pow_pos hθ.1 (iSeq k)) ih
  refine ⟨x, g, ε, iSeq, rfl, rfl, fun _ ↦ rfl, hL, hθ, hμ, fun k ↦ ⟨?_, rfl, rfl⟩⟩
  exact isIGDStepAccept_igdBacktrackIndex hθ (hstat k) fun j ↦
    happrox (x k) (θ ^ j * ε k) (mul_pos (pow_pos hθ.1 j) (hε_pos k))

/-- If `¬ IsStationaryPoint f x₀` and every accepted step preserves nonstationarity, then `igdState`
never hits a stationary point and yields a constructive `IsIGDSequence`. -/
theorem exists_isIGDSequence_of_step_invariant {f : E → ℝ} {approx : E → ℝ → E} {L θ μ : ℝ}
    {x₀ : E} {ε₀ : ℝ} (hL : 0 < L) (hθ : θ ∈ Set.Ioo 0 1) (hμ : 1 < μ) (hε₀ : 0 < ε₀)
    (happrox : ∀ y : E, ∀ δ > 0, ‖approx y δ - ∇ f y‖ ≤ δ)
    (hstat₀ : ¬ IsStationaryPoint f x₀)
    (hinv : ∀ {x_k g_k : E} {ε_k : ℝ} {i_k : ℕ},
      IsIGDStepAccept f θ μ ε_k x_k g_k i_k → ¬ IsStationaryPoint f (x_k - L⁻¹ • g_k)) :
    ∃ (x g : ℕ → E) (ε : ℕ → ℝ) (iSeq : ℕ → ℕ),
      x 0 = x₀ ∧ ε 0 = ε₀ ∧ (∀ k, g k = approx (x k) (θ ^ iSeq k * ε k)) ∧
      IsIGDSequence f L θ μ x g ε iSeq := by
  have hboth : ∀ k : ℕ,
      0 < (igdState f approx L θ μ x₀ ε₀ k).2 ∧
        ¬ IsStationaryPoint f (igdState f approx L θ μ x₀ ε₀ k).1 := fun k ↦ by
    induction k with
    | zero => exact ⟨hε₀, hstat₀⟩
    | succ k ih =>
      let st := igdState f approx L θ μ x₀ ε₀ k
      let i_k := igdBacktrackIndex f θ μ st.2 st.1 (fun j ↦ approx st.1 (θ ^ j * st.2))
      have hacc : IsIGDStepAccept f θ μ st.2 st.1 (approx st.1 (θ ^ i_k * st.2)) i_k :=
        isIGDStepAccept_igdBacktrackIndex hθ ih.2 fun j ↦
          happrox st.1 (θ ^ j * st.2) (mul_pos (pow_pos hθ.1 j) ih.1)
      exact ⟨mul_pos (pow_pos hθ.1 i_k) ih.1, hinv hacc⟩
  exact exists_isIGDSequence_of_approx hL hθ hμ hε₀ happrox fun k ↦ (hboth k).2

end IGDAlgorithm

/-! ### Derivative-free finite-difference gradient approximations on `EuclideanSpace ℝ (Fin n)` -/

section FiniteDifferenceExamples

private lemma norm_le_sqrt_mul_of_coord_le {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} {B : ℝ}
    (hB : 0 ≤ B) (hcoord : ∀ i : Fin n, |v i| ≤ B) :
    ‖v‖ ≤ Real.sqrt n * B := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt n * B) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : Fin n, ‖v i‖ ^ 2
        ≤ ∑ _i : Fin n, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (n : ℝ) * B ^ 2 := by simp
      _ = (Real.sqrt n * B) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg n) hB)).2

/-- Forward finite-difference gradient approximation of `f : EuclideanSpace ℝ (Fin n) → ℝ` at `x`
with step size `δ : ℝ`: `δ⁻¹ • ∑ i : Fin n, (f (x + δ • e_i) - f x) • e_i`. -/
def forwardFiniteDiff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  δ⁻¹ • ∑ i : Fin n, (f (x + δ • EuclideanSpace.single i 1) - f x) • EuclideanSpace.single i 1

/-- Definitional unfolding of `forwardFiniteDiff`. -/
theorem forwardFiniteDiff_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    forwardFiniteDiff f δ x =
      δ⁻¹ • ∑ i : Fin n,
        (f (x + δ • EuclideanSpace.single i 1) - f x) • EuclideanSpace.single i 1 := rfl

@[simp, grind =]
theorem forwardFiniteDiff_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    forwardFiniteDiff f δ x i = δ⁻¹ * (f (x + δ • EuclideanSpace.single i 1) - f x) := by
  rw [forwardFiniteDiff_def, PiLp.smul_apply, smul_eq_mul]
  congr 1; simp [Finset.sum_apply, Pi.single_apply]

/-- **Forward finite-difference gradient error bound**: if `f : EuclideanSpace ℝ (Fin n) → ℝ` is
differentiable with `L`-Lipschitz gradient and `0 < δ`, then
`‖forwardFiniteDiff f δ x - ∇ f x‖ ≤ L * √n * δ / 2`. -/
theorem norm_forwardFiniteDiff_sub_gradient_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L δ : ℝ}
    (hf : Differentiable ℝ f) (hlip : ∀ x y, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖) (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖forwardFiniteDiff f δ x - ∇ f x‖ ≤ L * Real.sqrt n * δ / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim (forwardFiniteDiff f δ x - ∇ f x) 0]
  · have hL : 0 ≤ L := by
      let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
      have he₀ : ‖e₀ - 0‖ = 1 := by simp [e₀]
      have hle := hlip e₀ 0; rw [he₀, mul_one] at hle; exact (norm_nonneg _).trans hle
    have hsmooth := hasLipschitzGrad_of_lipschitz_gradient hL hf hlip
    have hcoord : ∀ i : Fin n, |(forwardFiniteDiff f δ x - ∇ f x) i| ≤ L * δ / 2 := fun i ↦ by
      let e_i : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
      have hsand := hsmooth.abs_sub_sub_inner_le x (x + δ • e_i)
      have hnorm : ‖δ • e_i‖ = δ := by rw [norm_smul, Real.norm_of_nonneg hδ.le]; simp [e_i]
      have hinner : ⟪∇ f x, δ • e_i⟫ = δ * ∇ f x i := by
        rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp
      rw [add_sub_cancel_left, hnorm, hinner] at hsand
      rw [PiLp.sub_apply, forwardFiniteDiff_apply,
        show δ⁻¹ * (f (x + δ • e_i) - f x) - ∇ f x i =
          δ⁻¹ * (f (x + δ • e_i) - f x - δ * ∇ f x i) by field_simp [hδ.ne'],
        abs_mul, abs_of_pos (inv_pos.2 hδ)]
      exact (mul_le_mul_of_nonneg_left hsand (inv_pos.2 hδ).le).trans_eq (by field_simp [hδ.ne'])
    exact (norm_le_sqrt_mul_of_coord_le (by positivity) hcoord).trans_eq (by ring)

/-- Choosing `δ ∈ (0, 2 * ε / (L * √n)]` (`0 < L`, `0 < n`) guarantees
`‖forwardFiniteDiff f δ x - ∇ f x‖ ≤ ε`. -/
theorem norm_forwardFiniteDiff_sub_gradient_le_of_mem_Ioc {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L ε δ : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hf : Differentiable ℝ f) (hlip : ∀ x y, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    (hδ : δ ∈ Set.Ioc 0 (2 * ε / (L * Real.sqrt n))) (x : EuclideanSpace ℝ (Fin n)) :
    ‖forwardFiniteDiff f δ x - ∇ f x‖ ≤ ε := by
  have hden_pos : 0 < L * Real.sqrt n := mul_pos hL (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))
  refine (norm_forwardFiniteDiff_sub_gradient_le hf hlip hδ.1 x).trans ?_
  have hmul := mul_le_mul_of_nonneg_left hδ.2 hden_pos.le
  rw [mul_div_cancel₀ _ hden_pos.ne'] at hmul; linarith

/-- Choosing `δ ∈ (0, 2 * ε / (L * √n))` (`0 < L`, `0 < n`) guarantees
`‖forwardFiniteDiff f δ x - ∇ f x‖ ≤ ε`. -/
theorem norm_forwardFiniteDiff_sub_gradient_le_of_mem_Ioo {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L ε δ : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hf : Differentiable ℝ f) (hlip : ∀ x y, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    (hδ : δ ∈ Set.Ioo 0 (2 * ε / (L * Real.sqrt n))) (x : EuclideanSpace ℝ (Fin n)) :
    ‖forwardFiniteDiff f δ x - ∇ f x‖ ≤ ε :=
  norm_forwardFiniteDiff_sub_gradient_le_of_mem_Ioc hn hL hf hlip ⟨hδ.1, hδ.2.le⟩ x

/-- Centered finite-difference gradient approximation of `f : EuclideanSpace ℝ (Fin n) → ℝ` at `x`
with step size `δ : ℝ`:
`δ⁻¹ • ∑ i : Fin n, (f (x + (δ / 2) • e_i) - f (x - (δ / 2) • e_i)) • e_i`. -/
def centeredFiniteDiff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  δ⁻¹ • ∑ i : Fin n,
    (f (x + (δ / 2) • EuclideanSpace.single i 1) -
      f (x - (δ / 2) • EuclideanSpace.single i 1)) • EuclideanSpace.single i 1

/-- Definitional unfolding of `centeredFiniteDiff`. -/
theorem centeredFiniteDiff_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    centeredFiniteDiff f δ x =
      δ⁻¹ • ∑ i : Fin n,
        (f (x + (δ / 2) • EuclideanSpace.single i 1) -
          f (x - (δ / 2) • EuclideanSpace.single i 1)) • EuclideanSpace.single i 1 := rfl

@[simp, grind =]
theorem centeredFiniteDiff_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    centeredFiniteDiff f δ x i =
      δ⁻¹ * (f (x + (δ / 2) • EuclideanSpace.single i 1) -
        f (x - (δ / 2) • EuclideanSpace.single i 1)) := by
  rw [centeredFiniteDiff_def, PiLp.smul_apply, smul_eq_mul]
  congr 1; simp [Finset.sum_apply, Pi.single_apply]

/-- **Centered finite-difference error bound (`HasLipschitzIteratedFDeriv` form)**: if
`f : EuclideanSpace ℝ (Fin n) → ℝ` is `C²` with `M`-Lipschitz second iterated Fréchet derivative
and `0 < δ`, then `‖centeredFiniteDiff f δ x - ∇ f x‖ ≤ √n * M * δ ^ 2 / 24`. -/
theorem HasLipschitzIteratedFDeriv.norm_centeredFiniteDiff_sub_gradient_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {M δ : ℝ}
    (hf : ContDiff ℝ 2 f) (hlip : HasLipschitzIteratedFDeriv f 2 M) (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖centeredFiniteDiff f δ x - ∇ f x‖ ≤ Real.sqrt n * M * δ ^ 2 / 24 := by
  have hM : 0 ≤ M := hlip.nonneg
  have hdir := hlip.hasLipschitzIteratedDeriv
  have hcoord : ∀ i : Fin n, |(centeredFiniteDiff f δ x - ∇ f x) i| ≤ M * δ ^ 2 / 24 := fun i ↦ by
    let e_i : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    let h_pos : EuclideanSpace ℝ (Fin n) := (δ / 2) • e_i
    let h_neg : EuclideanSpace ℝ (Fin n) := -h_pos
    have hnorm_pos : ‖h_pos‖ = δ / 2 := by
      dsimp [h_pos]; rw [norm_smul, Real.norm_of_nonneg (half_pos hδ).le]; simp [e_i]
    have hnorm_neg : ‖h_neg‖ = δ / 2 := by simp [h_neg, hnorm_pos]
    have htay_pos := hdir.abs_sub_highOrderTaylorPoly_le (by decide : 1 ≤ 2) hf x (x + h_pos)
    have htay_neg := hdir.abs_sub_highOrderTaylorPoly_le (by decide : 1 ≤ 2) hf x (x + h_neg)
    rw [add_sub_cancel_left, hnorm_pos] at htay_pos
    rw [add_sub_cancel_left, hnorm_neg] at htay_neg
    have h1_pos : iteratedDirectionalDeriv f 1 x h_pos = (δ / 2) * ∇ f x i := by
      rw [iteratedDirectionalDeriv_one, ← toDual_gradient, InnerProductSpace.toDual_apply_apply]
      dsimp [h_pos]; rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp
    have h1_neg : iteratedDirectionalDeriv f 1 x h_neg = -((δ / 2) * ∇ f x i) := by
      rw [show h_neg = (-1 : ℝ) • h_pos by simp [h_neg], iteratedDirectionalDeriv_smul, h1_pos]
      ring
    have h2_eq : iteratedDirectionalDeriv f 2 x h_neg = iteratedDirectionalDeriv f 2 x h_pos := by
      rw [show h_neg = (-1 : ℝ) • h_pos by simp [h_neg], iteratedDirectionalDeriv_smul]; ring
    have hpoly_diff :
        highOrderTaylorPoly f 2 x (x + h_pos) - highOrderTaylorPoly f 2 x (x + h_neg) =
          δ * ∇ f x i := by
      rw [highOrderTaylorPoly_succ, highOrderTaylorPoly_succ, highOrderTaylorPoly_zero,
        highOrderTaylorPoly_succ, highOrderTaylorPoly_succ, highOrderTaylorPoly_zero]
      simp only [add_sub_cancel_left, Nat.factorial]; push_cast
      rw [h1_pos, h1_neg, h2_eq]; ring
    have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac3] at htay_pos htay_neg
    have hdiff_bound : |(f (x + h_pos) - f (x + h_neg)) - δ * ∇ f x i| ≤ M * δ ^ 3 / 24 := by
      rw [show (f (x + h_pos) - f (x + h_neg)) - δ * ∇ f x i =
        (f (x + h_pos) - highOrderTaylorPoly f 2 x (x + h_pos)) -
          (f (x + h_neg) - highOrderTaylorPoly f 2 x (x + h_neg)) by linarith [hpoly_diff]]
      exact (abs_sub _ _).trans (by linarith [htay_pos, htay_neg,
        show M / 6 * (δ / 2) ^ 3 + M / 6 * (δ / 2) ^ 3 = M * δ ^ 3 / 24 by ring])
    rw [PiLp.sub_apply, centeredFiniteDiff_apply,
      show x - (δ / 2) • e_i = x + h_neg by simp [h_neg, h_pos, sub_eq_add_neg],
      show δ⁻¹ * (f (x + h_pos) - f (x + h_neg)) - ∇ f x i =
        δ⁻¹ * ((f (x + h_pos) - f (x + h_neg)) - δ * ∇ f x i) by field_simp [hδ.ne'],
      abs_mul, abs_of_pos (inv_pos.2 hδ)]
    exact (mul_le_mul_of_nonneg_left hdiff_bound (inv_pos.2 hδ).le).trans_eq
      (by field_simp [hδ.ne'])
  exact (norm_le_sqrt_mul_of_coord_le (by positivity) hcoord).trans_eq (by ring)

private lemma iteratedDirectionalDeriv_two_eq_inner_fderiv_gradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (z h : E) :
    iteratedDirectionalDeriv f 2 z h = ⟪fderiv ℝ (∇ f) z h, h⟫ := by
  let Φ : E →L[ℝ] StrongDual ℝ E :=
    (InnerProductSpace.toDual ℝ E).toLinearIsometry.toContinuousLinearMap
  let Ψ : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  have hgrad_eq : fderiv ℝ f = Φ ∘ ∇ f := by
    ext y w; exact DFunLike.congr_fun toDual_gradient.symm w
  have hgrad_diff : DifferentiableAt ℝ (∇ f) z := by
    have hsymm : ∇ f = Ψ ∘ fderiv ℝ f := by
      ext y; exact ((InnerProductSpace.toDual ℝ E).symm_apply_eq.2 toDual_gradient.symm).symm
    rw [hsymm]
    exact Ψ.differentiableAt.comp z
      ((hf.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  rw [iteratedDirectionalDeriv_two, hgrad_eq]
  have hfd : fderiv ℝ (Φ ∘ ∇ f) z = Φ.comp (fderiv ℝ (∇ f) z) :=
    (Φ.hasFDerivAt.comp z hgrad_diff.hasFDerivAt).fderiv
  rw [hfd, ContinuousLinearMap.comp_apply]
  exact InnerProductSpace.toDual_apply_apply

/-- **Centered finite-difference gradient error bound**: if `f : EuclideanSpace ℝ (Fin n) → ℝ` is
`C²`-smooth and its Hessian operator `fderiv ℝ (∇ f)` is globally `M`-Lipschitz, then for all
`δ > 0`, `‖centeredFiniteDiff f δ x - ∇ f x‖ ≤ √n * M * δ ^ 2 / 24`. -/
theorem norm_centeredFiniteDiff_sub_gradient_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {M δ : ℝ} (hf : ContDiff ℝ 2 f)
    (hlip : ∀ x y, ‖fderiv ℝ (∇ f) x - fderiv ℝ (∇ f) y‖ ≤ M * ‖x - y‖) (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖centeredFiniteDiff f δ x - ∇ f x‖ ≤ Real.sqrt n * M * δ ^ 2 / 24 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim (centeredFiniteDiff f δ x - ∇ f x) 0]
  · have hM : 0 ≤ M := by
      let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
      have he₀ : ‖e₀ - 0‖ = 1 := by simp [e₀]
      have hle := hlip e₀ 0; rw [he₀, mul_one] at hle; exact (norm_nonneg _).trans hle
    have hdir : HasLipschitzIteratedDeriv f 2 M := by
      refine ⟨hM, fun u v h hh ↦ ?_⟩
      rw [iteratedDirectionalDeriv_two_eq_inner_fderiv_gradient hf u h,
        iteratedDirectionalDeriv_two_eq_inner_fderiv_gradient hf v h, ← inner_sub_left]
      calc |⟪fderiv ℝ (∇ f) u h - fderiv ℝ (∇ f) v h, h⟫|
          ≤ ‖(fderiv ℝ (∇ f) u - fderiv ℝ (∇ f) v) h‖ * ‖h‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖fderiv ℝ (∇ f) u - fderiv ℝ (∇ f) v‖ * ‖h‖ * ‖h‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖fderiv ℝ (∇ f) u - fderiv ℝ (∇ f) v‖ * 1 * 1 := by gcongr
        _ ≤ M * ‖u - v‖ := by simpa using hlip u v
    exact HasLipschitzIteratedFDeriv.norm_centeredFiniteDiff_sub_gradient_le
      hf (hdir.hasLipschitzIteratedFDeriv hf) hδ x

/-- Choosing `δ ∈ (0, √(24 * ε / (M * √n))]` (`0 < M`, `0 < n`, `0 ≤ ε`) guarantees
`‖centeredFiniteDiff f δ x - ∇ f x‖ ≤ ε`. -/
theorem norm_centeredFiniteDiff_sub_gradient_le_of_mem_Ioc {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {M ε δ : ℝ} (hn : 0 < n) (hM : 0 < M) (hε : 0 ≤ ε)
    (hf : ContDiff ℝ 2 f) (hlip : ∀ x y, ‖fderiv ℝ (∇ f) x - fderiv ℝ (∇ f) y‖ ≤ M * ‖x - y‖)
    (hδ : δ ∈ Set.Ioc 0 (Real.sqrt (24 * ε / (M * Real.sqrt n))))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖centeredFiniteDiff f δ x - ∇ f x‖ ≤ ε := by
  have hden_pos : 0 < M * Real.sqrt n := mul_pos hM (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))
  have hsq_le : δ ^ 2 ≤ 24 * ε / (M * Real.sqrt n) :=
    (pow_le_pow_left₀ hδ.1.le hδ.2 2).trans_eq
      (Real.sq_sqrt (div_nonneg (by positivity) hden_pos.le))
  refine (norm_centeredFiniteDiff_sub_gradient_le hf hlip hδ.1 x).trans ?_
  have hmul := mul_le_mul_of_nonneg_left hsq_le hden_pos.le
  rw [mul_div_cancel₀ _ hden_pos.ne'] at hmul; linarith

/-- Choosing `δ ∈ (0, √(24 * ε / (M * √n)))` (`0 < M`, `0 < n`, `0 ≤ ε`) guarantees
`‖centeredFiniteDiff f δ x - ∇ f x‖ ≤ ε`. -/
theorem norm_centeredFiniteDiff_sub_gradient_le_of_mem_Ioo {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {M ε δ : ℝ} (hn : 0 < n) (hM : 0 < M) (hε : 0 ≤ ε)
    (hf : ContDiff ℝ 2 f) (hlip : ∀ x y, ‖fderiv ℝ (∇ f) x - fderiv ℝ (∇ f) y‖ ≤ M * ‖x - y‖)
    (hδ : δ ∈ Set.Ioo 0 (Real.sqrt (24 * ε / (M * Real.sqrt n))))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖centeredFiniteDiff f δ x - ∇ f x‖ ≤ ε :=
  norm_centeredFiniteDiff_sub_gradient_le_of_mem_Ioc hn hM hε hf hlip ⟨hδ.1, hδ.2.le⟩ x

end FiniteDifferenceExamples

/-! ### Moreau envelope approximate gradient via inexact proximal minimization -/

section MoreauEnvelopeExample

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Moreau envelope approximate gradient bound (real-valued suboptimality form)**: if
`g : E → EReal` is proper, lower semicontinuous, and has convex real epigraph, `0 < τ`, `0 ≤ ε`,
`g yBar ≠ ⊤`, and
`(g yBar).toReal + ‖yBar - x‖ ^ 2 / (2 * τ) - moreauEnvelope g τ x ≤ τ * ε ^ 2 / 2`, then
`G = (τ : ℝ)⁻¹ • (x - yBar)` satisfies `‖G - ∇ (moreauEnvelope g τ) x‖ ≤ ε`. -/
theorem norm_smul_sub_sub_gradient_moreauEnvelope_le_of_toReal {g : E → EReal} {τ : ℝ≥0}
    {ε : ℝ} {x yBar : E} (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hτ : 0 < τ) (hε : 0 ≤ ε) (hyBar : g yBar ≠ ⊤)
    (hsub : (g yBar).toReal + ‖yBar - x‖ ^ 2 / (2 * (τ : ℝ)) - TauCeti.moreauEnvelope g τ x ≤
      (τ : ℝ) * ε ^ 2 / 2) :
    ‖(τ : ℝ)⁻¹ • (x - yBar) - ∇ (TauCeti.moreauEnvelope g τ) x‖ ≤ ε := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  have hstrong := TauCeti.moreauEnvelope_add_div_le_toReal_add_div hg hconv hlsc hτ x hyBar
  rw [norm_sub_rev x yBar] at hstrong
  have hdiv_le : ‖yBar - TauCeti.proximalMap g τ x‖ ^ 2 / (2 * (τ : ℝ)) ≤ (τ : ℝ) * ε ^ 2 / 2 := by
    linarith
  have hsq_le : ‖yBar - TauCeti.proximalMap g τ x‖ ^ 2 ≤ ((τ : ℝ) * ε) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hdiv_le (by positivity : (0 : ℝ) ≤ 2 * (τ : ℝ))
    rwa [show 2 * (τ : ℝ) * (‖yBar - TauCeti.proximalMap g τ x‖ ^ 2 / (2 * (τ : ℝ))) =
          ‖yBar - TauCeti.proximalMap g τ x‖ ^ 2 by field_simp [hτ_pos.ne'],
        show 2 * (τ : ℝ) * ((τ : ℝ) * ε ^ 2 / 2) = ((τ : ℝ) * ε) ^ 2 by ring] at hmul
  have hprox_le : ‖yBar - TauCeti.proximalMap g τ x‖ ≤ (τ : ℝ) * ε :=
    (abs_le_of_sq_le_sq' hsq_le (mul_nonneg hτ_pos.le hε)).2
  rw [TauCeti.gradient_moreauEnvelope hg hconv hlsc hτ x, ← smul_sub,
    show (x - yBar) - (x - TauCeti.proximalMap g τ x) = TauCeti.proximalMap g τ x - yBar by abel,
    norm_smul, Real.norm_of_nonneg (inv_pos.2 hτ_pos).le, norm_sub_rev]
  exact (mul_le_mul_of_nonneg_left hprox_le (inv_pos.2 hτ_pos).le).trans_eq
    (inv_mul_cancel_left₀ hτ_pos.ne' ε)

/-- **Moreau envelope approximate gradient bound (`EReal` proximal subproblem form)**: if
`g : E → EReal` is proper, lower semicontinuous, and has convex real epigraph, `0 < τ`, `0 ≤ ε`, and
`g yBar + ‖yBar - x‖ ^ 2 / (2 * τ) ≤ moreauEnvelope g τ x + τ * ε ^ 2 / 2` in `EReal`, then
`G = (τ : ℝ)⁻¹ • (x - yBar)` satisfies `‖G - ∇ (moreauEnvelope g τ) x‖ ≤ ε`. -/
theorem norm_smul_sub_sub_gradient_moreauEnvelope_le {g : E → EReal} {τ : ℝ≥0} {ε : ℝ}
    {x yBar : E} (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hτ : 0 < τ) (hε : 0 ≤ ε)
    (hsub : g yBar + ((‖yBar - x‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤
      ((TauCeti.moreauEnvelope g τ x + (τ : ℝ) * ε ^ 2 / 2 : ℝ) : EReal)) :
    ‖(τ : ℝ)⁻¹ • (x - yBar) - ∇ (TauCeti.moreauEnvelope g τ) x‖ ≤ ε := by
  have hyBar : g yBar ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.top_add_coe] at hsub
    exact not_le_of_gt (EReal.coe_lt_top _) hsub
  rw [← EReal.coe_toReal hyBar (hg.ne_bot yBar), ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
  exact norm_smul_sub_sub_gradient_moreauEnvelope_le_of_toReal hg hconv hlsc hτ hε hyBar
    (by linarith)

end MoreauEnvelopeExample

/-! ### Relative gradient error conditions and global convergence analysis -/

section ConvergenceAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Along any `IsIGDSequence` (`1 < μ`), `‖g k - ∇ f (x k)‖ ≤ μ⁻¹ * ‖g k‖` with `μ⁻¹ ∈ (0, 1)`. -/
theorem IsIGDSequence.norm_sub_gradient_le_inv_mul_norm {f : E → ℝ} {L θ μ : ℝ} {x g : ℕ → E}
    {ε : ℕ → ℝ} {iSeq : ℕ → ℕ} (higd : IsIGDSequence f L θ μ x g ε iSeq) :
    μ⁻¹ ∈ Set.Ioo 0 1 ∧ ∀ k : ℕ, ‖g k - ∇ f (x k)‖ ≤ μ⁻¹ * ‖g k‖ := by
  have hμ_pos : 0 < μ := zero_lt_one.trans higd.2.2.1
  exact ⟨⟨inv_pos.2 hμ_pos, inv_lt_one_of_one_lt₀ higd.2.2.1⟩, fun k ↦
    (higd.norm_sub_gradient_le_error_succ k).trans
      ((lt_inv_mul_iff₀ hμ_pos).2 (higd.mul_error_succ_lt_norm k)).le⟩

/-- Along any `IsIGDSequence` with `2 < μ`, `‖g k - ∇ f (x k)‖ ≤ (μ - 1)⁻¹ * ‖∇ f (x k)‖` with
`(μ - 1)⁻¹ ∈ (0, 1)`. -/
theorem IsIGDSequence.norm_sub_gradient_le_inv_sub_one_mul_norm_gradient {f : E → ℝ} {L θ μ : ℝ}
    {x g : ℕ → E} {ε : ℕ → ℝ} {iSeq : ℕ → ℕ} (higd : IsIGDSequence f L θ μ x g ε iSeq)
    (hμ : 2 < μ) :
    (μ - 1)⁻¹ ∈ Set.Ioo 0 1 ∧ ∀ k : ℕ, ‖g k - ∇ f (x k)‖ ≤ (μ - 1)⁻¹ * ‖∇ f (x k)‖ := by
  have hμ1_gt : 1 < μ - 1 := by linarith
  have hμ1_pos : 0 < μ - 1 := zero_lt_one.trans hμ1_gt
  refine ⟨⟨inv_pos.2 hμ1_pos, inv_lt_one_of_one_lt₀ hμ1_gt⟩, fun k ↦ ?_⟩
  have htri : ‖g k‖ ≤ ‖∇ f (x k)‖ + ‖g k - ∇ f (x k)‖ := by
    simpa only [add_sub_cancel] using norm_add_le (∇ f (x k)) (g k - ∇ f (x k))
  have hlt : (μ - 1) * ε (k + 1) < ‖∇ f (x k)‖ := by
    linarith [higd.norm_sub_gradient_le_error_succ k, higd.mul_error_succ_lt_norm k]
  exact (higd.norm_sub_gradient_le_error_succ k).trans ((lt_inv_mul_iff₀ hμ1_pos).2 hlt).le

/-- **Bridge from exact-gradient relative error to approximate-gradient relative error**: for
`ν₁ ∈ [0, 1 / 3)` and `‖g_k - ∇ f x_k‖ ≤ ν₁ * ‖∇ f x_k‖`, `ν₁ / (1 - ν₁) ∈ [0, 1 / 2)` and
`‖g_k - ∇ f x_k‖ ≤ (ν₁ / (1 - ν₁)) * ‖g_k‖`. -/
theorem norm_sub_gradient_le_div_mul_norm_of_le_mul_norm_gradient {f : E → ℝ} {ν₁ : ℝ}
    {x_k g_k : E} (hν₁ : ν₁ ∈ Set.Ico 0 (1 / 3)) (herr : ‖g_k - ∇ f x_k‖ ≤ ν₁ * ‖∇ f x_k‖) :
    ν₁ / (1 - ν₁) ∈ Set.Ico 0 (1 / 2) ∧ ‖g_k - ∇ f x_k‖ ≤ (ν₁ / (1 - ν₁)) * ‖g_k‖ := by
  have h1ν : 0 < 1 - ν₁ := by linarith [hν₁.2]
  refine ⟨⟨div_nonneg hν₁.1 h1ν.le, (div_lt_iff₀ h1ν).2 (by linarith [hν₁.2])⟩, ?_⟩
  have htri : ‖∇ f x_k‖ ≤ ‖g_k‖ + ‖g_k - ∇ f x_k‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le g_k (g_k - ∇ f x_k)
  have hmul : (1 - ν₁) * ‖g_k - ∇ f x_k‖ ≤ ν₁ * ‖g_k‖ := by
    calc (1 - ν₁) * ‖g_k - ∇ f x_k‖
        ≤ (1 - ν₁) * (ν₁ * ‖∇ f x_k‖) := mul_le_mul_of_nonneg_left herr h1ν.le
      _ = ν₁ * ((1 - ν₁) * ‖∇ f x_k‖) := by ring
      _ ≤ ν₁ * ‖g_k‖ := mul_le_mul_of_nonneg_left (by linarith) hν₁.1
  rwa [div_mul_eq_mul_div, le_div_iff₀ h1ν, mul_comm]

/-- **Per-iteration quadratic descent under approximate-gradient relative error**: if `f : E → ℝ`
is differentiable with `L`-Lipschitz gradient (`0 < L`) and `‖g_k - ∇ f x_k‖ ≤ ν₂ * ‖g_k‖`, then
`f (x_k - L⁻¹ • g_k) ≤ f x_k - (1 - 2 * ν₂) / (2 * L) * ‖g_k‖ ^ 2`. -/
theorem apply_sub_smul_le_sub_div_norm_sq {f : E → ℝ} {L ν₂ : ℝ} {x_k g_k : E}
    (hf : Differentiable ℝ f) (hL : 0 < L) (hlip : ∀ x y : E, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    (hrel : ‖g_k - ∇ f x_k‖ ≤ ν₂ * ‖g_k‖) :
    f (x_k - L⁻¹ • g_k) ≤ f x_k - (1 - 2 * ν₂) / (2 * L) * ‖g_k‖ ^ 2 := by
  have hquad := apply_le_add_inner_gradient_add_div_norm_sq hf hlip x_k (x_k - L⁻¹ • g_k)
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg (inv_pos.2 hL).le] at hquad
  have hdecomp : ⟪∇ f x_k, g_k⟫ = ‖g_k‖ ^ 2 - ⟪g_k - ∇ f x_k, g_k⟫ := by
    conv_lhs => rw [show ∇ f x_k = g_k - (g_k - ∇ f x_k) by abel]
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
  have hcs : ⟪g_k - ∇ f x_k, g_k⟫ ≤ ν₂ * ‖g_k‖ ^ 2 :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right hrel (norm_nonneg _)).trans_eq (by ring)))
  have hstep1 : -(L⁻¹ * ⟪∇ f x_k, g_k⟫) ≤ -(L⁻¹ * ((1 - ν₂) * ‖g_k‖ ^ 2)) :=
    neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 hL).le)
  linarith [show -(L⁻¹ * ((1 - ν₂) * ‖g_k‖ ^ 2)) + L / 2 * (L⁻¹ * ‖g_k‖) ^ 2 =
    -((1 - 2 * ν₂) / (2 * L) * ‖g_k‖ ^ 2) by field_simp [hL.ne']; ring]

/-- No sequence with an accumulation point `MapClusterPt xBar atTop x` can have `‖x k‖ → ∞`. -/
theorem not_tendsto_norm_atTop_of_mapClusterPt {F : Type*} [SeminormedAddCommGroup F]
    {x : ℕ → F} {xBar : F} (hacc : MapClusterPt xBar Filter.atTop x) :
    ¬ Tendsto (fun k ↦ ‖x k‖) Filter.atTop Filter.atTop := by
  intro hdiv
  have hfreq : ∃ᶠ k in Filter.atTop, x k ∈ Metric.ball xBar 1 :=
    mapClusterPt_iff_frequently.1 hacc _ (Metric.ball_mem_nhds xBar zero_lt_one)
  obtain ⟨k, hk_ball, hk_ge⟩ :=
    (hfreq.and_eventually ((Filter.tendsto_atTop.1 hdiv) (‖xBar‖ + 1))).exists
  rw [Metric.mem_ball, dist_eq_norm] at hk_ball
  linarith [show ‖x k‖ ≤ ‖x k - xBar‖ + ‖xBar‖ by
    simpa only [sub_add_cancel] using norm_add_le (x k - xBar) xBar]

/-- Any accumulation point `xBar` of a sequence `x : ℕ → E` along which `∇ f (x k) → 0` for an
`L`-Lipschitz gradient field `∇ f` is a stationary point of `f`. -/
theorem isStationaryPoint_of_mapClusterPt_of_tendsto_gradient_zero {f : E → ℝ} {L : ℝ} {x : ℕ → E}
    {xBar : E} (hlip : ∀ u v : E, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hacc : MapClusterPt xBar Filter.atTop x)
    (hgrad : Tendsto (fun k ↦ ∇ f (x k)) Filter.atTop (𝓝 0)) :
    IsStationaryPoint f xBar := by
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hacc.tendsto_subseq
  have hnorm_lim : Tendsto (fun j ↦ ‖x (φ j) - xBar‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hφ_lim
  have hsub_grad : Tendsto (fun j ↦ ∇ f (x (φ j))) atTop (𝓝 (∇ f xBar)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun j ↦ (hlip (x (φ j)) xBar).trans
        (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _)))
      (by simpa using hnorm_lim.const_mul (max L 0))
  exact isStationaryPoint_iff.2 (tendsto_nhds_unique hsub_grad (hgrad.comp hφ_mono.tendsto_atTop))

private lemma antitone_tail_nat {u : ℕ → ℝ} {N₀ : ℕ} (h : ∀ k ≥ N₀, u (k + 1) ≤ u k)
    {i j : ℕ} (hi : N₀ ≤ i) (hij : i ≤ j) : u j ≤ u i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij; clear hij
  induction m with
  | zero => rfl
  | succ m ih => exact (h (i + m) (hi.trans (Nat.le_add_right i m))).trans ih

private lemma tendsto_gradient_and_dir_zero_aux {f : E → ℝ} {L α β : ℝ} {x g : ℕ → E} {N₀ : ℕ}
    (hf : Differentiable ℝ f) (hL : 0 < L) (hlip : ∀ u v : E, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hα : 0 < α) (hdec_N : ∀ k ≥ N₀, α * ‖g k‖ ^ 2 ≤ f (x k) - f (x (k + 1)))
    (hgrad_N : ∀ k ≥ N₀, ‖∇ f (x k)‖ ≤ β * ‖g k‖)
    (hbdd : ¬ Tendsto (fun k ↦ ‖x k‖) Filter.atTop Filter.atTop) :
    Tendsto (fun k ↦ ∇ f (x k)) Filter.atTop (𝓝 0) ∧ Tendsto g Filter.atTop (𝓝 0) := by
  have hf_anti : ∀ k ≥ N₀, f (x (k + 1)) ≤ f (x k) := fun k hk ↦ by
    linarith [hdec_N k hk, mul_nonneg hα.le (sq_nonneg ‖g k‖)]
  obtain ⟨R, _, hfreq_R⟩ : ∃ R > (0 : ℝ), ∃ᶠ k in Filter.atTop, ‖x k‖ < R := by
    rw [Filter.tendsto_atTop] at hbdd; push Not at hbdd; obtain ⟨R₀, hR₀⟩ := hbdd
    exact ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1),
      hR₀.mono fun k hk ↦ hk.trans_le (le_max_left R₀ 1)⟩
  have hsmooth := hasLipschitzGrad_of_lipschitz_gradient hL.le hf hlip
  let B : ℝ := f 0 - ‖∇ f 0‖ * R - L / 2 * R ^ 2
  have hlow_ball : ∀ y : E, ‖y‖ < R → B ≤ f y := fun y hy ↦ by
    have hsand := (abs_le.1 (hsmooth.abs_sub_sub_inner_le 0 y)).1
    rw [sub_zero] at hsand
    have hcs : -‖∇ f 0‖ * R ≤ ⟪∇ f 0, y⟫ := by
      nlinarith [neg_le_of_abs_le (abs_real_inner_le_norm (∇ f 0) y), norm_nonneg (∇ f 0), hy.le]
    have hsq : ‖y‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy.le 2
    dsimp [B]; nlinarith [mul_le_mul_of_nonneg_left hsq (half_pos hL).le]
  let u : ℕ → ℝ := fun m ↦ f (x (N₀ + m))
  have hu_anti : Antitone u :=
    antitone_nat_of_succ_le fun m ↦ hf_anti (N₀ + m) (Nat.le_add_right N₀ m)
  have hu_bdd : BddBelow (Set.range u) := ⟨B, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨k, hk_lt, hk_ge⟩ := (hfreq_R.and_eventually (eventually_ge_atTop (N₀ + m))).exists
    exact (hlow_ball (x k) hk_lt).trans
      (antitone_tail_nat (u := fun n ↦ f (x n)) hf_anti (Nat.le_add_right N₀ m) hk_ge)⟩
  have hf_conv : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (⨅ m, u m)) :=
    (tendsto_add_atTop_iff_nat N₀).1
      (by simpa [u, Nat.add_comm] using tendsto_atTop_ciInf hu_anti hu_bdd)
  have hdiff_zero : Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (𝓝 0) := by
    simpa using hf_conv.sub (hf_conv.comp (tendsto_add_atTop_nat 1))
  have hg_sq_zero : Tendsto (fun k ↦ ‖g k‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      (by simpa using hdiff_zero.const_mul α⁻¹)
    filter_upwards [eventually_ge_atTop N₀] with k hk
    calc ‖g k‖ ^ 2 = α⁻¹ * (α * ‖g k‖ ^ 2) := by field_simp [hα.ne']
      _ ≤ α⁻¹ * (f (x k) - f (x (k + 1))) :=
          mul_le_mul_of_nonneg_left (hdec_N k hk) (inv_pos.2 hα).le
  have hg_norm_zero : Tendsto (fun k ↦ ‖g k‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖g k‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hg_sq_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg (g k))
  have hgrad_norm_zero : Tendsto (fun k ↦ ‖∇ f (x k)‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hg_norm_zero.const_mul β)
    filter_upwards [eventually_ge_atTop N₀] with k hk; exact hgrad_N k hk
  exact ⟨tendsto_iff_norm_sub_tendsto_zero.2 (by simpa using hgrad_norm_zero),
    tendsto_iff_norm_sub_tendsto_zero.2 (by simpa using hg_norm_zero)⟩

private lemma lift_klPower_rates_aux {f : E → ℝ} {L α β M q : ℝ} {x d : ℕ → E} {xBar : E}
    {N₀ : ℕ} (hf : Differentiable ℝ f) (hL : 0 < L)
    (hlip : ∀ u v : E, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hα : 0 < α) (hβ : 0 < β) (hstep_d : ∀ k : ℕ, x (k + 1) = x k + L⁻¹ • d k)
    (hdec_d : ∀ᶠ k in Filter.atTop, α * ‖d k‖ ^ 2 ≤ f (x k) - f (x (k + 1)))
    (hgrad_d : ∀ᶠ k in Filter.atTop, ‖∇ f (x k)‖ ≤ β * ‖d k‖)
    (hstat : IsStationaryPoint f xBar) (hf_ge : ∀ k ≥ N₀, f xBar ≤ f (x k))
    (hacc : MapClusterPt xBar Filter.atTop x) (hM : 0 < M)
    (hKL : HasAbsilKLPowerAt f xBar M q) :
    (q ∈ Set.Ioc 0 (1 / 2) →
      ConvergesRLinearlyTo x xBar ∧ ConvergesRLinearlyTo (fun k ↦ f (x k)) (f xBar) ∧
      ConvergesRLinearlyTo (fun k ↦ ∇ f (x k)) 0) ∧
    (q ∈ Set.Ioo (1 / 2) 1 →
      ((fun k : ℕ ↦ ‖x k - xBar‖) =O[Filter.atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1))))) ∧
      ((fun k : ℕ ↦ f (x k) - f xBar) =O[Filter.atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-((2 - 2 * q) / (2 * q - 1))))) ∧
      ((fun k : ℕ ↦ ‖∇ f (x k)‖) =O[Filter.atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))))) := by
  refine ⟨fun hq₁ ↦ ?_, fun hq₂ ↦ ?_⟩
  · rcases convergesRLinearlyTo_of_absilKLPower_descent hf (inv_pos.2 hL) hα hβ hstep_d hdec_d
        hgrad_d hacc hM hq₁ hKL with ⟨r, ⟨hr0, hr1⟩, C, hC, k₀, hk₀⟩
    have hf_lin : ConvergesRLinearlyTo (fun k ↦ f (x k)) (f xBar) := by
      refine convergesRLinearlyTo_of_eventually_le (sq_pos_of_pos hr0)
        (pow_lt_one₀ hr0.le hr1 two_ne_zero) (C := L / 2 * C ^ 2) ?_
      filter_upwards [eventually_ge_atTop (max k₀ N₀)] with k hk
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hf_ge k ((le_max_right k₀ N₀).trans hk)))]
      have hxk : ‖x k - xBar‖ ≤ C * r ^ k := by
        simpa [dist_eq_norm] using hk₀ k ((le_max_left k₀ N₀).trans hk)
      exact (sub_le_div_norm_sq_of_isStationaryPoint hf hlip hstat (x k)).trans
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxk 2)
          (half_pos hL).le).trans_eq (by ring))
    have hgrad_lin : ConvergesRLinearlyTo (fun k ↦ ∇ f (x k)) 0 := by
      refine convergesRLinearlyTo_of_eventually_le hr0 hr1 (C := L * C) ?_
      filter_upwards [eventually_ge_atTop k₀] with k hk
      rw [dist_zero_right]
      have hxk : ‖x k - xBar‖ ≤ C * r ^ k := by simpa [dist_eq_norm] using hk₀ k hk
      exact (norm_gradient_le_of_isStationaryPoint hlip hstat (x k)).trans
        ((mul_le_mul_of_nonneg_left hxk hL.le).trans_eq (by ring))
    exact ⟨⟨r, ⟨hr0, hr1⟩, C, hC, k₀, hk₀⟩, hf_lin, hgrad_lin⟩
  · obtain ⟨C, _, k₀, hk₀⟩ :=
      exists_norm_sub_le_rpow_of_absilKLPower_descent hf (inv_pos.2 hL) hα hβ hstep_d hdec_d
        hgrad_d hacc hM hq₂ hKL
    have hx_bigO := isBigO_norm_sub_rpow_of_absilKLPower_descent hf (inv_pos.2 hL) hα hβ
      hstep_d hdec_d hgrad_d hacc hM hq₂ hKL
    have hf_bigO : (fun k : ℕ ↦ f (x k) - f xBar) =O[Filter.atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-((2 - 2 * q) / (2 * q - 1)))) := by
      refine Asymptotics.IsBigO.of_bound (L / 2 * C ^ 2) ?_
      filter_upwards [eventually_ge_atTop (max (max k₀ N₀) 1)] with k hk
      have hkN₀ : N₀ ≤ k := (le_max_right k₀ N₀).trans ((le_max_left _ 1).trans hk)
      have hkk₀ : k₀ ≤ k := (le_max_left k₀ N₀).trans ((le_max_left _ 1).trans hk)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 ((le_max_right _ 1).trans hk)
      rw [Real.norm_of_nonneg (sub_nonneg.2 (hf_ge k hkN₀)),
        Real.norm_of_nonneg (Real.rpow_pos_of_pos hk_pos _).le]
      have hsq_exp : ((k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) ^ 2 =
          (k : ℝ) ^ (-((2 - 2 * q) / (2 * q - 1))) := by
        rw [← Real.rpow_natCast ((k : ℝ) ^ _) 2, ← Real.rpow_mul hk_pos.le]
        congr 1; push_cast; ring
      calc f (x k) - f xBar ≤ L / 2 * ‖x k - xBar‖ ^ 2 :=
            sub_le_div_norm_sq_of_isStationaryPoint hf hlip hstat (x k)
        _ ≤ L / 2 * (C * (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hk₀ k hkk₀) 2) (half_pos hL).le
        _ = L / 2 * C ^ 2 * (k : ℝ) ^ (-((2 - 2 * q) / (2 * q - 1))) := by
            rw [mul_pow, ← hsq_exp]; ring
    have hgrad_bigO : (fun k : ℕ ↦ ‖∇ f (x k)‖) =O[Filter.atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) := by
      refine Asymptotics.IsBigO.of_bound (L * C) ?_
      filter_upwards [eventually_ge_atTop (max k₀ 1)] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 ((le_max_right k₀ 1).trans hk)
      rw [Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (Real.rpow_pos_of_pos hk_pos _).le]
      exact (norm_gradient_le_of_isStationaryPoint hlip hstat (x k)).trans
        ((mul_le_mul_of_nonneg_left (hk₀ k ((le_max_left k₀ 1).trans hk)) hL.le).trans_eq
          (by ring))
    exact ⟨hx_bigO, hf_bigO, hgrad_bigO⟩

/-- **Global convergence and `KL` convergence rates under eventual approximate-gradient relative
error**: if `f : E → ℝ` is differentiable with `L`-Lipschitz gradient (`0 < L`),
`x (k + 1) = x k - L⁻¹ • g k` for all `k`, and `‖g k - ∇ f (x k)‖ ≤ ν₂ * ‖g k‖` eventually for some
`ν₂ < 1 / 2`, then either `‖x k‖ → ∞`, or `∇ f (x k) → 0` and `g k → 0` with full global iterate
convergence under `HasAbsilKLAt` and linear/polynomial rates under `HasAbsilKLPowerAt`. -/
theorem inexactGradient_convergence_of_eventually_relError {f : E → ℝ} {L ν₂ : ℝ} {x g : ℕ → E}
    (hf : Differentiable ℝ f) (hL : 0 < L) (hlip : ∀ u v : E, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hstep : ∀ k : ℕ, x (k + 1) = x k - L⁻¹ • g k) (hν₂ : ν₂ < 1 / 2)
    (hrel : ∀ᶠ k in Filter.atTop, ‖g k - ∇ f (x k)‖ ≤ ν₂ * ‖g k‖) :
    Tendsto (fun k ↦ ‖x k‖) Filter.atTop Filter.atTop ∨
      ((Tendsto (fun k ↦ ∇ f (x k)) Filter.atTop (𝓝 0) ∧ Tendsto g Filter.atTop (𝓝 0)) ∧
       (∀ xBar : E, MapClusterPt xBar Filter.atTop x → HasAbsilKLAt f xBar →
         Tendsto x Filter.atTop (𝓝 xBar)) ∧
       (∀ (xBar : E) (M q : ℝ), MapClusterPt xBar Filter.atTop x → 0 < M → q ∈ Set.Ioo 0 1 →
         HasAbsilKLPowerAt f xBar M q →
           (q ∈ Set.Ioc 0 (1 / 2) →
             ConvergesRLinearlyTo x xBar ∧ ConvergesRLinearlyTo (fun k ↦ f (x k)) (f xBar) ∧
             ConvergesRLinearlyTo (fun k ↦ ∇ f (x k)) 0) ∧
           (q ∈ Set.Ioo (1 / 2) 1 →
             ((fun k : ℕ ↦ ‖x k - xBar‖) =O[Filter.atTop]
               (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1))))) ∧
             ((fun k : ℕ ↦ f (x k) - f xBar) =O[Filter.atTop]
               (fun k : ℕ ↦ (k : ℝ) ^ (-((2 - 2 * q) / (2 * q - 1))))) ∧
             ((fun k : ℕ ↦ ‖∇ f (x k)‖) =O[Filter.atTop]
               (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))))))) := by
  by_cases hdiv : Tendsto (fun k ↦ ‖x k‖) Filter.atTop Filter.atTop
  · exact Or.inl hdiv
  · right
    let ν : ℝ := max ν₂ 0
    have hν_nn : 0 ≤ ν := le_max_right ν₂ 0
    have hν_lt : ν < 1 / 2 := max_lt hν₂ (by norm_num)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 <|
      hrel.mono fun k hk ↦ hk.trans (mul_le_mul_of_nonneg_right (le_max_left ν₂ 0) (norm_nonneg _))
    let α : ℝ := (1 - 2 * ν) / (2 * L)
    have hα : 0 < α := div_pos (by linarith) (by positivity)
    let β : ℝ := 1 + ν
    have hβ : 0 < β := by dsimp [β]; linarith
    have hdec_N : ∀ k ≥ N₀, α * ‖g k‖ ^ 2 ≤ f (x k) - f (x (k + 1)) := fun k hk ↦ by
      have h := apply_sub_smul_le_sub_div_norm_sq hf hL hlip (hN₀ k hk)
      rw [← hstep k] at h; dsimp [α]; linarith
    have hgrad_N : ∀ k ≥ N₀, ‖∇ f (x k)‖ ≤ β * ‖g k‖ := fun k hk ↦ by
      have htri : ‖∇ f (x k)‖ ≤ ‖g k‖ + ‖g k - ∇ f (x k)‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le (g k) (g k - ∇ f (x k))
      linarith [hN₀ k hk, show ‖g k‖ + ν * ‖g k‖ = β * ‖g k‖ by dsimp [β]; ring]
    obtain ⟨hgrad_zero, hg_zero⟩ :=
      tendsto_gradient_and_dir_zero_aux hf hL hlip hα hdec_N hgrad_N hdiv
    have hH1 : ∃ σ > 0, ∀ᶠ k in Filter.atTop,
        σ * ‖∇ f (x k)‖ * ‖x (k + 1) - x k‖ ≤ f (x k) - f (x (k + 1)) := by
      refine ⟨α * L / β, div_pos (mul_pos hα hL) hβ, ?_⟩
      filter_upwards [eventually_ge_atTop N₀] with k hk
      have hstep_norm : ‖x (k + 1) - x k‖ = L⁻¹ * ‖g k‖ := by
        rw [hstep k, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (inv_pos.2 hL).le]
      rw [hstep_norm]
      calc α * L / β * ‖∇ f (x k)‖ * (L⁻¹ * ‖g k‖)
          ≤ α * L / β * (β * ‖g k‖) * (L⁻¹ * ‖g k‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hgrad_N k hk) (div_pos (mul_pos hα hL) hβ).le)
              (mul_nonneg (inv_pos.2 hL).le (norm_nonneg _))
        _ = α * ‖g k‖ ^ 2 := by field_simp [hL.ne', hβ.ne']
        _ ≤ f (x k) - f (x (k + 1)) := hdec_N k hk
    have hH2 : ∀ᶠ k in Filter.atTop, f (x (k + 1)) = f (x k) → x (k + 1) = x k := by
      filter_upwards [eventually_ge_atTop N₀] with k hk heq
      have hg0 : g k = 0 := norm_eq_zero.1
        (sq_eq_zero_iff.1 (le_antisymm (by nlinarith [hdec_N k hk, heq]) (sq_nonneg _)))
      simp [hstep k, hg0]
    refine ⟨⟨hgrad_zero, hg_zero⟩,
      fun xBar hacc hKL ↦ tendsto_of_absilKL_descent hf hH1 hH2 hacc hKL, ?_⟩
    intro xBar M q hacc hM _hq hKL
    have hf_anti : ∀ k ≥ N₀, f (x (k + 1)) ≤ f (x k) := fun k hk ↦ by
      linarith [hdec_N k hk, mul_nonneg hα.le (sq_nonneg ‖g k‖)]
    have hf_xBar : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar)) :=
      (hf.continuous.continuousAt.tendsto).comp
        (tendsto_of_absilKL_descent hf hH1 hH2 hacc hKL.hasAbsilKLAt)
    have hf_ge : ∀ k ≥ N₀, f xBar ≤ f (x k) := fun k hk ↦ by
      refine le_of_tendsto hf_xBar ?_
      filter_upwards [eventually_ge_atTop k] with m hm
      exact antitone_tail_nat (u := fun n ↦ f (x n)) hf_anti hk hm
    exact lift_klPower_rates_aux hf hL hlip hα hβ
      (d := fun k ↦ -g k) (fun k ↦ by simp [hstep k, sub_eq_add_neg])
      (by filter_upwards [eventually_ge_atTop N₀] with k hk; simpa using hdec_N k hk)
      (by filter_upwards [eventually_ge_atTop N₀] with k hk; simpa using hgrad_N k hk)
      (isStationaryPoint_of_mapClusterPt_of_tendsto_gradient_zero hlip hacc hgrad_zero)
      hf_ge hacc hM hKL

/-- **Global convergence dichotomy under approximate-gradient relative error (`ν₂ < 1 / 2`)**: if
`f : E → ℝ` is differentiable with `L`-Lipschitz gradient (`0 < L`),
`x (k + 1) = x k - L⁻¹ • g k` for all `k`, and `‖g k - ∇ f (x k)‖ ≤ ν₂ * ‖g k‖` for all `k` with
`ν₂ < 1 / 2`, then either `‖x k‖ → ∞`, or:
1. both `∇ f (x k)` and `g k` converge to `0`;
2. at any accumulation point `xBar` of `x` where `HasAbsilKLAt f xBar` holds, `x k → xBar`;
3. at any accumulation point `xBar` of `x` where `HasAbsilKLPowerAt f xBar M q` holds (`0 < M`,
   `q ∈ (0, 1)`), `x`, `f ∘ x`, and `∇ f ∘ x` converge R-linearly for `q ∈ (0, 1 / 2]` and satisfy
   the polynomial `O(k ^ (-((1 - q) / (2 * q - 1))))` and `O(k ^ (-((2 - 2 * q) / (2 * q - 1))))`
   rates for `q ∈ (1 / 2, 1)`. -/
theorem inexactGradient_convergence_dichotomy {f : E → ℝ} {L ν₂ : ℝ} {x g : ℕ → E}
    (hf : Differentiable ℝ f) (hL : 0 < L) (hlip : ∀ u v : E, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hstep : ∀ k : ℕ, x (k + 1) = x k - L⁻¹ • g k) (hν₂ : ν₂ < 1 / 2)
    (hrel : ∀ k : ℕ, ‖g k - ∇ f (x k)‖ ≤ ν₂ * ‖g k‖) :
    Tendsto (fun k ↦ ‖x k‖) Filter.atTop Filter.atTop ∨
      ((Tendsto (fun k ↦ ∇ f (x k)) Filter.atTop (𝓝 0) ∧ Tendsto g Filter.atTop (𝓝 0)) ∧
       (∀ xBar : E, MapClusterPt xBar Filter.atTop x → HasAbsilKLAt f xBar →
         Tendsto x Filter.atTop (𝓝 xBar)) ∧
       (∀ (xBar : E) (M q : ℝ), MapClusterPt xBar Filter.atTop x → 0 < M → q ∈ Set.Ioo 0 1 →
         HasAbsilKLPowerAt f xBar M q →
           (q ∈ Set.Ioc 0 (1 / 2) →
             ConvergesRLinearlyTo x xBar ∧ ConvergesRLinearlyTo (fun k ↦ f (x k)) (f xBar) ∧
             ConvergesRLinearlyTo (fun k ↦ ∇ f (x k)) 0) ∧
           (q ∈ Set.Ioo (1 / 2) 1 →
             ((fun k : ℕ ↦ ‖x k - xBar‖) =O[Filter.atTop]
               (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1))))) ∧
             ((fun k : ℕ ↦ f (x k) - f xBar) =O[Filter.atTop]
               (fun k : ℕ ↦ (k : ℝ) ^ (-((2 - 2 * q) / (2 * q - 1))))) ∧
             ((fun k : ℕ ↦ ‖∇ f (x k)‖) =O[Filter.atTop]
               (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))))))) :=
  inexactGradient_convergence_of_eventually_relError hf hL hlip hstep hν₂
    (Eventually.of_forall hrel)

/-- When `¬ Tendsto (fun k ↦ ‖x k‖) atTop atTop`, both `∇ f (x k)` and `g k` converge to `0` under
approximate-gradient relative error `ν₂ < 1 / 2`. -/
theorem tendsto_gradient_zero_of_relError_descent {f : E → ℝ} {L ν₂ : ℝ} {x g : ℕ → E}
    (hf : Differentiable ℝ f) (hL : 0 < L) (hlip : ∀ u v : E, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hstep : ∀ k : ℕ, x (k + 1) = x k - L⁻¹ • g k) (hν₂ : ν₂ < 1 / 2)
    (hrel : ∀ k : ℕ, ‖g k - ∇ f (x k)‖ ≤ ν₂ * ‖g k‖)
    (hbdd : ¬ Tendsto (fun k ↦ ‖x k‖) Filter.atTop Filter.atTop) :
    Tendsto (fun k ↦ ∇ f (x k)) Filter.atTop (𝓝 0) ∧ Tendsto g Filter.atTop (𝓝 0) :=
  ((inexactGradient_convergence_dichotomy hf hL hlip hstep hν₂ hrel).resolve_left hbdd).1

/-- Every accumulation point `xBar` of a relative-error gradient descent trajectory (`ν₂ < 1 / 2`)
is a stationary point of `f`. -/
theorem isStationaryPoint_of_relError_descent_of_mapClusterPt {f : E → ℝ} {L ν₂ : ℝ} {x g : ℕ → E}
    {xBar : E} (hf : Differentiable ℝ f) (hL : 0 < L)
    (hlip : ∀ u v : E, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hstep : ∀ k : ℕ, x (k + 1) = x k - L⁻¹ • g k) (hν₂ : ν₂ < 1 / 2)
    (hrel : ∀ k : ℕ, ‖g k - ∇ f (x k)‖ ≤ ν₂ * ‖g k‖)
    (hacc : MapClusterPt xBar Filter.atTop x) : IsStationaryPoint f xBar :=
  isStationaryPoint_of_mapClusterPt_of_tendsto_gradient_zero hlip hacc
    (tendsto_gradient_zero_of_relError_descent hf hL hlip hstep hν₂ hrel
      (not_tendsto_norm_atTop_of_mapClusterPt hacc)).1

/-- Global iterate convergence `x k → xBar` under relative-error gradient descent (`ν₂ < 1 / 2`) at
any accumulation point `xBar` satisfying `HasAbsilKLAt f xBar`. -/
theorem tendsto_of_relError_descent_of_hasAbsilKLAt {f : E → ℝ} {L ν₂ : ℝ} {x g : ℕ → E}
    {xBar : E} (hf : Differentiable ℝ f) (hL : 0 < L)
    (hlip : ∀ u v : E, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hstep : ∀ k : ℕ, x (k + 1) = x k - L⁻¹ • g k) (hν₂ : ν₂ < 1 / 2)
    (hrel : ∀ k : ℕ, ‖g k - ∇ f (x k)‖ ≤ ν₂ * ‖g k‖)
    (hacc : MapClusterPt xBar Filter.atTop x) (hKL : HasAbsilKLAt f xBar) :
    Tendsto x Filter.atTop (𝓝 xBar) :=
  ((inexactGradient_convergence_dichotomy hf hL hlip hstep hν₂ hrel).resolve_left
    (not_tendsto_norm_atTop_of_mapClusterPt hacc)).2.1 xBar hacc hKL

/-- Joint R-linear convergence of iterates, function values, and gradients under relative-error
gradient descent (`ν₂ < 1 / 2`) and `HasAbsilKLPowerAt f xBar M q` with `q ∈ (0, 1 / 2]`. -/
theorem convergesRLinearlyTo_of_relError_descent_of_hasAbsilKLPowerAt {f : E → ℝ} {L ν₂ M q : ℝ}
    {x g : ℕ → E} {xBar : E} (hf : Differentiable ℝ f) (hL : 0 < L)
    (hlip : ∀ u v : E, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hstep : ∀ k : ℕ, x (k + 1) = x k - L⁻¹ • g k) (hν₂ : ν₂ < 1 / 2)
    (hrel : ∀ k : ℕ, ‖g k - ∇ f (x k)‖ ≤ ν₂ * ‖g k‖)
    (hacc : MapClusterPt xBar Filter.atTop x) (hM : 0 < M) (hq : q ∈ Set.Ioc 0 (1 / 2))
    (hKL : HasAbsilKLPowerAt f xBar M q) :
    ConvergesRLinearlyTo x xBar ∧ ConvergesRLinearlyTo (fun k ↦ f (x k)) (f xBar) ∧
      ConvergesRLinearlyTo (fun k ↦ ∇ f (x k)) 0 :=
  (((inexactGradient_convergence_dichotomy hf hL hlip hstep hν₂ hrel).resolve_left
    (not_tendsto_norm_atTop_of_mapClusterPt hacc)).2.2 xBar M q hacc hM
      ⟨hq.1, by linarith [hq.2]⟩ hKL).1 hq

/-- Joint polynomial convergence rates for iterates, function values, and gradients under
relative-error gradient descent (`ν₂ < 1 / 2`) and `HasAbsilKLPowerAt f xBar M q` with
`q ∈ (1 / 2, 1)`. -/
theorem isBigO_of_relError_descent_of_hasAbsilKLPowerAt {f : E → ℝ} {L ν₂ M q : ℝ}
    {x g : ℕ → E} {xBar : E} (hf : Differentiable ℝ f) (hL : 0 < L)
    (hlip : ∀ u v : E, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hstep : ∀ k : ℕ, x (k + 1) = x k - L⁻¹ • g k) (hν₂ : ν₂ < 1 / 2)
    (hrel : ∀ k : ℕ, ‖g k - ∇ f (x k)‖ ≤ ν₂ * ‖g k‖)
    (hacc : MapClusterPt xBar Filter.atTop x) (hM : 0 < M) (hq : q ∈ Set.Ioo (1 / 2) 1)
    (hKL : HasAbsilKLPowerAt f xBar M q) :
    ((fun k : ℕ ↦ ‖x k - xBar‖) =O[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1))))) ∧
    ((fun k : ℕ ↦ f (x k) - f xBar) =O[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-((2 - 2 * q) / (2 * q - 1))))) ∧
    ((fun k : ℕ ↦ ‖∇ f (x k)‖) =O[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1))))) :=
  (((inexactGradient_convergence_dichotomy hf hL hlip hstep hν₂ hrel).resolve_left
    (not_tendsto_norm_atTop_of_mapClusterPt hacc)).2.2 xBar M q hacc hM
      ⟨by linarith [hq.1], hq.2⟩ hKL).2 hq

/-- **Global convergence dichotomy under exact-gradient relative error (`ν₁ ∈ [0, 1 / 3)`)**: if
`x (k + 1) = x k - L⁻¹ • g k` and `‖g k - ∇ f (x k)‖ ≤ ν₁ * ‖∇ f (x k)‖` for all `k` with
`ν₁ ∈ [0, 1 / 3)`, then the full global convergence and `KL` rate conclusions hold. -/
theorem inexactGradient_convergence_of_gradRelError {f : E → ℝ} {L ν₁ : ℝ} {x g : ℕ → E}
    (hf : Differentiable ℝ f) (hL : 0 < L) (hlip : ∀ u v : E, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hstep : ∀ k : ℕ, x (k + 1) = x k - L⁻¹ • g k) (hν₁ : ν₁ ∈ Set.Ico 0 (1 / 3))
    (hrel : ∀ k : ℕ, ‖g k - ∇ f (x k)‖ ≤ ν₁ * ‖∇ f (x k)‖) :
    Tendsto (fun k ↦ ‖x k‖) Filter.atTop Filter.atTop ∨
      ((Tendsto (fun k ↦ ∇ f (x k)) Filter.atTop (𝓝 0) ∧ Tendsto g Filter.atTop (𝓝 0)) ∧
       (∀ xBar : E, MapClusterPt xBar Filter.atTop x → HasAbsilKLAt f xBar →
         Tendsto x Filter.atTop (𝓝 xBar)) ∧
       (∀ (xBar : E) (M q : ℝ), MapClusterPt xBar Filter.atTop x → 0 < M → q ∈ Set.Ioo 0 1 →
         HasAbsilKLPowerAt f xBar M q →
           (q ∈ Set.Ioc 0 (1 / 2) →
             ConvergesRLinearlyTo x xBar ∧ ConvergesRLinearlyTo (fun k ↦ f (x k)) (f xBar) ∧
             ConvergesRLinearlyTo (fun k ↦ ∇ f (x k)) 0) ∧
           (q ∈ Set.Ioo (1 / 2) 1 →
             ((fun k : ℕ ↦ ‖x k - xBar‖) =O[Filter.atTop]
               (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1))))) ∧
             ((fun k : ℕ ↦ f (x k) - f xBar) =O[Filter.atTop]
               (fun k : ℕ ↦ (k : ℝ) ^ (-((2 - 2 * q) / (2 * q - 1))))) ∧
             ((fun k : ℕ ↦ ‖∇ f (x k)‖) =O[Filter.atTop]
               (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))))))) :=
  inexactGradient_convergence_dichotomy hf hL hlip hstep
    (norm_sub_gradient_le_div_mul_norm_of_le_mul_norm_gradient hν₁ (hrel 0)).1.2 fun k ↦
    (norm_sub_gradient_le_div_mul_norm_of_le_mul_norm_gradient hν₁ (hrel k)).2

/-- **Global convergence, monotone error decay `ε_k ↓ 0`, and `KL` convergence rates for `IGD`
(`μ > 2`)**: along any `IsIGDSequence f L θ μ x g ε iSeq` with `2 < μ` for a differentiable
function `f : E → ℝ` whose gradient is `L`-Lipschitz, either `‖x k‖ → ∞`, or `ε_k ↓ 0` together
with global convergence of `∇ f (x k)` and `g k` to `0`, global iterate convergence under
`HasAbsilKLAt`, and linear/polynomial rates under `HasAbsilKLPowerAt`. -/
theorem igd_convergence_dichotomy {f : E → ℝ} {L θ μ : ℝ} {x g : ℕ → E} {ε : ℕ → ℝ}
    {iSeq : ℕ → ℕ} (hf : Differentiable ℝ f)
    (hlip : ∀ u v : E, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (higd : IsIGDSequence f L θ μ x g ε iSeq) (hμ : 2 < μ) :
    Tendsto (fun k ↦ ‖x k‖) Filter.atTop Filter.atTop ∨
      ((Antitone ε ∧ Tendsto ε Filter.atTop (𝓝 0)) ∧
       (Tendsto (fun k ↦ ∇ f (x k)) Filter.atTop (𝓝 0) ∧ Tendsto g Filter.atTop (𝓝 0)) ∧
       (∀ xBar : E, MapClusterPt xBar Filter.atTop x → HasAbsilKLAt f xBar →
         Tendsto x Filter.atTop (𝓝 xBar)) ∧
       (∀ (xBar : E) (M q : ℝ), MapClusterPt xBar Filter.atTop x → 0 < M → q ∈ Set.Ioo 0 1 →
         HasAbsilKLPowerAt f xBar M q →
           (q ∈ Set.Ioc 0 (1 / 2) →
             ConvergesRLinearlyTo x xBar ∧ ConvergesRLinearlyTo (fun k ↦ f (x k)) (f xBar) ∧
             ConvergesRLinearlyTo (fun k ↦ ∇ f (x k)) 0) ∧
           (q ∈ Set.Ioo (1 / 2) 1 →
             ((fun k : ℕ ↦ ‖x k - xBar‖) =O[Filter.atTop]
               (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1))))) ∧
             ((fun k : ℕ ↦ f (x k) - f xBar) =O[Filter.atTop]
               (fun k : ℕ ↦ (k : ℝ) ^ (-((2 - 2 * q) / (2 * q - 1))))) ∧
             ((fun k : ℕ ↦ ‖∇ f (x k)‖) =O[Filter.atTop]
               (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))))))) := by
  have hμ_pos : 0 < μ := by linarith
  have hν₂ : μ⁻¹ < 1 / 2 := one_div (2 : ℝ) ▸ inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hμ
  rcases inexactGradient_convergence_dichotomy hf higd.1 hlip (fun k ↦ (higd.2.2.2 k).2.1) hν₂
      higd.norm_sub_gradient_le_inv_mul_norm.2 with
    hdiv | ⟨⟨hgrad_zero, hg_zero⟩, hkl_conv, hkl_rates⟩
  · exact Or.inl hdiv
  · right
    have hg_norm_zero : Tendsto (fun k ↦ ‖g k‖) atTop (𝓝 0) := by simpa using hg_zero.norm
    have hε_succ_zero : Tendsto (fun k ↦ ε (k + 1)) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ higd.error_nonneg (k + 1))
        (fun k ↦ ((lt_inv_mul_iff₀ hμ_pos).2 (higd.mul_error_succ_lt_norm k)).le)
        (by simpa using hg_norm_zero.const_mul μ⁻¹)
    exact ⟨⟨higd.antitone_error, (tendsto_add_atTop_iff_nat 1).1 hε_succ_zero⟩,
      ⟨hgrad_zero, hg_zero⟩, hkl_conv, hkl_rates⟩

/-- Along an `IsIGDSequence` with `2 < μ` that does not diverge in norm (`¬ (‖x k‖ → ∞)`),
`ε_k ↓ 0`, `∇ f (x k) → 0`, and `g k → 0`. -/
theorem igd_tendsto_error_and_gradient_zero {f : E → ℝ} {L θ μ : ℝ} {x g : ℕ → E} {ε : ℕ → ℝ}
    {iSeq : ℕ → ℕ} (hf : Differentiable ℝ f)
    (hlip : ∀ u v : E, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (higd : IsIGDSequence f L θ μ x g ε iSeq) (hμ : 2 < μ)
    (hbdd : ¬ Tendsto (fun k ↦ ‖x k‖) Filter.atTop Filter.atTop) :
    Antitone ε ∧ Tendsto ε Filter.atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∇ f (x k)) Filter.atTop (𝓝 0) ∧ Tendsto g Filter.atTop (𝓝 0) := by
  obtain ⟨⟨hanti, hε⟩, ⟨hgrad, hg⟩, _, _⟩ :=
    (igd_convergence_dichotomy hf hlip higd hμ).resolve_left hbdd
  exact ⟨hanti, hε, hgrad, hg⟩

/-- Every accumulation point `xBar` of an `IsIGDSequence` with `2 < μ` is a stationary point of
`f`, and forces `ε_k ↓ 0` and `g k → 0`. -/
theorem igd_isStationaryPoint_of_mapClusterPt {f : E → ℝ} {L θ μ : ℝ} {x g : ℕ → E} {ε : ℕ → ℝ}
    {iSeq : ℕ → ℕ} {xBar : E} (hf : Differentiable ℝ f)
    (hlip : ∀ u v : E, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (higd : IsIGDSequence f L θ μ x g ε iSeq) (hμ : 2 < μ)
    (hacc : MapClusterPt xBar Filter.atTop x) :
    IsStationaryPoint f xBar ∧ Antitone ε ∧ Tendsto ε Filter.atTop (𝓝 0) ∧
      Tendsto g Filter.atTop (𝓝 0) := by
  obtain ⟨hanti, hε, hgrad, hg⟩ :=
    igd_tendsto_error_and_gradient_zero hf hlip higd hμ
      (not_tendsto_norm_atTop_of_mapClusterPt hacc)
  exact ⟨isStationaryPoint_of_mapClusterPt_of_tendsto_gradient_zero hlip hacc hgrad, hanti, hε, hg⟩

/-- Global iterate convergence `x k → xBar` for `IGD` (`2 < μ`) at any accumulation point `xBar`
satisfying `HasAbsilKLAt f xBar`. -/
theorem igd_tendsto_of_hasAbsilKLAt {f : E → ℝ} {L θ μ : ℝ} {x g : ℕ → E} {ε : ℕ → ℝ}
    {iSeq : ℕ → ℕ} {xBar : E} (hf : Differentiable ℝ f)
    (hlip : ∀ u v : E, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (higd : IsIGDSequence f L θ μ x g ε iSeq) (hμ : 2 < μ)
    (hacc : MapClusterPt xBar Filter.atTop x) (hKL : HasAbsilKLAt f xBar) :
    Tendsto x Filter.atTop (𝓝 xBar) :=
  ((igd_convergence_dichotomy hf hlip higd hμ).resolve_left
    (not_tendsto_norm_atTop_of_mapClusterPt hacc)).2.2.1 xBar hacc hKL

/-- Linear and polynomial convergence rates of iterates, objective values, and gradients for `IGD`
(`2 < μ`) at any accumulation point `xBar` satisfying `HasAbsilKLPowerAt f xBar M q` (`0 < M`,
`q ∈ (0, 1)`). -/
theorem igd_rates_of_hasAbsilKLPowerAt {f : E → ℝ} {L θ μ M q : ℝ} {x g : ℕ → E} {ε : ℕ → ℝ}
    {iSeq : ℕ → ℕ} {xBar : E} (hf : Differentiable ℝ f)
    (hlip : ∀ u v : E, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (higd : IsIGDSequence f L θ μ x g ε iSeq) (hμ : 2 < μ)
    (hacc : MapClusterPt xBar Filter.atTop x) (hM : 0 < M) (hq : q ∈ Set.Ioo 0 1)
    (hKL : HasAbsilKLPowerAt f xBar M q) :
    (q ∈ Set.Ioc 0 (1 / 2) →
      ConvergesRLinearlyTo x xBar ∧ ConvergesRLinearlyTo (fun k ↦ f (x k)) (f xBar) ∧
      ConvergesRLinearlyTo (fun k ↦ ∇ f (x k)) 0) ∧
    (q ∈ Set.Ioo (1 / 2) 1 →
      ((fun k : ℕ ↦ ‖x k - xBar‖) =O[Filter.atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1))))) ∧
      ((fun k : ℕ ↦ f (x k) - f xBar) =O[Filter.atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-((2 - 2 * q) / (2 * q - 1))))) ∧
      ((fun k : ℕ ↦ ‖∇ f (x k)‖) =O[Filter.atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))))) :=
  ((igd_convergence_dichotomy hf hlip higd hμ).resolve_left
    (not_tendsto_norm_atTop_of_mapClusterPt hacc)).2.2.2 xBar M q hacc hM hq hKL

end ConvergenceAnalysis

/-! ### Non-vacuity benchmark on `EuclideanSpace ℝ (Fin 2)` via `forwardFiniteDiff` -/

section Benchmark

/-- Concrete non-vacuity benchmark on `EuclideanSpace ℝ (Fin 2)`: driving `igdState` constructively
with the forward finite-difference oracle `approx y δ = forwardFiniteDiff f δ y` on the quadratic
objective `f(y) = ‖y‖ ^ 2 / 2` (`L = 2`, `θ = 1 / 2`, `μ = 4 > 2`, `x₀ = (1, 0)`, `ε₀ = 1`)
produces a genuine `IsIGDSequence` whose iterates never hit `0`, whose error tolerances satisfy
`ε_k ↓ 0`, and whose iterates, function values, and gradients converge R-linearly to `0`. -/
theorem exists_euclidean_igd_forwardFiniteDiff_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x g : ℕ → EuclideanSpace ℝ (Fin 2)) (ε : ℕ → ℝ) (iSeq : ℕ → ℕ),
      Differentiable ℝ f ∧
      (∀ u v, ‖∇ f u - ∇ f v‖ ≤ (2 : ℝ) * ‖u - v‖) ∧
      IsIGDSequence f 2 (1 / 2) 4 x g ε iSeq ∧
      (∀ k, g k = forwardFiniteDiff f ((1 / 2 : ℝ) ^ iSeq k * ε k) (x k)) ∧
      (∀ k, ¬ IsStationaryPoint f (x k)) ∧
      Antitone ε ∧ Tendsto ε Filter.atTop (𝓝 0) ∧
      Tendsto g Filter.atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∇ f (x k)) Filter.atTop (𝓝 0) ∧
      ConvergesRLinearlyTo x 0 ∧
      ConvergesRLinearlyTo (fun k ↦ f (x k)) (f 0) ∧
      ConvergesRLinearlyTo (fun k ↦ ∇ f (x k)) 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hgrad_at : ∀ y : EuclideanSpace ℝ (Fin 2), HasGradientAt f y y := fun y ↦ by
    rw [hasGradientAt_iff_hasFDerivAt,
      show InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) y = innerSL ℝ y by ext w; simp]
    exact TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt y
  have hf_diff : Differentiable ℝ f := fun y ↦ (hgrad_at y).differentiableAt
  have hgrad_eq : ∀ y : EuclideanSpace ℝ (Fin 2), ∇ f y = y := fun y ↦ (hgrad_at y).gradient
  have hlip1 : ∀ u v : EuclideanSpace ℝ (Fin 2), ‖∇ f u - ∇ f v‖ ≤ (1 : ℝ) * ‖u - v‖ :=
    fun u v ↦ by simp [hgrad_eq]
  have hlip2 : ∀ u v : EuclideanSpace ℝ (Fin 2), ‖∇ f u - ∇ f v‖ ≤ (2 : ℝ) * ‖u - v‖ :=
    fun u v ↦ by rw [hgrad_eq, hgrad_eq]; linarith [norm_nonneg (u - v)]
  have hsqrt2_le : Real.sqrt (2 : ℕ) ≤ 2 := by
    rw [Nat.cast_ofNat, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have happrox : ∀ y : EuclideanSpace ℝ (Fin 2), ∀ δ > 0,
      ‖forwardFiniteDiff f δ y - ∇ f y‖ ≤ δ := fun y δ hδ ↦
    (norm_forwardFiniteDiff_sub_gradient_le hf_diff hlip1 hδ y).trans
      ((by rw [one_mul]; gcongr : 1 * Real.sqrt (2 : ℕ) * δ / 2 ≤ 2 * δ / 2).trans_eq
        (mul_div_cancel_left₀ δ two_ne_zero))
  have hstep_bounds : ∀ {x_k g_k : EuclideanSpace ℝ (Fin 2)} {ε_k : ℝ} {i_k : ℕ},
      IsIGDStepAccept f (1 / 2) 4 ε_k x_k g_k i_k →
        (1 / 3 : ℝ) * ‖x_k‖ ≤ ‖x_k - (2 : ℝ)⁻¹ • g_k‖ ∧
          ‖x_k - (2 : ℝ)⁻¹ • g_k‖ ≤ (2 / 3 : ℝ) * ‖x_k‖ := by
    intro x_k g_k ε_k i_k hacc
    have h1 : ‖g_k - x_k‖ ≤ (1 / 2 : ℝ) ^ i_k * ε_k := by simpa [hgrad_eq] using hacc.1
    have htri_g : ‖g_k‖ ≤ ‖x_k‖ + ‖g_k - x_k‖ := by
      simpa only [add_sub_cancel] using norm_add_le x_k (g_k - x_k)
    have herr : ‖g_k - x_k‖ ≤ (1 / 3 : ℝ) * ‖x_k‖ := by linarith [hacc.2]
    have hrew : x_k - (2 : ℝ)⁻¹ • g_k = (1 / 2 : ℝ) • x_k + (1 / 2 : ℝ) • (x_k - g_k) := by module
    have hlow : (1 / 3 : ℝ) * ‖x_k‖ ≤ ‖x_k - (2 : ℝ)⁻¹ • g_k‖ := by
      have htri : ‖(1 / 2 : ℝ) • x_k‖ ≤
          ‖x_k - (2 : ℝ)⁻¹ • g_k‖ + ‖(1 / 2 : ℝ) • (g_k - x_k)‖ := by
        rw [show (1 / 2 : ℝ) • x_k =
          (x_k - (2 : ℝ)⁻¹ • g_k) + (1 / 2 : ℝ) • (g_k - x_k) by module]
        exact norm_add_le _ _
      simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
      linarith
    have hupp : ‖x_k - (2 : ℝ)⁻¹ • g_k‖ ≤ (2 / 3 : ℝ) * ‖x_k‖ := by
      rw [hrew]; refine (norm_add_le _ _).trans ?_
      simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        norm_sub_rev x_k g_k]
      linarith
    exact ⟨hlow, hupp⟩
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
  have hx₀_stat : ¬ IsStationaryPoint f x₀ := by
    rw [isStationaryPoint_iff, hgrad_eq]; exact norm_ne_zero_iff.1 (by simp [hx₀_norm])
  obtain ⟨x, g, ε, iSeq, hx0, _, hg_eq, higd⟩ :=
    exists_isIGDSequence_of_step_invariant (f := f) (θ := 1 / 2)
      (approx := fun y δ ↦ forwardFiniteDiff f δ y)
      (by norm_num : (0 : ℝ) < 2) ⟨by norm_num, by norm_num⟩ (by norm_num : (1 : ℝ) < 4)
      zero_lt_one happrox hx₀_stat (fun {x_k _ _ _} hacc ↦ by
        have hpos : 0 < ‖x_k‖ := norm_pos_iff.2
          (by simpa [isStationaryPoint_iff, hgrad_eq] using
            not_isStationaryPoint_of_isIGDStepAccept (by norm_num) hacc)
        rw [isStationaryPoint_iff, hgrad_eq]
        exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hstep_bounds hacc).1))
  have hx_decay : ∀ k : ℕ, ‖x k‖ ≤ (2 / 3 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => simp [hx0, hx₀_norm]
    | succ k ih =>
      rw [(higd.2.2.2 k).2.1]
      exact ((hstep_bounds (higd.2.2.2 k).1).2.trans
        (mul_le_mul_of_nonneg_left ih (by norm_num))).trans_eq (pow_succ' _ _).symm
  have hx_tendsto : Tendsto x Filter.atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ by simp) (fun k ↦ by simpa using hx_decay k)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hacc : MapClusterPt 0 Filter.atTop x := hx_tendsto.mapClusterPt
  have hpow : HasAbsilKLPowerAt f 0 1 (1 / 2) := by
    rw [hasAbsilKLPowerAt_iff_exists_nhds zero_lt_one ⟨by norm_num, by norm_num⟩]
    refine ⟨1, zero_lt_one, Set.univ, Filter.univ_mem, fun y _ _ _ ↦ ?_⟩
    rw [hgrad_eq, one_mul, ← Real.sqrt_eq_rpow]
    dsimp [f]; simp only [norm_zero, zero_pow two_ne_zero, zero_div, sub_zero]
    exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖] : ‖y‖ ^ 2 / 2 ≤ ‖y‖ ^ 2)).trans_eq
      (Real.sqrt_sq (norm_nonneg y))
  obtain ⟨hanti, hε_zero, hgrad_zero, hg_zero⟩ :=
    igd_tendsto_error_and_gradient_zero hf_diff hlip2 higd (by norm_num)
      (not_tendsto_norm_atTop_of_mapClusterPt hacc)
  obtain ⟨hx_lin, hf_lin, hgrad_lin⟩ :=
    (igd_rates_of_hasAbsilKLPowerAt hf_diff hlip2 higd (by norm_num) hacc zero_lt_one
      ⟨by norm_num, by norm_num⟩ hpow).1 ⟨by norm_num, le_rfl⟩
  exact ⟨f, x, g, ε, iSeq, hf_diff, hlip2, higd, hg_eq, higd.not_isStationaryPoint, hanti,
    hε_zero, hg_zero, hgrad_zero, hx_lin, hf_lin, hgrad_lin⟩

end Benchmark

end Papers.arxiv_2303_08785

end
