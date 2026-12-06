module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang,
"Alternating Subgradient Methods for Convex-Concave Saddle-Point Problems",
arXiv:2305.15653 (v1), https://arxiv.org/abs/2305.15653.
Original paper copyright (c) 2023 Hui Ouyang, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Optimization.Minimax.SaddleSubdiff

import PaperLib.Optimization.TrustRegion.ProjectedGradient
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Papers.arxiv_2305_15653.Preliminaries

/-!
# Alternating Subgradient Algorithm, Key Inequalities, and Weighted Function Convergence

Lean 4 formalization (under standard Lean axioms) of Section 3,
Algorithm, Lemma 3.1, Lemma 3.2, and Theorem 3.1 of Hui Ouyang,
*Alternating Subgradient Methods for Convex-Concave Saddle-Point Problems*
(`ccspp_subgradient.tex`, `arXiv:2305.15653v1`).

## Main declarations

- **Alternating subgradient trajectory and weighted ergodic averages**:
  `Papers.arxiv_2305_15653.IsAsmTraj`,
  `Papers.arxiv_2305_15653.asmStepSum`,
  `Papers.arxiv_2305_15653.asmWeight`,
  `Papers.arxiv_2305_15653.asmWeightedAvgX`,
  `Papers.arxiv_2305_15653.asmWeightedAvgY`,
  `Papers.arxiv_2305_15653.IsAsmTraj.mem_left`,
  `Papers.arxiv_2305_15653.IsAsmTraj.mem_right`,
  `Papers.arxiv_2305_15653.asmWeightedAvgX_mem`,
  `Papers.arxiv_2305_15653.asmWeightedAvgY_mem`.
- **Lemma 3.1**:
  `Papers.arxiv_2305_15653.asm_one_step_x_le`,
  `Papers.arxiv_2305_15653.asm_one_step_y_le`,
  `Papers.arxiv_2305_15653.asm_one_step_bounds`,
  `Papers.arxiv_2305_15653.asm_weighted_sum_x_le`,
  `Papers.arxiv_2305_15653.asm_weighted_sum_y_le`,
  `Papers.arxiv_2305_15653.asm_weighted_sum_bounds`.
- **Lemma 3.2**:
  `Papers.arxiv_2305_15653.asm_avg_eval_sub_weighted_sum_bounds`,
  `Papers.arxiv_2305_15653.asm_avg_eval_sub_weighted_sum_bounds_simple`,
  `Papers.arxiv_2305_15653.asm_weighted_sum_sub_saddle_bounds`,
  `Papers.arxiv_2305_15653.asm_weighted_sum_sub_saddle_bounds_simple`,
  `Papers.arxiv_2305_15653.asm_avg_eval_sub_saddle_bounds`.
- **Theorem 3.1**:
  `Papers.arxiv_2305_15653.abs_asm_weighted_sum_sub_saddle_le`,
  `Papers.arxiv_2305_15653.asm_weighted_sum_tendsto`.

## Source correspondence

Anchored to `ccspp_subgradient.tex` (`arXiv:2305.15653v1`):
- Subsection 3.1: `IsAsmTraj`.
- Subsection 3.2 definitions (`ccspp_subgradient.tex:679-683`): `asmStepSum`, `asmWeight`,
  `asmWeightedAvgX`, `asmWeightedAvgY`.
- Lemma 3.1:
  `asm_one_step_bounds`, `asm_weighted_sum_bounds`.
- Lemma 3.2:
  `asm_avg_eval_sub_weighted_sum_bounds`, `asm_weighted_sum_sub_saddle_bounds`,
  `asm_avg_eval_sub_saddle_bounds`.
- Theorem 3.1: `abs_asm_weighted_sum_sub_saddle_le`,
  `asm_weighted_sum_tendsto`.
-/

public section

open Set BigOperators Filter Optimization
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2305_15653

section AlternatingSubgradientMethod

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-! ### 1. Alternating subgradient trajectory and weighted ergodic averages -/

/-- Trajectory predicate for the alternating subgradient method on
`X × Y` with step sizes `t : ℕ → ℝ`, primal iterates `x : ℕ → H₁` with partial subgradients
`g k ∈ ∂_X f(·, y k)(x k)`, and dual iterates `y : ℕ → H₂` with partial subgradients
`h k ∈ ∂_Y (-f(x k, ·))(y k)`. -/
@[nolint defsWithUnderscore]
def IsAsmTraj (X : Set H₁) (Y : Set H₂) (f : H₁ → H₂ → ℝ)
    (t : ℕ → ℝ) (x g : ℕ → H₁) (y h : ℕ → H₂) : Prop :=
  x 0 ∈ X ∧ y 0 ∈ Y ∧
    (∀ k : ℕ, g k ∈ subdiffOn X (fun x' ↦ f x' (y k)) (x k)) ∧
    (∀ k : ℕ, h k ∈ subdiffOn Y (fun y' ↦ -f (x k) y') (y k)) ∧
    (∀ k : ℕ, x (k + 1) = metricProj X (x k - t k • g k)) ∧
    (∀ k : ℕ, y (k + 1) = metricProj Y (y k - t k • h k))

/-- Definitional unfolding of `IsAsmTraj`. -/
theorem isAsmTraj_def (X : Set H₁) (Y : Set H₂) (f : H₁ → H₂ → ℝ)
    (t : ℕ → ℝ) (x g : ℕ → H₁) (y h : ℕ → H₂) :
    IsAsmTraj X Y f t x g y h =
      (x 0 ∈ X ∧ y 0 ∈ Y ∧
        (∀ k : ℕ, g k ∈ subdiffOn X (fun x' ↦ f x' (y k)) (x k)) ∧
        (∀ k : ℕ, h k ∈ subdiffOn Y (fun y' ↦ -f (x k) y') (y k)) ∧
        (∀ k : ℕ, x (k + 1) = metricProj X (x k - t k • g k)) ∧
        (∀ k : ℕ, y (k + 1) = metricProj Y (y k - t k • h k))) := by rfl

/-- Characterization of `IsAsmTraj`. -/
theorem isAsmTraj_iff {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂} :
    IsAsmTraj X Y f t x g y h ↔
      x 0 ∈ X ∧ y 0 ∈ Y ∧
        (∀ k : ℕ, g k ∈ subdiffOn X (fun x' ↦ f x' (y k)) (x k)) ∧
        (∀ k : ℕ, h k ∈ subdiffOn Y (fun y' ↦ -f (x k) y') (y k)) ∧
        (∀ k : ℕ, x (k + 1) = metricProj X (x k - t k • g k)) ∧
        (∀ k : ℕ, y (k + 1) = metricProj Y (y k - t k • h k)) := by exact Iff.rfl

/-- Every primal iterate `x k` of an `IsAsmTraj` on closed convex `X` lies in `X`. -/
theorem IsAsmTraj.mem_left {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (htraj : IsAsmTraj X Y f t x g y h) (k : ℕ) : x k ∈ X := by
  induction k with
  | zero => exact htraj.1
  | succ k _ =>
    rw [htraj.2.2.2.2.1 k]
    exact metricProj_mem ⟨x 0, htraj.1⟩ hX_closed hX_conv _

/-- Every dual iterate `y k` of an `IsAsmTraj` on closed convex `Y` lies in `Y`. -/
theorem IsAsmTraj.mem_right {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂}
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (htraj : IsAsmTraj X Y f t x g y h) (k : ℕ) : y k ∈ Y := by
  induction k with
  | zero => exact htraj.2.1
  | succ k _ =>
    rw [htraj.2.2.2.2.2 k]
    exact metricProj_mem ⟨y 0, htraj.2.1⟩ hY_closed hY_conv _

/-- Cumulative step-size sum `asmStepSum t k = ∑ j ∈ Finset.range (k + 1), t j`. -/
@[nolint defsWithUnderscore]
def asmStepSum (t : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), t j

/-- Definitional unfolding of `asmStepSum`. -/
theorem asmStepSum_def (t : ℕ → ℝ) (k : ℕ) :
    asmStepSum t k = ∑ j ∈ Finset.range (k + 1), t j := by rfl

/-- Normalized step-size weight `asmWeight t k i = t i / asmStepSum t k`. -/
@[nolint defsWithUnderscore]
noncomputable def asmWeight (t : ℕ → ℝ) (k i : ℕ) : ℝ := t i / asmStepSum t k

/-- Definitional unfolding of `asmWeight`. -/
theorem asmWeight_def (t : ℕ → ℝ) (k i : ℕ) :
    asmWeight t k i = t i / asmStepSum t k := by rfl

omit [CompleteSpace H₁] in
/-- Weighted ergodic primal average `x̂_k = ∑_{i=0}^k (t_i / ∑_{j=0}^k t_j) • x_i`. -/
@[nolint defsWithUnderscore]
noncomputable def asmWeightedAvgX (t : ℕ → ℝ) (x : ℕ → H₁) (k : ℕ) : H₁ :=
  ∑ i ∈ Finset.range (k + 1), asmWeight t k i • x i

omit [CompleteSpace H₁] in
/-- Definitional unfolding of `asmWeightedAvgX`. -/
theorem asmWeightedAvgX_def (t : ℕ → ℝ) (x : ℕ → H₁) (k : ℕ) :
    asmWeightedAvgX t x k = ∑ i ∈ Finset.range (k + 1), asmWeight t k i • x i := by rfl

omit [CompleteSpace H₂] in
/-- Weighted ergodic dual average `ŷ_k = ∑_{i=0}^k (t_i / ∑_{j=0}^k t_j) • y_i`. -/
@[nolint defsWithUnderscore]
noncomputable def asmWeightedAvgY (t : ℕ → ℝ) (y : ℕ → H₂) (k : ℕ) : H₂ :=
  ∑ i ∈ Finset.range (k + 1), asmWeight t k i • y i

omit [CompleteSpace H₂] in
/-- Definitional unfolding of `asmWeightedAvgY`. -/
theorem asmWeightedAvgY_def (t : ℕ → ℝ) (y : ℕ → H₂) (k : ℕ) :
    asmWeightedAvgY t y k = ∑ i ∈ Finset.range (k + 1), asmWeight t k i • y i := by rfl

/-- Positivity of `asmStepSum t k` when `0 < t 0` and `0 ≤ t j` for all `j`. -/
theorem asmStepSum_pos {t : ℕ → ℝ} (ht0 : 0 < t 0) (ht_nonneg : ∀ j : ℕ, 0 ≤ t j) (k : ℕ) :
    0 < asmStepSum t k := by
  rw [asmStepSum_def, Finset.sum_range_succ']
  linarith [Finset.sum_nonneg (s := Finset.range k) fun j _ ↦ ht_nonneg (j + 1)]

/-- Nonnegativity of `asmWeight t k i` when `0 < t 0` and `0 ≤ t j` for all `j`. -/
theorem asmWeight_nonneg {t : ℕ → ℝ} (ht0 : 0 < t 0) (ht_nonneg : ∀ j : ℕ, 0 ≤ t j)
    (k i : ℕ) : 0 ≤ asmWeight t k i :=
  div_nonneg (ht_nonneg i) (asmStepSum_pos ht0 ht_nonneg k).le

/-- The normalized weights `asmWeight t k i` over `i ∈ Finset.range (k + 1)` sum to `1`. -/
theorem sum_asmWeight_eq_one {t : ℕ → ℝ} (ht0 : 0 < t 0) (ht_nonneg : ∀ j : ℕ, 0 ≤ t j)
    (k : ℕ) : ∑ i ∈ Finset.range (k + 1), asmWeight t k i = 1 := by
  simp only [asmWeight_def, div_eq_mul_inv, ← Finset.sum_mul, ← asmStepSum_def]
  exact mul_inv_cancel₀ (asmStepSum_pos ht0 ht_nonneg k).ne'

/-- By convexity of `X`, `asmWeightedAvgX t x k` lies in `X` for every `k : ℕ`. -/
theorem asmWeightedAvgX_mem {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (ht0 : 0 < t 0) (ht_nonneg : ∀ j : ℕ, 0 ≤ t j)
    (htraj : IsAsmTraj X Y f t x g y h) (k : ℕ) : asmWeightedAvgX t x k ∈ X :=
  hX_conv.sum_mem (fun i _ ↦ asmWeight_nonneg ht0 ht_nonneg k i)
    (sum_asmWeight_eq_one ht0 ht_nonneg k) (fun i _ ↦ htraj.mem_left hX_closed hX_conv i)

/-- By convexity of `Y`, `asmWeightedAvgY t y k` lies in `Y` for every `k : ℕ`. -/
theorem asmWeightedAvgY_mem {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂}
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (ht0 : 0 < t 0) (ht_nonneg : ∀ j : ℕ, 0 ≤ t j)
    (htraj : IsAsmTraj X Y f t x g y h) (k : ℕ) : asmWeightedAvgY t y k ∈ Y :=
  hY_conv.sum_mem (fun i _ ↦ asmWeight_nonneg ht0 ht_nonneg k i)
    (sum_asmWeight_eq_one ht0 ht_nonneg k) (fun i _ ↦ htraj.mem_right hY_closed hY_conv i)

/-! ### 2. Lemma 3.1: One-step and weighted-sum subgradient inequalities -/

/-- One-step primal subgradient inequality: for any `x' ∈ X`,
`t k * (f (x k) (y k) - f x' (y k)) ≤ (1 / 2) * (‖x k - x'‖ ^ 2 - ‖x (k + 1) - x'‖ ^ 2) +
(1 / 2) * (t k) ^ 2 * ‖g k‖ ^ 2`. -/
theorem asm_one_step_x_le {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (ht_nonneg : ∀ j : ℕ, 0 ≤ t j) (htraj : IsAsmTraj X Y f t x g y h)
    {x' : H₁} (hx' : x' ∈ X) (k : ℕ) :
    t k * (f (x k) (y k) - f x' (y k)) ≤
      (1 / 2) * (‖x k - x'‖ ^ 2 - ‖x (k + 1) - x'‖ ^ 2) + (1 / 2) * (t k) ^ 2 * ‖g k‖ ^ 2 := by
  have hxk : x k ∈ X := htraj.mem_left hX_closed hX_conv k
  have hsub : f (x k) (y k) + ⟪g k, x' - x k⟫_ℝ ≤ f x' (y k) :=
    (mem_subdiffOn_iff hxk).mp (htraj.2.2.1 k) x' hx'
  have hinner : -⟪g k, x k - x'⟫_ℝ ≤ f x' (y k) - f (x k) (y k) := by
    have hneg : x' - x k = -(x k - x') := by abel
    rw [hneg, inner_neg_right] at hsub
    linarith
  have hproj_norm : ‖x (k + 1) - x'‖ ≤ ‖x k - t k • g k - x'‖ := by
    rw [htraj.2.2.2.2.1 k]
    conv_lhs => rw [← metricProj_eq_self hx']
    simpa [dist_eq_norm] using (lipschitzWith_one_metricProj X).dist_le_mul (x k - t k • g k) x'
  have hsq_le : ‖x (k + 1) - x'‖ ^ 2 ≤ ‖x k - t k • g k - x'‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hproj_norm 2
  have hexp : ‖x k - t k • g k - x'‖ ^ 2 =
      ‖x k - x'‖ ^ 2 - 2 * t k * ⟪g k, x k - x'⟫_ℝ + (t k) ^ 2 * ‖g k‖ ^ 2 := by
    have hrearr : x k - t k • g k - x' = (x k - x') - t k • g k := by abel
    rw [hrearr, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x k - x') (g k),
      norm_smul, Real.norm_of_nonneg (ht_nonneg k)]
    ring
  have hmul : 2 * t k * (-⟪g k, x k - x'⟫_ℝ) ≤ 2 * t k * (f x' (y k) - f (x k) (y k)) :=
    mul_le_mul_of_nonneg_left hinner (by linarith [ht_nonneg k])
  linarith

/-- One-step dual subgradient inequality: for any `y' ∈ Y`,
`t k * (f (x k) y' - f (x k) (y k)) ≤ (1 / 2) * (‖y k - y'‖ ^ 2 - ‖y (k + 1) - y'‖ ^ 2) +
(1 / 2) * (t k) ^ 2 * ‖h k‖ ^ 2`. -/
theorem asm_one_step_y_le {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂}
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (ht_nonneg : ∀ j : ℕ, 0 ≤ t j) (htraj : IsAsmTraj X Y f t x g y h)
    {y' : H₂} (hy' : y' ∈ Y) (k : ℕ) :
    t k * (f (x k) y' - f (x k) (y k)) ≤
      (1 / 2) * (‖y k - y'‖ ^ 2 - ‖y (k + 1) - y'‖ ^ 2) + (1 / 2) * (t k) ^ 2 * ‖h k‖ ^ 2 := by
  have hyk : y k ∈ Y := htraj.mem_right hY_closed hY_conv k
  have hsub : -f (x k) (y k) + ⟪h k, y' - y k⟫_ℝ ≤ -f (x k) y' :=
    (mem_subdiffOn_iff hyk).mp (htraj.2.2.2.1 k) y' hy'
  have hinner : -⟪h k, y k - y'⟫_ℝ ≤ f (x k) (y k) - f (x k) y' := by
    have hneg : y' - y k = -(y k - y') := by abel
    rw [hneg, inner_neg_right] at hsub
    linarith
  have hproj_norm : ‖y (k + 1) - y'‖ ≤ ‖y k - t k • h k - y'‖ := by
    rw [htraj.2.2.2.2.2 k]
    conv_lhs => rw [← metricProj_eq_self hy']
    simpa [dist_eq_norm] using (lipschitzWith_one_metricProj Y).dist_le_mul (y k - t k • h k) y'
  have hsq_le : ‖y (k + 1) - y'‖ ^ 2 ≤ ‖y k - t k • h k - y'‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hproj_norm 2
  have hexp : ‖y k - t k • h k - y'‖ ^ 2 =
      ‖y k - y'‖ ^ 2 - 2 * t k * ⟪h k, y k - y'⟫_ℝ + (t k) ^ 2 * ‖h k‖ ^ 2 := by
    have hrearr : y k - t k • h k - y' = (y k - y') - t k • h k := by abel
    rw [hrearr, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (y k - y') (h k),
      norm_smul, Real.norm_of_nonneg (ht_nonneg k)]
    ring
  have hmul : 2 * t k * (-⟪h k, y k - y'⟫_ℝ) ≤ 2 * t k * (f (x k) (y k) - f (x k) y') :=
    mul_le_mul_of_nonneg_left hinner (by linarith [ht_nonneg k])
  linarith

/-- Combined one-step subgradient bounds. -/
theorem asm_one_step_bounds {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (ht_nonneg : ∀ j : ℕ, 0 ≤ t j) (htraj : IsAsmTraj X Y f t x g y h)
    {x' : H₁} (hx' : x' ∈ X) {y' : H₂} (hy' : y' ∈ Y) (k : ℕ) :
    t k * (f (x k) (y k) - f x' (y k)) ≤
        (1 / 2) * (‖x k - x'‖ ^ 2 - ‖x (k + 1) - x'‖ ^ 2) + (1 / 2) * (t k) ^ 2 * ‖g k‖ ^ 2 ∧
      t k * (f (x k) y' - f (x k) (y k)) ≤
        (1 / 2) * (‖y k - y'‖ ^ 2 - ‖y (k + 1) - y'‖ ^ 2) + (1 / 2) * (t k) ^ 2 * ‖h k‖ ^ 2 :=
  ⟨asm_one_step_x_le hX_closed hX_conv ht_nonneg htraj hx' k,
   asm_one_step_y_le hY_closed hY_conv ht_nonneg htraj hy' k⟩

/-- Weighted-sum primal bound: when `y ↦ f x' y` is concave on `Y`,
`∑_{i=0}^k w_{k,i} f(x_i, y_i) - f(x', ŷ_k) ≤ (‖x_0 - x'‖^2 - ‖x_{k+1} - x'‖^2) / (2 ∑_{j=0}^k t_j)
+ (∑_{i=0}^k t_i^2 ‖g_i‖^2) / (2 ∑_{j=0}^k t_j)`. -/
theorem asm_weighted_sum_x_le {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hconcave : ∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ f x' y'))
    (ht0 : 0 < t 0) (ht_nonneg : ∀ j : ℕ, 0 ≤ t j) (htraj : IsAsmTraj X Y f t x g y h)
    {x' : H₁} (hx' : x' ∈ X) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) (y i)) -
        f x' (asmWeightedAvgY t y k) ≤
      (‖x 0 - x'‖ ^ 2 - ‖x (k + 1) - x'‖ ^ 2) / (2 * asmStepSum t k) +
        (∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖g i‖ ^ 2) / (2 * asmStepSum t k) := by
  have hS_pos : 0 < asmStepSum t k := asmStepSum_pos ht0 ht_nonneg k
  have hjensen : ∑ i ∈ Finset.range (k + 1), asmWeight t k i * f x' (y i) ≤
      f x' (asmWeightedAvgY t y k) := by
    have hconv_neg : ConvexOn ℝ Y (fun y' ↦ -f x' y') := (hconcave x' hx').neg
    have hmap := hconv_neg.map_sum_le (fun i _ ↦ asmWeight_nonneg ht0 ht_nonneg k i)
      (sum_asmWeight_eq_one ht0 ht_nonneg k) (fun i _ ↦ htraj.mem_right hY_closed hY_conv i)
    simp only [smul_eq_mul, mul_neg, Finset.sum_neg_distrib, ← asmWeightedAvgY_def] at hmap
    linarith
  have hsum_step :
      ∑ i ∈ Finset.range (k + 1), t i * (f (x i) (y i) - f x' (y i)) ≤
        (1 / 2) * (‖x 0 - x'‖ ^ 2 - ‖x (k + 1) - x'‖ ^ 2) +
          (1 / 2) * ∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖g i‖ ^ 2 := by
    calc ∑ i ∈ Finset.range (k + 1), t i * (f (x i) (y i) - f x' (y i))
        ≤ ∑ i ∈ Finset.range (k + 1),
            ((1 / 2) * (‖x i - x'‖ ^ 2 - ‖x (i + 1) - x'‖ ^ 2) +
              (1 / 2) * (t i) ^ 2 * ‖g i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ asm_one_step_x_le hX_closed hX_conv ht_nonneg htraj hx' i
      _ = (1 / 2) * ∑ i ∈ Finset.range (k + 1), (‖x i - x'‖ ^ 2 - ‖x (i + 1) - x'‖ ^ 2) +
            (1 / 2) * ∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖g i‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (1 / 2) * (‖x 0 - x'‖ ^ 2 - ‖x (k + 1) - x'‖ ^ 2) +
            (1 / 2) * ∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖g i‖ ^ 2 := by
          rw [Finset.sum_range_sub' (fun i ↦ ‖x i - x'‖ ^ 2) (k + 1)]
  have hdiv :
      (∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) (y i)) -
        ∑ i ∈ Finset.range (k + 1), asmWeight t k i * f x' (y i) ≤
      (‖x 0 - x'‖ ^ 2 - ‖x (k + 1) - x'‖ ^ 2) / (2 * asmStepSum t k) +
        (∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖g i‖ ^ 2) / (2 * asmStepSum t k) := by
    have hlhs :
        (∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) (y i)) -
          ∑ i ∈ Finset.range (k + 1), asmWeight t k i * f x' (y i) =
        (∑ i ∈ Finset.range (k + 1), t i * (f (x i) (y i) - f x' (y i))) / asmStepSum t k := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [asmWeight_def]; ring
    rw [hlhs, div_le_iff₀ hS_pos]
    have hrhs :
        ((‖x 0 - x'‖ ^ 2 - ‖x (k + 1) - x'‖ ^ 2) / (2 * asmStepSum t k) +
          (∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖g i‖ ^ 2) / (2 * asmStepSum t k)) *
          asmStepSum t k =
        (1 / 2) * (‖x 0 - x'‖ ^ 2 - ‖x (k + 1) - x'‖ ^ 2) +
          (1 / 2) * ∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖g i‖ ^ 2 := by
      field_simp [hS_pos.ne']
    linarith
  linarith

/-- Weighted-sum dual bound: when `x ↦ f x y'` is convex on `X`,
`f(x̂_k, y') - ∑_{i=0}^k w_{k,i} f(x_i, y_i) ≤ (‖y_0 - y'‖^2 - ‖y_{k+1} - y'‖^2) / (2 ∑_{j=0}^k t_j)
+ (∑_{i=0}^k t_i^2 ‖h_i‖^2) / (2 ∑_{j=0}^k t_j)`. -/
theorem asm_weighted_sum_y_le {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hconvex : ∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ f x' y'))
    (ht0 : 0 < t 0) (ht_nonneg : ∀ j : ℕ, 0 ≤ t j) (htraj : IsAsmTraj X Y f t x g y h)
    {y' : H₂} (hy' : y' ∈ Y) (k : ℕ) :
    f (asmWeightedAvgX t x k) y' -
        (∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) (y i)) ≤
      (‖y 0 - y'‖ ^ 2 - ‖y (k + 1) - y'‖ ^ 2) / (2 * asmStepSum t k) +
        (∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖h i‖ ^ 2) / (2 * asmStepSum t k) := by
  have hS_pos : 0 < asmStepSum t k := asmStepSum_pos ht0 ht_nonneg k
  have hjensen : f (asmWeightedAvgX t x k) y' ≤
      ∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) y' := by
    have hmap := (hconvex y' hy').map_sum_le (fun i _ ↦ asmWeight_nonneg ht0 ht_nonneg k i)
      (sum_asmWeight_eq_one ht0 ht_nonneg k) (fun i _ ↦ htraj.mem_left hX_closed hX_conv i)
    simpa only [smul_eq_mul, ← asmWeightedAvgX_def] using hmap
  have hsum_step :
      ∑ i ∈ Finset.range (k + 1), t i * (f (x i) y' - f (x i) (y i)) ≤
        (1 / 2) * (‖y 0 - y'‖ ^ 2 - ‖y (k + 1) - y'‖ ^ 2) +
          (1 / 2) * ∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖h i‖ ^ 2 := by
    calc ∑ i ∈ Finset.range (k + 1), t i * (f (x i) y' - f (x i) (y i))
        ≤ ∑ i ∈ Finset.range (k + 1),
            ((1 / 2) * (‖y i - y'‖ ^ 2 - ‖y (i + 1) - y'‖ ^ 2) +
              (1 / 2) * (t i) ^ 2 * ‖h i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ asm_one_step_y_le hY_closed hY_conv ht_nonneg htraj hy' i
      _ = (1 / 2) * ∑ i ∈ Finset.range (k + 1), (‖y i - y'‖ ^ 2 - ‖y (i + 1) - y'‖ ^ 2) +
            (1 / 2) * ∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖h i‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (1 / 2) * (‖y 0 - y'‖ ^ 2 - ‖y (k + 1) - y'‖ ^ 2) +
            (1 / 2) * ∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖h i‖ ^ 2 := by
          rw [Finset.sum_range_sub' (fun i ↦ ‖y i - y'‖ ^ 2) (k + 1)]
  have hdiv :
      (∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) y') -
        ∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) (y i) ≤
      (‖y 0 - y'‖ ^ 2 - ‖y (k + 1) - y'‖ ^ 2) / (2 * asmStepSum t k) +
        (∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖h i‖ ^ 2) / (2 * asmStepSum t k) := by
    have hlhs :
        (∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) y') -
          ∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) (y i) =
        (∑ i ∈ Finset.range (k + 1), t i * (f (x i) y' - f (x i) (y i))) / asmStepSum t k := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [asmWeight_def]; ring
    rw [hlhs, div_le_iff₀ hS_pos]
    have hrhs :
        ((‖y 0 - y'‖ ^ 2 - ‖y (k + 1) - y'‖ ^ 2) / (2 * asmStepSum t k) +
          (∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖h i‖ ^ 2) / (2 * asmStepSum t k)) *
          asmStepSum t k =
        (1 / 2) * (‖y 0 - y'‖ ^ 2 - ‖y (k + 1) - y'‖ ^ 2) +
          (1 / 2) * ∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖h i‖ ^ 2 := by
      field_simp [hS_pos.ne']
    linarith
  linarith

/-- Combined weighted-sum bounds. -/
theorem asm_weighted_sum_bounds {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hconvex : ∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ f x' y'))
    (hconcave : ∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ f x' y'))
    (ht0 : 0 < t 0) (ht_nonneg : ∀ j : ℕ, 0 ≤ t j) (htraj : IsAsmTraj X Y f t x g y h)
    {x' : H₁} (hx' : x' ∈ X) {y' : H₂} (hy' : y' ∈ Y) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) (y i)) -
        f x' (asmWeightedAvgY t y k) ≤
      (‖x 0 - x'‖ ^ 2 - ‖x (k + 1) - x'‖ ^ 2) / (2 * asmStepSum t k) +
        (∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖g i‖ ^ 2) / (2 * asmStepSum t k) ∧
    f (asmWeightedAvgX t x k) y' -
        (∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) (y i)) ≤
      (‖y 0 - y'‖ ^ 2 - ‖y (k + 1) - y'‖ ^ 2) / (2 * asmStepSum t k) +
        (∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖h i‖ ^ 2) / (2 * asmStepSum t k) :=
  ⟨asm_weighted_sum_x_le hX_closed hX_conv hY_closed hY_conv hconcave ht0 ht_nonneg htraj hx' k,
   asm_weighted_sum_y_le hX_closed hX_conv hY_closed hY_conv hconvex ht0 ht_nonneg htraj hy' k⟩

/-! ### 3. Lemma 3.2: Two-sided sandwich inequalities around `f(x̂_k, ŷ_k)` and `f(x*, y*)` -/

/-- Exact two-sided sandwich comparing `f(x̂_k, ŷ_k)` with the
weighted average `∑_{i=0}^k w_{k,i} f(x_i, y_i)`. -/
theorem asm_avg_eval_sub_weighted_sum_bounds {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hconvex : ∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ f x' y'))
    (hconcave : ∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ f x' y'))
    (ht0 : 0 < t 0) (ht_nonneg : ∀ j : ℕ, 0 ≤ t j) (htraj : IsAsmTraj X Y f t x g y h) (k : ℕ) :
    -((‖x 0 - asmWeightedAvgX t x k‖ ^ 2 - ‖x (k + 1) - asmWeightedAvgX t x k‖ ^ 2) /
          (2 * asmStepSum t k)) -
        (∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖g i‖ ^ 2) / (2 * asmStepSum t k) ≤
      f (asmWeightedAvgX t x k) (asmWeightedAvgY t y k) -
        ∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) (y i) ∧
    f (asmWeightedAvgX t x k) (asmWeightedAvgY t y k) -
        ∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) (y i) ≤
      (‖y 0 - asmWeightedAvgY t y k‖ ^ 2 - ‖y (k + 1) - asmWeightedAvgY t y k‖ ^ 2) /
          (2 * asmStepSum t k) +
        (∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖h i‖ ^ 2) / (2 * asmStepSum t k) := by
  have hxHat : asmWeightedAvgX t x k ∈ X :=
    asmWeightedAvgX_mem hX_closed hX_conv ht0 ht_nonneg htraj k
  have hyHat : asmWeightedAvgY t y k ∈ Y :=
    asmWeightedAvgY_mem hY_closed hY_conv ht0 ht_nonneg htraj k
  have h1 := asm_weighted_sum_x_le hX_closed hX_conv hY_closed hY_conv hconcave ht0 ht_nonneg
    htraj hxHat k
  have h2 := asm_weighted_sum_y_le hX_closed hX_conv hY_closed hY_conv hconvex ht0 ht_nonneg
    htraj hyHat k
  exact ⟨by linarith, h2⟩

/-- Simplified two-sided sandwich (Lemma 3.2(1), `ccspp_subgradient.tex:828-836`) dropping the
nonpositive `-‖x_{k+1} - x̂_k‖^2` and `-‖y_{k+1} - ŷ_k‖^2` terms. -/
theorem asm_avg_eval_sub_weighted_sum_bounds_simple {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hconvex : ∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ f x' y'))
    (hconcave : ∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ f x' y'))
    (ht0 : 0 < t 0) (ht_nonneg : ∀ j : ℕ, 0 ≤ t j) (htraj : IsAsmTraj X Y f t x g y h) (k : ℕ) :
    -(‖x 0 - asmWeightedAvgX t x k‖ ^ 2 / (2 * asmStepSum t k)) -
        (∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖g i‖ ^ 2) / (2 * asmStepSum t k) ≤
      f (asmWeightedAvgX t x k) (asmWeightedAvgY t y k) -
        ∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) (y i) ∧
    f (asmWeightedAvgX t x k) (asmWeightedAvgY t y k) -
        ∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) (y i) ≤
      ‖y 0 - asmWeightedAvgY t y k‖ ^ 2 / (2 * asmStepSum t k) +
        (∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖h i‖ ^ 2) / (2 * asmStepSum t k) := by
  have hS_pos : 0 < asmStepSum t k := asmStepSum_pos ht0 ht_nonneg k
  obtain ⟨hlo, hhi⟩ := asm_avg_eval_sub_weighted_sum_bounds hX_closed hX_conv hY_closed hY_conv
    hconvex hconcave ht0 ht_nonneg htraj k
  have hx_le :
      (‖x 0 - asmWeightedAvgX t x k‖ ^ 2 - ‖x (k + 1) - asmWeightedAvgX t x k‖ ^ 2) /
          (2 * asmStepSum t k) ≤
        ‖x 0 - asmWeightedAvgX t x k‖ ^ 2 / (2 * asmStepSum t k) :=
    div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖x (k + 1) - asmWeightedAvgX t x k‖])
      (by linarith)
  have hy_le :
      (‖y 0 - asmWeightedAvgY t y k‖ ^ 2 - ‖y (k + 1) - asmWeightedAvgY t y k‖ ^ 2) /
          (2 * asmStepSum t k) ≤
        ‖y 0 - asmWeightedAvgY t y k‖ ^ 2 / (2 * asmStepSum t k) :=
    div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖y (k + 1) - asmWeightedAvgY t y k‖])
      (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Exact two-sided sandwich comparing the weighted average
`∑_{i=0}^k w_{k,i} f(x_i, y_i)` with the saddle value `f(x*, y*)`. -/
theorem asm_weighted_sum_sub_saddle_bounds {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂} {xStar : H₁} {yStar : H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hconvex : ∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ f x' y'))
    (hconcave : ∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ f x' y'))
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y) (hsp : IsSaddlePointOn X Y f xStar yStar)
    (ht0 : 0 < t 0) (ht_nonneg : ∀ j : ℕ, 0 ≤ t j) (htraj : IsAsmTraj X Y f t x g y h) (k : ℕ) :
    -((‖y 0 - yStar‖ ^ 2 - ‖y (k + 1) - yStar‖ ^ 2) / (2 * asmStepSum t k)) -
        (∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖h i‖ ^ 2) / (2 * asmStepSum t k) ≤
      (∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) (y i)) - f xStar yStar ∧
    (∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) (y i)) - f xStar yStar ≤
      (‖x 0 - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) / (2 * asmStepSum t k) +
        (∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖g i‖ ^ 2) / (2 * asmStepSum t k) := by
  have hxHat : asmWeightedAvgX t x k ∈ X :=
    asmWeightedAvgX_mem hX_closed hX_conv ht0 ht_nonneg htraj k
  have hyHat : asmWeightedAvgY t y k ∈ Y :=
    asmWeightedAvgY_mem hY_closed hY_conv ht0 ht_nonneg htraj k
  have hsp_y : f xStar (asmWeightedAvgY t y k) ≤ f xStar yStar :=
    (isSaddlePointOn_iff_forall_le_and_le hxStar hyStar).mp hsp |>.1 _ hyHat
  have hsp_x : f xStar yStar ≤ f (asmWeightedAvgX t x k) yStar :=
    (isSaddlePointOn_iff_forall_le_and_le hxStar hyStar).mp hsp |>.2 _ hxHat
  have h1 := asm_weighted_sum_x_le hX_closed hX_conv hY_closed hY_conv hconcave ht0 ht_nonneg
    htraj hxStar k
  have h2 := asm_weighted_sum_y_le hX_closed hX_conv hY_closed hY_conv hconvex ht0 ht_nonneg
    htraj hyStar k
  exact ⟨by linarith, by linarith⟩

/-- Simplified two-sided sandwich (Lemma 3.2(2), `ccspp_subgradient.tex:843-850`) dropping the
nonpositive `-‖x_{k+1} - x*‖^2` and `-‖y_{k+1} - y*‖^2` terms. -/
theorem asm_weighted_sum_sub_saddle_bounds_simple {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂} {xStar : H₁} {yStar : H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hconvex : ∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ f x' y'))
    (hconcave : ∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ f x' y'))
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y) (hsp : IsSaddlePointOn X Y f xStar yStar)
    (ht0 : 0 < t 0) (ht_nonneg : ∀ j : ℕ, 0 ≤ t j) (htraj : IsAsmTraj X Y f t x g y h) (k : ℕ) :
    -(‖y 0 - yStar‖ ^ 2 / (2 * asmStepSum t k)) -
        (∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖h i‖ ^ 2) / (2 * asmStepSum t k) ≤
      (∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) (y i)) - f xStar yStar ∧
    (∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) (y i)) - f xStar yStar ≤
      ‖x 0 - xStar‖ ^ 2 / (2 * asmStepSum t k) +
        (∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖g i‖ ^ 2) / (2 * asmStepSum t k) := by
  have hS_pos : 0 < asmStepSum t k := asmStepSum_pos ht0 ht_nonneg k
  obtain ⟨hlo, hhi⟩ := asm_weighted_sum_sub_saddle_bounds hX_closed hX_conv hY_closed hY_conv
    hconvex hconcave hxStar hyStar hsp ht0 ht_nonneg htraj k
  have hy_le :
      (‖y 0 - yStar‖ ^ 2 - ‖y (k + 1) - yStar‖ ^ 2) / (2 * asmStepSum t k) ≤
        ‖y 0 - yStar‖ ^ 2 / (2 * asmStepSum t k) :=
    div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖y (k + 1) - yStar‖]) (by linarith)
  have hx_le :
      (‖x 0 - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) / (2 * asmStepSum t k) ≤
        ‖x 0 - xStar‖ ^ 2 / (2 * asmStepSum t k) :=
    div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖x (k + 1) - xStar‖]) (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Two-sided sandwich comparing `f(x̂_k, ŷ_k)` directly with
the saddle value `f(x*, y*)`. -/
theorem asm_avg_eval_sub_saddle_bounds {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂} {xStar : H₁} {yStar : H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hconvex : ∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ f x' y'))
    (hconcave : ∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ f x' y'))
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y) (hsp : IsSaddlePointOn X Y f xStar yStar)
    (ht0 : 0 < t 0) (ht_nonneg : ∀ j : ℕ, 0 ≤ t j) (htraj : IsAsmTraj X Y f t x g y h) (k : ℕ) :
    -((‖x 0 - asmWeightedAvgX t x k‖ ^ 2 + ‖y 0 - yStar‖ ^ 2) / (2 * asmStepSum t k)) -
        (∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * (‖g i‖ ^ 2 + ‖h i‖ ^ 2)) /
          (2 * asmStepSum t k) ≤
      f (asmWeightedAvgX t x k) (asmWeightedAvgY t y k) - f xStar yStar ∧
    f (asmWeightedAvgX t x k) (asmWeightedAvgY t y k) - f xStar yStar ≤
      (‖x 0 - xStar‖ ^ 2 + ‖y 0 - asmWeightedAvgY t y k‖ ^ 2) / (2 * asmStepSum t k) +
        (∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * (‖g i‖ ^ 2 + ‖h i‖ ^ 2)) /
          (2 * asmStepSum t k) := by
  obtain ⟨hlo1, hhi1⟩ := asm_avg_eval_sub_weighted_sum_bounds_simple hX_closed hX_conv
    hY_closed hY_conv hconvex hconcave ht0 ht_nonneg htraj k
  obtain ⟨hlo2, hhi2⟩ := asm_weighted_sum_sub_saddle_bounds_simple hX_closed hX_conv
    hY_closed hY_conv hconvex hconcave hxStar hyStar hsp ht0 ht_nonneg htraj k
  have hsum_gh :
      (∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * (‖g i‖ ^ 2 + ‖h i‖ ^ 2)) / (2 * asmStepSum t k) =
      (∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖g i‖ ^ 2) / (2 * asmStepSum t k) +
        (∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖h i‖ ^ 2) / (2 * asmStepSum t k) := by
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm_lo :
      (‖x 0 - asmWeightedAvgX t x k‖ ^ 2 + ‖y 0 - yStar‖ ^ 2) / (2 * asmStepSum t k) =
      ‖x 0 - asmWeightedAvgX t x k‖ ^ 2 / (2 * asmStepSum t k) +
        ‖y 0 - yStar‖ ^ 2 / (2 * asmStepSum t k) := add_div _ _ _
  have hnorm_hi :
      (‖x 0 - xStar‖ ^ 2 + ‖y 0 - asmWeightedAvgY t y k‖ ^ 2) / (2 * asmStepSum t k) =
      ‖x 0 - xStar‖ ^ 2 / (2 * asmStepSum t k) +
        ‖y 0 - asmWeightedAvgY t y k‖ ^ 2 / (2 * asmStepSum t k) := add_div _ _ _
  exact ⟨by linarith, by linarith⟩

/-! ### 4. Theorem 3.1: Convergence of weighted function averages to `f(x*, y*)` -/

/-- Explicit error bound for Theorem 3.1: under bounded initial
and saddle norms `≤ R`, uniformly bounded subgradients `‖(g_k, h_k)‖ ≤ G`, and square-summable
nonnegative step sizes `∑_{j=0}^∞ t_j^2 = S`,
`|∑_{i=0}^k w_{k,i} f(x_i, y_i) - f(x*, y*)| ≤ (4 R^2 + S G^2) / (2 ∑_{j=0}^k t_j)`. -/
theorem abs_asm_weighted_sum_sub_saddle_le {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂} {xStar : H₁} {yStar : H₂} {R G S : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hconvex : ∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ f x' y'))
    (hconcave : ∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ f x' y'))
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y) (hsp : IsSaddlePointOn X Y f xStar yStar)
    (hz0 : ‖WithLp.toLp 2 (x 0, y 0)‖ ≤ R) (hzStar : ‖WithLp.toLp 2 (xStar, yStar)‖ ≤ R)
    (hgrad : ∀ k : ℕ, ‖WithLp.toLp 2 (g k, h k)‖ ≤ G)
    (ht0 : 0 < t 0) (ht_nonneg : ∀ j : ℕ, 0 ≤ t j)
    (ht_sq_sum : HasSum (fun j : ℕ ↦ (t j) ^ 2) S)
    (htraj : IsAsmTraj X Y f t x g y h) (k : ℕ) :
    |(∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) (y i)) - f xStar yStar| ≤
      (4 * R ^ 2 + S * G ^ 2) / (2 * asmStepSum t k) := by
  have hS_pos : 0 < asmStepSum t k := asmStepSum_pos ht0 ht_nonneg k
  have hdenom_nonneg : 0 ≤ 2 * asmStepSum t k := by linarith
  have hdiff_norm : ‖WithLp.toLp 2 (x 0, y 0) - WithLp.toLp 2 (xStar, yStar)‖ ≤ 2 * R := by
    calc ‖WithLp.toLp 2 (x 0, y 0) - WithLp.toLp 2 (xStar, yStar)‖
        ≤ ‖WithLp.toLp 2 (x 0, y 0)‖ + ‖WithLp.toLp 2 (xStar, yStar)‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add hz0 hzStar
      _ = 2 * R := by ring
  have hdiff_sq : ‖WithLp.toLp 2 (x 0, y 0) - WithLp.toLp 2 (xStar, yStar)‖ ^ 2 ≤ 4 * R ^ 2 := by
    calc ‖WithLp.toLp 2 (x 0, y 0) - WithLp.toLp 2 (xStar, yStar)‖ ^ 2
        ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff_norm 2
      _ = 4 * R ^ 2 := by ring
  have hprod_sq :
      ‖WithLp.toLp 2 (x 0, y 0) - WithLp.toLp 2 (xStar, yStar)‖ ^ 2 =
        ‖x 0 - xStar‖ ^ 2 + ‖y 0 - yStar‖ ^ 2 :=
    hilbertProd_norm_sq_eq (x 0 - xStar) (y 0 - yStar)
  have hx_dist_sq : ‖x 0 - xStar‖ ^ 2 ≤ 4 * R ^ 2 := by linarith [sq_nonneg ‖y 0 - yStar‖]
  have hy_dist_sq : ‖y 0 - yStar‖ ^ 2 ≤ 4 * R ^ 2 := by linarith [sq_nonneg ‖x 0 - xStar‖]
  have hsum_t2 : ∑ i ∈ Finset.range (k + 1), (t i) ^ 2 ≤ S :=
    sum_le_hasSum (Finset.range (k + 1)) (fun j _ ↦ sq_nonneg (t j)) ht_sq_sum
  have hg_sq_sum : ∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖g i‖ ^ 2 ≤ S * G ^ 2 := by
    calc ∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖g i‖ ^ 2
        ≤ ∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * G ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg (t i))
          have hsq := hilbertProd_norm_sq_eq (g i) (h i)
          have hGsq : ‖WithLp.toLp 2 (g i, h i)‖ ^ 2 ≤ G ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hgrad i) 2
          linarith [sq_nonneg ‖h i‖]
      _ = (∑ i ∈ Finset.range (k + 1), (t i) ^ 2) * G ^ 2 := by rw [← Finset.sum_mul]
      _ ≤ S * G ^ 2 := mul_le_mul_of_nonneg_right hsum_t2 (sq_nonneg G)
  have hh_sq_sum : ∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖h i‖ ^ 2 ≤ S * G ^ 2 := by
    calc ∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖h i‖ ^ 2
        ≤ ∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * G ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg (t i))
          have hsq := hilbertProd_norm_sq_eq (g i) (h i)
          have hGsq : ‖WithLp.toLp 2 (g i, h i)‖ ^ 2 ≤ G ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hgrad i) 2
          linarith [sq_nonneg ‖g i‖]
      _ = (∑ i ∈ Finset.range (k + 1), (t i) ^ 2) * G ^ 2 := by rw [← Finset.sum_mul]
      _ ≤ S * G ^ 2 := mul_le_mul_of_nonneg_right hsum_t2 (sq_nonneg G)
  obtain ⟨hlo, hhi⟩ := asm_weighted_sum_sub_saddle_bounds_simple hX_closed hX_conv hY_closed hY_conv
    hconvex hconcave hxStar hyStar hsp ht0 ht_nonneg htraj k
  have hup : (∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) (y i)) - f xStar yStar ≤
      (4 * R ^ 2 + S * G ^ 2) / (2 * asmStepSum t k) := by
    have h1 := div_le_div_of_nonneg_right hx_dist_sq hdenom_nonneg
    have h2 := div_le_div_of_nonneg_right hg_sq_sum hdenom_nonneg
    rw [add_div]; linarith
  have hdown : -((4 * R ^ 2 + S * G ^ 2) / (2 * asmStepSum t k)) ≤
      (∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) (y i)) - f xStar yStar := by
    have h1 := div_le_div_of_nonneg_right hy_dist_sq hdenom_nonneg
    have h2 := div_le_div_of_nonneg_right hh_sq_sum hdenom_nonneg
    rw [add_div]; linarith
  exact abs_le.mpr ⟨hdown, hup⟩

/-- **Theorem 3.1**: under the standing assumptions of
`abs_asm_weighted_sum_sub_saddle_le` together with non-summability `∑_{j=0}^∞ t_j = ∞`
(`Tendsto (asmStepSum t) atTop atTop`), the weighted function averages
`∑_{i=0}^k (t_i / ∑_{j=0}^k t_j) f(x_i, y_i)` converge to `f(x*, y*)` as `k → ∞`. -/
theorem asm_weighted_sum_tendsto {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂} {xStar : H₁} {yStar : H₂} {R G S : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hconvex : ∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ f x' y'))
    (hconcave : ∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ f x' y'))
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y) (hsp : IsSaddlePointOn X Y f xStar yStar)
    (hz0 : ‖WithLp.toLp 2 (x 0, y 0)‖ ≤ R) (hzStar : ‖WithLp.toLp 2 (xStar, yStar)‖ ≤ R)
    (hgrad : ∀ k : ℕ, ‖WithLp.toLp 2 (g k, h k)‖ ≤ G)
    (ht0 : 0 < t 0) (ht_nonneg : ∀ j : ℕ, 0 ≤ t j)
    (ht_div : Tendsto (asmStepSum t) atTop atTop)
    (ht_sq_sum : HasSum (fun j : ℕ ↦ (t j) ^ 2) S)
    (htraj : IsAsmTraj X Y f t x g y h) :
    Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) (y i))
      atTop (nhds (f xStar yStar)) := by
  have h2S : Tendsto (fun k : ℕ ↦ 2 * asmStepSum t k) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) ht_div
  have hbound_zero : Tendsto (fun k : ℕ ↦ (4 * R ^ 2 + S * G ^ 2) / (2 * asmStepSum t k))
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop h2S
  have hneg_zero : Tendsto (fun k : ℕ ↦ -((4 * R ^ 2 + S * G ^ 2) / (2 * asmStepSum t k)))
      atTop (nhds 0) := by
    simpa using hbound_zero.neg
  have hdiff_zero :
      Tendsto (fun k : ℕ ↦
          (∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) (y i)) - f xStar yStar)
        atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hneg_zero hbound_zero
      (fun k ↦ (abs_le.mp (abs_asm_weighted_sum_sub_saddle_le hX_closed hX_conv hY_closed hY_conv
        hconvex hconcave hxStar hyStar hsp hz0 hzStar hgrad ht0 ht_nonneg ht_sq_sum
        htraj k)).1)
      (fun k ↦ (abs_le.mp (abs_asm_weighted_sum_sub_saddle_le hX_closed hX_conv hY_closed hY_conv
        hconvex hconcave hxStar hyStar hsp hz0 hzStar hgrad ht0 ht_nonneg ht_sq_sum
        htraj k)).2)
  simpa using hdiff_zero.add_const (f xStar yStar)

end AlternatingSubgradientMethod

end Papers.arxiv_2305_15653
