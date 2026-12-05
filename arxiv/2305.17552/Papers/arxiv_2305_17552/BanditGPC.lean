module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udaya Ghai, Arushi Gupta, Wenhan Xia, Karan
   Singh, Elad Hazan, "Online Nonstochastic Model-Free Reinforcement Learning", arXiv:2305.17552
   (v1), https://arxiv.org/abs/2305.17552. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BanditSmoothing.Gradient
public import PaperLib.Optimization.FirstOrder.BanditSmoothing.Measure
public import PaperLib.Optimization.FirstOrder.BanditSmoothing.Smoothing
public import PaperLib.Optimization.FirstOrder.DelayedGradient.Basic
public import PaperLib.Optimization.Control.Disturbance.Basic
public import PaperLib.Optimization.Control.Disturbance.Envelope
public import Papers.arxiv_2305_17552.DiscreteControl
public import Papers.arxiv_2305_17552.ErrataCounterexamples
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bandit Gradient Perturbation Controller (Bandit GPC): Surrogates, Smoothing, and Bounds

Formalization of the finite-window surrogate cost, randomized unit-ball smoothing, Frobenius
comparator geometry, uniform closed-loop state/action bounds, gradient bounds, and cost-tracking
estimates for Bandit GPC from Ghai, Gupta, Xia, Singh, and Hazan (*Online Nonstochastic Model-Free
Reinforcement Learning*, arXiv:2305.17552v1), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_17552.frobRadius`,
  `Papers.arxiv_2305_17552.norm_frobEquiv_le_of_mem_dacComparatorSetScaled`,
  `Papers.arxiv_2305_17552.norm_frobEquiv_outerProd_sq`,
  `Papers.arxiv_2305_17552.norm_frobEquiv_outerProd_single_le`,
  `Papers.arxiv_2305_17552.norm_dacControl_scaled_le`: Frobenius comparator radius, blockwise
  outer-product norms, and uniform DAC action bounds on `dacComparatorSetScaled`.
- `Papers.arxiv_2305_17552.controlEnvelope`, `Papers.arxiv_2305_17552.stateEnvelope`,
  `Papers.arxiv_2305_17552.norm_ldsTraj_scaled_le`: uniform control and state norm envelopes
  along Bandit GPC trajectories (`eq:state_bound`, `lem:lem6-cassel`).
- `Papers.arxiv_2305_17552.windowCostEval`,
  `Papers.arxiv_2305_17552.windowCostEval_eq_windowCost`,
  `Papers.arxiv_2305_17552.dacWindow`, `Papers.arxiv_2305_17552.dacWindowLM`,
  `Papers.arxiv_2305_17552.smoothedIdealCost`, `Papers.arxiv_2305_17552.smoothedIdealCostGrad`,
  `Papers.arxiv_2305_17552.convexOn_smoothedIdealCost`,
  `Papers.arxiv_2305_17552.abs_windowCostEval_sub_le_of_coord`,
  `Papers.arxiv_2305_17552.abs_smoothedIdealCost_sub_windowCostEval_le`,
  `Papers.arxiv_2305_17552.l2_grad_lipschitz_windowCostEval`,
  `Papers.arxiv_2305_17552.abs_smoothedIdealCost_sub_windowCostEval_le_of_smooth`,
  `Papers.arxiv_2305_17552.hasGradientAt_smoothedIdealCost`: finite-window evaluator, convexity,
  smoothing bounds, and exact Frobenius gradient (`lem:smooth`, `lem:smooth2`).
- `Papers.arxiv_2305_17552.banditGradEst`, `Papers.arxiv_2305_17552.banditGradBound`,
  `Papers.arxiv_2305_17552.norm_frobEquiv_banditGradEst_le`,
  `Papers.arxiv_2305_17552.abs_cost_sub_windowCostEval_le`: deterministic single-sample bandit
  gradient norm bound and delayed OGD stage cost tracking error (`lem:cost_tracking`,
  `lem:cost_track`).

## Source correspondence

- `proofs.tex`: `\label{sec:appendix_main_result}`, `\label{lem:smooth2}`.

## Formalization notes

See `Papers/arxiv_2305_17552/README.md` (`## Formalization Notes`) for `eq:state_bound` and
`lem:lem6-cassel` / `lem:smooth`
discrepancies resolved by `stateEnvelope`, `dacComparatorSetScaled`, and unit-ball smoothing.
-/

@[expose] public section

namespace Papers.arxiv_2305_17552

open Finset MeasureTheory Metric Set
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace

private lemma matMulVecEuc_sub {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    Optimization.matMulVecEuc M (x - y) =
      Optimization.matMulVecEuc M x - Optimization.matMulVecEuc M y := by
  ext i
  simp only [Optimization.matMulVecEuc_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma norm_matMulVecEuc_pow_mul_le {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    {κ α : ℝ} (hA : Optimization.IsStronglyStable plant.A κ α)
    (hκ : 0 ≤ κ) (hsub_nn : 0 ≤ 1 - α) (hB : ‖plant.B‖ ≤ κ)
    (j : ℕ) (ξ : EuclideanSpace ℝ (Fin du)) :
    ‖Optimization.matMulVecEuc (plant.A ^ j) (Optimization.matMulVecEuc plant.B ξ)‖ ≤
      κ ^ 3 * (1 - α) ^ j * ‖ξ‖ :=
  (Optimization.norm_matMulVecEuc_le _ _).trans ((mul_le_mul (hA.norm_pow_le hκ hsub_nn j)
    ((Optimization.norm_matMulVecEuc_le _ _).trans
      (mul_le_mul_of_nonneg_right hB (norm_nonneg _)))
    (norm_nonneg _) (mul_nonneg (sq_nonneg κ) (pow_nonneg hsub_nn j))).trans_eq (by ring))

/-! ### 1. Frobenius Comparator Radius and Outer-Product Norms -/

section FrobeniusAndComparator

/-- Frobenius-space radius `2 * √(h * min du dw) * R * κ ^ 4` enclosing `dacComparatorSetScaled`. -/
noncomputable def frobRadius (h du dw : ℕ) (R κ : ℝ) : ℝ :=
  2 * √((h : ℝ) * (min du dw : ℕ)) * R * κ ^ 4

/-- Definitional unfolding of `frobRadius`. -/
theorem frobRadius_def (h du dw : ℕ) (R κ : ℝ) :
    frobRadius h du dw R κ = 2 * √((h : ℝ) * (min du dw : ℕ)) * R * κ ^ 4 := rfl

private lemma norm_frobEquiv_sq (h du dw : ℕ) (M : Fin h → Matrix (Fin du) (Fin dw) ℝ) :
    ‖frobEquiv h du dw M‖ ^ 2 = ∑ i : Fin h, ∑ a : Fin du, ∑ b : Fin dw, (M i a b) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Fintype.sum_prod_type]; rfl

private lemma sum_sq_matrix_le_cols {du dw : ℕ} (A : Matrix (Fin du) (Fin dw) ℝ) :
    ∑ a : Fin du, ∑ b : Fin dw, (A a b) ^ 2 ≤ (dw : ℝ) * ‖A‖ ^ 2 := by
  rw [Finset.sum_comm]
  calc _ ≤ ∑ _ : Fin dw, ‖A‖ ^ 2 := Finset.sum_le_sum fun b _ ↦ by
        let eb : EuclideanSpace ℝ (Fin dw) := EuclideanSpace.single b (1 : ℝ)
        have hsq : ∑ a : Fin du, (A a b) ^ 2 = ‖Optimization.matMulVecEuc A eb‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          exact Finset.sum_congr rfl fun a _ ↦ by
            simp [eb, Optimization.matMulVecEuc_apply, PiLp.single_apply]
        rw [hsq]; exact pow_le_pow_left₀ (norm_nonneg _)
          (by simpa [eb] using Optimization.norm_matMulVecEuc_le A eb) 2
    _ = (dw : ℝ) * ‖A‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma sum_sq_matrix_le_rows {du dw : ℕ} (A : Matrix (Fin du) (Fin dw) ℝ) :
    ∑ a : Fin du, ∑ b : Fin dw, (A a b) ^ 2 ≤ (du : ℝ) * ‖A‖ ^ 2 := by
  calc _ ≤ ∑ _ : Fin du, ‖A‖ ^ 2 := Finset.sum_le_sum fun a _ ↦ by
        let va : EuclideanSpace ℝ (Fin dw) := (EuclideanSpace.equiv (Fin dw) ℝ).symm (fun b ↦ A a b)
        have hva : ‖va‖ ^ 2 = ∑ b : Fin dw, (A a b) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]; rfl
        have hmul : Optimization.matMulVecEuc A va a = ‖va‖ ^ 2 := by
          rw [Optimization.matMulVecEuc_apply, hva]
          exact Finset.sum_congr rfl fun b _ ↦ by change A a b * A a b = (A a b) ^ 2; ring
        have ha_le : |Optimization.matMulVecEuc A va a| ≤ ‖Optimization.matMulVecEuc A va‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Optimization.matMulVecEuc A va) a
        have hpow4 : (‖va‖ ^ 2) ^ 2 ≤ ‖A‖ ^ 2 * ‖va‖ ^ 2 :=
          (by rw [← hmul, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha_le 2 :
            (‖va‖ ^ 2) ^ 2 ≤ ‖Optimization.matMulVecEuc A va‖ ^ 2).trans
            ((pow_le_pow_left₀ (norm_nonneg _) (Optimization.norm_matMulVecEuc_le A va) 2).trans_eq
              (by ring))
        rcases eq_or_lt_of_le (Finset.sum_nonneg fun b _ ↦ sq_nonneg (A a b)) with hS0 | hSpos
        · rw [← hS0]; positivity
        · exact le_of_mul_le_mul_right (by simpa [sq, hva] using hpow4) hSpos
    _ = (du : ℝ) * ‖A‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma sum_sq_matrix_le_min {du dw : ℕ} (A : Matrix (Fin du) (Fin dw) ℝ) :
    ∑ a : Fin du, ∑ b : Fin dw, (A a b) ^ 2 ≤ ((min du dw : ℕ) : ℝ) * ‖A‖ ^ 2 := by
  rw [Nat.cast_min, min_mul_of_nonneg _ _ (sq_nonneg ‖A‖)]
  exact le_min (sum_sq_matrix_le_rows A) (sum_sq_matrix_le_cols A)

private lemma norm_matrix_le_norm_frobEquiv {h du dw : ℕ}
    (M : Fin h → Matrix (Fin du) (Fin dw) ℝ) (i : Fin h) :
    ‖M i‖ ≤ ‖frobEquiv h du dw M‖ := by
  let A := M i; let F := √(∑ a : Fin du, ∑ b : Fin dw, (A a b) ^ 2)
  have hF_nn : 0 ≤ F := Real.sqrt_nonneg _
  have hF_le : F ≤ ‖frobEquiv h du dw M‖ := Real.sqrt_le_iff.mpr ⟨norm_nonneg _, by
    rw [norm_frobEquiv_sq]
    exact Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ sq_nonneg (M j a b)) (Finset.mem_univ i)⟩
  have hA_le : ‖A‖ ≤ F := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hF_nn fun x ↦ ?_
    have hmul_sq : ‖Optimization.matMulVecEuc A x‖ ^ 2 ≤ F ^ 2 * ‖x‖ ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
        sq_nonneg (A a b)), EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Finset.sum_mul]
      exact Finset.sum_le_sum fun a _ ↦
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b ↦ A a b) (fun b ↦ x b)
    exact (abs_le_of_sq_le_sq' (hmul_sq.trans_eq (by ring))
      (mul_nonneg hF_nn (norm_nonneg x))).2
  exact hA_le.trans hF_le

/-- Frobenius norm bound on `dacComparatorSetScaled`: every
`M ∈ dacComparatorSetScaled h dw du κ α R` satisfies
`‖frobEquiv h du dw M‖ ≤ frobRadius h du dw R κ`. -/
theorem norm_frobEquiv_le_of_mem_dacComparatorSetScaled {h dw du : ℕ} {κ α R : ℝ}
    (hR : 0 ≤ R) (_hκ : 0 ≤ κ) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {M : Fin h → Matrix (Fin du) (Fin dw) ℝ}
    (hM : M ∈ dacComparatorSetScaled h dw du κ α R) :
    ‖frobEquiv h du dw M‖ ≤ frobRadius h du dw R κ := by
  have hsub_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  have hsub_le : 1 - α ≤ 1 := sub_le_self 1 hα_pos.le
  refine (abs_le_of_sq_le_sq' ?_ (by rw [frobRadius_def]; positivity)).2
  rw [norm_frobEquiv_sq]
  calc _ ≤ ∑ i : Fin h, ((min du dw : ℕ) : ℝ) * ‖M i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ sum_sq_matrix_le_min (M i)
    _ ≤ ∑ _ : Fin h, ((min du dw : ℕ) : ℝ) * (2 * R * κ ^ 4) ^ 2 := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((hM i).trans
          ((mul_le_mul_of_nonneg_left (pow_le_one₀ hsub_nn hsub_le) (by positivity)).trans_eq
            (mul_one _))) 2) (Nat.cast_nonneg _)
    _ = (h : ℝ) * ((min du dw : ℕ) : ℝ) * (2 * R * κ ^ 4) ^ 2 := by simp [mul_assoc]
    _ = (frobRadius h du dw R κ) ^ 2 := by
        rw [frobRadius_def, show (2 * √((h : ℝ) * ((min du dw : ℕ) : ℝ)) * R * κ ^ 4) ^ 2 =
            √((h : ℝ) * ((min du dw : ℕ) : ℝ)) ^ 2 * (2 * R * κ ^ 4) ^ 2 by ring,
          Real.sq_sqrt (by positivity)]

/-- Squared Frobenius norm of a blockwise outer-product sequence. -/
theorem norm_frobEquiv_outerProd_sq {h du dw : ℕ}
    (u : Fin h → EuclideanSpace ℝ (Fin du)) (v : Fin h → EuclideanSpace ℝ (Fin dw)) :
    ‖frobEquiv h du dw (fun j ↦ outerProd (u j) (v j))‖ ^ 2 =
      ∑ j : Fin h, ‖u j‖ ^ 2 * ‖v j‖ ^ 2 := by
  rw [norm_frobEquiv_sq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by rw [outerProd_apply, mul_pow]

/-- Frobenius norm bound for a single-vector outer product across `h` blocks. -/
theorem norm_frobEquiv_outerProd_single_le {h du dw : ℕ}
    (u : EuclideanSpace ℝ (Fin du)) (v : Fin h → EuclideanSpace ℝ (Fin dw))
    {W : ℝ} (hW : 0 ≤ W) (hv : ∀ j : Fin h, ‖v j‖ ≤ W) :
    ‖frobEquiv h du dw (fun j ↦ outerProd u (v j))‖ ≤ √(h : ℝ) * ‖u‖ * W := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [norm_frobEquiv_outerProd_sq (fun _ ↦ u) v]
  calc _ ≤ ∑ _ : Fin h, ‖u‖ ^ 2 * W ^ 2 := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv j) 2) (sq_nonneg _)
    _ = √(h : ℝ) ^ 2 * ‖u‖ ^ 2 * W ^ 2 := by
        simp [mul_assoc, Real.sq_sqrt (Nat.cast_nonneg h)]
    _ = (√(h : ℝ) * ‖u‖ * W) ^ 2 := by ring

/-- Uniform Euclidean norm bound `‖Optimization.dacControl h M w t‖ ≤ 2 * R * κ ^ 4 * W / α`
on `dacComparatorSetScaled`. -/
theorem norm_dacControl_scaled_le {h dw du : ℕ} {κ α R W : ℝ}
    {M : Fin h → Matrix (Fin du) (Fin dw) ℝ}
    (hM : M ∈ dacComparatorSetScaled h dw du κ α R)
    {w : ℤ → EuclideanSpace ℝ (Fin dw)} (hw : ∀ s : ℤ, ‖w s‖ ≤ W)
    (hR : 0 ≤ R) (_hκ : 0 ≤ κ) (hα_pos : 0 < α) (hα_le : α ≤ 1) (hW : 0 ≤ W) (t : ℕ) :
    ‖Optimization.dacControl h M w t‖ ≤ 2 * R * κ ^ 4 * W / α := by
  have hsub_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  have hsub_le : 1 - α ≤ 1 := sub_le_self 1 hα_pos.le
  rw [Optimization.dacControl_def]
  calc _ ≤ ∑ i : Fin h, ‖Optimization.matMulVecEuc (M i) (w ((t : ℤ) - (i.1 + 1 : ℕ)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin h, ‖M i‖ * ‖w ((t : ℤ) - (i.1 + 1 : ℕ))‖ :=
        Finset.sum_le_sum fun i _ ↦ Optimization.norm_matMulVecEuc_le _ _
    _ ≤ ∑ i : Fin h, (2 * R * κ ^ 4 * (1 - α) ^ (i.1 + 1)) * W :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul (hM i) (hw _) (norm_nonneg _) (by positivity)
    _ ≤ ∑ i : Fin h, (2 * R * κ ^ 4 * (1 - α) ^ i.1) * W := Finset.sum_le_sum fun i _ ↦ by
        have hpow : (1 - α) ^ (i.1 + 1) ≤ (1 - α) ^ i.1 := by
          rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hsub_nn i.1) hsub_le
        gcongr
    _ = 2 * R * κ ^ 4 * W * ∑ k ∈ Finset.range h, (1 - α) ^ k := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ (2 * R * κ ^ 4 * (1 - α) ^ k) * W) h,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ 2 * R * κ ^ 4 * W * (1 / α) :=
        mul_le_mul_of_nonneg_left (Optimization.sum_one_sub_pow_le h hα_pos hα_le) (by positivity)
    _ = 2 * R * κ ^ 4 * W / α := by ring

end FrobeniusAndComparator

/-! ### 2. Uniform Control and State Envelopes -/

section UniformEnvelopes

/-- Uniform control norm envelope `2 * R * κ ^ 4 * W / α + δ`. -/
noncomputable def controlEnvelope (κ α W δ R : ℝ) : ℝ := 2 * R * κ ^ 4 * W / α + δ

/-- Definitional unfolding of `controlEnvelope`. -/
theorem controlEnvelope_def (κ α W δ R : ℝ) :
    controlEnvelope κ α W δ R = 2 * R * κ ^ 4 * W / α + δ := rfl

/-- Uniform state norm envelope `max (κ ^ 2 * (κ * controlEnvelope κ α W δ R + W) / α) 1`. -/
noncomputable def stateEnvelope (κ α W δ R : ℝ) : ℝ :=
  max (κ ^ 2 * (κ * controlEnvelope κ α W δ R + W) / α) 1

/-- Definitional unfolding of `stateEnvelope`. -/
theorem stateEnvelope_def (κ α W δ R : ℝ) :
    stateEnvelope κ α W δ R = max (κ ^ 2 * (κ * controlEnvelope κ α W δ R + W) / α) 1 := rfl

private lemma controlBound_le_stateEnvelope {κ α Umax W R δ : ℝ}
    (hκ_one : 1 ≤ κ) (hα_pos : 0 < α) (hα_le : α ≤ 1) (hU : 0 ≤ Umax) (hW : 0 ≤ W)
    (hUeq : Umax = controlEnvelope κ α W δ R) :
    Umax ≤ stateEnvelope κ α W δ R := by
  have hκ_sq : 1 ≤ κ ^ 2 := by nlinarith
  have hκU : Umax ≤ κ * Umax := by nlinarith
  exact (calc Umax = 1 * (1 * Umax + 0) / 1 := by ring
    _ ≤ κ ^ 2 * (κ * controlEnvelope κ α W δ R + W) / α := by rw [← hUeq]; gcongr).trans
    (le_max_left _ _)

/-- Uniform control and state norm bounds under `dacComparatorSetScaled` and bounded exploration
noise `δ • n`. -/
theorem norm_ldsTraj_scaled_le {dx du h : ℕ} {plant : Optimization.LinearPlant dx du}
    {κ α W δ R : ℝ} (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    {w : ℤ → EuclideanSpace ℝ (Fin dx)} (hw : ∀ s : ℤ, ‖w s‖ ≤ W)
    {n : ℕ → EuclideanSpace ℝ (Fin du)} (hn : ∀ s : ℕ, ‖n s‖ ≤ 1)
    (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    {M : ℕ → Fin h → Matrix (Fin du) (Fin dx) ℝ}
    (hM : ∀ s : ℕ, M s ∈ dacComparatorSetScaled h dx du κ α R)
    {u : ℕ → EuclideanSpace ℝ (Fin du)}
    (hu : ∀ s : ℕ, u s = Optimization.dacControl h (M s) w s + δ • n s) :
    (∀ t : ℕ, ‖u t‖ ≤ controlEnvelope κ α W δ R) ∧
      (∀ t : ℕ, ‖Optimization.ldsTraj plant 0 u (fun k ↦ w k) t‖ ≤
        stateEnvelope κ α W δ R) ∧
      controlEnvelope κ α W δ R ≤ stateEnvelope κ α W δ R := by
  have hκ : 0 ≤ κ := by linarith
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hU_nn : 0 ≤ controlEnvelope κ α W δ R := by rw [controlEnvelope_def]; positivity
  have hu_bound : ∀ t : ℕ, ‖u t‖ ≤ controlEnvelope κ α W δ R := fun t ↦ by
    rw [hu t, controlEnvelope_def]
    calc _ ≤ ‖Optimization.dacControl h (M t) w t‖ + ‖δ • n t‖ := norm_add_le _ _
      _ ≤ 2 * R * κ ^ 4 * W / α + δ * 1 := by
          refine add_le_add (norm_dacControl_scaled_le (hM t) hw hR hκ hα_pos hα_le hW t) ?_
          rw [norm_smul, Real.norm_of_nonneg hδ]; exact mul_le_mul_of_nonneg_left (hn t) hδ
      _ = 2 * R * κ ^ 4 * W / α + δ := by ring
  exact ⟨hu_bound, fun t ↦ (Optimization.norm_ldsTraj_le_of_control_bound hA hα_pos hα_le hκ hB
      hu_bound (fun k ↦ hw k) hU_nn hW t).trans (le_max_left _ _),
    controlBound_le_stateEnvelope hκ_one hα_pos hα_le hU_nn hW rfl⟩

end UniformEnvelopes

/-! ### 3. Finite-Window Evaluator and Randomized Smoothing -/

section WindowAndSmoothing

/-- Finite-window stage cost evaluator `F_t(v_{0:h-1})` (`proofs.tex:101`). -/
noncomputable def windowCostEval {dx du : ℕ} (plant : Optimization.LinearPlant dx du) (h : ℕ)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ)
    (v : Fin h → EuclideanSpace ℝ (Fin du)) : ℝ :=
  c t (∑ j : Fin (h - 1), Optimization.matMulVecEuc (plant.A ^ j.1)
    (Optimization.matMulVecEuc plant.B (v ⟨h - 2 - j.1, by omega⟩) +
      w ((t : ℤ) - 1 - j.1)))
    (if hh : 1 ≤ h then v ⟨h - 1, by omega⟩ else 0)

/-- Definitional unfolding of `windowCostEval`. -/
theorem windowCostEval_def {dx du : ℕ} (plant : Optimization.LinearPlant dx du) (h : ℕ)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ)
    (v : Fin h → EuclideanSpace ℝ (Fin du)) :
    windowCostEval plant h c w t v =
      c t (∑ j : Fin (h - 1), Optimization.matMulVecEuc (plant.A ^ j.1)
        (Optimization.matMulVecEuc plant.B (v ⟨h - 2 - j.1, by omega⟩) +
          w ((t : ℤ) - 1 - j.1)))
        (if hh : 1 ≤ h then v ⟨h - 1, by omega⟩ else 0) := rfl

/-- Evaluation of `windowCostEval` when `1 ≤ h`. -/
@[simp]
theorem windowCostEval_apply {dx du : ℕ} (plant : Optimization.LinearPlant dx du) {h : ℕ}
    (hh : 1 ≤ h) (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ)
    (v : Fin h → EuclideanSpace ℝ (Fin du)) :
    windowCostEval plant h c w t v =
      c t (∑ j : Fin (h - 1), Optimization.matMulVecEuc (plant.A ^ j.1)
        (Optimization.matMulVecEuc plant.B (v ⟨h - 2 - j.1, by omega⟩) +
          w ((t : ℤ) - 1 - j.1)))
        (v ⟨h - 1, by omega⟩) := by
  rw [windowCostEval_def, dite_eq_left hh]

private noncomputable def windowStateVec {dx du : ℕ}
    (plant : Optimization.LinearPlant dx du) (h : ℕ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ)
    (v : Fin h → EuclideanSpace ℝ (Fin du)) : EuclideanSpace ℝ (Fin dx) :=
  ∑ j : Fin (h - 1), Optimization.matMulVecEuc (plant.A ^ j.1)
    (Optimization.matMulVecEuc plant.B (v ⟨h - 2 - j.1, by omega⟩) +
      w ((t : ℤ) - 1 - j.1))

private lemma windowStateVec_eq_windowState {dx du : ℕ}
    (plant : Optimization.LinearPlant dx du) (h : ℕ)
    (u : ℕ → EuclideanSpace ℝ (Fin du)) (w : ℤ → EuclideanSpace ℝ (Fin dx))
    {t : ℕ} (ht : h - 1 ≤ t) :
    windowStateVec plant h w t (fun k : Fin h ↦ u (t - (h - 1 - k.1))) =
      Optimization.windowState plant h u (fun k ↦ w k) t := by
  dsimp only [windowStateVec]
  rw [Optimization.windowState_def, Nat.min_eq_right ht, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [show t - (h - 1 - (h - 2 - j.1)) = t - 1 - j.1 by omega,
      show ((t : ℤ) - 1 - (j.1 : ℤ)) = ((t - 1 - j.1 : ℕ) : ℤ) by omega]

/-- Equivalence between `windowCostEval` and `Optimization.windowCost` for `1 ≤ h` and `h - 1 ≤ t`.
-/
theorem windowCostEval_eq_windowCost {dx du : ℕ} (plant : Optimization.LinearPlant dx du) {h : ℕ}
    (hh : 1 ≤ h) (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin du)) (w : ℤ → EuclideanSpace ℝ (Fin dx))
    {t : ℕ} (ht : h - 1 ≤ t) :
    windowCostEval plant h c w t (fun k : Fin h ↦ u (t - (h - 1 - k.1))) =
      Optimization.windowCost plant h c u (fun k ↦ w k) t := by
  rw [windowCostEval_apply plant hh, Optimization.windowCost_def]
  change c t (windowStateVec plant h w t (fun k : Fin h ↦ u (t - (h - 1 - k.1))))
      (u (t - (h - 1 - (h - 1)))) = _
  rw [windowStateVec_eq_windowState plant h u w ht, Nat.sub_self, Nat.sub_zero]

/-- Window of `h` consecutive DAC controls ending at step `t`. -/
noncomputable def dacWindow {dw du : ℕ} (h : ℕ) (w : ℤ → EuclideanSpace ℝ (Fin dw)) (t : ℕ)
    (M : Fin h → Matrix (Fin du) (Fin dw) ℝ) : Fin h → EuclideanSpace ℝ (Fin du) :=
  fun k ↦ Optimization.dacControl h M w (t - (h - 1 - k.1))

/-- Definitional unfolding of `dacWindow`. -/
theorem dacWindow_def {dw du : ℕ} (h : ℕ) (w : ℤ → EuclideanSpace ℝ (Fin dw)) (t : ℕ)
    (M : Fin h → Matrix (Fin du) (Fin dw) ℝ) :
    dacWindow h w t M = fun k ↦ Optimization.dacControl h M w (t - (h - 1 - k.1)) := rfl

/-- Coordinate evaluation of `dacWindow`. -/
@[simp, grind =] theorem dacWindow_apply {dw du : ℕ} (h : ℕ)
    (w : ℤ → EuclideanSpace ℝ (Fin dw)) (t : ℕ)
    (M : Fin h → Matrix (Fin du) (Fin dw) ℝ) (k : Fin h) :
    dacWindow h w t M k = Optimization.dacControl h M w (t - (h - 1 - k.1)) := rfl

/-- `dacWindow` as an `ℝ`-linear map in the DAC policy sequence `M`. -/
noncomputable def dacWindowLM {dw du : ℕ} (h : ℕ) (w : ℤ → EuclideanSpace ℝ (Fin dw)) (t : ℕ) :
    (Fin h → Matrix (Fin du) (Fin dw) ℝ) →ₗ[ℝ] (Fin h → EuclideanSpace ℝ (Fin du)) where
  toFun := dacWindow h w t
  map_add' M N := by ext k a; simp [Optimization.dacControl_def, add_mul, Finset.sum_add_distrib]
  map_smul' r M := by ext k a; simp [Optimization.dacControl_def, mul_assoc, Finset.mul_sum]

/-- Evaluation of `dacWindowLM`. -/
@[simp] theorem dacWindowLM_apply {dw du : ℕ} (h : ℕ) (w : ℤ → EuclideanSpace ℝ (Fin dw)) (t : ℕ)
    (M : Fin h → Matrix (Fin du) (Fin dw) ℝ) : dacWindowLM h w t M = dacWindow h w t M := rfl

/-- Smoothed idealized window cost `C~_{t,δ}(M)` (`lem:smooth`). -/
noncomputable def smoothedIdealCost {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (h : ℕ) (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (δ : ℝ) (t : ℕ)
    (M : Fin h → Matrix (Fin du) (Fin dx) ℝ) : ℝ :=
  Optimization.multiBallSmooth δ (windowCostEval plant h c w t) (dacWindow h w t M)

/-- Definitional unfolding of `smoothedIdealCost`. -/
theorem smoothedIdealCost_def {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (h : ℕ) (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (δ : ℝ) (t : ℕ)
    (M : Fin h → Matrix (Fin du) (Fin dx) ℝ) :
    smoothedIdealCost plant h c w δ t M =
      Optimization.multiBallSmooth δ (windowCostEval plant h c w t) (dacWindow h w t M) := rfl

/-- Exact Frobenius-space gradient `∇_M C~_{t,δ}(M)` (`proofs.tex:225`). -/
noncomputable def smoothedIdealCostGrad {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (h : ℕ) (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (δ : ℝ) (t : ℕ)
    (M : Fin h → Matrix (Fin du) (Fin dx) ℝ) :
    EuclideanSpace ℝ (Fin h × Fin du × Fin dx) :=
  frobEquiv h du dx
    (∑ k : Fin h, fun j : Fin h ↦
      outerProd
        (((du : ℝ) / δ) •
          ∫ z : Fin h → EuclideanSpace ℝ (Fin du),
            ∫ ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin du)) 1,
              windowCostEval plant h c w t
                (fun m ↦ dacWindow h w t M m +
                  δ • Function.update z k (ν : EuclideanSpace ℝ (Fin du)) m) •
                (ν : EuclideanSpace ℝ (Fin du))
            ∂Optimization.unitSphereMeasure du
          ∂Optimization.unitBallPiMeasure h du)
        (w (((t - (h - 1 - k.1) : ℕ) : ℤ) - (j.1 + 1 : ℕ))))

/-- Definitional unfolding of `smoothedIdealCostGrad`. -/
theorem smoothedIdealCostGrad_def {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (h : ℕ) (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (δ : ℝ) (t : ℕ)
    (M : Fin h → Matrix (Fin du) (Fin dx) ℝ) :
    smoothedIdealCostGrad plant h c w δ t M =
      frobEquiv h du dx
        (∑ k : Fin h, fun j : Fin h ↦
          outerProd
            (((du : ℝ) / δ) •
              ∫ z : Fin h → EuclideanSpace ℝ (Fin du),
                ∫ ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin du)) 1,
                  windowCostEval plant h c w t
                    (fun m ↦ dacWindow h w t M m +
                      δ • Function.update z k (ν : EuclideanSpace ℝ (Fin du)) m) •
                    (ν : EuclideanSpace ℝ (Fin du))
                ∂Optimization.unitSphereMeasure du
              ∂Optimization.unitBallPiMeasure h du)
            (w (((t - (h - 1 - k.1) : ℕ) : ℤ) - (j.1 + 1 : ℕ)))) := rfl

private noncomputable def windowStateCLM {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (h : ℕ) : (Fin h → EuclideanSpace ℝ (Fin du)) →L[ℝ]
      EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        (∑ j : Fin (h - 1), Optimization.matMulVecEuc (plant.A ^ j.1)
          (Optimization.matMulVecEuc plant.B (v ⟨h - 2 - j.1, by omega⟩)),
         if hh : 1 ≤ h then v ⟨h - 1, by omega⟩ else 0)
      map_add' := fun u v ↦ Prod.ext
        (by ext i; simp [Optimization.matMulVecEuc_add, Finset.sum_add_distrib])
        (by split_ifs <;> simp)
      map_smul' := fun r v ↦ Prod.ext
        (by ext i; simp [Optimization.matMulVecEuc_smul, Finset.smul_sum])
        (by split_ifs <;> simp) }

private noncomputable def windowDistOffset {dx du : ℕ}
    (plant : Optimization.LinearPlant dx du) (h : ℕ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) :
    EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) :=
  (∑ j : Fin (h - 1), Optimization.matMulVecEuc (plant.A ^ j.1) (w ((t : ℤ) - 1 - j.1)), 0)

private lemma windowCostEval_eq_comp {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (h : ℕ) (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) (v : Fin h → EuclideanSpace ℝ (Fin du)) :
    windowCostEval plant h c w t v =
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c t p.1 p.2)
        (windowStateCLM plant h v + windowDistOffset plant h w t) := by
  rw [windowCostEval_def]
  have h1 :
      (∑ j : Fin (h - 1), Optimization.matMulVecEuc (plant.A ^ j.1)
        (Optimization.matMulVecEuc plant.B (v ⟨h - 2 - j.1, by omega⟩) +
          w ((t : ℤ) - 1 - j.1))) =
      (windowStateCLM plant h v + windowDistOffset plant h w t).1 := by
    simp only [windowStateCLM, windowDistOffset, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Optimization.matMulVecEuc_add,
      Finset.sum_add_distrib]
  have h2 : (if hh : 1 ≤ h then v ⟨h - 1, by omega⟩ else 0) =
      (windowStateCLM plant h v + windowDistOffset plant h w t).2 := by
    simp [windowStateCLM, windowDistOffset]
  rw [h1, h2]

/-- Convexity of `v ↦ smoothedIdealCost plant h c w δ t ((frobEquiv h du dx).symm v)` when `c t` is
jointly convex (`lem:smooth` part 1). -/
theorem convexOn_smoothedIdealCost {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (h : ℕ) (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (δ : ℝ) (t : ℕ)
    (hc : ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c t p.1 p.2)) :
    ConvexOn ℝ Set.univ (fun v : EuclideanSpace ℝ (Fin h × Fin du × Fin dx) ↦
      smoothedIdealCost plant h c w δ t ((frobEquiv h du dx).symm v)) := by
  have hconv_eval : ConvexOn ℝ Set.univ (windowCostEval plant h c w t) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    rw [windowCostEval_eq_comp plant h c w t u, windowCostEval_eq_comp plant h c w t v,
      windowCostEval_eq_comp plant h c w t (a • u + b • v), show
        windowStateCLM plant h (a • u + b • v) + windowDistOffset plant h w t =
          a • (windowStateCLM plant h u + windowDistOffset plant h w t) +
          b • (windowStateCLM plant h v + windowDistOffset plant h w t) by
        rw [map_add, map_smul, map_smul]
        calc _ = (a • windowStateCLM plant h u + b • windowStateCLM plant h v) +
                (a + b) • windowDistOffset plant h w t := by rw [hab, one_smul]
          _ = _ := by simp only [smul_add, add_smul]; abel]
    exact hc.2 (mem_univ _) (mem_univ _) ha hb hab
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smoothedIdealCost_def, show
      dacWindow h w t ((frobEquiv h du dx).symm (a • v₁ + b • v₂)) =
        a • dacWindow h w t ((frobEquiv h du dx).symm v₁) +
        b • dacWindow h w t ((frobEquiv h du dx).symm v₂) from by
    simpa [dacWindowLM_apply] using
      (dacWindowLM h w t).map_add (a • (frobEquiv h du dx).symm v₁)
        (b • (frobEquiv h du dx).symm v₂)]
  exact (Optimization.convexOn_multiBallSmooth hconv_eval δ).2 (mem_univ _) (mem_univ _) ha hb hab

private lemma norm_windowStateVec_le {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    {h : ℕ} (hh : 1 ≤ h) {κ α Umax W D_xu : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    {w : ℤ → EuclideanSpace ℝ (Fin dx)} (hw : ∀ s : ℤ, ‖w s‖ ≤ W)
    (hXD : κ ^ 2 * (κ * Umax + W) / α ≤ D_xu)
    {u : Fin h → EuclideanSpace ℝ (Fin du)} (hu : ∀ k : Fin h, ‖u k‖ ≤ Umax) (t : ℕ) :
    ‖windowStateVec plant h w t u‖ ≤ D_xu ∧ ‖u ⟨h - 1, by omega⟩‖ ≤ D_xu := by
  have hκ : 0 ≤ κ := by linarith
  have hsub_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  have hU_nn : 0 ≤ Umax := (norm_nonneg (u ⟨0, hh⟩)).trans (hu ⟨0, hh⟩)
  have hW_nn : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hU_le_D : Umax ≤ D_xu := by
    have hκ_sq : 1 ≤ κ ^ 2 := by nlinarith
    have hκU : Umax ≤ κ * Umax := by nlinarith
    exact (calc Umax = 1 * (1 * Umax + 0) / 1 := by ring
      _ ≤ κ ^ 2 * (κ * Umax + W) / α := by gcongr).trans hXD
  have hx_le : ‖windowStateVec plant h w t u‖ ≤ D_xu := by
    dsimp only [windowStateVec]
    calc _ ≤ ∑ j : Fin (h - 1), ‖Optimization.matMulVecEuc (plant.A ^ j.1)
            (Optimization.matMulVecEuc plant.B (u ⟨h - 2 - j.1, by omega⟩) +
              w ((t : ℤ) - 1 - j.1))‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin (h - 1), ‖plant.A ^ j.1‖ *
            ‖Optimization.matMulVecEuc plant.B (u ⟨h - 2 - j.1, by omega⟩) +
              w ((t : ℤ) - 1 - j.1)‖ :=
          Finset.sum_le_sum fun j _ ↦ Optimization.norm_matMulVecEuc_le _ _
      _ ≤ ∑ j : Fin (h - 1), (κ ^ 2 * (1 - α) ^ j.1) * (κ * Umax + W) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul (hA.norm_pow_le hκ hsub_nn j.1)
            (calc _ ≤ ‖Optimization.matMulVecEuc plant.B (u ⟨h - 2 - j.1, by omega⟩)‖ +
                  ‖w ((t : ℤ) - 1 - j.1)‖ := norm_add_le _ _
              _ ≤ ‖plant.B‖ * ‖u ⟨h - 2 - j.1, by omega⟩‖ + W :=
                  add_le_add (Optimization.norm_matMulVecEuc_le _ _) (hw _)
              _ ≤ κ * Umax + W := add_le_add (mul_le_mul hB (hu _) (norm_nonneg _) hκ) le_rfl)
            (norm_nonneg _) (by positivity)
      _ = κ ^ 2 * (κ * Umax + W) * ∑ k ∈ Finset.range (h - 1), (1 - α) ^ k := by
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ (κ ^ 2 * (1 - α) ^ k) * (κ * Umax + W)) (h - 1),
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ κ ^ 2 * (κ * Umax + W) * (1 / α) :=
          mul_le_mul_of_nonneg_left (Optimization.sum_one_sub_pow_le (h - 1) hα_pos hα_le)
            (by positivity)
      _ ≤ D_xu := by ring_nf at *; exact hXD
  exact ⟨hx_le, (hu ⟨h - 1, by omega⟩).trans hU_le_D⟩

/-- Local coordinatewise Lipschitz bound `G * D_xu * κ ^ 3` for `windowCostEval` on the `Umax`-box.
-/
theorem abs_windowCostEval_sub_le_of_coord {dx du h : ℕ}
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) {κ α Umax W G D_xu : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hXD : κ ^ 2 * (κ * Umax + W) / α ≤ D_xu)
    (hcx : ∀ x y a, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖a‖ ≤ D_xu →
      |c t x a - c t y a| ≤ G * D_xu * ‖x - y‖)
    (hcu : ∀ x a b, ‖x‖ ≤ D_xu → ‖a‖ ≤ D_xu → ‖b‖ ≤ D_xu →
      |c t x a - c t x b| ≤ G * D_xu * ‖a - b‖)
    (i : Fin h) {u v : Fin h → EuclideanSpace ℝ (Fin du)}
    (hu : ∀ k : Fin h, ‖u k‖ ≤ Umax) (hv : ∀ k : Fin h, ‖v k‖ ≤ Umax)
    (hdiff : ∀ j ≠ i, u j = v j) :
    |windowCostEval plant h c w t u - windowCostEval plant h c w t v| ≤
      G * D_xu * κ ^ 3 * ‖u i - v i‖ := by
  have hh : 1 ≤ h := Nat.one_le_of_lt i.isLt
  have hi_lt : i.1 < h := i.isLt
  have hκ : 0 ≤ κ := by linarith
  have hsub_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  have hsub_le : 1 - α ≤ 1 := sub_le_self 1 hα_pos.le
  obtain ⟨hxu_D, hu_last_D⟩ := norm_windowStateVec_le plant hh hA hα_pos hα_le hκ_one hB hw hXD hu t
  obtain ⟨hxv_D, hv_last_D⟩ := norm_windowStateVec_le plant hh hA hα_pos hα_le hκ_one hB hw hXD hv t
  have hU_le_D : Umax ≤ D_xu := by
    have hU_nn : 0 ≤ Umax := (norm_nonneg (u i)).trans (hu i)
    have hW_nn : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
    have hκ_sq : 1 ≤ κ ^ 2 := by nlinarith
    have hκU : Umax ≤ κ * Umax := by nlinarith
    exact (calc Umax = 1 * (1 * Umax + 0) / 1 := by ring
      _ ≤ κ ^ 2 * (κ * Umax + W) / α := by gcongr).trans hXD
  rw [windowCostEval_apply plant hh, windowCostEval_apply plant hh]
  change |c t (windowStateVec plant h w t u) (u ⟨h - 1, by omega⟩) -
      c t (windowStateVec plant h w t v) (v ⟨h - 1, by omega⟩)| ≤ _
  by_cases hi_last : i.1 = h - 1
  · have hi_eq : i = ⟨h - 1, by omega⟩ := Fin.ext hi_last
    rw [show windowStateVec plant h w t u = windowStateVec plant h w t v from
      Finset.sum_congr rfl fun j _ ↦ by
        have hj_lt : j.1 < h - 1 := j.isLt
        rw [hdiff ⟨h - 2 - j.1, by omega⟩ (fun heq ↦ by
          have hval := congrArg Fin.val heq; simp only at hval; omega)], ← hi_eq]
    have hc_le := hcu _ (u i) (v i) hxv_D (hi_eq ▸ hu_last_D) (hi_eq ▸ hv_last_D)
    by_cases huv : u i = v i
    · rw [huv]; simp
    · have hGD_nn : 0 ≤ G * D_xu := nonneg_of_mul_nonneg_left
        ((abs_nonneg _).trans hc_le) (norm_pos_iff.mpr (sub_ne_zero.mpr huv))
      exact hc_le.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hGD_nn (one_le_pow₀ hκ_one)) (norm_nonneg _))
  · rw [hdiff _ (fun heq ↦ hi_last (congrArg Fin.val heq).symm)]
    have hc_le := hcx _ _ (v ⟨h - 1, by omega⟩) hxu_D hxv_D hv_last_D
    let j₀ : Fin (h - 1) := ⟨h - 2 - i.1, by omega⟩
    have hx_sub : windowStateVec plant h w t u - windowStateVec plant h w t v =
        Optimization.matMulVecEuc (plant.A ^ j₀.1)
          (Optimization.matMulVecEuc plant.B (u i - v i)) := by
      dsimp only [windowStateVec]; rw [← Finset.sum_sub_distrib]
      have hsingle := Finset.sum_eq_single j₀ (f := fun j : Fin (h - 1) ↦
          Optimization.matMulVecEuc (plant.A ^ j.1)
            (Optimization.matMulVecEuc plant.B (u ⟨h - 2 - j.1, by omega⟩) +
              w ((t : ℤ) - 1 - j.1)) -
          Optimization.matMulVecEuc (plant.A ^ j.1)
            (Optimization.matMulVecEuc plant.B (v ⟨h - 2 - j.1, by omega⟩) +
              w ((t : ℤ) - 1 - j.1)))
        (fun j _ hj ↦ by
          have hj_lt : j.1 < h - 1 := j.isLt
          rw [hdiff ⟨h - 2 - j.1, by omega⟩ (fun heq ↦ hj (Fin.ext (by
            have hval := congrArg Fin.val heq; dsimp only [j₀]; simp only at hval ⊢; omega))),
            sub_self])
        (fun hj₀ ↦ (hj₀ (Finset.mem_univ j₀)).elim)
      rw [hsingle, show (⟨h - 2 - j₀.1, by omega⟩ : Fin h) = i by ext; dsimp only [j₀]; omega,
        ← matMulVecEuc_sub, add_sub_add_right_eq_sub, ← matMulVecEuc_sub]
    have hx_norm :
        ‖windowStateVec plant h w t u - windowStateVec plant h w t v‖ ≤ κ ^ 3 * ‖u i - v i‖ := by
      rw [hx_sub]
      calc _ ≤ κ ^ 3 * (1 - α) ^ j₀.1 * ‖u i - v i‖ :=
            norm_matMulVecEuc_pow_mul_le plant hA hκ hsub_nn hB j₀.1 (u i - v i)
        _ ≤ κ ^ 3 * 1 * ‖u i - v i‖ := by gcongr; exact pow_le_one₀ hsub_nn hsub_le
        _ = κ ^ 3 * ‖u i - v i‖ := by ring
    by_cases huv : u i = v i
    · rw [show u = v from funext fun j ↦ by
        by_cases hj : j = i <;> [exact hj ▸ huv; exact hdiff j hj]]; simp
    · have hcu_uv := hcu _ (u i) (v i) hxu_D ((hu i).trans hU_le_D) ((hv i).trans hU_le_D)
      have hGD_nn : 0 ≤ G * D_xu := nonneg_of_mul_nonneg_left
        ((abs_nonneg _).trans hcu_uv) (norm_pos_iff.mpr (sub_ne_zero.mpr huv))
      calc _ ≤ G * D_xu * ‖windowStateVec plant h w t u - windowStateVec plant h w t v‖ := hc_le
        _ ≤ G * D_xu * (κ ^ 3 * ‖u i - v i‖) := mul_le_mul_of_nonneg_left hx_norm hGD_nn
        _ = G * D_xu * κ ^ 3 * ‖u i - v i‖ := by ring

private lemma abs_windowCostEval_sub_sum_of_box {dx du h : ℕ}
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) {κ α Umax W G D_xu : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hXD : κ ^ 2 * (κ * Umax + W) / α ≤ D_xu)
    (hcx : ∀ x y a, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖a‖ ≤ D_xu →
      |c t x a - c t y a| ≤ G * D_xu * ‖x - y‖)
    (hcu : ∀ x a b, ‖x‖ ≤ D_xu → ‖a‖ ≤ D_xu → ‖b‖ ≤ D_xu →
      |c t x a - c t x b| ≤ G * D_xu * ‖a - b‖)
    {u v : Fin h → EuclideanSpace ℝ (Fin du)}
    (hu : ∀ k : Fin h, ‖u k‖ ≤ Umax) (hv : ∀ k : Fin h, ‖v k‖ ≤ Umax) :
    |windowCostEval plant h c w t u - windowCostEval plant h c w t v| ≤
      G * D_xu * κ ^ 3 * ∑ i : Fin h, ‖u i - v i‖ := by
  let path : ℕ → Fin h → EuclideanSpace ℝ (Fin du) := fun m j ↦ if (j : ℕ) < m then u j else v j
  have hpath_box : ∀ m : ℕ, ∀ j : Fin h, ‖path m j‖ ≤ Umax := fun m j ↦ by
    dsimp only [path]; split_ifs <;> [exact hu j; exact hv j]
  conv_lhs =>
    rw [show v = path 0 by ext j; simp [path], show u = path h by ext j; simp [path, j.isLt],
      ← Finset.sum_range_sub (fun m ↦ windowCostEval plant h c w t (path m)) h]
  calc _ ≤ ∑ m ∈ Finset.range h,
          |windowCostEval plant h c w t (path (m + 1)) -
            windowCostEval plant h c w t (path m)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range h,
          (if hm : m < h then G * D_xu * κ ^ 3 * ‖u ⟨m, hm⟩ - v ⟨m, hm⟩‖ else 0) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_range] at hm; rw [dite_eq_left hm]
        simpa [path] using abs_windowCostEval_sub_le_of_coord plant c w t hA hα_pos hα_le
          hκ_one hB hw hXD hcx hcu ⟨m, hm⟩ (hpath_box (m + 1)) (hpath_box m) fun j hj ↦ by
            have hne : (j : ℕ) ≠ m := fun hjm ↦ hj (Fin.ext hjm)
            simp only [path, Nat.lt_succ_iff_lt_or_eq, hne, or_false]
    _ = G * D_xu * κ ^ 3 * ∑ i : Fin h, ‖u i - v i‖ := by
        rw [← Fin.sum_univ_eq_sum_range
            (fun m : ℕ ↦ if hm : m < h then G * D_xu * κ ^ 3 * ‖u ⟨m, hm⟩ - v ⟨m, hm⟩‖ else 0) h,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]

/-- First-order randomized smoothing approximation bound
`|smoothedIdealCost plant h c w δ t M - windowCostEval plant h c w t (dacWindow h w t M)| ≤`
`|δ| * h * G * D_xu * κ ^ 3` (`lem:smooth` part 2). -/
theorem abs_smoothedIdealCost_sub_windowCostEval_le {dx du h : ℕ}
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (δ : ℝ) (t : ℕ) {κ α R W G D_xu : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hR : 0 ≤ R)
    {M : Fin h → Matrix (Fin du) (Fin dx) ℝ}
    (hM : M ∈ dacComparatorSetScaled h dx du κ α R)
    (hG : 0 ≤ G)
    (hXD : κ ^ 2 * (κ * (2 * R * κ ^ 4 * W / α + |δ|) + W) / α ≤ D_xu)
    (hcx : ∀ x y a, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖a‖ ≤ D_xu →
      |c t x a - c t y a| ≤ G * D_xu * ‖x - y‖)
    (hcu : ∀ x a b, ‖x‖ ≤ D_xu → ‖a‖ ≤ D_xu → ‖b‖ ≤ D_xu →
      |c t x a - c t x b| ≤ G * D_xu * ‖a - b‖) :
    |smoothedIdealCost plant h c w δ t M -
        windowCostEval plant h c w t (dacWindow h w t M)| ≤
      |δ| * (h : ℝ) * G * D_xu * κ ^ 3 := by
  have hκ : 0 ≤ κ := by linarith
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  let Umax : ℝ := 2 * R * κ ^ 4 * W / α + |δ|
  have hD_nn : 0 ≤ D_xu := (by positivity : 0 ≤ κ ^ 2 * (κ * Umax + W) / α).trans hXD
  let u₀ : Fin h → EuclideanSpace ℝ (Fin du) := dacWindow h w t M
  let K_box : Set (Fin h → EuclideanSpace ℝ (Fin du)) :=
    Set.pi Set.univ fun _ ↦ Metric.closedBall 0 1
  have hK_ae : ∀ᵐ z ∂Optimization.unitBallPiMeasure h du, z ∈ K_box := by
    filter_upwards [Optimization.ae_norm_coord_le_one_unitBallPiMeasure h du] with z hz k _
    exact mem_closedBall_zero_iff.mpr (hz k)
  have hz_box : ∀ z ∈ K_box, ∀ k : Fin h, ‖(u₀ + δ • z) k‖ ≤ Umax := fun z hz k ↦ by
    calc ‖(u₀ + δ • z) k‖ ≤ ‖u₀ k‖ + ‖δ • z k‖ := norm_add_le _ _
      _ ≤ 2 * R * κ ^ 4 * W / α + |δ| * 1 := by
          refine add_le_add (norm_dacControl_scaled_le hM hw hR hκ hα_pos hα_le hW _) ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hz k (mem_univ k)))
            (abs_nonneg δ)
      _ = Umax := by simp [Umax]
  have hdiff_box : ∀ z₁ ∈ K_box, ∀ z₂ ∈ K_box,
      |windowCostEval plant h c w t (u₀ + δ • z₂) -
        windowCostEval plant h c w t (u₀ + δ • z₁)| ≤
        G * D_xu * κ ^ 3 * (|δ| * (h : ℝ) * dist z₂ z₁) := fun z₁ hz₁ z₂ hz₂ ↦ by
    refine (abs_windowCostEval_sub_sum_of_box plant c w t hA hα_pos hα_le hκ_one hB hw hXD
      hcx hcu (hz_box z₂ hz₂) (hz_box z₁ hz₁)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∑ k : Fin h, ‖(u₀ + δ • z₂) k - (u₀ + δ • z₁) k‖
        = ∑ k : Fin h, |δ| * ‖z₂ k - z₁ k‖ := Finset.sum_congr rfl fun k _ ↦ by
          rw [show (u₀ + δ • z₂) k - (u₀ + δ • z₁) k = δ • (z₂ k - z₁ k) by
            simp only [Pi.add_apply, Pi.smul_apply]; module, norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _ : Fin h, |δ| * dist z₂ z₁ := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using norm_le_pi_norm (z₂ - z₁) k)
            (abs_nonneg δ)
      _ = |δ| * (h : ℝ) * dist z₂ z₁ := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hcont_on : ContinuousOn (fun z ↦ windowCostEval plant h c w t (u₀ + δ • z)) K_box := by
    rw [Metric.continuousOn_iff]; intro z₁ hz₁ ε hε
    let L_lip : ℝ := G * D_xu * κ ^ 3 * |δ| * (h : ℝ) + 1
    have hL_pos : 0 < L_lip := by positivity
    refine ⟨ε / L_lip, div_pos hε hL_pos, fun z₂ hz₂ hdist ↦ ?_⟩
    rw [Real.dist_eq]
    calc _ ≤ G * D_xu * κ ^ 3 * (|δ| * (h : ℝ) * dist z₂ z₁) := hdiff_box z₁ hz₁ z₂ hz₂
      _ = (G * D_xu * κ ^ 3 * (|δ| * (h : ℝ))) * dist z₂ z₁ := by ring
      _ ≤ L_lip * dist z₂ z₁ :=
          mul_le_mul_of_nonneg_right (by dsimp [L_lip]; linarith) dist_nonneg
      _ < L_lip * (ε / L_lip) := mul_lt_mul_of_pos_left hdist hL_pos
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'
  have haesm : AEStronglyMeasurable (fun z ↦ windowCostEval plant h c w t (u₀ + δ • z))
      (Optimization.unitBallPiMeasure h du) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hK_ae]
    exact hcont_on.aestronglyMeasurable
      (isClosed_set_pi fun _ _ ↦ isClosed_closedBall).measurableSet
  have hpoint : ∀ z ∈ K_box,
      |windowCostEval plant h c w t (u₀ + δ • z) - windowCostEval plant h c w t u₀| ≤
        |δ| * (h : ℝ) * G * D_xu * κ ^ 3 := fun z hz ↦ by
    have hdb := hdiff_box 0 (fun _ _ ↦ mem_closedBall_zero_iff.mpr (by simp)) z hz
    simp only [smul_zero, add_zero] at hdb
    calc _ ≤ G * D_xu * κ ^ 3 * (|δ| * (h : ℝ) * dist z 0) := hdb
      _ ≤ G * D_xu * κ ^ 3 * (|δ| * (h : ℝ) * 1) := by
          gcongr; rw [dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
          exact fun k ↦ mem_closedBall_zero_iff.mp (hz k (mem_univ k))
      _ = |δ| * (h : ℝ) * G * D_xu * κ ^ 3 := by ring
  have hint_sub : Integrable (fun z ↦ windowCostEval plant h c w t (u₀ + δ • z) -
      windowCostEval plant h c w t u₀) (Optimization.unitBallPiMeasure h du) :=
    Integrable.of_bound (haesm.sub aestronglyMeasurable_const)
      (|δ| * (h : ℝ) * G * D_xu * κ ^ 3) (by filter_upwards [hK_ae] with z hz; exact hpoint z hz)
  have hint_shift : Integrable (fun z ↦ windowCostEval plant h c w t (u₀ + δ • z))
      (Optimization.unitBallPiMeasure h du) := by
    rw [show (fun z ↦ windowCostEval plant h c w t (u₀ + δ • z)) =
        fun z ↦ (windowCostEval plant h c w t (u₀ + δ • z) -
          windowCostEval plant h c w t u₀) + windowCostEval plant h c w t u₀ from
      funext fun z ↦ (sub_add_cancel _ _).symm]
    exact hint_sub.add (integrable_const _)
  rw [smoothedIdealCost_def, Optimization.multiBallSmooth_apply]
  change |∫ z, windowCostEval plant h c w t (u₀ + δ • z) ∂Optimization.unitBallPiMeasure h du -
      windowCostEval plant h c w t u₀| ≤ _
  conv_lhs =>
    arg 1; arg 2
    rw [show windowCostEval plant h c w t u₀ = ∫ _ : Fin h → EuclideanSpace ℝ (Fin du),
        windowCostEval plant h c w t u₀ ∂Optimization.unitBallPiMeasure h du by
      rw [integral_const, probReal_univ, one_smul]]
  rw [← integral_sub hint_shift (integrable_const (windowCostEval plant h c w t u₀))]
  calc _ ≤ ∫ z, |windowCostEval plant h c w t (u₀ + δ • z) -
          windowCostEval plant h c w t u₀| ∂Optimization.unitBallPiMeasure h du :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ : Fin h → EuclideanSpace ℝ (Fin du),
          |δ| * (h : ℝ) * G * D_xu * κ ^ 3 ∂Optimization.unitBallPiMeasure h du :=
        integral_mono_ae hint_sub.abs (integrable_const _)
          (by filter_upwards [hK_ae] with z hz; exact hpoint z hz)
    _ = |δ| * (h : ℝ) * G * D_xu * κ ^ 3 := by rw [integral_const, probReal_univ, one_smul]

private lemma norm_windowStateCLM_sq_le {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (h : ℕ) {κ α : ℝ} (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (ξ : Fin h → EuclideanSpace ℝ (Fin du)) :
    ‖(windowStateCLM plant h ξ).1‖ ^ 2 + ‖(windowStateCLM plant h ξ).2‖ ^ 2 ≤
      (κ ^ 6 / α) * ∑ i : Fin h, ‖ξ i‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have hzero : windowStateCLM plant 0 ξ = (0, 0) := by apply Prod.ext <;> simp [windowStateCLM]
    rw [hzero]; simp
  · have hκ : 0 ≤ κ := by linarith
    have hsub_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
    have hsub_le : 1 - α ≤ 1 := sub_le_self 1 hα_pos.le
    have h1_le : ‖(windowStateCLM plant h ξ).1‖ ≤
        κ ^ 3 * ∑ j : Fin (h - 1), (1 - α) ^ j.1 * ‖ξ ⟨h - 2 - j.1, by omega⟩‖ := by
      change ‖∑ j : Fin (h - 1), Optimization.matMulVecEuc (plant.A ^ j.1)
        (Optimization.matMulVecEuc plant.B (ξ ⟨h - 2 - j.1, by omega⟩))‖ ≤ _
      calc _ ≤ ∑ j : Fin (h - 1), ‖Optimization.matMulVecEuc (plant.A ^ j.1)
              (Optimization.matMulVecEuc plant.B (ξ ⟨h - 2 - j.1, by omega⟩))‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin (h - 1), κ ^ 3 * (1 - α) ^ j.1 * ‖ξ ⟨h - 2 - j.1, by omega⟩‖ :=
            Finset.sum_le_sum fun j _ ↦ norm_matMulVecEuc_pow_mul_le plant hA hκ hsub_nn hB j.1 _
        _ = κ ^ 3 * ∑ j : Fin (h - 1), (1 - α) ^ j.1 * ‖ξ ⟨h - 2 - j.1, by omega⟩‖ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hcs :
        (∑ j : Fin (h - 1), (1 - α) ^ j.1 * ‖ξ ⟨h - 2 - j.1, by omega⟩‖) ^ 2 ≤
          (1 / α) * ∑ j : Fin (h - 1), ‖ξ ⟨h - 2 - j.1, by omega⟩‖ ^ 2 := by
      have hgeom : ∑ j : Fin (h - 1), ((1 - α) ^ j.1) ^ 2 ≤ 1 / α := by
        calc _ = ∑ j : Fin (h - 1), ((1 - α) ^ 2) ^ j.1 :=
              Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm j.1 2, pow_mul]
          _ ≤ ∑ j : Fin (h - 1), (1 - α) ^ j.1 := Finset.sum_le_sum fun j _ ↦
              pow_le_pow_left₀ (sq_nonneg _)
                (by rw [sq]; exact mul_le_of_le_one_right hsub_nn hsub_le) j.1
          _ = ∑ k ∈ Finset.range (h - 1), (1 - α) ^ k :=
              Fin.sum_univ_eq_sum_range (fun k ↦ (1 - α) ^ k) (h - 1)
          _ ≤ 1 / α := Optimization.sum_one_sub_pow_le (h - 1) hα_pos hα_le
      exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : Fin (h - 1) ↦ (1 - α) ^ j.1)
        (fun j : Fin (h - 1) ↦ ‖ξ ⟨h - 2 - j.1, by omega⟩‖)).trans
        (mul_le_mul_of_nonneg_right hgeom (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
    have h1_sq : ‖(windowStateCLM plant h ξ).1‖ ^ 2 ≤
        (κ ^ 6 / α) * ∑ j : Fin (h - 1), ‖ξ ⟨h - 2 - j.1, by omega⟩‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg (windowStateCLM plant h ξ).1) h1_le 2
      rw [mul_pow, show (κ ^ 3) ^ 2 = κ ^ 6 by ring] at hsq
      exact hsq.trans ((mul_le_mul_of_nonneg_left hcs (pow_nonneg hκ 6)).trans_eq (by ring))
    have hh1 : 1 ≤ h := hh; let last : Fin h := ⟨h - 1, by omega⟩
    have h2_eq : ‖(windowStateCLM plant h ξ).2‖ ^ 2 = ‖ξ last‖ ^ 2 := by
      simp [windowStateCLM, hh1, last]
    have hsplit_sum :
        (∑ j : Fin (h - 1), ‖ξ ⟨h - 2 - j.1, by omega⟩‖ ^ 2) + ‖ξ last‖ ^ 2 ≤
          ∑ i : Fin h, ‖ξ i‖ ^ 2 := by
      let f : Fin (h - 1) → Fin h := fun j ↦ ⟨h - 2 - j.1, by omega⟩
      have hinj : Function.Injective f := fun j₁ j₂ heq ↦
        Fin.ext (by have := congrArg Fin.val heq; simp only [f] at *; omega)
      have hnotmem : last ∉ Finset.univ.image f := by
        rw [Finset.mem_image]; rintro ⟨j, _, heq⟩
        have := congrArg Fin.val heq; simp only [f, last] at *; omega
      have himg : (∑ j : Fin (h - 1), ‖ξ (f j)‖ ^ 2) =
          ∑ i ∈ Finset.univ.image f, ‖ξ i‖ ^ 2 :=
        (Finset.sum_image (f := fun i : Fin h ↦ ‖ξ i‖ ^ 2) (fun _ _ _ _ heq ↦ hinj heq)).symm
      have hins : ∑ i ∈ insert last (Finset.univ.image f), ‖ξ i‖ ^ 2 =
          ‖ξ last‖ ^ 2 + ∑ i ∈ Finset.univ.image f, ‖ξ i‖ ^ 2 :=
        Finset.sum_insert hnotmem
      rw [himg, add_comm, ← hins]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ ↦ sq_nonneg (‖ξ i‖))
    have h1_le_coeff : 1 ≤ κ ^ 6 / α := by
      rw [le_div_iff₀ hα_pos, one_mul]; exact hα_le.trans (one_le_pow₀ hκ_one)
    calc ‖(windowStateCLM plant h ξ).1‖ ^ 2 + ‖(windowStateCLM plant h ξ).2‖ ^ 2
        ≤ (κ ^ 6 / α) * (∑ j : Fin (h - 1), ‖ξ ⟨h - 2 - j.1, by omega⟩‖ ^ 2) +
            1 * ‖ξ last‖ ^ 2 := by rw [h2_eq, one_mul]; exact add_le_add h1_sq le_rfl
      _ ≤ (κ ^ 6 / α) * (∑ j : Fin (h - 1), ‖ξ ⟨h - 2 - j.1, by omega⟩‖ ^ 2) +
            (κ ^ 6 / α) * ‖ξ last‖ ^ 2 := by gcongr
      _ ≤ (κ ^ 6 / α) * ∑ i : Fin h, ‖ξ i‖ ^ 2 := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left hsplit_sum (by positivity)

/-- `ℓ²`-bilinear gradient Lipschitz bound `2 * L * κ ^ 6 / α` for `windowCostEval` when `c t`
is `L`-smooth (`lem:smooth2`). -/
theorem l2_grad_lipschitz_windowCostEval {dx du : ℕ}
    (plant : Optimization.LinearPlant dx du) (h : ℕ)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) {κ α L : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hc_diff : Differentiable ℝ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c t p.1 p.2))
    (hc_lip : ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          c t z.1 z.2) p -
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          c t z.1 z.2) q) d| ≤
        L * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2)) :
    ∀ u v ξ : Fin h → EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (windowCostEval plant h c w t) u -
        fderiv ℝ (windowCostEval plant h c w t) v) ξ| ≤
        (2 * L * κ ^ 6 / α) * √(∑ i : Fin h, ‖u i - v i‖ ^ 2) *
          √(∑ i : Fin h, ‖ξ i‖ ^ 2) := by
  intro u v ξ
  let ctilde : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) → ℝ := fun p ↦ c t p.1 p.2
  let Φ : (Fin h → EuclideanSpace ℝ (Fin du)) →
      EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) :=
    fun x ↦ windowStateCLM plant h x + windowDistOffset plant h w t
  have hF_eq : windowCostEval plant h c w t = ctilde ∘ Φ :=
    funext fun x ↦ windowCostEval_eq_comp plant h c w t x
  have hfderiv_eq : ∀ x, fderiv ℝ (windowCostEval plant h c w t) x =
      (fderiv ℝ ctilde (Φ x)).comp (windowStateCLM plant h) := fun x ↦ by
    rw [hF_eq]; exact ((hc_diff (Φ x)).hasFDerivAt.comp x
      ((windowStateCLM plant h).hasFDerivAt.add_const (windowDistOffset plant h w t))).fderiv
  rw [hfderiv_eq u, hfderiv_eq v]; simp only [sub_apply, ContinuousLinearMap.comp_apply]
  have hΦ_sub : Φ u - Φ v = windowStateCLM plant h (u - v) := by
    simp only [Φ, add_sub_add_right_eq_sub, map_sub]
  have h1 := hc_lip (Φ u) (Φ v) (windowStateCLM plant h ξ)
  rw [show (Φ u).1 - (Φ v).1 = (Φ u - Φ v).1 from rfl,
    show (Φ u).2 - (Φ v).2 = (Φ u - Φ v).2 from rfl, hΦ_sub] at h1
  by_cases huv : u = v
  · subst huv; simp
  · have hdu_pos : 0 < du := by
      by_contra hdu0; have : du = 0 := by omega
      apply huv; ext i a; exact absurd a.isLt (by omega)
    have hL_nn : 0 ≤ L := by
      let e : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) :=
        (0, EuclideanSpace.single ⟨0, hdu_pos⟩ (1 : ℝ))
      have he1 : ‖e.1 - (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du)).1‖ ^ 2 +
          ‖e.2 - (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du)).2‖ ^ 2 = 1 := by
        simp [e]
      have he2 : ‖e.1‖ ^ 2 + ‖e.2‖ ^ 2 = 1 := by simp [e]
      have htest := hc_lip e 0 e
      rw [he1, he2, Real.sqrt_one, mul_one, mul_one] at htest
      exact (abs_nonneg _).trans htest
    have hκ : 0 ≤ κ := by linarith
    have hclm_sqrt : ∀ η : Fin h → EuclideanSpace ℝ (Fin du),
        √(‖(windowStateCLM plant h η).1‖ ^ 2 + ‖(windowStateCLM plant h η).2‖ ^ 2) ≤
          √(κ ^ 6 / α) * √(∑ i : Fin h, ‖η i‖ ^ 2) := fun η ↦ by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (norm_windowStateCLM_sq_le plant h hA hα_pos hα_le hκ_one hB η)
    have huv_sqrt :
        √(‖(windowStateCLM plant h (u - v)).1‖ ^ 2 +
            ‖(windowStateCLM plant h (u - v)).2‖ ^ 2) ≤
          √(κ ^ 6 / α) * √(∑ i : Fin h, ‖u i - v i‖ ^ 2) := by
      simpa only [Pi.sub_apply] using hclm_sqrt (u - v)
    have hξ_sqrt := hclm_sqrt ξ
    have hsq : √(κ ^ 6 / α) * √(κ ^ 6 / α) = κ ^ 6 / α := Real.mul_self_sqrt (by positivity)
    have h12 : L * κ ^ 6 / α ≤ 2 * L * κ ^ 6 / α := by
      rw [div_le_div_iff_of_pos_right hα_pos]; nlinarith [pow_nonneg hκ 6]
    calc |(fderiv ℝ ctilde (Φ u) - fderiv ℝ ctilde (Φ v)) (windowStateCLM plant h ξ)|
        ≤ L * √(‖(windowStateCLM plant h (u - v)).1‖ ^ 2 +
              ‖(windowStateCLM plant h (u - v)).2‖ ^ 2) *
            √(‖(windowStateCLM plant h ξ).1‖ ^ 2 + ‖(windowStateCLM plant h ξ).2‖ ^ 2) := h1
      _ ≤ L * (√(κ ^ 6 / α) * √(∑ i : Fin h, ‖u i - v i‖ ^ 2)) *
            (√(κ ^ 6 / α) * √(∑ i : Fin h, ‖ξ i‖ ^ 2)) := by gcongr
      _ = (L * κ ^ 6 / α) * √(∑ i : Fin h, ‖u i - v i‖ ^ 2) *
            √(∑ i : Fin h, ‖ξ i‖ ^ 2) := by
          calc _ = L * (√(κ ^ 6 / α) * √(κ ^ 6 / α)) *
                  √(∑ i : Fin h, ‖u i - v i‖ ^ 2) * √(∑ i : Fin h, ‖ξ i‖ ^ 2) := by ring
            _ = _ := by rw [hsq]; ring
      _ ≤ (2 * L * κ ^ 6 / α) * √(∑ i : Fin h, ‖u i - v i‖ ^ 2) *
            √(∑ i : Fin h, ‖ξ i‖ ^ 2) := by gcongr

/-- Second-order `O(δ^2)` randomized smoothing approximation bound for `L`-smooth stage costs
(`lem:smooth2`). -/
theorem abs_smoothedIdealCost_sub_windowCostEval_le_of_smooth {dx du : ℕ} [NeZero du]
    (plant : Optimization.LinearPlant dx du) (h : ℕ)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (δ : ℝ) (t : ℕ) {κ α L : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hc_diff : Differentiable ℝ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c t p.1 p.2))
    (hc_lip : ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          c t z.1 z.2) p -
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          c t z.1 z.2) q) d| ≤
        L * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2))
    (M : Fin h → Matrix (Fin du) (Fin dx) ℝ) :
    |smoothedIdealCost plant h c w δ t M -
        windowCostEval plant h c w t (dacWindow h w t M)| ≤
      L * κ ^ 6 * (h : ℝ) * δ ^ 2 / α := by
  have hF_diff : Differentiable ℝ (windowCostEval plant h c w t) := by
    have heq : windowCostEval plant h c w t =
        (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c t p.1 p.2) ∘
          fun x ↦ windowStateCLM plant h x + windowDistOffset plant h w t :=
      funext fun x ↦ windowCostEval_eq_comp plant h c w t x
    rw [heq]
    exact hc_diff.comp ((windowStateCLM plant h).differentiable.add (differentiable_const _))
  have hbound := Optimization.abs_multiBallSmooth_sub_le_of_l2_grad_lipschitz hF_diff
    (l2_grad_lipschitz_windowCostEval plant h c w t hA hα_pos hα_le hκ_one hB hc_diff hc_lip)
    δ (dacWindow h w t M)
  rw [smoothedIdealCost_def]; exact hbound.trans_eq (by ring)

private lemma differentiable_multiBallSmooth {h d : ℕ} (δ : ℝ)
    {F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ} (hF : ContDiff ℝ 1 F) :
    Differentiable ℝ (Optimization.multiBallSmooth δ F) := by
  intro u₀
  have hK : IsCompact (Set.pi Set.univ fun i : Fin h ↦ Metric.closedBall (u₀ i) (1 + |δ|)) :=
    isCompact_univ_pi fun i ↦ isCompact_closedBall (u₀ i) (1 + |δ|)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hF.continuous_fderiv one_ne_zero).continuousOn
  have hK_unit : IsCompact (Set.pi Set.univ fun _ : Fin h ↦ Metric.closedBall (0 :
      EuclideanSpace ℝ (Fin d)) 1) := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  have hshift_cont : Continuous (fun z : Fin h → EuclideanSpace ℝ (Fin d) ↦ u₀ + δ • z) :=
    continuous_const.add (continuous_id.const_smul δ)
  have hint_F : Integrable (fun z ↦ F (u₀ + δ • z)) (Optimization.unitBallPiMeasure h d) := by
    obtain ⟨CF, hCF⟩ := hK_unit.exists_bound_of_continuousOn
      (hF.continuous.comp hshift_cont).continuousOn
    refine Integrable.of_bound (hF.continuous.comp hshift_cont).aestronglyMeasurable CF ?_
    filter_upwards [Optimization.ae_norm_coord_le_one_unitBallPiMeasure h d] with z hz
    exact hCF z fun i _ ↦ mem_closedBall_zero_iff.mpr (hz i)
  have hint_F' :
      Integrable (fun z ↦ fderiv ℝ F (u₀ + δ • z)) (Optimization.unitBallPiMeasure h d) := by
    obtain ⟨CF', hCF'⟩ := hK_unit.exists_bound_of_continuousOn
      ((hF.continuous_fderiv one_ne_zero).comp hshift_cont).continuousOn
    refine Integrable.of_bound
      ((hF.continuous_fderiv one_ne_zero).comp hshift_cont).aestronglyMeasurable CF' ?_
    filter_upwards [Optimization.ae_norm_coord_le_one_unitBallPiMeasure h d] with z hz
    exact hCF' z fun i _ ↦ mem_closedBall_zero_iff.mpr (hz i)
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun u z ↦ F (u + δ • z)) (F' := fun u z ↦ fderiv ℝ F (u + δ • z))
    (bound := fun _ ↦ C) (Metric.ball_mem_nhds u₀ zero_lt_one)
    (Filter.Eventually.of_forall fun u ↦
      (hF.continuous.comp (continuous_const.add (continuous_id.const_smul δ))).aestronglyMeasurable)
    hint_F hint_F'.aestronglyMeasurable ?_ (integrable_const C) ?_
  · exact hderiv.differentiableAt
  · filter_upwards [Optimization.ae_norm_coord_le_one_unitBallPiMeasure h d] with z hz
    intro u hu; refine hC (u + δ • z) (Set.mem_pi.mpr fun i _ ↦ ?_)
    have hui : ‖u i - u₀ i‖ ≤ 1 := (norm_le_pi_norm (u - u₀) i).trans (mem_ball_iff_norm.mp hu).le
    rw [mem_closedBall_iff_norm, Pi.add_apply, Pi.smul_apply, add_sub_right_comm]
    calc ‖(u i - u₀ i) + δ • z i‖ ≤ ‖u i - u₀ i‖ + ‖δ • z i‖ := norm_add_le _ _
      _ = ‖u i - u₀ i‖ + |δ| * ‖z i‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 + |δ| * 1 := by gcongr; exact hz i
      _ = 1 + |δ| := by ring
  · exact ae_of_all _ fun z u _ ↦ by
      simpa [Function.comp_def] using
        (hF.differentiable one_ne_zero (u + δ • z)).hasFDerivAt.comp u
          ((hasFDerivAt_id u).add_const (δ • z))

private lemma hasFDerivAt_update_single {h d : ℕ}
    {Φ : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ} (hΦ : Differentiable ℝ Φ)
    (u₀ : Fin h → EuclideanSpace ℝ (Fin d)) (k : Fin h) :
    HasFDerivAt (fun uk ↦ Φ (Function.update u₀ k uk))
      ((fderiv ℝ Φ u₀).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin h ↦ EuclideanSpace ℝ (Fin d)) k))
      (u₀ k) := by
  rw [show (fun uk ↦ Φ (Function.update u₀ k uk)) =
      Φ ∘ fun uk ↦ u₀ + Pi.single k (uk - u₀ k) from by
    ext uk; congr 1; ext j; by_cases hj : j = k
    · subst hj; simp
    · simp [hj]]
  have haff : HasFDerivAt (fun uk ↦ u₀ + Pi.single k (uk - u₀ k))
      (ContinuousLinearMap.single ℝ (fun _ : Fin h ↦ EuclideanSpace ℝ (Fin d)) k) (u₀ k) := by
    simpa using ((ContinuousLinearMap.single ℝ (fun _ : Fin h ↦ EuclideanSpace ℝ (Fin d))
      k).hasFDerivAt.comp (u₀ k) ((hasFDerivAt_id (u₀ k)).sub_const (u₀ k))).const_add u₀
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ u₀) (u₀ + Pi.single k (u₀ k - u₀ k)) := by
    rw [show u₀ + Pi.single k (u₀ k - u₀ k) = u₀ by simp]; exact (hΦ u₀).hasFDerivAt
  simpa using hΦ'.comp (u₀ k) haff

/-- Exact Frobenius-space gradient identity for `smoothedIdealCost` (`proofs.tex:225`). -/
theorem hasGradientAt_smoothedIdealCost {dx du : ℕ} [NeZero du]
    (plant : Optimization.LinearPlant dx du) {h : ℕ} (_hh : 1 ≤ h)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {δ : ℝ} (hδ : 0 < δ) (t : ℕ)
    (hc : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c t p.1 p.2))
    (v : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) :
    HasGradientAt
      (fun y ↦ smoothedIdealCost plant h c w δ t ((frobEquiv h du dx).symm y))
      (smoothedIdealCostGrad plant h c w δ t ((frobEquiv h du dx).symm v))
      v := by
  have hF_cd : ContDiff ℝ 1 (windowCostEval plant h c w t) := by
    rw [show windowCostEval plant h c w t =
        (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c t p.1 p.2) ∘
          fun x ↦ (windowStateCLM plant h x + windowDistOffset plant h w t) from
      funext fun x ↦ windowCostEval_eq_comp plant h c w t x]
    exact hc.comp ((windowStateCLM plant h).contDiff.add contDiff_const)
  let Φ := Optimization.multiBallSmooth δ (windowCostEval plant h c w t)
  have hΦ_diff : Differentiable ℝ Φ := differentiable_multiBallSmooth δ hF_cd
  let L : EuclideanSpace ℝ (Fin h × Fin du × Fin dx) →L[ℝ]
      (Fin h → EuclideanSpace ℝ (Fin du)) :=
    LinearMap.toContinuousLinearMap
      ((dacWindowLM h w t).comp (frobEquiv h du dx).symm.toLinearMap)
  have hcomp :
      HasFDerivAt (fun y ↦ smoothedIdealCost plant h c w δ t ((frobEquiv h du dx).symm y))
        ((fderiv ℝ Φ (L v)).comp L) v := by
    rw [show (fun y ↦ smoothedIdealCost plant h c w δ t ((frobEquiv h du dx).symm y)) = Φ ∘ L from
      funext fun _ ↦ rfl]
    exact (hΦ_diff (L v)).hasFDerivAt.comp v L.hasFDerivAt
  let g_block : Fin h → EuclideanSpace ℝ (Fin du) := fun k ↦
    ((du : ℝ) / δ) •
      ∫ z : Fin h → EuclideanSpace ℝ (Fin du),
        ∫ ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin du)) 1,
          windowCostEval plant h c w t
            (fun m ↦ dacWindow h w t ((frobEquiv h du dx).symm v) m +
              δ • Function.update z k (ν : EuclideanSpace ℝ (Fin du)) m) •
            (ν : EuclideanSpace ℝ (Fin du))
        ∂Optimization.unitSphereMeasure du
      ∂Optimization.unitBallPiMeasure h du
  have hsum_coord : ∀ (s : Finset (Fin h)) (f : Fin h → EuclideanSpace ℝ (Fin du)) (a : Fin du),
      (∑ j ∈ s, f j) a = ∑ j ∈ s, f j a := fun s f a ↦ by
    induction s using Finset.cons_induction <;> simp [*]
  have hgrad_apply : ∀ Δv : EuclideanSpace ℝ (Fin h × Fin du × Fin dx),
      ⟪smoothedIdealCostGrad plant h c w δ t ((frobEquiv h du dx).symm v), Δv⟫ =
      (fderiv ℝ Φ (L v)) (L Δv) := by
    intro Δv
    have hΔv_sum : L Δv = ∑ k : Fin h, Pi.single k (L Δv k) := (Finset.univ_sum_single (L Δv)).symm
    have hcoord_fderiv : ∀ k : Fin h,
        fderiv ℝ Φ (L v) (Pi.single k (L Δv k)) = ⟪g_block k, L Δv k⟫ := fun k ↦ by
      have hupd_fderiv := hasFDerivAt_update_single hΦ_diff (L v) k
      have hhasgrad :
          HasGradientAt (fun uk ↦ Φ (Function.update (L v) k uk)) (g_block k) (L v k) := by
        rw [show g_block k = _ from
          (Optimization.gradient_multiBallSmooth_coord_eq hδ hF_cd (L v) k).symm]
        exact hupd_fderiv.differentiableAt.hasGradientAt
      simpa [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply] using
        DFunLike.congr_fun (hupd_fderiv.unique hhasgrad.hasFDerivAt) (L Δv k)
    rw [smoothedIdealCostGrad_def, map_sum, sum_inner]; symm
    calc (fderiv ℝ Φ (L v)) (L Δv)
        = (fderiv ℝ Φ (L v)) (∑ k : Fin h, Pi.single k (L Δv k)) := by rw [← hΔv_sum]
      _ = ∑ k : Fin h, ⟪g_block k, L Δv k⟫ := by simp_rw [map_sum, hcoord_fderiv]
      _ = ∑ k : Fin h, ⟪frobEquiv h du dx (fun j : Fin h ↦ outerProd (g_block k)
            (w (((t - (h - 1 - k.1) : ℕ) : ℤ) - (j.1 + 1 : ℕ)))), Δv⟫ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type]
          simp only [RCLike.inner_apply]
          have hLΔ_coord : ∀ a : Fin du, (L Δv k).ofLp a = ∑ j : Fin h,
              (Optimization.matMulVecEuc ((frobEquiv h du dx).symm Δv j)
                (w (((t - (h - 1 - k.1) : ℕ) : ℤ) - (j.1 + 1 : ℕ)))).ofLp a := fun a ↦ by
            rw [show L Δv k = ∑ j : Fin h, Optimization.matMulVecEuc
                ((frobEquiv h du dx).symm Δv j)
                (w (((t - (h - 1 - k.1) : ℕ) : ℤ) - (j.1 + 1 : ℕ))) by
              rw [show L Δv = dacWindow h w t ((frobEquiv h du dx).symm Δv) from rfl,
                dacWindow_apply, Optimization.dacControl_def]]
            exact hsum_coord Finset.univ _ a
          simp_rw [hLΔ_coord]; simp only [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Optimization.matMulVecEuc_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          change (frobEquiv h du dx).symm Δv j a b *
              w (((t - (h - 1 - k.1) : ℕ) : ℤ) - (j.1 + 1 : ℕ)) b *
              (starRingEnd ℝ) ((g_block k).ofLp a) =
            Δv.ofLp (j, a, b) * (starRingEnd ℝ) ((g_block k).ofLp a *
              w (((t - (h - 1 - k.1) : ℕ) : ℤ) - (j.1 + 1 : ℕ)) b)
          simp [show (frobEquiv h du dx).symm Δv j a b = Δv (j, a, b) from rfl, mul_assoc,
            mul_comm]
  rw [hasGradientAt_iff_hasFDerivAt, show
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
        (smoothedIdealCostGrad plant h c w δ t ((frobEquiv h du dx).symm v)) :
        EuclideanSpace ℝ (Fin h × Fin du × Fin dx) →L[ℝ] ℝ) =
      (fderiv ℝ Φ (L v)).comp L from ContinuousLinearMap.ext hgrad_apply]
  exact hcomp

end WindowAndSmoothing

/-! ### 4. Deterministic Bandit Gradient Norm and Cost-Tracking Bounds -/

section BanditGradAndCostTracking

/-- Deterministic single-sample bandit gradient estimator with per-block selector weight `sel`
(`algo:banditgpc` line 5, `lem:cost_tracking`). -/
noncomputable def banditGradEst {dw du : ℕ} (h : ℕ) (δ c_t : ℝ)
    (n : ℕ → EuclideanSpace ℝ (Fin du)) (w : ℤ → EuclideanSpace ℝ (Fin dw))
    (sel : Fin h → ℝ) (t : ℕ) :
    Fin h → Matrix (Fin du) (Fin dw) ℝ :=
  ((du : ℝ) / δ * c_t) • ∑ k : Fin h, sel k • fun j : Fin h ↦
    outerProd (n (t - (h - 1 - k.1))) (w (((t - (h - 1 - k.1) : ℕ) : ℤ) - (j.1 + 1 : ℕ)))

/-- Definitional unfolding of `banditGradEst`. -/
theorem banditGradEst_def {dw du : ℕ} (h : ℕ) (δ c_t : ℝ)
    (n : ℕ → EuclideanSpace ℝ (Fin du)) (w : ℤ → EuclideanSpace ℝ (Fin dw))
    (sel : Fin h → ℝ) (t : ℕ) :
    banditGradEst h δ c_t n w sel t =
      ((du : ℝ) / δ * c_t) • ∑ k : Fin h, sel k • fun j : Fin h ↦
        outerProd (n (t - (h - 1 - k.1)))
          (w (((t - (h - 1 - k.1) : ℕ) : ℤ) - (j.1 + 1 : ℕ))) := rfl

/-- Entrywise evaluation of `banditGradEst`. -/
@[simp, grind =] theorem banditGradEst_apply {dw du : ℕ} (h : ℕ) (δ c_t : ℝ)
    (n : ℕ → EuclideanSpace ℝ (Fin du)) (w : ℤ → EuclideanSpace ℝ (Fin dw))
    (sel : Fin h → ℝ) (t : ℕ) (j : Fin h) (a : Fin du) (b : Fin dw) :
    banditGradEst h δ c_t n w sel t j a b =
      ((du : ℝ) / δ * c_t) * ∑ k : Fin h,
        sel k * (n (t - (h - 1 - k.1)) a *
          w (((t - (h - 1 - k.1) : ℕ) : ℤ) - (j.1 + 1 : ℕ)) b) := by
  rw [banditGradEst_def, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_apply,
    Matrix.sum_apply]
  simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, outerProd_apply]

/-- Frobenius gradient norm upper bound `4 * du * h ^ 2 * W * C * D_xu ^ 2 / δ`
(`lem:cost_tracking`). -/
noncomputable def banditGradBound (du h : ℕ) (W C D_xu δ : ℝ) : ℝ :=
  4 * (du : ℝ) * (h : ℝ) ^ 2 * W * C * D_xu ^ 2 / δ

/-- Definitional unfolding of `banditGradBound`. -/
theorem banditGradBound_def (du h : ℕ) (W C D_xu δ : ℝ) :
    banditGradBound du h W C D_xu δ = 4 * (du : ℝ) * (h : ℝ) ^ 2 * W * C * D_xu ^ 2 / δ := rfl

/-- Frobenius norm bound on `banditGradEst` (`lem:cost_tracking`). -/
theorem norm_frobEquiv_banditGradEst_le {dw du h : ℕ} (hh : 1 ≤ h) {δ c_t W C D_xu : ℝ}
    (hδ : 0 < δ) (hW : 0 ≤ W) (hC : 0 ≤ C) (hD : 0 ≤ D_xu)
    (hc : |c_t| ≤ C * D_xu ^ 2)
    (n : ℕ → EuclideanSpace ℝ (Fin du)) (hn : ∀ s : ℕ, ‖n s‖ ≤ 1)
    (w : ℤ → EuclideanSpace ℝ (Fin dw)) (hw : ∀ s : ℤ, ‖w s‖ ≤ W)
    (sel : Fin h → ℝ) (hsel_nn : ∀ k : Fin h, 0 ≤ sel k)
    (hsel_sum : ∑ k : Fin h, sel k ≤ 4 * (h : ℝ)) (t : ℕ) :
    ‖frobEquiv h du dw (banditGradEst h δ c_t n w sel t)‖ ≤
      banditGradBound du h W C D_xu δ := by
  rw [banditGradEst_def, map_smul, map_sum, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_div, abs_of_nonneg (Nat.cast_nonneg du), abs_of_pos hδ]
  have hh_real : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hsqrt_le : √(h : ℝ) ≤ (h : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by simpa [sq] using le_self_pow₀ hh_real two_ne_zero⟩
  have hD2_nn : 0 ≤ D_xu ^ 2 := by simpa [sq] using mul_nonneg hD hD
  have hCD_nn : 0 ≤ C * D_xu ^ 2 := mul_nonneg hC hD2_nn
  have hsum_le :
      ‖∑ k : Fin h, sel k • frobEquiv h du dw (fun j : Fin h ↦
          outerProd (n (t - (h - 1 - k.1)))
            (w (((t - (h - 1 - k.1) : ℕ) : ℤ) - (j.1 + 1 : ℕ))))‖ ≤
        4 * (h : ℝ) ^ 2 * W := by
    calc _ ≤ ∑ k : Fin h, ‖sel k • frobEquiv h du dw (fun j : Fin h ↦
            outerProd (n (t - (h - 1 - k.1)))
              (w (((t - (h - 1 - k.1) : ℕ) : ℤ) - (j.1 + 1 : ℕ))))‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin h, sel k * ((h : ℝ) * W) := Finset.sum_le_sum fun k _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hsel_nn k)]
          exact mul_le_mul_of_nonneg_left
            ((norm_frobEquiv_outerProd_single_le (n (t - (h - 1 - k.1)))
              (fun j : Fin h ↦ w (((t - (h - 1 - k.1) : ℕ) : ℤ) - (j.1 + 1 : ℕ))) hW
              (fun j ↦ hw _)).trans (by calc _ ≤ (h : ℝ) * 1 * W := by gcongr; exact hn _
                _ = (h : ℝ) * W := by ring)) (hsel_nn k)
      _ = (∑ k : Fin h, sel k) * ((h : ℝ) * W) := (Finset.sum_mul _ _ _).symm
      _ ≤ (4 * (h : ℝ)) * ((h : ℝ) * W) :=
          mul_le_mul_of_nonneg_right hsel_sum (mul_nonneg (Nat.cast_nonneg h) hW)
      _ = 4 * (h : ℝ) ^ 2 * W := by ring
  calc (du : ℝ) / δ * |c_t| * ‖∑ k : Fin h, _‖
      ≤ ((du : ℝ) / δ * (C * D_xu ^ 2)) * (4 * (h : ℝ) ^ 2 * W) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) hsum_le
          (norm_nonneg _) (mul_nonneg (by positivity) hCD_nn)
    _ = banditGradBound du h W C D_xu δ := by rw [banditGradBound_def]; ring

private lemma norm_frobEquiv_delayedOGD_sub_le {h du dx : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (hM₀ : M₀ ∈ K)
    (η : ℝ) (hη : 0 ≤ η) (g : ℕ → EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    {Ghat : ℝ} (hg : ∀ s : ℕ, ‖g s‖ ≤ Ghat) {s r : ℕ} (hsr : s ≤ r) :
    ‖Optimization.delayedOGDTraj K M₀ η h g s -
      Optimization.delayedOGDTraj K M₀ η h g r‖ ≤
      ((r - s : ℕ) : ℝ) * (η * Ghat) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsr; rw [add_tsub_cancel_left]
  let Z := Optimization.delayedOGDTraj K M₀ η h g
  rw [show Z s - Z (s + d) = -∑ k ∈ Finset.range d, (Z (s + (k + 1)) - Z (s + k)) by
    rw [Finset.sum_range_sub (fun k ↦ Z (s + k)) d, add_zero, neg_sub], norm_neg]
  calc _ ≤ ∑ k ∈ Finset.range d, ‖Z (s + (k + 1)) - Z (s + k)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range d, η * Ghat := Finset.sum_le_sum fun k _ ↦ by
        simpa [Z, add_assoc] using
          Optimization.norm_delayedOGDTraj_succ_sub_le K hKne hKc hKconv M₀ hM₀ η hη h g hg (s + k)
    _ = (d : ℝ) * (η * Ghat) := by simp

private lemma norm_ldsTraj_sub_windowState_scaled_le {dx du h : ℕ}
    (plant : Optimization.LinearPlant dx du)
    {κ α D_xu : ℝ} (hA : Optimization.IsStronglyStable plant.A κ α)
    (hκ : 0 ≤ κ) (hsub_nn : 0 ≤ 1 - α)
    (u : ℕ → EuclideanSpace ℝ (Fin du)) (w : ℤ → EuclideanSpace ℝ (Fin dx))
    (hx_bound : ∀ s : ℕ, ‖Optimization.ldsTraj plant 0 u (fun k ↦ w k) s‖ ≤ D_xu)
    {t : ℕ} (ht : h - 1 ≤ t) :
    ‖Optimization.ldsTraj plant 0 u (fun k ↦ w k) t -
        Optimization.windowState plant h u (fun k ↦ w k) t‖ ≤
      κ ^ 2 * (1 - α) ^ (h - 1) * D_xu := by
  rw [Optimization.ldsTraj_zero_init_eq_sum, Optimization.windowState_def, Nat.min_eq_right ht]
  conv_lhs => arg 1; arg 1; arg 1; rw [show t = (h - 1) + (t - (h - 1)) by omega]
  rw [Finset.sum_range_add, add_sub_cancel_left, show
      (∑ m ∈ Finset.range (t - (h - 1)), Optimization.matMulVecEuc (plant.A ^ ((h - 1) + m))
        (Optimization.matMulVecEuc plant.B (u (t - 1 - ((h - 1) + m))) +
          w ↑(t - 1 - ((h - 1) + m)))) =
      Optimization.matMulVecEuc (plant.A ^ (h - 1))
        (Optimization.ldsTraj plant 0 u (fun k ↦ w k) (t - (h - 1))) by
    rw [Optimization.ldsTraj_zero_init_eq_sum, Optimization.matMulVecEuc_sum_right]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [show t - 1 - ((h - 1) + m) = t - (h - 1) - 1 - m by omega, pow_add,
        Optimization.matMulVecEuc_mul]]
  exact (Optimization.norm_matMulVecEuc_le _ _).trans ((mul_le_mul
    (hA.norm_pow_le hκ hsub_nn (h - 1)) (hx_bound (t - (h - 1))) (norm_nonneg _)
    (mul_nonneg (sq_nonneg κ) (pow_nonneg hsub_nn (h - 1)))).trans_eq (by ring))

private lemma norm_windowStateVec_sub_delayedOGD_le {dx du h : ℕ}
    (plant : Optimization.LinearPlant dx du)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (n : ℕ → EuclideanSpace ℝ (Fin du)) (δ : ℝ)
    {κ α W η Ghat : ℝ} (hA : Optimization.IsStronglyStable plant.A κ α)
    (hκ : 0 ≤ κ) (hsub_nn : 0 ≤ 1 - α) (hsub_le : 1 - α ≤ 1) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hW : 0 ≤ W) (hη : 0 ≤ η) (hGhat : 0 ≤ Ghat)
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (hM₀ : M₀ ∈ K)
    (g : ℕ → EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (hg : ∀ s : ℕ, ‖g s‖ ≤ Ghat) (t : ℕ) :
    let M : ℕ → Fin h → Matrix (Fin du) (Fin dx) ℝ :=
      fun s ↦ (frobEquiv h du dx).symm (Optimization.delayedOGDTraj K M₀ η h g s)
    let u : ℕ → EuclideanSpace ℝ (Fin du) :=
      fun s ↦ Optimization.dacControl h (M s) w s + δ • n s
    ‖windowStateVec plant h w t (fun k : Fin h ↦ u (t - (h - 1 - k.1))) -
        windowStateVec plant h w t
          (dacWindow h w t (M t) + δ • fun k : Fin h ↦ n (t - (h - 1 - k.1)))‖ ≤
      η * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat := by
  intro M u
  let v_on : Fin h → EuclideanSpace ℝ (Fin du) := fun k ↦ u (t - (h - 1 - k.1))
  let v_st : Fin h → EuclideanSpace ℝ (Fin du) :=
    dacWindow h w t (M t) + δ • fun k : Fin h ↦ n (t - (h - 1 - k.1))
  rw [show windowStateVec plant h w t v_on - windowStateVec plant h w t v_st =
      ∑ j : Fin (h - 1), Optimization.matMulVecEuc (plant.A ^ j.1)
        (Optimization.matMulVecEuc plant.B
          (v_on ⟨h - 2 - j.1, by omega⟩ - v_st ⟨h - 2 - j.1, by omega⟩)) by
    dsimp only [windowStateVec]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← matMulVecEuc_sub, add_sub_add_right_eq_sub, ← matMulVecEuc_sub]]
  calc _ ≤ ∑ j : Fin (h - 1), ‖Optimization.matMulVecEuc (plant.A ^ j.1)
          (Optimization.matMulVecEuc plant.B
            (v_on ⟨h - 2 - j.1, by omega⟩ - v_st ⟨h - 2 - j.1, by omega⟩))‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin (h - 1), κ ^ 3 * ((h : ℝ) * W * ((h : ℝ) * (η * Ghat))) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        let s_j : ℕ := t - (h - 1 - (h - 2 - j.1))
        refine (norm_matMulVecEuc_pow_mul_le plant hA hκ hsub_nn hB j.1 _).trans ?_
        rw [mul_assoc (κ ^ 3)]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hκ 3)
        calc (1 - α) ^ j.1 * ‖v_on ⟨h - 2 - j.1, by omega⟩ - v_st ⟨h - 2 - j.1, by omega⟩‖
            ≤ 1 * ‖v_on ⟨h - 2 - j.1, by omega⟩ - v_st ⟨h - 2 - j.1, by omega⟩‖ :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hsub_nn hsub_le) (norm_nonneg _)
          _ = ‖∑ i : Fin h, Optimization.matMulVecEuc (M s_j i - M t i)
                (w ((s_j : ℤ) - (i.1 + 1 : ℕ)))‖ := by
              rw [one_mul]; congr 1
              simp only [v_on, v_st, Pi.add_apply, Pi.smul_apply, dacWindow_apply, s_j, u]
              rw [add_sub_add_right_eq_sub, Optimization.dacControl_def,
                Optimization.dacControl_def, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_; ext a
              simp only [PiLp.sub_apply, Optimization.matMulVecEuc_apply, Matrix.sub_apply,
                sub_mul, Finset.sum_sub_distrib]
          _ ≤ ∑ i : Fin h, ‖Optimization.matMulVecEuc (M s_j i - M t i)
                (w ((s_j : ℤ) - (i.1 + 1 : ℕ)))‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin h, ‖M s_j i - M t i‖ * ‖w ((s_j : ℤ) - (i.1 + 1 : ℕ))‖ :=
              Finset.sum_le_sum fun i _ ↦ Optimization.norm_matMulVecEuc_le _ _
          _ ≤ ∑ _ : Fin h, ((h : ℝ) * (η * Ghat)) * W := Finset.sum_le_sum fun i _ ↦ by
              have hMi : ‖M s_j i - M t i‖ ≤ (h : ℝ) * (η * Ghat) := by
                calc ‖(M s_j - M t) i‖ ≤ ‖frobEquiv h du dx (M s_j - M t)‖ :=
                      norm_matrix_le_norm_frobEquiv (M s_j - M t) i
                  _ = ‖Optimization.delayedOGDTraj K M₀ η h g s_j -
                        Optimization.delayedOGDTraj K M₀ η h g t‖ := by
                      simp [M, map_sub, (frobEquiv h du dx).apply_symm_apply]
                  _ ≤ ((t - s_j : ℕ) : ℝ) * (η * Ghat) :=
                      norm_frobEquiv_delayedOGD_sub_le K hKne hKc hKconv
                        M₀ hM₀ η hη g hg (Nat.sub_le _ _)
                  _ ≤ (h : ℝ) * (η * Ghat) := mul_le_mul_of_nonneg_right
                      (by exact_mod_cast (by omega : t - s_j ≤ h)) (mul_nonneg hη hGhat)
              exact mul_le_mul hMi (hw _) (norm_nonneg _) (by positivity)
          _ = (h : ℝ) * W * ((h : ℝ) * (η * Ghat)) := by
              simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    _ ≤ (h : ℝ) * (κ ^ 3 * ((h : ℝ) * W * ((h : ℝ) * (η * Ghat)))) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le h 1) (by positivity)
    _ = η * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat := by ring

/-- Stage cost tracking error bound along a delayed projected OGD trajectory (`lem:lem6-cassel`
part 3 + `lem:cost_track`). -/
theorem abs_cost_sub_windowCostEval_le {dx du h : ℕ}
    (plant : Optimization.LinearPlant dx du) (hh : 1 ≤ h)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (n : ℕ → EuclideanSpace ℝ (Fin du))
    {κ α W δ R G D_xu T η Ghat : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hn : ∀ s : ℕ, ‖n s‖ ≤ 1)
    (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hG : 0 ≤ G)
    (hXD : stateEnvelope κ α W δ R ≤ D_xu)
    (hcx : ∀ s x y v, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c s x v - c s y v| ≤ G * D_xu * ‖x - y‖)
    (hT : 0 < T) (hexp : (2 * κ ^ 3 * T : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (hη : 0 ≤ η)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R)
    (g : ℕ → EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hg : ∀ s : ℕ, ‖g s‖ ≤ Ghat) {t : ℕ} (ht : h - 1 ≤ t) :
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
    let M : ℕ → Fin h → Matrix (Fin du) (Fin dx) ℝ :=
      fun s ↦ (frobEquiv h du dx).symm (Optimization.delayedOGDTraj K M₀ η h g s)
    let u : ℕ → EuclideanSpace ℝ (Fin du) :=
      fun s ↦ Optimization.dacControl h (M s) w s + δ • n s
    let x : ℕ → EuclideanSpace ℝ (Fin dx) :=
      Optimization.ldsTraj plant 0 u (fun k ↦ w k)
    |c t (x t) (u t) -
        windowCostEval plant h c w t
          (dacWindow h w t (M t) + δ • fun k : Fin h ↦ n (t - (h - 1 - k.1)))| ≤
      G * D_xu ^ 2 / T + η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat := by
  intro K M u x
  have hK := frobEquiv_image_props h du dx (κ := κ) (by linarith [hκ_one])
    (sub_nonneg.mpr hα_le) hR
  have hκ : 0 ≤ κ := by linarith
  have hsub_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  have hsub_le : 1 - α ≤ 1 := sub_le_self 1 hα_pos.le
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hGhat : 0 ≤ Ghat := (norm_nonneg (g 0)).trans (hg 0)
  have hM_mem : ∀ s : ℕ, M s ∈ dacComparatorSetScaled h dx du κ α R := fun s ↦ by
    rcases Optimization.delayedOGDTraj_mem K hK.1 hK.2.1 hK.2.2 M₀ hM₀ η h g s with
      ⟨M', hM', hEq⟩
    exact (by dsimp only [M]; rw [← hEq, (frobEquiv h du dx).symm_apply_apply] : M s = M') ▸ hM'
  obtain ⟨hu_bound, hx_bound, hUX⟩ :=
    norm_ldsTraj_scaled_le hA hα_pos hα_le hκ_one hB hw hn hδ hR hM_mem (fun _ ↦ rfl)
  have hD_nn : 0 ≤ D_xu :=
    zero_le_one.trans ((le_max_right _ 1).trans ((stateEnvelope_def κ α W δ R).symm ▸ hXD))
  let v_on : Fin h → EuclideanSpace ℝ (Fin du) := fun k ↦ u (t - (h - 1 - k.1))
  let v_st : Fin h → EuclideanSpace ℝ (Fin du) :=
    dacWindow h w t (M t) + δ • fun k : Fin h ↦ n (t - (h - 1 - k.1))
  have hwin_on_D : ‖Optimization.windowState plant h u (fun k ↦ w k) t‖ ≤ D_xu :=
    (Optimization.norm_windowState_le h hA hα_pos hα_le hκ hB hu_bound (fun k ↦ hw k)
      (by rw [controlEnvelope_def]; positivity) hW t).trans ((le_max_left _ _).trans hXD)
  have hterm1 : |c t (x t) (u t) - windowCostEval plant h c w t v_on| ≤ G * D_xu ^ 2 / T := by
    rw [windowCostEval_eq_windowCost plant hh c u w ht, Optimization.windowCost_def]
    have hpow_le : (1 - α) ^ (h - 1) ≤ (2 * κ ^ 3 * T)⁻¹ :=
      ((pow_le_pow_left₀ hsub_nn (Real.one_sub_le_exp_neg α) (h - 1)).trans_eq
        (by rw [← Real.exp_nat_mul, mul_neg])).trans
        (by rw [Real.exp_neg]; exact inv_anti₀ (by positivity) hexp)
    calc _ ≤ G * D_xu * ‖x t - Optimization.windowState plant h u (fun k ↦ w k) t‖ :=
          hcx t _ _ _ ((hx_bound t).trans hXD) hwin_on_D ((hu_bound t).trans (hUX.trans hXD))
      _ ≤ G * D_xu * (κ ^ 2 * (1 - α) ^ (h - 1) * D_xu) :=
          mul_le_mul_of_nonneg_left (norm_ldsTraj_sub_windowState_scaled_le plant hA hκ hsub_nn u w
            (fun s ↦ (hx_bound s).trans hXD) ht) (mul_nonneg hG hD_nn)
      _ ≤ G * D_xu ^ 2 * κ ^ 2 * (2 * κ ^ 3 * T)⁻¹ :=
          (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq' (by ring)
      _ ≤ G * D_xu ^ 2 / T := by
          have hκ_ne : κ ≠ 0 := by linarith
          have hT_ne : T ≠ 0 := hT.ne'
          rw [show G * D_xu ^ 2 * κ ^ 2 * (2 * κ ^ 3 * T)⁻¹ =
              (G * D_xu ^ 2 / T) * (1 / (2 * κ)) by field_simp]
          exact mul_le_of_le_one_right (by positivity)
            (div_le_one_of_le₀ (by linarith) (by linarith))
  have hv_st_bound : ∀ k : Fin h, ‖v_st k‖ ≤ controlEnvelope κ α W δ R := fun k ↦ by
    have hn_k : ‖δ • n (t - (h - 1 - k.1))‖ ≤ δ * 1 := by
      rw [norm_smul, Real.norm_of_nonneg hδ]; exact mul_le_mul_of_nonneg_left (hn _) hδ
    rw [controlEnvelope_def]; simp only [v_st, Pi.add_apply, Pi.smul_apply, dacWindow_apply]
    exact (norm_add_le _ _).trans
      ((add_le_add (norm_dacControl_scaled_le (hM_mem t) hw hR hκ hα_pos hα_le hW _) hn_k).trans_eq
        (by ring))
  have hterm2 : |windowCostEval plant h c w t v_on - windowCostEval plant h c w t v_st| ≤
      η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat := by
    rw [windowCostEval_apply plant hh, windowCostEval_apply plant hh]
    change |c t (windowStateVec plant h w t v_on) (v_on ⟨h - 1, by omega⟩) -
        c t (windowStateVec plant h w t v_st) (v_st ⟨h - 1, by omega⟩)| ≤ _
    rw [show v_on ⟨h - 1, by omega⟩ = u t by simp [v_on], show v_st ⟨h - 1, by omega⟩ = u t by
      simp [v_st, Pi.add_apply, Pi.smul_apply, dacWindow_apply, u]]
    exact (hcx t _ _ (u t) ((windowStateVec_eq_windowState plant h u w ht) ▸ hwin_on_D)
      (norm_windowStateVec_le plant hh hA hα_pos hα_le hκ_one hB hw
        ((le_max_left _ _).trans hXD) hv_st_bound t).1
      ((hu_bound t).trans (hUX.trans hXD))).trans
      ((mul_le_mul_of_nonneg_left (norm_windowStateVec_sub_delayedOGD_le plant w n δ hA hκ hsub_nn
        hsub_le hB hw hW hη hGhat K hK.1 hK.2.1 hK.2.2 M₀ hM₀ g hg t)
        (mul_nonneg hG hD_nn)).trans_eq (by ring))
  exact (abs_sub_le (c t (x t) (u t)) _ _).trans (add_le_add hterm1 hterm2)
end BanditGradAndCostTracking
end Papers.arxiv_2305_17552
