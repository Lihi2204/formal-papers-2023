module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunbochen Tang, Anuradha M. Annaswamy,
   "Indirect Adaptive Optimal Control in the Presence of Input Saturation", arXiv:2303.06221,
   https://arxiv.org/abs/2303.06221. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06221.PersistentExcitation
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Problem Formulation and Linear Feedback Policy Evaluation for Saturated LQT Control

Formalization under standard Lean axioms of Sections II and III.A of Sunbochen Tang and
Anuradha M. Annaswamy, *Indirect Adaptive Optimal Control in the Presence of Input Saturation*,
`arXiv:2303.06221`:

1. **Plant dynamics, radial Euclidean ball saturation, and finite-horizon LQT cost**:
   `admissibleBall`, `satScale`, `ballSat`, `norm_ballSat_sub_ballSat_le`, `printedInputSat`,
   `printedInputSat_notMem_admissibleBall_fin2`, `effInputMatrix`, `plantRHS`, `linearPlantRHS`,
   `terminalCost`, `stageCost`, `lqtCost`, `IsIsotropicControlWeight`, and
   `IsKnownDesiredTrajectory`.
2. **Affine feedback policy evaluation and unconstrained optimal LQT**:
   `linearFeedback`, `quadValue`, `closedLoopMatrix`, `policyEvalS2RHS`, `policyEvalS1RHS`,
   `policyEvalS0RHS`, `IsPolicyEvalSol`, `IsPrintedPolicyEvalSol`,
   `hasDerivAt_quadValue_of_isPolicyEvalSol`, `lqtCost_eq_quadValue_of_isPolicyEvalSol`,
   `printedPolicyEval_ne_lqtCost_fin2`, `ucGainK1`, `ucGainK0`, `ucGainK0_noLam`, `ucOptControl`,
   `IsUnconstrainedLQTSol`, `lqtCost_eq_quadValue_add_integral_sub_ucOptControl`,
   `quadValue_le_lqtCost_of_isUnconstrainedLQTSol`, and `unconstrainedLQT_noLam_suboptimal_fin1`.

## Source correspondence

Anchored to `main.tex` (lines 97–186):
- `\label{equ:plant}`, `\label{equ:LQT_uncertain_model}`: `effInputMatrix`, `plantRHS`,
  `linearPlantRHS`.
- `\label{equ:input_sat}`, `\label{equ:LQT_uncertain_2}`: `admissibleBall`, `satScale`, `ballSat`,
  `printedInputSat`, `printedInputSat_notMem_admissibleBall_fin2`.
- `\label{equ:cost_function}`, `\label{equ:LQT_uncertain_1}`: `terminalCost`, `stageCost`,
  `lqtCost`.
- `\label{assum:R_diagonal}`, `\label{assum:known_xd}`: `IsIsotropicControlWeight`,
  `IsKnownDesiredTrajectory`.
- `\label{equ:uc_opt_u}` and Remark 1: `ucGainK1`, `ucGainK0`, `ucGainK0_noLam`, `ucOptControl`,
  `IsUnconstrainedLQTSol`, `lqtCost_eq_quadValue_add_integral_sub_ucOptControl`,
  `quadValue_le_lqtCost_of_isUnconstrainedLQTSol`, `unconstrainedLQT_noLam_suboptimal_fin1`.
- `\label{equ:HJB_policy_eval}`,
  `\label{equ:policy_eval_2}`: `linearFeedback`, `quadValue`, `closedLoopMatrix`,
  `policyEvalS2RHS`, `policyEvalS1RHS`, `policyEvalS0RHS`, `IsPolicyEvalSol`,
  `IsPrintedPolicyEvalSol`, `hasDerivAt_quadValue_of_isPolicyEvalSol`,
  `lqtCost_eq_quadValue_of_isPolicyEvalSol`, `printedPolicyEval_ne_lqtCost_fin2`.

## Formalization notes

Two statement discrepancies in Sections II and III.A of `arXiv:2303.06221` are witnessed here:
1. In `\label{equ:input_sat}`, the outer branch prints `(\|u\| / u_max) u` instead of the radial
   projection `(u_max / \|u\|) u` (`printedInputSat_notMem_admissibleBall_fin2`).
2. In `\label{prop: policy_evaluation}` (and Remark 1 for `K₀`), the `K₀` terms in the `S₁` and
   `S₀` differential equations omit `B_p \Lambda`
   (`printedPolicyEval_ne_lqtCost_fin2`, `unconstrainedLQT_noLam_suboptimal_fin1`).
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Matrix Set
open scoped InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2303_06221

/-! ### Part 1: Section II — Admissible ball, radial saturation, plant & LQT cost -/

/-- Closed Euclidean ball of radius `u_max` centered at the origin in `EuclideanSpace ℝ (Fin n_u)`,
representing the admissible control input set. -/
noncomputable def admissibleBall (n_u : ℕ) (u_max : ℝ) : Set (EuclideanSpace ℝ (Fin n_u)) :=
  Metric.closedBall 0 u_max

/-- Definitional unfolding of `admissibleBall`. -/
theorem admissibleBall_def (n_u : ℕ) (u_max : ℝ) :
    admissibleBall n_u u_max = Metric.closedBall 0 u_max := rfl

/-- Membership in `admissibleBall` is equivalent to Euclidean norm at most `u_max`. -/
@[simp, grind =]
theorem mem_admissibleBall_iff {n_u : ℕ} {u_max : ℝ} {u : EuclideanSpace ℝ (Fin n_u)} :
    u ∈ admissibleBall n_u u_max ↔ ‖u‖ ≤ u_max := by simp [admissibleBall_def]

/-- The zero control input belongs to `admissibleBall` whenever `0 ≤ u_max`. -/
theorem zero_mem_admissibleBall {n_u : ℕ} {u_max : ℝ} (hu : 0 ≤ u_max) :
    (0 : EuclideanSpace ℝ (Fin n_u)) ∈ admissibleBall n_u u_max := by simpa using hu

/-- `admissibleBall` is nonempty whenever `0 ≤ u_max`. -/
theorem nonempty_admissibleBall {n_u : ℕ} {u_max : ℝ} (hu : 0 ≤ u_max) :
    (admissibleBall n_u u_max).Nonempty := ⟨0, zero_mem_admissibleBall hu⟩

/-- `admissibleBall` is closed in `EuclideanSpace ℝ (Fin n_u)`. -/
theorem isClosed_admissibleBall (n_u : ℕ) (u_max : ℝ) :
    IsClosed (admissibleBall n_u u_max) := Metric.isClosed_closedBall

/-- `admissibleBall` is convex over `ℝ`. -/
theorem convex_admissibleBall (n_u : ℕ) (u_max : ℝ) :
    Convex ℝ (admissibleBall n_u u_max) := convex_closedBall 0 u_max

/-- `admissibleBall` is compact in finite-dimensional `EuclideanSpace ℝ (Fin n_u)`. -/
theorem isCompact_admissibleBall (n_u : ℕ) (u_max : ℝ) :
    IsCompact (admissibleBall n_u u_max) := isCompact_closedBall 0 u_max

/-- Scalar radial saturation factor `1` inside the ball of radius `u_max` and `u_max / ‖u‖`
outside. -/
noncomputable def satScale {n_u : ℕ} (u_max : ℝ) (u : EuclideanSpace ℝ (Fin n_u)) : ℝ :=
  if ‖u‖ ≤ u_max then 1 else u_max / ‖u‖

/-- Definitional unfolding of `satScale`. -/
theorem satScale_def {n_u : ℕ} (u_max : ℝ) (u : EuclideanSpace ℝ (Fin n_u)) :
    satScale u_max u = if ‖u‖ ≤ u_max then 1 else u_max / ‖u‖ := rfl

/-- Radial Euclidean ball saturation projecting `u` onto the closed ball of radius `u_max`. -/
noncomputable def ballSat {n_u : ℕ} (u_max : ℝ) (u : EuclideanSpace ℝ (Fin n_u)) :
    EuclideanSpace ℝ (Fin n_u) :=
  if ‖u‖ ≤ u_max then u else (u_max / ‖u‖) • u

/-- Definitional unfolding of `ballSat`. -/
theorem ballSat_def {n_u : ℕ} (u_max : ℝ) (u : EuclideanSpace ℝ (Fin n_u)) :
    ballSat u_max u = if ‖u‖ ≤ u_max then u else (u_max / ‖u‖) • u := rfl

/-- Factorization `ballSat u_max u = satScale u_max u • u`. -/
theorem ballSat_eq_satScale_smul {n_u : ℕ} (u_max : ℝ) (u : EuclideanSpace ℝ (Fin n_u)) :
    ballSat u_max u = satScale u_max u • u := by
  rw [ballSat_def, satScale_def]; split_ifs <;> simp

/-- Radial saturation fixes the origin when `0 ≤ u_max`. -/
@[simp]
theorem ballSat_zero {n_u : ℕ} {u_max : ℝ} (hu : 0 ≤ u_max) :
    ballSat u_max (0 : EuclideanSpace ℝ (Fin n_u)) = 0 := by simp [ballSat_def, hu]

/-- Radial saturation acts as the identity when `‖u‖ ≤ u_max`. -/
theorem ballSat_of_norm_le {n_u : ℕ} {u_max : ℝ} {u : EuclideanSpace ℝ (Fin n_u)}
    (h : ‖u‖ ≤ u_max) : ballSat u_max u = u := ite_eq_left h

/-- Radial saturation rescales `u` by `u_max / ‖u‖` when `u_max < ‖u‖`. -/
theorem ballSat_of_lt_norm {n_u : ℕ} {u_max : ℝ} {u : EuclideanSpace ℝ (Fin n_u)}
    (h : u_max < ‖u‖) : ballSat u_max u = (u_max / ‖u‖) • u := ite_eq_right (not_le.mpr h)

/-- For `0 ≤ u_max`, `ballSat u_max u = u` holds if and only if `‖u‖ ≤ u_max`. -/
theorem ballSat_eq_self_iff {n_u : ℕ} {u_max : ℝ} (hu : 0 ≤ u_max)
    {u : EuclideanSpace ℝ (Fin n_u)} : ballSat u_max u = u ↔ ‖u‖ ≤ u_max := by
  refine ⟨fun heq ↦ ?_, ballSat_of_norm_le⟩
  by_contra hlt
  replace hlt : u_max < ‖u‖ := not_le.mp hlt
  have hpos : 0 < ‖u‖ := hu.trans_lt hlt
  have hn := congrArg norm (ballSat_of_lt_norm hlt ▸ heq)
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hu hpos.le), div_mul_cancel₀ _ hpos.ne'] at hn
  linarith

/-- The Euclidean norm of `ballSat u_max u` never exceeds `u_max` when `0 ≤ u_max`. -/
theorem norm_ballSat_le {n_u : ℕ} {u_max : ℝ} (hu : 0 ≤ u_max)
    (u : EuclideanSpace ℝ (Fin n_u)) : ‖ballSat u_max u‖ ≤ u_max := by
  rw [ballSat_def]; split_ifs with h
  · exact h
  · have hpos : 0 < ‖u‖ := hu.trans_lt (not_le.mp h)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hu hpos.le), div_mul_cancel₀ _ hpos.ne']

/-- `ballSat u_max u` always lies in `admissibleBall n_u u_max` when `0 ≤ u_max`. -/
theorem ballSat_mem_admissibleBall {n_u : ℕ} {u_max : ℝ} (hu : 0 ≤ u_max)
    (u : EuclideanSpace ℝ (Fin n_u)) : ballSat u_max u ∈ admissibleBall n_u u_max :=
  mem_admissibleBall_iff.mpr (norm_ballSat_le hu u)

/-- Outside the ball of radius `u_max ≥ 0`, `ballSat u_max u` has exact norm `u_max`. -/
theorem norm_ballSat_eq {n_u : ℕ} {u_max : ℝ} (hu : 0 ≤ u_max)
    {u : EuclideanSpace ℝ (Fin n_u)} (hlt : u_max < ‖u‖) : ‖ballSat u_max u‖ = u_max := by
  have hpos : 0 < ‖u‖ := hu.trans_lt hlt
  rw [ballSat_of_lt_norm hlt, norm_smul, Real.norm_of_nonneg (div_nonneg hu hpos.le),
    div_mul_cancel₀ _ hpos.ne']

/-- For `0 < u_max`, the radial saturation factor `satScale u_max u` is strictly positive. -/
theorem satScale_pos {n_u : ℕ} {u_max : ℝ} (hu : 0 < u_max)
    (u : EuclideanSpace ℝ (Fin n_u)) : 0 < satScale u_max u := by
  rw [satScale_def]; split_ifs with h
  · exact zero_lt_one
  · exact div_pos hu (hu.trans (not_le.mp h))

/-- For `0 ≤ u_max`, the radial saturation factor satisfies `satScale u_max u ≤ 1`. -/
theorem satScale_le_one {n_u : ℕ} {u_max : ℝ} (hu : 0 ≤ u_max)
    (u : EuclideanSpace ℝ (Fin n_u)) : satScale u_max u ≤ 1 := by
  rw [satScale_def]; split_ifs with h
  · exact le_rfl
  · have hlt : u_max < ‖u‖ := not_le.mp h
    exact div_le_one_of_le₀ hlt.le (hu.trans_lt hlt).le

/-- Uniform lower bound `min 1 (u_max / M) ≤ satScale u_max u` on any norm ball
`‖u‖ ≤ M` with `0 < u_max` (strictly positive when `0 < M`). -/
theorem satScale_ge_of_norm_le {n_u : ℕ} {u_max M : ℝ} (hu : 0 < u_max)
    {u : EuclideanSpace ℝ (Fin n_u)} (hbound : ‖u‖ ≤ M) :
    min 1 (u_max / M) ≤ satScale u_max u := by
  rw [satScale_def]; split_ifs with h
  · exact min_le_left 1 (u_max / M)
  · exact (min_le_right 1 (u_max / M)).trans
      (div_le_div_of_nonneg_left hu.le (hu.trans (not_le.mp h)) hbound)

/-- Radial saturation onto `admissibleBall n_u u_max` coincides with the Euclidean metric
projection `Optimization.weightedProj (admissibleBall n_u u_max) 1` whenever `0 ≤ u_max`. -/
theorem ballSat_eq_weightedProj {n_u : ℕ} {u_max : ℝ} (hu : 0 ≤ u_max)
    (u : EuclideanSpace ℝ (Fin n_u)) :
    ballSat u_max u = Optimization.weightedProj (admissibleBall n_u u_max) 1 u := by
  rw [Optimization.eq_weightedProj_iff (nonempty_admissibleBall hu)
    (isClosed_admissibleBall n_u u_max) (convex_admissibleBall n_u u_max) Matrix.PosDef.one]
  refine ⟨ballSat_mem_admissibleBall hu u, fun y hy ↦ ?_⟩
  rw [mem_admissibleBall_iff] at hy
  simp only [Optimization.weightedInner_def, Matrix.toLpLin_one, LinearMap.id_apply]
  by_cases hle : ‖u‖ ≤ u_max
  · simp [ballSat_of_norm_le hle]
  · have hlt : u_max < ‖u‖ := not_le.mp hle
    have hpos : 0 < ‖u‖ := hu.trans_lt hlt
    have hdiff : u - ballSat u_max u = (1 - u_max / ‖u‖) • u := by
      rw [ballSat_of_lt_norm hlt, sub_smul, one_smul]
    have hc_pos : 0 ≤ 1 - u_max / ‖u‖ := sub_nonneg.mpr (div_le_one_of_le₀ hlt.le hpos.le)
    rw [hdiff, real_inner_smul_left, inner_sub_right, ballSat_of_lt_norm hlt,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hcs : ⟪u, y⟫_ℝ ≤ ‖u‖ * u_max :=
      (real_inner_le_norm u y).trans (mul_le_mul_of_nonneg_left hy hpos.le)
    have hcancel : u_max / ‖u‖ * ‖u‖ ^ 2 = ‖u‖ * u_max := by field_simp [hpos.ne']
    rw [hcancel]; exact mul_nonpos_of_nonneg_of_nonpos hc_pos (by linarith)

/-- Global `1`-Lipschitz nonexpansiveness of `ballSat` for `0 ≤ u_max`. -/
theorem norm_ballSat_sub_ballSat_le {n_u : ℕ} {u_max : ℝ} (hu : 0 ≤ u_max)
    (u v : EuclideanSpace ℝ (Fin n_u)) :
    ‖ballSat u_max u - ballSat u_max v‖ ≤ ‖u - v‖ := by
  set C := admissibleBall n_u u_max
  set pu := Optimization.weightedProj C 1 u
  set pv := Optimization.weightedProj C 1 v
  rw [ballSat_eq_weightedProj hu u, ballSat_eq_weightedProj hu v]
  have hpu := (Optimization.eq_weightedProj_iff (nonempty_admissibleBall hu)
    (isClosed_admissibleBall n_u u_max) (convex_admissibleBall n_u u_max) Matrix.PosDef.one).mp
    (rfl : pu = Optimization.weightedProj C 1 u)
  have hpv := (Optimization.eq_weightedProj_iff (nonempty_admissibleBall hu)
    (isClosed_admissibleBall n_u u_max) (convex_admissibleBall n_u u_max) Matrix.PosDef.one).mp
    (rfl : pv = Optimization.weightedProj C 1 v)
  have h1_vi : ⟪u - pu, pv - pu⟫_ℝ ≤ 0 := by
    simpa [Optimization.weightedInner_def] using hpu.2 pv hpv.1
  have h2_vi : ⟪v - pv, pu - pv⟫_ℝ ≤ 0 := by
    simpa [Optimization.weightedInner_def] using hpv.2 pu hpu.1
  have hsum : ⟪(u - v) - (pu - pv), pu - pv⟫_ℝ ≥ 0 := by
    have hrew : (u - v) - (pu - pv) = (u - pu) - (v - pv) := by abel
    have hneg : pv - pu = -(pu - pv) := by abel
    rw [hneg, inner_neg_right] at h1_vi; rw [hrew, inner_sub_left]; linarith
  have hinner : ‖pu - pv‖ ^ 2 ≤ ⟪u - v, pu - pv⟫_ℝ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hsum; linarith
  have hsq : ‖pu - pv‖ ^ 2 ≤ ‖u - v‖ * ‖pu - pv‖ := hinner.trans (real_inner_le_norm _ _)
  by_cases hzero : ‖pu - pv‖ = 0
  · rw [hzero]; exact norm_nonneg _
  · have hpos : 0 < ‖pu - pv‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero); nlinarith

/-- Literal outer-branch formula `(‖u‖ / u_max) • u` printed in the source saturation display. -/
noncomputable def printedInputSat {n_u : ℕ} (u_max : ℝ) (u : EuclideanSpace ℝ (Fin n_u)) :
    EuclideanSpace ℝ (Fin n_u) :=
  if ‖u‖ ≤ u_max then u else (‖u‖ / u_max) • u

/-- Statement-discrepancy witness on `Fin 2`: for `u_max = 8` and `u = !₂[10, 0]`, the printed
formula `printedInputSat 8 u` has norm `25 / 2 > 8` and exits `admissibleBall 2 8`, whereas
`ballSat 8 u` lies in `admissibleBall 2 8`. -/
theorem printedInputSat_notMem_admissibleBall_fin2 :
    let u : EuclideanSpace ℝ (Fin 2) := !₂[(10 : ℝ), 0]
    printedInputSat 8 u ∉ admissibleBall 2 8 ∧ ballSat 8 u ∈ admissibleBall 2 8 := by
  intro u
  have hu_norm : ‖u‖ = 10 := by rw [EuclideanSpace.norm_eq]; simp [u, Fin.sum_univ_two]
  refine ⟨?_, ballSat_mem_admissibleBall (by norm_num) u⟩
  rw [mem_admissibleBall_iff, printedInputSat, hu_norm]
  norm_num [norm_smul, hu_norm]

/-- Effective control input matrix `B_p * Matrix.diagonal lam`. -/
def effInputMatrix {n_x n_u : ℕ} (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ) :
    Matrix (Fin n_x) (Fin n_u) ℝ := B_p * Matrix.diagonal lam

/-- Definitional unfolding of `effInputMatrix`. -/
theorem effInputMatrix_def {n_x n_u : ℕ} (B_p : Matrix (Fin n_x) (Fin n_u) ℝ)
    (lam : Fin n_u → ℝ) : effInputMatrix B_p lam = B_p * Matrix.diagonal lam := rfl

/-- Saturated plant right-hand side `A_p x + B_p Λ ballSat(u)`. -/
noncomputable def plantRHS {n_x n_u : ℕ} (A_p : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ) (u_max : ℝ)
    (x : EuclideanSpace ℝ (Fin n_x)) (u : EuclideanSpace ℝ (Fin n_u)) :
    EuclideanSpace ℝ (Fin n_x) :=
  A_p.toEuclideanLin x + (effInputMatrix B_p lam).toEuclideanLin (ballSat u_max u)

/-- Definitional unfolding of `plantRHS`. -/
theorem plantRHS_def {n_x n_u : ℕ} (A_p : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ) (u_max : ℝ)
    (x : EuclideanSpace ℝ (Fin n_x)) (u : EuclideanSpace ℝ (Fin n_u)) :
    plantRHS A_p B_p lam u_max x u =
      A_p.toEuclideanLin x + (effInputMatrix B_p lam).toEuclideanLin (ballSat u_max u) := rfl

/-- Unsaturated linear plant right-hand side `A_p x + B_p Λ u`. -/
noncomputable def linearPlantRHS {n_x n_u : ℕ} (A_p : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (x : EuclideanSpace ℝ (Fin n_x)) (u : EuclideanSpace ℝ (Fin n_u)) :
    EuclideanSpace ℝ (Fin n_x) :=
  A_p.toEuclideanLin x + (effInputMatrix B_p lam).toEuclideanLin u

/-- Definitional unfolding of `linearPlantRHS`. -/
theorem linearPlantRHS_def {n_x n_u : ℕ} (A_p : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (x : EuclideanSpace ℝ (Fin n_x)) (u : EuclideanSpace ℝ (Fin n_u)) :
    linearPlantRHS A_p B_p lam x u =
      A_p.toEuclideanLin x + (effInputMatrix B_p lam).toEuclideanLin u := rfl

/-- `plantRHS` equals `linearPlantRHS` evaluated on the saturated control `ballSat u_max u`. -/
@[simp]
theorem plantRHS_eq_linearPlantRHS_ballSat {n_x n_u : ℕ} (A_p : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ) (u_max : ℝ)
    (x : EuclideanSpace ℝ (Fin n_x)) (u : EuclideanSpace ℝ (Fin n_u)) :
    plantRHS A_p B_p lam u_max x u = linearPlantRHS A_p B_p lam x (ballSat u_max u) := rfl

/-- For admissible inputs `u ∈ admissibleBall n_u u_max`, `plantRHS` coincides with
`linearPlantRHS`. -/
theorem plantRHS_eq_linearPlantRHS_of_mem_admissibleBall {n_x n_u : ℕ}
    (A_p : Matrix (Fin n_x) (Fin n_x) ℝ) (B_p : Matrix (Fin n_x) (Fin n_u) ℝ)
    (lam : Fin n_u → ℝ) {u_max : ℝ} (x : EuclideanSpace ℝ (Fin n_x))
    {u : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ admissibleBall n_u u_max) :
    plantRHS A_p B_p lam u_max x u = linearPlantRHS A_p B_p lam x u := by
  rw [plantRHS_eq_linearPlantRHS_ballSat, ballSat_of_norm_le (mem_admissibleBall_iff.mp hu)]

/-- Quadratic terminal tracking penalty `(x - x_d_t1)ᵀ Q_f (x - x_d_t1)`. -/
noncomputable def terminalCost {n_x : ℕ} (Q_f : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x_d_t1 x : EuclideanSpace ℝ (Fin n_x)) : ℝ :=
  Optimization.weightedNormSq Q_f (x - x_d_t1)

/-- Definitional unfolding of `terminalCost`. -/
theorem terminalCost_def {n_x : ℕ} (Q_f : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x_d_t1 x : EuclideanSpace ℝ (Fin n_x)) :
    terminalCost Q_f x_d_t1 x = Optimization.weightedNormSq Q_f (x - x_d_t1) := rfl

/-- Quadratic tracking stage cost `(x - x_d(τ))ᵀ Q (x - x_d(τ)) + uᵀ R u`. -/
noncomputable def stageCost {n_x n_u : ℕ} (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (x_d : ℝ → EuclideanSpace ℝ (Fin n_x))
    (x : EuclideanSpace ℝ (Fin n_x)) (u : EuclideanSpace ℝ (Fin n_u)) (τ : ℝ) : ℝ :=
  Optimization.weightedNormSq Q (x - x_d τ) + Optimization.weightedNormSq R u

/-- Definitional unfolding of `stageCost`. -/
theorem stageCost_def {n_x n_u : ℕ} (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (x_d : ℝ → EuclideanSpace ℝ (Fin n_x))
    (x : EuclideanSpace ℝ (Fin n_x)) (u : EuclideanSpace ℝ (Fin n_u)) (τ : ℝ) :
    stageCost Q R x_d x u τ =
      Optimization.weightedNormSq Q (x - x_d τ) + Optimization.weightedNormSq R u := rfl

/-- Finite-horizon Bolza linear-quadratic tracking cost over `[t₀, t₁]`. -/
noncomputable def lqtCost {n_x n_u : ℕ} (Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (x_d : ℝ → EuclideanSpace ℝ (Fin n_x)) (t₀ t₁ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n_x)) (u : ℝ → EuclideanSpace ℝ (Fin n_u)) : ℝ :=
  terminalCost Q_f (x_d t₁) (x t₁) + ∫ τ in t₀..t₁, stageCost Q R x_d (x τ) (u τ) τ

/-- Definitional unfolding of `lqtCost`. -/
theorem lqtCost_def {n_x n_u : ℕ} (Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (x_d : ℝ → EuclideanSpace ℝ (Fin n_x)) (t₀ t₁ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n_x)) (u : ℝ → EuclideanSpace ℝ (Fin n_u)) :
    lqtCost Q_f Q R x_d t₀ t₁ x u =
      terminalCost Q_f (x_d t₁) (x t₁) + ∫ τ in t₀..t₁, stageCost Q R x_d (x τ) (u τ) τ := rfl

/-- Nonnegativity of `terminalCost` for positive semidefinite `Q_f`. -/
theorem terminalCost_nonneg {n_x : ℕ} {Q_f : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQf : Q_f.PosSemidef) (x_d_t1 x : EuclideanSpace ℝ (Fin n_x)) :
    0 ≤ terminalCost Q_f x_d_t1 x := Optimization.weightedNormSq_nonneg hQf _

/-- Nonnegativity of `stageCost` for positive semidefinite `Q` and `R`. -/
theorem stageCost_nonneg {n_x n_u : ℕ} {Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    {R : Matrix (Fin n_u) (Fin n_u) ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (x_d : ℝ → EuclideanSpace ℝ (Fin n_x)) (x : EuclideanSpace ℝ (Fin n_x))
    (u : EuclideanSpace ℝ (Fin n_u)) (τ : ℝ) : 0 ≤ stageCost Q R x_d x u τ :=
  add_nonneg (Optimization.weightedNormSq_nonneg hQ _) (Optimization.weightedNormSq_nonneg hR _)

/-- Nonnegativity of `lqtCost` on `[t₀, t₁]` (`t₀ ≤ t₁`) for positive semidefinite weights. -/
theorem lqtCost_nonneg {n_x n_u : ℕ} {Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    {R : Matrix (Fin n_u) (Fin n_u) ℝ} (hQf : Q_f.PosSemidef) (hQ : Q.PosSemidef)
    (hR : R.PosSemidef) (x_d : ℝ → EuclideanSpace ℝ (Fin n_x)) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (x : ℝ → EuclideanSpace ℝ (Fin n_x)) (u : ℝ → EuclideanSpace ℝ (Fin n_u)) :
    0 ≤ lqtCost Q_f Q R x_d t₀ t₁ x u :=
  add_nonneg (terminalCost_nonneg hQf _ _)
    (intervalIntegral.integral_nonneg ht fun τ _ ↦ stageCost_nonneg hQ hR x_d (x τ) (u τ) τ)

/-- Isotropic control weight condition asserting `R = R_u • 1` for some scalar `R_u > 0`. -/
def IsIsotropicControlWeight {n_u : ℕ} (R : Matrix (Fin n_u) (Fin n_u) ℝ) : Prop :=
  ∃ R_u : ℝ, 0 < R_u ∧ R = R_u • (1 : Matrix (Fin n_u) (Fin n_u) ℝ)

/-- Definitional unfolding of `IsIsotropicControlWeight`. -/
theorem isIsotropicControlWeight_def {n_u : ℕ} (R : Matrix (Fin n_u) (Fin n_u) ℝ) :
    IsIsotropicControlWeight R =
      (∃ R_u : ℝ, 0 < R_u ∧ R = R_u • (1 : Matrix (Fin n_u) (Fin n_u) ℝ)) := rfl

/-- Logical equivalence for `IsIsotropicControlWeight`. -/
@[simp, grind =]
theorem isIsotropicControlWeight_iff {n_u : ℕ} {R : Matrix (Fin n_u) (Fin n_u) ℝ} :
    IsIsotropicControlWeight R ↔
      ∃ R_u : ℝ, 0 < R_u ∧ R = R_u • (1 : Matrix (Fin n_u) (Fin n_u) ℝ) := Iff.rfl

/-- Every isotropic control weight matrix `R = R_u • 1` (`R_u > 0`) is positive definite. -/
theorem IsIsotropicControlWeight.posDef {n_u : ℕ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    (hR : IsIsotropicControlWeight R) : R.PosDef := by
  rcases hR with ⟨R_u, hRu, rfl⟩; exact Matrix.PosDef.one.smul hRu

/-- Every isotropic control weight matrix `R = R_u • 1` (`R_u > 0`) is symmetric. -/
theorem IsIsotropicControlWeight.isSymm {n_u : ℕ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    (hR : IsIsotropicControlWeight R) : R.IsSymm := by
  rcases hR with ⟨R_u, _, rfl⟩; simp [Matrix.IsSymm]

/-- Assumption 2: the exogenous desired tracking trajectory
`x_d : ℝ → EuclideanSpace ℝ (Fin n_x)` is continuously differentiable (`ContDiff ℝ 1 x_d`) with
known derivative `x_d'`. -/
def IsKnownDesiredTrajectory {n_x : ℕ} (x_d x_d' : ℝ → EuclideanSpace ℝ (Fin n_x)) : Prop :=
  ContDiff ℝ 1 x_d ∧ ∀ t : ℝ, HasDerivAt x_d (x_d' t) t

/-- Definitional unfolding of `IsKnownDesiredTrajectory`. -/
theorem isKnownDesiredTrajectory_def {n_x : ℕ} (x_d x_d' : ℝ → EuclideanSpace ℝ (Fin n_x)) :
    IsKnownDesiredTrajectory x_d x_d' = (ContDiff ℝ 1 x_d ∧ ∀ t : ℝ, HasDerivAt x_d (x_d' t) t) :=
  rfl

/-- Logical equivalence for `IsKnownDesiredTrajectory`. -/
@[simp, grind =]
theorem isKnownDesiredTrajectory_iff {n_x : ℕ} {x_d x_d' : ℝ → EuclideanSpace ℝ (Fin n_x)} :
    IsKnownDesiredTrajectory x_d x_d' ↔ ContDiff ℝ 1 x_d ∧ ∀ t : ℝ, HasDerivAt x_d (x_d' t) t :=
  Iff.rfl

/-- Under `IsKnownDesiredTrajectory`, `x_d` is globally continuous. -/
theorem IsKnownDesiredTrajectory.continuous {n_x : ℕ}
    {x_d x_d' : ℝ → EuclideanSpace ℝ (Fin n_x)} (hxd : IsKnownDesiredTrajectory x_d x_d') :
    Continuous x_d := hxd.1.continuous

/-- Under `IsKnownDesiredTrajectory`, `x_d` is continuous on every set `s : Set ℝ`. -/
theorem IsKnownDesiredTrajectory.continuousOn {n_x : ℕ}
    {x_d x_d' : ℝ → EuclideanSpace ℝ (Fin n_x)} (hxd : IsKnownDesiredTrajectory x_d x_d')
    (s : Set ℝ) : ContinuousOn x_d s := hxd.continuous.continuousOn

/-- Under `IsKnownDesiredTrajectory`, `x_d'` is continuous. -/
theorem IsKnownDesiredTrajectory.continuous_deriv {n_x : ℕ}
    {x_d x_d' : ℝ → EuclideanSpace ℝ (Fin n_x)} (hxd : IsKnownDesiredTrajectory x_d x_d') :
    Continuous x_d' := by
  have hderiv : x_d' = deriv x_d := funext fun t ↦ (hxd.2 t).deriv.symm
  rw [hderiv]; exact hxd.1.continuous_deriv le_rfl

/-! ### Part 2: Section III.A — Affine feedback policy evaluation and Remark 1 -/

section MatrixCalculusHelpers

private theorem inner_toEuclideanLin_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ :=
  Optimization.isAdjointPair_toEuclideanLin_transpose M x y

private theorem toEuclideanLin_mul_apply {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- Continuous linear map induced by a real matrix on `EuclideanSpace`. -/
noncomputable def matCLM {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  M.toEuclideanLin.toContinuousLinearMap

/-- Definitional evaluation of `matCLM`. -/
theorem matCLM_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    matCLM M v = M.toEuclideanLin v := rfl

/-- Operator-norm bound on `M.toEuclideanLin v`. -/
theorem norm_toEuclideanLin_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ‖M.toEuclideanLin v‖ ≤ ‖matCLM M‖ * ‖v‖ :=
  (matCLM M).le_opNorm v

/-- Composition of `matCLM` matches matrix multiplication. -/
theorem matCLM_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    matCLM (A * B) = (matCLM A).comp (matCLM B) := by ext v; simp [matCLM_apply]

/-- Submultiplicativity of `‖matCLM ·‖`. -/
theorem norm_matCLM_mul_le {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) : ‖matCLM (A * B)‖ ≤ ‖matCLM A‖ * ‖matCLM B‖ :=
  (matCLM_mul A B).symm ▸ ContinuousLinearMap.opNorm_comp_le _ _

/-- Transpose invariance of the Euclidean operator norm `‖matCLM Mᵀ‖ = ‖matCLM M‖`. -/
theorem norm_matCLM_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖matCLM Mᵀ‖ = ‖matCLM M‖ := by
  have hadj : matCLM Mᵀ = ContinuousLinearMap.adjoint (matCLM M) := by
    apply ContinuousLinearMap.ext; intro x; apply ext_inner_left ℝ; intro y
    rw [ContinuousLinearMap.adjoint_inner_right, matCLM_apply, matCLM_apply,
      ← inner_toEuclideanLin_left]
  rw [hadj, LinearIsometryEquiv.norm_map]

/-- Continuous linear map packaging `matCLM : Matrix (Fin m) (Fin n) ℝ →L[ℝ] (...)`. -/
noncomputable def matToCLMCLM {m n : ℕ} :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
  { toLinearMap :=
      { toFun := matCLM
        map_add' := fun A B ↦ by ext v i; simp [matCLM_apply, Matrix.toLpLin_apply]
        map_smul' := fun c A ↦ by ext v i; simp [matCLM_apply, Matrix.toLpLin_apply] }
    cont :=
      ({ toFun := matCLM
         map_add' := fun A B ↦ by ext v i; simp [matCLM_apply, Matrix.toLpLin_apply]
         map_smul' := fun c A ↦ by ext v i; simp [matCLM_apply, Matrix.toLpLin_apply] } :
        Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] _).continuous_of_finiteDimensional }

/-- Continuity of `matCLM` with respect to the matrix entry topology. -/
theorem continuous_matCLM {m n : ℕ} : Continuous (matCLM (m := m) (n := n)) :=
  (matToCLMCLM (m := m) (n := n)).continuous

/-- Product rule for `τ ↦ (M τ).toEuclideanLin (x τ)`. -/
theorem hasDerivAt_toEuclideanLin_apply {m n : ℕ}
    {M : ℝ → Matrix (Fin m) (Fin n) ℝ} {dM : Matrix (Fin m) (Fin n) ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {dx : EuclideanSpace ℝ (Fin n)} {τ : ℝ}
    (hM : HasDerivAt M dM τ) (hx : HasDerivAt x dx τ) :
    HasDerivAt (fun s ↦ (M s).toEuclideanLin (x s))
      (dM.toEuclideanLin (x τ) + (M τ).toEuclideanLin dx) τ := by
  have hpi : HasDerivAt (fun s ↦ (EuclideanSpace.equiv (Fin m) ℝ) ((M s).toEuclideanLin (x s)))
      (EuclideanSpace.equiv (Fin m) ℝ (dM.toEuclideanLin (x τ) + (M τ).toEuclideanLin dx)) τ := by
    rw [hasDerivAt_pi]; intro i
    have hsum : HasDerivAt (fun s ↦ ∑ j : Fin n, M s i j * x s j)
        (∑ j : Fin n, (dM i j * x τ j + M τ i j * dx j)) τ :=
      HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j).mul
          ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
            τ hx)
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp [EuclideanSpace.equiv, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    · simp only [Finset.sum_add_distrib, EuclideanSpace.equiv,
        PiLp.continuousLinearEquiv_apply, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct]
  refine ((EuclideanSpace.equiv (Fin m) ℝ).symm.hasFDerivAt.comp_hasDerivAt
    τ hpi).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ ?_)
  simp [EuclideanSpace.equiv]

private theorem continuousOn_toEuclideanLin_apply {m n : ℕ}
    {M : ℝ → Matrix (Fin m) (Fin n) ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {s : Set ℝ}
    (hM : ContinuousOn M s) (hx : ContinuousOn x s) :
    ContinuousOn (fun τ ↦ (M τ).toEuclideanLin (x τ)) s :=
  ContinuousOn.clm_apply (continuous_matCLM.comp_continuousOn hM) hx

/-- Differentiable matrix-valued paths on `Icc a b` are continuous on `Icc a b`. -/
theorem continuousOn_matrix_of_hasDerivAt {m n : ℕ}
    {M dM : ℝ → Matrix (Fin m) (Fin n) ℝ} {a b : ℝ}
    (hM : ∀ τ ∈ Icc a b, HasDerivAt M (dM τ) τ) : ContinuousOn M (Icc a b) :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j τ hτ ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hM τ hτ) i) j).continuousAt.continuousWithinAt

/-- Derivative of a time-varying symmetric quadratic form `x(s)ᵀ S(s) x(s)`. -/
theorem hasDerivAt_weightedNormSq {n : ℕ}
    {S : ℝ → Matrix (Fin n) (Fin n) ℝ} {dS : Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {dx : EuclideanSpace ℝ (Fin n)} {τ : ℝ}
    (hSym : (S τ).IsSymm) (hS : HasDerivAt S dS τ) (hx : HasDerivAt x dx τ) :
    HasDerivAt (fun s ↦ Optimization.weightedNormSq (S s) (x s))
      (Optimization.weightedNormSq dS (x τ) + 2 * ⟪(S τ).toEuclideanLin (x τ), dx⟫_ℝ) τ := by
  have hcomm : ⟪x τ, (S τ).toEuclideanLin dx⟫_ℝ = ⟪(S τ).toEuclideanLin (x τ), dx⟫_ℝ := by
    rw [inner_toEuclideanLin_left, hSym.eq]
  have heq : Optimization.weightedNormSq dS (x τ) + 2 * ⟪(S τ).toEuclideanLin (x τ), dx⟫_ℝ =
      ⟪x τ, dS.toEuclideanLin (x τ) + (S τ).toEuclideanLin dx⟫_ℝ +
        ⟪dx, (S τ).toEuclideanLin (x τ)⟫_ℝ := by
    rw [inner_add_right, hcomm, real_inner_comm dx]
    simp only [Optimization.weightedNormSq_def]; ring
  exact heq ▸ HasDerivAt.inner ℝ hx (hasDerivAt_toEuclideanLin_apply hS hx)

end MatrixCalculusHelpers

/-- Time-varying affine state-feedback control law `K₁(τ) x + K₀(τ)`. -/
noncomputable def linearFeedback {n_x n_u : ℕ}
    (K₁ : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ) (K₀ : ℝ → EuclideanSpace ℝ (Fin n_u))
    (x : EuclideanSpace ℝ (Fin n_x)) (τ : ℝ) : EuclideanSpace ℝ (Fin n_u) :=
  (K₁ τ).toEuclideanLin x + K₀ τ

/-- Definitional unfolding of `linearFeedback`. -/
theorem linearFeedback_def {n_x n_u : ℕ}
    (K₁ : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ) (K₀ : ℝ → EuclideanSpace ℝ (Fin n_u))
    (x : EuclideanSpace ℝ (Fin n_x)) (τ : ℝ) :
    linearFeedback K₁ K₀ x τ = (K₁ τ).toEuclideanLin x + K₀ τ := rfl

/-- Quadratic value function `xᵀ S₂(τ) x + 2 ⟪x, S₁(τ)⟫ + S₀(τ)`. -/
noncomputable def quadValue {n_x : ℕ}
    (S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ) (S₁ : ℝ → EuclideanSpace ℝ (Fin n_x))
    (S₀ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n_x)) (τ : ℝ) : ℝ :=
  Optimization.weightedNormSq (S₂ τ) x + 2 * ⟪x, S₁ τ⟫_ℝ + S₀ τ

/-- Definitional unfolding of `quadValue`. -/
theorem quadValue_def {n_x : ℕ}
    (S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ) (S₁ : ℝ → EuclideanSpace ℝ (Fin n_x))
    (S₀ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n_x)) (τ : ℝ) :
    quadValue S₂ S₁ S₀ x τ = Optimization.weightedNormSq (S₂ τ) x + 2 * ⟪x, S₁ τ⟫_ℝ + S₀ τ := rfl

/-- Closed-loop state matrix `A_p + B_p Λ K₁(τ)` under affine feedback gain `K₁`. -/
def closedLoopMatrix {n_x n_u : ℕ} (A_p : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (K₁ : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ) (τ : ℝ) : Matrix (Fin n_x) (Fin n_x) ℝ :=
  A_p + effInputMatrix B_p lam * K₁ τ

/-- Definitional unfolding of `closedLoopMatrix`. -/
theorem closedLoopMatrix_def {n_x n_u : ℕ} (A_p : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (K₁ : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ) (τ : ℝ) :
    closedLoopMatrix A_p B_p lam K₁ τ = A_p + effInputMatrix B_p lam * K₁ τ := rfl

/-- Right-hand side of the backward differential Lyapunov equation for `S₂`. -/
def policyEvalS2RHS {n_x n_u : ℕ} (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (A_p : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (K₁ : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ) (S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ) (τ : ℝ) :
    Matrix (Fin n_x) (Fin n_x) ℝ :=
  -Q - S₂ τ * closedLoopMatrix A_p B_p lam K₁ τ -
    (closedLoopMatrix A_p B_p lam K₁ τ)ᵀ * (S₂ τ)ᵀ - (K₁ τ)ᵀ * R * K₁ τ

/-- Definitional unfolding of `policyEvalS2RHS`. -/
theorem policyEvalS2RHS_def {n_x n_u : ℕ} (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (A_p : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (K₁ : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ) (S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ) (τ : ℝ) :
    policyEvalS2RHS Q R A_p B_p lam K₁ S₂ τ =
      -Q - S₂ τ * closedLoopMatrix A_p B_p lam K₁ τ -
        (closedLoopMatrix A_p B_p lam K₁ τ)ᵀ * (S₂ τ)ᵀ - (K₁ τ)ᵀ * R * K₁ τ := rfl

/-- Right-hand side of the backward linear differential equation for `S₁` (including the effective
input matrix `effInputMatrix B_p lam` multiplying `K₀`). -/
noncomputable def policyEvalS1RHS {n_x n_u : ℕ} (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (A_p : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (x_d : ℝ → EuclideanSpace ℝ (Fin n_x)) (K₁ : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ)
    (K₀ : ℝ → EuclideanSpace ℝ (Fin n_u)) (S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ)
    (S₁ : ℝ → EuclideanSpace ℝ (Fin n_x)) (τ : ℝ) : EuclideanSpace ℝ (Fin n_x) :=
  Q.toEuclideanLin (x_d τ) -
    ((S₂ τ * effInputMatrix B_p lam).toEuclideanLin (K₀ τ) +
      (closedLoopMatrix A_p B_p lam K₁ τ)ᵀ.toEuclideanLin (S₁ τ) +
      ((K₁ τ)ᵀ * R).toEuclideanLin (K₀ τ))

/-- Definitional unfolding of `policyEvalS1RHS`. -/
theorem policyEvalS1RHS_def {n_x n_u : ℕ} (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (A_p : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (x_d : ℝ → EuclideanSpace ℝ (Fin n_x)) (K₁ : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ)
    (K₀ : ℝ → EuclideanSpace ℝ (Fin n_u)) (S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ)
    (S₁ : ℝ → EuclideanSpace ℝ (Fin n_x)) (τ : ℝ) :
    policyEvalS1RHS Q R A_p B_p lam x_d K₁ K₀ S₂ S₁ τ =
      Q.toEuclideanLin (x_d τ) -
        ((S₂ τ * effInputMatrix B_p lam).toEuclideanLin (K₀ τ) +
          (closedLoopMatrix A_p B_p lam K₁ τ)ᵀ.toEuclideanLin (S₁ τ) +
          ((K₁ τ)ᵀ * R).toEuclideanLin (K₀ τ)) := rfl

/-- Right-hand side of the backward scalar differential equation for `S₀` (including the effective
input matrix `effInputMatrix B_p lam` multiplying `K₀`). -/
noncomputable def policyEvalS0RHS {n_x n_u : ℕ} (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (B_p : Matrix (Fin n_x) (Fin n_u) ℝ)
    (lam : Fin n_u → ℝ) (x_d : ℝ → EuclideanSpace ℝ (Fin n_x))
    (K₀ : ℝ → EuclideanSpace ℝ (Fin n_u)) (S₁ : ℝ → EuclideanSpace ℝ (Fin n_x)) (τ : ℝ) : ℝ :=
  -Optimization.weightedNormSq Q (x_d τ) -
    2 * ⟪S₁ τ, (effInputMatrix B_p lam).toEuclideanLin (K₀ τ)⟫_ℝ -
    Optimization.weightedNormSq R (K₀ τ)

/-- Definitional unfolding of `policyEvalS0RHS`. -/
theorem policyEvalS0RHS_def {n_x n_u : ℕ} (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (B_p : Matrix (Fin n_x) (Fin n_u) ℝ)
    (lam : Fin n_u → ℝ) (x_d : ℝ → EuclideanSpace ℝ (Fin n_x))
    (K₀ : ℝ → EuclideanSpace ℝ (Fin n_u)) (S₁ : ℝ → EuclideanSpace ℝ (Fin n_x)) (τ : ℝ) :
    policyEvalS0RHS Q R B_p lam x_d K₀ S₁ τ =
      -Optimization.weightedNormSq Q (x_d τ) -
        2 * ⟪S₁ τ, (effInputMatrix B_p lam).toEuclideanLin (K₀ τ)⟫_ℝ -
        Optimization.weightedNormSq R (K₀ τ) := rfl

/-- Solution predicate on `Set.Icc t₀ t₁` for the backward affine-feedback policy-evaluation
differential equations for `(S₂, S₁, S₀)` with terminal conditions at `t₁`. -/
def IsPolicyEvalSol {n_x n_u : ℕ} (Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (A_p : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (x_d : ℝ → EuclideanSpace ℝ (Fin n_x)) (t₀ t₁ : ℝ)
    (K₁ : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ) (K₀ : ℝ → EuclideanSpace ℝ (Fin n_u))
    (S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ) (S₁ : ℝ → EuclideanSpace ℝ (Fin n_x))
    (S₀ : ℝ → ℝ) : Prop :=
  (∀ τ ∈ Icc t₀ t₁, (S₂ τ).IsSymm) ∧
    (∀ τ ∈ Icc t₀ t₁, HasDerivAt S₂ (policyEvalS2RHS Q R A_p B_p lam K₁ S₂ τ) τ) ∧
    (∀ τ ∈ Icc t₀ t₁, HasDerivAt S₁ (policyEvalS1RHS Q R A_p B_p lam x_d K₁ K₀ S₂ S₁ τ) τ) ∧
    (∀ τ ∈ Icc t₀ t₁, HasDerivAt S₀ (policyEvalS0RHS Q R B_p lam x_d K₀ S₁ τ) τ) ∧
    S₂ t₁ = Q_f ∧ S₁ t₁ = -(Q_f.toEuclideanLin (x_d t₁)) ∧
    S₀ t₁ = Optimization.weightedNormSq Q_f (x_d t₁)

/-- Definitional unfolding of `IsPolicyEvalSol`. -/
theorem isPolicyEvalSol_def {n_x n_u : ℕ} (Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (A_p : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (x_d : ℝ → EuclideanSpace ℝ (Fin n_x)) (t₀ t₁ : ℝ)
    (K₁ : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ) (K₀ : ℝ → EuclideanSpace ℝ (Fin n_u))
    (S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ) (S₁ : ℝ → EuclideanSpace ℝ (Fin n_x))
    (S₀ : ℝ → ℝ) :
    IsPolicyEvalSol Q_f Q R A_p B_p lam x_d t₀ t₁ K₁ K₀ S₂ S₁ S₀ =
      ((∀ τ ∈ Icc t₀ t₁, (S₂ τ).IsSymm) ∧
        (∀ τ ∈ Icc t₀ t₁, HasDerivAt S₂ (policyEvalS2RHS Q R A_p B_p lam K₁ S₂ τ) τ) ∧
        (∀ τ ∈ Icc t₀ t₁, HasDerivAt S₁ (policyEvalS1RHS Q R A_p B_p lam x_d K₁ K₀ S₂ S₁ τ) τ) ∧
        (∀ τ ∈ Icc t₀ t₁, HasDerivAt S₀ (policyEvalS0RHS Q R B_p lam x_d K₀ S₁ τ) τ) ∧
        S₂ t₁ = Q_f ∧ S₁ t₁ = -(Q_f.toEuclideanLin (x_d t₁)) ∧
        S₀ t₁ = Optimization.weightedNormSq Q_f (x_d t₁)) := rfl

/-- At terminal time `t₁`, `quadValue` for any `IsPolicyEvalSol` coincides with `terminalCost`
whenever `Q_f` is symmetric. -/
theorem quadValue_terminal_of_isPolicyEvalSol {n_x n_u : ℕ}
    {Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A_p : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {x_d : ℝ → EuclideanSpace ℝ (Fin n_x)} {t₀ t₁ : ℝ}
    {K₁ : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ} {K₀ : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ} {S₁ : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {S₀ : ℝ → ℝ} (hQf : Q_f.IsSymm)
    (hSol : IsPolicyEvalSol Q_f Q R A_p B_p lam x_d t₀ t₁ K₁ K₀ S₂ S₁ S₀)
    (x : EuclideanSpace ℝ (Fin n_x)) :
    quadValue S₂ S₁ S₀ x t₁ = terminalCost Q_f (x_d t₁) x := by
  rcases hSol with ⟨_, _, _, _, hS2, hS1, hS0⟩
  rw [quadValue_def, terminalCost_def, hS2, hS1, hS0,
    Optimization.weightedNormSq_sub_eq hQf, Optimization.weightedInner_def, inner_neg_right]; ring

/-- Pointwise Hamilton-Jacobi-Bellman policy-evaluation identity: along a closed-loop trajectory
`x` driven by `linearFeedback K₁ K₀`, the time derivative of `quadValue S₂ S₁ S₀ (x s) s` equals
`-stageCost Q R x_d (x τ) (linearFeedback K₁ K₀ (x τ) τ) τ`. -/
theorem hasDerivAt_quadValue_of_isPolicyEvalSol {n_x n_u : ℕ}
    {Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A_p : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {x_d : ℝ → EuclideanSpace ℝ (Fin n_x)} {t₀ t₁ : ℝ}
    {K₁ : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ} {K₀ : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ} {S₁ : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {S₀ : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n_x)} {τ : ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm)
    (hSol : IsPolicyEvalSol Q_f Q R A_p B_p lam x_d t₀ t₁ K₁ K₀ S₂ S₁ S₀) (hτ : τ ∈ Icc t₀ t₁)
    (hx : HasDerivAt x (linearPlantRHS A_p B_p lam (x τ) (linearFeedback K₁ K₀ (x τ) τ)) τ) :
    HasDerivAt (fun s ↦ quadValue S₂ S₁ S₀ (x s) s)
      (-stageCost Q R x_d (x τ) (linearFeedback K₁ K₀ (x τ) τ) τ) τ := by
  rcases hSol with ⟨hSym, hS2, hS1, hS0, _, _, _⟩
  have hS2_τ := hSym τ hτ
  have hd_tot : HasDerivAt (fun s ↦ quadValue S₂ S₁ S₀ (x s) s)
      ((Optimization.weightedNormSq (policyEvalS2RHS Q R A_p B_p lam K₁ S₂ τ) (x τ) +
        2 * ⟪(S₂ τ).toEuclideanLin (x τ),
          linearPlantRHS A_p B_p lam (x τ) (linearFeedback K₁ K₀ (x τ) τ)⟫_ℝ) +
        2 * (⟪x τ, policyEvalS1RHS Q R A_p B_p lam x_d K₁ K₀ S₂ S₁ τ⟫_ℝ +
          ⟪linearPlantRHS A_p B_p lam (x τ) (linearFeedback K₁ K₀ (x τ) τ), S₁ τ⟫_ℝ) +
        policyEvalS0RHS Q R B_p lam x_d K₀ S₁ τ) τ :=
    ((hasDerivAt_weightedNormSq hS2_τ (hS2 τ hτ) hx).add
      ((HasDerivAt.inner ℝ hx (hS1 τ hτ)).const_mul 2)).add (hS0 τ hτ)
  convert hd_tot using 1
  set Acl := closedLoopMatrix A_p B_p lam K₁ τ
  set B_eff := effInputMatrix B_p lam
  have hdx : linearPlantRHS A_p B_p lam (x τ) (linearFeedback K₁ K₀ (x τ) τ) =
      Acl.toEuclideanLin (x τ) + B_eff.toEuclideanLin (K₀ τ) := by
    simp only [linearPlantRHS_def, linearFeedback_def, map_add, Acl, closedLoopMatrix_def,
      B_eff, LinearMap.add_apply, toEuclideanLin_mul_apply]; abel
  rw [hdx]
  have hStage_x : Optimization.weightedNormSq Q (x τ - x_d τ) =
      Optimization.weightedNormSq Q (x τ) - 2 * ⟪x τ, Q.toEuclideanLin (x_d τ)⟫_ℝ +
        Optimization.weightedNormSq Q (x_d τ) := by
    rw [Optimization.weightedNormSq_sub_eq hQ, Optimization.weightedInner_def]
  have hStage_u : Optimization.weightedNormSq R (linearFeedback K₁ K₀ (x τ) τ) =
      Optimization.weightedNormSq ((K₁ τ)ᵀ * R * K₁ τ) (x τ) +
        2 * ⟪x τ, ((K₁ τ)ᵀ * R).toEuclideanLin (K₀ τ)⟫_ℝ +
          Optimization.weightedNormSq R (K₀ τ) := by
    rw [linearFeedback_def, Optimization.weightedNormSq_add_eq hR]
    have hK1 : Optimization.weightedNormSq R ((K₁ τ).toEuclideanLin (x τ)) =
        Optimization.weightedNormSq ((K₁ τ)ᵀ * R * K₁ τ) (x τ) := by
      simp only [Optimization.weightedNormSq_def]
      rw [inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
        Matrix.mul_assoc]
    have hCross : Optimization.weightedInner R ((K₁ τ).toEuclideanLin (x τ)) (K₀ τ) =
        ⟪x τ, ((K₁ τ)ᵀ * R).toEuclideanLin (K₀ τ)⟫_ℝ := by
      rw [Optimization.weightedInner_def, inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply]
    rw [hK1, hCross]
  have hS2_eval : Optimization.weightedNormSq (policyEvalS2RHS Q R A_p B_p lam K₁ S₂ τ) (x τ) =
      -Optimization.weightedNormSq Q (x τ) -
        2 * ⟪(S₂ τ).toEuclideanLin (x τ), Acl.toEuclideanLin (x τ)⟫_ℝ -
        Optimization.weightedNormSq ((K₁ τ)ᵀ * R * K₁ τ) (x τ) := by
    rw [policyEvalS2RHS_def, Optimization.weightedNormSq_sub_matrix,
      Optimization.weightedNormSq_sub_matrix, Optimization.weightedNormSq_sub_matrix]
    have hNegQ : Optimization.weightedNormSq (-Q) (x τ) = -Optimization.weightedNormSq Q (x τ) := by
      simpa using Optimization.weightedNormSq_smul_matrix (-1 : ℝ) Q (x τ)
    have h1 : Optimization.weightedNormSq (S₂ τ * Acl) (x τ) =
        ⟪(S₂ τ).toEuclideanLin (x τ), Acl.toEuclideanLin (x τ)⟫_ℝ := by
      rw [Optimization.weightedNormSq_def, toEuclideanLin_mul_apply, inner_toEuclideanLin_left,
        hS2_τ.eq, real_inner_comm]
    have h2 : Optimization.weightedNormSq (Aclᵀ * (S₂ τ)ᵀ) (x τ) =
        ⟪(S₂ τ).toEuclideanLin (x τ), Acl.toEuclideanLin (x τ)⟫_ℝ := by
      rw [Optimization.weightedNormSq_def, hS2_τ.eq, toEuclideanLin_mul_apply,
        ← inner_toEuclideanLin_left, real_inner_comm]
    rw [hNegQ, h1, h2]; ring
  have hS2_K0 : ⟪(S₂ τ).toEuclideanLin (x τ), B_eff.toEuclideanLin (K₀ τ)⟫_ℝ =
      ⟪x τ, (S₂ τ * B_eff).toEuclideanLin (K₀ τ)⟫_ℝ := by
    rw [inner_toEuclideanLin_left, hS2_τ.eq, ← toEuclideanLin_mul_apply]
  have hAcl_S1 : ⟪Acl.toEuclideanLin (x τ), S₁ τ⟫_ℝ = ⟪x τ, Aclᵀ.toEuclideanLin (S₁ τ)⟫_ℝ :=
    inner_toEuclideanLin_left Acl (x τ) (S₁ τ)
  have hBeff_S1 : ⟪B_eff.toEuclideanLin (K₀ τ), S₁ τ⟫_ℝ = ⟪S₁ τ, B_eff.toEuclideanLin (K₀ τ)⟫_ℝ :=
    real_inner_comm _ _
  rw [stageCost_def, hStage_x, hStage_u, hS2_eval, policyEvalS1RHS_def, policyEvalS0RHS_def]
  simp only [inner_add_right, inner_sub_right, inner_add_left, hS2_K0, hAcl_S1, hBeff_S1,
    Acl, B_eff]; ring

/-- Integral policy-evaluation identity: for any trajectory `x` of the closed-loop system driven
by `linearFeedback K₁ K₀` on `[t₀, t₁]`, the cost-to-go `lqtCost` from any `τ₀ ∈ [t₀, t₁]` equals
`quadValue S₂ S₁ S₀ (x τ₀) τ₀`. -/
theorem lqtCost_eq_quadValue_of_isPolicyEvalSol {n_x n_u : ℕ}
    {Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A_p : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {x_d : ℝ → EuclideanSpace ℝ (Fin n_x)} {t₀ t₁ : ℝ}
    {K₁ : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ} {K₀ : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ} {S₁ : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {S₀ : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n_x)}
    (ht : t₀ ≤ t₁) (hQ : Q.IsSymm) (hR : R.IsSymm)
    (hK₁_cont : ContinuousOn K₁ (Icc t₀ t₁)) (hK₀_cont : ContinuousOn K₀ (Icc t₀ t₁))
    (hxd_cont : ContinuousOn x_d (Icc t₀ t₁))
    (hSol : IsPolicyEvalSol Q_f Q R A_p B_p lam x_d t₀ t₁ K₁ K₀ S₂ S₁ S₀)
    (hx : ∀ τ ∈ Icc t₀ t₁,
      HasDerivAt x (linearPlantRHS A_p B_p lam (x τ) (linearFeedback K₁ K₀ (x τ) τ)) τ)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc t₀ t₁) :
    lqtCost Q_f Q R x_d τ₀ t₁ x (fun s ↦ linearFeedback K₁ K₀ (x s) s) =
      quadValue S₂ S₁ S₀ (x τ₀) τ₀ := by
  have hsub : Icc τ₀ t₁ ⊆ Icc t₀ t₁ := Icc_subset_Icc_left hτ₀.1
  have hx_cont : ContinuousOn x (Icc τ₀ t₁) :=
    fun τ hτ ↦ (hx τ (hsub hτ)).continuousAt.continuousWithinAt
  have hu_cont : ContinuousOn (fun s ↦ linearFeedback K₁ K₀ (x s) s) (Icc τ₀ t₁) :=
    (continuousOn_toEuclideanLin_apply (hK₁_cont.mono hsub) hx_cont).add (hK₀_cont.mono hsub)
  have hstage_cont : ContinuousOn
      (fun s ↦ stageCost Q R x_d (x s) (linearFeedback K₁ K₀ (x s) s) s) (Icc τ₀ t₁) :=
    ((hx_cont.sub (hxd_cont.mono hsub)).inner
      (continuousOn_toEuclideanLin_apply continuousOn_const (hx_cont.sub (hxd_cont.mono hsub)))).add
      (hu_cont.inner (continuousOn_toEuclideanLin_apply continuousOn_const hu_cont))
  have hint : IntervalIntegrable
      (fun s ↦ -stageCost Q R x_d (x s) (linearFeedback K₁ K₀ (x s) s) s) volume τ₀ t₁ :=
    ((uIcc_of_le hτ₀.2).symm ▸ hstage_cont.neg).intervalIntegrable
  have hderiv : ∀ s ∈ uIcc τ₀ t₁, HasDerivAt (fun r ↦ quadValue S₂ S₁ S₀ (x r) r)
      (-stageCost Q R x_d (x s) (linearFeedback K₁ K₀ (x s) s) s) s := by
    rw [uIcc_of_le hτ₀.2]
    exact fun s hs ↦ hasDerivAt_quadValue_of_isPolicyEvalSol hQ hR hSol (hsub hs) (hx s (hsub hs))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_neg, quadValue_terminal_of_isPolicyEvalSol
    (hSol.2.2.2.2.1 ▸ hSol.1 t₁ ⟨ht, le_rfl⟩) hSol (x t₁)] at hftc
  rw [lqtCost_def]; linarith

/-- Literal printed policy-evaluation differential equations (`\label{equ:policy_eval_1}`–
`\label{equ:policy_eval_2}`) from Proposition 1 of `arXiv:2303.06221`, where `B_p Λ` is omitted
before `K₀` in the `S₁` and `S₀` equations (`n_x = n_u` dimensions as printed). -/
def IsPrintedPolicyEvalSol {n : ℕ} (Q_f Q R A_p B_p : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (x_d : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ t₁ : ℝ)
    (K₁ : ℝ → Matrix (Fin n) (Fin n) ℝ) (K₀ : ℝ → EuclideanSpace ℝ (Fin n))
    (S₂ : ℝ → Matrix (Fin n) (Fin n) ℝ) (S₁ : ℝ → EuclideanSpace ℝ (Fin n)) (S₀ : ℝ → ℝ) : Prop :=
  (∀ τ ∈ Icc t₀ t₁, (S₂ τ).IsSymm) ∧
    (∀ τ ∈ Icc t₀ t₁, HasDerivAt S₂ (policyEvalS2RHS Q R A_p B_p lam K₁ S₂ τ) τ) ∧
    (∀ τ ∈ Icc t₀ t₁, HasDerivAt S₁
      (Q.toEuclideanLin (x_d τ) -
        ((S₂ τ).toEuclideanLin (K₀ τ) +
          (closedLoopMatrix A_p B_p lam K₁ τ)ᵀ.toEuclideanLin (S₁ τ) +
          ((K₁ τ)ᵀ * R).toEuclideanLin (K₀ τ))) τ) ∧
    (∀ τ ∈ Icc t₀ t₁, HasDerivAt S₀
      (-Optimization.weightedNormSq Q (x_d τ) -
        2 * ⟪S₁ τ, K₀ τ⟫_ℝ - Optimization.weightedNormSq R (K₀ τ)) τ) ∧
    S₂ t₁ = Q_f ∧ S₁ t₁ = -(Q_f.toEuclideanLin (x_d t₁)) ∧
    S₀ t₁ = Optimization.weightedNormSq Q_f (x_d t₁)

/-- Definitional unfolding of `IsPrintedPolicyEvalSol`. -/
theorem isPrintedPolicyEvalSol_def {n : ℕ} (Q_f Q R A_p B_p : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (x_d : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ t₁ : ℝ)
    (K₁ : ℝ → Matrix (Fin n) (Fin n) ℝ) (K₀ : ℝ → EuclideanSpace ℝ (Fin n))
    (S₂ : ℝ → Matrix (Fin n) (Fin n) ℝ) (S₁ : ℝ → EuclideanSpace ℝ (Fin n)) (S₀ : ℝ → ℝ) :
    IsPrintedPolicyEvalSol Q_f Q R A_p B_p lam x_d t₀ t₁ K₁ K₀ S₂ S₁ S₀ =
      ((∀ τ ∈ Icc t₀ t₁, (S₂ τ).IsSymm) ∧
        (∀ τ ∈ Icc t₀ t₁, HasDerivAt S₂ (policyEvalS2RHS Q R A_p B_p lam K₁ S₂ τ) τ) ∧
        (∀ τ ∈ Icc t₀ t₁, HasDerivAt S₁
          (Q.toEuclideanLin (x_d τ) -
            ((S₂ τ).toEuclideanLin (K₀ τ) +
              (closedLoopMatrix A_p B_p lam K₁ τ)ᵀ.toEuclideanLin (S₁ τ) +
              ((K₁ τ)ᵀ * R).toEuclideanLin (K₀ τ))) τ) ∧
        (∀ τ ∈ Icc t₀ t₁, HasDerivAt S₀
          (-Optimization.weightedNormSq Q (x_d τ) -
            2 * ⟪S₁ τ, K₀ τ⟫_ℝ - Optimization.weightedNormSq R (K₀ τ)) τ) ∧
        S₂ t₁ = Q_f ∧ S₁ t₁ = -(Q_f.toEuclideanLin (x_d t₁)) ∧
        S₀ t₁ = Optimization.weightedNormSq Q_f (x_d t₁)) := rfl

/-- Statement-discrepancy witness on `Fin 2`: when `n_x = n_u = 2`, `A_p = 0`, `B_p = 1`,
`lam = ![2, 2]`, `Q_f = 1`, `Q = 0`, `R = 1`, `x_d = 0`, `[t₀, t₁] = [0, 1]`, `K₁ = 0`, and
`K₀ = const !₂[1, 0]`, the functions `(S₂_print, S₁_print, S₀_print)` with
`S₀_print(τ) = (1 - τ) + (1 - τ) ^ 2` solve the literal printed policy-evaluation ODEs
(`IsPrintedPolicyEvalSol`) and yield `quadValue ... (x 0) 0 = 2`, disagreeing with the true
closed-loop `lqtCost ... = 5`. -/
theorem printedPolicyEval_ne_lqtCost_fin2 :
    let A_p : Matrix (Fin 2) (Fin 2) ℝ := 0
    let B_p : Matrix (Fin 2) (Fin 2) ℝ := 1
    let lam : Fin 2 → ℝ := ![2, 2]
    let Q_f : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 0
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x_d : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let K₁ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let K₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[(1 : ℝ), 0]
    let S₂_print : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let S₁_print : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ (1 - τ) • !₂[(1 : ℝ), 0]
    let S₀_print : ℝ → ℝ := fun τ ↦ (1 - τ) + (1 - τ) ^ 2
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ (2 * τ) • !₂[(1 : ℝ), 0]
    IsPrintedPolicyEvalSol Q_f Q R A_p B_p lam x_d 0 1 K₁ K₀ S₂_print S₁_print S₀_print ∧
      x 0 = 0 ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        HasDerivAt x (linearPlantRHS A_p B_p lam (x τ) (linearFeedback K₁ K₀ (x τ) τ)) τ) ∧
      quadValue S₂_print S₁_print S₀_print (x 0) 0 = 2 ∧
      lqtCost Q_f Q R x_d 0 1 x (fun s ↦ linearFeedback K₁ K₀ (x s) s) = 5 ∧
      quadValue S₂_print S₁_print S₀_print (x 0) 0 ≠
        lqtCost Q_f Q R x_d 0 1 x (fun s ↦ linearFeedback K₁ K₀ (x s) s) := by
  intro A_p B_p lam Q_f Q R x_d K₁ K₀ S₂_print S₁_print S₀_print x
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  have he₀_norm_sq : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [e₀, Fin.sum_univ_two]
  have hPrintSol :
      IsPrintedPolicyEvalSol Q_f Q R A_p B_p lam x_d 0 1 K₁ K₀ S₂_print S₁_print S₀_print := by
    refine ⟨fun _ _ ↦ by simp [S₂_print, Matrix.IsSymm], fun τ _ ↦ ?_, fun τ _ ↦ ?_,
      fun τ _ ↦ ?_, rfl, by simp [S₁_print, x_d], by simp [S₀_print, x_d]⟩
    · have h0 : policyEvalS2RHS Q R A_p B_p lam K₁ S₂_print τ = 0 := by
        simp [policyEvalS2RHS_def, closedLoopMatrix_def, Q, R, A_p, K₁]
      rw [h0]
      exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hasDerivAt_const τ _
    · have hS1d : HasDerivAt S₁_print ((-1 : ℝ) • e₀) τ := by
        have hd := ((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id τ)).smul_const e₀
        exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
          simp [S₁_print, e₀])).congr_deriv (by simp)
      refine hS1d.congr_deriv ?_
      ext i; fin_cases i <;>
        simp [closedLoopMatrix_def, Q, R, A_p, K₁, K₀, S₂_print, S₁_print, x_d, e₀]
    · have hS0d : HasDerivAt S₀_print (-1 - 2 * (1 - τ)) τ := by
        have hd := ((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id τ)).add
          (((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id τ)).pow 2)
        refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
          simp [S₀_print])).congr_deriv ?_
        simp only [Pi.sub_apply, id_eq, Nat.cast_ofNat, pow_one, show (2 : ℕ) - 1 = 1 from rfl]
        ring
      refine hS0d.congr_deriv ?_
      have hinner : ⟪S₁_print τ, K₀ τ⟫_ℝ = 1 - τ := by
        simp [S₁_print, K₀, e₀, inner_smul_left, he₀_norm_sq]
      have hRnorm : Optimization.weightedNormSq R (K₀ τ) = 1 := by
        simp [R, K₀, e₀, he₀_norm_sq]
      simp only [Q, Optimization.weightedNormSq_zero_matrix, neg_zero, zero_sub, hinner, hRnorm]
      ring
  have hBeff_e₀ : (effInputMatrix B_p lam).toEuclideanLin e₀ = (2 : ℝ) • e₀ := by
    ext i; fin_cases i <;> simp [effInputMatrix_def, B_p, lam, e₀, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx_deriv : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivAt x (linearPlantRHS A_p B_p lam (x τ) (linearFeedback K₁ K₀ (x τ) τ)) τ := by
    intro τ _
    have hx' : HasDerivAt x ((2 : ℝ) • e₀) τ := by
      have hd := ((hasDerivAt_id τ).const_mul (2 : ℝ)).smul_const e₀
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        simp [x, e₀])).congr_deriv (by simp)
    refine hx'.congr_deriv ?_
    ext i; fin_cases i <;> simp [A_p, B_p, lam, K₁, K₀, e₀, linearPlantRHS_def,
      linearFeedback_def, effInputMatrix_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hV0 : quadValue S₂_print S₁_print S₀_print (x 0) 0 = 2 := by
    simp [quadValue_def, x, S₂_print, S₁_print, S₀_print]; norm_num
  have hJ : lqtCost Q_f Q R x_d 0 1 x (fun s ↦ linearFeedback K₁ K₀ (x s) s) = 5 := by
    rw [lqtCost_def, terminalCost_def]
    have hterm : Optimization.weightedNormSq Q_f (x 1 - x_d 1) = 4 := by
      rw [show x 1 - x_d 1 = (2 : ℝ) • e₀ by simp [x, x_d, e₀],
        Optimization.weightedNormSq_smul, Optimization.weightedNormSq_one, he₀_norm_sq]; norm_num
    have hstage : ∀ s : ℝ, stageCost Q R x_d (x s) (linearFeedback K₁ K₀ (x s) s) s = 1 :=
      fun s ↦ by simp [stageCost_def, Q, R, linearFeedback_def, K₁, K₀, e₀, he₀_norm_sq]
    simp [hterm, hstage]; norm_num
  refine ⟨hPrintSol, by simp [x], hx_deriv, hV0, hJ, ?_⟩
  rw [hV0, hJ]; norm_num

/-! ### Unconstrained Optimal LQT, Completion of Squares & Remark 1 -/

/-- Unconstrained optimal state-feedback gain `K₁^{uc}(τ) = -R⁻¹ (B_p Λ)ᵀ S₂(τ)`. -/
noncomputable def ucGainK1 {n_x n_u : ℕ} (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ) (τ : ℝ) : Matrix (Fin n_u) (Fin n_x) ℝ :=
  -(R⁻¹ * (effInputMatrix B_p lam)ᵀ * S₂ τ)

/-- Definitional unfolding of `ucGainK1`. -/
theorem ucGainK1_def {n_x n_u : ℕ} (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ) (τ : ℝ) :
    ucGainK1 R B_p lam S₂ τ = -(R⁻¹ * (effInputMatrix B_p lam)ᵀ * S₂ τ) := rfl

/-- Unconstrained optimal feedforward term `K₀^{uc}(τ) = -R⁻¹ (B_p Λ)ᵀ S₁(τ)`. -/
noncomputable def ucGainK0 {n_x n_u : ℕ} (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (S₁ : ℝ → EuclideanSpace ℝ (Fin n_x)) (τ : ℝ) : EuclideanSpace ℝ (Fin n_u) :=
  -((R⁻¹ * (effInputMatrix B_p lam)ᵀ).toEuclideanLin (S₁ τ))

/-- Definitional unfolding of `ucGainK0`. -/
theorem ucGainK0_def {n_x n_u : ℕ} (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (S₁ : ℝ → EuclideanSpace ℝ (Fin n_x)) (τ : ℝ) :
    ucGainK0 R B_p lam S₁ τ = -((R⁻¹ * (effInputMatrix B_p lam)ᵀ).toEuclideanLin (S₁ τ)) := rfl

/-- Unconstrained optimal control law `u_{uc}^*(x, τ) = K₁^{uc}(τ) x + K₀^{uc}(τ)`. -/
noncomputable def ucOptControl {n_x n_u : ℕ} (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ) (S₁ : ℝ → EuclideanSpace ℝ (Fin n_x))
    (x : EuclideanSpace ℝ (Fin n_x)) (τ : ℝ) : EuclideanSpace ℝ (Fin n_u) :=
  linearFeedback (ucGainK1 R B_p lam S₂) (ucGainK0 R B_p lam S₁) x τ

/-- Definitional unfolding of `ucOptControl`. -/
theorem ucOptControl_def {n_x n_u : ℕ} (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ) (S₁ : ℝ → EuclideanSpace ℝ (Fin n_x))
    (x : EuclideanSpace ℝ (Fin n_x)) (τ : ℝ) :
    ucOptControl R B_p lam S₂ S₁ x τ =
      linearFeedback (ucGainK1 R B_p lam S₂) (ucGainK0 R B_p lam S₁) x τ := rfl

/-- Compact factored form `ucOptControl = -R⁻¹ (B_p Λ)ᵀ (S₁(τ) + S₂(τ) x)`. -/
theorem ucOptControl_eq_neg_inv_mul {n_x n_u : ℕ} (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ) (S₁ : ℝ → EuclideanSpace ℝ (Fin n_x))
    (x : EuclideanSpace ℝ (Fin n_x)) (τ : ℝ) :
    ucOptControl R B_p lam S₂ S₁ x τ =
      -((R⁻¹ * (effInputMatrix B_p lam)ᵀ).toEuclideanLin (S₁ τ + (S₂ τ).toEuclideanLin x)) := by
  rw [ucOptControl_def, linearFeedback_def, ucGainK1_def, ucGainK0_def, map_neg,
    LinearMap.neg_apply, toEuclideanLin_mul_apply, map_add]; abel

/-- Unconstrained optimal LQT Riccati/adjoint solution predicate on `Set.Icc t₀ t₁`. -/
def IsUnconstrainedLQTSol {n_x n_u : ℕ} (Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (A_p : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (x_d : ℝ → EuclideanSpace ℝ (Fin n_x)) (t₀ t₁ : ℝ)
    (S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ) (S₁ : ℝ → EuclideanSpace ℝ (Fin n_x))
    (S₀ : ℝ → ℝ) : Prop :=
  IsPolicyEvalSol Q_f Q R A_p B_p lam x_d t₀ t₁ (ucGainK1 R B_p lam S₂)
    (ucGainK0 R B_p lam S₁) S₂ S₁ S₀

/-- Definitional unfolding of `IsUnconstrainedLQTSol`. -/
theorem isUnconstrainedLQTSol_def {n_x n_u : ℕ} (Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (A_p : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (x_d : ℝ → EuclideanSpace ℝ (Fin n_x)) (t₀ t₁ : ℝ)
    (S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ) (S₁ : ℝ → EuclideanSpace ℝ (Fin n_x))
    (S₀ : ℝ → ℝ) :
    IsUnconstrainedLQTSol Q_f Q R A_p B_p lam x_d t₀ t₁ S₂ S₁ S₀ =
      IsPolicyEvalSol Q_f Q R A_p B_p lam x_d t₀ t₁ (ucGainK1 R B_p lam S₂)
        (ucGainK0 R B_p lam S₁) S₂ S₁ S₀ := rfl

/-- Pointwise completion-of-squares derivative identity along an arbitrary control input `u`. -/
theorem hasDerivAt_quadValue_of_isUnconstrainedLQTSol {n_x n_u : ℕ}
    {Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A_p : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {x_d : ℝ → EuclideanSpace ℝ (Fin n_x)} {t₀ t₁ : ℝ}
    {S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ} {S₁ : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {S₀ : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n_x)} {u : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {τ : ℝ} (hR : R.PosDef) (hQ : Q.IsSymm)
    (hSol : IsUnconstrainedLQTSol Q_f Q R A_p B_p lam x_d t₀ t₁ S₂ S₁ S₀) (hτ : τ ∈ Icc t₀ t₁)
    (hx : HasDerivAt x (linearPlantRHS A_p B_p lam (x τ) (u τ)) τ) :
    HasDerivAt (fun s ↦ quadValue S₂ S₁ S₀ (x s) s)
      (Optimization.weightedNormSq R (u τ - ucOptControl R B_p lam S₂ S₁ (x τ) τ) -
        stageCost Q R x_d (x τ) (u τ) τ) τ := by
  have hR_sym : R.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq
  have hR_unit : IsUnit R.det := IsUnit.mk0 R.det hR.det_pos.ne'
  set u_uc := ucOptControl R B_p lam S₂ S₁ (x τ) τ
  have hshift : HasDerivAt
      (fun s : ℝ ↦ (s - τ) • (effInputMatrix B_p lam).toEuclideanLin (u_uc - u τ))
      ((1 : ℝ) • (effInputMatrix B_p lam).toEuclideanLin (u_uc - u τ)) τ :=
    ((hasDerivAt_id τ).sub_const τ).smul_const _
  have h_uc_deriv := hasDerivAt_quadValue_of_isPolicyEvalSol hQ hR_sym hSol hτ
    (x := fun s ↦ x s + (s - τ) • (effInputMatrix B_p lam).toEuclideanLin (u_uc - u τ))
    (τ := τ) (by
      convert hx.add hshift using 1
      simp only [sub_self, zero_smul, add_zero, one_smul, linearPlantRHS_def, map_sub,
        u_uc, ucOptControl_def]; abel)
  rcases hSol with ⟨hSym, hS2, hS1, hS0, _, _, _⟩
  have hS2_τ := hSym τ hτ
  have hd_u : HasDerivAt (fun s ↦ quadValue S₂ S₁ S₀ (x s) s)
      ((Optimization.weightedNormSq
          (policyEvalS2RHS Q R A_p B_p lam (ucGainK1 R B_p lam S₂) S₂ τ) (x τ) +
        2 * ⟪(S₂ τ).toEuclideanLin (x τ), linearPlantRHS A_p B_p lam (x τ) (u τ)⟫_ℝ) +
        2 * (⟪x τ, policyEvalS1RHS Q R A_p B_p lam x_d (ucGainK1 R B_p lam S₂)
          (ucGainK0 R B_p lam S₁) S₂ S₁ τ⟫_ℝ +
          ⟪linearPlantRHS A_p B_p lam (x τ) (u τ), S₁ τ⟫_ℝ) +
        policyEvalS0RHS Q R B_p lam x_d (ucGainK0 R B_p lam S₁) S₁ τ) τ :=
    ((hasDerivAt_weightedNormSq hS2_τ (hS2 τ hτ) hx).add
      ((HasDerivAt.inner ℝ hx (hS1 τ hτ)).const_mul 2)).add (hS0 τ hτ)
  let y : ℝ → EuclideanSpace ℝ (Fin n_x) :=
    fun s ↦ x s + (s - τ) • (effInputMatrix B_p lam).toEuclideanLin (u_uc - u τ)
  have hy : HasDerivAt y (linearPlantRHS A_p B_p lam (x τ) u_uc) τ := by
    convert hx.add hshift using 1; simp only [one_smul, linearPlantRHS_def, map_sub]; abel
  have hy_val : y τ = x τ := by simp [y]
  have hd_y : HasDerivAt (fun s ↦ quadValue S₂ S₁ S₀ (y s) s)
      ((Optimization.weightedNormSq
          (policyEvalS2RHS Q R A_p B_p lam (ucGainK1 R B_p lam S₂) S₂ τ) (y τ) +
        2 * ⟪(S₂ τ).toEuclideanLin (y τ), linearPlantRHS A_p B_p lam (x τ) u_uc⟫_ℝ) +
        2 * (⟪y τ, policyEvalS1RHS Q R A_p B_p lam x_d (ucGainK1 R B_p lam S₂)
          (ucGainK0 R B_p lam S₁) S₂ S₁ τ⟫_ℝ +
          ⟪linearPlantRHS A_p B_p lam (x τ) u_uc, S₁ τ⟫_ℝ) +
        policyEvalS0RHS Q R B_p lam x_d (ucGainK0 R B_p lam S₁) S₁ τ) τ :=
    ((hasDerivAt_weightedNormSq hS2_τ (hS2 τ hτ) hy).add
      ((HasDerivAt.inner ℝ hy (hS1 τ hτ)).const_mul 2)).add (hS0 τ hτ)
  have heq_uc : Optimization.weightedNormSq
        (policyEvalS2RHS Q R A_p B_p lam (ucGainK1 R B_p lam S₂) S₂ τ) (x τ) +
      2 * ⟪(S₂ τ).toEuclideanLin (x τ), linearPlantRHS A_p B_p lam (x τ) u_uc⟫_ℝ +
      2 * (⟪x τ, policyEvalS1RHS Q R A_p B_p lam x_d (ucGainK1 R B_p lam S₂)
        (ucGainK0 R B_p lam S₁) S₂ S₁ τ⟫_ℝ +
        ⟪linearPlantRHS A_p B_p lam (x τ) u_uc, S₁ τ⟫_ℝ) +
      policyEvalS0RHS Q R B_p lam x_d (ucGainK0 R B_p lam S₁) S₁ τ =
      -stageCost Q R x_d (x τ) u_uc τ := by
    have heq := hd_y.unique (by simpa [y, hy_val, u_uc, ucOptControl_def] using h_uc_deriv)
    rwa [hy_val] at heq
  convert hd_u using 1
  have hR_uuc : R.toEuclideanLin u_uc =
      -((effInputMatrix B_p lam)ᵀ.toEuclideanLin (S₁ τ + (S₂ τ).toEuclideanLin (x τ))) := by
    rw [show u_uc = ucOptControl R B_p lam S₂ S₁ (x τ) τ from rfl,
      ucOptControl_eq_neg_inv_mul, map_neg, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv R hR_unit, Matrix.one_mul]
  have hCross : Optimization.weightedInner R (u τ) u_uc =
      -⟪(effInputMatrix B_p lam).toEuclideanLin (u τ), S₁ τ + (S₂ τ).toEuclideanLin (x τ)⟫_ℝ := by
    rw [Optimization.weightedInner_def, hR_uuc, inner_neg_right, ← inner_toEuclideanLin_left]
  have hNorm_uuc : Optimization.weightedNormSq R u_uc =
      -⟪(effInputMatrix B_p lam).toEuclideanLin u_uc, S₁ τ + (S₂ τ).toEuclideanLin (x τ)⟫_ℝ := by
    rw [Optimization.weightedNormSq_def, hR_uuc, inner_neg_right, ← inner_toEuclideanLin_left]
  have hSub := Optimization.weightedNormSq_sub_eq hR_sym.eq (u τ) u_uc
  have hQuadDiff :
      ⟪(S₂ τ).toEuclideanLin (x τ), linearPlantRHS A_p B_p lam (x τ) (u τ)⟫_ℝ -
        ⟪(S₂ τ).toEuclideanLin (x τ), linearPlantRHS A_p B_p lam (x τ) u_uc⟫_ℝ =
      ⟪(effInputMatrix B_p lam).toEuclideanLin (u τ), (S₂ τ).toEuclideanLin (x τ)⟫_ℝ -
        ⟪(effInputMatrix B_p lam).toEuclideanLin u_uc, (S₂ τ).toEuclideanLin (x τ)⟫_ℝ := by
    simp only [linearPlantRHS_def, inner_add_right, real_inner_comm ((S₂ τ).toEuclideanLin (x τ))]
    ring
  have hLinDiff :
      ⟪linearPlantRHS A_p B_p lam (x τ) (u τ), S₁ τ⟫_ℝ -
        ⟪linearPlantRHS A_p B_p lam (x τ) u_uc, S₁ τ⟫_ℝ =
      ⟪(effInputMatrix B_p lam).toEuclideanLin (u τ), S₁ τ⟫_ℝ -
        ⟪(effInputMatrix B_p lam).toEuclideanLin u_uc, S₁ τ⟫_ℝ := by
    simp only [linearPlantRHS_def, inner_add_left]; ring
  have hStageDiff :
      stageCost Q R x_d (x τ) (u τ) τ - stageCost Q R x_d (x τ) u_uc τ =
        Optimization.weightedNormSq R (u τ) - Optimization.weightedNormSq R u_uc := by
    simp only [stageCost_def]; ring
  simp only [inner_add_right] at hCross hNorm_uuc
  linarith [heq_uc, hSub, hCross, hNorm_uuc, hQuadDiff, hLinDiff, hStageDiff]

/-- Exact finite-horizon LQT completion of squares: for any continuous control `u` and linear
plant trajectory `x` on `[τ₀, t₁]`, the Bolza tracking cost decomposes into the unconstrained
optimal value `quadValue S₂ S₁ S₀ (x τ₀) τ₀` plus the integral of the `R`-weighted squared
deviation from `ucOptControl`. -/
theorem lqtCost_eq_quadValue_add_integral_sub_ucOptControl {n_x n_u : ℕ}
    {Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A_p : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {x_d : ℝ → EuclideanSpace ℝ (Fin n_x)} {t₀ t₁ : ℝ}
    {S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ} {S₁ : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {S₀ : ℝ → ℝ} {τ₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {u : ℝ → EuclideanSpace ℝ (Fin n_u)} (ht : t₀ ≤ t₁) (hR : R.PosDef) (hQ : Q.IsSymm)
    (hSol : IsUnconstrainedLQTSol Q_f Q R A_p B_p lam x_d t₀ t₁ S₂ S₁ S₀)
    (hxd_cont : ContinuousOn x_d (Icc t₀ t₁)) (hτ₀ : τ₀ ∈ Icc t₀ t₁)
    (hu_cont : ContinuousOn u (Icc τ₀ t₁))
    (hx : ∀ τ ∈ Icc τ₀ t₁, HasDerivAt x (linearPlantRHS A_p B_p lam (x τ) (u τ)) τ) :
    lqtCost Q_f Q R x_d τ₀ t₁ x u = quadValue S₂ S₁ S₀ (x τ₀) τ₀ +
      ∫ τ in τ₀..t₁, Optimization.weightedNormSq R (u τ -
        ucOptControl R B_p lam S₂ S₁ (x τ) τ) := by
  have hsub : Icc τ₀ t₁ ⊆ Icc t₀ t₁ := Icc_subset_Icc_left hτ₀.1
  have hx_cont : ContinuousOn x (Icc τ₀ t₁) :=
    fun τ hτ ↦ (hx τ hτ).continuousAt.continuousWithinAt
  have hS1_on : ContinuousOn S₁ (Icc τ₀ t₁) :=
    fun τ hτ ↦ (hSol.2.2.1 τ (hsub hτ)).continuousAt.continuousWithinAt
  have hu_uc_cont : ContinuousOn (fun τ ↦ ucOptControl R B_p lam S₂ S₁ (x τ) τ) (Icc τ₀ t₁) := by
    have hsum := hS1_on.add
      (continuousOn_toEuclideanLin_apply
        (continuousOn_matrix_of_hasDerivAt fun τ hτ ↦ hSol.2.1 τ (hsub hτ)) hx_cont)
    exact (continuousOn_toEuclideanLin_apply continuousOn_const hsum).neg.congr
      fun τ _ ↦ ucOptControl_eq_neg_inv_mul R B_p lam S₂ S₁ (x τ) τ
  have hres_cont : ContinuousOn
      (fun τ ↦ Optimization.weightedNormSq R (u τ - ucOptControl R B_p lam S₂ S₁ (x τ) τ))
      (Icc τ₀ t₁) :=
    (hu_cont.sub hu_uc_cont).inner
      (continuousOn_toEuclideanLin_apply continuousOn_const (hu_cont.sub hu_uc_cont))
  have hstage_cont : ContinuousOn (fun τ ↦ stageCost Q R x_d (x τ) (u τ) τ) (Icc τ₀ t₁) :=
    ((hx_cont.sub (hxd_cont.mono hsub)).inner
      (continuousOn_toEuclideanLin_apply continuousOn_const (hx_cont.sub (hxd_cont.mono hsub)))).add
      (hu_cont.inner (continuousOn_toEuclideanLin_apply continuousOn_const hu_cont))
  have hint_res : IntervalIntegrable
      (fun τ ↦ Optimization.weightedNormSq R (u τ - ucOptControl R B_p lam S₂ S₁ (x τ) τ))
      volume τ₀ t₁ := ((uIcc_of_le hτ₀.2).symm ▸ hres_cont).intervalIntegrable
  have hint_stage : IntervalIntegrable (fun τ ↦ stageCost Q R x_d (x τ) (u τ) τ) volume τ₀ t₁ :=
    ((uIcc_of_le hτ₀.2).symm ▸ hstage_cont).intervalIntegrable
  have hderiv : ∀ τ ∈ uIcc τ₀ t₁, HasDerivAt (fun s ↦ quadValue S₂ S₁ S₀ (x s) s)
      (Optimization.weightedNormSq R (u τ - ucOptControl R B_p lam S₂ S₁ (x τ) τ) -
        stageCost Q R x_d (x τ) (u τ) τ) τ := by
    rw [uIcc_of_le hτ₀.2]
    exact fun τ hτ ↦ hasDerivAt_quadValue_of_isUnconstrainedLQTSol hR hQ hSol (hsub hτ) (hx τ hτ)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_res.sub hint_stage)
  rw [intervalIntegral.integral_sub hint_res hint_stage,
    quadValue_terminal_of_isPolicyEvalSol (hSol.2.2.2.2.1 ▸ hSol.1 t₁ ⟨ht, le_rfl⟩) hSol (x t₁)]
    at hftc
  rw [lqtCost_def]; linarith

/-- Global unconstrained optimality: `quadValue S₂ S₁ S₀ (x τ₀) τ₀` lower-bounds `lqtCost` over
all continuous controls `u` on `[τ₀, t₁]`. -/
theorem quadValue_le_lqtCost_of_isUnconstrainedLQTSol {n_x n_u : ℕ}
    {Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A_p : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {x_d : ℝ → EuclideanSpace ℝ (Fin n_x)} {t₀ t₁ : ℝ}
    {S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ} {S₁ : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {S₀ : ℝ → ℝ} {τ₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {u : ℝ → EuclideanSpace ℝ (Fin n_u)} (ht : t₀ ≤ t₁) (hR : R.PosDef) (hQ : Q.IsSymm)
    (hSol : IsUnconstrainedLQTSol Q_f Q R A_p B_p lam x_d t₀ t₁ S₂ S₁ S₀)
    (hxd_cont : ContinuousOn x_d (Icc t₀ t₁)) (hτ₀ : τ₀ ∈ Icc t₀ t₁)
    (hu_cont : ContinuousOn u (Icc τ₀ t₁))
    (hx : ∀ τ ∈ Icc τ₀ t₁, HasDerivAt x (linearPlantRHS A_p B_p lam (x τ) (u τ)) τ) :
    quadValue S₂ S₁ S₀ (x τ₀) τ₀ ≤ lqtCost Q_f Q R x_d τ₀ t₁ x u := by
  rw [lqtCost_eq_quadValue_add_integral_sub_ucOptControl ht hR hQ hSol hxd_cont hτ₀ hu_cont hx]
  have hnn : 0 ≤ ∫ τ in τ₀..t₁,
      Optimization.weightedNormSq R (u τ - ucOptControl R B_p lam S₂ S₁ (x τ) τ) :=
    intervalIntegral.integral_nonneg hτ₀.2 fun τ _ ↦
      Optimization.weightedNormSq_nonneg hR.posSemidef _
  linarith

/-- Policy-evaluation recovery: when `K₁ = ucGainK1 R B_p lam S₂` and `K₀ = ucGainK0 R B_p lam S₁`,
the affine feedback law `linearFeedback K₁ K₀` coincides with `ucOptControl`. -/
theorem ucOptControl_eq_linearFeedback {n_x n_u : ℕ} (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ) (S₁ : ℝ → EuclideanSpace ℝ (Fin n_x))
    {K₁ : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ} {K₀ : ℝ → EuclideanSpace ℝ (Fin n_u)}
    (hK₁ : K₁ = ucGainK1 R B_p lam S₂) (hK₀ : K₀ = ucGainK0 R B_p lam S₁)
    (x : EuclideanSpace ℝ (Fin n_x)) (τ : ℝ) :
    linearFeedback K₁ K₀ x τ = ucOptControl R B_p lam S₂ S₁ x τ := by
  rw [hK₁, hK₀, ucOptControl_def]

/-- Policy-evaluation attainment of the unconstrained optimal value along `ucOptControl`. -/
theorem lqtCost_ucOptControl_eq_quadValue {n_x n_u : ℕ}
    {Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A_p : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {x_d : ℝ → EuclideanSpace ℝ (Fin n_x)} {t₀ t₁ : ℝ}
    {S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ} {S₁ : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {S₀ : ℝ → ℝ} {τ₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n_x)}
    (ht : t₀ ≤ t₁) (hR : R.PosDef) (hQ : Q.IsSymm)
    (hSol : IsUnconstrainedLQTSol Q_f Q R A_p B_p lam x_d t₀ t₁ S₂ S₁ S₀)
    (hxd_cont : ContinuousOn x_d (Icc t₀ t₁)) (hτ₀ : τ₀ ∈ Icc t₀ t₁)
    (hx : ∀ τ ∈ Icc τ₀ t₁,
      HasDerivAt x (linearPlantRHS A_p B_p lam (x τ) (ucOptControl R B_p lam S₂ S₁ (x τ) τ)) τ) :
    lqtCost Q_f Q R x_d τ₀ t₁ x (fun τ ↦ ucOptControl R B_p lam S₂ S₁ (x τ) τ) =
      quadValue S₂ S₁ S₀ (x τ₀) τ₀ := by
  have hsub : Icc τ₀ t₁ ⊆ Icc t₀ t₁ := Icc_subset_Icc_left hτ₀.1
  have hS1_on : ContinuousOn S₁ (Icc τ₀ t₁) :=
    fun τ hτ ↦ (hSol.2.2.1 τ (hsub hτ)).continuousAt.continuousWithinAt
  have hu_cont : ContinuousOn (fun τ ↦ ucOptControl R B_p lam S₂ S₁ (x τ) τ) (Icc τ₀ t₁) := by
    have hsum := hS1_on.add
      (continuousOn_toEuclideanLin_apply
        (continuousOn_matrix_of_hasDerivAt fun τ hτ ↦ hSol.2.1 τ (hsub hτ))
        fun τ hτ ↦ (hx τ hτ).continuousAt.continuousWithinAt)
    exact (continuousOn_toEuclideanLin_apply continuousOn_const hsum).neg.congr
      fun τ _ ↦ ucOptControl_eq_neg_inv_mul R B_p lam S₂ S₁ (x τ) τ
  rw [lqtCost_eq_quadValue_add_integral_sub_ucOptControl ht hR hQ hSol hxd_cont hτ₀ hu_cont hx]
  simp

/-- Literal printed Remark 1 feedforward term `K₀^{print}(τ) = -R⁻¹ B_pᵀ S₁(τ)` omitting the
actuator effectiveness factor `Λ` (`main.tex`, line 175). -/
noncomputable def ucGainK0_noLam {n_x n_u : ℕ} (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (S₁ : ℝ → EuclideanSpace ℝ (Fin n_x)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin n_u) := -((R⁻¹ * B_pᵀ).toEuclideanLin (S₁ τ))

/-- Definitional unfolding of `ucGainK0_noLam`. -/
theorem ucGainK0_noLam_def {n_x n_u : ℕ} (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (S₁ : ℝ → EuclideanSpace ℝ (Fin n_x)) (τ : ℝ) :
    ucGainK0_noLam R B_p S₁ τ = -((R⁻¹ * B_pᵀ).toEuclideanLin (S₁ τ)) := rfl

private def fin1Mat (c : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c
@[simp] private theorem fin1Mat_apply (c : ℝ) (i j : Fin 1) : fin1Mat c i j = c := rfl
private theorem fin1_weightedNormSq (c : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    Optimization.weightedNormSq (fin1Mat c) v = c * v 0 ^ 2 := by
  rw [Optimization.weightedNormSq_eq_sum]; simp; ring
private theorem fin1_inner (u v : EuclideanSpace ℝ (Fin 1)) : ⟪u, v⟫_ℝ = u 0 * v 0 := by
  simp [PiLp.inner_apply, mul_comm]
private theorem fin1_toEuclideanLin (c : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    ((fin1Mat c).toEuclideanLin v) 0 = c * v 0 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Remark 1 counterexample witness on `Fin 1`: for `A_p = 0`, `B_p = 1`, `lam = ![2]`, `Q_f = 1`,
`Q = 0`, `R = 1`, constant reference `x_d = const !₂[1]`, and `[t₀, t₁] = [0, 1]`, the exact
unconstrained LQT Riccati/adjoint solution `(S₂, S₁, S₀)` satisfies `IsUnconstrainedLQTSol`,
while the feedback controller using the printed Remark 1 feedforward term `ucGainK0_noLam`
(omitting `Λ`) differs from `ucOptControl` and incurs strictly higher Bolza cost (`2 / 5 > 1 / 5`)
from initial state `x₀ = 0`. -/
theorem unconstrainedLQT_noLam_suboptimal_fin1 :
    let A_p : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B_p : Matrix (Fin 1) (Fin 1) ℝ := 1
    let lam : Fin 1 → ℝ := ![2]
    let Q_f : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x_d : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ !₂[(1 : ℝ)]
    let S₂ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun τ ↦ Matrix.of fun _ _ ↦ 1 / (5 - 4 * τ)
    let S₁ : ℝ → EuclideanSpace ℝ (Fin 1) := fun τ ↦ (-1 / (5 - 4 * τ)) • !₂[(1 : ℝ)]
    let S₀ : ℝ → ℝ := fun τ ↦ 1 / (5 - 4 * τ)
    let K₁ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := ucGainK1 R B_p lam S₂
    let K₀_noLam : ℝ → EuclideanSpace ℝ (Fin 1) := ucGainK0_noLam R B_p S₁
    let x_opt : ℝ → EuclideanSpace ℝ (Fin 1) := fun τ ↦ ((4 * τ) / 5) • !₂[(1 : ℝ)]
    let x_noLam : ℝ → EuclideanSpace ℝ (Fin 1) := fun τ ↦ ((2 * τ) / 5) • !₂[(1 : ℝ)]
    IsUnconstrainedLQTSol Q_f Q R A_p B_p lam x_d 0 1 S₂ S₁ S₀ ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        HasDerivAt x_opt (linearPlantRHS A_p B_p lam (x_opt τ)
          (ucOptControl R B_p lam S₂ S₁ (x_opt τ) τ)) τ) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        HasDerivAt x_noLam (linearPlantRHS A_p B_p lam (x_noLam τ)
          (linearFeedback K₁ K₀_noLam (x_noLam τ) τ)) τ) ∧
      x_opt 0 = 0 ∧ x_noLam 0 = 0 ∧
      linearFeedback K₁ K₀_noLam 0 0 ≠ ucOptControl R B_p lam S₂ S₁ 0 0 ∧
      lqtCost Q_f Q R x_d 0 1 x_opt (fun τ ↦ ucOptControl R B_p lam S₂ S₁ (x_opt τ) τ) = 1 / 5 ∧
      lqtCost Q_f Q R x_d 0 1 x_noLam (fun τ ↦ linearFeedback K₁ K₀_noLam (x_noLam τ) τ) =
        2 / 5 ∧
      lqtCost Q_f Q R x_d 0 1 x_opt (fun τ ↦ ucOptControl R B_p lam S₂ S₁ (x_opt τ) τ) <
        lqtCost Q_f Q R x_d 0 1 x_noLam (fun τ ↦ linearFeedback K₁ K₀_noLam (x_noLam τ) τ) := by
  intro A_p B_p lam Q_f Q R x_d S₂ S₁ S₀ K₁ K₀_noLam x_opt x_noLam
  let e₀ : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]
  have h1mat : (1 : Matrix (Fin 1) (Fin 1) ℝ) = fin1Mat 1 := by
    ext i j; fin_cases i; fin_cases j; rfl
  have h0mat : (0 : Matrix (Fin 1) (Fin 1) ℝ) = fin1Mat 0 := by
    ext i j; fin_cases i; fin_cases j; rfl
  have hBeff : effInputMatrix B_p lam = fin1Mat 2 := by
    ext i j; fin_cases i; fin_cases j; simp [effInputMatrix_def, B_p, lam]
  have hden : ∀ τ ∈ Icc (0 : ℝ) 1, (5 : ℝ) - 4 * τ ≠ 0 := fun τ hτ ↦ by linarith [hτ.2]
  have hinv : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (5 - 4 * s)⁻¹) (4 / (5 - 4 * τ) ^ 2) τ := fun τ hτ ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ 5 - 4 * s) (-4) τ :=
      ((hasDerivAt_const τ (5 : ℝ)).sub ((hasDerivAt_id τ).const_mul (4 : ℝ))).congr_deriv (by ring)
    exact (hd.inv (hden τ hτ)).congr_deriv (by ring)
  have hS2_eq : S₂ = fun τ ↦ fin1Mat (5 - 4 * τ)⁻¹ := funext fun τ ↦ by simp [S₂, fin1Mat]
  have hS1_eq : S₁ = fun τ ↦ (-(5 - 4 * τ)⁻¹) • e₀ := funext fun τ ↦ by simp [S₁, e₀, neg_div]
  have hSol : IsUnconstrainedLQTSol Q_f Q R A_p B_p lam x_d 0 1 S₂ S₁ S₀ := by
    refine ⟨fun τ _ ↦ by ext i j; fin_cases i; fin_cases j; rfl,
      fun τ hτ ↦ ?_, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_,
      by ext i j; fin_cases i; fin_cases j; norm_num [S₂, Q_f],
      by ext i; fin_cases i; norm_num [S₁, Q_f, x_d],
      by simp only [S₀, Q_f, x_d, show (1 : Matrix (Fin 1) (Fin 1) ℝ) = fin1Mat 1 from h1mat,
        fin1_weightedNormSq]; norm_num⟩
    · refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
      fin_cases i; fin_cases j
      refine ((hinv τ hτ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [S₂])).congr_deriv ?_
      simp [policyEvalS2RHS_def, closedLoopMatrix_def, ucGainK1_def, hBeff, Q, R, A_p,
        S₂, Matrix.mul_apply]; have hd := hden τ hτ; field_simp [hd]; ring
    · refine (((hinv τ hτ).neg.smul_const e₀).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [S₁, e₀, neg_div])).congr_deriv ?_
      ext i; fin_cases i
      simp [policyEvalS1RHS_def, closedLoopMatrix_def, ucGainK1_def, ucGainK0_def, hBeff, Q, R,
        A_p, x_d, e₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, S₂, S₁]
      have hd := hden τ hτ; field_simp [hd]; ring
    · refine ((hinv τ hτ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [S₀])).congr_deriv ?_
      have hK0 : (ucGainK0 R B_p lam S₁ τ) 0 = 2 * (5 - 4 * τ)⁻¹ := by
        simp [ucGainK0_def, hBeff, R, hS1_eq, e₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [policyEvalS0RHS_def, show Q = fin1Mat 0 from h0mat, show R = fin1Mat 1 from h1mat,
        fin1_weightedNormSq, fin1_weightedNormSq, fin1_inner, hBeff, fin1_toEuclideanLin]
      have hK0' : (ucGainK0 (fin1Mat 1) B_p lam S₁ τ) 0 = 2 * (5 - 4 * τ)⁻¹ := by
        simpa [← h1mat] using hK0
      rw [hK0']; simp [hS1_eq, e₀]; have hd := hden τ hτ; field_simp [hd]; ring
  have hRinv : R⁻¹ = fin1Mat 1 := by ext i j; fin_cases i; fin_cases j; simp [R, fin1Mat]
  have hfin1_mul (a b : ℝ) : fin1Mat a * fin1Mat b = fin1Mat (a * b) := by
    ext i j; fin_cases i; fin_cases j; simp [fin1Mat, Matrix.mul_apply]
  have hfin1_tr (a : ℝ) : (fin1Mat a)ᵀ = fin1Mat a := rfl
  have hfin1_neg (a : ℝ) : -fin1Mat a = fin1Mat (-a) := rfl
  have hx_opt_deriv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt x_opt
      (linearPlantRHS A_p B_p lam (x_opt τ) (ucOptControl R B_p lam S₂ S₁ (x_opt τ) τ)) τ :=
    fun τ hτ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ (4 * s) / 5) (4 / 5) τ :=
        (((hasDerivAt_id τ).const_mul (4 : ℝ)).div_const 5).congr_deriv (by simp)
      refine ((hd.smul_const e₀).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [x_opt, e₀])).congr_deriv ?_
      ext i; fin_cases i
      rw [linearPlantRHS_def, ucOptControl_def, linearFeedback_def, ucGainK1_def, ucGainK0_def]
      simp only [hBeff, hRinv, hS2_eq, hS1_eq, hfin1_tr, hfin1_mul, hfin1_neg]
      simp [A_p, hfin1_mul, Matrix.mulVec, dotProduct, x_opt, e₀]
      have hd' := hden τ hτ; field_simp [hd']; ring
  have hx_noLam_deriv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt x_noLam
      (linearPlantRHS A_p B_p lam (x_noLam τ) (linearFeedback K₁ K₀_noLam (x_noLam τ) τ)) τ :=
    fun τ hτ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ (2 * s) / 5) (2 / 5) τ :=
        (((hasDerivAt_id τ).const_mul (2 : ℝ)).div_const 5).congr_deriv (by simp)
      refine ((hd.smul_const e₀).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [x_noLam, e₀])).congr_deriv ?_
      ext i; fin_cases i
      rw [linearPlantRHS_def, linearFeedback_def]
      dsimp only [K₁, K₀_noLam]
      rw [ucGainK1_def, ucGainK0_noLam_def, hBeff, show B_p = fin1Mat 1 from h1mat]
      simp only [hRinv, hS2_eq, hS1_eq, hfin1_tr, hfin1_mul, hfin1_neg]
      simp [A_p, hfin1_mul, Matrix.mulVec, dotProduct, x_noLam, e₀]
      field_simp [show (5 : ℝ) - τ * 4 ≠ 0 by linarith [hτ.2]]; ring
  have hctrl_ne : linearFeedback K₁ K₀_noLam 0 0 ≠ ucOptControl R B_p lam S₂ S₁ 0 0 := by
    intro heq; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp [linearFeedback_def, ucOptControl_def, K₁, K₀_noLam, ucGainK1_def, ucGainK0_def,
      ucGainK0_noLam_def, hBeff, B_p, R, S₁, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] at h0
  have hJ_opt :
      lqtCost Q_f Q R x_d 0 1 x_opt (fun τ ↦ ucOptControl R B_p lam S₂ S₁ (x_opt τ) τ) = 1 / 5 := by
    rw [lqtCost_ucOptControl_eq_quadValue zero_le_one Matrix.PosDef.one
      (by simp [Q, Matrix.IsSymm]) hSol continuousOn_const ⟨le_rfl, zero_le_one⟩ hx_opt_deriv]
    simp [quadValue_def, x_opt, S₀]
  have hJ_noLam :
      lqtCost Q_f Q R x_d 0 1 x_noLam (fun τ ↦ linearFeedback K₁ K₀_noLam (x_noLam τ) τ) =
        2 / 5 := by
    rw [lqtCost_def, terminalCost_def, show Q_f = fin1Mat 1 from h1mat, fin1_weightedNormSq]
    have hstage_eq :
        EqOn (fun τ ↦ stageCost Q R x_d (x_noLam τ) (linearFeedback K₁ K₀_noLam (x_noLam τ) τ) τ)
          (fun _ ↦ (1 / 25 : ℝ)) (uIcc 0 1) := fun τ hτ ↦ by
      rw [uIcc_of_le zero_le_one] at hτ
      dsimp only
      rw [stageCost_def, show Q = fin1Mat 0 from h0mat, show R = fin1Mat 1 from h1mat,
        fin1_weightedNormSq, fin1_weightedNormSq, zero_mul, zero_add, one_mul]
      have hctrl : (linearFeedback K₁ K₀_noLam (x_noLam τ) τ) 0 = 1 / 5 := by
        rw [linearFeedback_def]
        dsimp only [K₁, K₀_noLam]
        rw [ucGainK1_def, ucGainK0_noLam_def, hBeff, show B_p = fin1Mat 1 from h1mat]
        simp only [hRinv, hS2_eq, hS1_eq, hfin1_tr, hfin1_mul, hfin1_neg]
        simp [Matrix.mulVec, dotProduct, x_noLam, e₀]
        field_simp [show (5 : ℝ) - τ * 4 ≠ 0 by linarith [hτ.2]]; ring
      rw [hctrl]; norm_num
    rw [intervalIntegral.integral_congr hstage_eq, intervalIntegral.integral_const]
    simp [x_noLam, x_d]; norm_num
  refine ⟨hSol, hx_opt_deriv, hx_noLam_deriv, by simp [x_opt], by simp [x_noLam],
    hctrl_ne, hJ_opt, hJ_noLam, ?_⟩
  rw [hJ_opt, hJ_noLam]; norm_num

end Papers.arxiv_2303_06221
