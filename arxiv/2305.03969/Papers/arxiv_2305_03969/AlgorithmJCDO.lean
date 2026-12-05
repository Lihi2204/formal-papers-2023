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

public import Papers.arxiv_2305_03969.CompressionAggregation
public import Papers.arxiv_2305_03969.DeadlineOptimization

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Joint Compression and Deadline Optimization (JCDO) Algorithm

Formalization of the alternating minimization subroutine `TransmissionPlan`, uniform positive
asymptotic slope preservation, monotonic descent and objective-difference convergence along
alternating iterates, online gradient norm and shape-factor estimators, deadline-filtered device
reception, unbiased global model round updates, multi-round JCDO execution, bisection step-count
complexity (Remark 5), and end-to-end non-vacuity witnesses from Zhang, Li, Liu, Jin, Zhu, Zhong,
and Quek, *Joint Compression and Deadline Optimization for Wireless Federated Learning*
(`arXiv:2305.03969v2`, Section 4.2.2, Algorithm 1, Footnote 1, and Remark 5) under standard Lean
axioms.

## Main declarations

- `transmissionPlanStep`, `transmissionPlanIter`, `pos_slope_of_base_slope`, `problemP3Obj_pos`,
  `problemP3Obj_nonneg`, `transmissionPlanStep_feasible`, `problemP3Obj_transmissionPlanStep_le`,
  `problemP3Obj_transmissionPlanStep_lt`, `transmissionPlanIter_feasible`,
  `antitone_problemP3Obj_transmissionPlanIter`, `bddBelow_problemP3Obj_transmissionPlanIter`,
  `tendsto_problemP3Obj_transmissionPlanIter`, `tendsto_transmissionPlan_obj_diff_zero`:
  alternating minimization of Problem $\mathscr{P}_3$ via closed-form sparse ratios and convex
  deadline optimization.
- `onlineGradBoundEst`, `onlineGradBoundEst_nonneg`, `norm_sq_le_onlineGradBoundEst`,
  `onlineShapeEst`, `gradientShapeFactor_le_onlineShapeEst`, `onlineShapeEst_nonneg`,
  `onlineShapeEst_le_one`, `onlineShapeEst_pos`: online running-maximum estimators for $G$ and
  $\alpha_m^{(t)}$.
- `receivedDeviceSet`, `mem_receivedDeviceSet_iff`, `prob_mem_receivedDeviceSet_eq_llnSuccessProb`,
  `jcdoRoundUpdate`, `jcdoRoundUpdate_eq_sub_aggregatedGradient`, `integral_jcdoRoundUpdate_eq`,
  `jcdoOuterStep`, `jcdoTrajectory`, `jcdoTrajectory_feasible`: deadline-filtered active device
  set, inverse-probability weighted model update, exact unbiasedness under wireless outage and
  stochastic sparsification, and multi-round JCDO state evolution.
- `jcdo_end_to_end_nonvacuous`: end-to-end joint instantiation on `canonicalFeelSystem`.
- `bisectionSparseRatio`, `bisectionSparseRatio_def`, `bisectionSparseRatio_le_one`,
  `bisectionSparseRatio_dist_le`, `bisectionSparseRatio_tol`, `bisectionTransmissionPlanStep`,
  `bisectionTransmissionPlanStep_def`, `bisectionTransmissionPlanStep_fst`,
  `bisectionTransmissionPlanStep_snd`, `transmissionPlanStepEvalCount`,
  `transmissionPlanStepEvalCount_def`, `transmissionPlanTotalEvalCount`,
  `transmissionPlanTotalEvalCount_def`, `remark5_transmissionPlan_complexity`,
  `remark5_paren_typo_strict_lt`, `remark5_complexity_witness`: bisection-based `TransmissionPlan`
  step approximation, $J (M k_1 + k_2)$ step complexity, strict parentheses-placement comparison,
  and concrete `canonicalFeelSystem` complexity witness.

## Source correspondence

- `JCDO_formal_paper_final.tex` (`arXiv:2305.03969v2`):
  - Section 4.2.2 Algorithm 1 (`\label{algo:sampling with relpacement}`, Function
    `TransmissionPlan`, lines 892--944; inner `TransmissionPlan` loop lines 916--930):
    `transmissionPlanStep`, `transmissionPlanIter`, `pos_slope_of_base_slope`,
    `transmissionPlanStep_feasible`, `problemP3Obj_transmissionPlanStep_le`,
    `antitone_problemP3Obj_transmissionPlanIter`, `tendsto_transmissionPlan_obj_diff_zero`.
  - Section 4.2.2 Algorithm 1 outer loop & Footnote 1 (lines 892--915 & 1004):
    `onlineGradBoundEst`, `onlineShapeEst`, `receivedDeviceSet`, `jcdoRoundUpdate`,
    `jcdoRoundUpdate_eq_sub_aggregatedGradient`, `integral_jcdoRoundUpdate_eq`,
    `jcdoOuterStep`, `jcdoTrajectory`, `jcdo_end_to_end_nonvacuous`.
  - Section 4.2.2 Remark 5 (`\label{remark: time complexity analysis}`, lines 1132--1141):
    `bisectionSparseRatio`, `bisectionSparseRatio_def`, `bisectionSparseRatio_le_one`,
    `bisectionSparseRatio_dist_le`, `bisectionSparseRatio_tol`, `bisectionTransmissionPlanStep`,
    `bisectionTransmissionPlanStep_def`, `bisectionTransmissionPlanStep_fst`,
    `bisectionTransmissionPlanStep_snd`, `transmissionPlanStepEvalCount`,
    `transmissionPlanStepEvalCount_def`, `transmissionPlanTotalEvalCount`,
    `transmissionPlanTotalEvalCount_def`, `remark5_transmissionPlan_complexity`,
    `remark5_paren_typo_strict_lt`, `remark5_complexity_witness`.

## Formalization notes

- In Remark 5 (`JCDO_formal_paper_final.tex:1139`), Algorithm 1 line 926 solves subproblem
  $\mathscr{P}_5$ inside the $J$-iteration `while` loop (`TransmissionPlan`), so $J$ alternating
  iterations perform $J (M k_1 + k_2)$ bisection evaluations
  ($\mathcal{O}(J (M \log_2(\mathscr{R}_1) + \log_2(\mathscr{R}_2)))$) rather than
  $J (M \log_2(\mathscr{R}_1)) + \log_2(\mathscr{R}_2)$ (where the closing parenthesis on
  line 1139 appears before $+\log_2(\mathscr{R}_2)$).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexOrder ProbabilityTheory Topology

namespace Papers.arxiv_2305_03969

/-! ### 1. Alternating Minimization (`TransmissionPlan`) and Objective Convergence -/

/-- One alternating minimization step updating all device sparsity ratios via `optimalSparseRatio`
at the current deadline `T_D` and then updating the deadline via `optimalDeadline`. -/
def transmissionPlanStep (sys : FeelSystem) (B_t : ℝ) (α : Fin sys.M → ℝ) (T_D : ℝ) :
    (Fin sys.M → ℝ) × ℝ :=
  let r' := fun m ↦ optimalSparseRatio sys m T_D
  (r', optimalDeadline sys B_t α r')

/-- Definitional equality for `transmissionPlanStep`. -/
theorem transmissionPlanStep_def (sys : FeelSystem) (B_t : ℝ) (α : Fin sys.M → ℝ) (T_D : ℝ) :
    transmissionPlanStep sys B_t α T_D =
      let r' := fun m ↦ optimalSparseRatio sys m T_D
      (r', optimalDeadline sys B_t α r') := by rfl

/-- First projection of `transmissionPlanStep` gives the updated sparsity-ratio vector. -/
@[simp, grind =]
theorem transmissionPlanStep_fst (sys : FeelSystem) (B_t : ℝ) (α : Fin sys.M → ℝ) (T_D : ℝ) :
    (transmissionPlanStep sys B_t α T_D).1 = fun m ↦ optimalSparseRatio sys m T_D := by rfl

/-- Second projection of `transmissionPlanStep` gives the updated deadline. -/
@[simp, grind =]
theorem transmissionPlanStep_snd (sys : FeelSystem) (B_t : ℝ) (α : Fin sys.M → ℝ) (T_D : ℝ) :
    (transmissionPlanStep sys B_t α T_D).2 =
      optimalDeadline sys B_t α (fun m ↦ optimalSparseRatio sys m T_D) := by rfl

/-- Alternating minimization iterate sequence starting at `(r₀, T₀)` and applying
`transmissionPlanStep` at every step. -/
def transmissionPlanIter (sys : FeelSystem) (B_t : ℝ) (α : Fin sys.M → ℝ)
    (r₀ : Fin sys.M → ℝ) (T₀ : ℝ) : ℕ → (Fin sys.M → ℝ) × ℝ
  | 0 => (r₀, T₀)
  | k + 1 => transmissionPlanStep sys B_t α (transmissionPlanIter sys B_t α r₀ T₀ k).2

/-- Initial iterate of `transmissionPlanIter`. -/
@[simp, grind =]
theorem transmissionPlanIter_zero (sys : FeelSystem) (B_t : ℝ) (α : Fin sys.M → ℝ)
    (r₀ : Fin sys.M → ℝ) (T₀ : ℝ) :
    transmissionPlanIter sys B_t α r₀ T₀ 0 = (r₀, T₀) := by rfl

/-- Successor step of `transmissionPlanIter`. -/
@[simp, grind =]
theorem transmissionPlanIter_succ (sys : FeelSystem) (B_t : ℝ) (α : Fin sys.M → ℝ)
    (r₀ : Fin sys.M → ℝ) (T₀ : ℝ) (k : ℕ) :
    transmissionPlanIter sys B_t α r₀ T₀ (k + 1) =
      transmissionPlanStep sys B_t α (transmissionPlanIter sys B_t α r₀ T₀ k).2 := by rfl

/-- Uniform positive asymptotic slope: if the base full-upload slope `B_t + ∑ m, w_m^2 * (α_m - 1)`
is strictly positive, then `B_t + ∑ m, w_m^2 * (α_m / r_m - 1)` remains strictly positive for every
feasible sparsity vector `r_m ∈ (0, 1]`. -/
theorem pos_slope_of_base_slope (sys : FeelSystem) {B_t : ℝ} {α r : Fin sys.M → ℝ}
    (hα : ∀ m, 0 < α m) (hr : ∀ m, r m ∈ Set.Ioc 0 1)
    (hslope : 0 < B_t + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m - 1)) :
    0 < B_t + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m - 1) := by
  have hsum : ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m - 1) ≤
      ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m - 1) := by
    refine Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ 1) (sq_nonneg _)
    rw [le_div_iff₀ (hr m).1]
    exact mul_le_of_le_one_right (hα m).le (hr m).2
  linarith

/-- Strict positivity of `problemP3Obj` on the feasible region `r_m ∈ (0, 1]` and
`maxCompTime sys < T_D` under positive base slope. -/
theorem problemP3Obj_pos (sys : FeelSystem) {B_t : ℝ} {α r : Fin sys.M → ℝ} {T_D : ℝ}
    (hα : ∀ m, 0 < α m) (hr : ∀ m, r m ∈ Set.Ioc 0 1)
    (hslope : 0 < B_t + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m - 1))
    (hTD : maxCompTime sys < T_D) :
    0 < problemP3Obj sys B_t α r T_D := by
  rw [problemP3Obj_def]
  have hTD_pos : 0 < T_D := (maxCompTime_nonneg sys).trans_lt hTD
  refine mul_pos hTD_pos ?_
  have hsum : ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m - 1) ≤
      ∑ m : Fin sys.M,
        (deviceWeight sys.d m) ^ 2 * (α m / (r m * llnSuccessProb sys m (r m) T_D) - 1) := by
    refine Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ 1) (sq_nonneg _)
    have hq_pos : 0 < llnSuccessProb sys m (r m) T_D := llnSuccessProb_pos sys m (r m) T_D
    have hq_le : llnSuccessProb sys m (r m) T_D ≤ 1 :=
      llnSuccessProb_le_one sys m (hr m).1.le (lt_of_maxCompTime_lt hTD m)
    have hrq_pos : 0 < r m * llnSuccessProb sys m (r m) T_D := mul_pos (hr m).1 hq_pos
    have hrq_le : r m * llnSuccessProb sys m (r m) T_D ≤ 1 :=
      (mul_le_of_le_one_right (hr m).1.le hq_le).trans (hr m).2
    rw [le_div_iff₀ hrq_pos]
    exact mul_le_of_le_one_right (hα m).le hrq_le
  linarith

/-- Nonnegativity of `problemP3Obj` on the feasible region `r_m ∈ (0, 1]` and
`maxCompTime sys < T_D` under positive base slope. -/
theorem problemP3Obj_nonneg (sys : FeelSystem) {B_t : ℝ} {α r : Fin sys.M → ℝ} {T_D : ℝ}
    (hα : ∀ m, 0 < α m) (hr : ∀ m, r m ∈ Set.Ioc 0 1)
    (hslope : 0 < B_t + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m - 1))
    (hTD : maxCompTime sys < T_D) :
    0 ≤ problemP3Obj sys B_t α r T_D :=
  (problemP3Obj_pos sys hα hr hslope hTD).le

/-- Feasibility preservation of `transmissionPlanStep`: for any `T_D > maxCompTime sys`, the
updated sparsity ratios lie in `Set.Ioc 0 1` and the updated deadline strictly exceeds
`maxCompTime sys`. -/
theorem transmissionPlanStep_feasible (sys : FeelSystem) (B_t : ℝ) (α : Fin sys.M → ℝ)
    {T_D : ℝ} (hTD : maxCompTime sys < T_D) :
    (∀ m, (transmissionPlanStep sys B_t α T_D).1 m ∈ Set.Ioc 0 1) ∧
      maxCompTime sys < (transmissionPlanStep sys B_t α T_D).2 :=
  ⟨fun m ↦ optimalSparseRatio_mem_Ioc sys m (lt_of_maxCompTime_lt hTD m),
    maxCompTime_lt_optimalDeadline sys B_t α _⟩

/-- Two-stage monotonic descent of `problemP3Obj` across the compression-ratio update and the
deadline update within a single `transmissionPlanStep`. -/
theorem problemP3Obj_transmissionPlanStep_le (sys : FeelSystem) {B_t : ℝ}
    {α r : Fin sys.M → ℝ} {T_D : ℝ} (hα : ∀ m, 0 < α m)
    (hslope : 0 < B_t + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m - 1))
    (hr : ∀ m, r m ∈ Set.Ioc 0 1) (hTD : maxCompTime sys < T_D) :
    let step := transmissionPlanStep sys B_t α T_D
    problemP3Obj sys B_t α step.1 step.2 ≤
        problemP3Obj sys B_t α (fun m ↦ optimalSparseRatio sys m T_D) T_D ∧
      problemP3Obj sys B_t α (fun m ↦ optimalSparseRatio sys m T_D) T_D ≤
        problemP3Obj sys B_t α r T_D := by
  have hfeas := transmissionPlanStep_feasible sys B_t α hTD
  have hslope' := pos_slope_of_base_slope sys hα hfeas.1 hslope
  exact ⟨problemP3Obj_optimalDeadline_le sys B_t hα (fun m ↦ (hfeas.1 m).1) hslope' hTD,
    problemP3Obj_optimalSparseRatio_le sys B_t (lt_of_maxCompTime_lt hTD) (fun m ↦ (hα m).le) hr⟩

/-- Strict objective descent of `transmissionPlanStep` whenever either some device sparsity ratio
differs from `optimalSparseRatio sys m T_D` or `T_D` differs from the updated `optimalDeadline`. -/
theorem problemP3Obj_transmissionPlanStep_lt (sys : FeelSystem) {B_t : ℝ}
    {α r : Fin sys.M → ℝ} {T_D : ℝ} (hα : ∀ m, 0 < α m)
    (hslope : 0 < B_t + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m - 1))
    (hr : ∀ m, r m ∈ Set.Ioc 0 1) (hTD : maxCompTime sys < T_D)
    (hmove : (∃ m, r m ≠ optimalSparseRatio sys m T_D) ∨
      T_D ≠ (transmissionPlanStep sys B_t α T_D).2) :
    problemP3Obj sys B_t α (transmissionPlanStep sys B_t α T_D).1
        (transmissionPlanStep sys B_t α T_D).2 <
      problemP3Obj sys B_t α r T_D := by
  have hle := problemP3Obj_transmissionPlanStep_le sys hα hslope hr hTD
  have hfeas := transmissionPlanStep_feasible sys B_t α hTD
  have hslope' := pos_slope_of_base_slope sys hα hfeas.1 hslope
  rcases hmove with ⟨m₀, hne_r⟩ | hne_T
  · exact hle.1.trans_lt (problemP3Obj_optimalSparseRatio_lt sys B_t (lt_of_maxCompTime_lt hTD)
      (fun m ↦ (hα m).le) hr ⟨m₀, hα m₀, hne_r⟩)
  · exact (problemP3Obj_optimalDeadline_lt sys B_t hα (fun m ↦ (hfeas.1 m).1) hslope' hTD
      hne_T).trans_le hle.2

/-- Every iterate of `transmissionPlanIter` remains in the feasible region `(0, 1]^M × (T_max, ∞)`
whenever the initial pair `(r₀, T₀)` is feasible. -/
theorem transmissionPlanIter_feasible (sys : FeelSystem) (B_t : ℝ) (α : Fin sys.M → ℝ)
    {r₀ : Fin sys.M → ℝ} {T₀ : ℝ} (hr₀ : ∀ m, r₀ m ∈ Set.Ioc 0 1)
    (hT₀ : maxCompTime sys < T₀) (k : ℕ) :
    (∀ m, (transmissionPlanIter sys B_t α r₀ T₀ k).1 m ∈ Set.Ioc 0 1) ∧
      maxCompTime sys < (transmissionPlanIter sys B_t α r₀ T₀ k).2 := by
  induction k with
  | zero => exact ⟨hr₀, hT₀⟩
  | succ k ih => exact transmissionPlanStep_feasible sys B_t α ih.2

/-- Monotonic non-increasing property (`Antitone`) of `problemP3Obj` along the alternating
minimization sequence `transmissionPlanIter`. -/
theorem antitone_problemP3Obj_transmissionPlanIter (sys : FeelSystem) {B_t : ℝ}
    {α r₀ : Fin sys.M → ℝ} {T₀ : ℝ} (hα : ∀ m, 0 < α m)
    (hslope : 0 < B_t + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m - 1))
    (hr₀ : ∀ m, r₀ m ∈ Set.Ioc 0 1) (hT₀ : maxCompTime sys < T₀) :
    Antitone (fun k ↦ problemP3Obj sys B_t α
      (transmissionPlanIter sys B_t α r₀ T₀ k).1
      (transmissionPlanIter sys B_t α r₀ T₀ k).2) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hfeas := transmissionPlanIter_feasible sys B_t α hr₀ hT₀ k
  have hstep := problemP3Obj_transmissionPlanStep_le sys hα hslope hfeas.1 hfeas.2
  exact hstep.1.trans hstep.2

/-- The objective sequence `problemP3Obj` along `transmissionPlanIter` is bounded below by `0`. -/
theorem bddBelow_problemP3Obj_transmissionPlanIter (sys : FeelSystem) {B_t : ℝ}
    {α r₀ : Fin sys.M → ℝ} {T₀ : ℝ} (hα : ∀ m, 0 < α m)
    (hslope : 0 < B_t + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m - 1))
    (hr₀ : ∀ m, r₀ m ∈ Set.Ioc 0 1) (hT₀ : maxCompTime sys < T₀) :
    BddBelow (Set.range fun k ↦ problemP3Obj sys B_t α
      (transmissionPlanIter sys B_t α r₀ T₀ k).1
      (transmissionPlanIter sys B_t α r₀ T₀ k).2) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hfeas := transmissionPlanIter_feasible sys B_t α hr₀ hT₀ k
  exact problemP3Obj_nonneg sys hα hfeas.1 hslope hfeas.2

/-- Convergence of the objective values along `transmissionPlanIter` to their greatest lower bound
`⨅ k, obj k`. -/
theorem tendsto_problemP3Obj_transmissionPlanIter (sys : FeelSystem) {B_t : ℝ}
    {α r₀ : Fin sys.M → ℝ} {T₀ : ℝ} (hα : ∀ m, 0 < α m)
    (hslope : 0 < B_t + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m - 1))
    (hr₀ : ∀ m, r₀ m ∈ Set.Ioc 0 1) (hT₀ : maxCompTime sys < T₀) :
    let obj := fun k ↦ problemP3Obj sys B_t α
      (transmissionPlanIter sys B_t α r₀ T₀ k).1
      (transmissionPlanIter sys B_t α r₀ T₀ k).2
    Filter.Tendsto obj Filter.atTop (𝓝 (⨅ k, obj k)) :=
  tendsto_atTop_ciInf
    (antitone_problemP3Obj_transmissionPlanIter sys hα hslope hr₀ hT₀)
    (bddBelow_problemP3Obj_transmissionPlanIter sys hα hslope hr₀ hT₀)

/-- Consecutive objective differences `obj k - obj (k + 1)` along `transmissionPlanIter` converge
to `0` as `k → ∞`. -/
theorem tendsto_transmissionPlan_obj_diff_zero (sys : FeelSystem) {B_t : ℝ}
    {α r₀ : Fin sys.M → ℝ} {T₀ : ℝ} (hα : ∀ m, 0 < α m)
    (hslope : 0 < B_t + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m - 1))
    (hr₀ : ∀ m, r₀ m ∈ Set.Ioc 0 1) (hT₀ : maxCompTime sys < T₀) :
    let obj := fun k ↦ problemP3Obj sys B_t α
      (transmissionPlanIter sys B_t α r₀ T₀ k).1
      (transmissionPlanIter sys B_t α r₀ T₀ k).2
    Filter.Tendsto (fun k ↦ obj k - obj (k + 1)) Filter.atTop (𝓝 0) := by
  intro obj
  have hlim : Filter.Tendsto obj Filter.atTop (𝓝 (⨅ k, obj k)) :=
    tendsto_problemP3Obj_transmissionPlanIter sys hα hslope hr₀ hT₀
  have hshift : Filter.Tendsto (fun k ↦ obj (k + 1)) Filter.atTop (𝓝 (⨅ k, obj k)) :=
    hlim.comp (Filter.tendsto_add_atTop_nat 1)
  simpa [sub_self] using hlim.sub hshift

/-! ### 2. Online Parameter Estimators, Active Device Reception, and Round Update -/

/-- Online running-maximum estimator `max_{n ≤ t, m} ‖gHist n m‖ ^ 2` for the squared local
gradient norm bound `G` up to communication round `t`. -/
def onlineGradBoundEst (sys : FeelSystem) (t : ℕ)
    (gHist : ℕ → Fin sys.M → EuclideanSpace ℝ (Fin sys.S)) : ℝ :=
  (Finset.range (t + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t)) fun n ↦
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hM⟩⟩) fun m ↦ ‖gHist n m‖ ^ 2

/-- Definitional equality for `onlineGradBoundEst`. -/
theorem onlineGradBoundEst_def (sys : FeelSystem) (t : ℕ)
    (gHist : ℕ → Fin sys.M → EuclideanSpace ℝ (Fin sys.S)) :
    onlineGradBoundEst sys t gHist =
      (Finset.range (t + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t)) fun n ↦
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hM⟩⟩) fun m ↦
          ‖gHist n m‖ ^ 2 := by rfl

/-- Every historical squared gradient norm `‖gHist n m‖ ^ 2` with `n ≤ t` is bounded above by
`onlineGradBoundEst sys t gHist`. -/
theorem norm_sq_le_onlineGradBoundEst (sys : FeelSystem) {n t : ℕ} (hn : n ≤ t)
    (gHist : ℕ → Fin sys.M → EuclideanSpace ℝ (Fin sys.S)) (m : Fin sys.M) :
    ‖gHist n m‖ ^ 2 ≤ onlineGradBoundEst sys t gHist := by
  rw [onlineGradBoundEst_def]
  let f : ℕ → ℝ := fun k ↦
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hM⟩⟩) fun j ↦ ‖gHist k j‖ ^ 2
  have hm : ‖gHist n m‖ ^ 2 ≤ f n :=
    Finset.le_sup' (fun j : Fin sys.M ↦ ‖gHist n j‖ ^ 2) (Finset.mem_univ m)
  exact hm.trans (Finset.le_sup' f (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))

/-- Nonnegativity of `onlineGradBoundEst`. -/
theorem onlineGradBoundEst_nonneg (sys : FeelSystem) (t : ℕ)
    (gHist : ℕ → Fin sys.M → EuclideanSpace ℝ (Fin sys.S)) :
    0 ≤ onlineGradBoundEst sys t gHist :=
  (sq_nonneg ‖gHist 0 ⟨0, sys.hM⟩‖).trans
    (norm_sq_le_onlineGradBoundEst sys (Nat.zero_le t) gHist ⟨0, sys.hM⟩)

/-- Least-upper-bound characterization of `onlineGradBoundEst`. -/
theorem onlineGradBoundEst_le_iff (sys : FeelSystem) (t : ℕ)
    (gHist : ℕ → Fin sys.M → EuclideanSpace ℝ (Fin sys.S)) (B : ℝ) :
    onlineGradBoundEst sys t gHist ≤ B ↔
      ∀ n ≤ t, ∀ m : Fin sys.M, ‖gHist n m‖ ^ 2 ≤ B := by
  rw [onlineGradBoundEst_def, Finset.sup'_le_iff]
  simp only [Finset.mem_range, Nat.lt_succ_iff, Finset.sup'_le_iff, Finset.mem_univ,
    forall_true_left]

/-- Online running-maximum estimator `max_{n ≤ t} gradientShapeFactor (gDevHist n)` for a device's
gradient uniformity shape parameter `α_m^{(t)}` up to round `t`. -/
def onlineShapeEst {S : ℕ} (t : ℕ) (gDevHist : ℕ → EuclideanSpace ℝ (Fin S)) : ℝ :=
  (Finset.range (t + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t)) fun n ↦
    gradientShapeFactor (gDevHist n)

/-- Definitional equality for `onlineShapeEst`. -/
theorem onlineShapeEst_def {S : ℕ} (t : ℕ) (gDevHist : ℕ → EuclideanSpace ℝ (Fin S)) :
    onlineShapeEst t gDevHist =
      (Finset.range (t + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t)) fun n ↦
        gradientShapeFactor (gDevHist n) := by rfl

/-- Every historical shape factor `gradientShapeFactor (gDevHist n)` with `n ≤ t` is bounded above
by `onlineShapeEst t gDevHist`. -/
theorem gradientShapeFactor_le_onlineShapeEst {S : ℕ} {n t : ℕ} (hn : n ≤ t)
    (gDevHist : ℕ → EuclideanSpace ℝ (Fin S)) :
    gradientShapeFactor (gDevHist n) ≤ onlineShapeEst t gDevHist := by
  rw [onlineShapeEst_def]
  exact Finset.le_sup' (fun k ↦ gradientShapeFactor (gDevHist k))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

/-- Nonnegativity of `onlineShapeEst`. -/
theorem onlineShapeEst_nonneg {S : ℕ} (t : ℕ) (gDevHist : ℕ → EuclideanSpace ℝ (Fin S)) :
    0 ≤ onlineShapeEst t gDevHist :=
  (gradientShapeFactor_nonneg (gDevHist 0)).trans
    (gradientShapeFactor_le_onlineShapeEst (Nat.zero_le t) gDevHist)

/-- Unit upper bound `onlineShapeEst t gDevHist ≤ 1`. -/
theorem onlineShapeEst_le_one {S : ℕ} (t : ℕ) (gDevHist : ℕ → EuclideanSpace ℝ (Fin S)) :
    onlineShapeEst t gDevHist ≤ 1 := by
  rw [onlineShapeEst_def, Finset.sup'_le_iff]
  intro n _
  exact gradientShapeFactor_le_one (gDevHist n)

/-- Strict positivity of `onlineShapeEst` whenever at least one historical gradient up to round `t`
is nonzero. -/
theorem onlineShapeEst_pos {S : ℕ} {t : ℕ} {gDevHist : ℕ → EuclideanSpace ℝ (Fin S)}
    (h_nz : ∃ n ≤ t, gDevHist n ≠ 0) :
    0 < onlineShapeEst t gDevHist := by
  obtain ⟨n, hn, hgn⟩ := h_nz
  have hgn_pi : ∃ i : Fin S, gDevHist n i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hgn (by ext i; exact hall i)
  obtain ⟨i₀, hi₀⟩ := hgn_pi
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (Fin.pos i₀)
  have hl1_pos : 0 < ∑ i : Fin S, |gDevHist n i| :=
    lt_of_lt_of_le (abs_pos.mpr hi₀)
      (Finset.single_le_sum (fun i _ ↦ abs_nonneg (gDevHist n i)) (Finset.mem_univ i₀))
  have hl2_pos : 0 < ∑ i : Fin S, (gDevHist n i) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (gDevHist n i)) (Finset.mem_univ i₀))
  have hsf_pos : 0 < gradientShapeFactor (gDevHist n) := by
    rw [gradientShapeFactor_def, Optimization.sparsifyShapeFactor_def]
    simp only [Fintype.card_fin]
    exact div_pos (sq_pos_of_pos hl1_pos) (mul_pos hS_pos hl2_pos)
  exact hsf_pos.trans_le (gradientShapeFactor_le_onlineShapeEst hn gDevHist)

/-- Active received-update device set `{m | compTime sys m + uploadTime sys m (s m) (hSq m) ≤ T_D}`
at deadline `T_D` for per-device nonzero upload counts `s` and squared channel gains `hSq`. -/
def receivedDeviceSet (sys : FeelSystem) (T_D : ℝ) (s hSq : Fin sys.M → ℝ) : Finset (Fin sys.M) :=
  @Finset.filter (Fin sys.M)
    (fun m ↦ compTime sys m + uploadTime sys m (s m) (hSq m) ≤ T_D)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional equality for `receivedDeviceSet`. -/
theorem receivedDeviceSet_def (sys : FeelSystem) (T_D : ℝ) (s hSq : Fin sys.M → ℝ) :
    receivedDeviceSet sys T_D s hSq =
      @Finset.filter (Fin sys.M)
        (fun m ↦ compTime sys m + uploadTime sys m (s m) (hSq m) ≤ T_D)
        (fun _ ↦ Classical.propDecidable _) Finset.univ := by rfl

/-- Membership characterization for `receivedDeviceSet`. -/
@[simp, grind =]
theorem mem_receivedDeviceSet_iff (sys : FeelSystem) (T_D : ℝ) (s hSq : Fin sys.M → ℝ)
    (m : Fin sys.M) :
    m ∈ receivedDeviceSet sys T_D s hSq ↔
      compTime sys m + uploadTime sys m (s m) (hSq m) ≤ T_D := by
  classical
  simp [receivedDeviceSet_def]

/-- Under a centered proper complex Gaussian Rayleigh fading channel `h` with deterministic upload
count `s m = S * r m` (`0 ≤ r m`, `compTime sys m < T_D`), the probability that device `m` belongs
to `receivedDeviceSet` equals `llnSuccessProb sys m (r m) T_D`. -/
theorem prob_mem_receivedDeviceSet_eq_llnSuccessProb (sys : FeelSystem)
    {Ω : Type*} [MeasureSpace Ω] {C : Matrix (Fin sys.M) (Fin sys.M) ℂ} (hC : C.PosSemidef)
    (hdiag : ∀ m, (C m m).re = sys.σSq m) {h : Ω → Fin sys.M → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 C) (ℙ : Measure Ω))
    (m : Fin sys.M) {r : Fin sys.M → ℝ} {T_D : ℝ} (hr : 0 ≤ r m)
    (hTD : compTime sys m < T_D) :
    (ℙ : Measure Ω).real
        {ω | m ∈ receivedDeviceSet sys T_D (fun k ↦ (sys.S : ℝ) * r k)
          (fun k ↦ ‖h ω k‖ ^ 2)} =
      llnSuccessProb sys m (r m) T_D := by
  have hset : {ω : Ω | m ∈ receivedDeviceSet sys T_D (fun k ↦ (sys.S : ℝ) * r k)
      (fun k ↦ ‖h ω k‖ ^ 2)} =
      {ω : Ω | uploadTime sys m ((sys.S : ℝ) * r m) (‖h ω m‖ ^ 2) ≤ T_D - compTime sys m} := by
    ext ω
    change m ∈ receivedDeviceSet sys T_D _ _ ↔ uploadTime sys m _ _ ≤ T_D - compTime sys m
    rw [mem_receivedDeviceSet_iff]
    constructor <;> intro hle <;> linarith
  rw [hset]
  exact exactSuccessProb_eq_llnSuccessProb sys hC hdiag hh m hr hTD

/-- Global model parameter update `w - η • ∑ m ∈ K_rx, (d_m / (d * q_m)) • compG m` over the
received device set `K_rx`. -/
def jcdoRoundUpdate (sys : FeelSystem) (w : EuclideanSpace ℝ (Fin sys.S)) (η : ℝ)
    (K_rx : Finset (Fin sys.M)) (q : Fin sys.M → ℝ)
    (compG : Fin sys.M → EuclideanSpace ℝ (Fin sys.S)) : EuclideanSpace ℝ (Fin sys.S) :=
  w - η • ∑ m ∈ K_rx, ((sys.d m : ℝ) / ((totalSamples sys : ℝ) * q m)) • compG m

/-- Definitional equality for `jcdoRoundUpdate`. -/
theorem jcdoRoundUpdate_def (sys : FeelSystem) (w : EuclideanSpace ℝ (Fin sys.S)) (η : ℝ)
    (K_rx : Finset (Fin sys.M)) (q : Fin sys.M → ℝ)
    (compG : Fin sys.M → EuclideanSpace ℝ (Fin sys.S)) :
    jcdoRoundUpdate sys w η K_rx q compG =
      w - η • ∑ m ∈ K_rx, ((sys.d m : ℝ) / ((totalSamples sys : ℝ) * q m)) • compG m := by rfl

/-- Coordinate evaluation of `jcdoRoundUpdate`. -/
@[simp, grind =]
theorem jcdoRoundUpdate_apply (sys : FeelSystem) (w : EuclideanSpace ℝ (Fin sys.S)) (η : ℝ)
    (K_rx : Finset (Fin sys.M)) (q : Fin sys.M → ℝ)
    (compG : Fin sys.M → EuclideanSpace ℝ (Fin sys.S)) (i : Fin sys.S) :
    jcdoRoundUpdate sys w η K_rx q compG i =
      w i - η * ∑ m ∈ K_rx, ((sys.d m : ℝ) / ((totalSamples sys : ℝ) * q m)) * compG m i := by
  simp [jcdoRoundUpdate_def, Finset.sum_apply]

/-- Exact bridge between the active-set sum in `jcdoRoundUpdate` and the indicator-weighted
all-device `aggregatedGradient`. -/
theorem jcdoRoundUpdate_eq_sub_aggregatedGradient (sys : FeelSystem)
    (w : EuclideanSpace ℝ (Fin sys.S)) (η : ℝ) (K_rx : Finset (Fin sys.M))
    (q : Fin sys.M → ℝ) (compG : Fin sys.M → EuclideanSpace ℝ (Fin sys.S)) :
    jcdoRoundUpdate sys w η K_rx q compG =
      w - η • aggregatedGradient sys q (fun m ↦ if m ∈ K_rx then 1 else 0) compG := by
  rw [jcdoRoundUpdate_def, aggregatedGradient_def]
  congr 2
  rw [← Finset.sum_subset (Finset.subset_univ K_rx)]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [receivedGradient_def, ite_eq_left_iff.mpr (fun h ↦ absurd hm h), one_smul,
      mul_comm (totalSamples sys : ℝ) (q m)]
  · intro m _ hm
    rw [receivedGradient_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hm), zero_smul, smul_zero]

private lemma integrable_finsetSum_univ {Ω E : Type*} [MeasureSpace Ω]
    [NormedAddCommGroup E] {M : ℕ} {f : Fin M → Ω → E}
    (hf : ∀ m, Integrable (f m) (ℙ : Measure Ω)) :
    Integrable (fun ω ↦ ∑ m : Fin M, f m ω) (ℙ : Measure Ω) := by
  have h : ∀ s : Finset (Fin M), Integrable (fun ω ↦ ∑ m ∈ s, f m ω) (ℙ : Measure Ω) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert m s hms ih =>
      simp_rw [Finset.sum_insert hms]
      exact (hf m).add ih
  exact h Finset.univ

private lemma integrable_aggregatedGradient (sys : FeelSystem)
    {Ω : Type*} [MeasureSpace Ω] (q : Fin sys.M → ℝ) {Y : Fin sys.M → Ω → ℝ}
    (hY_meas : ∀ m, Measurable (Y m)) (hY_bdd : ∀ m ω, |Y m ω| ≤ 1)
    {compG : Fin sys.M → Ω → EuclideanSpace ℝ (Fin sys.S)}
    (hcompG_int : ∀ m, Integrable (compG m) (ℙ : Measure Ω)) :
    Integrable (fun ω ↦ aggregatedGradient sys q (fun m ↦ Y m ω) (fun m ↦ compG m ω))
      (ℙ : Measure Ω) := by
  simp_rw [aggregatedGradient_def, receivedGradient_def]
  refine integrable_finsetSum_univ fun m ↦ ?_
  have haesm : AEStronglyMeasurable (fun ω ↦ Y m ω • compG m ω) (ℙ : Measure Ω) :=
    (hY_meas m).aestronglyMeasurable.smul (hcompG_int m).aestronglyMeasurable
  have hbound : ∀ᵐ ω ∂(ℙ : Measure Ω), ‖Y m ω • compG m ω‖ ≤ ‖compG m ω‖ := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hY_bdd m ω)
  exact ((hcompG_int m).norm.mono' haesm hbound).smul
    ((sys.d m : ℝ) / (q m * (totalSamples sys : ℝ)))

/-- Unbiasedness of `jcdoRoundUpdate`: on a probability space where each device belongs to `K_rx`
with nonzero probability `q m` independently of its integrable unbiased compressed gradient
`compG m` (`𝔼[compG m] = g m`), the expected next-round model equals the exact sample-weighted
gradient step `w - η • ∑ m, deviceWeight sys.d m • g m`. -/
theorem integral_jcdoRoundUpdate_eq (sys : FeelSystem)
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (w : EuclideanSpace ℝ (Fin sys.S)) (η : ℝ)
    {K_rx : Ω → Finset (Fin sys.M)} {q : Fin sys.M → ℝ} (hq : ∀ m, q m ≠ 0)
    (hK_meas : ∀ m, MeasurableSet {ω | m ∈ K_rx ω})
    (hK_prob : ∀ m, (ℙ : Measure Ω).real {ω | m ∈ K_rx ω} = q m)
    {compG : Fin sys.M → Ω → EuclideanSpace ℝ (Fin sys.S)}
    {g : Fin sys.M → EuclideanSpace ℝ (Fin sys.S)}
    (hcompG_int : ∀ m, Integrable (compG m) (ℙ : Measure Ω))
    (hcompG_mean : ∀ m, ∫ ω, compG m ω ∂(ℙ : Measure Ω) = g m)
    (hindep : ∀ m, ProbabilityTheory.IndepFun
      (fun ω ↦ if m ∈ K_rx ω then (1 : ℝ) else 0) (compG m) (ℙ : Measure Ω)) :
    ∫ ω, jcdoRoundUpdate sys w η (K_rx ω) q (fun m ↦ compG m ω) ∂(ℙ : Measure Ω) =
      w - η • ∑ m : Fin sys.M, deviceWeight sys.d m • g m := by
  let Y : Fin sys.M → Ω → ℝ := fun m ω ↦ if m ∈ K_rx ω then 1 else 0
  have hY_meas : ∀ m, Measurable (Y m) := fun m ↦
    Measurable.ite (hK_meas m) measurable_const measurable_const
  have hY_zero_one : ∀ m ω, Y m ω = 0 ∨ Y m ω = 1 := fun m ω ↦ by
    dsimp [Y]
    split_ifs <;> simp
  have hY_bdd : ∀ m ω, |Y m ω| ≤ 1 := fun m ω ↦ by
    rcases hY_zero_one m ω with h0 | h1
    · simp [h0]
    · simp [h1]
  have hY_prob : ∀ m, (ℙ : Measure Ω).real {ω | Y m ω = 1} = q m := fun m ↦ by
    have hset : {ω : Ω | Y m ω = 1} = {ω : Ω | m ∈ K_rx ω} := by
      ext ω
      dsimp [Y]
      split_ifs with h <;> simp [h]
    rw [hset]
    exact hK_prob m
  have hint_agg := integrable_aggregatedGradient sys q hY_meas hY_bdd hcompG_int
  have hint_smul : Integrable
      (fun ω ↦ η • aggregatedGradient sys q (fun m ↦ Y m ω) (fun m ↦ compG m ω))
      (ℙ : Measure Ω) := hint_agg.smul η
  simp_rw [jcdoRoundUpdate_eq_sub_aggregatedGradient]
  change ∫ ω, (w - η • aggregatedGradient sys q (fun m ↦ Y m ω) (fun m ↦ compG m ω))
      ∂(ℙ : Measure Ω) =
    w - η • ∑ m : Fin sys.M, deviceWeight sys.d m • g m
  rw [integral_sub (integrable_const w) hint_smul, integral_const, probReal_univ,
    one_smul, integral_smul,
    (aggregatedGradient_unbiased sys hq hY_meas hY_zero_one hY_prob
      hcompG_int hcompG_mean hindep).2]

/-- Single outer communication round of JCDO: runs `planSteps + 1` iterations of `TransmissionPlan`
warm-started from the previous deadline `T_prev`, filters devices meeting the new deadline `T_t`,
and updates the global model `w_t`. -/
def jcdoOuterStep (sys : FeelSystem) (planSteps : ℕ) (B_t : ℝ) (α : Fin sys.M → ℝ) (η : ℝ)
    (s hSq : Fin sys.M → ℝ) (compG : Fin sys.M → (ℝ → EuclideanSpace ℝ (Fin sys.S)))
    (state : EuclideanSpace ℝ (Fin sys.S) × ℝ) :
    EuclideanSpace ℝ (Fin sys.S) × (Fin sys.M → ℝ) × ℝ :=
  let plan := transmissionPlanIter sys B_t α (fun _ ↦ 1) state.2 (planSteps + 1)
  let r_t := plan.1
  let T_t := plan.2
  let K_rx := receivedDeviceSet sys T_t s hSq
  let q_t := fun m ↦ llnSuccessProb sys m (r_t m) T_t
  (jcdoRoundUpdate sys state.1 η K_rx q_t (fun m ↦ compG m (r_t m)), r_t, T_t)

/-- Definitional equality for `jcdoOuterStep`. -/
theorem jcdoOuterStep_def (sys : FeelSystem) (planSteps : ℕ) (B_t : ℝ) (α : Fin sys.M → ℝ)
    (η : ℝ) (s hSq : Fin sys.M → ℝ)
    (compG : Fin sys.M → (ℝ → EuclideanSpace ℝ (Fin sys.S)))
    (state : EuclideanSpace ℝ (Fin sys.S) × ℝ) :
    jcdoOuterStep sys planSteps B_t α η s hSq compG state =
      let plan := transmissionPlanIter sys B_t α (fun _ ↦ 1) state.2 (planSteps + 1)
      let r_t := plan.1
      let T_t := plan.2
      let K_rx := receivedDeviceSet sys T_t s hSq
      let q_t := fun m ↦ llnSuccessProb sys m (r_t m) T_t
      (jcdoRoundUpdate sys state.1 η K_rx q_t (fun m ↦ compG m (r_t m)), r_t, T_t) := by rfl

/-- Multi-round JCDO state sequence `(w^{(t)}, T_D^{(t)})` warm-starting each round's
`TransmissionPlan` from the preceding round's deadline. -/
def jcdoTrajectory (sys : FeelSystem) (planSteps : ℕ) (B_seq : ℕ → ℝ)
    (α_seq : ℕ → Fin sys.M → ℝ) (η_seq : ℕ → ℝ) (s_seq hSq_seq : ℕ → Fin sys.M → ℝ)
    (compG_seq : ℕ → Fin sys.M → (ℝ → EuclideanSpace ℝ (Fin sys.S)))
    (w₀ : EuclideanSpace ℝ (Fin sys.S)) (T₀ : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin sys.S) × ℝ
  | 0 => (w₀, T₀)
  | t + 1 =>
    let prev := jcdoTrajectory sys planSteps B_seq α_seq η_seq s_seq hSq_seq compG_seq w₀ T₀ t
    let out := jcdoOuterStep sys planSteps (B_seq t) (α_seq t) (η_seq t)
      (s_seq t) (hSq_seq t) (compG_seq t) prev
    (out.1, out.2.2)

/-- Initial state of `jcdoTrajectory`. -/
@[simp]
theorem jcdoTrajectory_zero (sys : FeelSystem) (planSteps : ℕ) (B_seq : ℕ → ℝ)
    (α_seq : ℕ → Fin sys.M → ℝ) (η_seq : ℕ → ℝ) (s_seq hSq_seq : ℕ → Fin sys.M → ℝ)
    (compG_seq : ℕ → Fin sys.M → (ℝ → EuclideanSpace ℝ (Fin sys.S)))
    (w₀ : EuclideanSpace ℝ (Fin sys.S)) (T₀ : ℝ) :
    jcdoTrajectory sys planSteps B_seq α_seq η_seq s_seq hSq_seq compG_seq w₀ T₀ 0 = (w₀, T₀) := by
  rfl

/-- Deadline feasibility `maxCompTime sys < T_D^{(t)}` is preserved across all communication rounds
of `jcdoTrajectory` whenever `maxCompTime sys < T₀`. -/
theorem jcdoTrajectory_feasible (sys : FeelSystem) (planSteps : ℕ) (B_seq : ℕ → ℝ)
    (α_seq : ℕ → Fin sys.M → ℝ) (η_seq : ℕ → ℝ) (s_seq hSq_seq : ℕ → Fin sys.M → ℝ)
    (compG_seq : ℕ → Fin sys.M → (ℝ → EuclideanSpace ℝ (Fin sys.S)))
    (w₀ : EuclideanSpace ℝ (Fin sys.S)) {T₀ : ℝ} (hT₀ : maxCompTime sys < T₀) (t : ℕ) :
    maxCompTime sys <
      (jcdoTrajectory sys planSteps B_seq α_seq η_seq s_seq hSq_seq compG_seq w₀ T₀ t).2 := by
  induction t with
  | zero => exact hT₀
  | succ t ih =>
    exact (transmissionPlanIter_feasible sys (B_seq t) (α_seq t)
      (fun _ ↦ ⟨zero_lt_one, le_rfl⟩) ih (planSteps + 1)).2

/-! ### 3. End-to-End Non-Vacuity Witness on `canonicalFeelSystem` -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp_neg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at hexp_neg
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hexp_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hexp_neg hexp_pos.le
    rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul
    linarith
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log hexp_pos hexp_le_two

private lemma maxCompTime_canonicalFeelSystem : maxCompTime canonicalFeelSystem = 1 := by
  refine le_antisymm ?_ ?_
  · rw [maxCompTime_def, Finset.sup'_le_iff]
    intro m _
    fin_cases m <;> { rw [compTime_def]; norm_num }
  · have h0 := compTime_le_maxCompTime canonicalFeelSystem 0
    rw [compTime_def] at h0
    norm_num at h0
    exact h0

private lemma optimalSparseRatio_canonicalFeelSystem_two :
    0 < optimalSparseRatio canonicalFeelSystem 0 2 ∧
      optimalSparseRatio canonicalFeelSystem 0 2 <
        optimalSparseRatio canonicalFeelSystem 1 2 ∧
      optimalSparseRatio canonicalFeelSystem 1 2 < 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiv_le : 2 / Real.log 2 ≤ 4 := by
    rw [div_le_iff₀ hlog2_pos]; linarith [half_le_log_two]
  have hmul2 : (2 / Real.log 2) < mulTwoPow 2 := by
    rw [mulTwoPow_def]; linarith [show (2 : ℝ) * (2 : ℝ) ^ (2 : ℝ) = 8 by norm_num]
  have hinv_lt : invMulTwoPow (2 / Real.log 2) < 2 :=
    (lt_mulTwoPow_iff (by norm_num) (div_pos zero_lt_two hlog2_pos).le).mp hmul2
  have hinv_pos : 0 < invMulTwoPow (2 / Real.log 2) :=
    invMulTwoPow_pos (div_pos zero_lt_two hlog2_pos)
  set w : ℝ := invMulTwoPow (2 / Real.log 2)
  have hr0 : optimalSparseRatio canonicalFeelSystem 0 2 = (1 / 96 : ℝ) * w := by
    rw [optimalSparseRatio_def, compTime_def]
    change min (((1 : ℝ) * (2 - 1 / 1) / (32 * (3 : ℝ))) *
      invMulTwoPow ((2 : ℝ) * 1 / (1 * 1 * Real.log 2))) 1 = (1 / 96 : ℝ) * w
    have harg : (2 : ℝ) * 1 / (1 * 1 * Real.log 2) = 2 / Real.log 2 := by ring
    have htask : (1 : ℝ) * (2 - 1 / 1) / (32 * (3 : ℝ)) = 1 / 96 := by norm_num
    rw [harg, htask]; exact min_eq_left (by linarith)
  have hr1 : optimalSparseRatio canonicalFeelSystem 1 2 = (1 / 64 : ℝ) * w := by
    rw [optimalSparseRatio_def, compTime_def]
    change min (((1 : ℝ) * (2 - 1 / 2) / (32 * (3 : ℝ))) *
      invMulTwoPow ((1 : ℝ) * 2 / (1 * 1 * Real.log 2))) 1 = (1 / 64 : ℝ) * w
    have harg : (1 : ℝ) * 2 / (1 * 1 * Real.log 2) = 2 / Real.log 2 := by ring
    have htask : (1 : ℝ) * (2 - 1 / 2) / (32 * (3 : ℝ)) = 1 / 64 := by norm_num
    rw [harg, htask]; exact min_eq_left (by linarith)
  rw [hr0, hr1]
  exact ⟨by positivity, by linarith, by linarith⟩

/-- End-to-end joint non-vacuity witness on `canonicalFeelSystem` (`M = 2`, `S = 3`,
`maxCompTime = 1`): simultaneously verifies
(1) heterogeneous global loss decomposition, Rayleigh fading tail law, KKT water-filling
compression on `![4, 2, 1]`, and unbiased `jcdoRoundUpdate` model updates on `CanonicalAggSpace`,
(2) distinct strictly interior optimal sparse ratios `0 < r₀ 0 < r₀ 1 < 1` at `T_D = 2` with strict
decrease of `problemP3Obj`,
(3) strict convexity of `problemP5Obj` and `problemP3Obj` on `Set.Ioi 1`, and
(4) unique optimal deadline `optimalDeadline canonicalFeelSystem 2 (fun _ ↦ 1) r₀ > 1` together
with feasibility, monotonic objective descent, and vanishing consecutive objective differences of
`transmissionPlanIter`. -/
theorem jcdo_end_to_end_nonvacuous :
    let r₀ : Fin 2 → ℝ := fun m ↦ optimalSparseRatio canonicalFeelSystem m 2
    let obj : ℕ → ℝ := fun k ↦ problemP3Obj canonicalFeelSystem 2 (fun _ ↦ 1)
      (transmissionPlanIter canonicalFeelSystem 2 (fun _ ↦ 1) r₀ 2 k).1
      (transmissionPlanIter canonicalFeelSystem 2 (fun _ ↦ 1) r₀ 2 k).2
    ((∀ w : EuclideanSpace ℝ (Fin 3),
        globalLoss canonicalFeelSystem w =
          (2 / 3 : ℝ) * localLoss canonicalFeelSystem 0 w +
            (1 / 3 : ℝ) * localLoss canonicalFeelSystem 1 w) ∧
      (∀ u : ℝ, 0 ≤ u →
        (ℙ : Measure CanonicalChanSpace).real {ω | u ≤ ‖ω.val 0‖ ^ 2} = Real.exp (-u)) ∧
      sparsifyProb (WithLp.toLp 2 ![4, 2, 1]) (2 / 3) = ![1, 2 / 3, 1 / 3] ∧
      (∀ (w : EuclideanSpace ℝ (Fin 3)) (η : ℝ),
        let g₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![4, 2, 1]
        let g₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![6, 3, 3]
        let K_rx : CanonicalAggSpace → Finset (Fin 2) :=
          fun ω ↦ Finset.univ.filter fun m ↦ ω.outage m = true
        let compG : Fin 2 → CanonicalAggSpace → EuclideanSpace ℝ (Fin 3) := fun m ω ↦
          Fin.cases
            (Optimization.stochasticSparsify g₀ (sparsifyProb g₀ (2 / 3)) ω.mask0)
            (fun _ ↦ Optimization.stochasticSparsify g₁ (sparsifyProb g₁ (2 / 3)) ω.mask1) m
        ∫ ω, jcdoRoundUpdate canonicalFeelSystem w η (K_rx ω) canonicalSuccProb
            (fun m ↦ compG m ω) ∂(ℙ : Measure CanonicalAggSpace) =
          w - η • ((2 / 3 : ℝ) • g₀ + (1 / 3 : ℝ) • g₁))) ∧
    (maxCompTime canonicalFeelSystem = 1 ∧
      0 < r₀ 0 ∧ r₀ 0 < r₀ 1 ∧ r₀ 1 < 1 ∧
      problemP3Obj canonicalFeelSystem 2 (fun _ ↦ 1) r₀ 2 <
        problemP3Obj canonicalFeelSystem 2 (fun _ ↦ 1) (fun _ ↦ 1) 2) ∧
    (StrictConvexOn ℝ (Set.Ioi 1) (problemP5Obj canonicalFeelSystem 2 (fun _ ↦ 1) r₀) ∧
      StrictConvexOn ℝ (Set.Ioi 1) (problemP3Obj canonicalFeelSystem 2 (fun _ ↦ 1) r₀)) ∧
    (1 < optimalDeadline canonicalFeelSystem 2 (fun _ ↦ 1) r₀ ∧
      IsMinOn (problemP3Obj canonicalFeelSystem 2 (fun _ ↦ 1) r₀) (Set.Ioi 1)
        (optimalDeadline canonicalFeelSystem 2 (fun _ ↦ 1) r₀) ∧
      Antitone obj ∧
      Filter.Tendsto (fun k ↦ obj k - obj (k + 1)) Filter.atTop (𝓝 0)) := by
  intro r₀ obj
  obtain ⟨_, _, _, hloss, hray, ⟨hprob, _, _⟩, hagg_unb⟩ := canonicalFeelSystem_nonvacuous
  have hmax : maxCompTime canonicalFeelSystem = 1 := maxCompTime_canonicalFeelSystem
  have hTD2 : maxCompTime canonicalFeelSystem < 2 := by rw [hmax]; norm_num
  have hr₀_ord := optimalSparseRatio_canonicalFeelSystem_two
  have hr₀_mem : ∀ m : Fin 2, r₀ m ∈ Set.Ioc 0 1 :=
    fun m ↦ optimalSparseRatio_mem_Ioc canonicalFeelSystem m (lt_of_maxCompTime_lt hTD2 m)
  have hr₀_pos : ∀ m : Fin 2, 0 < r₀ m := fun m ↦ (hr₀_mem m).1
  have hα_pos : ∀ _ : Fin 2, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hα_nn : ∀ _ : Fin 2, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hbase_slope :
      0 < (2 : ℝ) + ∑ m : Fin canonicalFeelSystem.M,
        (deviceWeight canonicalFeelSystem.d m) ^ 2 * ((1 : ℝ) - 1) := by norm_num
  have hslope_r₀ := pos_slope_of_base_slope canonicalFeelSystem hα_pos hr₀_mem hbase_slope
  refine ⟨⟨hloss, hray, hprob, ?_⟩, ⟨hmax, hr₀_ord.1, hr₀_ord.2.1, hr₀_ord.2.2, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro w η g₀ g₁ K_rx compG
    let Y : Fin 2 → CanonicalAggSpace → ℝ := fun m ω ↦ if ω.outage m then 1 else 0
    have hY_eq : ∀ (ω : CanonicalAggSpace) (m : Fin 2),
        (if m ∈ K_rx ω then (1 : ℝ) else 0) = Y m ω := fun ω m ↦ by
      simp [K_rx, Y]
    simp_rw [jcdoRoundUpdate_eq_sub_aggregatedGradient, hY_eq]
    have hint_agg : Integrable
        (fun ω ↦ aggregatedGradient canonicalFeelSystem canonicalSuccProb
          (fun m ↦ Y m ω) (fun m ↦ compG m ω))
        (ℙ : Measure CanonicalAggSpace) := by
      by_contra hnot
      have heq : (0 : EuclideanSpace ℝ (Fin 3)) = (2 / 3 : ℝ) • g₀ + (1 / 3 : ℝ) • g₁ := by
        have h := hagg_unb
        dsimp only at h
        rwa [integral_undef hnot] at h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
      norm_num [g₀, g₁] at h0
    have hint_smul : Integrable
        (fun ω ↦ η • aggregatedGradient canonicalFeelSystem canonicalSuccProb
          (fun m ↦ Y m ω) (fun m ↦ compG m ω))
        (ℙ : Measure CanonicalAggSpace) := hint_agg.smul η
    change ∫ ω, (w - η • aggregatedGradient canonicalFeelSystem canonicalSuccProb
        (fun m ↦ Y m ω) (fun m ↦ compG m ω)) ∂(ℙ : Measure CanonicalAggSpace) =
      w - η • ((2 / 3 : ℝ) • g₀ + (1 / 3 : ℝ) • g₁)
    rw [integral_sub (integrable_const w) hint_smul, integral_const, probReal_univ,
      one_smul, integral_smul]
    exact congrArg (fun v ↦ w - η • v) hagg_unb
  · refine problemP3Obj_optimalSparseRatio_lt canonicalFeelSystem 2
      (lt_of_maxCompTime_lt hTD2) hα_nn (fun _ ↦ ⟨zero_lt_one, le_rfl⟩) ⟨0, zero_lt_one, ?_⟩
    exact (hr₀_ord.2.1.trans hr₀_ord.2.2).ne'
  · have hp5 := lemma4_problemP5_strictConvex canonicalFeelSystem 2 hα_nn hr₀_pos ⟨0, zero_lt_one⟩
    rwa [hmax] at hp5
  · have hp3 := problemP3_deadline_strictConvex canonicalFeelSystem 2 hα_nn hr₀_pos
      ⟨0, zero_lt_one⟩
    rwa [hmax] at hp3
  · have hlt := maxCompTime_lt_optimalDeadline canonicalFeelSystem 2 (fun _ ↦ 1) r₀
    rwa [hmax] at hlt
  · intro T hT
    have hT' : maxCompTime canonicalFeelSystem < T := by
      rw [hmax]
      exact hT
    exact problemP3Obj_optimalDeadline_le canonicalFeelSystem 2 hα_pos hr₀_pos hslope_r₀ hT'
  · exact antitone_problemP3Obj_transmissionPlanIter canonicalFeelSystem
      hα_pos hbase_slope hr₀_mem hTD2
  · exact tendsto_transmissionPlan_obj_diff_zero canonicalFeelSystem
      hα_pos hbase_slope hr₀_mem hTD2

/-! ### 4. Computational Complexity of `TransmissionPlan` (Remark 5) -/

private lemma abs_min_one_sub_min_one_le (u v : ℝ) : |min u 1 - min v 1| ≤ |u - v| := by
  rcases le_total u 1 with hu | hu <;> rcases le_total v 1 with hv | hv
  · simp [min_eq_left hu, min_eq_left hv]
  · rw [min_eq_left hu, min_eq_right hv, abs_le]
    constructor <;> linarith [neg_abs_le (u - v), le_abs_self (u - v)]
  · rw [min_eq_right hu, min_eq_left hv, abs_le]
    constructor <;> linarith [neg_abs_le (u - v), le_abs_self (u - v)]
  · simp [min_eq_right hu, min_eq_right hv]

private lemma natCeil_le_max_zero_add_one (x : ℝ) : (⌈x⌉₊ : ℝ) ≤ max x 0 + 1 := by
  rcases le_total x 0 with hx | hx
  · rw [Nat.ceil_eq_zero.mpr hx, max_eq_right hx]
    norm_num
  · have hlt : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
    linarith [le_max_left x 0]

private lemma logb_two_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.logb 2 x ≤ Real.logb 2 y := by
  rw [Real.logb, Real.logb]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_pos one_lt_two).le

/-- Bisection approximation of `optimalSparseRatio sys m T_D`, running `k₁` bisection steps on
`x ↦ mulTwoPow x - sys.P m * sys.σSq m / (sys.B * sys.N₀ * Real.log 2)` over `[a₁, b₁]` before
scaling by `(sys.B * (T_D - compTime sys m) / (sys.b * (sys.S : ℝ)))` and clamping at `1`. -/
def bisectionSparseRatio (sys : FeelSystem) (m : Fin sys.M) (T_D a₁ b₁ : ℝ) (k₁ : ℕ) : ℝ :=
  min ((sys.B * (T_D - compTime sys m) / (sys.b * (sys.S : ℝ))) *
    bisectionApprox
      (fun x ↦ mulTwoPow x - sys.P m * sys.σSq m / (sys.B * sys.N₀ * Real.log 2)) a₁ b₁ k₁) 1

/-- Definitional equality for `bisectionSparseRatio`. -/
theorem bisectionSparseRatio_def (sys : FeelSystem) (m : Fin sys.M) (T_D a₁ b₁ : ℝ) (k₁ : ℕ) :
    bisectionSparseRatio sys m T_D a₁ b₁ k₁ =
      min ((sys.B * (T_D - compTime sys m) / (sys.b * (sys.S : ℝ))) *
        bisectionApprox
          (fun x ↦ mulTwoPow x - sys.P m * sys.σSq m / (sys.B * sys.N₀ * Real.log 2))
          a₁ b₁ k₁) 1 := by
  rfl

/-- Unit upper bound `bisectionSparseRatio sys m T_D a₁ b₁ k₁ ≤ 1`. -/
theorem bisectionSparseRatio_le_one (sys : FeelSystem) (m : Fin sys.M) (T_D a₁ b₁ : ℝ)
    (k₁ : ℕ) :
    bisectionSparseRatio sys m T_D a₁ b₁ k₁ ≤ 1 :=
  min_le_right _ _

/-- Geometric error bound between `bisectionSparseRatio` and `optimalSparseRatio` from any
bracket `[a₁, b₁] ⊆ [0, ∞)` containing `invMulTwoPow (P_m σ_m^2 / (B N₀ log 2))`. -/
theorem bisectionSparseRatio_dist_le (sys : FeelSystem) (m : Fin sys.M) {T_D a₁ b₁ : ℝ}
    (hTD : compTime sys m ≤ T_D) (ha₁ : 0 ≤ a₁)
    (ha : a₁ ≤ invMulTwoPow (sys.P m * sys.σSq m / (sys.B * sys.N₀ * Real.log 2)))
    (hb : invMulTwoPow (sys.P m * sys.σSq m / (sys.B * sys.N₀ * Real.log 2)) ≤ b₁) (k₁ : ℕ) :
    |bisectionSparseRatio sys m T_D a₁ b₁ k₁ - optimalSparseRatio sys m T_D| ≤
      (sys.B * (T_D - compTime sys m) / (sys.b * (sys.S : ℝ))) *
        ((b₁ - a₁) / (2 : ℝ) ^ (k₁ + 1)) := by
  set y : ℝ := sys.P m * sys.σSq m / (sys.B * sys.N₀ * Real.log 2)
  set c : ℝ := sys.B * (T_D - compTime sys m) / (sys.b * (sys.S : ℝ))
  have hy : 0 ≤ y :=
    div_nonneg (mul_pos (sys.hP m) (sys.hσSq m)).le
      (mul_pos (mul_pos sys.hB sys.hN₀) (Real.log_pos one_lt_two)).le
  have hc : 0 ≤ c :=
    div_nonneg (mul_nonneg sys.hB.le (sub_nonneg.mpr hTD))
      (mul_pos sys.hb (Nat.cast_pos.mpr sys.hS)).le
  rw [bisectionSparseRatio_def, optimalSparseRatio_def]
  calc |min (c * bisectionApprox (fun x ↦ mulTwoPow x - y) a₁ b₁ k₁) 1 -
          min (c * invMulTwoPow y) 1|
      ≤ |c * bisectionApprox (fun x ↦ mulTwoPow x - y) a₁ b₁ k₁ - c * invMulTwoPow y| :=
        abs_min_one_sub_min_one_le _ _
    _ = c * |bisectionApprox (fun x ↦ mulTwoPow x - y) a₁ b₁ k₁ - invMulTwoPow y| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    _ ≤ c * ((b₁ - a₁) / (2 : ℝ) ^ (k₁ + 1)) :=
        mul_le_mul_of_nonneg_left (invMulTwoPow_bisection_dist_le hy ha₁ ha hb k₁) hc

/-- Tolerance bound for `bisectionSparseRatio` after `⌈Real.logb 2 ((b₁ - a₁) / tol₁)⌉₊ ≤ k₁`
bisection steps. -/
theorem bisectionSparseRatio_tol (sys : FeelSystem) (m : Fin sys.M) {T_D a₁ b₁ tol₁ : ℝ}
    (hTD : compTime sys m ≤ T_D) (ha₁ : 0 ≤ a₁) (hab : a₁ < b₁)
    (ha : a₁ ≤ invMulTwoPow (sys.P m * sys.σSq m / (sys.B * sys.N₀ * Real.log 2)))
    (hb : invMulTwoPow (sys.P m * sys.σSq m / (sys.B * sys.N₀ * Real.log 2)) ≤ b₁)
    (htol₁ : 0 < tol₁) {k₁ : ℕ} (hk₁ : ⌈Real.logb 2 ((b₁ - a₁) / tol₁)⌉₊ ≤ k₁) :
    |bisectionSparseRatio sys m T_D a₁ b₁ k₁ - optimalSparseRatio sys m T_D| ≤
      (sys.B * (T_D - compTime sys m) / (sys.b * (sys.S : ℝ))) * (tol₁ / 2) := by
  set y : ℝ := sys.P m * sys.σSq m / (sys.B * sys.N₀ * Real.log 2)
  set c : ℝ := sys.B * (T_D - compTime sys m) / (sys.b * (sys.S : ℝ))
  have hy : 0 ≤ y :=
    div_nonneg (mul_pos (sys.hP m) (sys.hσSq m)).le
      (mul_pos (mul_pos sys.hB sys.hN₀) (Real.log_pos one_lt_two)).le
  have hc : 0 ≤ c :=
    div_nonneg (mul_nonneg sys.hB.le (sub_nonneg.mpr hTD))
      (mul_pos sys.hb (Nat.cast_pos.mpr sys.hS)).le
  have htol := (invMulTwoPow_bisection_tol hy ha₁ ha hb (sub_pos.mpr hab) htol₁ hk₁).1
  rw [bisectionSparseRatio_def, optimalSparseRatio_def]
  calc |min (c * bisectionApprox (fun x ↦ mulTwoPow x - y) a₁ b₁ k₁) 1 -
          min (c * invMulTwoPow y) 1|
      ≤ |c * bisectionApprox (fun x ↦ mulTwoPow x - y) a₁ b₁ k₁ - c * invMulTwoPow y| :=
        abs_min_one_sub_min_one_le _ _
    _ = c * |bisectionApprox (fun x ↦ mulTwoPow x - y) a₁ b₁ k₁ - invMulTwoPow y| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    _ ≤ c * (tol₁ / 2) := mul_le_mul_of_nonneg_left htol hc

/-- One bisection-based alternating minimization step of `TransmissionPlan`, executing `k₁`
bisection steps per device to approximate `optimalSparseRatio` and then `k₂` derivative-bisection
steps on `problemP3Obj` over `[a₂, b₂]`. -/
def bisectionTransmissionPlanStep (sys : FeelSystem) (B_t : ℝ) (α : Fin sys.M → ℝ)
    (a₁ b₁ : Fin sys.M → ℝ) (a₂ b₂ T_D : ℝ) (k₁ k₂ : ℕ) : (Fin sys.M → ℝ) × ℝ :=
  let r' := fun m ↦ bisectionSparseRatio sys m T_D (a₁ m) (b₁ m) k₁
  (r', bisectionApprox (deriv (problemP3Obj sys B_t α r')) a₂ b₂ k₂)

/-- Definitional equality for `bisectionTransmissionPlanStep`. -/
theorem bisectionTransmissionPlanStep_def (sys : FeelSystem) (B_t : ℝ) (α : Fin sys.M → ℝ)
    (a₁ b₁ : Fin sys.M → ℝ) (a₂ b₂ T_D : ℝ) (k₁ k₂ : ℕ) :
    bisectionTransmissionPlanStep sys B_t α a₁ b₁ a₂ b₂ T_D k₁ k₂ =
      let r' := fun m ↦ bisectionSparseRatio sys m T_D (a₁ m) (b₁ m) k₁
      (r', bisectionApprox (deriv (problemP3Obj sys B_t α r')) a₂ b₂ k₂) := by
  rfl

/-- First projection of `bisectionTransmissionPlanStep` gives the bisection-approximated
sparsity-ratio vector. -/
@[simp, grind =]
theorem bisectionTransmissionPlanStep_fst (sys : FeelSystem) (B_t : ℝ) (α : Fin sys.M → ℝ)
    (a₁ b₁ : Fin sys.M → ℝ) (a₂ b₂ T_D : ℝ) (k₁ k₂ : ℕ) :
    (bisectionTransmissionPlanStep sys B_t α a₁ b₁ a₂ b₂ T_D k₁ k₂).1 =
      fun m ↦ bisectionSparseRatio sys m T_D (a₁ m) (b₁ m) k₁ := by
  rfl

/-- Second projection of `bisectionTransmissionPlanStep` gives the `k₂`-step derivative
bisection approximation of the updated deadline. -/
@[simp, grind =]
theorem bisectionTransmissionPlanStep_snd (sys : FeelSystem) (B_t : ℝ) (α : Fin sys.M → ℝ)
    (a₁ b₁ : Fin sys.M → ℝ) (a₂ b₂ T_D : ℝ) (k₁ k₂ : ℕ) :
    (bisectionTransmissionPlanStep sys B_t α a₁ b₁ a₂ b₂ T_D k₁ k₂).2 =
      bisectionApprox
        (deriv (problemP3Obj sys B_t α
          (fun m ↦ bisectionSparseRatio sys m T_D (a₁ m) (b₁ m) k₁)))
        a₂ b₂ k₂ := by
  rfl

/-- Number of scalar bisection evaluations `M * k₁ + k₂` performed in one alternating iteration of
`TransmissionPlan` across `M` devices and one deadline subproblem $\mathscr{P}_5$. -/
def transmissionPlanStepEvalCount (M k₁ k₂ : ℕ) : ℕ := M * k₁ + k₂

/-- Definitional equality for `transmissionPlanStepEvalCount`. -/
theorem transmissionPlanStepEvalCount_def (M k₁ k₂ : ℕ) :
    transmissionPlanStepEvalCount M k₁ k₂ = M * k₁ + k₂ := by
  rfl

/-- Total number of scalar bisection evaluations `J * (M * k₁ + k₂)` performed over `J`
alternating iterations of `TransmissionPlan`. -/
def transmissionPlanTotalEvalCount (J M k₁ k₂ : ℕ) : ℕ :=
  J * transmissionPlanStepEvalCount M k₁ k₂

/-- Definitional equality for `transmissionPlanTotalEvalCount`. -/
theorem transmissionPlanTotalEvalCount_def (J M k₁ k₂ : ℕ) :
    transmissionPlanTotalEvalCount J M k₁ k₂ = J * transmissionPlanStepEvalCount M k₁ k₂ := by
  rfl

/-- Computational complexity analysis of `TransmissionPlan` (Remark 5): for search-space bounds
`R₁`, `R₂` and tolerances `tol₁`, `tol₂`, running `k₁ = ⌈log₂(R₁ / tol₁)⌉₊` and
`k₂ = ⌈log₂(R₂ / tol₂)⌉₊` bisection steps per iteration achieves the scaled `bisectionSparseRatio`
error bound on every device with `compTime sys m ≤ T_D`, achieves `≤ tol₂ / 2` and `< tol₂`
deadline error on `problemP3Obj`, and requires `J * (M * k₁ + k₂)` total bisection evaluations
over `J` alternating iterations, bounded by `J * (M * (max (log₂(R₁ / tol₁)) 0 + 1) +
max (log₂(R₂ / tol₂)) 0 + 1)`. -/
theorem remark5_transmissionPlan_complexity (sys : FeelSystem) (B_t : ℝ)
    {α r a₁ b₁ : Fin sys.M → ℝ} {a₂ b₂ R₁ R₂ tol₁ tol₂ : ℝ} (J : ℕ) {k₁ k₂ : ℕ}
    (ha₁_nn : ∀ m, 0 ≤ a₁ m) (hab₁ : ∀ m, a₁ m < b₁ m) (hR₁ : ∀ m, b₁ m - a₁ m ≤ R₁)
    (hbr₁ : ∀ m,
      invMulTwoPow (sys.P m * sys.σSq m / (sys.B * sys.N₀ * Real.log 2)) ∈
        Set.Icc (a₁ m) (b₁ m))
    (htol₁ : 0 < tol₁) (hk₁ : k₁ = ⌈Real.logb 2 (R₁ / tol₁)⌉₊)
    (hα : ∀ m, 0 < α m) (hr : ∀ m, 0 < r m)
    (hslope : 0 < B_t + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m - 1))
    (ha₂ : maxCompTime sys < a₂) (hab₂ : a₂ < b₂) (hR₂ : b₂ - a₂ ≤ R₂)
    (hleft : deriv (problemP3Obj sys B_t α r) a₂ ≤ 0)
    (hright : 0 ≤ deriv (problemP3Obj sys B_t α r) b₂)
    (htol₂ : 0 < tol₂) (hk₂ : k₂ = ⌈Real.logb 2 (R₂ / tol₂)⌉₊) :
    (∀ m T_D, compTime sys m ≤ T_D →
      |bisectionSparseRatio sys m T_D (a₁ m) (b₁ m) k₁ - optimalSparseRatio sys m T_D| ≤
        (sys.B * (T_D - compTime sys m) / (sys.b * (sys.S : ℝ))) * (tol₁ / 2)) ∧
      (|bisectionApprox (deriv (problemP3Obj sys B_t α r)) a₂ b₂ k₂ -
          optimalDeadline sys B_t α r| ≤ tol₂ / 2 ∧
        |bisectionApprox (deriv (problemP3Obj sys B_t α r)) a₂ b₂ k₂ -
          optimalDeadline sys B_t α r| < tol₂) ∧
      transmissionPlanTotalEvalCount J sys.M k₁ k₂ =
        J * (sys.M * ⌈Real.logb 2 (R₁ / tol₁)⌉₊ + ⌈Real.logb 2 (R₂ / tol₂)⌉₊) ∧
      ((transmissionPlanTotalEvalCount J sys.M k₁ k₂ : ℝ) ≤
        (J : ℝ) * ((sys.M : ℝ) * (max (Real.logb 2 (R₁ / tol₁)) 0 + 1) +
          (max (Real.logb 2 (R₂ / tol₂)) 0 + 1))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m T_D hTD
    have hlog₁ : Real.logb 2 ((b₁ m - a₁ m) / tol₁) ≤ Real.logb 2 (R₁ / tol₁) :=
      logb_two_mono (div_pos (sub_pos.mpr (hab₁ m)) htol₁)
        (div_le_div_of_nonneg_right (hR₁ m) htol₁.le)
    have hceil₁ : ⌈Real.logb 2 ((b₁ m - a₁ m) / tol₁)⌉₊ ≤ k₁ :=
      hk₁ ▸ Nat.ceil_mono hlog₁
    exact bisectionSparseRatio_tol sys m hTD (ha₁_nn m) (hab₁ m) (hbr₁ m).1 (hbr₁ m).2
      htol₁ hceil₁
  · have hlog₂ : Real.logb 2 ((b₂ - a₂) / tol₂) ≤ Real.logb 2 (R₂ / tol₂) :=
      logb_two_mono (div_pos (sub_pos.mpr hab₂) htol₂) (div_le_div_of_nonneg_right hR₂ htol₂.le)
    have hceil₂ : ⌈Real.logb 2 ((b₂ - a₂) / tol₂)⌉₊ ≤ k₂ :=
      hk₂ ▸ Nat.ceil_mono hlog₂
    exact optimalDeadline_bisection_tol sys B_t hα hr hslope ha₂ hab₂ hleft hright htol₂ hceil₂
  · rw [transmissionPlanTotalEvalCount_def, transmissionPlanStepEvalCount_def, hk₁, hk₂]
  · rw [transmissionPlanTotalEvalCount_def, transmissionPlanStepEvalCount_def, hk₁, hk₂]
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg J)
    refine add_le_add ?_ (natCeil_le_max_zero_add_one _)
    exact mul_le_mul_of_nonneg_left (natCeil_le_max_zero_add_one _) (Nat.cast_nonneg sys.M)

/-- Strict comparison showing why solving $\mathscr{P}_5$ inside the $J$-iteration `while` loop
of `TransmissionPlan` yields strictly more evaluations `J * (M * k₁ + k₂)` than
`J * (M * k₁) + k₂` for all `2 ≤ J` and `1 ≤ k₂`. -/
theorem remark5_paren_typo_strict_lt {J M k₁ k₂ : ℕ} (hJ : 2 ≤ J) (hk₂ : 1 ≤ k₂) :
    J * (M * k₁) + k₂ < transmissionPlanTotalEvalCount J M k₁ k₂ := by
  rw [transmissionPlanTotalEvalCount_def, transmissionPlanStepEvalCount_def, mul_add]
  have hmul : k₂ < J * k₂ := lt_mul_of_one_lt_left (by omega) (by omega)
  omega

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h2_lt_exp : (2 : ℝ) < Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at hsum
    linarith
  calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log zero_lt_two h2_lt_exp
    _ = 1 := Real.log_exp 1

private lemma canonical_w_bounds :
    (1 : ℝ) < invMulTwoPow (2 / Real.log 2) ∧ invMulTwoPow (2 / Real.log 2) < 2 := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have harg_nn : 0 ≤ 2 / Real.log 2 := (div_pos zero_lt_two hlog_pos).le
  have hlt1 : mulTwoPow 1 < 2 / Real.log 2 := by
    rw [mulTwoPow_def]
    have hmul : (1 : ℝ) * (2 : ℝ) ^ (1 : ℝ) = 2 := by norm_num
    rw [hmul, lt_div_iff₀ hlog_pos]
    linarith [log_two_lt_one]
  have hlt2 : 2 / Real.log 2 < mulTwoPow 2 := by
    rw [mulTwoPow_def]
    have hmul : (2 : ℝ) * (2 : ℝ) ^ (2 : ℝ) = 8 := by norm_num
    have hdiv : 2 / Real.log 2 ≤ 4 := by
      rw [div_le_iff₀ hlog_pos]
      linarith [half_le_log_two]
    linarith
  exact ⟨(mulTwoPow_lt_iff zero_le_one harg_nn).mp hlt1,
    (lt_mulTwoPow_iff (by norm_num) harg_nn).mp hlt2⟩

private lemma canonical_r0_eq :
    optimalSparseRatio canonicalFeelSystem 0 2 =
        (1 / 96 : ℝ) * invMulTwoPow (2 / Real.log 2) ∧
      optimalSparseRatio canonicalFeelSystem 1 2 =
        (1 / 64 : ℝ) * invMulTwoPow (2 / Real.log 2) := by
  have hinv_lt := canonical_w_bounds.2
  have hr0 : optimalSparseRatio canonicalFeelSystem 0 2 =
      (1 / 96 : ℝ) * invMulTwoPow (2 / Real.log 2) := by
    rw [optimalSparseRatio_def, compTime_def]
    change min (((1 : ℝ) * (2 - 1 / 1) / (32 * (3 : ℝ))) *
      invMulTwoPow ((2 : ℝ) * 1 / (1 * 1 * Real.log 2))) 1 =
      (1 / 96 : ℝ) * invMulTwoPow (2 / Real.log 2)
    have harg : (2 : ℝ) * 1 / (1 * 1 * Real.log 2) = 2 / Real.log 2 := by ring
    have htask : (1 : ℝ) * (2 - 1 / 1) / (32 * (3 : ℝ)) = 1 / 96 := by norm_num
    rw [harg, htask]
    exact min_eq_left (by linarith)
  have hr1 : optimalSparseRatio canonicalFeelSystem 1 2 =
      (1 / 64 : ℝ) * invMulTwoPow (2 / Real.log 2) := by
    rw [optimalSparseRatio_def, compTime_def]
    change min (((1 : ℝ) * (2 - 1 / 2) / (32 * (3 : ℝ))) *
      invMulTwoPow ((1 : ℝ) * 2 / (1 * 1 * Real.log 2))) 1 =
      (1 / 64 : ℝ) * invMulTwoPow (2 / Real.log 2)
    have harg : (1 : ℝ) * 2 / (1 * 1 * Real.log 2) = 2 / Real.log 2 := by ring
    have htask : (1 : ℝ) * (2 - 1 / 2) / (32 * (3 : ℝ)) = 1 / 64 := by norm_num
    rw [harg, htask]
    exact min_eq_left (by linarith)
  exact ⟨hr0, hr1⟩

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ)
    {x : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasDerivAt_const x 0
  | insert i s his ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfn : (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert his
    have hd : ∑ j ∈ insert i s, f' j = f' i + ∑ j ∈ s, f' j := Finset.sum_insert his
    rw [hfn, hd]
    exact h1.add h2

private lemma hasDerivAt_problemP3Obj (sys : FeelSystem) (B_t : ℝ) (α r : Fin sys.M → ℝ)
    {T : ℝ} (hTD : maxCompTime sys < T) :
    HasDerivAt (problemP3Obj sys B_t α r)
      ((B_t - ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2) +
        ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m) *
          (Real.exp (((2 : ℝ) ^ ((sys.b * (sys.S : ℝ) * r m / sys.B) /
              (T - compTime sys m)) - 1) / (sys.P m * sys.σSq m / (sys.B * sys.N₀))) *
            (1 - Real.log 2 * (sys.b * (sys.S : ℝ) * r m / sys.B) * T *
              (2 : ℝ) ^ ((sys.b * (sys.S : ℝ) * r m / sys.B) / (T - compTime sys m)) /
              ((sys.P m * sys.σSq m / (sys.B * sys.N₀)) * (T - compTime sys m) ^ 2)))) T := by
  have heq : problemP3Obj sys B_t α r = fun t ↦
      (B_t - ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2) * t +
        ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m) *
          mulExpTwoPowDiv (compTime sys m) (sys.b * (sys.S : ℝ) * r m / sys.B)
            (sys.P m * sys.σSq m / (sys.B * sys.N₀)) t := by
    ext t
    rw [problemP3Obj_eq_problemP5Obj, problemP5Obj_eq_sum_mulExpTwoPowDiv]
  rw [heq]
  have hlin : HasDerivAt (fun t : ℝ ↦ (B_t - ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2) * t)
      (B_t - ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2) T := by
    simpa using (hasDerivAt_id T).const_mul (B_t - ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2)
  refine hlin.add (hasDerivAt_finset_sum Finset.univ _ _ fun m _ ↦ ?_)
  have hy : 0 < sys.P m * sys.σSq m / (sys.B * sys.N₀) :=
    div_pos (mul_pos (sys.hP m) (sys.hσSq m)) (mul_pos sys.hB sys.hN₀)
  exact (hasDerivAt_mulExpTwoPowDiv (compTime sys m) (sys.b * (sys.S : ℝ) * r m / sys.B)
    hy (lt_of_maxCompTime_lt hTD m)).const_mul _

private lemma mul_one_sub_nonpos {a e x : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (hx : 1 ≤ x) :
    a * (e * (1 - x)) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos ha (mul_nonpos_of_nonneg_of_nonpos he (sub_nonpos.mpr hx))

private lemma mul_one_sub_nonneg {a e x : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (hx : x ≤ 1) :
    0 ≤ a * (e * (1 - x)) :=
  mul_nonneg ha (mul_nonneg he (sub_nonneg.mpr hx))

private lemma mul_one_sub_le_neg {a e x C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hae : C ≤ a * e) (hx : K + 1 ≤ x) :
    a * (e * (1 - x)) ≤ -(C * K) := by
  have hx' : K ≤ x - 1 := by linarith
  have h1 : C * K ≤ (a * e) * (x - 1) := mul_le_mul hae hx' hK (hC.trans hae)
  have h2 : a * (e * (1 - x)) = -((a * e) * (x - 1)) := by ring
  linarith

private lemma canonical_deriv_eq {T : ℝ} (hT : 1 < T) :
    let w : ℝ := invMulTwoPow (2 / Real.log 2)
    let r₀ : Fin 2 → ℝ := fun m ↦ optimalSparseRatio canonicalFeelSystem m 2
    deriv (problemP3Obj canonicalFeelSystem 2 (fun _ ↦ 1) r₀) T =
      (13 / 9 : ℝ) +
        ((2 / 3 : ℝ) ^ 2 * (1 / r₀ 0) *
          (Real.exp (((2 : ℝ) ^ (w / (T - 1)) - 1) / 2) *
            (1 - Real.log 2 * w * T * (2 : ℝ) ^ (w / (T - 1)) / (2 * (T - 1) ^ 2))) +
         (1 / 3 : ℝ) ^ 2 * (1 / r₀ 1) *
          (Real.exp (((2 : ℝ) ^ ((3 / 2 : ℝ) * w / (T - 1 / 2)) - 1) / 2) *
            (1 - Real.log 2 * ((3 / 2 : ℝ) * w) * T *
              (2 : ℝ) ^ ((3 / 2 : ℝ) * w / (T - 1 / 2)) / (2 * (T - 1 / 2) ^ 2)))) := by
  intro w r₀
  have hr₀0 : r₀ 0 = (1 / 96 : ℝ) * w := canonical_r0_eq.1
  have hr₀1 : r₀ 1 = (1 / 64 : ℝ) * w := canonical_r0_eq.2
  have hmax : maxCompTime canonicalFeelSystem = 1 := maxCompTime_canonicalFeelSystem
  have htot : totalSamples canonicalFeelSystem = 3 := by
    rw [totalSamples_def, Fin.sum_univ_two]; change (2 : ℕ) + 1 = 3; norm_num
  have hw0_eq : deviceWeight canonicalFeelSystem.d 0 = 2 / 3 := by
    rw [canonicalFeelSystem.deviceWeight_eq 0, htot]; change (2 : ℝ) / 3 = 2 / 3; rfl
  have hw1_eq : deviceWeight canonicalFeelSystem.d 1 = 1 / 3 := by
    have hd1 : canonicalFeelSystem.d 1 = 1 := rfl
    rw [canonicalFeelSystem.deviceWeight_eq 1, htot, hd1]; norm_num
  have hc0 : canonicalFeelSystem.b * (canonicalFeelSystem.S : ℝ) * r₀ 0 /
      canonicalFeelSystem.B = w := by
    change (32 : ℝ) * (3 : ℝ) * r₀ 0 / 1 = w
    rw [hr₀0]; ring
  have hc1 : canonicalFeelSystem.b * (canonicalFeelSystem.S : ℝ) * r₀ 1 /
      canonicalFeelSystem.B = (3 / 2 : ℝ) * w := by
    change (32 : ℝ) * (3 : ℝ) * r₀ 1 / 1 = (3 / 2 : ℝ) * w
    rw [hr₀1]; ring
  have hcomp0 : compTime canonicalFeelSystem 0 = 1 := by
    rw [compTime_def]; change (1 : ℝ) / 1 = 1; norm_num
  have hcomp1 : compTime canonicalFeelSystem 1 = 1 / 2 := by
    rw [compTime_def]; change (1 : ℝ) / 2 = 1 / 2; norm_num
  have hy0 : canonicalFeelSystem.P 0 * canonicalFeelSystem.σSq 0 /
      (canonicalFeelSystem.B * canonicalFeelSystem.N₀) = 2 := by
    change (2 : ℝ) * 1 / (1 * 1) = 2; norm_num
  have hy1 : canonicalFeelSystem.P 1 * canonicalFeelSystem.σSq 1 /
      (canonicalFeelSystem.B * canonicalFeelSystem.N₀) = 2 := by
    change (1 : ℝ) * 2 / (1 * 1) = 2; norm_num
  have hd := (hasDerivAt_problemP3Obj canonicalFeelSystem 2 (fun _ ↦ 1) r₀
    (by rw [hmax]; exact hT)).deriv
  rw [hd, Fin.sum_univ_two, Fin.sum_univ_two, hw0_eq, hw1_eq, hc0, hc1, hcomp0, hcomp1,
    hy0, hy1]
  have hlin : (2 : ℝ) - ((2 / 3 : ℝ) ^ 2 + (1 / 3 : ℝ) ^ 2) = 13 / 9 := by norm_num
  rw [hlin]

private lemma canonical_deriv_left :
    let r₀ : Fin 2 → ℝ := fun m ↦ optimalSparseRatio canonicalFeelSystem m 2
    deriv (problemP3Obj canonicalFeelSystem 2 (fun _ ↦ 1) r₀) (5 / 4) ≤ 0 := by
  intro r₀
  set w : ℝ := invMulTwoPow (2 / Real.log 2)
  have hw1 : 1 < w := canonical_w_bounds.1
  have hw2 : w < 2 := canonical_w_bounds.2
  have hw_pos : 0 < w := zero_lt_one.trans hw1
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_half : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have hr₀0 : r₀ 0 = (1 / 96 : ℝ) * w := canonical_r0_eq.1
  have hr₀1 : r₀ 1 = (1 / 64 : ℝ) * w := canonical_r0_eq.2
  have hexp0 : (4 : ℝ) ≤ w / (5 / 4 - 1) := by rw [le_div_iff₀ (by norm_num)]; linarith
  have hpow0 : (16 : ℝ) ≤ (2 : ℝ) ^ (w / (5 / 4 - 1)) := by
    calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (w / (5 / 4 - 1)) := Real.rpow_le_rpow_of_exponent_le one_le_two hexp0
  have hfrac0 : (80 : ℝ) ≤
      Real.log 2 * w * (5 / 4) * (2 : ℝ) ^ (w / (5 / 4 - 1)) / (2 * (5 / 4 - 1) ^ 2) := by
    have hnum : (1 / 2 : ℝ) * 1 * (5 / 4) * 16 ≤
        Real.log 2 * w * (5 / 4) * (2 : ℝ) ^ (w / (5 / 4 - 1)) := by
      have h1 : (1 / 2 : ℝ) * 1 ≤ Real.log 2 * w :=
        mul_le_mul hlog_half hw1.le zero_le_one hlog_pos.le
      have h2 : (1 / 2 : ℝ) * 1 * (5 / 4) ≤ Real.log 2 * w * (5 / 4) :=
        mul_le_mul_of_nonneg_right h1 (by norm_num)
      exact mul_le_mul h2 hpow0 (by norm_num) (by positivity)
    calc (80 : ℝ) = ((1 / 2 : ℝ) * 1 * (5 / 4) * 16) / (2 * (5 / 4 - 1 : ℝ) ^ 2) := by norm_num
      _ ≤ Real.log 2 * w * (5 / 4) * (2 : ℝ) ^ (w / (5 / 4 - 1)) /
          (2 * (5 / 4 - 1 : ℝ) ^ 2) := div_le_div_of_nonneg_right hnum (by norm_num)
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (((2 : ℝ) ^ (w / (5 / 4 - 1)) - 1) / 2) :=
    Real.one_le_exp (by linarith)
  have hcoeff0 : (64 / 3 : ℝ) ≤ (2 / 3 : ℝ) ^ 2 * (1 / r₀ 0) := by
    rw [hr₀0]
    have hinv : (1 / 2 : ℝ) ≤ 1 / w := one_div_le_one_div_of_le hw_pos hw2.le
    calc (64 / 3 : ℝ) = (2 / 3 : ℝ) ^ 2 * (96 * (1 / 2)) := by norm_num
      _ ≤ (2 / 3 : ℝ) ^ 2 * (96 * (1 / w)) := by gcongr
      _ = (2 / 3 : ℝ) ^ 2 * (1 / ((1 / 96 : ℝ) * w)) := by ring
  have hpos0 : (64 / 3 : ℝ) ≤ (2 / 3 : ℝ) ^ 2 * (1 / r₀ 0) *
      Real.exp (((2 : ℝ) ^ (w / (5 / 4 - 1)) - 1) / 2) := by
    calc (64 / 3 : ℝ) = (64 / 3 : ℝ) * 1 := by ring
      _ ≤ (2 / 3 : ℝ) ^ 2 * (1 / r₀ 0) *
          Real.exp (((2 : ℝ) ^ (w / (5 / 4 - 1)) - 1) / 2) :=
        mul_le_mul hcoeff0 hexp_ge1 (by norm_num) (by rw [hr₀0]; positivity)
  have hfrac0' : (79 : ℝ) + 1 ≤
      Real.log 2 * w * (5 / 4) * (2 : ℝ) ^ (w / (5 / 4 - 1)) / (2 * (5 / 4 - 1) ^ 2) := by
    linarith
  have hterm0 := mul_one_sub_le_neg (C := 64 / 3) (K := 79) (by norm_num) (by norm_num) hpos0
    hfrac0'
  have hexp1 : (2 : ℝ) ≤ (3 / 2 : ℝ) * w / (5 / 4 - 1 / 2) := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hpow1 : (4 : ℝ) ≤ (2 : ℝ) ^ ((3 / 2 : ℝ) * w / (5 / 4 - 1 / 2)) := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((3 / 2 : ℝ) * w / (5 / 4 - 1 / 2)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hexp1
  have hfrac1 : (1 : ℝ) ≤
      Real.log 2 * ((3 / 2 : ℝ) * w) * (5 / 4) *
        (2 : ℝ) ^ ((3 / 2 : ℝ) * w / (5 / 4 - 1 / 2)) / (2 * (5 / 4 - 1 / 2) ^ 2) := by
    have h1 : (1 / 2 : ℝ) * (3 / 2 : ℝ) ≤ Real.log 2 * ((3 / 2 : ℝ) * w) := by
      have h : (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) * w := by linarith
      exact mul_le_mul hlog_half h (by norm_num) hlog_pos.le
    have h2 : (1 / 2 : ℝ) * (3 / 2 : ℝ) * (5 / 4) ≤ Real.log 2 * ((3 / 2 : ℝ) * w) * (5 / 4) :=
      mul_le_mul_of_nonneg_right h1 (by norm_num)
    have h3 := mul_le_mul h2 hpow1 (by norm_num) (by positivity)
    calc (1 : ℝ) ≤ ((1 / 2 : ℝ) * (3 / 2 : ℝ) * (5 / 4) * 4) / (2 * (5 / 4 - 1 / 2 : ℝ) ^ 2) := by
          norm_num
      _ ≤ Real.log 2 * ((3 / 2 : ℝ) * w) * (5 / 4) *
            (2 : ℝ) ^ ((3 / 2 : ℝ) * w / (5 / 4 - 1 / 2)) /
          (2 * (5 / 4 - 1 / 2 : ℝ) ^ 2) := div_le_div_of_nonneg_right h3 (by norm_num)
  have he1 : 0 ≤ Real.exp (((2 : ℝ) ^ ((3 / 2 : ℝ) * w / (5 / 4 - 1 / 2)) - 1) / 2) :=
    (Real.exp_pos _).le
  have hterm1 := mul_one_sub_nonpos
    (by rw [hr₀1]; positivity : 0 ≤ (1 / 3 : ℝ) ^ 2 * (1 / r₀ 1)) he1 hfrac1
  rw [canonical_deriv_eq (by norm_num : (1 : ℝ) < 5 / 4)]
  linarith [hterm0, hterm1]

private lemma canonical_deriv_right :
    let r₀ : Fin 2 → ℝ := fun m ↦ optimalSparseRatio canonicalFeelSystem m 2
    0 ≤ deriv (problemP3Obj canonicalFeelSystem 2 (fun _ ↦ 1) r₀) (21 / 4) := by
  intro r₀
  set w : ℝ := invMulTwoPow (2 / Real.log 2)
  have hw1 : 1 < w := canonical_w_bounds.1
  have hw2 : w < 2 := canonical_w_bounds.2
  have hw_pos : 0 < w := zero_lt_one.trans hw1
  have hlog_lt1 : Real.log 2 < 1 := log_two_lt_one
  have hr₀0 : r₀ 0 = (1 / 96 : ℝ) * w := canonical_r0_eq.1
  have hr₀1 : r₀ 1 = (1 / 64 : ℝ) * w := canonical_r0_eq.2
  have hexp0_le : w / (21 / 4 - 1) ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
  have hpow0 : (2 : ℝ) ^ (w / (21 / 4 - 1)) ≤ 2 := by
    calc (2 : ℝ) ^ (w / (21 / 4 - 1)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp0_le
      _ = 2 := by norm_num
  have hfrac0 : Real.log 2 * w * (21 / 4) * (2 : ℝ) ^ (w / (21 / 4 - 1)) /
      (2 * (21 / 4 - 1) ^ 2) ≤ 1 := by
    have h1 : Real.log 2 * w ≤ 1 * 2 :=
      mul_le_mul hlog_lt1.le hw2.le hw_pos.le zero_le_one
    have h2 : Real.log 2 * w * (21 / 4) ≤ 1 * 2 * (21 / 4) :=
      mul_le_mul_of_nonneg_right h1 (by norm_num)
    have h3 := mul_le_mul h2 hpow0 (Real.rpow_nonneg zero_le_two _) (by norm_num)
    calc Real.log 2 * w * (21 / 4) * (2 : ℝ) ^ (w / (21 / 4 - 1)) / (2 * (21 / 4 - 1) ^ 2)
        ≤ (1 * 2 * (21 / 4) * 2) / (2 * (21 / 4 - 1 : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right h3 (by norm_num)
      _ ≤ 1 := by norm_num
  have hexp1_le : (3 / 2 : ℝ) * w / (21 / 4 - 1 / 2) ≤ 1 := by
    rw [div_le_one (by norm_num)]; linarith
  have hpow1 : (2 : ℝ) ^ ((3 / 2 : ℝ) * w / (21 / 4 - 1 / 2)) ≤ 2 := by
    calc (2 : ℝ) ^ ((3 / 2 : ℝ) * w / (21 / 4 - 1 / 2)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp1_le
      _ = 2 := by norm_num
  have hfrac1 : Real.log 2 * ((3 / 2 : ℝ) * w) * (21 / 4) *
      (2 : ℝ) ^ ((3 / 2 : ℝ) * w / (21 / 4 - 1 / 2)) / (2 * (21 / 4 - 1 / 2) ^ 2) ≤ 1 := by
    have h1 : Real.log 2 * ((3 / 2 : ℝ) * w) ≤ 1 * 3 :=
      mul_le_mul hlog_lt1.le (by linarith) (by positivity) zero_le_one
    have h2 : Real.log 2 * ((3 / 2 : ℝ) * w) * (21 / 4) ≤ 1 * 3 * (21 / 4) :=
      mul_le_mul_of_nonneg_right h1 (by norm_num)
    have h3 := mul_le_mul h2 hpow1 (Real.rpow_nonneg zero_le_two _) (by norm_num)
    calc Real.log 2 * ((3 / 2 : ℝ) * w) * (21 / 4) *
            (2 : ℝ) ^ ((3 / 2 : ℝ) * w / (21 / 4 - 1 / 2)) / (2 * (21 / 4 - 1 / 2) ^ 2)
        ≤ (1 * 3 * (21 / 4) * 2) / (2 * (21 / 4 - 1 / 2 : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right h3 (by norm_num)
      _ ≤ 1 := by norm_num
  have he0 : 0 ≤ Real.exp (((2 : ℝ) ^ (w / (21 / 4 - 1)) - 1) / 2) := (Real.exp_pos _).le
  have he1 : 0 ≤ Real.exp (((2 : ℝ) ^ ((3 / 2 : ℝ) * w / (21 / 4 - 1 / 2)) - 1) / 2) :=
    (Real.exp_pos _).le
  have hterm0 := mul_one_sub_nonneg
    (by rw [hr₀0]; positivity : 0 ≤ (2 / 3 : ℝ) ^ 2 * (1 / r₀ 0)) he0 hfrac0
  have hterm1 := mul_one_sub_nonneg
    (by rw [hr₀1]; positivity : 0 ≤ (1 / 3 : ℝ) ^ 2 * (1 / r₀ 1)) he1 hfrac1
  rw [canonical_deriv_eq (by norm_num : (1 : ℝ) < 21 / 4)]
  linarith [hterm0, hterm1]

private lemma canonical_deriv_bracket :
    let r₀ : Fin 2 → ℝ := fun m ↦ optimalSparseRatio canonicalFeelSystem m 2
    deriv (problemP3Obj canonicalFeelSystem 2 (fun _ ↦ 1) r₀) (5 / 4) ≤ 0 ∧
      0 ≤ deriv (problemP3Obj canonicalFeelSystem 2 (fun _ ↦ 1) r₀) (21 / 4) :=
  ⟨canonical_deriv_left, canonical_deriv_right⟩

/-- Concrete non-vacuity witness for `remark5_transmissionPlan_complexity` and
`remark5_paren_typo_strict_lt` on `canonicalFeelSystem` (`M = 2`, `J = 2`, `R₁ = 4`, `tol₁ = 1 / 4`,
`R₂ = 4`, `tol₂ = 1 / 4`), explicitly checking all `invMulTwoPow` and `problemP3Obj` derivative
bracket signs (`k₁ = 4`, `k₂ = 4`, `12` evaluations per iteration, `24` total evaluations, and
`2 * (2 * 4) + 4 < 24`). -/
theorem remark5_complexity_witness :
    let a₁ : Fin 2 → ℝ := fun _ ↦ 0
    let b₁ : Fin 2 → ℝ := fun _ ↦ 4
    let α : Fin 2 → ℝ := fun _ ↦ 1
    let r₀ : Fin 2 → ℝ := fun m ↦ optimalSparseRatio canonicalFeelSystem m 2
    let a₂ : ℝ := 5 / 4
    let b₂ : ℝ := 21 / 4
    let R₁ : ℝ := 4
    let tol₁ : ℝ := 1 / 4
    let R₂ : ℝ := 4
    let tol₂ : ℝ := 1 / 4
    let k₁ : ℕ := ⌈Real.logb 2 (R₁ / tol₁)⌉₊
    let k₂ : ℕ := ⌈Real.logb 2 (R₂ / tol₂)⌉₊
    (k₁ = 4 ∧ k₂ = 4) ∧
    (∀ m : Fin 2,
      0 ≤ a₁ m ∧ a₁ m < b₁ m ∧ b₁ m - a₁ m ≤ R₁ ∧
      invMulTwoPow
        (canonicalFeelSystem.P m * canonicalFeelSystem.σSq m /
          (canonicalFeelSystem.B * canonicalFeelSystem.N₀ * Real.log 2)) ∈
        Set.Icc (a₁ m) (b₁ m)) ∧
    ((∀ m : Fin 2, 0 < α m) ∧
      (∀ m : Fin 2, 0 < r₀ m) ∧
      0 < (2 : ℝ) + ∑ m : Fin 2,
        (deviceWeight canonicalFeelSystem.d m) ^ 2 * (α m / r₀ m - 1) ∧
      maxCompTime canonicalFeelSystem < a₂ ∧ a₂ < b₂ ∧ b₂ - a₂ ≤ R₂ ∧
      deriv (problemP3Obj canonicalFeelSystem 2 α r₀) a₂ ≤ 0 ∧
      0 ≤ deriv (problemP3Obj canonicalFeelSystem 2 α r₀) b₂) ∧
    (∀ m : Fin 2,
      |bisectionSparseRatio canonicalFeelSystem m 2 (a₁ m) (b₁ m) k₁ - r₀ m| ≤
        (canonicalFeelSystem.B * (2 - compTime canonicalFeelSystem m) /
          (canonicalFeelSystem.b * (canonicalFeelSystem.S : ℝ))) * (tol₁ / 2)) ∧
    (|bisectionApprox (deriv (problemP3Obj canonicalFeelSystem 2 α r₀)) a₂ b₂ k₂ -
        optimalDeadline canonicalFeelSystem 2 α r₀| ≤ tol₂ / 2 ∧
      |bisectionApprox (deriv (problemP3Obj canonicalFeelSystem 2 α r₀)) a₂ b₂ k₂ -
        optimalDeadline canonicalFeelSystem 2 α r₀| < tol₂) ∧
    (transmissionPlanStepEvalCount canonicalFeelSystem.M k₁ k₂ = 12 ∧
      transmissionPlanTotalEvalCount 2 canonicalFeelSystem.M k₁ k₂ = 24 ∧
      2 * (canonicalFeelSystem.M * k₁) + k₂ <
        transmissionPlanTotalEvalCount 2 canonicalFeelSystem.M k₁ k₂) := by
  intro a₁ b₁ α r₀ a₂ b₂ R₁ tol₁ R₂ tol₂ k₁ k₂
  have hk1_eq : k₁ = 4 := by
    have hlog : Real.logb 2 (R₁ / tol₁) = 4 := by
      have hdiv : R₁ / tol₁ = (2 : ℝ) ^ (4 : ℝ) := by norm_num [R₁, tol₁]
      rw [hdiv, Real.logb_rpow zero_lt_two one_lt_two.ne']
    change ⌈Real.logb 2 (R₁ / tol₁)⌉₊ = 4
    rw [hlog]
    norm_num
  have hk2_eq : k₂ = 4 := hk1_eq
  have hw1 : 1 < invMulTwoPow (2 / Real.log 2) := canonical_w_bounds.1
  have hw2 : invMulTwoPow (2 / Real.log 2) < 2 := canonical_w_bounds.2
  have hbr₁ : ∀ m : Fin 2,
      invMulTwoPow
        (canonicalFeelSystem.P m * canonicalFeelSystem.σSq m /
          (canonicalFeelSystem.B * canonicalFeelSystem.N₀ * Real.log 2)) ∈
        Set.Icc (a₁ m) (b₁ m) := fun m ↦ by
    have harg : canonicalFeelSystem.P m * canonicalFeelSystem.σSq m /
        (canonicalFeelSystem.B * canonicalFeelSystem.N₀ * Real.log 2) = 2 / Real.log 2 := by
      fin_cases m
      · change (2 : ℝ) * 1 / (1 * 1 * Real.log 2) = 2 / Real.log 2; ring
      · change (1 : ℝ) * 2 / (1 * 1 * Real.log 2) = 2 / Real.log 2; ring
    rw [harg]
    exact ⟨by dsimp [a₁]; linarith, by dsimp [b₁]; linarith⟩
  have ha₁_nn : ∀ m : Fin 2, 0 ≤ a₁ m := fun _ ↦ le_rfl
  have hab₁ : ∀ m : Fin 2, a₁ m < b₁ m := fun _ ↦ by norm_num [a₁, b₁]
  have hR₁ : ∀ m : Fin 2, b₁ m - a₁ m ≤ R₁ := fun _ ↦ by norm_num [a₁, b₁, R₁]
  have hα : ∀ m : Fin 2, 0 < α m := fun _ ↦ zero_lt_one
  have hr₀_ord := optimalSparseRatio_canonicalFeelSystem_two
  have hr₀_mem : ∀ m : Fin 2, r₀ m ∈ Set.Ioc 0 1 := fun m ↦ by
    fin_cases m
    · exact ⟨hr₀_ord.1, (hr₀_ord.2.1.trans hr₀_ord.2.2).le⟩
    · exact ⟨hr₀_ord.1.trans hr₀_ord.2.1, hr₀_ord.2.2.le⟩
  have hr₀_pos : ∀ m : Fin 2, 0 < r₀ m := fun m ↦ (hr₀_mem m).1
  have hbase_slope :
      0 < (2 : ℝ) + ∑ m : Fin canonicalFeelSystem.M,
        (deviceWeight canonicalFeelSystem.d m) ^ 2 * (α m - 1) := by
    norm_num [α]
  have hslope := pos_slope_of_base_slope canonicalFeelSystem hα hr₀_mem hbase_slope
  have hmax : maxCompTime canonicalFeelSystem = 1 := maxCompTime_canonicalFeelSystem
  have ha₂ : maxCompTime canonicalFeelSystem < a₂ := by rw [hmax]; norm_num [a₂]
  have hab₂ : a₂ < b₂ := by norm_num [a₂, b₂]
  have hR₂ : b₂ - a₂ ≤ R₂ := by norm_num [a₂, b₂, R₂]
  obtain ⟨hleft, hright⟩ := canonical_deriv_bracket
  have htol1_pos : 0 < tol₁ := by norm_num [tol₁]
  have htol2_pos : 0 < tol₂ := by norm_num [tol₂]
  have hcomp := remark5_transmissionPlan_complexity canonicalFeelSystem 2 2
    ha₁_nn hab₁ hR₁ hbr₁ htol1_pos rfl
    hα hr₀_pos hslope ha₂ hab₂ hR₂ hleft hright htol2_pos rfl
  refine ⟨⟨hk1_eq, hk2_eq⟩, fun m ↦ ⟨ha₁_nn m, hab₁ m, hR₁ m, hbr₁ m⟩,
    ⟨hα, hr₀_pos, hslope, ha₂, hab₂, hR₂, hleft, hright⟩, fun m ↦ ?_, hcomp.2.1, ?_⟩
  · have hTD_le : compTime canonicalFeelSystem m ≤ 2 := by
      have hlt : compTime canonicalFeelSystem m < 2 :=
        lt_of_maxCompTime_lt (T_D := 2) (by rw [hmax]; norm_num) m
      exact hlt.le
    exact hcomp.1 m 2 hTD_le
  · have hstep : transmissionPlanStepEvalCount canonicalFeelSystem.M k₁ k₂ = 12 := by
      rw [transmissionPlanStepEvalCount_def, hk1_eq, hk2_eq]
      change 2 * 4 + 4 = 12
      norm_num
    have htot : transmissionPlanTotalEvalCount 2 canonicalFeelSystem.M k₁ k₂ = 24 := by
      rw [transmissionPlanTotalEvalCount_def, hstep]
    exact ⟨hstep, htot, remark5_paren_typo_strict_lt (by norm_num) (by rw [hk2_eq]; omega)⟩

end Papers.arxiv_2305_03969

end
