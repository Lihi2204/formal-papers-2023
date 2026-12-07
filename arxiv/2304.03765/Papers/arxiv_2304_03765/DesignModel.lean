module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Brown, Saumya Sinha, Andrew Schaefer,
   "Markov Decision Process Design: A Framework for Integrating Strategic and Operational
   Decisions", arXiv:2304.03765 (v4), https://arxiv.org/abs/2304.03765v4. Original paper
   copyright (c) 2023 Seth Brown, Saumya Sinha, and Andrew J. Schaefer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03765.Defs
public import PaperLib.Optimization.StochasticProgramming.Basic

/-!
# MDP Design Model: Resolvent Formula, Bellman LP Characterization, and Parametric Concavity

Formalization of all mathematical results in Section 2 of
Seth Brown, Saumya Sinha, and Andrew Schaefer,
*Markov Decision Process Design: A Framework for Integrating Strategic and Operational Decisions*
(`arXiv:2304.03765v4`), built on `Papers.arxiv_2304_03765.Defs`,
`PaperLib.Probability.Control.CostLinearProgramming`, and
`PaperLib.Optimization.StochasticProgramming.Basic`:

1. **Resolvent representation (`\eqref{eqn:val_policy}`)**:
   - `MdpDesignProgram.policyValue_eq_inv_mulVec`: resolvent identity
     `v_{d^k}(x) = (I - λ_k P_{d^k})⁻¹ h_{d^k}(x)`.
   - `MdpDesignProgram.policyValueAffineMap`, `MdpDesignProgram.policyValueAffineMap_def`,
     `MdpDesignProgram.policyValueAffineMap_apply`,
     `MdpDesignProgram.continuous_policyValueAffineMap`: affine-map realization of deterministic
     policy values and their continuity.
2. **Componentwise and positive-weight deterministic policy minimization**:
   - `MdpDesignProgram.optValue_le_policyValue`, `MdpDesignProgram.optValue_eq_inf'_policyValue`,
     `MdpDesignProgram.policyValue_eq_optValue_iff_forall_le`,
     `MdpDesignProgram.sum_nonneg_mul_optValue_eq_inf'`,
     `MdpDesignProgram.policyValue_eq_optValue_iff_isMin_sum_pos`, and
     `MdpDesignProgram.scenarioRecourse_eq_inf'_policyValue`.
3. **Bellman LP characterization (`\eqref{eqn:LP}`)**:
   - `MdpDesignProgram.isBellmanLPFeasible_optValue`,
     `MdpDesignProgram.le_optValue_of_isBellmanLPFeasible`,
     `MdpDesignProgram.optValue_isGreatest_bellmanLP_weighted`,
     `MdpDesignProgram.optValue_isGreatest_bellmanLP`,
     `MdpDesignProgram.eq_optValue_of_isBellmanLPFeasible_of_bellmanLPObj_eq`,
     `MdpDesignProgram.bellmanLPArgmax_eq_singleton`,
     `MdpDesignProgram.mem_bellmanLPArgmax_iff_eq_optValue`, and
     `MdpDesignProgram.weightedBellmanLPArgmax_eq_singleton`.
4. **Piecewise-linear concavity, continuity, and general concave immediate costs**:
   - `MdpDesignProgram.concaveOn_optValue`, `MdpDesignProgram.optValue_eq_inf'_affineMap`,
     `MdpDesignProgram.continuous_optValue`, `MdpDesignProgram.concaveOn_scenarioRecourse`,
     `MdpDesignProgram.scenarioRecourse_eq_inf'_affineMap`,
     `MdpDesignProgram.continuous_scenarioRecourse`,
     `MdpDesignProgram.concaveOn_designObjective`,
     `MdpDesignProgram.designObjective_eq_inf'_affineMap`,
     `MdpDesignProgram.continuous_designObjective`,
     `Papers.arxiv_2304_03765.concaveOn_general_optValue`,
     `Papers.arxiv_2304_03765.concaveOn_general_recourse`, and
     `Papers.arxiv_2304_03765.concaveOn_general_designObjective`.
5. **Two-stage stochastic programming bridge (`\eqref{eqn:design}`)**:
   - `MdpDesignProgram.WellFormed.isProbWeights_scenarioProb`,
     `MdpDesignProgram.designObjective_eq_twoStageObjective`, and
     `MdpDesignProgram.sInf_designObjective_eq_recourseOptVal`: exact identification of
     `P.scenarioProb`, `P.designObjective`, and the optimal objective value with
     `Optimization.IsProbWeights`, `Optimization.twoStageObjective`, and
     `Optimization.recourseOptVal`.
6. **Concrete non-convexity witnesses**:
   - `Papers.arxiv_2304_03765.exists_wellFormed_not_convexOn_optValue`,
     `Papers.arxiv_2304_03765.exists_wellFormed_not_convexOn_designObjective`: well-formed
     `MdpDesignProgram` witnessing `-2 * |x|` optimal value and design objective and failure of
     convexity.

## Main declarations

- `MdpDesignProgram.policyValue_eq_inv_mulVec`, `MdpDesignProgram.policyValueAffineMap`,
  `MdpDesignProgram.policyValueAffineMap_def`, `MdpDesignProgram.policyValueAffineMap_apply`,
  `MdpDesignProgram.continuous_policyValueAffineMap`.
- `MdpDesignProgram.WellFormed.isProbWeights_scenarioProb`,
  `MdpDesignProgram.designObjective_eq_twoStageObjective`,
  `MdpDesignProgram.sInf_designObjective_eq_recourseOptVal`.
- `MdpDesignProgram.optValue_le_policyValue`, `MdpDesignProgram.optValue_eq_inf'_policyValue`,
  `MdpDesignProgram.policyValue_eq_optValue_iff_forall_le`,
  `MdpDesignProgram.sum_nonneg_mul_optValue_eq_inf'`,
  `MdpDesignProgram.policyValue_eq_optValue_iff_isMin_sum_pos`,
  `MdpDesignProgram.scenarioRecourse_eq_inf'_policyValue`.
- `MdpDesignProgram.isBellmanLPFeasible_optValue`,
  `MdpDesignProgram.le_optValue_of_isBellmanLPFeasible`,
  `MdpDesignProgram.optValue_isGreatest_bellmanLP_weighted`,
  `MdpDesignProgram.optValue_isGreatest_bellmanLP`,
  `MdpDesignProgram.eq_optValue_of_isBellmanLPFeasible_of_bellmanLPObj_eq`,
  `MdpDesignProgram.bellmanLPArgmax_eq_singleton`,
  `MdpDesignProgram.mem_bellmanLPArgmax_iff_eq_optValue`,
  `MdpDesignProgram.weightedBellmanLPArgmax_eq_singleton`.
- `MdpDesignProgram.concaveOn_optValue`, `MdpDesignProgram.optValue_eq_inf'_affineMap`,
  `MdpDesignProgram.continuous_optValue`, `MdpDesignProgram.concaveOn_scenarioRecourse`,
  `MdpDesignProgram.scenarioRecourse_eq_inf'_affineMap`,
  `MdpDesignProgram.continuous_scenarioRecourse`,
  `MdpDesignProgram.concaveOn_designObjective`,
  `MdpDesignProgram.designObjective_eq_inf'_affineMap`,
  `MdpDesignProgram.continuous_designObjective`,
  `Papers.arxiv_2304_03765.concaveOn_general_optValue`,
  `Papers.arxiv_2304_03765.concaveOn_general_recourse`,
  `Papers.arxiv_2304_03765.concaveOn_general_designObjective`.
- `Papers.arxiv_2304_03765.exists_wellFormed_not_convexOn_optValue`,
  `Papers.arxiv_2304_03765.exists_wellFormed_not_convexOn_designObjective`.

## Source correspondence

- `main-notemplate.tex`:
  - Section 2, `\eqref{eqn:design}` (lines 123–134):
    `MdpDesignProgram.WellFormed.isProbWeights_scenarioProb`,
    `MdpDesignProgram.designObjective_eq_twoStageObjective`,
    `MdpDesignProgram.sInf_designObjective_eq_recourseOptVal`.
  - Section 2, `\eqref{eqn:val_policy}` (lines 136–146):
    `MdpDesignProgram.policyValue_eq_inv_mulVec`, `MdpDesignProgram.policyValueAffineMap`,
    `MdpDesignProgram.policyValueAffineMap_def`, `MdpDesignProgram.policyValueAffineMap_apply`,
    `MdpDesignProgram.continuous_policyValueAffineMap`,
    `MdpDesignProgram.optValue_le_policyValue`, `MdpDesignProgram.optValue_eq_inf'_policyValue`,
    `MdpDesignProgram.policyValue_eq_optValue_iff_forall_le`,
    `MdpDesignProgram.sum_nonneg_mul_optValue_eq_inf'`,
    `MdpDesignProgram.policyValue_eq_optValue_iff_isMin_sum_pos`.
  - `\eqref{eqn:LP}` and `u^k = (\alpha^k)^T v^k(x)` (lines 150–172):
    `MdpDesignProgram.scenarioRecourse_eq_inf'_policyValue`,
    `MdpDesignProgram.isBellmanLPFeasible_optValue`,
    `MdpDesignProgram.le_optValue_of_isBellmanLPFeasible`,
    `MdpDesignProgram.optValue_isGreatest_bellmanLP_weighted`,
    `MdpDesignProgram.optValue_isGreatest_bellmanLP`,
    `MdpDesignProgram.eq_optValue_of_isBellmanLPFeasible_of_bellmanLPObj_eq`,
    `MdpDesignProgram.bellmanLPArgmax_eq_singleton`,
    `MdpDesignProgram.mem_bellmanLPArgmax_iff_eq_optValue`,
    `MdpDesignProgram.weightedBellmanLPArgmax_eq_singleton`.
  - Piecewise-linear concavity, general concave immediate costs, and non-convexity (lines
    184–185): `MdpDesignProgram.concaveOn_optValue`, `MdpDesignProgram.optValue_eq_inf'_affineMap`,
    `MdpDesignProgram.continuous_optValue`, `MdpDesignProgram.concaveOn_scenarioRecourse`,
    `MdpDesignProgram.scenarioRecourse_eq_inf'_affineMap`,
    `MdpDesignProgram.continuous_scenarioRecourse`, `MdpDesignProgram.concaveOn_designObjective`,
    `MdpDesignProgram.designObjective_eq_inf'_affineMap`,
    `MdpDesignProgram.continuous_designObjective`,
    `Papers.arxiv_2304_03765.concaveOn_general_optValue`,
    `Papers.arxiv_2304_03765.concaveOn_general_recourse`,
    `Papers.arxiv_2304_03765.concaveOn_general_designObjective`,
    `Papers.arxiv_2304_03765.exists_wellFormed_not_convexOn_optValue`,
    `Papers.arxiv_2304_03765.exists_wellFormed_not_convexOn_designObjective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03765

open Finset Matrix
open scoped BigOperators

namespace MdpDesignProgram

private lemma affineMap_finset_sum_apply {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : Finset ι) (f : ι → E →ᵃ[ℝ] ℝ) (x : E) :
    (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

/-! ### 1. Resolvent Representation and Affine Policy Maps -/

section AffinePolicyMaps

variable {M N K : Type*} {S A : K → Type*} [Fintype N]

/-- Affine-map representation of the deterministic policy value `x ↦ P.policyValue k d x s`
as `(I - λ_k P_{d^k})⁻¹` applied to the affine immediate-cost maps `P.immediateCostAff k`. -/
noncomputable def policyValueAffineMap (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] [DecidableEq (S k)] (d : S k → A k) (s : S k) :
    (N → ℝ) →ᵃ[ℝ] ℝ :=
  ProbabilityTheory.mdpPolicyValueAffineMap (P.transition k) (P.immediateCostAff k)
    (P.discount k) d s

/-- Definitional formula for `policyValueAffineMap`. -/
lemma policyValueAffineMap_def (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] [DecidableEq (S k)] (d : S k → A k) (s : S k) :
    P.policyValueAffineMap k d s =
      ProbabilityTheory.mdpPolicyValueAffineMap (P.transition k) (P.immediateCostAff k)
        (P.discount k) d s := by rfl

/-- Continuity of `P.policyValueAffineMap k d s` on `N → ℝ`. -/
theorem continuous_policyValueAffineMap (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] [DecidableEq (S k)] (d : S k → A k) (s : S k) :
    Continuous (P.policyValueAffineMap k d s) := by
  have hcont : Continuous (fun x : N → ℝ ↦ ∑ s' : S k,
      (1 - P.discount k • ProbabilityTheory.mdpPolicyTransitionMatrix (P.transition k)
        (ProbabilityTheory.deterministicPolicyMatrix d))⁻¹ s s' *
        P.immediateCostAff k s' (d s') x) :=
    continuous_finsetSum Finset.univ fun s' _ ↦
      continuous_const.mul (P.continuous_immediateCostAff k s' (d s'))
  refine hcont.congr fun x ↦ ?_
  rw [policyValueAffineMap_def, ProbabilityTheory.mdpPolicyValueAffineMap_def,
    affineMap_finset_sum_apply]
  exact Finset.sum_congr rfl fun s' _ ↦ by
    simp [smul_eq_mul]

private lemma concaveOn_immediateCost (P : MdpDesignProgram M N K S A)
    (k : K) (s : S k) (a : A k) :
    ConcaveOn ℝ Set.univ (fun x ↦ P.immediateCost k s a x) := by
  refine ⟨convex_univ, fun x _ y _ r t _ _ hrt ↦ ?_⟩
  simp only [immediateCost_apply, smul_eq_mul, dotProduct_add, dotProduct_smul]
  have hc : r * P.costConst k s a + t * P.costConst k s a = P.costConst k s a := by
    rw [← add_mul, hrt, one_mul]
  linarith

end AffinePolicyMaps

section DesignModelTheorems

variable {M N K : Type*} {S A : K → Type*}
variable [Fintype M] [Fintype N] [Fintype K] [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]

/-- Resolvent formula `v_{d^k}(x) = (I - λ_k P_{d^k})⁻¹ h_{d^k}(x)` for the discounted value
vector of a deterministic stationary policy `d` in scenario `k`. -/
theorem policyValue_eq_inv_mulVec {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) [DecidableEq (S k)] (d : S k → A k) (x : N → ℝ) :
    P.policyValue k d x =
      (1 - P.discount k • ProbabilityTheory.mdpPolicyTransitionMatrix (P.transition k)
        (ProbabilityTheory.deterministicPolicyMatrix d))⁻¹ *ᵥ P.policyCostVec k d x := by
  rw [policyValue_def, policyCostVec_def]
  exact ProbabilityTheory.mdpPolicyValue_deterministic_eq_inv_mulVec
    (hP.transition_kernel k) (fun s a ↦ P.immediateCost k s a x)
    (hP.discount_nonneg k) (hP.discount_lt_one k) d

/-- Evaluating `P.policyValueAffineMap k d s` at design vector `x` equals `P.policyValue k d x s`
when `P` is well-formed. -/
theorem policyValueAffineMap_apply {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) [DecidableEq (S k)] (d : S k → A k) (s : S k) (x : N → ℝ) :
    P.policyValueAffineMap k d s x = P.policyValue k d x s := by
  rw [policyValueAffineMap_def, policyValue_def]
  have hcost : (fun s' a ↦ P.immediateCostAff k s' a x) = fun s' a ↦ P.immediateCost k s' a x :=
    funext fun s' ↦ funext fun a ↦ P.immediateCostAff_eq_immediateCost k s' a x
  simpa only [hcost] using
    ProbabilityTheory.mdpPolicyValueAffineMap_apply (hP.transition_kernel k)
      (P.immediateCostAff k) (hP.discount_nonneg k) (hP.discount_lt_one k) d s x

omit [∀ k, Fintype (A k)] in
/-- The scenario probabilities of a well-formed `MdpDesignProgram` form probability weights in
`Optimization.IsProbWeights`. -/
theorem WellFormed.isProbWeights_scenarioProb {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) : Optimization.IsProbWeights P.scenarioProb :=
  Optimization.isProbWeights_iff.mpr ⟨hP.scenarioProb_nonneg, hP.sum_scenarioProb_eq_one⟩

/-! ### 2. Componentwise and Positive-Weight Deterministic Policy Minimization -/

section WithNonemptyActions

variable [∀ k, Nonempty (A k)]

/-- Componentwise optimality over deterministic stationary policies: `v^k(x) ≤ v_{d^k}(x)` for
every decision rule `d : S k → A k`. -/
theorem optValue_le_policyValue {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) (d : S k → A k) (x : N → ℝ) :
    P.optValue k x ≤ P.policyValue k d x := by
  intro s
  rw [optValue_def, policyValue_def]
  exact ProbabilityTheory.mdpOptimalValue_le_mdpPolicyValue_deterministic
    (hP.transition_kernel k) (fun s' a ↦ P.immediateCost k s' a x)
    (hP.discount_nonneg k) (hP.discount_lt_one k) d s

/-- Componentwise deterministic policy minimization formula
`v^k(x)_s = min_{d : S k → A k} v_{d}(x)_s`. -/
theorem optValue_eq_inf'_policyValue {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) [DecidableEq (S k)] (x : N → ℝ) (s : S k) :
    P.optValue k x s =
      Finset.univ.inf' Finset.univ_nonempty (fun d : S k → A k ↦ P.policyValue k d x s) := by
  rw [optValue_def]
  simp_rw [policyValue_def]
  exact ProbabilityTheory.mdpOptimalValue_eq_inf'_deterministic
    (hP.transition_kernel k) (fun s' a ↦ P.immediateCost k s' a x)
    (hP.discount_nonneg k) (hP.discount_lt_one k) s

/-- Componentwise optimality characterization over deterministic stationary policies:
`v_d(x) = v^k(x)` iff `v_d(x) ≤ v_{d'}(x)` for every decision rule `d' : S k → A k`. -/
theorem policyValue_eq_optValue_iff_forall_le {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (k : K) (d : S k → A k) (x : N → ℝ) :
    P.policyValue k d x = P.optValue k x ↔
      ∀ d' : S k → A k, P.policyValue k d x ≤ P.policyValue k d' x := by
  classical
  constructor
  · intro hd d'
    rw [hd]
    exact optValue_le_policyValue hP k d' x
  · intro hmin
    refine le_antisymm ?_ (optValue_le_policyValue hP k d x)
    intro s
    rw [optValue_eq_inf'_policyValue hP k x s]
    rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun d' : S k → A k ↦ P.policyValue k d' x s) with ⟨d', _, hd'⟩
    rw [hd']
    exact hmin d' s

/-- For any nonnegative state weights `β ≥ 0`, `∑ s, β s * v^k(x)_s` equals the minimum of
`∑ s, β s * v_d(x)_s` over all deterministic decision rules `d : S k → A k`. -/
theorem sum_nonneg_mul_optValue_eq_inf' {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) [DecidableEq (S k)] (x : N → ℝ) {β : S k → ℝ} (hβ : ∀ s, 0 ≤ β s) :
    ∑ s, β s * P.optValue k x s =
      Finset.univ.inf' Finset.univ_nonempty
        (fun d : S k → A k ↦ ∑ s, β s * P.policyValue k d x s) := by
  rw [optValue_def]
  simp_rw [policyValue_def]
  exact ProbabilityTheory.sum_nonneg_mul_mdpOptimalValue_eq_inf'
    (hP.transition_kernel k) (fun s' a ↦ P.immediateCost k s' a x)
    (hP.discount_nonneg k) (hP.discount_lt_one k) hβ

/-- Equivalence of componentwise optimality and weighted-sum minimization for strictly positive
state weights `β > 0`: `v_d(x) = v^k(x)` iff `d` minimizes `∑ s, β s * v_{d'}(x)_s`. -/
theorem policyValue_eq_optValue_iff_isMin_sum_pos {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (k : K) (x : N → ℝ) {β : S k → ℝ} (hβ : ∀ s, 0 < β s)
    (d : S k → A k) :
    P.policyValue k d x = P.optValue k x ↔
      IsMinOn (fun d' : S k → A k ↦ ∑ s, β s * P.policyValue k d' x s) Set.univ d := by
  rw [optValue_def]
  simp_rw [policyValue_def]
  exact ProbabilityTheory.mdpPolicyValue_deterministic_eq_optimal_iff_isMin_sum_pos
    (hP.transition_kernel k) (fun s' a ↦ P.immediateCost k s' a x)
    (hP.discount_nonneg k) (hP.discount_lt_one k) hβ d

/-- Deterministic policy minimization formula for scenario recourse:
`u^k(x) = min_{d : S k → A k} (α^k)ᵀ v_d(x)`. -/
theorem scenarioRecourse_eq_inf'_policyValue {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (k : K) [DecidableEq (S k)] (x : N → ℝ) :
    P.scenarioRecourse k x =
      Finset.univ.inf' Finset.univ_nonempty
        (fun d : S k → A k ↦ P.initDist k ⬝ᵥ P.policyValue k d x) := by
  rw [scenarioRecourse_eq_sum]
  exact sum_nonneg_mul_optValue_eq_inf' hP k x (hP.initDist_nonneg k)

/-! ### 3. Bellman LP Characterization (`\eqref{eqn:LP}`) -/

/-- The optimal value vector `P.optValue k x` is feasible for the lower-level Bellman LP. -/
theorem isBellmanLPFeasible_optValue {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) (x : N → ℝ) :
    P.IsBellmanLPFeasible k x (P.optValue k x) := by
  rw [isBellmanLPFeasible_iff_isMdpSubharmonic, optValue_def]
  exact ProbabilityTheory.isMdpSubharmonic_mdpOptimalValue
    (hP.transition_kernel k) (fun s a ↦ P.immediateCost k s a x)
    (hP.discount_nonneg k) (hP.discount_lt_one k)

/-- Every Bellman LP-feasible vector `v` satisfies `v ≤ P.optValue k x` entrywise. -/
theorem le_optValue_of_isBellmanLPFeasible {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) (x : N → ℝ) {v : S k → ℝ} (hv : P.IsBellmanLPFeasible k x v) :
    v ≤ P.optValue k x := by
  rw [isBellmanLPFeasible_iff_isMdpSubharmonic] at hv
  rw [optValue_def]
  exact hv.le_mdpOptimalValue (hP.transition_kernel k)
    (hP.discount_nonneg k) (hP.discount_lt_one k)

/-- Weighted Bellman LP attainment: for any nonnegative weights `w ≥ 0`, `P.optValue k x`
attains the maximum of `∑ s, w s * v s` over Bellman LP-feasible vectors `v`. -/
theorem optValue_isGreatest_bellmanLP_weighted {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (k : K) (x : N → ℝ) {w : S k → ℝ} (hw : ∀ s, 0 ≤ w s) :
    IsGreatest ((fun v : S k → ℝ ↦ ∑ s, w s * v s) '' {v | P.IsBellmanLPFeasible k x v})
      (∑ s, w s * P.optValue k x s) := by
  rw [optValue_def]
  simp_rw [isBellmanLPFeasible_def]
  exact ProbabilityTheory.isGreatest_mdpSubharmonic_obj (hP.transition_kernel k)
    (fun s a ↦ P.immediateCost k s a x) (hP.discount_nonneg k) (hP.discount_lt_one k) hw

/-- Unweighted Bellman LP attainment: `P.optValue k x` attains the maximum of `bellmanLPObj`
over `{v | P.IsBellmanLPFeasible k x v}`. -/
theorem optValue_isGreatest_bellmanLP {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) (x : N → ℝ) :
    IsGreatest (bellmanLPObj '' {v | P.IsBellmanLPFeasible k x v})
      (bellmanLPObj (P.optValue k x)) := by
  simpa only [bellmanLPObj_def, one_mul] using
    optValue_isGreatest_bellmanLP_weighted hP k x (w := fun _ ↦ (1 : ℝ)) fun _ ↦ zero_le_one

/-- Uniqueness of the Bellman LP optimum: any Bellman LP-feasible vector `v` achieving
`bellmanLPObj v = bellmanLPObj (P.optValue k x)` equals `P.optValue k x`. -/
theorem eq_optValue_of_isBellmanLPFeasible_of_bellmanLPObj_eq {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (k : K) (x : N → ℝ) {v : S k → ℝ} (hv : P.IsBellmanLPFeasible k x v)
    (hobj : bellmanLPObj v = bellmanLPObj (P.optValue k x)) :
    v = P.optValue k x := by
  rw [isBellmanLPFeasible_iff_isMdpSubharmonic] at hv
  rw [optValue_def]
  refine ProbabilityTheory.eq_mdpOptimalValue_of_isMdpSubharmonic_of_sum_pos_eq
    (hP.transition_kernel k) (fun s a ↦ P.immediateCost k s a x)
    (hP.discount_nonneg k) (hP.discount_lt_one k) (w := fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one) hv ?_
  simpa only [bellmanLPObj_apply, one_mul, optValue_def] using hobj

/-- The optimal solution set `P.bellmanLPArgmax k x` of the Bellman LP `\eqref{eqn:LP}` is
the singleton `{P.optValue k x}`. -/
theorem bellmanLPArgmax_eq_singleton {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) (x : N → ℝ) :
    P.bellmanLPArgmax k x = {P.optValue k x} := by
  rw [bellmanLPArgmax_def, optValue_def]
  simpa only [isBellmanLPFeasible_def, bellmanLPObj_def, one_mul] using
    ProbabilityTheory.argmax_mdpSubharmonic_eq_singleton (hP.transition_kernel k)
      (fun s a ↦ P.immediateCost k s a x) (hP.discount_nonneg k) (hP.discount_lt_one k)
      (w := fun _ ↦ (1 : ℝ)) fun _ ↦ zero_lt_one

/-- Membership in `P.bellmanLPArgmax k x` holds iff `v = P.optValue k x` when `P` is
well-formed. -/
theorem mem_bellmanLPArgmax_iff_eq_optValue {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) (x : N → ℝ) (v : S k → ℝ) :
    v ∈ P.bellmanLPArgmax k x ↔ v = P.optValue k x := by
  rw [bellmanLPArgmax_eq_singleton hP k x, Set.mem_singleton_iff]

/-- For any strictly positive state weights `w > 0`, the optimal solution set of the
`w`-weighted Bellman LP is the singleton `{P.optValue k x}`. -/
theorem weightedBellmanLPArgmax_eq_singleton {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) (x : N → ℝ) {w : S k → ℝ} (hw : ∀ s, 0 < w s) :
    {v : S k → ℝ | P.IsBellmanLPFeasible k x v ∧
        IsMaxOn (fun u ↦ ∑ s, w s * u s) {u | P.IsBellmanLPFeasible k x u} v} =
      {P.optValue k x} := by
  rw [optValue_def]
  simp_rw [isBellmanLPFeasible_def]
  exact ProbabilityTheory.argmax_mdpSubharmonic_eq_singleton (hP.transition_kernel k)
    (fun s a ↦ P.immediateCost k s a x) (hP.discount_nonneg k) (hP.discount_lt_one k) hw

/-! ### 4. Piecewise-Linear Concavity and Continuity -/

/-- Concavity of the scenario optimal state-value function `x ↦ P.optValue k x s` on `ℝ^N`. -/
theorem concaveOn_optValue {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) (s : S k) :
    ConcaveOn ℝ Set.univ (fun x ↦ P.optValue k x s) := by
  simp_rw [optValue_def]
  exact ProbabilityTheory.concaveOn_mdpOptimalValue (hP.transition_kernel k)
    (fun x s' a ↦ P.immediateCost k s' a x) (hP.discount_nonneg k) (hP.discount_lt_one k)
    convex_univ (fun s' a ↦ P.concaveOn_immediateCost k s' a) s

/-- Finite-affine piecewise-linear representation `v^k(x)_s = min_{d} L_{d, s}(x)` of the
optimal state-value function in scenario `k`. -/
theorem optValue_eq_inf'_affineMap {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) [DecidableEq (S k)] (x : N → ℝ) (s : S k) :
    P.optValue k x s =
      Finset.univ.inf' Finset.univ_nonempty
        (fun d : S k → A k ↦ P.policyValueAffineMap k d s x) := by
  rw [optValue_eq_inf'_policyValue hP k x s]
  congr 1
  ext d
  exact (policyValueAffineMap_apply hP k d s x).symm

/-- Continuity of `x ↦ P.optValue k x s` on `N → ℝ`. -/
theorem continuous_optValue {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) (s : S k) :
    Continuous (fun x ↦ P.optValue k x s) := by
  have hfun : (fun x ↦ P.optValue k x s) =
      fun x ↦ ProbabilityTheory.mdpOptimalValue (P.transition k)
        (fun s' a ↦ P.immediateCostAff k s' a x) (P.discount k) s :=
    funext fun x ↦ by
      rw [optValue_def]
      simp only [immediateCostAff_apply, immediateCost_apply]
  rw [hfun]
  exact ProbabilityTheory.continuous_mdpOptimalValue_of_affine (hP.transition_kernel k)
    (P.immediateCostAff k) (fun s' a ↦ P.continuous_immediateCostAff k s' a)
    (hP.discount_nonneg k) (hP.discount_lt_one k) s

/-- Concavity of the scenario optimal expected recourse `P.scenarioRecourse k` on `ℝ^N`. -/
theorem concaveOn_scenarioRecourse {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) :
    ConcaveOn ℝ Set.univ (P.scenarioRecourse k) := by
  have hfun : P.scenarioRecourse k =
      fun x ↦ ∑ s, P.initDist k s * ProbabilityTheory.mdpOptimalValue (P.transition k)
        (fun s' a ↦ P.immediateCost k s' a x) (P.discount k) s := by
    ext x
    rw [scenarioRecourse_eq_sum]
    simp_rw [optValue_def]
  rw [hfun]
  exact ProbabilityTheory.concaveOn_sum_mdpOptimalValue (hP.transition_kernel k)
    (fun x s' a ↦ P.immediateCost k s' a x) (hP.discount_nonneg k) (hP.discount_lt_one k)
    convex_univ (fun s' a ↦ P.concaveOn_immediateCost k s' a) (hP.initDist_nonneg k)

/-- Finite-affine piecewise-linear representation of scenario recourse:
`u^k(x) = min_{d : S k → A k} (∑ s, α^k_s • policyValueAffineMap k d s) x`. -/
theorem scenarioRecourse_eq_inf'_affineMap {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) [DecidableEq (S k)] (x : N → ℝ) :
    P.scenarioRecourse k x =
      Finset.univ.inf' Finset.univ_nonempty
        (fun d : S k → A k ↦ (∑ s, P.initDist k s • P.policyValueAffineMap k d s) x) := by
  rw [scenarioRecourse_eq_inf'_policyValue hP k x]
  congr 1
  ext d
  rw [affineMap_finset_sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, policyValueAffineMap_apply hP k d s x]

/-- Continuity of the scenario optimal expected recourse `P.scenarioRecourse k` on `N → ℝ`. -/
theorem continuous_scenarioRecourse {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) :
    Continuous (P.scenarioRecourse k) := by
  have hfun : P.scenarioRecourse k = fun x ↦ ∑ s, P.initDist k s * P.optValue k x s :=
    funext fun x ↦ P.scenarioRecourse_eq_sum k x
  rw [hfun]
  exact continuous_finsetSum Finset.univ fun s _ ↦
    continuous_const.mul (continuous_optValue hP k s)

/-- Concavity of the integrated two-phase objective `P.designObjective` on `ℝ^N`. -/
theorem concaveOn_designObjective {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) :
    ConcaveOn ℝ Set.univ P.designObjective := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [designObjective_def, smul_eq_mul, dotProduct_add, dotProduct_smul]
  have hrec : ∀ k : K,
      a * (P.scenarioProb k * P.scenarioRecourse k x) +
        b * (P.scenarioProb k * P.scenarioRecourse k y) ≤
      P.scenarioProb k * P.scenarioRecourse k (a • x + b • y) := fun k ↦ by
    have hconc := (concaveOn_scenarioRecourse hP k).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hconc
    calc
      a * (P.scenarioProb k * P.scenarioRecourse k x) +
          b * (P.scenarioProb k * P.scenarioRecourse k y)
          = P.scenarioProb k * (a * P.scenarioRecourse k x + b * P.scenarioRecourse k y) := by ring
      _ ≤ P.scenarioProb k * P.scenarioRecourse k (a • x + b • y) :=
          mul_le_mul_of_nonneg_left hconc (hP.scenarioProb_nonneg k)
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset K)) ↦ hrec k
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  nlinarith

/-- Finite-affine piecewise-linear representation of the integrated design objective:
`P.designObjective x =
  min_{d} (designCostAff + ∑ k, q_k • ∑ s, α^k_s • policyValueAffineMap k (d k) s) x`. -/
theorem designObjective_eq_inf'_affineMap {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    [DecidableEq K] [∀ k, DecidableEq (S k)] (x : N → ℝ) :
    let designCostAff : (N → ℝ) →ᵃ[ℝ] ℝ :=
      { toFun := fun y ↦ P.designCost ⬝ᵥ y
        linear :=
          { toFun := fun y ↦ P.designCost ⬝ᵥ y
            map_add' := fun y z ↦ dotProduct_add _ y z
            map_smul' := fun r y ↦ by simp [dotProduct_smul] }
        map_vadd' := fun p v ↦ by
          simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_add] }
    P.designObjective x =
      Finset.univ.inf' Finset.univ_nonempty
        (fun d : ∀ k, S k → A k ↦
          (designCostAff +
            ∑ k, P.scenarioProb k •
              ∑ s, P.initDist k s • P.policyValueAffineMap k (d k) s) x) := by
  intro designCostAff
  have heval : ∀ d : ∀ k, S k → A k,
      (designCostAff +
        ∑ k, P.scenarioProb k •
          ∑ s, P.initDist k s • P.policyValueAffineMap k (d k) s) x =
      P.designCost ⬝ᵥ x +
        ∑ k, P.scenarioProb k *
          (∑ s, P.initDist k s • P.policyValueAffineMap k (d k) s) x := fun d ↦ by
    rw [FunLike.coe_add, Pi.add_apply, affineMap_finset_sum_apply]
    have hdc : designCostAff x = P.designCost ⬝ᵥ x := rfl
    rw [hdc]
    congr 1
  simp_rw [heval]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' Finset.univ_nonempty _ fun d _ ↦ ?_
    rw [designObjective_def]
    dsimp only
    gcongr with k _
    · exact hP.scenarioProb_nonneg k
    · rw [scenarioRecourse_eq_inf'_affineMap hP k x]
      exact Finset.inf'_le _ (Finset.mem_univ (d k))
  · have hmin : ∀ k : K, ∃ dk : S k → A k,
        P.scenarioRecourse k x = (∑ s, P.initDist k s • P.policyValueAffineMap k dk s) x := by
      intro k
      rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun dk : S k → A k ↦ (∑ s, P.initDist k s • P.policyValueAffineMap k dk s) x) with
        ⟨dk, _, hdk⟩
      exact ⟨dk, (scenarioRecourse_eq_inf'_affineMap hP k x).trans hdk⟩
    choose d hd using hmin
    refine (Finset.inf'_le _ (Finset.mem_univ d)).trans_eq ?_
    rw [designObjective_def]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hd k]

/-- Continuity of the integrated two-phase objective `P.designObjective` on `N → ℝ`. -/
theorem continuous_designObjective {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) :
    Continuous P.designObjective := by
  have hfun : P.designObjective =
      fun x ↦ (∑ j : N, P.designCost j * x j) + ∑ k, P.scenarioProb k * P.scenarioRecourse k x :=
    funext fun x ↦ by rw [designObjective_def]; rfl
  rw [hfun]
  exact (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_apply j)).add
    (continuous_finsetSum Finset.univ fun k _ ↦
      continuous_const.mul (continuous_scenarioRecourse hP k))

omit [Fintype M] in
/-- Exact identification of `P.designObjective` with `Optimization.twoStageObjective`. -/
theorem designObjective_eq_twoStageObjective (P : MdpDesignProgram M N K S A) :
    P.designObjective =
      Optimization.twoStageObjective (fun x ↦ P.designCost ⬝ᵥ x)
        P.scenarioProb (fun k ↦ P.scenarioRecourse k) := by
  ext x
  rw [designObjective_apply, Optimization.twoStageObjective_apply]
  simp only [scenarioRecourse_apply]

/-- Exact identification of the optimal integrated MDP design objective value with
`Optimization.recourseOptVal`. -/
theorem sInf_designObjective_eq_recourseOptVal {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) :
    sInf (P.designObjective '' P.designFeasibleSet) =
      Optimization.recourseOptVal P.designFeasibleSet P.scenarioProb
        (fun k x ↦ P.designCost ⬝ᵥ x + P.scenarioRecourse k x) := by
  have hfun : P.designObjective =
      Optimization.recourseObjective P.scenarioProb
        (fun k x ↦ P.designCost ⬝ᵥ x + P.scenarioRecourse k x) := by
    ext x
    rw [designObjective_eq_twoStageObjective P]
    exact Optimization.twoStageObjective_eq_recourseObjective
      (fun y ↦ P.designCost ⬝ᵥ y) hP.isProbWeights_scenarioProb
      (fun k ↦ P.scenarioRecourse k) x
  rw [hfun, Optimization.recourseOptVal_def]

end WithNonemptyActions

end DesignModelTheorems

end MdpDesignProgram

section GeneralConcavity

variable {M N K : Type*} {S A : K → Type*}
variable [Fintype M] [Fintype N] [Fintype K] [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
variable [∀ k, Nonempty (A k)]

/-- For general (possibly non-affine) immediate costs `c : (N → ℝ) → S k → A k → ℝ` that are
concave on a convex set `C` for every `(s, a)`, the scenario optimal state-value function
`x ↦ ProbabilityTheory.mdpOptimalValue (P.transition k) (c x) (P.discount k) s` is concave on
`C`. -/
theorem concaveOn_general_optValue {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) (c : (N → ℝ) → S k → A k → ℝ) {C : Set (N → ℝ)} (hC : Convex ℝ C)
    (hc : ∀ s a, ConcaveOn ℝ C (fun x ↦ c x s a)) (s : S k) :
    ConcaveOn ℝ C (fun x ↦ ProbabilityTheory.mdpOptimalValue (P.transition k) (c x)
      (P.discount k) s) :=
  ProbabilityTheory.concaveOn_mdpOptimalValue (hP.transition_kernel k) c
    (hP.discount_nonneg k) (hP.discount_lt_one k) hC hc s

/-- For general (possibly non-affine) immediate costs `c : (N → ℝ) → S k → A k → ℝ` that are
concave on a convex set `C` for every `(s, a)`, the scenario optimal expected recourse
`x ↦ P.initDist k ⬝ᵥ ProbabilityTheory.mdpOptimalValue (P.transition k) (c x) (P.discount k)`
is concave on `C`. -/
theorem concaveOn_general_recourse {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) (c : (N → ℝ) → S k → A k → ℝ) {C : Set (N → ℝ)} (hC : Convex ℝ C)
    (hc : ∀ s a, ConcaveOn ℝ C (fun x ↦ c x s a)) :
    ConcaveOn ℝ C (fun x ↦ P.initDist k ⬝ᵥ
      ProbabilityTheory.mdpOptimalValue (P.transition k) (c x) (P.discount k)) :=
  ProbabilityTheory.concaveOn_sum_mdpOptimalValue (hP.transition_kernel k) c
    (hP.discount_nonneg k) (hP.discount_lt_one k) hC hc (hP.initDist_nonneg k)

/-- For general (possibly non-affine) immediate costs `c : ∀ k, (N → ℝ) → S k → A k → ℝ` that
are concave on a convex set `C` for every `(k, s, a)`, the integrated objective
`x ↦ P.designCost ⬝ᵥ x + ∑ k, P.scenarioProb k * (P.initDist k ⬝ᵥ mdpOptimalValue ...)` is
concave on `C`. -/
theorem concaveOn_general_designObjective {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (c : ∀ k, (N → ℝ) → S k → A k → ℝ) {C : Set (N → ℝ)} (hC : Convex ℝ C)
    (hc : ∀ k s a, ConcaveOn ℝ C (fun x ↦ c k x s a)) :
    ConcaveOn ℝ C (fun x ↦ P.designCost ⬝ᵥ x + ∑ k, P.scenarioProb k *
      (P.initDist k ⬝ᵥ ProbabilityTheory.mdpOptimalValue (P.transition k) (c k x)
        (P.discount k))) := by
  refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, dotProduct_add, dotProduct_smul]
  have hrec : ∀ k : K,
      a * (P.scenarioProb k *
          (P.initDist k ⬝ᵥ ProbabilityTheory.mdpOptimalValue (P.transition k) (c k x)
            (P.discount k))) +
        b * (P.scenarioProb k *
          (P.initDist k ⬝ᵥ ProbabilityTheory.mdpOptimalValue (P.transition k) (c k y)
            (P.discount k))) ≤
      P.scenarioProb k *
        (P.initDist k ⬝ᵥ ProbabilityTheory.mdpOptimalValue (P.transition k)
          (c k (a • x + b • y)) (P.discount k)) := fun k ↦ by
    have hconc := (concaveOn_general_recourse hP k (c k) hC (hc k)).2 hx hy ha hb hab
    simp only [smul_eq_mul] at hconc
    calc
      a * (P.scenarioProb k * _) + b * (P.scenarioProb k * _)
          = P.scenarioProb k * (a * _ + b * _) := by ring
      _ ≤ P.scenarioProb k * _ := mul_le_mul_of_nonneg_left hconc (hP.scenarioProb_nonneg k)
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset K)) ↦ hrec k
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  nlinarith

end GeneralConcavity

/-! ### 5. Concrete Non-Convexity Witness -/

section Witnesses

/-- Concrete non-convexity witness on a well-formed `MdpDesignProgram` (`Fin 1` design variable,
`Fin 1` scenario, `Fin 1` state, `Fin 2` actions): `P.optValue 0 x 0 = -2 * |x 0|`, which fails
convexity on `ℝ`. -/
theorem exists_wellFormed_not_convexOn_optValue :
    ∃ (P : MdpDesignProgram (Fin 1) (Fin 1) (Fin 1) (fun _ ↦ Fin 1) (fun _ ↦ Fin 2)),
      P.WellFormed ∧
        (∀ x : Fin 1 → ℝ, P.optValue 0 x 0 = -2 * |x 0|) ∧
        ¬ ConvexOn ℝ Set.univ (fun x : Fin 1 → ℝ ↦ P.optValue 0 x 0) := by
  let P : MdpDesignProgram (Fin 1) (Fin 1) (Fin 1) (fun _ ↦ Fin 1) (fun _ ↦ Fin 2) :=
    { designCost := fun _ ↦ 0
      constraintMat := 0
      constraintRhs := 0
      feasibleSet := Set.univ
      intIndices := ∅
      scenarioProb := fun _ ↦ 1
      transition := fun _ _ _ _ ↦ 1
      costCoeff := fun _ _ a _ ↦ if a = 0 then 1 else -1
      costConst := fun _ _ _ ↦ 0
      discount := fun _ ↦ 1 / 2
      initDist := fun _ _ ↦ 1 }
  have hBase := ProbabilityTheory.not_convexOn_mdpOptimalValue_fin_one_fin_two
  rcases hBase with ⟨_, hbase_val, _⟩
  have hwf : P.WellFormed :=
    { feasible_subset_mixedInt := by rw [mixedIntPoints_empty]
      scenarioProb_pos := fun _ ↦ zero_lt_one
      sum_scenarioProb_eq_one := by simp [P]
      discount_pos := fun _ ↦ by norm_num [P]
      discount_lt_one := fun _ ↦ by norm_num [P]
      transition_kernel := fun k ↦ by
        rw [ProbabilityTheory.isMDPTransitionKernel_iff]
        intro a
        exact ⟨fun _ _ ↦ zero_le_one, fun _ ↦ by simp [P]⟩
      initDist_nonneg := fun _ _ ↦ zero_le_one
      sum_initDist_eq_one := fun _ ↦ by simp [P] }
  have hval : ∀ x : Fin 1 → ℝ, P.optValue 0 x 0 = -2 * |x 0| := fun x ↦ by
    have hcost : (fun s a ↦ P.immediateCost 0 s a x) =
        fun s a ↦ (if a = (0 : Fin 2) then AffineMap.id ℝ ℝ else -AffineMap.id ℝ ℝ) (x 0) := by
      ext s a
      fin_cases a <;> simp [P, MdpDesignProgram.immediateCost_apply, dotProduct]
    have ht : P.transition 0 = fun _ _ _ ↦ (1 : ℝ) := rfl
    have hd : P.discount 0 = (1 / 2 : ℝ) := rfl
    rw [MdpDesignProgram.optValue_def, ht, hd, hcost]
    exact hbase_val (x 0)
  refine ⟨P, hwf, hval, fun hconv ↦ ?_⟩
  have hineq := hconv.2 (Set.mem_univ (fun _ : Fin 1 ↦ (-1 : ℝ)))
    (Set.mem_univ (fun _ : Fin 1 ↦ (1 : ℝ)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ (-1 : ℝ)) +
      (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ (1 : ℝ)) = 0 := by
    ext i
    simp
  rw [hmid] at hineq
  simp only [smul_eq_mul, hval] at hineq
  norm_num at hineq

/-- Concrete non-convexity witness on a well-formed `MdpDesignProgram` (`Fin 1` design variable,
`Fin 1` scenario, `Fin 1` state, `Fin 2` actions): `P.designObjective x = -2 * |x 0|`, which fails
convexity on `ℝ`. -/
theorem exists_wellFormed_not_convexOn_designObjective :
    ∃ (P : MdpDesignProgram (Fin 1) (Fin 1) (Fin 1) (fun _ ↦ Fin 1) (fun _ ↦ Fin 2)),
      P.WellFormed ∧
        (∀ x : Fin 1 → ℝ, P.designObjective x = -2 * |x 0|) ∧
        ¬ ConvexOn ℝ Set.univ P.designObjective := by
  let P : MdpDesignProgram (Fin 1) (Fin 1) (Fin 1) (fun _ ↦ Fin 1) (fun _ ↦ Fin 2) :=
    { designCost := fun _ ↦ 0
      constraintMat := 0
      constraintRhs := 0
      feasibleSet := Set.univ
      intIndices := ∅
      scenarioProb := fun _ ↦ 1
      transition := fun _ _ _ _ ↦ 1
      costCoeff := fun _ _ a _ ↦ if a = 0 then 1 else -1
      costConst := fun _ _ _ ↦ 0
      discount := fun _ ↦ 1 / 2
      initDist := fun _ _ ↦ 1 }
  have hBase := ProbabilityTheory.not_convexOn_mdpOptimalValue_fin_one_fin_two
  rcases hBase with ⟨_, hbase_val, _⟩
  have hwf : P.WellFormed :=
    { feasible_subset_mixedInt := by rw [mixedIntPoints_empty]
      scenarioProb_pos := fun _ ↦ zero_lt_one
      sum_scenarioProb_eq_one := by simp [P]
      discount_pos := fun _ ↦ by norm_num [P]
      discount_lt_one := fun _ ↦ by norm_num [P]
      transition_kernel := fun k ↦ by
        rw [ProbabilityTheory.isMDPTransitionKernel_iff]
        intro a
        exact ⟨fun _ _ ↦ zero_le_one, fun _ ↦ by simp [P]⟩
      initDist_nonneg := fun _ _ ↦ zero_le_one
      sum_initDist_eq_one := fun _ ↦ by simp [P] }
  have hval : ∀ x : Fin 1 → ℝ, P.optValue 0 x 0 = -2 * |x 0| := fun x ↦ by
    have hcost : (fun s a ↦ P.immediateCost 0 s a x) =
        fun s a ↦ (if a = (0 : Fin 2) then AffineMap.id ℝ ℝ else -AffineMap.id ℝ ℝ) (x 0) := by
      ext s a
      fin_cases a <;> simp [P, MdpDesignProgram.immediateCost_apply, dotProduct]
    have ht : P.transition 0 = fun _ _ _ ↦ (1 : ℝ) := rfl
    have hd : P.discount 0 = (1 / 2 : ℝ) := rfl
    rw [MdpDesignProgram.optValue_def, ht, hd, hcost]
    exact hbase_val (x 0)
  have hobj : ∀ x : Fin 1 → ℝ, P.designObjective x = -2 * |x 0| := fun x ↦ by
    rw [MdpDesignProgram.designObjective_apply]
    have h0 : P.designCost ⬝ᵥ x = 0 := by simp [P, dotProduct]
    have h1 : (∑ k : Fin 1, P.scenarioProb k * (P.initDist k ⬝ᵥ P.optValue k x)) =
        P.optValue 0 x 0 := by
      simp [dotProduct, show P.scenarioProb 0 = 1 from rfl, show P.initDist 0 0 = 1 from rfl]
    rw [h0, h1, zero_add, hval x]
  refine ⟨P, hwf, hobj, fun hconv ↦ ?_⟩
  have hineq := hconv.2 (Set.mem_univ (fun _ : Fin 1 ↦ (-1 : ℝ)))
    (Set.mem_univ (fun _ : Fin 1 ↦ (1 : ℝ)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ (-1 : ℝ)) +
      (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ (1 : ℝ)) = 0 := by
    ext i
    simp
  rw [hmid] at hineq
  simp only [smul_eq_mul, hobj] at hineq
  norm_num at hineq

end Witnesses

end Papers.arxiv_2304_03765
