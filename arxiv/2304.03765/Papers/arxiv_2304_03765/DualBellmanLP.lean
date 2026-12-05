module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Brown, Saumya Sinha, Andrew Schaefer,
   "Markov Decision Process Design: A Framework for Integrating Strategic and Operational
   Decisions", arXiv:2304.03765 (v1), https://arxiv.org/abs/2304.03765v1. Original paper
   copyright (c) 2023 Seth Brown, Saumya Sinha, and Andrew J. Schaefer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03765.DesignModel

/-!
# MDP Design: Dual Bellman LP, Occupancy Bounds, and Value Bounds

Formalization of the dual Bellman linear program (`\eqref{eqn:LPdual}`) and the state-dependent
Big-$M$ upper bounds `M_{s,k}` and `M'_{s,k}` in Section 2.2 of Seth Brown, Saumya Sinha, and
Andrew Schaefer, *Markov Decision Process Design: A Framework for Integrating Strategic and
Operational Decisions* (`arXiv:2304.03765v1`, `main-notemplate.tex`),
built on `Papers.arxiv_2304_03765.DesignModel`:

1. **Dual Bellman LP (`\eqref{eqn:LPdual}`)**:
   - `MdpDesignProgram.dualLPObj`, `MdpDesignProgram.dualLPObj_def`,
     `MdpDesignProgram.dualLPObj_apply`, `MdpDesignProgram.dualLPObj_eq_sum_immediateCost`,
     `MdpDesignProgram.dualLP_weak_duality`, `MdpDesignProgram.dualLP_complementary_slackness_iff`,
     `MdpDesignProgram.dualLPOptimalFlow`, `MdpDesignProgram.dualLPOptimalFlow_def`,
     `MdpDesignProgram.dualLPOptimalFlow_apply_of_ne`,
     `MdpDesignProgram.optValue_isLeast_dualLP_weighted`,
     `MdpDesignProgram.dualLP_strong_duality_weighted`, `MdpDesignProgram.dualLP_strong_duality`,
     `MdpDesignProgram.isDualMdpLPFeasible_dualLPOptimalFlow`, and
     `MdpDesignProgram.dualLPObj_dualLPOptimalFlow`.
2. **Occupancy Flow Bounds and `M_{s,k}` (Section 2.2, line 353)**:
   - `MdpDesignProgram.stateMaxVisitBound`, `MdpDesignProgram.stateMaxVisitBound_def`,
     `MdpDesignProgram.stateMaxVisitBound_apply`,
     `MdpDesignProgram.IsDualMdpLPFeasible.one_sub_mul_sum_eq_scenarioProb`,
     `MdpDesignProgram.IsDualMdpLPFeasible.le_scenarioProb_div_one_sub`,
     `MdpDesignProgram.IsDualMdpLPFeasible.le_one_div_one_sub`,
     `MdpDesignProgram.bddAbove_image_sum_dualMdpLPFeasible`,
     `MdpDesignProgram.nonempty_image_sum_dualMdpLPFeasible`,
     `MdpDesignProgram.sum_le_stateMaxVisitBound`,
     `MdpDesignProgram.IsDualMdpLPFeasible.le_stateMaxVisitBound`,
     `MdpDesignProgram.stateMaxVisitBound_nonneg`,
     `MdpDesignProgram.stateMaxVisitBound_le_scenarioProb_div_one_sub`,
     `MdpDesignProgram.stateMaxVisitBound_le_one_div_one_sub`,
     `MdpDesignProgram.unweightedStateMaxVisitBound`,
     `MdpDesignProgram.unweightedStateMaxVisitBound_def`,
     `MdpDesignProgram.unweightedStateMaxVisitBound_apply`,
     `MdpDesignProgram.stateMaxVisitBound_eq_scenarioProb_mul_unweighted`,
     `MdpDesignProgram.unweightedStateMaxVisitBound_nonneg`,
     `MdpDesignProgram.stateMaxVisitBound_le_unweighted`,
     `MdpDesignProgram.unweightedStateMaxVisitBound_le_one_div_one_sub`, and
     `MdpDesignProgram.IsDualMdpLPFeasible.le_unweightedStateMaxVisitBound`.
3. **Value Bounds, Bellman Slack Bounds, and `M'_{s,k}` (Section 2.2, line 353)**:
   - `MdpDesignProgram.stateMaxOutcomeBound`, `MdpDesignProgram.stateMaxOutcomeBound_def`,
     `MdpDesignProgram.stateMaxOutcomeBound_apply`, `MdpDesignProgram.stateMinOutcomeBound`,
     `MdpDesignProgram.stateMinOutcomeBound_def`, `MdpDesignProgram.stateMinOutcomeBound_apply`,
     `MdpDesignProgram.policyValue_le_div_one_sub`,
     `MdpDesignProgram.bddAbove_image_policyValue_of_costBounds`,
     `MdpDesignProgram.stateMaxOutcomeBound_le_div_one_sub`,
     `MdpDesignProgram.policyValue_ge_div_one_sub`,
     `MdpDesignProgram.bddBelow_image_policyValue_of_costBounds`,
     `MdpDesignProgram.div_one_sub_le_stateMinOutcomeBound`,
     `MdpDesignProgram.stateMinOutcomeBound_nonneg_of_cost_nonneg`,
     `MdpDesignProgram.div_one_sub_le_optValue`, `MdpDesignProgram.optValue_nonneg_of_cost_nonneg`,
     `MdpDesignProgram.optValue_le_div_one_sub`,
     `MdpDesignProgram.bellmanSlack_optValue_le_of_costBounds`,
     `MdpDesignProgram.bellmanSlack_optValue_le_stateMaxOutcomeBound_of_nonneg`,
     `MdpDesignProgram.bellmanSlack_optValue_le_stateMaxOutcomeBound_sub_stateMinOutcomeBound`,
     and `MdpDesignProgram.bellmanSlack_optValue_le_stateMaxOutcomeBound_of_nonneg_of_bddAbove`.

## Main declarations

- `MdpDesignProgram.dualLPObj`, `MdpDesignProgram.dualLPObj_def`,
  `MdpDesignProgram.dualLPObj_apply`, `MdpDesignProgram.dualLPObj_eq_sum_immediateCost`,
  `MdpDesignProgram.dualLP_weak_duality`, `MdpDesignProgram.dualLP_complementary_slackness_iff`,
  `MdpDesignProgram.dualLPOptimalFlow`, `MdpDesignProgram.dualLPOptimalFlow_def`,
  `MdpDesignProgram.dualLPOptimalFlow_apply_of_ne`,
  `MdpDesignProgram.optValue_isLeast_dualLP_weighted`,
  `MdpDesignProgram.dualLP_strong_duality_weighted`, `MdpDesignProgram.dualLP_strong_duality`,
  `MdpDesignProgram.isDualMdpLPFeasible_dualLPOptimalFlow`,
  `MdpDesignProgram.dualLPObj_dualLPOptimalFlow`.
- `MdpDesignProgram.stateMaxVisitBound`, `MdpDesignProgram.stateMaxVisitBound_def`,
  `MdpDesignProgram.stateMaxVisitBound_apply`,
  `MdpDesignProgram.IsDualMdpLPFeasible.one_sub_mul_sum_eq_scenarioProb`,
  `MdpDesignProgram.IsDualMdpLPFeasible.le_scenarioProb_div_one_sub`,
  `MdpDesignProgram.IsDualMdpLPFeasible.le_one_div_one_sub`,
  `MdpDesignProgram.bddAbove_image_sum_dualMdpLPFeasible`,
  `MdpDesignProgram.nonempty_image_sum_dualMdpLPFeasible`,
  `MdpDesignProgram.sum_le_stateMaxVisitBound`,
  `MdpDesignProgram.IsDualMdpLPFeasible.le_stateMaxVisitBound`,
  `MdpDesignProgram.stateMaxVisitBound_nonneg`,
  `MdpDesignProgram.stateMaxVisitBound_le_scenarioProb_div_one_sub`,
  `MdpDesignProgram.stateMaxVisitBound_le_one_div_one_sub`,
  `MdpDesignProgram.unweightedStateMaxVisitBound`,
  `MdpDesignProgram.unweightedStateMaxVisitBound_def`,
  `MdpDesignProgram.unweightedStateMaxVisitBound_apply`,
  `MdpDesignProgram.stateMaxVisitBound_eq_scenarioProb_mul_unweighted`,
  `MdpDesignProgram.unweightedStateMaxVisitBound_nonneg`,
  `MdpDesignProgram.stateMaxVisitBound_le_unweighted`,
  `MdpDesignProgram.unweightedStateMaxVisitBound_le_one_div_one_sub`,
  `MdpDesignProgram.IsDualMdpLPFeasible.le_unweightedStateMaxVisitBound`.
- `MdpDesignProgram.stateMaxOutcomeBound`, `MdpDesignProgram.stateMaxOutcomeBound_def`,
  `MdpDesignProgram.stateMaxOutcomeBound_apply`, `MdpDesignProgram.stateMinOutcomeBound`,
  `MdpDesignProgram.stateMinOutcomeBound_def`, `MdpDesignProgram.stateMinOutcomeBound_apply`,
  `MdpDesignProgram.policyValue_le_div_one_sub`,
  `MdpDesignProgram.bddAbove_image_policyValue_of_costBounds`,
  `MdpDesignProgram.stateMaxOutcomeBound_le_div_one_sub`,
  `MdpDesignProgram.policyValue_ge_div_one_sub`,
  `MdpDesignProgram.bddBelow_image_policyValue_of_costBounds`,
  `MdpDesignProgram.div_one_sub_le_stateMinOutcomeBound`,
  `MdpDesignProgram.stateMinOutcomeBound_nonneg_of_cost_nonneg`,
  `MdpDesignProgram.div_one_sub_le_optValue`, `MdpDesignProgram.optValue_nonneg_of_cost_nonneg`,
  `MdpDesignProgram.optValue_le_div_one_sub`,
  `MdpDesignProgram.bellmanSlack_optValue_le_of_costBounds`,
  `MdpDesignProgram.bellmanSlack_optValue_le_stateMaxOutcomeBound_of_nonneg`,
  `MdpDesignProgram.bellmanSlack_optValue_le_stateMaxOutcomeBound_sub_stateMinOutcomeBound`,
  `MdpDesignProgram.bellmanSlack_optValue_le_stateMaxOutcomeBound_of_nonneg_of_bddAbove`.

## Source correspondence

- `main-notemplate.tex`:
  - Section 2.2, `\eqref{eqn:LPdual}` (lines 264–273): `dualLPObj`–`dualLPOptimalFlow`.
  - Section 2.2, Big-$M$ bounds `M_{s,k}` and `M'_{s,k}` (line 353):
    `stateMaxVisitBound`–`IsDualMdpLPFeasible.le_unweightedStateMaxVisitBound`,
    `stateMaxOutcomeBound`–`bellmanSlack_optValue_le_stateMaxOutcomeBound_of_nonneg_of_bddAbove`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03765

open Finset Matrix
open scoped BigOperators

namespace MdpDesignProgram

/-! ### 1. Dual of Bellman LP and Occupancy Flow Bounds -/

section DualBellmanLP

variable {M N K : Type*} {S A : K → Type*}

section DualObjectives

variable [Fintype N]

/-- Objective `∑ s, ∑ a, γ (s, a) * P.immediateCost k s a x` of the dual Bellman LP. -/
def dualLPObj (P : MdpDesignProgram M N K S A) (k : K) [Fintype (S k)] [Fintype (A k)]
    (x : N → ℝ) (γ : S k × A k → ℝ) : ℝ :=
  ∑ s, ∑ a, γ (s, a) * P.immediateCost k s a x

/-- Definitional formula for `dualLPObj`. -/
lemma dualLPObj_def (P : MdpDesignProgram M N K S A) (k : K) [Fintype (S k)] [Fintype (A k)]
    (x : N → ℝ) :
    P.dualLPObj k x = fun γ ↦ ∑ s, ∑ a, γ (s, a) * P.immediateCost k s a x := by rfl

/-- Pointwise evaluation of `dualLPObj`. -/
@[simp, grind =]
lemma dualLPObj_apply (P : MdpDesignProgram M N K S A) (k : K) [Fintype (S k)] [Fintype (A k)]
    (x : N → ℝ) (γ : S k × A k → ℝ) :
    P.dualLPObj k x γ = ∑ s, ∑ a, γ (s, a) * (P.costCoeff k s a ⬝ᵥ x + P.costConst k s a) := by
  simp only [dualLPObj_def, immediateCost_apply]

/-- Expression of `dualLPObj` in terms of `immediateCost`. -/
lemma dualLPObj_eq_sum_immediateCost (P : MdpDesignProgram M N K S A) (k : K) [Fintype (S k)]
    [Fintype (A k)] (x : N → ℝ) (γ : S k × A k → ℝ) :
    P.dualLPObj k x γ = ∑ s, ∑ a, γ (s, a) * P.immediateCost k s a x := by rfl

/-- Weak duality between the primal Bellman LP and dual occupancy-flow LP in scenario `k`. -/
theorem dualLP_weak_duality {P : MdpDesignProgram M N K S A} {k : K} [Fintype (S k)]
    [Fintype (A k)] {x : N → ℝ} {w v : S k → ℝ} {γ : S k × A k → ℝ}
    (hv : P.IsBellmanLPFeasible k x v) (hγ : P.IsDualMdpLPFeasible k w γ) :
    ∑ s, w s * v s ≤ P.dualLPObj k x γ :=
  ProbabilityTheory.mdp_cost_weak_duality ((isBellmanLPFeasible_iff_isMdpSubharmonic P k x v).mp hv)
    ((isDualMdpLPFeasible_iff_isMdpCostOccupancyFlow P k w γ).mp hγ)

/-- Complementary slackness characterization for primal and dual Bellman LP feasibility. -/
theorem dualLP_complementary_slackness_iff {P : MdpDesignProgram M N K S A} {k : K}
    [Fintype (S k)] [Fintype (A k)] {x : N → ℝ} {w v : S k → ℝ} {γ : S k × A k → ℝ}
    (hv : P.IsBellmanLPFeasible k x v) (hγ : P.IsDualMdpLPFeasible k w γ) :
    ∑ s, w s * v s = P.dualLPObj k x γ ↔ ∀ s a, 0 < γ (s, a) →
      v s = P.immediateCost k s a x + P.discount k * ∑ s', P.transition k s a s' * v s' :=
  ProbabilityTheory.mdp_cost_complementary_slackness_iff
    ((isBellmanLPFeasible_iff_isMdpSubharmonic P k x v).mp hv)
    ((isDualMdpLPFeasible_iff_isMdpCostOccupancyFlow P k w γ).mp hγ)

/-- Canonical optimal dual occupancy flow induced by `ProbabilityTheory.mdpGreedyRule` and
scenario-weighted initial distribution `fun s ↦ P.scenarioProb k * P.initDist k s`. -/
noncomputable def dualLPOptimalFlow (P : MdpDesignProgram M N K S A) (k : K) [Fintype (S k)]
    [Fintype (A k)] [Nonempty (A k)] (x : N → ℝ) : S k × A k → ℝ := by
  classical
  exact ProbabilityTheory.mdpCostOccupancyFlow (P.transition k) (P.discount k)
    (fun s ↦ P.scenarioProb k * P.initDist k s)
    (ProbabilityTheory.mdpGreedyRule (P.transition k) (fun s a ↦ P.immediateCost k s a x)
      (P.discount k))

/-- Definitional formula for `dualLPOptimalFlow`. -/
lemma dualLPOptimalFlow_def (P : MdpDesignProgram M N K S A) (k : K) [Fintype (S k)]
    [Fintype (A k)] [Nonempty (A k)] (x : N → ℝ) :
    P.dualLPOptimalFlow k x = by
      classical
      exact ProbabilityTheory.mdpCostOccupancyFlow (P.transition k) (P.discount k)
        (fun s ↦ P.scenarioProb k * P.initDist k s) (ProbabilityTheory.mdpGreedyRule
          (P.transition k) (fun s a ↦ P.immediateCost k s a x) (P.discount k)) := by rfl

/-- Vanishing of `dualLPOptimalFlow` away from the greedy action at state `s`. -/
lemma dualLPOptimalFlow_apply_of_ne (P : MdpDesignProgram M N K S A) (k : K) [Fintype (S k)]
    [Fintype (A k)] [Nonempty (A k)] (x : N → ℝ) {s : S k} {a : A k}
    (ha : a ≠ ProbabilityTheory.mdpGreedyRule (P.transition k)
      (fun s' a' ↦ P.immediateCost k s' a' x) (P.discount k) s) :
    P.dualLPOptimalFlow k x (s, a) = 0 := by
  classical
  rw [dualLPOptimalFlow_def]
  exact ProbabilityTheory.mdpCostOccupancyFlow_apply_of_ne (P.transition k)
    (P.discount k) (fun s' ↦ P.scenarioProb k * P.initDist k s') _ ha

section WithWellFormedDual

variable [Fintype M] [Fintype K] [∀ k, Fintype (S k)]

/-- Dual LP attainment: for `w ≥ 0`, the minimum of `P.dualLPObj k x` over dual flows equals
`∑ s, w s * P.optValue k x s`. -/
theorem optValue_isLeast_dualLP_weighted {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) [Fintype (A k)] [Nonempty (A k)] (x : N → ℝ) {w : S k → ℝ} (hw : ∀ s, 0 ≤ w s) :
    IsLeast ((fun γ ↦ P.dualLPObj k x γ) '' {γ | P.IsDualMdpLPFeasible k w γ})
      (∑ s, w s * P.optValue k x s) := by
  rw [optValue_def, dualLPObj_def]; simp_rw [isDualMdpLPFeasible_def]
  exact ProbabilityTheory.isLeast_mdpCostOccupancyFlow_obj (hP.transition_kernel k)
    (fun s a ↦ P.immediateCost k s a x) (hP.discount_nonneg k) (hP.discount_lt_one k) hw

/-- Weighted strong LP duality for scenario `k`. -/
theorem dualLP_strong_duality_weighted [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) (k : K) (x : N → ℝ) {w : S k → ℝ}
    (hw : ∀ s, 0 ≤ w s) :
    IsGreatest ((fun v : S k → ℝ ↦ ∑ s, w s * v s) '' {v | P.IsBellmanLPFeasible k x v})
        (∑ s, w s * P.optValue k x s) ∧
      IsLeast ((fun γ ↦ P.dualLPObj k x γ) '' {γ | P.IsDualMdpLPFeasible k w γ})
        (∑ s, w s * P.optValue k x s) :=
  ⟨optValue_isGreatest_bellmanLP_weighted hP k x hw, optValue_isLeast_dualLP_weighted hP k x hw⟩

/-- Unweighted strong LP duality for `\eqref{eqn:LP}` and `\eqref{eqn:LPdual}` (`w = 1`). -/
theorem dualLP_strong_duality [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) (k : K) (x : N → ℝ) :
    IsGreatest (bellmanLPObj '' {v | P.IsBellmanLPFeasible k x v}) (bellmanLPObj (P.optValue k x)) ∧
      IsLeast ((fun γ ↦ P.dualLPObj k x γ) '' {γ | P.IsDualMdpLPFeasible k (fun _ ↦ 1) γ})
        (bellmanLPObj (P.optValue k x)) := by
  refine ⟨optValue_isGreatest_bellmanLP hP k x, ?_⟩
  have h := optValue_isLeast_dualLP_weighted hP k x (w := fun _ ↦ (1 : ℝ)) fun _ ↦ zero_le_one
  simp only [one_mul] at h; rwa [bellmanLPObj_apply]

/-- Feasibility of `P.dualLPOptimalFlow k x` for scenario-weighted initial demand `q_k α^k`. -/
theorem isDualMdpLPFeasible_dualLPOptimalFlow {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) [Fintype (A k)] [Nonempty (A k)] (x : N → ℝ) :
    P.IsDualMdpLPFeasible k (fun s ↦ P.scenarioProb k * P.initDist k s)
      (P.dualLPOptimalFlow k x) := by
  classical
  rw [isDualMdpLPFeasible_iff_isMdpCostOccupancyFlow, dualLPOptimalFlow_def]
  exact ProbabilityTheory.isMdpCostOccupancyFlow_mdpCostOccupancyFlow (hP.transition_kernel k)
    (hP.discount_nonneg k) (hP.discount_lt_one k)
    (fun s ↦ mul_nonneg (hP.scenarioProb_nonneg k) (hP.initDist_nonneg k s)) _

/-- Exact dual attainment `P.dualLPObj k x (P.dualLPOptimalFlow k x) = q_k * u^k(x)`. -/
theorem dualLPObj_dualLPOptimalFlow {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) (k : K)
    [Fintype (A k)] [Nonempty (A k)] (x : N → ℝ) :
    P.dualLPObj k x (P.dualLPOptimalFlow k x) = P.scenarioProb k * P.scenarioRecourse k x := by
  classical
  rw [dualLPObj_eq_sum_immediateCost, dualLPOptimalFlow_def,
    ProbabilityTheory.sum_mdpCostOccupancyFlow_mul_cost (hP.transition_kernel k)
      (fun s a ↦ P.immediateCost k s a x) (hP.discount_nonneg k) (hP.discount_lt_one k),
    ProbabilityTheory.mdpPolicyValue_mdpGreedyRule (hP.transition_kernel k)
      (fun s a ↦ P.immediateCost k s a x) (hP.discount_nonneg k) (hP.discount_lt_one k),
    scenarioRecourse_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [optValue_def, mul_assoc]

end WithWellFormedDual

end DualObjectives

section OccupancyBounds

/-- Maximum discounted occupancy visits `M_{s,k}` at state `s` in scenario `k`. -/
noncomputable def stateMaxVisitBound (P : MdpDesignProgram M N K S A) (k : K) [Fintype (S k)]
    [Fintype (A k)] (s : S k) : ℝ :=
  sSup ((fun γ : S k × A k → ℝ ↦ ∑ a, γ (s, a)) ''
    {γ | P.IsDualMdpLPFeasible k (fun s' ↦ P.scenarioProb k * P.initDist k s') γ})

/-- Definitional formula for `stateMaxVisitBound`. -/
lemma stateMaxVisitBound_def (P : MdpDesignProgram M N K S A) (k : K) [Fintype (S k)]
    [Fintype (A k)] :
    P.stateMaxVisitBound k = fun s ↦ sSup ((fun γ : S k × A k → ℝ ↦
      ∑ a, γ (s, a)) '' {γ | P.IsDualMdpLPFeasible k
        (fun s' ↦ P.scenarioProb k * P.initDist k s') γ}) := by rfl

/-- Pointwise evaluation of `stateMaxVisitBound`. -/
@[simp, grind =]
lemma stateMaxVisitBound_apply (P : MdpDesignProgram M N K S A) (k : K) [Fintype (S k)]
    [Fintype (A k)] (s : S k) :
    P.stateMaxVisitBound k s = sSup ((fun γ : S k × A k → ℝ ↦
      ∑ a, γ (s, a)) '' {γ | P.IsDualMdpLPFeasible k
        (fun s' ↦ P.scenarioProb k * P.initDist k s') γ}) := by rfl

section

variable [Fintype M] [Fintype N] [Fintype K] [∀ k, Fintype (S k)]

/-- Total occupancy mass `(1 - P.discount k) * ∑ s, ∑ a, γ (s, a) = P.scenarioProb k`. -/
theorem IsDualMdpLPFeasible.one_sub_mul_sum_eq_scenarioProb {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) {k : K} [Fintype (A k)] {γ : S k × A k → ℝ}
    (hγ : P.IsDualMdpLPFeasible k (fun s' ↦ P.scenarioProb k * P.initDist k s') γ) :
    (1 - P.discount k) * ∑ s, ∑ a, γ (s, a) = P.scenarioProb k := by
  have hmass := ((isDualMdpLPFeasible_iff_isMdpCostOccupancyFlow P k _ γ).mp hγ).one_sub_mul_sum_eq
    (hP.transition_kernel k)
  rwa [← Finset.mul_sum, hP.sum_initDist_eq_one k, mul_one] at hmass

private lemma sum_dualFlow_le_scenarioProb_div_one_sub {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) {k : K} [Fintype (A k)] {γ : S k × A k → ℝ}
    (hγ : P.IsDualMdpLPFeasible k (fun s' ↦ P.scenarioProb k * P.initDist k s') γ) (s : S k) :
    ∑ a, γ (s, a) ≤ P.scenarioProb k / (1 - P.discount k) := by
  have hflow := (isDualMdpLPFeasible_iff_isMdpCostOccupancyFlow P k _ γ).mp hγ
  have hsum : ∑ a, γ (s, a) ≤ ∑ s', ∑ a, γ (s', a) := Finset.single_le_sum
    (fun s' _ ↦ Finset.sum_nonneg fun a _ ↦ hflow.nonneg s' a) (Finset.mem_univ s)
  exact hsum.trans_eq (eq_div_of_mul_eq (sub_pos.mpr (hP.discount_lt_one k)).ne'
    ((mul_comm _ _).trans (hγ.one_sub_mul_sum_eq_scenarioProb hP)))

/-- Entrywise bound `γ (s, a) ≤ P.scenarioProb k / (1 - P.discount k)` for scenario dual flows. -/
theorem IsDualMdpLPFeasible.le_scenarioProb_div_one_sub {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) {k : K} [Fintype (A k)] {γ : S k × A k → ℝ}
    (hγ : P.IsDualMdpLPFeasible k (fun s' ↦ P.scenarioProb k * P.initDist k s') γ)
    (s : S k) (a : A k) : γ (s, a) ≤ P.scenarioProb k / (1 - P.discount k) := by
  have hle := ((isDualMdpLPFeasible_iff_isMdpCostOccupancyFlow P k _ γ).mp hγ).le_div_one_sub
    (hP.transition_kernel k) (hP.discount_lt_one k) s a
  rwa [← Finset.mul_sum, hP.sum_initDist_eq_one k, mul_one] at hle

/-- Uniform entrywise bound `γ (s, a) ≤ 1 / (1 - P.discount k)` for scenario dual flows. -/
theorem IsDualMdpLPFeasible.le_one_div_one_sub {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    {k : K} [Fintype (A k)] {γ : S k × A k → ℝ}
    (hγ : P.IsDualMdpLPFeasible k (fun s' ↦ P.scenarioProb k * P.initDist k s') γ)
    (s : S k) (a : A k) : γ (s, a) ≤ 1 / (1 - P.discount k) :=
  (hγ.le_scenarioProb_div_one_sub hP s a).trans
    (div_le_div_of_nonneg_right (hP.scenarioProb_le_one k) (sub_pos.mpr (hP.discount_lt_one k)).le)

/-- Boundedness above (`BddAbove`) of state-`s` occupancy visits over dual-feasible flows. -/
theorem bddAbove_image_sum_dualMdpLPFeasible {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (k : K) [Fintype (A k)] (s : S k) :
    BddAbove ((fun γ : S k × A k → ℝ ↦ ∑ a, γ (s, a)) ''
      {γ | P.IsDualMdpLPFeasible k (fun s' ↦ P.scenarioProb k * P.initDist k s') γ}) :=
  ⟨P.scenarioProb k / (1 - P.discount k), fun _ ⟨_, hγ, hEq⟩ ↦
    hEq ▸ sum_dualFlow_le_scenarioProb_div_one_sub hP (Set.mem_ofPred_eq.mp hγ) s⟩

/-- Nonemptiness of state-`s` occupancy visit sums when `A k` is nonempty. -/
theorem nonempty_image_sum_dualMdpLPFeasible {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (k : K) [Fintype (A k)] [Nonempty (A k)] (s : S k) :
    ((fun γ : S k × A k → ℝ ↦ ∑ a, γ (s, a)) ''
      {γ | P.IsDualMdpLPFeasible k (fun s' ↦ P.scenarioProb k * P.initDist k s') γ}).Nonempty :=
  ⟨_, P.dualLPOptimalFlow k 0, P.isDualMdpLPFeasible_dualLPOptimalFlow hP k 0, rfl⟩

/-- Every scenario-weighted dual-feasible flow satisfies `∑ a, γ (s, a) ≤ P.stateMaxVisitBound k s`.
-/
theorem sum_le_stateMaxVisitBound {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) {k : K}
    [Fintype (A k)] {γ : S k × A k → ℝ}
    (hγ : P.IsDualMdpLPFeasible k (fun s' ↦ P.scenarioProb k * P.initDist k s') γ) (s : S k) :
    ∑ a, γ (s, a) ≤ P.stateMaxVisitBound k s := by
  rw [stateMaxVisitBound_apply]
  exact le_csSup (bddAbove_image_sum_dualMdpLPFeasible hP k s) ⟨γ, hγ, rfl⟩

/-- Every entry `γ (s, a)` in a scenario dual flow is at most `P.stateMaxVisitBound k s`. -/
theorem IsDualMdpLPFeasible.le_stateMaxVisitBound {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) {k : K} [Fintype (A k)] {γ : S k × A k → ℝ}
    (hγ : P.IsDualMdpLPFeasible k (fun s' ↦ P.scenarioProb k * P.initDist k s') γ)
    (s : S k) (a : A k) : γ (s, a) ≤ P.stateMaxVisitBound k s :=
  (Finset.single_le_sum (fun a' _ ↦ ((isDualMdpLPFeasible_iff_isMdpCostOccupancyFlow P k _ γ).mp
    hγ).nonneg s a') (Finset.mem_univ a)).trans (sum_le_stateMaxVisitBound hP hγ s)

/-- `P.stateMaxVisitBound k s` is nonnegative when `P` is well-formed and `A k` is nonempty. -/
theorem stateMaxVisitBound_nonneg {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) (k : K)
    [Fintype (A k)] [Nonempty (A k)] (s : S k) : 0 ≤ P.stateMaxVisitBound k s :=
  (((isDualMdpLPFeasible_iff_isMdpCostOccupancyFlow P k _ _).mp
    (P.isDualMdpLPFeasible_dualLPOptimalFlow hP k 0)).nonneg s _).trans
    ((P.isDualMdpLPFeasible_dualLPOptimalFlow hP k 0).le_stateMaxVisitBound hP s
      (Classical.arbitrary (A k)))

/-- Upper bound `P.stateMaxVisitBound k s ≤ P.scenarioProb k / (1 - P.discount k)`. -/
theorem stateMaxVisitBound_le_scenarioProb_div_one_sub {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (k : K) [Fintype (A k)] [Nonempty (A k)] (s : S k) :
    P.stateMaxVisitBound k s ≤ P.scenarioProb k / (1 - P.discount k) := by
  rw [stateMaxVisitBound_apply]
  exact csSup_le (nonempty_image_sum_dualMdpLPFeasible hP k s) fun _ ⟨_, hγ, hEq⟩ ↦
    hEq ▸ sum_dualFlow_le_scenarioProb_div_one_sub hP (Set.mem_ofPred_eq.mp hγ) s

/-- Uniform upper bound `P.stateMaxVisitBound k s ≤ 1 / (1 - P.discount k)`. -/
theorem stateMaxVisitBound_le_one_div_one_sub {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) [Fintype (A k)] [Nonempty (A k)] (s : S k) :
    P.stateMaxVisitBound k s ≤ 1 / (1 - P.discount k) :=
  (stateMaxVisitBound_le_scenarioProb_div_one_sub hP k s).trans
    (div_le_div_of_nonneg_right (hP.scenarioProb_le_one k) (sub_pos.mpr (hP.discount_lt_one k)).le)

end

/-- Unweighted maximum discounted occupancy visits at state `s` in scenario `k` (with flow
demand `P.initDist k`). -/
noncomputable def unweightedStateMaxVisitBound (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] (s : S k) : ℝ :=
  sSup ((fun γ : S k × A k → ℝ ↦ ∑ a, γ (s, a)) ''
    {γ | P.IsDualMdpLPFeasible k (P.initDist k) γ})

/-- Definitional formula for `unweightedStateMaxVisitBound`. -/
lemma unweightedStateMaxVisitBound_def (P : MdpDesignProgram M N K S A) (k : K) [Fintype (S k)]
    [Fintype (A k)] :
    P.unweightedStateMaxVisitBound k = fun s ↦ sSup ((fun γ : S k × A k → ℝ ↦
      ∑ a, γ (s, a)) '' {γ | P.IsDualMdpLPFeasible k (P.initDist k) γ}) := by rfl

/-- Pointwise evaluation of `unweightedStateMaxVisitBound`. -/
@[simp, grind =]
lemma unweightedStateMaxVisitBound_apply (P : MdpDesignProgram M N K S A) (k : K) [Fintype (S k)]
    [Fintype (A k)] (s : S k) :
    P.unweightedStateMaxVisitBound k s = sSup ((fun γ : S k × A k → ℝ ↦
      ∑ a, γ (s, a)) '' {γ | P.IsDualMdpLPFeasible k (P.initDist k) γ}) := by rfl

section

variable [Fintype M] [Fintype N] [Fintype K] [∀ k, Fintype (S k)]

/-- Relationship `P.stateMaxVisitBound k s = P.scenarioProb k * P.unweightedStateMaxVisitBound k s`
between scenario-weighted and unweighted state visit bounds. -/
theorem stateMaxVisitBound_eq_scenarioProb_mul_unweighted {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (k : K) [Fintype (A k)] [Nonempty (A k)] (s : S k) :
    P.stateMaxVisitBound k s = P.scenarioProb k * P.unweightedStateMaxVisitBound k s := by
  rw [stateMaxVisitBound_apply, unweightedStateMaxVisitBound_apply]
  set S₁ : Set ℝ := (fun γ : S k × A k → ℝ ↦ ∑ a, γ (s, a)) ''
    {γ | P.IsDualMdpLPFeasible k (fun s' ↦ P.scenarioProb k * P.initDist k s') γ}
  set S₂ : Set ℝ := (fun γ : S k × A k → ℝ ↦ ∑ a, γ (s, a)) ''
    {γ | P.IsDualMdpLPFeasible k (P.initDist k) γ}
  have hq : 0 < P.scenarioProb k := hP.scenarioProb_pos k
  have himg : S₁ = (fun y ↦ P.scenarioProb k * y) '' S₂ := by
    ext y
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      have hγ' : P.IsDualMdpLPFeasible k (P.initDist k) ((P.scenarioProb k)⁻¹ • γ) := by
        rw [Set.mem_ofPred_eq, isDualMdpLPFeasible_iff_isMdpCostOccupancyFlow] at hγ
        rw [isDualMdpLPFeasible_iff_isMdpCostOccupancyFlow]
        have hsm := hγ.smul_inv_of_pos hq
        have hw : (P.scenarioProb k)⁻¹ • (fun s' ↦ P.scenarioProb k * P.initDist k s') =
            P.initDist k := by
          ext s'
          exact inv_mul_cancel_left₀ hq.ne' (P.initDist k s')
        rwa [hw] at hsm
      refine ⟨∑ a, ((P.scenarioProb k)⁻¹ • γ) (s, a), ⟨_, hγ', rfl⟩, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_inv_cancel_left₀ hq.ne']
    · rintro ⟨z, ⟨γ, hγ, rfl⟩, rfl⟩
      have hγ' : P.IsDualMdpLPFeasible k (fun s' ↦ P.scenarioProb k * P.initDist k s')
          (P.scenarioProb k • γ) := by
        rw [Set.mem_ofPred_eq, isDualMdpLPFeasible_iff_isMdpCostOccupancyFlow] at hγ
        rw [isDualMdpLPFeasible_iff_isMdpCostOccupancyFlow]
        exact hγ.smul hq.le
      refine ⟨P.scenarioProb k • γ, hγ', ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have hS₁_ne : S₁.Nonempty := nonempty_image_sum_dualMdpLPFeasible hP k s
  have hS₁_bdd : BddAbove S₁ := bddAbove_image_sum_dualMdpLPFeasible hP k s
  have hS₂_ne : S₂.Nonempty := by
    rw [himg] at hS₁_ne
    exact hS₁_ne.of_image
  have hS₂_bdd : BddAbove S₂ := by
    obtain ⟨b, hb⟩ := hS₁_bdd
    refine ⟨b / P.scenarioProb k, fun z hz ↦ (le_div_iff₀' hq).mpr (hb ?_)⟩
    rw [himg]
    exact ⟨z, hz, rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hS₁_ne fun y hy ↦ ?_
    rw [himg] at hy
    rcases hy with ⟨z, hz, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup hS₂_bdd hz) hq.le
  · refine (le_div_iff₀' hq).mp (csSup_le hS₂_ne fun z hz ↦ (le_div_iff₀' hq).mpr ?_)
    refine le_csSup hS₁_bdd ?_
    rw [himg]
    exact ⟨z, hz, rfl⟩

/-- `P.unweightedStateMaxVisitBound k s` is nonnegative when `P` is well-formed and `A k` is
nonempty. -/
theorem unweightedStateMaxVisitBound_nonneg {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) [Fintype (A k)] [Nonempty (A k)] (s : S k) :
    0 ≤ P.unweightedStateMaxVisitBound k s := by
  have h := stateMaxVisitBound_nonneg hP k s
  rw [stateMaxVisitBound_eq_scenarioProb_mul_unweighted hP k s] at h
  exact nonneg_of_mul_nonneg_right h (hP.scenarioProb_pos k)

/-- Scenario-weighted state visit bound is at most the unweighted state visit bound:
`P.stateMaxVisitBound k s ≤ P.unweightedStateMaxVisitBound k s`. -/
theorem stateMaxVisitBound_le_unweighted {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) [Fintype (A k)] [Nonempty (A k)] (s : S k) :
    P.stateMaxVisitBound k s ≤ P.unweightedStateMaxVisitBound k s := by
  rw [stateMaxVisitBound_eq_scenarioProb_mul_unweighted hP k s]
  exact mul_le_of_le_one_left (unweightedStateMaxVisitBound_nonneg hP k s)
    (hP.scenarioProb_le_one k)

/-- Uniform upper bound `P.unweightedStateMaxVisitBound k s ≤ 1 / (1 - P.discount k)`. -/
theorem unweightedStateMaxVisitBound_le_one_div_one_sub {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (k : K) [Fintype (A k)] [Nonempty (A k)] (s : S k) :
    P.unweightedStateMaxVisitBound k s ≤ 1 / (1 - P.discount k) := by
  have h := stateMaxVisitBound_le_scenarioProb_div_one_sub hP k s
  rw [stateMaxVisitBound_eq_scenarioProb_mul_unweighted hP k s,
    div_eq_mul_one_div (P.scenarioProb k)] at h
  exact le_of_mul_le_mul_left h (hP.scenarioProb_pos k)

/-- Every entry `γ (s, a)` in a scenario dual flow is at most
`P.unweightedStateMaxVisitBound k s`. -/
theorem IsDualMdpLPFeasible.le_unweightedStateMaxVisitBound {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) {k : K} [Fintype (A k)] [Nonempty (A k)] {γ : S k × A k → ℝ}
    (hγ : P.IsDualMdpLPFeasible k (fun s' ↦ P.scenarioProb k * P.initDist k s') γ)
    (s : S k) (a : A k) : γ (s, a) ≤ P.unweightedStateMaxVisitBound k s :=
  (hγ.le_stateMaxVisitBound hP s a).trans (stateMaxVisitBound_le_unweighted hP k s)

end

end OccupancyBounds

end DualBellmanLP

/-! ### 2. Value Bounds, Bellman Slack Bounds, and Maximum Outcome Bound `M'_{s,k}` -/

section ValueAndOutcomeBounds

variable {M N K : Type*} {S A : K → Type*}

/-- Most costly possible discounted outcome `M'_{s,k}` starting in state `s` in scenario `k`
over all feasible design decisions `x` and stationary deterministic policies `d`. -/
noncomputable def stateMaxOutcomeBound [Fintype N] (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] (s : S k) : ℝ :=
  sSup ((fun p : (N → ℝ) × (S k → A k) ↦ P.policyValue k p.2 p.1 s) ''
    (P.designFeasibleSet ×ˢ Set.univ))

/-- Definitional formula for `stateMaxOutcomeBound`. -/
lemma stateMaxOutcomeBound_def [Fintype N] (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] :
    P.stateMaxOutcomeBound k = fun s ↦
      sSup ((fun p : (N → ℝ) × (S k → A k) ↦ P.policyValue k p.2 p.1 s) ''
        (P.designFeasibleSet ×ˢ Set.univ)) := by rfl

/-- Pointwise evaluation of `stateMaxOutcomeBound` at state `s`. -/
@[simp, grind =]
lemma stateMaxOutcomeBound_apply [Fintype N] (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] (s : S k) :
    P.stateMaxOutcomeBound k s =
      sSup ((fun p : (N → ℝ) × (S k → A k) ↦ P.policyValue k p.2 p.1 s) ''
        (P.designFeasibleSet ×ˢ Set.univ)) := by rfl

/-- Least costly possible discounted outcome starting in state `s` in scenario `k` over all
feasible design decisions `x` and stationary deterministic policies `d`. -/
noncomputable def stateMinOutcomeBound [Fintype N] (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] (s : S k) : ℝ :=
  sInf ((fun p : (N → ℝ) × (S k → A k) ↦ P.policyValue k p.2 p.1 s) ''
    (P.designFeasibleSet ×ˢ Set.univ))

/-- Definitional formula for `stateMinOutcomeBound`. -/
lemma stateMinOutcomeBound_def [Fintype N] (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] :
    P.stateMinOutcomeBound k = fun s ↦
      sInf ((fun p : (N → ℝ) × (S k → A k) ↦ P.policyValue k p.2 p.1 s) ''
        (P.designFeasibleSet ×ˢ Set.univ)) := by rfl

/-- Pointwise evaluation of `stateMinOutcomeBound` at state `s`. -/
@[simp, grind =]
lemma stateMinOutcomeBound_apply [Fintype N] (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] (s : S k) :
    P.stateMinOutcomeBound k s =
      sInf ((fun p : (N → ℝ) × (S k → A k) ↦ P.policyValue k p.2 p.1 s) ''
        (P.designFeasibleSet ×ˢ Set.univ)) := by rfl

private lemma mdpPolicyValue_neg {S' A' : Type*} [Fintype S'] [Fintype A']
    {P : S' → A' → S' → ℝ} (hP : ProbabilityTheory.IsMDPTransitionKernel P) (c : S' → A' → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : Matrix S' A' ℝ}
    (hπ : ProbabilityTheory.IsStochasticMatrix π) :
    ProbabilityTheory.mdpPolicyValue P (fun s a ↦ -c s a) γ π =
      fun s ↦ -ProbabilityTheory.mdpPolicyValue P c γ π s := by
  symm
  refine ProbabilityTheory.eq_mdpPolicyValue_of_fixedPt hP (fun s a ↦ -c s a) hγ₀ hγ₁ hπ ?_
  ext s
  have hfp := congr_fun (ProbabilityTheory.mdpPolicyBellmanOp_mdpPolicyValue hP c hγ₀ hγ₁ hπ) s
  simp only [ProbabilityTheory.mdpPolicyBellmanOp_apply,
    ProbabilityTheory.mdpPolicyCost_apply] at hfp ⊢
  simp only [neg_mul, Finset.sum_neg_distrib, mul_neg]
  linarith

private lemma mdpPolicyValue_deterministic_le_div_one_sub {S' A' : Type*} [Fintype S']
    [Fintype A'] [Nonempty S'] {P : S' → A' → S' → ℝ}
    (hP : ProbabilityTheory.IsMDPTransitionKernel P) (c : S' → A' → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (d : S' → A') {cMax : ℝ} (hc : ∀ s' a', c s' a' ≤ cMax) (s : S') :
    ProbabilityTheory.mdpPolicyValue P c γ (ProbabilityTheory.deterministicPolicyMatrix d) s ≤
      cMax / (1 - γ) := by
  obtain ⟨sMax, _, hsMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (ProbabilityTheory.mdpPolicyValue P c γ (ProbabilityTheory.deterministicPolicyMatrix d))
  have hmax : ∀ s',
      ProbabilityTheory.mdpPolicyValue P c γ (ProbabilityTheory.deterministicPolicyMatrix d) s' ≤
      ProbabilityTheory.mdpPolicyValue P c γ (ProbabilityTheory.deterministicPolicyMatrix d)
        sMax :=
    fun s' ↦ (Finset.le_sup' _ (Finset.mem_univ s')).trans_eq hsMax
  have hfp := congr_fun (ProbabilityTheory.mdpPolicyBellmanOp_mdpPolicyValue hP c hγ₀ hγ₁
    (ProbabilityTheory.isStochasticMatrix_deterministicPolicyMatrix d)) sMax
  simp only [ProbabilityTheory.mdpPolicyBellmanOp_apply,
    ProbabilityTheory.mdpPolicyCost_deterministicPolicyMatrix,
    ProbabilityTheory.mdpPolicyTransitionMatrix_deterministicPolicyMatrix] at hfp
  have hsum : ∑ s', P sMax (d sMax) s' *
      ProbabilityTheory.mdpPolicyValue P c γ (ProbabilityTheory.deterministicPolicyMatrix d) s' ≤
      ProbabilityTheory.mdpPolicyValue P c γ (ProbabilityTheory.deterministicPolicyMatrix d)
        sMax :=
    (Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hmax s')
      (hP.nonneg sMax (d sMax) s')).trans_eq
      (by rw [← Finset.sum_mul, hP.sum_eq_one sMax (d sMax), one_mul])
  have h1 := mul_le_mul_of_nonneg_left hsum hγ₀
  exact (hmax s).trans ((le_div_iff₀ (sub_pos.mpr hγ₁)).mpr (by linarith [hc sMax (d sMax)]))

variable [Fintype M] [Fintype N] [Fintype K] [∀ k, Fintype (S k)]

/-- Upper policy-value bound `P.policyValue k d x s ≤ cMax / (1 - λ_k)` from `cost ≤ cMax`. -/
theorem policyValue_le_div_one_sub {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) (k : K)
    [Fintype (A k)] (d : S k → A k) {x : N → ℝ} {cMax : ℝ}
    (hc : ∀ s' a', P.immediateCost k s' a' x ≤ cMax) (s : S k) :
    P.policyValue k d x s ≤ cMax / (1 - P.discount k) := by
  obtain ⟨sMax, _, hsMax⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr (hP.nonempty_states k)) (P.policyValue k d x)
  have hmax : ∀ s', P.policyValue k d x s' ≤ P.policyValue k d x sMax :=
    fun s' ↦ (Finset.le_sup' (P.policyValue k d x) (Finset.mem_univ s')).trans_eq hsMax
  have hfp := congr_fun (ProbabilityTheory.mdpPolicyBellmanOp_mdpPolicyValue
    (hP.transition_kernel k) (fun s' a' ↦ P.immediateCost k s' a' x)
    (hP.discount_nonneg k) (hP.discount_lt_one k)
    (ProbabilityTheory.isStochasticMatrix_deterministicPolicyMatrix d)) sMax
  simp only [ProbabilityTheory.mdpPolicyBellmanOp_apply,
    ProbabilityTheory.mdpPolicyCost_deterministicPolicyMatrix,
    ProbabilityTheory.mdpPolicyTransitionMatrix_deterministicPolicyMatrix,
    ← policyValue_def] at hfp
  have hsum : ∑ s', P.transition k sMax (d sMax) s' * P.policyValue k d x s' ≤
      P.policyValue k d x sMax :=
    (Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hmax s')
      ((hP.transition_kernel k).nonneg sMax (d sMax) s')).trans_eq
      (by rw [← Finset.sum_mul, (hP.transition_kernel k).sum_eq_one sMax (d sMax), one_mul])
  have h1 := mul_le_mul_of_nonneg_left hsum (hP.discount_nonneg k)
  exact (hmax s).trans ((le_div_iff₀ (sub_pos.mpr (hP.discount_lt_one k))).mpr
    (by linarith [hc sMax (d sMax)]))

/-- Boundedness above (`BddAbove`) of policy values over `P.designFeasibleSet ×ˢ Set.univ`
under a uniform upper bound `cMax` on immediate costs. -/
theorem bddAbove_image_policyValue_of_costBounds {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (k : K) [Fintype (A k)] {cMax : ℝ}
    (hc : ∀ x ∈ P.designFeasibleSet, ∀ s' a', P.immediateCost k s' a' x ≤ cMax) (s : S k) :
    BddAbove ((fun p : (N → ℝ) × (S k → A k) ↦ P.policyValue k p.2 p.1 s) ''
      (P.designFeasibleSet ×ˢ Set.univ)) := by
  refine ⟨cMax / (1 - P.discount k), ?_⟩
  rintro _ ⟨⟨x, d⟩, ⟨hx, _⟩, rfl⟩
  exact policyValue_le_div_one_sub hP k d (hc x hx) s

/-- Upper bound `P.stateMaxOutcomeBound k s ≤ cMax / (1 - λ_k)` when `P.designFeasibleSet` is
nonempty and immediate costs over `P.designFeasibleSet` are bounded above by `cMax`. -/
theorem stateMaxOutcomeBound_le_div_one_sub {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (k : K) [Fintype (A k)] [Nonempty (A k)]
    (hne : P.designFeasibleSet.Nonempty) {cMax : ℝ}
    (hc : ∀ x ∈ P.designFeasibleSet, ∀ s' a', P.immediateCost k s' a' x ≤ cMax) (s : S k) :
    P.stateMaxOutcomeBound k s ≤ cMax / (1 - P.discount k) := by
  rw [stateMaxOutcomeBound_apply]
  obtain ⟨x₀, hx₀⟩ := hne
  refine csSup_le
    ⟨P.policyValue k (fun _ ↦ Classical.arbitrary (A k)) x₀ s,
      ⟨x₀, fun _ ↦ Classical.arbitrary (A k)⟩, ⟨hx₀, Set.mem_univ _⟩, rfl⟩ ?_
  rintro _ ⟨⟨x, d⟩, ⟨hx, _⟩, rfl⟩
  exact policyValue_le_div_one_sub hP k d (hc x hx) s

/-- Lower policy-value bound `cMin / (1 - λ_k) ≤ P.policyValue k d x s` from `cMin ≤ cost`. -/
theorem policyValue_ge_div_one_sub {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) (k : K)
    [Fintype (A k)] (d : S k → A k) {x : N → ℝ} {cMin : ℝ}
    (hc : ∀ s' a', cMin ≤ P.immediateCost k s' a' x) (s : S k) :
    cMin / (1 - P.discount k) ≤ P.policyValue k d x s := by
  have : Nonempty (S k) := hP.nonempty_states k
  have hle := mdpPolicyValue_deterministic_le_div_one_sub (hP.transition_kernel k)
    (fun s' a' ↦ -P.immediateCost k s' a' x) (hP.discount_nonneg k) (hP.discount_lt_one k) d
    (cMax := -cMin) (fun s' a' ↦ neg_le_neg (hc s' a')) s
  have hneg := congr_fun (mdpPolicyValue_neg (hP.transition_kernel k)
    (fun s' a' ↦ P.immediateCost k s' a' x) (hP.discount_nonneg k) (hP.discount_lt_one k)
    (ProbabilityTheory.isStochasticMatrix_deterministicPolicyMatrix d)) s
  rw [policyValue_def]
  have hdiv : (-cMin) / (1 - P.discount k) = -(cMin / (1 - P.discount k)) := neg_div _ _
  linarith

/-- Boundedness below (`BddBelow`) of policy values over `P.designFeasibleSet ×ˢ Set.univ`
under a uniform lower bound `cMin` on immediate costs. -/
theorem bddBelow_image_policyValue_of_costBounds {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (k : K) [Fintype (A k)] {cMin : ℝ}
    (hc : ∀ x ∈ P.designFeasibleSet, ∀ s' a', cMin ≤ P.immediateCost k s' a' x) (s : S k) :
    BddBelow ((fun p : (N → ℝ) × (S k → A k) ↦ P.policyValue k p.2 p.1 s) ''
      (P.designFeasibleSet ×ˢ Set.univ)) := by
  refine ⟨cMin / (1 - P.discount k), ?_⟩
  rintro _ ⟨⟨x, d⟩, ⟨hx, _⟩, rfl⟩
  exact policyValue_ge_div_one_sub hP k d (hc x hx) s

/-- Lower bound `cMin / (1 - λ_k) ≤ P.stateMinOutcomeBound k s` when `P.designFeasibleSet` is
nonempty and immediate costs over `P.designFeasibleSet` are bounded below by `cMin`. -/
theorem div_one_sub_le_stateMinOutcomeBound {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (k : K) [Fintype (A k)] [Nonempty (A k)]
    (hne : P.designFeasibleSet.Nonempty) {cMin : ℝ}
    (hc : ∀ x ∈ P.designFeasibleSet, ∀ s' a', cMin ≤ P.immediateCost k s' a' x) (s : S k) :
    cMin / (1 - P.discount k) ≤ P.stateMinOutcomeBound k s := by
  rw [stateMinOutcomeBound_apply]
  obtain ⟨x₀, hx₀⟩ := hne
  refine le_csInf
    ⟨P.policyValue k (fun _ ↦ Classical.arbitrary (A k)) x₀ s,
      ⟨x₀, fun _ ↦ Classical.arbitrary (A k)⟩, ⟨hx₀, Set.mem_univ _⟩, rfl⟩ ?_
  rintro _ ⟨⟨x, d⟩, ⟨hx, _⟩, rfl⟩
  exact policyValue_ge_div_one_sub hP k d (hc x hx) s

/-- Nonnegativity of `P.stateMinOutcomeBound k s` when `P.designFeasibleSet` is nonempty and
immediate costs over `P.designFeasibleSet` are nonnegative. -/
theorem stateMinOutcomeBound_nonneg_of_cost_nonneg {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (k : K) [Fintype (A k)] [Nonempty (A k)]
    (hne : P.designFeasibleSet.Nonempty)
    (hc : ∀ x ∈ P.designFeasibleSet, ∀ s' a', 0 ≤ P.immediateCost k s' a' x) (s : S k) :
    0 ≤ P.stateMinOutcomeBound k s := by
  simpa only [zero_div] using div_one_sub_le_stateMinOutcomeBound hP k hne (cMin := 0) hc s

section WithNonemptyActions

variable [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]

/-- Lower value bound `cMin / (1 - λ_k) ≤ P.optValue k x s` from `cMin ≤ cost`. -/
theorem div_one_sub_le_optValue {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) (k : K)
    {x : N → ℝ} {cMin : ℝ} (hc : ∀ s a, cMin ≤ P.immediateCost k s a x)
    (s : S k) :
    cMin / (1 - P.discount k) ≤ P.optValue k x s := by
  have hsub : 0 < 1 - P.discount k := sub_pos.mpr (hP.discount_lt_one k)
  refine P.le_optValue_of_isBellmanLPFeasible hP k x (v := fun _ ↦ cMin / (1 - P.discount k))
    ((isBellmanLPFeasible_iff_isMdpSubharmonic P k x _).mpr fun s' a' ↦ ?_) s
  rw [← Finset.sum_mul, (hP.transition_kernel k).sum_eq_one s' a', one_mul]
  have hle : cMin / (1 - P.discount k) = cMin + P.discount k * (cMin / (1 - P.discount k)) := by
    field_simp [hsub.ne']; ring
  linarith [hc s' a']

/-- Nonnegativity of `P.optValue k x s` when immediate costs are nonnegative. -/
theorem optValue_nonneg_of_cost_nonneg {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) (k : K)
    {x : N → ℝ} (hnn : ∀ s' a', 0 ≤ P.immediateCost k s' a' x) (s : S k) :
    0 ≤ P.optValue k x s := by
  simpa only [zero_div] using div_one_sub_le_optValue hP k (cMin := 0) hnn s

/-- Upper value bound `P.optValue k x s ≤ cMax / (1 - λ_k)` from `cost ≤ cMax`. -/
theorem optValue_le_div_one_sub {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) (k : K)
    {x : N → ℝ} {cMax : ℝ} (hc : ∀ s a, P.immediateCost k s a x ≤ cMax)
    (s : S k) :
    P.optValue k x s ≤ cMax / (1 - P.discount k) := by
  obtain ⟨sMax, _, hsMax⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr (hP.nonempty_states k)) (P.optValue k x)
  have hmax : ∀ s', P.optValue k x s' ≤ P.optValue k x sMax :=
    fun s' ↦ (Finset.le_sup' (P.optValue k x) (Finset.mem_univ s')).trans_eq hsMax
  have hfp := congr_fun (ProbabilityTheory.mdpBellmanValueOp_mdpOptimalValue
    (hP.transition_kernel k) (fun s' a' ↦ P.immediateCost k s' a' x)
    (hP.discount_nonneg k) (hP.discount_lt_one k)) sMax
  let a₀ := Classical.arbitrary (A k)
  have hbell : P.optValue k x sMax ≤ P.immediateCost k sMax a₀ x +
      P.discount k * ∑ s', P.transition k sMax a₀ s' * P.optValue k x s' := by
    rw [optValue_def, ← hfp, ProbabilityTheory.mdpBellmanValueOp_apply]
    exact Finset.inf'_le _ (Finset.mem_univ a₀)
  have hsum : ∑ s', P.transition k sMax a₀ s' * P.optValue k x s' ≤ P.optValue k x sMax :=
    (Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hmax s')
      ((hP.transition_kernel k).nonneg sMax a₀ s')).trans_eq
      (by rw [← Finset.sum_mul, (hP.transition_kernel k).sum_eq_one sMax a₀, one_mul])
  have h1 := mul_le_mul_of_nonneg_left hsum (hP.discount_nonneg k)
  exact (hmax s).trans ((le_div_iff₀ (sub_pos.mpr (hP.discount_lt_one k))).mpr
    (by linarith [hc sMax a₀]))

/-- Bellman-slack upper bound `(cMax - cMin) / (1 - λ_k)` from `[cMin, cMax]` cost bounds. -/
theorem bellmanSlack_optValue_le_of_costBounds {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (k : K) {x : N → ℝ} {cMin cMax : ℝ}
    (hc : ∀ s a, cMin ≤ P.immediateCost k s a x ∧ P.immediateCost k s a x ≤ cMax)
    (s : S k) (a : A k) :
    P.immediateCost k s a x + P.discount k * ∑ j, P.transition k s a j * P.optValue k x j -
        P.optValue k x s ≤ (cMax - cMin) / (1 - P.discount k) := by
  have hsub : 0 < 1 - P.discount k := sub_pos.mpr (hP.discount_lt_one k)
  have hmin := div_one_sub_le_optValue hP k (fun s' a' ↦ (hc s' a').1) s
  have hsum : ∑ j, P.transition k s a j * P.optValue k x j ≤ cMax / (1 - P.discount k) :=
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (optValue_le_div_one_sub hP k (fun s' a' ↦ (hc s' a').2) j)
      ((hP.transition_kernel k).nonneg s a j)).trans_eq
      (by rw [← Finset.sum_mul, (hP.transition_kernel k).sum_eq_one s a, one_mul])
  have hid : cMax + P.discount k * (cMax / (1 - P.discount k)) - cMin / (1 - P.discount k) =
      (cMax - cMin) / (1 - P.discount k) := by field_simp [hsub.ne']; ring
  linarith [(hc s a).2, mul_le_mul_of_nonneg_left hsum (hP.discount_nonneg k)]

/-- State-dependent Big-$M'$ bound (Section 2.2, line 353): under nonnegative immediate costs
and boundedness of policy values over `P.designFeasibleSet ×ˢ Set.univ`, the Bellman slack of
`P.optValue k x` at `(s, a)` is bounded above by `P.stateMaxOutcomeBound k s`. -/
theorem bellmanSlack_optValue_le_stateMaxOutcomeBound_of_nonneg
    {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) (k : K)
    {x : N → ℝ} (hx : x ∈ P.designFeasibleSet)
    (hnn : ∀ s' a', 0 ≤ P.immediateCost k s' a' x) (s : S k) (a : A k)
    (hbdd : BddAbove ((fun p : (N → ℝ) × (S k → A k) ↦ P.policyValue k p.2 p.1 s) ''
      (P.designFeasibleSet ×ˢ Set.univ))) :
    P.immediateCost k s a x + P.discount k * ∑ j, P.transition k s a j * P.optValue k x j -
        P.optValue k x s ≤ P.stateMaxOutcomeBound k s := by
  let c : S k → A k → ℝ := fun s' a' ↦ P.immediateCost k s' a' x
  let negc : S k → A k → ℝ := fun s' a' ↦ -c s' a'
  let dMax : S k → A k := ProbabilityTheory.mdpGreedyRule (P.transition k) negc (P.discount k)
  let vMax : S k → ℝ :=
    fun s' ↦ -ProbabilityTheory.mdpOptimalValue (P.transition k) negc (P.discount k) s'
  have hvMax_eq : vMax = P.policyValue k dMax x := by
    ext s'
    have hgr := congr_fun (ProbabilityTheory.mdpPolicyValue_mdpGreedyRule (hP.transition_kernel k)
      negc (hP.discount_nonneg k) (hP.discount_lt_one k)) s'
    have hneg := congr_fun (mdpPolicyValue_neg (hP.transition_kernel k) c
      (hP.discount_nonneg k) (hP.discount_lt_one k)
      (ProbabilityTheory.isStochasticMatrix_deterministicPolicyMatrix dMax)) s'
    rw [policyValue_def]
    dsimp only [vMax, negc, c] at hgr hneg ⊢
    linarith
  have hsubharm : P.immediateCost k s a x +
      P.discount k * ∑ j, P.transition k s a j * vMax j ≤ vMax s := by
    have hsub := ProbabilityTheory.isMdpSubharmonic_mdpOptimalValue (hP.transition_kernel k)
      negc (hP.discount_nonneg k) (hP.discount_lt_one k) s a
    dsimp only [vMax, negc, c] at hsub ⊢
    simp only [mul_neg, Finset.sum_neg_distrib]
    linarith
  have hopt_le : ∀ j, P.optValue k x j ≤ vMax j := by
    intro j
    rw [hvMax_eq, optValue_def, policyValue_def]
    exact ProbabilityTheory.mdpOptimalValue_le_mdpPolicyValue_deterministic
      (hP.transition_kernel k) c (hP.discount_nonneg k) (hP.discount_lt_one k) dMax j
  have hsum : ∑ j, P.transition k s a j * P.optValue k x j ≤
      ∑ j, P.transition k s a j * vMax j :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hopt_le j) ((hP.transition_kernel k).nonneg s a j)
  have hdisc := mul_le_mul_of_nonneg_left hsum (hP.discount_nonneg k)
  have hopt_nn : 0 ≤ P.optValue k x s := optValue_nonneg_of_cost_nonneg hP k hnn s
  have hvMax_le : vMax s ≤ P.stateMaxOutcomeBound k s := by
    rw [hvMax_eq, stateMaxOutcomeBound_apply]
    exact le_csSup hbdd ⟨(x, dMax), ⟨hx, Set.mem_univ _⟩, rfl⟩
  linarith

/-- State-dependent Big-$M'$ bound without cost sign restriction: under boundedness above and
below of policy values over `P.designFeasibleSet ×ˢ Set.univ`, the Bellman slack of
`P.optValue k x` at `(s, a)` is bounded above by
`P.stateMaxOutcomeBound k s - P.stateMinOutcomeBound k s`. -/
theorem bellmanSlack_optValue_le_stateMaxOutcomeBound_sub_stateMinOutcomeBound
    {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) (k : K)
    {x : N → ℝ} (hx : x ∈ P.designFeasibleSet) (s : S k) (a : A k)
    (hbddAbove : BddAbove ((fun p : (N → ℝ) × (S k → A k) ↦ P.policyValue k p.2 p.1 s) ''
      (P.designFeasibleSet ×ˢ Set.univ)))
    (hbddBelow : BddBelow ((fun p : (N → ℝ) × (S k → A k) ↦ P.policyValue k p.2 p.1 s) ''
      (P.designFeasibleSet ×ˢ Set.univ))) :
    P.immediateCost k s a x + P.discount k * ∑ j, P.transition k s a j * P.optValue k x j -
        P.optValue k x s ≤ P.stateMaxOutcomeBound k s - P.stateMinOutcomeBound k s := by
  let c : S k → A k → ℝ := fun s' a' ↦ P.immediateCost k s' a' x
  let negc : S k → A k → ℝ := fun s' a' ↦ -c s' a'
  let dMax : S k → A k := ProbabilityTheory.mdpGreedyRule (P.transition k) negc (P.discount k)
  let vMax : S k → ℝ :=
    fun s' ↦ -ProbabilityTheory.mdpOptimalValue (P.transition k) negc (P.discount k) s'
  have hvMax_eq : vMax = P.policyValue k dMax x := by
    ext s'
    have hgr := congr_fun (ProbabilityTheory.mdpPolicyValue_mdpGreedyRule (hP.transition_kernel k)
      negc (hP.discount_nonneg k) (hP.discount_lt_one k)) s'
    have hneg := congr_fun (mdpPolicyValue_neg (hP.transition_kernel k) c
      (hP.discount_nonneg k) (hP.discount_lt_one k)
      (ProbabilityTheory.isStochasticMatrix_deterministicPolicyMatrix dMax)) s'
    rw [policyValue_def]
    dsimp only [vMax, negc, c] at hgr hneg ⊢
    linarith
  have hsubharm : P.immediateCost k s a x +
      P.discount k * ∑ j, P.transition k s a j * vMax j ≤ vMax s := by
    have hsub := ProbabilityTheory.isMdpSubharmonic_mdpOptimalValue (hP.transition_kernel k)
      negc (hP.discount_nonneg k) (hP.discount_lt_one k) s a
    dsimp only [vMax, negc, c] at hsub ⊢
    simp only [mul_neg, Finset.sum_neg_distrib]
    linarith
  have hopt_le : ∀ j, P.optValue k x j ≤ vMax j := by
    intro j
    rw [hvMax_eq, optValue_def, policyValue_def]
    exact ProbabilityTheory.mdpOptimalValue_le_mdpPolicyValue_deterministic
      (hP.transition_kernel k) c (hP.discount_nonneg k) (hP.discount_lt_one k) dMax j
  have hsum : ∑ j, P.transition k s a j * P.optValue k x j ≤
      ∑ j, P.transition k s a j * vMax j :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hopt_le j) ((hP.transition_kernel k).nonneg s a j)
  have hdisc := mul_le_mul_of_nonneg_left hsum (hP.discount_nonneg k)
  have hvMax_le : vMax s ≤ P.stateMaxOutcomeBound k s := by
    rw [hvMax_eq, stateMaxOutcomeBound_apply]
    exact le_csSup hbddAbove ⟨(x, dMax), ⟨hx, Set.mem_univ _⟩, rfl⟩
  let dMin : S k → A k := ProbabilityTheory.mdpGreedyRule (P.transition k) c (P.discount k)
  have hdMin_eq : P.policyValue k dMin x s = P.optValue k x s := by
    rw [policyValue_def, optValue_def]
    exact congr_fun (ProbabilityTheory.mdpPolicyValue_mdpGreedyRule (hP.transition_kernel k) c
      (hP.discount_nonneg k) (hP.discount_lt_one k)) s
  have hmin_le : P.stateMinOutcomeBound k s ≤ P.optValue k x s := by
    rw [stateMinOutcomeBound_apply, ← hdMin_eq]
    exact csInf_le hbddBelow ⟨(x, dMin), ⟨hx, Set.mem_univ _⟩, rfl⟩
  linarith

/-- State-dependent Big-$M'$ bound (Section 2.2, line 353): under nonnegative immediate costs
over `P.designFeasibleSet` and boundedness above of policy values over
`P.designFeasibleSet ×ˢ Set.univ`, the Bellman slack of `P.optValue k x` at `(s, a)` is bounded
above by `P.stateMaxOutcomeBound k s`. -/
theorem bellmanSlack_optValue_le_stateMaxOutcomeBound_of_nonneg_of_bddAbove
    {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) (k : K)
    {x : N → ℝ} (hx : x ∈ P.designFeasibleSet)
    (hnn : ∀ y ∈ P.designFeasibleSet, ∀ s' a', 0 ≤ P.immediateCost k s' a' y)
    (s : S k) (a : A k)
    (hbdd : BddAbove ((fun p : (N → ℝ) × (S k → A k) ↦ P.policyValue k p.2 p.1 s) ''
      (P.designFeasibleSet ×ˢ Set.univ))) :
    P.immediateCost k s a x + P.discount k * ∑ j, P.transition k s a j * P.optValue k x j -
        P.optValue k x s ≤ P.stateMaxOutcomeBound k s :=
  bellmanSlack_optValue_le_stateMaxOutcomeBound_of_nonneg hP k hx (hnn x hx) s a hbdd

end WithNonemptyActions

end ValueAndOutcomeBounds

end MdpDesignProgram

end Papers.arxiv_2304_03765
