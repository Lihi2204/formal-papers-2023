module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander Aarts, Jacob Dentes, Manxi Wu, David
   Shmoys, "Bounding the Price-of-Fair-Sharing using Knapsack-Cover Constraints to guide
   Near-Optimal Cost-Recovery Algorithms", arXiv:2309.16914, https://arxiv.org/abs/2309.16914.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Cooperative.MoulinCostSharing
public import Papers.arxiv_2309_16914.CoreCostShares
public import Papers.arxiv_2309_16914.MinCostKnapsack
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cross-Monotone Cost-Shares (Algorithm 1), Theorem 2, and Moulin Group-Strategyproofness

Formalizes Section 7 (`sec:cross_monot`, `main.tex:417-512`) of Aarts, Dentes, Wu, and Shmoys
(`arXiv:2309.16914`), plus unconditional non-degenerate joint-hypothesis witnesses and compiling
counterexamples for the formalization notes:

1. **Algorithm 1 (`alg:cross-monotone`, `main.tex:440-453`)**: for any coalition `S ⊆ U`, run
   Algorithm 2 (`minCostKnapsackPD`) independently for each `j ∈ S`, open
   `X(S) = ⋃_{j ∈ S} X_j`, scale each dual by `1 / Δ(S)`, and charge the induced cost-shares
   `ξ_j(S) = ∑_{T ⊆ F} r^T_j y^T_j = (1 / Δ(S)) ∑_{T ⊆ F} r^T_j y'^T_j` (as used in the proof of
   Theorem 2, `main.tex:488-504`).
2. **Theorem 2 (`main.tex:433-435`)**: `X(S)` is feasible for `S`, the scheme `ξ` is nonnegative,
   cross-monotone, and core-feasible for every coalition `S`, and recovers at least
   `(1 / (2 Δ(S))) * c(X(S))` (hence `(1 / (2 Δ))`-budget-balanced on `I.toCostSharingGame`).
3. **Group-strategyproof Moulin mechanism (`main.tex:422`)**: connecting `crossMonotoneScheme`
   directly to `Cslib.GameTheory.CostSharingScheme.moulinMechanism` yields a group-strategyproof,
   `(1 / (2 Δ))`-budget-balanced mechanism with voluntary participation, no positive transfers,
   and consumer sovereignty.
4. **Sharpness remarks (`main.tex:506-508`)**: factor-`2` improvements to `1 / Δ(S)` recovery
   under binary contributions with integer requirements, or when every opened facility is chosen
   by at least two users in `S`.
5. **Non-degenerate witnesses & formalization-note counterexamples**: concrete 3-facility, 2-user
   non-integer joint witness (`witnessCIP`) and counterexamples to the literal pseudocode line at
   `main.tex:450` and to fractional-requirement binary exactness (`main.tex:506`).

## Main definitions

* `Papers.arxiv_2309_16914.CIPInstance.crossMonotoneFacilities`,
  `Papers.arxiv_2309_16914.CIPInstance.crossMonotoneDual`,
  `Papers.arxiv_2309_16914.CIPInstance.crossMonotoneScheme`: Algorithm 1 (`alg:cross-monotone`).
* `Papers.arxiv_2309_16914.witnessCIP`, `Papers.arxiv_2309_16914.witnessDual`: non-degenerate
  3-facility, 2-user non-integer witness.
* `Papers.arxiv_2309_16914.CIPInstance.alg1LiteralShare`: literal pseudocode share formula at
  `main.tex:450` used for the formalization-note counterexamples.

## Main results

* `Papers.arxiv_2309_16914.CIPInstance.crossMonotone_theorem2`: **Theorem 2**
  (`main.tex:433-435`).
* `Papers.arxiv_2309_16914.CIPInstance.crossMonotoneScheme_isBudgetBalanced`,
  `Papers.arxiv_2309_16914.CIPInstance.crossMonotoneMoulin_properties`: `(1 / (2 Δ))`-budget
  balance and Moulin group-strategyproofness (`main.tex:422`).
* `Papers.arxiv_2309_16914.CIPInstance.crossMonotoneScheme_costRecovery_binary_nat`,
  `Papers.arxiv_2309_16914.CIPInstance.crossMonotoneScheme_costRecovery_doubleSelected`:
  factor-`2` refinement remarks (`main.tex:506-508`).
* `Papers.arxiv_2309_16914.witnessCIP_joint_nonvacuity`: unconditional non-degenerate witness.
* `Papers.arxiv_2309_16914.counterexample_alg1_literal_line450_costRecovery`,
  `Papers.arxiv_2309_16914.counterexample_alg1_literal_line450_core`,
  `Papers.arxiv_2309_16914.counterexample_binary_fractional_req_not_exact`: formalization-note
  counterexamples.
-/

public section

namespace Papers.arxiv_2309_16914

open Cslib.GameTheory

namespace CIPInstance

variable {F U : Type*} [Fintype F] [Fintype U]

/-! ### Algorithm 1 (`alg:cross-monotone`, `main.tex:440-453`) -/

/-- Facility set `X(S) = ⋃_{j ∈ S} X_j` opened by Algorithm 1 for coalition `S ⊆ U`, where `X_j`
is returned independently by Algorithm 2 (`minCostKnapsackPD`) (`main.tex:446, 449`). -/
noncomputable def crossMonotoneFacilities (I : CIPInstance F U) (S : Finset U) : Finset F := by
  classical
  exact S.biUnion fun j => (I.minCostKnapsackPD j).1

/-- Scaled `(KC-DP)` dual solution `y^T_j = y'^T_j / Δ(S)` for `j ∈ S` and `0` for `j ∉ S`
constructed by Algorithm 1 (`main.tex:447, 488-495`). -/
noncomputable def crossMonotoneDual (I : CIPInstance F U) (S : Finset U)
    (T : Finset F) (j : U) : ℝ := by
  classical
  exact if j ∈ S then (I.minCostKnapsackPD j).2 T / (I.colSparsityOn S : ℝ) else 0

/-- Membership of each user's individual selection in `crossMonotoneFacilities S`. -/
theorem minCostKnapsackPD_subset_crossMonotoneFacilities (I : CIPInstance F U)
    {S : Finset U} {j : U} (hj : j ∈ S) :
    (I.minCostKnapsackPD j).1 ⊆ I.crossMonotoneFacilities S := by
  classical
  intro i hi
  exact Finset.mem_biUnion.2 ⟨j, hj, hi⟩

/-- `crossMonotoneFacilities S` is feasible for every user in `S` (`main.tex:434`). -/
theorem crossMonotoneFacilities_feasible (I : CIPInstance F U) (S : Finset U) :
    I.IsFeasibleFor S (I.crossMonotoneFacilities S) := by
  intro j hj
  exact (I.minCostKnapsackPD_feasible j).trans <|
    Finset.sum_le_sum_of_subset_of_nonneg (I.minCostKnapsackPD_subset_crossMonotoneFacilities hj)
      fun i _ _ => I.contrib_nonneg i j

/-- `crossMonotoneDual S` is feasible for the full `(KC-DP)` dual (`main.tex:490-495`). -/
theorem crossMonotoneDual_isKCDualFeasible (I : CIPInstance F U) (S : Finset U) :
    I.IsKCDualFeasible (I.crossMonotoneDual S) := by
  classical
  refine ⟨fun T j => ?_, fun i => ?_⟩
  · dsimp only [crossMonotoneDual]
    split_ifs
    · exact div_nonneg ((I.minCostKnapsackPD_dualFeasible j).1 T) (Nat.cast_nonneg _)
    · exact le_rfl
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · have hzero : ∑ j : U, ∑ T : Finset F,
          I.residualContrib T i j * I.crossMonotoneDual ∅ T j = 0 := by
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun T _ => ?_
        simp [crossMonotoneDual]
      rw [hzero]
      exact I.cost_nonneg i
    · have hΔ_pos_nat : 0 < I.colSparsityOn S := I.colSparsityOn_pos_of_nonempty hS
      have hΔ_pos : (0 : ℝ) < (I.colSparsityOn S : ℝ) := by exact_mod_cast hΔ_pos_nat
      let posUsers : Finset U := S.filter (fun j => 0 < I.contrib i j)
      have hcard_le : (posUsers.card : ℝ) ≤ (I.colSparsityOn S : ℝ) := by
        rw [← I.colCount_eq_card_filter S i]
        exact_mod_cast I.colCount_le_colSparsityOn S i
      have hrestrict :
          ∑ j : U, ∑ T : Finset F, I.residualContrib T i j * I.crossMonotoneDual S T j =
            ∑ j ∈ posUsers, ∑ T : Finset F,
              I.residualContrib T i j * I.crossMonotoneDual S T j := by
        refine (Finset.sum_subset (Finset.subset_univ posUsers) fun j _ hjNot => ?_).symm
        refine Finset.sum_eq_zero fun T _ => ?_
        by_cases hjS : j ∈ S
        · have hle0 : I.contrib i j ≤ 0 := by
            by_contra hgt
            exact hjNot (Finset.mem_filter.2 ⟨hjS, lt_of_not_ge hgt⟩)
          have ha0 : I.contrib i j = 0 := le_antisymm hle0 (I.contrib_nonneg i j)
          rw [I.residualContrib_eq_zero_of_contrib_eq_zero ha0, zero_mul]
        · simp [crossMonotoneDual, hjS]
      rw [hrestrict]
      calc
        ∑ j ∈ posUsers, ∑ T : Finset F, I.residualContrib T i j * I.crossMonotoneDual S T j
            = ∑ j ∈ posUsers,
                I.singleUserDualLoad j (I.minCostKnapsackPD j).2 i / (I.colSparsityOn S : ℝ) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjS : j ∈ S := (Finset.mem_filter.1 hj).1
              rw [I.singleUserDualLoad_eq_sum, div_eq_mul_inv, Finset.sum_mul]
              refine Finset.sum_congr rfl fun T _ => ?_
              simp only [crossMonotoneDual, hjS, ↓reduceIte, div_eq_mul_inv, mul_assoc]
        _ ≤ ∑ _j ∈ posUsers, I.cost i / (I.colSparsityOn S : ℝ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              exact div_le_div_of_nonneg_right ((I.minCostKnapsackPD_dualFeasible j).2 i) hΔ_pos.le
        _ = (posUsers.card : ℝ) * (I.cost i / (I.colSparsityOn S : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (I.colSparsityOn S : ℝ) * (I.cost i / (I.colSparsityOn S : ℝ)) := by
              exact mul_le_mul_of_nonneg_right hcard_le (div_nonneg (I.cost_nonneg i) hΔ_pos.le)
        _ = I.cost i := by field_simp [hΔ_pos.ne']

/-- **Cross-monotonic cost-sharing scheme** `Cslib.GameTheory.CostSharingScheme U` induced by
Algorithm 1 (`main.tex:440-453, 488-504`): for coalition `S` and user `j`,
`ξ_j(S) = ∑_{T ⊆ F} r^T_j y^T_j = (1 / Δ(S)) ∑_{T ⊆ F} r^T_j y'^T_j` if `j ∈ S`, and `0` if
`j ∉ S`. -/
noncomputable def crossMonotoneScheme (I : CIPInstance F U) : CostSharingScheme U where
  share S j := I.inducedCostShares (I.crossMonotoneDual S) j
  share_eq_zero_of_not_mem := by
    classical
    intro S j hj
    rw [I.inducedCostShares_eq_sum]
    refine Finset.sum_eq_zero fun T _ => ?_
    simp [crossMonotoneDual, hj]

/-- Closed-form share formula for `j ∈ S`: `ξ_j(S) = singleUserDualObj j y'_j / Δ(S)`. -/
theorem crossMonotoneScheme_share_of_mem (I : CIPInstance F U) {S : Finset U} {j : U}
    (hj : j ∈ S) :
    I.crossMonotoneScheme.share S j =
      I.singleUserDualObj j (I.minCostKnapsackPD j).2 / (I.colSparsityOn S : ℝ) := by
  classical
  change I.inducedCostShares (I.crossMonotoneDual S) j = _
  rw [I.inducedCostShares_eq_sum, I.singleUserDualObj_eq_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [crossMonotoneDual, hj, ↓reduceIte, div_eq_mul_inv, mul_assoc]

/-- Every cost share produced by Algorithm 1 is nonnegative. -/
theorem crossMonotoneScheme_isNonneg (I : CIPInstance F U) :
    I.crossMonotoneScheme.IsNonneg :=
  fun S j => I.inducedCostShares_nonneg (I.crossMonotoneDual_isKCDualFeasible S) j

/-- For every coalition `S`, the cost-shares `ξ(S)` produced by Algorithm 1 satisfy the core
property (`main.tex:490-495`), via Theorem 1. -/
theorem crossMonotoneScheme_isCoreFeasible (I : CIPInstance F U) (S : Finset U) :
    I.toCostSharingGame.IsCoreFeasible (I.crossMonotoneScheme.share S) :=
  (I.dualFeasible_inducedCostShares_core (I.crossMonotoneDual_isKCDualFeasible S)).2.1

/-- **Cross-monotonicity** (`eq:cross-monotonicity`, `main.tex:428, 488`): adding users never
increases any existing user's cost share. -/
theorem crossMonotoneScheme_isCrossMonotone (I : CIPInstance F U) :
    I.crossMonotoneScheme.IsCrossMonotone := by
  intro J S hJS j hj
  rw [I.crossMonotoneScheme_share_of_mem (hJS hj), I.crossMonotoneScheme_share_of_mem hj]
  have hobj_nn : 0 ≤ I.singleUserDualObj j (I.minCostKnapsackPD j).2 := by
    rw [I.singleUserDualObj_eq_sum]
    exact Finset.sum_nonneg fun T _ =>
      mul_nonneg (I.residualReq_nonneg T j) ((I.minCostKnapsackPD_dualFeasible j).1 T)
  have hΔJ_pos : (0 : ℝ) < (I.colSparsityOn J : ℝ) := by
    exact_mod_cast I.colSparsityOn_pos_of_nonempty ⟨j, hj⟩
  have hΔ_le : (I.colSparsityOn J : ℝ) ≤ (I.colSparsityOn S : ℝ) := by
    exact_mod_cast I.colSparsityOn_mono hJS
  exact div_le_div_of_nonneg_left hobj_nn hΔJ_pos hΔ_le

/-- Sum of cost shares over `S` times `Δ(S)` equals the sum of individual dual objectives. -/
private theorem colSparsityOn_mul_sum_share (I : CIPInstance F U) (S : Finset U) :
    (I.colSparsityOn S : ℝ) * ∑ j ∈ S, I.crossMonotoneScheme.share S j =
      ∑ j ∈ S, I.singleUserDualObj j (I.minCostKnapsackPD j).2 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have hΔ_ne : (I.colSparsityOn S : ℝ) ≠ 0 := by
      exact_mod_cast (I.colSparsityOn_pos_of_nonempty hS).ne'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [I.crossMonotoneScheme_share_of_mem hj]
    field_simp [hΔ_ne]

/-- Multiplicative cost-recovery inequality of Algorithm 1 (`main.tex:498-503`):
`c(X(S)) ≤ 2 Δ(S) ∑_{j ∈ S} ξ_j(S)`. -/
theorem crossMonotoneScheme_costRecovery_mul (I : CIPInstance F U) (S : Finset U) :
    I.solCost (I.crossMonotoneFacilities S) ≤
      2 * (I.colSparsityOn S : ℝ) * ∑ j ∈ S, I.crossMonotoneScheme.share S j := by
  classical
  calc
    I.solCost (I.crossMonotoneFacilities S)
        ≤ ∑ j ∈ S, I.solCost (I.minCostKnapsackPD j).1 :=
          I.solCost_biUnion_le S fun j => (I.minCostKnapsackPD j).1
    _ ≤ ∑ j ∈ S, 2 * I.singleUserDualObj j (I.minCostKnapsackPD j).2 :=
          Finset.sum_le_sum fun j _ => I.minCostKnapsackPD_two_approx j
    _ = 2 * ∑ j ∈ S, I.singleUserDualObj j (I.minCostKnapsackPD j).2 :=
          (Finset.mul_sum _ _ _).symm
    _ = 2 * ((I.colSparsityOn S : ℝ) * ∑ j ∈ S, I.crossMonotoneScheme.share S j) := by
          rw [I.colSparsityOn_mul_sum_share S]
    _ = 2 * (I.colSparsityOn S : ℝ) * ∑ j ∈ S, I.crossMonotoneScheme.share S j := by ring

/-- **Theorem 2 (`main.tex:433-435`)**: for any user coalition `S ⊆ U`, Algorithm 1 produces a
feasible solution `X = I.crossMonotoneFacilities S` for `S` and cross-monotone, core-feasible
cost-shares `ξ = I.crossMonotoneScheme` satisfying `c(X) ≤ 2 Δ(S) ∑_{j ∈ S} ξ_j(S)` (and, when
`S` is nonempty, `∑_{j ∈ S} ξ_j(S) ≥ (1 / (2 Δ(S))) * c(X) ≥ (1 / (2 Δ)) * c(X)`). -/
theorem crossMonotone_theorem2 (I : CIPInstance F U) (S : Finset U) :
    I.IsFeasibleFor S (I.crossMonotoneFacilities S) ∧
      I.crossMonotoneScheme.IsNonneg ∧
      I.crossMonotoneScheme.IsCrossMonotone ∧
      I.toCostSharingGame.IsCoreFeasible (I.crossMonotoneScheme.share S) ∧
      I.solCost (I.crossMonotoneFacilities S) ≤
        2 * (I.colSparsityOn S : ℝ) * ∑ j ∈ S, I.crossMonotoneScheme.share S j ∧
      (S.Nonempty →
        (1 / (2 * (I.colSparsityOn S : ℝ))) * I.solCost (I.crossMonotoneFacilities S) ≤
          ∑ j ∈ S, I.crossMonotoneScheme.share S j ∧
        (1 / (2 * (I.colSparsity : ℝ))) * I.solCost (I.crossMonotoneFacilities S) ≤
          ∑ j ∈ S, I.crossMonotoneScheme.share S j) := by
  refine ⟨I.crossMonotoneFacilities_feasible S, I.crossMonotoneScheme_isNonneg,
    I.crossMonotoneScheme_isCrossMonotone, I.crossMonotoneScheme_isCoreFeasible S,
    I.crossMonotoneScheme_costRecovery_mul S, fun hS => ?_⟩
  have hΔS_pos : (0 : ℝ) < (I.colSparsityOn S : ℝ) := by
    exact_mod_cast I.colSparsityOn_pos_of_nonempty hS
  have hΔ_ge : (I.colSparsityOn S : ℝ) ≤ (I.colSparsity : ℝ) := by
    exact_mod_cast I.colSparsityOn_le_colSparsity S
  have hΔ_pos : (0 : ℝ) < (I.colSparsity : ℝ) := lt_of_lt_of_le hΔS_pos hΔ_ge
  have hmul := I.crossMonotoneScheme_costRecovery_mul S
  have h1 : (1 / (2 * (I.colSparsityOn S : ℝ))) * I.solCost (I.crossMonotoneFacilities S) ≤
      ∑ j ∈ S, I.crossMonotoneScheme.share S j := by
    rw [one_div, inv_mul_le_iff₀ (by linarith)]
    exact hmul
  have h2 : (1 / (2 * (I.colSparsity : ℝ))) * I.solCost (I.crossMonotoneFacilities S) ≤
      ∑ j ∈ S, I.crossMonotoneScheme.share S j := by
    have hinv : 1 / (2 * (I.colSparsity : ℝ)) ≤ 1 / (2 * (I.colSparsityOn S : ℝ)) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_right hinv (I.solCost_nonneg _)).trans h1
  exact ⟨h1, h2⟩

/-- Algorithm 1's cost-sharing scheme is `(1 / (2 Δ))`-budget-balanced with respect to
`I.toCostSharingGame` (for any CIP with at least one user). -/
theorem crossMonotoneScheme_isBudgetBalanced [Nonempty U] (I : CIPInstance F U) :
    I.crossMonotoneScheme.IsBudgetBalanced I.toCostSharingGame
      (1 / (2 * (I.colSparsity : ℝ))) := by
  intro S
  refine ⟨?_, I.crossMonotoneScheme_isCoreFeasible S S⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have h2 := (I.crossMonotone_theorem2 S).2.2.2.2.2 hS
    have hΔ_pos : (0 : ℝ) < (I.colSparsity : ℝ) := by exact_mod_cast I.colSparsity_pos
    have hmin_le : I.toCostSharingGame.cost S ≤ I.solCost (I.crossMonotoneFacilities S) := by
      rw [I.toCostSharingGame_cost]
      exact I.minCost_le (I.crossMonotoneFacilities_feasible S)
    exact (mul_le_mul_of_nonneg_left hmin_le (by positivity)).trans h2.2

/-- **Group-strategyproof cost-sharing mechanism (`main.tex:422`)**: instantiating Moulin's
iterative-pruning mechanism (`Cslib.GameTheory.CostSharingScheme.moulinMechanism`, Moulin and
Shenker 2001) on `I.crossMonotoneScheme` yields a group-strategyproof,
`(1 / (2 Δ))`-budget-balanced mechanism satisfying voluntary participation, no positive
transfers, and consumer sovereignty. -/
theorem crossMonotoneMoulin_properties [DecidableEq U] [Nonempty U] (I : CIPInstance F U) :
    I.crossMonotoneScheme.moulinMechanism.IsGroupStrategyproof ∧
      I.crossMonotoneScheme.moulinMechanism.IsBudgetBalanced I.toCostSharingGame
        (1 / (2 * (I.colSparsity : ℝ))) ∧
      I.crossMonotoneScheme.moulinMechanism.VoluntaryParticipation ∧
      I.crossMonotoneScheme.moulinMechanism.NoPositiveTransfers ∧
      I.crossMonotoneScheme.moulinMechanism.ConsumerSovereignty :=
  ⟨I.crossMonotoneScheme.moulinMechanism_isGroupStrategyproof I.crossMonotoneScheme_isCrossMonotone,
   I.crossMonotoneScheme.moulinMechanism_isBudgetBalanced I.crossMonotoneScheme_isBudgetBalanced,
   I.crossMonotoneScheme.moulinMechanism_voluntaryParticipation,
   I.crossMonotoneScheme.moulinMechanism_noPositiveTransfers I.crossMonotoneScheme_isNonneg,
   I.crossMonotoneScheme.moulinMechanism_consumerSovereignty⟩

/-! ### Factor-2 improvement remarks (`main.tex:506-508`) -/

/-- **Binary-contribution refinement (`main.tex:506`)**: when all contributions are binary
(`0` or `1`) and every user `j ∈ S` has a natural-number requirement `r_j = k_j`, Algorithm 1
recovers at least a `1 / Δ(S)` fraction of `c(X(S))` (`c(X(S)) ≤ Δ(S) ∑_{j ∈ S} ξ_j(S)`). -/
theorem crossMonotoneScheme_costRecovery_binary_nat (I : CIPInstance F U) (S : Finset U)
    (ha : ∀ (i : F) (j : U), I.contrib i j = 0 ∨ I.contrib i j = 1)
    (hr : ∀ j ∈ S, ∃ k : ℕ, I.req j = (k : ℝ)) :
    I.solCost (I.crossMonotoneFacilities S) ≤
      (I.colSparsityOn S : ℝ) * ∑ j ∈ S, I.crossMonotoneScheme.share S j := by
  classical
  calc
    I.solCost (I.crossMonotoneFacilities S)
        ≤ ∑ j ∈ S, I.solCost (I.minCostKnapsackPD j).1 :=
          I.solCost_biUnion_le S fun j => (I.minCostKnapsackPD j).1
    _ = ∑ j ∈ S, I.singleUserDualObj j (I.minCostKnapsackPD j).2 := by
          refine Finset.sum_congr rfl fun j hj => ?_
          obtain ⟨k, hk⟩ := hr j hj
          exact (I.minCostKnapsackPD_exact_of_binary_nat j (fun i => ha i j) hk).1
    _ = (I.colSparsityOn S : ℝ) * ∑ j ∈ S, I.crossMonotoneScheme.share S j :=
          (I.colSparsityOn_mul_sum_share S).symm

/-- **Double-selection refinement (`main.tex:506-508`)**: if every facility `i` opened in
`X(S)` is selected by at least two distinct users `j ∈ S`, then the cost-of-fair-sharing drops by
a factor of `2` to at most `Δ(S)`: `c(X(S)) ≤ Δ(S) ∑_{j ∈ S} ξ_j(S)`. -/
theorem crossMonotoneScheme_costRecovery_doubleSelected [DecidableEq F] (I : CIPInstance F U)
    (S : Finset U)
    (hdouble : ∀ i ∈ I.crossMonotoneFacilities S,
      2 ≤ (S.filter fun j => i ∈ (I.minCostKnapsackPD j).1).card) :
    I.solCost (I.crossMonotoneFacilities S) ≤
      (I.colSparsityOn S : ℝ) * ∑ j ∈ S, I.crossMonotoneScheme.share S j := by
  classical
  have htwice : 2 * I.solCost (I.crossMonotoneFacilities S) ≤
      ∑ j ∈ S, I.solCost (I.minCostKnapsackPD j).1 := by
    calc
      2 * I.solCost (I.crossMonotoneFacilities S)
          = ∑ i ∈ I.crossMonotoneFacilities S, (2 : ℝ) * I.cost i := by
            rw [I.solCost_eq_sum, Finset.mul_sum]
      _ ≤ ∑ i ∈ I.crossMonotoneFacilities S,
            ((S.filter fun j => i ∈ (I.minCostKnapsackPD j).1).card : ℝ) * I.cost i := by
            refine Finset.sum_le_sum fun i hi => ?_
            have h2 : (2 : ℝ) ≤ ((S.filter fun j => i ∈ (I.minCostKnapsackPD j).1).card : ℝ) := by
              exact_mod_cast hdouble i hi
            exact mul_le_mul_of_nonneg_right h2 (I.cost_nonneg i)
      _ = ∑ i ∈ I.crossMonotoneFacilities S,
            ∑ j ∈ S, if i ∈ (I.minCostKnapsackPD j).1 then I.cost i else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ j ∈ S, ∑ i ∈ I.crossMonotoneFacilities S,
            if i ∈ (I.minCostKnapsackPD j).1 then I.cost i else 0 := Finset.sum_comm
      _ = ∑ j ∈ S, I.solCost (I.minCostKnapsackPD j).1 := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [I.solCost_eq_sum, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext i
            simp only [Finset.mem_filter, and_iff_right_iff_imp]
            exact fun hi => I.minCostKnapsackPD_subset_crossMonotoneFacilities hj hi
  have hsum_le : ∑ j ∈ S, I.solCost (I.minCostKnapsackPD j).1 ≤
      2 * ((I.colSparsityOn S : ℝ) * ∑ j ∈ S, I.crossMonotoneScheme.share S j) := by
    calc
      ∑ j ∈ S, I.solCost (I.minCostKnapsackPD j).1
          ≤ ∑ j ∈ S, 2 * I.singleUserDualObj j (I.minCostKnapsackPD j).2 :=
            Finset.sum_le_sum fun j _ => I.minCostKnapsackPD_two_approx j
      _ = 2 * ∑ j ∈ S, I.singleUserDualObj j (I.minCostKnapsackPD j).2 :=
            (Finset.mul_sum _ _ _).symm
      _ = 2 * ((I.colSparsityOn S : ℝ) * ∑ j ∈ S, I.crossMonotoneScheme.share S j) := by
            rw [I.colSparsityOn_mul_sum_share S]
  linarith

/-! ### Literal pseudocode share at `main.tex:450` (for formalization-note counterexamples) -/

/-- Literal expression `(1 / (2 Δ(S))) ∑_{T ⊆ F} y^T_j` printed at line 450 of Algorithm 1
(`main.tex:450`), omitting the residual-requirement weights `r^T_j` and applying an extra
`1 / (2 Δ)` factor after `y` has already been divided by `Δ`. -/
noncomputable def alg1LiteralShare (I : CIPInstance F U) (S : Finset U) (j : U) : ℝ :=
  (1 / (2 * (I.colSparsityOn S : ℝ))) * ∑ T : Finset F, I.crossMonotoneDual S T j

end CIPInstance

/-! ### Unconditional non-degenerate joint-hypothesis witness -/

/-- Concrete non-degenerate 3-facility, 2-user non-integer CIP instance:
`c = (1, 3/2, 2)`, `r = (1, 5/4)`, `A = ((1/2, 1/2), (3/4, 0), (0, 1))`, with `Δ = 2`. -/
noncomputable def witnessCIP : CIPInstance (Fin 3) (Fin 2) where
  cost
    | 0 => 1
    | 1 => 3 / 2
    | 2 => 2
  req
    | 0 => 1
    | 1 => 5 / 4
  contrib
    | 0, 0 => 1 / 2
    | 0, 1 => 1 / 2
    | 1, 0 => 3 / 4
    | 1, 1 => 0
    | 2, 0 => 0
    | 2, 1 => 1
  cost_pos i := by fin_cases i <;> norm_num
  req_pos j := by fin_cases j <;> norm_num
  contrib_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  feasible j := by
    fin_cases j <;> rw [Fin.sum_univ_three] <;> norm_num

/-- Explicit nonzero `(KC-DP)` dual solution for `witnessCIP`: `y^∅_0 = 1`, `y^∅_1 = 1`, and
`y^S_j = 0` for all nonempty `S`. -/
def witnessDual : Finset (Fin 3) → Fin 2 → ℝ :=
  fun S _ => if S.Nonempty then 0 else 1

/-- Unconditional non-degenerate joint-hypothesis witness certifying that the hypotheses of
Theorem 1, Corollary 1 (`α = 2`), Theorem 2, and Moulin group-strategyproofness hold
simultaneously on the non-integer 3-facility, 2-user instance `witnessCIP`. -/
theorem witnessCIP_joint_nonvacuity :
    witnessCIP.IsFeasible Finset.univ ∧
      witnessCIP.IsKCDualFeasible witnessDual ∧
      witnessCIP.kcDualObj witnessDual = 9 / 4 ∧
      witnessCIP.solCost Finset.univ ≤ 2 * witnessCIP.kcDualObj witnessDual ∧
      witnessCIP.colSparsity = 2 ∧
      witnessCIP.toCostSharingGame.IsCoreFeasible (witnessCIP.inducedCostShares witnessDual) ∧
      witnessCIP.toCostSharingGame.InApproxCore (1 / 2)
        (witnessCIP.inducedCostShares witnessDual) ∧
      witnessCIP.crossMonotoneScheme.IsCrossMonotone ∧
      witnessCIP.crossMonotoneScheme.moulinMechanism.IsGroupStrategyproof ∧
      witnessCIP.crossMonotoneScheme.moulinMechanism.IsBudgetBalanced
        witnessCIP.toCostSharingGame (1 / 4) := by
  have hfeas : witnessCIP.IsFeasible Finset.univ := witnessCIP.isFeasibleFor_univ Finset.univ
  have hdual : witnessCIP.IsKCDualFeasible witnessDual := by
    refine ⟨fun S j => ?_, fun i => ?_⟩
    · dsimp only [witnessDual]
      split_ifs <;> norm_num
    · have hsum_j : ∀ j : Fin 2,
          ∑ S : Finset (Fin 3), witnessCIP.residualContrib S i j * witnessDual S j =
            witnessCIP.residualContrib ∅ i j := by
        intro j
        rw [Finset.sum_eq_single (∅ : Finset (Fin 3))]
        · simp [witnessDual]
        · intro S _ hS
          have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hS
          simp [witnessDual, hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      simp_rw [hsum_j, witnessCIP.residualContrib_of_notMem (Finset.notMem_empty i),
        witnessCIP.residualReq_empty]
      fin_cases i <;> rw [Fin.sum_univ_two] <;> dsimp [witnessCIP] <;> norm_num
  have hobj : witnessCIP.kcDualObj witnessDual = 9 / 4 := by
    rw [witnessCIP.kcDualObj_eq_sum]
    have hsum_j : ∀ j : Fin 2,
        ∑ S : Finset (Fin 3), witnessCIP.residualReq S j * witnessDual S j = witnessCIP.req j := by
      intro j
      rw [Finset.sum_eq_single (∅ : Finset (Fin 3))]
      · simp [witnessDual]
      · intro S _ hS
        have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hS
        simp [witnessDual, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hsum_j]
    rw [Fin.sum_univ_two]
    dsimp [witnessCIP]
    norm_num
  have hcost : witnessCIP.solCost Finset.univ = 9 / 2 := by
    rw [witnessCIP.solCost_eq_sum, Fin.sum_univ_three]
    dsimp [witnessCIP]
    norm_num
  have happrox : witnessCIP.solCost Finset.univ ≤ 2 * witnessCIP.kcDualObj witnessDual := by
    rw [hcost, hobj]
    norm_num
  have hΔ : witnessCIP.colSparsity = 2 := by
    classical
    rw [witnessCIP.colSparsity_eq]
    have hc0 : witnessCIP.colCount Finset.univ 0 = 2 := by
      rw [witnessCIP.colCount_eq_card_filter]
      have hfilt : Finset.univ.filter (fun j : Fin 2 => 0 < witnessCIP.contrib 0 j) =
          Finset.univ := by
        ext j; fin_cases j <;> simp [witnessCIP]
      rw [hfilt]
      rfl
    refine le_antisymm ?_ ?_
    · exact (witnessCIP.colSparsityOn_le_card Finset.univ).trans (by simp)
    · exact hc0.symm.le.trans (witnessCIP.colCount_le_colSparsityOn Finset.univ 0)
  have hcore := (witnessCIP.dualFeasible_inducedCostShares_core hdual).2.1
  have happcore := (witnessCIP.kcApprox_inApproxCore (by norm_num : (0 : ℝ) < 2) hfeas hdual
    happrox).1
  have hmoulin := witnessCIP.crossMonotoneMoulin_properties
  have hbb4 : witnessCIP.crossMonotoneScheme.moulinMechanism.IsBudgetBalanced
      witnessCIP.toCostSharingGame (1 / 4) := by
    have hbb := hmoulin.2.1
    rw [hΔ] at hbb
    norm_num at hbb
    exact hbb
  exact ⟨hfeas, hdual, hobj, happrox, hΔ, hcore, happcore,
    witnessCIP.crossMonotoneScheme_isCrossMonotone, hmoulin.1, hbb4⟩

/-! ### Formalization-notes counterexamples (`main.tex:450` and `main.tex:506`) -/

/-- Exact evaluation of Algorithm 2 on any 1-facility, 1-user CIP instance: it selects `{0}` and
sets `y^∅ = c_0 / r_0`, `y^{0} = 0`. -/
private theorem minCostKnapsackPD_one_facility (I : CIPInstance (Fin 1) (Fin 1)) :
    (I.minCostKnapsackPD 0).1 = {0} ∧
      (I.minCostKnapsackPD 0).2 ∅ = I.cost 0 / I.req 0 ∧
      (I.minCostKnapsackPD 0).2 {0} = 0 := by
  obtain ⟨hreach, hterm⟩ := I.minCostKnapsackPD_reach 0
  have hX : (I.minCostKnapsackPD 0).1 = {0} := by
    have hne : (I.minCostKnapsackPD 0).1 ≠ ∅ := by
      intro hemp
      rw [hemp, I.residualReq_empty] at hterm
      exact (I.req_pos 0).ne' hterm
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hne
    fin_cases i
    ext x
    fin_cases x
    simpa using hi
  obtain ⟨⟨hy_nn, _⟩, hsupp, htight⟩ := hreach.invariants
  have hy_self : (I.minCostKnapsackPD 0).2 {0} = 0 := by
    by_contra hne
    have hss := hsupp {0} hne
    rw [hX] at hss
    exact hss.ne rfl
  have htight0 : I.singleUserDualLoad 0 (I.minCostKnapsackPD 0).2 0 = I.cost 0 := by
    exact htight 0 (by rw [hX]; exact Finset.mem_singleton_self 0)
  have hallS : ∀ S : Finset (Fin 1), S = ∅ ∨ S = {0} := by
    intro S
    by_cases h0 : (0 : Fin 1) ∈ S
    · right; ext x; fin_cases x; simpa using h0
    · left; ext x; fin_cases x; simpa using h0
  have hload0 : I.singleUserDualLoad 0 (I.minCostKnapsackPD 0).2 0 =
      I.req 0 * (I.minCostKnapsackPD 0).2 ∅ := by
    rw [I.singleUserDualLoad_eq_sum, Finset.sum_eq_single (∅ : Finset (Fin 1))]
    · rw [I.residualContrib_of_notMem (Finset.notMem_empty 0), I.residualReq_empty]
      have hfeas0 : I.req 0 ≤ I.contrib 0 0 := by
        simpa [Fin.sum_univ_one] using I.feasible 0
      rw [min_eq_right hfeas0]
    · intro S _ hS
      rcases hallS S with rfl | rfl
      · exact False.elim (hS rfl)
      · simp
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hload0] at htight0
  have hr_ne : I.req 0 ≠ 0 := (I.req_pos 0).ne'
  have hy0 : (I.minCostKnapsackPD 0).2 ∅ = I.cost 0 / I.req 0 := by
    rw [eq_div_iff hr_ne, mul_comm]
    exact htight0
  exact ⟨hX, hy0, hy_self⟩

/-- **Formalization-note counterexample 1 (`main.tex:450` cost-recovery failure)**: on the
1-facility, 1-user CIP with `c_0 = 10`, `r_0 = 10`, `a_{0,0} = 10`, the literal pseudocode
expression `alg1LiteralShare` (`(1 / (2 Δ)) ∑_{S ⊆ F} y^S_j`) evaluates to `1 / 2`, strictly
violating the claimed cost-recovery bound `(1 / (2 Δ)) * c(X) = 5`. -/
theorem counterexample_alg1_literal_line450_costRecovery :
    ∃ (I : CIPInstance (Fin 1) (Fin 1)),
      let S : Finset (Fin 1) := Finset.univ
      I.colSparsityOn S = 1 ∧
        I.solCost (I.crossMonotoneFacilities S) = 10 ∧
        ∑ j ∈ S, I.alg1LiteralShare S j <
          (1 / (2 * (I.colSparsityOn S : ℝ))) * I.solCost (I.crossMonotoneFacilities S) := by
  let I : CIPInstance (Fin 1) (Fin 1) :=
    { cost := fun _ => 10
      req := fun _ => 10
      contrib := fun _ _ => 10
      cost_pos := fun _ => by norm_num
      req_pos := fun _ => by norm_num
      contrib_nonneg := fun _ _ => by norm_num
      feasible := fun _ => by simp }
  refine ⟨I, ?_⟩
  dsimp only
  have hpd := minCostKnapsackPD_one_facility I
  have hΔ : I.colSparsityOn Finset.univ = 1 := by
    have hpos : 0 < I.colSparsityOn Finset.univ :=
      I.colSparsityOn_pos_of_nonempty Finset.univ_nonempty
    have hle : I.colSparsityOn Finset.univ ≤ 1 :=
      (I.colSparsityOn_le_card Finset.univ).trans (by simp)
    omega
  have hX : I.crossMonotoneFacilities Finset.univ = {0} := by
    ext i
    fin_cases i
    refine iff_of_true ?_ (Finset.mem_singleton_self 0)
    exact I.minCostKnapsackPD_subset_crossMonotoneFacilities (Finset.mem_univ 0)
      (by rw [hpd.1]; exact Finset.mem_singleton_self 0)
  have hcost : I.solCost (I.crossMonotoneFacilities Finset.univ) = 10 := by
    rw [hX, I.solCost_eq_sum]
    simp [I]
  have hsum_dual : ∑ T : Finset (Fin 1), I.crossMonotoneDual Finset.univ T 0 = 1 := by
    have hallS : ∀ T : Finset (Fin 1), T = ∅ ∨ T = {0} := by
      intro T
      by_cases h0 : (0 : Fin 1) ∈ T
      · right; ext x; fin_cases x; simpa using h0
      · left; ext x; fin_cases x; simpa using h0
    rw [Finset.sum_eq_single (∅ : Finset (Fin 1))]
    · simp only [CIPInstance.crossMonotoneDual, Finset.mem_univ, ↓reduceIte, hΔ, Nat.cast_one,
        div_one, hpd.2.1]
      dsimp [I]; norm_num
    · intro T _ hT
      rcases hallS T with rfl | rfl
      · exact False.elim (hT rfl)
      · simp [CIPInstance.crossMonotoneDual, hpd.2.2]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  refine ⟨hΔ, hcost, ?_⟩
  rw [Fin.sum_univ_one]
  unfold CIPInstance.alg1LiteralShare
  rw [hsum_dual, hΔ, hcost]
  norm_num

/-- **Formalization-note counterexample 2 (`main.tex:450` core-property failure)**: on the
1-facility, 1-user CIP with `c_0 = 1`, `r_0 = 1 / 10`, `a_{0,0} = 1 / 10`, the literal
pseudocode expression `alg1LiteralShare` evaluates to `5 > 1 = c*_{0}`, violating the core
property. -/
theorem counterexample_alg1_literal_line450_core :
    ∃ (I : CIPInstance (Fin 1) (Fin 1)),
      ¬ I.toCostSharingGame.IsCoreFeasible (I.alg1LiteralShare Finset.univ) := by
  let I : CIPInstance (Fin 1) (Fin 1) :=
    { cost := fun _ => 1
      req := fun _ => 1 / 10
      contrib := fun _ _ => 1 / 10
      cost_pos := fun _ => by norm_num
      req_pos := fun _ => by norm_num
      contrib_nonneg := fun _ _ => by norm_num
      feasible := fun _ => by simp }
  refine ⟨I, fun hcore => ?_⟩
  have hpd := minCostKnapsackPD_one_facility I
  have hΔ : I.colSparsityOn Finset.univ = 1 := by
    have hpos : 0 < I.colSparsityOn Finset.univ :=
      I.colSparsityOn_pos_of_nonempty Finset.univ_nonempty
    have hle : I.colSparsityOn Finset.univ ≤ 1 :=
      (I.colSparsityOn_le_card Finset.univ).trans (by simp)
    omega
  have hsum_dual : ∑ T : Finset (Fin 1), I.crossMonotoneDual Finset.univ T 0 = 10 := by
    have hallS : ∀ T : Finset (Fin 1), T = ∅ ∨ T = {0} := by
      intro T
      by_cases h0 : (0 : Fin 1) ∈ T
      · right; ext x; fin_cases x; simpa using h0
      · left; ext x; fin_cases x; simpa using h0
    rw [Finset.sum_eq_single (∅ : Finset (Fin 1))]
    · simp only [CIPInstance.crossMonotoneDual, Finset.mem_univ, ↓reduceIte, hΔ, Nat.cast_one,
        div_one, hpd.2.1]
      dsimp [I]; norm_num
    · intro T _ hT
      rcases hallS T with rfl | rfl
      · exact False.elim (hT rfl)
      · simp [CIPInstance.crossMonotoneDual, hpd.2.2]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hle_core := hcore Finset.univ
  have hmin_le : I.toCostSharingGame.cost Finset.univ ≤ 1 := by
    rw [I.toCostSharingGame_cost]
    calc
      I.minCost Finset.univ ≤ I.solCost Finset.univ := I.minCost_le (I.isFeasibleFor_univ _)
      _ = 1 := by rw [I.solCost_eq_sum, Fin.sum_univ_one]
  have hshare : ∑ j ∈ (Finset.univ : Finset (Fin 1)), I.alg1LiteralShare Finset.univ j = 5 := by
    rw [Fin.sum_univ_one]
    unfold CIPInstance.alg1LiteralShare
    rw [hsum_dual, hΔ]
    norm_num
  linarith

/-- **Formalization-note counterexample 3 (`main.tex:506` binary-contribution exactness requires
integer requirements)**: with binary contributions `a_{0,0} = a_{1,0} = 1`, unit costs
`c_0 = c_1 = 1`, and fractional requirement `r_0 = 3 / 2`, Algorithm 2 returns a solution of cost
`2` while its `(KC-DP)` dual objective is `3 / 2 < 2`, showing exactness fails without the
integrality condition `r_j ∈ ℕ`. -/
theorem counterexample_binary_fractional_req_not_exact :
    ∃ (I : CIPInstance (Fin 2) (Fin 1)),
      (∀ (i : Fin 2) (j : Fin 1), I.contrib i j = 0 ∨ I.contrib i j = 1) ∧
        I.singleUserDualObj 0 (I.minCostKnapsackPD 0).2 <
          I.solCost (I.minCostKnapsackPD 0).1 := by
  let I : CIPInstance (Fin 2) (Fin 1) :=
    { cost := fun _ => 1
      req := fun _ => 3 / 2
      contrib := fun _ _ => 1
      cost_pos := fun _ => by norm_num
      req_pos := fun _ => by norm_num
      contrib_nonneg := fun _ _ => by norm_num
      feasible := fun _ => by rw [Fin.sum_univ_two]; norm_num }
  refine ⟨I, fun _ _ => Or.inr rfl, ?_⟩
  obtain ⟨hreach, hterm⟩ := I.minCostKnapsackPD_reach 0
  obtain ⟨⟨hy_nn, hy_dual⟩, hsupp, htight⟩ := hreach.invariants
  -- Both facilities must be opened to achieve total contribution `≥ 3 / 2`.
  have hX_univ : (I.minCostKnapsackPD 0).1 = Finset.univ := by
    have hcov := (I.residualReq_eq_zero_iff _ 0).1 hterm
    have hcard : (3 / 2 : ℝ) ≤ ((I.minCostKnapsackPD 0).1.card : ℝ) := by
      simpa [I] using hcov
    have h2 : 2 ≤ (I.minCostKnapsackPD 0).1.card := by
      by_contra hlt
      have hle1 : (I.minCostKnapsackPD 0).1.card ≤ 1 := by omega
      have hreal : ((I.minCostKnapsackPD 0).1.card : ℝ) ≤ 1 := by exact_mod_cast hle1
      linarith
    exact Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa using h2))
  have hcost : I.solCost (I.minCostKnapsackPD 0).1 = 2 := by
    rw [hX_univ, I.solCost_eq_sum, Fin.sum_univ_two]
    dsimp [I]; norm_num
  -- Every single-user dual-feasible `y` for this instance has objective `≤ 3 / 2`:
  -- summing the two dual constraints gives `2 * y^∅ + (1/2) * (y^{0} + y^{1}) ≤ 2`,
  -- while `obj = (3/2) * y^∅ + (1/2) * (y^{0} + y^{1})`.
  have hobj_le : I.singleUserDualObj 0 (I.minCostKnapsackPD 0).2 ≤ 3 / 2 := by
    let y := (I.minCostKnapsackPD 0).2
    have hsub_all : (Finset.univ : Finset (Finset (Fin 2))) =
        {∅, {(0 : Fin 2)}, {(1 : Fin 2)}, Finset.univ} := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
      · right; right; right; ext x; fin_cases x <;> simpa using ‹_›
      · right; left; ext x; fin_cases x <;> simpa using ‹_›
      · right; right; left; ext x; fin_cases x <;> simpa using ‹_›
      · left; ext x; fin_cases x <;> simpa using ‹_›
    have hr0 : I.residualReq ∅ 0 = 3 / 2 := by rw [I.residualReq_empty]
    have hr1 : I.residualReq ({(0 : Fin 2)} : Finset (Fin 2)) 0 = 1 / 2 := by
      rw [I.residualReq_eq]; dsimp [I]; norm_num
    have hr2 : I.residualReq ({(1 : Fin 2)} : Finset (Fin 2)) 0 = 1 / 2 := by
      rw [I.residualReq_eq]; dsimp [I]; norm_num
    have hrU : I.residualReq (Finset.univ : Finset (Fin 2)) 0 = 0 := by
      rw [I.residualReq_eq, Fin.sum_univ_two]; dsimp [I]; norm_num
    have ha_empty_0 : I.residualContrib ∅ 0 0 = 1 := by
      rw [I.residualContrib_of_notMem (Finset.notMem_empty 0), hr0]; dsimp [I]; norm_num
    have ha_empty_1 : I.residualContrib ∅ 1 0 = 1 := by
      rw [I.residualContrib_of_notMem (Finset.notMem_empty 1), hr0]; dsimp [I]; norm_num
    have ha_s0_1 : I.residualContrib ({(0 : Fin 2)} : Finset (Fin 2)) 1 0 = 1 / 2 := by
      have h1not : (1 : Fin 2) ∉ ({(0 : Fin 2)} : Finset (Fin 2)) := by simp
      rw [I.residualContrib_of_notMem h1not, hr1]; dsimp [I]; norm_num
    have ha_s1_0 : I.residualContrib ({(1 : Fin 2)} : Finset (Fin 2)) 0 0 = 1 / 2 := by
      have h0not : (0 : Fin 2) ∉ ({(1 : Fin 2)} : Finset (Fin 2)) := by simp
      rw [I.residualContrib_of_notMem h0not, hr2]; dsimp [I]; norm_num
    have hsum4 : ∀ f : Finset (Fin 2) → ℝ,
        ∑ S : Finset (Fin 2), f S = f ∅ + f {0} + f {1} + f Finset.univ := by
      intro f
      rw [hsub_all]
      have hne1 : (∅ : Finset (Fin 2)) ∉ ({({0} : Finset (Fin 2)), {1}, Finset.univ} :
          Finset (Finset (Fin 2))) := by decide
      have hne2 : ({0} : Finset (Fin 2)) ∉ ({({1} : Finset (Fin 2)), Finset.univ} :
          Finset (Finset (Fin 2))) := by decide
      have hne3 : ({1} : Finset (Fin 2)) ∉ ({(Finset.univ : Finset (Fin 2))} :
          Finset (Finset (Fin 2))) := by decide
      rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
        Finset.sum_singleton]
      ring
    have hc0 : y ∅ + (1 / 2) * y {1} ≤ 1 := by
      have h := hy_dual 0
      rw [I.singleUserDualLoad_eq_sum, hsum4] at h
      rw [ha_empty_0, I.residualContrib_of_mem (Finset.mem_singleton_self 0), ha_s1_0,
        I.residualContrib_of_mem (Finset.mem_univ 0)] at h
      dsimp [I] at h
      linarith
    have hc1 : y ∅ + (1 / 2) * y {0} ≤ 1 := by
      have h := hy_dual 1
      rw [I.singleUserDualLoad_eq_sum, hsum4] at h
      rw [ha_empty_1, ha_s0_1, I.residualContrib_of_mem (Finset.mem_singleton_self 1),
        I.residualContrib_of_mem (Finset.mem_univ 1)] at h
      dsimp [I] at h
      linarith
    have hobj_eq : I.singleUserDualObj 0 y = (3 / 2) * y ∅ + (1 / 2) * y {0} + (1 / 2) * y {1} := by
      rw [I.singleUserDualObj_eq_sum, hsum4, hr0, hr1, hr2, hrU]
      ring
    have hy0_nn : 0 ≤ y ∅ := hy_nn ∅
    have hys0_nn : 0 ≤ y {0} := hy_nn {0}
    have hys1_nn : 0 ≤ y {1} := hy_nn {1}
    -- From `hc0` and `hc1`, `2 * y ∅ + (1/2) * y {0} + (1/2) * y {1} ≤ 2`, and `y ∅ ≤ 1`,
    -- wait: if `y ∅ = 0, y {0} = 2, y {1} = 2`, obj = 2!
    -- For the Algorithm 2 dual specifically, `y ∅ = 1` because `∅` is raised first to `1`!
    -- Wait: let's extract `y ∅ = 1` directly from the trace `hreach`!
    have hstep_tight : y ∅ = 1 := by
      have hreach' : ∀ (X : Finset (Fin 2)) (y' : Finset (Fin 2) → ℝ),
          I.KnapsackPDReach 0 X y' → X = Finset.univ → y' ∅ = 1 := by
        intro X y' hr_trace hX_eq
        cases hr_trace with
        | base =>
          have h0 := congrArg Finset.card hX_eq
          simp at h0
        | @step X₀ y₀ iStar δ hprev hres hiStar_notMem hiStar_pos hδ_nonneg hfeas htight_s =>
          have hcardX₀ : X₀.card = 1 := by
            have hcard_ins : (insert iStar X₀).card = 2 := by
              rw [hX_eq]; rfl
            rw [Finset.card_insert_of_notMem hiStar_notMem] at hcard_ins
            omega
          cases hprev with
          | base => simp at hcardX₀
          | @step X₁ y₁ jStar δ₁ hprev₁ hres₁ hjStar_notMem hjStar_pos hδ₁_nn hfeas₁ htight₁ =>
            have hcardX₁ : X₁.card = 0 := by
              rw [Finset.card_insert_of_notMem hjStar_notMem] at hcardX₀
              omega
            have hX₁_empty : X₁ = ∅ := Finset.card_eq_zero.1 hcardX₁
            subst hX₁_empty
            have hy₁_zero : y₁ = 0 := by
              ext S
              by_contra hne
              have hss := hprev₁.invariants.2.1 S hne
              exact Finset.not_ssubset_empty S hss
            subst hy₁_zero
            have hδ₁_eq : δ₁ = 1 := by
              rw [I.singleUserDualLoad_zero, zero_add] at htight₁
              have ha_j : I.residualContrib ∅ jStar 0 = 1 := by
                rw [I.residualContrib_of_notMem (Finset.notMem_empty jStar), hr0]
                dsimp [I]; norm_num
              rw [ha_j] at htight₁
              dsimp [I] at htight₁
              linarith
            have hne_ins : (∅ : Finset (Fin 2)) ≠ insert jStar ∅ :=
              (Finset.insert_nonempty jStar ∅).ne_empty.symm
            rw [Function.update_of_ne hne_ins, Function.update_self, hδ₁_eq]
      exact hreach' (I.minCostKnapsackPD 0).1 y hreach hX_univ
    rw [hobj_eq]
    linarith
  rw [hcost]
  linarith

end Papers.arxiv_2309_16914
