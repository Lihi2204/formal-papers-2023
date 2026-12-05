module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mendes Oulamara, Alex Auvolat, "An
   algorithm for geo-distributed and redundant storage in Garage", arXiv:2302.13798,
   https://arxiv.org/abs/2302.13798. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13798.FlowCharacterization
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Nat.Cast.Basic

/-!
# Transfer Load Minimization and Negative Cycles (`arXiv:2302.13798`, Section 2.3)

This module bridges the residual weighted graph `G_f` of Section 2.3 with the minimum-cost flow
framework `Cslib.Algorithms.Lean.MaxFlow.MinCostFlow` and proves **Proposition 2** (`main.tex`,
lines 256–282) and **Proposition 3** (`main.tex`, lines 286–298).

## Main results

* `Cluster.cycleWeight_eq_walkCost`: on every positive-capacity residual arc list of `G_f`, the
  paper's cycle weight `w(γ)` equals the residual walk cost of `transferCost C α'` in
  `CostNetwork.ofNetwork`.
* `Cluster.flowDist_eq_flowCost_add`: exact identity
  `d(f, α') = f.flowCost (transferCost C α') + ∑ p, #(α' p)`.
* `Cluster.proposition_two`, `Cluster.proposition_two_flow`: **Proposition 2** (`main.tex`,
  lines 256–282) — for any feasible flow `f` and simple cycle `γ` in `G_f`,
  `d(f + γ, f') - d(f, f') = w(γ)`.
* `Cluster.proposition_three`, `Cluster.proposition_three_flow`: **Proposition 3** (`main.tex`,
  lines 286–298) — for any maximal flow `f`, `G_f` contains a negative simple cycle iff there
  exists a maximal flow `f*` with `d(f*, f') < d(f, f')`.
* `Cluster.optimal_assignment_of_no_negCycle`: absence of negative cycles in `G_f` for a full-value
  flow `f` implies that `assignmentOfFlow f` minimizes transfer distance among all realizable
  assignments at partition size `s > 0`.
-/

public section

namespace Papers.arxiv_2302_13798

open Finset
open Cslib.Algorithms.Lean.MaxFlow

section TransferCostBridge

variable {Node Zone Part : Type*} [Fintype Node] [Fintype Zone] [Fintype Part]
variable [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]

/-- For any list of positive-capacity residual arcs `γ` in `G_f`, the paper's cycle weight `w(γ)`
equals `(C.transferCostNetwork s α' f.value).walkCost γ`. -/
theorem Cluster.cycleWeight_eq_walkCost (C : Cluster Node Zone Part) {s : ℕ}
    (f : (C.flowNetwork s).Flow) (α' : Part → Finset Node)
    {γ : List (ResArc (Vertex Node Zone Part))}
    (hpos : ∀ a ∈ γ, 0 < (f.toCostFlow (C.transferCost α')).resCap a) :
    C.cycleWeight f α' γ = (C.transferCostNetwork s α' f.value).walkCost γ := by
  rw [Cluster.cycleWeight_eq_sum_map]
  simp only [CostNetwork.walkCost]
  congr 1
  exact List.map_congr_left fun a ha ↦ C.resGraphWeight_eq_resCost f α' (hpos a ha)

/-- Exact algebraic relation between transfer distance `d(f, α')` and linear flow cost
`f.flowCost (transferCost C α')`: they differ by the `f`-independent constant `∑ p, #(α' p)`. -/
theorem Cluster.flowDist_eq_flowCost_add (C : Cluster Node Zone Part) {s : ℕ}
    (f : (C.flowNetwork s).Flow) (α' : Part → Finset Node) :
    (C.flowDist f α' : ℤ) =
      f.flowCost (C.transferCost α') + ∑ p : Part, ((α' p).card : ℤ) := by
  rw [C.flowCost_transferCost_eq_sum f α', ← Finset.sum_add_distrib,
    C.flowDist_eq_assignmentDist, assignmentDist_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsymm : ((symmDiff (C.assignmentOfFlow f p) (α' p)).card : ℤ) =
      ∑ n : Node,
        if (f (.partZone p (C.zone n)) (.node n) = 1) ≠ (n ∈ α' p) then (1 : ℤ) else 0 := by
    have hcard : (symmDiff (C.assignmentOfFlow f p) (α' p)).card =
        (Finset.univ.filter fun n : Node ↦
          (f (.partZone p (C.zone n)) (.node n) = 1) ≠ (n ∈ α' p)).card := by
      congr 1
      ext n
      simp only [Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Cluster.mem_assignmentOfFlow_iff]
      by_cases h1 : f (.partZone p (C.zone n)) (.node n) = 1 <;>
        by_cases h2 : n ∈ α' p <;> simp [h1, h2]
    rw [hcard, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> simp
  have hcard' : ((α' p).card : ℤ) = ∑ n : Node, if n ∈ α' p then (1 : ℤ) else 0 := by
    have h : (α' p).card = (Finset.univ.filter fun n : Node ↦ n ∈ α' p).card := by
      simp
    rw [h, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> simp
  rw [hsymm, hcard', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hle := C.flow_partZone_node_le_one f p (C.zone n) n
  have h01 : f (.partZone p (C.zone n)) (.node n) = 0 ∨
      f (.partZone p (C.zone n)) (.node n) = 1 := by omega
  rcases h01 with hf0 | hf1
  · by_cases hn : n ∈ α' p <;> simp [hf0, hn]
  · by_cases hn : n ∈ α' p <;> simp [hf1, hn]

/-- Upper bound `d(f, α') ≤ 2 · ρ_N · P` (`main.tex`, Section 2.3, line 319). -/
theorem Cluster.flowDist_le_two_mul_rhoN_mul_card (C : Cluster Node Zone Part) {s : ℕ}
    (hs : 0 < s) {f : (C.flowNetwork s).Flow}
    (hval : f.value = (C.rhoN * Fintype.card Part : ℤ))
    {α' : Part → Finset Node} (hα' : ∀ p, (α' p).card = C.rhoN) :
    C.flowDist f α' ≤ 2 * C.rhoN * Fintype.card Part := by
  rw [C.flowDist_eq_assignmentDist]
  exact assignmentDist_le_two_mul_of_card_eq
    ((C.isRealizable_iff s _).mp (C.isRealizable_assignmentOfFlow hs hval)).1 hα'

/-! ### Proposition 2 (`main.tex`, lines 256–282) -/

/-- **Proposition 2** (`main.tex`, lines 256–282): Given a feasible flow `f` in `G(s)`, a simple
cycle `γ` in `G_f`, and a reference assignment `α'`, pushing one unit of flow along `γ` changes the
transfer distance by exactly the cycle weight: `d(f + γ, α') - d(f, α') = w(γ)`. -/
theorem Cluster.proposition_two (C : Cluster Node Zone Part) {s : ℕ}
    (f : (C.flowNetwork s).Flow) (α' : Part → Finset Node)
    (γ : List (ResArc (Vertex Node Zone Part))) (hγ : C.IsResidualSimpleCycle f γ) :
    (C.flowDist (C.pushCycle f γ hγ) α' : ℤ) - (C.flowDist f α' : ℤ) =
      C.cycleWeight f α' γ := by
  have hγ' : (f.toCostFlow (C.transferCost α')).IsResCycle γ :=
    (C.isResidualSimpleCycle_iff_toCostFlow f (C.transferCost α')).mp hγ
  have hpos : ∀ a ∈ γ, 0 < (f.toCostFlow (C.transferCost α')).resCap a :=
    fun a ha ↦ CostNetwork.Flow.pos_resCap_of_mem_isResCycle hγ' ha
  have h1 : ∀ a ∈ γ, 1 ≤ (f.toCostFlow (C.transferCost α')).resCap a :=
    fun a ha ↦ Nat.succ_le_of_lt (hpos a ha)
  have hcancel := CostNetwork.Flow.totalCost_cancelCycle
    (f.toCostFlow (C.transferCost α')) hγ' h1
  have hcost_push := C.pushCycle_flowCost f (C.transferCost α') γ hγ hγ' h1
  have hcost_f : f.flowCost (C.transferCost α') =
      (f.toCostFlow (C.transferCost α')).totalCost := rfl
  rw [C.flowDist_eq_flowCost_add (C.pushCycle f γ hγ) α',
    C.flowDist_eq_flowCost_add f α', C.cycleWeight_eq_walkCost f α' hpos,
    C.transferCostNetwork_eq]
  simp only [add_sub_add_right_eq_sub, hcost_push, hcost_f]
  simpa only [one_nsmul] using hcancel

/-- **Proposition 2** (`main.tex`, lines 256–282), flow-to-flow formulation:
`d(f + γ, f') - d(f, f') = w(γ)`. -/
theorem Cluster.proposition_two_flow (C : Cluster Node Zone Part) {s s' : ℕ}
    (f : (C.flowNetwork s).Flow) (f' : (C.flowNetwork s').Flow)
    (γ : List (ResArc (Vertex Node Zone Part))) (hγ : C.IsResidualSimpleCycle f γ) :
    (C.flowFlowDist (C.pushCycle f γ hγ) f' : ℤ) - (C.flowFlowDist f f' : ℤ) =
      C.cycleWeightOfFlow f f' γ := by
  rw [C.flowFlowDist_eq, C.flowFlowDist_eq, C.cycleWeightOfFlow_eq]
  exact C.proposition_two f (C.assignmentOfFlow f') γ hγ

/-! ### Proposition 3 (`main.tex`, lines 286–298) -/

/-- **Proposition 3** (`main.tex`, lines 286–298): For any maximal flow `f` in `G(s)`, the residual
graph `G_f` contains a negative-weight simple cycle if and only if there exists a maximal flow `f*`
in `G(s)` with strictly smaller transfer distance `d(f*, α') < d(f, α')`. -/
theorem Cluster.proposition_three (C : Cluster Node Zone Part) {s : ℕ}
    {f : (C.flowNetwork s).Flow} (hf : f.IsMaxFlow) (α' : Part → Finset Node) :
    (∃ γ : List (ResArc (Vertex Node Zone Part)),
        C.IsResidualSimpleCycle f γ ∧ C.cycleWeight f α' γ < 0) ↔
      ∃ fStar : (C.flowNetwork s).Flow,
        fStar.IsMaxFlow ∧ C.flowDist fStar α' < C.flowDist f α' := by
  have hklein := Network.Flow.isMinCostOfValue_iff_not_exists_negCycle (C.transferCost α') f
  have hneg_iff :
      (∃ γ : List (ResArc (Vertex Node Zone Part)),
          C.IsResidualSimpleCycle f γ ∧ C.cycleWeight f α' γ < 0) ↔
        ¬ f.IsMinCostOfValue (C.transferCost α') := by
    rw [hklein, not_not]
    constructor
    · rintro ⟨γ, hγ, hw⟩
      have hγ' : (f.toCostFlow (C.transferCost α')).IsResCycle γ :=
        (C.isResidualSimpleCycle_iff_toCostFlow f (C.transferCost α')).mp hγ
      have hpos : ∀ a ∈ γ, 0 < (f.toCostFlow (C.transferCost α')).resCap a :=
        fun a ha ↦ CostNetwork.Flow.pos_resCap_of_mem_isResCycle hγ' ha
      have heq := C.cycleWeight_eq_walkCost f α' hpos
      rw [C.transferCostNetwork_eq] at heq
      exact ⟨γ, hγ', heq ▸ hw⟩
    · rintro ⟨γ, hγ', hw⟩
      have hγ : C.IsResidualSimpleCycle f γ :=
        (C.isResidualSimpleCycle_iff_toCostFlow f (C.transferCost α')).mpr hγ'
      have hpos : ∀ a ∈ γ, 0 < (f.toCostFlow (C.transferCost α')).resCap a :=
        fun a ha ↦ CostNetwork.Flow.pos_resCap_of_mem_isResCycle hγ' ha
      have heq := C.cycleWeight_eq_walkCost f α' hpos
      rw [C.transferCostNetwork_eq] at heq
      exact ⟨γ, hγ, heq.symm ▸ hw⟩
  rw [hneg_iff]
  unfold Network.Flow.IsMinCostOfValue
  push Not
  constructor
  · rintro ⟨g, hval, hlt⟩
    refine ⟨g, fun h ↦ hval.symm ▸ hf h, ?_⟩
    have hdg := C.flowDist_eq_flowCost_add g α'
    have hdf := C.flowDist_eq_flowCost_add f α'
    omega
  · rintro ⟨g, hg_max, hlt⟩
    refine ⟨g, le_antisymm (hf g) (hg_max f), ?_⟩
    have hdg := C.flowDist_eq_flowCost_add g α'
    have hdf := C.flowDist_eq_flowCost_add f α'
    omega

/-- **Proposition 3** (`main.tex`, lines 286–298), flow-to-flow formulation: `G_f` contains a
negative simple cycle iff there exists a maximal flow `f*` with `d(f*, f') < d(f, f')`. -/
theorem Cluster.proposition_three_flow (C : Cluster Node Zone Part) {s s' : ℕ}
    {f : (C.flowNetwork s).Flow} (hf : f.IsMaxFlow) (f' : (C.flowNetwork s').Flow) :
    (∃ γ : List (ResArc (Vertex Node Zone Part)),
        C.IsResidualSimpleCycle f γ ∧ C.cycleWeightOfFlow f f' γ < 0) ↔
      ∃ fStar : (C.flowNetwork s).Flow,
        fStar.IsMaxFlow ∧ C.flowFlowDist fStar f' < C.flowFlowDist f f' := by
  simp only [Cluster.cycleWeightOfFlow_eq, Cluster.flowFlowDist_eq]
  exact C.proposition_three hf (C.assignmentOfFlow f')

/-- Optimality transfer to assignments: if `f` is a full-value flow in `G(s)` (`s > 0`) whose
residual graph `G_f` has no negative simple cycle, then `C.assignmentOfFlow f` minimizes transfer
distance `assignmentDist · α'` among all assignments realizable at partition size `s`. -/
theorem Cluster.optimal_assignment_of_no_negCycle (C : Cluster Node Zone Part) {s : ℕ}
    (hs : 0 < s) {f : (C.flowNetwork s).Flow}
    (hval : f.value = (C.rhoN * Fintype.card Part : ℤ)) (α' : Part → Finset Node)
    (hno : ¬ ∃ γ : List (ResArc (Vertex Node Zone Part)),
        C.IsResidualSimpleCycle f γ ∧ C.cycleWeight f α' γ < 0) :
    ∀ β : Part → Finset Node, C.IsRealizable s β →
      assignmentDist (C.assignmentOfFlow f) α' ≤ assignmentDist β α' := by
  intro β hβ
  have hf_max : f.IsMaxFlow := C.isMaxFlow_of_value_eq hval
  obtain ⟨g, hg_max, _, hg_match⟩ := (C.proposition_one hs β).mp hβ
  have hge : ¬ C.flowDist g α' < C.flowDist f α' := fun hlt ↦
    hno ((C.proposition_three hf_max α').mpr ⟨g, hg_max, hlt⟩)
  have hβ_eq : C.assignmentOfFlow g = β :=
    (C.matchesAssignment_iff_assignmentOfFlow_eq g β).mp hg_match
  have hle : C.flowDist f α' ≤ C.flowDist g α' := Nat.le_of_not_lt hge
  rw [C.flowDist_eq_assignmentDist, C.flowDist_eq_assignmentDist, hβ_eq] at hle
  exact hle

end TransferCostBridge

end Papers.arxiv_2302_13798
