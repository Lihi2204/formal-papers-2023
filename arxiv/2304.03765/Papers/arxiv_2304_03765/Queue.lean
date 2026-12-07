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

public import Papers.arxiv_2304_03765.BilevelFormulation

/-!
# MDP Design: Queue Design and Admissions Control (Section 3.3)

Formalization of Section 3.3 (`\label{sec:examples}`, lines 499–523) of
Seth Brown, Saumya Sinha, and Andrew Schaefer,
*Markov Decision Process Design: A Framework for Integrating Strategic and Operational Decisions*
(`arXiv:2304.03765v4`), embedding multi-type integer server procurement under per-type and aggregate
capacity limits into `MdpDesignProgram`, modeling finite-capacity multiclass queue states
(`QueueState`) and operational admissions control (`MulticlassQueueModel`), decomposing the
operational server-operating, service-reward, and overflow-penalty cost structure into affine form
(`queueAssignmentImmediateCost`), modeling server-capacity excess penalties
(`queueServerExcess`, `augmentedQueueCost`), and establishing bilevel optimistic/pessimistic
coincidence, global concavity/continuity, and non-degenerate witnesses.

## Main declarations

- `Papers.arxiv_2304_03765.QueueDesign`,
  `Papers.arxiv_2304_03765.QueueDesign.WellFormed`,
  `Papers.arxiv_2304_03765.QueueDesign.toMdpDesignProgram`,
  `Papers.arxiv_2304_03765.QueueDesign.WellFormed.toMdpDesignProgram`,
  `Papers.arxiv_2304_03765.QueueDesign.isDesignFeasible_toMdpDesignProgram_iff`,
  `Papers.arxiv_2304_03765.QueueState`,
  `Papers.arxiv_2304_03765.MulticlassQueueModel`,
  `Papers.arxiv_2304_03765.MulticlassQueueModel.WellFormed`,
  `Papers.arxiv_2304_03765.MulticlassQueueModel.toQueueDesign`,
  `Papers.arxiv_2304_03765.MulticlassQueueModel.WellFormed.toQueueDesign`.
- `Papers.arxiv_2304_03765.queueAssignmentImmediateCost`,
  `Papers.arxiv_2304_03765.queueAssignmentImmediateCost_eq_affine`,
  `Papers.arxiv_2304_03765.queueAssignmentImmediateCost_eq_immediateCost`,
  `MulticlassQueueModel.immediateCost_eq_queueAssignmentImmediateCost`,
  `Papers.arxiv_2304_03765.queueServerExcess`,
  `MulticlassQueueModel.augmentedQueueCost`,
  `MulticlassQueueModel.augmentedQueueCost_eq_of_feasible`,
  `MulticlassQueueModel.convexOn_augmentedQueueCost`.
- `Papers.arxiv_2304_03765.queueBilevelObj`,
  `Papers.arxiv_2304_03765.IsQueueBilevelFeasible`,
  `Papers.arxiv_2304_03765.queueBilevelFeasibleSet`,
  `Papers.arxiv_2304_03765.IsQueueBilevelOptimal`,
  `Papers.arxiv_2304_03765.isQueueBilevelFeasible_iff_toMdpDesignProgram`,
  `Papers.arxiv_2304_03765.queueBilevelFeasibleSet_eq_bilevelFeasibleSet`,
  `Papers.arxiv_2304_03765.queueBilevelObj_eq_bilevelObj`,
  `Papers.arxiv_2304_03765.isQueueBilevelFeasible_iff_eq_optValue`,
  `Papers.arxiv_2304_03765.isQueueBilevelOptimal_iff_isDesignOptimal`,
  `Papers.arxiv_2304_03765.queue_optimistic_eq_pessimistic`,
  `Papers.arxiv_2304_03765.concaveOn_queue_designObjective`,
  `Papers.arxiv_2304_03765.continuous_queue_designObjective`.
- `Papers.arxiv_2304_03765.sampleQueueDesign`,
  `Papers.arxiv_2304_03765.wellFormed_and_feasible_sampleQueueDesign`,
  `Papers.arxiv_2304_03765.sampleQueueDesign_witness`,
  `Papers.arxiv_2304_03765.sampleMulticlassQueueModel`,
  `Papers.arxiv_2304_03765.wellFormed_sampleMulticlassQueueModel`,
  `Papers.arxiv_2304_03765.sampleMulticlassQueueModel_augmentedCost_witness`.

## Source correspondence

- `main-notemplate.tex`:
  - Section 3.3 (`\label{sec:examples}`, lines 499–523):
    `QueueDesign`, `QueueDesign.WellFormed`, `QueueDesign.toMdpDesignProgram`,
    `QueueDesign.WellFormed.toMdpDesignProgram`,
    `QueueDesign.isDesignFeasible_toMdpDesignProgram_iff`, `QueueState`, `MulticlassQueueModel`,
    `MulticlassQueueModel.WellFormed`, `MulticlassQueueModel.toQueueDesign`,
    `MulticlassQueueModel.WellFormed.toQueueDesign`, `queueAssignmentImmediateCost`,
    `queueAssignmentImmediateCost_eq_affine`, `queueAssignmentImmediateCost_eq_immediateCost`,
    `MulticlassQueueModel.immediateCost_eq_queueAssignmentImmediateCost`, `queueServerExcess`,
    `MulticlassQueueModel.augmentedQueueCost`,
    `MulticlassQueueModel.augmentedQueueCost_eq_of_feasible`,
    `MulticlassQueueModel.convexOn_augmentedQueueCost`,
    `queueBilevelObj`, `IsQueueBilevelFeasible`, `queueBilevelFeasibleSet`,
    `IsQueueBilevelOptimal`, `isQueueBilevelFeasible_iff_toMdpDesignProgram`,
    `queueBilevelFeasibleSet_eq_bilevelFeasibleSet`, `queueBilevelObj_eq_bilevelObj`,
    `isQueueBilevelFeasible_iff_eq_optValue`, `isQueueBilevelOptimal_iff_isDesignOptimal`,
    `queue_optimistic_eq_pessimistic`, `concaveOn_queue_designObjective`,
    `continuous_queue_designObjective`, `sampleQueueDesign`,
    `wellFormed_and_feasible_sampleQueueDesign`, `sampleQueueDesign_witness`,
    `sampleMulticlassQueueModel`, `wellFormed_sampleMulticlassQueueModel`,
    `sampleMulticlassQueueModel_augmentedCost_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03765

open Finset Matrix
open scoped BigOperators

/-! ### 1. Section 3.3 Queue Design Structure and Embedding -/

section QueueStructure

/-- Section 3.3 queue design and admissions control problem: choose nonnegative integer server
counts `x : N → ℝ` bounded entrywise by `maxPerType` and in total by `maxTotalServers`. -/
@[ext]
structure QueueDesign (N K : Type*) (S A : K → Type*) where
  /-- One-time recruitment and training cost `c_i` per server of type `i ∈ N`. -/
  recruitCost : N → ℝ
  /-- Maximum allowable number `r_i` of servers of type `i ∈ N`. -/
  maxPerType : N → ℝ
  /-- Maximum total number `t` of servers across all types. -/
  maxTotalServers : ℝ
  /-- Scenario occurrence probabilities `q_k`. -/
  scenarioProb : K → ℝ
  /-- Scenario-dependent queue and service transition kernel `p^k`. -/
  transition : ∀ k, S k → A k → S k → ℝ
  /-- Affine operational cost/reward coefficient `f_{s,a}^k` on server counts `x`. -/
  costCoeff : ∀ k, S k → A k → N → ℝ
  /-- Constant immediate operational cost/reward term `g_{s,a}^k`. -/
  costConst : ∀ k, S k → A k → ℝ
  /-- Scenario-dependent discount factor `λ_k`. -/
  discount : K → ℝ
  /-- Initial queue-occupancy distribution `α^k` in scenario `k`. -/
  initDist : ∀ k, S k → ℝ

/-- Regularity assumptions for a `QueueDesign` instance. -/
structure QueueDesign.WellFormed {N K : Type*} {S A : K → Type*}
    [Fintype K] [∀ k, Fintype (S k)] (Q : QueueDesign N K S A) : Prop where
  /-- Scenario probabilities are strictly positive. -/
  scenarioProb_pos : ∀ k, 0 < Q.scenarioProb k
  /-- Scenario probabilities sum to `1`. -/
  sum_scenarioProb_eq_one : ∑ k, Q.scenarioProb k = 1
  /-- Discount factors are strictly positive. -/
  discount_pos : ∀ k, 0 < Q.discount k
  /-- Discount factors are strictly less than `1`. -/
  discount_lt_one : ∀ k, Q.discount k < 1
  /-- Each scenario transition family is a row-stochastic MDP transition kernel. -/
  transition_kernel : ∀ k, ProbabilityTheory.IsMDPTransitionKernel (Q.transition k)
  /-- Initial queue state weights are nonnegative in every scenario. -/
  initDist_nonneg : ∀ k s, 0 ≤ Q.initDist k s
  /-- Initial queue state weights sum to `1` in every scenario. -/
  sum_initDist_eq_one : ∀ k, ∑ s, Q.initDist k s = 1

/-- Embedding of a `QueueDesign` into `MdpDesignProgram` with pure nonnegative integer
constraints `x ∈ intPoints N`, `0 ≤ x`, `x ≤ Q.maxPerType`, and `∑ i, x i ≤ Q.maxTotalServers`. -/
def QueueDesign.toMdpDesignProgram {N K : Type*} {S A : K → Type*} [Fintype N]
    (Q : QueueDesign N K S A) : MdpDesignProgram Empty N K S A where
  designCost := Q.recruitCost
  constraintMat := 0
  constraintRhs := 0
  feasibleSet :=
    {x | x ∈ intPoints N ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ Q.maxPerType i) ∧
      ∑ i, x i ≤ Q.maxTotalServers}
  intIndices := Set.univ
  scenarioProb := Q.scenarioProb
  transition := Q.transition
  costCoeff := Q.costCoeff
  costConst := Q.costConst
  discount := Q.discount
  initDist := Q.initDist

namespace QueueDesign

section Projections

variable {N K : Type*} {S A : K → Type*} [Fintype N] (Q : QueueDesign N K S A)

/-- First-stage recruitment cost of `Q.toMdpDesignProgram`. -/
@[simp]
theorem toMdpDesignProgram_designCost :
    Q.toMdpDesignProgram.designCost = Q.recruitCost := by
  rfl

/-- First-stage constraint matrix of `Q.toMdpDesignProgram`. -/
@[simp]
theorem toMdpDesignProgram_constraintMat :
    Q.toMdpDesignProgram.constraintMat = 0 := by
  rfl

/-- First-stage constraint right-hand side of `Q.toMdpDesignProgram`. -/
@[simp]
theorem toMdpDesignProgram_constraintRhs :
    Q.toMdpDesignProgram.constraintRhs = 0 := by
  rfl

/-- First-stage feasible set of `Q.toMdpDesignProgram`. -/
@[simp]
theorem toMdpDesignProgram_feasibleSet :
    Q.toMdpDesignProgram.feasibleSet =
      {x | x ∈ intPoints N ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ Q.maxPerType i) ∧
        ∑ i, x i ≤ Q.maxTotalServers} := by
  rfl

/-- Integer-constrained coordinate set of `Q.toMdpDesignProgram`. -/
@[simp]
theorem toMdpDesignProgram_intIndices :
    Q.toMdpDesignProgram.intIndices = Set.univ := by
  rfl

/-- Scenario probability vector of `Q.toMdpDesignProgram`. -/
@[simp]
theorem toMdpDesignProgram_scenarioProb :
    Q.toMdpDesignProgram.scenarioProb = Q.scenarioProb := by
  rfl

/-- Scenario transition kernel of `Q.toMdpDesignProgram`. -/
@[simp]
theorem toMdpDesignProgram_transition :
    Q.toMdpDesignProgram.transition = Q.transition := by
  rfl

/-- Immediate-cost design coefficient of `Q.toMdpDesignProgram`. -/
@[simp]
theorem toMdpDesignProgram_costCoeff :
    Q.toMdpDesignProgram.costCoeff = Q.costCoeff := by
  rfl

/-- Immediate-cost constant term of `Q.toMdpDesignProgram`. -/
@[simp]
theorem toMdpDesignProgram_costConst :
    Q.toMdpDesignProgram.costConst = Q.costConst := by
  rfl

/-- Scenario discount factor of `Q.toMdpDesignProgram`. -/
@[simp]
theorem toMdpDesignProgram_discount :
    Q.toMdpDesignProgram.discount = Q.discount := by
  rfl

/-- Scenario initial queue-occupancy distribution of `Q.toMdpDesignProgram`. -/
@[simp]
theorem toMdpDesignProgram_initDist :
    Q.toMdpDesignProgram.initDist = Q.initDist := by
  rfl

end Projections

/-- A well-formed `QueueDesign` induces a well-formed `MdpDesignProgram`. -/
theorem WellFormed.toMdpDesignProgram {N K : Type*} {S A : K → Type*}
    [Fintype N] [Fintype K] [∀ k, Fintype (S k)] {Q : QueueDesign N K S A} (hQ : Q.WellFormed) :
    Q.toMdpDesignProgram.WellFormed where
  feasible_subset_mixedInt _ hx := by
    rw [toMdpDesignProgram_feasibleSet, Set.mem_ofPred_eq] at hx
    rw [toMdpDesignProgram_intIndices, mixedIntPoints_univ]
    exact hx.1
  scenarioProb_pos := hQ.scenarioProb_pos
  sum_scenarioProb_eq_one := hQ.sum_scenarioProb_eq_one
  discount_pos := hQ.discount_pos
  discount_lt_one := hQ.discount_lt_one
  transition_kernel := hQ.transition_kernel
  initDist_nonneg := hQ.initDist_nonneg
  sum_initDist_eq_one := hQ.sum_initDist_eq_one

/-- Feasibility characterization for `QueueDesign.toMdpDesignProgram`. -/
theorem isDesignFeasible_toMdpDesignProgram_iff {N K : Type*} {S A : K → Type*}
    [Fintype N] (Q : QueueDesign N K S A) (x : N → ℝ) :
    Q.toMdpDesignProgram.IsDesignFeasible x ↔
      x ∈ intPoints N ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ Q.maxPerType i) ∧
        ∑ i, x i ≤ Q.maxTotalServers := by
  simp only [MdpDesignProgram.isDesignFeasible_iff, toMdpDesignProgram_constraintMat,
    toMdpDesignProgram_constraintRhs, toMdpDesignProgram_feasibleSet, Set.mem_ofPred_eq,
    Matrix.zero_mulVec, true_and]

end QueueDesign

/-- Finite-capacity multiclass queue state `q : J → ℕ` recording waiting customer counts across
classes `j ∈ J` subject to total queue capacity `∑ j, q j ≤ cap`. -/
@[expose]
def QueueState (J : Type*) [Fintype J] (cap : ℕ) : Type _ :=
  {q : J → ℕ // ∑ j, q j ≤ cap}

@[ext]
theorem QueueState.ext {J : Type*} [Fintype J] {cap : ℕ} {a b : QueueState J cap}
    (h : ∀ j, a.1 j = b.1 j) : a = b :=
  Subtype.ext (funext h)

noncomputable instance instFintypeQueueState (J : Type*) [Fintype J] (cap : ℕ) :
    Fintype (QueueState J cap) := by
  classical
  exact Fintype.ofInjective
    (fun (q : QueueState J cap) (j : J) ↦
      (⟨q.1 j,
        Nat.lt_succ_of_le
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans q.2)⟩ :
        Fin (cap + 1)))
    (by
      intro a b h
      ext j
      exact Fin.val_eq_of_eq (congr_fun h j))

instance instNonemptyQueueState (J : Type*) [Fintype J] (cap : ℕ) :
    Nonempty (QueueState J cap) :=
  ⟨⟨0, by simp⟩⟩

/-- Section 3.3 multiclass discrete-time queue design and admissions control model with
customer classes `J`, queue capacity `cap`, server types `N`, scenarios `K`, and action spaces
`A k`. -/
@[ext]
structure MulticlassQueueModel (N J : Type*) [Fintype N] [Fintype J] (cap : ℕ)
    (K : Type*) (A : K → Type*) where
  /-- One-time recruitment and training cost `c_i` per server of type `i ∈ N`. -/
  recruitCost : N → ℝ
  /-- Maximum allowable number `r_i` of servers of type `i ∈ N`. -/
  maxPerType : N → ℝ
  /-- Maximum total number `t` of servers across all types. -/
  maxTotalServers : ℝ
  /-- Scenario occurrence probabilities `q_k`. -/
  scenarioProb : K → ℝ
  /-- Time-discretized arrival rate `η_j^k` of type-`j` customers in scenario `k`. -/
  arrivalRate : K → J → ℝ
  /-- Penalty `p^k` incurred when arriving customers are turned away at capacity. -/
  overflowPenalty : K → ℝ
  /-- Per-period operating cost `o_i^k` of a type-`i` server in scenario `k`. -/
  operatingCost : K → N → ℝ
  /-- Probability `p_{ij}^k` that a type-`i` server successfully serves a type-`j` customer. -/
  successProb : K → N → J → ℝ
  /-- Reward `r_{ij}^k` earned when a type-`i` server successfully serves a type-`j` customer. -/
  serviceReward : K → N → J → ℝ
  /-- Big-`M` penalty coefficient `M_i^k` on excess server assignments in scenario `k`. -/
  serverCapPenaltyBigM : K → N → ℝ
  /-- Assignment intensity `a_{ij}^k` of type-`j` customers to type-`i` servers under action `a`.
  -/
  assign : ∀ k, A k → N → J → ℝ
  /-- Overflow quantity turned away in queue state `s` under action `a` in scenario `k`. -/
  overflow : ∀ k, QueueState J cap → A k → ℝ
  /-- Scenario-dependent queue occupancy transition kernel `p^k(s' | s, a)`. -/
  transition : ∀ k, QueueState J cap → A k → QueueState J cap → ℝ
  /-- Scenario-dependent discount factor `λ_k`. -/
  discount : K → ℝ
  /-- Initial queue-occupancy distribution `α^k` in scenario `k`. -/
  initDist : K → QueueState J cap → ℝ

/-- Regularity assumptions for a `MulticlassQueueModel` instance. -/
structure MulticlassQueueModel.WellFormed {N J : Type*} [Fintype N] [Fintype J] {cap : ℕ}
    {K : Type*} {A : K → Type*} [Fintype K] (M : MulticlassQueueModel N J cap K A) : Prop where
  /-- Scenario probabilities are strictly positive. -/
  scenarioProb_pos : ∀ k, 0 < M.scenarioProb k
  /-- Scenario probabilities sum to `1`. -/
  sum_scenarioProb_eq_one : ∑ k, M.scenarioProb k = 1
  /-- Discount factors are strictly positive. -/
  discount_pos : ∀ k, 0 < M.discount k
  /-- Discount factors are strictly less than `1`. -/
  discount_lt_one : ∀ k, M.discount k < 1
  /-- Each scenario transition family is a row-stochastic MDP transition kernel. -/
  transition_kernel : ∀ k, ProbabilityTheory.IsMDPTransitionKernel (M.transition k)
  /-- Initial queue state weights are nonnegative in every scenario. -/
  initDist_nonneg : ∀ k s, 0 ≤ M.initDist k s
  /-- Initial queue state weights sum to `1` in every scenario. -/
  sum_initDist_eq_one : ∀ k, ∑ s, M.initDist k s = 1

/-- Embedding of a `MulticlassQueueModel` into `QueueDesign` with state spaces `QueueState J cap`
and affine operational cost `∑ i, o_i^k x_i + p^k * overflow - ∑ i, ∑ j, a_{ij} p_{ij}^k r_{ij}^k`.
-/
def MulticlassQueueModel.toQueueDesign {N J : Type*} [Fintype N] [Fintype J] {cap : ℕ}
    {K : Type*} {A : K → Type*} (M : MulticlassQueueModel N J cap K A) :
    QueueDesign N K (fun _ ↦ QueueState J cap) A where
  recruitCost := M.recruitCost
  maxPerType := M.maxPerType
  maxTotalServers := M.maxTotalServers
  scenarioProb := M.scenarioProb
  transition := M.transition
  costCoeff k _ _ i := M.operatingCost k i
  costConst k s a :=
    M.overflowPenalty k * M.overflow k s a -
      ∑ i, ∑ j, M.assign k a i j * M.successProb k i j * M.serviceReward k i j
  discount := M.discount
  initDist := M.initDist

namespace MulticlassQueueModel

section Projections

variable {N J : Type*} [Fintype N] [Fintype J] {cap : ℕ} {K : Type*} {A : K → Type*}
  (M : MulticlassQueueModel N J cap K A)

/-- Recruitment cost of `M.toQueueDesign`. -/
@[simp]
theorem toQueueDesign_recruitCost : M.toQueueDesign.recruitCost = M.recruitCost := by
  rfl

/-- Per-type server upper bound of `M.toQueueDesign`. -/
@[simp]
theorem toQueueDesign_maxPerType : M.toQueueDesign.maxPerType = M.maxPerType := by
  rfl

/-- Aggregate server upper bound of `M.toQueueDesign`. -/
@[simp]
theorem toQueueDesign_maxTotalServers : M.toQueueDesign.maxTotalServers = M.maxTotalServers := by
  rfl

/-- Scenario probability vector of `M.toQueueDesign`. -/
@[simp]
theorem toQueueDesign_scenarioProb : M.toQueueDesign.scenarioProb = M.scenarioProb := by
  rfl

/-- Scenario transition kernel of `M.toQueueDesign`. -/
@[simp]
theorem toQueueDesign_transition : M.toQueueDesign.transition = M.transition := by
  rfl

/-- Immediate-cost design coefficient of `M.toQueueDesign`. -/
@[simp]
theorem toQueueDesign_costCoeff (k : K) (s : QueueState J cap) (a : A k) (i : N) :
    M.toQueueDesign.costCoeff k s a i = M.operatingCost k i := by
  rfl

/-- Immediate-cost constant term of `M.toQueueDesign`. -/
@[simp]
theorem toQueueDesign_costConst (k : K) (s : QueueState J cap) (a : A k) :
    M.toQueueDesign.costConst k s a =
      M.overflowPenalty k * M.overflow k s a -
        ∑ i, ∑ j, M.assign k a i j * M.successProb k i j * M.serviceReward k i j := by
  rfl

/-- Scenario discount factor of `M.toQueueDesign`. -/
@[simp]
theorem toQueueDesign_discount : M.toQueueDesign.discount = M.discount := by
  rfl

/-- Scenario initial queue-occupancy distribution of `M.toQueueDesign`. -/
@[simp]
theorem toQueueDesign_initDist : M.toQueueDesign.initDist = M.initDist := by
  rfl

end Projections

/-- A well-formed `MulticlassQueueModel` induces a well-formed `QueueDesign`. -/
theorem WellFormed.toQueueDesign {N J : Type*} [Fintype N] [Fintype J] {cap : ℕ}
    {K : Type*} {A : K → Type*} [Fintype K] {M : MulticlassQueueModel N J cap K A}
    (hM : M.WellFormed) :
    M.toQueueDesign.WellFormed where
  scenarioProb_pos := hM.scenarioProb_pos
  sum_scenarioProb_eq_one := hM.sum_scenarioProb_eq_one
  discount_pos := hM.discount_pos
  discount_lt_one := hM.discount_lt_one
  transition_kernel := hM.transition_kernel
  initDist_nonneg := hM.initDist_nonneg
  sum_initDist_eq_one := hM.sum_initDist_eq_one

end MulticlassQueueModel

end QueueStructure

/-! ### 2. Section 3.3 Operational Server Cost, Service Reward, and Overflow Penalty -/

section QueueImmediateCost

/-- Immediate one-period operational cost less expected service reward in Section 3.3
(lines 520–523): per-server operating cost `∑ i, o_i x_i`, minus expected service reward
`∑ i, ∑ j, a_{i,j} p_{i,j} r_{i,j}` across server types `i ∈ N` and customer classes `j ∈ J`,
plus overflow rejection penalty `p * overflow`. -/
def queueAssignmentImmediateCost {N J : Type*} [Fintype N] [Fintype J]
    (opCost : N → ℝ) (successProb reward : N → J → ℝ) (overflowPenalty : ℝ)
    (assign : N → J → ℝ) (overflow : ℝ) (x : N → ℝ) : ℝ :=
  (∑ i, opCost i * x i) - (∑ i, ∑ j, assign i j * successProb i j * reward i j) +
    overflowPenalty * overflow

/-- Definitional formula for `queueAssignmentImmediateCost`. -/
lemma queueAssignmentImmediateCost_def {N J : Type*} [Fintype N] [Fintype J]
    (opCost : N → ℝ) (successProb reward : N → J → ℝ) (overflowPenalty : ℝ)
    (assign : N → J → ℝ) (overflow : ℝ) :
    queueAssignmentImmediateCost opCost successProb reward overflowPenalty assign overflow =
      fun x ↦ (∑ i, opCost i * x i) -
        (∑ i, ∑ j, assign i j * successProb i j * reward i j) +
        overflowPenalty * overflow := by
  rfl

/-- Pointwise evaluation of `queueAssignmentImmediateCost`. -/
@[simp, grind =]
lemma queueAssignmentImmediateCost_apply {N J : Type*} [Fintype N] [Fintype J]
    (opCost : N → ℝ) (successProb reward : N → J → ℝ) (overflowPenalty : ℝ)
    (assign : N → J → ℝ) (overflow : ℝ) (x : N → ℝ) :
    queueAssignmentImmediateCost opCost successProb reward overflowPenalty assign overflow x =
      (∑ i, opCost i * x i) - (∑ i, ∑ j, assign i j * successProb i j * reward i j) +
        overflowPenalty * overflow := by
  rfl

/-- Affine decomposition of the Section 3.3 operational cost less expected reward as
`opCost ⬝ᵥ x + (overflowPenalty * overflow - ∑ i, ∑ j, assign i j * successProb i j * reward i j)`.
-/
theorem queueAssignmentImmediateCost_eq_affine {N J : Type*} [Fintype N] [Fintype J]
    (opCost : N → ℝ) (successProb reward : N → J → ℝ) (overflowPenalty : ℝ)
    (assign : N → J → ℝ) (overflow : ℝ) (x : N → ℝ) :
    queueAssignmentImmediateCost opCost successProb reward overflowPenalty assign overflow x =
      opCost ⬝ᵥ x +
        (overflowPenalty * overflow -
          ∑ i, ∑ j, assign i j * successProb i j * reward i j) := by
  rw [queueAssignmentImmediateCost_apply, dotProduct]
  ring

/-- Identification of `Q.toMdpDesignProgram.immediateCost k s a x` with
`queueAssignmentImmediateCost` when `Q.costCoeff k s a = opCost` and `Q.costConst k s a` captures
overflow penalty less expected service reward. -/
theorem queueAssignmentImmediateCost_eq_immediateCost {N K J : Type*} {S A : K → Type*}
    [Fintype N] [Fintype J] (Q : QueueDesign N K S A) (k : K) (s : S k) (a : A k)
    (opCost : N → ℝ) (successProb reward : N → J → ℝ) (overflowPenalty : ℝ)
    (assign : N → J → ℝ) (overflow : ℝ)
    (hcoeff : Q.costCoeff k s a = opCost)
    (hconst : Q.costConst k s a =
      overflowPenalty * overflow - ∑ i, ∑ j, assign i j * successProb i j * reward i j)
    (x : N → ℝ) :
    Q.toMdpDesignProgram.immediateCost k s a x =
      queueAssignmentImmediateCost opCost successProb reward overflowPenalty assign overflow x := by
  rw [MdpDesignProgram.immediateCost_apply, QueueDesign.toMdpDesignProgram_costCoeff,
    QueueDesign.toMdpDesignProgram_costConst, hcoeff, hconst,
    ← queueAssignmentImmediateCost_eq_affine]

/-- Unconditional identification of `M.toQueueDesign.toMdpDesignProgram.immediateCost` with
`queueAssignmentImmediateCost`. -/
theorem MulticlassQueueModel.immediateCost_eq_queueAssignmentImmediateCost
    {N J : Type*} [Fintype N] [Fintype J] {cap : ℕ} {K : Type*} {A : K → Type*}
    (M : MulticlassQueueModel N J cap K A) (k : K) (s : QueueState J cap) (a : A k)
    (x : N → ℝ) :
    M.toQueueDesign.toMdpDesignProgram.immediateCost k s a x =
      queueAssignmentImmediateCost (M.operatingCost k) (M.successProb k) (M.serviceReward k)
        (M.overflowPenalty k) (M.assign k a) (M.overflow k s a) x :=
  queueAssignmentImmediateCost_eq_immediateCost M.toQueueDesign k s a
    (M.operatingCost k) (M.successProb k) (M.serviceReward k) (M.overflowPenalty k)
    (M.assign k a) (M.overflow k s a) rfl rfl x

/-- Server-capacity excess `(assignTotal - xVal)^+ = max 0 (assignTotal - xVal)` when assigned
customers exceed installed servers `xVal`. -/
def queueServerExcess (assignTotal xVal : ℝ) : ℝ := max 0 (assignTotal - xVal)

/-- Definitional formula for `queueServerExcess`. -/
lemma queueServerExcess_def (assignTotal xVal : ℝ) :
    queueServerExcess assignTotal xVal = max 0 (assignTotal - xVal) := by rfl

/-- Pointwise evaluation of `queueServerExcess`. -/
@[simp, grind =]
lemma queueServerExcess_apply (assignTotal xVal : ℝ) :
    queueServerExcess assignTotal xVal = max 0 (assignTotal - xVal) := by rfl

/-- `queueServerExcess` vanishes iff `assignTotal ≤ xVal`. -/
theorem queueServerExcess_eq_zero_iff (assignTotal xVal : ℝ) :
    queueServerExcess assignTotal xVal = 0 ↔ assignTotal ≤ xVal := by
  rw [queueServerExcess_apply, max_eq_left_iff, sub_nonpos]

/-- Immediate queue cost augmented with convex piecewise-linear server-capacity excess penalties
`∑ i, M.serverCapPenaltyBigM k i * (∑ j, M.assign k a i j - x i)^+`. -/
def MulticlassQueueModel.augmentedQueueCost {N J : Type*} [Fintype N] [Fintype J] {cap : ℕ}
    {K : Type*} {A : K → Type*} (M : MulticlassQueueModel N J cap K A) (k : K)
    (s : QueueState J cap) (a : A k) (x : N → ℝ) : ℝ :=
  M.toQueueDesign.toMdpDesignProgram.immediateCost k s a x +
    ∑ i, M.serverCapPenaltyBigM k i * queueServerExcess (∑ j, M.assign k a i j) (x i)

/-- Pointwise evaluation of `MulticlassQueueModel.augmentedQueueCost`. -/
@[simp, grind =]
lemma MulticlassQueueModel.augmentedQueueCost_apply {N J : Type*} [Fintype N] [Fintype J]
    {cap : ℕ} {K : Type*} {A : K → Type*} (M : MulticlassQueueModel N J cap K A) (k : K)
    (s : QueueState J cap) (a : A k) (x : N → ℝ) :
    M.augmentedQueueCost k s a x =
      M.toQueueDesign.toMdpDesignProgram.immediateCost k s a x +
        ∑ i, M.serverCapPenaltyBigM k i * queueServerExcess (∑ j, M.assign k a i j) (x i) := by
  rfl

/-- `MulticlassQueueModel.augmentedQueueCost` equals `immediateCost` whenever assigned customer
counts respect server capacities `∀ i, ∑ j, M.assign k a i j ≤ x i`. -/
theorem MulticlassQueueModel.augmentedQueueCost_eq_of_feasible {N J : Type*} [Fintype N]
    [Fintype J] {cap : ℕ} {K : Type*} {A : K → Type*} (M : MulticlassQueueModel N J cap K A)
    (k : K) (s : QueueState J cap) (a : A k) {x : N → ℝ}
    (hx : ∀ i, ∑ j, M.assign k a i j ≤ x i) :
    M.augmentedQueueCost k s a x = M.toQueueDesign.toMdpDesignProgram.immediateCost k s a x := by
  have hex : ∑ i, M.serverCapPenaltyBigM k i * queueServerExcess (∑ j, M.assign k a i j) (x i) =
      0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [(queueServerExcess_eq_zero_iff _ _).mpr (hx i), mul_zero]
  rw [augmentedQueueCost_apply, hex, add_zero]

/-- Global convexity of `x ↦ M.augmentedQueueCost k s a x` on `ℝ^N` for nonnegative penalty
weights `M.serverCapPenaltyBigM k i ≥ 0`. -/
theorem MulticlassQueueModel.convexOn_augmentedQueueCost {N J : Type*} [Fintype N] [Fintype J]
    {cap : ℕ} {K : Type*} {A : K → Type*} (M : MulticlassQueueModel N J cap K A) (k : K)
    (s : QueueState J cap) (a : A k) (hM : ∀ i, 0 ≤ M.serverCapPenaltyBigM k i) :
    ConvexOn ℝ Set.univ (M.augmentedQueueCost k s a) := by
  have himm : ConvexOn ℝ Set.univ
      (fun x : N → ℝ ↦ M.toQueueDesign.toMdpDesignProgram.immediateCost k s a x) := by
    refine ⟨convex_univ, fun x _ y _ r t _ _ hrt ↦ ?_⟩
    simp only [MdpDesignProgram.immediateCost_apply, smul_eq_mul, dotProduct_add, dotProduct_smul]
    have hc : r * M.toQueueDesign.toMdpDesignProgram.costConst k s a +
        t * M.toQueueDesign.toMdpDesignProgram.costConst k s a =
        M.toQueueDesign.toMdpDesignProgram.costConst k s a := by
      rw [← add_mul, hrt, one_mul]
    linarith
  have hex_i : ∀ i : N, ConvexOn ℝ Set.univ
      (fun x : N → ℝ ↦ M.serverCapPenaltyBigM k i *
        queueServerExcess (∑ j, M.assign k a i j) (x i)) := fun i ↦ by
    refine (ConvexOn.smul (hM i) ((convexOn_const 0 convex_univ).sup ⟨convex_univ, ?_⟩))
    intro x _ y _ r t _ _ hrt
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hc : r * (∑ j, M.assign k a i j) + t * (∑ j, M.assign k a i j) =
        ∑ j, M.assign k a i j := by
      rw [← add_mul, hrt, one_mul]
    linarith
  classical
  have hsum : ∀ t : Finset N, ConvexOn ℝ Set.univ
      (fun x : N → ℝ ↦ ∑ i ∈ t, M.serverCapPenaltyBigM k i *
        queueServerExcess (∑ j, M.assign k a i j) (x i)) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simpa using convexOn_const (0 : ℝ) convex_univ
    | insert i s' hi ih =>
      rw [show (fun x : N → ℝ ↦ ∑ i' ∈ insert i s', M.serverCapPenaltyBigM k i' *
          queueServerExcess (∑ j, M.assign k a i' j) (x i')) =
          fun x ↦ M.serverCapPenaltyBigM k i * queueServerExcess (∑ j, M.assign k a i j) (x i) +
            ∑ i' ∈ s', M.serverCapPenaltyBigM k i' *
              queueServerExcess (∑ j, M.assign k a i' j) (x i') from
        funext fun _ ↦ Finset.sum_insert hi]
      exact (hex_i i).add ih
  exact himm.add (hsum Finset.univ)

end QueueImmediateCost

/-! ### 3. Section 3.3 Bilevel Formulation and Equivalence -/

section QueueBilevel

private lemma queue_optimality_transfer {M N K : Type*} {S A : K → Type*}
    [Fintype M] [Fintype N] [Fintype K] [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
    [∀ k, Nonempty (A k)] {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (obj : (N → ℝ) → (∀ k, S k → ℝ) → ℝ) (feas : (N → ℝ) → (∀ k, S k → ℝ) → Prop)
    (hobj : ∀ x v, obj x v = P.bilevelObj x v) (hfeas : ∀ x v, feas x v ↔ P.IsBilevelFeasible x v)
    (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    (feas x v ∧ IsMinOn (fun p ↦ obj p.1 p.2) {p | feas p.1 p.2} (x, v)) ↔
      P.IsDesignOptimal x ∧ ∀ k, v k = P.optValue k x := by
  refine Iff.trans ?_ (MdpDesignProgram.isBilevelOptimal_iff_isDesignOptimal hP x v)
  rw [MdpDesignProgram.isBilevelOptimal_iff, hfeas]
  refine and_congr_right fun _ ↦ ?_
  have hset : {p : (N → ℝ) × (∀ k, S k → ℝ) | feas p.1 p.2} = P.bilevelFeasibleSet := by
    ext p
    rw [Set.mem_ofPred_eq, MdpDesignProgram.mem_bilevelFeasibleSet_iff, hfeas]
  have hfn : (fun p : (N → ℝ) × (∀ k, S k → ℝ) ↦ obj p.1 p.2) = fun p ↦ P.bilevelObj p.1 p.2 :=
    funext fun p ↦ hobj p.1 p.2
  rw [hset, hfn]

section QueueDefs

variable {N K : Type*} {S A : K → Type*} [Fintype N] (Q : QueueDesign N K S A)

/-- Bilevel objective for the Section 3.3 queue design and control problem. -/
def queueBilevelObj [Fintype K] [∀ k, Fintype (S k)] (x : N → ℝ) (v : ∀ k, S k → ℝ) : ℝ :=
  Q.recruitCost ⬝ᵥ x + ∑ k, Q.scenarioProb k * (Q.initDist k ⬝ᵥ v k)

/-- Definitional formula for `queueBilevelObj`. -/
lemma queueBilevelObj_def [Fintype K] [∀ k, Fintype (S k)] :
    queueBilevelObj Q =
      fun x v ↦ Q.recruitCost ⬝ᵥ x + ∑ k, Q.scenarioProb k * (Q.initDist k ⬝ᵥ v k) := by
  rfl

/-- Pointwise evaluation of `queueBilevelObj`. -/
@[simp, grind =]
lemma queueBilevelObj_apply [Fintype K] [∀ k, Fintype (S k)]
    (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    queueBilevelObj Q x v =
      Q.recruitCost ⬝ᵥ x + ∑ k, Q.scenarioProb k * (Q.initDist k ⬝ᵥ v k) := by
  rfl

/-- Bilevel feasibility predicate for Section 3.3 queue design. -/
def IsQueueBilevelFeasible [∀ k, Fintype (S k)] (x : N → ℝ) (v : ∀ k, S k → ℝ) : Prop :=
  x ∈ intPoints N ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ Q.maxPerType i) ∧
    ∑ i, x i ≤ Q.maxTotalServers ∧ ∀ k, v k ∈ Q.toMdpDesignProgram.bellmanLPArgmax k x

/-- Definitional formula for `IsQueueBilevelFeasible`. -/
lemma isQueueBilevelFeasible_def [∀ k, Fintype (S k)] (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    IsQueueBilevelFeasible Q x v = (x ∈ intPoints N ∧ (∀ i, 0 ≤ x i) ∧
      (∀ i, x i ≤ Q.maxPerType i) ∧ ∑ i, x i ≤ Q.maxTotalServers ∧
        ∀ k, v k ∈ Q.toMdpDesignProgram.bellmanLPArgmax k x) := by
  rfl

/-- Characterization of `IsQueueBilevelFeasible`. -/
@[simp, grind =]
lemma isQueueBilevelFeasible_iff [∀ k, Fintype (S k)]
    (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    IsQueueBilevelFeasible Q x v ↔ x ∈ intPoints N ∧ (∀ i, 0 ≤ x i) ∧
      (∀ i, x i ≤ Q.maxPerType i) ∧ ∑ i, x i ≤ Q.maxTotalServers ∧
        ∀ k, v k ∈ Q.toMdpDesignProgram.bellmanLPArgmax k x :=
  Iff.rfl

/-- Feasible region of the Section 3.3 queue bilevel program in `(x, v)`. -/
def queueBilevelFeasibleSet [∀ k, Fintype (S k)] : Set ((N → ℝ) × (∀ k, S k → ℝ)) :=
  {p | IsQueueBilevelFeasible Q p.1 p.2}

/-- Definitional formula for `queueBilevelFeasibleSet`. -/
lemma queueBilevelFeasibleSet_def [∀ k, Fintype (S k)] :
    queueBilevelFeasibleSet Q = {p | IsQueueBilevelFeasible Q p.1 p.2} := by
  rfl

/-- Membership characterization for `queueBilevelFeasibleSet`. -/
@[simp, grind =]
lemma mem_queueBilevelFeasibleSet_iff [∀ k, Fintype (S k)]
    (p : (N → ℝ) × (∀ k, S k → ℝ)) :
    p ∈ queueBilevelFeasibleSet Q ↔ IsQueueBilevelFeasible Q p.1 p.2 :=
  Iff.rfl

/-- Global optimality predicate for the Section 3.3 queue bilevel program. -/
def IsQueueBilevelOptimal [Fintype K] [∀ k, Fintype (S k)] (x : N → ℝ) (v : ∀ k, S k → ℝ) : Prop :=
  IsQueueBilevelFeasible Q x v ∧
    IsMinOn (fun p ↦ queueBilevelObj Q p.1 p.2) (queueBilevelFeasibleSet Q) (x, v)

/-- Definitional formula for `IsQueueBilevelOptimal`. -/
lemma isQueueBilevelOptimal_def [Fintype K] [∀ k, Fintype (S k)]
    (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    IsQueueBilevelOptimal Q x v = (IsQueueBilevelFeasible Q x v ∧
      IsMinOn (fun p ↦ queueBilevelObj Q p.1 p.2) (queueBilevelFeasibleSet Q) (x, v)) := by
  rfl

/-- Characterization of `IsQueueBilevelOptimal`. -/
@[simp, grind =]
lemma isQueueBilevelOptimal_iff [Fintype K] [∀ k, Fintype (S k)]
    (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    IsQueueBilevelOptimal Q x v ↔ IsQueueBilevelFeasible Q x v ∧
      IsMinOn (fun p ↦ queueBilevelObj Q p.1 p.2) (queueBilevelFeasibleSet Q) (x, v) :=
  Iff.rfl

end QueueDefs

section QueueEquivalence

variable {N K : Type*} {S A : K → Type*} [Fintype N] [∀ k, Fintype (S k)]

/-- Equivalence between `IsQueueBilevelFeasible` and `Q.toMdpDesignProgram.IsBilevelFeasible`. -/
theorem isQueueBilevelFeasible_iff_toMdpDesignProgram (Q : QueueDesign N K S A)
    (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    IsQueueBilevelFeasible Q x v ↔ Q.toMdpDesignProgram.IsBilevelFeasible x v := by
  rw [isQueueBilevelFeasible_iff, MdpDesignProgram.isBilevelFeasible_iff,
    QueueDesign.isDesignFeasible_toMdpDesignProgram_iff, and_assoc, and_assoc, and_assoc]

/-- Set equality between `queueBilevelFeasibleSet` and `Q.toMdpDesignProgram.bilevelFeasibleSet`.
-/
theorem queueBilevelFeasibleSet_eq_bilevelFeasibleSet (Q : QueueDesign N K S A) :
    queueBilevelFeasibleSet Q = Q.toMdpDesignProgram.bilevelFeasibleSet := by
  ext p
  rw [mem_queueBilevelFeasibleSet_iff, MdpDesignProgram.mem_bilevelFeasibleSet_iff,
    isQueueBilevelFeasible_iff_toMdpDesignProgram]

variable [Fintype K]

/-- Exact identification of `queueBilevelObj` with `Q.toMdpDesignProgram.bilevelObj`. -/
theorem queueBilevelObj_eq_bilevelObj (Q : QueueDesign N K S A) (x : N → ℝ)
    (v : ∀ k, S k → ℝ) :
    queueBilevelObj Q x v = Q.toMdpDesignProgram.bilevelObj x v := by
  rw [queueBilevelObj_apply, MdpDesignProgram.bilevelObj_apply,
    QueueDesign.toMdpDesignProgram_designCost, QueueDesign.toMdpDesignProgram_scenarioProb,
    QueueDesign.toMdpDesignProgram_initDist]

variable [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]

/-- Bilevel feasibility in Section 3.3 iff server-count feasibility and optimal values. -/
theorem isQueueBilevelFeasible_iff_eq_optValue {Q : QueueDesign N K S A}
    (hQ : Q.WellFormed) (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    IsQueueBilevelFeasible Q x v ↔
      (x ∈ intPoints N ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ Q.maxPerType i) ∧
        ∑ i, x i ≤ Q.maxTotalServers) ∧ ∀ k, v k = Q.toMdpDesignProgram.optValue k x := by
  rw [isQueueBilevelFeasible_iff_toMdpDesignProgram,
    MdpDesignProgram.isBilevelFeasible_iff_eq_optValue hQ.toMdpDesignProgram,
    QueueDesign.isDesignFeasible_toMdpDesignProgram_iff]

/-- For a well-formed queue program, `(x, v)` is bilevel-optimal iff `x` is design-optimal. -/
theorem isQueueBilevelOptimal_iff_isDesignOptimal {Q : QueueDesign N K S A}
    (hQ : Q.WellFormed) (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    IsQueueBilevelOptimal Q x v ↔
      Q.toMdpDesignProgram.IsDesignOptimal x ∧ ∀ k, v k = Q.toMdpDesignProgram.optValue k x :=
  (isQueueBilevelOptimal_iff Q x v).trans (queue_optimality_transfer hQ.toMdpDesignProgram
    (queueBilevelObj Q) (IsQueueBilevelFeasible Q) (queueBilevelObj_eq_bilevelObj Q)
    (isQueueBilevelFeasible_iff_toMdpDesignProgram Q) x v)

/-- Coincidence of optimistic and pessimistic bilevel evaluations with `designObjective`. -/
theorem queue_optimistic_eq_pessimistic {Q : QueueDesign N K S A}
    (hQ : Q.WellFormed) (x : N → ℝ) :
    sInf ((fun v ↦ queueBilevelObj Q x v) '' Q.toMdpDesignProgram.followerResponseSet x) =
      sSup ((fun v ↦ queueBilevelObj Q x v) '' Q.toMdpDesignProgram.followerResponseSet x) ∧
    sInf ((fun v ↦ queueBilevelObj Q x v) '' Q.toMdpDesignProgram.followerResponseSet x) =
      Q.toMdpDesignProgram.designObjective x ∧
    Q.toMdpDesignProgram.optimisticBilevelObj x = Q.toMdpDesignProgram.pessimisticBilevelObj x := by
  have himg : (fun v ↦ queueBilevelObj Q x v) '' Q.toMdpDesignProgram.followerResponseSet x =
      (fun v ↦ Q.toMdpDesignProgram.bilevelObj x v) ''
        Q.toMdpDesignProgram.followerResponseSet x := by
    ext r
    simp only [Set.mem_image, queueBilevelObj_eq_bilevelObj]
  have hopt := MdpDesignProgram.optimisticBilevelObj_eq_designObjective hQ.toMdpDesignProgram x
  have hpes := MdpDesignProgram.pessimisticBilevelObj_eq_designObjective hQ.toMdpDesignProgram x
  rw [MdpDesignProgram.optimisticBilevelObj_apply] at hopt
  rw [MdpDesignProgram.pessimisticBilevelObj_apply] at hpes
  rw [himg, hopt, hpes]
  exact ⟨rfl, rfl, MdpDesignProgram.optimisticBilevelObj_eq_pessimisticBilevelObj
    hQ.toMdpDesignProgram x⟩

/-- Global concavity of the integrated queue design objective on `ℝ^N`. -/
theorem concaveOn_queue_designObjective {Q : QueueDesign N K S A}
    (hQ : Q.WellFormed) : ConcaveOn ℝ Set.univ Q.toMdpDesignProgram.designObjective :=
  MdpDesignProgram.concaveOn_designObjective hQ.toMdpDesignProgram

/-- Global continuity of the integrated queue design objective on `ℝ^N`. -/
theorem continuous_queue_designObjective {Q : QueueDesign N K S A}
    (hQ : Q.WellFormed) : Continuous Q.toMdpDesignProgram.designObjective :=
  MdpDesignProgram.continuous_designObjective hQ.toMdpDesignProgram

end QueueEquivalence

end QueueBilevel

/-! ### 4. Concrete Non-Degenerate Witness on `sampleQueueDesign` -/

section QueueWitness

/-- Concrete non-degenerate `QueueDesign` instance over `Fin 2` server types and `Fin 2`
scenarios, states, and actions. -/
noncomputable def sampleQueueDesign :
    QueueDesign (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  recruitCost i := if i = 0 then 5 else 7
  maxPerType i := if i = 0 then 3 else 2
  maxTotalServers := 4
  scenarioProb k := if k = 0 then 1 / 3 else 2 / 3
  transition k s a s' :=
    if k = 0 then
      if a = 0 then (if s' = s then 3 / 4 else 1 / 4) else (if s' = 1 then 1 else 0)
    else
      if a = 0 then 1 / 2 else (if s' = 0 then 2 / 3 else 1 / 3)
  costCoeff k s a i := if i = 0 then (if a = 0 then -1 else 1) else (if k = 0 ∧ s = 0 then 2 else 1)
  costConst _ s a := if a = 0 then 4 else (if s = 0 then 2 else 3)
  discount k := if k = 0 then 1 / 2 else 3 / 4
  initDist k s := if k = 0 then (if s = 0 then 1 / 4 else 3 / 4) else 1 / 2

/-- `sampleQueueDesign` is well-formed and feasible at `(2, 1)`. -/
theorem wellFormed_and_feasible_sampleQueueDesign :
    sampleQueueDesign.WellFormed ∧
      sampleQueueDesign.toMdpDesignProgram.IsDesignFeasible
        (fun i : Fin 2 ↦ if i = 0 then 2 else 1) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro k
    fin_cases k <;> norm_num [sampleQueueDesign]
  · norm_num [sampleQueueDesign, Fin.sum_univ_two]
  · intro k
    fin_cases k <;> norm_num [sampleQueueDesign]
  · intro k
    fin_cases k <;> norm_num [sampleQueueDesign]
  · intro k
    rw [ProbabilityTheory.isMDPTransitionKernel_iff]
    intro a
    refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
    · fin_cases k <;> fin_cases s <;> fin_cases a <;> fin_cases s' <;>
        norm_num [sampleQueueDesign]
    · fin_cases k <;> fin_cases s <;> fin_cases a <;>
        norm_num [sampleQueueDesign, Fin.sum_univ_two]
  · intro k s
    fin_cases k <;> fin_cases s <;> norm_num [sampleQueueDesign]
  · intro k
    fin_cases k <;> norm_num [sampleQueueDesign, Fin.sum_univ_two]
  · rw [QueueDesign.isDesignFeasible_toMdpDesignProgram_iff]
    refine ⟨⟨fun i ↦ if i = 0 then 2 else 1, funext fun i ↦ by fin_cases i <;> norm_num⟩,
      fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num [sampleQueueDesign]
    · norm_num [sampleQueueDesign, Fin.sum_univ_two]

private noncomputable def sampleQueueX : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1

private lemma sampleQueue_optValue_const (k : Fin 2) (x : Fin 2 → ℝ) (c : ℝ)
    (hge : ∀ s a, c ≤ sampleQueueDesign.toMdpDesignProgram.immediateCost k s a x +
      sampleQueueDesign.toMdpDesignProgram.discount k * c)
    (hex : ∀ s, ∃ a, sampleQueueDesign.toMdpDesignProgram.immediateCost k s a x +
      sampleQueueDesign.toMdpDesignProgram.discount k * c = c) :
    sampleQueueDesign.toMdpDesignProgram.optValue k x = fun _ ↦ c := by
  have hP := wellFormed_and_feasible_sampleQueueDesign.1.toMdpDesignProgram
  rw [MdpDesignProgram.optValue_def]
  refine (ProbabilityTheory.eq_mdpOptimalValue_of_fixedPt (hP.transition_kernel k) _
    (hP.discount_nonneg k) (hP.discount_lt_one k) ?_).symm
  ext s
  rw [ProbabilityTheory.mdpBellmanValueOp_apply]
  have hrow : ∀ a : Fin 2,
      ∑ s' : Fin 2, sampleQueueDesign.toMdpDesignProgram.transition k s a s' * c = c :=
    fun a ↦ by
      rw [← Finset.sum_mul, (hP.transition_kernel k).sum_eq_one s a, one_mul]
  simp_rw [hrow]
  obtain ⟨a, ha⟩ := hex s
  exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ a)).trans_eq ha)
    (Finset.le_inf' Finset.univ_nonempty _ fun a' _ ↦ hge s a')

private lemma sampleQueue_immediateCost (k s a : Fin 2) :
    sampleQueueDesign.toMdpDesignProgram.immediateCost k s a sampleQueueX =
      if k = 0 then (if a = 0 then (if s = 0 then 4 else 3) else 6)
      else (if a = 0 then 3 else (if s = 0 then 5 else 6)) := by
  rw [MdpDesignProgram.immediateCost_apply, QueueDesign.toMdpDesignProgram_costCoeff,
    QueueDesign.toMdpDesignProgram_costConst, dotProduct, Fin.sum_univ_two]
  dsimp only [sampleQueueX]
  have hc0 : sampleQueueDesign.costCoeff k s a 0 = if a = 0 then -1 else 1 := by rfl
  have hc1 : sampleQueueDesign.costCoeff k s a 1 = if k = 0 ∧ s = 0 then 2 else 1 := by rfl
  have hg : sampleQueueDesign.costConst k s a =
      if a = 0 then 4 else (if s = 0 then 2 else 3) := by rfl
  rw [hc0, hc1, hg]
  fin_cases k <;> fin_cases s <;> fin_cases a <;> norm_num

private lemma sampleQueue_optValue_zero :
    sampleQueueDesign.toMdpDesignProgram.optValue 0 sampleQueueX =
      fun s ↦ if s = 0 then 23 / 3 else 19 / 3 := by
  have hwf := wellFormed_and_feasible_sampleQueueDesign.1.toMdpDesignProgram
  rw [MdpDesignProgram.optValue_def]
  refine (ProbabilityTheory.eq_mdpOptimalValue_of_fixedPt (hwf.transition_kernel 0) _
    (hwf.discount_nonneg 0) (hwf.discount_lt_one 0) ?_).symm
  ext s
  rw [ProbabilityTheory.mdpBellmanValueOp_apply]
  have hd : sampleQueueDesign.toMdpDesignProgram.discount 0 = 1 / 2 := by rfl
  have htr : ∀ s' a s'' : Fin 2, sampleQueueDesign.toMdpDesignProgram.transition 0 s' a s'' =
      if a = 0 then (if s'' = s' then 3 / 4 else 1 / 4) else (if s'' = 1 then 1 else 0) :=
    fun _ _ _ ↦ by rfl
  simp_rw [hd, sampleQueue_immediateCost, htr, Fin.sum_univ_two]
  fin_cases s <;> dsimp <;>
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq (by norm_num))
      (Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ ?_) <;> fin_cases a <;> dsimp <;> norm_num

/-- Concrete witness on `sampleQueueDesign` at `x = (2, 1)`. -/
theorem sampleQueueDesign_witness :
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
    let v : Fin 2 → Fin 2 → ℝ := fun k ↦ sampleQueueDesign.toMdpDesignProgram.optValue k x
    IsQueueBilevelFeasible sampleQueueDesign x v ∧
      sampleQueueDesign.toMdpDesignProgram.IsBilevelFeasible x v ∧
      queueBilevelObj sampleQueueDesign x v = 245 / 9 ∧
      sampleQueueDesign.toMdpDesignProgram.designObjective x = 245 / 9 ∧
      sampleQueueDesign.toMdpDesignProgram.optimisticBilevelObj x =
        sampleQueueDesign.toMdpDesignProgram.pessimisticBilevelObj x ∧
      ConcaveOn ℝ Set.univ sampleQueueDesign.toMdpDesignProgram.designObjective := by
  have hwf := wellFormed_and_feasible_sampleQueueDesign.1
  let v : Fin 2 → Fin 2 → ℝ := fun k ↦ sampleQueueDesign.toMdpDesignProgram.optValue k sampleQueueX
  have hq_feas : IsQueueBilevelFeasible sampleQueueDesign sampleQueueX v :=
    (isQueueBilevelFeasible_iff_toMdpDesignProgram sampleQueueDesign sampleQueueX v).mpr
      ((MdpDesignProgram.isBilevelFeasible_iff_eq_optValue hwf.toMdpDesignProgram _ _).mpr
        ⟨wellFormed_and_feasible_sampleQueueDesign.2, fun _ ↦ rfl⟩)
  have hopt1 : sampleQueueDesign.toMdpDesignProgram.optValue 1 sampleQueueX = fun _ ↦ 12 := by
    have hd : sampleQueueDesign.toMdpDesignProgram.discount 1 = 3 / 4 := by rfl
    refine sampleQueue_optValue_const 1 _ _ (fun s a ↦ ?_) (fun s ↦ ⟨0, ?_⟩) <;>
      rw [sampleQueue_immediateCost, hd] <;> fin_cases s <;>
      first | (norm_num; done) | (fin_cases a <;> norm_num)
  have hobj : queueBilevelObj sampleQueueDesign sampleQueueX v = 245 / 9 := by
    rw [queueBilevelObj_apply, Fin.sum_univ_two]
    simp only [v, sampleQueue_optValue_zero, hopt1, dotProduct, Fin.sum_univ_two]
    dsimp only [sampleQueueX]
    have hc0 : sampleQueueDesign.recruitCost 0 = 5 := by rfl
    have hc1 : sampleQueueDesign.recruitCost 1 = 7 := by rfl
    have hq0 : sampleQueueDesign.scenarioProb 0 = 1 / 3 := by rfl
    have hq1 : sampleQueueDesign.scenarioProb 1 = 2 / 3 := by rfl
    have hi00 : sampleQueueDesign.initDist 0 0 = 1 / 4 := by rfl
    have hi01 : sampleQueueDesign.initDist 0 1 = 3 / 4 := by rfl
    have hi10 : sampleQueueDesign.initDist 1 0 = 1 / 2 := by rfl
    have hi11 : sampleQueueDesign.initDist 1 1 = 1 / 2 := by rfl
    rw [hc0, hc1, hq0, hq1, hi00, hi01, hi10, hi11]
    norm_num
  have hdes : sampleQueueDesign.toMdpDesignProgram.designObjective sampleQueueX = 245 / 9 := by
    rw [← MdpDesignProgram.bilevelObj_eq_designObjective_of_isBilevelFeasible hwf.toMdpDesignProgram
        ((isQueueBilevelFeasible_iff_toMdpDesignProgram _ _ _).mp hq_feas),
      ← queueBilevelObj_eq_bilevelObj, hobj]
  exact ⟨hq_feas, (isQueueBilevelFeasible_iff_toMdpDesignProgram _ _ _).mp hq_feas, hobj, hdes,
    (queue_optimistic_eq_pessimistic hwf sampleQueueX).2.2, concaveOn_queue_designObjective hwf⟩

private def queueStateEquivFin3 : QueueState (Fin 2) 1 ≃ Fin 3 where
  toFun s := if s.1 0 = 1 then 1 else if s.1 1 = 1 then 2 else 0
  invFun i :=
    if i = 0 then ⟨0, by simp⟩
    else if i = 1 then ⟨fun j ↦ if j = 0 then 1 else 0, by norm_num [Fin.sum_univ_two]⟩
    else ⟨fun j ↦ if j = 0 then 0 else 1, by norm_num [Fin.sum_univ_two]⟩
  left_inv s := by
    have hsum : s.1 0 + s.1 1 ≤ 1 := by
      simpa [Fin.sum_univ_two] using s.2
    dsimp only
    by_cases h0 : s.1 0 = 1
    · have h1 : s.1 1 = 0 := by omega
      ext j
      fin_cases j <;> norm_num [h0, h1]
    · by_cases h1 : s.1 1 = 1
      · have h0' : s.1 0 = 0 := by omega
        ext j
        fin_cases j <;> norm_num [h0, h0', h1]
      · have h0' : s.1 0 = 0 := by omega
        have h1' : s.1 1 = 0 := by omega
        ext j
        fin_cases j <;> norm_num [h0', h1']
  right_inv i := by
    fin_cases i <;> norm_num

/-- Concrete non-degenerate `MulticlassQueueModel` instance over `Fin 2` server types, `Fin 2`
customer classes, queue capacity `1`, and `Fin 2` scenarios and actions. -/
noncomputable def sampleMulticlassQueueModel :
    MulticlassQueueModel (Fin 2) (Fin 2) 1 (Fin 2) (fun _ ↦ Fin 2) where
  recruitCost i := if i = 0 then 5 else 7
  maxPerType i := if i = 0 then 3 else 2
  maxTotalServers := 4
  scenarioProb k := if k = 0 then 1 / 3 else 2 / 3
  arrivalRate k j :=
    if k = 0 then (if j = 0 then 1 / 2 else 1 / 3) else (if j = 0 then 2 / 3 else 1 / 4)
  overflowPenalty k := if k = 0 then 6 else 8
  operatingCost k i :=
    if k = 0 then (if i = 0 then 2 else 3) else (if i = 0 then 3 else 4)
  successProb k i j :=
    if k = 0 then (if i = j then 4 / 5 else 1 / 2) else (if i = j then 3 / 4 else 2 / 5)
  serviceReward _ i j :=
    if i = 0 then (if j = 0 then 10 else 6) else (if j = 0 then 7 else 9)
  serverCapPenaltyBigM k i := if k = 0 then 0 else (if i = 0 then 12 else 15)
  assign _ a i j :=
    if a = 0 then (if i = 0 ∧ j = 0 then 1 else 0) else (if i = j then 1 else 0)
  overflow _ s a := if s.1 0 + s.1 1 = 1 ∧ a = 0 then 1 else 0
  transition k s a s' :=
    if k = 0 then
      if a = 0 then
        if s.1 0 = 0 ∧ s.1 1 = 0 then
          if s'.1 0 = 1 then 1 / 4 else if s'.1 1 = 1 then 1 / 4 else 1 / 2
        else
          if s'.1 0 = 1 then 1 / 3 else if s'.1 1 = 1 then 1 / 3 else 1 / 3
      else
        if s'.1 0 = 1 then 1 / 8 else if s'.1 1 = 1 then 1 / 8 else 3 / 4
    else
      if a = 0 then
        if s'.1 0 = 1 then 1 / 2 else if s'.1 1 = 1 then 1 / 4 else 1 / 4
      else
        if s.1 1 = 1 then
          if s'.1 0 = 1 then 1 / 6 else if s'.1 1 = 1 then 1 / 6 else 2 / 3
        else
          if s'.1 0 = 1 then 1 / 4 else if s'.1 1 = 1 then 1 / 4 else 1 / 2
  discount k := if k = 0 then 1 / 2 else 3 / 4
  initDist k s :=
    if k = 0 then
      if s.1 0 = 1 then 1 / 4 else if s.1 1 = 1 then 1 / 4 else 1 / 2
    else
      if s.1 0 = 1 then 1 / 3 else if s.1 1 = 1 then 1 / 3 else 1 / 3

/-- `sampleMulticlassQueueModel` is well-formed, induces a well-formed `QueueDesign`, and is
feasible at `(2, 1)`. -/
theorem wellFormed_sampleMulticlassQueueModel :
    sampleMulticlassQueueModel.WellFormed ∧
      sampleMulticlassQueueModel.toQueueDesign.WellFormed ∧
      sampleMulticlassQueueModel.toQueueDesign.toMdpDesignProgram.IsDesignFeasible
        (fun i : Fin 2 ↦ if i = 0 then 2 else 1) := by
  have hwf : sampleMulticlassQueueModel.WellFormed := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      fin_cases k <;> norm_num [sampleMulticlassQueueModel]
    · norm_num [sampleMulticlassQueueModel, Fin.sum_univ_two]
    · intro k
      fin_cases k <;> norm_num [sampleMulticlassQueueModel]
    · intro k
      fin_cases k <;> norm_num [sampleMulticlassQueueModel]
    · intro k
      rw [ProbabilityTheory.isMDPTransitionKernel_iff]
      intro a
      refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
      · dsimp only [sampleMulticlassQueueModel]
        split_ifs <;> norm_num
      · rw [← Equiv.sum_comp queueStateEquivFin3.symm
          (fun s' ↦ sampleMulticlassQueueModel.transition k s a s'), Fin.sum_univ_three]
        fin_cases k <;> fin_cases a <;>
          dsimp only [sampleMulticlassQueueModel, queueStateEquivFin3] <;>
          norm_num <;> split_ifs <;> norm_num
    · intro k s
      dsimp only [sampleMulticlassQueueModel]
      split_ifs <;> norm_num
    · intro k
      rw [← Equiv.sum_comp queueStateEquivFin3.symm
        (fun s ↦ sampleMulticlassQueueModel.initDist k s), Fin.sum_univ_three]
      fin_cases k <;> dsimp only [sampleMulticlassQueueModel, queueStateEquivFin3] <;> norm_num
  refine ⟨hwf, hwf.toQueueDesign, ?_⟩
  rw [QueueDesign.isDesignFeasible_toMdpDesignProgram_iff]
  refine ⟨⟨fun i ↦ if i = 0 then 2 else 1, funext fun i ↦ by fin_cases i <;> norm_num⟩,
    fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num [MulticlassQueueModel.toQueueDesign, sampleMulticlassQueueModel]
  · norm_num [MulticlassQueueModel.toQueueDesign, sampleMulticlassQueueModel, Fin.sum_univ_two]

/-- Witness on `sampleMulticlassQueueModel` at `x = (2, 1)` verifying unconditional agreement with
`queueAssignmentImmediateCost`, vanishing of excess server penalties on feasible assignments, and
global convexity of `augmentedQueueCost` in `x`. -/
theorem sampleMulticlassQueueModel_augmentedCost_witness :
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
    let s₀ : QueueState (Fin 2) 1 := ⟨0, by simp⟩
    (∀ k s a, sampleMulticlassQueueModel.toQueueDesign.toMdpDesignProgram.immediateCost k s a x =
        queueAssignmentImmediateCost (sampleMulticlassQueueModel.operatingCost k)
          (sampleMulticlassQueueModel.successProb k)
          (sampleMulticlassQueueModel.serviceReward k)
          (sampleMulticlassQueueModel.overflowPenalty k)
          (sampleMulticlassQueueModel.assign k a)
          (sampleMulticlassQueueModel.overflow k s a) x) ∧
      sampleMulticlassQueueModel.augmentedQueueCost 1 s₀ 1 x =
        sampleMulticlassQueueModel.toQueueDesign.toMdpDesignProgram.immediateCost 1 s₀ 1 x ∧
      ConvexOn ℝ Set.univ (sampleMulticlassQueueModel.augmentedQueueCost 1 s₀ 1) := by
  refine ⟨fun k s a ↦
      sampleMulticlassQueueModel.immediateCost_eq_queueAssignmentImmediateCost k s a _,
    sampleMulticlassQueueModel.augmentedQueueCost_eq_of_feasible 1 _ 1 fun i ↦ ?_,
    sampleMulticlassQueueModel.convexOn_augmentedQueueCost 1 _ 1 fun i ↦ ?_⟩
  · fin_cases i <;> norm_num [sampleMulticlassQueueModel, Fin.sum_univ_two]
  · fin_cases i <;> norm_num [sampleMulticlassQueueModel]

end QueueWitness

end Papers.arxiv_2304_03765
