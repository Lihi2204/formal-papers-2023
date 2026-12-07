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
# MDP Design: System Reliability Design (Section 3.1)

Formalization of Section 3.1 (`\label{sec:examples}`, lines 378–421) of
Seth Brown, Saumya Sinha, and Andrew Schaefer,
*Markov Decision Process Design: A Framework for Integrating Strategic and Operational Decisions*
(`arXiv:2304.03765v4`), embedding mixed-integer component procurement under budgetary and
operability constraints into `MdpDesignProgram` and establishing bilevel equivalence,
optimistic/pessimistic coincidence, global concavity/continuity, and a non-degenerate witness.

## Main declarations

- `Papers.arxiv_2304_03765.ReliabilityDesign`,
  `Papers.arxiv_2304_03765.ReliabilityDesign.WellFormed`,
  `Papers.arxiv_2304_03765.ReliabilityDesign.toMdpDesignProgram`,
  `Papers.arxiv_2304_03765.ReliabilityDesign.WellFormed.toMdpDesignProgram`,
  `Papers.arxiv_2304_03765.ReliabilityDesign.isDesignFeasible_toMdpDesignProgram_iff`,
  `Papers.arxiv_2304_03765.ReliabilityDesign.scenarioRecourse_toMdpDesignProgram`,
  `Papers.arxiv_2304_03765.reliabilityProductTransition`,
  `Papers.arxiv_2304_03765.isMDPTransitionKernel_reliabilityProductTransition`,
  `Papers.arxiv_2304_03765.SeriesReliabilitySystem`,
  `Papers.arxiv_2304_03765.SeriesReliabilitySystem.isOperational`,
  `Papers.arxiv_2304_03765.SeriesReliabilitySystem.WellFormed`,
  `Papers.arxiv_2304_03765.SeriesReliabilitySystem.toReliabilityDesign`,
  `Papers.arxiv_2304_03765.SeriesReliabilitySystem.WellFormed.toReliabilityDesign`.
- `Papers.arxiv_2304_03765.reliabilityBilevelObj`,
  `Papers.arxiv_2304_03765.IsReliabilityBilevelFeasible`,
  `Papers.arxiv_2304_03765.reliabilityBilevelFeasibleSet`,
  `Papers.arxiv_2304_03765.IsReliabilityBilevelOptimal`,
  `Papers.arxiv_2304_03765.isReliabilityBilevelFeasible_iff_toMdpDesignProgram`,
  `Papers.arxiv_2304_03765.reliabilityBilevelFeasibleSet_eq_bilevelFeasibleSet`,
  `Papers.arxiv_2304_03765.reliabilityBilevelObj_eq_bilevelObj`,
  `Papers.arxiv_2304_03765.isReliabilityBilevelFeasible_iff_eq_optValue`,
  `Papers.arxiv_2304_03765.isReliabilityBilevelOptimal_iff_isDesignOptimal`,
  `Papers.arxiv_2304_03765.reliability_optimistic_eq_pessimistic`,
  `Papers.arxiv_2304_03765.concaveOn_reliability_designObjective`,
  `Papers.arxiv_2304_03765.continuous_reliability_designObjective`.
- `Papers.arxiv_2304_03765.sampleReliabilityDesign`,
  `Papers.arxiv_2304_03765.wellFormed_and_feasible_sampleReliabilityDesign`,
  `Papers.arxiv_2304_03765.sampleReliabilityDesign_witness`,
  `Papers.arxiv_2304_03765.sampleSeriesReliabilitySystem`,
  `Papers.arxiv_2304_03765.wellFormed_sampleSeriesReliabilitySystem`.

## Source correspondence

- `main-notemplate.tex`:
  - Section 3.1 (`\label{sec:examples}`, lines 378–421):
    `ReliabilityDesign`, `ReliabilityDesign.WellFormed`,
    `ReliabilityDesign.toMdpDesignProgram`, `ReliabilityDesign.WellFormed.toMdpDesignProgram`,
    `ReliabilityDesign.isDesignFeasible_toMdpDesignProgram_iff`,
    `ReliabilityDesign.scenarioRecourse_toMdpDesignProgram`, `reliabilityProductTransition`,
    `isMDPTransitionKernel_reliabilityProductTransition`, `SeriesReliabilitySystem`,
    `SeriesReliabilitySystem.isOperational`, `SeriesReliabilitySystem.WellFormed`,
    `SeriesReliabilitySystem.toReliabilityDesign`,
    `SeriesReliabilitySystem.WellFormed.toReliabilityDesign`, `reliabilityBilevelObj`,
    `IsReliabilityBilevelFeasible`, `reliabilityBilevelFeasibleSet`,
    `IsReliabilityBilevelOptimal`, `isReliabilityBilevelFeasible_iff_toMdpDesignProgram`,
    `reliabilityBilevelFeasibleSet_eq_bilevelFeasibleSet`, `reliabilityBilevelObj_eq_bilevelObj`,
    `isReliabilityBilevelFeasible_iff_eq_optValue`,
    `isReliabilityBilevelOptimal_iff_isDesignOptimal`, `reliability_optimistic_eq_pessimistic`,
    `concaveOn_reliability_designObjective`, `continuous_reliability_designObjective`,
    `sampleReliabilityDesign`, `wellFormed_and_feasible_sampleReliabilityDesign`,
    `sampleReliabilityDesign_witness`, `sampleSeriesReliabilitySystem`,
    `wellFormed_sampleSeriesReliabilitySystem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03765

open Finset Matrix
open scoped BigOperators

/-! ### 1. Section 3.1 Reliability Design Structure and Embedding -/

section ReliabilityStructure

/-- Section 3.1 reliability design problem: purchase mixed-integer component quantities `x` within
budget `budget` and operational component set `operationalSet`, starting from fully functioning
state `initState k` in each scenario `k`. -/
@[ext]
structure ReliabilityDesign (N K : Type*) (S A : K → Type*) where
  /-- Component unit purchase costs `c : N → ℝ`. -/
  purchaseCost : N → ℝ
  /-- Total purchase budget `b : ℝ`. -/
  budget : ℝ
  /-- Set `X` of component selections permitting system operation. -/
  operationalSet : Set (N → ℝ)
  /-- Subset of component coordinates constrained to integer quantities. -/
  intIndices : Set N
  /-- Scenario occurrence probabilities `q_k`. -/
  scenarioProb : K → ℝ
  /-- Scenario-dependent component failure/repair transition kernel `p^k`. -/
  transition : ∀ k, S k → A k → S k → ℝ
  /-- Affine cost coefficients `f_{s,a}^k` for repair and operation. -/
  costCoeff : ∀ k, S k → A k → N → ℝ
  /-- Constant immediate cost `g_{s,a}^k` for repair and operation. -/
  costConst : ∀ k, S k → A k → ℝ
  /-- Scenario-dependent discount factor `λ_k`. -/
  discount : K → ℝ
  /-- Fully functioning initial state `s_0` in scenario `k`. -/
  initState : ∀ k, S k

/-- Regularity assumptions for a `ReliabilityDesign` instance. -/
structure ReliabilityDesign.WellFormed {N K : Type*} {S A : K → Type*}
    [Fintype K] [∀ k, Fintype (S k)] (R : ReliabilityDesign N K S A) : Prop where
  /-- Component configurations allowing operation respect integrality on `R.intIndices`. -/
  operationalSet_subset_mixedInt : R.operationalSet ⊆ mixedIntPoints R.intIndices
  /-- Scenario probabilities are strictly positive. -/
  scenarioProb_pos : ∀ k, 0 < R.scenarioProb k
  /-- Scenario probabilities sum to `1`. -/
  sum_scenarioProb_eq_one : ∑ k, R.scenarioProb k = 1
  /-- Discount factors are strictly positive. -/
  discount_pos : ∀ k, 0 < R.discount k
  /-- Discount factors are strictly less than `1`. -/
  discount_lt_one : ∀ k, R.discount k < 1
  /-- Each scenario transition family is a row-stochastic MDP transition kernel. -/
  transition_kernel : ∀ k, ProbabilityTheory.IsMDPTransitionKernel (R.transition k)

/-- Embedding of a `ReliabilityDesign` into `MdpDesignProgram` with point-mass initial
distribution at `R.initState k`. -/
noncomputable def ReliabilityDesign.toMdpDesignProgram {N K : Type*} {S A : K → Type*}
    [Fintype N] (R : ReliabilityDesign N K S A) : MdpDesignProgram Empty N K S A where
  designCost := R.purchaseCost
  constraintMat := 0
  constraintRhs := 0
  feasibleSet := {x | x ∈ R.operationalSet ∧ R.purchaseCost ⬝ᵥ x ≤ R.budget}
  intIndices := R.intIndices
  scenarioProb := R.scenarioProb
  transition := R.transition
  costCoeff := R.costCoeff
  costConst := R.costConst
  discount := R.discount
  initDist k s := by classical exact if s = R.initState k then 1 else 0

namespace ReliabilityDesign

section Projections

variable {N K : Type*} {S A : K → Type*} [Fintype N] (R : ReliabilityDesign N K S A)

/-- First-stage design cost of `R.toMdpDesignProgram`. -/
@[simp]
theorem toMdpDesignProgram_designCost :
    R.toMdpDesignProgram.designCost = R.purchaseCost := by
  rfl

/-- First-stage constraint matrix of `R.toMdpDesignProgram`. -/
@[simp]
theorem toMdpDesignProgram_constraintMat :
    R.toMdpDesignProgram.constraintMat = 0 := by
  rfl

/-- First-stage constraint right-hand side of `R.toMdpDesignProgram`. -/
@[simp]
theorem toMdpDesignProgram_constraintRhs :
    R.toMdpDesignProgram.constraintRhs = 0 := by
  rfl

/-- First-stage feasible set of `R.toMdpDesignProgram`. -/
@[simp]
theorem toMdpDesignProgram_feasibleSet :
    R.toMdpDesignProgram.feasibleSet =
      {x | x ∈ R.operationalSet ∧ R.purchaseCost ⬝ᵥ x ≤ R.budget} := by
  rfl

/-- Integer-constrained coordinate set of `R.toMdpDesignProgram`. -/
@[simp]
theorem toMdpDesignProgram_intIndices :
    R.toMdpDesignProgram.intIndices = R.intIndices := by
  rfl

/-- Scenario probability vector of `R.toMdpDesignProgram`. -/
@[simp]
theorem toMdpDesignProgram_scenarioProb :
    R.toMdpDesignProgram.scenarioProb = R.scenarioProb := by
  rfl

/-- Scenario transition kernel of `R.toMdpDesignProgram`. -/
@[simp]
theorem toMdpDesignProgram_transition :
    R.toMdpDesignProgram.transition = R.transition := by
  rfl

/-- Immediate-cost design coefficient of `R.toMdpDesignProgram`. -/
@[simp]
theorem toMdpDesignProgram_costCoeff :
    R.toMdpDesignProgram.costCoeff = R.costCoeff := by
  rfl

/-- Immediate-cost constant term of `R.toMdpDesignProgram`. -/
@[simp]
theorem toMdpDesignProgram_costConst :
    R.toMdpDesignProgram.costConst = R.costConst := by
  rfl

/-- Scenario discount factor of `R.toMdpDesignProgram`. -/
@[simp]
theorem toMdpDesignProgram_discount :
    R.toMdpDesignProgram.discount = R.discount := by
  rfl

/-- Scenario initial distribution of `R.toMdpDesignProgram` as a point mass at `R.initState k`. -/
@[simp]
theorem toMdpDesignProgram_initDist [∀ k, DecidableEq (S k)] (k : K) (s : S k) :
    R.toMdpDesignProgram.initDist k s = if s = R.initState k then 1 else 0 := by
  dsimp [toMdpDesignProgram]
  split_ifs <;> rfl

end Projections

/-- A well-formed `ReliabilityDesign` induces a well-formed `MdpDesignProgram`. -/
theorem WellFormed.toMdpDesignProgram {N K : Type*} {S A : K → Type*}
    [Fintype N] [Fintype K] [∀ k, Fintype (S k)] {R : ReliabilityDesign N K S A}
    (hR : R.WellFormed) :
    R.toMdpDesignProgram.WellFormed where
  feasible_subset_mixedInt _ hx := by
    rw [toMdpDesignProgram_feasibleSet, Set.mem_ofPred_eq] at hx
    rw [toMdpDesignProgram_intIndices]
    exact hR.operationalSet_subset_mixedInt hx.1
  scenarioProb_pos := hR.scenarioProb_pos
  sum_scenarioProb_eq_one := hR.sum_scenarioProb_eq_one
  discount_pos := hR.discount_pos
  discount_lt_one := hR.discount_lt_one
  transition_kernel := hR.transition_kernel
  initDist_nonneg k s := by
    classical
    rw [toMdpDesignProgram_initDist]
    split_ifs <;> norm_num
  sum_initDist_eq_one k := by
    classical
    simp

/-- Feasibility characterization for `ReliabilityDesign.toMdpDesignProgram`. -/
theorem isDesignFeasible_toMdpDesignProgram_iff {N K : Type*} {S A : K → Type*}
    [Fintype N] (R : ReliabilityDesign N K S A) (x : N → ℝ) :
    R.toMdpDesignProgram.IsDesignFeasible x ↔
      x ∈ R.operationalSet ∧ R.purchaseCost ⬝ᵥ x ≤ R.budget := by
  simp

/-- In `ReliabilityDesign.toMdpDesignProgram`, scenario recourse equals the optimal value at the
initial fully functioning state `R.initState k`. -/
theorem scenarioRecourse_toMdpDesignProgram {N K : Type*} {S A : K → Type*}
    [Fintype N] (R : ReliabilityDesign N K S A) (k : K) [Fintype (S k)] [Fintype (A k)]
    [Nonempty (A k)] (x : N → ℝ) :
    R.toMdpDesignProgram.scenarioRecourse k x =
      R.toMdpDesignProgram.optValue k x (R.initState k) := by
  classical
  simp [dotProduct]

end ReliabilityDesign

/-- Product MDP transition kernel formed from per-component transition kernels
`compKernel i s a y'`. -/
def reliabilityProductTransition {N A : Type*} [Fintype N] {Y : N → Type*}
    (compKernel : ∀ i : N, (∀ j, Y j) → A → Y i → ℝ)
    (s : ∀ j, Y j) (a : A) (s' : ∀ j, Y j) : ℝ :=
  ∏ i : N, compKernel i s a (s' i)

/-- Definitional formula for `reliabilityProductTransition`. -/
lemma reliabilityProductTransition_def {N A : Type*} [Fintype N] {Y : N → Type*}
    (compKernel : ∀ i : N, (∀ j, Y j) → A → Y i → ℝ) :
    reliabilityProductTransition compKernel =
      fun s a s' ↦ ∏ i : N, compKernel i s a (s' i) := by
  rfl

/-- Pointwise evaluation of `reliabilityProductTransition`. -/
@[simp, grind =]
lemma reliabilityProductTransition_apply {N A : Type*} [Fintype N] {Y : N → Type*}
    (compKernel : ∀ i : N, (∀ j, Y j) → A → Y i → ℝ)
    (s : ∀ j, Y j) (a : A) (s' : ∀ j, Y j) :
    reliabilityProductTransition compKernel s a s' = ∏ i : N, compKernel i s a (s' i) := by
  rfl

/-- Product of component-wise stochastic kernels is a row-stochastic MDP transition kernel. -/
theorem isMDPTransitionKernel_reliabilityProductTransition {N A : Type*} [Fintype N]
    [DecidableEq N] {Y : N → Type*} [∀ i, Fintype (Y i)]
    (compKernel : ∀ i : N, (∀ j, Y j) → A → Y i → ℝ)
    (hcomp : ∀ i s a, (∀ y', 0 ≤ compKernel i s a y') ∧ ∑ y', compKernel i s a y' = 1) :
    ProbabilityTheory.IsMDPTransitionKernel (reliabilityProductTransition compKernel) := by
  rw [ProbabilityTheory.isMDPTransitionKernel_iff]
  intro a
  refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · rw [reliabilityProductTransition_apply]
    exact Finset.prod_nonneg fun i _ ↦ (hcomp i s a).1 (s' i)
  · simp_rw [reliabilityProductTransition_apply]
    rw [(Fintype.prod_sum fun i y' ↦ compKernel i s a y').symm]
    exact Finset.prod_eq_one fun i _ ↦ (hcomp i s a).2

/-- Section 3.1 series reliability system with component-level status variables `Y k i`,
per-component transition kernels `compTransition`, and operational boolean indicator. -/
@[ext]
structure SeriesReliabilitySystem (N K : Type*) [Fintype N] (Y : K → N → Type*)
    (A : K → Type*) where
  /-- Component unit purchase costs `c : N → ℝ`. -/
  purchaseCost : N → ℝ
  /-- Total purchase budget `b : ℝ`. -/
  budget : ℝ
  /-- Subset of components required in series for system operation. -/
  requiredComponents : Set N
  /-- Set `X` of component selections permitting system operation. -/
  operationalSet : Set (N → ℝ)
  /-- Subset of component coordinates constrained to integer quantities. -/
  intIndices : Set N
  /-- Scenario occurrence probabilities `q_k`. -/
  scenarioProb : K → ℝ
  /-- Component working-status indicator in scenario `k`. -/
  isWorking : ∀ k i, Y k i → Bool
  /-- Per-component transition probabilities `p_i^k(y_i | s, a)`. -/
  compTransition : ∀ k i, (∀ j, Y k j) → A k → Y k i → ℝ
  /-- Affine maintenance and operational cost coefficients `f_{s,a}^k`. -/
  maintCostCoeff : ∀ k, (∀ j, Y k j) → A k → N → ℝ
  /-- Constant maintenance and operational cost term. -/
  maintCostConst : ∀ k, (∀ j, Y k j) → A k → ℝ
  /-- System downtime cost incurred when not operational in scenario `k`. -/
  downtimeCost : K → ℝ
  /-- Scenario-dependent discount factor `λ_k`. -/
  discount : K → ℝ
  /-- Fully functioning initial component state `s_0` in scenario `k`. -/
  initState : ∀ k, ∀ i, Y k i

/-- Series system operational indicator: `true` iff every required component is working. -/
noncomputable def SeriesReliabilitySystem.isOperational {N K : Type*} [Fintype N]
    {Y : K → N → Type*} {A : K → Type*} (sys : SeriesReliabilitySystem N K Y A) (k : K)
    (s : ∀ i, Y k i) : Bool := by
  classical exact decide (∀ i ∈ sys.requiredComponents, sys.isWorking k i (s i) = true)

/-- Characterization of when `SeriesReliabilitySystem.isOperational` evaluates to `true`. -/
@[simp]
lemma SeriesReliabilitySystem.isOperational_eq_true {N K : Type*} [Fintype N]
    {Y : K → N → Type*} {A : K → Type*} (sys : SeriesReliabilitySystem N K Y A) (k : K)
    (s : ∀ i, Y k i) :
    sys.isOperational k s = true ↔
      ∀ i ∈ sys.requiredComponents, sys.isWorking k i (s i) = true := by
  classical
  dsimp [SeriesReliabilitySystem.isOperational]
  exact decide_eq_true_iff

/-- Regularity assumptions for a `SeriesReliabilitySystem` instance. -/
structure SeriesReliabilitySystem.WellFormed {N K : Type*} [Fintype N] {Y : K → N → Type*}
    {A : K → Type*} [Fintype K] [∀ k i, Fintype (Y k i)]
    (sys : SeriesReliabilitySystem N K Y A) : Prop where
  /-- Component configurations allowing operation respect integrality on `sys.intIndices`. -/
  operationalSet_subset_mixedInt : sys.operationalSet ⊆ mixedIntPoints sys.intIndices
  /-- Scenario probabilities are strictly positive. -/
  scenarioProb_pos : ∀ k, 0 < sys.scenarioProb k
  /-- Scenario probabilities sum to `1`. -/
  sum_scenarioProb_eq_one : ∑ k, sys.scenarioProb k = 1
  /-- Discount factors are strictly positive. -/
  discount_pos : ∀ k, 0 < sys.discount k
  /-- Discount factors are strictly less than `1`. -/
  discount_lt_one : ∀ k, sys.discount k < 1
  /-- Each component transition family is non-negative and sums to `1`. -/
  compTransition_kernel :
    ∀ k i s a, (∀ y', 0 ≤ sys.compTransition k i s a y') ∧ ∑ y', sys.compTransition k i s a y' = 1
  /-- The initial state in every scenario is operational. -/
  initState_operational : ∀ k, sys.isOperational k (sys.initState k) = true

/-- Embedding of a `SeriesReliabilitySystem` into `ReliabilityDesign` via the product
transition kernel and downtime-augmented immediate cost. -/
noncomputable def SeriesReliabilitySystem.toReliabilityDesign {N K : Type*} [Fintype N]
    {Y : K → N → Type*} {A : K → Type*} (sys : SeriesReliabilitySystem N K Y A) :
    ReliabilityDesign N K (fun k ↦ ∀ i, Y k i) A where
  purchaseCost := sys.purchaseCost
  budget := sys.budget
  operationalSet := sys.operationalSet
  intIndices := sys.intIndices
  scenarioProb := sys.scenarioProb
  transition k := reliabilityProductTransition (sys.compTransition k)
  costCoeff := sys.maintCostCoeff
  costConst k s a :=
    sys.maintCostConst k s a + if sys.isOperational k s then 0 else sys.downtimeCost k
  discount := sys.discount
  initState := sys.initState

/-- A well-formed `SeriesReliabilitySystem` induces a well-formed `ReliabilityDesign`. -/
theorem SeriesReliabilitySystem.WellFormed.toReliabilityDesign {N K : Type*} [Fintype N]
    [DecidableEq N] {Y : K → N → Type*} {A : K → Type*} [Fintype K] [∀ k i, Fintype (Y k i)]
    {sys : SeriesReliabilitySystem N K Y A} (hsys : sys.WellFormed) :
    sys.toReliabilityDesign.WellFormed where
  operationalSet_subset_mixedInt := hsys.operationalSet_subset_mixedInt
  scenarioProb_pos := hsys.scenarioProb_pos
  sum_scenarioProb_eq_one := hsys.sum_scenarioProb_eq_one
  discount_pos := hsys.discount_pos
  discount_lt_one := hsys.discount_lt_one
  transition_kernel k :=
    isMDPTransitionKernel_reliabilityProductTransition (sys.compTransition k)
      (hsys.compTransition_kernel k)

end ReliabilityStructure

/-! ### 2. Section 3.1 Bilevel Formulation and Equivalence -/

section ReliabilityBilevel

private lemma reliability_initDist_dotProduct {N K : Type*} {S A : K → Type*}
    [Fintype N] (R : ReliabilityDesign N K S A) (k : K) [Fintype (S k)] (v : S k → ℝ) :
    R.toMdpDesignProgram.initDist k ⬝ᵥ v = v (R.initState k) := by
  classical
  simp [dotProduct]

private lemma reliability_optimality_transfer {M N K : Type*} {S A : K → Type*}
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

section ReliabilityDefs

variable {N K : Type*} {S A : K → Type*} [Fintype N] (R : ReliabilityDesign N K S A)

/-- Bilevel objective for Section 3.1 reliability design starting from `R.initState k`. -/
def reliabilityBilevelObj [Fintype K] (x : N → ℝ) (v : ∀ k, S k → ℝ) : ℝ :=
  R.purchaseCost ⬝ᵥ x + ∑ k, R.scenarioProb k * v k (R.initState k)

/-- Definitional formula for `reliabilityBilevelObj`. -/
lemma reliabilityBilevelObj_def [Fintype K] :
    reliabilityBilevelObj R =
      fun x v ↦ R.purchaseCost ⬝ᵥ x + ∑ k, R.scenarioProb k * v k (R.initState k) := by
  rfl

/-- Pointwise evaluation of `reliabilityBilevelObj`. -/
@[simp, grind =]
lemma reliabilityBilevelObj_apply [Fintype K] (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    reliabilityBilevelObj R x v =
      R.purchaseCost ⬝ᵥ x + ∑ k, R.scenarioProb k * v k (R.initState k) := by
  rfl

/-- Bilevel feasibility predicate for Section 3.1 reliability design. -/
def IsReliabilityBilevelFeasible [∀ k, Fintype (S k)] (x : N → ℝ) (v : ∀ k, S k → ℝ) : Prop :=
  x ∈ R.operationalSet ∧ R.purchaseCost ⬝ᵥ x ≤ R.budget ∧
    ∀ k, v k ∈ R.toMdpDesignProgram.bellmanLPArgmax k x

/-- Definitional formula for `IsReliabilityBilevelFeasible`. -/
lemma isReliabilityBilevelFeasible_def [∀ k, Fintype (S k)]
    (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    IsReliabilityBilevelFeasible R x v = (x ∈ R.operationalSet ∧
      R.purchaseCost ⬝ᵥ x ≤ R.budget ∧ ∀ k, v k ∈ R.toMdpDesignProgram.bellmanLPArgmax k x) := by
  rfl

/-- Characterization of `IsReliabilityBilevelFeasible`. -/
@[simp, grind =]
lemma isReliabilityBilevelFeasible_iff [∀ k, Fintype (S k)]
    (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    IsReliabilityBilevelFeasible R x v ↔ x ∈ R.operationalSet ∧
      R.purchaseCost ⬝ᵥ x ≤ R.budget ∧ ∀ k, v k ∈ R.toMdpDesignProgram.bellmanLPArgmax k x :=
  Iff.rfl

/-- Feasible region of the Section 3.1 reliability bilevel program in `(x, v)`. -/
def reliabilityBilevelFeasibleSet [∀ k, Fintype (S k)] : Set ((N → ℝ) × (∀ k, S k → ℝ)) :=
  {p | IsReliabilityBilevelFeasible R p.1 p.2}

/-- Definitional formula for `reliabilityBilevelFeasibleSet`. -/
lemma reliabilityBilevelFeasibleSet_def [∀ k, Fintype (S k)] :
    reliabilityBilevelFeasibleSet R = {p | IsReliabilityBilevelFeasible R p.1 p.2} := by
  rfl

/-- Membership characterization for `reliabilityBilevelFeasibleSet`. -/
@[simp, grind =]
lemma mem_reliabilityBilevelFeasibleSet_iff [∀ k, Fintype (S k)]
    (p : (N → ℝ) × (∀ k, S k → ℝ)) :
    p ∈ reliabilityBilevelFeasibleSet R ↔ IsReliabilityBilevelFeasible R p.1 p.2 :=
  Iff.rfl

/-- Global optimality predicate for the Section 3.1 reliability bilevel program. -/
def IsReliabilityBilevelOptimal [Fintype K] [∀ k, Fintype (S k)]
    (x : N → ℝ) (v : ∀ k, S k → ℝ) : Prop :=
  IsReliabilityBilevelFeasible R x v ∧
    IsMinOn (fun p ↦ reliabilityBilevelObj R p.1 p.2) (reliabilityBilevelFeasibleSet R) (x, v)

/-- Definitional formula for `IsReliabilityBilevelOptimal`. -/
lemma isReliabilityBilevelOptimal_def [Fintype K] [∀ k, Fintype (S k)]
    (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    IsReliabilityBilevelOptimal R x v = (IsReliabilityBilevelFeasible R x v ∧
      IsMinOn (fun p ↦ reliabilityBilevelObj R p.1 p.2)
        (reliabilityBilevelFeasibleSet R) (x, v)) := by
  rfl

/-- Characterization of `IsReliabilityBilevelOptimal`. -/
@[simp, grind =]
lemma isReliabilityBilevelOptimal_iff [Fintype K] [∀ k, Fintype (S k)]
    (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    IsReliabilityBilevelOptimal R x v ↔ IsReliabilityBilevelFeasible R x v ∧
      IsMinOn (fun p ↦ reliabilityBilevelObj R p.1 p.2)
        (reliabilityBilevelFeasibleSet R) (x, v) :=
  Iff.rfl

end ReliabilityDefs

section ReliabilityEquivalence

variable {N K : Type*} {S A : K → Type*} [Fintype N] [∀ k, Fintype (S k)]

/-- Equivalence between `IsReliabilityBilevelFeasible` and
`R.toMdpDesignProgram.IsBilevelFeasible`. -/
theorem isReliabilityBilevelFeasible_iff_toMdpDesignProgram (R : ReliabilityDesign N K S A)
    (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    IsReliabilityBilevelFeasible R x v ↔ R.toMdpDesignProgram.IsBilevelFeasible x v := by
  rw [isReliabilityBilevelFeasible_iff, MdpDesignProgram.isBilevelFeasible_iff,
    ReliabilityDesign.isDesignFeasible_toMdpDesignProgram_iff, and_assoc]

/-- Set equality between `reliabilityBilevelFeasibleSet` and
`R.toMdpDesignProgram.bilevelFeasibleSet`. -/
theorem reliabilityBilevelFeasibleSet_eq_bilevelFeasibleSet (R : ReliabilityDesign N K S A) :
    reliabilityBilevelFeasibleSet R = R.toMdpDesignProgram.bilevelFeasibleSet := by
  ext p
  rw [mem_reliabilityBilevelFeasibleSet_iff, MdpDesignProgram.mem_bilevelFeasibleSet_iff,
    isReliabilityBilevelFeasible_iff_toMdpDesignProgram]

variable [Fintype K]

/-- Exact identification of `reliabilityBilevelObj` with `R.toMdpDesignProgram.bilevelObj`. -/
theorem reliabilityBilevelObj_eq_bilevelObj (R : ReliabilityDesign N K S A) (x : N → ℝ)
    (v : ∀ k, S k → ℝ) :
    reliabilityBilevelObj R x v = R.toMdpDesignProgram.bilevelObj x v := by
  rw [reliabilityBilevelObj_apply, MdpDesignProgram.bilevelObj_apply,
    ReliabilityDesign.toMdpDesignProgram_designCost,
    ReliabilityDesign.toMdpDesignProgram_scenarioProb]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [reliability_initDist_dotProduct]

variable [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]

/-- Bilevel feasibility in Section 3.1 iff operational/budget feasibility and optimal values. -/
theorem isReliabilityBilevelFeasible_iff_eq_optValue {R : ReliabilityDesign N K S A}
    (hR : R.WellFormed) (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    IsReliabilityBilevelFeasible R x v ↔
      (x ∈ R.operationalSet ∧ R.purchaseCost ⬝ᵥ x ≤ R.budget) ∧
        ∀ k, v k = R.toMdpDesignProgram.optValue k x := by
  rw [isReliabilityBilevelFeasible_iff_toMdpDesignProgram,
    MdpDesignProgram.isBilevelFeasible_iff_eq_optValue hR.toMdpDesignProgram,
    ReliabilityDesign.isDesignFeasible_toMdpDesignProgram_iff]

/-- For a well-formed reliability program, `(x, v)` is bilevel-optimal iff `x` is
design-optimal. -/
theorem isReliabilityBilevelOptimal_iff_isDesignOptimal {R : ReliabilityDesign N K S A}
    (hR : R.WellFormed) (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    IsReliabilityBilevelOptimal R x v ↔
      R.toMdpDesignProgram.IsDesignOptimal x ∧ ∀ k, v k = R.toMdpDesignProgram.optValue k x :=
  (isReliabilityBilevelOptimal_iff R x v).trans (reliability_optimality_transfer
    hR.toMdpDesignProgram (reliabilityBilevelObj R) (IsReliabilityBilevelFeasible R)
    (reliabilityBilevelObj_eq_bilevelObj R) (isReliabilityBilevelFeasible_iff_toMdpDesignProgram R)
    x v)

/-- Coincidence of optimistic and pessimistic bilevel evaluations with `designObjective`. -/
theorem reliability_optimistic_eq_pessimistic {R : ReliabilityDesign N K S A}
    (hR : R.WellFormed) (x : N → ℝ) :
    sInf ((fun v ↦ reliabilityBilevelObj R x v) '' R.toMdpDesignProgram.followerResponseSet x) =
      sSup ((fun v ↦ reliabilityBilevelObj R x v) '' R.toMdpDesignProgram.followerResponseSet x) ∧
    sInf ((fun v ↦ reliabilityBilevelObj R x v) '' R.toMdpDesignProgram.followerResponseSet x) =
      R.toMdpDesignProgram.designObjective x ∧
    R.toMdpDesignProgram.optimisticBilevelObj x = R.toMdpDesignProgram.pessimisticBilevelObj x := by
  have himg : (fun v ↦ reliabilityBilevelObj R x v) '' R.toMdpDesignProgram.followerResponseSet x =
      (fun v ↦ R.toMdpDesignProgram.bilevelObj x v) ''
        R.toMdpDesignProgram.followerResponseSet x := by
    ext r
    simp only [Set.mem_image, reliabilityBilevelObj_eq_bilevelObj]
  have hopt := MdpDesignProgram.optimisticBilevelObj_eq_designObjective hR.toMdpDesignProgram x
  have hpes := MdpDesignProgram.pessimisticBilevelObj_eq_designObjective hR.toMdpDesignProgram x
  rw [MdpDesignProgram.optimisticBilevelObj_apply] at hopt
  rw [MdpDesignProgram.pessimisticBilevelObj_apply] at hpes
  rw [himg, hopt, hpes]
  exact ⟨rfl, rfl, MdpDesignProgram.optimisticBilevelObj_eq_pessimisticBilevelObj
    hR.toMdpDesignProgram x⟩

/-- Global concavity of the integrated reliability design objective on `ℝ^N`. -/
theorem concaveOn_reliability_designObjective {R : ReliabilityDesign N K S A}
    (hR : R.WellFormed) : ConcaveOn ℝ Set.univ R.toMdpDesignProgram.designObjective :=
  MdpDesignProgram.concaveOn_designObjective hR.toMdpDesignProgram

/-- Global continuity of the integrated reliability design objective on `ℝ^N`. -/
theorem continuous_reliability_designObjective {R : ReliabilityDesign N K S A}
    (hR : R.WellFormed) : Continuous R.toMdpDesignProgram.designObjective :=
  MdpDesignProgram.continuous_designObjective hR.toMdpDesignProgram

end ReliabilityEquivalence

end ReliabilityBilevel

/-! ### 3. Concrete Non-Degenerate Witness on `sampleReliabilityDesign` -/

section ReliabilityWitness

/-- Concrete non-degenerate `ReliabilityDesign` instance over `Fin 2` components and `Fin 2`
scenarios, states, and actions. -/
noncomputable def sampleReliabilityDesign :
    ReliabilityDesign (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  purchaseCost i := if i = 0 then 3 else 4
  budget := 8
  operationalSet := {x | x ∈ intPoints (Fin 2) ∧ 1 ≤ x 0 ∧ 1 ≤ x 1}
  intIndices := Set.univ
  scenarioProb k := if k = 0 then 1 / 3 else 2 / 3
  transition k s a s' :=
    if k = 0 then
      if a = 0 then (if s' = s then 3 / 4 else 1 / 4) else (if s' = 1 then 1 else 0)
    else
      if a = 0 then 1 / 2 else (if s' = 0 then 2 / 3 else 1 / 3)
  costCoeff _ s a i := if i = 0 then (if a = 0 then 1 else 0) else (if s = 0 then 2 else 1)
  costConst _ s a := if a = 0 then 4 else (if s = 0 then 2 else 3)
  discount k := if k = 0 then 1 / 2 else 3 / 4
  initState _ := 0

/-- `sampleReliabilityDesign` is well-formed and feasible at `(1, 1)`. -/
theorem wellFormed_and_feasible_sampleReliabilityDesign :
    sampleReliabilityDesign.WellFormed ∧
      sampleReliabilityDesign.toMdpDesignProgram.IsDesignFeasible (fun _ ↦ 1) := by
  refine ⟨⟨fun _ hx ↦ by simpa [sampleReliabilityDesign] using hx.1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro k
    fin_cases k <;> norm_num [sampleReliabilityDesign]
  · norm_num [sampleReliabilityDesign, Fin.sum_univ_two]
  · intro k
    fin_cases k <;> norm_num [sampleReliabilityDesign]
  · intro k
    fin_cases k <;> norm_num [sampleReliabilityDesign]
  · intro k
    rw [ProbabilityTheory.isMDPTransitionKernel_iff]
    intro a
    refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
    · fin_cases k <;> fin_cases s <;> fin_cases a <;> fin_cases s' <;>
        norm_num [sampleReliabilityDesign]
    · fin_cases k <;> fin_cases s <;> fin_cases a <;>
        norm_num [sampleReliabilityDesign, Fin.sum_univ_two]
  · rw [ReliabilityDesign.isDesignFeasible_toMdpDesignProgram_iff]
    refine ⟨⟨⟨fun _ ↦ 1, funext fun i ↦ by simp⟩, le_rfl, le_rfl⟩, ?_⟩
    norm_num [sampleReliabilityDesign, dotProduct, Fin.sum_univ_two]

private lemma sampleRel_optValue_const (k : Fin 2) (x : Fin 2 → ℝ) (c : ℝ)
    (hge : ∀ s a, c ≤ sampleReliabilityDesign.toMdpDesignProgram.immediateCost k s a x +
      sampleReliabilityDesign.toMdpDesignProgram.discount k * c)
    (hex : ∀ s, ∃ a, sampleReliabilityDesign.toMdpDesignProgram.immediateCost k s a x +
      sampleReliabilityDesign.toMdpDesignProgram.discount k * c = c) :
    sampleReliabilityDesign.toMdpDesignProgram.optValue k x = fun _ ↦ c := by
  have hP := wellFormed_and_feasible_sampleReliabilityDesign.1.toMdpDesignProgram
  rw [MdpDesignProgram.optValue_def]
  refine (ProbabilityTheory.eq_mdpOptimalValue_of_fixedPt (hP.transition_kernel k) _
    (hP.discount_nonneg k) (hP.discount_lt_one k) ?_).symm
  ext s
  rw [ProbabilityTheory.mdpBellmanValueOp_apply]
  have hrow : ∀ a : Fin 2,
      ∑ s' : Fin 2, sampleReliabilityDesign.toMdpDesignProgram.transition k s a s' * c = c :=
    fun a ↦ by
      rw [← Finset.sum_mul, (hP.transition_kernel k).sum_eq_one s a, one_mul]
  simp_rw [hrow]
  obtain ⟨a, ha⟩ := hex s
  exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ a)).trans_eq ha)
    (Finset.le_inf' Finset.univ_nonempty _ fun a' _ ↦ hge s a')

private lemma sampleRel_immediateCost (k s a : Fin 2) :
    sampleReliabilityDesign.toMdpDesignProgram.immediateCost k s a (fun _ ↦ 1) =
      if a = 0 then (if s = 0 then 7 else 6) else 4 := by
  rw [MdpDesignProgram.immediateCost_apply, ReliabilityDesign.toMdpDesignProgram_costCoeff,
    ReliabilityDesign.toMdpDesignProgram_costConst, dotProduct, Fin.sum_univ_two]
  have hc0 : sampleReliabilityDesign.costCoeff k s a 0 = if a = 0 then 1 else 0 := by rfl
  have hc1 : sampleReliabilityDesign.costCoeff k s a 1 = if s = 0 then 2 else 1 := by rfl
  have hg : sampleReliabilityDesign.costConst k s a =
      if a = 0 then 4 else (if s = 0 then 2 else 3) := by rfl
  rw [hc0, hc1, hg]
  fin_cases s <;> fin_cases a <;> norm_num

/-- Concrete witness on `sampleReliabilityDesign` at `x = (1, 1)`. -/
theorem sampleReliabilityDesign_witness :
    let x : Fin 2 → ℝ := fun _ ↦ 1
    let v : Fin 2 → Fin 2 → ℝ := fun k ↦ sampleReliabilityDesign.toMdpDesignProgram.optValue k x
    IsReliabilityBilevelFeasible sampleReliabilityDesign x v ∧
      sampleReliabilityDesign.toMdpDesignProgram.IsBilevelFeasible x v ∧
      reliabilityBilevelObj sampleReliabilityDesign x v = 61 / 3 ∧
      sampleReliabilityDesign.toMdpDesignProgram.designObjective x = 61 / 3 ∧
      sampleReliabilityDesign.toMdpDesignProgram.optimisticBilevelObj x =
        sampleReliabilityDesign.toMdpDesignProgram.pessimisticBilevelObj x ∧
      ConcaveOn ℝ Set.univ sampleReliabilityDesign.toMdpDesignProgram.designObjective := by
  let x : Fin 2 → ℝ := fun _ ↦ 1
  let v : Fin 2 → Fin 2 → ℝ := fun k ↦ sampleReliabilityDesign.toMdpDesignProgram.optValue k x
  have hwf := wellFormed_and_feasible_sampleReliabilityDesign.1
  have hrel : IsReliabilityBilevelFeasible sampleReliabilityDesign x v :=
    (isReliabilityBilevelFeasible_iff_toMdpDesignProgram sampleReliabilityDesign x v).mpr
      ((MdpDesignProgram.isBilevelFeasible_iff_eq_optValue hwf.toMdpDesignProgram x v).mpr
        ⟨wellFormed_and_feasible_sampleReliabilityDesign.2, fun _ ↦ rfl⟩)
  have hopt : ∀ k : Fin 2, sampleReliabilityDesign.toMdpDesignProgram.optValue k x =
      fun _ ↦ if k = 0 then 8 else 16 := fun k ↦ by
    have hd : ∀ k' : Fin 2, sampleReliabilityDesign.toMdpDesignProgram.discount k' =
        if k' = 0 then 1 / 2 else 3 / 4 := fun _ ↦ by rfl
    refine sampleRel_optValue_const k x _ (fun s a ↦ ?_) (fun s ↦ ⟨1, ?_⟩) <;>
      rw [sampleRel_immediateCost, hd k] <;> fin_cases k <;> fin_cases s <;>
      first | (norm_num; done) | (fin_cases a <;> norm_num)
  have hobj : reliabilityBilevelObj sampleReliabilityDesign x v = 61 / 3 := by
    rw [reliabilityBilevelObj_apply, Fin.sum_univ_two]
    simp only [v, hopt 0, hopt 1, dotProduct, Fin.sum_univ_two]
    have hq0 : sampleReliabilityDesign.scenarioProb 0 = 1 / 3 := by rfl
    have hq1 : sampleReliabilityDesign.scenarioProb 1 = 2 / 3 := by rfl
    have hc0 : sampleReliabilityDesign.purchaseCost 0 = 3 := by rfl
    have hc1 : sampleReliabilityDesign.purchaseCost 1 = 4 := by rfl
    rw [hq0, hq1, hc0, hc1]
    norm_num [x]
  have hdes : sampleReliabilityDesign.toMdpDesignProgram.designObjective x = 61 / 3 := by
    rw [← MdpDesignProgram.bilevelObj_eq_designObjective_of_isBilevelFeasible hwf.toMdpDesignProgram
        ((isReliabilityBilevelFeasible_iff_toMdpDesignProgram _ _ _).mp hrel),
      ← reliabilityBilevelObj_eq_bilevelObj, hobj]
  exact ⟨hrel, (isReliabilityBilevelFeasible_iff_toMdpDesignProgram _ _ _).mp hrel, hobj, hdes,
    (reliability_optimistic_eq_pessimistic hwf x).2.2, concaveOn_reliability_designObjective hwf⟩

/-- Concrete non-degenerate `SeriesReliabilitySystem` instance over `Fin 2` components in series
and `Fin 2` scenarios with boolean component working status and `Fin 2` repair actions. -/
noncomputable def sampleSeriesReliabilitySystem :
    SeriesReliabilitySystem (Fin 2) (Fin 2) (fun _ _ ↦ Bool) (fun _ ↦ Fin 2) where
  purchaseCost i := if i = 0 then 3 else 4
  budget := 8
  requiredComponents := Set.univ
  operationalSet := {x | x ∈ intPoints (Fin 2) ∧ 1 ≤ x 0 ∧ 1 ≤ x 1}
  intIndices := Set.univ
  scenarioProb k := if k = 0 then 1 / 3 else 2 / 3
  isWorking _ _ b := b
  compTransition k i s a y' :=
    if a = 0 then
      if s i then (if y' then 3 / 4 else 1 / 4) else (if y' then 1 / 4 else 3 / 4)
    else
      if k = 0 then (if y' then 1 else 0) else (if y' then 5 / 6 else 1 / 6)
  maintCostCoeff _ _ a i := if i = 0 then (if a = 0 then 1 else 0) else 2
  maintCostConst _ _ a := if a = 0 then 1 else 4
  downtimeCost k := if k = 0 then 10 else 12
  discount k := if k = 0 then 1 / 2 else 3 / 4
  initState _ _ := true

/-- `sampleSeriesReliabilitySystem` is well-formed, induces a well-formed `ReliabilityDesign`, and
is feasible at `(1, 1)`. -/
theorem wellFormed_sampleSeriesReliabilitySystem :
    sampleSeriesReliabilitySystem.WellFormed ∧
      sampleSeriesReliabilitySystem.toReliabilityDesign.WellFormed ∧
      sampleSeriesReliabilitySystem.toReliabilityDesign.toMdpDesignProgram.IsDesignFeasible
        (fun _ ↦ 1) := by
  have hwf : sampleSeriesReliabilitySystem.WellFormed := by
    refine ⟨fun _ hx ↦ by simpa [sampleSeriesReliabilitySystem] using hx.1, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    · intro k
      fin_cases k <;> norm_num [sampleSeriesReliabilitySystem]
    · norm_num [sampleSeriesReliabilitySystem, Fin.sum_univ_two]
    · intro k
      fin_cases k <;> norm_num [sampleSeriesReliabilitySystem]
    · intro k
      fin_cases k <;> norm_num [sampleSeriesReliabilitySystem]
    · intro k i s a
      refine ⟨fun y' ↦ ?_, ?_⟩
      · fin_cases k <;> fin_cases a <;> cases hsi : s i <;> cases y' <;>
          norm_num [sampleSeriesReliabilitySystem, hsi]
      · rw [Fintype.sum_bool]
        fin_cases k <;> fin_cases a <;> cases hsi : s i <;>
          norm_num [sampleSeriesReliabilitySystem, hsi]
    · intro k
      rw [SeriesReliabilitySystem.isOperational_eq_true]
      intro i _
      rfl
  refine ⟨hwf, ⟨hwf.operationalSet_subset_mixedInt, hwf.scenarioProb_pos,
    hwf.sum_scenarioProb_eq_one, hwf.discount_pos, hwf.discount_lt_one,
    fun k ↦ isMDPTransitionKernel_reliabilityProductTransition _ (hwf.compTransition_kernel k)⟩,
    ?_⟩
  rw [ReliabilityDesign.isDesignFeasible_toMdpDesignProgram_iff]
  refine ⟨⟨⟨fun _ ↦ 1, funext fun i ↦ by simp⟩, le_rfl, le_rfl⟩, ?_⟩
  norm_num [SeriesReliabilitySystem.toReliabilityDesign, sampleSeriesReliabilitySystem,
    dotProduct, Fin.sum_univ_two]

end ReliabilityWitness

end Papers.arxiv_2304_03765
