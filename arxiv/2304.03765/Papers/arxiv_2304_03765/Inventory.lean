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
# MDP Design Application: Multi-Location Inventory Management

Formalization of Section 3.2 of Seth Brown, Saumya Sinha, and
Andrew Schaefer, *Markov Decision Process Design: A Framework for Integrating Strategic and
Operational Decisions* (`arXiv:2304.03765v4`, `main-notemplate.tex`):
`InventoryDesign` and its `MdpDesignProgram` embedding, design-only objective bridge, big-$M$
ordering linearization (`inventoryOrderCost_linearization`), order-suppression theorems, and
repaired Item 1 convex and piecewise-linear capacity-excess penalties. Concrete sample instances,
counterexamples, and witnesses live in `Papers/arxiv_2304_03765/InventoryWitnesses.lean`.

## Main declarations

- `Papers.arxiv_2304_03765.InventoryDesign`,
  `Papers.arxiv_2304_03765.InventoryDesign.WellFormed`,
  `Papers.arxiv_2304_03765.InventoryDesign.toMdpDesignProgram`,
  `Papers.arxiv_2304_03765.InventoryDesign.WellFormed.toMdpDesignProgram`,
  `Papers.arxiv_2304_03765.InventoryDesign.isDesignFeasible_toMdpDesignProgram_iff`.
- `Papers.arxiv_2304_03765.InventoryComponentCosts`,
  `Papers.arxiv_2304_03765.InventoryComponentCosts.toOtherCostCoeff`,
  `Papers.arxiv_2304_03765.InventoryComponentCosts.toOtherCostConst`,
  `Papers.arxiv_2304_03765.inventoryDesignOnlyObj`,
  `Papers.arxiv_2304_03765.inventoryDesignOnlyObj_eq_designCost_dotProduct`,
  `Papers.arxiv_2304_03765.inventory_designObjective_eq`,
  `Papers.arxiv_2304_03765.inventoryOrderCost_linearization`,
  `Papers.arxiv_2304_03765.inventory_immediateCost_eq`,
  `Papers.arxiv_2304_03765.inventory_componentCosts_immediateCost_eq`,
  `Papers.arxiv_2304_03765.inventoryOrderCost_eq_of_eq_one`,
  `Papers.arxiv_2304_03765.inventoryOrderCost_eq_of_eq_zero`,
  `Papers.arxiv_2304_03765.inventory_immediateCost_binary_eq`,
  `Papers.arxiv_2304_03765.inventoryBaseImmediateCost`.
- `Papers.arxiv_2304_03765.inventory_action_ne_of_qValue_lt`,
  `Papers.arxiv_2304_03765.inventory_order_strictly_suboptimal_of_not_selected`.
- `Papers.arxiv_2304_03765.inventoryStateExcess`,
  `Papers.arxiv_2304_03765.inventoryOrderExcess`,
  `Papers.arxiv_2304_03765.convexOn_inventoryStateExcess`,
  `Papers.arxiv_2304_03765.convexOn_inventoryOrderExcess`,
  `Papers.arxiv_2304_03765.augmentedInventoryCost`,
  `Papers.arxiv_2304_03765.convexOn_augmentedInventoryCost`,
  `Papers.arxiv_2304_03765.augmentedInventoryCostAffineMap`,
  `Papers.arxiv_2304_03765.augmentedInventoryCost_eq_sup'_affineMap`,
  `Papers.arxiv_2304_03765.augmentedInventoryCost_eq_of_feasible`,
  `Papers.arxiv_2304_03765.augmentedInventory_order_strictly_suboptimal`,
  `Papers.arxiv_2304_03765.augmentedInventory_state_violation_avoided`.

## Source correspondence

- `main-notemplate.tex`:
  - Section 3.2 (`\label{sec:inventory}`, line 448): `InventoryDesign`,
    `InventoryDesign.toMdpDesignProgram`, `InventoryComponentCosts`,
    `InventoryComponentCosts.toOtherCostCoeff`, `InventoryComponentCosts.toOtherCostConst`,
    `inventoryDesignOnlyObj`, `inventory_designObjective_eq`, `inventoryOrderCost_linearization`,
    `inventory_immediateCost_eq`, `inventory_componentCosts_immediateCost_eq`,
    `inventory_immediateCost_binary_eq`, `inventory_order_strictly_suboptimal_of_not_selected`.
  - Section 3.2, Item 1 (`\label{sec:inventory}`, line 458): `inventoryStateExcess`,
    `inventoryOrderExcess`, `augmentedInventoryCost`, `convexOn_augmentedInventoryCost`,
    `augmentedInventoryCost_eq_sup'_affineMap`, `augmentedInventoryCost_eq_of_feasible`,
    `augmentedInventory_order_strictly_suboptimal`,
    `augmentedInventory_state_violation_avoided`.

## Formalization Notes

- Section 3.2, Item 1 (`main-notemplate.tex:458`, `arXiv:2304.03765v4`): the source writes
  `M_1 (m_i x_i - s_i)^+` and `M_2 (m_i x_i - s - a)^+` with reversed subtraction order, which
  vanishes when `s_i > m_i x_i` and penalizes strictly feasible states (`s_i < m_i x_i`). Here
  `inventoryStateExcess` and `inventoryOrderExcess` implement the repaired capacity excesses
  `(s_i - m_i x_i)^+` and `(s_i + a_i - m_i x_i)^+`; the counterexample
  `exists_inventory_paper_sign_penalty_reversed` is proved in `InventoryWitnesses.lean`.
-/

public section

namespace Papers.arxiv_2304_03765

open Finset Matrix
open scoped BigOperators

/-! ### 1. Inventory Design Structure and `MdpDesignProgram` Embedding -/
section InventoryStructure

/-- Section 3.2 multi-location startup and Markovian inventory management design problem:
select `numSelect` locations from `R` choices with binary selection variables `x : R → ℝ` and
initial inventory `u : R → ℝ` bounded by `capacity`, with big-$M$ ordering cost linearization. -/
@[ext]
structure InventoryDesign (R K : Type*) (S A : K → Type*) where
  /-- Number `r` of locations to select out of `R`. -/
  numSelect : ℕ
  /-- One-time startup cost `c_i` per location `i ∈ R`. -/
  startupCost : R → ℝ
  /-- Per-unit initial inventory cost `b_i` at location `i ∈ R`. -/
  initInvCost : R → ℝ
  /-- Inventory storage capacity `m_i` at location `i ∈ R`. -/
  capacity : R → ℝ
  /-- Scenario probabilities `q_k`. -/
  scenarioProb : K → ℝ
  /-- Scenario-dependent Markovian demand/inventory transition kernel `p^k`. -/
  transition : ∀ k, S k → A k → S k → ℝ
  /-- Per-period fixed operating cost `f_i^k` when location `i` is selected. -/
  fixedCost : K → R → ℝ
  /-- Per-unit ordering cost `o_i^k` at location `i` in scenario `k`. -/
  orderUnitCost : K → R → ℝ
  /-- Big-$M$ ordering penalty `M_i^k` enforcing zero orders at unselected locations. -/
  orderPenaltyBigM : K → R → ℝ
  /-- Inventory level `s_i` at location `i` in state `s`. -/
  stateInv : ∀ k, S k → R → ℝ
  /-- Order quantity `a_i` at location `i` under action `a`. -/
  actionOrder : ∀ k, A k → R → ℝ
  /-- Linear coefficients of remaining operational costs/revenues on `(x, u) : R ⊕ R → ℝ`. -/
  otherCostCoeff : ∀ k, S k → A k → R ⊕ R → ℝ
  /-- Constant term of remaining operational costs/revenues. -/
  otherCostConst : ∀ k, S k → A k → ℝ
  /-- Scenario-dependent discount factor `λ_k`. -/
  discount : K → ℝ
  /-- Initial state distribution `α^k` in scenario `k`. -/
  initDist : ∀ k, S k → ℝ

/-- Regularity assumptions for an `InventoryDesign` instance. -/
structure InventoryDesign.WellFormed {R K : Type*} {S A : K → Type*}
    [Fintype K] [∀ k, Fintype (S k)] (I : InventoryDesign R K S A) : Prop where
  /-- Scenario probabilities are strictly positive. -/
  scenarioProb_pos : ∀ k, 0 < I.scenarioProb k
  /-- Scenario probabilities sum to `1`. -/
  sum_scenarioProb_eq_one : ∑ k, I.scenarioProb k = 1
  /-- Discount factors are strictly positive. -/
  discount_pos : ∀ k, 0 < I.discount k
  /-- Discount factors are strictly less than `1`. -/
  discount_lt_one : ∀ k, I.discount k < 1
  /-- Each scenario transition family is a row-stochastic MDP transition kernel. -/
  transition_kernel : ∀ k, ProbabilityTheory.IsMDPTransitionKernel (I.transition k)
  /-- Initial state weights are nonnegative in every scenario. -/
  initDist_nonneg : ∀ k s, 0 ≤ I.initDist k s
  /-- Initial state weights sum to `1` in every scenario. -/
  sum_initDist_eq_one : ∀ k, ∑ s, I.initDist k s = 1

/-- Embedding of an `InventoryDesign` over `R` locations into `MdpDesignProgram` with design
variables `(x, u) : R ⊕ R → ℝ` (`Sum.inl i` binary selection, `Sum.inr i` initial inventory)
and linearized big-$M$ ordering cost `(o_i^k a_i - M_i^k a_i) x_i + M_i^k a_i`. -/
def InventoryDesign.toMdpDesignProgram {R K : Type*} {S A : K → Type*} [Fintype R]
    (I : InventoryDesign R K S A) : MdpDesignProgram Unit (R ⊕ R) K S A where
  designCost := Sum.elim I.startupCost I.initInvCost
  constraintMat := Matrix.of fun (_ : Unit) ↦ Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  constraintRhs := fun _ ↦ (I.numSelect : ℝ)
  feasibleSet := {z | (∀ i, Optimization.IsBinary (z (Sum.inl i))) ∧
    (∀ i, 0 ≤ z (Sum.inr i) ∧ z (Sum.inr i) ≤ I.capacity i * z (Sum.inl i))}
  intIndices := Set.range Sum.inl; scenarioProb := I.scenarioProb; transition := I.transition
  costCoeff k s a := Sum.elim (fun i ↦ I.fixedCost k i +
      (I.orderUnitCost k i - I.orderPenaltyBigM k i) * I.actionOrder k a i +
      I.otherCostCoeff k s a (Sum.inl i)) (fun i ↦ I.otherCostCoeff k s a (Sum.inr i))
  costConst k s a :=
    (∑ i : R, I.orderPenaltyBigM k i * I.actionOrder k a i) + I.otherCostConst k s a
  discount := I.discount; initDist := I.initDist

section Projections
variable {R K : Type*} {S A : K → Type*} [Fintype R] (I : InventoryDesign R K S A)

/-- First-stage design cost. -/ @[simp] theorem InventoryDesign.toMdpDesignProgram_designCost :
    I.toMdpDesignProgram.designCost = Sum.elim I.startupCost I.initInvCost := by rfl
/-- Scenario probabilities. -/ @[simp] theorem InventoryDesign.toMdpDesignProgram_scenarioProb :
    I.toMdpDesignProgram.scenarioProb = I.scenarioProb := by rfl
/-- Operational transitions. -/ @[simp] theorem InventoryDesign.toMdpDesignProgram_transition :
    I.toMdpDesignProgram.transition = I.transition := by rfl
/-- Scenario discount factors. -/ @[simp] theorem InventoryDesign.toMdpDesignProgram_discount :
    I.toMdpDesignProgram.discount = I.discount := by rfl
/-- Initial state distributions. -/ @[simp] theorem InventoryDesign.toMdpDesignProgram_initDist :
    I.toMdpDesignProgram.initDist = I.initDist := by rfl
/-- `Sum.inl i` coefficient. -/ @[simp] theorem InventoryDesign.toMdpDesignProgram_costCoeff_inl
    (k : K) (s : S k) (a : A k) (i : R) :
    I.toMdpDesignProgram.costCoeff k s a (Sum.inl i) = I.fixedCost k i +
      (I.orderUnitCost k i - I.orderPenaltyBigM k i) * I.actionOrder k a i +
      I.otherCostCoeff k s a (Sum.inl i) := by rfl
/-- `Sum.inr i` coefficient. -/ @[simp] theorem InventoryDesign.toMdpDesignProgram_costCoeff_inr
    (k : K) (s : S k) (a : A k) (i : R) :
    I.toMdpDesignProgram.costCoeff k s a (Sum.inr i) = I.otherCostCoeff k s a (Sum.inr i) := by rfl
/-- Immediate-cost constant term. -/ @[simp] theorem InventoryDesign.toMdpDesignProgram_costConst
    (k : K) (s : S k) (a : A k) : I.toMdpDesignProgram.costConst k s a =
      (∑ i : R, I.orderPenaltyBigM k i * I.actionOrder k a i) + I.otherCostConst k s a := by rfl
end Projections

/-- A well-formed `InventoryDesign` induces a well-formed `MdpDesignProgram`. -/
theorem InventoryDesign.WellFormed.toMdpDesignProgram {R K : Type*} {S A : K → Type*}
    [Fintype R] [Fintype K] [∀ k, Fintype (S k)] {I : InventoryDesign R K S A}
    (hI : I.WellFormed) : I.toMdpDesignProgram.WellFormed :=
  { feasible_subset_mixedInt := fun z hz j ⟨i, hj⟩ ↦ by
      subst hj; rcases hz.1 i with h0 | h1 <;> [exact ⟨0, by simp [h0]⟩; exact ⟨1, by simp [h1]⟩]
    scenarioProb_pos := hI.scenarioProb_pos, sum_scenarioProb_eq_one := hI.sum_scenarioProb_eq_one
    discount_pos := hI.discount_pos, discount_lt_one := hI.discount_lt_one
    transition_kernel := hI.transition_kernel, initDist_nonneg := hI.initDist_nonneg
    sum_initDist_eq_one := hI.sum_initDist_eq_one }

/-- Feasibility characterization for `InventoryDesign.toMdpDesignProgram` at `Sum.elim x u`. -/
theorem InventoryDesign.isDesignFeasible_toMdpDesignProgram_iff {R K : Type*} {S A : K → Type*}
    [Fintype R] (I : InventoryDesign R K S A) (x u : R → ℝ) :
    I.toMdpDesignProgram.IsDesignFeasible (Sum.elim x u) ↔
      (∑ i : R, x i = (I.numSelect : ℝ)) ∧ (∀ i, Optimization.IsBinary (x i)) ∧
        (∀ i, 0 ≤ u i ∧ u i ≤ I.capacity i * x i) := by
  simp only [InventoryDesign.toMdpDesignProgram, MdpDesignProgram.isDesignFeasible_iff,
    Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
  have hmv : (Matrix.of (fun (_ : Unit) ↦ Sum.elim (fun _ : R ↦ (1 : ℝ)) (fun _ : R ↦ (0 : ℝ))) *ᵥ
      Sum.elim x u) () = ∑ i : R, x i := by simp [Matrix.mulVec, dotProduct]
  refine ⟨fun ⟨hEq, hbin, hcap⟩ ↦ ⟨hmv ▸ congrFun hEq (), hbin, hcap⟩,
    fun ⟨hsum, hbin, hcap⟩ ↦ ⟨funext fun ⟨⟩ ↦ hmv.trans hsum, hbin, hcap⟩⟩
end InventoryStructure

/-! ### 2. Design-Only Bridge and Big-$M$ Ordering Linearization -/
section InventoryDesignOnlyAndLinearization

/-- Operational holding cost, shortage cost, and sale revenue components from Section 3.2
(`main-notemplate.tex:448`), each affine in `(x, u) : R ⊕ R → ℝ`. -/
@[ext]
structure InventoryComponentCosts (R K : Type*) (S A : K → Type*) where
  /-- Linear coefficients of holding costs `h_{s,a}^k(x, u)`. -/
  holdingCostCoeff : ∀ k, S k → A k → R ⊕ R → ℝ
  /-- Constant term of holding costs `h_{s,a}^k(x, u)`. -/
  holdingCostConst : ∀ k, S k → A k → ℝ
  /-- Linear coefficients of shortage costs `p_{s,a}^k(x, u)`. -/
  shortageCostCoeff : ∀ k, S k → A k → R ⊕ R → ℝ
  /-- Constant term of shortage costs `p_{s,a}^k(x, u)`. -/
  shortageCostConst : ∀ k, S k → A k → ℝ
  /-- Linear coefficients of sale revenues `r_{s,a}^k(x, u)`. -/
  saleRevenueCoeff : ∀ k, S k → A k → R ⊕ R → ℝ
  /-- Constant term of sale revenues `r_{s,a}^k(x, u)`. -/
  saleRevenueConst : ∀ k, S k → A k → ℝ

/-- Combined linear coefficient `h + p - r` for `InventoryDesign.otherCostCoeff`. -/
def InventoryComponentCosts.toOtherCostCoeff {R K : Type*} {S A : K → Type*}
    (C : InventoryComponentCosts R K S A) (k : K) (s : S k) (a : A k) (j : R ⊕ R) : ℝ :=
  C.holdingCostCoeff k s a j + C.shortageCostCoeff k s a j - C.saleRevenueCoeff k s a j

/-- Definitional formula for `InventoryComponentCosts.toOtherCostCoeff`. -/
lemma InventoryComponentCosts.toOtherCostCoeff_def {R K : Type*} {S A : K → Type*}
    (C : InventoryComponentCosts R K S A) :
    C.toOtherCostCoeff = fun k s a j ↦
      C.holdingCostCoeff k s a j + C.shortageCostCoeff k s a j - C.saleRevenueCoeff k s a j := by
  rfl

/-- Pointwise evaluation of `InventoryComponentCosts.toOtherCostCoeff`. -/
@[simp, grind =]
lemma InventoryComponentCosts.toOtherCostCoeff_apply {R K : Type*} {S A : K → Type*}
    (C : InventoryComponentCosts R K S A) (k : K) (s : S k) (a : A k) (j : R ⊕ R) :
    C.toOtherCostCoeff k s a j =
      C.holdingCostCoeff k s a j + C.shortageCostCoeff k s a j - C.saleRevenueCoeff k s a j := by
  rfl

/-- Combined constant term `h + p - r` for `InventoryDesign.otherCostConst`. -/
def InventoryComponentCosts.toOtherCostConst {R K : Type*} {S A : K → Type*}
    (C : InventoryComponentCosts R K S A) (k : K) (s : S k) (a : A k) : ℝ :=
  C.holdingCostConst k s a + C.shortageCostConst k s a - C.saleRevenueConst k s a

/-- Definitional formula for `InventoryComponentCosts.toOtherCostConst`. -/
lemma InventoryComponentCosts.toOtherCostConst_def {R K : Type*} {S A : K → Type*}
    (C : InventoryComponentCosts R K S A) :
    C.toOtherCostConst = fun k s a ↦
      C.holdingCostConst k s a + C.shortageCostConst k s a - C.saleRevenueConst k s a := by
  rfl

/-- Pointwise evaluation of `InventoryComponentCosts.toOtherCostConst`. -/
@[simp, grind =]
lemma InventoryComponentCosts.toOtherCostConst_apply {R K : Type*} {S A : K → Type*}
    (C : InventoryComponentCosts R K S A) (k : K) (s : S k) (a : A k) :
    C.toOtherCostConst k s a =
      C.holdingCostConst k s a + C.shortageCostConst k s a - C.saleRevenueConst k s a := by
  rfl

variable {R K : Type*} {S A : K → Type*} [Fintype R] (I : InventoryDesign R K S A)

/-- Design-only first-stage objective `cᵀ x + bᵀ u` for Section 3.2 inventory management. -/
def inventoryDesignOnlyObj (x u : R → ℝ) : ℝ := I.startupCost ⬝ᵥ x + I.initInvCost ⬝ᵥ u
/-- Definitional formula. -/ lemma inventoryDesignOnlyObj_def :
    inventoryDesignOnlyObj I = fun x u ↦ I.startupCost ⬝ᵥ x + I.initInvCost ⬝ᵥ u := by rfl
/-- Pointwise evaluation. -/ @[simp, grind =] lemma inventoryDesignOnlyObj_apply
    (x u : R → ℝ) :
    inventoryDesignOnlyObj I x u = I.startupCost ⬝ᵥ x + I.initInvCost ⬝ᵥ u := by rfl

/-- Bridge identifying `inventoryDesignOnlyObj I x u` with `designCost ⬝ᵥ Sum.elim x u`. -/
theorem inventoryDesignOnlyObj_eq_designCost_dotProduct (x u : R → ℝ) :
    inventoryDesignOnlyObj I x u = I.toMdpDesignProgram.designCost ⬝ᵥ Sum.elim x u := by
  simp [inventoryDesignOnlyObj_apply, dotProduct]

/-- Integrated design objective of `InventoryDesign.toMdpDesignProgram`. -/
theorem inventory_designObjective_eq [Fintype K] [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
    [∀ k, Nonempty (A k)] (x u : R → ℝ) :
    I.toMdpDesignProgram.designObjective (Sum.elim x u) = inventoryDesignOnlyObj I x u +
      ∑ k, I.scenarioProb k * I.toMdpDesignProgram.scenarioRecourse k (Sum.elim x u) := by
  rw [MdpDesignProgram.designObjective_apply, ← inventoryDesignOnlyObj_eq_designCost_dotProduct]
  simp [MdpDesignProgram.scenarioRecourse_apply]

omit [Fintype R] I in
/-- Scalar big-$M$ ordering-cost affine identity. -/
theorem inventoryOrderCost_linearization (o m x a : ℝ) :
    o * x * a + m * (1 - x) * a = (o * a - m * a) * x + m * a := by ring

/-- Exact decomposition of `I.toMdpDesignProgram.immediateCost k s a (Sum.elim x u)`. -/
theorem inventory_immediateCost_eq (k : K) (s : S k) (a : A k) (x u : R → ℝ) :
    I.toMdpDesignProgram.immediateCost k s a (Sum.elim x u) =
      (∑ i : R, I.fixedCost k i * x i) +
        (∑ i : R, (I.orderUnitCost k i * x i * I.actionOrder k a i +
          I.orderPenaltyBigM k i * (1 - x i) * I.actionOrder k a i)) +
        (I.otherCostCoeff k s a ⬝ᵥ Sum.elim x u + I.otherCostConst k s a) := by
  rw [MdpDesignProgram.immediateCost_apply, dotProduct, Fintype.sum_sum_type,
    InventoryDesign.toMdpDesignProgram_costConst]
  simp_rw [Sum.elim_inl, Sum.elim_inr, InventoryDesign.toMdpDesignProgram_costCoeff_inl,
    InventoryDesign.toMdpDesignProgram_costCoeff_inr]
  have h1 : ∑ i : R, (I.fixedCost k i + (I.orderUnitCost k i - I.orderPenaltyBigM k i) *
        I.actionOrder k a i + I.otherCostCoeff k s a (Sum.inl i)) * x i =
      (∑ i : R, I.fixedCost k i * x i) + (∑ i : R, (I.orderUnitCost k i -
        I.orderPenaltyBigM k i) * I.actionOrder k a i * x i) +
      ∑ i : R, I.otherCostCoeff k s a (Sum.inl i) * x i := by simp only [add_mul, sum_add_distrib]
  have hother : I.otherCostCoeff k s a ⬝ᵥ Sum.elim x u =
      (∑ i : R, I.otherCostCoeff k s a (Sum.inl i) * x i) +
        ∑ i : R, I.otherCostCoeff k s a (Sum.inr i) * u i := by simp [dotProduct]
  have hord : (∑ i : R, (I.orderUnitCost k i - I.orderPenaltyBigM k i) *
        I.actionOrder k a i * x i) + ∑ i : R, I.orderPenaltyBigM k i * I.actionOrder k a i =
      ∑ i : R, (I.orderUnitCost k i * x i * I.actionOrder k a i +
        I.orderPenaltyBigM k i * (1 - x i) * I.actionOrder k a i) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  linear_combination h1 - hother + hord

/-- Immediate-cost decomposition explicitly separating holding costs, shortage costs, and sale
revenues when `I.otherCostCoeff` and `I.otherCostConst` come from `InventoryComponentCosts`. -/
theorem inventory_componentCosts_immediateCost_eq (C : InventoryComponentCosts R K S A)
    (hCoeff : I.otherCostCoeff = C.toOtherCostCoeff)
    (hConst : I.otherCostConst = C.toOtherCostConst)
    (k : K) (s : S k) (a : A k) (x u : R → ℝ) :
    I.toMdpDesignProgram.immediateCost k s a (Sum.elim x u) =
      (∑ i : R, I.fixedCost k i * x i) +
        (∑ i : R, (I.orderUnitCost k i * x i * I.actionOrder k a i +
          I.orderPenaltyBigM k i * (1 - x i) * I.actionOrder k a i)) +
        (C.holdingCostCoeff k s a ⬝ᵥ Sum.elim x u + C.holdingCostConst k s a) +
        (C.shortageCostCoeff k s a ⬝ᵥ Sum.elim x u + C.shortageCostConst k s a) -
        (C.saleRevenueCoeff k s a ⬝ᵥ Sum.elim x u + C.saleRevenueConst k s a) := by
  rw [inventory_immediateCost_eq, hCoeff, hConst, InventoryComponentCosts.toOtherCostConst_apply]
  have hdot : C.toOtherCostCoeff k s a ⬝ᵥ Sum.elim x u =
      C.holdingCostCoeff k s a ⬝ᵥ Sum.elim x u +
        C.shortageCostCoeff k s a ⬝ᵥ Sum.elim x u -
        C.saleRevenueCoeff k s a ⬝ᵥ Sum.elim x u := by
    simp only [dotProduct, InventoryComponentCosts.toOtherCostCoeff_apply, add_mul, sub_mul,
      sum_add_distrib, sum_sub_distrib]
  linarith

omit [Fintype R] in
/-- Binary specialization of ordering cost at a selected location (`x i = 1`). -/
theorem inventoryOrderCost_eq_of_eq_one (k : K) (a : A k) {x : R → ℝ} {i : R} (hx : x i = 1) :
    I.orderUnitCost k i * x i * I.actionOrder k a i + I.orderPenaltyBigM k i * (1 - x i) *
      I.actionOrder k a i = I.orderUnitCost k i * I.actionOrder k a i := by rw [hx]; ring

omit [Fintype R] in
/-- Binary specialization of ordering cost at an unselected location (`x i = 0`). -/
theorem inventoryOrderCost_eq_of_eq_zero (k : K) (a : A k) {x : R → ℝ} {i : R} (hx : x i = 0) :
    I.orderUnitCost k i * x i * I.actionOrder k a i + I.orderPenaltyBigM k i * (1 - x i) *
      I.actionOrder k a i = I.orderPenaltyBigM k i * I.actionOrder k a i := by rw [hx]; ring

/-- Binary specialization of `I.toMdpDesignProgram.immediateCost` at `∀ i, IsBinary (x i)`. -/
theorem inventory_immediateCost_binary_eq (k : K) (s : S k) (a : A k) {x u : R → ℝ}
    (hx : ∀ i, Optimization.IsBinary (x i)) :
    I.toMdpDesignProgram.immediateCost k s a (Sum.elim x u) =
      (∑ i : R, I.fixedCost k i * x i) +
        (∑ i : R, if x i = 1 then I.orderUnitCost k i * I.actionOrder k a i
          else I.orderPenaltyBigM k i * I.actionOrder k a i) +
        (I.otherCostCoeff k s a ⬝ᵥ Sum.elim x u + I.otherCostConst k s a) := by
  rw [inventory_immediateCost_eq]; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hx i with h0 | h1 <;> [simp [h0]; simp [h1]]

/-- Baseline immediate cost excluding big-$M$ unselected-location ordering penalties. -/
def inventoryBaseImmediateCost (k : K) (x u : R → ℝ) (s : S k) (a : A k) : ℝ :=
  (∑ i : R, I.fixedCost k i * x i) + (∑ i : R, I.orderUnitCost k i * x i * I.actionOrder k a i) +
    (I.otherCostCoeff k s a ⬝ᵥ Sum.elim x u + I.otherCostConst k s a)
/-- Definitional formula. -/ lemma inventoryBaseImmediateCost_def (k : K) (x u : R → ℝ) :
    inventoryBaseImmediateCost I k x u = fun s a ↦ (∑ i : R, I.fixedCost k i * x i) +
      (∑ i : R, I.orderUnitCost k i * x i * I.actionOrder k a i) +
      (I.otherCostCoeff k s a ⬝ᵥ Sum.elim x u + I.otherCostConst k s a) := by rfl
/-- Pointwise evaluation. -/ @[simp, grind =] lemma inventoryBaseImmediateCost_apply
    (k : K) (x u : R → ℝ) (s : S k) (a : A k) :
    inventoryBaseImmediateCost I k x u s a = (∑ i : R, I.fixedCost k i * x i) +
      (∑ i : R, I.orderUnitCost k i * x i * I.actionOrder k a i) +
      (I.otherCostCoeff k s a ⬝ᵥ Sum.elim x u + I.otherCostConst k s a) := by rfl
end InventoryDesignOnlyAndLinearization

/-! ### 3. Order-Suppression Theorems -/
section InventoryOrderSuppression

private lemma add_mul_div_one_sub {L γ : ℝ} (hγ : γ ≠ 1) :
    L + γ * (L / (1 - γ)) = L / (1 - γ) := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm; field_simp [h1γ]; ring

private lemma qValue_lt_of_excess_gap {S : Type*} [Fintype S] {p0 pa : S → ℝ}
    (hpa : ∀ s', 0 ≤ pa s') (hsuma : ∑ s', pa s' = 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {V : S → ℝ} {L U pen extra c0 ca : ℝ} (hV_lb : ∀ s', L / (1 - γ) ≤ V s')
    (hV_ub : ∑ s', p0 s' * V s' ≤ U / (1 - γ)) (hc0 : c0 ≤ U + pen)
    (hca : L + pen + extra ≤ ca) (hgap : (U - L) / (1 - γ) < extra) :
    c0 + γ * ∑ s', p0 s' * V s' < ca + γ * ∑ s', pa s' * V s' := by
  have hge : L / (1 - γ) ≤ ∑ s', pa s' * V s' :=
    (by rw [← Finset.sum_mul, hsuma, one_mul] :
      L / (1 - γ) = ∑ s', pa s' * (L / (1 - γ))).trans_le
      (Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hV_lb s') (hpa s'))
  have hdiff : U / (1 - γ) - L / (1 - γ) = (U - L) / (1 - γ) := by ring
  linarith [add_mul_div_one_sub (L := U) hγ1.ne, add_mul_div_one_sub (L := L) hγ1.ne,
    mul_le_mul_of_nonneg_left hV_ub hγ0, mul_le_mul_of_nonneg_left hge hγ0]

private lemma le_mdpOptimalValue_const_div {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : ProbabilityTheory.IsMDPTransitionKernel P) {c : S → A → ℝ}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {L : ℝ} (hL : ∀ s a, L ≤ c s a) (s : S) :
    L / (1 - γ) ≤ ProbabilityTheory.mdpOptimalValue P c γ s := by
  have hsub : ProbabilityTheory.IsMdpSubharmonic P c γ (fun _ ↦ L / (1 - γ)) := by
    rw [ProbabilityTheory.isMdpSubharmonic_iff]; intro s' a'
    rw [← Finset.sum_mul, hP.sum_eq_one s' a', one_mul]
    linarith [hL s' a', add_mul_div_one_sub (L := L) hγ₁.ne]
  exact hsub.le_mdpOptimalValue hP hγ₀ hγ₁ s

private lemma mdpPolicyValue_le_const_div_of_closed {S A : Type*} [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} (hP : ProbabilityTheory.IsMDPTransitionKernel P) {c : S → A → ℝ}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {F : Set S} {d : S → A}
    (hF_closed : ∀ s ∈ F, ∀ s', P s (d s) s' ≠ 0 → s' ∈ F) {U : ℝ}
    (hU : ∀ s ∈ F, c s (d s) ≤ U) {s : S} (hs : s ∈ F) :
    ProbabilityTheory.mdpPolicyValue P c γ (ProbabilityTheory.deterministicPolicyMatrix d) s ≤
      U / (1 - γ) := by
  let π := ProbabilityTheory.deterministicPolicyMatrix d
  let step : (S → ℝ) → (S → ℝ) := fun v ↦ ProbabilityTheory.mdpPolicyTransitionMatrix P π *ᵥ v
  have hstep : ∀ t : ℕ, ∀ s' ∈ F, (step^[t] (ProbabilityTheory.mdpPolicyCost c π)) s' ≤ U := by
    intro t; induction t with
    | zero => intro s' hs'; rw [Function.iterate_zero_apply,
        ProbabilityTheory.mdpPolicyCost_deterministicPolicyMatrix]; exact hU s' hs'
    | succ t ih =>
      intro s' hs'; rw [Function.iterate_succ_apply']; simp only [step, π, Matrix.mulVec,
        dotProduct, ProbabilityTheory.mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
      refine (Finset.sum_le_sum fun s'' _ ↦ ?_).trans_eq
        (by rw [← Finset.sum_mul, hP.sum_eq_one s' (d s'), one_mul])
      by_cases h0 : P s' (d s') s'' = 0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left
          (ih s'' (hF_closed s' hs' s'' h0)) (hP.nonneg s' (d s') s'')
  rw [ProbabilityTheory.mdpPolicyValue_apply]
  refine ((ProbabilityTheory.summable_mdpPolicyValue hP c hγ₀ hγ₁
    (ProbabilityTheory.isStochasticMatrix_deterministicPolicyMatrix d) s).tsum_le_tsum
    (fun t ↦ mul_le_mul_of_nonneg_left (hstep t s hs) (pow_nonneg hγ₀ t))
    ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right U)).trans_eq ?_
  rw [tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁, div_eq_mul_inv, mul_comm]

/-- Direct Bellman $Q$-cost dominance: if `a₀` achieves strictly smaller one-step-plus-$V^*$
cost than `a` at `s`, then every optimal deterministic policy `d` satisfies `d s ≠ a`. -/
theorem inventory_action_ne_of_qValue_lt {R K : Type*} {S A : K → Type*}
    [Fintype R] [Fintype K] [∀ k, Fintype (S k)] [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    {I : InventoryDesign R K S A} (hI : I.WellFormed) (k : K) (x u : R → ℝ) {d : S k → A k}
    (hd : I.toMdpDesignProgram.policyValue k d (Sum.elim x u) =
      I.toMdpDesignProgram.optValue k (Sum.elim x u)) {s : S k} {a a₀ : A k}
    (hlt : I.toMdpDesignProgram.immediateCost k s a₀ (Sum.elim x u) +
        I.discount k * ∑ s', I.transition k s a₀ s' *
          I.toMdpDesignProgram.optValue k (Sum.elim x u) s' <
      I.toMdpDesignProgram.immediateCost k s a (Sum.elim x u) +
        I.discount k * ∑ s', I.transition k s a s' *
          I.toMdpDesignProgram.optValue k (Sum.elim x u) s') : d s ≠ a := by
  intro hds
  have hfp := congr_fun (ProbabilityTheory.mdpPolicyBellmanOp_mdpPolicyValue
    (hI.transition_kernel k) (fun s' a' ↦ I.toMdpDesignProgram.immediateCost k s' a'
      (Sum.elim x u)) (hI.discount_pos k).le (hI.discount_lt_one k)
    (ProbabilityTheory.isStochasticMatrix_deterministicPolicyMatrix d)) s
  simp only [ProbabilityTheory.mdpPolicyBellmanOp_apply,
    ProbabilityTheory.mdpPolicyCost_deterministicPolicyMatrix,
    ProbabilityTheory.mdpPolicyTransitionMatrix_deterministicPolicyMatrix] at hfp
  have hpol : ProbabilityTheory.mdpPolicyValue (I.transition k) (fun s' a' ↦
      I.toMdpDesignProgram.immediateCost k s' a' (Sum.elim x u)) (I.discount k)
      (ProbabilityTheory.deterministicPolicyMatrix d) =
      I.toMdpDesignProgram.optValue k (Sum.elim x u) := by
    simpa only [MdpDesignProgram.policyValue_def, InventoryDesign.toMdpDesignProgram_transition,
      InventoryDesign.toMdpDesignProgram_discount] using hd
  have hsub := MdpDesignProgram.isBellmanLPFeasible_optValue hI.toMdpDesignProgram k (Sum.elim x u)
  rw [MdpDesignProgram.isBellmanLPFeasible_iff_isMdpSubharmonic,
    ProbabilityTheory.isMdpSubharmonic_iff] at hsub
  have hle := hsub s a₀
  simp only [InventoryDesign.toMdpDesignProgram_transition,
    InventoryDesign.toMdpDesignProgram_discount] at hle; rw [hpol, hds] at hfp; linarith

/-- Big-$M$ order-suppression theorem for Section 3.2 inventory management. -/
theorem inventory_order_strictly_suboptimal_of_not_selected {R K : Type*} {S A : K → Type*}
    [Fintype R] [Fintype K] [∀ k, Fintype (S k)] [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    {I : InventoryDesign R K S A} (hI : I.WellFormed) (k : K) {x u : R → ℝ}
    (hx : ∀ i, Optimization.IsBinary (x i)) {i₀ : R} (hi₀ : x i₀ = 0)
    (hMnn : ∀ i, 0 ≤ I.orderPenaltyBigM k i) (hord : ∀ a' i, 0 ≤ I.actionOrder k a' i)
    {a a₀ : A k} (ha₀ : ∀ i, x i = 0 → I.actionOrder k a₀ i = 0)
    (hapos : 0 < I.actionOrder k a i₀) {L U : ℝ}
    (hL : ∀ s' a', L ≤ inventoryBaseImmediateCost I k x u s' a')
    (hU : ∀ s', inventoryBaseImmediateCost I k x u s' a₀ ≤ U)
    (hBigM : (U - L) / ((1 - I.discount k) * I.actionOrder k a i₀) < I.orderPenaltyBigM k i₀)
    {d : S k → A k} (hd : I.toMdpDesignProgram.policyValue k d (Sum.elim x u) =
      I.toMdpDesignProgram.optValue k (Sum.elim x u)) (s : S k) : d s ≠ a := by
  have h1γ : 0 < 1 - I.discount k := sub_pos.mpr (hI.discount_lt_one k)
  have hthr : (U - L) / (1 - I.discount k) < I.orderPenaltyBigM k i₀ * I.actionOrder k a i₀ := by
    rw [div_lt_iff₀ h1γ]; linarith [(div_lt_iff₀ (mul_pos h1γ hapos)).mp hBigM]
  have hL_cost : ∀ s' a', L ≤ I.toMdpDesignProgram.immediateCost k s' a' (Sum.elim x u) :=
    fun s' a' ↦ (hL s' a').trans (by
      rw [inventoryBaseImmediateCost_apply, inventory_immediateCost_eq]
      have hpen : ∀ i, 0 ≤ I.orderPenaltyBigM k i * (1 - x i) * I.actionOrder k a' i :=
        fun i ↦ mul_nonneg (mul_nonneg (hMnn i) (sub_nonneg.mpr (hx i).le_one)) (hord a' i)
      linarith [Finset.sum_le_sum (s := (Finset.univ : Finset R)) fun i _ ↦
        show I.orderUnitCost k i * x i * I.actionOrder k a' i ≤ _ from
          le_add_of_nonneg_right (hpen i)])
  have hopt_ge : ∀ s', L / (1 - I.discount k) ≤
      I.toMdpDesignProgram.optValue k (Sum.elim x u) s' := fun s' ↦ by
    simpa [MdpDesignProgram.optValue_def] using le_mdpOptimalValue_const_div
      (hI.transition_kernel k) (hI.discount_pos k).le (hI.discount_lt_one k) hL_cost s'
  have hU_cost : ∀ s', I.toMdpDesignProgram.immediateCost k s' a₀ (Sum.elim x u) ≤ U := fun s' ↦
    (by rw [inventory_immediateCost_eq, inventoryBaseImmediateCost_apply]; congr 2
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases hx i with h0 | h1 <;> [simp [h0, ha₀ i h0]; simp [h1]] :
      I.toMdpDesignProgram.immediateCost k s' a₀ (Sum.elim x u) =
        inventoryBaseImmediateCost I k x u s' a₀).trans_le (hU s')
  have hopt_le : ∀ s', I.toMdpDesignProgram.optValue k (Sum.elim x u) s' ≤
      U / (1 - I.discount k) := fun s' ↦ by
    have hpol := MdpDesignProgram.optValue_le_policyValue hI.toMdpDesignProgram k (fun _ ↦ a₀)
      (Sum.elim x u) s'
    rw [MdpDesignProgram.policyValue_def, InventoryDesign.toMdpDesignProgram_transition,
      InventoryDesign.toMdpDesignProgram_discount] at hpol
    exact hpol.trans (mdpPolicyValue_le_const_div_of_closed (hI.transition_kernel k)
      (hI.discount_pos k).le (hI.discount_lt_one k) (F := Set.univ) (fun _ _ _ _ ↦ trivial)
      (fun u' _ ↦ hU_cost u') (Set.mem_univ s'))
  have hca : L + I.orderPenaltyBigM k i₀ * I.actionOrder k a i₀ ≤
      I.toMdpDesignProgram.immediateCost k s a (Sum.elim x u) := by
    have hbase := hL s a; rw [inventoryBaseImmediateCost_apply] at hbase
    rw [inventory_immediateCost_eq, Finset.sum_add_distrib]
    have hsingle := Finset.single_le_sum (fun i _ ↦ mul_nonneg (mul_nonneg (hMnn i)
      (sub_nonneg.mpr (hx i).le_one)) (hord a i)) (Finset.mem_univ i₀)
    simp only [hi₀, sub_zero, mul_one] at hsingle; linarith
  have hsum_le : ∑ s', I.transition k s a₀ s' *
      I.toMdpDesignProgram.optValue k (Sum.elim x u) s' ≤ U / (1 - I.discount k) :=
    (Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hopt_le s')
      ((hI.transition_kernel k).nonneg s a₀ s')).trans_eq
      (by rw [← Finset.sum_mul, (hI.transition_kernel k).sum_eq_one s a₀, one_mul])
  exact inventory_action_ne_of_qValue_lt hI k x u hd (qValue_lt_of_excess_gap (pen := 0)
    ((hI.transition_kernel k).nonneg s a) ((hI.transition_kernel k).sum_eq_one s a)
    (hI.discount_pos k).le (hI.discount_lt_one k) hopt_ge hsum_le (by linarith [hU_cost s])
    (by linarith) hthr)
end InventoryOrderSuppression

/-! ### 4. Repaired Item 1 Convex and Piecewise-Linear Penalties -/
section InventoryPenalties

/-- Repaired state-capacity excess `(s_i - m_i x_i)^+ = max 0 (s_i - m_i x_i)`. -/
def inventoryStateExcess (sVal cap xVal : ℝ) : ℝ := max 0 (sVal - cap * xVal)
/-- Definitional formula. -/ lemma inventoryStateExcess_def (sVal cap xVal : ℝ) :
    inventoryStateExcess sVal cap xVal = max 0 (sVal - cap * xVal) := by rfl
/-- Pointwise evaluation. -/ @[simp, grind =] lemma inventoryStateExcess_apply
    (sVal cap xVal : ℝ) : inventoryStateExcess sVal cap xVal = max 0 (sVal - cap * xVal) := by rfl
/-- Nonnegativity of `inventoryStateExcess`. -/ theorem inventoryStateExcess_nonneg
    (sVal cap xVal : ℝ) : 0 ≤ inventoryStateExcess sVal cap xVal := le_max_left 0 _
/-- `inventoryStateExcess` vanishes iff `sVal ≤ cap * xVal`. -/
theorem inventoryStateExcess_eq_zero_iff (sVal cap xVal : ℝ) :
    inventoryStateExcess sVal cap xVal = 0 ↔ sVal ≤ cap * xVal := by
  rw [inventoryStateExcess_apply, max_eq_left_iff, sub_nonpos]
/-- `inventoryStateExcess` is strictly positive iff `cap * xVal < sVal`. -/
theorem inventoryStateExcess_pos_iff (sVal cap xVal : ℝ) :
    0 < inventoryStateExcess sVal cap xVal ↔ cap * xVal < sVal := by
  rw [inventoryStateExcess_apply, lt_max_iff]; simp [sub_pos]

/-- Repaired order-capacity excess `(s_i + a_i - m_i x_i)^+`. -/
def inventoryOrderExcess (sVal aVal cap xVal : ℝ) : ℝ := max 0 (sVal + aVal - cap * xVal)
/-- Definitional formula. -/ lemma inventoryOrderExcess_def (sVal aVal cap xVal : ℝ) :
    inventoryOrderExcess sVal aVal cap xVal = max 0 (sVal + aVal - cap * xVal) := by rfl
/-- Pointwise evaluation. -/ @[simp, grind =] lemma inventoryOrderExcess_apply
    (sVal aVal cap xVal : ℝ) :
    inventoryOrderExcess sVal aVal cap xVal = max 0 (sVal + aVal - cap * xVal) := by rfl
/-- Nonnegativity of `inventoryOrderExcess`. -/ theorem inventoryOrderExcess_nonneg
    (sVal aVal cap xVal : ℝ) : 0 ≤ inventoryOrderExcess sVal aVal cap xVal := le_max_left 0 _
/-- `inventoryOrderExcess` vanishes iff `sVal + aVal ≤ cap * xVal`. -/
theorem inventoryOrderExcess_eq_zero_iff (sVal aVal cap xVal : ℝ) :
    inventoryOrderExcess sVal aVal cap xVal = 0 ↔ sVal + aVal ≤ cap * xVal := by
  rw [inventoryOrderExcess_apply, max_eq_left_iff, sub_nonpos]
/-- `inventoryOrderExcess` is strictly positive iff `cap * xVal < sVal + aVal`. -/
theorem inventoryOrderExcess_pos_iff (sVal aVal cap xVal : ℝ) :
    0 < inventoryOrderExcess sVal aVal cap xVal ↔ cap * xVal < sVal + aVal := by
  rw [inventoryOrderExcess_apply, lt_max_iff]; simp [sub_pos]

private lemma convexOn_aff_sub {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ℝ)
    (hf : ∀ x y : E, ∀ a b : ℝ, a + b = 1 → f (a • x + b • y) = a * f x + b * f y) :
    ConvexOn ℝ Set.univ f := ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ (hf x y a b hab).le⟩

/-- Global convexity of `x ↦ inventoryStateExcess sVal cap (x i)` on `ℝ^R`. -/
theorem convexOn_inventoryStateExcess {R : Type*} (sVal cap : ℝ) (i : R) :
    ConvexOn ℝ Set.univ (fun x : R → ℝ ↦ inventoryStateExcess sVal cap (x i)) :=
  (convexOn_const 0 convex_univ).sup (convexOn_aff_sub _ fun x y a b hab ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination -sVal * hab)

/-- Global convexity of `x ↦ inventoryOrderExcess sVal aVal cap (x i)` on `ℝ^R`. -/
theorem convexOn_inventoryOrderExcess {R : Type*} (sVal aVal cap : ℝ) (i : R) :
    ConvexOn ℝ Set.univ (fun x : R → ℝ ↦ inventoryOrderExcess sVal aVal cap (x i)) := by
  simpa only [inventoryOrderExcess_apply, inventoryStateExcess_apply] using
    convexOn_inventoryStateExcess (sVal + aVal) cap i

private lemma convexOn_finset_sum {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ t, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ t, f i x) := by
  classical induction t using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | insert i s hi ih =>
    rw [show (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x from
      funext fun _ ↦ Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

section Augmented
variable {R K : Type*} {S A : K → Type*} [Fintype R] (I : InventoryDesign R K S A)

/-- Repaired Item 1 immediate inventory cost with convex state- and order-capacity penalties. -/
def augmentedInventoryCost (M₁ M₂ : ℝ) (k : K) (s : S k) (a : A k) (x u : R → ℝ) : ℝ :=
  I.toMdpDesignProgram.immediateCost k s a (Sum.elim x u) +
    M₁ * ∑ i : R, inventoryStateExcess (I.stateInv k s i) (I.capacity i) (x i) +
    M₂ * ∑ i : R, inventoryOrderExcess (I.stateInv k s i) (I.actionOrder k a i)
      (I.capacity i) (x i)
/-- Definitional formula. -/ lemma augmentedInventoryCost_def (M₁ M₂ : ℝ) (k : K) (s : S k)
    (a : A k) : augmentedInventoryCost I M₁ M₂ k s a = fun x u ↦
      I.toMdpDesignProgram.immediateCost k s a (Sum.elim x u) +
        M₁ * ∑ i : R, inventoryStateExcess (I.stateInv k s i) (I.capacity i) (x i) +
        M₂ * ∑ i : R, inventoryOrderExcess (I.stateInv k s i) (I.actionOrder k a i)
          (I.capacity i) (x i) := by rfl
/-- Pointwise evaluation. -/ @[simp, grind =] lemma augmentedInventoryCost_apply
    (M₁ M₂ : ℝ) (k : K) (s : S k) (a : A k) (x u : R → ℝ) :
    augmentedInventoryCost I M₁ M₂ k s a x u =
      I.toMdpDesignProgram.immediateCost k s a (Sum.elim x u) +
        M₁ * ∑ i : R, inventoryStateExcess (I.stateInv k s i) (I.capacity i) (x i) +
        M₂ * ∑ i : R, inventoryOrderExcess (I.stateInv k s i) (I.actionOrder k a i)
          (I.capacity i) (x i) := by rfl

/-- Global convexity of `augmentedInventoryCost` in `(x, u) ∈ ℝ^R × ℝ^R` for `M₁, M₂ ≥ 0`. -/
theorem convexOn_augmentedInventoryCost {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (k : K) (s : S k) (a : A k) : ConvexOn ℝ Set.univ
      (fun p : (R → ℝ) × (R → ℝ) ↦ augmentedInventoryCost I M₁ M₂ k s a p.1 p.2) := by
  have himm : ConvexOn ℝ Set.univ
      (fun p : (R → ℝ) × (R → ℝ) ↦ I.toMdpDesignProgram.immediateCost k s a (Sum.elim p.1 p.2)) :=
    convexOn_aff_sub _ fun p q c d hcd ↦ by
      have helim : Sum.elim (c • p + d • q).1 (c • p + d • q).2 =
          c • Sum.elim p.1 p.2 + d • Sum.elim q.1 q.2 := by ext j; cases j <;> simp
      rw [MdpDesignProgram.immediateCost_apply, helim, dotProduct_add, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul]
      simp only [MdpDesignProgram.immediateCost_apply]
      linear_combination -(I.toMdpDesignProgram.costConst k s a) * hcd
  have hcoord : ∀ f : R → ℝ → ℝ, (∀ i, ConvexOn ℝ Set.univ (fun x : R → ℝ ↦ f i (x i))) →
      ConvexOn ℝ Set.univ (fun p : (R → ℝ) × (R → ℝ) ↦ ∑ i : R, f i (p.1 i)) :=
    fun f hf ↦ convexOn_finset_sum Finset.univ _ fun i _ ↦ ⟨convex_univ,
      fun p _ q _ c d hc hd hcd ↦ (hf i).2 (Set.mem_univ p.1) (Set.mem_univ q.1) hc hd hcd⟩
  exact (himm.add (ConvexOn.smul hM₁ (hcoord _ fun i ↦ convexOn_inventoryStateExcess
    (I.stateInv k s i) (I.capacity i) i))).add (ConvexOn.smul hM₂ (hcoord _ fun i ↦
      convexOn_inventoryOrderExcess (I.stateInv k s i) (I.actionOrder k a i) (I.capacity i) i))

/-- Affine piece of `augmentedInventoryCost` indexed by active violation subsets `T₁, T₂ ⊆ R`. -/
def augmentedInventoryCostAffineMap (M₁ M₂ : ℝ) (k : K) (s : S k) (a : A k)
    (T₁ T₂ : Finset R) : ((R → ℝ) × (R → ℝ)) →ᵃ[ℝ] ℝ where
  toFun p := I.toMdpDesignProgram.immediateCost k s a (Sum.elim p.1 p.2) +
    M₁ * ∑ i ∈ T₁, (I.stateInv k s i - I.capacity i * p.1 i) +
    M₂ * ∑ i ∈ T₂, (I.stateInv k s i + I.actionOrder k a i - I.capacity i * p.1 i)
  linear :=
    { toFun := fun p ↦ I.toMdpDesignProgram.costCoeff k s a ⬝ᵥ Sum.elim p.1 p.2 +
        M₁ * ∑ i ∈ T₁, -(I.capacity i * p.1 i) + M₂ * ∑ i ∈ T₂, -(I.capacity i * p.1 i)
      map_add' := fun p q ↦ by
        rw [show Sum.elim (p + q).1 (p + q).2 = Sum.elim p.1 p.2 + Sum.elim q.1 q.2 from
          funext fun j ↦ Sum.casesOn j (fun _ ↦ rfl) (fun _ ↦ rfl), dotProduct_add]
        simp only [Prod.fst_add, Pi.add_apply, mul_add, neg_add, Finset.sum_add_distrib]; ring
      map_smul' := fun r p ↦ by
        rw [show Sum.elim (r • p).1 (r • p).2 = r • Sum.elim p.1 p.2 from
          funext fun j ↦ Sum.casesOn j (fun _ ↦ rfl) (fun _ ↦ rfl), dotProduct_smul]
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsc : ∀ T : Finset R, ∑ i ∈ T, -(I.capacity i * (r * p.1 i)) =
            r * ∑ i ∈ T, -(I.capacity i * p.1 i) := fun T ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsc T₁, hsc T₂]; ring }
  map_vadd' p v := by
    simp only [MdpDesignProgram.immediateCost_apply, LinearMap.coe_mk, AddHom.coe_mk,
      vadd_eq_add, Prod.fst_add, Pi.add_apply]
    rw [show Sum.elim (v.1 + p.1) (v + p).2 = Sum.elim v.1 v.2 + Sum.elim p.1 p.2 from
      funext fun j ↦ Sum.casesOn j (fun _ ↦ rfl) (fun _ ↦ rfl), dotProduct_add]
    have hv : ∀ (T : Finset R) (f : R → ℝ), ∑ i ∈ T, (f i - I.capacity i * (v.1 i + p.1 i)) =
        (∑ i ∈ T, -(I.capacity i * v.1 i)) + ∑ i ∈ T, (f i - I.capacity i * p.1 i) :=
      fun T f ↦ by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hv T₁ _, hv T₂ _]; ring

/-- Pointwise evaluation of `augmentedInventoryCostAffineMap` at `(x, u)`. -/
@[simp, grind =] lemma augmentedInventoryCostAffineMap_apply (M₁ M₂ : ℝ) (k : K) (s : S k)
    (a : A k) (T₁ T₂ : Finset R) (x u : R → ℝ) :
    augmentedInventoryCostAffineMap I M₁ M₂ k s a T₁ T₂ (x, u) =
      I.toMdpDesignProgram.immediateCost k s a (Sum.elim x u) +
        M₁ * ∑ i ∈ T₁, (I.stateInv k s i - I.capacity i * x i) +
        M₂ * ∑ i ∈ T₂, (I.stateInv k s i + I.actionOrder k a i - I.capacity i * x i) := by rfl

omit I in
private lemma sum_max_zero_eq_sum_filter (f : R → ℝ) :
    ∑ i : R, max 0 (f i) =
      ∑ i ∈ (by classical exact Finset.univ.filter (fun i ↦ 0 ≤ f i)), f i := by
  classical rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h <;> [exact max_eq_right h; exact max_eq_left (le_of_not_ge h)]

/-- Piecewise-linear representation of `augmentedInventoryCost` as the finite pointwise maximum
over all active violation subset pairs `(T₁, T₂) : Finset R × Finset R`. -/
theorem augmentedInventoryCost_eq_sup'_affineMap {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (k : K) (s : S k) (a : A k) (x u : R → ℝ) : augmentedInventoryCost I M₁ M₂ k s a x u =
      Finset.univ.sup' Finset.univ_nonempty (fun T : Finset R × Finset R ↦
        augmentedInventoryCostAffineMap I M₁ M₂ k s a T.1 T.2 (x, u)) := by
  classical refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty _ fun T _ ↦ ?_)
  · refine (le_of_eq ?_).trans (Finset.le_sup' (fun T : Finset R × Finset R ↦
      augmentedInventoryCostAffineMap I M₁ M₂ k s a T.1 T.2 (x, u)) (Finset.mem_univ
      (Finset.univ.filter (fun i ↦ 0 ≤ I.stateInv k s i - I.capacity i * x i),
       Finset.univ.filter (fun i ↦
         0 ≤ I.stateInv k s i + I.actionOrder k a i - I.capacity i * x i))))
    simp only [augmentedInventoryCost_apply, augmentedInventoryCostAffineMap_apply,
      inventoryStateExcess_apply, inventoryOrderExcess_apply, sum_max_zero_eq_sum_filter]
  · have h1 : ∑ i ∈ T.1, (I.stateInv k s i - I.capacity i * x i) ≤
        ∑ i : R, inventoryStateExcess (I.stateInv k s i) (I.capacity i) (x i) :=
      (Finset.sum_le_sum fun i _ ↦ le_max_right 0 _).trans
        (Finset.sum_le_univ_sum_of_nonneg fun i ↦ inventoryStateExcess_nonneg _ _ _)
    have h2 : ∑ i ∈ T.2, (I.stateInv k s i + I.actionOrder k a i - I.capacity i * x i) ≤
        ∑ i : R, inventoryOrderExcess (I.stateInv k s i) (I.actionOrder k a i)
          (I.capacity i) (x i) := (Finset.sum_le_sum fun i _ ↦ le_max_right 0 _).trans
      (Finset.sum_le_univ_sum_of_nonneg fun i ↦ inventoryOrderExcess_nonneg _ _ _ _)
    rw [augmentedInventoryCostAffineMap_apply, augmentedInventoryCost_apply]; linarith
      [mul_le_mul_of_nonneg_left h1 hM₁, mul_le_mul_of_nonneg_left h2 hM₂]

/-- On a capacity-feasible state-action pair `(s, a)`, `augmentedInventoryCost` coincides with
the unpenalized immediate cost `I.toMdpDesignProgram.immediateCost k s a (Sum.elim x u)`. -/
theorem augmentedInventoryCost_eq_of_feasible (M₁ M₂ : ℝ) (k : K) (s : S k) (a : A k)
    {x u : R → ℝ} (hs : ∀ i, I.stateInv k s i ≤ I.capacity i * x i)
    (ha : ∀ i, I.stateInv k s i + I.actionOrder k a i ≤ I.capacity i * x i) :
    augmentedInventoryCost I M₁ M₂ k s a x u =
      I.toMdpDesignProgram.immediateCost k s a (Sum.elim x u) := by
  have hst : ∑ i : R, inventoryStateExcess (I.stateInv k s i) (I.capacity i) (x i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ (inventoryStateExcess_eq_zero_iff _ _ _).mpr (hs i)
  have hord : ∑ i : R, inventoryOrderExcess (I.stateInv k s i) (I.actionOrder k a i)
      (I.capacity i) (x i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ (inventoryOrderExcess_eq_zero_iff _ _ _ _).mpr (ha i)
  rw [augmentedInventoryCost_apply, hst, hord, mul_zero, mul_zero, add_zero, add_zero]

private lemma augmented_optValue_ge_add_stateExcess [Fintype K] [∀ k, Fintype (S k)]
    [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] (hI : I.WellFormed) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (k : K) (x u : R → ℝ) {L : ℝ}
    (hL : ∀ s' a', L ≤ I.toMdpDesignProgram.immediateCost k s' a' (Sum.elim x u)) (s' : S k) :
    L / (1 - I.discount k) +
        M₁ * ∑ i : R, inventoryStateExcess (I.stateInv k s' i) (I.capacity i) (x i) ≤
      ProbabilityTheory.mdpOptimalValue (I.transition k)
        (fun u' a' ↦ augmentedInventoryCost I M₁ M₂ k u' a' x u) (I.discount k) s' := by
  let cAug := fun u' a' ↦ augmentedInventoryCost I M₁ M₂ k u' a' x u
  let vStar := ProbabilityTheory.mdpOptimalValue (I.transition k) cAug (I.discount k)
  have hge_base : ∀ u', L / (1 - I.discount k) ≤ vStar u' :=
    le_mdpOptimalValue_const_div (hI.transition_kernel k) (hI.discount_pos k).le
      (hI.discount_lt_one k) fun u' a' ↦ by
        have h1 : 0 ≤ ∑ i : R, inventoryStateExcess (I.stateInv k u' i) (I.capacity i) (x i) :=
          Finset.sum_nonneg fun i _ ↦ inventoryStateExcess_nonneg _ _ _
        have h2 : 0 ≤ ∑ i : R, inventoryOrderExcess (I.stateInv k u' i)
            (I.actionOrder k a' i) (I.capacity i) (x i) :=
          Finset.sum_nonneg fun i _ ↦ inventoryOrderExcess_nonneg _ _ _ _
        simp only [cAug, augmentedInventoryCost_apply]
        linarith [hL u' a', mul_nonneg hM₁ h1, mul_nonneg hM₂ h2]
  have hfp := congr_fun (ProbabilityTheory.mdpBellmanValueOp_mdpOptimalValue
    (hI.transition_kernel k) cAug (hI.discount_pos k).le (hI.discount_lt_one k)) s'
  change ProbabilityTheory.mdpBellmanValueOp (I.transition k) cAug (I.discount k) vStar s' =
    vStar s' at hfp
  change L / (1 - I.discount k) + M₁ * ∑ i : R,
    inventoryStateExcess (I.stateInv k s' i) (I.capacity i) (x i) ≤ vStar s'
  rw [← hfp, ProbabilityTheory.mdpBellmanValueOp_apply, Finset.le_inf'_iff]; intro a' _
  have h2 : 0 ≤ ∑ i : R, inventoryOrderExcess (I.stateInv k s' i)
      (I.actionOrder k a' i) (I.capacity i) (x i) :=
    Finset.sum_nonneg fun i _ ↦ inventoryOrderExcess_nonneg _ _ _ _
  have hca' : L + M₁ * ∑ i : R, inventoryStateExcess (I.stateInv k s' i) (I.capacity i) (x i) ≤
      cAug s' a' := by
    simp only [cAug, augmentedInventoryCost_apply]; linarith [hL s' a', mul_nonneg hM₂ h2]
  have hsum' : L / (1 - I.discount k) ≤ ∑ s'', I.transition k s' a' s'' * vStar s'' :=
    calc L / (1 - I.discount k) = ∑ s'', I.transition k s' a' s'' * (L / (1 - I.discount k)) := by
          rw [← Finset.sum_mul, (hI.transition_kernel k).sum_eq_one s' a', one_mul]
      _ ≤ ∑ s'', I.transition k s' a' s'' * vStar s'' := Finset.sum_le_sum fun s'' _ ↦
          mul_le_mul_of_nonneg_left (hge_base s'') ((hI.transition_kernel k).nonneg s' a' s'')
  linarith [add_mul_div_one_sub (L := L) (hI.discount_lt_one k).ne,
    mul_le_mul_of_nonneg_left hsum' (hI.discount_pos k).le]

private lemma augmented_optValue_le_on_ok [Fintype K] [∀ k, Fintype (S k)]
    [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] (hI : I.WellFormed) (M₁ M₂ : ℝ) (k : K)
    (x u : R → ℝ) {d₀ : S k → A k} {U : ℝ}
    (hd₀ : ∀ s', (∀ i, I.stateInv k s' i ≤ I.capacity i * x i) →
      (∀ i, I.stateInv k s' i + I.actionOrder k (d₀ s') i ≤ I.capacity i * x i) ∧
      (∀ s'', I.transition k s' (d₀ s') s'' ≠ 0 → ∀ i, I.stateInv k s'' i ≤ I.capacity i * x i) ∧
      I.toMdpDesignProgram.immediateCost k s' (d₀ s') (Sum.elim x u) ≤ U)
    {s' : S k} (hs' : ∀ i, I.stateInv k s' i ≤ I.capacity i * x i) :
    ProbabilityTheory.mdpOptimalValue (I.transition k)
        (fun u' a' ↦ augmentedInventoryCost I M₁ M₂ k u' a' x u) (I.discount k) s' ≤
      U / (1 - I.discount k) := by
  let F : Set (S k) := {u' | ∀ i, I.stateInv k u' i ≤ I.capacity i * x i}
  have hU_aug : ∀ u' ∈ F, augmentedInventoryCost I M₁ M₂ k u' (d₀ u') x u ≤ U := fun u' hu' ↦ by
    rw [augmentedInventoryCost_eq_of_feasible I M₁ M₂ k u' (d₀ u') hu' (hd₀ u' hu').1]
    exact (hd₀ u' hu').2.2
  exact (ProbabilityTheory.mdpOptimalValue_le_mdpPolicyValue_deterministic
    (hI.transition_kernel k) (fun u' a' ↦ augmentedInventoryCost I M₁ M₂ k u' a' x u)
    (hI.discount_pos k).le (hI.discount_lt_one k) d₀ s').trans
    (mdpPolicyValue_le_const_div_of_closed (hI.transition_kernel k) (hI.discount_pos k).le
      (hI.discount_lt_one k) (F := F) (fun u' hu' ↦ (hd₀ u' hu').2.1) hU_aug
      (show s' ∈ F from hs'))

/-- Primal Item 1 order-violation suppression theorem: for large enough order-excess penalty
`M₂`, no optimal deterministic policy `d` for `augmentedInventoryCost` chooses an order-violating
action `a` at state `s`. -/
theorem augmentedInventory_order_strictly_suboptimal [Fintype K] [∀ k, Fintype (S k)]
    [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] (hI : I.WellFormed) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (k : K) (x u : R → ℝ) {d : S k → A k}
    (hd : ProbabilityTheory.mdpPolicyValue (I.transition k)
        (fun s' a' ↦ augmentedInventoryCost I M₁ M₂ k s' a' x u) (I.discount k)
        (ProbabilityTheory.deterministicPolicyMatrix d) =
      ProbabilityTheory.mdpOptimalValue (I.transition k)
        (fun s' a' ↦ augmentedInventoryCost I M₁ M₂ k s' a' x u) (I.discount k))
    {s : S k} {a a₀ : A k} {d₀ : S k → A k} {L U : ℝ}
    (ha₀_ord : ∀ i, I.stateInv k s i + I.actionOrder k a₀ i ≤ I.capacity i * x i)
    (ha₀_next : ∀ s'', I.transition k s a₀ s'' ≠ 0 →
      ∀ i, I.stateInv k s'' i ≤ I.capacity i * x i)
    (ha₀_cost : I.toMdpDesignProgram.immediateCost k s a₀ (Sum.elim x u) ≤ U)
    (hd₀ : ∀ s', (∀ i, I.stateInv k s' i ≤ I.capacity i * x i) →
      (∀ i, I.stateInv k s' i + I.actionOrder k (d₀ s') i ≤ I.capacity i * x i) ∧
      (∀ s'', I.transition k s' (d₀ s') s'' ≠ 0 → ∀ i, I.stateInv k s'' i ≤ I.capacity i * x i) ∧
      I.toMdpDesignProgram.immediateCost k s' (d₀ s') (Sum.elim x u) ≤ U)
    (hL : ∀ s' a', L ≤ I.toMdpDesignProgram.immediateCost k s' a' (Sum.elim x u))
    (hM₂_thr : (U - L) / (1 - I.discount k) <
      M₂ * ∑ i : R, inventoryOrderExcess (I.stateInv k s i) (I.actionOrder k a i)
        (I.capacity i) (x i)) :
    d s ≠ a := by
  let cAug := fun s' a' ↦ augmentedInventoryCost I M₁ M₂ k s' a' x u
  let vStar := ProbabilityTheory.mdpOptimalValue (I.transition k) cAug (I.discount k)
  have hsub := ProbabilityTheory.isMdpSubharmonic_mdpOptimalValue (hI.transition_kernel k) cAug
    (hI.discount_pos k).le (hI.discount_lt_one k)
  rw [ProbabilityTheory.isMdpSubharmonic_iff] at hsub
  have hopt_ge : ∀ s', L / (1 - I.discount k) ≤ vStar s' := fun s' ↦ by
    have hnn : 0 ≤ ∑ i : R, inventoryStateExcess (I.stateInv k s' i) (I.capacity i) (x i) :=
      Finset.sum_nonneg fun i _ ↦ inventoryStateExcess_nonneg _ _ _
    linarith [augmented_optValue_ge_add_stateExcess I hI hM₁ hM₂ k x u hL s', mul_nonneg hM₁ hnn]
  have hsum_le : ∑ s'', I.transition k s a₀ s'' * vStar s'' ≤ U / (1 - I.discount k) :=
    calc ∑ s'', I.transition k s a₀ s'' * vStar s''
        ≤ ∑ s'', I.transition k s a₀ s'' * (U / (1 - I.discount k)) :=
          Finset.sum_le_sum fun s'' _ ↦ by
            by_cases h0 : I.transition k s a₀ s'' = 0
            · simp [h0]
            · exact mul_le_mul_of_nonneg_left
                (augmented_optValue_le_on_ok I hI M₁ M₂ k x u hd₀ (ha₀_next s'' h0))
                ((hI.transition_kernel k).nonneg s a₀ s'')
      _ = U / (1 - I.discount k) := by
          rw [← Finset.sum_mul, (hI.transition_kernel k).sum_eq_one s a₀, one_mul]
  have hord0 : ∑ i : R, inventoryOrderExcess (I.stateInv k s i) (I.actionOrder k a₀ i)
      (I.capacity i) (x i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ (inventoryOrderExcess_eq_zero_iff _ _ _ _).mpr (ha₀_ord i)
  have hca₀ : cAug s a₀ ≤ U + M₁ * ∑ i : R,
      inventoryStateExcess (I.stateInv k s i) (I.capacity i) (x i) := by
    simp only [cAug, augmentedInventoryCost_apply, hord0, mul_zero, add_zero]; linarith [ha₀_cost]
  have hca : L + M₁ * ∑ i : R, inventoryStateExcess (I.stateInv k s i) (I.capacity i) (x i) +
      M₂ * ∑ i : R, inventoryOrderExcess (I.stateInv k s i) (I.actionOrder k a i)
        (I.capacity i) (x i) ≤ cAug s a := by
    simp only [cAug, augmentedInventoryCost_apply]; linarith [hL s a]
  have hlt := (hsub s a₀).trans_lt (qValue_lt_of_excess_gap ((hI.transition_kernel k).nonneg s a)
    ((hI.transition_kernel k).sum_eq_one s a) (hI.discount_pos k).le (hI.discount_lt_one k)
    hopt_ge hsum_le hca₀ hca hM₂_thr)
  intro hds
  have hfp := congr_fun (ProbabilityTheory.mdpPolicyBellmanOp_mdpPolicyValue
    (hI.transition_kernel k) cAug (hI.discount_pos k).le (hI.discount_lt_one k)
    (ProbabilityTheory.isStochasticMatrix_deterministicPolicyMatrix d)) s
  simp only [ProbabilityTheory.mdpPolicyBellmanOp_apply,
    ProbabilityTheory.mdpPolicyCost_deterministicPolicyMatrix,
    ProbabilityTheory.mdpPolicyTransitionMatrix_deterministicPolicyMatrix] at hfp
  change ProbabilityTheory.mdpPolicyValue (I.transition k) cAug (I.discount k)
    (ProbabilityTheory.deterministicPolicyMatrix d) = vStar at hd
  rw [hd, hds] at hfp
  exact hlt.ne hfp.symm

/-- Primal Item 1 state-violation suppression theorem: under the exit-penalty threshold, any
optimal deterministic policy `d` for `augmentedInventoryCost` starting at a capacity-feasible
state `s` transitions only to capacity-feasible next states. -/
theorem augmentedInventory_state_violation_avoided [Fintype K] [∀ k, Fintype (S k)]
    [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] (hI : I.WellFormed) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (k : K) (x u : R → ℝ) {d : S k → A k}
    (hd : ProbabilityTheory.mdpPolicyValue (I.transition k)
        (fun s' a' ↦ augmentedInventoryCost I M₁ M₂ k s' a' x u) (I.discount k)
        (ProbabilityTheory.deterministicPolicyMatrix d) =
      ProbabilityTheory.mdpOptimalValue (I.transition k)
        (fun s' a' ↦ augmentedInventoryCost I M₁ M₂ k s' a' x u) (I.discount k))
    {s : S k} (hs : ∀ i, I.stateInv k s i ≤ I.capacity i * x i)
    {d₀ : S k → A k} {L U : ℝ}
    (hd₀ : ∀ s', (∀ i, I.stateInv k s' i ≤ I.capacity i * x i) →
      (∀ i, I.stateInv k s' i + I.actionOrder k (d₀ s') i ≤ I.capacity i * x i) ∧
      (∀ s'', I.transition k s' (d₀ s') s'' ≠ 0 → ∀ i, I.stateInv k s'' i ≤ I.capacity i * x i) ∧
      I.toMdpDesignProgram.immediateCost k s' (d₀ s') (Sum.elim x u) ≤ U)
    (hL : ∀ s' a', L ≤ I.toMdpDesignProgram.immediateCost k s' a' (Sum.elim x u))
    (hExit : ∀ a' : A k,
      (∃ s'', I.transition k s a' s'' ≠ 0 ∧ ¬ ∀ i, I.stateInv k s'' i ≤ I.capacity i * x i) →
      (U - L) / (1 - I.discount k) <
        M₂ * ∑ i : R, inventoryOrderExcess (I.stateInv k s i) (I.actionOrder k a' i)
            (I.capacity i) (x i) +
          I.discount k * ∑ s'', if ∀ i, I.stateInv k s'' i ≤ I.capacity i * x i then 0 else
            I.transition k s a' s'' *
              (M₁ * ∑ i : R, inventoryStateExcess (I.stateInv k s'' i) (I.capacity i) (x i))) :
    ∀ s'', I.transition k s (d s) s'' ≠ 0 → ∀ i, I.stateInv k s'' i ≤ I.capacity i * x i := by
  classical
  let cAug := fun s' a' ↦ augmentedInventoryCost I M₁ M₂ k s' a' x u
  let vStar := ProbabilityTheory.mdpOptimalValue (I.transition k) cAug (I.discount k)
  let statePen : S k → ℝ := fun s'' ↦
    M₁ * ∑ i : R, inventoryStateExcess (I.stateInv k s'' i) (I.capacity i) (x i)
  have hopt_ge_state := augmented_optValue_ge_add_stateExcess I hI hM₁ hM₂ k x u hL
  have hopt_ge : ∀ s'', L / (1 - I.discount k) ≤ vStar s'' := fun s'' ↦ by
    have hnn : 0 ≤ ∑ i : R, inventoryStateExcess (I.stateInv k s'' i) (I.capacity i) (x i) :=
      Finset.sum_nonneg fun i _ ↦ inventoryStateExcess_nonneg _ _ _
    linarith [hopt_ge_state s'', show 0 ≤ statePen s'' from mul_nonneg hM₁ hnn]
  intro s'' hs''
  by_contra hs''_bad
  have hthr := hExit (d s) ⟨s'', hs'', hs''_bad⟩
  have hv_ub := augmented_optValue_le_on_ok I hI M₁ M₂ k x u hd₀ hs
  have hnn1 : 0 ≤ ∑ i : R, inventoryStateExcess (I.stateInv k s i) (I.capacity i) (x i) :=
    Finset.sum_nonneg fun i _ ↦ inventoryStateExcess_nonneg _ _ _
  have hca' : L + M₂ * ∑ i : R, inventoryOrderExcess (I.stateInv k s i)
      (I.actionOrder k (d s) i) (I.capacity i) (x i) ≤ cAug s (d s) := by
    simp only [cAug, augmentedInventoryCost_apply]; linarith [hL s (d s), mul_nonneg hM₁ hnn1]
  have hsum_lb : L / (1 - I.discount k) + ∑ s''', (if ∀ i, I.stateInv k s''' i ≤
        I.capacity i * x i then 0 else I.transition k s (d s) s''' * statePen s''') ≤
      ∑ s''', I.transition k s (d s) s''' * vStar s''' := by
    have hbase : L / (1 - I.discount k) =
        ∑ s''', I.transition k s (d s) s''' * (L / (1 - I.discount k)) := by
      rw [← Finset.sum_mul, (hI.transition_kernel k).sum_eq_one s (d s), one_mul]
    rw [hbase, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun s''' _ ↦ ?_
    split_ifs
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_left (hopt_ge s''') ((hI.transition_kernel k).nonneg s (d s) s''')
    · linarith [mul_le_mul_of_nonneg_left (hopt_ge_state s''')
        ((hI.transition_kernel k).nonneg s (d s) s''')]
  have hdiff : U / (1 - I.discount k) - L / (1 - I.discount k) =
      (U - L) / (1 - I.discount k) := by ring
  have hlt_q : vStar s < cAug s (d s) +
      I.discount k * ∑ s''', I.transition k s (d s) s''' * vStar s''' := by
    linarith [add_mul_div_one_sub (L := L) (hI.discount_lt_one k).ne,
      mul_le_mul_of_nonneg_left hsum_lb (hI.discount_pos k).le]
  have hfp := congr_fun (ProbabilityTheory.mdpPolicyBellmanOp_mdpPolicyValue
    (hI.transition_kernel k) cAug (hI.discount_pos k).le (hI.discount_lt_one k)
    (ProbabilityTheory.isStochasticMatrix_deterministicPolicyMatrix d)) s
  simp only [ProbabilityTheory.mdpPolicyBellmanOp_apply,
    ProbabilityTheory.mdpPolicyCost_deterministicPolicyMatrix,
    ProbabilityTheory.mdpPolicyTransitionMatrix_deterministicPolicyMatrix] at hfp
  change ProbabilityTheory.mdpPolicyValue (I.transition k) cAug (I.discount k)
    (ProbabilityTheory.deterministicPolicyMatrix d) = vStar at hd
  rw [hd] at hfp
  exact hlt_q.ne hfp.symm
end Augmented
end InventoryPenalties

end Papers.arxiv_2304_03765
