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

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Probability.Control.CostLinearProgramming

/-!
# Markov Decision Process Design: Core Structures and Definitions

Foundational mathematical structures, standing regularity assumptions, objective and feasibility
predicates, and Bellman primal/dual LP interfaces for Section 2 of
Seth Brown, Saumya Sinha, and Andrew Schaefer,
*Markov Decision Process Design: A Framework for Integrating Strategic and Operational Decisions*
(`arXiv:2304.03765v4`, `main-notemplate.tex`).

## Main declarations

- `Papers.arxiv_2304_03765.MdpDesignProgram`,
  `Papers.arxiv_2304_03765.MdpDesignProgram.WellFormed`.
- `MdpDesignProgram.immediateCost`, `MdpDesignProgram.immediateCostAff`,
  `MdpDesignProgram.continuous_immediateCostAff`, `MdpDesignProgram.policyCostVec`,
  `MdpDesignProgram.policyValue`, `MdpDesignProgram.optValue`, `MdpDesignProgram.scenarioRecourse`,
  `MdpDesignProgram.designObjective`, `MdpDesignProgram.IsDesignFeasible`,
  `MdpDesignProgram.designFeasibleSet`, `MdpDesignProgram.IsDesignOptimal`.
- `MdpDesignProgram.IsBellmanLPFeasible`, `Papers.arxiv_2304_03765.bellmanLPObj`,
  `MdpDesignProgram.bellmanLPArgmax`, `MdpDesignProgram.IsDualMdpLPFeasible`.

## Source correspondence

- `main-notemplate.tex`:
  - Section 2 (`\label{sec:model}`, `\eqref{eqn:design}`, `\eqref{eqn:val_policy}`,
    `\eqref{eqn:LP}`, `\eqref{eqn:bilevel}`, `\eqref{eqn:LPdual}`, `\eqref{eqn:mip_reform}`):
    `MdpDesignProgram`, `MdpDesignProgram.WellFormed`, `immediateCost`, `immediateCostAff`,
    `policyCostVec`, `policyValue`, `optValue`, `scenarioRecourse`, `designObjective`,
    `IsDesignFeasible`, `designFeasibleSet`, `IsDesignOptimal`, `IsBellmanLPFeasible`,
    `bellmanLPObj`, `bellmanLPArgmax`, `IsDualMdpLPFeasible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03765

open Finset Matrix
open scoped BigOperators

/-! ### 1. General MDP Design Program and Well-Formedness -/

/-- A two-phase Markov decision process design program with strategic mixed-integer design
variables `x : N → ℝ` constrained by `A x = b` and `x ∈ X`, finite scenario set `K` with
scenario probabilities `scenarioProb`, and scenario-dependent discounted infinite-horizon MDP
operational problems with affine immediate costs `(f_{s,a}^k)ᵀ x + g_{s,a}^k`. -/
@[ext]
structure MdpDesignProgram (M N K : Type*) (S A : K → Type*) where
  /-- First-stage strategic design cost vector `c : N → ℝ`. -/
  designCost : N → ℝ
  /-- First-stage equality constraint matrix `A : Matrix M N ℝ`. -/
  constraintMat : Matrix M N ℝ
  /-- First-stage equality constraint right-hand side `b : M → ℝ`. -/
  constraintRhs : M → ℝ
  /-- Mixed-integer feasibility domain `X ⊆ ℝ^N`. -/
  feasibleSet : Set (N → ℝ)
  /-- Subset `I ⊆ N` of design coordinates restricted to integer values. -/
  intIndices : Set N
  /-- Probability `q_k` assigned to each scenario `k ∈ K`. -/
  scenarioProb : K → ℝ
  /-- Scenario-dependent MDP transition kernel `p^k(s' | s, a)` given as `transition k s a s'`. -/
  transition : ∀ k, S k → A k → S k → ℝ
  /-- Design-variable coefficient vector `f_{s,a}^k : N → ℝ` in the immediate cost. -/
  costCoeff : ∀ k, S k → A k → N → ℝ
  /-- Constant immediate-cost term `g_{s,a}^k : ℝ` for scenario `k`, state `s`, action `a`. -/
  costConst : ∀ k, S k → A k → ℝ
  /-- Scenario-dependent MDP discount factor `λ_k ∈ (0, 1)`. -/
  discount : K → ℝ
  /-- Initial state distribution `α^k : S k → ℝ` in scenario `k`. -/
  initDist : ∀ k, S k → ℝ

/-- Standing regularity assumptions on an `MdpDesignProgram`: `feasibleSet` respects integrality
on `intIndices`, scenario probabilities are strictly positive and sum to `1`, discount factors lie
in `(0, 1)`, every scenario transition family is a row-stochastic MDP transition kernel, and
every scenario initial distribution is a probability vector summing to `1`. -/
structure MdpDesignProgram.WellFormed {M N K : Type*} {S A : K → Type*}
    [Fintype M] [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) : Prop where
  /-- All design vectors in `P.feasibleSet` are integral on coordinates in `P.intIndices`. -/
  feasible_subset_mixedInt : P.feasibleSet ⊆ mixedIntPoints P.intIndices
  /-- Every scenario has strictly positive probability. -/
  scenarioProb_pos : ∀ k, 0 < P.scenarioProb k
  /-- Scenario probabilities sum to `1`. -/
  sum_scenarioProb_eq_one : ∑ k, P.scenarioProb k = 1
  /-- Every scenario discount factor is strictly positive. -/
  discount_pos : ∀ k, 0 < P.discount k
  /-- Every scenario discount factor is strictly less than `1`. -/
  discount_lt_one : ∀ k, P.discount k < 1
  /-- Each scenario transition family is a row-stochastic MDP kernel. -/
  transition_kernel : ∀ k, ProbabilityTheory.IsMDPTransitionKernel (P.transition k)
  /-- Initial state weights are nonnegative in every scenario. -/
  initDist_nonneg : ∀ k s, 0 ≤ P.initDist k s
  /-- Initial state weights sum to `1` in every scenario. -/
  sum_initDist_eq_one : ∀ k, ∑ s, P.initDist k s = 1

namespace MdpDesignProgram

section WellFormedProjections

variable {M N K : Type*} {S A : K → Type*}
variable [Fintype M] [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
variable {P : MdpDesignProgram M N K S A}

/-- Every scenario discount factor of a well-formed MDP design program is nonnegative. -/
theorem WellFormed.discount_nonneg (hP : P.WellFormed) (k : K) : 0 ≤ P.discount k :=
  (hP.discount_pos k).le

/-- Every scenario probability of a well-formed MDP design program is nonnegative. -/
theorem WellFormed.scenarioProb_nonneg (hP : P.WellFormed) (k : K) : 0 ≤ P.scenarioProb k :=
  (hP.scenarioProb_pos k).le

/-- Every scenario probability of a well-formed MDP design program is at most `1`. -/
theorem WellFormed.scenarioProb_le_one (hP : P.WellFormed) (k : K) : P.scenarioProb k ≤ 1 :=
  (Finset.single_le_sum (fun k' _ ↦ hP.scenarioProb_nonneg k') (Finset.mem_univ k)).trans_eq
    hP.sum_scenarioProb_eq_one

/-- Every initial state probability of a well-formed MDP design program is at most `1`. -/
theorem WellFormed.initDist_le_one (hP : P.WellFormed) (k : K) (s : S k) : P.initDist k s ≤ 1 :=
  (Finset.single_le_sum (fun s' _ ↦ hP.initDist_nonneg k s') (Finset.mem_univ s)).trans_eq
    (hP.sum_initDist_eq_one k)

/-- A well-formed MDP design program has at least one scenario, since `∑ k, P.scenarioProb k = 1`.
-/
theorem WellFormed.nonempty_scenarios (hP : P.WellFormed) : Nonempty K :=
  Finset.univ_nonempty_iff.mp
    (Finset.nonempty_of_sum_ne_zero (by rw [hP.sum_scenarioProb_eq_one]; exact one_ne_zero))

/-- Every scenario of a well-formed MDP design program has a nonempty state space, since
`∑ s, P.initDist k s = 1`. -/
theorem WellFormed.nonempty_states (hP : P.WellFormed) (k : K) : Nonempty (S k) :=
  Finset.univ_nonempty_iff.mp
    (Finset.nonempty_of_sum_ne_zero (by rw [hP.sum_initDist_eq_one k]; exact one_ne_zero))

end WellFormedProjections

/-! ### 2. Operational Costs, Value Functions, Design Objectives, and Bellman LPs -/

section Operations

variable {M N K : Type*} {S A : K → Type*}

/-- Immediate one-step cost `(f_{s,a}^k)ᵀ x + g_{s,a}^k` at scenario `k`, state `s`, action `a`,
and strategic design decision `x`. -/
def immediateCost [Fintype N] (P : MdpDesignProgram M N K S A) (k : K) (s : S k) (a : A k)
    (x : N → ℝ) : ℝ :=
  P.costCoeff k s a ⬝ᵥ x + P.costConst k s a

/-- Definitional formula for `immediateCost`. -/
lemma immediateCost_def [Fintype N] (P : MdpDesignProgram M N K S A) (k : K) (s : S k) (a : A k) :
    P.immediateCost k s a = fun x ↦ P.costCoeff k s a ⬝ᵥ x + P.costConst k s a := by rfl

/-- Pointwise evaluation of `immediateCost` at `x`. -/
@[simp, grind =]
lemma immediateCost_apply [Fintype N] (P : MdpDesignProgram M N K S A) (k : K) (s : S k)
    (a : A k) (x : N → ℝ) :
    P.immediateCost k s a x = P.costCoeff k s a ⬝ᵥ x + P.costConst k s a := by rfl

/-- Immediate one-step cost bundled as an affine map `(N → ℝ) →ᵃ[ℝ] ℝ`. -/
def immediateCostAff [Fintype N] (P : MdpDesignProgram M N K S A) (k : K) (s : S k) (a : A k) :
    (N → ℝ) →ᵃ[ℝ] ℝ where
  toFun x := P.costCoeff k s a ⬝ᵥ x + P.costConst k s a
  linear :=
    { toFun := fun x ↦ P.costCoeff k s a ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add _ x y
      map_smul' := fun r x ↦ by simp [dotProduct_smul] }
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_add]
    ring

/-- Definitional formula for the coercion of `immediateCostAff`. -/
lemma immediateCostAff_def [Fintype N] (P : MdpDesignProgram M N K S A) (k : K) (s : S k)
    (a : A k) :
    (P.immediateCostAff k s a : (N → ℝ) → ℝ) = P.immediateCost k s a := by rfl

/-- Pointwise evaluation of `immediateCostAff` at `x`. -/
@[simp, grind =]
lemma immediateCostAff_apply [Fintype N] (P : MdpDesignProgram M N K S A) (k : K) (s : S k)
    (a : A k) (x : N → ℝ) :
    P.immediateCostAff k s a x = P.costCoeff k s a ⬝ᵥ x + P.costConst k s a := by rfl

/-- Evaluation of `immediateCostAff` agrees with `immediateCost`. -/
lemma immediateCostAff_eq_immediateCost [Fintype N] (P : MdpDesignProgram M N K S A) (k : K)
    (s : S k) (a : A k) (x : N → ℝ) :
    P.immediateCostAff k s a x = P.immediateCost k s a x := by rfl

/-- Continuity of `immediateCostAff` on `N → ℝ`. -/
theorem continuous_immediateCostAff [Fintype N] (P : MdpDesignProgram M N K S A) (k : K)
    (s : S k) (a : A k) :
    Continuous (P.immediateCostAff k s a) := by
  change Continuous fun x : N → ℝ ↦ (∑ j : N, P.costCoeff k s a j * x j) + P.costConst k s a
  exact (continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (continuous_apply j)).add continuous_const

/-- One-step cost vector `h_{d^k}(x)` induced by a stationary deterministic decision rule
`d : S k → A k` at design vector `x`. -/
def policyCostVec [Fintype N] (P : MdpDesignProgram M N K S A) (k : K) (d : S k → A k)
    (x : N → ℝ) (s : S k) : ℝ :=
  P.immediateCost k s (d s) x

/-- Definitional formula for `policyCostVec`. -/
lemma policyCostVec_def [Fintype N] (P : MdpDesignProgram M N K S A) (k : K) (d : S k → A k)
    (x : N → ℝ) :
    P.policyCostVec k d x = fun s ↦ P.immediateCost k s (d s) x := by rfl

/-- Pointwise evaluation of `policyCostVec` at state `s`. -/
@[simp, grind =]
lemma policyCostVec_apply [Fintype N] (P : MdpDesignProgram M N K S A) (k : K) (d : S k → A k)
    (x : N → ℝ) (s : S k) :
    P.policyCostVec k d x s = P.costCoeff k s (d s) ⬝ᵥ x + P.costConst k s (d s) := by rfl

/-- `policyCostVec` equals `immediateCost` evaluated at `(s, d s)`. -/
lemma policyCostVec_eq_immediateCost [Fintype N] (P : MdpDesignProgram M N K S A) (k : K)
    (d : S k → A k) (x : N → ℝ) (s : S k) :
    P.policyCostVec k d x s = P.immediateCost k s (d s) x := by rfl

/-- Infinite-horizon discounted value vector `v_d^k(x)` of a deterministic stationary policy
`d : S k → A k` in scenario `k`. -/
noncomputable def policyValue [Fintype N] (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] (d : S k → A k) (x : N → ℝ) : S k → ℝ :=
  ProbabilityTheory.mdpPolicyValue (P.transition k) (fun s a ↦ P.immediateCost k s a x)
    (P.discount k) (ProbabilityTheory.deterministicPolicyMatrix d)

/-- Definitional formula for `policyValue`. -/
lemma policyValue_def [Fintype N] (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] (d : S k → A k) (x : N → ℝ) :
    P.policyValue k d x =
      ProbabilityTheory.mdpPolicyValue (P.transition k) (fun s a ↦ P.immediateCost k s a x)
        (P.discount k) (ProbabilityTheory.deterministicPolicyMatrix d) := by rfl

/-- Pointwise evaluation of `policyValue` at state `s`. -/
@[simp, grind =]
lemma policyValue_apply [Fintype N] (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] (d : S k → A k) (x : N → ℝ) (s : S k) :
    P.policyValue k d x s =
      ProbabilityTheory.mdpPolicyValue (P.transition k)
        (fun s a ↦ P.costCoeff k s a ⬝ᵥ x + P.costConst k s a)
        (P.discount k) (ProbabilityTheory.deterministicPolicyMatrix d) s := by rfl

/-- Optimal discounted state-value vector `v^k(x)` of the scenario-`k` operational MDP. -/
noncomputable def optValue [Fintype N] (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] [Nonempty (A k)] (x : N → ℝ) : S k → ℝ :=
  ProbabilityTheory.mdpOptimalValue (P.transition k) (fun s a ↦ P.immediateCost k s a x)
    (P.discount k)

/-- Definitional formula for `optValue`. -/
lemma optValue_def [Fintype N] (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] [Nonempty (A k)] (x : N → ℝ) :
    P.optValue k x =
      ProbabilityTheory.mdpOptimalValue (P.transition k) (fun s a ↦ P.immediateCost k s a x)
        (P.discount k) := by rfl

/-- Pointwise evaluation of `optValue` at state `s`. -/
@[simp, grind =]
lemma optValue_apply [Fintype N] (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] [Nonempty (A k)] (x : N → ℝ) (s : S k) :
    P.optValue k x s =
      ProbabilityTheory.mdpOptimalValue (P.transition k)
        (fun s a ↦ P.costCoeff k s a ⬝ᵥ x + P.costConst k s a) (P.discount k) s := by rfl

/-- Expected optimal operational recourse `u^k(x) = (α^k)ᵀ v^k(x)` in scenario `k`. -/
noncomputable def scenarioRecourse [Fintype N] (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] [Nonempty (A k)] (x : N → ℝ) : ℝ :=
  P.initDist k ⬝ᵥ P.optValue k x

/-- Definitional formula for `scenarioRecourse`. -/
lemma scenarioRecourse_def [Fintype N] (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] [Nonempty (A k)] :
    P.scenarioRecourse k = fun x ↦ P.initDist k ⬝ᵥ P.optValue k x := by rfl

/-- Pointwise evaluation of `scenarioRecourse` at `x`. -/
@[simp, grind =]
lemma scenarioRecourse_apply [Fintype N] (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] [Nonempty (A k)] (x : N → ℝ) :
    P.scenarioRecourse k x = P.initDist k ⬝ᵥ P.optValue k x := by rfl

/-- Sum expansion of `scenarioRecourse`. -/
lemma scenarioRecourse_eq_sum [Fintype N] (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] [Nonempty (A k)] (x : N → ℝ) :
    P.scenarioRecourse k x = ∑ s, P.initDist k s * P.optValue k x s := by rfl

/-- Total integrated design-and-operational objective `cᵀ x + ∑ k, q_k u^k(x)`. -/
noncomputable def designObjective [Fintype N] [Fintype K]
    [∀ k, Fintype (S k)] [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) : ℝ :=
  P.designCost ⬝ᵥ x + ∑ k, P.scenarioProb k * P.scenarioRecourse k x

/-- Definitional formula for `designObjective`. -/
lemma designObjective_def [Fintype N] [Fintype K]
    [∀ k, Fintype (S k)] [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (P : MdpDesignProgram M N K S A) :
    P.designObjective = fun x ↦
      P.designCost ⬝ᵥ x + ∑ k, P.scenarioProb k * P.scenarioRecourse k x := by rfl

/-- Pointwise evaluation of `designObjective` at `x`. -/
@[simp, grind =]
lemma designObjective_apply [Fintype N] [Fintype K]
    [∀ k, Fintype (S k)] [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) :
    P.designObjective x =
      P.designCost ⬝ᵥ x + ∑ k, P.scenarioProb k * (P.initDist k ⬝ᵥ P.optValue k x) := by rfl

/-- First-stage design feasibility predicate: `A x = b` and `x ∈ X`. -/
def IsDesignFeasible [Fintype N] (P : MdpDesignProgram M N K S A) (x : N → ℝ) : Prop :=
  P.constraintMat *ᵥ x = P.constraintRhs ∧ x ∈ P.feasibleSet

/-- Definitional formula for `IsDesignFeasible`. -/
lemma isDesignFeasible_def [Fintype N] (P : MdpDesignProgram M N K S A) (x : N → ℝ) :
    P.IsDesignFeasible x = (P.constraintMat *ᵥ x = P.constraintRhs ∧ x ∈ P.feasibleSet) := by rfl

/-- Characterization of `IsDesignFeasible`. -/
@[simp, grind =]
lemma isDesignFeasible_iff [Fintype N] (P : MdpDesignProgram M N K S A) (x : N → ℝ) :
    P.IsDesignFeasible x ↔ P.constraintMat *ᵥ x = P.constraintRhs ∧ x ∈ P.feasibleSet := Iff.rfl

/-- Set of all feasible first-stage design decisions. -/
def designFeasibleSet [Fintype N] (P : MdpDesignProgram M N K S A) : Set (N → ℝ) :=
  {x | P.IsDesignFeasible x}

/-- Definitional formula for `designFeasibleSet`. -/
lemma designFeasibleSet_def [Fintype N] (P : MdpDesignProgram M N K S A) :
    P.designFeasibleSet = {x | P.IsDesignFeasible x} := by rfl

/-- Membership characterization for `designFeasibleSet`. -/
@[simp, grind =]
lemma mem_designFeasibleSet_iff [Fintype N] (P : MdpDesignProgram M N K S A) (x : N → ℝ) :
    x ∈ P.designFeasibleSet ↔ P.constraintMat *ᵥ x = P.constraintRhs ∧ x ∈ P.feasibleSet := Iff.rfl

/-- Membership of `x` in `designFeasibleSet` in terms of `IsDesignFeasible`. -/
lemma mem_designFeasibleSet_iff_isDesignFeasible [Fintype N] (P : MdpDesignProgram M N K S A)
    (x : N → ℝ) :
    x ∈ P.designFeasibleSet ↔ P.IsDesignFeasible x := Iff.rfl

/-- Global optimality of a first-stage design decision `x` for the integrated MDP design problem. -/
def IsDesignOptimal [Fintype N] [Fintype K]
    [∀ k, Fintype (S k)] [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) : Prop :=
  P.IsDesignFeasible x ∧ IsMinOn P.designObjective P.designFeasibleSet x

/-- Definitional formula for `IsDesignOptimal`. -/
lemma isDesignOptimal_def [Fintype N] [Fintype K]
    [∀ k, Fintype (S k)] [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) :
    P.IsDesignOptimal x =
      (P.IsDesignFeasible x ∧ IsMinOn P.designObjective P.designFeasibleSet x) := by rfl

/-- Characterization of `IsDesignOptimal`. -/
@[simp, grind =]
lemma isDesignOptimal_iff [Fintype N] [Fintype K]
    [∀ k, Fintype (S k)] [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) :
    P.IsDesignOptimal x ↔
      (P.constraintMat *ᵥ x = P.constraintRhs ∧ x ∈ P.feasibleSet) ∧
        IsMinOn P.designObjective P.designFeasibleSet x := Iff.rfl

/-- Primal Bellman linear-programming feasibility in scenario `k` at design vector `x`,
defined by Bellman subharmonicity `v_s ≤ (f_{s,a}^k)ᵀ x + g_{s,a}^k + λ_k ∑ s', p^k v_{s'}`. -/
def IsBellmanLPFeasible [Fintype N] (P : MdpDesignProgram M N K S A) (k : K) [Fintype (S k)]
    (x : N → ℝ) (v : S k → ℝ) : Prop :=
  ProbabilityTheory.IsMdpSubharmonic (P.transition k) (fun s a ↦ P.immediateCost k s a x)
    (P.discount k) v

/-- Definitional formula for `IsBellmanLPFeasible`. -/
lemma isBellmanLPFeasible_def [Fintype N] (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] (x : N → ℝ) (v : S k → ℝ) :
    P.IsBellmanLPFeasible k x v =
      ProbabilityTheory.IsMdpSubharmonic (P.transition k) (fun s a ↦ P.immediateCost k s a x)
        (P.discount k) v := by rfl

/-- Characterization of `IsBellmanLPFeasible` in terms of `ProbabilityTheory.IsMdpSubharmonic`. -/
lemma isBellmanLPFeasible_iff_isMdpSubharmonic [Fintype N] (P : MdpDesignProgram M N K S A)
    (k : K) [Fintype (S k)] (x : N → ℝ) (v : S k → ℝ) :
    P.IsBellmanLPFeasible k x v ↔
      ProbabilityTheory.IsMdpSubharmonic (P.transition k) (fun s a ↦ P.immediateCost k s a x)
        (P.discount k) v := Iff.rfl

/-- Inequality characterization of `IsBellmanLPFeasible`. -/
@[simp, grind =]
lemma isBellmanLPFeasible_iff [Fintype N] (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] (x : N → ℝ) (v : S k → ℝ) :
    P.IsBellmanLPFeasible k x v ↔
      ∀ s a, v s ≤ (P.costCoeff k s a ⬝ᵥ x + P.costConst k s a) +
        P.discount k * ∑ s', P.transition k s a s' * v s' := by
  simp [isBellmanLPFeasible_def]

end Operations

end MdpDesignProgram

section BellmanLPObjective

/-- Unweighted Bellman primal LP objective `1ᵀ v = ∑ s, v s`. -/
def bellmanLPObj {S : Type*} [Fintype S] (v : S → ℝ) : ℝ := ∑ s, v s

/-- Definitional formula for `bellmanLPObj`. -/
lemma bellmanLPObj_def {S : Type*} [Fintype S] :
    (bellmanLPObj : (S → ℝ) → ℝ) = fun v ↦ ∑ s, v s := by rfl

/-- Pointwise evaluation of `bellmanLPObj`. -/
@[simp, grind =]
lemma bellmanLPObj_apply {S : Type*} [Fintype S] (v : S → ℝ) :
    bellmanLPObj v = ∑ s, v s := by rfl

end BellmanLPObjective

namespace MdpDesignProgram

section DualAndArgmax

variable {M N K : Type*} {S A : K → Type*}

/-- Optimal solution set `argmax { 1ᵀ v : IsBellmanLPFeasible P k x v }` of the lower-level
Bellman linear program in scenario `k` at design vector `x`. -/
def bellmanLPArgmax [Fintype N] (P : MdpDesignProgram M N K S A) (k : K) [Fintype (S k)]
    (x : N → ℝ) : Set (S k → ℝ) :=
  {v | P.IsBellmanLPFeasible k x v ∧ IsMaxOn bellmanLPObj {u | P.IsBellmanLPFeasible k x u} v}

/-- Definitional formula for `bellmanLPArgmax`. -/
lemma bellmanLPArgmax_def [Fintype N] (P : MdpDesignProgram M N K S A) (k : K) [Fintype (S k)]
    (x : N → ℝ) :
    P.bellmanLPArgmax k x = {v | P.IsBellmanLPFeasible k x v ∧
      IsMaxOn bellmanLPObj {u | P.IsBellmanLPFeasible k x u} v} := by rfl

/-- Membership characterization for `bellmanLPArgmax`. -/
@[simp, grind =]
lemma mem_bellmanLPArgmax_iff [Fintype N] (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] (x : N → ℝ) (v : S k → ℝ) :
    v ∈ P.bellmanLPArgmax k x ↔
      P.IsBellmanLPFeasible k x v ∧ IsMaxOn bellmanLPObj {u | P.IsBellmanLPFeasible k x u} v :=
  Iff.rfl

/-- Dual MDP linear-programming feasibility in scenario `k` with flow-demand right-hand side `w`:
nonnegative occupancy measure `μ ≥ 0` satisfying discounted flow conservation. -/
def IsDualMdpLPFeasible (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] (w : S k → ℝ) (μ : S k × A k → ℝ) : Prop :=
  ProbabilityTheory.IsMdpCostOccupancyFlow (P.transition k) (P.discount k) w μ

/-- Definitional formula for `IsDualMdpLPFeasible`. -/
lemma isDualMdpLPFeasible_def (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] (w : S k → ℝ) (μ : S k × A k → ℝ) :
    P.IsDualMdpLPFeasible k w μ =
      ProbabilityTheory.IsMdpCostOccupancyFlow (P.transition k) (P.discount k) w μ := by rfl

/-- Characterization of `IsDualMdpLPFeasible` via `ProbabilityTheory.IsMdpCostOccupancyFlow`. -/
lemma isDualMdpLPFeasible_iff_isMdpCostOccupancyFlow (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] (w : S k → ℝ) (μ : S k × A k → ℝ) :
    P.IsDualMdpLPFeasible k w μ ↔
      ProbabilityTheory.IsMdpCostOccupancyFlow (P.transition k) (P.discount k) w μ := Iff.rfl

/-- Flow-conservation and nonnegativity characterization of `IsDualMdpLPFeasible`. -/
@[simp, grind =]
lemma isDualMdpLPFeasible_iff (P : MdpDesignProgram M N K S A) (k : K)
    [Fintype (S k)] [Fintype (A k)] (w : S k → ℝ) (μ : S k × A k → ℝ) :
    P.IsDualMdpLPFeasible k w μ ↔
      (∀ s a, 0 ≤ μ (s, a)) ∧
        ∀ s, (∑ a, μ (s, a)) - P.discount k * ∑ s', ∑ a, μ (s', a) * P.transition k s' a s = w s :=
  Iff.rfl

end DualAndArgmax

end MdpDesignProgram

end Papers.arxiv_2304_03765
