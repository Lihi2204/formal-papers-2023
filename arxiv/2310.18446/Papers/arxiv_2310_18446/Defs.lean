module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyang Xu, Hu Ding, "A Novel Skip
   Orthogonal List for Dynamic Optimal Transport Problem", arXiv:2310.18446 (v1),
   https://arxiv.org/abs/2310.18446, DOI: https://doi.org/10.1609/aaai.v38i18.30073. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Eulerian
public import PaperLib.Combinatorics.Network.Potential
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Order.Circular.BasepointCut
public import PaperLib.Order.Circular.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Independence.Basic

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Foundations for Skip Orthogonal Lists and Dynamic Optimal Transport

Core definitions, canonical-carrier bridges, and foundational structural properties for
`arXiv:2310.18446v1` under standard Lean axioms:

1. **Discrete Optimal Transport and Network Simplex Potentials**: discrete transport cost,
   minimum-cost couplings on `MeasureTheory.IsWeightVec` and `MeasureTheory.IsDiscreteCoupling`,
   equivalent network-flow formulation on `A ⊕ B`, spanning-tree basis orientations via
   `Digraph.IsOrientationOf`, complementary slackness, adjusted cost matrices, and LP optimality.
2. **Euler Tour Digraphs and Circular Representations**: the looped bidirected tree digraph
   `T.toDigraph ⊔ Digraph.diagDigraph V`, exact arc cardinality `3 * |V| - 2`, degree balance,
   existence of closed Eulerian trails, and induced circular orders on directed tree arcs.
3. **2D Skip Orthogonal Lists, Cyclic Domination, and Lazy Propagation**: independent geometric
   node heights (`(1 - p) * p ^ k`), hierarchical orthogonal layers `S_ℓ × S_ℓ`, clockwise
   cyclic domination in 1D and 2D, bipartite block range updates, and lazy-propagation node
   invariants.

## Main declarations

- `Papers.arxiv_2310_18446.otPlanCost`, `Papers.arxiv_2310_18446.IsOptimalOTPlan`,
  `Papers.arxiv_2310_18446.optimalTransportCost`,
  `Papers.arxiv_2310_18446.otNodeWeight`, `Papers.arxiv_2310_18446.otExtendedCost`,
  `Papers.arxiv_2310_18446.IsFeasibleNetworkFlow`, `Papers.arxiv_2310_18446.adjustedCost`,
  `Papers.arxiv_2310_18446.SatisfiesComplementarySlackness`
- `Papers.arxiv_2310_18446.eulerTourDigraph`, `Papers.arxiv_2310_18446.EulerTourArc`,
  `Papers.arxiv_2310_18446.EulerTourRepresentation`
- `Papers.arxiv_2310_18446.skipGeomMeasure`, `Papers.arxiv_2310_18446.IsSkipHeightFamily`,
  `Papers.arxiv_2310_18446.canonicalSkipMeasure`,
  `Papers.arxiv_2310_18446.skipLevelSet`, `Papers.arxiv_2310_18446.skipOrthogonalLayer`,
  `Papers.arxiv_2310_18446.dominates1D`, `Papers.arxiv_2310_18446.dominates2D`,
  `Papers.arxiv_2310_18446.rangeUpdateMatrix`, `Papers.arxiv_2310_18446.AugmentedSkipList`,
  `Papers.arxiv_2310_18446.IsLazyConsistent`

## Source correspondence

- `body.tex` (`arXiv:2310.18446v1`):
  - `\label{sec:ot}`,
    `\label{eqn:complementaryslackness}`: `otPlanCost`, `IsOptimalOTPlan`,
    `optimalTransportCost`, `otNodeWeight`, `otExtendedCost`, `IsFeasibleNetworkFlow`,
    `sum_eq_zero_of_isFeasibleNetworkFlow`, `isDiscreteCoupling_iff_isFeasibleNetworkFlow_lift`,
    `adjustedCost`, `SatisfiesComplementarySlackness`,
    `isOptimalNetworkFlow_of_adjustedCost_nonneg`.
  - `\label{sec:ett}`, `\label{dfn:eulertourrepresent}`: `eulerTourDigraph`,
    `arcCount_eulerTourDigraph`, `arcCount_eulerTourDigraph_of_isTree`, `EulerTourArc`,
    `EulerTourRepresentation`, `nonempty_eulerTourRepresentation_of_isTree`.
  - `\label{sec:datastructure}`,
    `\label{dfn:2ddominate}`: `rangeUpdateMatrix`, `skipGeomMeasure`, `IsSkipHeightFamily`,
    `canonicalSkipMeasure`, `skipLevelSet`, `skipOrthogonalLayer`, `dominates1D`,
    `dominates2D`, `AugmentedSkipList`, `IsLazyConsistent`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for the small-level tail constant in
Appendix A).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_18446

open Finset Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### 1. Discrete Optimal Transport and Network Simplex Potentials -/

section BipartiteOT

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Total transport cost `∑ a, ∑ b, C a b * X a b` of a discrete transport plan `X` under cost
matrix `C`. -/
def otPlanCost (C : A → B → ℝ) (X : A → B → ℝ) : ℝ :=
  ∑ a : A, ∑ b : B, C a b * X a b

/-- Definitional equation for `otPlanCost`. -/
lemma otPlanCost_def (C : A → B → ℝ) (X : A → B → ℝ) :
    otPlanCost C X = ∑ a : A, ∑ b : B, C a b * X a b := by rfl

/-- The zero transport plan has zero transport cost. -/
@[simp, grind =]
theorem otPlanCost_zero_right (C : A → B → ℝ) :
    otPlanCost C (0 : A → B → ℝ) = 0 := by
  simp [otPlanCost]

/-- Optimality of a discrete coupling `X` for marginal weight vectors `α` and `β` under cost
matrix `C`. -/
def IsOptimalOTPlan (α : A → ℝ) (β : B → ℝ) (C : A → B → ℝ) (X : A → B → ℝ) : Prop :=
  IsDiscreteCoupling α β X ∧ ∀ Y : A → B → ℝ, IsDiscreteCoupling α β Y →
    otPlanCost C X ≤ otPlanCost C Y

/-- Definitional equation for `IsOptimalOTPlan`. -/
lemma isOptimalOTPlan_def (α : A → ℝ) (β : B → ℝ) (C : A → B → ℝ) (X : A → B → ℝ) :
    IsOptimalOTPlan α β C X = (IsDiscreteCoupling α β X ∧
      ∀ Y : A → B → ℝ, IsDiscreteCoupling α β Y → otPlanCost C X ≤ otPlanCost C Y) := by rfl

/-- Characterization of `IsOptimalOTPlan` by coupling feasibility and cost minimality. -/
@[simp, grind =]
theorem isOptimalOTPlan_iff {α : A → ℝ} {β : B → ℝ} {C : A → B → ℝ} {X : A → B → ℝ} :
    IsOptimalOTPlan α β C X ↔ IsDiscreteCoupling α β X ∧
      ∀ Y : A → B → ℝ, IsDiscreteCoupling α β Y → otPlanCost C X ≤ otPlanCost C Y := by rfl

/-- Minimum discrete optimal transport value `sInf (otPlanCost C '' {X | IsDiscreteCoupling α β X})`
between marginal distributions `α` and `β`. -/
def optimalTransportCost (α : A → ℝ) (β : B → ℝ) (C : A → B → ℝ) : ℝ :=
  sInf (otPlanCost C '' {X : A → B → ℝ | IsDiscreteCoupling α β X})

/-- Definitional equation for `optimalTransportCost`. -/
lemma optimalTransportCost_def (α : A → ℝ) (β : B → ℝ) (C : A → B → ℝ) :
    optimalTransportCost α β C =
      sInf (otPlanCost C '' {X : A → B → ℝ | IsDiscreteCoupling α β X}) := by rfl

/-- Attainment of the discrete optimal transport problem on probability weight vectors `α` and
`β`. -/
theorem exists_isOptimalOTPlan {α : A → ℝ} {β : B → ℝ} (hα : IsWeightVec α) (hβ : IsWeightVec β)
    (C : A → B → ℝ) :
    ∃ X : A → B → ℝ, IsOptimalOTPlan α β C X ∧ otPlanCost C X = optimalTransportCost α β C := by
  have hcomp : IsCompact {X : A → B → ℝ | IsDiscreteCoupling α β X} :=
    isCompact_setOf_isDiscreteCoupling α β
  have hne : {X : A → B → ℝ | IsDiscreteCoupling α β X}.Nonempty :=
    ⟨fun a b ↦ α a * β b, isDiscreteCoupling_mul hα hβ⟩
  have hcont : Continuous (otPlanCost C) := by
    unfold otPlanCost
    fun_prop
  obtain ⟨X, hX, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  refine ⟨X, ⟨hX, fun Y hY ↦ hmin hY⟩, ?_⟩
  rw [optimalTransportCost]
  exact le_antisymm
    (le_csInf (hne.image _) (by rintro _ ⟨Y, hY, rfl⟩; exact hmin hY))
    (csInf_le (hcomp.image hcont).bddBelow ⟨X, hX, rfl⟩)

end BipartiteOT

section BipartiteLiftDefs

variable {A B : Type*}

/-- Signed node supply-demand vector on `A ⊕ B`, equal to `α a` on `Sum.inl a` and `-β b` on
`Sum.inr b`. -/
def otNodeWeight (α : A → ℝ) (β : B → ℝ) : A ⊕ B → ℝ :=
  Sum.elim α (-β)

/-- Definitional equation for `otNodeWeight`. -/
lemma otNodeWeight_def (α : A → ℝ) (β : B → ℝ) :
    otNodeWeight α β = Sum.elim α (-β) := by rfl

@[simp, grind =]
theorem otNodeWeight_inl (α : A → ℝ) (β : B → ℝ) (a : A) :
    otNodeWeight α β (Sum.inl a) = α a := by rfl

@[simp, grind =]
theorem otNodeWeight_inr (α : A → ℝ) (β : B → ℝ) (b : B) :
    otNodeWeight α β (Sum.inr b) = -β b := by rfl

/-- Extended bipartite cost matrix on `A ⊕ B`, assigning `(C a b : WithTop ℝ)` to supply-to-demand
pairs `(Sum.inl a, Sum.inr b)` and `⊤` to all forbidden pairs. -/
def otExtendedCost (C : A → B → ℝ) : A ⊕ B → A ⊕ B → WithTop ℝ
  | Sum.inl a, Sum.inr b => (C a b : WithTop ℝ)
  | _, _ => ⊤

/-- Definitional equation for `otExtendedCost`. -/
lemma otExtendedCost_def (C : A → B → ℝ) (u v : A ⊕ B) :
    otExtendedCost C u v = match u, v with
      | Sum.inl a, Sum.inr b => (C a b : WithTop ℝ)
      | _, _ => ⊤ := by rfl

@[simp, grind =]
theorem otExtendedCost_inl_inr (C : A → B → ℝ) (a : A) (b : B) :
    otExtendedCost C (Sum.inl a) (Sum.inr b) = (C a b : WithTop ℝ) := by rfl

@[simp, grind =]
theorem otExtendedCost_inl_inl (C : A → B → ℝ) (a₁ a₂ : A) :
    otExtendedCost C (Sum.inl a₁) (Sum.inl a₂) = ⊤ := by rfl

@[simp, grind =]
theorem otExtendedCost_inr_inl (C : A → B → ℝ) (b : B) (a : A) :
    otExtendedCost C (Sum.inr b) (Sum.inl a) = ⊤ := by rfl

@[simp, grind =]
theorem otExtendedCost_inr_inr (C : A → B → ℝ) (b₁ b₂ : B) :
    otExtendedCost C (Sum.inr b₁) (Sum.inr b₂) = ⊤ := by rfl

/-- Zero-extension of a bipartite transport plan `X : A → B → ℝ` to `(A ⊕ B) × (A ⊕ B)`. -/
def liftOTPlan (X : A → B → ℝ) : A ⊕ B → A ⊕ B → ℝ
  | Sum.inl a, Sum.inr b => X a b
  | _, _ => 0

/-- Definitional equation for `liftOTPlan`. -/
lemma liftOTPlan_def (X : A → B → ℝ) (u v : A ⊕ B) :
    liftOTPlan X u v = match u, v with
      | Sum.inl a, Sum.inr b => X a b
      | _, _ => 0 := by rfl

@[simp, grind =]
theorem liftOTPlan_inl_inr (X : A → B → ℝ) (a : A) (b : B) :
    liftOTPlan X (Sum.inl a) (Sum.inr b) = X a b := by rfl

@[simp, grind =]
theorem liftOTPlan_inl_inl (X : A → B → ℝ) (a₁ a₂ : A) :
    liftOTPlan X (Sum.inl a₁) (Sum.inl a₂) = 0 := by rfl

@[simp, grind =]
theorem liftOTPlan_inr_inl (X : A → B → ℝ) (b : B) (a : A) :
    liftOTPlan X (Sum.inr b) (Sum.inl a) = 0 := by rfl

@[simp, grind =]
theorem liftOTPlan_inr_inr (X : A → B → ℝ) (b₁ b₂ : B) :
    liftOTPlan X (Sum.inr b₁) (Sum.inr b₂) = 0 := by rfl

/-- Characterization of forbidden infinite-cost pairs `otExtendedCost C u v = ⊤`. -/
@[simp, grind =]
theorem otExtendedCost_eq_top_iff (C : A → B → ℝ) (u v : A ⊕ B) :
    otExtendedCost C u v = ⊤ ↔ ¬ ∃ a : A, ∃ b : B, u = Sum.inl a ∧ v = Sum.inr b := by
  rcases u with a | b <;> rcases v with a' | b' <;> simp

/-- Every lifted bipartite plan vanishes on all forbidden `⊤`-cost arcs of `otExtendedCost C`. -/
theorem liftOTPlan_eq_zero_of_otExtendedCost_eq_top (C : A → B → ℝ) (X : A → B → ℝ)
    {u v : A ⊕ B} (hinf : otExtendedCost C u v = ⊤) : liftOTPlan X u v = 0 := by
  rcases u with a | b <;> rcases v with a' | b' <;> simp at hinf ⊢

end BipartiteLiftDefs

section NetworkPotentialsGeneral

variable {V : Type*}

/-- Adjusted cost matrix (simplex multipliers) `c^π_{uv} = C u v + π v - π u`. -/
def adjustedCost (C : V → V → ℝ) (π : V → ℝ) (u v : V) : ℝ :=
  C u v + π v - π u

/-- Definitional equation for `adjustedCost`. -/
lemma adjustedCost_def (C : V → V → ℝ) (π : V → ℝ) :
    adjustedCost C π = fun u v ↦ C u v + π v - π u := by rfl

@[simp, grind =]
theorem adjustedCost_apply (C : V → V → ℝ) (π : V → ℝ) (u v : V) :
    adjustedCost C π u v = C u v + π v - π u := by rfl

/-- Bridge identifying `adjustedCost C π` with `TauCeti.Assignment.reducedCost` at potential `-π`
on the complete single-arrow quiver `fun _ _ : V ↦ Unit`. -/
theorem adjustedCost_eq_reducedCost_neg (C : V → V → ℝ) (π : V → ℝ) (u v : V) :
    adjustedCost C π u v =
      @TauCeti.Assignment.reducedCost V (fun _ _ ↦ Unit) ℝ _ (fun ⦃x y⦄ _ ↦ C x y) (-π) u v () := by
  rw [adjustedCost_apply, TauCeti.Assignment.reducedCost_apply]
  simp only [Pi.neg_apply]
  ring

/-- Tree-basis complementary slackness: on every directed basic arc `(u, v)` of an oriented
spanning tree `B`, `π u - π v = C u v` (equivalently `adjustedCost C π u v = 0`). -/
def SatisfiesComplementarySlackness (B : Digraph V) (C : V → V → ℝ) (π : V → ℝ) : Prop :=
  ∀ ⦃u v : V⦄, B.Adj u v → π u - π v = C u v

/-- Definitional equation for `SatisfiesComplementarySlackness`. -/
lemma satisfiesComplementarySlackness_def (B : Digraph V) (C : V → V → ℝ) (π : V → ℝ) :
    SatisfiesComplementarySlackness B C π = ∀ ⦃u v : V⦄, B.Adj u v → π u - π v = C u v := by rfl

@[simp, grind =]
theorem satisfiesComplementarySlackness_iff {B : Digraph V} {C : V → V → ℝ} {π : V → ℝ} :
    SatisfiesComplementarySlackness B C π ↔ ∀ ⦃u v : V⦄, B.Adj u v → π u - π v = C u v := by rfl

/-- Complementary slackness holds if and only if `adjustedCost C π` vanishes on all basic arcs. -/
theorem satisfiesComplementarySlackness_iff_adjustedCost_eq_zero {B : Digraph V} {C : V → V → ℝ}
    {π : V → ℝ} :
    SatisfiesComplementarySlackness B C π ↔ ∀ ⦃u v : V⦄, B.Adj u v → adjustedCost C π u v = 0 := by
  rw [satisfiesComplementarySlackness_iff]
  refine forall_congr' fun u ↦ forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
  simp only [adjustedCost_apply]
  constructor <;> intro h <;> linarith

end NetworkPotentialsGeneral

section FiniteNetworkFlow

variable {V : Type*} [Fintype V]

/-- Net outgoing flow `(∑ v, X u v) - (∑ v, X v u)` at node `u` in a directed matrix flow `X`. -/
def netOutflow (X : V → V → ℝ) (u : V) : ℝ :=
  (∑ v : V, X u v) - ∑ v : V, X v u

/-- Definitional equation for `netOutflow`. -/
lemma netOutflow_def (X : V → V → ℝ) (u : V) :
    netOutflow X u = (∑ v : V, X u v) - ∑ v : V, X v u := by rfl

@[simp, grind =]
theorem netOutflow_apply (X : V → V → ℝ) (u : V) :
    netOutflow X u = (∑ v : V, X u v) - ∑ v : V, X v u := by rfl

/-- Feasibility of a nonnegative matrix flow `X : V → V → ℝ` for node supply-demand balance `w`. -/
def IsFeasibleNetworkFlow (w : V → ℝ) (X : V → V → ℝ) : Prop :=
  (∀ u v : V, 0 ≤ X u v) ∧ ∀ u : V, netOutflow X u = w u

/-- Definitional equation for `IsFeasibleNetworkFlow`. -/
lemma isFeasibleNetworkFlow_def (w : V → ℝ) (X : V → V → ℝ) :
    IsFeasibleNetworkFlow w X =
      ((∀ u v : V, 0 ≤ X u v) ∧ ∀ u : V, netOutflow X u = w u) := by rfl

@[simp, grind =]
theorem isFeasibleNetworkFlow_iff {w : V → ℝ} {X : V → V → ℝ} :
    IsFeasibleNetworkFlow w X ↔
      (∀ u v : V, 0 ≤ X u v) ∧ ∀ u : V, netOutflow X u = w u := by rfl

/-- Total linear flow objective `∑ u, ∑ v, C u v * X u v` on `V × V`. -/
def networkFlowCost (C : V → V → ℝ) (X : V → V → ℝ) : ℝ :=
  ∑ u : V, ∑ v : V, C u v * X u v

/-- Definitional equation for `networkFlowCost`. -/
lemma networkFlowCost_def (C : V → V → ℝ) (X : V → V → ℝ) :
    networkFlowCost C X = ∑ u : V, ∑ v : V, C u v * X u v := by rfl

/-- Optimality of a feasible network flow `X` for supply-demand vector `w` and cost matrix `C`. -/
def IsOptimalNetworkFlow (w : V → ℝ) (C : V → V → ℝ) (X : V → V → ℝ) : Prop :=
  IsFeasibleNetworkFlow w X ∧ ∀ Y : V → V → ℝ, IsFeasibleNetworkFlow w Y →
    networkFlowCost C X ≤ networkFlowCost C Y

/-- Definitional equation for `IsOptimalNetworkFlow`. -/
lemma isOptimalNetworkFlow_def (w : V → ℝ) (C : V → V → ℝ) (X : V → V → ℝ) :
    IsOptimalNetworkFlow w C X = (IsFeasibleNetworkFlow w X ∧
      ∀ Y : V → V → ℝ, IsFeasibleNetworkFlow w Y → networkFlowCost C X ≤ networkFlowCost C Y) := by
  rfl

@[simp, grind =]
theorem isOptimalNetworkFlow_iff {w : V → ℝ} {C : V → V → ℝ} {X : V → V → ℝ} :
    IsOptimalNetworkFlow w C X ↔ IsFeasibleNetworkFlow w X ∧
      ∀ Y : V → V → ℝ, IsFeasibleNetworkFlow w Y → networkFlowCost C X ≤ networkFlowCost C Y := by
  rfl

/-- Necessary balance condition `∑ v, w v = 0` for existence of a feasible network flow. -/
theorem sum_eq_zero_of_isFeasibleNetworkFlow {w : V → ℝ} {X : V → V → ℝ}
    (hX : IsFeasibleNetworkFlow w X) : ∑ v : V, w v = 0 := by
  rw [isFeasibleNetworkFlow_iff] at hX
  have hbal : ∑ u : V, w u = ∑ u : V, netOutflow X u :=
    Finset.sum_congr rfl fun u _ ↦ (hX.2 u).symm
  rw [hbal]
  simp only [netOutflow_apply, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun u v ↦ X v u), sub_self]

/-- Weak duality / reduced-cost decomposition identity for feasible network flows:
`networkFlowCost C Y - ∑ u, π u * w u = ∑ u, ∑ v, adjustedCost C π u v * Y u v`. -/
theorem networkFlowCost_sub_dual_eq_sum_adjustedCost {w : V → ℝ} {Y : V → V → ℝ}
    (hY : IsFeasibleNetworkFlow w Y) (C : V → V → ℝ) (π : V → ℝ) :
    networkFlowCost C Y - ∑ u : V, π u * w u =
      ∑ u : V, ∑ v : V, adjustedCost C π u v * Y u v := by
  rw [isFeasibleNetworkFlow_iff] at hY
  have hdual : ∑ u : V, π u * w u =
      ∑ u : V, ∑ v : V, (π u - π v) * Y u v := by
    calc
      ∑ u : V, π u * w u = ∑ u : V, π u * ((∑ v : V, Y u v) - ∑ v : V, Y v u) :=
        Finset.sum_congr rfl fun u _ ↦ by rw [← hY.2 u, netOutflow_apply]
      _ = (∑ u : V, ∑ v : V, π u * Y u v) - ∑ u : V, ∑ v : V, π u * Y v u := by
        simp [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
      _ = (∑ u : V, ∑ v : V, π u * Y u v) - ∑ u : V, ∑ v : V, π v * Y u v := by
        rw [Finset.sum_comm (f := fun u v ↦ π u * Y v u)]
      _ = ∑ u : V, ∑ v : V, (π u - π v) * Y u v := by
        simp [sub_mul, Finset.sum_sub_distrib]
  rw [networkFlowCost_def, hdual, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [adjustedCost_apply]
  ring

/-- Network simplex optimality criterion: if `X` is feasible, supported on `B`, `π` satisfies
complementary slackness on `B`, and all adjusted costs are nonnegative, then `X` is optimal. -/
theorem isOptimalNetworkFlow_of_adjustedCost_nonneg {w : V → ℝ} {C : V → V → ℝ} {X : V → V → ℝ}
    {B : Digraph V} {π : V → ℝ} (hX : IsFeasibleNetworkFlow w X)
    (hsupp : ∀ u v : V, ¬ B.Adj u v → X u v = 0)
    (hcs : SatisfiesComplementarySlackness B C π)
    (hnn : ∀ u v : V, 0 ≤ adjustedCost C π u v) :
    IsOptimalNetworkFlow w C X := by
  rw [isOptimalNetworkFlow_iff]
  refine ⟨hX, fun Y hY ↦ ?_⟩
  have hY' := isFeasibleNetworkFlow_iff.mp hY
  have hX0 : ∑ u : V, ∑ v : V, adjustedCost C π u v * X u v = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hB : B.Adj u v
    · rw [satisfiesComplementarySlackness_iff_adjustedCost_eq_zero.mp hcs hB, zero_mul]
    · rw [hsupp u v hB, mul_zero]
  have hY0 : 0 ≤ ∑ u : V, ∑ v : V, adjustedCost C π u v * Y u v :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ mul_nonneg (hnn u v) (hY'.1 u v)
  have idX := networkFlowCost_sub_dual_eq_sum_adjustedCost hX C π
  have idY := networkFlowCost_sub_dual_eq_sum_adjustedCost hY C π
  linarith

end FiniteNetworkFlow

section BipartiteNetworkEquiv

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Equivalence between discrete OT couplings on `A × B` and feasible network flows on `A ⊕ B`
vanishing on infinite-cost arcs. -/
theorem isDiscreteCoupling_iff_isFeasibleNetworkFlow_lift {α : A → ℝ} {β : B → ℝ}
    {X : A → B → ℝ} :
    IsDiscreteCoupling α β X ↔ IsFeasibleNetworkFlow (otNodeWeight α β) (liftOTPlan X) := by
  rw [isFeasibleNetworkFlow_iff]
  constructor
  · rintro ⟨hnn, hrow, hcol⟩
    refine ⟨?_, ?_⟩
    · rintro (a | b) (a' | b') <;> simp [hnn]
    · rintro (a | b)
      · simp [netOutflow_apply, Fintype.sum_sum_type, hrow a]
      · simp [netOutflow_apply, Fintype.sum_sum_type, hcol b]
  · rintro ⟨hnn, hbal⟩
    refine ⟨fun a b ↦ by simpa using hnn (Sum.inl a) (Sum.inr b), fun a ↦ ?_, fun b ↦ ?_⟩
    · have ha := hbal (Sum.inl a)
      simpa [netOutflow_apply, Fintype.sum_sum_type] using ha
    · have hb := hbal (Sum.inr b)
      simp only [netOutflow_apply, Fintype.sum_sum_type, liftOTPlan_inr_inl, liftOTPlan_inr_inr,
        Finset.sum_const_zero, liftOTPlan_inl_inr, otNodeWeight_inr] at hb
      linarith

/-- Cost equality `networkFlowCost C_ext (liftOTPlan X) = otPlanCost C X` whenever `C_ext` agrees
with `C` on bipartite supply-to-demand edges `(Sum.inl a, Sum.inr b)`. -/
theorem networkFlowCost_liftOTPlan_eq {C : A → B → ℝ} {C_ext : A ⊕ B → A ⊕ B → ℝ}
    (hC : ∀ a b, C_ext (Sum.inl a) (Sum.inr b) = C a b) (X : A → B → ℝ) :
    networkFlowCost C_ext (liftOTPlan X) = otPlanCost C X := by
  rw [networkFlowCost_def, otPlanCost_def, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, liftOTPlan_inl_inl, liftOTPlan_inr_inl, liftOTPlan_inr_inr,
    liftOTPlan_inl_inr, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hC a b]

/-- Optimal network flows extending a bipartite OT cost matrix induce optimal discrete OT plans. -/
theorem isOptimalOTPlan_of_isOptimalNetworkFlow_lift {α : A → ℝ} {β : B → ℝ}
    {C : A → B → ℝ} {C_ext : A ⊕ B → A ⊕ B → ℝ}
    (hC : ∀ a b, C_ext (Sum.inl a) (Sum.inr b) = C a b) {X : A → B → ℝ}
    (hopt : IsOptimalNetworkFlow (otNodeWeight α β) C_ext (liftOTPlan X)) :
    IsOptimalOTPlan α β C X := by
  obtain ⟨hfeas, hmin⟩ := isOptimalNetworkFlow_iff.mp hopt
  rw [isOptimalOTPlan_iff]
  refine ⟨isDiscreteCoupling_iff_isFeasibleNetworkFlow_lift.mpr hfeas, fun Y hY ↦ ?_⟩
  rw [← networkFlowCost_liftOTPlan_eq hC X, ← networkFlowCost_liftOTPlan_eq hC Y]
  exact hmin (liftOTPlan Y) (isDiscreteCoupling_iff_isFeasibleNetworkFlow_lift.mp hY)

end BipartiteNetworkEquiv

/-! ### 2. Euler Tour Technique and Circular Representations -/

section EulerTourTechnique

variable {V : Type*}

/-- The looped bidirected Euler tour digraph `D_T = T.toDigraph ⊔ Digraph.diagDigraph V` of an
undirected graph `T`, containing a self-loop `(v, v)` at each vertex and both directed arcs
`(u, v)` and `(v, u)` for each undirected edge of `T`. -/
def eulerTourDigraph (T : SimpleGraph V) : Digraph V :=
  T.toDigraph ⊔ Digraph.diagDigraph V

/-- Definitional equation for `eulerTourDigraph`. -/
lemma eulerTourDigraph_def (T : SimpleGraph V) :
    eulerTourDigraph T = T.toDigraph ⊔ Digraph.diagDigraph V := by rfl

@[simp, grind =]
theorem eulerTourDigraph_adj (T : SimpleGraph V) (u v : V) :
    (eulerTourDigraph T).Adj u v ↔ T.Adj u v ∨ u = v := by rfl

/-- Every `eulerTourDigraph T` is symmetric. -/
theorem isSymmetric_eulerTourDigraph (T : SimpleGraph V) :
    (eulerTourDigraph T).IsSymmetric := by
  rw [eulerTourDigraph_def]
  exact T.isSymmetric_toDigraph.sup Digraph.isSymmetric_diagDigraph

/-- Directed arc type `E_D` of `eulerTourDigraph T`. -/
abbrev EulerTourArc (T : SimpleGraph V) : Type _ :=
  {e : V × V // (eulerTourDigraph T).Adj e.1 e.2}

/-- Canonical equivalence between sigma-arrows of a digraph `D` and the subtype of adjacent vertex
pairs. -/
def sigmaAdjHomEquivArc (D : Digraph V) :
    (Σ x y : V, D.AdjHom x y) ≃ {e : V × V // D.Adj e.1 e.2} where
  toFun a := ⟨(a.1, a.2.1), a.2.2.down⟩
  invFun e := ⟨e.1.1, e.1.2, ⟨e.2⟩⟩
  left_inv a := by rcases a with ⟨x, y, ⟨h⟩⟩; rfl
  right_inv e := by rcases e with ⟨⟨x, y⟩, h⟩; rfl

@[simp]
theorem sigmaAdjHomEquivArc_apply (D : Digraph V) (a : Σ x y : V, D.AdjHom x y) :
    sigmaAdjHomEquivArc D a = ⟨(a.1, a.2.1), a.2.2.down⟩ := by rfl

/-- An **Euler Tour Representation** of a graph `T`: a closed directed Eulerian trail of
`eulerTourDigraph T` inducing a circular order on the directed arc set `EulerTourArc T`. -/
structure EulerTourRepresentation (T : SimpleGraph V) where
  /-- Base vertex of the closed Euler tour. -/
  base : V
  /-- Closed directed walk in `eulerTourDigraph T`. -/
  tour : TauCeti.ArrowWalk (eulerTourDigraph T).AdjHom base base
  /-- Proof that `tour` traverses every arc of `eulerTourDigraph T` exactly once. -/
  isEulerian : (eulerTourDigraph T).IsEulerianTrail tour

/-- Bijection between `EulerTourArc T` and `Fin R.tour.arrows.length` induced by an
`EulerTourRepresentation`. -/
def EulerTourRepresentation.arcEquivFin {T : SimpleGraph V} (R : EulerTourRepresentation T) :
    EulerTourArc T ≃ Fin R.tour.arrows.length :=
  (sigmaAdjHomEquivArc (eulerTourDigraph T)).symm.trans <|
    (Equiv.ofBijective (fun i : Fin R.tour.arrows.length ↦ R.tour.arrows.get i)
      ⟨fun _ _ hij ↦ List.nodup_iff_injective_get.mp R.isEulerian.nodup_arrows hij,
       fun a ↦ List.mem_iff_get.mp (R.isEulerian.mem_arrows a)⟩).symm

/-- Circular order induced on `EulerTourArc T` by an `EulerTourRepresentation`. -/
@[instance_reducible]
def EulerTourRepresentation.toCircularOrder {T : SimpleGraph V}
    (R : EulerTourRepresentation T) : CircularOrder (EulerTourArc T) :=
  let : CircularOrder (Fin R.tour.arrows.length) :=
    LinearOrder.toCircularOrder (Fin R.tour.arrows.length)
  (Order.Circular.btw_isTotalCyclicOrder (Fin R.tour.arrows.length)
    |>.comap R.arcEquivFin.injective).toCircularOrder

section FiniteEulerTour

variable [Fintype V]

/-- Every `eulerTourDigraph T` on a finite vertex set has `inDegree v = outDegree v` at every
vertex. -/
theorem isBalanced_eulerTourDigraph (T : SimpleGraph V) :
    (eulerTourDigraph T).IsBalanced :=
  (isSymmetric_eulerTourDigraph T).isBalanced

/-- Exact arc count `|E_D| = 2 * |E_T| + |V|` of `eulerTourDigraph T`. -/
theorem arcCount_eulerTourDigraph (T : SimpleGraph V) [DecidableRel T.Adj] :
    (eulerTourDigraph T).arcCount = 2 * #T.edgeFinset + Fintype.card V := by
  classical
  have hsup : (eulerTourDigraph T).arcCount =
      T.toDigraph.arcCount + (Digraph.diagDigraph V).arcCount := by
    rw [eulerTourDigraph_def, Digraph.arcCount_eq_card_filter, Digraph.arcCount_eq_card_filter,
      Digraph.arcCount_eq_card_filter]
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext ⟨u, v⟩
      simp
    · refine Finset.disjoint_left.mpr fun ⟨u, v⟩ h₁ h₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.toDigraph_adj,
        Digraph.diagDigraph_adj] at h₁ h₂
      exact T.loopless.irrefl u (h₂ ▸ h₁)
  have hdiag : (Digraph.diagDigraph V).arcCount = Fintype.card V := by
    rw [Digraph.arcCount_eq_card_filter]
    refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_
      (fun v _ ↦ ⟨(v, v), by simp, rfl⟩)
    rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.diagDigraph_adj] at hp₁ hp₂
    subst hp₁ hp₂ h
    rfl
  have hbidir : T.toDigraph.arcCount = 2 * #T.edgeFinset := by
    obtain ⟨O, hO⟩ := T.exists_isOrientationOf
    have hsplit := Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse.mp hO
    have hor_cnt : O.arcCount = #T.edgeFinset := hO.arcCount_eq_card_edgeFinset
    have hrev_cnt : O.reverse.arcCount = O.arcCount := Digraph.arcCount_reverse O
    have hsum : (O ⊔ O.reverse).arcCount = O.arcCount + O.reverse.arcCount := by
      rw [Digraph.arcCount_eq_card_filter, Digraph.arcCount_eq_card_filter,
        Digraph.arcCount_eq_card_filter, ← Finset.card_union_of_disjoint]
      · congr 1; ext ⟨u, v⟩; simp
      · refine Finset.disjoint_left.mpr fun ⟨u, v⟩ h₁ h₂ ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        have hbot : (O ⊓ O.reverse).Adj u v := ⟨h₁, h₂⟩
        rw [hsplit.1] at hbot
        exact hbot
    rw [← hsplit.2, hsum, hrev_cnt, hor_cnt, two_mul]
  rw [hsup, hbidir, hdiag]

/-- For any finite nonempty tree `T`, `|E_D| = 3 * |V| - 2`. -/
theorem arcCount_eulerTourDigraph_of_isTree [Nonempty V] {T : SimpleGraph V} (hT : T.IsTree) :
    (eulerTourDigraph T).arcCount = 3 * Fintype.card V - 2 := by
  classical
  have hcard : #T.edgeFinset + 1 = Fintype.card V := hT.card_edgeFinset
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [arcCount_eulerTourDigraph]
  omega

/-- Finite cardinality of `EulerTourArc T` equals `(eulerTourDigraph T).arcCount`. -/
theorem card_eulerTourArc (T : SimpleGraph V) [DecidableRel (eulerTourDigraph T).Adj] :
    Fintype.card (EulerTourArc T) = (eulerTourDigraph T).arcCount := by
  classical
  rw [Digraph.arcCount_eq_card_filter, Fintype.card_subtype]

end FiniteEulerTour

/-- Every finite nonempty tree `T` admits an `EulerTourRepresentation`. -/
theorem nonempty_eulerTourRepresentation_of_isTree [Finite V] [Nonempty V] {T : SimpleGraph V}
    (hT : T.IsTree) : Nonempty (EulerTourRepresentation T) := by
  cases nonempty_fintype V
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hconn : ∀ u : V, (eulerTourDigraph T).IsActive u →
      (eulerTourDigraph T).toSimpleGraphInclusive.Reachable v₀ u := by
    intro u _
    have hle : T ≤ (eulerTourDigraph T).toSimpleGraphInclusive := by
      intro x y hxy
      exact ⟨hxy.ne, Or.inl (Or.inl hxy)⟩
    exact (hT.connected v₀ u).mono hle
  obtain ⟨p, hp⟩ := (Digraph.exists_closed_isEulerianTrail_iff (eulerTourDigraph T) v₀).mpr
    ⟨isBalanced_eulerTourDigraph T, hconn⟩
  exact ⟨⟨v₀, p, hp⟩⟩

end EulerTourTechnique

/-! ### 3. 2D Skip Orthogonal Lists, Cyclic Domination, and Lazy Propagation -/

section SkipOrthogonalList

/-- Clamped complement `min 1 (max 0 (1 - p))` in `unitInterval`, mapping promotion parameter
`p ∈ (0, 1)` to stopping parameter `1 - p ∈ (0, 1)` for `ProbabilityTheory.geometricMeasure`. -/
def skipGeomParam (p : ℝ) : unitInterval :=
  ⟨min 1 (max 0 (1 - p)),
    ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩⟩

private lemma skipGeomParam_coe_of_mem_Ioo {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    (skipGeomParam p : ℝ) = 1 - p := by
  change min 1 (max 0 (1 - p)) = 1 - p
  rw [max_eq_right (by linarith), min_eq_right (by linarith)]

private lemma skipGeomParam_ne_zero_of_lt_one {p : ℝ} (hp₁ : p < 1) :
    skipGeomParam p ≠ 0 := by
  intro h
  have hval : (skipGeomParam p : ℝ) = 0 := congrArg Subtype.val h
  change min 1 (max 0 (1 - p)) = 0 at hval
  have hpos : 0 < min 1 (max 0 (1 - p)) := lt_min zero_lt_one (lt_max_of_lt_right (by linarith))
  linarith

/-- Geometric height distribution on `ℕ` with promotion probability `p`: for `p ∈ (0, 1)`, assigns
mass `(1 - p) * p ^ k` to height `k ∈ ℕ` and survival probability `p ^ ℓ` to `{k | ℓ ≤ k}`. -/
def skipGeomMeasure (p : ℝ) : Measure ℕ :=
  ProbabilityTheory.geometricMeasure (skipGeomParam p)

/-- Definitional equation for `skipGeomMeasure`. -/
lemma skipGeomMeasure_def (p : ℝ) :
    skipGeomMeasure p = ProbabilityTheory.geometricMeasure (skipGeomParam p) := by rfl

/-- `skipGeomMeasure p` is always a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureSkipGeomMeasure (p : ℝ) :
    IsProbabilityMeasure (skipGeomMeasure p) := by
  rw [skipGeomMeasure_def]
  infer_instance

/-- Point mass `(skipGeomMeasure p).real {k} = (1 - p) * p ^ k` for `p ∈ (0, 1)`. -/
@[simp]
theorem skipGeomMeasure_real_singleton {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (k : ℕ) :
    (skipGeomMeasure p).real {k} = (1 - p) * p ^ k := by
  rw [skipGeomMeasure_def,
    ProbabilityTheory.geometricMeasure_real_singleton (skipGeomParam_ne_zero_of_lt_one hp₁),
    skipGeomParam_coe_of_mem_Ioo hp₀ hp₁]
  ring

/-- Survival tail probability `(skipGeomMeasure p).real (Set.Ici ℓ) = p ^ ℓ` for `p ∈ (0, 1)`. -/
theorem skipGeomMeasure_real_Ici {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (ℓ : ℕ) :
    (skipGeomMeasure p).real (Set.Ici ℓ) = p ^ ℓ := by
  have hg : HasSum (fun n : ℕ ↦ p ^ n * (1 - p)) 1 := by
    convert (hasSum_geometric_of_lt_one hp₀.le hp₁).mul_right (1 - p)
    exact (inv_mul_cancel₀ (by linarith)).symm
  have hsum : HasSum (fun k : ℕ ↦ p ^ (k + ℓ) * (1 - p)) (p ^ ℓ) := by
    simpa only [mul_one, pow_add, mul_assoc, mul_left_comm, mul_comm] using hg.mul_left (p ^ ℓ)
  let f : ℕ → ℝ := fun n ↦
    ((1 - (skipGeomParam p : ℝ)) ^ n * (skipGeomParam p : ℝ)) •
      (Set.Ici ℓ).indicator (1 : ℕ → ℝ) n
  have hf_sum : Summable f := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hg.summable
    · dsimp only [f]
      exact mul_nonneg (ProbabilityTheory.geometricMeasure_nonneg _ n)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) n)
    · dsimp only [f]
      rw [skipGeomParam_coe_of_mem_Ioo hp₀ hp₁, sub_sub_cancel, smul_eq_mul]
      exact mul_le_of_le_one_right (by positivity)
        (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) n)
  rw [← integral_indicator_one MeasurableSet.of_discrete, skipGeomMeasure_def,
    ProbabilityTheory.integral_geometricMeasure (skipGeomParam_ne_zero_of_lt_one hp₁)]
  change ∑' n : ℕ, f n = p ^ ℓ
  rw [← hf_sum.sum_add_tsum_nat_add ℓ]
  have hzero : ∑ i ∈ Finset.range ℓ, f i = 0 := Finset.sum_eq_zero fun i hi ↦ by
    simp [f, Set.indicator_of_notMem (Set.notMem_Ici.mpr (Finset.mem_range.mp hi))]
  have htail : (fun k : ℕ ↦ f (k + ℓ)) = fun k : ℕ ↦ p ^ (k + ℓ) * (1 - p) := by
    ext k
    simp [f, skipGeomParam_coe_of_mem_Ioo hp₀ hp₁]
  rw [hzero, zero_add, htail, hsum.tsum_eq]

/-- Predicate asserting that `h : S → Ω → ℕ` is an independent family of geometric random variables
with skip-list promotion parameter `p ∈ (0, 1)` under probability measure `μ`. -/
def IsSkipHeightFamily {S Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ)
    (h : S → Ω → ℕ) : Prop :=
  0 < p ∧ p < 1 ∧ iIndepFun h μ ∧ (∀ s : S, AEMeasurable (h s) μ) ∧
    ∀ s : S, Measure.map (h s) μ = skipGeomMeasure p

/-- Definitional equation for `IsSkipHeightFamily`. -/
lemma isSkipHeightFamily_def {S Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ)
    (h : S → Ω → ℕ) :
    IsSkipHeightFamily μ p h = (0 < p ∧ p < 1 ∧ iIndepFun h μ ∧
      (∀ s : S, AEMeasurable (h s) μ) ∧ ∀ s : S, Measure.map (h s) μ = skipGeomMeasure p) := by
  rfl

@[simp, grind =]
theorem isSkipHeightFamily_iff {S Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ}
    {h : S → Ω → ℕ} :
    IsSkipHeightFamily μ p h ↔ 0 < p ∧ p < 1 ∧ iIndepFun h μ ∧
      (∀ s : S, AEMeasurable (h s) μ) ∧ ∀ s : S, Measure.map (h s) μ = skipGeomMeasure p := by
  rfl

/-- Canonical product probability measure `∏_s skipGeomMeasure p` on height configurations
`S → ℕ`. -/
def canonicalSkipMeasure (S : Type*) [Fintype S] (p : ℝ) : Measure (S → ℕ) :=
  Measure.pi (fun _ : S ↦ skipGeomMeasure p)

/-- Definitional equation for `canonicalSkipMeasure`. -/
lemma canonicalSkipMeasure_def (S : Type*) [Fintype S] (p : ℝ) :
    canonicalSkipMeasure S p = Measure.pi (fun _ : S ↦ skipGeomMeasure p) := by rfl

/-- `canonicalSkipMeasure S p` is a probability measure on `S → ℕ`. -/
instance instIsProbabilityMeasureCanonicalSkipMeasure (S : Type*) [Fintype S] (p : ℝ) :
    IsProbabilityMeasure (canonicalSkipMeasure S p) := by
  rw [canonicalSkipMeasure_def]
  infer_instance

/-- Coordinate projections `fun s ω ↦ ω s` on `canonicalSkipMeasure S p` form a genuine
`IsSkipHeightFamily` for every `p ∈ (0, 1)`. -/
theorem isSkipHeightFamily_canonical (S : Type*) [Fintype S] {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    IsSkipHeightFamily (canonicalSkipMeasure S p) p (fun s (ω : S → ℕ) ↦ ω s) := by
  rw [isSkipHeightFamily_iff]
  refine ⟨hp₀, hp₁, ?_, fun s ↦ (measurable_pi_apply s).aemeasurable, fun s ↦ ?_⟩
  · rw [canonicalSkipMeasure_def]
    exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  · rw [canonicalSkipMeasure_def]
    exact (MeasureTheory.measurePreserving_eval (fun _ : S ↦ skipGeomMeasure p) s).map_eq

/-- Subset `S_ℓ = {s ∈ S | h s ≥ ℓ}` of keys surviving to level `ℓ` of a Skip Orthogonal List. -/
def skipLevelSet {S : Type*} (h : S → ℕ) (ℓ : ℕ) : Set S :=
  {s : S | ℓ ≤ h s}

/-- Definitional equation for `skipLevelSet`. -/
lemma skipLevelSet_def {S : Type*} (h : S → ℕ) (ℓ : ℕ) :
    skipLevelSet h ℓ = {s : S | ℓ ≤ h s} := by rfl

@[simp, grind =]
theorem mem_skipLevelSet_iff {S : Type*} {h : S → ℕ} {ℓ : ℕ} {s : S} :
    s ∈ skipLevelSet h ℓ ↔ ℓ ≤ h s := by rfl

@[simp]
theorem skipLevelSet_zero {S : Type*} (h : S → ℕ) :
    skipLevelSet h 0 = Set.univ := by
  ext s; simp

/-- Level-`ℓ` 2D Skip Orthogonal List key set `L_ℓ = S_ℓ × S_ℓ`. -/
def skipOrthogonalLayer {S : Type*} (h : S → ℕ) (ℓ : ℕ) : Set (S × S) :=
  skipLevelSet h ℓ ×ˢ skipLevelSet h ℓ

/-- Definitional equation for `skipOrthogonalLayer`. -/
lemma skipOrthogonalLayer_def {S : Type*} (h : S → ℕ) (ℓ : ℕ) :
    skipOrthogonalLayer h ℓ = skipLevelSet h ℓ ×ˢ skipLevelSet h ℓ := by rfl

@[simp, grind =]
theorem mem_skipOrthogonalLayer_iff {S : Type*} {h : S → ℕ} {ℓ : ℕ} {x : S × S} :
    x ∈ skipOrthogonalLayer h ℓ ↔ ℓ ≤ h x.1 ∧ ℓ ≤ h x.2 := by
  simp [skipOrthogonalLayer_def]

/-- Rectangular level-`ℓ` layer `S^{(r)}_ℓ × S^{(c)}_ℓ` for shattered off-diagonal Skip Orthogonal
List pieces after a cut. -/
def skipRectLayer {R K : Type*} (hr : R → ℕ) (hc : K → ℕ) (ℓ : ℕ) : Set (R × K) :=
  skipLevelSet hr ℓ ×ˢ skipLevelSet hc ℓ

/-- Definitional equation for `skipRectLayer`. -/
lemma skipRectLayer_def {R K : Type*} (hr : R → ℕ) (hc : K → ℕ) (ℓ : ℕ) :
    skipRectLayer hr hc ℓ = skipLevelSet hr ℓ ×ˢ skipLevelSet hc ℓ := by rfl

@[simp, grind =]
theorem mem_skipRectLayer_iff {R K : Type*} {hr : R → ℕ} {hc : K → ℕ} {ℓ : ℕ} {x : R × K} :
    x ∈ skipRectLayer hr hc ℓ ↔ ℓ ≤ hr x.1 ∧ ℓ ≤ hc x.2 := by
  simp [skipRectLayer_def]

/-- Clockwise half-open cyclic arc `{u ∈ S | btw u₁ u u₂ ∧ u ≠ u₁}`, representing the cyclic
interval `u = u₁ + 1, ..., u₂` when `u₁ ≠ u₂`. -/
def circularArcAfter {S : Type*} [CircularOrder S] (u₁ u₂ : S) : Set S :=
  {u : S | btw u₁ u u₂ ∧ u ≠ u₁}

/-- Definitional equation for `circularArcAfter`. -/
lemma circularArcAfter_def {S : Type*} [CircularOrder S] (u₁ u₂ : S) :
    circularArcAfter u₁ u₂ = {u : S | btw u₁ u u₂ ∧ u ≠ u₁} := by rfl

@[simp, grind =]
theorem mem_circularArcAfter_iff {S : Type*} [CircularOrder S] {u₁ u₂ u : S} :
    u ∈ circularArcAfter u₁ u₂ ↔ btw u₁ u u₂ ∧ u ≠ u₁ := by rfl

/-- 1D skip-list domination at level `ℓ` over a circular order `S`: `u₁` has height `≥ ℓ` and
either `u₁ = u₂` or every element in the clockwise arc after `u₁` up to `u₂` has height `< ℓ`. -/
def dominates1D {S : Type*} [CircularOrder S] (h : S → ℕ) (ℓ : ℕ) (u₁ u₂ : S) : Prop :=
  ℓ ≤ h u₁ ∧ (u₁ = u₂ ∨ ∀ u ∈ circularArcAfter u₁ u₂, h u < ℓ)

/-- Definitional equation for `dominates1D`. -/
lemma dominates1D_def {S : Type*} [CircularOrder S] (h : S → ℕ) (ℓ : ℕ) (u₁ u₂ : S) :
    dominates1D h ℓ u₁ u₂ =
      (ℓ ≤ h u₁ ∧ (u₁ = u₂ ∨ ∀ u ∈ circularArcAfter u₁ u₂, h u < ℓ)) := by rfl

@[simp, grind =]
theorem dominates1D_iff {S : Type*} [CircularOrder S] {h : S → ℕ} {ℓ : ℕ} {u₁ u₂ : S} :
    dominates1D h ℓ u₁ u₂ ↔
      ℓ ≤ h u₁ ∧ (u₁ = u₂ ∨ ∀ u ∈ circularArcAfter u₁ u₂, h u < ℓ) := by rfl

/-- 2D Skip Orthogonal List domination at level `ℓ`: `(u₁, v₁)` dominates `(u₂, v₂)` at level `ℓ`
if and only if `h u₁ ≥ ℓ`, `h v₁ ≥ ℓ`, `(u₁ = u₂ ∨ ∀ u ∈ circularArcAfter u₁ u₂, h u < ℓ)`, and
`(v₁ = v₂ ∨ ∀ v ∈ circularArcAfter v₁ v₂, h v < ℓ)`. -/
def dominates2D {S : Type*} [CircularOrder S] (h : S → ℕ) (ℓ : ℕ) (p₁ p₂ : S × S) : Prop :=
  (ℓ ≤ h p₁.1 ∧ ℓ ≤ h p₁.2) ∧
    (p₁.1 = p₂.1 ∨ ∀ u ∈ circularArcAfter p₁.1 p₂.1, h u < ℓ) ∧
    (p₁.2 = p₂.2 ∨ ∀ v ∈ circularArcAfter p₁.2 p₂.2, h v < ℓ)

/-- Definitional equation for `dominates2D`. -/
lemma dominates2D_def {S : Type*} [CircularOrder S] (h : S → ℕ) (ℓ : ℕ) (p₁ p₂ : S × S) :
    dominates2D h ℓ p₁ p₂ = ((ℓ ≤ h p₁.1 ∧ ℓ ≤ h p₁.2) ∧
      (p₁.1 = p₂.1 ∨ ∀ u ∈ circularArcAfter p₁.1 p₂.1, h u < ℓ) ∧
      (p₁.2 = p₂.2 ∨ ∀ v ∈ circularArcAfter p₁.2 p₂.2, h v < ℓ)) := by rfl

@[simp, grind =]
theorem dominates2D_iff {S : Type*} [CircularOrder S] {h : S → ℕ} {ℓ : ℕ} {p₁ p₂ : S × S} :
    dominates2D h ℓ p₁ p₂ ↔ (ℓ ≤ h p₁.1 ∧ ℓ ≤ h p₁.2) ∧
      (p₁.1 = p₂.1 ∨ ∀ u ∈ circularArcAfter p₁.1 p₂.1, h u < ℓ) ∧
      (p₁.2 = p₂.2 ∨ ∀ v ∈ circularArcAfter p₁.2 p₂.2, h v < ℓ) := by rfl

/-- Decomposition of `dominates2D` into coordinatewise `dominates1D`. -/
theorem dominates2D_iff_dominates1D {S : Type*} [CircularOrder S] {h : S → ℕ} {ℓ : ℕ}
    {p₁ p₂ : S × S} :
    dominates2D h ℓ p₁ p₂ ↔ dominates1D h ℓ p₁.1 p₂.1 ∧ dominates1D h ℓ p₁.2 p₂.2 := by
  simp only [dominates2D_iff, dominates1D_iff]
  tauto

/-- Two-component off-diagonal range update on a matrix `C : V → V → ℝ` across a vertex cut
`V₁ : Set V` (with `V₂ = V₁ᶜ`), adding `-x` on `V₁ × V₂`, `+x` on `V₂ × V₁`, and `0` on
`V₁ × V₁ ∪ V₂ × V₂`. -/
def rangeUpdateMatrix {V : Type*} (V₁ : Set V) [DecidablePred (· ∈ V₁)] (x : ℝ)
    (C : V → V → ℝ) (u v : V) : ℝ :=
  C u v + if u ∈ V₁ then (if v ∈ V₁ then 0 else -x) else (if v ∈ V₁ then x else 0)

/-- Definitional equation for `rangeUpdateMatrix`. -/
lemma rangeUpdateMatrix_def {V : Type*} (V₁ : Set V) [DecidablePred (· ∈ V₁)] (x : ℝ)
    (C : V → V → ℝ) (u v : V) :
    rangeUpdateMatrix V₁ x C u v =
      C u v + if u ∈ V₁ then (if v ∈ V₁ then 0 else -x) else (if v ∈ V₁ then x else 0) := by
  rfl

@[simp]
theorem rangeUpdateMatrix_mem_mem {V : Type*} {V₁ : Set V} [DecidablePred (· ∈ V₁)] (x : ℝ)
    (C : V → V → ℝ) {u v : V} (hu : u ∈ V₁) (hv : v ∈ V₁) :
    rangeUpdateMatrix V₁ x C u v = C u v := by
  simp [rangeUpdateMatrix, hu, hv]

@[simp]
theorem rangeUpdateMatrix_mem_notMem {V : Type*} {V₁ : Set V} [DecidablePred (· ∈ V₁)] (x : ℝ)
    (C : V → V → ℝ) {u v : V} (hu : u ∈ V₁) (hv : v ∉ V₁) :
    rangeUpdateMatrix V₁ x C u v = C u v - x := by
  simp [rangeUpdateMatrix, hu, hv, sub_eq_add_neg]

@[simp]
theorem rangeUpdateMatrix_notMem_mem {V : Type*} {V₁ : Set V} [DecidablePred (· ∈ V₁)] (x : ℝ)
    (C : V → V → ℝ) {u v : V} (hu : u ∉ V₁) (hv : v ∈ V₁) :
    rangeUpdateMatrix V₁ x C u v = C u v + x := by
  simp [rangeUpdateMatrix, hu, hv]

@[simp]
theorem rangeUpdateMatrix_notMem_notMem {V : Type*} {V₁ : Set V} [DecidablePred (· ∈ V₁)] (x : ℝ)
    (C : V → V → ℝ) {u v : V} (hu : u ∉ V₁) (hv : v ∉ V₁) :
    rangeUpdateMatrix V₁ x C u v = C u v := by
  simp [rangeUpdateMatrix, hu, hv]

/-- Top non-empty level `max_{s ∈ S} h(s)` of a Skip Orthogonal List over a finite nonempty cyclic
set `S`. -/
def skipTopLevel {S : Type*} [Fintype S] [Nonempty S] (h : S → ℕ) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty h

/-- Definitional equation for `skipTopLevel`. -/
lemma skipTopLevel_def {S : Type*} [Fintype S] [Nonempty S] (h : S → ℕ) :
    skipTopLevel h = Finset.univ.sup' Finset.univ_nonempty h := by rfl

/-- Every key height is bounded above by `skipTopLevel h`. -/
theorem le_skipTopLevel {S : Type*} [Fintype S] [Nonempty S] (h : S → ℕ) (s : S) :
    h s ≤ skipTopLevel h :=
  Finset.le_sup' h (Finset.mem_univ s)

/-- Some key `s ∈ S` attains `skipTopLevel h`. -/
theorem exists_eq_skipTopLevel {S : Type*} [Fintype S] [Nonempty S] (h : S → ℕ) :
    ∃ s : S, h s = skipTopLevel h := by
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty h
  exact ⟨s, hs.symm⟩

/-- Augmented 2D Skip Orthogonal List node attributes storing heights, lazy tags, subtree minimum
values, argmin indices, downward child links, and upward dominating parent links. -/
@[ext]
structure AugmentedSkipList (S : Type*) where
  /-- Geometric height assigned to each cyclic key `s ∈ S`. -/
  height : S → ℕ
  /-- Unpropagated lazy tag `tag ℓ x` at level `ℓ` and node `x ∈ S × S`. -/
  tag : ℕ → S × S → ℝ
  /-- Stored minimum value `minValue ℓ x` at level `ℓ` and node `x ∈ S × S`. -/
  minValue : ℕ → S × S → ℝ
  /-- Stored argmin index `minIndex ℓ x ∈ S × S` realizing `minValue ℓ x`. -/
  minIndex : ℕ → S × S → S × S
  /-- Downward pointer to `(u, v)` at level `ℓ - 1` when `ℓ > 0` (`none` at `ℓ = 0`). -/
  child : ℕ → S × S → Option (ℕ × (S × S))
  /-- Upward pointer to the unique dominating node in `L_{ℓ + 1}` when `L_{ℓ + 1}` is nonempty. -/
  parent : ℕ → S × S → Option (S × S)

/-- Sum of lazy propagation tags over all strict ancestors `y ∈ L_{ℓ'}` (`ℓ < ℓ' ≤ skipTopLevel`)
dominating `x` at level `ℓ'`. -/
def ancestorTagSum {S : Type*} [CircularOrder S] [Fintype S] [Nonempty S]
    (L : AugmentedSkipList S) (ℓ : ℕ) (x : S × S) : ℝ := by
  classical
  exact ∑ ℓ' ∈ Finset.Ioc ℓ (skipTopLevel L.height),
    ∑ y ∈ Finset.univ.filter (fun y : S × S ↦ dominates2D L.height ℓ' y x), L.tag ℓ' y

/-- Definitional equation for `ancestorTagSum`. -/
lemma ancestorTagSum_def {S : Type*} [CircularOrder S] [Fintype S] [Nonempty S]
    (L : AugmentedSkipList S) (ℓ : ℕ) (x : S × S) :
    ancestorTagSum L ℓ x = by
      classical
      exact ∑ ℓ' ∈ Finset.Ioc ℓ (skipTopLevel L.height),
        ∑ y ∈ Finset.univ.filter (fun y : S × S ↦ dominates2D L.height ℓ' y x), L.tag ℓ' y := by
  rfl

/-- Full augmented Skip Orthogonal List consistency invariant with respect to a matrix
`C : S × S → ℝ`: valid `child` and `parent` pointers together with the lazy-propagation minimum
identity `x.minValue + ancestorTagSum = min_{z dominated by x} C z` realized at `x.minIndex`. -/
def IsLazyConsistent {S : Type*} [CircularOrder S] [Fintype S] [Nonempty S]
    (L : AugmentedSkipList S) (C : S × S → ℝ) : Prop :=
  (∀ ℓ (x : S × S), x ∈ skipOrthogonalLayer L.height ℓ →
    L.child ℓ x = if ℓ = 0 then none else some (ℓ - 1, x)) ∧
  (∀ ℓ (x : S × S), x ∈ skipOrthogonalLayer L.height ℓ →
    ((ℓ < skipTopLevel L.height → ∃ y, L.parent ℓ x = some y ∧
        dominates2D L.height (ℓ + 1) y x) ∧
     (skipTopLevel L.height ≤ ℓ → L.parent ℓ x = none))) ∧
  (∀ ℓ (x : S × S), x ∈ skipOrthogonalLayer L.height ℓ →
    dominates2D L.height ℓ x (L.minIndex ℓ x) ∧
    L.minValue ℓ x + ancestorTagSum L ℓ x = C (L.minIndex ℓ x) ∧
    ∀ z : S × S, dominates2D L.height ℓ x z → C (L.minIndex ℓ x) ≤ C z)

/-- Definitional equation for `IsLazyConsistent`. -/
lemma isLazyConsistent_def {S : Type*} [CircularOrder S] [Fintype S] [Nonempty S]
    (L : AugmentedSkipList S) (C : S × S → ℝ) :
    IsLazyConsistent L C =
      ((∀ ℓ (x : S × S), x ∈ skipOrthogonalLayer L.height ℓ →
          L.child ℓ x = if ℓ = 0 then none else some (ℓ - 1, x)) ∧
       (∀ ℓ (x : S × S), x ∈ skipOrthogonalLayer L.height ℓ →
          ((ℓ < skipTopLevel L.height → ∃ y, L.parent ℓ x = some y ∧
              dominates2D L.height (ℓ + 1) y x) ∧
           (skipTopLevel L.height ≤ ℓ → L.parent ℓ x = none))) ∧
       (∀ ℓ (x : S × S), x ∈ skipOrthogonalLayer L.height ℓ →
          dominates2D L.height ℓ x (L.minIndex ℓ x) ∧
          L.minValue ℓ x + ancestorTagSum L ℓ x = C (L.minIndex ℓ x) ∧
          ∀ z : S × S, dominates2D L.height ℓ x z → C (L.minIndex ℓ x) ≤ C z)) := by rfl

end SkipOrthogonalList

end Papers.arxiv_2310_18446
