module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Kühn, Christopher Lorenz,
   "Insider trading in discrete time Kyle games", arXiv:2312.00904 (v2),
   https://arxiv.org/abs/2312.00904v2, DOI: https://doi.org/10.1007/s11579-024-00376-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00904.DiscreteDefs
public import Papers.arxiv_2312_00904.MinimalistPoly

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete-Time Kyle Games: Social-System Remark and Non-Existence of Pure Equilibria

This file formalizes the Section 2 remark on generalised extensive-form games and the
two-period counterexample showing non-existence of pure-strategy Kyle equilibria from Kühn and
Lorenz, *Insider trading in discrete time Kyle games* (`arXiv:2312.00904v2`):

- **Remark (`remark:social_system`)**: `allowedRationalPrices`, singleton collapse when
  `0 < orderFlowMarginalProb`, full interval `[vMin, vMax]` when `orderFlowMarginalProb = 0`,
  `isRationalPricing_iff_mem_allowedRationalPrices`, and `allowedRationalPrices_infinite_of_zero`.
- **Example (`example:no_pure_equilibrium`)**: `IsPureStrategy`, `minimalistTwoPeriodGame`, and
  non-existence of pure-strategy Kyle equilibria `no_pure_equilibrium` for all `0 < ε ≤ 3 / 16`
  (handling all period-1 and period-2 pure strategies, with the Figure 2(a) order-flow node
  probabilities `(1 - 2ε)ε / 2` and `S_2(0, 1) = 1 / 2`). The `ε = 1 / 8` mixed-strategy
  equilibrium family is formalized in `DiscreteMixedExample.lean`.

## Source correspondence

- `remark_social_system` (Remark `remark:social_system`)
- `no_pure_equilibrium` (Example `example:no_pure_equilibrium`, (2.11), (2.12), Figure 2(a))

## Formalization Notes

None for the formalized statements.
-/

public section

noncomputable section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2312_00904

namespace DiscreteKyleGame

section RemarkSocialSystem

variable (G : DiscreteKyleGame)

/-- Set of market-maker prices in `[v^N, v^1]` allowed by the rational-pricing constraint
at `(t, y)` assuming insider strategy `ξ` (Remark `remark:social_system`). -/
def allowedRationalPrices (ξ : BehaviourStrategySpace G) (t : Fin G.T)
    (y : Fin (t.1 + 1) → ↥G.EY) : Set ℝ :=
  { s ∈ Set.Icc G.vMin G.vMax |
    0 < G.orderFlowMarginalProb ξ t y → s = ∑ i : Fin G.N, G.condBeliefProb ξ t i y * G.v i }

lemma mem_allowedRationalPrices_iff {ξ : BehaviourStrategySpace G} {t : Fin G.T}
    {y : Fin (t.1 + 1) → ↥G.EY} {s : ℝ} :
    s ∈ G.allowedRationalPrices ξ t y ↔
      s ∈ Set.Icc G.vMin G.vMax ∧
        (0 < G.orderFlowMarginalProb ξ t y →
          s = ∑ i : Fin G.N, G.condBeliefProb ξ t i y * G.v i) := by
  rfl

private lemma realisationProb_nonneg_of_mem_Xi {ξ : BehaviourStrategySpace G} (hξ : ξ ∈ Xi G)
    (ω : Omega G) : 0 ≤ G.realisationProb ξ ω := by
  rw [G.realisationProb_def]
  refine mul_nonneg (le_of_lt (G.nu_pos ω.state)) (Finset.prod_nonneg fun s _ ↦ ?_)
  exact mul_nonneg ((mem_Xi_iff_forall.1 hξ (ω.txNodeAt s)).1 _) (le_of_lt (G.zeta_pos _))

private lemma orderFlowJointProb_nonneg_of_mem_Xi {ξ : BehaviourStrategySpace G} (hξ : ξ ∈ Xi G)
    (t : Fin G.T) (i : Fin G.N) (y : Fin (t.1 + 1) → ↥G.EY) :
    0 ≤ G.orderFlowJointProb ξ t i y := by
  rw [G.orderFlowJointProb_def]
  exact Finset.sum_nonneg fun ω _ ↦ G.realisationProb_nonneg_of_mem_Xi hξ ω

/-- Whenever `0 < p_Y^ξ(y_1, ..., y_t)` for `ξ ∈ Ξ`, the allowed rational-price constraint set is
the singleton `{∑ i, p_Y^ξ(i ∣ y_1, ..., y_t) v^i}`. -/
theorem allowedRationalPrices_eq_singleton_of_pos {ξ : BehaviourStrategySpace G} (hξ : ξ ∈ Xi G)
    {t : Fin G.T} {y : Fin (t.1 + 1) → ↥G.EY} (hm : 0 < G.orderFlowMarginalProb ξ t y) :
    G.allowedRationalPrices ξ t y = {∑ i : Fin G.N, G.condBeliefProb ξ t i y * G.v i} := by
  ext s
  rw [mem_allowedRationalPrices_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ h.2 hm, fun hs ↦ ?_⟩
  subst hs
  have hnonneg : ∀ i : Fin G.N, 0 ≤ G.condBeliefProb ξ t i y := fun i ↦ by
    rw [G.condBeliefProb_def]
    exact div_nonneg (G.orderFlowJointProb_nonneg_of_mem_Xi hξ t i y) (le_of_lt hm)
  have hsum : ∑ i : Fin G.N, G.condBeliefProb ξ t i y = 1 := by
    simp only [G.condBeliefProb_def, ← Finset.sum_div, ← G.orderFlowMarginalProb_def]
    exact div_self (ne_of_gt hm)
  refine ⟨⟨?_, ?_⟩, fun _ ↦ rfl⟩
  · calc
      G.vMin = ∑ i : Fin G.N, G.condBeliefProb ξ t i y * G.vMin := by
        rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ i : Fin G.N, G.condBeliefProb ξ t i y * G.v i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (G.vMin_le_v i) (hnonneg i)
  · calc
      ∑ i : Fin G.N, G.condBeliefProb ξ t i y * G.v i ≤
          ∑ i : Fin G.N, G.condBeliefProb ξ t i y * G.vMax :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (G.v_le_vMax i) (hnonneg i)
      _ = G.vMax := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Whenever `p_Y^ξ(y_1, ..., y_t) = 0`, the allowed rational-price set is the full interval
`[v^N, v^1]`. -/
theorem allowedRationalPrices_eq_Icc_of_zero (ξ : BehaviourStrategySpace G) {t : Fin G.T}
    {y : Fin (t.1 + 1) → ↥G.EY} (hm : G.orderFlowMarginalProb ξ t y = 0) :
    G.allowedRationalPrices ξ t y = Set.Icc G.vMin G.vMax := by
  ext s
  simp [mem_allowedRationalPrices_iff, hm]

/-- Rational pricing `G.IsRationalPricing ξ S` holds iff `S t y ∈ G.allowedRationalPrices ξ t y`
at every round `t` and order-flow history `y`. -/
theorem isRationalPricing_iff_mem_allowedRationalPrices {ξ : BehaviourStrategySpace G}
    {S : PricingSpace G} :
    G.IsRationalPricing ξ S ↔
      ∀ (t : Fin G.T) (y : Fin (t.1 + 1) → ↥G.EY), S t y ∈ G.allowedRationalPrices ξ t y := by
  rw [G.isRationalPricing_iff, G.mem_PricingSet_iff]
  refine ⟨fun ⟨hS, hrat⟩ t y ↦ ⟨hS t y, fun hm ↦ hrat t y hm⟩, fun h ↦ ?_⟩
  exact ⟨fun t y ↦ (h t y).1, fun t y hm ↦ (h t y).2 hm⟩

/-- Whenever `v^N < v^1` and `p_Y^ξ(y_1, ..., y_t) = 0`, the allowed rational-price set at `(t, y)`
is infinite. -/
theorem allowedRationalPrices_infinite_of_zero (ξ : BehaviourStrategySpace G) {t : Fin G.T}
    {y : Fin (t.1 + 1) → ↥G.EY} (hv : G.vMin < G.vMax)
    (hm : G.orderFlowMarginalProb ξ t y = 0) :
    (G.allowedRationalPrices ξ t y).Infinite := by
  rw [G.allowedRationalPrices_eq_Icc_of_zero ξ hm]
  exact Set.Icc_infinite hv

/-- Summary of Remark `remark:social_system`: rational pricing acts as a strategy-dependent
constraint on the market maker's prices in `[vMin, vMax]`, collapsing to a singleton where
`0 < p_Y^ξ` and remaining the full infinite interval `[vMin, vMax]` when `vMin < vMax` (and on
every zero-probability order flow). -/
theorem remark_social_system {ξ : BehaviourStrategySpace G} (hξ : ξ ∈ Xi G)
    (hv : G.vMin < G.vMax) :
    (∀ S : PricingSpace G,
      G.IsRationalPricing ξ S ↔
        ∀ (t : Fin G.T) (y : Fin (t.1 + 1) → ↥G.EY), S t y ∈ G.allowedRationalPrices ξ t y) ∧
    (∀ (t : Fin G.T) (y : Fin (t.1 + 1) → ↥G.EY),
      0 < G.orderFlowMarginalProb ξ t y →
      G.allowedRationalPrices ξ t y = {∑ i : Fin G.N, G.condBeliefProb ξ t i y * G.v i}) ∧
    (∀ (t : Fin G.T) (y : Fin (t.1 + 1) → ↥G.EY),
      G.orderFlowMarginalProb ξ t y = 0 →
      (G.allowedRationalPrices ξ t y).Infinite) ∧
    (Set.Icc G.vMin G.vMax).Infinite :=
  ⟨fun _ ↦ G.isRationalPricing_iff_mem_allowedRationalPrices,
   fun _ _ hm ↦ G.allowedRationalPrices_eq_singleton_of_pos hξ hm,
   fun _ _ hm ↦ G.allowedRationalPrices_infinite_of_zero ξ hv hm,
   Set.Icc_infinite hv⟩

end RemarkSocialSystem

section PureStrategy

/-- Pure behaviour strategy: a behaviour strategy placing mass `1` on a single order at every
insider decision node `τ ∈ 𝕋_X`. -/
def IsPureStrategy (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G) : Prop :=
  ξ ∈ Xi G ∧ ∀ τ : TXNode G, ∃ x : ↥G.EX, ξ τ x = 1

lemma isPureStrategy_iff {G : DiscreteKyleGame} {ξ : BehaviourStrategySpace G} :
    G.IsPureStrategy ξ ↔ ξ ∈ Xi G ∧ ∀ τ : TXNode G, ∃ x : ↥G.EX, ξ τ x = 1 := by
  rfl

/-- Equivalence between `IsPureStrategy` and having `{0, 1}`-valued node distributions in `Ξ`. -/
theorem isPureStrategy_iff_zero_or_one {G : DiscreteKyleGame} {ξ : BehaviourStrategySpace G} :
    G.IsPureStrategy ξ ↔
      ξ ∈ Xi G ∧ ∀ (τ : TXNode G) (x : ↥G.EX), ξ τ x = 0 ∨ ξ τ x = 1 := by
  rw [isPureStrategy_iff]
  refine ⟨fun ⟨hξ, h1⟩ ↦ ⟨hξ, fun τ x ↦ ?_⟩, fun ⟨hξ, h01⟩ ↦ ⟨hξ, fun τ ↦ ?_⟩⟩
  · obtain ⟨x₀, hx₀⟩ := h1 τ
    by_cases hxx₀ : x = x₀
    · right; simpa [hxx₀] using hx₀
    · left
      have hprop := (mem_Xi_iff_forall.1 hξ) τ
      have hrest : ∑ y ∈ Finset.univ.erase x₀, ξ τ y = 0 := by
        have hs := Finset.add_sum_erase Finset.univ (fun y ↦ ξ τ y) (Finset.mem_univ x₀)
        linarith [hprop.2, hx₀]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hprop.1 y).1 hrest x
        (Finset.mem_erase.2 ⟨hxx₀, Finset.mem_univ x⟩)
  · by_contra hno
    push Not at hno
    have hzero : ∀ x : ↥G.EX, ξ τ x = 0 := fun x ↦ (h01 τ x).resolve_right (hno x)
    have hsum := (mem_Xi_iff_forall.1 hξ τ).2
    simp [hzero] at hsum

end PureStrategy

end DiscreteKyleGame

section MinimalistExamples

open DiscreteKyleGame

section PureEquilibriumNonexistence

private lemma div_add_self_right {a b : ℝ} (ha : 0 < a) (hb : b = 0) : a / (a + b) = 1 := by
  subst hb
  rw [add_zero, div_self ha.ne']

private lemma zero_div_add {a b : ℝ} (ha : a = 0) : a / (a + b) = 0 := by
  subst ha
  exact zero_div _

private lemma minXi_prob_add {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2}
    {ξ : BehaviourStrategySpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    (hξ : ξ ∈ Xi (minimalistTwoPeriodGame ε hε0 hε_lt))
    (τ : TXNode (minimalistTwoPeriodGame ε hε0 hε_lt)) :
    ξ τ ex0 + ξ τ ex1 = 1 := by
  have h := (mem_Xi_iff_forall.1 hξ τ).2
  rw [sum_minEX] at h
  exact h

private lemma minXi_nonneg {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2}
    {ξ : BehaviourStrategySpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    (hξ : ξ ∈ Xi (minimalistTwoPeriodGame ε hε0 hε_lt))
    (τ : TXNode (minimalistTwoPeriodGame ε hε0 hε_lt))
    (x : ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EX) :
    0 ≤ ξ τ x :=
  (mem_Xi_iff_forall.1 hξ τ).1 x

lemma minPricing_mem_Icc {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2}
    {S : PricingSpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    (hS : S ∈ PricingSet (minimalistTwoPeriodGame ε hε0 hε_lt))
    (t : Fin (minimalistTwoPeriodGame ε hε0 hε_lt).T)
    (y : Fin (t.1 + 1) → ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EY) :
    0 ≤ S t y ∧ S t y ≤ 1 := by
  have h := mem_PricingSet_iff.1 hS t y
  rw [minimalist_vMin, minimalist_vMax] at h
  exact h

lemma orderFlowJointProb_0_eyNeg {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2}
    {ξ : BehaviourStrategySpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    (hξ : ξ ∈ Xi (minimalistTwoPeriodGame ε hε0 hε_lt))
    (i : Fin (minimalistTwoPeriodGame ε hε0 hε_lt).N) :
    (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowJointProb ξ 0 i
        (yPrefix1 (eyNeg ε hε0 hε_lt)) =
      (1 / 2 : ℝ) * (ξ (minNode1 ε hε0 hε_lt i) ex0 * ε) := by
  rw [orderFlowJointProb_0_min_eq hξ, minFlowProb_eyNeg]

lemma orderFlowJointProb_0_eyZero {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2}
    {ξ : BehaviourStrategySpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    (hξ : ξ ∈ Xi (minimalistTwoPeriodGame ε hε0 hε_lt))
    (i : Fin (minimalistTwoPeriodGame ε hε0 hε_lt).N) :
    (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowJointProb ξ 0 i
        (yPrefix1 (eyZero ε hε0 hε_lt)) =
      (1 / 2 : ℝ) *
        (ξ (minNode1 ε hε0 hε_lt i) ex0 * (1 - 2 * ε) + ξ (minNode1 ε hε0 hε_lt i) ex1 * ε) := by
  rw [orderFlowJointProb_0_min_eq hξ, minFlowProb_eyZero]

lemma orderFlowJointProb_0_eyOne {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2}
    {ξ : BehaviourStrategySpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    (hξ : ξ ∈ Xi (minimalistTwoPeriodGame ε hε0 hε_lt))
    (i : Fin (minimalistTwoPeriodGame ε hε0 hε_lt).N) :
    (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowJointProb ξ 0 i
        (yPrefix1 (eyOne ε hε0 hε_lt)) =
      (1 / 2 : ℝ) *
        (ξ (minNode1 ε hε0 hε_lt i) ex0 * ε + ξ (minNode1 ε hε0 hε_lt i) ex1 * (1 - 2 * ε)) := by
  rw [orderFlowJointProb_0_min_eq hξ, minFlowProb_eyOne]

lemma orderFlowJointProb_0_eyTwo {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2}
    {ξ : BehaviourStrategySpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    (hξ : ξ ∈ Xi (minimalistTwoPeriodGame ε hε0 hε_lt))
    (i : Fin (minimalistTwoPeriodGame ε hε0 hε_lt).N) :
    (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowJointProb ξ 0 i
        (yPrefix1 (eyTwo ε hε0 hε_lt)) =
      (1 / 2 : ℝ) * (ξ (minNode1 ε hε0 hε_lt i) ex1 * ε) := by
  rw [orderFlowJointProb_0_min_eq hξ, minFlowProb_eyTwo]

lemma orderFlowJointProb_1_eyNeg {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2}
    (ξ : BehaviourStrategySpace (minimalistTwoPeriodGame ε hε0 hε_lt))
    (i : Fin (minimalistTwoPeriodGame ε hε0 hε_lt).N)
    (y₂ : ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EY) :
    (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowJointProb ξ 1 i
        (yPrefix2 (eyNeg ε hε0 hε_lt) y₂) =
      (1 / 2 : ℝ) * (ξ (minNode1 ε hε0 hε_lt i) ex0 * ε *
        minFlowProb ε hε0 hε_lt (ξ (minNode2 ε hε0 hε_lt i ex0 ezNeg)) y₂) := by
  rw [orderFlowJointProb_1_min_eq, sum_addEY_eyNeg, minimalist_zeta_ezNeg]

lemma orderFlowJointProb_1_eyZero {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2}
    (ξ : BehaviourStrategySpace (minimalistTwoPeriodGame ε hε0 hε_lt))
    (i : Fin (minimalistTwoPeriodGame ε hε0 hε_lt).N)
    (y₂ : ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EY) :
    (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowJointProb ξ 1 i
        (yPrefix2 (eyZero ε hε0 hε_lt) y₂) =
      (1 / 2 : ℝ) * (ξ (minNode1 ε hε0 hε_lt i) ex0 * (1 - 2 * ε) *
          minFlowProb ε hε0 hε_lt (ξ (minNode2 ε hε0 hε_lt i ex0 ezZero)) y₂ +
        ξ (minNode1 ε hε0 hε_lt i) ex1 * ε *
          minFlowProb ε hε0 hε_lt (ξ (minNode2 ε hε0 hε_lt i ex1 ezNeg)) y₂) := by
  rw [orderFlowJointProb_1_min_eq, sum_addEY_eyZero, minimalist_zeta_ezZero, minimalist_zeta_ezNeg]

lemma orderFlowJointProb_1_eyOne {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2}
    (ξ : BehaviourStrategySpace (minimalistTwoPeriodGame ε hε0 hε_lt))
    (i : Fin (minimalistTwoPeriodGame ε hε0 hε_lt).N)
    (y₂ : ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EY) :
    (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowJointProb ξ 1 i
        (yPrefix2 (eyOne ε hε0 hε_lt) y₂) =
      (1 / 2 : ℝ) * (ξ (minNode1 ε hε0 hε_lt i) ex0 * ε *
          minFlowProb ε hε0 hε_lt (ξ (minNode2 ε hε0 hε_lt i ex0 ezPos)) y₂ +
        ξ (minNode1 ε hε0 hε_lt i) ex1 * (1 - 2 * ε) *
          minFlowProb ε hε0 hε_lt (ξ (minNode2 ε hε0 hε_lt i ex1 ezZero)) y₂) := by
  rw [orderFlowJointProb_1_min_eq, sum_addEY_eyOne, minimalist_zeta_ezPos, minimalist_zeta_ezZero]

lemma orderFlowJointProb_1_eyTwo {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2}
    (ξ : BehaviourStrategySpace (minimalistTwoPeriodGame ε hε0 hε_lt))
    (i : Fin (minimalistTwoPeriodGame ε hε0 hε_lt).N)
    (y₂ : ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EY) :
    (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowJointProb ξ 1 i
        (yPrefix2 (eyTwo ε hε0 hε_lt) y₂) =
      (1 / 2 : ℝ) * (ξ (minNode1 ε hε0 hε_lt i) ex1 * ε *
        minFlowProb ε hε0 hε_lt (ξ (minNode2 ε hε0 hε_lt i ex1 ezPos)) y₂) := by
  rw [orderFlowJointProb_1_min_eq, sum_addEY_eyTwo, minimalist_zeta_ezPos]

lemma period2BuyPayoffMin_state1_nonpos {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2}
    {S : PricingSpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    (hS : S ∈ PricingSet (minimalistTwoPeriodGame ε hε0 hε_lt))
    (x₁ : ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EX)
    (z₁ : ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EZ) :
    period2BuyPayoffMin S 1 x₁ z₁ ≤ 0 := by
  set y₁ := (minimalistTwoPeriodGame ε hε0 hε_lt).addEY x₁ z₁
  rw [period2BuyPayoffMin_eq, minimalist_v1]
  have h0 := (minPricing_mem_Icc hS 1 (yPrefix2 y₁ (eyZero ε hε0 hε_lt))).1
  have h1 := (minPricing_mem_Icc hS 1 (yPrefix2 y₁ (eyOne ε hε0 hε_lt))).1
  have h2 := (minPricing_mem_Icc hS 1 (yPrefix2 y₁ (eyTwo ε hε0 hε_lt))).1
  have hm0 : 0 ≤ ε * S 1 (yPrefix2 y₁ (eyZero ε hε0 hε_lt)) := mul_nonneg hε0.le h0
  have hm1 : 0 ≤ (1 - 2 * ε) * S 1 (yPrefix2 y₁ (eyOne ε hε0 hε_lt)) :=
    mul_nonneg (by linarith) h1
  have hm2 : 0 ≤ ε * S 1 (yPrefix2 y₁ (eyTwo ε hε0 hε_lt)) := mul_nonneg hε0.le h2
  linarith

lemma period1BestValMin_state1_ex0 {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2}
    {S : PricingSpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    (hS : S ∈ PricingSet (minimalistTwoPeriodGame ε hε0 hε_lt)) :
    period1BestValMin S 1 ex0 = 0 := by
  rw [period1BestValMin_eq, coe_ex0]
  simp [max_eq_right (period2BuyPayoffMin_state1_nonpos hS ex0 _)]

lemma period1BestValMin_state1_ex1 {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2}
    {S : PricingSpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    (hS : S ∈ PricingSet (minimalistTwoPeriodGame ε hε0 hε_lt)) :
    period1BestValMin S 1 ex1 =
      -(ε * S 0 (yPrefix1 (eyZero ε hε0 hε_lt)) +
        (1 - 2 * ε) * S 0 (yPrefix1 (eyOne ε hε0 hε_lt)) +
        ε * S 0 (yPrefix1 (eyTwo ε hε0 hε_lt))) := by
  rw [period1BestValMin_eq, minimalist_v1, coe_ex1, addEY_ex1_ezNeg, addEY_ex1_ezZero,
    addEY_ex1_ezPos]
  simp_rw [max_eq_right (period2BuyPayoffMin_state1_nonpos hS ex1 _)]
  ring

private lemma period2BuyPayoffMin_state1_eq_zero_of_nonneg {ε : ℝ} {hε0 : 0 < ε}
    {hε_lt : ε < 1 / 2} {S : PricingSpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    (hS : S ∈ PricingSet (minimalistTwoPeriodGame ε hε0 hε_lt))
    (x₁ : ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EX)
    (z₁ : ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EZ)
    (hge : 0 ≤ period2BuyPayoffMin S 1 x₁ z₁) :
    S 1 (yPrefix2 ((minimalistTwoPeriodGame ε hε0 hε_lt).addEY x₁ z₁) (eyZero ε hε0 hε_lt)) = 0 ∧
    S 1 (yPrefix2 ((minimalistTwoPeriodGame ε hε0 hε_lt).addEY x₁ z₁) (eyOne ε hε0 hε_lt)) = 0 ∧
    S 1 (yPrefix2 ((minimalistTwoPeriodGame ε hε0 hε_lt).addEY x₁ z₁) (eyTwo ε hε0 hε_lt)) = 0 := by
  set y₁ := (minimalistTwoPeriodGame ε hε0 hε_lt).addEY x₁ z₁
  rw [period2BuyPayoffMin_eq, minimalist_v1] at hge
  have h0 := (minPricing_mem_Icc hS 1 (yPrefix2 y₁ (eyZero ε hε0 hε_lt))).1
  have h1 := (minPricing_mem_Icc hS 1 (yPrefix2 y₁ (eyOne ε hε0 hε_lt))).1
  have h2 := (minPricing_mem_Icc hS 1 (yPrefix2 y₁ (eyTwo ε hε0 hε_lt))).1
  have h12 : 0 < 1 - 2 * ε := by linarith
  have hm0 : 0 ≤ ε * S 1 (yPrefix2 y₁ (eyZero ε hε0 hε_lt)) := mul_nonneg hε0.le h0
  have hm1 : 0 ≤ (1 - 2 * ε) * S 1 (yPrefix2 y₁ (eyOne ε hε0 hε_lt)) := mul_nonneg h12.le h1
  have hm2 : 0 ≤ ε * S 1 (yPrefix2 y₁ (eyTwo ε hε0 hε_lt)) := mul_nonneg hε0.le h2
  have hz0 : ε * S 1 (yPrefix2 y₁ (eyZero ε hε0 hε_lt)) = 0 := by linarith
  have hz1 : (1 - 2 * ε) * S 1 (yPrefix2 y₁ (eyOne ε hε0 hε_lt)) = 0 := by linarith
  have hz2 : ε * S 1 (yPrefix2 y₁ (eyTwo ε hε0 hε_lt)) = 0 := by linarith
  exact ⟨(mul_eq_zero.1 hz0).resolve_left hε0.ne',
    (mul_eq_zero.1 hz1).resolve_left h12.ne',
    (mul_eq_zero.1 hz2).resolve_left hε0.ne'⟩

private lemma kyleEquilibrium_state1_period1 {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2}
    {ξ : BehaviourStrategySpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    {S : PricingSpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    (heq : (minimalistTwoPeriodGame ε hε0 hε_lt).IsKyleEquilibrium ξ S) :
    ξ (minNode1 ε hε0 hε_lt 1) ex1 = 0 ∧ ξ (minNode1 ε hε0 hε_lt 1) ex0 = 1 := by
  rw [isKyleEquilibrium_iff] at heq
  rcases heq with ⟨hξ, hS, hopt, hrat⟩
  have hopt1 := ((optimal_min_iff hξ).1 hopt 1).2.1
  have hrat0 := (isRationalPricing_min_iff.1 hrat).2.2.1
  have hex1 : ξ (minNode1 ε hε0 hε_lt 1) ex1 = 0 := by
    by_contra hne
    have hpos : 0 < ξ (minNode1 ε hε0 hε_lt 1) ex1 :=
      lt_of_le_of_ne (minXi_nonneg hξ _ ex1) (Ne.symm hne)
    have hval := hopt1 hpos
    rw [period1BestValMin_state1_ex0 hS, period1BestValMin_state1_ex1 hS] at hval
    have h0 := (minPricing_mem_Icc hS 0 (yPrefix1 (eyZero ε hε0 hε_lt))).1
    have h1 := (minPricing_mem_Icc hS 0 (yPrefix1 (eyOne ε hε0 hε_lt))).1
    have h2 := (minPricing_mem_Icc hS 0 (yPrefix1 (eyTwo ε hε0 hε_lt))).1
    have h12 : 0 < 1 - 2 * ε := by linarith
    have hm0 : 0 ≤ ε * S 0 (yPrefix1 (eyZero ε hε0 hε_lt)) := mul_nonneg hε0.le h0
    have hm1 : 0 ≤ (1 - 2 * ε) * S 0 (yPrefix1 (eyOne ε hε0 hε_lt)) := mul_nonneg h12.le h1
    have hm2 : 0 ≤ ε * S 0 (yPrefix1 (eyTwo ε hε0 hε_lt)) := mul_nonneg hε0.le h2
    have hS_eyZero : S 0 (yPrefix1 (eyZero ε hε0 hε_lt)) = 0 :=
      (mul_eq_zero.1 (by linarith : ε * S 0 (yPrefix1 (eyZero ε hε0 hε_lt)) = 0)).resolve_left
        hε0.ne'
    have hS_eyTwo : S 0 (yPrefix1 (eyTwo ε hε0 hε_lt)) = 0 :=
      (mul_eq_zero.1 (by linarith : ε * S 0 (yPrefix1 (eyTwo ε hε0 hε_lt)) = 0)).resolve_left
        hε0.ne'
    have hm_eyTwo : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 0
        (yPrefix1 (eyTwo ε hε0 hε_lt)) := by
      rw [orderFlowMarginalProb_0_min, orderFlowJointProb_0_eyTwo hξ 0,
        orderFlowJointProb_0_eyTwo hξ 1]
      have hj0 : 0 ≤ (1 / 2 : ℝ) * (ξ (minNode1 ε hε0 hε_lt 0) ex1 * ε) :=
        mul_nonneg (by norm_num) (mul_nonneg (minXi_nonneg hξ _ ex1) hε0.le)
      have hj1 : 0 < (1 / 2 : ℝ) * (ξ (minNode1 ε hε0 hε_lt 1) ex1 * ε) :=
        mul_pos (by norm_num) (mul_pos hpos hε0)
      linarith
    have hr2 := hrat0 (eyTwo ε hε0 hε_lt) hm_eyTwo
    rw [hS_eyTwo, eq_comm, div_eq_zero_iff] at hr2
    have hj0_eyTwo : (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowJointProb ξ 0 0
        (yPrefix1 (eyTwo ε hε0 hε_lt)) = 0 := hr2.resolve_right hm_eyTwo.ne'
    rw [orderFlowJointProb_0_eyTwo hξ 0] at hj0_eyTwo
    have h0_ex1 : ξ (minNode1 ε hε0 hε_lt 0) ex1 = 0 := by
      rcases mul_eq_zero.1 hj0_eyTwo with hhalf | hmul
      · norm_num at hhalf
      · exact (mul_eq_zero.1 hmul).resolve_right hε0.ne'
    have h0_ex0 : ξ (minNode1 ε hε0 hε_lt 0) ex0 = 1 := by
      linarith [minXi_prob_add hξ (minNode1 ε hε0 hε_lt 0)]
    have hm_eyZero : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 0
        (yPrefix1 (eyZero ε hε0 hε_lt)) := by
      rw [orderFlowMarginalProb_0_min, orderFlowJointProb_0_eyZero hξ 0,
        orderFlowJointProb_0_eyZero hξ 1, h0_ex0, h0_ex1]
      have hj1 : 0 ≤ (1 / 2 : ℝ) *
          (ξ (minNode1 ε hε0 hε_lt 1) ex0 * (1 - 2 * ε) + ξ (minNode1 ε hε0 hε_lt 1) ex1 * ε) :=
        mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (minXi_nonneg hξ _ ex0) h12.le)
          (mul_nonneg (minXi_nonneg hξ _ ex1) hε0.le))
      linarith
    have hr0 := hrat0 (eyZero ε hε0 hε_lt) hm_eyZero
    rw [hS_eyZero, orderFlowJointProb_0_eyZero hξ 0, h0_ex0, h0_ex1, eq_comm,
      div_eq_zero_iff] at hr0
    have hnum0 := hr0.resolve_right hm_eyZero.ne'
    linarith
  exact ⟨hex1, by linarith [minXi_prob_add hξ (minNode1 ε hε0 hε_lt 1)]⟩

private lemma no_pure_equilibrium_case0 {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2}
    (hε_le : ε ≤ 3 / 16)
    {ξ : BehaviourStrategySpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    {S : PricingSpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    (hpure : (minimalistTwoPeriodGame ε hε0 hε_lt).IsPureStrategy ξ)
    (heq : (minimalistTwoPeriodGame ε hε0 hε_lt).IsKyleEquilibrium ξ S)
    (h01 : ξ (minNode1 ε hε0 hε_lt 0) ex1 = 0) : False := by
  have heq' := heq
  rw [isKyleEquilibrium_iff] at heq
  rcases heq with ⟨hξ, hS, hopt, hrat⟩
  have h01_bits := (isPureStrategy_iff_zero_or_one.1 hpure).2
  have h00 : ξ (minNode1 ε hε0 hε_lt 0) ex0 = 1 := by
    linarith [minXi_prob_add hξ (minNode1 ε hε0 hε_lt 0)]
  obtain ⟨h11, h10⟩ := kyleEquilibrium_state1_period1 heq'
  have hrat0 := (isRationalPricing_min_iff.1 hrat).2.2.1
  have hrat1 := (isRationalPricing_min_iff.1 hrat).2.2.2
  have hopt0 := (optimal_min_iff hξ).1 hopt 0
  have hopt1 := (optimal_min_iff hξ).1 hopt 1
  have h12 : 0 < 1 - 2 * ε := by linarith
  have hS0_eyZero : S 0 (yPrefix1 (eyZero ε hε0 hε_lt)) = 1 / 2 := by
    have hm : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 0
        (yPrefix1 (eyZero ε hε0 hε_lt)) := by
      rw [orderFlowMarginalProb_0_min, orderFlowJointProb_0_eyZero hξ 0,
        orderFlowJointProb_0_eyZero hξ 1, h00, h01, h10, h11]
      linarith
    rw [hrat0 _ hm, orderFlowMarginalProb_0_min, orderFlowJointProb_0_eyZero hξ 0,
      orderFlowJointProb_0_eyZero hξ 1, h00, h01, h10, h11]
    field_simp
    ring
  have hS0_eyOne : S 0 (yPrefix1 (eyOne ε hε0 hε_lt)) = 1 / 2 := by
    have hm : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 0
        (yPrefix1 (eyOne ε hε0 hε_lt)) := by
      rw [orderFlowMarginalProb_0_min, orderFlowJointProb_0_eyOne hξ 0,
        orderFlowJointProb_0_eyOne hξ 1, h00, h01, h10, h11]
      linarith
    rw [hrat0 _ hm, orderFlowMarginalProb_0_min, orderFlowJointProb_0_eyOne hξ 0,
      orderFlowJointProb_0_eyOne hξ 1, h00, h01, h10, h11]
    field_simp
    ring
  have hj_ex0 : ∀ i z₁ y₂,
      (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowJointProb ξ 1 i
          (yPrefix2 ((minimalistTwoPeriodGame ε hε0 hε_lt).addEY ex0 z₁) y₂) =
        (1 / 2 : ℝ) * ((minimalistTwoPeriodGame ε hε0 hε_lt).zeta z₁ *
          minFlowProb ε hε0 hε_lt (ξ (minNode2 ε hε0 hε_lt i ex0 z₁)) y₂) := by
    intro i z₁ y₂
    rcases finN_cases i with rfl | rfl <;> rcases ez_cases z₁ with rfl | rfl | rfl
    · rw [addEY_ex0_ezNeg, orderFlowJointProb_1_eyNeg, h00, minimalist_zeta_ezNeg]; ring
    · rw [addEY_ex0_ezZero, orderFlowJointProb_1_eyZero, h00, h01, minimalist_zeta_ezZero]; ring
    · rw [addEY_ex0_ezPos, orderFlowJointProb_1_eyOne, h00, h01, minimalist_zeta_ezPos]; ring
    · rw [addEY_ex0_ezNeg, orderFlowJointProb_1_eyNeg, h10, minimalist_zeta_ezNeg]; ring
    · rw [addEY_ex0_ezZero, orderFlowJointProb_1_eyZero, h10, h11, minimalist_zeta_ezZero]; ring
    · rw [addEY_ex0_ezPos, orderFlowJointProb_1_eyOne, h10, h11, minimalist_zeta_ezPos]; ring
  have h2_payoff : ∀ z₁ : ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EZ,
      period2BuyPayoffMin S 0 ex0 z₁ = 2 * ε * (1 - 2 * ε) / (1 - ε) := by
    intro z₁
    set y₁ := (minimalistTwoPeriodGame ε hε0 hε_lt).addEY ex0 z₁
    have hzpos : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).zeta z₁ :=
      (minimalistTwoPeriodGame ε hε0 hε_lt).zeta_pos z₁
    have h2_1 : ξ (minNode2 ε hε0 hε_lt 1 ex0 z₁) ex1 = 0 := by
      by_contra hne
      have hex1_1 : ξ (minNode2 ε hε0 hε_lt 1 ex0 z₁) ex1 = 1 :=
        (h01_bits (minNode2 ε hε0 hε_lt 1 ex0 z₁) ex1).resolve_left hne
      have hex0_1 : ξ (minNode2 ε hε0 hε_lt 1 ex0 z₁) ex0 = 0 := by
        linarith [minXi_prob_add hξ (minNode2 ε hε0 hε_lt 1 ex0 z₁)]
      have hge : 0 ≤ period2BuyPayoffMin S 1 ex0 z₁ := by
        by_contra hlt
        push Not at hlt
        have hzero := (hopt1.2.2 ex0 z₁ (by linarith [h10])).2 hlt
        linarith
      obtain ⟨hS1_0, _, hS1_2⟩ := period2BuyPayoffMin_state1_eq_zero_of_nonneg hS ex0 z₁ hge
      have hm2 : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
          (yPrefix2 y₁ (eyTwo ε hε0 hε_lt)) := by
        rw [orderFlowMarginalProb_1_min, hj_ex0 0 z₁, hj_ex0 1 z₁, minFlowProb_eyTwo,
          minFlowProb_eyTwo, hex1_1]
        have hj0 : 0 ≤ (1 / 2 : ℝ) * ((minimalistTwoPeriodGame ε hε0 hε_lt).zeta z₁ *
            (ξ (minNode2 ε hε0 hε_lt 0 ex0 z₁) ex1 * ε)) :=
          mul_nonneg (by norm_num) (mul_nonneg hzpos.le (mul_nonneg (minXi_nonneg hξ _ ex1) hε0.le))
        have hj1 : 0 < (1 / 2 : ℝ) * ((minimalistTwoPeriodGame ε hε0 hε_lt).zeta z₁ * (1 * ε)) :=
          mul_pos (by norm_num) (mul_pos hzpos (by linarith))
        linarith
      have hr2 := hrat1 y₁ (eyTwo ε hε0 hε_lt) hm2
      rw [hS1_2, eq_comm, div_eq_zero_iff] at hr2
      have hj0_eq := hr2.resolve_right hm2.ne'
      rw [hj_ex0 0 z₁, minFlowProb_eyTwo] at hj0_eq
      have h2_0_ex1 : ξ (minNode2 ε hε0 hε_lt 0 ex0 z₁) ex1 = 0 := by
        rcases mul_eq_zero.1 hj0_eq with hhalf | hmul
        · norm_num at hhalf
        · exact (mul_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hzpos.ne')).resolve_right hε0.ne'
      have h2_0_ex0 : ξ (minNode2 ε hε0 hε_lt 0 ex0 z₁) ex0 = 1 := by
        linarith [minXi_prob_add hξ (minNode2 ε hε0 hε_lt 0 ex0 z₁)]
      have hm0 : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
          (yPrefix2 y₁ (eyZero ε hε0 hε_lt)) := by
        rw [orderFlowMarginalProb_1_min, hj_ex0 0 z₁, hj_ex0 1 z₁, minFlowProb_eyZero,
          minFlowProb_eyZero, h2_0_ex0, h2_0_ex1, hex0_1, hex1_1]
        nlinarith
      have hr0 := hrat1 y₁ (eyZero ε hε0 hε_lt) hm0
      rw [hS1_0, hj_ex0 0 z₁, minFlowProb_eyZero, h2_0_ex0, h2_0_ex1, eq_comm,
        div_eq_zero_iff] at hr0
      have hnum := hr0.resolve_right hm0.ne'
      nlinarith
    have h2_1_ex0 : ξ (minNode2 ε hε0 hε_lt 1 ex0 z₁) ex0 = 1 := by
      linarith [minXi_prob_add hξ (minNode2 ε hε0 hε_lt 1 ex0 z₁)]
    have h2_0 : ξ (minNode2 ε hε0 hε_lt 0 ex0 z₁) ex1 = 1 := by
      by_contra hne
      have hex0_0 : ξ (minNode2 ε hε0 hε_lt 0 ex0 z₁) ex1 = 0 :=
        (h01_bits (minNode2 ε hε0 hε_lt 0 ex0 z₁) ex1).resolve_right hne
      have hex0_0' : ξ (minNode2 ε hε0 hε_lt 0 ex0 z₁) ex0 = 1 := by
        linarith [minXi_prob_add hξ (minNode2 ε hε0 hε_lt 0 ex0 z₁)]
      have hm0 : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
          (yPrefix2 y₁ (eyZero ε hε0 hε_lt)) := by
        rw [orderFlowMarginalProb_1_min, hj_ex0 0 z₁, hj_ex0 1 z₁, minFlowProb_eyZero,
          minFlowProb_eyZero, hex0_0', hex0_0, h2_1_ex0, h2_1]
        nlinarith
      have hS1_0 : S 1 (yPrefix2 y₁ (eyZero ε hε0 hε_lt)) = 1 / 2 := by
        rw [hrat1 y₁ (eyZero ε hε0 hε_lt) hm0, orderFlowMarginalProb_1_min, hj_ex0 0 z₁,
          hj_ex0 1 z₁, minFlowProb_eyZero, minFlowProb_eyZero, hex0_0', hex0_0, h2_1_ex0, h2_1]
        have hc : (1 / 2 : ℝ) * ((minimalistTwoPeriodGame ε hε0 hε_lt).zeta z₁ * (1 - 2 * ε)) ≠
            0 := by positivity
        field_simp
        ring
      have hm1 : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
          (yPrefix2 y₁ (eyOne ε hε0 hε_lt)) := by
        rw [orderFlowMarginalProb_1_min, hj_ex0 0 z₁, hj_ex0 1 z₁, minFlowProb_eyOne,
          minFlowProb_eyOne, hex0_0', hex0_0, h2_1_ex0, h2_1]
        nlinarith
      have hS1_1 : S 1 (yPrefix2 y₁ (eyOne ε hε0 hε_lt)) = 1 / 2 := by
        rw [hrat1 y₁ (eyOne ε hε0 hε_lt) hm1, orderFlowMarginalProb_1_min, hj_ex0 0 z₁,
          hj_ex0 1 z₁, minFlowProb_eyOne, minFlowProb_eyOne, hex0_0', hex0_0, h2_1_ex0, h2_1]
        have hc : (1 / 2 : ℝ) * ((minimalistTwoPeriodGame ε hε0 hε_lt).zeta z₁ * ε) ≠ 0 := by
          positivity
        field_simp
        ring
      have hS1_2_le : S 1 (yPrefix2 y₁ (eyTwo ε hε0 hε_lt)) ≤ 1 :=
        (minPricing_mem_Icc hS 1 (yPrefix2 y₁ (eyTwo ε hε0 hε_lt))).2
      have hpay_pos : 0 < period2BuyPayoffMin S 0 ex0 z₁ := by
        rw [period2BuyPayoffMin_eq, minimalist_v0]
        change 0 < ε * (1 - S 1 (yPrefix2 y₁ (eyZero ε hε0 hε_lt))) +
          (1 - 2 * ε) * (1 - S 1 (yPrefix2 y₁ (eyOne ε hε0 hε_lt))) +
          ε * (1 - S 1 (yPrefix2 y₁ (eyTwo ε hε0 hε_lt)))
        rw [hS1_0, hS1_1]
        have hterm2 : 0 ≤ ε * (1 - S 1 (yPrefix2 y₁ (eyTwo ε hε0 hε_lt))) :=
          mul_nonneg hε0.le (sub_nonneg.2 hS1_2_le)
        linarith
      have hmust1 := (hopt0.2.2 ex0 z₁ (by linarith [h00])).1 hpay_pos
      exact hne hmust1
    have h2_0_ex0 : ξ (minNode2 ε hε0 hε_lt 0 ex0 z₁) ex0 = 0 := by
      linarith [minXi_prob_add hξ (minNode2 ε hε0 hε_lt 0 ex0 z₁)]
    have hm0 : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 y₁ (eyZero ε hε0 hε_lt)) := by
      rw [orderFlowMarginalProb_1_min, hj_ex0 0 z₁, hj_ex0 1 z₁, minFlowProb_eyZero,
        minFlowProb_eyZero, h2_0_ex0, h2_0, h2_1_ex0, h2_1]
      nlinarith
    have hS1_0 : S 1 (yPrefix2 y₁ (eyZero ε hε0 hε_lt)) = ε / (1 - ε) := by
      rw [hrat1 y₁ (eyZero ε hε0 hε_lt) hm0, orderFlowMarginalProb_1_min, hj_ex0 0 z₁,
        hj_ex0 1 z₁, minFlowProb_eyZero, minFlowProb_eyZero, h2_0_ex0, h2_0, h2_1_ex0, h2_1]
      have h1e : 1 - ε ≠ 0 := by linarith
      field_simp
      ring
    have hm1 : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 y₁ (eyOne ε hε0 hε_lt)) := by
      rw [orderFlowMarginalProb_1_min, hj_ex0 0 z₁, hj_ex0 1 z₁, minFlowProb_eyOne,
        minFlowProb_eyOne, h2_0_ex0, h2_0, h2_1_ex0, h2_1]
      nlinarith
    have hS1_1 : S 1 (yPrefix2 y₁ (eyOne ε hε0 hε_lt)) = (1 - 2 * ε) / (1 - ε) := by
      rw [hrat1 y₁ (eyOne ε hε0 hε_lt) hm1, orderFlowMarginalProb_1_min, hj_ex0 0 z₁,
        hj_ex0 1 z₁, minFlowProb_eyOne, minFlowProb_eyOne, h2_0_ex0, h2_0, h2_1_ex0, h2_1]
      have h1e : 1 - ε ≠ 0 := by linarith
      field_simp
      ring
    have hm2 : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 y₁ (eyTwo ε hε0 hε_lt)) := by
      rw [orderFlowMarginalProb_1_min, hj_ex0 0 z₁, hj_ex0 1 z₁, minFlowProb_eyTwo,
        minFlowProb_eyTwo, h2_0, h2_1]
      positivity
    have hS1_2 : S 1 (yPrefix2 y₁ (eyTwo ε hε0 hε_lt)) = 1 := by
      rw [hrat1 y₁ (eyTwo ε hε0 hε_lt) hm2, orderFlowMarginalProb_1_min, hj_ex0 0 z₁,
        hj_ex0 1 z₁, minFlowProb_eyTwo, minFlowProb_eyTwo, h2_0, h2_1]
      exact div_add_self_right (by positivity) (by ring)
    rw [period2BuyPayoffMin_eq, minimalist_v0]
    change ε * (1 - S 1 (yPrefix2 y₁ (eyZero ε hε0 hε_lt))) +
      (1 - 2 * ε) * (1 - S 1 (yPrefix2 y₁ (eyOne ε hε0 hε_lt))) +
      ε * (1 - S 1 (yPrefix2 y₁ (eyTwo ε hε0 hε_lt))) = _
    rw [hS1_0, hS1_1, hS1_2]
    have h1e : 1 - ε ≠ 0 := by linarith
    field_simp
    ring
  have hval_ex0 : period1BestValMin S 0 ex0 = 2 * ε * (1 - 2 * ε) / (1 - ε) := by
    rw [period1BestValMin_eq, coe_ex0, h2_payoff ezNeg, h2_payoff ezZero, h2_payoff ezPos]
    have hpos : 0 ≤ 2 * ε * (1 - 2 * ε) / (1 - ε) := by
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε0.le) h12.le) (by linarith)
    rw [max_eq_left hpos]
    ring
  have hval_ex1 : (1 - ε) / 2 ≤ period1BestValMin S 0 ex1 := by
    rw [period1BestValMin_eq, minimalist_v0, coe_ex1, addEY_ex1_ezNeg, addEY_ex1_ezZero,
      addEY_ex1_ezPos, hS0_eyZero, hS0_eyOne]
    have hS0_2_le : S 0 (yPrefix1 (eyTwo ε hε0 hε_lt)) ≤ 1 :=
      (minPricing_mem_Icc hS 0 (yPrefix1 (eyTwo ε hε0 hε_lt))).2
    have hm1 : 0 ≤ max (period2BuyPayoffMin S 0 ex1 ezNeg) 0 := le_max_right _ _
    have hm2 : 0 ≤ max (period2BuyPayoffMin S 0 ex1 ezZero) 0 := le_max_right _ _
    have hm3 : 0 ≤ max (period2BuyPayoffMin S 0 ex1 ezPos) 0 := le_max_right _ _
    have ht3 : 0 ≤ ε * ((1 - S 0 (yPrefix1 (eyTwo ε hε0 hε_lt))) * 1 +
        max (period2BuyPayoffMin S 0 ex1 ezPos) 0) :=
      mul_nonneg hε0.le (add_nonneg (mul_nonneg (sub_nonneg.2 hS0_2_le) zero_le_one) hm3)
    nlinarith
  have hopt_le := hopt0.1 (by linarith [h00])
  have h1e : 0 < 1 - ε := by linarith
  have hdiff : (1 - ε) / 2 - 2 * ε * (1 - 2 * ε) / (1 - ε) =
      (1 - 3 * ε) ^ 2 / (2 * (1 - ε)) := by
    have h1e' : 1 - ε ≠ 0 := h1e.ne'
    field_simp
    ring
  have h13 : 0 < (1 - 3 * ε) ^ 2 := pow_pos (by linarith) 2
  have hdiff_pos : 0 < (1 - ε) / 2 - 2 * ε * (1 - 2 * ε) / (1 - ε) := by
    rw [hdiff]
    exact div_pos h13 (by linarith)
  linarith

private lemma pure_case1_period1_probs {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2}
    {ξ : BehaviourStrategySpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    {S : PricingSpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    (heq : (minimalistTwoPeriodGame ε hε0 hε_lt).IsKyleEquilibrium ξ S)
    (h01 : ξ (minNode1 ε hε0 hε_lt 0) ex1 = 1) :
    ξ (minNode1 ε hε0 hε_lt 0) ex0 = 0 ∧
    ξ (minNode1 ε hε0 hε_lt 1) ex1 = 0 ∧
    ξ (minNode1 ε hε0 hε_lt 1) ex0 = 1 := by
  have hξ := (isKyleEquilibrium_iff.1 heq).1
  obtain ⟨h11, h10⟩ := kyleEquilibrium_state1_period1 heq
  exact ⟨by linarith [minXi_prob_add hξ (minNode1 ε hε0 hε_lt 0)], h11, h10⟩

private lemma pure_case1_eyZero_prices {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2}
    {ξ : BehaviourStrategySpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    {S : PricingSpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    (hpure : (minimalistTwoPeriodGame ε hε0 hε_lt).IsPureStrategy ξ)
    (heq : (minimalistTwoPeriodGame ε hε0 hε_lt).IsKyleEquilibrium ξ S)
    (h01 : ξ (minNode1 ε hε0 hε_lt 0) ex1 = 1) :
    S 1 (yPrefix2 (eyZero ε hε0 hε_lt) (eyZero ε hε0 hε_lt)) =
      ε ^ 2 / ((1 - 2 * ε) ^ 2 + ε ^ 2) ∧
    S 1 (yPrefix2 (eyZero ε hε0 hε_lt) (eyOne ε hε0 hε_lt)) = 1 / 2 ∧
    S 1 (yPrefix2 (eyZero ε hε0 hε_lt) (eyTwo ε hε0 hε_lt)) = 1 := by
  obtain ⟨h00, h11, h10⟩ := pure_case1_period1_probs heq h01
  rcases isKyleEquilibrium_iff.1 heq with ⟨hξ, hS, hopt, hrat⟩
  have h01_bits := (isPureStrategy_iff_zero_or_one.1 hpure).2
  have hrat1 := (isRationalPricing_min_iff.1 hrat).2.2.2
  have hopt0 := (optimal_min_iff hξ).1 hopt 0
  have hopt1 := (optimal_min_iff hξ).1 hopt 1
  have h12 : 0 < 1 - 2 * ε := by linarith
  have h1e : 0 < 1 - ε := by linarith
  have h2_1_eyZero : ξ (minNode2 ε hε0 hε_lt 1 ex0 ezZero) ex1 = 0 := by
    by_contra hne
    have hex1_1 : ξ (minNode2 ε hε0 hε_lt 1 ex0 ezZero) ex1 = 1 :=
      (h01_bits _ ex1).resolve_left hne
    have hex0_1 : ξ (minNode2 ε hε0 hε_lt 1 ex0 ezZero) ex0 = 0 := by
      linarith [minXi_prob_add hξ (minNode2 ε hε0 hε_lt 1 ex0 ezZero)]
    have hge : 0 ≤ period2BuyPayoffMin S 1 ex0 ezZero := by
      by_contra hlt
      push Not at hlt
      have hz := (hopt1.2.2 ex0 ezZero (by linarith [h10])).2 hlt
      linarith
    obtain ⟨hS1_0, _, hS1_2⟩ := period2BuyPayoffMin_state1_eq_zero_of_nonneg hS ex0 ezZero hge
    rw [addEY_ex0_ezZero] at hS1_0 hS1_2
    have hm2 : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 (eyZero ε hε0 hε_lt) (eyTwo ε hε0 hε_lt)) := by
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyZero, h00, h01, h10, h11,
        minFlowProb_eyTwo, hex1_1, zero_mul, zero_add, add_zero, one_mul]
      have hnn := minXi_nonneg hξ (minNode2 ε hε0 hε_lt 0 ex1 ezNeg) ex1
      have hterm1 : 0 ≤ (1 / 2 : ℝ) * (ε * (ξ (minNode2 ε hε0 hε_lt 0 ex1 ezNeg) ex1 * ε)) := by
        positivity
      have hterm2 : 0 < (1 / 2 : ℝ) * ((1 - 2 * ε) * ε) := by positivity
      linarith
    have hr2 := hrat1 (eyZero ε hε0 hε_lt) (eyTwo ε hε0 hε_lt) hm2
    rw [hS1_2, eq_comm, div_eq_zero_iff] at hr2
    have hj0_eq := hr2.resolve_right hm2.ne'
    simp only [orderFlowJointProb_1_eyZero, h00, h01, minFlowProb_eyTwo, zero_mul, zero_add,
      one_mul] at hj0_eq
    have h2_0_ex1 : ξ (minNode2 ε hε0 hε_lt 0 ex1 ezNeg) ex1 = 0 := by
      rcases mul_eq_zero.1 hj0_eq with hhalf | hmul
      · norm_num at hhalf
      · exact (mul_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hε0.ne')).resolve_right hε0.ne'
    have h2_0_ex0 : ξ (minNode2 ε hε0 hε_lt 0 ex1 ezNeg) ex0 = 1 := by
      linarith [minXi_prob_add hξ (minNode2 ε hε0 hε_lt 0 ex1 ezNeg)]
    have hm0 : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 (eyZero ε hε0 hε_lt) (eyZero ε hε0 hε_lt)) := by
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyZero, h00, h01, h10, h11,
        minFlowProb_eyZero, h2_0_ex0, h2_0_ex1, hex0_1, hex1_1, zero_mul, zero_add, add_zero,
        one_mul]
      positivity
    have hr0 := hrat1 (eyZero ε hε0 hε_lt) (eyZero ε hε0 hε_lt) hm0
    rw [hS1_0, eq_comm, div_eq_zero_iff] at hr0
    have hnum := hr0.resolve_right hm0.ne'
    simp only [orderFlowJointProb_1_eyZero, h00, h01, minFlowProb_eyZero, h2_0_ex0, h2_0_ex1,
      zero_mul, zero_add, add_zero, one_mul] at hnum
    have hpos : 0 < (1 / 2 : ℝ) * (ε * (1 - 2 * ε)) := by positivity
    linarith
  have h2_1_eyZero_ex0 : ξ (minNode2 ε hε0 hε_lt 1 ex0 ezZero) ex0 = 1 := by
    linarith [minXi_prob_add hξ (minNode2 ε hε0 hε_lt 1 ex0 ezZero)]
  have h2_0_eyZero : ξ (minNode2 ε hε0 hε_lt 0 ex1 ezNeg) ex1 = 1 := by
    by_contra hne
    have hex1_0 : ξ (minNode2 ε hε0 hε_lt 0 ex1 ezNeg) ex1 = 0 :=
      (h01_bits _ ex1).resolve_right hne
    have hex0_0 : ξ (minNode2 ε hε0 hε_lt 0 ex1 ezNeg) ex0 = 1 := by
      linarith [minXi_prob_add hξ (minNode2 ε hε0 hε_lt 0 ex1 ezNeg)]
    have hm0 : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 (eyZero ε hε0 hε_lt) (eyZero ε hε0 hε_lt)) := by
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyZero, h00, h01, h10, h11,
        minFlowProb_eyZero, hex0_0, hex1_0, h2_1_eyZero_ex0, h2_1_eyZero, zero_mul, zero_add,
        add_zero, one_mul]
      positivity
    have hS1_0 : S 1 (yPrefix2 (eyZero ε hε0 hε_lt) (eyZero ε hε0 hε_lt)) = ε / (1 - ε) := by
      rw [hrat1 _ _ hm0]
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyZero, h00, h01, h10, h11,
        minFlowProb_eyZero, hex0_0, hex1_0, h2_1_eyZero_ex0, h2_1_eyZero, zero_mul, zero_add,
        add_zero, one_mul]
      have h1e' : 1 - ε ≠ 0 := h1e.ne'
      field_simp
      ring
    have hm1 : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 (eyZero ε hε0 hε_lt) (eyOne ε hε0 hε_lt)) := by
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyZero, h00, h01, h10, h11,
        minFlowProb_eyOne, hex0_0, hex1_0, h2_1_eyZero_ex0, h2_1_eyZero, zero_mul, zero_add,
        add_zero, one_mul]
      positivity
    have hS1_1 : S 1 (yPrefix2 (eyZero ε hε0 hε_lt) (eyOne ε hε0 hε_lt)) = ε / (1 - ε) := by
      rw [hrat1 _ _ hm1]
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyZero, h00, h01, h10, h11,
        minFlowProb_eyOne, hex0_0, hex1_0, h2_1_eyZero_ex0, h2_1_eyZero, zero_mul, zero_add,
        add_zero, one_mul]
      have h1e' : 1 - ε ≠ 0 := h1e.ne'
      field_simp
      ring
    have hS1_2_le : S 1 (yPrefix2 (eyZero ε hε0 hε_lt) (eyTwo ε hε0 hε_lt)) ≤ 1 :=
      (minPricing_mem_Icc hS 1 _).2
    have hpay_pos : 0 < period2BuyPayoffMin S 0 ex1 ezNeg := by
      rw [period2BuyPayoffMin_eq, minimalist_v0, addEY_ex1_ezNeg, hS1_0, hS1_1]
      have h1e' : 1 - ε ≠ 0 := h1e.ne'
      have hsub : ε * (1 - ε / (1 - ε)) + (1 - 2 * ε) * (1 - ε / (1 - ε)) = 1 - 2 * ε := by
        field_simp
        ring
      have hterm2 : 0 ≤ ε * (1 - S 1 (yPrefix2 (eyZero ε hε0 hε_lt) (eyTwo ε hε0 hε_lt))) :=
        mul_nonneg hε0.le (sub_nonneg.2 hS1_2_le)
      linarith
    exact hne ((hopt0.2.2 ex1 ezNeg (by linarith [h01])).1 hpay_pos)
  have h2_0_eyZero_ex0 : ξ (minNode2 ε hε0 hε_lt 0 ex1 ezNeg) ex0 = 0 := by
    linarith [minXi_prob_add hξ (minNode2 ε hε0 hε_lt 0 ex1 ezNeg)]
  refine ⟨?_, ?_, ?_⟩
  · have hm : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 (eyZero ε hε0 hε_lt) (eyZero ε hε0 hε_lt)) := by
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyZero, h00, h01, h10, h11,
        minFlowProb_eyZero, h2_0_eyZero_ex0, h2_0_eyZero, h2_1_eyZero_ex0, h2_1_eyZero,
        zero_mul, zero_add, add_zero, one_mul]
      positivity
    rw [hrat1 _ _ hm]
    simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyZero, h00, h01, h10, h11,
      minFlowProb_eyZero, h2_0_eyZero_ex0, h2_0_eyZero, h2_1_eyZero_ex0, h2_1_eyZero,
      zero_mul, zero_add, add_zero, one_mul]
    have hd : (1 - 2 * ε) ^ 2 + ε ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  · have hm : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 (eyZero ε hε0 hε_lt) (eyOne ε hε0 hε_lt)) := by
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyZero, h00, h01, h10, h11,
        minFlowProb_eyOne, h2_0_eyZero_ex0, h2_0_eyZero, h2_1_eyZero_ex0, h2_1_eyZero,
        zero_mul, zero_add, add_zero, one_mul]
      positivity
    rw [hrat1 _ _ hm]
    simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyZero, h00, h01, h10, h11,
      minFlowProb_eyOne, h2_0_eyZero_ex0, h2_0_eyZero, h2_1_eyZero_ex0, h2_1_eyZero,
      zero_mul, zero_add, add_zero, one_mul]
    field_simp
    ring
  · have hm : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 (eyZero ε hε0 hε_lt) (eyTwo ε hε0 hε_lt)) := by
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyZero, h00, h01, h10, h11,
        minFlowProb_eyTwo, h2_0_eyZero, h2_1_eyZero, zero_mul, zero_add, add_zero, one_mul]
      positivity
    rw [hrat1 _ _ hm]
    simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyZero, h00, h01, h10, h11,
      minFlowProb_eyTwo, h2_0_eyZero, h2_1_eyZero, zero_mul, zero_add, add_zero, one_mul]
    exact div_add_self_right (by positivity) (by ring)

private lemma pure_case1_eyOne_prices {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2}
    {ξ : BehaviourStrategySpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    {S : PricingSpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    (hpure : (minimalistTwoPeriodGame ε hε0 hε_lt).IsPureStrategy ξ)
    (heq : (minimalistTwoPeriodGame ε hε0 hε_lt).IsKyleEquilibrium ξ S)
    (h01 : ξ (minNode1 ε hε0 hε_lt 0) ex1 = 1) :
    S 1 (yPrefix2 (eyOne ε hε0 hε_lt) (eyZero ε hε0 hε_lt)) = 1 / 2 ∧
    S 1 (yPrefix2 (eyOne ε hε0 hε_lt) (eyOne ε hε0 hε_lt)) =
      (1 - 2 * ε) ^ 2 / ((1 - 2 * ε) ^ 2 + ε ^ 2) ∧
    S 1 (yPrefix2 (eyOne ε hε0 hε_lt) (eyTwo ε hε0 hε_lt)) = 1 := by
  obtain ⟨h00, h11, h10⟩ := pure_case1_period1_probs heq h01
  rcases isKyleEquilibrium_iff.1 heq with ⟨hξ, hS, hopt, hrat⟩
  have h01_bits := (isPureStrategy_iff_zero_or_one.1 hpure).2
  have hrat1 := (isRationalPricing_min_iff.1 hrat).2.2.2
  have hopt0 := (optimal_min_iff hξ).1 hopt 0
  have hopt1 := (optimal_min_iff hξ).1 hopt 1
  have h12 : 0 < 1 - 2 * ε := by linarith
  have h1e : 0 < 1 - ε := by linarith
  have h2_1_eyOne : ξ (minNode2 ε hε0 hε_lt 1 ex0 ezPos) ex1 = 0 := by
    by_contra hne
    have hex1_1 : ξ (minNode2 ε hε0 hε_lt 1 ex0 ezPos) ex1 = 1 :=
      (h01_bits _ ex1).resolve_left hne
    have hex0_1 : ξ (minNode2 ε hε0 hε_lt 1 ex0 ezPos) ex0 = 0 := by
      linarith [minXi_prob_add hξ (minNode2 ε hε0 hε_lt 1 ex0 ezPos)]
    have hge : 0 ≤ period2BuyPayoffMin S 1 ex0 ezPos := by
      by_contra hlt
      push Not at hlt
      have hz := (hopt1.2.2 ex0 ezPos (by linarith [h10])).2 hlt
      linarith
    obtain ⟨hS1_0, _, hS1_2⟩ := period2BuyPayoffMin_state1_eq_zero_of_nonneg hS ex0 ezPos hge
    rw [addEY_ex0_ezPos] at hS1_0 hS1_2
    have hm2 : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 (eyOne ε hε0 hε_lt) (eyTwo ε hε0 hε_lt)) := by
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyOne, h00, h01, h10, h11,
        minFlowProb_eyTwo, hex1_1, zero_mul, zero_add, add_zero, one_mul]
      have hnn := minXi_nonneg hξ (minNode2 ε hε0 hε_lt 0 ex1 ezZero) ex1
      have hterm1 : 0 ≤ (1 / 2 : ℝ) *
          ((1 - 2 * ε) * (ξ (minNode2 ε hε0 hε_lt 0 ex1 ezZero) ex1 * ε)) := by
        positivity
      have hterm2 : 0 < (1 / 2 : ℝ) * (ε * ε) := by positivity
      linarith
    have hr2 := hrat1 (eyOne ε hε0 hε_lt) (eyTwo ε hε0 hε_lt) hm2
    rw [hS1_2, eq_comm, div_eq_zero_iff] at hr2
    have hj0_eq := hr2.resolve_right hm2.ne'
    simp only [orderFlowJointProb_1_eyOne, h00, h01, minFlowProb_eyTwo, zero_mul, zero_add,
      one_mul] at hj0_eq
    have h2_0_ex1 : ξ (minNode2 ε hε0 hε_lt 0 ex1 ezZero) ex1 = 0 := by
      rcases mul_eq_zero.1 hj0_eq with hhalf | hmul
      · norm_num at hhalf
      · exact (mul_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left h12.ne')).resolve_right hε0.ne'
    have h2_0_ex0 : ξ (minNode2 ε hε0 hε_lt 0 ex1 ezZero) ex0 = 1 := by
      linarith [minXi_prob_add hξ (minNode2 ε hε0 hε_lt 0 ex1 ezZero)]
    have hm0 : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 (eyOne ε hε0 hε_lt) (eyZero ε hε0 hε_lt)) := by
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyOne, h00, h01, h10, h11,
        minFlowProb_eyZero, h2_0_ex0, h2_0_ex1, hex0_1, hex1_1, zero_mul, zero_add, add_zero,
        one_mul]
      positivity
    have hr0 := hrat1 (eyOne ε hε0 hε_lt) (eyZero ε hε0 hε_lt) hm0
    rw [hS1_0, eq_comm, div_eq_zero_iff] at hr0
    have hnum := hr0.resolve_right hm0.ne'
    simp only [orderFlowJointProb_1_eyOne, h00, h01, minFlowProb_eyZero, h2_0_ex0, h2_0_ex1,
      zero_mul, zero_add, add_zero, one_mul] at hnum
    have hpos : 0 < (1 / 2 : ℝ) * ((1 - 2 * ε) * (1 - 2 * ε)) := by positivity
    linarith
  have h2_1_eyOne_ex0 : ξ (minNode2 ε hε0 hε_lt 1 ex0 ezPos) ex0 = 1 := by
    linarith [minXi_prob_add hξ (minNode2 ε hε0 hε_lt 1 ex0 ezPos)]
  have h2_0_eyOne : ξ (minNode2 ε hε0 hε_lt 0 ex1 ezZero) ex1 = 1 := by
    by_contra hne
    have hex1_0 : ξ (minNode2 ε hε0 hε_lt 0 ex1 ezZero) ex1 = 0 :=
      (h01_bits _ ex1).resolve_right hne
    have hex0_0 : ξ (minNode2 ε hε0 hε_lt 0 ex1 ezZero) ex0 = 1 := by
      linarith [minXi_prob_add hξ (minNode2 ε hε0 hε_lt 0 ex1 ezZero)]
    have hm0 : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 (eyOne ε hε0 hε_lt) (eyZero ε hε0 hε_lt)) := by
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyOne, h00, h01, h10, h11,
        minFlowProb_eyZero, hex0_0, hex1_0, h2_1_eyOne_ex0, h2_1_eyOne, zero_mul, zero_add,
        add_zero, one_mul]
      positivity
    have hS1_0 : S 1 (yPrefix2 (eyOne ε hε0 hε_lt) (eyZero ε hε0 hε_lt)) =
        (1 - 2 * ε) / (1 - ε) := by
      rw [hrat1 _ _ hm0]
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyOne, h00, h01, h10, h11,
        minFlowProb_eyZero, hex0_0, hex1_0, h2_1_eyOne_ex0, h2_1_eyOne, zero_mul, zero_add,
        add_zero, one_mul]
      have h1e' : 1 - ε ≠ 0 := h1e.ne'
      field_simp
      ring
    have hm1 : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 (eyOne ε hε0 hε_lt) (eyOne ε hε0 hε_lt)) := by
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyOne, h00, h01, h10, h11,
        minFlowProb_eyOne, hex0_0, hex1_0, h2_1_eyOne_ex0, h2_1_eyOne, zero_mul, zero_add,
        add_zero, one_mul]
      positivity
    have hS1_1 : S 1 (yPrefix2 (eyOne ε hε0 hε_lt) (eyOne ε hε0 hε_lt)) =
        (1 - 2 * ε) / (1 - ε) := by
      rw [hrat1 _ _ hm1]
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyOne, h00, h01, h10, h11,
        minFlowProb_eyOne, hex0_0, hex1_0, h2_1_eyOne_ex0, h2_1_eyOne, zero_mul, zero_add,
        add_zero, one_mul]
      have h1e' : 1 - ε ≠ 0 := h1e.ne'
      field_simp
      ring
    have hS1_2_le : S 1 (yPrefix2 (eyOne ε hε0 hε_lt) (eyTwo ε hε0 hε_lt)) ≤ 1 :=
      (minPricing_mem_Icc hS 1 _).2
    have hpay_pos : 0 < period2BuyPayoffMin S 0 ex1 ezZero := by
      rw [period2BuyPayoffMin_eq, minimalist_v0, addEY_ex1_ezZero, hS1_0, hS1_1]
      have h1e' : 1 - ε ≠ 0 := h1e.ne'
      have hsub : ε * (1 - (1 - 2 * ε) / (1 - ε)) +
          (1 - 2 * ε) * (1 - (1 - 2 * ε) / (1 - ε)) = ε := by
        field_simp
        ring
      have hterm2 : 0 ≤ ε * (1 - S 1 (yPrefix2 (eyOne ε hε0 hε_lt) (eyTwo ε hε0 hε_lt))) :=
        mul_nonneg hε0.le (sub_nonneg.2 hS1_2_le)
      linarith
    exact hne ((hopt0.2.2 ex1 ezZero (by linarith [h01])).1 hpay_pos)
  have h2_0_eyOne_ex0 : ξ (minNode2 ε hε0 hε_lt 0 ex1 ezZero) ex0 = 0 := by
    linarith [minXi_prob_add hξ (minNode2 ε hε0 hε_lt 0 ex1 ezZero)]
  refine ⟨?_, ?_, ?_⟩
  · have hm : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 (eyOne ε hε0 hε_lt) (eyZero ε hε0 hε_lt)) := by
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyOne, h00, h01, h10, h11,
        minFlowProb_eyZero, h2_0_eyOne_ex0, h2_0_eyOne, h2_1_eyOne_ex0, h2_1_eyOne,
        zero_mul, zero_add, add_zero, one_mul]
      positivity
    rw [hrat1 _ _ hm]
    simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyOne, h00, h01, h10, h11,
      minFlowProb_eyZero, h2_0_eyOne_ex0, h2_0_eyOne, h2_1_eyOne_ex0, h2_1_eyOne,
      zero_mul, zero_add, add_zero, one_mul]
    field_simp
    ring
  · have hm : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 (eyOne ε hε0 hε_lt) (eyOne ε hε0 hε_lt)) := by
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyOne, h00, h01, h10, h11,
        minFlowProb_eyOne, h2_0_eyOne_ex0, h2_0_eyOne, h2_1_eyOne_ex0, h2_1_eyOne,
        zero_mul, zero_add, add_zero, one_mul]
      positivity
    rw [hrat1 _ _ hm]
    simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyOne, h00, h01, h10, h11,
      minFlowProb_eyOne, h2_0_eyOne_ex0, h2_0_eyOne, h2_1_eyOne_ex0, h2_1_eyOne,
      zero_mul, zero_add, add_zero, one_mul]
    have hd : (1 - 2 * ε) ^ 2 + ε ^ 2 ≠ 0 := by positivity
    field_simp
  · have hm : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 (eyOne ε hε0 hε_lt) (eyTwo ε hε0 hε_lt)) := by
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyOne, h00, h01, h10, h11,
        minFlowProb_eyTwo, h2_0_eyOne, h2_1_eyOne, zero_mul, zero_add, add_zero, one_mul]
      positivity
    rw [hrat1 _ _ hm]
    simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyOne, h00, h01, h10, h11,
      minFlowProb_eyTwo, h2_0_eyOne, h2_1_eyOne, zero_mul, zero_add, add_zero, one_mul]
    exact div_add_self_right (by positivity) (by ring)

private lemma pure_case1_pay_eyNeg {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2}
    {ξ : BehaviourStrategySpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    {S : PricingSpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    (hpure : (minimalistTwoPeriodGame ε hε0 hε_lt).IsPureStrategy ξ)
    (heq : (minimalistTwoPeriodGame ε hε0 hε_lt).IsKyleEquilibrium ξ S)
    (h01 : ξ (minNode1 ε hε0 hε_lt 0) ex1 = 1) :
    1 - ε ≤ period2BuyPayoffMin S 0 ex0 ezNeg := by
  obtain ⟨h00, _, h10⟩ := pure_case1_period1_probs heq h01
  rcases isKyleEquilibrium_iff.1 heq with ⟨hξ, hS, hopt, hrat⟩
  have h01_bits := (isPureStrategy_iff_zero_or_one.1 hpure).2
  have hrat1 := (isRationalPricing_min_iff.1 hrat).2.2.2
  have hopt1 := (optimal_min_iff hξ).1 hopt 1
  have h12 : 0 < 1 - 2 * ε := by linarith
  rcases h01_bits (minNode2 ε hε0 hε_lt 1 ex0 ezNeg) ex1 with h2_1_0 | h2_1_1
  · have h2_1_0' : ξ (minNode2 ε hε0 hε_lt 1 ex0 ezNeg) ex0 = 1 := by
      linarith [minXi_prob_add hξ (minNode2 ε hε0 hε_lt 1 ex0 ezNeg)]
    have hm0 : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 (eyNeg ε hε0 hε_lt) (eyZero ε hε0 hε_lt)) := by
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyNeg, h00, h10,
        minFlowProb_eyZero, h2_1_0', h2_1_0, zero_mul, add_zero, one_mul]
      positivity
    have hS1_0 : S 1 (yPrefix2 (eyNeg ε hε0 hε_lt) (eyZero ε hε0 hε_lt)) = 0 := by
      rw [hrat1 _ _ hm0, orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyNeg ξ 0, h00]
      exact zero_div_add (by ring)
    have hm1 : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 (eyNeg ε hε0 hε_lt) (eyOne ε hε0 hε_lt)) := by
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyNeg, h00, h10,
        minFlowProb_eyOne, h2_1_0', h2_1_0, zero_mul, add_zero, one_mul]
      positivity
    have hS1_1 : S 1 (yPrefix2 (eyNeg ε hε0 hε_lt) (eyOne ε hε0 hε_lt)) = 0 := by
      rw [hrat1 _ _ hm1, orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyNeg ξ 0, h00]
      exact zero_div_add (by ring)
    have hS1_2_le : S 1 (yPrefix2 (eyNeg ε hε0 hε_lt) (eyTwo ε hε0 hε_lt)) ≤ 1 :=
      (minPricing_mem_Icc hS 1 _).2
    rw [period2BuyPayoffMin_eq, minimalist_v0, addEY_ex0_ezNeg, hS1_0, hS1_1]
    have hterm2 : 0 ≤ ε * (1 - S 1 (yPrefix2 (eyNeg ε hε0 hε_lt) (eyTwo ε hε0 hε_lt))) :=
      mul_nonneg hε0.le (sub_nonneg.2 hS1_2_le)
    linarith
  · have hge : 0 ≤ period2BuyPayoffMin S 1 ex0 ezNeg := by
      by_contra hlt
      push Not at hlt
      have hz := (hopt1.2.2 ex0 ezNeg (by linarith [h10])).2 hlt
      linarith
    obtain ⟨hS1_0, hS1_1, hS1_2⟩ :=
      period2BuyPayoffMin_state1_eq_zero_of_nonneg hS ex0 ezNeg hge
    rw [addEY_ex0_ezNeg] at hS1_0 hS1_1 hS1_2
    rw [period2BuyPayoffMin_eq, minimalist_v0, addEY_ex0_ezNeg, hS1_0, hS1_1, hS1_2]
    linarith

private lemma pure_case1_pay_eyTwo {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2}
    {ξ : BehaviourStrategySpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    {S : PricingSpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    (hpure : (minimalistTwoPeriodGame ε hε0 hε_lt).IsPureStrategy ξ)
    (heq : (minimalistTwoPeriodGame ε hε0 hε_lt).IsKyleEquilibrium ξ S)
    (h01 : ξ (minNode1 ε hε0 hε_lt 0) ex1 = 1) :
    period2BuyPayoffMin S 0 ex1 ezPos = 0 := by
  obtain ⟨_, h11, _⟩ := pure_case1_period1_probs heq h01
  rcases isKyleEquilibrium_iff.1 heq with ⟨hξ, hS, hopt, hrat⟩
  have h01_bits := (isPureStrategy_iff_zero_or_one.1 hpure).2
  have hrat1 := (isRationalPricing_min_iff.1 hrat).2.2.2
  have hopt0 := (optimal_min_iff hξ).1 hopt 0
  have h12 : 0 < 1 - 2 * ε := by linarith
  rcases h01_bits (minNode2 ε hε0 hε_lt 0 ex1 ezPos) ex1 with h2_0_0 | h2_0_1
  · have h2_0_0' : ξ (minNode2 ε hε0 hε_lt 0 ex1 ezPos) ex0 = 1 := by
      linarith [minXi_prob_add hξ (minNode2 ε hε0 hε_lt 0 ex1 ezPos)]
    have hm0 : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 (eyTwo ε hε0 hε_lt) (eyZero ε hε0 hε_lt)) := by
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyTwo, h01, h11,
        minFlowProb_eyZero, h2_0_0', h2_0_0, zero_mul, add_zero, one_mul]
      positivity
    have hS1_0 : S 1 (yPrefix2 (eyTwo ε hε0 hε_lt) (eyZero ε hε0 hε_lt)) = 1 := by
      rw [hrat1 _ _ hm0]
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyTwo, h01, h11,
        minFlowProb_eyZero, h2_0_0', h2_0_0, zero_mul, add_zero, one_mul]
      exact div_add_self_right (by positivity) (by ring)
    have hm1 : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 (eyTwo ε hε0 hε_lt) (eyOne ε hε0 hε_lt)) := by
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyTwo, h01, h11,
        minFlowProb_eyOne, h2_0_0', h2_0_0, zero_mul, add_zero, one_mul]
      positivity
    have hS1_1 : S 1 (yPrefix2 (eyTwo ε hε0 hε_lt) (eyOne ε hε0 hε_lt)) = 1 := by
      rw [hrat1 _ _ hm1]
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyTwo, h01, h11,
        minFlowProb_eyOne, h2_0_0', h2_0_0, zero_mul, add_zero, one_mul]
      exact div_add_self_right (by positivity) (by ring)
    have hS1_2_le : S 1 (yPrefix2 (eyTwo ε hε0 hε_lt) (eyTwo ε hε0 hε_lt)) ≤ 1 :=
      (minPricing_mem_Icc hS 1 _).2
    have hge : 0 ≤ period2BuyPayoffMin S 0 ex1 ezPos := by
      rw [period2BuyPayoffMin_eq, minimalist_v0, addEY_ex1_ezPos, hS1_0, hS1_1]
      have hterm2 : 0 ≤ ε * (1 - S 1 (yPrefix2 (eyTwo ε hε0 hε_lt) (eyTwo ε hε0 hε_lt))) :=
        mul_nonneg hε0.le (sub_nonneg.2 hS1_2_le)
      linarith
    have hle : period2BuyPayoffMin S 0 ex1 ezPos ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have h1 := (hopt0.2.2 ex1 ezPos (by linarith [h01])).1 hgt
      linarith
    linarith
  · have h2_0_1' : ξ (minNode2 ε hε0 hε_lt 0 ex1 ezPos) ex0 = 0 := by
      linarith [minXi_prob_add hξ (minNode2 ε hε0 hε_lt 0 ex1 ezPos)]
    have hm0 : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 (eyTwo ε hε0 hε_lt) (eyZero ε hε0 hε_lt)) := by
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyTwo, h01, h11,
        minFlowProb_eyZero, h2_0_1', h2_0_1, zero_mul, zero_add, one_mul]
      positivity
    have hS1_0 : S 1 (yPrefix2 (eyTwo ε hε0 hε_lt) (eyZero ε hε0 hε_lt)) = 1 := by
      rw [hrat1 _ _ hm0]
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyTwo, h01, h11,
        minFlowProb_eyZero, h2_0_1', h2_0_1, zero_mul, zero_add, one_mul]
      exact div_add_self_right (by positivity) (by ring)
    have hm1 : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 (eyTwo ε hε0 hε_lt) (eyOne ε hε0 hε_lt)) := by
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyTwo, h01, h11,
        minFlowProb_eyOne, h2_0_1', h2_0_1, zero_mul, zero_add, one_mul]
      positivity
    have hS1_1 : S 1 (yPrefix2 (eyTwo ε hε0 hε_lt) (eyOne ε hε0 hε_lt)) = 1 := by
      rw [hrat1 _ _ hm1]
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyTwo, h01, h11,
        minFlowProb_eyOne, h2_0_1', h2_0_1, zero_mul, zero_add, one_mul]
      exact div_add_self_right (by positivity) (by ring)
    have hm2 : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 1
        (yPrefix2 (eyTwo ε hε0 hε_lt) (eyTwo ε hε0 hε_lt)) := by
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyTwo, h01, h11,
        minFlowProb_eyTwo, h2_0_1, zero_mul, one_mul]
      positivity
    have hS1_2 : S 1 (yPrefix2 (eyTwo ε hε0 hε_lt) (eyTwo ε hε0 hε_lt)) = 1 := by
      rw [hrat1 _ _ hm2]
      simp only [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyTwo, h01, h11,
        minFlowProb_eyTwo, h2_0_1, zero_mul, one_mul]
      exact div_add_self_right (by positivity) (by ring)
    rw [period2BuyPayoffMin_eq, minimalist_v0, addEY_ex1_ezPos, hS1_0, hS1_1, hS1_2]
    ring

private lemma no_pure_equilibrium_case1 {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2}
    (hε_le : ε ≤ 3 / 16)
    {ξ : BehaviourStrategySpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    {S : PricingSpace (minimalistTwoPeriodGame ε hε0 hε_lt)}
    (hpure : (minimalistTwoPeriodGame ε hε0 hε_lt).IsPureStrategy ξ)
    (heq : (minimalistTwoPeriodGame ε hε0 hε_lt).IsKyleEquilibrium ξ S)
    (h01 : ξ (minNode1 ε hε0 hε_lt 0) ex1 = 1) : False := by
  obtain ⟨h00, h11, h10⟩ := pure_case1_period1_probs heq h01
  rcases isKyleEquilibrium_iff.1 heq with ⟨hξ, _, hopt, hrat⟩
  have hrat0 := (isRationalPricing_min_iff.1 hrat).2.2.1
  have hopt0 := (optimal_min_iff hξ).1 hopt 0
  have h12 : 0 < 1 - 2 * ε := by linarith
  have h1e : 0 < 1 - ε := by linarith
  have hS0_eyZero : S 0 (yPrefix1 (eyZero ε hε0 hε_lt)) = ε / (1 - ε) := by
    have hm : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 0
        (yPrefix1 (eyZero ε hε0 hε_lt)) := by
      rw [orderFlowMarginalProb_0_min, orderFlowJointProb_0_eyZero hξ 0,
        orderFlowJointProb_0_eyZero hξ 1, h00, h01, h10, h11]
      linarith
    rw [hrat0 _ hm, orderFlowMarginalProb_0_min, orderFlowJointProb_0_eyZero hξ 0,
      orderFlowJointProb_0_eyZero hξ 1, h00, h01, h10, h11]
    have h1e' : 1 - ε ≠ 0 := h1e.ne'
    field_simp
    ring
  have hS0_eyOne : S 0 (yPrefix1 (eyOne ε hε0 hε_lt)) = (1 - 2 * ε) / (1 - ε) := by
    have hm : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 0
        (yPrefix1 (eyOne ε hε0 hε_lt)) := by
      rw [orderFlowMarginalProb_0_min, orderFlowJointProb_0_eyOne hξ 0,
        orderFlowJointProb_0_eyOne hξ 1, h00, h01, h10, h11]
      linarith
    rw [hrat0 _ hm, orderFlowMarginalProb_0_min, orderFlowJointProb_0_eyOne hξ 0,
      orderFlowJointProb_0_eyOne hξ 1, h00, h01, h10, h11]
    have h1e' : 1 - ε ≠ 0 := h1e.ne'
    field_simp
    ring
  have hS0_eyTwo : S 0 (yPrefix1 (eyTwo ε hε0 hε_lt)) = 1 := by
    have hm : 0 < (minimalistTwoPeriodGame ε hε0 hε_lt).orderFlowMarginalProb ξ 0
        (yPrefix1 (eyTwo ε hε0 hε_lt)) := by
      rw [orderFlowMarginalProb_0_min, orderFlowJointProb_0_eyTwo hξ 0,
        orderFlowJointProb_0_eyTwo hξ 1, h01, h11]
      linarith
    rw [hrat0 _ hm, orderFlowMarginalProb_0_min, orderFlowJointProb_0_eyTwo hξ 0,
      orderFlowJointProb_0_eyTwo hξ 1, h01, h11]
    exact div_add_self_right (by linarith) (by ring)
  obtain ⟨hS1_eyZero_eyZero, hS1_eyZero_eyOne, hS1_eyZero_eyTwo⟩ :=
    pure_case1_eyZero_prices hpure heq h01
  obtain ⟨hS1_eyOne_eyZero, hS1_eyOne_eyOne, hS1_eyOne_eyTwo⟩ :=
    pure_case1_eyOne_prices hpure heq h01
  have hpay_eyNeg := pure_case1_pay_eyNeg hpure heq h01
  have hpay_eyTwo := pure_case1_pay_eyTwo hpure heq h01
  set D : ℝ := (1 - 2 * ε) ^ 2 + ε ^ 2
  have hD_pos : 0 < D := by positivity
  have hpay_eyZero_eq : ∀ x₁ z₁,
      (minimalistTwoPeriodGame ε hε0 hε_lt).addEY x₁ z₁ = eyZero ε hε0 hε_lt →
      period2BuyPayoffMin S 0 x₁ z₁ = ε * (1 - 2 * ε) ^ 2 / D + (1 - 2 * ε) / 2 := by
    intro x₁ z₁ hadd
    rw [period2BuyPayoffMin_eq, minimalist_v0, hadd, hS1_eyZero_eyZero, hS1_eyZero_eyOne,
      hS1_eyZero_eyTwo]
    have hD_ne : D ≠ 0 := hD_pos.ne'
    dsimp [D]
    field_simp
    ring
  have hpay_eyOne_eq : ∀ x₁ z₁,
      (minimalistTwoPeriodGame ε hε0 hε_lt).addEY x₁ z₁ = eyOne ε hε0 hε_lt →
      period2BuyPayoffMin S 0 x₁ z₁ = ε / 2 + (1 - 2 * ε) * ε ^ 2 / D := by
    intro x₁ z₁ hadd
    rw [period2BuyPayoffMin_eq, minimalist_v0, hadd, hS1_eyOne_eyZero, hS1_eyOne_eyOne,
      hS1_eyOne_eyTwo]
    have hD_ne : D ≠ 0 := hD_pos.ne'
    dsimp [D]
    field_simp
    ring
  have hpay0_pos : 0 < ε * (1 - 2 * ε) ^ 2 / D + (1 - 2 * ε) / 2 := by positivity
  have hpay1_pos : 0 < ε / 2 + (1 - 2 * ε) * ε ^ 2 / D := by positivity
  have hval_ex0 :
      ε * (1 - ε) + (1 - 2 * ε) * (ε * (1 - 2 * ε) ^ 2 / D + (1 - 2 * ε) / 2) +
        ε * (ε / 2 + (1 - 2 * ε) * ε ^ 2 / D) ≤
      period1BestValMin S 0 ex0 := by
    rw [period1BestValMin_eq, coe_ex0, hpay_eyZero_eq ex0 ezZero addEY_ex0_ezZero,
      hpay_eyOne_eq ex0 ezPos addEY_ex0_ezPos, max_eq_left hpay0_pos.le,
      max_eq_left hpay1_pos.le]
    have hmax_neg : 1 - ε ≤ max (period2BuyPayoffMin S 0 ex0 ezNeg) 0 :=
      le_trans hpay_eyNeg (le_max_left _ _)
    nlinarith
  have hval_ex1 :
      period1BestValMin S 0 ex1 =
        ε * ((1 - ε / (1 - ε)) + (ε * (1 - 2 * ε) ^ 2 / D + (1 - 2 * ε) / 2)) +
        (1 - 2 * ε) * ((1 - (1 - 2 * ε) / (1 - ε)) + (ε / 2 + (1 - 2 * ε) * ε ^ 2 / D)) +
        ε * ((1 - 1) + 0) := by
    rw [period1BestValMin_eq, minimalist_v0, coe_ex1, addEY_ex1_ezNeg, addEY_ex1_ezZero,
      addEY_ex1_ezPos, hS0_eyZero, hS0_eyOne, hS0_eyTwo,
      hpay_eyZero_eq ex1 ezNeg addEY_ex1_ezNeg,
      hpay_eyOne_eq ex1 ezZero addEY_ex1_ezZero,
      hpay_eyTwo, max_eq_left hpay0_pos.le, max_eq_left hpay1_pos.le, max_self]
    ring
  have halg :
      (ε * (1 - ε) + (1 - 2 * ε) * (ε * (1 - 2 * ε) ^ 2 / D + (1 - 2 * ε) / 2) +
        ε * (ε / 2 + (1 - 2 * ε) * ε ^ 2 / D)) -
      (ε * ((1 - ε / (1 - ε)) + (ε * (1 - 2 * ε) ^ 2 / D + (1 - 2 * ε) / 2)) +
        (1 - 2 * ε) * ((1 - (1 - 2 * ε) / (1 - ε)) + (ε / 2 + (1 - 2 * ε) * ε ^ 2 / D)) +
        ε * ((1 - 1) + 0)) =
      pureCase4Poly ε / (2 * (1 - ε) * D) := by
    have h1e' : 1 - ε ≠ 0 := h1e.ne'
    have hD_ne : D ≠ 0 := hD_pos.ne'
    rw [pureCase4Poly_def]
    dsimp [D]
    field_simp
    ring
  have hpoly_pos : 0 < pureCase4Poly ε / (2 * (1 - ε) * D) :=
    div_pos (pureCase4Poly_pos hε0.le hε_le) (by positivity)
  have hopt_le := hopt0.2.1 (by linarith [h01])
  linarith

/-- Non-existence of pure-strategy Kyle equilibria in `minimalistTwoPeriodGame` for all
`0 < ε ≤ 3 / 16` (Example `example:no_pure_equilibrium`). -/
theorem no_pure_equilibrium (ε : ℝ) (hε0 : 0 < ε) (hε_le : ε ≤ 3 / 16) :
    ¬ ∃ (ξ : BehaviourStrategySpace (minimalistTwoPeriodGame ε hε0 (by linarith)))
        (S : PricingSpace (minimalistTwoPeriodGame ε hε0 (by linarith))),
      (minimalistTwoPeriodGame ε hε0 (by linarith)).IsPureStrategy ξ ∧
      (minimalistTwoPeriodGame ε hε0 (by linarith)).IsKyleEquilibrium ξ S := by
  rintro ⟨ξ, S, hpure, heq⟩
  rcases (isPureStrategy_iff_zero_or_one.1 hpure).2 (minNode1 ε hε0 (by linarith) 0) ex1 with
    h0 | h1
  · exact no_pure_equilibrium_case0 hε_le hpure heq h0
  · exact no_pure_equilibrium_case1 hε_le hpure heq h1

end PureEquilibriumNonexistence

end MinimalistExamples

end Papers.arxiv_2312_00904
