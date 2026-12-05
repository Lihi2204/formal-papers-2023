module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ge Chen, Yongyuan Yu, "Convergence Analysis
   and Strategy Control of Evolutionary Games with Imitation Rule on Toroidal Grid: A Full
   Version", arXiv:2306.16628v1, https://arxiv.org/abs/2306.16628v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_16628/README.md.
-/

public import Papers.arxiv_2306_16628.Bridge

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Basic

/-!
# Greedy Defection Control, Coordinate Frames, and Two-Step Flip Primitives

This module formalizes the unified convergent payoff regime (`IsConvergentPayoff`), the disjoint
mixed-edge payoff condition (`DisjointEdgePayoffs`), the greedy defection control algorithm
(`greedyDefectionControl`), greedy-fixed configurations (`IsGreedyFixed`), toroidal coordinate
frames, and reusable two-step $F$-CEG flip and square reduction primitives (`HasTwoStepReduce`).

## Main declarations

* `Papers.arxiv_2306_16628.IsConvergentPayoff`, `Papers.arxiv_2306_16628.DisjointEdgePayoffs`,
  `Papers.arxiv_2306_16628.mixed_edge_payoff_ne_of_disjoint`: unified payoff inequalities and
  mixed-edge payoff disjointness.
* `Papers.arxiv_2306_16628.greedyDefectionControl`, `Papers.arxiv_2306_16628.IsGreedyFixed`,
  `Papers.arxiv_2306_16628.greedyFixed_exists_hold_control`,
  `Papers.arxiv_2306_16628.defect_coopCount_le_two_of_mixed_le`,
  `Papers.arxiv_2306_16628.lt_of_disjoint_edge`: greedy defection control and fixed-point API.
* `Papers.arxiv_2306_16628.HasTwoStepReduce`, `Papers.arxiv_2306_16628.twoStep_flip_single_lt`,
  `Papers.arxiv_2306_16628.twoStep_flip_single_eq`,
  `Papers.arxiv_2306_16628.twoStep_flip_single_three_hub`,
  `Papers.arxiv_2306_16628.twoStep_flip_pair_three_hub`,
  `Papers.arxiv_2306_16628.exists_toroidalGridIso_frame_zero_one`,
  `Papers.arxiv_2306_16628.twoStep_reduce_square`,
  `Papers.arxiv_2306_16628.twoStep_reduce_square_of_iso`: two-step flip and frame primitives.

## Source correspondence

* `main.tex` (`arXiv:2306.16628v1`):
  * Section III:
    `IsConvergentPayoff` and `DisjointEdgePayoffs`.
  * Section III.B: `greedyDefectionControl`,
    `IsGreedyFixed`, `greedyFixed_exists_hold_control`, and `HasTwoStepReduce`.
  * Section IV & Appendix A:
    fixed-strategy set `F` equivariance and square/hub two-step reduction primitives.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16628

open Finset Function
open scoped SimpleGraph

/-! ### 1. Unified Payoff Regime and Disjoint Edge Payoffs -/

section PayoffRegime

/-- Unified payoff inequality regime covering Prisoner's Dilemma and convergent Snowdrift games. -/
def IsConvergentPayoff (pm : PayoffMatrix) : Prop :=
  pm.p2 < pm.p1 ∧ pm.p4 < pm.p3 ∧ pm.p1 < pm.p3 ∧
    pm.p1 + pm.p2 < pm.p3 + pm.p4 ∧ 4 * pm.p2 < pm.p3 + 3 * pm.p4
/-- Definitional unfolding of `IsConvergentPayoff`. -/
theorem isConvergentPayoff_def (pm : PayoffMatrix) :
    IsConvergentPayoff pm ↔ pm.p2 < pm.p1 ∧ pm.p4 < pm.p3 ∧ pm.p1 < pm.p3 ∧
      pm.p1 + pm.p2 < pm.p3 + pm.p4 ∧ 4 * pm.p2 < pm.p3 + 3 * pm.p4 := Iff.rfl
/-- Characterization of `IsConvergentPayoff`. -/
@[simp, grind =] theorem isConvergentPayoff_iff (pm : PayoffMatrix) :
    IsConvergentPayoff pm ↔ pm.p2 < pm.p1 ∧ pm.p4 < pm.p3 ∧ pm.p1 < pm.p3 ∧
      pm.p1 + pm.p2 < pm.p3 + pm.p4 ∧ 4 * pm.p2 < pm.p3 + 3 * pm.p4 := Iff.rfl

/-- Disjointness between cooperator ($1, 2, 3$ cooperating neighbors) and defector ($1, 2$
cooperating neighbors) edge payoffs. -/
def DisjointEdgePayoffs (pm : PayoffMatrix) : Prop :=
  Disjoint ({pm.p1 + 3 * pm.p2, 2 * pm.p1 + 2 * pm.p2, 3 * pm.p1 + pm.p2} : Set ℝ)
    {pm.p3 + 3 * pm.p4, 2 * pm.p3 + 2 * pm.p4}
/-- Definitional unfolding of `DisjointEdgePayoffs`. -/
theorem disjointEdgePayoffs_def (pm : PayoffMatrix) :
    DisjointEdgePayoffs pm ↔
      Disjoint ({pm.p1 + 3 * pm.p2, 2 * pm.p1 + 2 * pm.p2, 3 * pm.p1 + pm.p2} : Set ℝ)
        {pm.p3 + 3 * pm.p4, 2 * pm.p3 + 2 * pm.p4} := Iff.rfl
/-- Characterization of `DisjointEdgePayoffs` as pairwise distinctness of edge payoffs. -/
@[simp, grind =] theorem disjointEdgePayoffs_iff (pm : PayoffMatrix) :
    DisjointEdgePayoffs pm ↔
      (pm.p1 + 3 * pm.p2 ≠ pm.p3 + 3 * pm.p4 ∧ pm.p1 + 3 * pm.p2 ≠ 2 * pm.p3 + 2 * pm.p4) ∧
      (2 * pm.p1 + 2 * pm.p2 ≠ pm.p3 + 3 * pm.p4 ∧ 2 * pm.p1 + 2 * pm.p2 ≠ 2 * pm.p3 + 2 * pm.p4) ∧
      (3 * pm.p1 + pm.p2 ≠ pm.p3 + 3 * pm.p4 ∧ 3 * pm.p1 + pm.p2 ≠ 2 * pm.p3 + 2 * pm.p4) := by
  rw [disjointEdgePayoffs_def, Set.disjoint_insert_left, Set.disjoint_insert_left,
    Set.disjoint_singleton_left]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]

/-- Under `DisjointEdgePayoffs`, $3 p_1 + p_2 \neq p_3 + 3 p_4$. -/
theorem three_coop_ne_one_coop {pm : PayoffMatrix} (h : DisjointEdgePayoffs pm) :
    3 * pm.p1 + pm.p2 ≠ pm.p3 + 3 * pm.p4 := (disjointEdgePayoffs_iff pm).mp h |>.2.2.1
/-- Under `DisjointEdgePayoffs`, $3 p_1 + p_2 \neq 2 p_3 + 2 p_4$. -/
theorem three_coop_ne_two_coop {pm : PayoffMatrix} (h : DisjointEdgePayoffs pm) :
    3 * pm.p1 + pm.p2 ≠ 2 * pm.p3 + 2 * pm.p4 := (disjointEdgePayoffs_iff pm).mp h |>.2.2.2
/-- Under `DisjointEdgePayoffs`, $2 p_1 + 2 p_2 \neq p_3 + 3 p_4$. -/
theorem two_coop_ne_one_coop {pm : PayoffMatrix} (h : DisjointEdgePayoffs pm) :
    2 * pm.p1 + 2 * pm.p2 ≠ pm.p3 + 3 * pm.p4 := (disjointEdgePayoffs_iff pm).mp h |>.2.1.1
/-- Under `DisjointEdgePayoffs`, $2 p_1 + 2 p_2 \neq 2 p_3 + 2 p_4$. -/
theorem two_coop_ne_two_coop {pm : PayoffMatrix} (h : DisjointEdgePayoffs pm) :
    2 * pm.p1 + 2 * pm.p2 ≠ 2 * pm.p3 + 2 * pm.p4 := (disjointEdgePayoffs_iff pm).mp h |>.2.1.2
/-- Under `DisjointEdgePayoffs`, $p_1 + 3 p_2 \neq p_3 + 3 p_4$. -/
theorem one_coop_ne_one_coop {pm : PayoffMatrix} (h : DisjointEdgePayoffs pm) :
    pm.p1 + 3 * pm.p2 ≠ pm.p3 + 3 * pm.p4 := (disjointEdgePayoffs_iff pm).mp h |>.1.1
/-- Under `DisjointEdgePayoffs`, $p_1 + 3 p_2 \neq 2 p_3 + 2 p_4$. -/
theorem one_coop_ne_two_coop {pm : PayoffMatrix} (h : DisjointEdgePayoffs pm) :
    pm.p1 + 3 * pm.p2 ≠ 2 * pm.p3 + 2 * pm.p4 := (disjointEdgePayoffs_iff pm).mp h |>.1.2

/-- Under `IsConvergentPayoff`, $p_2 < p_3$. -/
theorem p2_lt_p3 {pm : PayoffMatrix} (h : IsConvergentPayoff pm) : pm.p2 < pm.p3 := by
  linarith [h.1, h.2.2.1]
/-- Under `IsConvergentPayoff`, $3 p_1 + p_2 < 4 p_3$. -/
theorem three_p1_add_p2_lt_four_p3 {pm : PayoffMatrix} (h : IsConvergentPayoff pm) :
    3 * pm.p1 + pm.p2 < 4 * pm.p3 := by linarith [h.1, h.2.2.1]
/-- Under `IsConvergentPayoff`, $2 p_1 + 2 p_2 < 2 p_3 + 2 p_4$. -/
theorem two_p1_add_two_p2_lt_two_p3_add_two_p4 {pm : PayoffMatrix} (h : IsConvergentPayoff pm) :
    2 * pm.p1 + 2 * pm.p2 < 2 * pm.p3 + 2 * pm.p4 := by linarith [h.2.2.2.1]
/-- Under `IsConvergentPayoff`, $3 p_1 + p_2 < 3 p_3 + p_4$. -/
theorem three_p1_add_p2_lt_three_p3_add_p4 {pm : PayoffMatrix} (h : IsConvergentPayoff pm) :
    3 * pm.p1 + pm.p2 < 3 * pm.p3 + pm.p4 := by linarith [h.2.2.1, h.2.2.2.1]
/-- Under `IsConvergentPayoff`, $p_1 + 3 p_2 < 2 p_3 + 2 p_4$. -/
theorem p1_add_three_p2_lt_two_p3_add_two_p4 {pm : PayoffMatrix} (h : IsConvergentPayoff pm) :
    pm.p1 + 3 * pm.p2 < 2 * pm.p3 + 2 * pm.p4 := by linarith [h.1, h.2.2.2.1]

/-- Strict monotonicity of cooperator payoff under `IsConvergentPayoff`. -/
theorem coop_payoff_strictMono {pm : PayoffMatrix} (h : IsConvergentPayoff pm) {N₁ M₁ N₂ M₂ : ℕ}
    {S₁ : StrategyConfig N₁ M₁} {u₁ : Fin N₁ × Fin M₁} {S₂ : StrategyConfig N₂ M₂}
    {u₂ : Fin N₂ × Fin M₂} (h₁ : S₁ u₁ = Strategy.C) (h₂ : S₂ u₂ = Strategy.C)
    (hk : coopNeighborCount S₁ u₁ < coopNeighborCount S₂ u₂) :
    payoff pm S₁ u₁ < payoff pm S₂ u₂ := payoff_coop_strictMono pm h.1 h₁ h₂ hk
/-- Strict monotonicity of defector payoff under `IsConvergentPayoff`. -/
theorem defect_payoff_strictMono {pm : PayoffMatrix} (h : IsConvergentPayoff pm) {N₁ M₁ N₂ M₂ : ℕ}
    {S₁ : StrategyConfig N₁ M₁} {u₁ : Fin N₁ × Fin M₁} {S₂ : StrategyConfig N₂ M₂}
    {u₂ : Fin N₂ × Fin M₂} (h₁ : S₁ u₁ = Strategy.D) (h₂ : S₂ u₂ = Strategy.D)
    (hk : coopNeighborCount S₁ u₁ < coopNeighborCount S₂ u₂) :
    payoff pm S₁ u₁ < payoff pm S₂ u₂ := payoff_defect_strictMono pm h.2.1 h₁ h₂ hk

private lemma payoff_coop_lt_defect_of_bounds {pm : PayoffMatrix} (hp : pm.p2 ≤ pm.p1)
    (hq : pm.p4 ≤ pm.p3) {k₁ k₂ : ℕ} (hb : (k₁ : ℝ) * pm.p1 + (4 - (k₁ : ℝ)) * pm.p2 <
      (k₂ : ℝ) * pm.p3 + (4 - (k₂ : ℝ)) * pm.p4) {N₁ M₁ N₂ M₂ : ℕ}
    {S₁ : StrategyConfig N₁ M₁} {u₁ : Fin N₁ × Fin M₁} {S₂ : StrategyConfig N₂ M₂}
    {u₂ : Fin N₂ × Fin M₂} (h₁ : S₁ u₁ = Strategy.C) (hk₁ : coopNeighborCount S₁ u₁ ≤ k₁)
    (h₂ : S₂ u₂ = Strategy.D) (hk₂ : k₂ ≤ coopNeighborCount S₂ u₂) :
    payoff pm S₁ u₁ < payoff pm S₂ u₂ := by
  rw [payoff_coop pm S₁ u₁ h₁, payoff_defect pm S₂ u₂ h₂]
  have : (coopNeighborCount S₁ u₁ : ℝ) ≤ k₁ := by exact_mod_cast hk₁
  have : (k₂ : ℝ) ≤ coopNeighborCount S₂ u₂ := by exact_mod_cast hk₂
  nlinarith

/-- Isolated cooperator ($0$ cooperating neighbors) vs. defector ($\ge 1$ cooperating neighbor). -/
theorem coop_zero_lt_defect_ge_one {pm : PayoffMatrix} (h : IsConvergentPayoff pm)
    {N₁ M₁ N₂ M₂ : ℕ} {S₁ : StrategyConfig N₁ M₁} {u₁ : Fin N₁ × Fin M₁}
    {S₂ : StrategyConfig N₂ M₂} {u₂ : Fin N₂ × Fin M₂} (h₁ : S₁ u₁ = Strategy.C)
    (hk₁ : coopNeighborCount S₁ u₁ = 0) (h₂ : S₂ u₂ = Strategy.D)
    (hk₂ : 1 ≤ coopNeighborCount S₂ u₂) : payoff pm S₁ u₁ < payoff pm S₂ u₂ :=
  payoff_coop_lt_defect_of_bounds h.1.le h.2.1.le (by norm_num; exact h.2.2.2.2) h₁ hk₁.le h₂ hk₂
/-- Cooperator ($\le 1$ cooperating neighbor) vs. defector ($\ge 2$ cooperating neighbors). -/
theorem coop_le_one_lt_defect_ge_two {pm : PayoffMatrix} (h : IsConvergentPayoff pm)
    {N₁ M₁ N₂ M₂ : ℕ} {S₁ : StrategyConfig N₁ M₁} {u₁ : Fin N₁ × Fin M₁}
    {S₂ : StrategyConfig N₂ M₂} {u₂ : Fin N₂ × Fin M₂} (h₁ : S₁ u₁ = Strategy.C)
    (hk₁ : coopNeighborCount S₁ u₁ ≤ 1) (h₂ : S₂ u₂ = Strategy.D)
    (hk₂ : 2 ≤ coopNeighborCount S₂ u₂) : payoff pm S₁ u₁ < payoff pm S₂ u₂ :=
  payoff_coop_lt_defect_of_bounds h.1.le h.2.1.le
    (by norm_num; exact p1_add_three_p2_lt_two_p3_add_two_p4 h) h₁ hk₁ h₂ hk₂
/-- Cooperator ($\le 2$ cooperating neighbors) vs. defector ($\ge 2$ cooperating neighbors). -/
theorem coop_le_two_lt_defect_ge_two {pm : PayoffMatrix} (h : IsConvergentPayoff pm)
    {N₁ M₁ N₂ M₂ : ℕ} {S₁ : StrategyConfig N₁ M₁} {u₁ : Fin N₁ × Fin M₁}
    {S₂ : StrategyConfig N₂ M₂} {u₂ : Fin N₂ × Fin M₂} (h₁ : S₁ u₁ = Strategy.C)
    (hk₁ : coopNeighborCount S₁ u₁ ≤ 2) (h₂ : S₂ u₂ = Strategy.D)
    (hk₂ : 2 ≤ coopNeighborCount S₂ u₂) : payoff pm S₁ u₁ < payoff pm S₂ u₂ :=
  payoff_coop_lt_defect_of_bounds h.1.le h.2.1.le
    (by norm_num; exact two_p1_add_two_p2_lt_two_p3_add_two_p4 h) h₁ hk₁ h₂ hk₂
/-- Cooperator ($\le 3$ cooperating neighbors) vs. defector ($\ge 3$ cooperating neighbors). -/
theorem coop_le_three_lt_defect_ge_three {pm : PayoffMatrix} (h : IsConvergentPayoff pm)
    {N₁ M₁ N₂ M₂ : ℕ} {S₁ : StrategyConfig N₁ M₁} {u₁ : Fin N₁ × Fin M₁}
    {S₂ : StrategyConfig N₂ M₂} {u₂ : Fin N₂ × Fin M₂} (h₁ : S₁ u₁ = Strategy.C)
    (hk₁ : coopNeighborCount S₁ u₁ ≤ 3) (h₂ : S₂ u₂ = Strategy.D)
    (hk₂ : 3 ≤ coopNeighborCount S₂ u₂) : payoff pm S₁ u₁ < payoff pm S₂ u₂ :=
  payoff_coop_lt_defect_of_bounds h.1.le h.2.1.le
    (by norm_num; exact three_p1_add_p2_lt_three_p3_add_p4 h) h₁ hk₁ h₂ hk₂
/-- Cooperator ($\le 3$ cooperating neighbors) vs. defector ($4$ cooperating neighbors). -/
theorem coop_le_three_lt_defect_four {pm : PayoffMatrix} (h : IsConvergentPayoff pm)
    {N₁ M₁ N₂ M₂ : ℕ} {S₁ : StrategyConfig N₁ M₁} {u₁ : Fin N₁ × Fin M₁}
    {S₂ : StrategyConfig N₂ M₂} {u₂ : Fin N₂ × Fin M₂} (h₁ : S₁ u₁ = Strategy.C)
    (hk₁ : coopNeighborCount S₁ u₁ ≤ 3) (h₂ : S₂ u₂ = Strategy.D)
    (hk₂ : coopNeighborCount S₂ u₂ = 4) : payoff pm S₁ u₁ < payoff pm S₂ u₂ :=
  payoff_coop_lt_defect_of_bounds h.1.le h.2.1.le
    (by norm_num; exact three_p1_add_p2_lt_four_p3 h) h₁ hk₁ h₂ hk₂.ge

/-- Under `DisjointEdgePayoffs`, any cooperator with $1, 2$, or $3$ cooperating neighbors has
payoff distinct from any defector with $1$ or $2$ cooperating neighbors. -/
theorem mixed_edge_payoff_ne_of_disjoint {pm : PayoffMatrix} (h : DisjointEdgePayoffs pm)
    {N₁ M₁ N₂ M₂ : ℕ} {S₁ : StrategyConfig N₁ M₁} {u₁ : Fin N₁ × Fin M₁}
    {S₂ : StrategyConfig N₂ M₂} {u₂ : Fin N₂ × Fin M₂} (h₁ : S₁ u₁ = Strategy.C)
    (hk₁_lo : 1 ≤ coopNeighborCount S₁ u₁) (hk₁_hi : coopNeighborCount S₁ u₁ ≤ 3)
    (h₂ : S₂ u₂ = Strategy.D) (hk₂_lo : 1 ≤ coopNeighborCount S₂ u₂)
    (hk₂_hi : coopNeighborCount S₂ u₂ ≤ 2) : payoff pm S₁ u₁ ≠ payoff pm S₂ u₂ := by
  rw [payoff_coop pm S₁ u₁ h₁, payoff_defect pm S₂ u₂ h₂]
  rcases (by omega : coopNeighborCount S₁ u₁ = 1 ∨ coopNeighborCount S₁ u₁ = 2 ∨
      coopNeighborCount S₁ u₁ = 3) with h1 | h1 | h1 <;>
    rcases (by omega : coopNeighborCount S₂ u₂ = 1 ∨ coopNeighborCount S₂ u₂ = 2) with h2 | h2 <;>
    rw [h1, h2] <;> norm_num
  exacts [one_coop_ne_one_coop h, by simpa [mul_comm] using one_coop_ne_two_coop h,
    by simpa [mul_comm] using two_coop_ne_one_coop h,
    by simpa [mul_comm] using two_coop_ne_two_coop h,
    by simpa [add_comm, mul_comm] using three_coop_ne_one_coop h,
    by simpa [add_comm, mul_comm] using three_coop_ne_two_coop h]

end PayoffRegime

/-! ### 2. Greedy Defection Control and Greedy-Fixed Configurations -/

section GreedyControl

/-- Greedy defection control input: pick a maximum-payoff defecting neighbor if one exists, else
a minimum-payoff neighbor (defaulting to `(u.1 + 1, u.2)` when the neighborhood is empty). -/
noncomputable def greedyDefectionControl (pm : PayoffMatrix) {N M : ℕ}
    (S : StrategyConfig N M) (u : Fin N × Fin M) : Fin N × Fin M :=
  let : NeZero N := u.1.neZero; let nbrs := (SimpleGraph.toroidalGridGraph N M).neighborFinset u
  let dNbrs := nbrs.filter fun v ↦ S v = Strategy.D
  if hD : dNbrs.Nonempty then Classical.choose (Finset.exists_max_image dNbrs (payoff pm S) hD)
  else if hN : nbrs.Nonempty then Classical.choose (Finset.exists_min_image nbrs (payoff pm S) hN)
  else (u.1 + 1, u.2)
/-- Definitional unfolding of `greedyDefectionControl`. -/
theorem greedyDefectionControl_def (pm : PayoffMatrix) {N M : ℕ}
    (S : StrategyConfig N M) (u : Fin N × Fin M) :
    greedyDefectionControl pm S u =
      let : NeZero N := u.1.neZero
      let nbrs := (SimpleGraph.toroidalGridGraph N M).neighborFinset u
      let dNbrs := nbrs.filter fun v ↦ S v = Strategy.D
      if hD : dNbrs.Nonempty then Classical.choose (Finset.exists_max_image dNbrs (payoff pm S) hD)
      else if hN : nbrs.Nonempty then
        Classical.choose (Finset.exists_min_image nbrs (payoff pm S) hN)
      else (u.1 + 1, u.2) := by rfl

private lemma neighborFinset_nonempty {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M) (u : Fin N × Fin M) :
    ((SimpleGraph.toroidalGridGraph N M).neighborFinset u).Nonempty := Finset.card_pos.mp (by
  rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.toroidalGridGraph_degree hN hM u]
  omega)

/-- For $N, M \ge 3$, `greedyDefectionControl pm S u` is always adjacent to `u`. -/
theorem greedyDefectionControl_adj (pm : PayoffMatrix) {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (S : StrategyConfig N M) (u : Fin N × Fin M) :
    (SimpleGraph.toroidalGridGraph N M).Adj u (greedyDefectionControl pm S u) := by
  rw [greedyDefectionControl_def]; dsimp only; split_ifs with hD hN'
  · exact (SimpleGraph.mem_neighborFinset _ _ _).mp
      (Finset.filter_subset _ _ (Classical.choose_spec (Finset.exists_max_image _ _ hD)).1)
  · exact (SimpleGraph.mem_neighborFinset _ _ _).mp
      (Classical.choose_spec (Finset.exists_min_image _ _ hN')).1
  · exact False.elim (hN' (neighborFinset_nonempty hN hM u))

/-- Specification of `greedyDefectionControl` when `u` has at least one defecting neighbor. -/
theorem greedyDefectionControl_defect_spec (pm : PayoffMatrix) {N M : ℕ}
    (S : StrategyConfig N M) {u : Fin N × Fin M}
    (hex : ∃ v, (SimpleGraph.toroidalGridGraph N M).Adj u v ∧ S v = Strategy.D) :
    S (greedyDefectionControl pm S u) = Strategy.D ∧
      ∀ w, (SimpleGraph.toroidalGridGraph N M).Adj u w → S w = Strategy.D →
        payoff pm S w ≤ payoff pm S (greedyDefectionControl pm S u) := by
  rw [greedyDefectionControl_def]; dsimp only; obtain ⟨v, huv, hvD⟩ := hex
  have hD : ((SimpleGraph.toroidalGridGraph N M).neighborFinset u |>.filter
      fun x ↦ S x = Strategy.D).Nonempty :=
    ⟨v, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huv, hvD⟩⟩
  rw [dite_eq_left hD]
  obtain ⟨hmem, hmax⟩ := Classical.choose_spec (Finset.exists_max_image _ (payoff pm S) hD)
  exact ⟨(Finset.mem_filter.mp hmem).2, fun w huw hwD ↦
    hmax w (Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huw, hwD⟩)⟩

private lemma greedyDefectionControl_all_coop_spec (pm : PayoffMatrix) {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M) (S : StrategyConfig N M) {u : Fin N × Fin M}
    (hall : ∀ v, (SimpleGraph.toroidalGridGraph N M).Adj u v → S v = Strategy.C) :
    S (greedyDefectionControl pm S u) = Strategy.C ∧
      ∀ w, (SimpleGraph.toroidalGridGraph N M).Adj u w →
        payoff pm S (greedyDefectionControl pm S u) ≤ payoff pm S w := by
  rw [greedyDefectionControl_def]; dsimp only
  have hD : ¬ ((SimpleGraph.toroidalGridGraph N M).neighborFinset u |>.filter
      fun v ↦ S v = Strategy.D).Nonempty := fun ⟨v, hv⟩ ↦ by
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hv
    exact Strategy.noConfusion ((hall v hv.1).symm.trans hv.2)
  have hNe := neighborFinset_nonempty hN hM u; rw [dite_eq_right hD, dite_eq_left hNe]
  obtain ⟨hmem, hmin⟩ := Classical.choose_spec (Finset.exists_min_image _ (payoff pm S) hNe)
  exact ⟨hall _ ((SimpleGraph.mem_neighborFinset _ _ _).mp hmem),
    fun w huw ↦ hmin w ((SimpleGraph.mem_neighborFinset _ _ _).mpr huw)⟩

private lemma coopNeighborCount_eq_four_of_forall {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (S : StrategyConfig N M) (u : Fin N × Fin M)
    (hall : ∀ v, (SimpleGraph.toroidalGridGraph N M).Adj u v → S v = Strategy.C) :
    coopNeighborCount S u = 4 := by
  rw [coopNeighborCount_def, Finset.filter_eq_self.mpr fun v hv ↦
      hall v ((SimpleGraph.mem_neighborFinset _ _ _).mp hv),
    SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.toroidalGridGraph_degree hN hM u]

/-- Under `IsConvergentPayoff`, defecting vertices remain defectors under `greedyDefectionControl`.
-/
theorem fixedCegStep_greedy_defect_of_defect (pm : PayoffMatrix) {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M) (hpm : IsConvergentPayoff pm) (F : Finset (Fin N × Fin M))
    (S : StrategyConfig N M) {u : Fin N × Fin M} (hu : S u = Strategy.D) :
    fixedCegStep pm F S (greedyDefectionControl pm S) u = Strategy.D := by
  by_cases huF : u ∈ F
  · rw [fixedCegStep_apply, ite_eq_left huF, hu]
  · rw [fixedCegStep_apply, ite_eq_right huF]
    by_cases hex : ∃ v, (SimpleGraph.toroidalGridGraph N M).Adj u v ∧ S v = Strategy.D
    · obtain ⟨hcD, _⟩ := greedyDefectionControl_defect_spec pm S hex
      rw [cegNodeUpdate_def]; split_ifs <;> assumption
    · push Not at hex
      have hall : ∀ v, (SimpleGraph.toroidalGridGraph N M).Adj u v → S v = Strategy.C :=
        fun v huv ↦ by cases hv : S v <;> [rfl; exact False.elim (hex v huv hv)]
      obtain ⟨hcC, _⟩ := greedyDefectionControl_all_coop_spec pm hN hM S hall
      have hcu_le := payoff_coop_le_of_adj_defect pm hN hM hpm.1.le S
        (greedyDefectionControl_adj pm hN hM S u).symm hcC hu
      have hu_pay : payoff pm S u = 4 * pm.p3 := by
        rw [payoff_defect pm S u hu, coopNeighborCount_eq_four_of_forall hN hM S u hall]; ring
      rw [cegNodeUpdate_of_le pm S (hu_pay ▸ hcu_le.trans (three_p1_add_p2_lt_four_p3 hpm).le), hu]

/-- Every cooperator after one step of `greedyDefectionControl` was already a cooperator in `S`. -/
theorem coop_of_fixedCegStep_greedy {pm : PayoffMatrix} {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hpm : IsConvergentPayoff pm) {F : Finset (Fin N × Fin M)} {S : StrategyConfig N M}
    {u : Fin N × Fin M} (hu : fixedCegStep pm F S (greedyDefectionControl pm S) u = Strategy.C) :
    S u = Strategy.C := by
  cases hSu : S u <;> [rfl; exact False.elim (Strategy.noConfusion
    ((fixedCegStep_greedy_defect_of_defect pm hN hM hpm F S hSu).symm.trans hu))]
/-- One step of `greedyDefectionControl` never increases `coopCount`. -/
theorem fixedCegStep_greedy_coopCount_le (pm : PayoffMatrix) {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hpm : IsConvergentPayoff pm) (F : Finset (Fin N × Fin M)) (S : StrategyConfig N M) :
    coopCount (fixedCegStep pm F S (greedyDefectionControl pm S)) ≤ coopCount S := by
  rw [coopCount_def, coopCount_def]; refine Finset.card_le_card fun u hu ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact coop_of_fixedCegStep_greedy hN hM hpm hu
/-- If one step of `greedyDefectionControl` changes `S`, then `coopCount` strictly decreases. -/
theorem fixedCegStep_greedy_coopCount_lt_of_ne (pm : PayoffMatrix) {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M) (hpm : IsConvergentPayoff pm) (F : Finset (Fin N × Fin M))
    (S : StrategyConfig N M) (hne : fixedCegStep pm F S (greedyDefectionControl pm S) ≠ S) :
    coopCount (fixedCegStep pm F S (greedyDefectionControl pm S)) < coopCount S := by
  refine coopCount_lt_of_subset (fun u hu ↦ coop_of_fixedCegStep_greedy hN hM hpm hu) ?_
  by_contra hnone; push Not at hnone; apply hne; funext u; cases hSu : S u
  · cases hS'u : fixedCegStep pm F S (greedyDefectionControl pm S) u <;>
      [rfl; exact False.elim (hnone u hS'u hSu)]
  · exact fixedCegStep_greedy_defect_of_defect pm hN hM hpm F S hSu

/-- Configuration `S` is a fixed point of one $F$-CEG step under `greedyDefectionControl`. -/
def IsGreedyFixed (pm : PayoffMatrix) {N M : ℕ} (F : Finset (Fin N × Fin M))
    (S : StrategyConfig N M) : Prop := fixedCegStep pm F S (greedyDefectionControl pm S) = S
/-- Definitional unfolding of `IsGreedyFixed`. -/
theorem isGreedyFixed_def (pm : PayoffMatrix) {N M : ℕ} (F : Finset (Fin N × Fin M))
    (S : StrategyConfig N M) :
    IsGreedyFixed pm F S ↔ fixedCegStep pm F S (greedyDefectionControl pm S) = S := Iff.rfl
/-- Characterization of `IsGreedyFixed`. -/
@[simp, grind =] theorem isGreedyFixed_iff {pm : PayoffMatrix} {N M : ℕ}
    {F : Finset (Fin N × Fin M)} {S : StrategyConfig N M} :
    IsGreedyFixed pm F S ↔ fixedCegStep pm F S (greedyDefectionControl pm S) = S := Iff.rfl

private lemma cycle_le_two_add_eq_sub {n : ℕ} [NeZero n] (hn : n ≤ 2) (a : Fin n) :
    a + 1 = a - 1 := by
  have hn0 := NeZero.ne n; rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl <;> fin_cases a <;> rfl
private lemma toroidalGridGraph_iso_ge_three {N M N' M' : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (φ : SimpleGraph.toroidalGridGraph N M ≃g SimpleGraph.toroidalGridGraph N' M') :
    3 ≤ N' ∧ 3 ≤ M' := by
  let u₀ : Fin N × Fin M := (⟨0, by omega⟩, ⟨0, by omega⟩); let u' := φ u₀
  have hdeg : (SimpleGraph.toroidalGridGraph N' M').degree u' = 4 :=
    (φ.degree_eq u₀).trans (SimpleGraph.toroidalGridGraph_degree hN hM u₀)
  let : NeZero N' := u'.1.neZero; let : NeZero M' := u'.2.neZero
  have hN'_pos := u'.1.pos; have hM'_pos := u'.2.pos
  set S4 : Finset (Fin N' × Fin M') :=
    {(u'.1 + 1, u'.2), (u'.1 - 1, u'.2), (u'.1, u'.2 + 1), (u'.1, u'.2 - 1)}
  have hcard4 : 4 ≤ S4.card := by
    rw [← hdeg, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card fun v' h ↦ ?_
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.toroidalGridGraph_adj,
      SimpleGraph.cycleStep_iff_eq_add_or_sub, SimpleGraph.cycleStep_iff_eq_add_or_sub] at h
    simp only [S4, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    rcases h with ⟨⟨_, h1 | h1⟩, h2⟩ | ⟨h1, ⟨_, h2 | h2⟩⟩ <;> tauto
  have hle3 : ∀ {a b c d : Fin N' × Fin M'}, ({a, b, c, d} : Finset _) = S4 → a = b → False := by
    rintro a a c d hS rfl
    have hle := (Finset.card_le_card (fun p hp ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢; tauto :
      ({a, a, c, d} : Finset (Fin N' × Fin M')) ⊆ {a, c, d})).trans Finset.card_le_three
    rw [hS] at hle; omega
  have hS4_swap : ({(u'.1, u'.2 + 1), (u'.1, u'.2 - 1), (u'.1 + 1, u'.2), (u'.1 - 1, u'.2)} :
      Finset (Fin N' × Fin M')) = S4 := by
    ext p; simp only [S4, Finset.mem_insert, Finset.mem_singleton]; tauto
  exact ⟨by by_contra h; exact hle3 rfl (Prod.ext (cycle_le_two_add_eq_sub (by omega) u'.1) rfl),
    by by_contra h; exact hle3 hS4_swap (Prod.ext rfl (cycle_le_two_add_eq_sub (by omega) u'.2))⟩

private lemma fixedCegStep_greedy_map_iso (pm : PayoffMatrix) {N M N' M' : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M)
    (φ : SimpleGraph.toroidalGridGraph N M ≃g SimpleGraph.toroidalGridGraph N' M')
    (F : Finset (Fin N × Fin M)) (S : StrategyConfig N M) :
    fixedCegStep pm (F.map φ.toEquiv.toEmbedding) (S ∘ φ.symm)
        (greedyDefectionControl pm (S ∘ φ.symm)) =
      (fixedCegStep pm F S (greedyDefectionControl pm S)) ∘ φ.symm := by
  obtain ⟨hN', hM'⟩ := toroidalGridGraph_iso_ge_three hN hM φ
  funext u'; set u := φ.symm u'; have hu' : φ u = u' := φ.apply_symm_apply u'
  simp only [fixedCegStep_apply, Function.comp_apply, Finset.mem_map, Equiv.coe_toEmbedding,
    RelIso.coe_fn_toEquiv]
  rw [if_congr ⟨by rintro ⟨a, ha, rfl⟩; simpa [u] using ha, fun h ↦ ⟨u, h, hu'⟩⟩ rfl rfl]
  split_ifs
  · rfl
  · set c₁ := greedyDefectionControl pm S u
    set c₂ := φ.symm (greedyDefectionControl pm (S ∘ φ.symm) u')
    have hc₁_adj := greedyDefectionControl_adj pm hN hM S u
    have hc₂_adj : (SimpleGraph.toroidalGridGraph N M).Adj u c₂ := by
      rw [← φ.map_rel_iff, hu', φ.apply_symm_apply]
      exact greedyDefectionControl_adj pm hN' hM' _ u'
    have hpay_u : payoff pm (S ∘ φ.symm) u' = payoff pm S u := by
      simpa [u] using payoff_map_iso pm φ S u
    have hpay_c₂ : payoff pm (S ∘ φ.symm) (greedyDefectionControl pm (S ∘ φ.symm) u') =
        payoff pm S c₂ := by simpa [c₂] using payoff_map_iso pm φ S c₂
    have hS_eq : S c₂ = S c₁ ∧ payoff pm S c₂ = payoff pm S c₁ := by
      by_cases hex : ∃ v, (SimpleGraph.toroidalGridGraph N M).Adj u v ∧ S v = Strategy.D
      · obtain ⟨hc₁D, hc₁max⟩ := greedyDefectionControl_defect_spec pm S hex
        obtain ⟨v, huv, hvD⟩ := hex
        obtain ⟨hc₂D', hc₂max'⟩ := greedyDefectionControl_defect_spec pm (S ∘ φ.symm)
          ⟨φ v, hu' ▸ φ.map_rel_iff.mpr huv, by simpa using hvD⟩
        have hc₂D : S c₂ = Strategy.D := by simpa [c₂] using hc₂D'
        refine ⟨hc₂D.trans hc₁D.symm, le_antisymm (hc₁max c₂ hc₂_adj hc₂D) ?_⟩
        have hle := hc₂max' (φ c₁) (hu' ▸ φ.map_rel_iff.mpr hc₁_adj) (by simpa using hc₁D)
        rwa [payoff_map_iso, hpay_c₂] at hle
      · push Not at hex
        have hall : ∀ v, (SimpleGraph.toroidalGridGraph N M).Adj u v → S v = Strategy.C :=
          fun v huv ↦ by cases hv : S v <;> [rfl; exact False.elim (hex v huv hv)]
        have hall' : ∀ v', (SimpleGraph.toroidalGridGraph N' M').Adj u' v' →
            (S ∘ φ.symm) v' = Strategy.C := fun v' huv' ↦
          hall (φ.symm v') (by rw [← φ.map_rel_iff, hu', φ.apply_symm_apply]; exact huv')
        obtain ⟨hc₁C, hc₁min⟩ := greedyDefectionControl_all_coop_spec pm hN hM S hall
        obtain ⟨hc₂C', hc₂min'⟩ := greedyDefectionControl_all_coop_spec pm hN' hM' _ hall'
        have hc₂C : S c₂ = Strategy.C := by simpa [c₂] using hc₂C'
        refine ⟨hc₂C.trans hc₁C.symm, le_antisymm ?_ (hc₁min c₂ hc₂_adj)⟩
        have hle := hc₂min' (φ c₁) (hu' ▸ φ.map_rel_iff.mpr hc₁_adj)
        rwa [payoff_map_iso, hpay_c₂] at hle
    simp only [cegNodeUpdate_def, Function.comp_apply]
    change (if payoff pm (S ∘ φ.symm) u' <
        payoff pm (S ∘ φ.symm) (greedyDefectionControl pm (S ∘ φ.symm) u')
        then S c₂ else S u) = if payoff pm S u < payoff pm S c₁ then S c₁ else S u
    rw [hpay_u, hpay_c₂, hS_eq.1, hS_eq.2]

/-- Graph-isomorphism invariance of `IsGreedyFixed`. -/
theorem isGreedyFixed_map_iso (pm : PayoffMatrix) {N M N' M' : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (φ : SimpleGraph.toroidalGridGraph N M ≃g SimpleGraph.toroidalGridGraph N' M')
    (F : Finset (Fin N × Fin M)) (S : StrategyConfig N M) :
    IsGreedyFixed pm (F.map φ.toEquiv.toEmbedding) (S ∘ φ.symm) ↔ IsGreedyFixed pm F S := by
  rw [isGreedyFixed_iff, isGreedyFixed_iff, fixedCegStep_greedy_map_iso pm hN hM φ F S]
  exact ⟨fun h ↦ funext fun u ↦ by simpa using congrFun h (φ u), fun h ↦ by rw [h]⟩

/-- In a greedy-fixed configuration, any uncontrolled cooperator `u ∉ F` has payoff at least
that of every adjacent defector `v`. -/
theorem greedyFixed_payoff_le_of_adj {pm : PayoffMatrix} {N M : ℕ} {F : Finset (Fin N × Fin M)}
    {S : StrategyConfig N M} (hfix : IsGreedyFixed pm F S) {u v : Fin N × Fin M} (huF : u ∉ F)
    (huC : S u = Strategy.C) (huv : (SimpleGraph.toroidalGridGraph N M).Adj u v)
    (hvD : S v = Strategy.D) : payoff pm S v ≤ payoff pm S u := by
  obtain ⟨hcD, hmax⟩ := greedyDefectionControl_defect_spec pm S ⟨v, huv, hvD⟩
  have hstep := congrFun hfix u
  rw [fixedCegStep_apply, ite_eq_right huF, huC, cegNodeUpdate_def] at hstep
  have hnot : ¬ payoff pm S u < payoff pm S (greedyDefectionControl pm S u) := fun hlt ↦ by
    rw [ite_eq_left hlt, hcD] at hstep; exact Strategy.noConfusion hstep
  exact (hmax v huv hvD).trans (not_lt.mp hnot)

/-- Under `IsConvergentPayoff` and $N \ge 3$, every uncontrolled cooperator `u ∉ F` in a
greedy-fixed configuration has at least $1$ cooperating neighbor. -/
theorem greedyFixed_one_le_coopNeighborCount {pm : PayoffMatrix} {N M : ℕ} (hN : 3 ≤ N)
    (hpm : IsConvergentPayoff pm) {F : Finset (Fin N × Fin M)} {S : StrategyConfig N M}
    (hfix : IsGreedyFixed pm F S) {u : Fin N × Fin M} (huF : u ∉ F) (huC : S u = Strategy.C) :
    1 ≤ coopNeighborCount S u := by
  by_contra hlt; have hk0 : coopNeighborCount S u = 0 := by omega
  let : NeZero N := u.1.neZero; let v : Fin N × Fin M := (u.1 + 1, u.2)
  have huv : (SimpleGraph.toroidalGridGraph N M).Adj u v :=
    Or.inl ⟨SimpleGraph.cycleStep_add_one (by omega) u.1, rfl⟩
  have hvD : S v = Strategy.D := by
    cases hv : S v <;> [have := one_le_coopNeighborCount_of_adj_coop S huv.symm hv; rfl]; omega
  exact (not_le.mpr (coop_zero_lt_defect_ge_one hpm huC hk0 hvD
      (one_le_coopNeighborCount_of_adj_coop S huv huC)))
    (greedyFixed_payoff_le_of_adj hfix huF huC huv hvD)

/-- Under `IsConvergentPayoff` and $N, M \ge 3$, if `∀ w ∈ F, S w = Strategy.D` and `S` is
greedy-fixed, then every defecting vertex `u` has at least one defecting neighbor. -/
theorem greedyFixed_exists_defect_neighbor {pm : PayoffMatrix} {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M) (hpm : IsConvergentPayoff pm) {F : Finset (Fin N × Fin M)}
    {S : StrategyConfig N M} (hfix : IsGreedyFixed pm F S) (hF : ∀ w ∈ F, S w = Strategy.D)
    {u : Fin N × Fin M} (huD : S u = Strategy.D) :
    ∃ v, (SimpleGraph.toroidalGridGraph N M).Adj u v ∧ S v = Strategy.D := by
  by_contra hnone; push Not at hnone
  have hall : ∀ v, (SimpleGraph.toroidalGridGraph N M).Adj u v → S v = Strategy.C :=
    fun v huv ↦ by cases hv : S v <;> [rfl; exact False.elim (hnone v huv hv)]
  let : NeZero N := u.1.neZero; let v : Fin N × Fin M := (u.1 + 1, u.2)
  have huv : (SimpleGraph.toroidalGridGraph N M).Adj u v :=
    Or.inl ⟨SimpleGraph.cycleStep_add_one (by omega) u.1, rfl⟩
  have hvC : S v = Strategy.C := hall v huv
  have hvF : v ∉ F := fun hvmem ↦ Strategy.noConfusion (hvC.symm.trans (hF v hvmem))
  exact (not_le.mpr (coop_le_three_lt_defect_four hpm hvC
      (coopNeighborCount_le_three_of_adj_defect hN hM S huv.symm huD)
      huD (coopNeighborCount_eq_four_of_forall hN hM S u hall)))
    (greedyFixed_payoff_le_of_adj hfix hvF hvC huv.symm huD)

/-- Hold-control extension lemma: in a greedy-fixed configuration with $N, M \ge 3$, any valid
neighbor control `cT` on `T` extends to a global neighbor control holding `Tᶜ` fixed. -/
theorem greedyFixed_exists_hold_control {pm : PayoffMatrix} {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    {F : Finset (Fin N × Fin M)} {S : StrategyConfig N M} (hfix : IsGreedyFixed pm F S)
    (T : Finset (Fin N × Fin M)) (cT : Fin N × Fin M → Fin N × Fin M)
    (hcT : ∀ u ∈ T, (SimpleGraph.toroidalGridGraph N M).Adj u (cT u)) :
    ∃ c : Fin N × Fin M → Fin N × Fin M,
      (∀ u, (SimpleGraph.toroidalGridGraph N M).Adj u (c u)) ∧
      (∀ u ∈ T, c u = cT u) ∧ (∀ u ∉ T, fixedCegStep pm F S c u = S u) := by
  classical
  refine ⟨fun u ↦ if u ∈ T then cT u else greedyDefectionControl pm S u,
    fun u ↦ by dsimp only; split_ifs with hu <;>
      [exact hcT u hu; exact greedyDefectionControl_adj pm hN hM S u],
    fun u hu ↦ ite_eq_left hu, fun u hu ↦ ?_⟩
  rw [fixedCegStep_apply, ite_eq_right hu]
  have hfix_u := congrFun hfix u; rwa [fixedCegStep_apply] at hfix_u

/-- Under `IsConvergentPayoff`, a defector `d` with payoff at most that of a cooperator `c` having
at most $3$ cooperating neighbors has at most $2$ cooperating neighbors. -/
theorem defect_coopCount_le_two_of_mixed_le {pm : PayoffMatrix} {N M : ℕ}
    (hpm : IsConvergentPayoff pm) {S : StrategyConfig N M} {c d : Fin N × Fin M}
    (hcC : S c = Strategy.C) (hkc_hi : coopNeighborCount S c ≤ 3) (hdD : S d = Strategy.D)
    (hle : payoff pm S d ≤ payoff pm S c) : coopNeighborCount S d ≤ 2 := by
  by_contra hgt
  exact (not_lt.mpr hle) (coop_le_three_lt_defect_ge_three hpm hcC hkc_hi hdD (by omega))

/-- Under `IsConvergentPayoff` and `DisjointEdgePayoffs`, in any greedy-fixed configuration, every
uncontrolled cooperator `c ∉ F` achieves strictly higher payoff than any adjacent defector `d`. -/
theorem lt_of_disjoint_edge {pm : PayoffMatrix} {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hpm : IsConvergentPayoff pm) {F : Finset (Fin N × Fin M)} {S : StrategyConfig N M}
    (hfix : IsGreedyFixed pm F S) (hdisj : DisjointEdgePayoffs pm) {c d : Fin N × Fin M}
    (hcF : c ∉ F) (hcC : S c = Strategy.C) (hcd : (SimpleGraph.toroidalGridGraph N M).Adj c d)
    (hdD : S d = Strategy.D) : payoff pm S d < payoff pm S c := by
  have hle := greedyFixed_payoff_le_of_adj hfix hcF hcC hcd hdD
  have hkc_hi := coopNeighborCount_le_three_of_adj_defect hN hM S hcd hdD
  exact lt_of_le_of_ne hle (mixed_edge_payoff_ne_of_disjoint hdisj hcC
    (greedyFixed_one_le_coopNeighborCount hN hpm hfix hcF hcC) hkc_hi hdD
    (one_le_coopNeighborCount_of_adj_coop S hcd hcC)
    (defect_coopCount_le_two_of_mixed_le hpm hcC hkc_hi hdD hle)).symm

end GreedyControl

/-! ### 3. Coordinate Frame Helpers and Two-Step Flip Primitives -/

section TwoStepPrimitives

/-- Configuration `S` admits two valid $F$-CEG steps that strictly decrease `coopCount`. -/
def HasTwoStepReduce (pm : PayoffMatrix) {N M : ℕ} (F : Finset (Fin N × Fin M))
    (S : StrategyConfig N M) : Prop :=
  ∃ c₀ c₁ : Fin N × Fin M → Fin N × Fin M,
    (∀ x, (SimpleGraph.toroidalGridGraph N M).Adj x (c₀ x)) ∧
    (∀ x, (SimpleGraph.toroidalGridGraph N M).Adj x (c₁ x)) ∧
    coopCount (fixedCegStep pm F (fixedCegStep pm F S c₀) c₁) < coopCount S
/-- Definitional unfolding of `HasTwoStepReduce`. -/
theorem hasTwoStepReduce_def (pm : PayoffMatrix) {N M : ℕ} (F : Finset (Fin N × Fin M))
    (S : StrategyConfig N M) :
    HasTwoStepReduce pm F S ↔ ∃ c₀ c₁ : Fin N × Fin M → Fin N × Fin M,
      (∀ x, (SimpleGraph.toroidalGridGraph N M).Adj x (c₀ x)) ∧
      (∀ x, (SimpleGraph.toroidalGridGraph N M).Adj x (c₁ x)) ∧
      coopCount (fixedCegStep pm F (fixedCegStep pm F S c₀) c₁) < coopCount S := Iff.rfl
/-- Characterization of `HasTwoStepReduce`. -/
@[simp, grind =] theorem hasTwoStepReduce_iff {pm : PayoffMatrix} {N M : ℕ}
    {F : Finset (Fin N × Fin M)} {S : StrategyConfig N M} :
    HasTwoStepReduce pm F S ↔ ∃ c₀ c₁ : Fin N × Fin M → Fin N × Fin M,
      (∀ x, (SimpleGraph.toroidalGridGraph N M).Adj x (c₀ x)) ∧
      (∀ x, (SimpleGraph.toroidalGridGraph N M).Adj x (c₁ x)) ∧
      coopCount (fixedCegStep pm F (fixedCegStep pm F S c₀) c₁) < coopCount S := Iff.rfl

private lemma adj00_01 {N M : ℕ} [NeZero N] [NeZero M] (hM : 3 ≤ M) :
    (SimpleGraph.toroidalGridGraph N M).Adj (0, 0) (0, 1) :=
  Or.inr ⟨rfl, by simpa using SimpleGraph.cycleStep_add_one (by omega) (0 : Fin M)⟩
private lemma adj01_11 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) :
    (SimpleGraph.toroidalGridGraph N M).Adj (0, 1) (1, 1) :=
  Or.inl ⟨by simpa using SimpleGraph.cycleStep_add_one (by omega) (0 : Fin N), rfl⟩
private lemma adj10_11 {N M : ℕ} [NeZero N] [NeZero M] (hM : 3 ≤ M) :
    (SimpleGraph.toroidalGridGraph N M).Adj (1, 0) (1, 1) :=
  Or.inr ⟨rfl, by simpa using SimpleGraph.cycleStep_add_one (by omega) (0 : Fin M)⟩
private lemma fin_one_ne_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (1 : Fin n) ≠ 0 := by
  simpa using TauCeti.add_one_ne_self (by omega) (0 : Fin n)
private lemma not_adj_zero_diag {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N} {y : Fin M}
    (hx : x ≠ 0) (hy : y ≠ 0) : ¬ (SimpleGraph.toroidalGridGraph N M).Adj (0, 0) (x, y) := by
  intro hadj; rw [SimpleGraph.toroidalGridGraph_adj] at hadj
  rcases hadj with ⟨_, h⟩ | ⟨h, _⟩ <;>
    [exact hy (by simpa using h.symm); exact hx (by simpa using h.symm)]
private lemma not_adj_diag_one {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N} {y : Fin M}
    (hx : x ≠ 0) (hy : y ≠ 0) : ¬ (SimpleGraph.toroidalGridGraph N M).Adj (x, 0) (0, y) := by
  intro hadj; rw [SimpleGraph.toroidalGridGraph_adj] at hadj
  rcases hadj with ⟨_, h⟩ | ⟨h, _⟩ <;>
    [exact hy (by simpa using h.symm); exact hx (by simpa using h)]

/-- Graph-isomorphism invariance of `coopCount`. -/
theorem coopCount_map_iso {N M N' M' : ℕ}
    (φ : SimpleGraph.toroidalGridGraph N M ≃g SimpleGraph.toroidalGridGraph N' M')
    (S : StrategyConfig N M) : coopCount (S ∘ φ.symm) = coopCount S := by
  rw [coopCount_def, coopCount_def]
  refine Finset.card_bij (fun u' _ ↦ φ.symm u') (fun u' hu' ↦ by simpa using hu')
    (fun _ _ _ _ h ↦ φ.symm.injective h) fun u hu ↦
    ⟨φ u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hu⟩, φ.symm_apply_apply u⟩
/-- Pullback of `HasTwoStepReduce` across a toroidal grid graph isomorphism `φ`. -/
theorem exists_twoStep_reduce_of_iso {pm : PayoffMatrix} {N M N' M' : ℕ}
    (φ : SimpleGraph.toroidalGridGraph N M ≃g SimpleGraph.toroidalGridGraph N' M')
    {F : Finset (Fin N × Fin M)} {S : StrategyConfig N M}
    (h : HasTwoStepReduce pm (F.map φ.toEquiv.toEmbedding) (S ∘ φ.symm)) :
    HasTwoStepReduce pm F S := by
  obtain ⟨c₀', c₁', hc₀', hc₁', hlt⟩ := h
  refine ⟨fun x ↦ φ.symm (c₀' (φ x)), fun x ↦ φ.symm (c₁' (φ x)),
    fun x ↦ φ.map_rel_iff.mp (by simpa using hc₀' (φ x)),
    fun x ↦ φ.map_rel_iff.mp (by simpa using hc₁' (φ x)), ?_⟩
  have h1 : fixedCegStep pm (F.map φ.toEquiv.toEmbedding) (S ∘ φ.symm) c₀' =
      (fixedCegStep pm F S (fun x ↦ φ.symm (c₀' (φ x)))) ∘ φ.symm := by
    simpa using fixedCegStep_map_iso pm φ F S (fun x ↦ φ.symm (c₀' (φ x)))
  have h2 : fixedCegStep pm (F.map φ.toEquiv.toEmbedding)
        (fixedCegStep pm (F.map φ.toEquiv.toEmbedding) (S ∘ φ.symm) c₀') c₁' =
      (fixedCegStep pm F (fixedCegStep pm F S (fun x ↦ φ.symm (c₀' (φ x))))
        (fun x ↦ φ.symm (c₁' (φ x)))) ∘ φ.symm := by
    rw [h1]; simpa using fixedCegStep_map_iso pm φ F
      (fixedCegStep pm F S (fun x ↦ φ.symm (c₀' (φ x)))) (fun x ↦ φ.symm (c₁' (φ x)))
  rwa [h2, coopCount_map_iso, coopCount_map_iso] at hlt

/-- Four-neighbor indicator sum formula for `coopNeighborCount S u` when $N, M \ge 3$. -/
theorem coopNeighborCount_eq_four_neighbors {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 3 ≤ N) (hM : 3 ≤ M) (S : StrategyConfig N M) (u : Fin N × Fin M) :
    coopNeighborCount S u =
      (if S (u.1 + 1, u.2) = Strategy.C then 1 else 0) +
      (if S (u.1 - 1, u.2) = Strategy.C then 1 else 0) +
      (if S (u.1, u.2 + 1) = Strategy.C then 1 else 0) +
      (if S (u.1, u.2 - 1) = Strategy.C then 1 else 0) := by
  rw [coopNeighborCount_def, SimpleGraph.toroidalGridGraph_neighborFinset hN hM u]
  have h12 : (u.1 + 1, u.2) ≠ (u.1 - 1, u.2) :=
    fun h ↦ TauCeti.add_one_ne_sub_one hN u.1 (congrArg Prod.fst h)
  have h13 : (u.1 + 1, u.2) ≠ (u.1, u.2 + 1) :=
    fun h ↦ TauCeti.add_one_ne_self (by omega) u.1 (congrArg Prod.fst h)
  have h14 : (u.1 + 1, u.2) ≠ (u.1, u.2 - 1) :=
    fun h ↦ TauCeti.add_one_ne_self (by omega) u.1 (congrArg Prod.fst h)
  have h23 : (u.1 - 1, u.2) ≠ (u.1, u.2 + 1) :=
    fun h ↦ TauCeti.sub_one_ne_self (by omega) u.1 (congrArg Prod.fst h)
  have h24 : (u.1 - 1, u.2) ≠ (u.1, u.2 - 1) :=
    fun h ↦ TauCeti.sub_one_ne_self (by omega) u.1 (congrArg Prod.fst h)
  have h34 : (u.1, u.2 + 1) ≠ (u.1, u.2 - 1) :=
    fun h ↦ TauCeti.add_one_ne_sub_one hM u.2 (congrArg Prod.snd h)
  rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> simp [h12, h13, h14, h23, h24, h34]

/-- Any vertex `u` adjacent to three distinct cooperators `a, b, c` has `3 ≤ coopNeighborCount`. -/
theorem three_le_coopNeighborCount_of_mem {N M : ℕ} (S : StrategyConfig N M)
    (u a b c : Fin N × Fin M) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : (SimpleGraph.toroidalGridGraph N M).Adj u a ∧ S a = Strategy.C)
    (hb : (SimpleGraph.toroidalGridGraph N M).Adj u b ∧ S b = Strategy.C)
    (hc : (SimpleGraph.toroidalGridGraph N M).Adj u c ∧ S c = Strategy.C) :
    3 ≤ coopNeighborCount S u := by
  have hcard : ({a, b, c} : Finset (Fin N × Fin M)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  rw [← hcard, coopNeighborCount_def]; refine Finset.card_le_card fun v hv ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  exacts [ha, hb, hc]
/-- An uncontrolled vertex `z ∉ F` adjacent to a strictly higher-payoff defector `d` switches to
defection under one step of `greedyDefectionControl`. -/
theorem greedyStep_defect_of_adj_gt {pm : PayoffMatrix} {N M : ℕ} {F : Finset (Fin N × Fin M)}
    {S₁ : StrategyConfig N M} {z d : Fin N × Fin M} (hzF : z ∉ F)
    (hzd : (SimpleGraph.toroidalGridGraph N M).Adj z d) (hdD : S₁ d = Strategy.D)
    (hlt : payoff pm S₁ z < payoff pm S₁ d) :
    fixedCegStep pm F S₁ (greedyDefectionControl pm S₁) z = Strategy.D := by
  obtain ⟨hcD, hmax⟩ := greedyDefectionControl_defect_spec pm S₁ ⟨d, hzd, hdD⟩
  rw [fixedCegStep_apply, ite_eq_right hzF,
    cegNodeUpdate_of_lt pm S₁ (lt_of_lt_of_le hlt (hmax d hzd hdD)), hcD]

/-- General two-step flip reduction scheme from a greedy-fixed configuration `S`: flipping `A` to
cooperation in step $1$ and reverting `A` plus an original cooperator `u₀` via greedy control in
step $2$ yields `HasTwoStepReduce pm F S`. -/
theorem coopCount_lt_of_twoStep_flip {pm : PayoffMatrix} {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hpm : IsConvergentPayoff pm) {F : Finset (Fin N × Fin M)} {S : StrategyConfig N M}
    (hfix : IsGreedyFixed pm F S) (A : Finset (Fin N × Fin M)) (p : Fin N × Fin M → Fin N × Fin M)
    (hA_notF : ∀ a ∈ A, a ∉ F) (hA_adj : ∀ a ∈ A, (SimpleGraph.toroidalGridGraph N M).Adj a (p a))
    (hA_C : ∀ a ∈ A, S (p a) = Strategy.C) (hA_lt : ∀ a ∈ A, payoff pm S a < payoff pm S (p a))
    (hBack : ∀ S₁ : StrategyConfig N M, (∀ x, S₁ x = if x ∈ A then Strategy.C else S x) →
      let S₂ := fixedCegStep pm F S₁ (greedyDefectionControl pm S₁)
      (∀ a ∈ A, S₂ a = Strategy.D) ∧ (∃ u₀, S u₀ = Strategy.C ∧ S₂ u₀ = Strategy.D)) :
    HasTwoStepReduce pm F S := by
  obtain ⟨c₀, hc₀_adj, hc₀_eq, hc₀_hold⟩ := greedyFixed_exists_hold_control hN hM hfix A p hA_adj
  have hS₁ : ∀ x, fixedCegStep pm F S c₀ x = if x ∈ A then Strategy.C else S x := fun x ↦ by
    by_cases hx : x ∈ A
    · rw [ite_eq_left hx, fixedCegStep_apply, ite_eq_right (hA_notF x hx), hc₀_eq x hx,
        cegNodeUpdate_of_lt pm S (hA_lt x hx), hA_C x hx]
    · rw [ite_eq_right hx]; exact hc₀_hold x hx
  let S₁ := fixedCegStep pm F S c₀; let c₁ := greedyDefectionControl pm S₁
  obtain ⟨hA_back, u₀, hu₀C, hu₀D⟩ := hBack S₁ hS₁
  refine ⟨c₀, c₁, hc₀_adj, greedyDefectionControl_adj pm hN hM S₁,
    coopCount_lt_of_subset (fun x hx2 ↦ ?_) ⟨u₀, hu₀D, hu₀C⟩⟩
  by_cases hxA : x ∈ A
  · exact False.elim (Strategy.noConfusion ((hA_back x hxA).symm.trans hx2))
  · have hx1 := coop_of_fixedCegStep_greedy hN hM hpm hx2; rwa [hS₁ x, ite_eq_right hxA] at hx1

/-- Non-membership characterization for `F.map φ.toEquiv.toEmbedding`. -/
theorem notMem_map_iso_iff {N M N' M' : ℕ}
    (φ : SimpleGraph.toroidalGridGraph N M ≃g SimpleGraph.toroidalGridGraph N' M')
    (F : Finset (Fin N × Fin M)) (u' : Fin N' × Fin M') :
    u' ∉ F.map φ.toEquiv.toEmbedding ↔ φ.symm u' ∉ F := by
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, not_exists, not_and]
  exact ⟨fun h hm ↦ h _ hm (φ.apply_symm_apply u'), fun h a ha hfa ↦ h (by simpa [← hfa] using ha)⟩
/-- Evaluation of `payoff` on a pushed-forward configuration `S ∘ φ.symm` at `u'`. -/
theorem payoff_comp_iso_symm (pm : PayoffMatrix) {N M N' M' : ℕ}
    (φ : SimpleGraph.toroidalGridGraph N M ≃g SimpleGraph.toroidalGridGraph N' M')
    (S : StrategyConfig N M) (u' : Fin N' × Fin M') :
    payoff pm (S ∘ φ.symm) u' = payoff pm S (φ.symm u') := by
  simpa using payoff_map_iso pm φ S (φ.symm u')
/-- Evaluation of `coopNeighborCount` on a pushed-forward configuration `S ∘ φ.symm` at `u'`. -/
theorem coopNeighborCount_comp_iso_symm {N M N' M' : ℕ}
    (φ : SimpleGraph.toroidalGridGraph N M ≃g SimpleGraph.toroidalGridGraph N' M')
    (S : StrategyConfig N M) (u' : Fin N' × Fin M') :
    coopNeighborCount (S ∘ φ.symm) u' = coopNeighborCount S (φ.symm u') := by
  simpa using coopNeighborCount_map_iso φ S (φ.symm u')

/-- Flipping a vertex `a` not adjacent to `u` leaves `coopNeighborCount` at `u` unchanged. -/
theorem coopNeighborCount_flip_of_not_adj {N M : ℕ} {S S₁ : StrategyConfig N M}
    {a u : Fin N × Fin M} (hS₁ : ∀ x, S₁ x = if x = a then Strategy.C else S x)
    (hnot : ¬ (SimpleGraph.toroidalGridGraph N M).Adj u a) :
    coopNeighborCount S₁ u = coopNeighborCount S u := by
  rw [coopNeighborCount_def, coopNeighborCount_def]; congr 1; ext v
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  exact and_congr_right fun huv ↦ by
    rw [hS₁ v]; split_ifs with h <;> [exact False.elim (hnot (h ▸ huv)); rfl]
/-- Flipping an adjacent defector `a` to cooperation increments `coopNeighborCount` at `d`. -/
theorem coopNeighborCount_flip_of_adj {N M : ℕ} {S S₁ : StrategyConfig N M}
    {a d : Fin N × Fin M} (hS₁ : ∀ x, S₁ x = if x = a then Strategy.C else S x)
    (haD : S a = Strategy.D) (hadj : (SimpleGraph.toroidalGridGraph N M).Adj d a) :
    coopNeighborCount S₁ d = coopNeighborCount S d + 1 := by
  rw [coopNeighborCount_def, coopNeighborCount_def]
  have ha_not : a ∉ ((SimpleGraph.toroidalGridGraph N M).neighborFinset d).filter
      (fun v ↦ S v = Strategy.C) := fun h ↦
    Strategy.noConfusion (haD.symm.trans (Finset.mem_filter.mp h).2)
  have hfilt : (((SimpleGraph.toroidalGridGraph N M).neighborFinset d).filter
      (fun v ↦ S₁ v = Strategy.C)) = insert a (((SimpleGraph.toroidalGridGraph N M).neighborFinset
        d).filter (fun v ↦ S v = Strategy.C)) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_insert, SimpleGraph.mem_neighborFinset, hS₁ v]
    by_cases hva : v = a <;> [subst hva; simp [hva]]
    simp only [hadj, haD, ite_true, and_self, true_and, reduceCtorEq, or_false]
  rw [hfilt, Finset.card_insert_of_notMem ha_not]

/-- Single-vertex two-step flip primitive via `p₀` and adjacent defector hub `d`. -/
theorem twoStep_flip_single_lt {pm : PayoffMatrix} {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hpm : IsConvergentPayoff pm) {F : Finset (Fin N × Fin M)} {S : StrategyConfig N M}
    (hfix : IsGreedyFixed pm F S) (a p₀ d u₀ : Fin N × Fin M) (haF : a ∉ F) (hu₀F : u₀ ∉ F)
    (had : a ≠ d) (ha_adj : (SimpleGraph.toroidalGridGraph N M).Adj a p₀)
    (hp₀C : S p₀ = Strategy.C) (ha_lt : payoff pm S a < payoff pm S p₀) (hdD : S d = Strategy.D)
    (hda : (SimpleGraph.toroidalGridGraph N M).Adj d a)
    (hdu₀ : (SimpleGraph.toroidalGridGraph N M).Adj d u₀) (hu₀C : S u₀ = Strategy.C)
    (hpay : ∀ S₁ : StrategyConfig N M, (∀ x, S₁ x = if x = a then Strategy.C else S x) →
      S₁ d = Strategy.D → payoff pm S₁ u₀ < payoff pm S₁ d ∧ payoff pm S₁ a < payoff pm S₁ d) :
    HasTwoStepReduce pm F S := by
  refine coopCount_lt_of_twoStep_flip hN hM hpm hfix {a} (fun _ ↦ p₀)
    (by simpa using haF) (by simpa using ha_adj) (by simpa using hp₀C)
    (by simpa using ha_lt) fun S₁ hS₁ ↦ ?_
  have hS₁' : ∀ x, S₁ x = if x = a then Strategy.C else S x := fun x ↦ by simpa using hS₁ x
  have hdD₁ : S₁ d = Strategy.D := by rw [hS₁' d, ite_eq_right had.symm, hdD]
  obtain ⟨hu₀_lt, ha_lt₁⟩ := hpay S₁ hS₁' hdD₁
  refine ⟨fun x hx ↦ ?_, u₀, hu₀C, greedyStep_defect_of_adj_gt hu₀F hdu₀.symm hdD₁ hu₀_lt⟩
  rw [Finset.mem_singleton.mp hx]; exact greedyStep_defect_of_adj_gt haF hda.symm hdD₁ ha_lt₁
/-- Equal-payoff mixed-edge two-step flip primitive when `payoff pm S d = payoff pm S u₀`. -/
theorem twoStep_flip_single_eq {pm : PayoffMatrix} {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hpm : IsConvergentPayoff pm) {F : Finset (Fin N × Fin M)} {S : StrategyConfig N M}
    (hfix : IsGreedyFixed pm F S) (a p₀ d u₀ : Fin N × Fin M) (haF : a ∉ F) (hu₀F : u₀ ∉ F)
    (had : a ≠ d) (ha_adj : (SimpleGraph.toroidalGridGraph N M).Adj a p₀) (haD : S a = Strategy.D)
    (hp₀C : S p₀ = Strategy.C) (ha_lt : payoff pm S a < payoff pm S p₀) (hdD : S d = Strategy.D)
    (hda : (SimpleGraph.toroidalGridGraph N M).Adj d a)
    (hdu₀ : (SimpleGraph.toroidalGridGraph N M).Adj d u₀) (hu₀C : S u₀ = Strategy.C)
    (hnot_adj : ¬ (SimpleGraph.toroidalGridGraph N M).Adj u₀ a)
    (heq_pay : payoff pm S d = payoff pm S u₀) (hca : coopNeighborCount S a ≤ 2) :
    HasTwoStepReduce pm F S := by
  refine twoStep_flip_single_lt hN hM hpm hfix a p₀ d u₀ haF hu₀F had ha_adj hp₀C ha_lt
    hdD hda hdu₀ hu₀C fun S₁ hS₁ hdD₁ ↦ ?_
  have hu₀C₁ : S₁ u₀ = Strategy.C := by
    rw [hS₁ u₀, ite_eq_right (fun h ↦ Strategy.noConfusion (hu₀C.symm.trans (h ▸ haD))), hu₀C]
  have haC₁ : S₁ a = Strategy.C := by rw [hS₁ a, ite_eq_left rfl]
  have hkd₁ := coopNeighborCount_flip_of_adj hS₁ haD hda
  have hpay_d := defect_payoff_strictMono hpm hdD hdD₁ (by omega)
  have hpay_u₀ : payoff pm S₁ u₀ = payoff pm S u₀ := by
    rw [payoff_coop pm S₁ u₀ hu₀C₁, payoff_coop pm S u₀ hu₀C,
      coopNeighborCount_flip_of_not_adj hS₁ hnot_adj]
  have h1d := one_le_coopNeighborCount_of_adj_coop S hdu₀.symm hu₀C
  have h2a : coopNeighborCount S₁ a ≤ 2 :=
    (coopNeighborCount_flip_of_not_adj hS₁
      ((SimpleGraph.toroidalGridGraph N M).loopless.irrefl a)).symm ▸ hca
  exact ⟨by linarith, coop_le_two_lt_defect_ge_two hpm haC₁ h2a hdD₁ (by omega)⟩

/-- Three-cooperator hub single-flip primitive (`a, b, u₀` adjacent to defector hub `d`). -/
theorem twoStep_flip_single_three_hub {pm : PayoffMatrix} {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hpm : IsConvergentPayoff pm) {F : Finset (Fin N × Fin M)} {S : StrategyConfig N M}
    (hfix : IsGreedyFixed pm F S) (a p₀ d b u₀ : Fin N × Fin M) (haF : a ∉ F) (hu₀F : u₀ ∉ F)
    (had : a ≠ d) (hab : a ≠ b) (hau₀ : a ≠ u₀) (hbu₀ : b ≠ u₀)
    (ha_adj : (SimpleGraph.toroidalGridGraph N M).Adj a p₀) (hp₀C : S p₀ = Strategy.C)
    (ha_lt : payoff pm S a < payoff pm S p₀) (hdD : S d = Strategy.D)
    (hda : (SimpleGraph.toroidalGridGraph N M).Adj d a)
    (hdb : (SimpleGraph.toroidalGridGraph N M).Adj d b)
    (hdu₀ : (SimpleGraph.toroidalGridGraph N M).Adj d u₀)
    (hbC : S b = Strategy.C) (hu₀C : S u₀ = Strategy.C) : HasTwoStepReduce pm F S := by
  refine twoStep_flip_single_lt hN hM hpm hfix a p₀ d u₀ haF hu₀F had ha_adj hp₀C ha_lt
    hdD hda hdu₀ hu₀C fun S₁ hS₁ hdD₁ ↦ ?_
  have haC₁ : S₁ a = Strategy.C := by rw [hS₁ a, ite_eq_left rfl]
  have hbC₁ : S₁ b = Strategy.C := by rw [hS₁ b, ite_eq_right hab.symm, hbC]
  have hu₀C₁ : S₁ u₀ = Strategy.C := by rw [hS₁ u₀, ite_eq_right hau₀.symm, hu₀C]
  have hkd := three_le_coopNeighborCount_of_mem S₁ d a b u₀ hab hau₀ hbu₀
    ⟨hda, haC₁⟩ ⟨hdb, hbC₁⟩ ⟨hdu₀, hu₀C₁⟩
  exact ⟨coop_le_three_lt_defect_ge_three hpm hu₀C₁
      (coopNeighborCount_le_three_of_adj_defect hN hM S₁ hdu₀.symm hdD₁) hdD₁ hkd,
    coop_le_three_lt_defect_ge_three hpm haC₁
      (coopNeighborCount_le_three_of_adj_defect hN hM S₁ hda.symm hdD₁) hdD₁ hkd⟩
/-- Three-cooperator hub pair-flip primitive (`a₁, a₂, u₀` adjacent to defector hub `d`). -/
theorem twoStep_flip_pair_three_hub {pm : PayoffMatrix} {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hpm : IsConvergentPayoff pm) {F : Finset (Fin N × Fin M)} {S : StrategyConfig N M}
    (hfix : IsGreedyFixed pm F S) (a₁ a₂ p₁ p₂ d u₀ : Fin N × Fin M) (ha₁₂ : a₁ ≠ a₂)
    (ha₁F : a₁ ∉ F) (ha₂F : a₂ ∉ F) (hu₀F : u₀ ∉ F) (ha₁d : a₁ ≠ d) (ha₂d : a₂ ≠ d)
    (ha₁u₀ : a₁ ≠ u₀) (ha₂u₀ : a₂ ≠ u₀) (ha₁_adj : (SimpleGraph.toroidalGridGraph N M).Adj a₁ p₁)
    (hp₁C : S p₁ = Strategy.C) (ha₁_lt : payoff pm S a₁ < payoff pm S p₁)
    (ha₂_adj : (SimpleGraph.toroidalGridGraph N M).Adj a₂ p₂) (hp₂C : S p₂ = Strategy.C)
    (ha₂_lt : payoff pm S a₂ < payoff pm S p₂) (hdD : S d = Strategy.D)
    (hda₁ : (SimpleGraph.toroidalGridGraph N M).Adj d a₁)
    (hda₂ : (SimpleGraph.toroidalGridGraph N M).Adj d a₂)
    (hdu₀ : (SimpleGraph.toroidalGridGraph N M).Adj d u₀) (hu₀C : S u₀ = Strategy.C) :
    HasTwoStepReduce pm F S := by
  let p : Fin N × Fin M → Fin N × Fin M := fun x ↦ if x = a₁ then p₁ else p₂
  refine coopCount_lt_of_twoStep_flip hN hM hpm hfix {a₁, a₂} p
    (fun a ha ↦ by rcases Finset.mem_insert.mp ha with rfl | h <;>
      [exact ha₁F; exact (Finset.mem_singleton.mp h) ▸ ha₂F])
    (fun a ha ↦ by rcases Finset.mem_insert.mp ha with rfl | h <;> [simpa [p] using ha₁_adj;
      exact (Finset.mem_singleton.mp h) ▸ by simpa [p, ite_eq_right ha₁₂.symm] using ha₂_adj])
    (fun a ha ↦ by rcases Finset.mem_insert.mp ha with rfl | h <;> [simpa [p] using hp₁C;
      exact (Finset.mem_singleton.mp h) ▸ by simpa [p, ite_eq_right ha₁₂.symm] using hp₂C])
    (fun a ha ↦ by rcases Finset.mem_insert.mp ha with rfl | h <;> [simpa [p] using ha₁_lt;
      exact (Finset.mem_singleton.mp h) ▸ by simpa [p, ite_eq_right ha₁₂.symm] using ha₂_lt])
    fun S₁ hS₁ ↦ ?_
  have hdD₁ : S₁ d = Strategy.D := by
    rw [hS₁ d, ite_eq_right (by simp [ha₁d.symm, ha₂d.symm]), hdD]
  have ha₁C₁ : S₁ a₁ = Strategy.C := by rw [hS₁ a₁, ite_eq_left (by simp)]
  have ha₂C₁ : S₁ a₂ = Strategy.C := by rw [hS₁ a₂, ite_eq_left (by simp)]
  have hu₀C₁ : S₁ u₀ = Strategy.C := by
    rw [hS₁ u₀, ite_eq_right (by simp [ha₁u₀.symm, ha₂u₀.symm]), hu₀C]
  have hkd := three_le_coopNeighborCount_of_mem S₁ d a₁ a₂ u₀ ha₁₂ ha₁u₀ ha₂u₀
    ⟨hda₁, ha₁C₁⟩ ⟨hda₂, ha₂C₁⟩ ⟨hdu₀, hu₀C₁⟩
  have hstep2 : ∀ z, z ∉ F → S₁ z = Strategy.C → (SimpleGraph.toroidalGridGraph N M).Adj z d →
      fixedCegStep pm F S₁ (greedyDefectionControl pm S₁) z = Strategy.D := fun z hzF hzC hzd ↦
    greedyStep_defect_of_adj_gt hzF hzd hdD₁ (coop_le_three_lt_defect_ge_three hpm hzC
      (coopNeighborCount_le_three_of_adj_defect hN hM S₁ hzd hdD₁) hdD₁ hkd)
  refine ⟨fun a ha ↦ ?_, u₀, hu₀C, hstep2 u₀ hu₀F hu₀C₁ hdu₀.symm⟩
  rcases Finset.mem_insert.mp ha with rfl | h <;>
    [exact hstep2 a ha₁F ha₁C₁ hda₁.symm;
     exact (Finset.mem_singleton.mp h) ▸ hstep2 a₂ ha₂F ha₂C₁ hda₂.symm]

/-- Toroidal coordinate-frame normalization mapping `u` and orthogonal neighbors `v, w` to
`(0, 0)`, `(0, 1)`, and `(1, 0)` on an isomorphic $N' \times M'$ toroidal grid ($N', M' \ge 3$). -/
theorem exists_toroidalGridIso_frame_zero_one {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    {u v w : Fin N × Fin M} (huv : (SimpleGraph.toroidalGridGraph N M).Adj u v)
    (huw : (SimpleGraph.toroidalGridGraph N M).Adj u w) (hvw : v.1 ≠ w.1 ∧ v.2 ≠ w.2) :
    ∃ N' M' : ℕ, ∃ _ : NeZero N', ∃ _ : NeZero M', 3 ≤ N' ∧ 3 ≤ M' ∧
      ∃ φ : SimpleGraph.toroidalGridGraph N M ≃g SimpleGraph.toroidalGridGraph N' M',
        φ u = (0, 0) ∧ φ v = (0, 1) ∧ φ w = (1, 0) := by
  obtain ⟨N', M', hNM', φ, hu, hv, hw⟩ :=
    SimpleGraph.exists_toroidalGridIso_frame hN hM huv huw hvw
  have hN' : 3 ≤ N' := by rcases hNM' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hM' : 3 ≤ M' := by rcases hNM' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  let hnzN : NeZero N' := ⟨by omega⟩; let hnzM : NeZero M' := ⟨by omega⟩
  have h1N' : (⟨1, by omega⟩ : Fin N') = 1 := Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < N')).symm
  have h1M' : (⟨1, by omega⟩ : Fin M') = 1 := Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < M')).symm
  exact ⟨N', M', hnzN, hnzM, hN', hM', φ, hu, by simpa [h1M'] using hv, by simpa [h1N'] using hw⟩
/-- Any vertex `u` with $1 \le \text{coopNeighborCount } S\, u \le 3$ has an orthogonal pair of
neighbors `v, w` (`v.1 ≠ w.1` and `v.2 ≠ w.2`) with `S v = Strategy.D` and `S w = Strategy.C`. -/
theorem exists_orth_coop_defect_neighbors {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (S : StrategyConfig N M) (u : Fin N × Fin M)
    (hlo : 1 ≤ coopNeighborCount S u) (hhi : coopNeighborCount S u ≤ 3) :
    ∃ v w : Fin N × Fin M, (SimpleGraph.toroidalGridGraph N M).Adj u v ∧ S v = Strategy.D ∧
      (SimpleGraph.toroidalGridGraph N M).Adj u w ∧ S w = Strategy.C ∧ v.1 ≠ w.1 ∧ v.2 ≠ w.2 := by
  let : NeZero N := u.1.neZero; let : NeZero M := u.2.neZero
  have ha₁ : (SimpleGraph.toroidalGridGraph N M).Adj u (u.1 + 1, u.2) :=
    Or.inl ⟨SimpleGraph.cycleStep_add_one (by omega) u.1, rfl⟩
  have ha₂ : (SimpleGraph.toroidalGridGraph N M).Adj u (u.1 - 1, u.2) :=
    Or.inl ⟨SimpleGraph.cycleStep_sub_one (by omega) u.1, rfl⟩
  have hb₁ : (SimpleGraph.toroidalGridGraph N M).Adj u (u.1, u.2 + 1) :=
    Or.inr ⟨rfl, SimpleGraph.cycleStep_add_one (by omega) u.2⟩
  have hb₂ : (SimpleGraph.toroidalGridGraph N M).Adj u (u.1, u.2 - 1) :=
    Or.inr ⟨rfl, SimpleGraph.cycleStep_sub_one (by omega) u.2⟩
  have h1N := TauCeti.add_one_ne_self (by omega) u.1
  have h2N := TauCeti.sub_one_ne_self (by omega) u.1
  have h1M := TauCeti.add_one_ne_self (by omega) u.2
  have h2M := TauCeti.sub_one_ne_self (by omega) u.2
  rw [coopNeighborCount_eq_four_neighbors hN hM S u] at hlo hhi
  cases hs1 : S (u.1 + 1, u.2) <;> cases hs2 : S (u.1 - 1, u.2) <;>
    cases hs3 : S (u.1, u.2 + 1) <;> cases hs4 : S (u.1, u.2 - 1) <;>
    simp [hs1, hs2, hs3, hs4] at hlo hhi
  all_goals first
    | exact ⟨_, _, hb₂, hs4, ha₁, hs1, h1N.symm, h2M⟩
    | exact ⟨_, _, hb₁, hs3, ha₁, hs1, h1N.symm, h1M⟩
    | exact ⟨_, _, ha₂, hs2, hb₁, hs3, h2N, h1M.symm⟩
    | exact ⟨_, _, ha₁, hs1, hb₁, hs3, h1N, h1M.symm⟩
    | exact ⟨_, _, hb₂, hs4, ha₂, hs2, h2N.symm, h2M⟩
    | exact ⟨_, _, hb₁, hs3, ha₂, hs2, h2N.symm, h1M⟩
    | exact ⟨_, _, ha₁, hs1, hb₂, hs4, h1N, h2M.symm⟩

/-- Two-step reduction primitive on a $2 \times 2$ square `(0, 0), (1, 0), (0, 1), (1, 1)` outside
`F` with cooperators at `(0, 0), (1, 0)` and defectors at `(0, 1), (1, 1)`. -/
theorem twoStep_reduce_square {pm : PayoffMatrix} {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 3 ≤ N) (hM : 3 ≤ M) (hpm : IsConvergentPayoff pm)
    {F : Finset (Fin N × Fin M)} {S : StrategyConfig N M} (hfix : IsGreedyFixed pm F S)
    (h00F : (0, 0) ∉ F) (h10F : (1, 0) ∉ F) (h01F : (0, 1) ∉ F) (h11F : (1, 1) ∉ F)
    (h00C : S (0, 0) = Strategy.C) (h10C : S (1, 0) = Strategy.C)
    (h01D : S (0, 1) = Strategy.D) (h11D : S (1, 1) = Strategy.D)
    (hk00 : coopNeighborCount S (0, 0) ≤ 2) (hk01 : coopNeighborCount S (0, 1) = 1)
    (hlt01 : payoff pm S (0, 1) < payoff pm S (0, 0)) : HasTwoStepReduce pm F S := by
  have h1N := fin_one_ne_zero hN; have h1M := fin_one_ne_zero hM
  have h11_01 : ((1, 1) : Fin N × Fin M) ≠ (0, 1) := fun h ↦ h1N (congrArg Prod.fst h)
  have h11_00 : ((1, 1) : Fin N × Fin M) ≠ (0, 0) := fun h ↦ h1N (congrArg Prod.fst h)
  rcases lt_or_eq_of_le (greedyFixed_payoff_le_of_adj hfix h10F h10C (adj10_11 hM) h11D) with
      hlt11 | heq11
  · have hk11 : coopNeighborCount S (1, 1) ≤ 2 := by
      by_contra hgt; exact (not_lt.mpr hlt11.le) (coop_le_three_lt_defect_ge_three hpm h10C
        (coopNeighborCount_le_three_of_adj_defect hN hM S (adj10_11 hM) h11D) h11D (by omega))
    refine twoStep_flip_single_lt hN hM hpm hfix (1, 1) (1, 0) (0, 1) (0, 0) h11F h00F
      h11_01 (adj10_11 hM).symm h10C hlt11 h01D (adj01_11 hN) (adj00_01 hM).symm h00C
      fun S₁ hS₁ hdD₁ ↦ ?_
    have hu₀C₁ : S₁ (0, 0) = Strategy.C := by rw [hS₁ (0, 0), ite_eq_right h11_00.symm, h00C]
    have haC₁ : S₁ (1, 1) = Strategy.C := by rw [hS₁ (1, 1), ite_eq_left rfl]
    have hkd₁ : 2 ≤ coopNeighborCount S₁ (0, 1) := by
      rw [coopNeighborCount_flip_of_adj hS₁ h11D (adj01_11 hN), hk01]
    have hku₀₁ : coopNeighborCount S₁ (0, 0) ≤ 2 := by
      rwa [coopNeighborCount_flip_of_not_adj hS₁ (not_adj_zero_diag h1N h1M)]
    have hka₁ : coopNeighborCount S₁ (1, 1) ≤ 2 := (coopNeighborCount_flip_of_not_adj hS₁
      ((SimpleGraph.toroidalGridGraph N M).loopless.irrefl (1, 1))).symm ▸ hk11
    exact ⟨coop_le_two_lt_defect_ge_two hpm hu₀C₁ hku₀₁ hdD₁ hkd₁,
      coop_le_two_lt_defect_ge_two hpm haC₁ hka₁ hdD₁ hkd₁⟩
  · exact twoStep_flip_single_eq hN hM hpm hfix (0, 1) (0, 0) (1, 1) (1, 0)
      h01F h10F h11_01.symm (adj00_01 hM).symm h01D h00C hlt01 h11D (adj01_11 hN).symm
      (adj10_11 hM).symm h10C (not_adj_diag_one h1N h1M) heq11 (by omega)
/-- Isomorphism-pulled-back variant of `twoStep_reduce_square` along `ψ`. -/
theorem twoStep_reduce_square_of_iso {pm : PayoffMatrix} {N M N' M' : ℕ}
    [NeZero N'] [NeZero M'] (hN : 3 ≤ N) (hM : 3 ≤ M) (hN' : 3 ≤ N') (hM' : 3 ≤ M')
    (hpm : IsConvergentPayoff pm)
    (ψ : SimpleGraph.toroidalGridGraph N M ≃g SimpleGraph.toroidalGridGraph N' M')
    {F : Finset (Fin N × Fin M)} {S : StrategyConfig N M} (hfix : IsGreedyFixed pm F S)
    (h00F : ψ.symm (0, 0) ∉ F) (h10F : ψ.symm (1, 0) ∉ F)
    (h01F : ψ.symm (0, 1) ∉ F) (h11F : ψ.symm (1, 1) ∉ F)
    (h00C : S (ψ.symm (0, 0)) = Strategy.C) (h10C : S (ψ.symm (1, 0)) = Strategy.C)
    (h01D : S (ψ.symm (0, 1)) = Strategy.D) (h11D : S (ψ.symm (1, 1)) = Strategy.D)
    (hk00 : coopNeighborCount S (ψ.symm (0, 0)) ≤ 2)
    (hk01 : coopNeighborCount S (ψ.symm (0, 1)) = 1)
    (hlt01 : payoff pm S (ψ.symm (0, 1)) < payoff pm S (ψ.symm (0, 0))) :
    HasTwoStepReduce pm F S := by
  refine exists_twoStep_reduce_of_iso ψ (twoStep_reduce_square hN' hM' hpm
    ((isGreedyFixed_map_iso pm hN hM ψ F S).mpr hfix)
    ((notMem_map_iso_iff ψ F (0, 0)).mpr h00F) ((notMem_map_iso_iff ψ F (1, 0)).mpr h10F)
    ((notMem_map_iso_iff ψ F (0, 1)).mpr h01F) ((notMem_map_iso_iff ψ F (1, 1)).mpr h11F)
    h00C h10C h01D h11D ?_ ?_ ?_)
  exacts [by rwa [coopNeighborCount_comp_iso_symm ψ], by rwa [coopNeighborCount_comp_iso_symm ψ],
    by rwa [payoff_comp_iso_symm pm ψ, payoff_comp_iso_symm pm ψ]]

/-- In a greedy-fixed configuration under `IsConvergentPayoff`, if an uncontrolled cooperator `u`
with `≤ 2` cooperating neighbors has payoff `> p3 + 3 * p4`, then every adjacent defector `d` has
`coopNeighborCount S d = 1` and `payoff pm S d < payoff pm S u`. -/
theorem defect_neighbor_coopCount_eq_one_of_le_two {pm : PayoffMatrix} {N M : ℕ}
    (hpm : IsConvergentPayoff pm) {F : Finset (Fin N × Fin M)} {S : StrategyConfig N M}
    (hfix : IsGreedyFixed pm F S) {u d : Fin N × Fin M} (huF : u ∉ F) (huC : S u = Strategy.C)
    (hku : coopNeighborCount S u ≤ 2) (hpay : pm.p3 + 3 * pm.p4 < payoff pm S u)
    (hud : (SimpleGraph.toroidalGridGraph N M).Adj u d) (hdD : S d = Strategy.D) :
    coopNeighborCount S d = 1 ∧ payoff pm S d < payoff pm S u := by
  have hle := greedyFixed_payoff_le_of_adj hfix huF huC hud hdD
  have h1d := one_le_coopNeighborCount_of_adj_coop S hud huC
  have hk1 : coopNeighborCount S d = 1 := by
    by_contra hne; exact (not_lt.mpr hle) (coop_le_two_lt_defect_ge_two hpm huC hku hdD (by omega))
  have hpay_d : payoff pm S d = pm.p3 + 3 * pm.p4 := by rw [payoff_defect pm S d hdD, hk1]; ring
  exact ⟨hk1, hpay_d ▸ hpay⟩

end TwoStepPrimitives

end Papers.arxiv_2306_16628
