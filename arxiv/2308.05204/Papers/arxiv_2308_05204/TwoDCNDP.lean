module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faraz Khoshbakhtian, Hamidreza Validi,
   Mario Ventresca, Dionne Aleman, "Optimal design of vaccination policies: A case study for
   Newfoundland and Labrador", arXiv:2308.05204, https://arxiv.org/abs/2308.05204. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05204.CombinatorialDCNDP

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Disaggregated and Aggregated 2-DCNDP MIP Formulations

Formalization of the disaggregated and aggregated mixed-integer programming (MIP) formulations
for the 2-hop Distance-Based Critical Node Detection Problem (2-DCNDP), validity of the
aggregated common-neighbor inequalities, equivalence with disaggregated inequalities on integer
solutions, and exact equivalence with combinatorial 2-DCNDP.

## Main declarations

- Disaggregated and aggregated 2-DCNDP formulations: `IsTwoDCNDPDisaggFeasible`,
  `IsTwoDCNDPLPRelaxFeasible`, `isTwoDCNDPDisaggFeasible_iff_lpRelax_and_binary`,
  `twoDCNDPObj`, `aggregatedIneqHolds`, `IsTwoDCNDPAggFeasible`,
  `IsTwoDCNDPAggIntFeasible`.
- Validity and equivalence of aggregated inequalities: `aggregatedIneqHolds_of_lpRelaxFeasible`,
  `isTwoDCNDPAggFeasible_of_disaggFeasible`, `isTwoDCNDPDisaggFeasible_of_aggIntFeasible`,
  `isTwoDCNDPDisaggInt_iff_aggIntFeasible`.
- Combinatorial 2-DCNDP equivalence: `twoDCNDPSolOfFinset`,
  `isTwoDCNDPDisaggFeasible_solOfFinset`, `isTwoDCNDPAggIntFeasible_solOfFinset`,
  `twoDCNDPObj_solOfFinset`, `isDCNDPFeasible_deletedVerticesOfVec_two`,
  `dcndpObjective_two_le_twoDCNDPObj`, `exists_twoDCNDPDisaggFeasible_obj_le_iff`,
  `exists_twoDCNDPAggIntFeasible_obj_le_iff`, `IsTwoDCNDPDisaggOptimal`,
  `isDCNDPOptimal_two_of_isTwoDCNDPDisaggOptimal`, `isTwoDCNDPDisaggOptimal_solOfFinset`.

## Source correspondence

`main.tex` (`arXiv:2308.05204`, Section 2.2):
- Disaggregated 2-DCNDP MIP `\eqref{2-dcnp}` (`\eqref{dcnp00}`–`\eqref{dcnp05}`):
  `IsTwoDCNDPDisaggFeasible`, `IsTwoDCNDPLPRelaxFeasible`, `twoDCNDPObj`,
  `IsTwoDCNDPDisaggOptimal`.
- Aggregated inequalities `\eqref{aggregated_ineq}`: `aggregatedIneqHolds`,
  `IsTwoDCNDPAggFeasible`, `IsTwoDCNDPAggIntFeasible`.
- Lemma `\ref{validity}` (validity of `\eqref{aggregated_ineq}`):
  `aggregatedIneqHolds_of_lpRelaxFeasible`, `isTwoDCNDPAggFeasible_of_disaggFeasible`.
- Lemma `\ref{implied_ineq}` (aggregated inequalities imply `\eqref{dcnp01}` on integer points):
  `isTwoDCNDPDisaggFeasible_of_aggIntFeasible`.
- Theorem 1 (replacing `\eqref{dcnp01}` by `\eqref{aggregated_ineq}`):
  `isTwoDCNDPDisaggInt_iff_aggIntFeasible`, `exists_twoDCNDPAggIntFeasible_obj_le_iff`.
- Equivalence with combinatorial 2-DCNDP: `twoDCNDPSolOfFinset`,
  `exists_twoDCNDPDisaggFeasible_obj_le_iff`, `isDCNDPOptimal_two_of_isTwoDCNDPDisaggOptimal`,
  `isTwoDCNDPDisaggOptimal_solOfFinset`.
-/

@[expose] public section

namespace Papers.arxiv_2308_05204

open Finset SimpleGraph Set

/-! ### Disaggregated and Aggregated 2-DCNDP MIP Formulations -/

/-- Feasibility of `(x, y)` for the disaggregated 2-DCNDP MIP formulation. -/
def IsTwoDCNDPDisaggFeasible {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℝ)
    (p : (edgeSquaredSet G → ℝ) × (V → ℝ)) : Prop :=
  (∀ (u v : V) (h : s(u, v) ∈ edgeSquaredSet G \ G.edgeSet),
      ∀ i ∈ G.commonNeighbors u v, 1 - p.2 u - p.2 v - p.2 i ≤ p.1 ⟨s(u, v), h.1⟩) ∧
    (∀ (u v : V) (huv : G.Adj u v),
      1 - p.2 u - p.2 v ≤ p.1 ⟨s(u, v), edgeSet_subset_edgeSquaredSet G huv⟩) ∧
    (∑ v : V, p.2 v ≤ b) ∧
    (∀ v : V, p.2 v = 0 ∨ p.2 v = 1) ∧
    (∀ e : edgeSquaredSet G, 0 ≤ p.1 e)

theorem isTwoDCNDPDisaggFeasible_def {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℝ)
    (p : (edgeSquaredSet G → ℝ) × (V → ℝ)) :
    IsTwoDCNDPDisaggFeasible G b p =
      ((∀ (u v : V) (h : s(u, v) ∈ edgeSquaredSet G \ G.edgeSet),
          ∀ i ∈ G.commonNeighbors u v, 1 - p.2 u - p.2 v - p.2 i ≤ p.1 ⟨s(u, v), h.1⟩) ∧
        (∀ (u v : V) (huv : G.Adj u v),
          1 - p.2 u - p.2 v ≤ p.1 ⟨s(u, v), edgeSet_subset_edgeSquaredSet G huv⟩) ∧
        (∑ v : V, p.2 v ≤ b) ∧
        (∀ v : V, p.2 v = 0 ∨ p.2 v = 1) ∧
        (∀ e : edgeSquaredSet G, 0 ≤ p.1 e)) := rfl

theorem isTwoDCNDPDisaggFeasible_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℝ)
    (p : (edgeSquaredSet G → ℝ) × (V → ℝ)) :
    IsTwoDCNDPDisaggFeasible G b p ↔
      (∀ (u v : V) (h : s(u, v) ∈ edgeSquaredSet G \ G.edgeSet),
          ∀ i ∈ G.commonNeighbors u v, 1 - p.2 u - p.2 v - p.2 i ≤ p.1 ⟨s(u, v), h.1⟩) ∧
        (∀ (u v : V) (huv : G.Adj u v),
          1 - p.2 u - p.2 v ≤ p.1 ⟨s(u, v), edgeSet_subset_edgeSquaredSet G huv⟩) ∧
        (∑ v : V, p.2 v ≤ b) ∧
        (∀ v : V, p.2 v = 0 ∨ p.2 v = 1) ∧
        (∀ e : edgeSquaredSet G, 0 ≤ p.1 e) := Iff.rfl

/-- Feasibility of `(x, y)` for the LP relaxation of the disaggregated 2-DCNDP formulation. -/
def IsTwoDCNDPLPRelaxFeasible {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℝ)
    (p : (edgeSquaredSet G → ℝ) × (V → ℝ)) : Prop :=
  (∀ (u v : V) (h : s(u, v) ∈ edgeSquaredSet G \ G.edgeSet),
      ∀ i ∈ G.commonNeighbors u v, 1 - p.2 u - p.2 v - p.2 i ≤ p.1 ⟨s(u, v), h.1⟩) ∧
    (∀ (u v : V) (huv : G.Adj u v),
      1 - p.2 u - p.2 v ≤ p.1 ⟨s(u, v), edgeSet_subset_edgeSquaredSet G huv⟩) ∧
    (∑ v : V, p.2 v ≤ b) ∧
    (∀ v : V, 0 ≤ p.2 v ∧ p.2 v ≤ 1) ∧
    (∀ e : edgeSquaredSet G, 0 ≤ p.1 e)

theorem isTwoDCNDPLPRelaxFeasible_def {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℝ)
    (p : (edgeSquaredSet G → ℝ) × (V → ℝ)) :
    IsTwoDCNDPLPRelaxFeasible G b p =
      ((∀ (u v : V) (h : s(u, v) ∈ edgeSquaredSet G \ G.edgeSet),
          ∀ i ∈ G.commonNeighbors u v, 1 - p.2 u - p.2 v - p.2 i ≤ p.1 ⟨s(u, v), h.1⟩) ∧
        (∀ (u v : V) (huv : G.Adj u v),
          1 - p.2 u - p.2 v ≤ p.1 ⟨s(u, v), edgeSet_subset_edgeSquaredSet G huv⟩) ∧
        (∑ v : V, p.2 v ≤ b) ∧
        (∀ v : V, 0 ≤ p.2 v ∧ p.2 v ≤ 1) ∧
        (∀ e : edgeSquaredSet G, 0 ≤ p.1 e)) := rfl

theorem isTwoDCNDPLPRelaxFeasible_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℝ)
    (p : (edgeSquaredSet G → ℝ) × (V → ℝ)) :
    IsTwoDCNDPLPRelaxFeasible G b p ↔
      (∀ (u v : V) (h : s(u, v) ∈ edgeSquaredSet G \ G.edgeSet),
          ∀ i ∈ G.commonNeighbors u v, 1 - p.2 u - p.2 v - p.2 i ≤ p.1 ⟨s(u, v), h.1⟩) ∧
        (∀ (u v : V) (huv : G.Adj u v),
          1 - p.2 u - p.2 v ≤ p.1 ⟨s(u, v), edgeSet_subset_edgeSquaredSet G huv⟩) ∧
        (∑ v : V, p.2 v ≤ b) ∧
        (∀ v : V, 0 ≤ p.2 v ∧ p.2 v ≤ 1) ∧
        (∀ e : edgeSquaredSet G, 0 ≤ p.1 e) := Iff.rfl

theorem isTwoDCNDPDisaggFeasible_iff_lpRelax_and_binary {V : Type*} [Fintype V]
    (G : SimpleGraph V) (b : ℝ) (p : (edgeSquaredSet G → ℝ) × (V → ℝ)) :
    IsTwoDCNDPDisaggFeasible G b p ↔
      IsTwoDCNDPLPRelaxFeasible G b p ∧ ∀ v : V, p.2 v = 0 ∨ p.2 v = 1 := by
  refine ⟨fun ⟨h1, h2, hbud, hbin, hx⟩ ↦ ⟨⟨h1, h2, hbud, fun v ↦ ?_, hx⟩, hbin⟩,
    fun ⟨⟨h1, h2, hbud, _, hx⟩, hbin⟩ ↦ ⟨h1, h2, hbud, hbin, hx⟩⟩
  rcases hbin v with h0 | h1'
  · simp [h0]
  · simp [h1']

/-- Objective function `∑ e ∈ E^2, x_e` of the 2-DCNDP formulation. -/
noncomputable def twoDCNDPObj {V : Type*} (G : SimpleGraph V) [Fintype (edgeSquaredSet G)]
    (p : (edgeSquaredSet G → ℝ) × (V → ℝ)) : ℝ :=
  ∑ e : edgeSquaredSet G, p.1 e

theorem twoDCNDPObj_def {V : Type*} (G : SimpleGraph V) [Fintype (edgeSquaredSet G)]
    (p : (edgeSquaredSet G → ℝ) × (V → ℝ)) :
    twoDCNDPObj G p = ∑ e : edgeSquaredSet G, p.1 e := rfl

/-- The aggregated valid inequalities over common neighbors for all `{u, v} ∈ E^2 \ E`. -/
def aggregatedIneqHolds {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : (edgeSquaredSet G → ℝ) × (V → ℝ)) : Prop :=
  ∀ (u v : V) (h : s(u, v) ∈ edgeSquaredSet G \ G.edgeSet),
    (∑ i ∈ commonNeighborFinset G u v, (1 - p.2 i)) / (commonNeighborFinset G u v).card -
      p.2 u - p.2 v ≤ p.1 ⟨s(u, v), h.1⟩

theorem aggregatedIneqHolds_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : (edgeSquaredSet G → ℝ) × (V → ℝ)) :
    aggregatedIneqHolds G p =
      (∀ (u v : V) (h : s(u, v) ∈ edgeSquaredSet G \ G.edgeSet),
        (∑ i ∈ commonNeighborFinset G u v, (1 - p.2 i)) / (commonNeighborFinset G u v).card -
          p.2 u - p.2 v ≤ p.1 ⟨s(u, v), h.1⟩) := rfl

/-- Feasibility of `(x, y)` for the aggregated 2-DCNDP MIP formulation. -/
def IsTwoDCNDPAggFeasible {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : ℝ) (p : (edgeSquaredSet G → ℝ) × (V → ℝ)) : Prop :=
  aggregatedIneqHolds G p ∧
    (∀ (u v : V) (huv : G.Adj u v),
      1 - p.2 u - p.2 v ≤ p.1 ⟨s(u, v), edgeSet_subset_edgeSquaredSet G huv⟩) ∧
    (∑ v : V, p.2 v ≤ b) ∧
    (∀ v : V, p.2 v = 0 ∨ p.2 v = 1) ∧
    (∀ e : edgeSquaredSet G, 0 ≤ p.1 e)

theorem isTwoDCNDPAggFeasible_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : ℝ) (p : (edgeSquaredSet G → ℝ) × (V → ℝ)) :
    IsTwoDCNDPAggFeasible G b p =
      (aggregatedIneqHolds G p ∧
        (∀ (u v : V) (huv : G.Adj u v),
          1 - p.2 u - p.2 v ≤ p.1 ⟨s(u, v), edgeSet_subset_edgeSquaredSet G huv⟩) ∧
        (∑ v : V, p.2 v ≤ b) ∧
        (∀ v : V, p.2 v = 0 ∨ p.2 v = 1) ∧
        (∀ e : edgeSquaredSet G, 0 ≤ p.1 e)) := rfl

theorem isTwoDCNDPAggFeasible_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : ℝ) (p : (edgeSquaredSet G → ℝ) × (V → ℝ)) :
    IsTwoDCNDPAggFeasible G b p ↔
      aggregatedIneqHolds G p ∧
        (∀ (u v : V) (huv : G.Adj u v),
          1 - p.2 u - p.2 v ≤ p.1 ⟨s(u, v), edgeSet_subset_edgeSquaredSet G huv⟩) ∧
        (∑ v : V, p.2 v ≤ b) ∧
        (∀ v : V, p.2 v = 0 ∨ p.2 v = 1) ∧
        (∀ e : edgeSquaredSet G, 0 ≤ p.1 e) := Iff.rfl

/-- Integer feasibility of `(x, y)` for the aggregated 2-DCNDP formulation (both `y` binary and
`x` nonnegative integer). -/
def IsTwoDCNDPAggIntFeasible {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : ℝ) (p : (edgeSquaredSet G → ℝ) × (V → ℝ)) : Prop :=
  IsTwoDCNDPAggFeasible G b p ∧ ∀ e : edgeSquaredSet G, ∃ k : ℕ, p.1 e = k

theorem isTwoDCNDPAggIntFeasible_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : ℝ) (p : (edgeSquaredSet G → ℝ) × (V → ℝ)) :
    IsTwoDCNDPAggIntFeasible G b p =
      (IsTwoDCNDPAggFeasible G b p ∧ ∀ e : edgeSquaredSet G, ∃ k : ℕ, p.1 e = k) := rfl

theorem isTwoDCNDPAggIntFeasible_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : ℝ) (p : (edgeSquaredSet G → ℝ) × (V → ℝ)) :
    IsTwoDCNDPAggIntFeasible G b p ↔
      IsTwoDCNDPAggFeasible G b p ∧ ∀ e : edgeSquaredSet G, ∃ k : ℕ, p.1 e = k := Iff.rfl

/-! ### Validity and Integer Equivalence of Aggregated Inequalities -/

/-- Validity of the aggregated inequalities for every LP-relaxation point of 2-DCNDP. -/
theorem aggregatedIneqHolds_of_lpRelaxFeasible {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {b : ℝ} {p : (edgeSquaredSet G → ℝ) × (V → ℝ)}
    (hp : IsTwoDCNDPLPRelaxFeasible G b p) :
    aggregatedIneqHolds G p := by
  intro u v h
  have hpos : (0 : ℝ) < ((commonNeighborFinset G u v).card : ℝ) :=
    Nat.cast_pos.mpr (commonNeighborFinset_card_pos_of_mem_sdiff h)
  have hsum : ∑ i ∈ commonNeighborFinset G u v, (1 - p.2 i) ≤
      ((commonNeighborFinset G u v).card : ℝ) * (p.1 ⟨s(u, v), h.1⟩ + p.2 u + p.2 v) := by
    calc
      ∑ i ∈ commonNeighborFinset G u v, (1 - p.2 i)
        ≤ ∑ _i ∈ commonNeighborFinset G u v, (p.1 ⟨s(u, v), h.1⟩ + p.2 u + p.2 v) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' : i ∈ G.commonNeighbors u v :=
            (coe_commonNeighborFinset G u v) ▸ Finset.mem_coe.mpr hi
          linarith [hp.1 u v h i hi']
      _ = ((commonNeighborFinset G u v).card : ℝ) * (p.1 ⟨s(u, v), h.1⟩ + p.2 u + p.2 v) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hdiv : (∑ i ∈ commonNeighborFinset G u v, (1 - p.2 i)) /
      ((commonNeighborFinset G u v).card : ℝ) ≤ p.1 ⟨s(u, v), h.1⟩ + p.2 u + p.2 v :=
    (div_le_iff₀ hpos).mpr (by linarith)
  linarith

/-- Every disaggregated 2-DCNDP feasible solution satisfies the aggregated formulation. -/
theorem isTwoDCNDPAggFeasible_of_disaggFeasible {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {b : ℝ} {p : (edgeSquaredSet G → ℝ) × (V → ℝ)}
    (hp : IsTwoDCNDPDisaggFeasible G b p) :
    IsTwoDCNDPAggFeasible G b p :=
  ⟨aggregatedIneqHolds_of_lpRelaxFeasible
      ((isTwoDCNDPDisaggFeasible_iff_lpRelax_and_binary G b p).mp hp).1,
    hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩

/-- For integer feasible solutions, the aggregated inequalities imply the disaggregated ones. -/
theorem isTwoDCNDPDisaggFeasible_of_aggIntFeasible {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {b : ℝ} {p : (edgeSquaredSet G → ℝ) × (V → ℝ)}
    (hp : IsTwoDCNDPAggIntFeasible G b p) :
    IsTwoDCNDPDisaggFeasible G b p := by
  obtain ⟨⟨hagg, hadj, hbud, hbin, hx⟩, hint⟩ := hp
  refine ⟨fun u v h i hi ↦ ?_, hadj, hbud, hbin, hx⟩
  have hy_nn (w : V) : 0 ≤ p.2 w := by
    rcases hbin w with h0 | h1'
    · simp [h0]
    · simp [h1']
  obtain ⟨k, hk⟩ := hint ⟨s(u, v), h.1⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hx0 : p.1 ⟨s(u, v), h.1⟩ = 0 := by simpa using hk
    rw [hx0]
    rcases hbin u with hu0 | hu1
    · rcases hbin v with hv0 | hv1
      · have hpos : (0 : ℝ) < ((commonNeighborFinset G u v).card : ℝ) :=
          Nat.cast_pos.mpr (commonNeighborFinset_card_pos_of_mem_sdiff h)
        have hagg_uv := hagg u v h
        rw [hx0, hu0, hv0, sub_zero, sub_zero] at hagg_uv
        have hsum_le : ∑ j ∈ commonNeighborFinset G u v, (1 - p.2 j) ≤ 0 := by
          rcases div_nonpos_iff.mp hagg_uv with ⟨_, hle⟩ | ⟨hle, _⟩
          · linarith
          · exact hle
        have hall1 : ∀ j ∈ commonNeighborFinset G u v, 1 - p.2 j = 0 := by
          have hnonneg : ∀ j ∈ commonNeighborFinset G u v, 0 ≤ 1 - p.2 j := fun j _ ↦ by
            rcases hbin j with hj0 | hj1
            · simp [hj0]
            · simp [hj1]
          have hsum_eq : ∑ j ∈ commonNeighborFinset G u v, (1 - p.2 j) = 0 :=
            le_antisymm hsum_le (Finset.sum_nonneg hnonneg)
          exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq
        have hi_fin : i ∈ commonNeighborFinset G u v := by
          rw [← Finset.mem_coe, coe_commonNeighborFinset]
          exact hi
        linarith [hall1 i hi_fin, hy_nn u, hy_nn v]
      · linarith [hy_nn u, hy_nn i]
    · linarith [hy_nn v, hy_nn i]
  · have hk1 : (1 : ℝ) ≤ p.1 ⟨s(u, v), h.1⟩ := by
      rw [hk]
      exact Nat.one_le_cast.mpr hk_pos
    linarith [hy_nn u, hy_nn v, hy_nn i]

/-- On integer solutions, the disaggregated and aggregated 2-DCNDP constraints are equivalent. -/
theorem isTwoDCNDPDisaggInt_iff_aggIntFeasible {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : ℝ) (p : (edgeSquaredSet G → ℝ) × (V → ℝ)) :
    (IsTwoDCNDPDisaggFeasible G b p ∧ ∀ e : edgeSquaredSet G, ∃ k : ℕ, p.1 e = k) ↔
      IsTwoDCNDPAggIntFeasible G b p :=
  ⟨fun ⟨hdis, hint⟩ ↦ ⟨isTwoDCNDPAggFeasible_of_disaggFeasible hdis, hint⟩,
    fun hagg ↦ ⟨isTwoDCNDPDisaggFeasible_of_aggIntFeasible hagg, hagg.2⟩⟩

/-! ### Equivalence of 2-DCNDP Formulations and Combinatorial 2-DCNDP -/

/-- Canonical 2-DCNDP MIP solution induced by a vertex deletion set `D`. -/
noncomputable def twoDCNDPSolOfFinset {V : Type*} (G : SimpleGraph V) (D : Finset V) :
    (edgeSquaredSet G → ℝ) × (V → ℝ) := by
  classical
  exact
    (fun e ↦ if e.1 ∈ kHopConnectedPairs G D 2 then 1 else 0,
     fun v ↦ if v ∈ D then 1 else 0)

theorem twoDCNDPSolOfFinset_def {V : Type*} (G : SimpleGraph V) (D : Finset V) :
    twoDCNDPSolOfFinset G D =
      (fun e ↦ by classical exact if e.1 ∈ kHopConnectedPairs G D 2 then 1 else 0,
       fun v ↦ by classical exact if v ∈ D then 1 else 0) := by
  unfold twoDCNDPSolOfFinset
  ext x <;> simp

/-- A budget-feasible deletion set `D` yields a disaggregated 2-DCNDP MIP solution. -/
theorem isTwoDCNDPDisaggFeasible_solOfFinset {V : Type*} [Fintype V] (G : SimpleGraph V) {b : ℝ}
    {D : Finset V} (hD : IsDCNDPFeasible b D) :
    IsTwoDCNDPDisaggFeasible G b (twoDCNDPSolOfFinset G D) := by
  classical
  refine ⟨fun u v h i hi ↦ ?_, fun u v huv ↦ ?_, ?_, fun v ↦ ?_, fun e ↦ ?_⟩
  · dsimp only [twoDCNDPSolOfFinset]
    by_cases hu : u ∈ D
    · simp only [hu, ↓reduceIte]
      linarith [show (0 : ℝ) ≤ if v ∈ D then 1 else 0 by split_ifs <;> norm_num,
        show (0 : ℝ) ≤ if i ∈ D then 1 else 0 by split_ifs <;> norm_num,
        show (0 : ℝ) ≤ if s(u, v) ∈ kHopConnectedPairs G D 2 then 1 else 0 by
          split_ifs <;> norm_num]
    · by_cases hv : v ∈ D
      · simp only [hu, hv, ↓reduceIte]
        linarith [show (0 : ℝ) ≤ if i ∈ D then 1 else 0 by split_ifs <;> norm_num,
          show (0 : ℝ) ≤ if s(u, v) ∈ kHopConnectedPairs G D 2 then 1 else 0 by
            split_ifs <;> norm_num]
      · by_cases hiD : i ∈ D
        · simp only [hu, hv, hiD, ↓reduceIte]
          linarith [show (0 : ℝ) ≤ if s(u, v) ∈ kHopConnectedPairs G D 2 then 1 else 0 by
            split_ifs <;> norm_num]
        · have hmem : s(u, v) ∈ kHopConnectedPairs G D 2 := by
            rw [mem_kHopConnectedPairs_two_mk]
            have hne : u ≠ v := ((mem_edgeSquaredSet_sdiff_edgeSet_iff G u v).mp h).1
            rw [G.mem_commonNeighbors] at hi
            exact ⟨hne, hu, hv, Or.inr ⟨i, hiD, hi.1, hi.2⟩⟩
          simp [hu, hv, hiD, hmem]
  · dsimp only [twoDCNDPSolOfFinset]
    by_cases hu : u ∈ D <;> by_cases hv : v ∈ D
    · simp only [hu, hv, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [hu, hv, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [hu, hv, ↓reduceIte]; split_ifs <;> norm_num
    · have hmem : s(u, v) ∈ kHopConnectedPairs G D 2 :=
        (mem_kHopConnectedPairs_two_mk G D u v).mpr ⟨huv.ne, hu, hv, Or.inl huv⟩
      simp [hu, hv, hmem]
  · dsimp only [twoDCNDPSolOfFinset]
    simpa [Finset.sum_boole] using hD
  · dsimp only [twoDCNDPSolOfFinset]
    split_ifs <;> simp
  · dsimp only [twoDCNDPSolOfFinset]
    split_ifs <;> norm_num

/-- `twoDCNDPSolOfFinset G D` also satisfies the integer aggregated 2-DCNDP formulation. -/
theorem isTwoDCNDPAggIntFeasible_solOfFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {b : ℝ} {D : Finset V} (hD : IsDCNDPFeasible b D) :
    IsTwoDCNDPAggIntFeasible G b (twoDCNDPSolOfFinset G D) := by
  classical
  refine ⟨isTwoDCNDPAggFeasible_of_disaggFeasible (isTwoDCNDPDisaggFeasible_solOfFinset G hD),
    fun e ↦ ?_⟩
  dsimp only [twoDCNDPSolOfFinset]
  split_ifs
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩

/-- The 2-DCNDP MIP objective of `twoDCNDPSolOfFinset G D` equals `dcndpObjective G 2 D`. -/
theorem twoDCNDPObj_solOfFinset {V : Type*} (G : SimpleGraph V) [Fintype (edgeSquaredSet G)]
    (D : Finset V) :
    twoDCNDPObj G (twoDCNDPSolOfFinset G D) = (dcndpObjective G 2 D : ℝ) := by
  classical
  let S : Finset (edgeSquaredSet G) :=
    Finset.univ.filter (fun e : edgeSquaredSet G ↦ e.1 ∈ kHopConnectedPairs G D 2)
  have hset : kHopConnectedPairs G D 2 = (S.image Subtype.val : Set (Sym2 V)) := by
    ext e
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
    exact ⟨fun he ↦ ⟨⟨e, kHopConnectedPairs_two_subset_edgeSquaredSet G D he⟩, he, rfl⟩,
      fun ⟨⟨e', _⟩, he, heq⟩ ↦ heq ▸ he⟩
  rw [twoDCNDPObj_def, dcndpObjective_def, hset, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ Subtype.val_injective]
  dsimp only [twoDCNDPSolOfFinset]
  simp only [Finset.sum_boole, Nat.cast_inj]
  congr 1

/-- Every disaggregated 2-DCNDP MIP solution induces a budget-feasible deletion set. -/
theorem isDCNDPFeasible_deletedVerticesOfVec_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    {b : ℝ} {p : (edgeSquaredSet G → ℝ) × (V → ℝ)} (hp : IsTwoDCNDPDisaggFeasible G b p) :
    IsDCNDPFeasible b (deletedVerticesOfVec p.2) := by
  obtain ⟨_, _, hbud, hbin, _⟩ := hp
  rw [isDCNDPFeasible_iff, ← sum_binary_vec_eq_card_deletedVerticesOfVec hbin]
  exact hbud

/-- The combinatorial 2-DCNDP objective of `deletedVerticesOfVec p.2` is at most
`twoDCNDPObj G p`. -/
theorem dcndpObjective_two_le_twoDCNDPObj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype (edgeSquaredSet G)] {b : ℝ} {p : (edgeSquaredSet G → ℝ) × (V → ℝ)}
    (hp : IsTwoDCNDPDisaggFeasible G b p) :
    (dcndpObjective G 2 (deletedVerticesOfVec p.2) : ℝ) ≤ twoDCNDPObj G p := by
  classical
  have hobj_eq : (dcndpObjective G 2 (deletedVerticesOfVec p.2) : ℝ) =
      twoDCNDPObj G (twoDCNDPSolOfFinset G (deletedVerticesOfVec p.2)) :=
    (twoDCNDPObj_solOfFinset G (deletedVerticesOfVec p.2)).symm
  rw [hobj_eq, twoDCNDPObj_def, twoDCNDPObj_def]
  dsimp only [twoDCNDPSolOfFinset]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  split_ifs with hmem
  · let u := e.1.out.1
    let v := e.1.out.2
    have he_eq : s(u, v) = e.1 := Sym2.mk_fst_out_snd_out e.1
    have hmem' : s(u, v) ∈ kHopConnectedPairs G (deletedVerticesOfVec p.2) 2 := by
      rwa [he_eq]
    obtain ⟨hne, hu, hv, hadj | ⟨w, hw, huw, hvw⟩⟩ :=
      (mem_kHopConnectedPairs_two_mk G (deletedVerticesOfVec p.2) u v).mp hmem'
    · have hu0 : p.2 u = 0 := (notMem_deletedVerticesOfVec_iff hp.2.2.2.1 u).mp hu
      have hv0 : p.2 v = 0 := (notMem_deletedVerticesOfVec_iff hp.2.2.2.1 v).mp hv
      have hsub : (⟨s(u, v), edgeSet_subset_edgeSquaredSet G hadj⟩ : edgeSquaredSet G) = e :=
        Subtype.ext he_eq
      have hle := hp.2.1 u v hadj
      rw [hsub, hu0, hv0] at hle
      linarith
    · have hu0 : p.2 u = 0 := (notMem_deletedVerticesOfVec_iff hp.2.2.2.1 u).mp hu
      have hv0 : p.2 v = 0 := (notMem_deletedVerticesOfVec_iff hp.2.2.2.1 v).mp hv
      have hw0 : p.2 w = 0 := (notMem_deletedVerticesOfVec_iff hp.2.2.2.1 w).mp hw
      by_cases hadj : G.Adj u v
      · have hsub : (⟨s(u, v), edgeSet_subset_edgeSquaredSet G hadj⟩ : edgeSquaredSet G) = e :=
          Subtype.ext he_eq
        have hle := hp.2.1 u v hadj
        rw [hsub, hu0, hv0] at hle
        linarith
      · have hsdiff : s(u, v) ∈ edgeSquaredSet G \ G.edgeSet :=
          (mem_edgeSquaredSet_sdiff_edgeSet_iff G u v).mpr
            ⟨hne, hadj, ⟨w, G.mem_commonNeighbors.mpr ⟨huw, hvw⟩⟩⟩
        have hsub : (⟨s(u, v), hsdiff.1⟩ : edgeSquaredSet G) = e := Subtype.ext he_eq
        have hle := hp.1 u v hsdiff w (G.mem_commonNeighbors.mpr ⟨huw, hvw⟩)
        rw [hsub, hu0, hv0, hw0] at hle
        linarith
  · exact hp.2.2.2.2 e

/-- Exact objective-value equivalence between disaggregated 2-DCNDP MIP and combinatorial
2-DCNDP. -/
theorem exists_twoDCNDPDisaggFeasible_obj_le_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype (edgeSquaredSet G)] (b t : ℝ) :
    (∃ p : (edgeSquaredSet G → ℝ) × (V → ℝ),
        IsTwoDCNDPDisaggFeasible G b p ∧ twoDCNDPObj G p ≤ t) ↔
      ∃ D : Finset V, IsDCNDPFeasible b D ∧ (dcndpObjective G 2 D : ℝ) ≤ t := by
  refine ⟨fun ⟨p, hp, hobj⟩ ↦ ⟨deletedVerticesOfVec p.2,
      isDCNDPFeasible_deletedVerticesOfVec_two hp,
      (dcndpObjective_two_le_twoDCNDPObj hp).trans hobj⟩,
    fun ⟨D, hD, hobj⟩ ↦ ⟨twoDCNDPSolOfFinset G D, isTwoDCNDPDisaggFeasible_solOfFinset G hD,
      (twoDCNDPObj_solOfFinset G D).trans_le hobj⟩⟩

/-- Exact objective-value equivalence between aggregated integer 2-DCNDP and combinatorial
2-DCNDP. -/
theorem exists_twoDCNDPAggIntFeasible_obj_le_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype (edgeSquaredSet G)] (b t : ℝ) :
    (∃ p : (edgeSquaredSet G → ℝ) × (V → ℝ),
        IsTwoDCNDPAggIntFeasible G b p ∧ twoDCNDPObj G p ≤ t) ↔
      ∃ D : Finset V, IsDCNDPFeasible b D ∧ (dcndpObjective G 2 D : ℝ) ≤ t := by
  refine ⟨fun ⟨p, hp, hobj⟩ ↦ ?_, fun ⟨D, hD, hobj⟩ ↦
    ⟨twoDCNDPSolOfFinset G D, isTwoDCNDPAggIntFeasible_solOfFinset G hD,
      (twoDCNDPObj_solOfFinset G D).trans_le hobj⟩⟩
  have hdis := isTwoDCNDPDisaggFeasible_of_aggIntFeasible hp
  exact ⟨deletedVerticesOfVec p.2, isDCNDPFeasible_deletedVerticesOfVec_two hdis,
    (dcndpObjective_two_le_twoDCNDPObj hdis).trans hobj⟩

/-- Optimality of a feasible solution `p` for the disaggregated 2-DCNDP MIP formulation. -/
def IsTwoDCNDPDisaggOptimal {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype (edgeSquaredSet G)] (b : ℝ) (p : (edgeSquaredSet G → ℝ) × (V → ℝ)) : Prop :=
  IsTwoDCNDPDisaggFeasible G b p ∧
    ∀ p' : (edgeSquaredSet G → ℝ) × (V → ℝ),
      IsTwoDCNDPDisaggFeasible G b p' → twoDCNDPObj G p ≤ twoDCNDPObj G p'

theorem isTwoDCNDPDisaggOptimal_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype (edgeSquaredSet G)] (b : ℝ) (p : (edgeSquaredSet G → ℝ) × (V → ℝ)) :
    IsTwoDCNDPDisaggOptimal G b p =
      (IsTwoDCNDPDisaggFeasible G b p ∧
        ∀ p' : (edgeSquaredSet G → ℝ) × (V → ℝ),
          IsTwoDCNDPDisaggFeasible G b p' → twoDCNDPObj G p ≤ twoDCNDPObj G p') := rfl

theorem isDCNDPOptimal_two_of_isTwoDCNDPDisaggOptimal {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype (edgeSquaredSet G)] {b : ℝ} {p : (edgeSquaredSet G → ℝ) × (V → ℝ)}
    (hp : IsTwoDCNDPDisaggOptimal G b p) :
    IsDCNDPOptimal G b 2 (deletedVerticesOfVec p.2) := by
  refine ⟨isDCNDPFeasible_deletedVerticesOfVec_two hp.1, fun D' hD' ↦ ?_⟩
  rw [← Nat.cast_le (α := ℝ)]
  calc
    (dcndpObjective G 2 (deletedVerticesOfVec p.2) : ℝ)
      ≤ twoDCNDPObj G p := dcndpObjective_two_le_twoDCNDPObj hp.1
    _ ≤ twoDCNDPObj G (twoDCNDPSolOfFinset G D') :=
      hp.2 _ (isTwoDCNDPDisaggFeasible_solOfFinset G hD')
    _ = (dcndpObjective G 2 D' : ℝ) := twoDCNDPObj_solOfFinset G D'

theorem isTwoDCNDPDisaggOptimal_solOfFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype (edgeSquaredSet G)] {b : ℝ} {D : Finset V} (hD : IsDCNDPOptimal G b 2 D) :
    IsTwoDCNDPDisaggOptimal G b (twoDCNDPSolOfFinset G D) := by
  refine ⟨isTwoDCNDPDisaggFeasible_solOfFinset G hD.1, fun p' hp' ↦ ?_⟩
  rw [twoDCNDPObj_solOfFinset]
  exact (Nat.cast_le.mpr (hD.2 _ (isDCNDPFeasible_deletedVerticesOfVec_two hp'))).trans
    (dcndpObjective_two_le_twoDCNDPObj hp')

/-- Optimality of a feasible integer solution `p` for the aggregated 2-DCNDP MIP formulation. -/
def IsTwoDCNDPAggIntOptimal {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype (edgeSquaredSet G)] (b : ℝ) (p : (edgeSquaredSet G → ℝ) × (V → ℝ)) : Prop :=
  IsTwoDCNDPAggIntFeasible G b p ∧
    ∀ p' : (edgeSquaredSet G → ℝ) × (V → ℝ),
      IsTwoDCNDPAggIntFeasible G b p' → twoDCNDPObj G p ≤ twoDCNDPObj G p'

theorem isTwoDCNDPAggIntOptimal_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype (edgeSquaredSet G)] (b : ℝ)
    (p : (edgeSquaredSet G → ℝ) × (V → ℝ)) :
    IsTwoDCNDPAggIntOptimal G b p =
      (IsTwoDCNDPAggIntFeasible G b p ∧
        ∀ p' : (edgeSquaredSet G → ℝ) × (V → ℝ),
          IsTwoDCNDPAggIntFeasible G b p' → twoDCNDPObj G p ≤ twoDCNDPObj G p') := rfl

theorem isDCNDPOptimal_two_of_isTwoDCNDPAggIntOptimal {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype (edgeSquaredSet G)] {b : ℝ}
    {p : (edgeSquaredSet G → ℝ) × (V → ℝ)} (hp : IsTwoDCNDPAggIntOptimal G b p) :
    IsDCNDPOptimal G b 2 (deletedVerticesOfVec p.2) := by
  have hdis := isTwoDCNDPDisaggFeasible_of_aggIntFeasible hp.1
  refine ⟨isDCNDPFeasible_deletedVerticesOfVec_two hdis, fun D' hD' ↦ ?_⟩
  rw [← Nat.cast_le (α := ℝ)]
  calc
    (dcndpObjective G 2 (deletedVerticesOfVec p.2) : ℝ)
      ≤ twoDCNDPObj G p := dcndpObjective_two_le_twoDCNDPObj hdis
    _ ≤ twoDCNDPObj G (twoDCNDPSolOfFinset G D') :=
      hp.2 _ (isTwoDCNDPAggIntFeasible_solOfFinset G hD')
    _ = (dcndpObjective G 2 D' : ℝ) := twoDCNDPObj_solOfFinset G D'

theorem isTwoDCNDPAggIntOptimal_solOfFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype (edgeSquaredSet G)] {b : ℝ} {D : Finset V}
    (hD : IsDCNDPOptimal G b 2 D) :
    IsTwoDCNDPAggIntOptimal G b (twoDCNDPSolOfFinset G D) := by
  refine ⟨isTwoDCNDPAggIntFeasible_solOfFinset G hD.1, fun p' hp' ↦ ?_⟩
  have hdis := isTwoDCNDPDisaggFeasible_of_aggIntFeasible hp'
  rw [twoDCNDPObj_solOfFinset]
  exact (Nat.cast_le.mpr (hD.2 _ (isDCNDPFeasible_deletedVerticesOfVec_two hdis))).trans
    (dcndpObjective_two_le_twoDCNDPObj hdis)

end Papers.arxiv_2308_05204
