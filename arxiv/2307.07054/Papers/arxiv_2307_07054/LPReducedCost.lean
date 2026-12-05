module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William Cook, Keld Helsgaun, Stefan Hougardy, and Rasmus T. Schroeder, "Local elimination in the
traveling salesman problem", arXiv:2307.07054 (v1), https://arxiv.org/abs/2307.07054v1. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Data.Fintype.Powerset
public import Papers.arxiv_2307_07054.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# TSP Linear-Programming Relaxations, Dual Reduced-Cost Rules, and Sparse Subtour LPs

This module formalizes the linear-programming (LP) relaxation framework, dual reduced-cost
elimination and variable-fixing rules, reduced-cost sum incompatibility criterion, subtour
elimination relaxation, and sparse/fixed LP monotonicity from Cook, Helsgaun, Hougardy, and
Schroeder (`arXiv:2307.07054v1`):

1. **Tour incidence vectors (`tourIncidence`)**: characteristic vectors $x^T \in \{0, 1\}^{E(G)}$
   of TSP tours (`sum_mul_tourIncidence`, `sum_dist_mul_tourIncidence`).
2. **General TSP LP relaxations and duals (`TSPLPRelaxation`, `TSPLPDual`)**: linear equality and
   inequality relaxations valid for all tour incidence vectors, primal feasibility
   (`TSPLPRelaxation.IsLPFeasible`), dual variables (`yEq`, `yIneq ≥ 0`), genuine LP dual reduced
   costs (`TSPLPDual.reducedCost`), and box-bounded dual lower bounds (`TSPLPDual.lowerBound`).
   We prove the core weak-duality and reduced-cost decomposition inequality for all primal-feasible
   vectors (`TSPLPDual.lowerBound_add_reducedCost_le_primal`) and its specialization to tours
   (`TSPLPDual.lowerBound_add_reducedCost_le_tour_length`, `TSPLPDual.lowerBound_le_tour_length`).
3. **Integrality gap and DFJ reduced-cost rules**: integrality gap $\Delta = U - L$
   (`integralityGap`), the reduced-cost sum incompatibility rule
   (`isIncompatible_of_sum_reducedCost_gt_gap`), Dantzig–Fulkerson–Johnson reduced-cost edge
   elimination (`isEliminatedEdge_of_reducedCost_gt_gap`, including the $U = \mathrm{len}(T_0) + 1$
   pre-processing variant), and reduced-cost variable fixing
   (`isFixedEdge_of_reducedCost_lt_neg_gap`).
4. **Cut edges and the subtour LP relaxation (`cutEdges`, `subtourLPRelaxation`)**: every tour
   crosses every proper nonempty vertex cut at least twice (`Tour.two_le_card_inter_cutEdges`),
   yielding the canonical Dantzig–Fulkerson–Johnson subtour relaxation.
5. **Sparse subgraph and fixed-edge LP restriction (`TSPLPRelaxation.restrictSubgraphFixed`)**:
   primal zero-extension (`zeroExtend_isLPFeasible`, `sum_dist_mul_zeroExtend`) and dual lifting
   (`TSPLPDual.liftRestrictSubgraphFixed`) showing that restricting to a sparse subgraph $H \le G$
   and fixing edges $S_{\mathrm{fix}}$ monotonically improves the dual lower bound
   (`TSPLPDual.lowerBound_liftRestrictSubgraphFixed`,
   `TSPLPDual.lowerBound_le_liftRestrictSubgraphFixed`), strictly whenever an eliminated edge has
   negative reduced cost or a fixed edge has positive reduced cost.

All results are proved under standard Lean axioms.

## Source correspondence

* Introduction (lines 105–110): tour incidence representation, general LP relaxations, dual lower
  bound $L$, integrality gap $\Delta = U - L \ge 0$, and Dantzig–Fulkerson–Johnson reduced-cost
  elimination and variable fixing.
* Section 3.2 (line 574): reduced-cost elimination with upper bound $U = \mathrm{length}(T_0) + 1$.
* Section 5.1.4 (lines 1013–1020): incompatibility of an edge set $F$ whose reduced-cost sum
  exceeds the integrality gap $\Delta$.
* Section 5.2.1 (lines 1046–1074, 1083–1088): standard subtour LP relaxation and LP optimization
  over sparse edge sets with fixed edges set to one.
-/

public section

namespace Papers.arxiv_2307_07054

open Finset SimpleGraph

/-! ### Tour incidence vectors -/

section TourIncidenceBasic

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The `{0, 1}`-valued incidence vector of a tour `T : Tour G`, assigning `1` to edges in
`T.edgeSet` and `0` to all other edges. -/
def tourIncidence (T : Tour G) (e : Sym2 V) : ℝ :=
  if e ∈ T.edgeSet then 1 else 0

lemma tourIncidence_def (T : Tour G) :
    tourIncidence T = fun e ↦ if e ∈ T.edgeSet then 1 else 0 := by rfl

@[simp, grind =]
lemma tourIncidence_apply (T : Tour G) (e : Sym2 V) :
    tourIncidence T e = if e ∈ T.edgeSet then 1 else 0 := by rfl

lemma tourIncidence_of_mem {T : Tour G} {e : Sym2 V} (he : e ∈ T.edgeSet) :
    tourIncidence T e = 1 := by
  simp [he]

lemma tourIncidence_of_not_mem {T : Tour G} {e : Sym2 V} (he : e ∉ T.edgeSet) :
    tourIncidence T e = 0 := by
  simp [he]

lemma tourIncidence_nonneg (T : Tour G) (e : Sym2 V) : 0 ≤ tourIncidence T e := by
  rw [tourIncidence_apply]
  split_ifs <;> norm_num

lemma tourIncidence_le_one (T : Tour G) (e : Sym2 V) : tourIncidence T e ≤ 1 := by
  rw [tourIncidence_apply]
  split_ifs <;> norm_num

end TourIncidenceBasic

section TourIncidenceSums

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Weighting any function `f : Sym2 V → ℝ` by `tourIncidence T` over `G.edgeFinset` sums `f`
over `T.edgeSet`. -/
lemma sum_mul_tourIncidence (f : Sym2 V → ℝ) (T : Tour G) :
    ∑ e ∈ G.edgeFinset, f e * tourIncidence T e = ∑ e ∈ T.edgeSet, f e := by
  simp_rw [tourIncidence_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  congr 1
  ext e
  simp only [mem_filter, and_iff_right_iff_imp]
  exact fun he ↦ T.edgeSet_subset_edgeFinset he

/-- Weighting `f : Sym2 V → ℝ` by `1 - tourIncidence T` over `G.edgeFinset` sums `f` over the
complement `G.edgeFinset \ T.edgeSet`. -/
lemma sum_mul_one_sub_tourIncidence (f : Sym2 V → ℝ) (T : Tour G) :
    ∑ e ∈ G.edgeFinset, f e * (1 - tourIncidence T e) =
      ∑ e ∈ G.edgeFinset \ T.edgeSet, f e := by
  have hterm : ∀ e : Sym2 V,
      f e * (1 - tourIncidence T e) = if e ∉ T.edgeSet then f e else 0 := by
    intro e
    rw [tourIncidence_apply]
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.sum_filter]
  congr 1
  ext e
  simp

/-- The LP linear objective `∑ e ∈ G.edgeFinset, d e * tourIncidence T e` equals `T.length d`. -/
lemma sum_dist_mul_tourIncidence (d : Sym2 V → ℝ) (T : Tour G) :
    ∑ e ∈ G.edgeFinset, d e * tourIncidence T e = T.length d := by
  rw [sum_mul_tourIncidence, Tour.length_def]

/-- Summing the indicator of an edge subset `A` against `tourIncidence T` counts the edges of `T`
in `A`. -/
lemma sum_indicator_mul_tourIncidence (A : Finset (Sym2 V)) (T : Tour G) :
    ∑ e ∈ G.edgeFinset, (if e ∈ A then (1 : ℝ) else 0) * tourIncidence T e =
      ((T.edgeSet ∩ A).card : ℝ) := by
  rw [sum_mul_tourIncidence, Finset.sum_boole, Finset.filter_mem_eq_inter]

end TourIncidenceSums

/-! ### General TSP LP relaxations, primal feasibility, and dual weak duality -/

section GeneralLP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A linear-programming relaxation of the symmetric TSP on `G` with equality constraints indexed
by `ιEq` and `≥`-inequality constraints indexed by `ιIneq`, each valid for every tour incidence
vector `tourIncidence T`. -/
structure TSPLPRelaxation (G : SimpleGraph V) [DecidableRel G.Adj]
    (ιEq ιIneq : Type*) [Fintype ιEq] [Fintype ιIneq] where
  /-- Matrix coefficients for linear equality constraints. -/
  eqCoeff : ιEq → Sym2 V → ℝ
  /-- Right-hand sides for linear equality constraints. -/
  eqRhs : ιEq → ℝ
  /-- Matrix coefficients for linear `≥`-inequality constraints. -/
  ineqCoeff : ιIneq → Sym2 V → ℝ
  /-- Right-hand sides for linear `≥`-inequality constraints. -/
  ineqRhs : ιIneq → ℝ
  /-- Every tour incidence vector satisfies all equality constraints. -/
  tour_eq : ∀ (T : Tour G) (i : ιEq),
    ∑ e ∈ G.edgeFinset, eqCoeff i e * tourIncidence T e = eqRhs i
  /-- Every tour incidence vector satisfies all inequality constraints. -/
  tour_ineq : ∀ (T : Tour G) (j : ιIneq),
    ineqRhs j ≤ ∑ e ∈ G.edgeFinset, ineqCoeff j e * tourIncidence T e

variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]

/-- A primal vector `x : Sym2 V → ℝ` is feasible for `lp` if `0 ≤ x e ≤ 1` for all edges of `G`
and `x` satisfies every equality and inequality constraint of `lp`. -/
def TSPLPRelaxation.IsLPFeasible (lp : TSPLPRelaxation G ιEq ιIneq) (x : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1) ∧
  (∀ i : ιEq, ∑ e ∈ G.edgeFinset, lp.eqCoeff i e * x e = lp.eqRhs i) ∧
  (∀ j : ιIneq, lp.ineqRhs j ≤ ∑ e ∈ G.edgeFinset, lp.ineqCoeff j e * x e)

lemma TSPLPRelaxation.isLPFeasible_def (lp : TSPLPRelaxation G ιEq ιIneq) :
    lp.IsLPFeasible = fun x ↦
      (∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1) ∧
      (∀ i : ιEq, ∑ e ∈ G.edgeFinset, lp.eqCoeff i e * x e = lp.eqRhs i) ∧
      (∀ j : ιIneq, lp.ineqRhs j ≤ ∑ e ∈ G.edgeFinset, lp.ineqCoeff j e * x e) := by rfl

@[simp, grind =]
lemma TSPLPRelaxation.isLPFeasible_iff (lp : TSPLPRelaxation G ιEq ιIneq) (x : Sym2 V → ℝ) :
    lp.IsLPFeasible x ↔
      (∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1) ∧
      (∀ i : ιEq, ∑ e ∈ G.edgeFinset, lp.eqCoeff i e * x e = lp.eqRhs i) ∧
      (∀ j : ιIneq, lp.ineqRhs j ≤ ∑ e ∈ G.edgeFinset, lp.ineqCoeff j e * x e) := Iff.rfl

/-- Every tour incidence vector is primal-feasible for any TSP LP relaxation. -/
theorem TSPLPRelaxation.tourIncidence_isLPFeasible
    (lp : TSPLPRelaxation G ιEq ιIneq) (T : Tour G) :
    lp.IsLPFeasible (tourIncidence T) :=
  ⟨fun e _ ↦ ⟨tourIncidence_nonneg T e, tourIncidence_le_one T e⟩,
    lp.tour_eq T, lp.tour_ineq T⟩

/-- A dual feasible solution to a TSP LP relaxation `lp`, consisting of unrestricted multipliers
`yEq` on equality constraints and nonnegative multipliers `yIneq` on `≥`-inequality constraints. -/
structure TSPLPDual (lp : TSPLPRelaxation G ιEq ιIneq) where
  /-- Dual multipliers for equality constraints. -/
  yEq : ιEq → ℝ
  /-- Dual multipliers for `≥`-inequality constraints. -/
  yIneq : ιIneq → ℝ
  /-- Dual multipliers for `≥`-inequality constraints are nonnegative. -/
  yIneq_nonneg : ∀ j : ιIneq, 0 ≤ yIneq j

/-- The LP reduced cost of edge `e` under edge lengths `d` and dual solution `dual`:
`d e - ∑ i, yEq i * eqCoeff i e - ∑ j, yIneq j * ineqCoeff j e`. -/
def TSPLPDual.reducedCost {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp) (e : Sym2 V) : ℝ :=
  d e - (∑ i : ιEq, dual.yEq i * lp.eqCoeff i e) -
    (∑ j : ιIneq, dual.yIneq j * lp.ineqCoeff j e)

lemma TSPLPDual.reducedCost_def {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp) :
    dual.reducedCost d = fun e ↦
      d e - (∑ i : ιEq, dual.yEq i * lp.eqCoeff i e) -
        (∑ j : ιIneq, dual.yIneq j * lp.ineqCoeff j e) := by rfl

@[simp, grind =]
lemma TSPLPDual.reducedCost_apply {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp) (e : Sym2 V) :
    dual.reducedCost d e =
      d e - (∑ i : ιEq, dual.yEq i * lp.eqCoeff i e) -
        (∑ j : ιIneq, dual.yIneq j * lp.ineqCoeff j e) := by rfl

/-- The dual objective lower bound `L` associated with `dual`, accounting for the upper box
constraints `x e ≤ 1` via optimal dual variables `u e = max (-reducedCost e) 0 ≥ 0`. -/
def TSPLPDual.lowerBound {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp) : ℝ :=
  (∑ i : ιEq, dual.yEq i * lp.eqRhs i) +
    (∑ j : ιIneq, dual.yIneq j * lp.ineqRhs j) -
    ∑ e ∈ G.edgeFinset, max (-dual.reducedCost d e) 0

lemma TSPLPDual.lowerBound_def {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp) :
    dual.lowerBound d =
      (∑ i : ιEq, dual.yEq i * lp.eqRhs i) +
        (∑ j : ιIneq, dual.yIneq j * lp.ineqRhs j) -
        ∑ e ∈ G.edgeFinset, max (-dual.reducedCost d e) 0 := by rfl

private lemma mul_eq_max_pos_add_max_neg (r x : ℝ) :
    r * x = max r 0 * x + max (-r) 0 * (1 - x) - max (-r) 0 := by
  rcases le_total r 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring

/-- **Core LP Weak Duality and Reduced-Cost Decomposition**: for every primal-feasible vector `x`
of `lp`, the dual lower bound plus the nonnegative positive and negative reduced-cost penalties
is at most the primal objective `∑ e ∈ G.edgeFinset, d e * x e`. -/
theorem TSPLPDual.lowerBound_add_reducedCost_le_primal {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp) {x : Sym2 V → ℝ} (hx : lp.IsLPFeasible x) :
    dual.lowerBound d +
      (∑ e ∈ G.edgeFinset, max (dual.reducedCost d e) 0 * x e) +
      (∑ e ∈ G.edgeFinset, max (-dual.reducedCost d e) 0 * (1 - x e)) ≤
      ∑ e ∈ G.edgeFinset, d e * x e := by
  rcases hx with ⟨_, hxEq, hxIneq⟩
  have hdecomp : ∀ e ∈ G.edgeFinset,
      d e * x e =
        dual.reducedCost d e * x e +
          (∑ i : ιEq, dual.yEq i * (lp.eqCoeff i e * x e)) +
          (∑ j : ιIneq, dual.yIneq j * (lp.ineqCoeff j e * x e)) := by
    intro e _
    rw [TSPLPDual.reducedCost_apply, sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul]
    have h1 : ∑ i : ιEq, dual.yEq i * lp.eqCoeff i e * x e =
        ∑ i : ιEq, dual.yEq i * (lp.eqCoeff i e * x e) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : ∑ j : ιIneq, dual.yIneq j * lp.ineqCoeff j e * x e =
        ∑ j : ιIneq, dual.yIneq j * (lp.ineqCoeff j e * x e) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2]
    ring
  have hsum :
      ∑ e ∈ G.edgeFinset, d e * x e =
        (∑ e ∈ G.edgeFinset, dual.reducedCost d e * x e) +
          (∑ i : ιEq, dual.yEq i * lp.eqRhs i) +
          (∑ j : ιIneq, dual.yIneq j * ∑ e ∈ G.edgeFinset, lp.ineqCoeff j e * x e) := by
    rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum, hxEq i]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum]
  have hrc :
      ∑ e ∈ G.edgeFinset, dual.reducedCost d e * x e =
        (∑ e ∈ G.edgeFinset, max (dual.reducedCost d e) 0 * x e) +
          (∑ e ∈ G.edgeFinset, max (-dual.reducedCost d e) 0 * (1 - x e)) -
          ∑ e ∈ G.edgeFinset, max (-dual.reducedCost d e) 0 := by
    calc
      ∑ e ∈ G.edgeFinset, dual.reducedCost d e * x e =
          ∑ e ∈ G.edgeFinset,
            (max (dual.reducedCost d e) 0 * x e +
              max (-dual.reducedCost d e) 0 * (1 - x e) -
              max (-dual.reducedCost d e) 0) :=
        Finset.sum_congr rfl fun e _ ↦ mul_eq_max_pos_add_max_neg _ _
      _ = (∑ e ∈ G.edgeFinset, max (dual.reducedCost d e) 0 * x e) +
            (∑ e ∈ G.edgeFinset, max (-dual.reducedCost d e) 0 * (1 - x e)) -
            ∑ e ∈ G.edgeFinset, max (-dual.reducedCost d e) 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hineq :
      ∑ j : ιIneq, dual.yIneq j * lp.ineqRhs j ≤
        ∑ j : ιIneq, dual.yIneq j * ∑ e ∈ G.edgeFinset, lp.ineqCoeff j e * x e :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hxIneq j) (dual.yIneq_nonneg j)
  rw [TSPLPDual.lowerBound_def, hsum, hrc]
  linarith

/-- **Primal LP Weak Duality**: the dual lower bound is at most the objective value of any
primal-feasible LP solution `x`. -/
theorem TSPLPDual.lowerBound_le_primal {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp) {x : Sym2 V → ℝ} (hx : lp.IsLPFeasible x) :
    dual.lowerBound d ≤ ∑ e ∈ G.edgeFinset, d e * x e := by
  have h1 : 0 ≤ ∑ e ∈ G.edgeFinset, max (dual.reducedCost d e) 0 * x e :=
    Finset.sum_nonneg fun e he ↦ mul_nonneg (le_max_right _ _) (hx.1 e he).1
  have h2 : 0 ≤ ∑ e ∈ G.edgeFinset, max (-dual.reducedCost d e) 0 * (1 - x e) :=
    Finset.sum_nonneg fun e he ↦ mul_nonneg (le_max_right _ _) (sub_nonneg.mpr (hx.1 e he).2)
  linarith [dual.lowerBound_add_reducedCost_le_primal d hx]

/-- **Tour Reduced-Cost Decomposition**: for every tour `T : Tour G`, its length exceeds the dual
lower bound by at least the sum of positive reduced costs on `T.edgeSet` plus the sum of negative
reduced-cost magnitudes on `G.edgeFinset \ T.edgeSet`. -/
theorem TSPLPDual.lowerBound_add_reducedCost_le_tour_length {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp) (T : Tour G) :
    dual.lowerBound d +
      (∑ e ∈ T.edgeSet, max (dual.reducedCost d e) 0) +
      (∑ e ∈ G.edgeFinset \ T.edgeSet, max (-dual.reducedCost d e) 0) ≤ T.length d := by
  have h := dual.lowerBound_add_reducedCost_le_primal d (lp.tourIncidence_isLPFeasible T)
  rw [sum_mul_tourIncidence, sum_mul_one_sub_tourIncidence, sum_dist_mul_tourIncidence] at h
  exact h

/-- **Tour Weak Duality**: the dual objective lower bound is at most the length of every tour
`T : Tour G`. -/
theorem TSPLPDual.lowerBound_le_tour_length {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp) (T : Tour G) :
    dual.lowerBound d ≤ T.length d := by
  have h := dual.lowerBound_le_primal d (lp.tourIncidence_isLPFeasible T)
  rwa [sum_dist_mul_tourIncidence] at h

end GeneralLP

/-! ### Integrality gap, reduced-cost sum rule, and DFJ elimination / fixing -/

section ReducedCostRules

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]

/-- The integrality gap `Δ = U - L` between an upper bound `U` and a dual lower bound `L`. -/
def integralityGap (L U : ℝ) : ℝ := U - L

lemma integralityGap_def : integralityGap = fun L U ↦ U - L := by rfl

@[simp, grind =]
lemma integralityGap_eq (L U : ℝ) : integralityGap L U = U - L := by rfl

/-- The integrality gap `U - dual.lowerBound d` is nonnegative whenever there exists a tour of
length at most `U`. -/
lemma integralityGap_nonneg {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp) {U : ℝ}
    (hU : ∃ T : Tour G, T.length d ≤ U) :
    0 ≤ integralityGap (dual.lowerBound d) U := by
  obtain ⟨T, hT⟩ := hU
  rw [integralityGap_eq]
  linarith [dual.lowerBound_le_tour_length d T]

/-- **Reduced-Cost Sum Rule**: an edge set `F` is incompatible with TSP optimality whenever the
sum of reduced costs over `F` strictly exceeds the integrality gap `Δ = U - L` for an upper bound
`U` achieved (or dominated) by a known tour. -/
theorem isIncompatible_of_sum_reducedCost_gt_gap {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp) {U : ℝ}
    (hU : ∃ T₀ : Tour G, T₀.length d ≤ U) {F : Finset (Sym2 V)}
    (hgt : integralityGap (dual.lowerBound d) U < ∑ e ∈ F, dual.reducedCost d e) :
    IsIncompatible G d F := by
  obtain ⟨T₀, hT₀⟩ := hU
  rw [isIncompatible_iff]
  intro T hT hFT
  have hlen : T.length d ≤ U := le_trans ((Tour.isOptimal_iff.mp hT) T₀) hT₀
  have hsum1 : ∑ e ∈ F, dual.reducedCost d e ≤ ∑ e ∈ F, max (dual.reducedCost d e) 0 :=
    Finset.sum_le_sum fun e _ ↦ le_max_left _ _
  have hsum2 : ∑ e ∈ F, max (dual.reducedCost d e) 0 ≤
      ∑ e ∈ T.edgeSet, max (dual.reducedCost d e) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg hFT fun e _ _ ↦ le_max_right _ _
  have hcomp : 0 ≤ ∑ e ∈ G.edgeFinset \ T.edgeSet, max (-dual.reducedCost d e) 0 :=
    Finset.sum_nonneg fun e _ ↦ le_max_right _ _
  have hdecomp := dual.lowerBound_add_reducedCost_le_tour_length d T
  rw [integralityGap_eq] at hgt
  linarith

/-- Reduced-cost sum rule specialized directly to the upper bound `U = T₀.length d` of a known
tour `T₀`. -/
theorem isIncompatible_of_sum_reducedCost_gt_gap_tour {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp) (T₀ : Tour G) {F : Finset (Sym2 V)}
    (hgt : integralityGap (dual.lowerBound d) (T₀.length d) < ∑ e ∈ F, dual.reducedCost d e) :
    IsIncompatible G d F :=
  isIncompatible_of_sum_reducedCost_gt_gap d dual ⟨T₀, le_rfl⟩ hgt

/-- **DFJ Reduced-Cost Edge Elimination**: if the reduced cost of `e` strictly exceeds the
integrality gap `Δ = U - L`, then `e` cannot belong to any optimal tour. -/
theorem isEliminatedEdge_of_reducedCost_gt_gap {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp) {U : ℝ}
    (hU : ∃ T₀ : Tour G, T₀.length d ≤ U) {e : Sym2 V}
    (hgt : integralityGap (dual.lowerBound d) U < dual.reducedCost d e) :
    IsEliminatedEdge G d e := by
  rw [isEliminatedEdge_iff_isIncompatible_singleton]
  exact isIncompatible_of_sum_reducedCost_gt_gap d dual hU (by simpa using hgt)

/-- DFJ reduced-cost edge elimination using a known tour `T₀` with `U = T₀.length d`. -/
theorem isEliminatedEdge_of_reducedCost_gt_gap_tour {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp) (T₀ : Tour G) {e : Sym2 V}
    (hgt : integralityGap (dual.lowerBound d) (T₀.length d) < dual.reducedCost d e) :
    IsEliminatedEdge G d e :=
  isEliminatedEdge_of_reducedCost_gt_gap d dual ⟨T₀, le_rfl⟩ hgt

/-- DFJ reduced-cost edge elimination using the padded upper bound `U = T₀.length d + 1` of a
known heuristic tour `T₀`. -/
theorem isEliminatedEdge_of_reducedCost_gt_gap_tour_add_one {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp) (T₀ : Tour G) {e : Sym2 V}
    (hgt : integralityGap (dual.lowerBound d) (T₀.length d + 1) < dual.reducedCost d e) :
    IsEliminatedEdge G d e :=
  isEliminatedEdge_of_reducedCost_gt_gap d dual ⟨T₀, by linarith⟩ hgt

/-- **DFJ Reduced-Cost Variable Fixing**: if an edge `e ∈ G.edgeFinset` has reduced cost strictly
less than `-Δ = -(U - L)`, then `e` must belong to every optimal tour. -/
theorem isFixedEdge_of_reducedCost_lt_neg_gap {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp) {U : ℝ}
    (hU : ∃ T₀ : Tour G, T₀.length d ≤ U) {e : Sym2 V} (he : e ∈ G.edgeFinset)
    (hlt : dual.reducedCost d e < -integralityGap (dual.lowerBound d) U) :
    IsFixedEdge G d e := by
  obtain ⟨T₀, hT₀⟩ := hU
  rw [isFixedEdge_iff]
  intro T hT
  by_contra heT
  have heDiff : e ∈ G.edgeFinset \ T.edgeSet := Finset.mem_sdiff.mpr ⟨he, heT⟩
  have hlen : T.length d ≤ U := le_trans ((Tour.isOptimal_iff.mp hT) T₀) hT₀
  have hpos : 0 ≤ ∑ e' ∈ T.edgeSet, max (dual.reducedCost d e') 0 :=
    Finset.sum_nonneg fun e' _ ↦ le_max_right _ _
  have hneg : -dual.reducedCost d e ≤
      ∑ e' ∈ G.edgeFinset \ T.edgeSet, max (-dual.reducedCost d e') 0 :=
    le_trans (le_max_left (-dual.reducedCost d e) 0)
      (Finset.single_le_sum (f := fun e' ↦ max (-dual.reducedCost d e') 0)
        (fun e' _ ↦ le_max_right _ _) heDiff)
  have hdecomp := dual.lowerBound_add_reducedCost_le_tour_length d T
  rw [integralityGap_eq] at hlt
  linarith

/-- DFJ reduced-cost variable fixing using a known tour `T₀` with `U = T₀.length d`. -/
theorem isFixedEdge_of_reducedCost_lt_neg_gap_tour {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp) (T₀ : Tour G) {e : Sym2 V} (he : e ∈ G.edgeFinset)
    (hlt : dual.reducedCost d e < -integralityGap (dual.lowerBound d) (T₀.length d)) :
    IsFixedEdge G d e :=
  isFixedEdge_of_reducedCost_lt_neg_gap d dual ⟨T₀, le_rfl⟩ he hlt

end ReducedCostRules

/-! ### Cut edges and the standard subtour LP relaxation (Section 5.2.1) -/

section SubtourLP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The cut `δ(S)` of edges in `G.edgeFinset` having exactly one endpoint in `S`. -/
def cutEdges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e ↦
    Sym2.lift ⟨fun u v ↦ decide (u ∈ S) != decide (v ∈ S),
      fun u v ↦ by dsimp only; cases decide (u ∈ S) <;> cases decide (v ∈ S) <;> rfl⟩ e)

lemma cutEdges_subset_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cutEdges G S ⊆ G.edgeFinset :=
  Finset.filter_subset _ _

@[simp, grind =]
lemma mem_cutEdges_mk_iff {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u v : V} :
    s(u, v) ∈ cutEdges G S ↔ G.Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S)) := by
  rw [cutEdges, Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.lift_mk]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

lemma mem_cutEdges_iff {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {e : Sym2 V} :
    e ∈ cutEdges G S ↔ e ∈ G.edgeFinset ∧ ∃ u ∈ S, ∃ v ∉ S, e = s(u, v) := by
  induction e with
  | h a b =>
    rw [mem_cutEdges_mk_iff, mem_edgeFinset, mem_edgeSet]
    constructor
    · rintro ⟨hadj, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · exact ⟨hadj, a, ha, b, hb, rfl⟩
      · exact ⟨hadj, b, hb, a, ha, Sym2.eq_swap⟩
    · rintro ⟨hadj, u, hu, v, hv, heq⟩
      refine ⟨hadj, ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hv, hu⟩

/-- The cut of a singleton `{v}` equals the set of edges of `G` incident to `v`. -/
lemma cutEdges_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    cutEdges G {v} = incidentEdges G.edgeFinset v := by
  ext e
  induction e with
  | h a b =>
    rw [mem_cutEdges_mk_iff, mem_incidentEdges_iff, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff]
    simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨hadj, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
      · exact ⟨hadj, Or.inl rfl⟩
      · exact ⟨hadj, Or.inr rfl⟩
    · rintro ⟨hadj, rfl | rfl⟩
      · exact ⟨hadj, Or.inl ⟨rfl, hadj.ne'⟩⟩
      · exact ⟨hadj, Or.inr ⟨hadj.ne, rfl⟩⟩

private lemma exists_cutEdge_mem_walk_edges {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {a b : V} (w : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ e ∈ w.edges, e ∈ cutEdges G S := by
  induction w with
  | nil => exact (hb ha).elim
  | @cons x y z hxy w' ih =>
    by_cases hy : y ∈ S
    · obtain ⟨e, hew, hec⟩ := ih hy hb
      exact ⟨e, List.mem_cons_of_mem _ hew, hec⟩
    · exact ⟨s(x, y), List.mem_cons_self .., mem_cutEdges_mk_iff.mpr ⟨hxy, Or.inl ⟨ha, hy⟩⟩⟩

/-- Every tour `T : Tour G` crosses every proper nonempty vertex cut `S` at least twice. -/
theorem Tour.two_le_card_inter_cutEdges {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : Tour G) {S : Finset V} (hS : S.Nonempty) (hSc : (Finset.univ \ S).Nonempty) :
    2 ≤ (T.edgeSet ∩ cutEdges G S).card := by
  obtain ⟨u₀, hu₀⟩ := hS
  obtain ⟨w₀, hw₀_mem⟩ := hSc
  have hw₀ : w₀ ∉ S := (Finset.mem_sdiff.mp hw₀_mem).2
  let c : G.Walk u₀ u₀ := T.walk.rotate u₀ (T.isHamiltonianCycle.mem_support u₀)
  have hc_ham : c.IsHamiltonianCycle := (T.rotate u₀).isHamiltonianCycle
  have hw₀_supp : w₀ ∈ c.support := hc_ham.mem_support w₀
  let p : G.Walk u₀ w₀ := c.takeUntil w₀ hw₀_supp
  let q : G.Walk w₀ u₀ := c.dropUntil w₀ hw₀_supp
  have hsplit : p.append q = c := c.take_spec hw₀_supp
  have hedges : c.edges = p.edges ++ q.edges := by
    rw [← hsplit, Walk.edges_append]
  have hdisj : ∀ a ∈ p.edges, ∀ b ∈ q.edges, a ≠ b := by
    have hnodup : (p.edges ++ q.edges).Nodup := hedges ▸ hc_ham.isCycle.isTrail.edges_nodup
    exact (List.nodup_append.mp hnodup).2.2
  obtain ⟨e₁, he₁p, he₁c⟩ := exists_cutEdge_mem_walk_edges p hu₀ hw₀
  obtain ⟨e₂, he₂qrev, he₂c⟩ := exists_cutEdge_mem_walk_edges q.reverse hu₀ hw₀
  have he₂q : e₂ ∈ q.edges := by
    rwa [Walk.edges_reverse, List.mem_reverse] at he₂qrev
  have hne : e₁ ≠ e₂ := hdisj e₁ he₁p e₂ he₂q
  have he₁T : e₁ ∈ T.edgeSet ∩ cutEdges G S := by
    refine Finset.mem_inter.mpr ⟨?_, he₁c⟩
    rw [← T.edgeSet_rotate u₀, Tour.mem_edgeSet_iff, Tour.walk_rotate]
    change e₁ ∈ c.edges
    rw [hedges]
    exact List.mem_append_left _ he₁p
  have he₂T : e₂ ∈ T.edgeSet ∩ cutEdges G S := by
    refine Finset.mem_inter.mpr ⟨?_, he₂c⟩
    rw [← T.edgeSet_rotate u₀, Tour.mem_edgeSet_iff, Tour.walk_rotate]
    change e₂ ∈ c.edges
    rw [hedges]
    exact List.mem_append_right _ he₂q
  have hsub : ({e₁, e₂} : Finset (Sym2 V)) ⊆ T.edgeSet ∩ cutEdges G S := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact he₁T
    · rw [Finset.mem_singleton.mp he]
      exact he₂T
  simpa [Finset.card_pair hne] using Finset.card_le_card hsub

/-- The standard Dantzig–Fulkerson–Johnson subtour LP relaxation of the symmetric TSP on `G`,
imposing degree equalities `x(δ({v})) = 2` for all `v : V` and subtour elimination inequalities
`x(δ(S)) ≥ 2` for all proper nonempty subsets `S ⊂ V`. -/
def subtourLPRelaxation (G : SimpleGraph V) [DecidableRel G.Adj] :
    TSPLPRelaxation G V {S : Finset V // S.Nonempty ∧ S ≠ Finset.univ} where
  eqCoeff v e := if e ∈ cutEdges G {v} then 1 else 0
  eqRhs _ := 2
  ineqCoeff S e := if e ∈ cutEdges G S.1 then 1 else 0
  ineqRhs _ := 2
  tour_eq T v := by
    rw [sum_indicator_mul_tourIncidence, cutEdges_singleton]
    have hEq : T.edgeSet ∩ incidentEdges G.edgeFinset v = incidentEdges T.edgeSet v := by
      ext e
      simp only [Finset.mem_inter, mem_incidentEdges_iff]
      exact ⟨fun ⟨heT, _, hv⟩ ↦ ⟨heT, hv⟩,
        fun ⟨heT, hv⟩ ↦ ⟨heT, T.edgeSet_subset_edgeFinset heT, hv⟩⟩
    rw [hEq, ← incidentDegree_def, T.incidentDegree_eq_two v]
    norm_num
  tour_ineq T S := by
    rw [sum_indicator_mul_tourIncidence]
    have hSc : (Finset.univ \ S.1).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact S.2.2 (Finset.eq_univ_iff_forall.mpr fun v ↦ hsub (Finset.mem_univ v))
    exact_mod_cast T.two_le_card_inter_cutEdges S.2.1 hSc

@[simp, grind =]
lemma subtourLPRelaxation_eqCoeff (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (e : Sym2 V) :
    (subtourLPRelaxation G).eqCoeff v e = if e ∈ cutEdges G {v} then 1 else 0 := by rfl

@[simp, grind =]
lemma subtourLPRelaxation_eqRhs (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (subtourLPRelaxation G).eqRhs v = 2 := by rfl

@[simp, grind =]
lemma subtourLPRelaxation_ineqCoeff (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : {S : Finset V // S.Nonempty ∧ S ≠ Finset.univ}) (e : Sym2 V) :
    (subtourLPRelaxation G).ineqCoeff S e = if e ∈ cutEdges G S.1 then 1 else 0 := by rfl

@[simp, grind =]
lemma subtourLPRelaxation_ineqRhs (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : {S : Finset V // S.Nonempty ∧ S ≠ Finset.univ}) :
    (subtourLPRelaxation G).ineqRhs S = 2 := by rfl

/-- Explicit characterization of primal feasibility for `subtourLPRelaxation G`: box bounds
`0 ≤ x e ≤ 1`, degree equalities `∑ e ∈ cutEdges G {v}, x e = 2`, and subtour cut inequalities
`2 ≤ ∑ e ∈ cutEdges G S, x e` for all proper nonempty `S`. -/
theorem subtourLPRelaxation_isLPFeasible_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Sym2 V → ℝ) :
    (subtourLPRelaxation G).IsLPFeasible x ↔
      (∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1) ∧
      (∀ v : V, ∑ e ∈ cutEdges G {v}, x e = 2) ∧
      (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ ∑ e ∈ cutEdges G S, x e) := by
  have hsum : ∀ (S : Finset V),
      ∑ e ∈ G.edgeFinset, (if e ∈ cutEdges G S then (1 : ℝ) else 0) * x e =
        ∑ e ∈ cutEdges G S, x e := by
    intro S
    simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    congr 1
    ext e
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun he ↦ cutEdges_subset_edgeFinset G S he
  rw [TSPLPRelaxation.isLPFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall_congr' fun v ↦ ?_
    change (∑ e ∈ G.edgeFinset, (if e ∈ cutEdges G {v} then (1 : ℝ) else 0) * x e = 2) ↔ _
    rw [hsum {v}]
  · constructor
    · intro h S hS hSne
      have h' := h ⟨S, hS, hSne⟩
      change 2 ≤ ∑ e ∈ G.edgeFinset, (if e ∈ cutEdges G S then (1 : ℝ) else 0) * x e at h'
      rwa [hsum S] at h'
    · intro h S
      change 2 ≤ ∑ e ∈ G.edgeFinset, (if e ∈ cutEdges G S.1 then (1 : ℝ) else 0) * x e
      rw [hsum S.1]
      exact h S.1 S.2.1 S.2.2

end SubtourLP

/-! ### Sparse subgraph restriction and fixed-edge LP monotonicity (Section 5.2.1) -/

section SparseFixedLP

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]

/-- Zero-extension of an edge vector `x` from a subgraph `H` to all edges of `Sym2 V`. -/
def zeroExtend (H : SimpleGraph V) [DecidableRel H.Adj] (x : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  if e ∈ H.edgeFinset then x e else 0

lemma zeroExtend_def (H : SimpleGraph V) [DecidableRel H.Adj] (x : Sym2 V → ℝ) :
    zeroExtend H x = fun e ↦ if e ∈ H.edgeFinset then x e else 0 := by rfl

@[simp, grind =]
lemma zeroExtend_apply (H : SimpleGraph V) [DecidableRel H.Adj] (x : Sym2 V → ℝ) (e : Sym2 V) :
    zeroExtend H x e = if e ∈ H.edgeFinset then x e else 0 := by rfl

omit [DecidableEq V] in
lemma edgeFinset_subset_of_le {H : SimpleGraph V} [DecidableRel H.Adj] (hle : H ≤ G) :
    H.edgeFinset ⊆ G.edgeFinset := by
  intro e he
  exact mem_edgeFinset.mpr (edgeSet_mono hle (mem_edgeFinset.mp he))

private lemma sum_mul_zeroExtend {H : SimpleGraph V} [DecidableRel H.Adj] (hle : H ≤ G)
    (f x : Sym2 V → ℝ) :
    ∑ e ∈ G.edgeFinset, f e * zeroExtend H x e = ∑ e ∈ H.edgeFinset, f e * x e := by
  simp_rw [zeroExtend_apply, mul_ite, mul_zero, ← Finset.sum_filter]
  congr 1
  ext e
  simp only [Finset.mem_filter, and_iff_right_iff_imp]
  exact fun he ↦ edgeFinset_subset_of_le hle he

/-- Restricting a TSP LP relaxation `lp` on `G` to a sparse subgraph `H ≤ G` and adjoining edge
fixing equations `x e = 1` for all `e ∈ S_fix ⊆ H.edgeFinset` valid on all tours of `H`. -/
def TSPLPRelaxation.restrictSubgraphFixed (lp : TSPLPRelaxation G ιEq ιIneq)
    {H : SimpleGraph V} [DecidableRel H.Adj] (hle : H ≤ G)
    (S_fix : Finset (Sym2 V)) (hS_fix : S_fix ⊆ H.edgeFinset)
    (hFix : ∀ T : Tour H, S_fix ⊆ T.edgeSet) :
    TSPLPRelaxation H (ιEq ⊕ {e : Sym2 V // e ∈ S_fix}) ιIneq where
  eqCoeff
    | Sum.inl i, e => lp.eqCoeff i e
    | Sum.inr e₀, e => if e = e₀.1 then 1 else 0
  eqRhs
    | Sum.inl i => lp.eqRhs i
    | Sum.inr _ => 1
  ineqCoeff := lp.ineqCoeff
  ineqRhs := lp.ineqRhs
  tour_eq T i := by
    cases i with
    | inl i =>
      have hEq : ∑ e ∈ H.edgeFinset, lp.eqCoeff i e * tourIncidence T e =
          ∑ e ∈ G.edgeFinset, lp.eqCoeff i e * tourIncidence (T.mapLe hle) e := by
        rw [sum_mul_tourIncidence, sum_mul_tourIncidence, Tour.edgeSet_mapLe]
      rw [hEq]
      exact lp.tour_eq (T.mapLe hle) i
    | inr e₀ =>
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' H.edgeFinset e₀.1 (tourIncidence T)]
      simp [hS_fix e₀.2, hFix T e₀.2]
  tour_ineq T j := by
    have hEq : ∑ e ∈ H.edgeFinset, lp.ineqCoeff j e * tourIncidence T e =
        ∑ e ∈ G.edgeFinset, lp.ineqCoeff j e * tourIncidence (T.mapLe hle) e := by
      rw [sum_mul_tourIncidence, sum_mul_tourIncidence, Tour.edgeSet_mapLe]
    rw [hEq]
    exact lp.tour_ineq (T.mapLe hle) j

/-- Every primal-feasible vector `x` for the sparse/fixed LP zero-extends to a primal-feasible
vector for the original LP `lp` on `G`. -/
theorem zeroExtend_isLPFeasible {lp : TSPLPRelaxation G ιEq ιIneq}
    {H : SimpleGraph V} [DecidableRel H.Adj] (hle : H ≤ G)
    {S_fix : Finset (Sym2 V)} (hS_fix : S_fix ⊆ H.edgeFinset)
    (hFix : ∀ T : Tour H, S_fix ⊆ T.edgeSet) {x : Sym2 V → ℝ}
    (hx : (lp.restrictSubgraphFixed hle S_fix hS_fix hFix).IsLPFeasible x) :
    lp.IsLPFeasible (zeroExtend H x) := by
  rcases hx with ⟨hbox, heq, hineq⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e _
    rw [zeroExtend_apply]
    split_ifs with heH
    · exact hbox e heH
    · norm_num
  · intro i
    rw [sum_mul_zeroExtend hle]
    exact heq (Sum.inl i)
  · intro j
    rw [sum_mul_zeroExtend hle]
    exact hineq j

/-- Zero-extending a vector from `H ≤ G` preserves the linear TSP objective value. -/
lemma sum_dist_mul_zeroExtend {H : SimpleGraph V} [DecidableRel H.Adj] (hle : H ≤ G)
    (d x : Sym2 V → ℝ) :
    ∑ e ∈ G.edgeFinset, d e * zeroExtend H x e = ∑ e ∈ H.edgeFinset, d e * x e :=
  sum_mul_zeroExtend hle d x

/-- Lifting a dual solution `dual : TSPLPDual lp` to the sparse/fixed relaxation
`lp.restrictSubgraphFixed`, assigning each fixed-edge equation `x e = 1` the optimal dual
multiplier `dual.reducedCost d e`. -/
def TSPLPDual.liftRestrictSubgraphFixed {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp)
    {H : SimpleGraph V} [DecidableRel H.Adj] (hle : H ≤ G)
    (S_fix : Finset (Sym2 V)) (hS_fix : S_fix ⊆ H.edgeFinset)
    (hFix : ∀ T : Tour H, S_fix ⊆ T.edgeSet) :
    TSPLPDual (lp.restrictSubgraphFixed hle S_fix hS_fix hFix) where
  yEq
    | Sum.inl i => dual.yEq i
    | Sum.inr e₀ => dual.reducedCost d e₀.1
  yIneq := dual.yIneq
  yIneq_nonneg := dual.yIneq_nonneg

private lemma reducedCost_liftRestrictSubgraphFixed {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp)
    {H : SimpleGraph V} [DecidableRel H.Adj] (hle : H ≤ G)
    (S_fix : Finset (Sym2 V)) (hS_fix : S_fix ⊆ H.edgeFinset)
    (hFix : ∀ T : Tour H, S_fix ⊆ T.edgeSet) (e : Sym2 V) :
    (dual.liftRestrictSubgraphFixed d hle S_fix hS_fix hFix).reducedCost d e =
      if e ∈ S_fix then 0 else dual.reducedCost d e := by
  rw [TSPLPDual.reducedCost_apply, TSPLPDual.reducedCost_apply, Fintype.sum_sum_type]
  have hfixSum :
      ∑ e₀ : {e : Sym2 V // e ∈ S_fix},
        dual.reducedCost d e₀.1 * (if e = e₀.1 then (1 : ℝ) else 0) =
        if e ∈ S_fix then dual.reducedCost d e else 0 := by
    rw [Finset.sum_coe_sort S_fix
      (fun e₀ ↦ dual.reducedCost d e₀ * (if e = e₀ then (1 : ℝ) else 0))]
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq S_fix e (dual.reducedCost d)]
  change d e - ((∑ i : ιEq, dual.yEq i * lp.eqCoeff i e) +
      ∑ e₀ : {e : Sym2 V // e ∈ S_fix},
        dual.reducedCost d e₀.1 * (if e = e₀.1 then (1 : ℝ) else 0)) -
      (∑ j : ιIneq, dual.yIneq j * lp.ineqCoeff j e) = _
  rw [hfixSum, TSPLPDual.reducedCost_apply]
  split_ifs <;> ring

/-- Exact dual lower-bound gain when passing to a sparse subgraph `H ≤ G` with fixed edges
`S_fix`: removing edges in `G \ H` adds `max (-r_e) 0`, and fixing edges in `S_fix` adds
`max r_e 0`. -/
theorem TSPLPDual.lowerBound_liftRestrictSubgraphFixed {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp)
    {H : SimpleGraph V} [DecidableRel H.Adj] (hle : H ≤ G)
    (S_fix : Finset (Sym2 V)) (hS_fix : S_fix ⊆ H.edgeFinset)
    (hFix : ∀ T : Tour H, S_fix ⊆ T.edgeSet) :
    (dual.liftRestrictSubgraphFixed d hle S_fix hS_fix hFix).lowerBound d =
      dual.lowerBound d +
        (∑ e ∈ G.edgeFinset \ H.edgeFinset, max (-dual.reducedCost d e) 0) +
        (∑ e ∈ S_fix, max (dual.reducedCost d e) 0) := by
  rw [TSPLPDual.lowerBound_def, TSPLPDual.lowerBound_def, Fintype.sum_sum_type]
  have hfixRhs :
      ∑ e₀ : {e : Sym2 V // e ∈ S_fix}, dual.reducedCost d e₀.1 * 1 =
        ∑ e ∈ S_fix, dual.reducedCost d e := by
    simp_rw [mul_one]
    exact Finset.sum_coe_sort S_fix (dual.reducedCost d)
  have hHsplit :
      ∑ e ∈ H.edgeFinset,
        max (-(dual.liftRestrictSubgraphFixed d hle S_fix hS_fix hFix).reducedCost d e) 0 =
        ∑ e ∈ H.edgeFinset \ S_fix, max (-dual.reducedCost d e) 0 := by
    rw [← Finset.sum_sdiff hS_fix]
    have h1 : ∑ e ∈ H.edgeFinset \ S_fix,
        max (-(dual.liftRestrictSubgraphFixed d hle S_fix hS_fix hFix).reducedCost d e) 0 =
        ∑ e ∈ H.edgeFinset \ S_fix, max (-dual.reducedCost d e) 0 := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [reducedCost_liftRestrictSubgraphFixed]
      simp [(Finset.mem_sdiff.mp he).2]
    have h2 : ∑ e ∈ S_fix,
        max (-(dual.liftRestrictSubgraphFixed d hle S_fix hS_fix hFix).reducedCost d e) 0 = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      rw [reducedCost_liftRestrictSubgraphFixed]
      simp [he]
    rw [h1, h2, add_zero]
  have hGsplit :
      ∑ e ∈ G.edgeFinset, max (-dual.reducedCost d e) 0 =
        (∑ e ∈ G.edgeFinset \ H.edgeFinset, max (-dual.reducedCost d e) 0) +
          (∑ e ∈ H.edgeFinset \ S_fix, max (-dual.reducedCost d e) 0) +
          (∑ e ∈ S_fix, max (-dual.reducedCost d e) 0) := by
    rw [← Finset.sum_sdiff (edgeFinset_subset_of_le hle), ← Finset.sum_sdiff hS_fix]
    ring
  have hposSum :
      ∑ e ∈ S_fix, max (dual.reducedCost d e) 0 =
        (∑ e ∈ S_fix, dual.reducedCost d e) +
          (∑ e ∈ S_fix, max (-dual.reducedCost d e) 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases le_total (dual.reducedCost d e) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
  change (∑ i : ιEq, dual.yEq i * lp.eqRhs i) +
      (∑ e₀ : {e : Sym2 V // e ∈ S_fix}, dual.reducedCost d e₀.1 * 1) +
      (∑ j : ιIneq, dual.yIneq j * lp.ineqRhs j) -
      (∑ e ∈ H.edgeFinset,
        max (-(dual.liftRestrictSubgraphFixed d hle S_fix hS_fix hFix).reducedCost d e) 0) = _
  rw [hfixRhs, hHsplit, hGsplit, hposSum]
  ring

/-- **Sparse/Fixed LP Dual Monotonicity**: passing to a sparse subgraph `H ≤ G` with fixed edges
`S_fix` never decreases the dual LP lower bound. -/
theorem TSPLPDual.lowerBound_le_liftRestrictSubgraphFixed {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp)
    {H : SimpleGraph V} [DecidableRel H.Adj] (hle : H ≤ G)
    (S_fix : Finset (Sym2 V)) (hS_fix : S_fix ⊆ H.edgeFinset)
    (hFix : ∀ T : Tour H, S_fix ⊆ T.edgeSet) :
    dual.lowerBound d ≤
      (dual.liftRestrictSubgraphFixed d hle S_fix hS_fix hFix).lowerBound d := by
  rw [dual.lowerBound_liftRestrictSubgraphFixed d hle S_fix hS_fix hFix]
  have h1 : 0 ≤ ∑ e ∈ G.edgeFinset \ H.edgeFinset, max (-dual.reducedCost d e) 0 :=
    Finset.sum_nonneg fun e _ ↦ le_max_right _ _
  have h2 : 0 ≤ ∑ e ∈ S_fix, max (dual.reducedCost d e) 0 :=
    Finset.sum_nonneg fun e _ ↦ le_max_right _ _
  linarith

/-- Removing an edge with strictly negative reduced cost strictly increases the lifted dual
lower bound. -/
theorem TSPLPDual.lowerBound_lt_liftRestrictSubgraphFixed_of_removed_neg
    {lp : TSPLPRelaxation G ιEq ιIneq} (d : Sym2 V → ℝ) (dual : TSPLPDual lp)
    {H : SimpleGraph V} [DecidableRel H.Adj] (hle : H ≤ G)
    (S_fix : Finset (Sym2 V)) (hS_fix : S_fix ⊆ H.edgeFinset)
    (hFix : ∀ T : Tour H, S_fix ⊆ T.edgeSet)
    {e : Sym2 V} (he : e ∈ G.edgeFinset \ H.edgeFinset) (hneg : dual.reducedCost d e < 0) :
    dual.lowerBound d <
      (dual.liftRestrictSubgraphFixed d hle S_fix hS_fix hFix).lowerBound d := by
  rw [dual.lowerBound_liftRestrictSubgraphFixed d hle S_fix hS_fix hFix]
  have h1 : -dual.reducedCost d e ≤
      ∑ e' ∈ G.edgeFinset \ H.edgeFinset, max (-dual.reducedCost d e') 0 :=
    le_trans (le_max_left (-dual.reducedCost d e) 0)
      (Finset.single_le_sum (f := fun e' ↦ max (-dual.reducedCost d e') 0)
        (fun e' _ ↦ le_max_right _ _) he)
  have h2 : 0 ≤ ∑ e' ∈ S_fix, max (dual.reducedCost d e') 0 :=
    Finset.sum_nonneg fun e' _ ↦ le_max_right _ _
  linarith

/-- Fixing an edge with strictly positive reduced cost strictly increases the lifted dual
lower bound. -/
theorem TSPLPDual.lowerBound_lt_liftRestrictSubgraphFixed_of_fixed_pos
    {lp : TSPLPRelaxation G ιEq ιIneq} (d : Sym2 V → ℝ) (dual : TSPLPDual lp)
    {H : SimpleGraph V} [DecidableRel H.Adj] (hle : H ≤ G)
    (S_fix : Finset (Sym2 V)) (hS_fix : S_fix ⊆ H.edgeFinset)
    (hFix : ∀ T : Tour H, S_fix ⊆ T.edgeSet)
    {e : Sym2 V} (he : e ∈ S_fix) (hpos : 0 < dual.reducedCost d e) :
    dual.lowerBound d <
      (dual.liftRestrictSubgraphFixed d hle S_fix hS_fix hFix).lowerBound d := by
  rw [dual.lowerBound_liftRestrictSubgraphFixed d hle S_fix hS_fix hFix]
  have h1 : 0 ≤ ∑ e' ∈ G.edgeFinset \ H.edgeFinset, max (-dual.reducedCost d e') 0 :=
    Finset.sum_nonneg fun e' _ ↦ le_max_right _ _
  have h2 : dual.reducedCost d e ≤ ∑ e' ∈ S_fix, max (dual.reducedCost d e') 0 :=
    le_trans (le_max_left (dual.reducedCost d e) 0)
      (Finset.single_le_sum (f := fun e' ↦ max (dual.reducedCost d e') 0)
        (fun e' _ ↦ le_max_right _ _) he)
  linarith

/-- Even when `S_fix` is only assumed to lie in a single tour `T : Tour H` (for example, any
optimal tour when all edges of `S_fix` are fixed in `(H, d)`), the sparse/fixed dual lower bound
is valid for `T.length d`. -/
theorem TSPLPDual.lowerBound_sparse_fixed_le_tour_length {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp)
    {H : SimpleGraph V} [DecidableRel H.Adj] (hle : H ≤ G)
    {S_fix : Finset (Sym2 V)} {T : Tour H} (hFix : S_fix ⊆ T.edgeSet) :
    dual.lowerBound d +
      (∑ e ∈ G.edgeFinset \ H.edgeFinset, max (-dual.reducedCost d e) 0) +
      (∑ e ∈ S_fix, max (dual.reducedCost d e) 0) ≤ T.length d := by
  have hdecomp := dual.lowerBound_add_reducedCost_le_tour_length d (T.mapLe hle)
  rw [Tour.edgeSet_mapLe, Tour.length_mapLe] at hdecomp
  have hsub2 : G.edgeFinset \ H.edgeFinset ⊆ G.edgeFinset \ T.edgeSet :=
    Finset.sdiff_subset_sdiff Subset.rfl T.edgeSet_subset_edgeFinset
  have hsum1 : ∑ e ∈ S_fix, max (dual.reducedCost d e) 0 ≤
      ∑ e ∈ T.edgeSet, max (dual.reducedCost d e) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg hFix fun e _ _ ↦ le_max_right _ _
  have hsum2 : ∑ e ∈ G.edgeFinset \ H.edgeFinset, max (-dual.reducedCost d e) 0 ≤
      ∑ e ∈ G.edgeFinset \ T.edgeSet, max (-dual.reducedCost d e) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun e _ _ ↦ le_max_right _ _
  linarith

/-- If every edge in `S_fix` is fixed (`IsFixedEdge H d e`) in a sparse subgraph `H ≤ G`, then
the lifted dual lower bound is valid for every optimal tour `T : Tour H` (even if `S_fix` is not
contained in non-optimal tours of `H`). -/
theorem TSPLPDual.lowerBound_sparse_fixed_le_optimal_tour_length {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp)
    {H : SimpleGraph V} [DecidableRel H.Adj] (hle : H ≤ G)
    {S_fix : Finset (Sym2 V)} (hFixed : ∀ e ∈ S_fix, IsFixedEdge H d e)
    {T : Tour H} (hT : T.IsOptimal d) :
    dual.lowerBound d +
      (∑ e ∈ G.edgeFinset \ H.edgeFinset, max (-dual.reducedCost d e) 0) +
      (∑ e ∈ S_fix, max (dual.reducedCost d e) 0) ≤ T.length d :=
  dual.lowerBound_sparse_fixed_le_tour_length d hle fun e he ↦
    isFixedEdge_iff.mp (hFixed e he) T hT

/-- Sparse/fixed LP primal monotonicity: if a dual `dual` of `lp` yields lower bound `L` on `lp`
over `G` (or in general `L` bounds all `lp`-feasible vectors), then restricting to `H ≤ G` and
fixing `S_fix` gives an LP whose primal-feasible solutions have objective at least `L`. -/
theorem TSPLPDual.lowerBound_le_restrictSubgraphFixed_primal {lp : TSPLPRelaxation G ιEq ιIneq}
    (d : Sym2 V → ℝ) (dual : TSPLPDual lp)
    {H : SimpleGraph V} [DecidableRel H.Adj] (hle : H ≤ G)
    (S_fix : Finset (Sym2 V)) (hS_fix : S_fix ⊆ H.edgeFinset)
    (hFix : ∀ T : Tour H, S_fix ⊆ T.edgeSet)
    {x : Sym2 V → ℝ} (hx : (lp.restrictSubgraphFixed hle S_fix hS_fix hFix).IsLPFeasible x) :
    dual.lowerBound d ≤ ∑ e ∈ H.edgeFinset, d e * x e := by
  rw [← sum_dist_mul_zeroExtend hle d x]
  exact dual.lowerBound_le_primal d (zeroExtend_isLPFeasible hle hS_fix hFix hx)

end SparseFixedLP

end Papers.arxiv_2307_07054
