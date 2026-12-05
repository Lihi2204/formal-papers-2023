module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Zhang, Dengji Zhao, Junyu Zhang,
   Sizhe Gu, "Cost Sharing under Private Costs and Connection Control on Directed Acyclic
   Graphs", arXiv:2311.08903, https://arxiv.org/abs/2311.08903. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Cooperative.Basic
public import CslibFrontier.GameTheory.Cooperative.ShapleyValue
public import Papers.arxiv_2311_08903.Model

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Shapley Value Based Cost Sharing Mechanism on DAGs

This module formalizes Subsection 4.1 (, `main.tex:188-295`) of
Tianyi Zhang, Dengji Zhao, Junyu Zhang, and Sizhe Gu,
*Cost Sharing under Private Costs and Connection Control on Directed Acyclic Graphs*
(`arXiv:2311.08903`), directly reusing `Cslib.GameTheory.CostSharingGame` and
`Cslib.GameTheory.shapleyValue` from `CslibFrontier`.

## Main definitions

- `coalitionGame`: the cooperative cost-sharing game `v(S)` on reachable nodes (`main.tex:219-221`).
- `shapleyMechanism`: Algorithm 1 (, `main.tex:197-232`).

## Main results

- `shapleyMechanism_not_truthful`: Theorem (`main.tex:236-238`), via the 3-node counterexample in
  `main.tex:253-272` (`x_A = 100` before cutting `(A, B)` vs. `1200 / 103 < 100` after).
- `shapleyMechanism_budgetBalance`: Theorem (`main.tex:274-276`), via
  `Cslib.GameTheory.shapleyValue_isEfficient`.
- `shapleyMechanism_positiveness`: Theorem (`main.tex:281-283`).
- `shapleyMechanism_ir`: Theorem (, `main.tex:288-291`).
- `shapleyMechanism_contractorTruthful`: contractor-side truthfulness holds even though node-side
  truthfulness fails.
-/

public section

namespace Papers.arxiv_2311_08903

/-! ### Coalition game and Algorithm 1 -/

/-- The TU cost-sharing game on the reachable agent nodes `{v : V // v ∈ reachableNodes G}`
whose coalition cost `v(S)` is the minimum total edge cost to connect all nodes in `S` to the
source `none` (`main.tex:219-221`). -/
noncomputable def coalitionGame {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph (Option V)) (wt : Option V × Option V → ℝ) :
    Cslib.GameTheory.CostSharingGame {v : V // v ∈ reachableNodes G} where
  cost S := if S = ∅ then 0 else minConnectCost G wt (S.map (Function.Embedding.subtype _))
  cost_empty := by simp

/-- For nonnegative edge weights, `(coalitionGame G wt).cost S` coincides with
`minConnectCost G wt` on every coalition `S`, including `∅`. -/
theorem coalitionGame_cost_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph (Option V)} {wt : Option V × Option V → ℝ}
    (hwt : ∀ a b, G.Adj a b → 0 ≤ wt (a, b))
    (S : Finset {v : V // v ∈ reachableNodes G}) :
    (coalitionGame G wt).cost S =
      minConnectCost G wt (S.map (Function.Embedding.subtype _)) := by
  unfold coalitionGame
  dsimp only
  split_ifs with hS
  · subst hS
    simpa using (minConnectCost_empty hwt).symm
  · rfl

/-- The grand coalition cost of `coalitionGame G wt` equals the DAG MST cost `mstCostOfGraph G wt`
on any finite DAG with nonnegative edge weights. -/
theorem coalitionGame_cost_univ {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph (Option V)} (hDAG : IsDAG G) {wt : Option V × Option V → ℝ}
    (hwt : ∀ a b, G.Adj a b → 0 ≤ wt (a, b)) :
    (coalitionGame G wt).cost Finset.univ = mstCostOfGraph G wt := by
  rw [coalitionGame_cost_eq hwt]
  have hmap : (Finset.univ : Finset {v : V // v ∈ reachableNodes G}).map
      (Function.Embedding.subtype _) = reachableNodes G := by
    ext v
    simp
  rw [hmap, minConnectCost_reachableNodes_eq_mstCostOfGraph hDAG hwt]

/-- Monotonicity of `coalitionGame G wt` under nonnegative edge weights. -/
theorem coalitionGame_cost_mono {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph (Option V)} {wt : Option V × Option V → ℝ}
    (hwt : ∀ a b, G.Adj a b → 0 ≤ wt (a, b))
    {S₁ S₂ : Finset {v : V // v ∈ reachableNodes G}} (hsub : S₁ ⊆ S₂) :
    (coalitionGame G wt).cost S₁ ≤ (coalitionGame G wt).cost S₂ := by
  rw [coalitionGame_cost_eq hwt, coalitionGame_cost_eq hwt]
  refine minConnectCost_mono wt (Finset.map_subset_map.2 hsub) ?_
  intro v hv
  rcases Finset.mem_map.1 hv with ⟨⟨x, hx⟩, _, rfl⟩
  exact hx

/-- Every agent's Shapley value in `coalitionGame G wt` is nonnegative under nonnegative edge
weights (`main.tex:285`). -/
theorem shapleyValue_coalitionGame_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph (Option V)} {wt : Option V × Option V → ℝ}
    (hwt : ∀ a b, G.Adj a b → 0 ≤ wt (a, b))
    (i : {v : V // v ∈ reachableNodes G}) :
    0 ≤ Cslib.GameTheory.shapleyValue (coalitionGame G wt) i := by
  rw [Cslib.GameTheory.shapleyValue_eq]
  refine Finset.sum_nonneg fun S _ => ?_
  refine mul_nonneg (Cslib.GameTheory.shapleyWeight_nonneg _ _) ?_
  have hmono := coalitionGame_cost_mono hwt (Finset.subset_insert i S)
  linarith

/-- Algorithm 1: The Shapley Value Based Mechanism (,
`main.tex:197-232`). Reachable nodes share `c_{k*}^{mst}` in proportion to their Shapley values
in `coalitionGame`; unreachable nodes receive share `0` (`main.tex:264`). -/
noncomputable def shapleyMechanism {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) : CostSharingMechanism V N where
  winner := selectWinner hN
  payment := vickreyPayment hN
  selectedEdges θ' := dagMstEdges θ'.graph (θ'.cost (selectWinner hN θ'))
  share θ' i :=
    if hi : i ∈ reachableNodes θ'.graph then
      (Cslib.GameTheory.shapleyValue
        (coalitionGame θ'.graph (θ'.cost (selectWinner hN θ'))) ⟨i, hi⟩ /
        contractorMstCost θ' (selectWinner hN θ')) *
        contractorMstCost θ' (selectSecond hN θ')
    else 0

@[simp]
theorem shapleyMechanism_winner {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) (θ' : ReportProfile V N) :
    (shapleyMechanism hN).winner θ' = selectWinner hN θ' := by rfl

@[simp]
theorem shapleyMechanism_payment {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) (θ' : ReportProfile V N) (j : N) :
    (shapleyMechanism hN).payment θ' j = vickreyPayment hN θ' j := by rfl

/-- Selected edge set of `shapleyMechanism`. -/
theorem shapleyMechanism_selectedEdges {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) (θ' : ReportProfile V N) :
    (shapleyMechanism hN).selectedEdges θ' =
      dagMstEdges θ'.graph (θ'.cost (selectWinner hN θ')) := by rfl

/-- Cost share of node `i` under `shapleyMechanism`. -/
theorem shapleyMechanism_share {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) (θ' : ReportProfile V N) (i : V) :
    (shapleyMechanism hN).share θ' i =
      if hi : i ∈ reachableNodes θ'.graph then
        (Cslib.GameTheory.shapleyValue
          (coalitionGame θ'.graph (θ'.cost (selectWinner hN θ'))) ⟨i, hi⟩ /
          contractorMstCost θ' (selectWinner hN θ')) *
          contractorMstCost θ' (selectSecond hN θ')
      else 0 := by rfl

/-! ### Positive properties: Budget Balance, Positiveness, IR, Contractor Truthfulness -/

/-- Theorem (`main.tex:274-276`): The Shapley value based mechanism satisfies budget balance. -/
theorem shapleyMechanism_budgetBalance {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) :
    SatisfiesBB (V := V) (shapleyMechanism hN) := by
  intro θ' hθ'
  rw [show (shapleyMechanism hN).payment = vickreyPayment hN from rfl]
  rw [sum_abs_vickreyPayment hN hθ']
  set jStar := selectWinner hN θ'
  set kStar := selectSecond hN θ'
  by_cases hne : (reachableNodes θ'.graph).Nonempty
  · have hposW : 0 < contractorMstCost θ' jStar := by
      rw [contractorMstCost_eq]
      exact mstCostOfGraph_pos (fun a b hab => hθ'.posCost jStar a b hab) hne
    have hnnW : ∀ a b, θ'.graph.Adj a b → 0 ≤ θ'.cost jStar (a, b) :=
      fun a b hab => le_of_lt (hθ'.posCost jStar a b hab)
    have heff := Cslib.GameTheory.shapleyValue_isEfficient
      (A := {v : V // v ∈ reachableNodes θ'.graph})
      (coalitionGame θ'.graph (θ'.cost jStar))
    rw [coalitionGame_cost_univ hθ'.isDAG hnnW] at heff
    have hsum :
        ∑ i : V, (shapleyMechanism hN).share θ' i =
          ∑ i : {v : V // v ∈ reachableNodes θ'.graph},
            (Cslib.GameTheory.shapleyValue (coalitionGame θ'.graph (θ'.cost jStar)) i /
              contractorMstCost θ' jStar) * contractorMstCost θ' kStar := by
      calc
        ∑ i : V, (shapleyMechanism hN).share θ' i
          = ∑ i ∈ reachableNodes θ'.graph,
              if hi : i ∈ reachableNodes θ'.graph then
                (Cslib.GameTheory.shapleyValue
                  (coalitionGame θ'.graph (θ'.cost jStar)) ⟨i, hi⟩ /
                  contractorMstCost θ' jStar) * contractorMstCost θ' kStar
              else 0 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
            simp only [hi, ↓reduceDIte]
        _ = ∑ i ∈ (reachableNodes θ'.graph).attach,
              (Cslib.GameTheory.shapleyValue (coalitionGame θ'.graph (θ'.cost jStar)) i /
                contractorMstCost θ' jStar) * contractorMstCost θ' kStar := by
            rw [← Finset.sum_attach (reachableNodes θ'.graph)]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [i.2, ↓reduceDIte]
        _ = ∑ i : {v : V // v ∈ reachableNodes θ'.graph},
              (Cslib.GameTheory.shapleyValue (coalitionGame θ'.graph (θ'.cost jStar)) i /
                contractorMstCost θ' jStar) * contractorMstCost θ' kStar := by
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext x
            simp
    rw [hsum, ← Finset.sum_mul, ← Finset.sum_div, heff, ← contractorMstCost_eq]
    rw [div_self (ne_of_gt hposW), one_mul]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzeroS : contractorMstCost θ' kStar = 0 := by
      rw [contractorMstCost_eq, mstCostOfGraph_eq_sum, hne]
      simp
    rw [hzeroS]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : i ∉ reachableNodes θ'.graph := by simp [hne]
    simp only [shapleyMechanism, hi, ↓reduceDIte]

/-- Theorem (`main.tex:281-283`): The Shapley value based mechanism satisfies positiveness. -/
theorem shapleyMechanism_positiveness {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) :
    SatisfiesPositiveness (V := V) (shapleyMechanism hN) := by
  intro θ' hθ' i
  unfold shapleyMechanism
  dsimp only
  split_ifs with hi
  · refine mul_nonneg (div_nonneg ?_ ?_) ?_
    · exact shapleyValue_coalitionGame_nonneg
        (fun a b hab => le_of_lt (hθ'.posCost _ a b hab)) ⟨i, hi⟩
    · rw [contractorMstCost_eq]
      exact mstCostOfGraph_nonneg (fun a b hab => le_of_lt (hθ'.posCost _ a b hab))
    · rw [contractorMstCost_eq]
      exact mstCostOfGraph_nonneg (fun a b hab => le_of_lt (hθ'.posCost _ a b hab))
  · exact le_rfl

/-- Theorem (, `main.tex:288-291`): The Shapley value based mechanism satisfies
individual rationality. -/
theorem shapleyMechanism_ir {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) :
    SatisfiesIR (V := V) (shapleyMechanism hN) :=
  satisfiesIR_of_mst_vickrey hN (shapleyMechanism hN) rfl rfl (fun _ => rfl)

/-- The Shapley value based mechanism satisfies contractor-side truthfulness. -/
theorem shapleyMechanism_contractorTruthful {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) :
    SatisfiesContractorTruthfulness (V := V) (shapleyMechanism hN) :=
  satisfiesContractorTruthfulness_of_mst_vickrey hN (shapleyMechanism hN) rfl rfl (fun _ => rfl)

/-! ### Failure of truthfulness (Theorem, `main.tex:236-272`) -/

section Counterexample

private def svGraph : Digraph (Option (Fin 3)) where
  Adj u w :=
    (u = none ∧ w = some 0) ∨
    (u = some 0 ∧ w = some 1) ∨
    (u = some 1 ∧ w = some 2) ∨
    (u = some 0 ∧ w = some 2)

private def svCutGraph : Digraph (Option (Fin 3)) where
  Adj u w :=
    (u = none ∧ w = some 0) ∨
    (u = some 1 ∧ w = some 2) ∨
    (u = some 0 ∧ w = some 2)

private def svCost (k : Fin 2) (e : Option (Fin 3) × Option (Fin 3)) : ℝ :=
  if k = 0 then
    if e = (none, some 0) then 3
    else if e = (some 0, some 1) then 2
    else if e = (some 1, some 2) then 2
    else if e = (some 0, some 2) then 100
    else 1
  else
    if e = (none, some 0) then 300
    else if e = (some 0, some 1) then 200
    else if e = (some 1, some 2) then 200
    else if e = (some 0, some 2) then 500
    else 1

private def svProfile : ReportProfile (Fin 3) (Fin 2) where
  graph := svGraph
  cost := svCost

private def svCutProfile : ReportProfile (Fin 3) (Fin 2) where
  graph := svCutGraph
  cost := svCost

private theorem svGraph_isDAG : IsDAG svGraph :=
  IsDAG.of_rank (fun x => match x with | none => 0 | some y => y.1 + 1)
    (fun _ _ h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)

private theorem svCost_pos (k : Fin 2) (u w : Option (Fin 3)) (h : svGraph.Adj u w) :
    0 < svCost k (u, w) := by
  fin_cases k <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [svCost]

private theorem svProfile_connected : ConnectedReportProfile svProfile := by
  refine ⟨⟨svGraph_isDAG, svCost_pos⟩, fun v => ?_⟩
  fin_cases v
  · exact Reachable.single (Or.inl ⟨rfl, rfl⟩)
  · exact Reachable.tail (v := some 0) (Reachable.single (Or.inl ⟨rfl, rfl⟩))
      (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Reachable.tail (v := some 0) (Reachable.single (Or.inl ⟨rfl, rfl⟩))
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

private theorem svCutGraph_le : svCutGraph ≤ svGraph := by
  intro u w h
  rcases h with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr h3))

private theorem svCutProfile_valid : ValidReportProfile svCutProfile where
  isDAG := svGraph_isDAG.mono svCutGraph_le
  posCost k u w h := svCost_pos k u w (svCutGraph_le h)

private theorem svCutProfile_update_eq :
    svCutProfile.updateNode 0 (svProfile.graph.Adj (some 0)) = svProfile := by
  ext u w
  · rw [ReportProfile.updateNode_adj]
    simp only [svCutProfile, svProfile, svCutGraph, svGraph]
    split_ifs with hu
    · subst hu
      simp
    · constructor
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro (h | ⟨rfl, _⟩ | h | h)
        · exact Or.inl h
        · exact absurd rfl hu
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
  · rw [ReportProfile.updateNode_cost]
    rfl

private theorem svGraph_reachableNodes : reachableNodes svGraph = Finset.univ :=
  svProfile_connected.reachableNodes_eq_univ

private theorem svCutGraph_not_reach_one : ¬ Reachable svCutGraph none (some (1 : Fin 3)) := by
  intro h
  rcases Relation.ReflTransGen.cases_tail h with h1 | ⟨u, _, huv⟩
  · cases h1
  · rcases huv with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2

private theorem svCutGraph_reachableNodes :
    reachableNodes svCutGraph = ({0, 2} : Finset (Fin 3)) := by
  ext v
  simp only [mem_reachableNodes, Finset.mem_insert, Finset.mem_singleton]
  have hv : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp
  rcases hv with rfl | rfl | rfl
  · simp only [true_or, iff_true]
    exact Reachable.single (Or.inl ⟨rfl, rfl⟩)
  · simp only [Fin.reduceEq, or_self, iff_false]
    exact svCutGraph_not_reach_one
  · simp only [Fin.reduceEq, false_or, iff_true]
    exact Reachable.tail (v := some 0) (Reachable.single (Or.inl ⟨rfl, rfl⟩))
      (Or.inr (Or.inr ⟨rfl, rfl⟩))

private theorem sv_edge_source_mem_of_reach {T : Finset (Option (Fin 3) × Option (Fin 3))}
    (hT : ∀ e ∈ T, svGraph.Adj e.1 e.2) {v : Fin 3}
    (hr : Reachable (edgeDigraph T) none (some v)) : (none, some (0 : Fin 3)) ∈ T := by
  rcases Relation.ReflTransGen.cases_head hr with h1 | ⟨u, hu, _⟩
  · cases h1
  · have hu' : (none, u) ∈ T := (edgeDigraph_adj T none u).1 hu
    rcases hT _ hu' with ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hu'
    · cases h1
    · cases h1
    · cases h1

private theorem sv_edge_01_mem_of_reach1 {T : Finset (Option (Fin 3) × Option (Fin 3))}
    (hT : ∀ e ∈ T, svGraph.Adj e.1 e.2)
    (hr : Reachable (edgeDigraph T) none (some (1 : Fin 3))) :
    (some (0 : Fin 3), some (1 : Fin 3)) ∈ T := by
  rcases Relation.ReflTransGen.cases_tail hr with h1 | ⟨u, _, hu⟩
  · cases h1
  · have hu' : (u, some 1) ∈ T := (edgeDigraph_adj T u (some 1)).1 hu
    rcases hT _ hu' with ⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
    · cases h2
    · exact hu'
    · cases h2
    · cases h2

private theorem sv_minConnect_0 : minConnectCost svGraph (svCost 0) {0} = 3 := by
  apply le_antisymm
  · have hsp : IsSpanningEdgeSet svGraph {0} {(none, some 0)} := by
      refine ⟨?_, ?_⟩
      · intro e he
        simp only [Finset.mem_singleton] at he
        subst he
        exact Or.inl ⟨rfl, rfl⟩
      · intro v hv
        simp only [Finset.mem_singleton] at hv
        subst hv
        exact Reachable.single (by simp)
    have hle := minConnectCost_le_of_isSpanning (wt := svCost 0) hsp
    simpa [edgeSetCost_singleton, svCost] using hle
  · obtain ⟨T, hT, hcost⟩ := exists_isSpanning_eq_minConnectCost (svCost 0)
      (S := {0}) (by rw [svGraph_reachableNodes]; exact Finset.subset_univ _)
    rw [← hcost, edgeSetCost_eq_sum]
    have hm : (none, some (0 : Fin 3)) ∈ T :=
      sv_edge_source_mem_of_reach hT.1 (hT.2 0 (by simp))
    have hsub : ({(none, some (0 : Fin 3))} : Finset _) ⊆ T := Finset.singleton_subset_iff.2 hm
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun e he _ => le_of_lt (svCost_pos 0 e.1 e.2 (hT.1 e he)))
    have hval : svCost 0 (none, some 0) = 3 := by norm_num [svCost]
    rw [Finset.sum_singleton, hval] at hsum
    exact hsum

private theorem sv_minConnect_1_le : minConnectCost svGraph (svCost 0) {0, 1} ≤ 5 := by
  have hsp : IsSpanningEdgeSet svGraph {0, 1} {(none, some 0), (some 0, some 1)} := by
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Reachable.single (by simp)
      · exact Reachable.tail (v := some 0) (Reachable.single (by simp)) (by simp)
  have hle := minConnectCost_le_of_isSpanning (wt := svCost 0) hsp
  have hne : ((none : Option (Fin 3)), some (0 : Fin 3)) ≠ (some 0, some 1) := by decide
  rw [edgeSetCost_eq_sum, Finset.sum_pair hne] at hle
  have hval : svCost 0 (none, some 0) + svCost 0 (some 0, some 1) = 5 := by norm_num [svCost]
  linarith

private theorem sv_minConnect_1_ge (S : Finset (Fin 3)) (h1 : (1 : Fin 3) ∈ S) :
    5 ≤ minConnectCost svGraph (svCost 0) S := by
  obtain ⟨T, hT, hcost⟩ := exists_isSpanning_eq_minConnectCost (svCost 0)
    (S := S) (by rw [svGraph_reachableNodes]; exact Finset.subset_univ _)
  rw [← hcost, edgeSetCost_eq_sum]
  have hm0 : (none, some (0 : Fin 3)) ∈ T := sv_edge_source_mem_of_reach hT.1 (hT.2 1 h1)
  have hm1 : (some (0 : Fin 3), some (1 : Fin 3)) ∈ T := sv_edge_01_mem_of_reach1 hT.1 (hT.2 1 h1)
  have hsub : ({(none, some (0 : Fin 3)), (some 0, some 1)} : Finset _) ⊆ T := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun e he _ => le_of_lt (svCost_pos 0 e.1 e.2 (hT.1 e he)))
  have hne : ((none : Option (Fin 3)), some (0 : Fin 3)) ≠ (some 0, some 1) := by decide
  have hval : svCost 0 (none, some 0) + svCost 0 (some 0, some 1) = 5 := by norm_num [svCost]
  rw [Finset.sum_pair hne, hval] at hsum
  exact hsum

private theorem sv_minConnect_2_le : minConnectCost svGraph (svCost 0) Finset.univ ≤ 7 := by
  let T0 : Finset (Option (Fin 3) × Option (Fin 3)) :=
    {(none, some 0), (some 0, some 1), (some 1, some 2)}
  have hsp : IsSpanningEdgeSet svGraph Finset.univ T0 := by
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [T0, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · intro v _
      fin_cases v <;> dsimp only
      · exact Reachable.single (by simp [T0])
      · exact Reachable.tail (v := some 0) (Reachable.single (by simp [T0])) (by simp [T0])
      · exact Reachable.tail (v := some 1)
          (Reachable.tail (v := some 0) (Reachable.single (by simp [T0])) (by simp [T0]))
          (by simp [T0])
  have hle := minConnectCost_le_of_isSpanning (wt := svCost 0) hsp
  have hc : edgeSetCost (svCost 0) T0 = 7 := by
    rw [edgeSetCost_eq_sum]
    simp only [T0]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [svCost]
  linarith

private theorem sv_minConnect_2_ge (S : Finset (Fin 3)) (h2 : (2 : Fin 3) ∈ S) :
    7 ≤ minConnectCost svGraph (svCost 0) S := by
  obtain ⟨T, hT, hcost⟩ := exists_isSpanning_eq_minConnectCost (svCost 0)
    (S := S) (by rw [svGraph_reachableNodes]; exact Finset.subset_univ _)
  rw [← hcost, edgeSetCost_eq_sum]
  have hr2 := hT.2 2 h2
  rcases Relation.ReflTransGen.cases_tail hr2 with hnil | ⟨u, hu, hu2⟩
  · cases hnil
  · have hu2' : (u, some 2) ∈ T := (edgeDigraph_adj T u (some 2)).1 hu2
    rcases hT.1 _ hu2' with ⟨_, hbad⟩ | ⟨_, hbad⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · cases hbad
    · cases hbad
    · have hm0 : (none, some (0 : Fin 3)) ∈ T := sv_edge_source_mem_of_reach hT.1 hr2
      have hm1 : (some (0 : Fin 3), some (1 : Fin 3)) ∈ T := sv_edge_01_mem_of_reach1 hT.1 hu
      have hsub : ({(none, some (0 : Fin 3)), (some 0, some 1), (some 1, some 2)} : Finset _) ⊆
          T := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> assumption
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun e he _ => le_of_lt (svCost_pos 0 e.1 e.2 (hT.1 e he)))
      have hval : svCost 0 (none, some 0) + (svCost 0 (some 0, some 1) +
          svCost 0 (some 1, some 2)) = 7 := by norm_num [svCost]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        hval] at hsum
      exact hsum
    · have hsub : ({(some (0 : Fin 3), some (2 : Fin 3))} : Finset _) ⊆ T :=
        Finset.singleton_subset_iff.2 hu2'
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun e he _ => le_of_lt (svCost_pos 0 e.1 e.2 (hT.1 e he)))
      have hval : svCost 0 (some 0, some 2) = 100 := by norm_num [svCost]
      rw [Finset.sum_singleton, hval] at hsum
      linarith

private theorem sv_minConnect_eq_five (S : Finset (Fin 3)) (h1 : (1 : Fin 3) ∈ S)
    (hsub : S ⊆ {0, 1}) : minConnectCost svGraph (svCost 0) S = 5 := by
  apply le_antisymm
  · exact le_trans (minConnectCost_mono (svCost 0) hsub
      (by rw [svGraph_reachableNodes]; exact Finset.subset_univ _)) sv_minConnect_1_le
  · exact sv_minConnect_1_ge S h1

private theorem sv_minConnect_eq_seven (S : Finset (Fin 3)) (h2 : (2 : Fin 3) ∈ S) :
    minConnectCost svGraph (svCost 0) S = 7 := by
  apply le_antisymm
  · exact le_trans (minConnectCost_mono (svCost 0) (Finset.subset_univ S)
      (by rw [svGraph_reachableNodes])) sv_minConnect_2_le
  · exact sv_minConnect_2_ge S h2

private theorem svProfile_mstCost0 : contractorMstCost svProfile 0 = 7 := by
  rw [contractorMstCost_eq]
  change mstCostOfGraph svGraph (svCost 0) = 7
  rw [← minConnectCost_reachableNodes_eq_mstCostOfGraph svGraph_isDAG
    (fun a b hab => le_of_lt (svCost_pos 0 a b hab))]
  rw [svGraph_reachableNodes]
  exact sv_minConnect_eq_seven Finset.univ (Finset.mem_univ 2)

private theorem svProfile_mstCost1 : contractorMstCost svProfile 1 = 700 := by
  rw [contractorMstCost_eq, mstCostOfGraph_eq_sum]
  change ∑ v ∈ reachableNodes svGraph, minInCost svGraph (svCost 1) v = 700
  rw [svGraph_reachableNodes]
  have h0 : minInCost svGraph (svCost 1) 0 = 300 := by
    apply le_antisymm
    · exact minInCost_le (svCost 1) Reachable.refl (Or.inl ⟨rfl, rfl⟩)
    · have hadj := minInParent_adj (svCost 1)
        (by rw [svGraph_reachableNodes]; exact Finset.mem_univ 0)
      rw [minInCost_eq_cost_minInParent (svCost 1)
        (by rw [svGraph_reachableNodes]; exact Finset.mem_univ 0)]
      rcases hadj with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h1]; norm_num [svCost]
      · cases h2
      · cases h2
      · cases h2
  have h1 : minInCost svGraph (svCost 1) 1 = 200 := by
    apply le_antisymm
    · exact minInCost_le (svCost 1) (svProfile_connected.connected 0)
        (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · have hadj := minInParent_adj (svCost 1)
        (by rw [svGraph_reachableNodes]; exact Finset.mem_univ 1)
      rw [minInCost_eq_cost_minInParent (svCost 1)
        (by rw [svGraph_reachableNodes]; exact Finset.mem_univ 1)]
      rcases hadj with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · cases h2
      · rw [h1]; norm_num [svCost]
      · cases h2
      · cases h2
  have h2 : minInCost svGraph (svCost 1) 2 = 200 := by
    apply le_antisymm
    · exact minInCost_le (svCost 1) (svProfile_connected.connected 1)
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · have hadj := minInParent_adj (svCost 1)
        (by rw [svGraph_reachableNodes]; exact Finset.mem_univ 2)
      rw [minInCost_eq_cost_minInParent (svCost 1)
        (by rw [svGraph_reachableNodes]; exact Finset.mem_univ 2)]
      rcases hadj with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · cases h2
      · cases h2
      · rw [h1]; norm_num [svCost]
      · rw [h1]; norm_num [svCost]
  rw [Fin.sum_univ_three]
  linarith

private theorem svCut_minConnect_0 : minConnectCost svCutGraph (svCost 0) {0} = 3 := by
  apply le_antisymm
  · have hsp : IsSpanningEdgeSet svCutGraph {0} {(none, some 0)} := by
      refine ⟨fun e he => by
        simp only [Finset.mem_singleton] at he; subst he; exact Or.inl ⟨rfl, rfl⟩,
        fun v hv => by
        simp only [Finset.mem_singleton] at hv; subst hv
        exact Reachable.single (by simp)⟩
    simpa [edgeSetCost_singleton, svCost] using minConnectCost_le_of_isSpanning (wt := svCost 0) hsp
  · obtain ⟨T, hT, hcost⟩ := exists_isSpanning_eq_minConnectCost (svCost 0) (S := {0})
      (by rw [svCutGraph_reachableNodes]; simp)
    rw [← hcost, edgeSetCost_eq_sum]
    have hm : (none, some (0 : Fin 3)) ∈ T :=
      sv_edge_source_mem_of_reach (fun e he => svCutGraph_le (hT.1 e he)) (hT.2 0 (by simp))
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.2 hm)
      (fun e he _ => le_of_lt (svCost_pos 0 e.1 e.2 (svCutGraph_le (hT.1 e he))))
    have hval : svCost 0 (none, some 0) = 3 := by norm_num [svCost]
    rw [Finset.sum_singleton, hval] at hsum
    exact hsum

private theorem svCut_minConnect_2 (S : Finset (Fin 3)) (h2 : (2 : Fin 3) ∈ S)
    (hsub : S ⊆ {0, 2}) : minConnectCost svCutGraph (svCost 0) S = 103 := by
  apply le_antisymm
  · have hsp : IsSpanningEdgeSet svCutGraph S {(none, some 0), (some 0, some 2)} := by
      refine ⟨?_, ?_⟩
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · intro v hv
        have hv' := hsub hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
        rcases hv' with rfl | rfl
        · exact Reachable.single (by simp)
        · exact Reachable.tail (v := some 0) (Reachable.single (by simp)) (by simp)
    have hle := minConnectCost_le_of_isSpanning (wt := svCost 0) hsp
    have hne : ((none : Option (Fin 3)), some (0 : Fin 3)) ≠ (some 0, some 2) := by decide
    have hval : svCost 0 (none, some 0) + svCost 0 (some 0, some 2) = 103 := by norm_num [svCost]
    rw [edgeSetCost_eq_sum, Finset.sum_pair hne, hval] at hle
    exact hle
  · obtain ⟨T, hT, hcost⟩ := exists_isSpanning_eq_minConnectCost (svCost 0) (S := S)
      (by rw [svCutGraph_reachableNodes]; exact hsub)
    rw [← hcost, edgeSetCost_eq_sum]
    have hr2 := hT.2 2 h2
    have hm0 : (none, some (0 : Fin 3)) ∈ T :=
      sv_edge_source_mem_of_reach (fun e he => svCutGraph_le (hT.1 e he)) hr2
    have hm2 : (some (0 : Fin 3), some (2 : Fin 3)) ∈ T := by
      rcases Relation.ReflTransGen.cases_tail hr2 with hnil | ⟨u, hu, hu2⟩
      · cases hnil
      · have hu2' : (u, some 2) ∈ T := (edgeDigraph_adj T u (some 2)).1 hu2
        rcases hT.1 _ hu2' with ⟨_, hbad⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · cases hbad
        · have hle : edgeDigraph T ≤ svCutGraph :=
            fun a b h => hT.1 (a, b) ((edgeDigraph_adj T a b).1 h)
          exact absurd (Reachable.mono hle hu) svCutGraph_not_reach_one
        · exact hu2'
    have hsubT : ({(none, some (0 : Fin 3)), (some 0, some 2)} : Finset _) ⊆ T := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsubT
      (fun e he _ => le_of_lt (svCost_pos 0 e.1 e.2 (svCutGraph_le (hT.1 e he))))
    have hne : ((none : Option (Fin 3)), some (0 : Fin 3)) ≠ (some 0, some 2) := by decide
    have hval : svCost 0 (none, some 0) + svCost 0 (some 0, some 2) = 103 := by norm_num [svCost]
    rw [Finset.sum_pair hne, hval] at hsum
    exact hsum

private theorem svCutProfile_mstCost0 : contractorMstCost svCutProfile 0 = 103 := by
  rw [contractorMstCost_eq]
  rw [← minConnectCost_reachableNodes_eq_mstCostOfGraph svCutProfile_valid.isDAG
    (fun a b hab => le_of_lt (svCutProfile_valid.posCost 0 a b hab))]
  change minConnectCost svCutGraph (svCost 0) (reachableNodes svCutGraph) = 103
  rw [svCutGraph_reachableNodes]
  exact svCut_minConnect_2 {0, 2} (by simp) (Finset.Subset.refl _)

private theorem svCutProfile_mstCost1 : contractorMstCost svCutProfile 1 = 800 := by
  rw [contractorMstCost_eq, mstCostOfGraph_eq_sum]
  change ∑ v ∈ reachableNodes svCutGraph, minInCost svCutGraph (svCost 1) v = 800
  rw [svCutGraph_reachableNodes]
  have hne : (0 : Fin 3) ≠ 2 := by decide
  rw [Finset.sum_pair hne]
  have h0 : minInCost svCutGraph (svCost 1) 0 = 300 := by
    apply le_antisymm
    · exact minInCost_le (svCost 1) Reachable.refl (Or.inl ⟨rfl, rfl⟩)
    · have hm0 : (0 : Fin 3) ∈ reachableNodes svCutGraph := by
        rw [svCutGraph_reachableNodes]; simp
      have hadj := minInParent_adj (svCost 1) hm0
      rw [minInCost_eq_cost_minInParent (svCost 1) hm0]
      rcases hadj with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h1]; norm_num [svCost]
      · cases h2
      · cases h2
  have h2 : minInCost svCutGraph (svCost 1) 2 = 500 := by
    apply le_antisymm
    · exact minInCost_le (svCost 1)
        (Reachable.single (G := svCutGraph) (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · have hm2 : (2 : Fin 3) ∈ reachableNodes svCutGraph := by
        rw [svCutGraph_reachableNodes]; simp
      have hadj := minInParent_adj (svCost 1) hm2
      have hpr := minInParent_reachable (svCost 1) hm2
      rw [minInCost_eq_cost_minInParent (svCost 1) hm2]
      rcases hadj with ⟨_, hbad⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · cases hbad
      · rw [h1] at hpr
        exact absurd hpr svCutGraph_not_reach_one
      · rw [h1]; norm_num [svCost]
  linarith

private theorem sv_shapley0_full :
    Cslib.GameTheory.shapleyValue (coalitionGame svGraph (svCost 0))
      ⟨0, by rw [svGraph_reachableNodes]; exact Finset.mem_univ 0⟩ = 1 := by
  let a0 : {v : Fin 3 // v ∈ reachableNodes svGraph} :=
    ⟨0, by rw [svGraph_reachableNodes]; exact Finset.mem_univ 0⟩
  let a1 : {v : Fin 3 // v ∈ reachableNodes svGraph} :=
    ⟨1, by rw [svGraph_reachableNodes]; exact Finset.mem_univ 1⟩
  let a2 : {v : Fin 3 // v ∈ reachableNodes svGraph} :=
    ⟨2, by rw [svGraph_reachableNodes]; exact Finset.mem_univ 2⟩
  have hcard : Fintype.card {v : Fin 3 // v ∈ reachableNodes svGraph} = 3 := by
    rw [Fintype.card_coe, svGraph_reachableNodes, Finset.card_univ, Fintype.card_fin]
  have herase : (Finset.univ : Finset {v : Fin 3 // v ∈ reachableNodes svGraph}).erase a0 =
      {a1, a2} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
      Finset.mem_singleton, ne_eq, Subtype.mk.injEq, a0, a1, a2]
    fin_cases x <;> decide
  have hpow : ({a1, a2} : Finset {v : Fin 3 // v ∈ reachableNodes svGraph}).powerset =
      {∅, {a1}, {a2}, {a1, a2}} := by
    ext S
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hS
      by_cases h1 : a1 ∈ S <;> by_cases h2 : a2 ∈ S
      · right; right; right
        ext x
        constructor
        · exact fun hx => hS hx
        · intro hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
      · right; left
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          have := hS hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · rfl
          · exact absurd hx h2
        · rintro rfl; exact h1
      · right; right; left
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          have := hS hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact absurd hx h1
          · rfl
        · rintro rfl; exact h2
      · left
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        have := hS hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> contradiction
    · rintro (rfl | rfl | rfl | rfl) <;> intro x hx <;> simp_all
  have hnn : ∀ a b, svGraph.Adj a b → 0 ≤ svCost 0 (a, b) :=
    fun a b hab => le_of_lt (svCost_pos 0 a b hab)
  have hc_empty : (coalitionGame svGraph (svCost 0)).cost ∅ = 0 := by simp [coalitionGame]
  have hc_0 : (coalitionGame svGraph (svCost 0)).cost {a0} = 3 := by
    rw [coalitionGame_cost_eq hnn]
    simpa [a0] using sv_minConnect_0
  have hc_1 : (coalitionGame svGraph (svCost 0)).cost {a1} = 5 := by
    rw [coalitionGame_cost_eq hnn]
    exact sv_minConnect_eq_five _ (by simp [a1]) (by intro x hx; simp [a1] at hx; simp [hx])
  have hc_01 : (coalitionGame svGraph (svCost 0)).cost {a0, a1} = 5 := by
    rw [coalitionGame_cost_eq hnn]
    exact sv_minConnect_eq_five _ (by simp [a1]) (by
      intro x hx
      rcases Finset.mem_map.1 hx with ⟨y, hy, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> simp [a0, a1])
  have hc_2 : (coalitionGame svGraph (svCost 0)).cost {a2} = 7 := by
    rw [coalitionGame_cost_eq hnn]
    exact sv_minConnect_eq_seven _ (by simp [a2])
  have hc_02 : (coalitionGame svGraph (svCost 0)).cost {a0, a2} = 7 := by
    rw [coalitionGame_cost_eq hnn]
    exact sv_minConnect_eq_seven _ (by simp [a2])
  have hc_12 : (coalitionGame svGraph (svCost 0)).cost {a1, a2} = 7 := by
    rw [coalitionGame_cost_eq hnn]
    exact sv_minConnect_eq_seven _ (by simp [a2])
  have hc_012 : (coalitionGame svGraph (svCost 0)).cost (insert a0 {a1, a2}) = 7 := by
    rw [coalitionGame_cost_eq hnn]
    exact sv_minConnect_eq_seven _ (by simp [a2])
  have h12 : a1 ≠ a2 := by intro h; exact absurd (congrArg Subtype.val h) (by decide)
  change Cslib.GameTheory.shapleyValue (coalitionGame svGraph (svCost 0)) a0 = 1
  rw [Cslib.GameTheory.shapleyValue_eq, hcard, herase, hpow]
  have hm1 : (∅ : Finset _) ∉ ({({a1}), ({a2}), ({a1, a2})} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> exact absurd h.symm (by simp)
  have hm2 : ({a1} : Finset _) ∉ ({({a2}), ({a1, a2})} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_⟩
    · intro h
      have : a1 ∈ ({a2} : Finset _) := h ▸ Finset.mem_singleton_self a1
      exact h12 (Finset.mem_singleton.1 this)
    · intro h
      have : a2 ∈ ({a1} : Finset _) :=
        h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact h12.symm (Finset.mem_singleton.1 this)
  have hm3 : ({a2} : Finset _) ∉ ({({a1, a2})} : Finset _) := by
    simp only [Finset.mem_singleton]
    intro h
    have : a1 ∈ ({a2} : Finset _) := h.symm ▸ Finset.mem_insert_self a1 {a2}
    exact h12 (Finset.mem_singleton.1 this)
  rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3, Finset.sum_singleton]
  have hins0 : insert a0 (∅ : Finset _) = {a0} := rfl
  simp only [Finset.card_empty, Finset.card_singleton, Finset.card_pair h12, hins0]
  rw [hc_empty, hc_0, hc_1, hc_01, hc_2, hc_02, hc_12, hc_012]
  simp only [Cslib.GameTheory.shapleyWeight_eq]
  norm_num [Nat.factorial]

private theorem sv_shapley0_cut :
    Cslib.GameTheory.shapleyValue (coalitionGame svCutGraph (svCost 0))
      ⟨0, by rw [svCutGraph_reachableNodes]; simp⟩ = 3 / 2 := by
  let a0 : {v : Fin 3 // v ∈ reachableNodes svCutGraph} :=
    ⟨0, by rw [svCutGraph_reachableNodes]; simp⟩
  let a2 : {v : Fin 3 // v ∈ reachableNodes svCutGraph} :=
    ⟨2, by rw [svCutGraph_reachableNodes]; simp⟩
  have hcard : Fintype.card {v : Fin 3 // v ∈ reachableNodes svCutGraph} = 2 := by
    rw [Fintype.card_coe, svCutGraph_reachableNodes, Finset.card_pair (by decide)]
  have herase : (Finset.univ : Finset {v : Fin 3 // v ∈ reachableNodes svCutGraph}).erase a0 =
      {a2} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton,
      ne_eq, Subtype.mk.injEq, a0, a2]
    rw [svCutGraph_reachableNodes] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide
  have hpow : ({a2} : Finset {v : Fin 3 // v ∈ reachableNodes svCutGraph}).powerset =
      {∅, {a2}} := by
    ext S
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton,
      Finset.subset_singleton_iff]
  have hnn : ∀ a b, svCutGraph.Adj a b → 0 ≤ svCost 0 (a, b) :=
    fun a b hab => le_of_lt (svCutProfile_valid.posCost 0 a b hab)
  have hc_empty : (coalitionGame svCutGraph (svCost 0)).cost ∅ = 0 := by simp [coalitionGame]
  have hc_0 : (coalitionGame svCutGraph (svCost 0)).cost {a0} = 3 := by
    rw [coalitionGame_cost_eq hnn]
    simpa [a0] using svCut_minConnect_0
  have hc_2 : (coalitionGame svCutGraph (svCost 0)).cost {a2} = 103 := by
    rw [coalitionGame_cost_eq hnn]
    exact svCut_minConnect_2 _ (by simp [a2]) (by intro x hx; simp [a2] at hx; simp [hx])
  have hc_02 : (coalitionGame svCutGraph (svCost 0)).cost {a0, a2} = 103 := by
    rw [coalitionGame_cost_eq hnn]
    exact svCut_minConnect_2 _ (by simp [a2]) (by
      intro x hx
      rcases Finset.mem_map.1 hx with ⟨y, hy, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> simp [a0, a2])
  change Cslib.GameTheory.shapleyValue (coalitionGame svCutGraph (svCost 0)) a0 = 3 / 2
  rw [Cslib.GameTheory.shapleyValue_eq, hcard, herase, hpow]
  have hne : (∅ : Finset _) ≠ {a2} := by simp
  rw [Finset.sum_pair hne]
  have hins0 : insert a0 (∅ : Finset _) = {a0} := rfl
  simp only [Finset.card_empty, Finset.card_singleton, hins0]
  rw [hc_empty, hc_0, hc_2, hc_02]
  simp only [Cslib.GameTheory.shapleyWeight_eq]
  norm_num [Nat.factorial]

end Counterexample

/-- Theorem (`main.tex:236-238`): The Shapley value based mechanism does not satisfy truthfulness.
Witnessed by the exact 3-node, 2-contractor DAG from `main.tex:253-272`, where node `A` (`0`)
reduces its cost share from `100` to `1200 / 103 < 100` by cutting outgoing edge `(A, B)`. -/
theorem shapleyMechanism_not_truthful (hN : 2 ≤ Fintype.card (Fin 2)) :
    ¬ SatisfiesTruthfulness (V := Fin 3) (N := Fin 2) (shapleyMechanism hN) := by
  intro hT
  have hnode := hT.1 svProfile svCutProfile svProfile_connected svCutProfile_valid svCutGraph_le
    (fun w => by
      simp only [svCutProfile, svProfile, svCutGraph, svGraph]
      constructor
      · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
        · exact Or.inl h
        · cases h
        · cases h
      · rintro (h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · exact Or.inl h
        · cases h
        · cases h
        · cases h)
    svCost_pos 0
  rw [svCutProfile_update_eq] at hnode
  have hwFull : selectWinner hN svProfile = 0 := by
    refine selectWinner_eq_of_strict_min hN svProfile 0 fun j hj => ?_
    have hj1 : j = 1 := by omega
    subst hj1
    rw [svProfile_mstCost0, svProfile_mstCost1]
    norm_num
  have hsFull : selectSecond hN svProfile = 1 :=
    selectSecond_fin2_eq hN svProfile hwFull (by decide)
  have hwCut : selectWinner hN svCutProfile = 0 := by
    refine selectWinner_eq_of_strict_min hN svCutProfile 0 fun j hj => ?_
    have hj1 : j = 1 := by omega
    subst hj1
    rw [svCutProfile_mstCost0, svCutProfile_mstCost1]
    norm_num
  have hsCut : selectSecond hN svCutProfile = 1 :=
    selectSecond_fin2_eq hN svCutProfile hwCut (by decide)
  have hshareFull : (shapleyMechanism hN).share svProfile 0 = 100 := by
    unfold shapleyMechanism
    dsimp only
    have hi : (0 : Fin 3) ∈ reachableNodes svProfile.graph := by
      simp [svProfile, svGraph_reachableNodes]
    simp only [hi, ↓reduceDIte, hwFull, hsFull, svProfile_mstCost0, svProfile_mstCost1]
    change (Cslib.GameTheory.shapleyValue (coalitionGame svGraph (svCost 0)) ⟨0, _⟩ / 7) * 700 = 100
    rw [sv_shapley0_full]
    norm_num
  have hshareCut : (shapleyMechanism hN).share svCutProfile 0 = 1200 / 103 := by
    unfold shapleyMechanism
    dsimp only
    have hi : (0 : Fin 3) ∈ reachableNodes svCutProfile.graph := by
      simp [svCutProfile, svCutGraph_reachableNodes]
    simp only [hi, ↓reduceDIte, hwCut, hsCut, svCutProfile_mstCost0, svCutProfile_mstCost1]
    change (Cslib.GameTheory.shapleyValue (coalitionGame svCutGraph (svCost 0)) ⟨0, _⟩ / 103) *
      800 = 1200 / 103
    rw [sv_shapley0_cut]
    norm_num
  rw [hshareFull, hshareCut] at hnode
  norm_num at hnode

end Papers.arxiv_2311_08903
