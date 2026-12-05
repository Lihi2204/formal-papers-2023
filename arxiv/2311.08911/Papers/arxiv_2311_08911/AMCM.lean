module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Zhang, Dengji Zhao, Junyu Zhang,
   Sizhe Gu, "Connection Incentives in Cost Sharing Mechanisms with Budgets", arXiv:2311.08911,
   https://arxiv.org/abs/2311.08911. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_08911.Model
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-!
# Average Marginal Cost Mechanism (AMCM) and Its Properties

This module formalizes Section 4 (`\label{csm-ub}`, `main.tex:280-420`) of
Zhang, Zhao, Zhang, and Gu, *Connection Incentives in Cost Sharing Mechanisms with Budgets*
(`arXiv:2311.08911`): Algorithm 1 (AMCM) and Theorems 1–4.

## Main definitions

* `Papers.arxiv_2311_08911.amcmNodeSelect`: selected nodes `g(θ')` (the connected component of
  the source `s` in `G_{θ'}`).
* `Papers.arxiv_2311_08911.ConnectsToSource`, `Papers.arxiv_2311_08911.steinerCost`:
  Steiner-tree connection cost `v(S)` — the minimum edge weight of a subgraph `H ≤ G_{θ'}`
  connecting all nodes of `S` to `s` (Algorithm 1, line 5).
* `Papers.arxiv_2311_08911.amcmGame`, `Papers.arxiv_2311_08911.amcmEdgeSelect`,
  `Papers.arxiv_2311_08911.amcmCostShare`, `Papers.arxiv_2311_08911.amcmMechanism`:
  Algorithm 1 (`\label{alg}`, `main.tex:287-316`).

## Main results

* `Papers.arxiv_2311_08911.amcmMechanism_isTruthful`: **Theorem 1** (`\label{thethe3}`,
  `main.tex:333-336`) — AMCM satisfies truthfulness.
* `Papers.arxiv_2311_08911.amcmMechanism_isBudgetBalanced`: **Theorem 2** (`\label{effi}`,
  `main.tex:380-383`) — AMCM satisfies budget balance.
* `Papers.arxiv_2311_08911.amcmMechanism_satisfiesCostMonotonicity`: **Theorem 3**
  (`main.tex:388-391`) — AMCM satisfies cost monotonicity.
* `Papers.arxiv_2311_08911.amcmMechanism_isPositive`: **Theorem 4** (`main.tex:412-415`) —
  AMCM satisfies positiveness.
-/

public section

namespace Papers.arxiv_2311_08911

open Cslib.GameTheory

section PrivateHelpers

variable {V : Type*}

/-- Restricting a walk in `G` starting at `none` to the connected component of `none` gives a
walk inside `inducedOn G S` whenever `S` contains all nodes reachable from `none`. -/
private theorem reachable_inducedOn_of_walk {G : SimpleGraph (Option V)} {S : Finset V}
    (hclosed : ∀ u : Option V, G.Reachable none u → u ∈ withSource S)
    {u : Option V} (hu : G.Reachable none u) :
    (inducedOn G S).Reachable ⟨none, none_mem_withSource S⟩ ⟨u, hclosed u hu⟩ := by
  obtain ⟨w⟩ := hu
  have hstep : ∀ {x y : Option V} (q : G.Walk x y) (hx : G.Reachable none x),
      (inducedOn G S).Reachable ⟨x, hclosed x hx⟩ ⟨y, hclosed y (hx.trans ⟨q⟩)⟩ := by
    intro x y q
    induction q with
    | nil => intro _; exact SimpleGraph.Reachable.refl _
    | @cons a b d hab q' ih =>
      intro ha
      have hb : G.Reachable none b := ha.trans hab.reachable
      have hadj : (inducedOn G S).Adj ⟨a, hclosed a ha⟩ ⟨b, hclosed b hb⟩ := hab
      exact hadj.reachable.trans (ih hb)
  exact hstep w (SimpleGraph.Reachable.refl none)

/-- Restricting `H` to edges inside its `none`-connected component preserves reachability from
`none` and does not increase total edge weight when `c ≥ 0`. -/
private def sourceComponentSubgraph (H : SimpleGraph (Option V)) : SimpleGraph (Option V) where
  Adj u v := H.Adj u v ∧ H.Reachable none u ∧ H.Reachable none v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

private theorem sourceComponentSubgraph_le (H : SimpleGraph (Option V)) :
    sourceComponentSubgraph H ≤ H :=
  fun _ _ h ↦ h.1

private theorem sourceComponentSubgraph_reachable_iff (H : SimpleGraph (Option V)) (u : Option V) :
    (sourceComponentSubgraph H).Reachable none u ↔ H.Reachable none u := by
  constructor
  · exact fun ⟨w⟩ ↦ ⟨w.mapLe (sourceComponentSubgraph_le H)⟩
  · rintro ⟨w⟩
    have hstep : ∀ {x y : Option V} (q : H.Walk x y), H.Reachable none x →
        (sourceComponentSubgraph H).Reachable x y := by
      intro x y q hx
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b d hab q' ih =>
        have hb : H.Reachable none b := hx.trans hab.reachable
        have hadj : (sourceComponentSubgraph H).Adj a b := ⟨hab, hx, hb⟩
        exact hadj.reachable.trans (ih hb)
    exact hstep w (SimpleGraph.Reachable.refl none)

private theorem edgeWeightSum_mono_le [Finite V] {H₁ H₂ : SimpleGraph (Option V)}
    {c : Sym2 (Option V) → ℝ} (hc : ∀ e, 0 ≤ c e) (hle : H₁ ≤ H₂) :
    SimpleGraph.edgeWeightSum H₁ c ≤ SimpleGraph.edgeWeightSum H₂ c := by
  have := Fintype.ofFinite V
  classical
  rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  exact Finset.sum_le_sum_of_subset_of_nonneg (SimpleGraph.edgeFinset_mono hle) fun e _ _ ↦ hc e

end PrivateHelpers

section AMCM

variable {V : Type*} [Fintype V]

/-! ## Algorithm 1: Average Marginal Cost Mechanism (AMCM) -/

/-- Nodes selected by AMCM on report profile `θ'`: all non-source nodes reachable from the source
`s` in `G_{θ'}` (the non-source vertices of any spanning tree of `s`'s connected component,
Algorithm 1, lines 2–3). -/
noncomputable def amcmNodeSelect (θ' : ReportProfile V) : Finset V := by
  classical
  exact Finset.univ.filter fun i : V ↦ (inducedGraph θ').Reachable none (some i)

@[simp]
theorem mem_amcmNodeSelect_iff (θ' : ReportProfile V) (i : V) :
    i ∈ amcmNodeSelect θ' ↔ (inducedGraph θ').Reachable none (some i) := by
  classical
  simp [amcmNodeSelect]

/-- The subgraph of `G_{θ'}` induced by `g(θ') ∪ {s}` is connected. -/
theorem inducedOn_amcmNodeSelect_connected (θ' : ReportProfile V) :
    (inducedOn (inducedGraph θ') (amcmNodeSelect θ')).Connected := by
  have hclosed : ∀ u : Option V, (inducedGraph θ').Reachable none u →
      u ∈ withSource (amcmNodeSelect θ') := by
    intro u hu
    cases u with
    | none => exact none_mem_withSource _
    | some i => exact (some_mem_withSource_iff _ i).mpr ((mem_amcmNodeSelect_iff θ' i).mpr hu)
  have hne : Nonempty {u : Option V // u ∈ withSource (amcmNodeSelect θ')} :=
    ⟨⟨none, none_mem_withSource _⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  have hreach : ∀ z : {u : Option V // u ∈ withSource (amcmNodeSelect θ')},
      (inducedGraph θ').Reachable none z.1 := by
    intro ⟨u, hu⟩
    cases u with
    | none => exact SimpleGraph.Reachable.refl none
    | some i => exact (mem_amcmNodeSelect_iff θ' i).mp ((some_mem_withSource_iff _ i).mp hu)
  have hx := reachable_inducedOn_of_walk hclosed (hreach x)
  have hy := reachable_inducedOn_of_walk hclosed (hreach y)
  exact hx.symm.trans hy

/-- Subgraph `H ≤ G` connects every node in `S` to the source `s = none`. -/
@[expose] def ConnectsToSource (G H : SimpleGraph (Option V)) (S : Finset V) : Prop :=
  H ≤ G ∧ ∀ i ∈ S, H.Reachable none (some i)

private noncomputable def steinerCands (G : SimpleGraph (Option V)) (S : Finset V) :
    Finset (SimpleGraph (Option V)) := by
  classical
  exact Finset.univ.filter fun H ↦ ConnectsToSource G H S

private theorem mem_steinerCands_iff (G H : SimpleGraph (Option V)) (S : Finset V) :
    H ∈ steinerCands G S ↔ ConnectsToSource G H S := by
  classical
  simp [steinerCands]

/-- Minimum connection (Steiner tree) cost `v(S)` to connect all nodes in `S` to the source `s`
inside `G` under edge costs `c` (Algorithm 1, line 5, `main.tex:301`). Returns `0` if some node
in `S` is not reachable from `s` in `G`. -/
noncomputable def steinerCost (G : SimpleGraph (Option V)) (c : Sym2 (Option V) → ℝ)
    (S : Finset V) : ℝ :=
  if h : (steinerCands G S).Nonempty then
    SimpleGraph.edgeWeightSum
      (Finset.exists_min_image (steinerCands G S) (fun H ↦ SimpleGraph.edgeWeightSum H c) h).choose
      c
  else 0

theorem steinerCost_le_of_connectsToSource {G H : SimpleGraph (Option V)}
    {c : Sym2 (Option V) → ℝ} {S : Finset V} (hH : ConnectsToSource G H S) :
    steinerCost G c S ≤ SimpleGraph.edgeWeightSum H c := by
  have hmem : H ∈ steinerCands G S := (mem_steinerCands_iff G H S).mpr hH
  have hne : (steinerCands G S).Nonempty := ⟨H, hmem⟩
  simp only [steinerCost, hne, ↓reduceDIte]
  exact (Finset.exists_min_image (steinerCands G S) (fun K ↦ SimpleGraph.edgeWeightSum K c)
    hne).choose_spec.2 H hmem

/-- Whenever every node of `S` is reachable from `s` in `G` and `c ≥ 0`, there exists a subgraph
`H ≤ G` achieving `steinerCost G c S` whose every edge lies inside the `s`-component of `H`. -/
theorem exists_steinerMinimizer {G : SimpleGraph (Option V)} {c : Sym2 (Option V) → ℝ}
    (hc : ∀ e, 0 ≤ c e) {S : Finset V} (hreach : ∀ i ∈ S, G.Reachable none (some i)) :
    ∃ H : SimpleGraph (Option V),
      ConnectsToSource G H S ∧
      SimpleGraph.edgeWeightSum H c = steinerCost G c S ∧
      (∀ u v, H.Adj u v → H.Reachable none u ∧ H.Reachable none v) := by
  have hne : (steinerCands G S).Nonempty :=
    ⟨G, (mem_steinerCands_iff G G S).mpr ⟨le_rfl, hreach⟩⟩
  let H₀ :=
    (Finset.exists_min_image (steinerCands G S) (fun K ↦ SimpleGraph.edgeWeightSum K c) hne).choose
  have hH₀_spec :=
    (Finset.exists_min_image (steinerCands G S)
      (fun K ↦ SimpleGraph.edgeWeightSum K c) hne).choose_spec
  have hH₀_conn : ConnectsToSource G H₀ S := (mem_steinerCands_iff G H₀ S).mp hH₀_spec.1
  have hH₀_wt : SimpleGraph.edgeWeightSum H₀ c = steinerCost G c S := by
    simp only [steinerCost, hne, ↓reduceDIte, H₀]
  let H := sourceComponentSubgraph H₀
  have hH_conn : ConnectsToSource G H S :=
    ⟨(sourceComponentSubgraph_le H₀).trans hH₀_conn.1,
      fun i hi ↦ (sourceComponentSubgraph_reachable_iff H₀ (some i)).mpr (hH₀_conn.2 i hi)⟩
  have hH_wt : SimpleGraph.edgeWeightSum H c = steinerCost G c S := by
    refine le_antisymm ?_ (steinerCost_le_of_connectsToSource hH_conn)
    rw [← hH₀_wt]
    exact edgeWeightSum_mono_le hc (sourceComponentSubgraph_le H₀)
  refine ⟨H, hH_conn, hH_wt, fun u v huv ↦ ?_⟩
  exact ⟨(sourceComponentSubgraph_reachable_iff H₀ u).mpr huv.2.1,
    (sourceComponentSubgraph_reachable_iff H₀ v).mpr huv.2.2⟩

@[simp]
theorem steinerCost_empty (G : SimpleGraph (Option V)) {c : Sym2 (Option V) → ℝ}
    (hc : ∀ e, 0 ≤ c e) :
    steinerCost G c ∅ = 0 := by
  classical
  have hbot : ConnectsToSource G ⊥ ∅ := ⟨bot_le, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  have hle : steinerCost G c ∅ ≤ 0 := by
    calc steinerCost G c ∅
        ≤ SimpleGraph.edgeWeightSum (⊥ : SimpleGraph (Option V)) c :=
          steinerCost_le_of_connectsToSource hbot
      _ = 0 := by
          rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
          simp
  obtain ⟨H, _, hH_wt, _⟩ := exists_steinerMinimizer (G := G) hc (S := ∅) (fun _ h ↦ by simp at h)
  have hge : 0 ≤ steinerCost G c ∅ := by
    rw [← hH_wt, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    exact Finset.sum_nonneg fun e _ ↦ hc e
  exact le_antisymm hle hge

theorem steinerCost_mono_set {G : SimpleGraph (Option V)} {c : Sym2 (Option V) → ℝ}
    (hc : ∀ e, 0 ≤ c e) {S T : Finset V} (hST : S ⊆ T)
    (hreach : ∀ i ∈ T, G.Reachable none (some i)) :
    steinerCost G c S ≤ steinerCost G c T := by
  obtain ⟨H, hH, hH_wt, _⟩ := exists_steinerMinimizer hc hreach
  rw [← hH_wt]
  exact steinerCost_le_of_connectsToSource ⟨hH.1, fun i hi ↦ hH.2 i (hST hi)⟩

theorem steinerCost_mono_graph {G₁ G₂ : SimpleGraph (Option V)} {c : Sym2 (Option V) → ℝ}
    (hc : ∀ e, 0 ≤ c e) (hle : G₁ ≤ G₂) {S : Finset V}
    (hreach : ∀ i ∈ S, G₁.Reachable none (some i)) :
    steinerCost G₂ c S ≤ steinerCost G₁ c S := by
  obtain ⟨H, hH, hH_wt, _⟩ := exists_steinerMinimizer hc hreach
  rw [← hH_wt]
  exact steinerCost_le_of_connectsToSource ⟨hH.1.trans hle, hH.2⟩

theorem steinerCost_mono_cost {G : SimpleGraph (Option V)} {c₁ c₂ : Sym2 (Option V) → ℝ}
    (hc₂ : ∀ e, 0 ≤ c₂ e) (hle : ∀ e, c₁ e ≤ c₂ e) {S : Finset V}
    (hreach : ∀ i ∈ S, G.Reachable none (some i)) :
    steinerCost G c₁ S ≤ steinerCost G c₂ S := by
  classical
  obtain ⟨H, hH, hH_wt, _⟩ := exists_steinerMinimizer hc₂ hreach
  calc steinerCost G c₁ S
      ≤ SimpleGraph.edgeWeightSum H c₁ := steinerCost_le_of_connectsToSource hH
    _ ≤ SimpleGraph.edgeWeightSum H c₂ := by
        rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
          SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
        exact Finset.sum_le_sum fun e _ ↦ hle e
    _ = steinerCost G c₂ S := hH_wt

/-- On the entire source component `g(θ')`, the minimum Steiner cost `v(g(θ'))` equals the MST
weight of `G_{θ'}[g(θ') ∪ {s}]`. -/
theorem steinerCost_amcmNodeSelect_eq_mstWeight (c : Sym2 (Option V) → ℝ) (hc : ∀ e, 0 ≤ c e)
    (θ' : ReportProfile V) :
    steinerCost (inducedGraph θ') c (amcmNodeSelect θ') =
      mstWeight (inducedGraph θ') c (amcmNodeSelect θ') := by
  classical
  let G := inducedGraph θ'
  let U := amcmNodeSelect θ'
  have hconn : (inducedOn G U).Connected := inducedOn_amcmNodeSelect_connected θ'
  apply le_antisymm
  · -- Upper bound: the MST edge set connects `U` to `s`.
    let F := mstEdgeSet G c U
    let H := SimpleGraph.fromEdgeSet (F : Set (Sym2 (Option V)))
    have hH_le : H ≤ G := by
      intro u v huv
      rw [SimpleGraph.fromEdgeSet_adj] at huv
      exact G.mem_edgeSet.mp (mstEdgeSet_subset hconn s(u, v) (Finset.mem_coe.mp huv.1))
    have hH_conn : ConnectsToSource G H U := ⟨hH_le, mstEdgeSet_connects hconn⟩
    have hH_edges : H.edgeFinset = F := by
      ext e
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
        Finset.mem_coe]
      exact ⟨fun h ↦ h.1, fun h ↦
        ⟨h, G.not_isDiag_of_mem_edgeSet (mstEdgeSet_subset hconn e h)⟩⟩
    calc steinerCost G c U
        ≤ SimpleGraph.edgeWeightSum H c := steinerCost_le_of_connectsToSource hH_conn
      _ = ∑ e ∈ F, c e := by rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, hH_edges]
      _ = mstWeight G c U := sum_mstEdgeSet_eq_mstWeight hconn
  · -- Lower bound: a component-restricted Steiner minimizer contains a spanning tree on `U ∪ {s}`.
    have hreach : ∀ i ∈ U, G.Reachable none (some i) :=
      fun i hi ↦ (mem_amcmNodeSelect_iff θ' i).mp hi
    obtain ⟨H, hH_conn, hH_wt, _⟩ := exists_steinerMinimizer hc hreach
    have hclosed : ∀ u : Option V, H.Reachable none u → u ∈ withSource U := by
      intro u hu
      have huG : G.Reachable none u := hu.mono hH_conn.1
      cases u with
      | none => exact none_mem_withSource U
      | some i =>
        exact (some_mem_withSource_iff U i).mpr ((mem_amcmNodeSelect_iff θ' i).mpr huG)
    have hne : Nonempty {u : Option V // u ∈ withSource U} := ⟨⟨none, none_mem_withSource U⟩⟩
    have hH_ind_conn : (inducedOn H U).Connected := by
      refine ⟨fun x y ↦ ?_⟩
      have hrx : H.Reachable none x.1 := by
        cases h : x.1 with
        | none => exact SimpleGraph.Reachable.refl none
        | some i => exact hH_conn.2 i ((some_mem_withSource_iff U i).mp (h ▸ x.2))
      have hry : H.Reachable none y.1 := by
        cases h : y.1 with
        | none => exact SimpleGraph.Reachable.refl none
        | some i => exact hH_conn.2 i ((some_mem_withSource_iff U i).mp (h ▸ y.2))
      exact (reachable_inducedOn_of_walk hclosed hrx).symm.trans
        (reachable_inducedOn_of_walk hclosed hry)
    obtain ⟨T, hTH, hTtree⟩ := hH_ind_conn.exists_isTree_le
    have hTG : T ≤ inducedOn G U := hTH.trans (fun _ _ h ↦ hH_conn.1 h)
    have hT_wt :
        SimpleGraph.edgeWeightSum T (restrictCost c U) ≤ SimpleGraph.edgeWeightSum H c := by
      rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
      have hinj :
          Function.Injective (Sym2.map (Subtype.val : {u // u ∈ withSource U} → Option V)) :=
        Sym2.map.injective Subtype.val_injective
      have hsub : T.edgeFinset.image (Sym2.map Subtype.val) ⊆ H.edgeFinset := by
        intro e he
        rw [Finset.mem_image] at he
        obtain ⟨e', he', rfl⟩ := he
        induction e' using Sym2.ind with
        | _ x y => exact SimpleGraph.mem_edgeFinset.mpr (hTH (SimpleGraph.mem_edgeFinset.mp he'))
      calc ∑ e ∈ T.edgeFinset, restrictCost c U e
          = ∑ e ∈ T.edgeFinset.image (Sym2.map Subtype.val), c e := by
              rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              induction e using Sym2.ind with
              | _ x y => exact restrictCost_mk c U x y
        _ ≤ ∑ e ∈ H.edgeFinset, c e :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ hc e
    calc mstWeight G c U
        ≤ SimpleGraph.edgeWeightSum T (restrictCost c U) :=
          mstWeight_le_of_isSpanningTree ⟨hTG, hTtree⟩
      _ ≤ SimpleGraph.edgeWeightSum H c := hT_wt
      _ = steinerCost G c U := hH_wt

/-- The cooperative cost-sharing game `v` underlying AMCM on report profile `θ'`. -/
noncomputable def amcmGame (c : Sym2 (Option V) → ℝ) (hc : ∀ e, 0 ≤ c e)
    (θ' : ReportProfile V) : CostSharingGame V where
  cost S := steinerCost (inducedGraph θ') c S
  cost_empty := steinerCost_empty (inducedGraph θ') hc

theorem amcmGame_cost (c : Sym2 (Option V) → ℝ) (hc : ∀ e, 0 ≤ c e) (θ' : ReportProfile V)
    (S : Finset V) :
    (amcmGame c hc θ').cost S = steinerCost (inducedGraph θ') c S := by
  rfl

/-- Edges selected by AMCM (Algorithm 1, lines 2–3): an MST of the source component in `G_{θ'}`. -/
noncomputable def amcmEdgeSelect (c : Sym2 (Option V) → ℝ) (θ' : ReportProfile V) :
    Finset (Sym2 (Option V)) :=
  mstEdgeSet (inducedGraph θ') c (amcmNodeSelect θ')

/-- Cost shares computed by AMCM (Algorithm 1, Equation `(1)`,
`main.tex:305-313`). -/
noncomputable def amcmCostShare [DecidableEq V] (c : Sym2 (Option V) → ℝ) (hc : ∀ e, 0 ≤ c e)
    (θ' : ReportProfile V) (i : V) : ℝ :=
  (amcmGame c hc θ').shapleyScheme.share (amcmNodeSelect θ') i

/-- **Algorithm 1**: Average Marginal Cost Mechanism (`\label{alg}`, `main.tex:287-316`). -/
noncomputable def amcmMechanism [DecidableEq V] (c : Sym2 (Option V) → ℝ) (hc : ∀ e, 0 ≤ c e) :
    CostSharingMechanism V where
  nodeSelect := amcmNodeSelect
  edgeSelect := amcmEdgeSelect c
  costShare := amcmCostShare c hc
  edgeSelect_subset θ' := mstEdgeSet_subset (inducedOn_amcmNodeSelect_connected θ')
  edgeSelect_connects θ' := mstEdgeSet_connects (inducedOn_amcmNodeSelect_connected θ')
  costShare_eq_zero_of_notMem θ' i hi := by
    simp only [amcmCostShare, CostSharingGame.shapleyScheme_share, hi, ↓reduceIte]

@[simp]
theorem amcmMechanism_nodeSelect [DecidableEq V] (c : Sym2 (Option V) → ℝ) (hc : ∀ e, 0 ≤ c e) :
    (amcmMechanism c hc).nodeSelect = amcmNodeSelect := by
  rfl

@[simp]
theorem amcmMechanism_edgeSelect [DecidableEq V] (c : Sym2 (Option V) → ℝ) (hc : ∀ e, 0 ≤ c e) :
    (amcmMechanism c hc).edgeSelect = amcmEdgeSelect c := by
  rfl

@[simp]
theorem amcmMechanism_costShare [DecidableEq V] (c : Sym2 (Option V) → ℝ) (hc : ∀ e, 0 ≤ c e) :
    (amcmMechanism c hc).costShare = amcmCostShare c hc := by
  rfl

theorem amcmCostShare_eq [DecidableEq V] (c : Sym2 (Option V) → ℝ) (hc : ∀ e, 0 ≤ c e)
    (θ' : ReportProfile V) (i : V) :
    amcmCostShare c hc θ' i = (amcmGame c hc θ').shapleyScheme.share (amcmNodeSelect θ') i := by
  rfl

/-! ## Section 4.1: Properties of AMCM (Theorems 1–4) -/

/-- **Theorem 1** (`\label{thethe3}`, `main.tex:333-336`): the Average Marginal Cost Mechanism
(AMCM) satisfies truthfulness. -/
theorem amcmMechanism_isTruthful [DecidableEq V] (c : Sym2 (Option V) → ℝ) (hc : ∀ e, 0 ≤ c e) :
    (amcmMechanism c hc).IsTruthful := by
  intro θ' i θi θi' hsub hi_true hi_mis
  let θ₁ := θ'.update i θi
  let θ₂ := θ'.update i θi'
  let G₁ := inducedGraph θ₁
  let G₂ := inducedGraph θ₂
  let U := amcmNodeSelect θ₁
  let W := amcmNodeSelect θ₂
  have hG_le : G₂ ≤ G₁ := inducedGraph_le_of_update_subset θ' i hsub
  have hWU : W ⊆ U := by
    intro j hj
    exact (mem_amcmNodeSelect_iff θ₁ j).mpr (((mem_amcmNodeSelect_iff θ₂ j).mp hj).mono hG_le)
  change (amcmGame c hc θ₁).shapleyScheme.share U i ≤ (amcmGame c hc θ₂).shapleyScheme.share W i
  refine shapleyScheme_share_le_of_marginal_le (amcmGame c hc θ₁) (amcmGame c hc θ₂) hWU hi_mis
    fun S hS ↦ ?_
  have hSU : S ⊆ U := hS.trans (Finset.erase_subset i U)
  have hreach₁ : ∀ j ∈ S, G₁.Reachable none (some j) :=
    fun j hj ↦ (mem_amcmNodeSelect_iff θ₁ j).mp (hSU hj)
  have hreach₂_ins : ∀ j ∈ insert i (S ∩ W), G₂.Reachable none (some j) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjSW
    · exact (mem_amcmNodeSelect_iff θ₂ j).mp hi_mis
    · exact (mem_amcmNodeSelect_iff θ₂ j).mp (Finset.mem_inter.mp hjSW).2
  have hmarg₂_nn : 0 ≤ (amcmGame c hc θ₂).cost (insert i (S ∩ W)) -
      (amcmGame c hc θ₂).cost (S ∩ W) := by
    have hle := steinerCost_mono_set hc (Finset.subset_insert i (S ∩ W)) hreach₂_ins
    linarith [amcmGame_cost c hc θ₂ (insert i (S ∩ W)), amcmGame_cost c hc θ₂ (S ∩ W)]
  -- Pick a component-restricted optimal Steiner subgraph `H` for `S` in `G₁`.
  obtain ⟨H, hH_conn, hH_wt, hH_comp⟩ := exists_steinerMinimizer hc hreach₁
  by_cases hvis : H.Reachable none (some i)
  · -- Case A: `i` is visited by `H`, so `v₁(S ∪ {i}) - v₁(S) = 0 ≤ v₂(S ∩ W ∪ {i}) - v₂(S ∩ W)`.
    have hH_ins : ConnectsToSource G₁ H (insert i S) := by
      refine ⟨hH_conn.1, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · exact hvis
      · exact hH_conn.2 j hjS
    have hle_ins : steinerCost G₁ c (insert i S) ≤ steinerCost G₁ c S := by
      rw [← hH_wt]
      exact steinerCost_le_of_connectsToSource hH_ins
    have hge_ins : steinerCost G₁ c S ≤ steinerCost G₁ c (insert i S) :=
      steinerCost_mono_set hc (Finset.subset_insert i S) (fun j hj ↦ by
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · exact (mem_amcmNodeSelect_iff θ₁ j).mp hi_true
        · exact hreach₁ j hjS)
    have hzero : (amcmGame c hc θ₁).cost (insert i S) - (amcmGame c hc θ₁).cost S = 0 := by
      rw [amcmGame_cost, amcmGame_cost, le_antisymm hle_ins hge_ins, sub_self]
    linarith
  · -- Case B: `i` is not visited by `H`, so `H` uses no edges incident to `i`, hence `H ≤ G₂`.
    have hH_le_G₂ : H ≤ G₂ := by
      intro u v huv
      obtain ⟨hu, hv⟩ := hH_comp u v huv
      have hui : u ≠ some i := fun h ↦ hvis (h ▸ hu)
      have hvi : v ≠ some i := fun h ↦ hvis (h ▸ hv)
      have huv₁ : G₁.Adj u v := hH_conn.1 huv
      rw [inducedGraph_update_adj_of_ne θ' i θi hui hvi] at huv₁
      exact (inducedGraph_update_adj_of_ne θ' i θi' hui hvi).mpr huv₁
    -- Every `j ∈ S` is reachable from `none` in `H ≤ G₂`, hence `S ⊆ W` so `S ∩ W = S`.
    have hSW : S ⊆ W := fun j hj ↦
      (mem_amcmNodeSelect_iff θ₂ j).mpr ((hH_conn.2 j hj).mono hH_le_G₂)
    have hinter : S ∩ W = S := Finset.inter_eq_left.mpr hSW
    rw [hinter, amcmGame_cost, amcmGame_cost, amcmGame_cost, amcmGame_cost]
    have hv_eq : steinerCost G₂ c S = steinerCost G₁ c S := by
      refine le_antisymm ?_ (steinerCost_mono_graph hc hG_le fun j hj ↦
        (mem_amcmNodeSelect_iff θ₂ j).mp (hSW hj))
      rw [← hH_wt]
      exact steinerCost_le_of_connectsToSource ⟨hH_le_G₂, hH_conn.2⟩
    have hv_ins : steinerCost G₁ c (insert i S) ≤ steinerCost G₂ c (insert i S) :=
      steinerCost_mono_graph hc hG_le (hinter ▸ hreach₂_ins)
    linarith

/-- **Theorem 2** (`\label{effi}`, `main.tex:380-383`): the Average Marginal Cost Mechanism (AMCM)
satisfies budget balance. -/
theorem amcmMechanism_isBudgetBalanced [DecidableEq V] (c : Sym2 (Option V) → ℝ)
    (hc : ∀ e, 0 ≤ c e) :
    (amcmMechanism c hc).IsBudgetBalanced c := by
  intro θ'
  have hsum_eq : ∑ i : V, (amcmMechanism c hc).costShare θ' i =
      ∑ i ∈ amcmNodeSelect θ', (amcmGame c hc θ').shapleyScheme.share (amcmNodeSelect θ') i := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    exact (amcmMechanism c hc).costShare_eq_zero_of_notMem θ' i hi
  have hbb := (CostSharingScheme.isBudgetBalanced_one_iff _ _).mp
    (amcmGame c hc θ').shapleyScheme_isBudgetBalanced (amcmNodeSelect θ')
  rw [hsum_eq, hbb, amcmGame_cost, steinerCost_amcmNodeSelect_eq_mstWeight c hc θ',
    ← sum_mstEdgeSet_eq_mstWeight (inducedOn_amcmNodeSelect_connected θ')]
  rfl

/-- **Theorem 3** (`main.tex:388-391`): the Average Marginal Cost Mechanism (AMCM) satisfies cost
monotonicity. -/
theorem amcmMechanism_satisfiesCostMonotonicity [DecidableEq V] :
    SatisfiesCostMonotonicity (amcmMechanism (V := V)) := by
  intro c c' hc hc' θ' i e he_mem hce hother hi_c _
  let G := inducedGraph θ'
  let U := amcmNodeSelect θ'
  have hi_mem_e : some i ∈ e := (θ'.report (some i)).mem_edge e he_mem
  have hle_cost : ∀ e', c e' ≤ c' e' := by
    intro e'
    by_cases h : e' = e
    · subst h; exact hce
    · rw [hother e' h]
  change (amcmGame c hc θ').shapleyScheme.share U i ≤ (amcmGame c' hc' θ').shapleyScheme.share U i
  refine shapleyScheme_share_le_of_marginal_le (amcmGame c hc θ') (amcmGame c' hc' θ')
    Finset.Subset.rfl hi_c fun S hS ↦ ?_
  have hSU : S ⊆ U := hS.trans (Finset.erase_subset i U)
  have hinter : S ∩ U = S := Finset.inter_eq_left.mpr hSU
  rw [hinter, amcmGame_cost, amcmGame_cost, amcmGame_cost, amcmGame_cost]
  have hreach : ∀ j ∈ S, G.Reachable none (some j) :=
    fun j hj ↦ (mem_amcmNodeSelect_iff θ' j).mp (hSU hj)
  have hreach_ins : ∀ j ∈ insert i S, G.Reachable none (some j) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjS
    · exact (mem_amcmNodeSelect_iff θ' j).mp hi_c
    · exact hreach j hjS
  obtain ⟨H, hH_conn, hH_wt, hH_comp⟩ := exists_steinerMinimizer hc hreach
  by_cases hvis : H.Reachable none (some i)
  · -- Case A: `i` is visited by `H`, so `v(S ∪ {i}) - v(S) = 0 ≤ v'(S ∪ {i}) - v'(S)`.
    have hle_ins : steinerCost G c (insert i S) ≤ steinerCost G c S := by
      rw [← hH_wt]
      refine steinerCost_le_of_connectsToSource ⟨hH_conn.1, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · exact hvis
      · exact hH_conn.2 j hjS
    have hge_ins : steinerCost G c S ≤ steinerCost G c (insert i S) :=
      steinerCost_mono_set hc (Finset.subset_insert i S) hreach_ins
    have hge_ins' : steinerCost G c' S ≤ steinerCost G c' (insert i S) :=
      steinerCost_mono_set hc' (Finset.subset_insert i S) hreach_ins
    linarith
  · -- Case B: `i` is not visited by `H`, so `e ∉ H.edgeSet`, hence `v'(S) = v(S)`.
    have he_not_H : e ∉ H.edgeSet := by
      intro heH
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨hu, hv⟩ := hH_comp u v (H.mem_edgeSet.mp heH)
        rcases Sym2.mem_iff.mp hi_mem_e with rfl | rfl
        · exact hvis hu
        · exact hvis hv
    have hwt_eq : SimpleGraph.edgeWeightSum H c' = SimpleGraph.edgeWeightSum H c := by
      classical
      rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
        SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
      refine Finset.sum_congr rfl fun e' he' ↦ ?_
      have hne : e' ≠ e := fun h ↦ he_not_H (h ▸ SimpleGraph.mem_edgeFinset.mp he')
      exact hother e' hne
    have hv_eq : steinerCost G c' S = steinerCost G c S := by
      refine le_antisymm ?_ (steinerCost_mono_cost hc' hle_cost hreach)
      rw [← hH_wt, ← hwt_eq]
      exact steinerCost_le_of_connectsToSource hH_conn
    have hv_ins : steinerCost G c (insert i S) ≤ steinerCost G c' (insert i S) :=
      steinerCost_mono_cost hc' hle_cost hreach_ins
    linarith

/-- **Theorem 4** (`main.tex:412-415`): the Average Marginal Cost Mechanism (AMCM) satisfies
positiveness. -/
theorem amcmMechanism_isPositive [DecidableEq V] (c : Sym2 (Option V) → ℝ) (hc : ∀ e, 0 ≤ c e) :
    (amcmMechanism c hc).IsPositive := by
  intro θ' i
  change 0 ≤ (amcmGame c hc θ').shapleyScheme.share (amcmNodeSelect θ') i
  rw [CostSharingGame.shapleyScheme_share]
  split_ifs with hi
  · refine Finset.sum_nonneg fun S hS ↦ ?_
    refine mul_nonneg (shapleyWeight_nonneg _ _) ?_
    have hSU : S ⊆ amcmNodeSelect θ' :=
      (Finset.mem_powerset.mp hS).trans (Finset.erase_subset i _)
    have hreach : ∀ j ∈ insert i S, (inducedGraph θ').Reachable none (some j) := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · exact (mem_amcmNodeSelect_iff θ' j).mp hi
      · exact (mem_amcmNodeSelect_iff θ' j).mp (hSU hjS)
    have hle := steinerCost_mono_set hc (Finset.subset_insert i S) hreach
    linarith [amcmGame_cost c hc θ' (insert i S), amcmGame_cost c hc θ' S]
  · exact le_rfl

end AMCM

end Papers.arxiv_2311_08911
