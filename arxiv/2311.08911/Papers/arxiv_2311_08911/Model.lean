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

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import CslibFrontier.GameTheory.Cooperative.ShapleyValue
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost Sharing Mechanisms with Budgets: Model, MST Utilities, and Shapley Lemmas

This module formalizes Section 3 (`\label{The model}`, `main.tex:226-277`) of
Zhang, Zhao, Zhang, and Gu, *Connection Incentives in Cost Sharing Mechanisms with Budgets*
(`arXiv:2311.08911`), together with shared minimum-spanning-tree and Shapley-value infrastructure
used by both the Average Marginal Cost Mechanism (AMCM) and the Saving-based Cost Sharing
Mechanism (SCSM).

## Main definitions

* `Papers.arxiv_2311_08911.NodeReport`, `Papers.arxiv_2311_08911.ReportProfile`:
  the type/report space `Θ_u` and report profile space `Θ` on vertex set `Option V` (`none` is
  the source `s`, `some i` is non-source agent `i ∈ V`).
* `Papers.arxiv_2311_08911.inducedGraph`: the undirected graph `G_{θ'}` induced by a report
  profile `θ'`, with edge set `E_{θ'} = {(u, v) | (u, v) ∈ θ'_u ∩ θ'_v}`.
* `Papers.arxiv_2311_08911.CostSharingMechanism`: Definition 1 (`\label{def2}`,
  `main.tex:238-241`), a triple `(g, f, x)` of node selection, edge selection, and cost sharing
  policies.
* `Papers.arxiv_2311_08911.CostSharingMechanism.IsTruthful`,
  `Papers.arxiv_2311_08911.CostSharingMechanism.IsBudgetFeasible`,
  `Papers.arxiv_2311_08911.SatisfiesCostMonotonicity`,
  `Papers.arxiv_2311_08911.CostSharingMechanism.IsBudgetBalanced`,
  `Papers.arxiv_2311_08911.CostSharingMechanism.IsPositive`:
  Definitions 2–6 (`main.tex:247-275`).
* `Papers.arxiv_2311_08911.mstWeight`, `Papers.arxiv_2311_08911.mstEdgeSet`:
  minimum spanning tree weight and edge set on `S ∪ {s}` via `SimpleGraph.exists_isMST`.

## Main results

* `Papers.arxiv_2311_08911.mstWeight_insert_le`: extending a connected subset `S ∪ {s}` by a
  single vertex `w` along edge `(p, w)` increases MST weight by at most `c(p, w)`.
* `Papers.arxiv_2311_08911.shapleyScheme_share_le_of_marginal_le`,
  `Papers.arxiv_2311_08911.shapleyScheme_share_ge_of_marginal_ge`:
  coalition-shrinking comparison lemmas for `Cslib.GameTheory.CostSharingGame.shapleyScheme`.
* `Papers.arxiv_2311_08911.shapleyValue_hitGame`,
  `Papers.arxiv_2311_08911.shapleyValue_unanimityGame`:
  exact Shapley values for hitting games and unanimity games, used for tree equivalences.
-/

public section

namespace Papers.arxiv_2311_08911

open Cslib.GameTheory

/-! ## Section 3: The Model (Definitions 1–6) -/

/-- A valid type or report `θ'_u ∈ Θ_u` of vertex `u` (`none` for source `s`, `some i` for
agent `i ∈ V`): a finite set of non-loop undirected edges incident to `u`. -/
@[ext]
structure NodeReport (V : Type*) (u : Option V) where
  /-- Reported set of undirected edges incident to `u`. -/
  edges : Finset (Sym2 (Option V))
  /-- No reported edge is a self-loop. -/
  not_isDiag : ∀ e ∈ edges, ¬ e.IsDiag
  /-- Every reported edge is incident to `u`. -/
  mem_edge : ∀ e ∈ edges, u ∈ e

/-- The empty report of vertex `u`. -/
def NodeReport.empty {V : Type*} (u : Option V) : NodeReport V u where
  edges := ∅
  not_isDiag _ h := (Finset.notMem_empty _ h).elim
  mem_edge _ h := (Finset.notMem_empty _ h).elim

instance {V : Type*} (u : Option V) : Inhabited (NodeReport V u) :=
  ⟨NodeReport.empty u⟩

/-- A report profile `θ' ∈ Θ` assigning each vertex `u ∈ V ∪ {s}` a set of incident edges
(`main.tex:234-236`). -/
@[ext]
structure ReportProfile (V : Type*) where
  /-- Report `θ'_u` of each vertex `u` (`none` = source `s`, `some i` = agent `i`). -/
  report : ∀ u : Option V, NodeReport V u

instance {V : Type*} : Inhabited (ReportProfile V) :=
  ⟨⟨fun u ↦ NodeReport.empty u⟩⟩

/-- Replace non-source agent `i`'s report in profile `θ'` with `r`, leaving the source `none`
and all other agents unchanged. Corresponds to `(θ_i, θ'_{-i})` (`main.tex:234`). -/
def ReportProfile.update {V : Type*} [DecidableEq V] (θ' : ReportProfile V) (i : V)
    (r : NodeReport V (some i)) : ReportProfile V where
  report u := if h : u = some i then h ▸ r else θ'.report u

@[simp]
theorem ReportProfile.update_same {V : Type*} [DecidableEq V] (θ' : ReportProfile V) (i : V)
    (r : NodeReport V (some i)) :
    (θ'.update i r).report (some i) = r := by
  simp [ReportProfile.update]

@[simp]
theorem ReportProfile.update_ne {V : Type*} [DecidableEq V] (θ' : ReportProfile V) (i : V)
    (r : NodeReport V (some i)) {u : Option V} (hu : u ≠ some i) :
    (θ'.update i r).report u = θ'.report u := by
  simp [ReportProfile.update, hu]

/-- The truthful report profile `θ_G` generated by an ambient graph `G` on `V ∪ {s}`, where each
vertex reports all of its incident edges in `G`. -/
noncomputable def ReportProfile.ofSimpleGraph {V : Type*} [Fintype V]
    (G : SimpleGraph (Option V)) : ReportProfile V where
  report u := by
    classical
    exact
      { edges := G.incidenceFinset u
        not_isDiag := fun e he ↦
          G.not_isDiag_of_mem_edgeSet (G.incidenceSet_subset u (G.mem_incidenceFinset.mp he))
        mem_edge := fun e he ↦ (G.mem_incidenceFinset.mp he).2 }

/-- The undirected graph `G_{θ'} = ⟨V ∪ {s}, E_{θ'}⟩` induced by a report profile `θ'`, where
`E_{θ'} = {(u, v) | (u, v) ∈ θ'_u ∩ θ'_v}` (`main.tex:236`). -/
def inducedGraph {V : Type*} (θ' : ReportProfile V) : SimpleGraph (Option V) where
  Adj u v := u ≠ v ∧ s(u, v) ∈ (θ'.report u).edges ∧ s(u, v) ∈ (θ'.report v).edges
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2.2, by rw [Sym2.eq_swap]; exact h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem inducedGraph_adj {V : Type*} (θ' : ReportProfile V) (u v : Option V) :
    (inducedGraph θ').Adj u v ↔
      u ≠ v ∧ s(u, v) ∈ (θ'.report u).edges ∧ s(u, v) ∈ (θ'.report v).edges := by
  rfl

theorem inducedGraph_ofSimpleGraph {V : Type*} [Fintype V] (G : SimpleGraph (Option V)) :
    inducedGraph (ReportProfile.ofSimpleGraph G) = G := by
  classical
  ext u v
  simp only [inducedGraph_adj, ReportProfile.ofSimpleGraph, SimpleGraph.mem_incidenceFinset,
    SimpleGraph.mem_incidenceSet]
  exact ⟨fun h ↦ h.2.1, fun h ↦
    ⟨h.ne, h, by rw [Sym2.eq_swap, SimpleGraph.mem_incidenceSet]; exact h.symm⟩⟩

/-- Cutting edges reported by agent `i` yields a subgraph of the graph under `i`'s larger
report. -/
theorem inducedGraph_le_of_update_subset {V : Type*} [DecidableEq V] (θ' : ReportProfile V)
    (i : V) {θi θi' : NodeReport V (some i)} (hsub : θi'.edges ⊆ θi.edges) :
    inducedGraph (θ'.update i θi') ≤ inducedGraph (θ'.update i θi) := by
  intro u v h
  rw [inducedGraph_adj] at h ⊢
  obtain ⟨hne, hu, hv⟩ := h
  refine ⟨hne, ?_, ?_⟩
  · by_cases hui : u = some i
    · subst hui
      rw [ReportProfile.update_same] at hu ⊢
      exact hsub hu
    · rw [ReportProfile.update_ne _ _ _ hui] at hu ⊢
      exact hu
  · by_cases hvi : v = some i
    · subst hvi
      rw [ReportProfile.update_same] at hv ⊢
      exact hsub hv
    · rw [ReportProfile.update_ne _ _ _ hvi] at hv ⊢
      exact hv

/-- Edges not incident to `some i` are unaffected by changing agent `i`'s report. -/
theorem inducedGraph_update_adj_of_ne {V : Type*} [DecidableEq V] (θ' : ReportProfile V) (i : V)
    (r : NodeReport V (some i)) {u v : Option V} (hu : u ≠ some i) (hv : v ≠ some i) :
    (inducedGraph (θ'.update i r)).Adj u v ↔ (inducedGraph θ').Adj u v := by
  simp only [inducedGraph_adj, ReportProfile.update_ne _ _ _ hu, ReportProfile.update_ne _ _ _ hv]

/-- **Definition 1** (`\label{def2}`, `main.tex:238-241`): a cost sharing mechanism `(g, f, x)`
consists of a node selection policy `g : Θ → 2^V`, an edge selection policy `f : Θ → 2^E`, and a
cost sharing policy `x : Θ → V → ℝ`, such that `f(θ') ⊆ E_{θ'}` connects every selected node in
`g(θ')` to the source `s`, and `x_i(θ') = 0` for `i ∉ g(θ')`. -/
@[ext]
structure CostSharingMechanism (V : Type*) where
  /-- Node selection policy `g : Θ → 2^V`. -/
  nodeSelect : ReportProfile V → Finset V
  /-- Edge selection policy `f : Θ → 2^E`. -/
  edgeSelect : ReportProfile V → Finset (Sym2 (Option V))
  /-- Cost sharing policy `x = (x_i)_{i ∈ V}`. -/
  costShare : ReportProfile V → V → ℝ
  /-- Selected edges belong to the induced graph `G_{θ'}`. -/
  edgeSelect_subset : ∀ θ' e, e ∈ edgeSelect θ' → e ∈ (inducedGraph θ').edgeSet
  /-- Selected edges connect every selected node `i ∈ g(θ')` to the source `s`. -/
  edgeSelect_connects : ∀ θ' i, i ∈ nodeSelect θ' →
    (SimpleGraph.fromEdgeSet (edgeSelect θ' : Set (Sym2 (Option V)))).Reachable none (some i)
  /-- Unselected nodes pay zero cost share. -/
  costShare_eq_zero_of_notMem : ∀ θ' i, i ∉ nodeSelect θ' → costShare θ' i = 0

/-- **Definition 2** (`\label{defic}`, `main.tex:247-250`): a cost sharing mechanism `(g, f, x)`
satisfies **truthfulness** if for every agent `i`, every true type `θ_i ∈ Θ_i`, every misreport
`θ'_i ⊆ θ_i` (`main.tex:236`), and every report profile `θ'_{-i}` of the remaining nodes,
whenever `i ∈ g(θ_i, θ'_{-i}) ∩ g(θ'_i, θ'_{-i})`, we have
`x_i(θ_i, θ'_{-i}) ≤ x_i(θ'_i, θ'_{-i})`. -/
@[expose] def CostSharingMechanism.IsTruthful {V : Type*} [DecidableEq V]
    (M : CostSharingMechanism V) : Prop :=
  ∀ (θ' : ReportProfile V) (i : V) (θi θi' : NodeReport V (some i)),
    θi'.edges ⊆ θi.edges →
    i ∈ M.nodeSelect (θ'.update i θi) →
    i ∈ M.nodeSelect (θ'.update i θi') →
    M.costShare (θ'.update i θi) i ≤ M.costShare (θ'.update i θi') i

/-- **Definition 3** (`\label{defir}`, `main.tex:254-257`): a cost sharing mechanism `(g, f, x)`
satisfies **budget feasibility (BF)** with respect to budgets `B` if `x_i(θ') ≤ B_i` for all
`i ∈ V` and `θ' ∈ Θ`. -/
@[expose] def CostSharingMechanism.IsBudgetFeasible {V : Type*} (B : V → ℝ)
    (M : CostSharingMechanism V) : Prop :=
  ∀ (θ' : ReportProfile V) (i : V), M.costShare θ' i ≤ B i

/-- **Definition 4** (`main.tex:261-263`): a cost-parameterized family of cost sharing mechanisms
satisfies **cost monotonicity (CM)** if whenever the cost of a single edge `e ∈ θ'_i` incident to
`i` increases from `c e` to `c' e` (with all other edge costs unchanged) and `i` remains selected
under both cost functions, `i`'s cost share weakly increases. -/
@[expose] def SatisfiesCostMonotonicity {V : Type*}
    (family : ∀ c : Sym2 (Option V) → ℝ, (∀ e, 0 ≤ c e) → CostSharingMechanism V) : Prop :=
  ∀ (c c' : Sym2 (Option V) → ℝ) (hc : ∀ e, 0 ≤ c e) (hc' : ∀ e, 0 ≤ c' e)
    (θ' : ReportProfile V) (i : V) (e : Sym2 (Option V)),
    e ∈ (θ'.report (some i)).edges →
    c e ≤ c' e →
    (∀ e', e' ≠ e → c' e' = c e') →
    i ∈ (family c hc).nodeSelect θ' →
    i ∈ (family c' hc').nodeSelect θ' →
    (family c hc).costShare θ' i ≤ (family c' hc').costShare θ' i

/-- **Definition 5** (`main.tex:267-269`): a cost sharing mechanism `(g, f, x)` satisfies
**budget balance (BB)** under edge costs `c` if `∑ i ∈ V, x_i(θ') = ∑ e ∈ f(θ'), c_e` for all
`θ' ∈ Θ`. -/
@[expose] def CostSharingMechanism.IsBudgetBalanced {V : Type*} [Fintype V]
    (c : Sym2 (Option V) → ℝ) (M : CostSharingMechanism V) : Prop :=
  ∀ θ' : ReportProfile V, ∑ i : V, M.costShare θ' i = ∑ e ∈ M.edgeSelect θ', c e

/-- **Definition 6** (`main.tex:273-275`): a cost sharing mechanism `(g, f, x)` satisfies
**positiveness** if `0 ≤ x_i(θ')` for all `i ∈ V` and `θ' ∈ Θ`. -/
@[expose] def CostSharingMechanism.IsPositive {V : Type*} (M : CostSharingMechanism V) : Prop :=
  ∀ (θ' : ReportProfile V) (i : V), 0 ≤ M.costShare θ' i

/-! ## Induced MSTs on `S ∪ {s}` -/

section InducedMST

variable {V : Type*}

/-- The finite vertex set `S ∪ {s}` represented inside `Option V`. -/
def withSource (S : Finset V) : Finset (Option V) :=
  Finset.cons none (S.map ⟨some, Option.some_injective V⟩) (by simp)

@[simp]
theorem none_mem_withSource (S : Finset V) : (none : Option V) ∈ withSource S := by
  simp [withSource]

@[simp]
theorem some_mem_withSource_iff (S : Finset V) (i : V) : some i ∈ withSource S ↔ i ∈ S := by
  simp [withSource]

theorem withSource_subset_withSource {S T : Finset V} (h : S ⊆ T) :
    withSource S ⊆ withSource T := by
  intro u hu
  cases u with
  | none => exact none_mem_withSource T
  | some i => exact (some_mem_withSource_iff T i).mpr (h ((some_mem_withSource_iff S i).mp hu))

theorem withSource_insert [DecidableEq V] (S : Finset V) (w : V) :
    withSource (insert w S) = insert (some w) (withSource S) := by
  ext u
  cases u with
  | none => simp [withSource]
  | some x => simp [withSource]

theorem card_withSource (S : Finset V) : (withSource S).card = S.card + 1 := by
  simp [withSource]

/-- The induced subgraph of `G` on `S ∪ {s}`. -/
abbrev inducedOn (G : SimpleGraph (Option V)) (S : Finset V) :
    SimpleGraph {u : Option V // u ∈ withSource S} :=
  G.induce (withSource S : Set (Option V))

/-- Restriction of an edge-weight function `c` to the vertex subtype `{u // u ∈ S ∪ {s}}`. -/
def restrictCost (c : Sym2 (Option V) → ℝ) (S : Finset V) :
    Sym2 {u : Option V // u ∈ withSource S} → ℝ :=
  fun e ↦ c (e.map Subtype.val)

theorem restrictCost_mk (c : Sym2 (Option V) → ℝ) (S : Finset V)
    (u v : {u : Option V // u ∈ withSource S}) :
    restrictCost c S s(u, v) = c s(u.1, v.1) := by
  rfl

/-- A canonically chosen minimum spanning tree of `G[S ∪ {s}]` when `G[S ∪ {s}]` is connected
(and `⊥` otherwise). -/
noncomputable def mstTree (G : SimpleGraph (Option V)) (c : Sym2 (Option V) → ℝ) (S : Finset V) :
    SimpleGraph {u : Option V // u ∈ withSource S} := by
  classical
  exact if h : (inducedOn G S).Connected then
    (SimpleGraph.exists_isMST h (restrictCost c S)).choose
  else ⊥

theorem mstTree_isMST {G : SimpleGraph (Option V)} {c : Sym2 (Option V) → ℝ} {S : Finset V}
    (hconn : (inducedOn G S).Connected) :
    SimpleGraph.IsMST (inducedOn G S) (restrictCost c S) (mstTree G c S) := by
  classical
  simp only [mstTree, hconn, ↓reduceDIte]
  exact (SimpleGraph.exists_isMST hconn (restrictCost c S)).choose_spec

/-- The minimum spanning tree weight `C(S)` of `G[S ∪ {s}]` (defined as `0` if disconnected). -/
noncomputable def mstWeight (G : SimpleGraph (Option V)) (c : Sym2 (Option V) → ℝ)
    (S : Finset V) : ℝ := by
  classical
  exact if (inducedOn G S).Connected then
    SimpleGraph.edgeWeightSum (mstTree G c S) (restrictCost c S)
  else 0

theorem mstWeight_eq_edgeWeightSum {G : SimpleGraph (Option V)} {c : Sym2 (Option V) → ℝ}
    {S : Finset V} (hconn : (inducedOn G S).Connected) :
    mstWeight G c S = SimpleGraph.edgeWeightSum (mstTree G c S) (restrictCost c S) := by
  classical
  simp [mstWeight, hconn]

/-- Any MST of `G[S ∪ {s}]` has total edge weight equal to `mstWeight G c S`. -/
theorem mstWeight_eq_of_isMST {G : SimpleGraph (Option V)} {c : Sym2 (Option V) → ℝ} {S : Finset V}
    {T : SimpleGraph {u : Option V // u ∈ withSource S}}
    (hT : SimpleGraph.IsMST (inducedOn G S) (restrictCost c S) T) :
    mstWeight G c S = SimpleGraph.edgeWeightSum T (restrictCost c S) := by
  have hconn : (inducedOn G S).Connected := hT.1.2.connected.mono hT.1.1
  rw [mstWeight_eq_edgeWeightSum hconn]
  exact le_antisymm ((mstTree_isMST hconn).2 T hT.1) (hT.2 _ (mstTree_isMST hconn).1)

/-- `mstWeight G c S` is at most the weight of any spanning tree of `G[S ∪ {s}]`. -/
theorem mstWeight_le_of_isSpanningTree {G : SimpleGraph (Option V)} {c : Sym2 (Option V) → ℝ}
    {S : Finset V} {T : SimpleGraph {u : Option V // u ∈ withSource S}}
    (hT : SimpleGraph.IsSpanningTree (inducedOn G S) T) :
    mstWeight G c S ≤ SimpleGraph.edgeWeightSum T (restrictCost c S) := by
  have hconn : (inducedOn G S).Connected := hT.2.connected.mono hT.1
  rw [mstWeight_eq_edgeWeightSum hconn]
  exact (mstTree_isMST hconn).2 T hT

/-- The empty subset `{s}` has a trivial zero-edge MST of weight `0`. -/
@[simp]
theorem mstWeight_empty (G : SimpleGraph (Option V)) (c : Sym2 (Option V) → ℝ) :
    mstWeight G c ∅ = 0 := by
  classical
  have hsub : Subsingleton {u : Option V // u ∈ withSource (∅ : Finset V)} := by
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    have ha : a.1 = none := by simpa [withSource] using a.2
    have hb : b.1 = none := by simpa [withSource] using b.2
    rw [ha, hb]
  have hne : Nonempty {u : Option V // u ∈ withSource (∅ : Finset V)} :=
    ⟨⟨none, none_mem_withSource ∅⟩⟩
  have hconn : (inducedOn G ∅).Connected := by
    refine ⟨fun a b ↦ ?_⟩
    rw [Subsingleton.elim a b]
  rw [mstWeight_eq_edgeWeightSum hconn, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : (mstTree G c ∅).Adj x y := SimpleGraph.mem_edgeFinset.mp he
    exact (hadj.ne (Subsingleton.elim x y)).elim

/-- The ambient edge finset in `Sym2 (Option V)` of the chosen MST on `S ∪ {s}`. -/
noncomputable def mstEdgeSet (G : SimpleGraph (Option V)) (c : Sym2 (Option V) → ℝ)
    (S : Finset V) : Finset (Sym2 (Option V)) := by
  classical
  exact if (inducedOn G S).Connected then
    (mstTree G c S).edgeFinset.image (Sym2.map Subtype.val)
  else ∅

theorem mstEdgeSet_subset {G : SimpleGraph (Option V)} {c : Sym2 (Option V) → ℝ} {S : Finset V}
    (hconn : (inducedOn G S).Connected) :
    ∀ e ∈ mstEdgeSet G c S, e ∈ G.edgeSet := by
  classical
  intro e he
  simp only [mstEdgeSet, hconn, ↓reduceIte, Finset.mem_image, SimpleGraph.mem_edgeFinset] at he
  obtain ⟨e', he', rfl⟩ := he
  induction e' using Sym2.ind with
  | _ x y =>
    exact (mstTree_isMST hconn).1.1 he'

/-- The total weight of `mstEdgeSet G c S` equals `mstWeight G c S`. -/
theorem sum_mstEdgeSet_eq_mstWeight {G : SimpleGraph (Option V)} {c : Sym2 (Option V) → ℝ}
    {S : Finset V} (hconn : (inducedOn G S).Connected) :
    ∑ e ∈ mstEdgeSet G c S, c e = mstWeight G c S := by
  classical
  have hinj : Function.Injective (Sym2.map (Subtype.val : {u // u ∈ withSource S} → Option V)) :=
    Sym2.map.injective Subtype.val_injective
  simp only [mstEdgeSet, hconn, ↓reduceIte, mstWeight_eq_edgeWeightSum hconn,
    SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  rfl

/-- Every node `i ∈ S` is connected to the source `none` via `mstEdgeSet G c S`. -/
theorem mstEdgeSet_connects {G : SimpleGraph (Option V)} {c : Sym2 (Option V) → ℝ} {S : Finset V}
    (hconn : (inducedOn G S).Connected) :
    ∀ i ∈ S, (SimpleGraph.fromEdgeSet (mstEdgeSet G c S : Set (Sym2 (Option V)))).Reachable
      none (some i) := by
  classical
  intro i hi
  let T := mstTree G c S
  have hTconn : T.Connected := (mstTree_isMST hconn).1.2.connected
  obtain ⟨w⟩ := hTconn ⟨none, none_mem_withSource S⟩ ⟨some i, (some_mem_withSource_iff S i).mpr hi⟩
  let hhom : T →g SimpleGraph.fromEdgeSet (mstEdgeSet G c S : Set (Sym2 (Option V))) :=
    { toFun := Subtype.val
      map_rel' := by
        intro a b hab
        rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨?_, fun h ↦ hab.ne (Subtype.ext h)⟩
        rw [Finset.mem_coe]
        simp only [mstEdgeSet, hconn, ↓reduceIte, Finset.mem_image]
        exact ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hab, rfl⟩ }
  exact ⟨(w.map hhom).copy rfl rfl⟩

/-- Adding edges to `G` weakly decreases the MST weight on `S ∪ {s}`. -/
theorem mstWeight_mono_graph {G₁ G₂ : SimpleGraph (Option V)} {c : Sym2 (Option V) → ℝ}
    {S : Finset V} (hle : G₁ ≤ G₂) (hconn₁ : (inducedOn G₁ S).Connected) :
    mstWeight G₂ c S ≤ mstWeight G₁ c S := by
  have hMST₁ := mstTree_isMST (c := c) hconn₁
  have hsub : inducedOn G₁ S ≤ inducedOn G₂ S := fun _ _ h ↦ hle h
  have hspan₂ : SimpleGraph.IsSpanningTree (inducedOn G₂ S) (mstTree G₁ c S) :=
    ⟨hMST₁.1.1.trans hsub, hMST₁.1.2⟩
  rw [mstWeight_eq_edgeWeightSum hconn₁]
  exact mstWeight_le_of_isSpanningTree hspan₂

/-- Increasing edge costs weakly increases the MST weight on `S ∪ {s}`. -/
theorem mstWeight_mono_cost {G : SimpleGraph (Option V)} {c₁ c₂ : Sym2 (Option V) → ℝ}
    {S : Finset V} (hle : ∀ e ∈ G.edgeSet, c₁ e ≤ c₂ e) (hconn : (inducedOn G S).Connected) :
    mstWeight G c₁ S ≤ mstWeight G c₂ S := by
  classical
  have hMST₂ := mstTree_isMST (c := c₂) hconn
  calc mstWeight G c₁ S
      ≤ SimpleGraph.edgeWeightSum (mstTree G c₂ S) (restrictCost c₁ S) :=
        mstWeight_le_of_isSpanningTree hMST₂.1
    _ ≤ SimpleGraph.edgeWeightSum (mstTree G c₂ S) (restrictCost c₂ S) := by
        rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
          SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
        refine Finset.sum_le_sum fun e he ↦ ?_
        induction e using Sym2.ind with
        | _ x y =>
          exact hle s(x.1, y.1) (hMST₂.1.1 (SimpleGraph.mem_edgeFinset.mp he))
    _ = mstWeight G c₂ S := (mstWeight_eq_edgeWeightSum hconn).symm

/-- If two graphs agree on `S ∪ {s}`, they have identical MST weights on `S ∪ {s}`. -/
theorem mstWeight_congr_graph {G₁ G₂ : SimpleGraph (Option V)} {c : Sym2 (Option V) → ℝ}
    {S : Finset V}
    (heq : ∀ u ∈ withSource S, ∀ v ∈ withSource S, G₁.Adj u v ↔ G₂.Adj u v) :
    mstWeight G₁ c S = mstWeight G₂ c S := by
  classical
  have hind : inducedOn G₁ S = inducedOn G₂ S := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    exact heq u hu v hv
  simp only [mstWeight, mstTree, hind]

/-- If two cost functions agree on all edges of `G[S ∪ {s}]`, they yield the same MST weight. -/
theorem mstWeight_congr_cost {G : SimpleGraph (Option V)} {c₁ c₂ : Sym2 (Option V) → ℝ}
    {S : Finset V}
    (heq : ∀ u ∈ withSource S, ∀ v ∈ withSource S, G.Adj u v → c₁ s(u, v) = c₂ s(u, v)) :
    mstWeight G c₁ S = mstWeight G c₂ S := by
  classical
  by_cases hconn : (inducedOn G S).Connected
  · have hle : ∀ (f g : Sym2 (Option V) → ℝ),
        (∀ u ∈ withSource S, ∀ v ∈ withSource S, G.Adj u v → f s(u, v) = g s(u, v)) →
        mstWeight G f S ≤ mstWeight G g S := by
      intro f g hfg
      have hMST := mstTree_isMST (c := g) hconn
      calc mstWeight G f S
          ≤ SimpleGraph.edgeWeightSum (mstTree G g S) (restrictCost f S) :=
            mstWeight_le_of_isSpanningTree hMST.1
        _ = SimpleGraph.edgeWeightSum (mstTree G g S) (restrictCost g S) := by
            rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
              SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
            refine Finset.sum_congr rfl fun e he ↦ ?_
            induction e using Sym2.ind with
            | _ x y =>
              exact hfg x.1 x.2 y.1 y.2 (hMST.1.1 (SimpleGraph.mem_edgeFinset.mp he))
        _ = mstWeight G g S := (mstWeight_eq_edgeWeightSum hconn).symm
    exact le_antisymm (hle c₁ c₂ heq) (hle c₂ c₁ fun u hu v hv hadj ↦ (heq u hu v hv hadj).symm)
  · simp [mstWeight, hconn]

/-- Extending a connected subset `S ∪ {s}` by a single new vertex `w ∉ S` attached via an edge
`G.Adj p (some w)` from `p ∈ S ∪ {s}` produces a connected induced subgraph whose MST weight
increases by at most `c s(p, some w)`. -/
theorem mstWeight_insert_le [DecidableEq V] {G : SimpleGraph (Option V)} {c : Sym2 (Option V) → ℝ}
    {S : Finset V} {w : V} {p : Option V} (hconn : (inducedOn G S).Connected) (hw : w ∉ S)
    (hp : p ∈ withSource S) (hadj : G.Adj p (some w)) :
    (inducedOn G (insert w S)).Connected ∧
      mstWeight G c (insert w S) ≤ mstWeight G c S + c s(p, some w) := by
  classical
  let A := {u : Option V // u ∈ withSource S}
  let B := {u : Option V // u ∈ withSource (insert w S)}
  let T : SimpleGraph A := mstTree G c S
  have hMST : SimpleGraph.IsMST (inducedOn G S) (restrictCost c S) T := mstTree_isMST hconn
  have hw_not_ws : (some w : Option V) ∉ withSource S := by
    simpa [some_mem_withSource_iff] using hw
  have hp_ne_w : p ≠ some w := fun h ↦ hw_not_ws (h ▸ hp)
  let emb : A ↪ B :=
    ⟨fun x ↦ ⟨x.1, withSource_subset_withSource (Finset.subset_insert w S) x.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : B → Option V) h)⟩
  let pB : B := emb ⟨p, hp⟩
  let wB : B := ⟨some w, (some_mem_withSource_iff (insert w S) w).mpr (Finset.mem_insert_self w S)⟩
  have hpw_ne : pB ≠ wB := fun h ↦ hp_ne_w (congrArg Subtype.val h)
  -- Lift `T` to `B` and attach the single edge `s(pB, wB)`.
  let T' : SimpleGraph B :=
    SimpleGraph.fromEdgeSet
      ((insert s(pB, wB) (T.edgeFinset.image (Sym2.map emb)) : Finset (Sym2 B)) : Set (Sym2 B))
  have hmem_emb_iff :
      ∀ x y : A, s(emb x, emb y) ∈ T.edgeFinset.image (Sym2.map emb) ↔ T.Adj x y := by
    intro x y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨e, he, heq⟩
      have hinj : Function.Injective (Sym2.map emb) := Sym2.map.injective emb.injective
      have : e = s(x, y) := hinj heq
      subst this
      exact SimpleGraph.mem_edgeFinset.mp he
    · intro hxy
      exact ⟨s(x, y), SimpleGraph.mem_edgeFinset.mpr hxy, rfl⟩
  have hnew_notMem : s(pB, wB) ∉ T.edgeFinset.image (Sym2.map emb) := by
    rw [Finset.mem_image]
    rintro ⟨e, -, heq⟩
    induction e using Sym2.ind with
    | _ x y =>
      rcases Sym2.eq_iff.mp heq with ⟨_, hy⟩ | ⟨hx, _⟩
      · have hval : y.1 = some w := congrArg Subtype.val hy
        exact hw_not_ws (hval ▸ y.2)
      · have hval : x.1 = some w := congrArg Subtype.val hx
        exact hw_not_ws (hval ▸ x.2)
  have hnot_diag : ∀ e ∈ insert s(pB, wB) (T.edgeFinset.image (Sym2.map emb)), ¬ e.IsDiag := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · rw [Sym2.mk_isDiag_iff]
      exact hpw_ne
    · rw [Finset.mem_image] at he'
      obtain ⟨e₀, he₀, rfl⟩ := he'
      induction e₀ using Sym2.ind with
      | _ x y =>
        change ¬ (s(emb x, emb y)).IsDiag
        rw [Sym2.mk_isDiag_iff]
        exact fun h ↦ (SimpleGraph.mem_edgeFinset.mp he₀).ne (emb.injective h)
  have hT'_edgeFinset : T'.edgeFinset = insert s(pB, wB) (T.edgeFinset.image (Sym2.map emb)) := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hnot_diag e h⟩⟩
  have hT'_le : T' ≤ inducedOn G (insert w S) := by
    intro x y hxy
    have hmem : s(x, y) ∈ T'.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
    rw [hT'_edgeFinset, Finset.mem_insert] at hmem
    rcases hmem with heq | hmem'
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · rw [Finset.mem_image] at hmem'
      obtain ⟨e₀, he₀, heq⟩ := hmem'
      induction e₀ using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a.1 b.1 := hMST.1.1 (SimpleGraph.mem_edgeFinset.mp he₀)
        rcases Sym2.eq_iff.mp heq with ⟨hax, hby⟩ | ⟨hay, hbx⟩
        · have hx : x.1 = a.1 := (congrArg Subtype.val hax).symm
          have hy : y.1 = b.1 := (congrArg Subtype.val hby).symm
          change G.Adj x.1 y.1; rw [hx, hy]; exact hab
        · have hy : y.1 = a.1 := (congrArg Subtype.val hay).symm
          have hx : x.1 = b.1 := (congrArg Subtype.val hbx).symm
          change G.Adj x.1 y.1; rw [hx, hy]; exact hab.symm
  let hhom : T →g T' :=
    { toFun := emb
      map_rel' := by
        intro a b hab
        rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem ((hmem_emb_iff a b).mpr hab)),
          fun h ↦ hab.ne (emb.injective h)⟩ }
  have hpB_wB : T'.Adj pB wB := by
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨Finset.mem_coe.mpr (Finset.mem_insert_self _ _), hpw_ne⟩
  have hT'_reach_pB : ∀ x : B, T'.Reachable pB x := by
    intro ⟨x, hx⟩
    rw [withSource_insert, Finset.mem_insert] at hx
    rcases hx with rfl | hxS
    · exact hpB_wB.reachable
    · obtain ⟨walk⟩ := hMST.1.2.connected ⟨p, hp⟩ ⟨x, hxS⟩
      exact ⟨(walk.map hhom).copy rfl rfl⟩
  have hneB : Nonempty B := ⟨wB⟩
  have hT'_conn : T'.Connected :=
    ⟨fun x y ↦ (hT'_reach_pB x).symm.trans (hT'_reach_pB y)⟩
  have hT'_card : T'.edgeFinset.card + 1 = Fintype.card B := by
    have hinj : Function.Injective (Sym2.map emb) := Sym2.map.injective emb.injective
    have hcardT : T.edgeFinset.card + 1 = Fintype.card A := hMST.1.2.card_edgeFinset
    have hcardA : Fintype.card A = S.card + 1 := by
      rw [Fintype.card_coe, card_withSource]
    have hcardB : Fintype.card B = (insert w S).card + 1 := by
      rw [Fintype.card_coe, card_withSource]
    rw [hT'_edgeFinset, Finset.card_insert_of_notMem hnew_notMem,
      Finset.card_image_of_injective _ hinj, hcardB, Finset.card_insert_of_notMem hw]
    omega
  have hT'_tree : T'.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    exact ⟨hT'_conn, hT'_card⟩
  have hconn' : (inducedOn G (insert w S)).Connected := hT'_conn.mono hT'_le
  refine ⟨hconn', ?_⟩
  have hsum : SimpleGraph.edgeWeightSum T' (restrictCost c (insert w S)) =
      mstWeight G c S + c s(p, some w) := by
    have hinj : Function.Injective (Sym2.map emb) := Sym2.map.injective emb.injective
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, hT'_edgeFinset,
      Finset.sum_insert hnew_notMem, Finset.sum_image (fun _ _ _ _ h ↦ hinj h),
      mstWeight_eq_edgeWeightSum hconn, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ x y => rfl
  rw [← hsum]
  exact mstWeight_le_of_isSpanningTree ⟨hT'_le, hT'_tree⟩

end InducedMST

/-! ## Shared Shapley-Value Comparison and Basis Lemmas -/

section ShapleyHelpers

variable {A : Type*} [DecidableEq A]

/-- Pascal-type recurrence for `Cslib.GameTheory.shapleyWeight`. -/
theorem shapleyWeight_split {t s : ℕ} (hs : s ≤ t) :
    shapleyWeight (t + 2) s + shapleyWeight (t + 2) (s + 1) = shapleyWeight (t + 1) s := by
  have hsub₁ : t + 2 - 1 - s = (t - s) + 1 := by omega
  have hsub₂ : t + 2 - 1 - (s + 1) = t - s := by omega
  have hsub₃ : t + 1 - 1 - s = t - s := by omega
  simp only [shapleyWeight_eq, hsub₁, hsub₂, hsub₃]
  have hf1 : ((t - s) + 1).factorial = ((t - s) + 1) * (t - s).factorial :=
    Nat.factorial_succ (t - s)
  have hf2 : (s + 1).factorial = (s + 1) * s.factorial := Nat.factorial_succ s
  have hf3 : (t + 2).factorial = (t + 2) * (t + 1).factorial := Nat.factorial_succ (t + 1)
  rw [hf1, hf2, hf3]
  push_cast
  have hne1 : ((t + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (t + 1)
  have hne2 : ((t : ℝ) + 2) ≠ 0 := by positivity
  rw [Nat.cast_sub hs]
  field_simp
  ring

/-- Dropping dummy agents outside `W ⊆ U` leaves the Shapley share of any `i ∈ W` unchanged. -/
theorem shapleyScheme_share_eq_of_inter_subset (G : CostSharingGame A) {W U : Finset A}
    (hWU : W ⊆ U) {i : A} (hiW : i ∈ W)
    (hdum : ∀ S : Finset A, S ⊆ U → G.cost S = G.cost (S ∩ W)) :
    G.shapleyScheme.share U i = G.shapleyScheme.share W i := by
  have hstep : ∀ (T : Finset A) (j : A), W ⊆ T → j ∉ T → insert j T ⊆ U →
      G.shapleyScheme.share (insert j T) i = G.shapleyScheme.share T i := by
    intro T j hWT hjT hjTU
    have hiT : i ∈ T := hWT hiW
    have hji : j ≠ i := fun h ↦ hjT (h ▸ hiT)
    have hjW : j ∉ W := fun h ↦ hjT (hWT h)
    set E := T.erase i
    have hjE : j ∉ E := fun h ↦ hjT (Finset.erase_subset i T h)
    have herase_ins : (insert j T).erase i = insert j E := by
      ext x
      simp only [E, Finset.mem_erase, Finset.mem_insert]
      by_cases hxi : x = i <;> simp [hxi, hji.symm]
    set t := E.card
    have hT_card : T.card = t + 1 := (Finset.card_erase_add_one hiT).symm
    have hinsT_card : (insert j T).card = t + 2 := by
      rw [Finset.card_insert_of_notMem hjT, hT_card]
    simp only [CostSharingGame.shapleyScheme_share, hiT, Finset.mem_insert_of_mem hiT,
      ↓reduceIte, herase_ins, hT_card, hinsT_card]
    rw [Finset.sum_powerset_insert hjE, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hSE : S ⊆ E := Finset.mem_powerset.mp hS
    have hjS : j ∉ S := fun hj ↦ hjE (hSE hj)
    have hs_le : S.card ≤ t := Finset.card_le_card hSE
    have hSU : S ⊆ U := hSE.trans ((Finset.erase_subset i T).trans
      ((Finset.subset_insert j T).trans hjTU))
    have hjSU : insert j S ⊆ U := Finset.insert_subset (hjTU (Finset.mem_insert_self j T)) hSU
    have hiSU : insert i S ⊆ U := Finset.insert_subset
      (hjTU (Finset.mem_insert_of_mem hiT)) hSU
    have hijSU : insert i (insert j S) ⊆ U :=
      Finset.insert_subset (hjTU (Finset.mem_insert_of_mem hiT)) hjSU
    have hinter_j : (insert j S) ∩ W = S ∩ W := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hxS, hxW⟩
        · exact (hjW hxW).elim
        · exact ⟨hxS, hxW⟩
      · rintro ⟨hxS, hxW⟩
        exact ⟨.inr hxS, hxW⟩
    have hinter_ij : (insert i (insert j S)) ∩ W = (insert i S) ∩ W := by
      rw [Finset.insert_inter_of_mem hiW, hinter_j, Finset.insert_inter_of_mem hiW]
    have hcost_j : G.cost (insert j S) = G.cost S := by
      rw [hdum _ hjSU, hinter_j, ← hdum _ hSU]
    have hcost_ij : G.cost (insert i (insert j S)) = G.cost (insert i S) := by
      rw [hdum _ hijSU, hinter_ij, ← hdum _ hiSU]
    rw [Finset.card_insert_of_notMem hjS, hcost_j, hcost_ij, ← add_mul, shapleyWeight_split hs_le]
  have hind : ∀ D : Finset A, Disjoint W D → W ∪ D ⊆ U →
      G.shapleyScheme.share (W ∪ D) i = G.shapleyScheme.share W i := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _ _; simp
    | insert j D hjD ih =>
      intro hdisj hsubU
      obtain ⟨hjW, hdisj'⟩ := Finset.disjoint_insert_right.mp hdisj
      have hjWD : j ∉ W ∪ D := by simp [hjW, hjD]
      have hsubU' : W ∪ D ⊆ U :=
        (Finset.union_subset_union_right (Finset.subset_insert j D)).trans hsubU
      rw [Finset.union_insert]
      exact (hstep (W ∪ D) j Finset.subset_union_left hjWD
        (by rwa [← Finset.union_insert])).trans (ih hdisj' hsubU')
  have h := hind (U \ W) Finset.disjoint_sdiff (by rw [Finset.union_sdiff_of_subset hWU])
  rwa [Finset.union_sdiff_of_subset hWU] at h

/-- **Coalition-shrinking comparison (upper bound)**: if `W ⊆ U`, `i ∈ W`, and for every
`S ⊆ U \ {i}` the marginal cost of `i` in `G₁` at `S` is at most that of `i` in `G₂` at `S ∩ W`,
then `G₁`'s Shapley share of `i` on `U` is at most `G₂`'s Shapley share of `i` on `W`. -/
theorem shapleyScheme_share_le_of_marginal_le (G₁ G₂ : CostSharingGame A) {W U : Finset A}
    (hWU : W ⊆ U) {i : A} (hiW : i ∈ W)
    (hmarg : ∀ S : Finset A, S ⊆ U.erase i →
      G₁.cost (insert i S) - G₁.cost S ≤
        G₂.cost (insert i (S ∩ W)) - G₂.cost (S ∩ W)) :
    G₁.shapleyScheme.share U i ≤ G₂.shapleyScheme.share W i := by
  let G₂' : CostSharingGame A :=
    { cost := fun S ↦ G₂.cost (S ∩ W)
      cost_empty := by simp }
  have h1 : G₁.shapleyScheme.share U i ≤ G₂'.shapleyScheme.share U i := by
    have hiU : i ∈ U := hWU hiW
    simp only [CostSharingGame.shapleyScheme_share, hiU, ↓reduceIte]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (shapleyWeight_nonneg _ _)
    have hins : (insert i S) ∩ W = insert i (S ∩ W) := Finset.insert_inter_of_mem hiW
    simpa only [G₂', hins] using hmarg S (Finset.mem_powerset.mp hS)
  have h2 : G₂'.shapleyScheme.share U i = G₂'.shapleyScheme.share W i :=
    shapleyScheme_share_eq_of_inter_subset G₂' hWU hiW (fun S _ ↦ by simp [G₂'])
  have h3 : G₂'.shapleyScheme.share W i = G₂.shapleyScheme.share W i := by
    simp only [CostSharingGame.shapleyScheme_share, hiW, ↓reduceIte]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hSW : S ⊆ W := (Finset.mem_powerset.mp hS).trans (Finset.erase_subset i W)
    have hinsW : insert i S ⊆ W := Finset.insert_subset hiW hSW
    simp only [G₂', Finset.inter_eq_left.mpr hSW, Finset.inter_eq_left.mpr hinsW]
  exact h1.trans_eq (h2.trans h3)

/-- **Coalition-shrinking comparison (lower bound)**: symmetric dual of
`shapleyScheme_share_le_of_marginal_le`. -/
theorem shapleyScheme_share_ge_of_marginal_ge (G₁ G₂ : CostSharingGame A) {W U : Finset A}
    (hWU : W ⊆ U) {i : A} (hiW : i ∈ W)
    (hmarg : ∀ S : Finset A, S ⊆ U.erase i →
      G₂.cost (insert i (S ∩ W)) - G₂.cost (S ∩ W) ≤
        G₁.cost (insert i S) - G₁.cost S) :
    G₂.shapleyScheme.share W i ≤ G₁.shapleyScheme.share U i := by
  have h := shapleyScheme_share_le_of_marginal_le (-G₁) (-G₂) hWU hiW (fun S hS ↦ by
    have := hmarg S hS
    simp only [CostSharingGame.neg_cost]
    linarith)
  have hneg : ∀ (G : CostSharingGame A) (T : Finset A),
      (-G).shapleyScheme.share T i = -G.shapleyScheme.share T i := by
    intro G T
    simp only [CostSharingGame.shapleyScheme_share]
    split_ifs
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      simp only [CostSharingGame.neg_cost]
      ring
    · ring
  rw [hneg G₁ U, hneg G₂ W] at h
  linarith

/-- Shapley value commutes with finite sums of cost-sharing games. -/
theorem shapleyValue_finset_sum [Fintype A] {ι : Type*} (s : Finset ι)
    (f : ι → CostSharingGame A) (i : A) :
    shapleyValue (∑ k ∈ s, f k) i = ∑ k ∈ s, shapleyValue (f k) i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact shapleyValue_satisfiesDummy 0 i fun _ _ ↦ rfl
  | insert k s hks ih =>
    rw [Finset.sum_insert hks, shapleyValue_isAdditive, Pi.add_apply, ih, Finset.sum_insert hks]

/-- Scaled hitting (disjunction) game: `cost S = w` if `S` intersects `K`, and `0` otherwise. -/
def hitGame (K : Finset A) (w : ℝ) : CostSharingGame A where
  cost S := if (S ∩ K).Nonempty then w else 0
  cost_empty := by simp

@[simp]
theorem hitGame_cost (K : Finset A) (w : ℝ) (S : Finset A) :
    (hitGame K w).cost S = if (S ∩ K).Nonempty then w else 0 := by
  rfl

/-- Exact Shapley value of the hitting game `hitGame K w`: for nonempty `K`, the weight `w` is
shared equally among all members of `K`, and non-members receive `0`. -/
theorem shapleyValue_hitGame [Fintype A] (K : Finset A) (hK : K.Nonempty) (w : ℝ) (i : A) :
    shapleyValue (hitGame K w) i = if i ∈ K then w / (K.card : ℝ) else 0 := by
  have hdum_out : ∀ j ∉ K, shapleyValue (hitGame K w) j = 0 := by
    intro j hjK
    refine shapleyValue_satisfiesDummy _ j fun S _ ↦ ?_
    simp only [hitGame_cost]
    have hiff : ((insert j S) ∩ K).Nonempty ↔ (S ∩ K).Nonempty := by
      rw [Finset.insert_inter_of_notMem hjK]
    simp only [hiff]
  have hsym_in : ∀ j ∈ K, ∀ k ∈ K,
      shapleyValue (hitGame K w) j = shapleyValue (hitGame K w) k := by
    intro j hjK k hkK
    refine shapleyValue_isSymmetric _ j k fun S _ _ ↦ ?_
    have hj : ((insert j S) ∩ K).Nonempty :=
      ⟨j, Finset.mem_inter.mpr ⟨Finset.mem_insert_self j S, hjK⟩⟩
    have hk : ((insert k S) ∩ K).Nonempty :=
      ⟨k, Finset.mem_inter.mpr ⟨Finset.mem_insert_self k S, hkK⟩⟩
    simp only [hitGame_cost, hj, hk, ↓reduceIte]
  by_cases hiK : i ∈ K
  · simp only [hiK, ↓reduceIte]
    have htot := shapleyValue_isEfficient (hitGame K w)
    have huniv : (hitGame K w).cost Finset.univ = w := by
      simp only [hitGame_cost, Finset.univ_inter, hK, ↓reduceIte]
    rw [huniv] at htot
    have hsplit : (∑ j : A, shapleyValue (hitGame K w) j) =
        (K.card : ℝ) * shapleyValue (hitGame K w) i := by
      calc (∑ j : A, shapleyValue (hitGame K w) j)
          = ∑ j ∈ K, shapleyValue (hitGame K w) j :=
            (Finset.sum_subset (Finset.subset_univ K) fun j _ hjK ↦ hdum_out j hjK).symm
        _ = ∑ _j ∈ K, shapleyValue (hitGame K w) i :=
            Finset.sum_congr rfl fun j hj ↦ hsym_in j hj i hiK
        _ = (K.card : ℝ) * shapleyValue (hitGame K w) i := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsplit] at htot
    have hpos : (0 : ℝ) < K.card := by exact_mod_cast Finset.card_pos.mpr hK
    exact eq_div_of_mul_eq hpos.ne' (by linarith)
  · simp only [hiK, ↓reduceIte]
    exact hdum_out i hiK

/-- Exact Shapley value of the unanimity game `unanimityGame K hK w`: the weight `w` is shared
equally among all members of `K`, and non-members receive `0`. -/
theorem shapleyValue_unanimityGame [Fintype A] (K : Finset A) (hK : K.Nonempty) (w : ℝ) (i : A) :
    shapleyValue (unanimityGame K hK w) i = if i ∈ K then w / (K.card : ℝ) else 0 := by
  have hdum_out : ∀ j ∉ K, shapleyValue (unanimityGame K hK w) j = 0 := by
    intro j hjK
    refine shapleyValue_satisfiesDummy _ j fun S _ ↦ ?_
    simp only [unanimityGame_cost]
    have hiff : K ⊆ insert j S ↔ K ⊆ S :=
      ⟨fun h x hx ↦ (Finset.mem_insert.mp (h hx)).resolve_left (fun hxj ↦ hjK (hxj ▸ hx)),
       fun h ↦ h.trans (Finset.subset_insert j S)⟩
    simp only [hiff]
  have hsym_in : ∀ j ∈ K, ∀ k ∈ K,
      shapleyValue (unanimityGame K hK w) j = shapleyValue (unanimityGame K hK w) k := by
    intro j hjK k hkK
    refine shapleyValue_isSymmetric _ j k fun S hjS hkS ↦ ?_
    simp only [unanimityGame_cost]
    by_cases hjk : j = k
    · subst hjk; rfl
    · have hnj : ¬ K ⊆ insert j S := fun h ↦
        hkS ((Finset.mem_insert.mp (h hkK)).resolve_left (Ne.symm hjk))
      have hnk : ¬ K ⊆ insert k S := fun h ↦
        hjS ((Finset.mem_insert.mp (h hjK)).resolve_left hjk)
      simp only [hnj, hnk, ↓reduceIte]
  by_cases hiK : i ∈ K
  · simp only [hiK, ↓reduceIte]
    have htot := shapleyValue_isEfficient (unanimityGame K hK w)
    have huniv : (unanimityGame K hK w).cost Finset.univ = w := by
      simp only [unanimityGame_cost, Finset.subset_univ K, ↓reduceIte]
    rw [huniv] at htot
    have hsplit : (∑ j : A, shapleyValue (unanimityGame K hK w) j) =
        (K.card : ℝ) * shapleyValue (unanimityGame K hK w) i := by
      calc (∑ j : A, shapleyValue (unanimityGame K hK w) j)
          = ∑ j ∈ K, shapleyValue (unanimityGame K hK w) j :=
            (Finset.sum_subset (Finset.subset_univ K) fun j _ hjK ↦ hdum_out j hjK).symm
        _ = ∑ _j ∈ K, shapleyValue (unanimityGame K hK w) i :=
            Finset.sum_congr rfl fun j hj ↦ hsym_in j hj i hiK
        _ = (K.card : ℝ) * shapleyValue (unanimityGame K hK w) i := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsplit] at htot
    have hpos : (0 : ℝ) < K.card := by exact_mod_cast Finset.card_pos.mpr hK
    exact eq_div_of_mul_eq hpos.ne' (by linarith)
  · simp only [hiK, ↓reduceIte]
    exact hdum_out i hiK

end ShapleyHelpers

end Papers.arxiv_2311_08911
