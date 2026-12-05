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

public import Papers.arxiv_2311_08911.AMCM
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith

/-!
# Equivalence of AMCM and the Claus–Kleitman Algorithm on Trees

This module formalizes **Theorem 5** (`\label{equva}`, `main.tex:437-440`) of
Zhang, Zhao, Zhang, and Gu, *Connection Incentives in Cost Sharing Mechanisms with Budgets*
(`arXiv:2311.08911`): when the reported graph `G_{θ'}` is a tree, each node's cost share under
the Average Marginal Cost Mechanism (AMCM) equals its cost share under the tree cost sharing
algorithm of Claus and Kleitman (1973), which splits the cost of every tree edge equally among
all non-source nodes using that edge to connect to the source `s`.

## Main definitions

* `Papers.arxiv_2311_08911.treePath`: unique simple path from the source `s = none` to vertex
  `u` in a tree `T`.
* `Papers.arxiv_2311_08911.treeEdgeDescendants`: set of non-source nodes `i ∈ V` whose unique
  path from `s` in `T` traverses edge `e`.
* `Papers.arxiv_2311_08911.clausKleitmanShare`: Claus–Kleitman (1973) tree cost share
  `∑_{e on path(s, i)} c_e / |descendants(e)|`.

## Main results

* `Papers.arxiv_2311_08911.steinerCost_eq_sum_hitGame_on_tree`: on any tree `T`, the Steiner
  cost `v(S)` decomposes as the sum of hitting games over edges of `T`.
* `Papers.arxiv_2311_08911.amcmCostShare_eq_clausKleitman_on_tree`: **Theorem 5**
  (`\label{equva}`, `main.tex:437-440`) — AMCM coincides with Claus–Kleitman on trees.
-/

public section

namespace Papers.arxiv_2311_08911

open Cslib.GameTheory

section TreeEquivalence

variable {V : Type*}

/-- The unique simple path from the source `s = none` to vertex `u` in a tree `T`. -/
noncomputable def treePath {T : SimpleGraph (Option V)} (hT : T.IsTree) (u : Option V) :
    T.Walk none u :=
  (hT.existsUnique_path none u).choose

theorem treePath_isPath {T : SimpleGraph (Option V)} (hT : T.IsTree) (u : Option V) :
    (treePath hT u).IsPath :=
  (hT.existsUnique_path none u).choose_spec.1

theorem treePath_unique {T : SimpleGraph (Option V)} (hT : T.IsTree) {u : Option V}
    {p : T.Walk none u} (hp : p.IsPath) :
    p = treePath hT u :=
  (hT.existsUnique_path none u).choose_spec.2 p hp

@[simp]
theorem treePath_none {T : SimpleGraph (Option V)} (hT : T.IsTree) :
    treePath hT none = SimpleGraph.Walk.nil :=
  (treePath_unique hT SimpleGraph.Walk.IsPath.nil).symm

/-- Non-source nodes `i ∈ V` whose unique path from `s = none` in the tree `T` traverses
edge `e`. -/
noncomputable def treeEdgeDescendants [Fintype V] {T : SimpleGraph (Option V)} (hT : T.IsTree)
    (e : Sym2 (Option V)) : Finset V := by
  classical
  exact Finset.univ.filter fun i : V ↦ e ∈ (treePath hT (some i)).edges

@[simp]
theorem mem_treeEdgeDescendants_iff [Fintype V] {T : SimpleGraph (Option V)} (hT : T.IsTree)
    (e : Sym2 (Option V)) (i : V) :
    i ∈ treeEdgeDescendants hT e ↔ e ∈ (treePath hT (some i)).edges := by
  classical
  simp [treeEdgeDescendants]

/-- For every edge `s(x, y)` of a tree `T` rooted at `none`, at least one endpoint uses `s(x, y)`
on its unique path from `none`, so `treeEdgeDescendants hT e` is nonempty. -/
theorem treeEdgeDescendants_nonempty [Fintype V] {T : SimpleGraph (Option V)} (hT : T.IsTree)
    {e : Sym2 (Option V)} (he : e ∈ T.edgeSet) :
    (treeEdgeDescendants hT e).Nonempty := by
  classical
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : T.Adj x y := T.mem_edgeSet.mp he
    let px := treePath hT x
    let py := treePath hT y
    have hpx : px.IsPath := treePath_isPath hT x
    have hpy : py.IsPath := treePath_isPath hT y
    -- If `b ∉ (treePath hT a).support` and `T.Adj a b`, then `s(a, b)` lies on `treePath hT b`.
    have hmem_of_notMem : ∀ {a b : Option V}, T.Adj a b → b ∉ (treePath hT a).support →
        s(a, b) ∈ (treePath hT b).edges := by
      intro a b hab hb_not
      let p_rev : T.Walk b none := SimpleGraph.Walk.cons hab.symm (treePath hT a).reverse
      have hp_rev : p_rev.IsPath := by
        refine SimpleGraph.Walk.IsPath.cons (treePath_isPath hT a).reverse ?_
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
      have huniq : p_rev.reverse = treePath hT b := treePath_unique hT hp_rev.reverse
      rw [← huniq, SimpleGraph.Walk.edges_reverse, List.mem_reverse]
      simp [p_rev, Sym2.eq_swap]
    by_cases hy : y ∈ px.support
    · by_cases hx : x ∈ py.support
      · -- Both `y ∈ px.support` and `x ∈ py.support` contradicts path lengths since `x ≠ y`.
        have htake_y : px.takeUntil y hy = py := treePath_unique hT (hpx.takeUntil hy)
        have htake_x : py.takeUntil x hx = px := treePath_unique hT (hpy.takeUntil hx)
        have hdrop_pos : 0 < (px.dropUntil y hy).length := by
          cases hd : px.dropUntil y hy with
          | nil => exact (hadj.ne.symm rfl).elim
          | cons _ _ => simp
        have hlen_px : px.length = py.length + (px.dropUntil y hy).length := by
          have hspec := SimpleGraph.Walk.take_spec px hy
          have hlen := congrArg SimpleGraph.Walk.length hspec
          rw [SimpleGraph.Walk.length_append, htake_y] at hlen
          exact hlen.symm
        have hlen_py : py.length ≤ px.length := by
          have hspec := SimpleGraph.Walk.take_spec py hx
          have hlen := congrArg SimpleGraph.Walk.length hspec
          rw [SimpleGraph.Walk.length_append, htake_x] at hlen
          omega
        -- Actually `htake_x` gives `px.length ≤ py.length`, contradicting `px.length > py.length`!
        have hlen_px_le : px.length ≤ py.length := by
          have hspec := SimpleGraph.Walk.take_spec py hx
          have hlen := congrArg SimpleGraph.Walk.length hspec
          rw [SimpleGraph.Walk.length_append, htake_x] at hlen
          omega
        omega
      · have hmem : s(y, x) ∈ (treePath hT x).edges := hmem_of_notMem hadj.symm hx
        cases x with
        | none => simp [treePath_none] at hmem
        | some i =>
          refine ⟨i, (mem_treeEdgeDescendants_iff hT s(some i, y) i).mpr ?_⟩
          rwa [Sym2.eq_swap] at hmem
    · have hmem : s(x, y) ∈ (treePath hT y).edges := hmem_of_notMem hadj hy
      cases y with
      | none => simp [treePath_none] at hmem
      | some i => exact ⟨i, (mem_treeEdgeDescendants_iff hT s(x, some i) i).mpr hmem⟩

/-- On a tree `T` with nonnegative edge costs `c`, the Steiner cost `v(S)` equals the sum of
hitting games `hitGame (treeEdgeDescendants hT e) (c e)` over all edges `e ∈ T.edgeFinset`. -/
theorem steinerCost_eq_sum_hitGame_on_tree [Fintype V] [DecidableEq V]
    {T : SimpleGraph (Option V)} [Fintype T.edgeSet] (hT : T.IsTree)
    {c : Sym2 (Option V) → ℝ} (hc : ∀ e, 0 ≤ c e) (S : Finset V) :
    steinerCost T c S =
      ∑ e ∈ T.edgeFinset, (hitGame (treeEdgeDescendants hT e) (c e)).cost S := by
  classical
  let F : Finset (Sym2 (Option V)) :=
    T.edgeFinset.filter fun e ↦ (S ∩ treeEdgeDescendants hT e).Nonempty
  have hrhs : (∑ e ∈ T.edgeFinset, (hitGame (treeEdgeDescendants hT e) (c e)).cost S) =
      ∑ e ∈ F, c e := by
    simp only [hitGame_cost, F, Finset.sum_filter]
  rw [hrhs]
  apply le_antisymm
  · -- Upper bound: the edges in `F` form a subgraph `H ≤ T` connecting every `i ∈ S` to `none`.
    let H := SimpleGraph.fromEdgeSet (F : Set (Sym2 (Option V)))
    have hH_le : H ≤ T := by
      intro u v huv
      rw [SimpleGraph.fromEdgeSet_adj] at huv
      exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_of_mem_filter _ (Finset.mem_coe.mp huv.1))
    have hH_conn : ConnectsToSource T H S := by
      refine ⟨hH_le, fun i hi ↦ ?_⟩
      let p := treePath hT (some i)
      have hp_edges : ∀ e ∈ p.edges, e ∈ H.edgeSet := by
        intro e he
        rw [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
        have heT : e ∈ T.edgeSet := p.edges_subset_edgeSet he
        refine ⟨Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr heT,
          ⟨i, Finset.mem_inter.mpr ⟨hi, (mem_treeEdgeDescendants_iff hT e i).mpr he⟩⟩⟩,
          T.not_isDiag_of_mem_edgeSet heT⟩
      exact ⟨p.transfer H hp_edges⟩
    have hH_edges : H.edgeFinset = F := by
      ext e
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
        Finset.mem_coe]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
      exact T.not_isDiag_of_mem_edgeSet
        (SimpleGraph.mem_edgeFinset.mp (Finset.mem_of_mem_filter _ h))
    calc steinerCost T c S
        ≤ SimpleGraph.edgeWeightSum H c := steinerCost_le_of_connectsToSource hH_conn
      _ = ∑ e ∈ F, c e := by rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, hH_edges]
  · -- Lower bound: any subgraph `H ≤ T` connecting `S` to `none` must contain every edge in `F`.
    obtain ⟨H, hH_conn, hH_wt, _⟩ :=
      exists_steinerMinimizer hc (S := S) (fun i _ ↦ hT.connected none (some i))
    have hF_sub : F ⊆ H.edgeFinset := by
      intro e he
      obtain ⟨_, i, hi⟩ := Finset.mem_filter.mp he
      obtain ⟨hiS, hiDesc⟩ := Finset.mem_inter.mp hi
      obtain ⟨q, hq⟩ := (hH_conn.2 i hiS).exists_isPath
      have huniq : q.mapLe hH_conn.1 = treePath hT (some i) :=
        treePath_unique hT (hq.mapLe hH_conn.1)
      have he_q : e ∈ q.edges := by
        have he_p : e ∈ (treePath hT (some i)).edges :=
          (mem_treeEdgeDescendants_iff hT e i).mp hiDesc
        rw [← huniq, SimpleGraph.Walk.edges_map, SimpleGraph.Hom.coe_ofLE, Sym2.map_id,
          List.map_id_fun, id_eq] at he_p
        exact he_p
      exact SimpleGraph.mem_edgeFinset.mpr (q.edges_subset_edgeSet he_q)
    calc ∑ e ∈ F, c e
        ≤ ∑ e ∈ H.edgeFinset, c e := Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun e _ _ ↦ hc e
      _ = SimpleGraph.edgeWeightSum H c := (SimpleGraph.edgeWeightSum_eq_sum_edgeFinset H c).symm
      _ = steinerCost T c S := hH_wt

/-- The Claus–Kleitman (1973) tree cost sharing rule (`main.tex:432`): the cost of each edge `e`
on the unique path from `s` to `i` is divided equally among all non-source nodes that use `e` to
connect to `s`. -/
noncomputable def clausKleitmanShare [Fintype V] [DecidableEq V] {T : SimpleGraph (Option V)}
    (hT : T.IsTree) (c : Sym2 (Option V) → ℝ) (i : V) : ℝ := by
  classical
  exact ∑ e ∈ T.edgeFinset.filter (fun e ↦ i ∈ treeEdgeDescendants hT e),
    c e / ((treeEdgeDescendants hT e).card : ℝ)

theorem clausKleitmanShare_eq_sum [Fintype V] [DecidableEq V] {T : SimpleGraph (Option V)}
    [Fintype T.edgeSet] (hT : T.IsTree) (c : Sym2 (Option V) → ℝ) (i : V) :
    clausKleitmanShare hT c i =
      ∑ e ∈ T.edgeFinset,
        if i ∈ treeEdgeDescendants hT e then
          c e / ((treeEdgeDescendants hT e).card : ℝ)
        else 0 := by
  classical
  simp only [clausKleitmanShare, Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e
  simp [SimpleGraph.mem_edgeFinset]

theorem clausKleitmanShare_congr_tree [Fintype V] [DecidableEq V] {T₁ T₂ : SimpleGraph (Option V)}
    (h : T₁ = T₂) (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (c : Sym2 (Option V) → ℝ) (i : V) :
    clausKleitmanShare hT₁ c i = clausKleitmanShare hT₂ c i := by
  subst h
  rfl

/-- **Theorem 5** (`\label{equva}`, `main.tex:437-440`): on any report profile `θ'` whose induced
graph `G_{θ'}` is a tree, each node's cost share under the Average Marginal Cost Mechanism (AMCM)
coincides with its cost share under the algorithm of Claus and Kleitman (1973). -/
theorem amcmCostShare_eq_clausKleitman_on_tree [Fintype V] [DecidableEq V]
    (c : Sym2 (Option V) → ℝ) (hc : ∀ e, 0 ≤ c e) (θ' : ReportProfile V)
    (hT : (inducedGraph θ').IsTree) (i : V) :
    (amcmMechanism c hc).costShare θ' i = clausKleitmanShare hT c i := by
  classical
  let T := inducedGraph θ'
  have huniv : amcmNodeSelect θ' = Finset.univ := by
    ext j
    simp [mem_amcmNodeSelect_iff, hT.connected none (some j)]
  have hgame : amcmGame c hc θ' =
      ∑ e ∈ T.edgeFinset, hitGame (treeEdgeDescendants hT e) (c e) := by
    ext S
    rw [CostSharingGame.sum_cost, amcmGame_cost, steinerCost_eq_sum_hitGame_on_tree hT hc S]
  rw [amcmMechanism_costShare, amcmCostShare_eq, huniv,
    CostSharingGame.shapleyScheme_univ_eq_shapleyValue, hgame, shapleyValue_finset_sum]
  simp only [clausKleitmanShare, Finset.sum_filter]
  refine Finset.sum_congr ?_ fun e he ↦ ?_
  · ext e; simp [T, SimpleGraph.mem_edgeFinset]
  · have hne := treeEdgeDescendants_nonempty hT (SimpleGraph.mem_edgeFinset.mp he)
    exact shapleyValue_hitGame (treeEdgeDescendants hT e) hne (c e) i

end TreeEquivalence

end Papers.arxiv_2311_08911
