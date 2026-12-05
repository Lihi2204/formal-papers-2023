module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Blanco, Linda Cook, Meike Hatzel,
   Claire Hilaire, Freddie Illingworth, Rose McCarty, "On tree decompositions whose trees are
   minors", arXiv:2302.12106, https://arxiv.org/abs/2302.12106, DOI:
   https://doi.org/10.1002/jgt.23083. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import Papers.arxiv_2302_12106.ReflectedTree

import PaperLib.Optimization.Combinatorial.SpanningTree

/-!
# Fundamental Cycles and Intersecting Matchings in Reflected Trees

This module formalizes fundamental cycle subgraphs and Lemma 4.2
from Section 4 of `arXiv_20230223.tex`:

1. **Fundamental cycle subgraph (`fundamentalCycle`)**: subgraph realization of the fundamental
   cycle `C^e_T` of a non-tree edge `e ∈ G.edgeSet \ T.edgeSet` relative to a spanning tree `T ≤ G`,
   together with vertex/edge membership characterizations and uniqueness as the sole simple cycle
   in `T ⊔ fromEdgeSet {e}` (`eq_fundamentalCycle_of_isCycle_le_sup`).
2. **Intersecting fundamental cycles of a matching**: for every
   `r ≥ 2` and every spanning tree `T ≤ reflectedTree r`, existence of a non-tree matching `M` of
   size `r - 1` whose fundamental cycles share an edge with the unique `T`-path between the two
   roots of `G_r` and therefore have nonempty common vertex intersection
   (`exists_matching_fundamentalCycle_inter_nonempty`).

## Main declarations

* `Papers.arxiv_2302_12106.fundamentalCycle`,
  `Papers.arxiv_2302_12106.exists_isCycle_fundamentalCycle`,
  `Papers.arxiv_2302_12106.eq_fundamentalCycle_of_isCycle_le_sup`
* `Papers.arxiv_2302_12106.IsEdgeMatching`,
  `Papers.arxiv_2302_12106.exists_matching_fundamentalCycle_inter_nonempty`

## Source correspondence

Corresponds to `arXiv_20230223.tex`:

* `\label{lem:refl-tree-intersect}` — `fundamentalCycle`, `mem_verts_fundamentalCycle_mk_iff`,
  `mem_edgeSet_fundamentalCycle_mk_iff`, `exists_isCycle_fundamentalCycle`,
  `fundamentalCycle_adj_imp_sup_fromEdgeSet`, `eq_fundamentalCycle_of_isCycle_le_sup`,
  `IsEdgeMatching`, `exists_matching_fundamentalCycle_inter_nonempty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_12106

open SimpleGraph

/-! ### 1. Fundamental Cycle Subgraph and Uniqueness in $T \cup \{e\}$ -/

section FundamentalCycleSubgraph

variable {V : Type*}

/-- The fundamental cycle `C^e_T` of a non-tree edge `e ∈ G.edgeSet \ T.edgeSet` relative to a
spanning tree `T ≤ G` (`hT : T.IsTree`), realized as the cycle subgraph of `G` formed by the
unique `T`-path between the endpoints of `e` together with the edge `e`. -/
noncomputable def fundamentalCycle {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {e : Sym2 V} (he : e ∈ G.edgeSet \ T.edgeSet) : G.Subgraph :=
  (SimpleGraph.fundamentalCycle hTG hT (u := e.out.1) (v := e.out.2) (by
    rw [coTree_adj, ← mem_edgeSet, ← mem_edgeSet, Sym2.mk_fst_out_snd_out]
    exact he)).toSubgraph

/-- Definitional expansion of `fundamentalCycle`. -/
theorem fundamentalCycle_def {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {e : Sym2 V} (he : e ∈ G.edgeSet \ T.edgeSet) :
    fundamentalCycle hTG hT he =
      (SimpleGraph.fundamentalCycle hTG hT (u := e.out.1) (v := e.out.2) (by
        rw [coTree_adj, ← mem_edgeSet, ← mem_edgeSet, Sym2.mk_fst_out_snd_out]
        exact he)).toSubgraph := rfl

private lemma uniquePath_support_sym2_eq {T : SimpleGraph V} (hT : T.IsTree) {a b x y : V}
    (heq : s(a, b) = s(x, y)) :
    ∀ w, w ∈ (hT.uniquePath a b).support ↔ w ∈ (hT.uniquePath x y).support := by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · intro _; exact Iff.rfl
  · intro w
    have hrev : (hT.uniquePath a b).reverse = hT.uniquePath b a :=
      (hT.existsUnique_path b a).unique (hT.uniquePath_isPath a b).reverse
        (hT.uniquePath_isPath b a)
    rw [← hrev, Walk.support_reverse, List.mem_reverse]

private lemma uniquePath_edges_sym2_eq {T : SimpleGraph V} (hT : T.IsTree) {a b x y : V}
    (heq : s(a, b) = s(x, y)) :
    ∀ e', e' ∈ (hT.uniquePath a b).edges ↔ e' ∈ (hT.uniquePath x y).edges := by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · intro _; exact Iff.rfl
  · intro e'
    have hrev : (hT.uniquePath a b).reverse = hT.uniquePath b a :=
      (hT.existsUnique_path b a).unique (hT.uniquePath_isPath a b).reverse
        (hT.uniquePath_isPath b a)
    rw [← hrev, Walk.edges_reverse, List.mem_reverse]

/-- Vertex membership in `fundamentalCycle hTG hT he` for `e = s(x, y)`: `w` lies in `C^e_T` iff `w`
lies on the unique `T`-path between `x` and `y`. -/
@[simp]
theorem mem_verts_fundamentalCycle_mk_iff {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {x y : V} (he : s(x, y) ∈ G.edgeSet \ T.edgeSet) (w : V) :
    w ∈ (fundamentalCycle hTG hT he).verts ↔ w ∈ (hT.uniquePath x y).support := by
  have hmap_id : (⇑(Hom.ofLE hTG) : V → V) = id := rfl
  rw [fundamentalCycle_def, Walk.verts_toSubgraph, Set.mem_ofPred_eq,
    SimpleGraph.fundamentalCycle_def, Walk.support_cons, List.mem_cons,
    Walk.mapLe, Walk.support_map, hmap_id]
  simp only [List.map_id]
  refine ⟨fun hw ↦ ?_, fun hw ↦ Or.inr ((uniquePath_support_sym2_eq hT
    (Sym2.mk_fst_out_snd_out s(x, y)) w).mpr hw)⟩
  rcases hw with rfl | hw
  · exact (uniquePath_support_sym2_eq hT (Sym2.mk_fst_out_snd_out s(x, y)) _).mp
      (Walk.end_mem_support _)
  · exact (uniquePath_support_sym2_eq hT (Sym2.mk_fst_out_snd_out s(x, y)) w).mp hw

/-- Edge membership in `fundamentalCycle hTG hT he` for `e = s(x, y)`: `e'` lies in `C^e_T` iff
`e' = s(x, y)` or `e'` lies on the unique `T`-path between `x` and `y`. -/
@[simp]
theorem mem_edgeSet_fundamentalCycle_mk_iff {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {x y : V} (he : s(x, y) ∈ G.edgeSet \ T.edgeSet) (e' : Sym2 V) :
    e' ∈ (fundamentalCycle hTG hT he).edgeSet ↔
      e' = s(x, y) ∨ e' ∈ (hT.uniquePath x y).edges := by
  have hmap_id : (⇑(Hom.ofLE hTG) : V → V) = id := rfl
  have hout : s((Quot.out s(x, y)).2, (Quot.out s(x, y)).1) = s(x, y) :=
    Sym2.eq_swap.trans (Sym2.mk_fst_out_snd_out s(x, y))
  rw [fundamentalCycle_def, Walk.edgeSet_toSubgraph, Set.mem_ofPred_eq,
    SimpleGraph.fundamentalCycle_def]
  change e' ∈ (Walk.cons _ _).edges ↔ _
  rw [Walk.edges_cons, List.mem_cons, Walk.mapLe, Walk.edges_map, hmap_id, hout]
  simp only [Sym2.map_id, List.map_id]
  exact or_congr_right (uniquePath_edges_sym2_eq hT (Sym2.mk_fst_out_snd_out s(x, y)) e')

/-- `fundamentalCycle hTG hT he` is realized as `.toSubgraph` of a simple cycle in `G`. -/
theorem exists_isCycle_fundamentalCycle {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {e : Sym2 V} (he : e ∈ G.edgeSet \ T.edgeSet) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.toSubgraph = fundamentalCycle hTG hT he :=
  ⟨e.out.2, SimpleGraph.fundamentalCycle hTG hT (u := e.out.1) (v := e.out.2) (by
    rw [coTree_adj, ← mem_edgeSet, ← mem_edgeSet, Sym2.mk_fst_out_snd_out]
    exact he), fundamentalCycle_isCycle hTG hT _, rfl⟩

/-- Every edge of `fundamentalCycle hTG hT he` lies in `T ⊔ fromEdgeSet {e}`. -/
theorem fundamentalCycle_adj_imp_sup_fromEdgeSet {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {e : Sym2 V} (he : e ∈ G.edgeSet \ T.edgeSet) {u v : V}
    (hadj : (fundamentalCycle hTG hT he).Adj u v) :
    (T ⊔ fromEdgeSet {e}).Adj u v := by
  have hemem : s(u, v) ∈ (fundamentalCycle hTG hT he).edgeSet := hadj
  induction e using Sym2.inductionOn with | _ x y =>
    rw [mem_edgeSet_fundamentalCycle_mk_iff] at hemem
    rcases hemem with heq | hpath
    · right
      rw [fromEdgeSet_adj]
      exact ⟨heq, G.ne_of_adj hadj.adj_sub⟩
    · left
      exact T.mem_edgeSet.mp ((hT.uniquePath x y).edges_subset_edgeSet hpath)

private def walkOfEdgesLe {G T : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : ∀ e ∈ p.edges, e ∈ T.edgeSet) : T.Walk u v :=
  match p with
  | .nil => .nil
  | .cons h q =>
    .cons (T.mem_edgeSet.mp (hp _ (by simp)))
      (walkOfEdgesLe q fun e he ↦ hp e (List.mem_cons_of_mem _ he))

private lemma mapLe_walkOfEdgesLe {G T : SimpleGraph V} (hTG : T ≤ G) {u v : V} (p : G.Walk u v)
    (hp : ∀ e ∈ p.edges, e ∈ T.edgeSet) :
    (walkOfEdgesLe p hp).mapLe hTG = p := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [walkOfEdgesLe, Walk.mapLe, Walk.map_cons, Hom.ofLE_apply]
    exact congrArg (Walk.cons h) (ih _)

private lemma isPath_walkOfEdgesLe {G T : SimpleGraph V} (hTG : T ≤ G) {u v : V} {p : G.Walk u v}
    (hp_path : p.IsPath) (hp : ∀ e ∈ p.edges, e ∈ T.edgeSet) :
    (walkOfEdgesLe p hp).IsPath := by
  have hmap : ((walkOfEdgesLe p hp).mapLe hTG).IsPath :=
    (mapLe_walkOfEdgesLe hTG p hp).symm ▸ hp_path
  exact hmap.of_map

private lemma exists_append_cons_of_isPath_of_mem_edges {G : SimpleGraph V} {z a b : V}
    {p : G.Walk z a} (hp : p.IsPath) (he : s(a, b) ∈ p.edges) :
    ∃ (hadj : G.Adj b a) (r : G.Walk z b), p = r.append (Walk.cons hadj .nil) := by
  induction p with
  | nil => simp at he
  | @cons z₀ w a' hzw q ih =>
    rw [Walk.edges_cons, List.mem_cons] at he
    have hq : q.IsPath := hp.of_cons
    have hz_not_q : z₀ ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
    rcases he with heq | hq_mem
    · have hza_ne : z₀ ≠ a' := fun h ↦ hz_not_q (h ▸ Walk.end_mem_support q)
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨rfl, rfl⟩
      · exact absurd h1.symm hza_ne
      · cases q with
        | nil => exact ⟨hzw, .nil, rfl⟩
        | cons _ q' =>
          exact absurd (Walk.end_mem_support q') (List.nodup_cons.mp hq.support_nodup).1
    · obtain ⟨hadj, r, rfl⟩ := ih hq hq_mem
      exact ⟨hadj, Walk.cons hzw r, rfl⟩

private lemma rotate_isCycle_start_edge {G : SimpleGraph V} {v a b : V} {c : G.Walk v v}
    (hc : c.IsCycle) (he : s(a, b) ∈ c.edges) :
    ∃ (x y : V) (hadj : G.Adj x y) (p : G.Walk y x),
      s(x, y) = s(a, b) ∧ (Walk.cons hadj p).IsCycle ∧
        (Walk.cons hadj p).toSubgraph = c.toSubgraph := by
  classical
  have ha : a ∈ c.support := Walk.fst_mem_support_of_mem_edges c he
  let c₁ := c.rotate a ha
  have hc₁ : c₁.IsCycle := hc.rotate ha
  have hsub₁ : c₁.toSubgraph = c.toSubgraph := c.toSubgraph_rotate ha
  have he₁ : s(a, b) ∈ c₁.edges := (c.rotate_edges a ha).mem_iff.mpr he
  cases hcons : c₁ with
  | nil => exact absurd (hcons ▸ Walk.Nil.nil) hc₁.not_nil
  | @cons _ z _ hadj p =>
    rw [hcons] at hc₁ hsub₁ he₁
    rw [Walk.edges_cons, List.mem_cons] at he₁
    rcases he₁ with heq | hp
    · exact ⟨a, z, hadj, p, heq.symm, hc₁, hsub₁⟩
    · have hp_path : p.IsPath := by
        refine ⟨hc₁.isTrail.of_cons, ?_⟩
        have hnd := hc₁.support_nodup
        rw [Walk.support_cons, List.tail_cons] at hnd
        exact hnd
      obtain ⟨hba, r, rfl⟩ := exists_append_cons_of_isPath_of_mem_edges hp_path hp
      let c₂ : G.Walk b b := Walk.cons hba (Walk.cons hadj r)
      have hsupp_eq : (Walk.cons hadj (r.append (Walk.cons hba .nil))).support =
          (Walk.cons hadj r).support ++ [a] := by
        simp [Walk.support_append]
      have hc₂_trail : c₂.IsTrail := by
        have ht := hc₁.isTrail
        rw [Walk.isTrail_cons] at ht
        have ht_r := (Walk.isTrail_append r (Walk.cons hba .nil)).mp ht.1 |>.1
        have hnd_e := hp_path.isTrail.edges_nodup
        rw [Walk.edges_append, List.nodup_append] at hnd_e
        dsimp only [c₂]
        rw [Walk.isTrail_cons, Walk.isTrail_cons]
        refine ⟨⟨ht_r, fun hm ↦ ht.2 (by rw [Walk.edges_append]; exact List.mem_append_left _ hm)⟩,
          fun hm ↦ ?_⟩
        rw [Walk.edges_cons, List.mem_cons] at hm
        rcases hm with hm_eq | hm_r
        · exact ht.2 (by rw [Walk.edges_append]; exact List.mem_append_right _ (by simp [hm_eq]))
        · exact hnd_e.2.2 s(b, a) hm_r s(b, a) (by simp) rfl
      have hc₂_nodup : c₂.support.tail.Nodup := by
        have hnd := hc₁.support_nodup
        simp only [hsupp_eq, Walk.support_cons, List.cons_append, List.tail_cons,
          List.nodup_append] at hnd
        dsimp only [c₂]
        rw [Walk.support_cons, List.tail_cons, Walk.support_cons, List.nodup_cons]
        refine ⟨fun ha_in ↦ ?_, hnd.1⟩
        exact hnd.2.2 a ha_in a (List.mem_singleton.mpr rfl) rfl
      have hc₂ : c₂.IsCycle := ⟨⟨hc₂_trail, by simp [c₂]⟩, hc₂_nodup⟩
      have hsub₂ : c₂.toSubgraph = c.toSubgraph := by
        rw [← hsub₁]
        refine Subgraph.ext ?_ ?_
        · ext w
          have hb_r : b ∈ r.support := Walk.end_mem_support r
          simp only [Walk.verts_toSubgraph, Set.mem_ofPred_eq, hsupp_eq, c₂, Walk.support_cons,
            List.mem_cons, List.mem_append]
          grind
        · funext u w
          apply propext
          rw [← Subgraph.mem_edgeSet, ← Subgraph.mem_edgeSet, Walk.edgeSet_toSubgraph,
            Walk.edgeSet_toSubgraph, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
          simp [c₂, Walk.edges_append, or_left_comm, or_comm]
      exact ⟨b, a, hba, Walk.cons hadj r, Sym2.eq_swap, hc₂, hsub₂⟩

/-- **Uniqueness of the Fundamental Cycle**: any simple cycle `c` in `T ⊔ fromEdgeSet {e}`
coincides as a subgraph of `G` with `fundamentalCycle hTG hT he`. -/
theorem eq_fundamentalCycle_of_isCycle_le_sup {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {e : Sym2 V} (he : e ∈ G.edgeSet \ T.edgeSet) {v : V}
    {c : (T ⊔ fromEdgeSet {e}).Walk v v} (hc : c.IsCycle) :
    (c.mapLe (sup_le hTG (G.fromEdgeSet_le.mpr
        (Set.sdiff_subset.trans (Set.singleton_subset_iff.mpr he.1))))).toSubgraph =
      fundamentalCycle hTG hT he := by
  let hHG : T ⊔ fromEdgeSet {e} ≤ G :=
    sup_le hTG (G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans (Set.singleton_subset_iff.mpr he.1)))
  let c' := c.mapLe hHG
  have hc' : c'.IsCycle := hc.mapLe hHG
  have he_mem : e ∈ c'.edges := by
    by_contra hnot
    have hT_edges : ∀ e' ∈ c.edges, e' ∈ T.edgeSet := by
      intro e' he'
      have he'_mem : e' ∈ (T ⊔ fromEdgeSet {e}).edgeSet := c.edges_subset_edgeSet he'
      rw [edgeSet_sup, Set.mem_union] at he'_mem
      rcases he'_mem with hT' | hf
      · exact hT'
      · rw [edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_singleton_iff] at hf
        exact absurd (hf.1 ▸ (Walk.edges_mapLe_eq_edges hHG c ▸ he')) hnot
    let cT : T.Walk v v := walkOfEdgesLe c hT_edges
    have hcT : cT.IsCycle :=
      ((mapLe_walkOfEdgesLe (G := T ⊔ fromEdgeSet {e}) (T := T) le_sup_left c hT_edges).symm ▸
        hc).of_mapLe (fun _ _ h ↦ Or.inl h)
    exact hT.isAcyclic cT hcT
  induction e using Sym2.inductionOn with | _ a b =>
    obtain ⟨x, y, hadj, p, heq, hcons_cyc, hsub_eq⟩ := rotate_isCycle_start_edge hc' he_mem
    have hp_path : p.IsPath := by
      refine ⟨hcons_cyc.isTrail.of_cons, ?_⟩
      have hnd := hcons_cyc.support_nodup
      rw [Walk.support_cons, List.tail_cons] at hnd
      exact hnd
    have hp_not_e : s(x, y) ∉ p.edges := by
      have hnd := hcons_cyc.edges_nodup
      rw [Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hp_T_edges : ∀ e' ∈ p.edges, e' ∈ T.edgeSet := by
      intro e' he'
      have he'_in : e' ∈ (Walk.cons hadj p).edges := List.mem_cons_of_mem _ he'
      have he'_c' : e' ∈ c'.edges := by
        have hsub_edges : (Walk.cons hadj p).toSubgraph.edgeSet = c'.toSubgraph.edgeSet :=
          congrArg Subgraph.edgeSet hsub_eq
        rw [Walk.edgeSet_toSubgraph, Walk.edgeSet_toSubgraph] at hsub_edges
        exact (Set.ext_iff.mp hsub_edges e').mp he'_in
      rw [Walk.edges_mapLe_eq_edges] at he'_c'
      have he'_sup := c.edges_subset_edgeSet he'_c'
      rw [edgeSet_sup, Set.mem_union] at he'_sup
      rcases he'_sup with hT' | hf
      · exact hT'
      · rw [edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_singleton_iff] at hf
        exact absurd (hf.1.trans heq.symm) (fun h ↦ hp_not_e (h ▸ he'))
    let pT : T.Walk y x := walkOfEdgesLe p hp_T_edges
    have hpT_path : pT.IsPath := isPath_walkOfEdgesLe hTG hp_path hp_T_edges
    have hpT_eq : pT = hT.uniquePath y x := (hT.existsUnique_path y x).unique hpT_path
      (hT.uniquePath_isPath y x)
    have hmap_id : (⇑(Hom.ofLE hTG) : V → V) = id := rfl
    rw [← hsub_eq]
    ext w
    · rw [Walk.verts_toSubgraph, Set.mem_ofPred_eq, Walk.support_cons, List.mem_cons,
        mem_verts_fundamentalCycle_mk_iff, ← mapLe_walkOfEdgesLe hTG p hp_T_edges]
      change w = x ∨ w ∈ (pT.mapLe hTG).support ↔ w ∈ (hT.uniquePath a b).support
      rw [hpT_eq, Walk.mapLe, Walk.support_map, hmap_id, List.map_id]
      refine ⟨fun hw ↦ ?_, fun hw ↦ Or.inr
        ((uniquePath_support_sym2_eq hT (Sym2.eq_swap.trans heq) w).mpr hw)⟩
      rcases hw with rfl | hw
      · exact (uniquePath_support_sym2_eq hT (Sym2.eq_swap.trans heq) _).mp
          (Walk.end_mem_support _)
      · exact (uniquePath_support_sym2_eq hT (Sym2.eq_swap.trans heq) w).mp hw
    · rw [← Subgraph.mem_edgeSet, ← Subgraph.mem_edgeSet, Walk.edgeSet_toSubgraph,
        Set.mem_ofPred_eq]
      change s(_, _) ∈ (Walk.cons hadj p).edges ↔
        s(_, _) ∈ (fundamentalCycle hTG hT he).edgeSet
      rw [Walk.edges_cons, List.mem_cons, mem_edgeSet_fundamentalCycle_mk_iff,
        ← mapLe_walkOfEdgesLe hTG p hp_T_edges]
      change s(_, _) = s(x, y) ∨ s(_, _) ∈ (pT.mapLe hTG).edges ↔
        s(_, _) = s(a, b) ∨ s(_, _) ∈ (hT.uniquePath a b).edges
      rw [hpT_eq, Walk.mapLe, Walk.edges_map, hmap_id, Sym2.map_id, List.map_id]
      exact or_congr (by rw [heq]) (uniquePath_edges_sym2_eq hT (Sym2.eq_swap.trans heq) _)

end FundamentalCycleSubgraph

/-! ### 2. Intersecting Fundamental Cycles of a Non-Tree Matching (Lemma 4.2) -/

section ReflTreeIntersect

/-- A finite set `M` of unordered pairs is an *edge matching* if distinct pairs in `M` share no
incident vertex. -/
def IsEdgeMatching {V : Type*} (M : Finset (Sym2 V)) : Prop :=
  ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → ∀ x, x ∈ e₁ → x ∉ e₂

private lemma isEdgeMatching_singleton {V : Type*} (e : Sym2 V) :
    IsEdgeMatching ({e} : Finset _) := by
  intro e₁ he₁ e₂ he₂ hne
  rw [Finset.mem_singleton] at he₁ he₂
  exact absurd (he₁.trans he₂.symm) hne

private lemma walk_cons_of_ne_endpoints {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (hne : a ≠ b) :
    ∃ (z : V) (hadj : G.Adj a z) (r : G.Walk z b), w = Walk.cons hadj r := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons hadj r => exact ⟨_, hadj, r, rfl⟩

private lemma not_mem_takeUntil_of_mem_dropUntil {V : Type*} {G : SimpleGraph V} {a b u z : V}
    [DecidableEq V] {p : G.Walk a b} (hp : p.IsPath) (hu : u ∈ p.support) (hzu : z ≠ u)
    (hz_dr : z ∈ (p.dropUntil u hu).support) : z ∉ (p.takeUntil u hu).support := by
  intro hz_tk
  have hnd := hp.support_nodup
  rw [← p.take_spec hu, Walk.support_append, List.nodup_append] at hnd
  have hcons : (p.dropUntil u hu).support = u :: (p.dropUntil u hu).support.tail := by
    conv_lhs => rw [← List.cons_head_tail (Walk.support_ne_nil _)]
    simp
  rw [hcons, List.mem_cons] at hz_dr
  rcases hz_dr with rfl | hz_tail
  · exact hzu rfl
  · exact hnd.2.2 z hz_tk z hz_tail rfl

private lemma reflTree_base_case {T : SimpleGraph (ReflectedTreeVertex 2)}
    (hTG : T ≤ reflectedTree 2) (hT : T.IsTree) :
    ∃ (M : Finset (Sym2 (ReflectedTreeVertex 2)))
      (hsub : ∀ {e}, e ∈ M → e ∈ (reflectedTree 2).edgeSet \ T.edgeSet),
      IsEdgeMatching M ∧ M.card = 2 - 1 ∧
        ((⋂ e ∈ M, (fundamentalCycle hTG hT (hsub ‹_›)).edgeSet) ∩
          {e' | e' ∈ (hT.uniquePath (reflectedTreeRoot₁ 2)
            (reflectedTreeRoot₂ 2)).edges}).Nonempty := by
  let G := reflectedTree 2
  let u := reflectedTreeRoot₁ 2
  let v := reflectedTreeRoot₂ 2
  let xL := reflectedTreeLeft (reflectedTreeRoot₁ 1)
  let xR := reflectedTreeRight (reflectedTreeRoot₁ 1)
  have hG_edges : G.edgeFinset = {s(u, xL), s(v, xL), s(u, xR), s(v, xR)} := by
    have h12 : reflectedTreeRoot₂ 1 = reflectedTreeRoot₁ 1 := rfl
    have hadj1 : ∀ a b : ReflectedTreeVertex 1, ¬(reflectedTree 1).Adj a b := fun _ _ h ↦ h
    ext e
    induction e using Sym2.inductionOn with | _ a b =>
      rcases eq_root_or_left_or_right a with rfl | rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
        rcases eq_root_or_left_or_right b with rfl | rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
        solve
        | simp [G, u, v, xL, xR, h12, hadj1, (reflectedTreeRoot₁_ne_left _).symm,
            (reflectedTreeRoot₁_ne_right _).symm, (reflectedTreeRoot₂_ne_left _).symm,
            (reflectedTreeRoot₂_ne_right _).symm, (reflectedTreeLeft_ne_right _ _).symm]
        | simpa [G, u, v, xL, xR, h12, (reflectedTreeRoot₁_ne_left _).symm,
            (reflectedTreeRoot₁_ne_right _).symm, (reflectedTreeRoot₂_ne_left _).symm,
            (reflectedTreeRoot₂_ne_right _).symm, (reflectedTreeLeft_ne_right _ _).symm] using
            fun h _ ↦ h
  classical
  let M : Finset (Sym2 (ReflectedTreeVertex 2)) := G.edgeFinset \ T.edgeFinset
  have hsub : ∀ {e}, e ∈ M → e ∈ G.edgeSet \ T.edgeSet := by
    intro e he
    rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he
    exact he
  have hG_card : G.edgeFinset.card = 4 := by
    rw [hG_edges]
    repeat rw [Finset.card_insert_of_notMem (by decide)]
    simp
  have hT_card : T.edgeFinset.card = 3 := by
    have hV : Fintype.card (ReflectedTreeVertex 2) = 4 := by decide
    have := hT.card_edgeFinset; omega
  have hM_card : M.card = 1 := by
    rw [Finset.card_sdiff_of_subset (edgeFinset_subset_edgeFinset.mpr hTG), hG_card, hT_card]
  obtain ⟨e₀, hM_eq⟩ := Finset.card_eq_one.mp hM_card
  have hT_edge_of_ne : ∀ a b, G.Adj a b → s(a, b) ≠ e₀ → T.Adj a b := by
    intro a b hadj hne
    by_contra hnot
    have hmem : s(a, b) ∈ M := by
      rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset]
      exact ⟨G.mem_edgeSet.mpr hadj, fun ht ↦ hnot (T.mem_edgeSet.mp ht)⟩
    rw [hM_eq, Finset.mem_singleton] at hmem
    exact hne hmem
  have hpath_3 : ∀ {a b c d : ReflectedTreeVertex 2} (hab : T.Adj a b) (hbc : T.Adj b c)
      (hcd : T.Adj c d), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      hT.uniquePath a d = Walk.cons hab (Walk.cons hbc (Walk.cons hcd .nil)) := by
    intro a b c d hab hbc hcd h1 h2 h3 h4 h5 h6
    exact (hT.existsUnique_path a d).unique (hT.uniquePath_isPath a d)
      (Walk.IsPath.cons (Walk.IsPath.cons (Walk.IsPath.of_adj hcd)
        (by simp [h4, h5])) (by simp [h1, h2, h3]))
  have hpath_2 : ∀ {a b c : ReflectedTreeVertex 2} (hab : T.Adj a b) (hbc : T.Adj b c),
      a ≠ b → a ≠ c → b ≠ c →
      hT.uniquePath a c = Walk.cons hab (Walk.cons hbc .nil) := by
    intro a b c hab hbc h1 h2 h3
    exact (hT.existsUnique_path a c).unique (hT.uniquePath_isPath a c)
      (Walk.IsPath.cons (Walk.IsPath.of_adj hbc) (by simp [h1, h2]))
  have hfour : e₀ = s(u, xL) ∨ e₀ = s(v, xL) ∨ e₀ = s(u, xR) ∨ e₀ = s(v, xR) := by
    have he₀ : e₀ ∈ G.edgeFinset := by
      have : e₀ ∈ M := by simp [hM_eq]
      exact (Finset.mem_sdiff.mp this).1
    rw [hG_edges] at he₀
    simpa using he₀
  refine ⟨M, hsub, hM_eq ▸ isEdgeMatching_singleton e₀, by omega, ?_⟩
  rcases hfour with rfl | rfl | rfl | rfl
  · have huxR : T.Adj u xR :=
      hT_edge_of_ne u xR ((reflectedTree_adj_root₁_right _).mpr rfl) (by decide)
    have hxRv : T.Adj xR v :=
      hT_edge_of_ne xR v ((reflectedTree_adj_right_root₂ _).mpr rfl) (by decide)
    have hvxL : T.Adj v xL :=
      hT_edge_of_ne v xL ((reflectedTree_adj_root₂_left _).mpr rfl) (by decide)
    refine ⟨s(u, xR), ?_, ?_⟩
    · simp only [hM_eq, Finset.mem_singleton, Set.iInter_iInter_eq_left,
        mem_edgeSet_fundamentalCycle_mk_iff,
        hpath_3 huxR hxRv hvxL (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), Walk.edges_cons, List.mem_cons, true_or, or_true]
    · change s(u, xR) ∈ (hT.uniquePath u v).edges
      rw [hpath_2 huxR hxRv (by decide) (by decide) (by decide)]
      simp
  · have huxR : T.Adj u xR :=
      hT_edge_of_ne u xR ((reflectedTree_adj_root₁_right _).mpr rfl) (by decide)
    have hxRv : T.Adj xR v :=
      hT_edge_of_ne xR v ((reflectedTree_adj_right_root₂ _).mpr rfl) (by decide)
    have huxL : T.Adj u xL :=
      hT_edge_of_ne u xL ((reflectedTree_adj_root₁_left _).mpr rfl) (by decide)
    refine ⟨s(u, xR), ?_, ?_⟩
    · simp only [hM_eq, Finset.mem_singleton, Set.iInter_iInter_eq_left,
        mem_edgeSet_fundamentalCycle_mk_iff]
      rw [hpath_3 hxRv.symm huxR.symm huxL (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]
      simp [Sym2.eq_swap]
    · change s(u, xR) ∈ (hT.uniquePath u v).edges
      rw [hpath_2 huxR hxRv (by decide) (by decide) (by decide)]
      simp
  · have huxL : T.Adj u xL :=
      hT_edge_of_ne u xL ((reflectedTree_adj_root₁_left _).mpr rfl) (by decide)
    have hxLv : T.Adj xL v :=
      hT_edge_of_ne xL v ((reflectedTree_adj_left_root₂ _).mpr rfl) (by decide)
    have hvxR : T.Adj v xR :=
      hT_edge_of_ne v xR ((reflectedTree_adj_root₂_right _).mpr rfl) (by decide)
    refine ⟨s(u, xL), ?_, ?_⟩
    · simp only [hM_eq, Finset.mem_singleton, Set.iInter_iInter_eq_left,
        mem_edgeSet_fundamentalCycle_mk_iff,
        hpath_3 huxL hxLv hvxR (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), Walk.edges_cons, List.mem_cons, true_or, or_true]
    · change s(u, xL) ∈ (hT.uniquePath u v).edges
      rw [hpath_2 huxL hxLv (by decide) (by decide) (by decide)]
      simp
  · have huxL : T.Adj u xL :=
      hT_edge_of_ne u xL ((reflectedTree_adj_root₁_left _).mpr rfl) (by decide)
    have hxLv : T.Adj xL v :=
      hT_edge_of_ne xL v ((reflectedTree_adj_left_root₂ _).mpr rfl) (by decide)
    have huxR : T.Adj u xR :=
      hT_edge_of_ne u xR ((reflectedTree_adj_root₁_right _).mpr rfl) (by decide)
    refine ⟨s(u, xL), ?_, ?_⟩
    · simp only [hM_eq, Finset.mem_singleton, Set.iInter_iInter_eq_left,
        mem_edgeSet_fundamentalCycle_mk_iff]
      rw [hpath_3 hxLv.symm huxL.symm huxR (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]
      simp [Sym2.eq_swap]
    · change s(u, xL) ∈ (hT.uniquePath u v).edges
      rw [hpath_2 huxL hxLv (by decide) (by decide) (by decide)]
      simp

private lemma walk_right_hits_root {m : ℕ} {T : SimpleGraph (ReflectedTreeVertex (m + 3))}
    (hTG : T ≤ reflectedTree (m + 3)) {z₀ y : ReflectedTreeVertex (m + 3)}
    (hz₀ : z₀ ∈ Set.range (reflectedTreeRight (m := m + 1)))
    (hy : y ∉ Set.range (reflectedTreeRight (m := m + 1)))
    (r : T.Walk z₀ y) :
    reflectedTreeRoot₁ (m + 3) ∈ r.support ∨ reflectedTreeRoot₂ (m + 3) ∈ r.support := by
  induction r with
  | nil => exact absurd hz₀ hy
  | @cons c d _ hcd s ihs =>
    obtain ⟨a, rfl⟩ := hz₀
    rcases eq_root_or_left_or_right d with rfl | rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
    · exact absurd (hTG hcd) (not_reflectedTree_adj_right_left a b)
    · rcases ihs ⟨b, rfl⟩ hy with hu | hv
      exacts [Or.inl (List.mem_cons_of_mem _ hu), Or.inr (List.mem_cons_of_mem _ hv)]

private lemma reflTree_path_uv_side {m : ℕ} {T : SimpleGraph (ReflectedTreeVertex (m + 3))}
    (hTG : T ≤ reflectedTree (m + 3)) (hT : T.IsTree) :
    (∀ w ∈ (hT.uniquePath (reflectedTreeRoot₁ (m + 3)) (reflectedTreeRoot₂ (m + 3))).support,
      w = reflectedTreeRoot₁ (m + 3) ∨ w = reflectedTreeRoot₂ (m + 3) ∨
        w ∈ Set.range (reflectedTreeLeft (m := m + 1))) ∨
    (∀ w ∈ (hT.uniquePath (reflectedTreeRoot₁ (m + 3)) (reflectedTreeRoot₂ (m + 3))).support,
      w = reflectedTreeRoot₁ (m + 3) ∨ w = reflectedTreeRoot₂ (m + 3) ∨
        w ∈ Set.range (reflectedTreeRight (m := m + 1))) := by
  let u := reflectedTreeRoot₁ (m + 3)
  let v := reflectedTreeRoot₂ (m + 3)
  obtain ⟨z, huz, q, hp_eq⟩ :=
    walk_cons_of_ne_endpoints (hT.uniquePath u v) (reflectedTreeRoot₁_ne_root₂_succ (m + 1))
  have hp : (Walk.cons huz q).IsPath := hp_eq ▸ hT.uniquePath_isPath u v
  have hq : q.IsPath := hp.of_cons
  have hu_not_q : u ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
  have hadjG := hTG huz
  rcases eq_root_or_left_or_right z with rfl | rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact absurd hadjG ((reflectedTree (m + 3)).loopless.irrefl u)
  · exact absurd hadjG (not_reflectedTree_adj_root₁_root₂ (m + 1))
  · left
    have hq_side : ∀ {a b : ReflectedTreeVertex (m + 3)} (r : T.Walk a b),
        b = v → a ∈ Set.range (reflectedTreeLeft (m := m + 1)) → r.IsPath → u ∉ r.support →
        ∀ w ∈ r.support, w = v ∨ w ∈ Set.range (reflectedTreeLeft (m := m + 1)) := by
      intro a b r hb ha hr hu_r
      induction r with
      | nil =>
        intro w hw
        simp only [Walk.support_nil, List.mem_singleton] at hw; subst hw; exact Or.inl hb
      | @cons a₀ d _ hab s ihs =>
        obtain ⟨c, rfl⟩ := ha
        intro w hw
        rw [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact Or.inr ⟨c, rfl⟩
        · have hs : s.IsPath := hr.of_cons
          rcases eq_root_or_left_or_right d with rfl | rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩
          · exact absurd (by simp [u]) hu_r
          · cases s with
            | nil => simp only [Walk.support_nil, List.mem_singleton] at hw; exact Or.inl hw
            | cons _ p' =>
              exact absurd (hb ▸ Walk.end_mem_support p') (List.nodup_cons.mp hs.support_nodup).1
          · exact ihs hb ⟨y, rfl⟩ hs (fun h ↦ hu_r (List.mem_cons_of_mem _ h)) w hw
          · exact absurd (hTG hab) (not_reflectedTree_adj_left_right c y)
    intro w hw
    rw [hp_eq, Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact Or.inl rfl
    · rcases hq_side q rfl ⟨x, rfl⟩ hq hu_not_q w hw with rfl | hL
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hL)
  · right
    have hq_side : ∀ {a b : ReflectedTreeVertex (m + 3)} (r : T.Walk a b),
        b = v → a ∈ Set.range (reflectedTreeRight (m := m + 1)) → r.IsPath → u ∉ r.support →
        ∀ w ∈ r.support, w = v ∨ w ∈ Set.range (reflectedTreeRight (m := m + 1)) := by
      intro a b r hb ha hr hu_r
      induction r with
      | nil =>
        intro w hw
        simp only [Walk.support_nil, List.mem_singleton] at hw; subst hw; exact Or.inl hb
      | @cons a₀ d _ hab s ihs =>
        obtain ⟨c, rfl⟩ := ha
        intro w hw
        rw [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact Or.inr ⟨c, rfl⟩
        · have hs : s.IsPath := hr.of_cons
          rcases eq_root_or_left_or_right d with rfl | rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩
          · exact absurd (by simp [u]) hu_r
          · cases s with
            | nil => simp only [Walk.support_nil, List.mem_singleton] at hw; exact Or.inl hw
            | cons _ p' =>
              exact absurd (hb ▸ Walk.end_mem_support p') (List.nodup_cons.mp hs.support_nodup).1
          · exact absurd (hTG hab) (not_reflectedTree_adj_right_left c y)
          · exact ihs hb ⟨y, rfl⟩ hs (fun h ↦ hu_r (List.mem_cons_of_mem _ h)) w hw
    intro w hw
    rw [hp_eq, Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact Or.inl rfl
    · rcases hq_side q rfl ⟨x, rfl⟩ hq hu_not_q w hw with rfl | hR
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hR)

private lemma not_mem_support_root₁_of_left_path {m : ℕ}
    {T : SimpleGraph (ReflectedTreeVertex (m + 3))}
    (hTG : T ≤ reflectedTree (m + 3)) (hT : T.IsTree)
    (hleft : ∀ w ∈ (hT.uniquePath (reflectedTreeRoot₁ (m + 3))
        (reflectedTreeRoot₂ (m + 3))).support,
      w = reflectedTreeRoot₁ (m + 3) ∨ w = reflectedTreeRoot₂ (m + 3) ∨
        w ∈ Set.range (reflectedTreeLeft (m := m + 1))) :
    ∀ {x y : ReflectedTreeVertex (m + 2)}
      (q : T.Walk (reflectedTreeLeft x) (reflectedTreeLeft y)),
      q.IsPath → reflectedTreeRoot₁ (m + 3) ∉ q.support := by
  classical
  let G := reflectedTree (m + 3)
  let u := reflectedTreeRoot₁ (m + 3)
  let v := reflectedTreeRoot₂ (m + 3)
  let uH := reflectedTreeRoot₁ (m + 2)
  let ιL : ReflectedTreeVertex (m + 2) → ReflectedTreeVertex (m + 3) := reflectedTreeLeft
  let ιR : ReflectedTreeVertex (m + 2) → ReflectedTreeVertex (m + 3) := reflectedTreeRight
  have hstep : ∀ {b : ReflectedTreeVertex (m + 2)} (p : T.Walk u (ιL b)),
      p.IsPath → ιL uH ∈ p.support := by
    intro b p hp
    obtain ⟨z, huz, r, hd⟩ := walk_cons_of_ne_endpoints p (reflectedTreeRoot₁_ne_left b)
    rcases eq_root_or_left_or_right z with rfl | rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact absurd (hTG huz) (G.loopless.irrefl u)
    · exact absurd (hTG huz) (not_reflectedTree_adj_root₁_root₂ (m + 1))
    · have hc : c = uH := (reflectedTree_adj_root₁_left c).mp (hTG huz)
      subst hc; rw [hd]; simp [ιL]
    · exfalso
      have hc : c = uH := (reflectedTree_adj_root₁_right c).mp (hTG huz)
      subst hc
      subst hd
      have hu_not_r : u ∉ r.support := (List.nodup_cons.mp hp.support_nodup).1
      rcases walk_right_hits_root hTG ⟨uH, rfl⟩
        (by rintro ⟨d, hd'⟩; exact reflectedTreeLeft_ne_right b d hd'.symm) r with hu_r | hv_r
      · exact absurd hu_r hu_not_r
      · have hv_p : v ∈ (Walk.cons huz r).support := List.mem_cons_of_mem _ hv_r
        have huniq := (hT.existsUnique_path u v).unique
          (hp.takeUntil hv_p) (hT.uniquePath_isPath u v)
        have hmem_z : ιR uH ∈ ((Walk.cons huz r).takeUntil v hv_p).support := by
          simp [Walk.takeUntil, u, v, ιR, reflectedTreeRoot₁_ne_root₂_succ]
        rcases hleft (ιR uH) (huniq ▸ hmem_z) with h1 | h2 | ⟨d, hd'⟩
        · exact absurd h1 (reflectedTreeRoot₁_ne_right uH).symm
        · exact absurd h2 (reflectedTreeRoot₂_ne_right uH).symm
        · exact absurd hd' (reflectedTreeLeft_ne_right d uH)
  intro x y q hq hu
  have h1 : ιL uH ∈ (q.dropUntil u hu).support := hstep (q.dropUntil u hu) (hq.dropUntil hu)
  have h2 : ιL uH ∈ (q.takeUntil u hu).support := by
    have hmem := hstep (q.takeUntil u hu).reverse (hq.takeUntil hu).reverse
    rwa [Walk.support_reverse, List.mem_reverse] at hmem
  exact not_mem_takeUntil_of_mem_dropUntil hq hu (reflectedTreeRoot₁_ne_left uH).symm h1 h2

private lemma not_mem_support_root₂_of_left_path {m : ℕ}
    {T : SimpleGraph (ReflectedTreeVertex (m + 3))}
    (hTG : T ≤ reflectedTree (m + 3)) (hT : T.IsTree)
    (hleft : ∀ w ∈ (hT.uniquePath (reflectedTreeRoot₁ (m + 3))
        (reflectedTreeRoot₂ (m + 3))).support,
      w = reflectedTreeRoot₁ (m + 3) ∨ w = reflectedTreeRoot₂ (m + 3) ∨
        w ∈ Set.range (reflectedTreeLeft (m := m + 1))) :
    ∀ {x y : ReflectedTreeVertex (m + 2)}
      (q : T.Walk (reflectedTreeLeft x) (reflectedTreeLeft y)),
      q.IsPath → reflectedTreeRoot₂ (m + 3) ∉ q.support := by
  classical
  let G := reflectedTree (m + 3)
  let u := reflectedTreeRoot₁ (m + 3)
  let v := reflectedTreeRoot₂ (m + 3)
  let vH := reflectedTreeRoot₂ (m + 2)
  let ιL : ReflectedTreeVertex (m + 2) → ReflectedTreeVertex (m + 3) := reflectedTreeLeft
  have hno_u : ∀ {x y : ReflectedTreeVertex (m + 2)}
      (q : T.Walk (ιL x) (ιL y)), q.IsPath → u ∉ q.support :=
    not_mem_support_root₁_of_left_path hTG hT hleft
  have hstep : ∀ {b : ReflectedTreeVertex (m + 2)} (p : T.Walk v (ιL b)),
      p.IsPath → u ∉ p.support → ιL vH ∈ p.support := by
    intro b p hp hu_not_p
    obtain ⟨z, hvz, r, hd⟩ := walk_cons_of_ne_endpoints p (reflectedTreeRoot₂_ne_left b)
    rcases eq_root_or_left_or_right z with rfl | rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact absurd (hTG hvz) (not_reflectedTree_adj_root₂_root₁ (m + 1))
    · exact absurd (hTG hvz) (G.loopless.irrefl v)
    · have hc : c = vH := (reflectedTree_adj_root₂_left c).mp (hTG hvz)
      subst hc; rw [hd]; simp [ιL]
    · exfalso
      have hc : c = vH := (reflectedTree_adj_root₂_right c).mp (hTG hvz)
      subst hc
      have hcons_p : (Walk.cons hvz r).IsPath := hd ▸ hp
      have hv_not_r : v ∉ r.support := (List.nodup_cons.mp hcons_p.support_nodup).1
      rcases walk_right_hits_root hTG ⟨vH, rfl⟩
        (by rintro ⟨d, hd'⟩; exact reflectedTreeLeft_ne_right b d hd'.symm) r with hu_r | hv_r
      · exact hu_not_p (by rw [hd]; exact List.mem_cons_of_mem _ hu_r)
      · exact absurd hv_r hv_not_r
  intro x y q hq hv
  have h1 : ιL vH ∈ (q.dropUntil v hv).support :=
    hstep (q.dropUntil v hv) (hq.dropUntil hv)
      (fun h ↦ hno_u q hq ((Walk.isSubwalk_dropUntil q hv).support_subset h))
  have h2 : ιL vH ∈ (q.takeUntil v hv).support := by
    have hmem := hstep (q.takeUntil v hv).reverse (hq.takeUntil hv).reverse
      (fun h ↦ hno_u q hq ((Walk.isSubwalk_takeUntil q hv).support_subset
        (by rwa [Walk.support_reverse, List.mem_reverse] at h)))
    rwa [Walk.support_reverse, List.mem_reverse] at hmem
  exact not_mem_takeUntil_of_mem_dropUntil hq hv (reflectedTreeRoot₂_ne_left vH).symm h1 h2

private lemma walk_subset_range_left {m : ℕ} {T : SimpleGraph (ReflectedTreeVertex (m + 3))}
    (hTG : T ≤ reflectedTree (m + 3)) {x y : ReflectedTreeVertex (m + 2)}
    (q : T.Walk (reflectedTreeLeft x) (reflectedTreeLeft y))
    (hno_u : reflectedTreeRoot₁ (m + 3) ∉ q.support)
    (hno_v : reflectedTreeRoot₂ (m + 3) ∉ q.support) :
    ∀ w ∈ q.support, w ∈ Set.range (reflectedTreeLeft (m := m + 1)) := by
  suffices h : ∀ {a b : ReflectedTreeVertex (m + 3)} (p : T.Walk a b),
      a ∈ Set.range (reflectedTreeLeft (m := m + 1)) →
      reflectedTreeRoot₁ (m + 3) ∉ p.support →
      reflectedTreeRoot₂ (m + 3) ∉ p.support →
      ∀ w ∈ p.support, w ∈ Set.range (reflectedTreeLeft (m := m + 1)) from
    h q ⟨x, rfl⟩ hno_u hno_v
  intro a b p ha hno_u' hno_v'
  induction p with
  | nil => intro w hw; simp only [Walk.support_nil, List.mem_singleton] at hw; subst hw; exact ha
  | @cons c d _ hcd r ihr =>
    obtain ⟨x₀, rfl⟩ := ha
    intro w hw
    rw [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ⟨x₀, rfl⟩
    · have hd_L : ∃ b₀, d = reflectedTreeLeft b₀ := by
        rcases eq_root_or_left_or_right d with rfl | rfl | ⟨b₀, rfl⟩ | ⟨b₀, rfl⟩
        · exact absurd (by simp) hno_u'
        · exact absurd (by simp) hno_v'
        · exact ⟨b₀, rfl⟩
        · exact absurd (hTG hcd) (not_reflectedTree_adj_left_right x₀ b₀)
      obtain ⟨b₀, rfl⟩ := hd_L
      exact ihr ⟨b₀, rfl⟩ (fun h ↦ hno_u' (List.mem_cons_of_mem _ h))
        (fun h ↦ hno_v' (List.mem_cons_of_mem _ h)) w hw

private lemma reflTree_step_left {m : ℕ} {T : SimpleGraph (ReflectedTreeVertex (m + 3))}
    (hTG : T ≤ reflectedTree (m + 3)) (hT : T.IsTree)
    (hleft : ∀ w ∈ (hT.uniquePath (reflectedTreeRoot₁ (m + 3))
        (reflectedTreeRoot₂ (m + 3))).support,
      w = reflectedTreeRoot₁ (m + 3) ∨ w = reflectedTreeRoot₂ (m + 3) ∨
        w ∈ Set.range (reflectedTreeLeft (m := m + 1)))
    (ih : ∀ {T' : SimpleGraph (ReflectedTreeVertex (m + 2))} (hT'G : T' ≤ reflectedTree (m + 2))
      (hT' : T'.IsTree),
      ∃ (M : Finset (Sym2 (ReflectedTreeVertex (m + 2))))
        (hsub : ∀ {e}, e ∈ M → e ∈ (reflectedTree (m + 2)).edgeSet \ T'.edgeSet),
        IsEdgeMatching M ∧ M.card = (m + 2) - 1 ∧
          ((⋂ e ∈ M, (fundamentalCycle hT'G hT' (hsub ‹_›)).edgeSet) ∩
            {e' | e' ∈ (hT'.uniquePath (reflectedTreeRoot₁ (m + 2))
              (reflectedTreeRoot₂ (m + 2))).edges}).Nonempty) :
    ∃ (M : Finset (Sym2 (ReflectedTreeVertex (m + 3))))
      (hsub : ∀ {e}, e ∈ M → e ∈ (reflectedTree (m + 3)).edgeSet \ T.edgeSet),
      IsEdgeMatching M ∧ M.card = (m + 3) - 1 ∧
        ((⋂ e ∈ M, (fundamentalCycle hTG hT (hsub ‹_›)).edgeSet) ∩
          {e' | e' ∈ (hT.uniquePath (reflectedTreeRoot₁ (m + 3))
            (reflectedTreeRoot₂ (m + 3))).edges}).Nonempty := by
  classical
  let G := reflectedTree (m + 3)
  let H := reflectedTree (m + 2)
  let u := reflectedTreeRoot₁ (m + 3)
  let v := reflectedTreeRoot₂ (m + 3)
  let uH := reflectedTreeRoot₁ (m + 2)
  let vH := reflectedTreeRoot₂ (m + 2)
  let ιL : ReflectedTreeVertex (m + 2) → ReflectedTreeVertex (m + 3) := reflectedTreeLeft
  let ιR : ReflectedTreeVertex (m + 2) → ReflectedTreeVertex (m + 3) := reflectedTreeRight
  let TL : SimpleGraph (ReflectedTreeVertex (m + 2)) := T.comap ιL
  have hTL_le : TL ≤ H := fun x y hxy ↦ hTG hxy
  let embTL : TL →g T := { toFun := ιL, map_rel' := fun h ↦ h }
  have hTL_acyc : TL.IsAcyclic :=
    hT.isAcyclic.comap embTL (fun _ _ h ↦ reflectedTreeLeft_inj.mp h)
  have hTL_conn : TL.Connected := by
    refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨uH⟩⟩
    let q := hT.uniquePath (ιL x) (ιL y)
    have hq_path := hT.uniquePath_isPath (ιL x) (ιL y)
    have hq_L := walk_subset_range_left hTG q
      (not_mem_support_root₁_of_left_path hTG hT hleft q hq_path)
      (not_mem_support_root₂_of_left_path hTG hT hleft q hq_path)
    suffices h : ∀ {p₀ q₀ : ReflectedTreeVertex (m + 3)} (p : T.Walk p₀ q₀),
        (∀ w ∈ p.support, w ∈ Set.range ιL) →
        ∀ a b, p₀ = ιL a → q₀ = ιL b → TL.Reachable a b from
      h q hq_L x y rfl rfl
    intro p₀ q₀ p hpL
    induction p with
    | nil =>
      intro a b hEq₀ hEq
      have hab : a = b := reflectedTreeLeft_inj.mp (hEq₀.symm.trans hEq)
      subst hab; exact Reachable.rfl
    | @cons c d _ hcd r ihr =>
      intro a b rfl hEq
      obtain ⟨a', rfl⟩ := hpL d (by simp)
      exact (Adj.reachable (G := TL) hcd).trans
        (ihr (fun w hw ↦ hpL w (List.mem_cons_of_mem _ hw)) a' b rfl hEq)
  have hTL_tree : TL.IsTree := ⟨hTL_conn, hTL_acyc⟩
  obtain ⟨MH, hMH_sub, hMH_match, hMH_card, e_mid, he_mid_cycles, he_mid_path⟩ := ih hTL_le hTL_tree
  have hu_uH : T.Adj u (ιL uH) := by
    obtain ⟨z₀, huz₀, _, hp_uv⟩ :=
      walk_cons_of_ne_endpoints (hT.uniquePath u v) (reflectedTreeRoot₁_ne_root₂_succ (m + 1))
    rcases hleft z₀ (by rw [hp_uv]; simp) with
      h1 | h2 | ⟨b, hb⟩
    · exact absurd (hTG huz₀) (h1 ▸ G.loopless.irrefl u)
    · exact absurd (hTG huz₀) (h2 ▸ not_reflectedTree_adj_root₁_root₂ (m + 1))
    · subst hb; have hb_eq : b = uH := (reflectedTree_adj_root₁_left b).mp (hTG huz₀)
      subst hb_eq; exact huz₀
  have hv_vH : T.Adj v (ιL vH) := by
    have hrev_uv : (hT.uniquePath u v).reverse = hT.uniquePath v u :=
      (hT.existsUnique_path v u).unique (hT.uniquePath_isPath u v).reverse
        (hT.uniquePath_isPath v u)
    obtain ⟨z₀, hvz₀, _, hp_vu⟩ :=
      walk_cons_of_ne_endpoints (hT.uniquePath v u) (reflectedTreeRoot₁_ne_root₂_succ (m + 1)).symm
    have hz₀_in : z₀ ∈ (hT.uniquePath u v).support := by
      rw [← List.mem_reverse, ← Walk.support_reverse, hrev_uv, hp_vu]; simp
    rcases hleft z₀ hz₀_in with h1 | h2 | ⟨b, hb⟩
    · exact absurd (hTG hvz₀) (h1 ▸ not_reflectedTree_adj_root₂_root₁ (m + 1))
    · exact absurd (hTG hvz₀) (h2 ▸ G.loopless.irrefl v)
    · subst hb; have hb_eq : b = vH := (reflectedTree_adj_root₂_left b).mp (hTG hvz₀)
      subst hb_eq; exact hvz₀
  have hP_uv_eq : hT.uniquePath u v =
      Walk.cons hu_uH (((hTL_tree.uniquePath uH vH).map embTL).append
        (Walk.cons hv_vH.symm .nil)) := by
    apply (hT.existsUnique_path u v).unique (hT.uniquePath_isPath u v)
    have hmap_path : ((hTL_tree.uniquePath uH vH).map embTL).IsPath :=
      (hTL_tree.uniquePath_isPath uH vH).map (fun _ _ h ↦ reflectedTreeLeft_inj.mp h)
    have hmap_L : ∀ w ∈ ((hTL_tree.uniquePath uH vH).map embTL).support,
        w ∈ Set.range ιL := by
      intro w hw
      rw [Walk.support_map] at hw
      rcases List.mem_map.mp hw with ⟨a, _, rfl⟩
      exact ⟨a, rfl⟩
    refine Walk.IsPath.cons ?_ (fun hu_in ↦ ?_)
    · rw [Walk.isPath_append]
      refine ⟨hmap_path, Walk.IsPath.nil, fun w hw₁ hw₂ ↦ ?_⟩
      rw [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hw₂
      subst hw₂
      rcases hmap_L v hw₁ with ⟨a, ha⟩
      exact reflectedTreeRoot₂_ne_left a ha.symm
    · simp only [Walk.mem_support_append_iff, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hu_in
      rcases hu_in with hu₁ | hu₂ | hu₃
      · rcases hmap_L u hu₁ with ⟨a, ha⟩
        exact reflectedTreeRoot₁_ne_left a ha.symm
      · exact reflectedTreeRoot₁_ne_left vH hu₂
      · exact reflectedTreeRoot₁_ne_root₂_succ (m + 1) hu₃
  let fL : Sym2 (ReflectedTreeVertex (m + 2)) → Sym2 (ReflectedTreeVertex (m + 3)) := Sym2.map ιL
  have hfL_inj : Function.Injective fL :=
    Sym2.map.injective (fun _ _ h ↦ reflectedTreeLeft_inj.mp h)
  let ML : Finset (Sym2 (ReflectedTreeVertex (m + 3))) := MH.image fL
  have hML_card : ML.card = m + 1 := by
    rw [Finset.card_image_of_injective _ hfL_inj, hMH_card]; omega
  have hML_sub : ∀ {e}, e ∈ ML → e ∈ G.edgeSet \ T.edgeSet := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    have he₀' := hMH_sub he₀
    induction e₀ using Sym2.inductionOn with | _ a b =>
      simp only [fL, Sym2.map_mk, mem_edgeSet, Set.mem_sdiff] at he₀' ⊢
      exact ⟨he₀'.1, he₀'.2⟩
  let e_tree : Sym2 (ReflectedTreeVertex (m + 3)) := fL e_mid
  have he_tree_in_Puv : e_tree ∈ (hT.uniquePath u v).edges := by
    rw [hP_uv_eq, Walk.edges_cons, List.mem_cons, Walk.edges_append, List.mem_append,
      Walk.edges_map]
    exact Or.inr (Or.inl (List.mem_map.mpr ⟨e_mid, he_mid_path, rfl⟩))
  have he_tree_in_ML_cycles : ∀ e ∈ ML, ∀ (he : e ∈ G.edgeSet \ T.edgeSet),
      e_tree ∈ (fundamentalCycle hTG hT he).edgeSet := by
    intro e heML he
    rw [Finset.mem_image] at heML
    obtain ⟨e₀, he₀, rfl⟩ := heML
    have he_mid_c := Set.mem_iInter₂.mp he_mid_cycles e₀ he₀
    induction e₀ using Sym2.inductionOn with | _ a b =>
      simp only [fL, Sym2.map_mk, mem_edgeSet_fundamentalCycle_mk_iff] at he_mid_c ⊢
      rcases he_mid_c with h_eq | hp
      · exact Or.inl (by dsimp only [e_tree]; rw [h_eq]; exact Sym2.map_mk _ _ _)
      · right
        have hpath_eq : hT.uniquePath (ιL a) (ιL b) =
            (hTL_tree.uniquePath a b).map embTL :=
          (hT.existsUnique_path (ιL a) (ιL b)).unique (hT.uniquePath_isPath _ _)
            ((hTL_tree.uniquePath_isPath a b).map (fun _ _ h ↦ reflectedTreeLeft_inj.mp h))
        rw [hpath_eq, Walk.edges_map]
        exact List.mem_map.mpr ⟨e_mid, hp, rfl⟩
  obtain ⟨pR_H⟩ := (connected_reflectedTree (by omega : 1 ≤ m + 2)) uH vH
  have hu_uHR : G.Adj u (ιR uH) := (reflectedTree_adj_root₁_right uH).mpr rfl
  have hvH_vR : G.Adj (ιR vH) v := (reflectedTree_adj_right_root₂ vH).mpr rfl
  let embR : H →g G :=
    { toFun := ιR, map_rel' := fun hadj ↦ (reflectedTreeRightEmb (m + 1)).map_rel_iff.mpr hadj }
  let wR : G.Walk u v :=
    Walk.cons hu_uHR ((pR_H.map embR).append (Walk.cons hvH_vR .nil))
  have hwR_supp : ∀ z ∈ wR.support, z = u ∨ z = v ∨ z ∈ Set.range ιR := by
    intro z hz
    dsimp only [wR] at hz
    rw [Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff, Walk.support_map,
      List.mem_map, Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hz
    rcases hz with hz | ⟨w, _, rfl⟩ | hz | hz
    · exact Or.inl hz
    · exact Or.inr (Or.inr ⟨w, rfl⟩)
    · exact Or.inr (Or.inr ⟨vH, hz.symm⟩)
    · exact Or.inr (Or.inl hz)
  let a₀ := e_tree.out.1
  let b₀ := e_tree.out.2
  have ha₀_mem_et : a₀ ∈ e_tree := by
    rw [← Sym2.mk_fst_out_snd_out e_tree]; exact Sym2.mem_mk_left _ _
  have ha₀b₀ : T.Adj a₀ b₀ := by
    rw [← mem_edgeSet, Sym2.mk_fst_out_snd_out]
    exact (hT.uniquePath u v).edges_subset_edgeSet he_tree_in_Puv
  let S : Set (ReflectedTreeVertex (m + 3)) := (T.edgeSide a₀ b₀ : Set _)
  have huv_cross : s(u, v).Crosses (T.edgeSide a₀ b₀) := by
    rw [← hT.mem_edges_iff_crosses_edgeSide ha₀b₀ (hT.uniquePath_isPath u v),
      Sym2.mk_fst_out_snd_out]
    exact he_tree_in_Puv
  have hu_iff_not_hv : u ∈ S ↔ v ∉ S := by
    rw [Sym2.crosses_mk_iff] at huv_cross
    rcases huv_cross with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [S, hu, hv]
  have exists_boundary : ∃ d ∈ wR.darts, (d.fst ∈ S ∧ d.snd ∉ S) ∨ (d.fst ∉ S ∧ d.snd ∈ S) := by
    by_cases huS : u ∈ S
    · obtain ⟨d, hd, h1, h2⟩ := wR.exists_boundary_dart S huS (hu_iff_not_hv.mp huS)
      exact ⟨d, hd, Or.inl ⟨h1, h2⟩⟩
    · have hvS : v ∈ S := by by_contra h; exact huS (hu_iff_not_hv.mpr h)
      obtain ⟨d, hd, h1, h2⟩ := wR.exists_boundary_dart Sᶜ huS (Set.notMem_compl_iff.mpr hvS)
      exact ⟨d, hd, Or.inr ⟨h1, Set.notMem_compl_iff.mp h2⟩⟩
  obtain ⟨d, hd_mem, hd_cross⟩ := exists_boundary
  let e' : Sym2 (ReflectedTreeVertex (m + 3)) := d.edge
  have he'_cross : e'.Crosses (T.edgeSide a₀ b₀) := by
    change s(d.fst, d.snd).Crosses (T.edgeSide a₀ b₀)
    rw [Sym2.crosses_mk_iff]
    change (d.fst ∈ S ∧ d.snd ∉ S) ∨ (d.snd ∈ S ∧ d.fst ∉ S)
    rcases hd_cross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [Or.inl ⟨h1, h2⟩, Or.inr ⟨h2, h1⟩]
  have hd_fst_in : d.fst ∈ wR.support := wR.dart_fst_mem_support_of_mem_darts hd_mem
  have hd_snd_in : d.snd ∈ wR.support := wR.dart_snd_mem_support_of_mem_darts hd_mem
  have hnot_in_wR_of_L : ∀ x ∈ Set.range ιL, x ∉ wR.support := by
    rintro x ⟨c, rfl⟩ hxw
    rcases hwR_supp (ιL c) hxw with h1 | h2 | ⟨z, hz⟩
    · exact reflectedTreeRoot₁_ne_left c h1.symm
    · exact reflectedTreeRoot₂_ne_left c h2.symm
    · exact reflectedTreeLeft_ne_right c z hz.symm
  have he'_ne_etree : e' ≠ e_tree := by
    intro heq
    have ha₀_in : a₀ ∈ e' := heq ▸ ha₀_mem_et
    have ha₀_L : a₀ ∈ Set.range ιL := by
      have ha₀_in_et := ha₀_mem_et
      induction e_mid using Sym2.inductionOn with | _ x y =>
        simp only [e_tree, fL, Sym2.map_mk, Sym2.mem_iff] at ha₀_in_et
        rcases ha₀_in_et with h | h
        exacts [⟨x, h.symm⟩, ⟨y, h.symm⟩]
    change a₀ ∈ s(d.fst, d.snd) at ha₀_in
    rw [Sym2.mem_iff] at ha₀_in
    rcases ha₀_in with h | h
    · exact hnot_in_wR_of_L d.fst (h ▸ ha₀_L) hd_fst_in
    · exact hnot_in_wR_of_L d.snd (h ▸ ha₀_L) hd_snd_in
  have he'_not_T : e' ∉ T.edgeSet := fun he'T ↦
    he'_ne_etree (((hT.mem_and_crosses_edgeSide_iff_eq ha₀b₀ he'T).mp he'_cross).trans
      (Sym2.mk_fst_out_snd_out e_tree))
  have he'_G : e' ∈ G.edgeSet := wR.edges_subset_edgeSet (List.mem_map.mpr ⟨d, hd_mem, rfl⟩)
  have he'_in_cycle : e_tree ∈ (fundamentalCycle hTG hT ⟨he'_G, he'_not_T⟩).edgeSet := by
    have hcr_out : s(e'.out.1, e'.out.2).Crosses (T.edgeSide a₀ b₀) := by
      rwa [Sym2.mk_fst_out_snd_out]
    have hmem_up : s(a₀, b₀) ∈ (hT.uniquePath e'.out.1 e'.out.2).edges :=
      (hT.mem_edges_iff_crosses_edgeSide ha₀b₀ (hT.uniquePath_isPath _ _)).mpr hcr_out
    rw [Sym2.mk_fst_out_snd_out] at hmem_up
    have h_step : ∀ (x y : ReflectedTreeVertex (m + 3))
        (e_any : Sym2 (ReflectedTreeVertex (m + 3))) (heq : e_any = s(x, y))
        (hxy : e_any ∈ G.edgeSet \ T.edgeSet),
        e_tree ∈ (hT.uniquePath x y).edges →
        e_tree ∈ (fundamentalCycle hTG hT hxy).edgeSet := by
      rintro x y _ rfl hxy hup
      rw [mem_edgeSet_fundamentalCycle_mk_iff]
      exact Or.inr hup
    exact h_step e'.out.1 e'.out.2 e' (Sym2.mk_fst_out_snd_out e').symm ⟨he'_G, he'_not_T⟩ hmem_up
  have he'_disj_ML : ∀ e ∈ ML, ∀ x, x ∈ e' → x ∉ e := by
    intro e heML x hxe' hxe
    rw [Finset.mem_image] at heML
    obtain ⟨e₀, _, rfl⟩ := heML
    have hxL : x ∈ Set.range ιL := by
      induction e₀ using Sym2.inductionOn with | _ p q =>
        simp only [fL, Sym2.map_mk, Sym2.mem_iff] at hxe
        rcases hxe with rfl | rfl
        exacts [⟨p, rfl⟩, ⟨q, rfl⟩]
    change x ∈ s(d.fst, d.snd) at hxe'
    rw [Sym2.mem_iff] at hxe'
    rcases hxe' with rfl | rfl
    exacts [hnot_in_wR_of_L d.fst hxL hd_fst_in, hnot_in_wR_of_L d.snd hxL hd_snd_in]
  have he'_not_ML : e' ∉ ML := fun hmem ↦
    he'_disj_ML e' hmem d.fst (Sym2.mem_mk_left d.fst d.snd) (Sym2.mem_mk_left d.fst d.snd)
  let M := insert e' ML
  have hM_sub : ∀ {e}, e ∈ M → e ∈ G.edgeSet \ T.edgeSet := by
    intro e he
    rw [Finset.mem_insert] at he
    rcases he with rfl | he
    · exact ⟨he'_G, he'_not_T⟩
    · exact hML_sub he
  have hM_match : IsEdgeMatching M := by
    intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
    rw [Finset.mem_insert] at he₁ he₂
    rcases he₁ with rfl | he₁ <;> rcases he₂ with rfl | he₂
    · exact hne rfl
    · exact he'_disj_ML e₂ he₂ x hx₁ hx₂
    · exact he'_disj_ML e₁ he₁ x hx₂ hx₁
    · rw [Finset.mem_image] at he₁ he₂
      obtain ⟨a₁, ha₁, rfl⟩ := he₁
      obtain ⟨a₂, ha₂, rfl⟩ := he₂
      have ha_ne : a₁ ≠ a₂ := fun h ↦ hne (congrArg fL h)
      induction a₁ using Sym2.inductionOn with | _ p₁ q₁ =>
        induction a₂ using Sym2.inductionOn with | _ p₂ q₂ =>
          simp only [fL, Sym2.map_mk, Sym2.mem_iff] at hx₁ hx₂
          rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
          · exact hMH_match ha₁ ha₂ ha_ne p₁ (Sym2.mem_mk_left _ _)
              (reflectedTreeLeft_inj.mp h ▸ Sym2.mem_mk_left _ _)
          · exact hMH_match ha₁ ha₂ ha_ne p₁ (Sym2.mem_mk_left _ _)
              (reflectedTreeLeft_inj.mp h ▸ Sym2.mem_mk_right _ _)
          · exact hMH_match ha₁ ha₂ ha_ne q₁ (Sym2.mem_mk_right _ _)
              (reflectedTreeLeft_inj.mp h ▸ Sym2.mem_mk_left _ _)
          · exact hMH_match ha₁ ha₂ ha_ne q₁ (Sym2.mem_mk_right _ _)
              (reflectedTreeLeft_inj.mp h ▸ Sym2.mem_mk_right _ _)
  refine ⟨M, hM_sub, hM_match, by rw [Finset.card_insert_of_notMem he'_not_ML, hML_card]; omega,
    ⟨e_tree, ?_, he_tree_in_Puv⟩⟩
  rw [Set.mem_iInter₂]
  intro e he
  rw [Finset.mem_insert] at he
  rcases he with rfl | he
  · exact he'_in_cycle
  · exact he_tree_in_ML_cycles e he (hML_sub he)

private lemma reflTree_intersect_edge {r : ℕ} (hr : 2 ≤ r)
    {T : SimpleGraph (ReflectedTreeVertex r)} (hTG : T ≤ reflectedTree r) (hT : T.IsTree) :
    ∃ (M : Finset (Sym2 (ReflectedTreeVertex r)))
      (hsub : ∀ {e}, e ∈ M → e ∈ (reflectedTree r).edgeSet \ T.edgeSet),
      IsEdgeMatching M ∧ M.card = r - 1 ∧
        ((⋂ e ∈ M, (fundamentalCycle hTG hT (hsub ‹_›)).edgeSet) ∩
          {e' | e' ∈ (hT.uniquePath (reflectedTreeRoot₁ r)
            (reflectedTreeRoot₂ r)).edges}).Nonempty := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  induction m with
  | zero => exact reflTree_base_case hTG hT
  | succ m ih =>
    rcases reflTree_path_uv_side hTG hT with hleft | hright
    · exact reflTree_step_left hTG hT hleft (fun hT'G hT' ↦ ih (by omega) hT'G hT')
    · let φ := reflectedTreeSwap (m + 1)
      let T' : SimpleGraph (ReflectedTreeVertex (m + 3)) := T.comap φ
      have hT'G : T' ≤ reflectedTree (m + 3) := fun a b hab ↦
        φ.map_rel_iff.mp (hTG hab)
      let φT : T' ≃g T :=
        { toEquiv := φ.toEquiv, map_rel_iff' := Iff.rfl }
      have hT' : T'.IsTree := φT.isTree_iff.mpr hT
      have hpath_map : (hT.uniquePath (reflectedTreeRoot₁ (m + 3))
          (reflectedTreeRoot₂ (m + 3))) =
          (hT'.uniquePath (reflectedTreeRoot₁ (m + 3))
            (reflectedTreeRoot₂ (m + 3))).map φT.toHom := by
        apply (hT.existsUnique_path _ _).unique (hT.uniquePath_isPath _ _)
        exact (hT'.uniquePath_isPath _ _).map φT.injective
      have hleft' : ∀ w ∈ (hT'.uniquePath (reflectedTreeRoot₁ (m + 3))
          (reflectedTreeRoot₂ (m + 3))).support,
          w = reflectedTreeRoot₁ (m + 3) ∨ w = reflectedTreeRoot₂ (m + 3) ∨
            w ∈ Set.range (reflectedTreeLeft (m := m + 1)) := by
        intro w hw
        have hφw_in : φ w ∈ (hT.uniquePath (reflectedTreeRoot₁ (m + 3))
            (reflectedTreeRoot₂ (m + 3))).support := by
          rw [hpath_map]
          erw [Walk.support_map]
          exact List.mem_map.mpr ⟨w, hw, rfl⟩
        rcases hright (φ w) hφw_in with h1 | h2 | ⟨x, hx⟩
        · left; exact φ.injective h1
        · right; left; exact φ.injective h2
        · right; right; refine ⟨x, φ.injective ?_⟩; exact hx
      obtain ⟨M', hM'_sub, hM'_match, hM'_card, e_mid, he_mid_cycles, he_mid_path⟩ :=
        reflTree_step_left hT'G hT' hleft' (fun hT''G hT'' ↦ ih (by omega) hT''G hT'')
      let fφ : Sym2 (ReflectedTreeVertex (m + 3)) → Sym2 (ReflectedTreeVertex (m + 3)) := Sym2.map φ
      have hfφ_inj : Function.Injective fφ := Sym2.map.injective φ.injective
      let M := M'.image fφ
      have hM_sub : ∀ {e}, e ∈ M → e ∈ (reflectedTree (m + 3)).edgeSet \ T.edgeSet := by
        intro e he
        rw [Finset.mem_image] at he
        obtain ⟨e₀, he₀, rfl⟩ := he
        have he₀' := hM'_sub he₀
        induction e₀ using Sym2.inductionOn with | _ a b =>
          simp only [fφ, Sym2.map_mk, mem_edgeSet, Set.mem_sdiff] at he₀' ⊢
          exact ⟨φ.map_rel_iff.mpr he₀'.1, he₀'.2⟩
      have hM_match : IsEdgeMatching M := by
        intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
        rw [Finset.mem_image] at he₁ he₂
        obtain ⟨a₁, ha₁, rfl⟩ := he₁
        obtain ⟨a₂, ha₂, rfl⟩ := he₂
        have ha_ne : a₁ ≠ a₂ := fun h ↦ hne (congrArg fφ h)
        induction a₁ using Sym2.inductionOn with | _ p₁ q₁ =>
          induction a₂ using Sym2.inductionOn with | _ p₂ q₂ =>
            simp only [fφ, Sym2.map_mk, Sym2.mem_iff] at hx₁ hx₂
            rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
            · exact hM'_match ha₁ ha₂ ha_ne p₁ (Sym2.mem_mk_left _ _)
                (φ.injective h ▸ Sym2.mem_mk_left _ _)
            · exact hM'_match ha₁ ha₂ ha_ne p₁ (Sym2.mem_mk_left _ _)
                (φ.injective h ▸ Sym2.mem_mk_right _ _)
            · exact hM'_match ha₁ ha₂ ha_ne q₁ (Sym2.mem_mk_right _ _)
                (φ.injective h ▸ Sym2.mem_mk_left _ _)
            · exact hM'_match ha₁ ha₂ ha_ne q₁ (Sym2.mem_mk_right _ _)
                (φ.injective h ▸ Sym2.mem_mk_right _ _)
      refine ⟨M, hM_sub, hM_match, by rw [Finset.card_image_of_injective _ hfφ_inj, hM'_card],
        ⟨fφ e_mid, ?_, ?_⟩⟩
      · rw [Set.mem_iInter₂]
        intro e he
        rw [Finset.mem_image] at he
        obtain ⟨e₀, he₀, rfl⟩ := he
        have he_c := Set.mem_iInter₂.mp he_mid_cycles e₀ he₀
        induction e₀ using Sym2.inductionOn with | _ a b =>
          simp only [fφ, Sym2.map_mk, mem_edgeSet_fundamentalCycle_mk_iff] at he_c ⊢
          rcases he_c with h_eq | hp
          · exact Or.inl (by rw [h_eq]; exact Sym2.map_mk _ _ _)
          · right
            have hup : hT.uniquePath (φ a) (φ b) = (hT'.uniquePath a b).map φT.toHom :=
              (hT.existsUnique_path _ _).unique (hT.uniquePath_isPath _ _)
                ((hT'.uniquePath_isPath a b).map φT.injective)
            rw [hup, Walk.edges_map]
            exact List.mem_map.mpr ⟨e_mid, hp, rfl⟩
      · rw [Set.mem_ofPred_eq, hpath_map]
        erw [Walk.edges_map]
        exact List.mem_map.mpr ⟨e_mid, he_mid_path, rfl⟩

/-- **Intersecting Fundamental Cycles**: for every `r ≥ 2` and
every spanning tree `T ≤ reflectedTree r`, there exists a matching `M` of size `r - 1` in
`(reflectedTree r).edgeSet \ T.edgeSet` whose fundamental cycles intersect the unique `T`-path
between the two root vertices of `reflectedTree r` in a common edge and therefore have nonempty
common vertex intersection. -/
theorem exists_matching_fundamentalCycle_inter_nonempty {r : ℕ} (hr : 2 ≤ r)
    {T : SimpleGraph (ReflectedTreeVertex r)} (hTG : T ≤ reflectedTree r) (hT : T.IsTree) :
    ∃ (M : Finset (Sym2 (ReflectedTreeVertex r)))
      (hsub : ∀ {e}, e ∈ M → e ∈ (reflectedTree r).edgeSet \ T.edgeSet),
      IsEdgeMatching M ∧ M.card = r - 1 ∧
        ((⋂ e, ⋂ (he : e ∈ M), (fundamentalCycle hTG hT (hsub he)).edgeSet) ∩
          {e' | e' ∈ (hT.uniquePath (reflectedTreeRoot₁ r)
            (reflectedTreeRoot₂ r)).edges}).Nonempty ∧
        (⋂ e, ⋂ (he : e ∈ M), (fundamentalCycle hTG hT (hsub he)).verts).Nonempty := by
  obtain ⟨M, hsub, hmatch, hcard, e_shared, he_cycles, he_path⟩ :=
    reflTree_intersect_edge hr hTG hT
  refine ⟨M, hsub, hmatch, hcard, ⟨e_shared, he_cycles, he_path⟩, ⟨e_shared.out.1, ?_⟩⟩
  rw [Set.mem_iInter₂]
  intro e heM
  have he_edge := Set.mem_iInter₂.mp he_cycles e heM
  have hadj : (fundamentalCycle hTG hT (hsub heM)).Adj e_shared.out.1 e_shared.out.2 := by
    rw [← Subgraph.mem_edgeSet, Sym2.mk_fst_out_snd_out]
    exact he_edge
  exact hadj.fst_mem

end ReflTreeIntersect

end Papers.arxiv_2302_12106

end
