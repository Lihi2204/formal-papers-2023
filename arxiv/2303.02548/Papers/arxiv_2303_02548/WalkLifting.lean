module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Carlos
   Vilchis-Alfaro, "Dynamic cycles in edge-colored multigraphs", arXiv:2303.02548,
   https://arxiv.org/abs/2303.02548, DOI: https://doi.org/10.1007/s00373-024-02868-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02548.Basic

import PaperLib.Combinatorics.SimpleGraph.Eulerian
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition

/-!
# Dynamic Walk Lifting, Long Cycles, and Dynamic Euler Trails

Walk-lifting from `adjDynamicGraph G H c` and `dynamicGraph G H c` to `H`-walks, `H`-paths,
`H`-cycles, and `≤ 1`-change dynamic `H`-walks and dynamic `H`-cycles in `G`, together with
minimum-degree dynamic cycles, spanning dynamic `H`-cycles in dynamic-complete multigraphs,
long `H`-paths or `H`-cycles under `3`-partite auxiliary graphs, and spanning closed dynamic
`H`-trails of Eulerian type.

## Main declarations

* `exists_hWalk_of_walk_with_first_adj`, `exists_hWalk_of_walk_adjDynamic`,
  `exists_hPath_of_path_with_first_adj`, `exists_closedDynamicHWalk_of_walk_adjDynamic`:
  core walk-lifting API from `adjDynamicGraph G H c` to `G`.
* `proposition_walk_adjDynamic`, `proposition_walk_loopless_completeMultipartite`:
  lifting walks and closing walks with at most one parallel-edge change.
* `exists_dynamicHCycle_of_path_adjDynamic`, `corollary_tray_ciclo_adjDynamic`,
  `corollary_tray_ciclo_loopless_completeMultipartite`:
  lifting paths to `H`-paths and closing cycles to `≤ 1`-change dynamic `H`-cycles.
* `dynamicCycle_of_minDegree_adjDynamic`,
  `dynamicCycle_of_minDegree_loopless_completeMultipartite`,
  `hamiltonianDynamicCycle_of_complete_adjDynamic`,
  `hamiltonianDynamicCycle_of_complete_loopless_completeMultipartite`:
  long dynamic `H`-cycles from minimum dynamic degree and spanning dynamic `H`-cycles.
* `longHPath_or_hCycle_of_kPartite_ge_three_adjDynamic`,
  `longHPath_or_hCycle_of_kPartite_ge_three_loopless_completeMultipartite`:
  `H`-paths of length at least `min (2 * d) |V(G)|` or `H`-cycles of length at least `d + 1`
  when every auxiliary graph is complete `k`-partite (`3 ≤ k`).
* `spanningClosedDynamicHTrail_of_euler_adjDynamic`,
  `spanningClosedDynamicHTrail_of_euler_loopless_completeMultipartite`:
  spanning closed dynamic `H`-trails with at most one change in connected even-dynamic-degree
  multigraphs.

## Source correspondence

Corresponds to Section 3 of `main.tex`: Proposition 3 (`main.tex:190-192`), Corollary 4
(`main.tex:207-209`), Theorem 5 (`main.tex:212-214`), Corollary 6 (`main.tex:227-229`), Theorem 7
(`main.tex:231-233`), and Theorem 8 (`main.tex:272-274`).

## Formalization Notes

See `README.md#formalization-notes` for the distinction between `IsDynamicEdgeSet` and the
repaired `IsAdjDynamicEdgeSet` predicate outside loopless complete multipartite color graphs `H`.
-/

public section

open Set
open scoped Graph

namespace Papers.arxiv_2303_02548

section WalkLiftingAPI

private lemma head?_edgesAttach_cons {V E : Type*} {G : Graph V E} {u w v : V}
    (e : E) (h : G.IsLink e u w) (p : G.Walk w v) :
    (Graph.Walk.cons e h p).edgesAttach.head? = some ⟨e, h.edge_mem⟩ := by
  simp [Graph.Walk.edgesAttach_cons]

private lemma edgesAttach_ne_nil_of_pos {V E : Type*} {G : Graph V E}
    {u v : V} {p : G.Walk u v} (hp : 0 < p.length) : p.edgesAttach ≠ [] := by
  cases p with
  | nil => simp at hp
  | cons _ _ _ => simp [Graph.Walk.edgesAttach_cons]

private lemma getLast?_edgesAttach_of_pos {V E : Type*} {G : Graph V E} :
    ∀ {u v : V} (p : G.Walk u v), 0 < p.length →
      ∃ e : E(G), p.edgesAttach.getLast? = some e ∧ G.Inc e.1 v
  | u, _, .nil, hp => by simp at hp
  | u, v, .cons e h .nil, _ =>
    ⟨⟨e, h.edge_mem⟩, by simp [Graph.Walk.edgesAttach_cons], h.inc_right⟩
  | u, v, .cons e h (.cons e' h' p'), _ => by
    obtain ⟨el, hlast, hinc⟩ := getLast?_edgesAttach_of_pos (.cons e' h' p') (by simp)
    refine ⟨el, ?_, hinc⟩
    rw [Graph.Walk.edgesAttach_cons, List.getLast?_cons, hlast]; rfl

private lemma head?_edgesAttach_of_pos {V E : Type*} {G : Graph V E} :
    ∀ {u v : V} (p : G.Walk u v), 0 < p.length →
      ∃ e : E(G), p.edgesAttach.head? = some e ∧ G.Inc e.1 u
  | u, _, .nil, hp => by simp at hp
  | u, v, .cons e h p, _ => ⟨⟨e, h.edge_mem⟩, by simp [Graph.Walk.edgesAttach_cons], h.inc_left⟩

private lemma firstEdge?_ofWalk {V E : Type*} {G : Graph V E} :
    ∀ {u v : V} (p : G.Walk u v), (DynamicWalk.ofWalk p).firstEdge? = p.edgesAttach.head?
  | _, _, .nil => by change (DynamicWalk.nil : DynamicWalk G _ _).firstEdge? = _; simp
  | _, _, .cons e h p => by
    change (DynamicWalk.cons [e] (List.cons_ne_nil _ _) _ (DynamicWalk.ofWalk p)).firstEdge? = _
    rw [DynamicWalk.firstEdge?_cons_eq, Graph.Walk.edgesAttach_cons, List.head?_cons]; rfl

private lemma lastEdge?_ofWalk {V E : Type*} {G : Graph V E} :
    ∀ {u v : V} (p : G.Walk u v), (DynamicWalk.ofWalk p).lastEdge? = p.edgesAttach.getLast?
  | _, _, .nil => by change (DynamicWalk.nil : DynamicWalk G _ _).lastEdge? = _; simp
  | _, _, .cons e h .nil => by
    change (DynamicWalk.cons [e] (List.cons_ne_nil _ _) _ .nil).lastEdge? = _
    rw [DynamicWalk.lastEdge?_cons_nil, Graph.Walk.edgesAttach_cons, Graph.Walk.edgesAttach_nil]
    simp
  | _, _, .cons e h (.cons e' h' p') => by
    have hne : ¬ (DynamicWalk.ofWalk (Graph.Walk.cons e' h' p')).Nil := by
      rw [DynamicWalk.ofWalk_nil_iff]; exact Graph.Walk.not_nil_cons
    change (DynamicWalk.cons [e] (List.cons_ne_nil _ _) _
      (DynamicWalk.ofWalk (.cons e' h' p'))).lastEdge? = _
    rw [DynamicWalk.lastEdge?_cons_of_not_nil _ _ hne]
    have h1 : (Graph.Walk.cons e h (Graph.Walk.cons e' h' p')).edgesAttach.getLast? =
        (Graph.Walk.cons e' h' p').edgesAttach.getLast? := by
      rw [Graph.Walk.edgesAttach_cons, List.getLast?_cons]
      cases hlast : (Graph.Walk.cons e' h' p').edgesAttach.getLast? with
      | none =>
        exact (edgesAttach_ne_nil_of_pos (by simp) (List.getLast?_eq_none_iff.mp hlast)).elim
      | some _ => rfl
    exact (lastEdge?_ofWalk (.cons e' h' p')).trans h1.symm

private lemma mem_edges_of_support_eq_map {V E : Type*} {G : Graph V E}
    {S : SimpleGraph V(G)} :
    ∀ {a b : V(G)} (R : S.Walk a b) {x y : V} (q : G.Walk x y),
      q.support = R.support.map Subtype.val →
      ∀ ⦃f : E⦄, f ∈ q.edges → ∀ ⦃x₁ y₁ : V(G)⦄, G.IsLink f x₁.1 y₁.1 → s(x₁, y₁) ∈ R.edges
  | a, _, .nil, x, y, q, hsupp, f, hf, x₁, y₁, _ => by
    have hlen : q.length + 1 = 1 := by simpa using congrArg List.length hsupp
    have hq0 : q.length = 0 := by omega
    cases q with
    | nil => simp at hf
    | cons _ _ _ => simp at hq0
  | a, b, @SimpleGraph.Walk.cons _ _ _ w _ hadj R', x, y, q, hsupp, f, hf, x₁, y₁, hlink => by
    cases q with
    | nil => simp at hf
    | @cons _ z _ e he q' =>
      simp only [Graph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons,
        List.cons.injEq] at hsupp
      obtain ⟨rfl, hsupp'⟩ := hsupp
      have hz : z = w.1 := by
        have hhead := congrArg List.head? hsupp'
        rw [← q'.cons_tail_support, List.head?_cons] at hhead
        cases R' with
        | nil => simpa using hhead
        | cons _ _ => simpa using hhead
      subst hz
      simp only [Graph.Walk.edges_cons, List.mem_cons] at hf
      rcases hf with rfl | hf'
      · have hmem : s(x₁, y₁) = s(a, w) := by
          rcases hlink.eq_and_eq_or_eq_and_eq he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Subtype.ext h1, Subtype.ext h2]
          · rw [Sym2.eq_swap, Subtype.ext h1, Subtype.ext h2]
        rw [hmem]; simp
      · exact List.mem_cons_of_mem _ (mem_edges_of_support_eq_map R' q' hsupp' hf' hlink)

private lemma isTrail_of_support_eq_map_aux {V E : Type*} {G : Graph V E}
    {S : SimpleGraph V(G)} :
    ∀ {u v : V(G)} (T : S.Walk u v) {x y : V} (p : G.Walk x y),
      p.support = T.support.map Subtype.val → T.IsTrail → p.IsTrail
  | u, _, .nil, x, y, p, hsupp, _ => by
    have hlen : p.length + 1 = 1 := by simpa using congrArg List.length hsupp
    cases p with
    | nil => simp
    | cons _ _ _ => simp at hlen
  | u, v, @SimpleGraph.Walk.cons _ _ _ w _ hadj T', x, y, p, hsupp, hT => by
    cases p with
    | nil =>
      simp only [Graph.Walk.support_nil, SimpleGraph.Walk.support_cons, List.map_cons,
        List.cons.injEq] at hsupp
      have hl := congrArg List.length hsupp.2
      simp only [List.length_nil, List.length_map, SimpleGraph.Walk.length_support] at hl
      omega
    | @cons _ z _ e he p' =>
      simp only [Graph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons,
        List.cons.injEq] at hsupp
      obtain ⟨rfl, hsupp'⟩ := hsupp
      have hz : z = w.1 := by
        have hhead := congrArg List.head? hsupp'
        rw [← p'.cons_tail_support, List.head?_cons] at hhead
        cases T' with
        | nil => simpa using hhead
        | cons _ _ => simpa using hhead
      subst hz
      rw [SimpleGraph.Walk.isTrail_cons] at hT; rw [Graph.Walk.isTrail_cons]
      refine ⟨isTrail_of_support_eq_map_aux T' p' hsupp' hT.1, fun hep' ↦ ?_⟩
      exact hT.2 (mem_edges_of_support_eq_map T' p' hsupp' hep' he)

/-- If a multigraph walk `p` lifts the vertex sequence of a simple-graph trail `T` on `V(G)`, then
`p` is a multigraph trail. -/
theorem isTrail_of_support_eq_map {V E : Type*} {G : Graph V E} {S : SimpleGraph V(G)}
    {u v : V(G)} {T : S.Walk u v} {p : G.Walk u.1 v.1}
    (hsupp : p.support = T.support.map Subtype.val) (hT : T.IsTrail) : p.IsTrail :=
  isTrail_of_support_eq_map_aux T p hsupp hT

/-- If a multigraph walk `p` lifts the vertex sequence of a simple-graph path `T` on `V(G)`, then
`p` is a multigraph path. -/
theorem isPath_of_support_eq_map {V E : Type*} {G : Graph V E} {S : SimpleGraph V(G)}
    {u v : V(G)} {T : S.Walk u v} {p : G.Walk u.1 v.1}
    (hsupp : p.support = T.support.map Subtype.val) (hT : T.IsPath) : p.IsPath :=
  (Graph.Walk.isPath_def p).mpr (hsupp ▸ hT.support_nodup.map Subtype.val_injective)

/-- Lift any walk `T` in `adjDynamicGraph G H c` starting at `u` to an `H`-walk `p` in `G` with the
same vertex sequence whose first edge (if any) is `H`-adjacent to a prescribed incoming edge `e_in`
incident to `u`. -/
theorem exists_hWalk_of_walk_with_first_adj {V E C : Type*} (G : Graph V E)
    (H : LoopedGraph C) (c : E(G) → C)
    (hpart : ∀ w ∈ V(G), (auxGraph G H c w).IsCompleteMultipartite)
    {u v : V(G)} (T : (adjDynamicGraph G H c).Walk u v)
    (e_in : E(G)) (he_in : G.Inc e_in.1 u.1) :
    ∃ p : G.Walk u.1 v.1,
      p.support = T.support.map Subtype.val ∧
      isHWalk p H c ∧
      (∀ f ∈ p.edgesAttach.head?, H.Adj (c e_in) (c f)) ∧
      (∀ e ∈ p.edges, ∃ a b : V(G), G.IsLink e a.1 b.1 ∧ s(a, b) ∈ T.edges) := by
  induction T generalizing e_in with
  | nil => exact ⟨.nil, by simp, isHWalk_nil H c, by simp, by simp⟩
  | @cons u w v hadj T' ih =>
    have hdyn : IsAdjDynamicEdgeSet G H c u.1 w.1 := ((adjDynamicGraph_adj G H c u w).mp hadj).2
    obtain ⟨e₀, he₀_link, _, he₀_adj⟩ :=
      exists_adj_edge_of_isAdjDynamicEdgeSet (hpart u.1 u.2) hdyn e_in he_in
    obtain ⟨p', hp'_supp, hp'_hwalk, hp'_head, hp'_edges⟩ := ih e₀ he₀_link.inc_right
    refine ⟨.cons e₀.1 he₀_link p', ?_, ?_, ?_, ?_⟩
    · simp [hp'_supp]
    · rw [isHWalk_cons]; exact ⟨fun f hf ↦ by simpa using hp'_head f hf, hp'_hwalk⟩
    · intro f hf
      rw [head?_edgesAttach_cons, Option.mem_def, Option.some.injEq] at hf
      subst hf; simpa using he₀_adj
    · intro e he
      simp only [Graph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exact ⟨u, w, he₀_link, by simp⟩
      · obtain ⟨a, b, hab, hmem⟩ := hp'_edges e he'; exact ⟨a, b, hab, List.mem_cons_of_mem _ hmem⟩

/-- Lift any walk `T` in `adjDynamicGraph G H c` to an `H`-walk `p` in `G` with the same vertex
sequence. -/
theorem exists_hWalk_of_walk_adjDynamic {V E C : Type*} (G : Graph V E)
    (H : LoopedGraph C) (c : E(G) → C)
    (hpart : ∀ w ∈ V(G), (auxGraph G H c w).IsCompleteMultipartite)
    {u v : V(G)} (T : (adjDynamicGraph G H c).Walk u v) :
    ∃ p : G.Walk u.1 v.1,
      p.support = T.support.map Subtype.val ∧
      isHWalk p H c ∧
      (∀ e ∈ p.edges, ∃ a b : V(G), G.IsLink e a.1 b.1 ∧ s(a, b) ∈ T.edges) := by
  cases T with
  | nil => exact ⟨.nil, by simp, isHWalk_nil H c, by simp⟩
  | @cons u w v hadj T' =>
    have hdyn : IsAdjDynamicEdgeSet G H c u.1 w.1 := ((adjDynamicGraph_adj G H c u w).mp hadj).2
    obtain ⟨e₀, _, _, he₀_link, _, _⟩ := hdyn
    obtain ⟨p', hp'_supp, hp'_hwalk, hp'_head, hp'_edges⟩ :=
      exists_hWalk_of_walk_with_first_adj G H c hpart T' e₀ he₀_link.inc_right
    refine ⟨.cons e₀.1 he₀_link p', ?_, ?_, ?_⟩
    · simp [hp'_supp]
    · rw [isHWalk_cons]; exact ⟨fun f hf ↦ by simpa using hp'_head f hf, hp'_hwalk⟩
    · intro e he
      simp only [Graph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exact ⟨u, w, he₀_link, by simp⟩
      · obtain ⟨a, b, hab, hmem⟩ := hp'_edges e he'; exact ⟨a, b, hab, List.mem_cons_of_mem _ hmem⟩

/-- Lift any path `T` in `adjDynamicGraph G H c` starting at `u` to an `H`-path `p` in `G` with
the same vertex sequence whose first edge (if any) is `H`-adjacent to a prescribed incoming edge
`e_in` incident to `u`. -/
theorem exists_hPath_of_path_with_first_adj {V E C : Type*} (G : Graph V E)
    (H : LoopedGraph C) (c : E(G) → C)
    (hpart : ∀ w ∈ V(G), (auxGraph G H c w).IsCompleteMultipartite)
    {u v : V(G)} {T : (adjDynamicGraph G H c).Walk u v} (hT : T.IsPath)
    (e_in : E(G)) (he_in : G.Inc e_in.1 u.1) :
    ∃ p : G.Walk u.1 v.1,
      p.support = T.support.map Subtype.val ∧
      isHPath p H c ∧
      (∀ f ∈ p.edgesAttach.head?, H.Adj (c e_in) (c f)) ∧
      (∀ e ∈ p.edges, ∃ a b : V(G), G.IsLink e a.1 b.1 ∧ s(a, b) ∈ T.edges) := by
  obtain ⟨p, hsupp, hhwalk, hhead, hedges⟩ :=
    exists_hWalk_of_walk_with_first_adj G H c hpart T e_in he_in
  exact ⟨p, hsupp, ⟨isPath_of_support_eq_map hsupp hT, hhwalk⟩, hhead, hedges⟩

private lemma mapLe_adjDynamicGraph_of_loopless_completeMultipartite {V E C : Type*}
    {G : Graph V E} (H : LoopedGraph C) (hloop : H.loopSet = ∅)
    (hcm : H.toSimpleGraph.IsCompleteMultipartite) (c : E(G) → C)
    {u v : V(G)} (T : (dynamicGraph G H c).Walk u v) :
    ∃ T' : (adjDynamicGraph G H c).Walk u v,
      T'.support = T.support ∧ T'.edges = T.edges ∧ T'.length = T.length := by
  have hle : dynamicGraph G H c ≤ adjDynamicGraph G H c :=
    (dynamicGraph_eq_adjDynamicGraph H hloop hcm c).le
  exact ⟨T.mapLe hle, T.support_mapLe_eq_support hle, T.edges_mapLe_eq_edges hle,
    T.length_mapLe hle⟩

private lemma not_mem_edges_of_isLink_of_notMem_edges {V E : Type*} {G : Graph V E}
    {S : SimpleGraph V(G)} {u v : V(G)} {T : S.Walk u v} {p : G.Walk u.1 v.1}
    (hp_edges : ∀ e ∈ p.edges, ∃ a b : V(G), G.IsLink e a.1 b.1 ∧ s(a, b) ∈ T.edges)
    (hnot : s(u, v) ∉ T.edges) {e : E} (he : G.IsLink e u.1 v.1) :
    e ∉ p.edges := by
  intro hep
  obtain ⟨a, b, hab, hmem⟩ := hp_edges e hep
  have hsym : s(a, b) = s(u, v) := by
    rcases hab.eq_and_eq_or_eq_and_eq he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Subtype.ext h1, Subtype.ext h2]
    · rw [Sym2.eq_swap, Subtype.ext h1, Subtype.ext h2]
  exact hnot (hsym ▸ hmem)

private lemma nodup_tail_map_append_of_isPath {V E : Type*} {G : Graph V E}
    {S : SimpleGraph V(G)} {u v : V(G)} {T : S.Walk u v} (hT : T.IsPath) :
    ((T.support ++ [u]).map Subtype.val).tail.Nodup := by
  have hT_nd := hT.support_nodup
  rw [← T.cons_tail_support, List.nodup_cons] at hT_nd
  have htail_nd : (T.support.tail ++ [u]).Nodup :=
    List.Nodup.append hT_nd.2 (List.nodup_singleton _) (by simpa using hT_nd.1)
  have hmap : ((T.support ++ [u]).map Subtype.val).tail =
      (T.support.tail ++ [u]).map Subtype.val := by
    conv_lhs => rw [← T.cons_tail_support, List.cons_append, List.map_cons, List.tail_cons]
  rw [hmap]
  exact htail_nd.map Subtype.val_injective

private lemma exists_closedHWalk_or_oneChange_of_walk_adjDynamic {V E C : Type*}
    (G : Graph V E) [G.Loopless] (H : LoopedGraph C) (c : E(G) → C)
    (hpart : ∀ w ∈ V(G), (auxGraph G H c w).IsCompleteMultipartite)
    {u v : V(G)} (T : (adjDynamicGraph G H c).Walk u v) :
    ∃ p : G.Walk u.1 v.1,
      p.support = T.support.map Subtype.val ∧
      isHWalk p H c ∧
      (∀ e ∈ p.edges, ∃ a b : V(G), G.IsLink e a.1 b.1 ∧ s(a, b) ∈ T.edges) ∧
      (IsAdjDynamicEdgeSet G H c u.1 v.1 →
        (∃ (e_n : E) (he_n : G.IsLink e_n v.1 u.1),
          let C := p.append he_n.toWalk
          isClosedHWalk C H c ∧ C.length = T.length + 1 ∧
          C.support = (T.support ++ [u]).map Subtype.val ∧
          (T.IsTrail ∧ s(u, v) ∉ T.edges → C.IsTrail) ∧
          (T.IsPath → isHCycle C H c)) ∨
        (∃ (e_n e_n' : E) (_hne : e_n ≠ e_n')
          (hlink : ∀ e ∈ [e_n, e_n'], G.IsLink e v.1 u.1),
          let W : DynamicWalk G u.1 u.1 :=
            (DynamicWalk.ofWalk p).append (.cons [e_n, e_n'] (List.cons_ne_nil _ _) hlink .nil)
          W.IsClosedDynamicHWalk H c ∧ W.changes = 1 ∧ W.length = T.length + 1 ∧
          W.support = (T.support ++ [u]).map Subtype.val ∧
          (T.IsTrail ∧ s(u, v) ∉ T.edges → W.IsDynamicHTrail H c) ∧
          (T.IsPath → W.IsDynamicHCycle H c))) := by
  by_cases hlen1 : T.length = 1
  · obtain ⟨w, hadj, T', rfl⟩ :
        ∃ (w : V(G)) (hadj : (adjDynamicGraph G H c).Adj u w)
          (T' : (adjDynamicGraph G H c).Walk w v),
          SimpleGraph.Walk.cons hadj T' = T := by
      cases T with
      | nil => simp at hlen1
      | cons hadj T' => exact ⟨_, hadj, T', rfl⟩
    have hT'_0 : T'.length = 0 := by rw [SimpleGraph.Walk.length_cons] at hlen1; omega
    obtain rfl : w = v := SimpleGraph.Walk.eq_of_length_eq_zero hT'_0
    obtain rfl : T' = .nil :=
      SimpleGraph.Walk.eq_nil_iff_nil.mpr (SimpleGraph.Walk.length_eq_zero_iff.mp hT'_0)
    have hadj_dyn : IsAdjDynamicEdgeSet G H c u.1 w.1 :=
      ((adjDynamicGraph_adj G H c u w).mp hadj).2
    have huv_ne : u ≠ w := ((adjDynamicGraph_adj G H c u w).mp hadj).1
    obtain ⟨e₀, e₁, he₀₁_ne, he₀, he₁, hadj₀₁⟩ := hadj_dyn
    let p : G.Walk u.1 w.1 := he₀.toWalk
    have hp_supp : p.support =
        (SimpleGraph.Walk.cons hadj (.nil : (adjDynamicGraph G H c).Walk w w)).support.map
          Subtype.val := by
      simp [p, Graph.IsLink.support_toWalk]
    have hp_hwalk : isHWalk p H c := by simp [p, Graph.IsLink.toWalk_eq_cons, isHWalk_cons]
    have hp_edges : ∀ e ∈ p.edges, ∃ a b : V(G), G.IsLink e a.1 b.1 ∧
        s(a, b) ∈ (SimpleGraph.Walk.cons hadj (.nil : (adjDynamicGraph G H c).Walk w w)).edges := by
      intro e he
      simp only [p, Graph.IsLink.edges_toWalk, List.mem_singleton] at he
      subst he; exact ⟨u, w, he₀, by simp⟩
    refine ⟨p, hp_supp, hp_hwalk, hp_edges, fun _ ↦ .inl ⟨e₁.1, he₁.symm, ?_⟩⟩
    let C : G.Walk u.1 u.1 := p.append he₁.symm.toWalk
    have hC_eq : C = .cons e₀.1 he₀ (.cons e₁.1 he₁.symm .nil) := by
      simp [C, p, Graph.IsLink.toWalk_eq_cons, Graph.Walk.cons_append]
    have hC_ne : C ≠ .nil := by rw [hC_eq]; simp
    have hC_nd_edges : C.edges.Nodup := by rw [hC_eq]; simp [Subtype.val_injective.ne he₀₁_ne]
    have hC_nd_tail : C.support.tail.Nodup := by
      rw [hC_eq]; simp [Subtype.val_injective.ne huv_ne.symm]
    have hC_hwalk : isHWalk C H c := by rw [hC_eq]; simp [isHWalk_cons, hadj₀₁]
    have hC_closed : isClosedHWalk C H c := by
      refine ⟨hC_ne, hC_hwalk, fun a ha b hb ↦ ?_⟩
      rw [hC_eq, Graph.Walk.edgesAttach_cons, Graph.Walk.edgesAttach_cons,
        Graph.Walk.edgesAttach_nil] at ha hb
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, List.head?_cons,
        Option.mem_def, Option.some.injEq] at ha hb
      subst ha hb; exact H.adj_symm (by simpa using hadj₀₁)
    refine ⟨hC_closed, by simp [p, Graph.IsLink.length_toWalk],
      by simp [p, Graph.Walk.support_append, Graph.IsLink.support_toWalk],
      fun _ ↦ (Graph.Walk.isTrail_def C).mpr hC_nd_edges,
      fun _ ↦ ⟨(Graph.Walk.isCycle_def C).mpr ⟨hC_ne, hC_nd_edges, hC_nd_tail⟩, hC_closed⟩⟩
  · obtain ⟨p, hp_supp, hp_hwalk, hp_edges⟩ :=
      exists_hWalk_of_walk_adjDynamic G H c hpart T
    refine ⟨p, hp_supp, hp_hwalk, hp_edges, fun huv ↦ ?_⟩
    have huv_ne : u ≠ v := fun h ↦
      isAdjDynamicEdgeSet_not_self H c u.1 (congrArg Subtype.val h ▸ huv)
    have hT_pos : 0 < T.length := by
      rw [← SimpleGraph.Walk.not_nil_iff_lt_length]; exact SimpleGraph.Walk.not_nil_of_ne huv_ne
    have hT_ge2 : 2 ≤ T.length := by omega
    have hp_len : p.length = T.length := by
      have hl := congrArg List.length hp_supp
      simp only [Graph.Walk.length_support, List.length_map,
        SimpleGraph.Walk.length_support] at hl
      omega
    have hp_pos : 0 < p.length := by omega
    obtain ⟨e_first, he_first, hinc_first⟩ := head?_edgesAttach_of_pos p hp_pos
    obtain ⟨e_last, he_last, hinc_last⟩ := getLast?_edgesAttach_of_pos p hp_pos
    obtain ⟨e_n, he_n_link, -, he_n_adj⟩ :=
      exists_adj_edge_of_isAdjDynamicEdgeSet (hpart v.1 v.2) huv.symm e_last hinc_last
    obtain ⟨e_n1, he_n1_link, he_n_n1_ne, he_n_n1_adj⟩ :=
      exists_adj_edge_of_isAdjDynamicEdgeSet (hpart u.1 u.2) huv e_n he_n_link.inc_right
    have haux_n1 : (auxGraph G H c u.1).Adj ⟨e_n, he_n_link.inc_right⟩
        ⟨e_n1, he_n1_link.inc_left⟩ :=
      ⟨fun h ↦ he_n_n1_ne (congrArg Subtype.val h), he_n_n1_adj⟩
    rcases isCompleteMultipartite_adj_or_adj (hpart u.1 u.2) haux_n1
        ⟨e_first, hinc_first⟩ with hfirst_n | hfirst_n1
    · left
      have he_n_first_adj : H.Adj (c e_n) (c e_first) := H.adj_symm hfirst_n.2
      let q : G.Walk v.1 u.1 := he_n_link.toWalk
      let C : G.Walk u.1 u.1 := p.append q
      have hC_ne : C ≠ .nil := fun h ↦ by
        have hl := congrArg Graph.Walk.length h
        simp [C, q, Graph.IsLink.length_toWalk, hp_len] at hl
      have hatt : C.edgesAttach = p.edgesAttach ++ [⟨e_n.1, he_n_link.edge_mem⟩] := by
        apply List.map_injective_iff.mpr Subtype.val_injective
        simp [C, q, Graph.Walk.edges_append, Graph.IsLink.edges_toWalk]
      have hC_last : C.edgesAttach.getLast? = some e_n := by
        rw [hatt, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp
      have hC_head : C.edgesAttach.head? = some e_first := by
        rw [hatt, List.head?_append_of_ne_nil _ (edgesAttach_ne_nil_of_pos hp_pos)]; exact he_first
      have hC_hwalk : isHWalk C H c := by
        rw [isHWalk_append]
        refine ⟨hp_hwalk, by simp [q, Graph.IsLink.toWalk_eq_cons, isHWalk_cons],
          fun a ha b hb ↦ ?_⟩
        rw [he_last, Option.mem_def, Option.some.injEq] at ha
        dsimp only [q] at hb
        rw [Graph.IsLink.toWalk_eq_cons, Graph.Walk.edgesAttach_cons, Graph.Walk.edgesAttach_nil,
          List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        have hb' : e_n = b := by simpa using hb
        exact hb' ▸ ha ▸ he_n_adj
      have hC_closed : isClosedHWalk C H c := by
        refine ⟨hC_ne, hC_hwalk, fun a ha b hb ↦ ?_⟩
        rw [hC_last, Option.mem_def, Option.some.injEq] at ha
        rw [hC_head, Option.mem_def, Option.some.injEq] at hb
        subst ha hb; exact he_n_first_adj
      have hC_supp : C.support = (T.support ++ [u]).map Subtype.val := by
        simp [C, q, Graph.Walk.support_append, Graph.IsLink.support_toWalk, hp_supp,
          List.map_append]
      have hC_trail : T.IsTrail ∧ s(u, v) ∉ T.edges → C.IsTrail := by
        rintro ⟨hT_tr, hnot⟩
        have hp_tr : p.IsTrail := isTrail_of_support_eq_map hp_supp hT_tr
        have he_n_not : e_n.1 ∉ p.edges :=
          not_mem_edges_of_isLink_of_notMem_edges hp_edges hnot he_n_link.symm
        dsimp only [C]; rw [Graph.Walk.isTrail_def, Graph.Walk.edges_append]
        simp only [q, Graph.IsLink.edges_toWalk]
        exact List.Nodup.append ((Graph.Walk.isTrail_def p).mp hp_tr) (List.nodup_singleton _)
          (by simpa using he_n_not)
      have hC_cyc : T.IsPath → isHCycle C H c := by
        intro hT_path
        have hnot : s(u, v) ∉ T.edges := fun hmem ↦ by
          have := hT_path.length_eq_one_of_mem_edges hmem; omega
        have htr := hC_trail ⟨hT_path.isTrail, hnot⟩
        have htail_nd : C.support.tail.Nodup := by
          rw [hC_supp]; exact nodup_tail_map_append_of_isPath hT_path
        exact ⟨(Graph.Walk.isCycle_def C).mpr ⟨hC_ne, (Graph.Walk.isTrail_def C).mp htr, htail_nd⟩,
          hC_closed⟩
      exact ⟨e_n.1, he_n_link, hC_closed, by simp [Graph.IsLink.length_toWalk, hp_len],
        hC_supp, hC_trail, hC_cyc⟩
    · right
      have he_n1_first_adj : H.Adj (c e_n1) (c e_first) := H.adj_symm hfirst_n1.2
      have hes_link : ∀ e ∈ [e_n.1, e_n1.1], G.IsLink e v.1 u.1 := fun e he ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> [exact he_n_link; exact he_n1_link.symm]
      let tailW : DynamicWalk G v.1 u.1 :=
        .cons [e_n.1, e_n1.1] (List.cons_ne_nil _ _) hes_link .nil
      let W : DynamicWalk G u.1 u.1 := (DynamicWalk.ofWalk p).append tailW
      have hW_ne : W ≠ .nil := fun h ↦ by
        have hl := congrArg DynamicWalk.length h; simp [W, tailW, hp_len] at hl
      have hW_supp : W.support = (T.support ++ [u]).map Subtype.val := by
        simp [W, tailW, hp_supp, List.map_append]
      have hW_head : W.firstEdge? = some e_first := by
        rw [DynamicWalk.firstEdge?_append, firstEdge?_ofWalk, he_first]; rfl
      have hW_last : W.lastEdge? = some e_n1 := by
        rw [DynamicWalk.lastEdge?_append]; dsimp only [tailW]
        rw [DynamicWalk.lastEdge?_cons_nil]; simp
      have hW_hwalk : W.IsDynamicHWalk H c := by
        rw [DynamicWalk.isDynamicHWalk_append]
        refine ⟨(isDynamicHWalk_ofWalk_iff p H c).mpr hp_hwalk, by simp [tailW], fun a ha b hb ↦ ?_⟩
        rw [lastEdge?_ofWalk, he_last, Option.mem_def, Option.some.injEq] at ha
        have hb' : e_n = b := by simpa [tailW, DynamicWalk.firstEdge?_cons_eq] using hb
        exact hb' ▸ ha ▸ he_n_adj
      have hW_closed : W.IsClosedDynamicHWalk H c := by
        refine ⟨hW_ne, hW_hwalk, fun a ha b hb ↦ ?_⟩
        rw [hW_last, Option.mem_def, Option.some.injEq] at ha
        rw [hW_head, Option.mem_def, Option.some.injEq] at hb
        subst ha hb; exact he_n1_first_adj
      have hW_trail : T.IsTrail ∧ s(u, v) ∉ T.edges → W.IsDynamicHTrail H c := by
        rintro ⟨hT_tr, hnot⟩
        have hp_tr : p.IsTrail := isTrail_of_support_eq_map hp_supp hT_tr
        have he_n_not : e_n.1 ∉ p.edges :=
          not_mem_edges_of_isLink_of_notMem_edges hp_edges hnot he_n_link.symm
        have he_n1_not : e_n1.1 ∉ p.edges :=
          not_mem_edges_of_isLink_of_notMem_edges hp_edges hnot he_n1_link
        refine ⟨?_, hW_hwalk⟩
        rw [DynamicWalk.edges_append, DynamicWalk.edges_ofWalk]
        simp only [tailW, DynamicWalk.edges_cons, DynamicWalk.edges_nil, List.append_nil]
        refine List.Nodup.append ((Graph.Walk.isTrail_def p).mp hp_tr)
          (by simp [Subtype.val_injective.ne he_n_n1_ne]) fun x hx1 hx2 ↦ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
        rcases hx2 with rfl | rfl <;> [exact he_n_not hx1; exact he_n1_not hx1]
      have hW_cyc : T.IsPath → W.IsDynamicHCycle H c := by
        intro hT_path
        have hnot : s(u, v) ∉ T.edges := fun hmem ↦ by
          have := hT_path.length_eq_one_of_mem_edges hmem; omega
        have htr := hW_trail ⟨hT_path.isTrail, hnot⟩
        have htail_nd : W.support.tail.Nodup := by
          rw [hW_supp]; exact nodup_tail_map_append_of_isPath hT_path
        exact ⟨hW_closed, htr.1, htail_nd⟩
      exact ⟨e_n.1, e_n1.1, Subtype.val_injective.ne he_n_n1_ne, hes_link, hW_closed,
        by simp, by simp [hp_len], hW_supp, hW_trail, hW_cyc⟩

/-- Any walk `T` in `adjDynamicGraph G H c` whose endpoints form an adjacent-dynamic pair lifts to
a closed dynamic `H`-walk `W` with at most one parallel-edge change, preserving trails (when the
closing edge `s(u, v)` is unused by `T`) and cycles. -/
theorem exists_closedDynamicHWalk_of_walk_adjDynamic {V E C : Type*} (G : Graph V E) [G.Loopless]
    (H : LoopedGraph C) (c : E(G) → C)
    (hpart : ∀ w ∈ V(G), (auxGraph G H c w).IsCompleteMultipartite)
    {u v : V(G)} (T : (adjDynamicGraph G H c).Walk u v)
    (huv : IsAdjDynamicEdgeSet G H c u.1 v.1) :
    ∃ W : DynamicWalk G u.1 u.1,
      W.IsClosedDynamicHWalk H c ∧ W.changes ≤ 1 ∧ W.length = T.length + 1 ∧
      W.support = (T.support ++ [u]).map Subtype.val ∧
      (T.IsTrail ∧ s(u, v) ∉ T.edges → W.IsDynamicHTrail H c) ∧
      (T.IsPath → W.IsDynamicHCycle H c) := by
  obtain ⟨p, -, -, -, hclose⟩ := exists_closedHWalk_or_oneChange_of_walk_adjDynamic G H c hpart T
  rcases hclose huv with
    ⟨e_n, he_n, hC_closed, hC_len, hC_supp, hC_trail, hC_cyc⟩ |
    ⟨e_n, e_n', -, hlink, hW_closed, hW_ch, hW_len, hW_supp, hW_trail, hW_cyc⟩
  · have hdyn := isClosedHWalk_to_dynamic hC_closed
    refine ⟨DynamicWalk.ofWalk (p.append he_n.toWalk), hdyn.1, by omega, by simpa using hC_len,
      by simpa using hC_supp, fun htr ↦ (isHTrail_to_dynamic ⟨hC_trail htr, hC_closed.2.1⟩).1,
      fun hpath ↦ (isHCycle_to_dynamic (hC_cyc hpath)).1⟩
  · exact ⟨_, hW_closed, by omega, hW_len, hW_supp, hW_trail, hW_cyc⟩

end WalkLiftingAPI

section PropositionWalkAndCorollary

private lemma isCompleteMultipartite_of_forall_kPartite {V E C : Type*} {G : Graph V E}
    {H : LoopedGraph C} {c : E(G) → C}
    (hpart : ∀ w ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c w) k) :
    ∀ w ∈ V(G), (auxGraph G H c w).IsCompleteMultipartite := fun w hw ↦
  let ⟨_, _, hk⟩ := hpart w hw
  hk.isCompleteMultipartite

/-- **Walk-lifting proposition (Proposition 3, `main.tex:190-192`) under `IsAdjDynamicEdgeSet`**:
any walk `T` in `adjDynamicGraph G H c` lifts to an `H`-walk `p` in `G`; if its endpoints also
form an adjacent-dynamic pair, `p` extends along `E_{v, u}` either by one edge to a closed `H`-walk
or by two distinct parallel edges to a `1`-change closed dynamic `H`-walk. -/
theorem proposition_walk_adjDynamic {V E C : Type*} (G : Graph V E) [G.Loopless]
    (H : LoopedGraph C) (c : E(G) → C)
    (hpart : ∀ w ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c w) k)
    {u v : V(G)} (T : (adjDynamicGraph G H c).Walk u v) :
    ∃ p : G.Walk u.1 v.1,
      p.support = T.support.map Subtype.val ∧
      isHWalk p H c ∧
      (IsAdjDynamicEdgeSet G H c u.1 v.1 →
        (∃ (e_n : E) (he_n : G.IsLink e_n v.1 u.1),
          isClosedHWalk (p.append he_n.toWalk) H c ∧
          (p.append he_n.toWalk).length = T.length + 1 ∧
          (p.append he_n.toWalk).support = (T.support ++ [u]).map Subtype.val) ∨
        (∃ (e_n e_n' : E) (_hne : e_n ≠ e_n')
          (hlink : ∀ e ∈ [e_n, e_n'], G.IsLink e v.1 u.1),
          let W : DynamicWalk G u.1 u.1 :=
            (DynamicWalk.ofWalk p).append (.cons [e_n, e_n'] (List.cons_ne_nil _ _) hlink .nil)
          W.IsClosedDynamicHWalk H c ∧ W.changes = 1 ∧ W.length = T.length + 1 ∧
          W.support = (T.support ++ [u]).map Subtype.val)) := by
  have hcm := isCompleteMultipartite_of_forall_kPartite hpart
  obtain ⟨p, hsupp, hhwalk, -, hclose⟩ :=
    exists_closedHWalk_or_oneChange_of_walk_adjDynamic G H c hcm T
  refine ⟨p, hsupp, hhwalk, fun huv ↦ ?_⟩
  rcases hclose huv with
    ⟨e_n, he_n, hC_closed, hC_len, hC_supp, -⟩ |
    ⟨e_n, e_n', hne, hlink, hW_closed, hW_ch, hW_len, hW_supp, -⟩
  · exact .inl ⟨e_n, he_n, hC_closed, hC_len, hC_supp⟩
  · exact .inr ⟨e_n, e_n', hne, hlink, hW_closed, hW_ch, hW_len, hW_supp⟩

/-- **Verbatim walk-lifting proposition (Proposition 3, `main.tex:190-192`)** when `H` is loopless
and complete multipartite, phrased directly in terms of `dynamicGraph G H c` and
`IsDynamicEdgeSet`. -/
theorem proposition_walk_loopless_completeMultipartite {V E C : Type*} (G : Graph V E)
    [G.Loopless] (H : LoopedGraph C) (hloop : H.loopSet = ∅)
    (hcm : H.toSimpleGraph.IsCompleteMultipartite) (c : E(G) → C)
    (hpart : ∀ w ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c w) k)
    {u v : V(G)} (T : (dynamicGraph G H c).Walk u v) :
    ∃ p : G.Walk u.1 v.1,
      p.support = T.support.map Subtype.val ∧
      isHWalk p H c ∧
      (IsDynamicEdgeSet G H c u.1 v.1 →
        (∃ (e_n : E) (he_n : G.IsLink e_n v.1 u.1),
          isClosedHWalk (p.append he_n.toWalk) H c ∧
          (p.append he_n.toWalk).length = T.length + 1 ∧
          (p.append he_n.toWalk).support = (T.support ++ [u]).map Subtype.val) ∨
        (∃ (e_n e_n' : E) (_hne : e_n ≠ e_n')
          (hlink : ∀ e ∈ [e_n, e_n'], G.IsLink e v.1 u.1),
          let W : DynamicWalk G u.1 u.1 :=
            (DynamicWalk.ofWalk p).append (.cons [e_n, e_n'] (List.cons_ne_nil _ _) hlink .nil)
          W.IsClosedDynamicHWalk H c ∧ W.changes = 1 ∧ W.length = T.length + 1 ∧
          W.support = (T.support ++ [u]).map Subtype.val)) := by
  obtain ⟨T', hsupp, _, hlen⟩ :=
    mapLe_adjDynamicGraph_of_loopless_completeMultipartite H hloop hcm c T
  obtain ⟨p, hp_supp, hp_walk, hp_close⟩ := proposition_walk_adjDynamic G H c hpart T'
  refine ⟨p, hp_supp.trans (by rw [hsupp]), hp_walk, fun huv ↦ ?_⟩
  have huv' :=
    (isDynamicEdgeSet_iff_isAdjDynamicEdgeSet_of_loopless_completeMultipartite
      H hloop hcm c u.1 v.1).mp huv
  simpa [hlen, hsupp] using hp_close huv'

/-- Lift any path `T` in `adjDynamicGraph G H c` whose endpoints form an adjacent-dynamic pair
to a dynamic `H`-cycle `W` with at most one parallel-edge change. -/
theorem exists_dynamicHCycle_of_path_adjDynamic {V E C : Type*} (G : Graph V E) [G.Loopless]
    (H : LoopedGraph C) (c : E(G) → C)
    (hpart : ∀ w ∈ V(G), (auxGraph G H c w).IsCompleteMultipartite)
    {u v : V(G)} {T : (adjDynamicGraph G H c).Walk u v} (hT : T.IsPath)
    (huv : IsAdjDynamicEdgeSet G H c u.1 v.1) :
    ∃ W : DynamicWalk G u.1 u.1,
      W.IsDynamicHCycle H c ∧
      W.changes ≤ 1 ∧
      W.length = T.length + 1 ∧
      W.support = (T.support ++ [u]).map Subtype.val := by
  obtain ⟨W, _, hch, hlen, hsupp, _, hcyc⟩ :=
    exists_closedDynamicHWalk_of_walk_adjDynamic G H c hpart T huv
  exact ⟨W, hcyc hT, hch, hlen, hsupp⟩

/-- **Path-to-cycle lifting corollary (Corollary 4, `main.tex:207-209`) under
`IsAdjDynamicEdgeSet`**: any path `T` in `adjDynamicGraph G H c` lifts to an `H`-path `p` in `G`;
if its endpoints form an adjacent-dynamic pair, `p` extends along `E_{v, u}` either by one edge to
an `H`-cycle or by two distinct parallel edges to a `1`-change dynamic `H`-cycle. -/
theorem corollary_tray_ciclo_adjDynamic {V E C : Type*} (G : Graph V E) [G.Loopless]
    (H : LoopedGraph C) (c : E(G) → C)
    (hpart : ∀ w ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c w) k)
    {u v : V(G)} {T : (adjDynamicGraph G H c).Walk u v} (hT : T.IsPath) :
    ∃ p : G.Walk u.1 v.1,
      p.support = T.support.map Subtype.val ∧
      isHPath p H c ∧
      (IsAdjDynamicEdgeSet G H c u.1 v.1 →
        (∃ (e_n : E) (he_n : G.IsLink e_n v.1 u.1),
          isHCycle (p.append he_n.toWalk) H c ∧
          (p.append he_n.toWalk).length = T.length + 1 ∧
          (p.append he_n.toWalk).support = (T.support ++ [u]).map Subtype.val) ∨
        (∃ (e_n e_n' : E) (_hne : e_n ≠ e_n')
          (hlink : ∀ e ∈ [e_n, e_n'], G.IsLink e v.1 u.1),
          let W : DynamicWalk G u.1 u.1 :=
            (DynamicWalk.ofWalk p).append (.cons [e_n, e_n'] (List.cons_ne_nil _ _) hlink .nil)
          W.IsDynamicHCycle H c ∧ W.changes = 1 ∧ W.length = T.length + 1 ∧
          W.support = (T.support ++ [u]).map Subtype.val)) := by
  have hcm := isCompleteMultipartite_of_forall_kPartite hpart
  obtain ⟨p, hsupp, hhwalk, -, hclose⟩ :=
    exists_closedHWalk_or_oneChange_of_walk_adjDynamic G H c hcm T
  refine ⟨p, hsupp, ⟨isPath_of_support_eq_map hsupp hT, hhwalk⟩, fun huv ↦ ?_⟩
  rcases hclose huv with
    ⟨e_n, he_n, _, hC_len, hC_supp, _, hC_cyc⟩ |
    ⟨e_n, e_n', hne, hlink, _, hW_ch, hW_len, hW_supp, _, hW_cyc⟩
  · exact .inl ⟨e_n, he_n, hC_cyc hT, hC_len, hC_supp⟩
  · exact .inr ⟨e_n, e_n', hne, hlink, hW_cyc hT, hW_ch, hW_len, hW_supp⟩

/-- **Verbatim path-to-cycle lifting corollary (Corollary 4, `main.tex:207-209`)** when `H` is
loopless and complete multipartite, phrased directly in terms of `dynamicGraph G H c` and
`IsDynamicEdgeSet`. -/
theorem corollary_tray_ciclo_loopless_completeMultipartite {V E C : Type*} (G : Graph V E)
    [G.Loopless] (H : LoopedGraph C) (hloop : H.loopSet = ∅)
    (hcm : H.toSimpleGraph.IsCompleteMultipartite) (c : E(G) → C)
    (hpart : ∀ w ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c w) k)
    {u v : V(G)} {T : (dynamicGraph G H c).Walk u v} (hT : T.IsPath) :
    ∃ p : G.Walk u.1 v.1,
      p.support = T.support.map Subtype.val ∧
      isHPath p H c ∧
      (IsDynamicEdgeSet G H c u.1 v.1 →
        (∃ (e_n : E) (he_n : G.IsLink e_n v.1 u.1),
          isHCycle (p.append he_n.toWalk) H c ∧
          (p.append he_n.toWalk).length = T.length + 1 ∧
          (p.append he_n.toWalk).support = (T.support ++ [u]).map Subtype.val) ∨
        (∃ (e_n e_n' : E) (_hne : e_n ≠ e_n')
          (hlink : ∀ e ∈ [e_n, e_n'], G.IsLink e v.1 u.1),
          let W : DynamicWalk G u.1 u.1 :=
            (DynamicWalk.ofWalk p).append (.cons [e_n, e_n'] (List.cons_ne_nil _ _) hlink .nil)
          W.IsDynamicHCycle H c ∧ W.changes = 1 ∧ W.length = T.length + 1 ∧
          W.support = (T.support ++ [u]).map Subtype.val)) := by
  obtain ⟨T', hsupp, _, hlen⟩ :=
    mapLe_adjDynamicGraph_of_loopless_completeMultipartite H hloop hcm c T
  have hT' : T'.IsPath :=
    (SimpleGraph.Walk.isPath_def T').mpr (hsupp ▸ hT.support_nodup)
  obtain ⟨p, hp_supp, hp_path, hp_close⟩ := corollary_tray_ciclo_adjDynamic G H c hpart hT'
  refine ⟨p, hp_supp.trans (by rw [hsupp]), hp_path, fun huv ↦ ?_⟩
  have huv' :=
    (isDynamicEdgeSet_iff_isAdjDynamicEdgeSet_of_loopless_completeMultipartite
      H hloop hcm c u.1 v.1).mp huv
  simpa [hlen, hsupp] using hp_close huv'

end PropositionWalkAndCorollary

section DynamicCycleMinDegree

private lemma mem_support_of_adj_start_of_max_isPath {V : Type*} {S : SimpleGraph V}
    {u v : V} {T : S.Walk u v} (hT : T.IsPath)
    (hmax : ∀ (u' v' : V) (p' : S.Walk u' v'), p'.IsPath → p'.length ≤ T.length)
    {w : V} (hw : S.Adj u w) : w ∈ T.support := by
  by_contra hnot
  have hcons : (SimpleGraph.Walk.cons hw.symm T).IsPath :=
    (SimpleGraph.Walk.cons_isPath_iff hw.symm T).mpr ⟨hT, hnot⟩
  have hle := hmax w v (SimpleGraph.Walk.cons hw.symm T) hcons
  rw [SimpleGraph.Walk.length_cons] at hle
  omega

private lemma exists_adj_isPath_length_ge_of_minDegree {V : Type*} [Fintype V]
    (S : SimpleGraph V) [DecidableRel S.Adj] [Nonempty V] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ w : V, d ≤ S.degree w) :
    ∃ (u v : V) (T : S.Walk u v), T.IsPath ∧ d ≤ T.length ∧ S.Adj u v := by
  classical
  obtain ⟨u, v, P, hP, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length S
  let I : Finset ℕ := (Finset.Icc 1 P.length).filter (fun i ↦ S.Adj u (P.getVert i))
  have himg : S.neighborFinset u ⊆ I.image P.getVert := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hw_supp : w ∈ P.support := mem_support_of_adj_start_of_max_isPath hP hmax hw
    obtain ⟨i, hi_eq, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw_supp
    have hi_pos : 1 ≤ i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      rw [hi0, SimpleGraph.Walk.getVert_zero] at hi_eq
      exact hw.ne hi_eq
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi_pos, hi_le⟩,
      hi_eq.symm ▸ hw⟩, hi_eq⟩
  have hcard_le : d ≤ I.card := by
    calc
      d ≤ S.degree u := hdeg u
      _ = (S.neighborFinset u).card := (SimpleGraph.card_neighborFinset_eq_degree S u).symm
      _ ≤ (I.image P.getVert).card := Finset.card_le_card himg
      _ ≤ I.card := Finset.card_image_le
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
  let j : ℕ := I.max' hI_ne
  have hj_mem : j ∈ I := Finset.max'_mem I hI_ne
  have hj_Icc : j ∈ Finset.Icc 1 P.length := (Finset.mem_filter.mp hj_mem).1
  have hj_adj : S.Adj u (P.getVert j) := (Finset.mem_filter.mp hj_mem).2
  have hj_le : j ≤ P.length := (Finset.mem_Icc.mp hj_Icc).2
  have hj_ge_card : I.card ≤ j := by
    have hsub : I ⊆ Finset.Icc 1 j := fun i hi ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1,
        Finset.le_max' I i hi⟩
    calc
      I.card ≤ (Finset.Icc 1 j).card := Finset.card_le_card hsub
      _ = j := by simp
  let w : V := P.getVert j
  have hw_supp : w ∈ P.support := SimpleGraph.Walk.getVert_mem_support P j
  let T' : S.Walk u w := P.takeUntil w hw_supp
  have hT'_len : T'.length = j := by
    have h1 : T'.length ≤ P.length := P.length_takeUntil_le_length hw_supp
    exact hP.getVert_injOn (by simpa using h1) (by simpa using hj_le)
      (by simpa [T'] using P.getVert_length_takeUntil hw_supp)
  exact ⟨u, w, T', hP.takeUntil hw_supp, by omega, hj_adj⟩

private lemma exists_spanning_isPath_of_eq_top {V : Type*} [Fintype V]
    {S : SimpleGraph V} (htop : S = ⊤) (hn : 2 ≤ Fintype.card V) :
    ∃ (u v : V) (T : S.Walk u v), T.IsPath ∧ T.length = Fintype.card V - 1 ∧
      ∀ x : V, x ∈ T.support := by
  classical
  let n := Fintype.card V
  have hn_pos : 0 < n := by omega
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  have hadj : ∀ i : ℕ, (hi : i + 1 < n) →
      S.Adj (e ⟨i, by omega⟩) (e ⟨i + 1, hi⟩) := fun i hi ↦ by
    rw [htop, SimpleGraph.top_adj]
    intro heq
    have hinj := e.injective heq
    simp at hinj
  have build : ∀ m : ℕ, (hm : m < n) →
      ∃ p : S.Walk (e ⟨0, hn_pos⟩) (e ⟨m, hm⟩),
        p.IsPath ∧ p.length = m ∧
        (∀ k : ℕ, (hk : k ≤ m) → e ⟨k, by omega⟩ ∈ p.support) ∧
        (∀ x ∈ p.support, ∃ k : ℕ, k ≤ m ∧ ∃ hk : k < n, x = e ⟨k, hk⟩) := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine ⟨.nil, SimpleGraph.Walk.IsPath.nil, rfl, fun k hk ↦ ?_, fun x hx ↦ ?_⟩
      · obtain rfl : k = 0 := by omega
        simp
      · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        exact ⟨0, le_rfl, hn_pos, hx⟩
    | succ m ih =>
      intro hm
      obtain ⟨p, hp_path, hp_len, hp_mem, hp_sub⟩ := ih (by omega)
      have hnot : e ⟨m + 1, hm⟩ ∉ p.support := by
        intro hmem
        obtain ⟨k, hkm, hk_lt, heq⟩ := hp_sub _ hmem
        have hinj : (⟨m + 1, hm⟩ : Fin n) = ⟨k, hk_lt⟩ := e.injective heq
        simp only [Fin.mk.injEq] at hinj
        omega
      refine ⟨p.concat (hadj m hm), hp_path.concat hnot (hadj m hm), by simp [hp_len],
        fun k hk ↦ ?_, fun x hx ↦ ?_⟩
      · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
        rcases hk.lt_or_eq with hlt | rfl
        · exact .inl (hp_mem k (by omega))
        · exact .inr rfl
      · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · obtain ⟨k, hkm, hk_lt, heq⟩ := hp_sub x hx
          exact ⟨k, by omega, hk_lt, heq⟩
        · exact ⟨m + 1, le_rfl, hm, rfl⟩
  obtain ⟨T, hT_path, hT_len, hT_mem, -⟩ := build (n - 1) (by omega)
  refine ⟨e ⟨0, hn_pos⟩, e ⟨n - 1, by omega⟩, T, hT_path, hT_len, fun x ↦ ?_⟩
  let j : Fin n := e.symm x
  have hj : e j = x := e.apply_symm_apply x
  simpa [hj] using hT_mem j.1 (by omega)

/-- **Minimum dynamic degree theorem (Theorem 5, `main.tex:212-214`) under `IsAdjDynamicEdgeSet`**:
if `G` is finite, nonempty, `δ^*(G) ≥ d ≥ 2`, and every vertex auxiliary graph `G_u` is complete
`k_u`-partite (`2 ≤ k_u`), then `G` has a dynamic `H`-cycle of length at least `d + 1` with at
most one parallel-edge change. -/
theorem dynamicCycle_of_minDegree_adjDynamic {V E C : Type*} (G : Graph V E) [G.Loopless]
    (H : LoopedGraph C) (c : E(G) → C)
    (hV : V(G).Nonempty) [Finite V(G)]
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ u ∈ V(G), d ≤ adjDynamicDegree G H c u)
    (hpart : ∀ u ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c u) k) :
    ∃ (u : V) (W : DynamicWalk G u u),
      W.IsDynamicHCycle H c ∧ W.changes ≤ 1 ∧ d + 1 ≤ W.length := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  obtain ⟨u₀, hu₀⟩ := hV
  have : Nonempty V(G) := ⟨⟨u₀, hu₀⟩⟩
  let S := adjDynamicGraph G H c
  have hS_deg : ∀ w : V(G), d ≤ S.degree w := fun w ↦ by
    rw [degree_adjDynamicGraph G H c w]
    exact hdeg w.1 w.2
  obtain ⟨u, v, T, hT, hT_len, hadj⟩ := exists_adj_isPath_length_ge_of_minDegree S hd hS_deg
  have huv : IsAdjDynamicEdgeSet G H c u.1 v.1 := ((adjDynamicGraph_adj G H c u v).mp hadj).2
  have hcm := isCompleteMultipartite_of_forall_kPartite hpart
  obtain ⟨W, hW_cyc, hW_ch, hW_len, -⟩ :=
    exists_dynamicHCycle_of_path_adjDynamic G H c hcm hT huv
  exact ⟨u.1, W, hW_cyc, hW_ch, by omega⟩

/-- **Verbatim minimum dynamic degree theorem (Theorem 5, `main.tex:212-214`)** when `H` is loopless
and complete multipartite, phrased directly in terms of `dynamicDegree G H c`. -/
theorem dynamicCycle_of_minDegree_loopless_completeMultipartite {V E C : Type*}
    (G : Graph V E) [G.Loopless] (H : LoopedGraph C) (hloop : H.loopSet = ∅)
    (hcm : H.toSimpleGraph.IsCompleteMultipartite) (c : E(G) → C)
    (hV : V(G).Nonempty) [Finite V(G)]
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ u ∈ V(G), d ≤ dynamicDegree G H c u)
    (hpart : ∀ u ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c u) k) :
    ∃ (u : V) (W : DynamicWalk G u u),
      W.IsDynamicHCycle H c ∧ W.changes ≤ 1 ∧ d + 1 ≤ W.length := by
  have hdeg' : ∀ u ∈ V(G), d ≤ adjDynamicDegree G H c u := fun u hu ↦ by
    rw [← dynamicDegree_eq_adjDynamicDegree H hloop hcm c u]
    exact hdeg u hu
  exact dynamicCycle_of_minDegree_adjDynamic G H c hV hd hdeg' hpart

/-- **Spanning dynamic `H`-cycle corollary under `IsAdjDynamicEdgeSet`**: if `G` is finite,
nonempty, `adjDynamicGraph G H c = ⊤`, and every vertex auxiliary graph `G_u` is complete
`k_u`-partite (`2 ≤ k_u`), then `G` admits a spanning dynamic `H`-cycle with at most one
parallel-edge change. -/
theorem hamiltonianDynamicCycle_of_complete_adjDynamic {V E C : Type*} (G : Graph V E)
    [G.Loopless] (H : LoopedGraph C) (c : E(G) → C)
    (hV : V(G).Nonempty) [Finite V(G)]
    (hcomp : adjDynamicGraph G H c = ⊤)
    (hpart : ∀ u ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c u) k) :
    ∃ (u : V) (W : DynamicWalk G u u),
      W.IsDynamicHCycle H c ∧ W.changes ≤ 1 ∧ W.IsSpanning := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  obtain ⟨u₀, hu₀⟩ := hV
  obtain ⟨k, hk, P, hsurj, -⟩ := hpart u₀ hu₀
  have hne_fin : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨e₀, -⟩ := hsurj (Classical.arbitrary (Fin k))
  obtain ⟨v₀, hv₀_link⟩ := e₀.2
  have hv₀_ne : u₀ ≠ v₀ := hv₀_link.ne
  have hv₀_mem : v₀ ∈ V(G) := hv₀_link.right_mem
  have hcard_gt1 : 1 < Fintype.card V(G) := by
    rw [Fintype.one_lt_card_iff]
    exact ⟨⟨u₀, hu₀⟩, ⟨v₀, hv₀_mem⟩, fun h ↦ hv₀_ne (congrArg Subtype.val h)⟩
  obtain ⟨u, v, T, hT, hT_len, hT_span⟩ :=
    exists_spanning_isPath_of_eq_top hcomp (by omega)
  have huv_ne : u ≠ v := by
    rintro rfl
    have h0 : T.length = 0 := SimpleGraph.Walk.length_eq_zero_iff.mpr
      (SimpleGraph.Walk.isPath_iff_nil.mp hT)
    omega
  have hadj : (adjDynamicGraph G H c).Adj u v := by
    rw [hcomp, SimpleGraph.top_adj]
    exact huv_ne
  have huv : IsAdjDynamicEdgeSet G H c u.1 v.1 := ((adjDynamicGraph_adj G H c u v).mp hadj).2
  have hcm := isCompleteMultipartite_of_forall_kPartite hpart
  obtain ⟨W, hW_cyc, hW_ch, -, hW_supp⟩ :=
    exists_dynamicHCycle_of_path_adjDynamic G H c hcm hT huv
  refine ⟨u.1, W, hW_cyc, hW_ch, ?_⟩
  rw [DynamicWalk.isSpanning_def]
  intro w hw
  rw [hW_supp, List.mem_map]
  exact ⟨⟨w, hw⟩, List.mem_append_left _ (hT_span ⟨w, hw⟩), rfl⟩

/-- **Verbatim spanning dynamic `H`-cycle corollary** when `H` is loopless and complete
multipartite, phrased directly in terms of `dynamicGraph G H c = ⊤`. -/
theorem hamiltonianDynamicCycle_of_complete_loopless_completeMultipartite {V E C : Type*}
    (G : Graph V E) [G.Loopless] (H : LoopedGraph C) (hloop : H.loopSet = ∅)
    (hcm : H.toSimpleGraph.IsCompleteMultipartite) (c : E(G) → C)
    (hV : V(G).Nonempty) [Finite V(G)]
    (hcomp : dynamicGraph G H c = ⊤)
    (hpart : ∀ u ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c u) k) :
    ∃ (u : V) (W : DynamicWalk G u u),
      W.IsDynamicHCycle H c ∧ W.changes ≤ 1 ∧ W.IsSpanning := by
  rw [dynamicGraph_eq_adjDynamicGraph H hloop hcm c] at hcomp
  exact hamiltonianDynamicCycle_of_complete_adjDynamic G H c hV hcomp hpart

end DynamicCycleMinDegree

section LongHPathOrHCycle

private lemma exists_hPath_join_of_three_parts {V E C : Type*} (G : Graph V E)
    (H : LoopedGraph C) (c : E(G) → C)
    (hcm : ∀ w ∈ V(G), (auxGraph G H c w).IsCompleteMultipartite)
    {x v_x y_x u₀ u_k : V(G)} (hv_ne : v_x ≠ x)
    {e_x f_x g_x : E(G)} (he_x : G.IsLink e_x.1 x.1 v_x.1)
    (hf_x : G.IsLink f_x.1 x.1 v_x.1) (hg_x : G.IsLink g_x.1 x.1 y_x.1)
    (hef_ne : e_x ≠ f_x) (hef_adj : H.Adj (c e_x) (c f_x))
    (heg_adj : H.Adj (c e_x) (c g_x)) (hfg_adj : H.Adj (c f_x) (c g_x))
    {P₁ : (adjDynamicGraph G H c).Walk v_x u₀}
    {P₂ : (adjDynamicGraph G H c).Walk y_x u_k}
    (hP₁ : P₁.IsPath) (hP₂ : P₂.IsPath)
    (hx₁ : x ∉ P₁.support) (hx₂ : x ∉ P₂.support)
    (hdisj : P₁.support.Disjoint P₂.support) :
    ∃ p : G.Walk u₀.1 u_k.1,
      isHPath p H c ∧ p.length = P₁.length + P₂.length + 2 := by
  obtain ⟨p₂, hp₂_supp, hp₂_path, hp₂_head, -⟩ :=
    exists_hPath_of_path_with_first_adj G H c hcm hP₂ g_x hg_x.inc_right
  have hp₂_len : p₂.length = P₂.length := by
    have hl := congrArg List.length hp₂_supp
    simp only [Graph.Walk.length_support, List.length_map,
      SimpleGraph.Walk.length_support] at hl
    omega
  let q₂ : G.Walk x.1 u_k.1 := .cons g_x.1 hg_x p₂
  have hq₂_hwalk : isHWalk q₂ H c := by
    rw [isHWalk_cons]
    refine ⟨fun f hf ↦ ?_, hp₂_path.2⟩
    simpa using hp₂_head f hf
  have hq₂_path : q₂.IsPath := by
    rw [Graph.Walk.isPath_cons]
    refine ⟨hp₂_path.1, fun hxmem ↦ hx₂ ?_⟩
    rw [hp₂_supp, List.mem_map] at hxmem
    obtain ⟨w, hw, hweq⟩ := hxmem
    exact Subtype.ext hweq ▸ hw
  obtain ⟨p₁, hp₁_supp, hp₁_hwalk, -⟩ :=
    exists_hWalk_of_walk_adjDynamic G H c hcm P₁
  have hp₁_path : p₁.IsPath := isPath_of_support_eq_map hp₁_supp hP₁
  have hp₁_len : p₁.length = P₁.length := by
    have hl := congrArg List.length hp₁_supp
    simp only [Graph.Walk.length_support, List.length_map,
      SimpleGraph.Walk.length_support] at hl
    omega
  have hp₁_rev_hpath : isHPath p₁.reverse H c :=
    (isHPath_reverse p₁ H c).mpr ⟨hp₁_path, hp₁_hwalk⟩
  have hdisj_p₁_q₂ : p₁.reverse.support.Disjoint q₂.support := by
    intro w hw₁ hw₂
    rw [Graph.Walk.support_reverse, List.mem_reverse, hp₁_supp, List.mem_map] at hw₁
    obtain ⟨a, ha₁, rfl⟩ := hw₁
    simp only [q₂, Graph.Walk.support_cons, List.mem_cons, hp₂_supp, List.mem_map] at hw₂
    rcases hw₂ with hax | ⟨b, hb₂, hba⟩
    · exact hx₁ (Subtype.ext hax ▸ ha₁)
    · exact hdisj ha₁ (Subtype.ext hba ▸ hb₂)
  by_cases hp₁_0 : p₁.length = 0
  · obtain rfl : v_x = u₀ := by
      have h0 : P₁.length = 0 := by omega
      exact SimpleGraph.Walk.eq_of_length_eq_zero h0
    let q : G.Walk v_x.1 u_k.1 := .cons e_x.1 he_x.symm q₂
    have hq_hwalk : isHWalk q H c := by
      rw [isHWalk_cons]
      refine ⟨fun f hf ↦ ?_, hq₂_hwalk⟩
      have hf_eq : g_x = f := by
        simpa [q₂, Graph.Walk.edgesAttach_cons] using hf
      exact hf_eq ▸ heg_adj
    have hq_path : q.IsPath := by
      rw [Graph.Walk.isPath_cons]
      refine ⟨hq₂_path, fun hmem ↦ ?_⟩
      simp only [q₂, Graph.Walk.support_cons, List.mem_cons, hp₂_supp, List.mem_map] at hmem
      rcases hmem with hux | ⟨b, hb₂, hbu⟩
      · exact hv_ne (Subtype.ext hux)
      · exact hdisj P₁.start_mem_support (Subtype.ext hbu ▸ hb₂)
    refine ⟨q, ⟨hq_path, hq_hwalk⟩, ?_⟩
    show q.length = P₁.length + P₂.length + 2
    simp only [q, q₂, Graph.Walk.length_cons]
    omega
  · have hp₁_pos : 0 < p₁.length := by omega
    obtain ⟨e₁, he₁, hinc_e₁⟩ := head?_edgesAttach_of_pos p₁ hp₁_pos
    have haux_vx : (auxGraph G H c v_x.1).Adj ⟨e_x, he_x.inc_right⟩ ⟨f_x, hf_x.inc_right⟩ :=
      ⟨fun h ↦ hef_ne (congrArg Subtype.val h), hef_adj⟩
    have hex_mid : ∃ e_mid : E(G),
        G.IsLink e_mid.1 x.1 v_x.1 ∧ H.Adj (c e₁) (c e_mid) ∧ H.Adj (c e_mid) (c g_x) := by
      rcases isCompleteMultipartite_adj_or_adj (hcm v_x.1 v_x.2) haux_vx ⟨e₁, hinc_e₁⟩ with
        h | h
      · exact ⟨e_x, he_x, h.2, heg_adj⟩
      · exact ⟨f_x, hf_x, h.2, hfg_adj⟩
    obtain ⟨e_mid, hmid_link, he₁_mid, hmid_g⟩ := hex_mid
    let q_tail : G.Walk v_x.1 u_k.1 := .cons e_mid.1 hmid_link.symm q₂
    have htail_hwalk : isHWalk q_tail H c := by
      rw [isHWalk_cons]
      refine ⟨fun f hf ↦ ?_, hq₂_hwalk⟩
      have hf_eq : g_x = f := by
        simpa [q₂, Graph.Walk.edgesAttach_cons] using hf
      exact hf_eq ▸ hmid_g
    have htail_path : q_tail.IsPath := by
      rw [Graph.Walk.isPath_cons]
      refine ⟨hq₂_path, fun hmem ↦ ?_⟩
      simp only [q₂, Graph.Walk.support_cons, List.mem_cons, hp₂_supp, List.mem_map] at hmem
      rcases hmem with hvx | ⟨b, hb₂, hbv⟩
      · exact hv_ne (Subtype.ext hvx)
      · exact hdisj P₁.start_mem_support (Subtype.ext hbv ▸ hb₂)
    have hp₁_rev_last : p₁.reverse.edgesAttach.getLast? = some e₁ := by
      apply Option.map_injective Subtype.val_injective
      rw [← List.getLast?_map]
      have hmap : p₁.reverse.edgesAttach.map Subtype.val =
          (p₁.edgesAttach.map Subtype.val).reverse := by simp
      rw [hmap, List.getLast?_reverse, List.head?_map, he₁]
    let p : G.Walk u₀.1 u_k.1 := p₁.reverse.append q_tail
    have hp_hwalk : isHWalk p H c := by
      rw [isHWalk_append]
      refine ⟨hp₁_rev_hpath.2, htail_hwalk, fun a ha b hb ↦ ?_⟩
      rw [hp₁_rev_last, Option.mem_def, Option.some.injEq] at ha
      have hb' : e_mid = b := by
        simpa [q_tail, Graph.Walk.edgesAttach_cons] using hb
      exact hb' ▸ ha ▸ he₁_mid
    have hp_path : p.IsPath := by
      dsimp only [p]
      rw [Graph.Walk.isPath_def, Graph.Walk.support_append]
      have hnd₁ : p₁.reverse.support.Nodup := hp₁_rev_hpath.1.support_nodup
      have hnd₂ : q_tail.support.tail.Nodup := htail_path.support_nodup.tail
      refine List.Nodup.append hnd₁ hnd₂ fun w hw₁ hw₂ ↦ ?_
      exact hdisj_p₁_q₂ hw₁ (by simpa [q_tail] using hw₂)
    refine ⟨p, ⟨hp_path, hp_hwalk⟩, ?_⟩
    simp [p, q_tail, q₂, hp₁_len, hp₂_len]
    omega

private lemma exists_hCycle_through_x_of_open_path {V E C : Type*} (G : Graph V E)
    (H : LoopedGraph C) (c : E(G) → C)
    (hcm : ∀ w ∈ V(G), (auxGraph G H c w).IsCompleteMultipartite)
    {x v_x y_x : V(G)} (hy_ne : y_x ≠ x) (hvxy_ne : v_x ≠ y_x)
    {e_x f_x g_x : E(G)} (he_x : G.IsLink e_x.1 x.1 v_x.1)
    (hf_x : G.IsLink f_x.1 x.1 v_x.1) (hg_x : G.IsLink g_x.1 x.1 y_x.1)
    (hef_ne : e_x ≠ f_x) (hef_adj : H.Adj (c e_x) (c f_x))
    (heg_adj : H.Adj (c e_x) (c g_x)) (hfg_adj : H.Adj (c f_x) (c g_x))
    {T : (adjDynamicGraph G H c).Walk y_x v_x} (hT : T.IsPath) (hx : x ∉ T.support) :
    ∃ C_w : G.Walk y_x.1 y_x.1, isHCycle C_w H c ∧ C_w.length = T.length + 2 := by
  have hT_pos : 0 < T.length := by
    rw [← SimpleGraph.Walk.not_nil_iff_lt_length]
    exact SimpleGraph.Walk.not_nil_of_ne hvxy_ne.symm
  obtain ⟨p, hp_supp, hp_path, hp_head, hp_edges⟩ :=
    exists_hPath_of_path_with_first_adj G H c hcm hT g_x hg_x.inc_right
  have hp_len : p.length = T.length := by
    have hl := congrArg List.length hp_supp
    simp only [Graph.Walk.length_support, List.length_map,
      SimpleGraph.Walk.length_support] at hl
    omega
  have hp_pos : 0 < p.length := by omega
  obtain ⟨e_first, he_first, -⟩ := head?_edgesAttach_of_pos p hp_pos
  obtain ⟨e_last, he_last, hinc_last⟩ := getLast?_edgesAttach_of_pos p hp_pos
  have haux_vx : (auxGraph G H c v_x.1).Adj ⟨e_x, he_x.inc_right⟩ ⟨f_x, hf_x.inc_right⟩ :=
    ⟨fun h ↦ hef_ne (congrArg Subtype.val h), hef_adj⟩
  have hex_mid : ∃ e_mid : E(G),
      G.IsLink e_mid.1 x.1 v_x.1 ∧ H.Adj (c e_last) (c e_mid) ∧ H.Adj (c e_mid) (c g_x) := by
    rcases isCompleteMultipartite_adj_or_adj (hcm v_x.1 v_x.2) haux_vx ⟨e_last, hinc_last⟩ with
      h | h
    · exact ⟨e_x, he_x, h.2, heg_adj⟩
    · exact ⟨f_x, hf_x, h.2, hfg_adj⟩
  obtain ⟨e_mid, hmid_link, he_last_mid, hmid_g⟩ := hex_mid
  let q : G.Walk v_x.1 y_x.1 := .cons e_mid.1 hmid_link.symm (.cons g_x.1 hg_x .nil)
  let C_w : G.Walk y_x.1 y_x.1 := p.append q
  have hC_ne : C_w ≠ .nil := by
    intro h
    have hl := congrArg Graph.Walk.length h
    simp [C_w, q, hp_len] at hl
  have hq_hwalk : isHWalk q H c := by
    simp [q, isHWalk_cons, hmid_g]
  have hC_hwalk : isHWalk C_w H c := by
    rw [isHWalk_append]
    refine ⟨hp_path.2, hq_hwalk, fun a ha b hb ↦ ?_⟩
    rw [he_last, Option.mem_def, Option.some.injEq] at ha
    have hb' : e_mid = b := by
      simpa [q, Graph.Walk.edgesAttach_cons] using hb
    exact hb' ▸ ha ▸ he_last_mid
  have hatt : C_w.edgesAttach = p.edgesAttach ++
      [⟨e_mid.1, hmid_link.edge_mem⟩, ⟨g_x.1, hg_x.edge_mem⟩] := by
    apply List.map_injective_iff.mpr Subtype.val_injective
    simp [C_w, q, Graph.Walk.edges_append]
  have hC_head : C_w.edgesAttach.head? = some e_first := by
    rw [hatt, List.head?_append_of_ne_nil _ (edgesAttach_ne_nil_of_pos hp_pos)]
    exact he_first
  have hC_last : C_w.edgesAttach.getLast? = some g_x := by
    rw [hatt, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simp
  have hC_closed : isClosedHWalk C_w H c := by
    refine ⟨hC_ne, hC_hwalk, fun a ha b hb ↦ ?_⟩
    rw [hC_last, Option.mem_def, Option.some.injEq] at ha
    rw [hC_head, Option.mem_def, Option.some.injEq] at hb
    subst ha hb
    exact hp_head e_first he_first
  have hnot_x_edges : ∀ e : E, G.Inc e x.1 → e ∉ p.edges := fun e he_inc hep ↦ by
    obtain ⟨a, b, hab, hmem⟩ := hp_edges e hep
    obtain ⟨w, hlink⟩ := he_inc
    rcases hlink.left_eq_or_eq hab with hxa | hxb
    · exact hx (Subtype.ext hxa.symm ▸ T.fst_mem_support_of_mem_edges hmem)
    · exact hx (Subtype.ext hxb.symm ▸ T.snd_mem_support_of_mem_edges hmem)
  have hmid_ne_g : e_mid.1 ≠ g_x.1 := fun h ↦
    hvxy_ne (Subtype.ext (hmid_link.right_unique (h ▸ hg_x)))
  have hC_edges_nd : C_w.edges.Nodup := by
    dsimp only [C_w]
    rw [Graph.Walk.edges_append]
    simp only [q, Graph.Walk.edges_cons, Graph.Walk.edges_nil]
    refine List.Nodup.append ((Graph.Walk.isTrail_def p).mp hp_path.1.isTrail) ?_ ?_
    · simp [hmid_ne_g]
    · intro e he1 he2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he2
      rcases he2 with rfl | rfl
      · exact hnot_x_edges e_mid.1 hmid_link.inc_left he1
      · exact hnot_x_edges g_x.1 hg_x.inc_left he1
  have hC_tail_nd : C_w.support.tail.Nodup := by
    have hsupp_eq : C_w.support = p.support ++ [x.1, y_x.1] := by
      simp [C_w, q, Graph.Walk.support_append]
    have hp_head_eq : p.support.head? = some y_x.1 := by
      rw [← p.cons_tail_support, List.head?_cons]
    have htail_eq : C_w.support.tail = p.support.tail ++ [x.1, y_x.1] := by
      rw [hsupp_eq]
      conv_lhs => rw [← p.cons_tail_support, List.cons_append, List.tail_cons]
    rw [htail_eq]
    have hp_nd := hp_path.1.support_nodup
    rw [← p.cons_tail_support, List.nodup_cons] at hp_nd
    refine List.Nodup.append hp_nd.2 ?_ ?_
    · simp [Subtype.val_injective.ne hy_ne.symm]
    · intro w hw1 hw2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
      rcases hw2 with rfl | rfl
      · have : x.1 ∈ p.support := by
          rw [← p.cons_tail_support]
          exact List.mem_cons_of_mem _ hw1
        rw [hp_supp, List.mem_map] at this
        obtain ⟨z, hz, hzeq⟩ := this
        exact hx (Subtype.ext hzeq ▸ hz)
      · exact hp_nd.1 hw1
  exact ⟨C_w, ⟨(Graph.Walk.isCycle_def C_w).mpr ⟨hC_ne, hC_edges_nd, hC_tail_nd⟩, hC_closed⟩,
    by simp [C_w, q, hp_len]⟩

private lemma exists_max_adj_index_of_neighbor_subset {V : Type*} [Fintype V]
    {S : SimpleGraph V} [DecidableRel S.Adj] {d : ℕ}
    {u x a b a' : V} {P : S.Walk a b} (Q' : S.Walk a' u) (hQ' : Q'.IsPath)
    (hdeg : d ≤ S.degree u)
    (hmax : ∀ w : V, S.Adj u w → w ≠ x → w ∈ Q'.support ∨ w ∈ P.support)
    (hQ_small : Q'.length + 1 ≤ d - 1) :
    ∃ i : ℕ, i ≤ P.length ∧ S.Adj u (P.getVert i) ∧ d ≤ Q'.length + i + 2 := by
  classical
  let I : Finset ℕ := (Finset.Icc 0 P.length).filter (fun i ↦ S.Adj u (P.getVert i))
  have himg : S.neighborFinset u ⊆
      (insert x (Q'.support.toFinset.erase u)) ∪ I.image P.getVert := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rw [Finset.mem_union]
    by_cases hwx : w = x
    · subst hwx; exact .inl (Finset.mem_insert_self _ _)
    · rcases hmax w hw hwx with hwQ | hwP
      · exact .inl (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨hw.ne.symm, List.mem_toFinset.mpr hwQ⟩))
      · obtain ⟨i, hi_eq, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hwP
        exact .inr (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le i, hi_le⟩, hi_eq.symm ▸ hw⟩, hi_eq⟩)
  have hcard_Q : (insert x (Q'.support.toFinset.erase u)).card ≤ Q'.length + 1 := by
    have h1 : (Q'.support.toFinset.erase u).card = Q'.support.toFinset.card - 1 :=
      Finset.card_erase_of_mem (List.mem_toFinset.mpr Q'.end_mem_support)
    have h2 : Q'.support.toFinset.card = Q'.length + 1 := by
      rw [List.toFinset_card_of_nodup hQ'.support_nodup, SimpleGraph.Walk.length_support]
    have h3 : (insert x (Q'.support.toFinset.erase u)).card ≤
        (Q'.support.toFinset.erase u).card + 1 := Finset.card_insert_le _ _
    omega
  have hcard_deg : d ≤ (Q'.length + 1) + I.card := by
    calc
      d ≤ S.degree u := hdeg
      _ = (S.neighborFinset u).card := (SimpleGraph.card_neighborFinset_eq_degree S u).symm
      _ ≤ ((insert x (Q'.support.toFinset.erase u)) ∪ I.image P.getVert).card :=
        Finset.card_le_card himg
      _ ≤ (insert x (Q'.support.toFinset.erase u)).card + (I.image P.getVert).card :=
        Finset.card_union_le _ _
      _ ≤ (Q'.length + 1) + I.card := by gcongr; exact Finset.card_image_le
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
  let i : ℕ := I.max' hI_ne
  have hi_mem : i ∈ I := Finset.max'_mem I hI_ne
  have hi_le : i ≤ P.length := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi_mem).1).2
  have hi_adj : S.Adj u (P.getVert i) := (Finset.mem_filter.mp hi_mem).2
  have hI_le_i1 : I.card ≤ i + 1 := by
    have hsub : I ⊆ Finset.Icc 0 i := fun j hj ↦
      Finset.mem_Icc.mpr ⟨Nat.zero_le j, Finset.le_max' I j hj⟩
    calc I.card ≤ (Finset.Icc 0 i).card := Finset.card_le_card hsub
      _ = i + 1 := by simp
  exact ⟨i, hi_le, hi_adj, by omega⟩

/-- **Long $H$-path or $H$-cycle theorem under `IsAdjDynamicEdgeSet`**: if `G` is finite,
nonempty, `δ^*(G) ≥ d ≥ 2`, and every vertex auxiliary graph `G_u` is complete `k_u`-partite
(`3 ≤ k_u`), then `G` contains either an $H$-path of length at least `min (2 * d) V(G).ncard` or
an $H$-cycle of length at least `d + 1`. -/
theorem longHPath_or_hCycle_of_kPartite_ge_three_adjDynamic {V E C : Type*}
    (G : Graph V E) [G.Loopless] (H : LoopedGraph C) (c : E(G) → C)
    (hV : V(G).Nonempty) [Finite V(G)]
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ u ∈ V(G), d ≤ adjDynamicDegree G H c u)
    (hpart : ∀ u ∈ V(G), ∃ k ≥ 3, IsCompleteKPartite (auxGraph G H c u) k) :
    (∃ (u v : V) (p : G.Walk u v), isHPath p H c ∧ min (2 * d) V(G).ncard ≤ p.length) ∨
    (∃ (u : V) (C : G.Walk u u), isHCycle C H c ∧ d + 1 ≤ C.length) := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  obtain ⟨x₀, hx₀⟩ := hV
  let x : V(G) := ⟨x₀, hx₀⟩
  let S := adjDynamicGraph G H c
  have hpart2 : ∀ w ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c w) k := fun w hw ↦
    let ⟨k, hk, h⟩ := hpart w hw
    ⟨k, by omega, h⟩
  have hcm := isCompleteMultipartite_of_forall_kPartite hpart2
  obtain ⟨k_x, hk_x, hpart_x⟩ := hpart x.1 x.2
  have hdeg_x : 2 ≤ adjDynamicDegree G H c x.1 := le_trans hd (hdeg x.1 x.2)
  obtain ⟨v_x₀, y_x₀, e_x, f_x, g_x, hvx_ne, hyx_ne, hvxy_ne, he_x, hf_x, hg_x,
    hef_ne, hef_adj, heg_adj, hfg_adj⟩ :=
    exists_three_parts_of_two_adjDynamicNeighbors hk_x hpart_x hdeg_x
  let v_x : V(G) := ⟨v_x₀, he_x.right_mem⟩
  let y_x : V(G) := ⟨y_x₀, hg_x.right_mem⟩
  have hv_ne : v_x ≠ x := fun h ↦ hvx_ne (congrArg Subtype.val h)
  have hy_ne : y_x ≠ x := fun h ↦ hyx_ne (congrArg Subtype.val h)
  have hvy_ne : v_x ≠ y_x := fun h ↦ hvxy_ne (congrArg Subtype.val h)
  let IsValidPair : ∀ {a b : V(G)}, S.Walk v_x a → S.Walk y_x b → Prop := fun P₁ P₂ ↦
    P₁.IsPath ∧ P₂.IsPath ∧ x ∉ P₁.support ∧ x ∉ P₂.support ∧ P₁.support.Disjoint P₂.support
  let Lens : Set ℕ :=
    {n : ℕ | ∃ (a b : V(G)) (P₁ : S.Walk v_x a) (P₂ : S.Walk y_x b),
      IsValidPair P₁ P₂ ∧ P₁.length + P₂.length = n}
  have hLens_fin : Lens.Finite := by
    refine (Set.finite_le_nat (2 * Fintype.card V(G))).subset ?_
    rintro n ⟨a, b, P₁, P₂, ⟨hP₁, hP₂, -⟩, rfl⟩
    have h1 : P₁.length < Fintype.card V(G) := hP₁.length_lt
    have h2 : P₂.length < Fintype.card V(G) := hP₂.length_lt
    change P₁.length + P₂.length ≤ 2 * Fintype.card V(G)
    omega
  have hLens_ne : Lens.Nonempty := by
    refine ⟨0, v_x, y_x, .nil, .nil, ?_, rfl⟩
    refine ⟨SimpleGraph.Walk.IsPath.nil, SimpleGraph.Walk.IsPath.nil, ?_, ?_, ?_⟩
    · simpa using hv_ne.symm
    · simpa using hy_ne.symm
    · simpa using hvy_ne.symm
  obtain ⟨m_max, ⟨u₀, u_k, P₁, P₂, ⟨hP₁, hP₂, hx₁, hx₂, hdisj⟩, hm_eq⟩, hm_max⟩ :=
    hLens_fin.exists_maximal hLens_ne
  have hmax_left : ∀ w : V(G), S.Adj u₀ w → w ≠ x → w ∈ P₁.support ∨ w ∈ P₂.support := by
    intro w hadj hwx
    by_contra hnot
    rw [not_or] at hnot
    have hcons : IsValidPair (P₁.concat hadj) P₂ := by
      refine ⟨hP₁.concat hnot.1 hadj, hP₂, ?_, hx₂, ?_⟩
      · simpa [SimpleGraph.Walk.support_concat, hwx.symm] using hx₁
      · intro z hz₁ hz₂
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz₁
        rcases hz₁ with hz₁ | rfl
        · exact hdisj hz₁ hz₂
        · exact hnot.2 hz₂
    have hle := hm_max (y := P₁.length + 1 + P₂.length)
      ⟨w, u_k, P₁.concat hadj, P₂, hcons, by simp⟩ (by omega)
    omega
  have hmax_right : ∀ w : V(G), S.Adj u_k w → w ≠ x → w ∈ P₁.support ∨ w ∈ P₂.support := by
    intro w hadj hwx
    by_contra hnot
    rw [not_or] at hnot
    have hcons : IsValidPair P₁ (P₂.concat hadj) := by
      refine ⟨hP₁, hP₂.concat hnot.2 hadj, hx₁, ?_, ?_⟩
      · simpa [SimpleGraph.Walk.support_concat, hwx.symm] using hx₂
      · intro z hz₁ hz₂
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz₂
        rcases hz₂ with hz₂ | rfl
        · exact hdisj hz₁ hz₂
        · exact hnot.1 hz₁
    have hle := hm_max (y := P₁.length + (P₂.length + 1))
      ⟨u₀, w, P₁, P₂.concat hadj, hcons, by simp⟩ (by omega)
    omega
  by_cases h2d : 2 * d ≤ P₁.length + P₂.length + 2
  · left
    obtain ⟨p, hp_path, hp_len⟩ :=
      exists_hPath_join_of_three_parts G H c hcm hv_ne he_x hf_x hg_x
        hef_ne hef_adj heg_adj hfg_adj hP₁ hP₂ hx₁ hx₂ hdisj
    refine ⟨u₀.1, u_k.1, p, hp_path, ?_⟩
    exact le_trans (min_le_left _ _) (hp_len ▸ h2d)
  · right
    have hlt2d : P₁.length + P₂.length + 2 < 2 * d := by omega
    rcases le_or_gt (P₁.length + 1) (d - 1) with hL_small | hL_big
    · obtain ⟨i, hi_le, hi_adj, hi_deg⟩ :=
        exists_max_adj_index_of_neighbor_subset (P := P₂) P₁ hP₁
          (le_trans (hdeg u₀.1 u₀.2) (degree_adjDynamicGraph G H c u₀).ge) hmax_left hL_small
      let w : V(G) := P₂.getVert i
      have hw_supp : w ∈ P₂.support := SimpleGraph.Walk.getVert_mem_support P₂ i
      let Q₂ : S.Walk y_x w := P₂.takeUntil w hw_supp
      have hQ₂_path : Q₂.IsPath := hP₂.takeUntil hw_supp
      have hQ₂_len : Q₂.length = i := by
        have h1 : Q₂.length ≤ P₂.length := P₂.length_takeUntil_le_length hw_supp
        exact hP₂.getVert_injOn (by simpa using h1) (by simpa using hi_le)
          (by simpa [Q₂] using P₂.getVert_length_takeUntil hw_supp)
      let T_open : S.Walk y_x v_x := Q₂.append (.cons hi_adj.symm P₁.reverse)
      have hT_open_path : T_open.IsPath := by
        rw [SimpleGraph.Walk.isPath_append]
        refine ⟨hQ₂_path, ?_, fun z hz₂ hz₁ ↦ ?_⟩
        · simpa [SimpleGraph.Walk.tail_cons] using hP₁.reverse
        · have hzP₂ : z ∈ P₂.support := P₂.support_takeUntil_subset_support hw_supp hz₂
          have hzP₁ : z ∈ P₁.support := by
            have hz1' : z ∈ P₁.reverse.support := by simpa using hz₁
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz1'
          exact hdisj hzP₁ hzP₂
      have hT_open_x : x ∉ T_open.support := by
        intro hxmem
        rw [SimpleGraph.Walk.mem_support_append_iff] at hxmem
        rcases hxmem with hxQ | hxP
        · exact hx₂ (P₂.support_takeUntil_subset_support hw_supp hxQ)
        · simp only [SimpleGraph.Walk.support_cons, List.mem_cons,
            SimpleGraph.Walk.support_reverse, List.mem_reverse] at hxP
          rcases hxP with hx_eq | hxP₁
          · exact hx₂ (hx_eq ▸ hw_supp)
          · exact hx₁ hxP₁
      obtain ⟨C_w, hC_cyc, hC_len⟩ :=
        exists_hCycle_through_x_of_open_path G H c hcm hy_ne hvy_ne he_x hf_x hg_x
          hef_ne hef_adj heg_adj hfg_adj hT_open_path hT_open_x
      have hT_open_len : T_open.length = i + 1 + P₁.length := by
        simp [T_open, hQ₂_len]
        omega
      exact ⟨y_x.1, C_w, hC_cyc, by omega⟩
    · have hR_small : P₂.length + 1 ≤ d - 1 := by omega
      obtain ⟨i, hi_le, hi_adj, hi_deg⟩ :=
        exists_max_adj_index_of_neighbor_subset (P := P₁) P₂ hP₂
          (le_trans (hdeg u_k.1 u_k.2) (degree_adjDynamicGraph G H c u_k).ge)
          (fun w hw hwx ↦ (hmax_right w hw hwx).symm) hR_small
      let w : V(G) := P₁.getVert i
      have hw_supp : w ∈ P₁.support := SimpleGraph.Walk.getVert_mem_support P₁ i
      let Q₁ : S.Walk v_x w := P₁.takeUntil w hw_supp
      have hQ₁_path : Q₁.IsPath := hP₁.takeUntil hw_supp
      have hQ₁_len : Q₁.length = i := by
        have h1 : Q₁.length ≤ P₁.length := P₁.length_takeUntil_le_length hw_supp
        exact hP₁.getVert_injOn (by simpa using h1) (by simpa using hi_le)
          (by simpa [Q₁] using P₁.getVert_length_takeUntil hw_supp)
      let T_open : S.Walk y_x v_x := (P₂.concat hi_adj).append Q₁.reverse
      have hT_open_path : T_open.IsPath := by
        rw [SimpleGraph.Walk.isPath_append']
        refine ⟨?_, hQ₁_path.reverse, fun z hz₂ hz₁ ↦ ?_⟩
        · simpa using hP₂
        · have hzP₁ : z ∈ P₁.support := by
            rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz₁
            exact P₁.support_takeUntil_subset_support hw_supp hz₁
          have hzP₂ : z ∈ P₂.support := by
            have hdrop : (P₂.concat hi_adj).support.dropLast = P₂.support := by
              rw [SimpleGraph.Walk.support_concat, List.dropLast_concat]
            rwa [hdrop] at hz₂
          exact hdisj hzP₁ hzP₂
      have hT_open_x : x ∉ T_open.support := by
        intro hxmem
        rw [SimpleGraph.Walk.mem_support_append_iff] at hxmem
        rcases hxmem with hxP | hxQ
        · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hxP
          rcases hxP with hxP₂ | hx_eq
          · exact hx₂ hxP₂
          · exact hx₁ (hx_eq ▸ hw_supp)
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hxQ
          exact hx₁ (P₁.support_takeUntil_subset_support hw_supp hxQ)
      obtain ⟨C_w, hC_cyc, hC_len⟩ :=
        exists_hCycle_through_x_of_open_path G H c hcm hy_ne hvy_ne he_x hf_x hg_x
          hef_ne hef_adj heg_adj hfg_adj hT_open_path hT_open_x
      have hT_open_len : T_open.length = P₂.length + 1 + i := by
        simp [T_open, hQ₁_len]
      exact ⟨y_x.1, C_w, hC_cyc, by omega⟩

/-- **Verbatim long $H$-path or $H$-cycle theorem** when `H` is loopless and complete
multipartite, phrased directly in terms of `dynamicDegree G H c`. -/
theorem longHPath_or_hCycle_of_kPartite_ge_three_loopless_completeMultipartite
    {V E C : Type*} (G : Graph V E) [G.Loopless] (H : LoopedGraph C) (hloop : H.loopSet = ∅)
    (hcm : H.toSimpleGraph.IsCompleteMultipartite) (c : E(G) → C)
    (hV : V(G).Nonempty) [Finite V(G)]
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ u ∈ V(G), d ≤ dynamicDegree G H c u)
    (hpart : ∀ u ∈ V(G), ∃ k ≥ 3, IsCompleteKPartite (auxGraph G H c u) k) :
    (∃ (u v : V) (p : G.Walk u v), isHPath p H c ∧ min (2 * d) V(G).ncard ≤ p.length) ∨
    (∃ (u : V) (C : G.Walk u u), isHCycle C H c ∧ d + 1 ≤ C.length) := by
  have hdeg' : ∀ u ∈ V(G), d ≤ adjDynamicDegree G H c u := fun u hu ↦ by
    rw [← dynamicDegree_eq_adjDynamicDegree H hloop hcm c u]
    exact hdeg u hu
  exact longHPath_or_hCycle_of_kPartite_ge_three_adjDynamic G H c hV hd hdeg' hpart

end LongHPathOrHCycle

section DynamicEuler

/-- **Dynamic Euler trail theorem (Theorem 8, `main.tex:272-274`) under
`IsAdjDynamicEdgeSet`**: if `G` is finite, `adjDynamicGraph G H c` is connected with all
dynamic degrees even, and every vertex auxiliary graph `G_u` is complete `k_u`-partite
(`2 ≤ k_u`), then `G` admits a spanning closed dynamic `H`-trail with at most one
parallel-edge change. -/
theorem spanningClosedDynamicHTrail_of_euler_adjDynamic {V E C : Type*} (G : Graph V E)
    [G.Loopless] (H : LoopedGraph C) (c : E(G) → C) [Finite V(G)]
    (hconn : (adjDynamicGraph G H c).Connected)
    (heven : ∀ u ∈ V(G), Even (adjDynamicDegree G H c u))
    (hpart : ∀ u ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c u) k) :
    ∃ (u : V) (W : DynamicWalk G u u),
      W.IsClosedDynamicHWalk H c ∧ W.IsDynamicHTrail H c ∧
      W.changes ≤ 1 ∧ W.IsSpanning := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  let S := adjDynamicGraph G H c
  have hne_V : Nonempty V(G) := hconn.nonempty
  obtain ⟨⟨u₀, hu₀⟩⟩ := hconn.nonempty
  have hne_bot : S ≠ ⊥ := by
    obtain ⟨k, hk, P, hsurj, -⟩ := hpart u₀ hu₀
    obtain ⟨e₀, -⟩ := hsurj ⟨0, by omega⟩
    obtain ⟨v₀, hv₀_link⟩ := e₀.2
    have hne : (⟨u₀, hu₀⟩ : V(G)) ≠ ⟨v₀, hv₀_link.right_mem⟩ :=
      fun h ↦ hv₀_link.ne (congrArg Subtype.val h)
    intro hbot
    obtain ⟨p⟩ := hconn.preconnected ⟨u₀, hu₀⟩ ⟨v₀, hv₀_link.right_mem⟩
    cases p with
    | nil => exact hne rfl
    | cons hadj _ =>
      dsimp only [S] at hbot
      have : (⊥ : SimpleGraph V(G)).Adj ⟨u₀, hu₀⟩ _ := hbot ▸ hadj
      simp at this
  have hact : S.IsActiveConnected := hconn.isActiveConnected
  have heven_S : ∀ w : V(G), Even (S.degree w) := fun w ↦ by
    rw [degree_adjDynamicGraph G H c w]
    exact heven w.1 w.2
  obtain ⟨u, T, hT_eul⟩ :=
    SimpleGraph.exists_vertex_closed_isEulerian_iff.mpr ⟨hne_V, hact, heven_S⟩
  have hnot_iso : ∀ z : V(G), ¬ S.IsIsolated z := by
    have hed : S.edgeSet.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr (mt SimpleGraph.edgeSet_eq_empty.mp hne_bot)
    obtain ⟨e, he⟩ := hed
    induction e using Sym2.ind with | _ a b =>
      intro z hz
      obtain ⟨p⟩ := hconn.preconnected z a
      cases p with
      | nil => exact hz b (by simpa using he)
      | cons hadj _ => exact hz _ hadj
  cases T with
  | nil => exact (hne_bot (hT_eul.nil_iff.mp .nil)).elim
  | @cons _ w _ hadj T' =>
    have hT'_tr_and : T'.IsTrail ∧ s(u, w) ∉ T'.edges :=
      (SimpleGraph.Walk.isTrail_cons hadj T').mp hT_eul.isTrail
    have hwu : IsAdjDynamicEdgeSet G H c w.1 u.1 :=
      ((adjDynamicGraph_adj G H c u w).mp hadj).2.symm
    have hcm := isCompleteMultipartite_of_forall_kPartite hpart
    obtain ⟨W, hW_closed, hW_ch, -, hW_supp, hW_trail, -⟩ :=
      exists_closedDynamicHWalk_of_walk_adjDynamic G H c hcm T' hwu
    refine ⟨w.1, W, hW_closed,
      hW_trail ⟨hT'_tr_and.1, by simpa [Sym2.eq_swap] using hT'_tr_and.2⟩,
      hW_ch, ?_⟩
    rw [DynamicWalk.isSpanning_def]
    intro z hz
    have hz_T : ⟨z, hz⟩ ∈ (SimpleGraph.Walk.cons hadj T').support :=
      hT_eul.mem_support_of_not_isIsolated (hnot_iso ⟨z, hz⟩)
    have hz_T' : ⟨z, hz⟩ ∈ T'.support := by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz_T
      rcases hz_T with rfl | hz_in
      · exact T'.end_mem_support
      · exact hz_in
    rw [hW_supp, List.mem_map]
    exact ⟨⟨z, hz⟩, List.mem_append_left _ hz_T', rfl⟩

/-- **Verbatim dynamic Euler trail theorem (Theorem 8, `main.tex:272-274`)** when `H` is loopless
and complete multipartite, phrased directly in terms of `dynamicGraph G H c` and
`dynamicDegree G H c`. -/
theorem spanningClosedDynamicHTrail_of_euler_loopless_completeMultipartite {V E C : Type*}
    (G : Graph V E) [G.Loopless] (H : LoopedGraph C) (hloop : H.loopSet = ∅)
    (hcm : H.toSimpleGraph.IsCompleteMultipartite) (c : E(G) → C) [Finite V(G)]
    (hconn : (dynamicGraph G H c).Connected)
    (heven : ∀ u ∈ V(G), Even (dynamicDegree G H c u))
    (hpart : ∀ u ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c u) k) :
    ∃ (u : V) (W : DynamicWalk G u u),
      W.IsClosedDynamicHWalk H c ∧ W.IsDynamicHTrail H c ∧
      W.changes ≤ 1 ∧ W.IsSpanning := by
  have heven' : ∀ u ∈ V(G), Even (adjDynamicDegree G H c u) := fun u hu ↦ by
    rw [← dynamicDegree_eq_adjDynamicDegree H hloop hcm c u]
    exact heven u hu
  rw [dynamicGraph_eq_adjDynamicGraph H hloop hcm c] at hconn
  exact spanningClosedDynamicHTrail_of_euler_adjDynamic G H c hconn heven' hpart

end DynamicEuler

end Papers.arxiv_2303_02548
