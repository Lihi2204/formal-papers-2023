module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Jackiewicz, Adam Kasperski, Pawel
   Zielinski, "Solving the recoverable robust shortest path problem in DAGs", arXiv:2309.02816,
   https://arxiv.org/abs/2309.02816. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.DFS.Basic
public import CslibFrontier.Algorithms.Lean.DFS.TopologicalSort
public import Papers.arxiv_2309_02816.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Ring

/-!
# Topological sort, DAG shortest paths with parent pointers, and DAG CSP in `TimeM ℕ`

This module provides the exact `Cslib.Algorithms.Lean.TimeM ℕ`-instrumented dynamic programming
subroutines on finite acyclic multidigraphs used by Theorems 1 and 2 of
Jackiewicz–Kasperski–Zieliński (`arXiv:2309.02816`):

- `IsAdjRep`: canonical adjacency-list representation `(vs, outAdj)` of a finite multidigraph.
- `IsTopoOrder` and `topologicalSortDAG`: bridges `Cslib.Algorithms.Lean.DFS.topologicalSort` to
  multidigraphs with exact operation count `≤ |V| + |A|`.
- `cspDAG`: exact Constrained Shortest Path (`CSP`) dynamic program along a topological order of a
  DAG, supporting zero-time arcs (`t e = 0`) and arbitrary (possibly negative) costs in any
  linearly ordered additive commutative monoid `W`, running in `|V| + |A| · (T + 1)` operations.
- `spDAGParent`: single-source DAG shortest path solver computing both distances `dist` and parent
  arc pointers `pred` in `|V| + |A|` operations, together with exact path reconstruction
  `reconstructPath`.
-/

public section

namespace Papers.arxiv_2309_02816

open Cslib.Algorithms.Lean
open scoped List

/-! ### Adjacency-list representations and topological orders -/

section GraphRep

variable {V E : Type*}

/-- `(vs, outAdj)` is a faithful duplicate-free adjacency-list representation of `G`: `vs` lists
every vertex once, and `outAdj u` lists the outgoing arcs from `u` without duplicates. -/
structure IsAdjRep (G : Multidigraph V E) (vs : List V) (outAdj : V → List E) : Prop where
  /-- `vs` has no duplicate vertices. -/
  vs_nodup : vs.Nodup
  /-- Every vertex appears in `vs`. -/
  vs_mem : ∀ v : V, v ∈ vs
  /-- Each outgoing adjacency list is duplicate-free. -/
  outAdj_nodup : ∀ u : V, (outAdj u).Nodup
  /-- `outAdj u` contains exactly the arcs leaving `u`. -/
  mem_outAdj_iff : ∀ u : V, ∀ e : E, e ∈ outAdj u ↔ G.src e = u

/-- The length of `vs` in a faithful representation equals `|V|`. -/
theorem IsAdjRep.length_vs [Fintype V] {G : Multidigraph V E} {vs : List V}
    {outAdj : V → List E} (hrep : IsAdjRep G vs outAdj) :
    vs.length = Fintype.card V := by
  classical
  have huniv : vs.toFinset = Finset.univ := by
    ext v; simp [hrep.vs_mem v]
  rw [← List.toFinset_card_of_nodup hrep.vs_nodup, huniv, Finset.card_univ]

/-- The sum of out-degrees over any permutation `ord` of `V` equals `|E|`. -/
theorem IsAdjRep.sum_outAdj_length [Fintype E] {G : Multidigraph V E} {vs : List V}
    {outAdj : V → List E} (hrep : IsAdjRep G vs outAdj)
    {ord : List V} (hnd : ord.Nodup) (hmem : ∀ v : V, v ∈ ord) :
    (ord.map fun u => (outAdj u).length).sum = Fintype.card E := by
  classical
  have hflat_nd : (ord.map outAdj).flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hl
      exact hrep.outAdj_nodup u
    · rw [List.pairwise_map]
      exact hnd.imp fun {u₁ u₂} hne e he₁ he₂ =>
        hne (((hrep.mem_outAdj_iff u₁ e).mp he₁).symm.trans ((hrep.mem_outAdj_iff u₂ e).mp he₂))
  have hflat_mem : ∀ e : E, e ∈ (ord.map outAdj).flatten := by
    intro e
    exact List.mem_flatten.mpr
      ⟨outAdj (G.src e), List.mem_map_of_mem (hmem (G.src e)),
        (hrep.mem_outAdj_iff (G.src e) e).mpr rfl⟩
  have hlen : (ord.map outAdj).flatten.length = (ord.map fun u => (outAdj u).length).sum := by
    rw [List.length_flatten, List.map_map]
    rfl
  have huniv : (ord.map outAdj).flatten.toFinset = Finset.univ := by
    ext e; simp [hflat_mem e]
  rw [← hlen, ← List.toFinset_card_of_nodup hflat_nd, huniv, Finset.card_univ]

/-- Every finite multidigraph admits a faithful adjacency-list representation. -/
theorem exists_isAdjRep [Finite V] [Finite E] (G : Multidigraph V E) :
    ∃ (vs : List V) (outAdj : V → List E), IsAdjRep G vs outAdj := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype E := Fintype.ofFinite E
  refine ⟨Finset.univ.toList, fun u => (Finset.univ.filter fun e => G.src e = u).toList,
    Finset.nodup_toList _, fun v => Finset.mem_toList.mpr (Finset.mem_univ v),
    fun u => Finset.nodup_toList _, fun u e => ?_⟩
  simp

/-- A topological ordering of a multidigraph `G`: a duplicate-free list of all vertices such that
every arc goes strictly forward in the list. -/
structure IsTopoOrder (G : Multidigraph V E) (ord : List V) : Prop where
  /-- No vertex is repeated. -/
  nodup : ord.Nodup
  /-- Every vertex appears in `ord`. -/
  mem : ∀ v : V, v ∈ ord
  /-- Every arc's source precedes its target in `ord`. -/
  arc_sublist : ∀ e : E, [G.src e, G.tgt e] <+ ord

/-- Position of a vertex strictly increases along every arc in a topological ordering. -/
theorem IsTopoOrder.idxOf_lt_of_arc [DecidableEq V] {G : Multidigraph V E} {ord : List V}
    (hord : IsTopoOrder G ord) (e : E) :
    ord.idxOf (G.src e) < ord.idxOf (G.tgt e) := by
  have haux : ∀ {l : List V} {a b : V}, l.Nodup → [a, b] <+ l → l.idxOf a < l.idxOf b := by
    intro l
    induction l with
    | nil => intro _ _ _ h; simp at h
    | cons x rest ih =>
      intro a b hnd hsub
      rw [List.nodup_cons] at hnd
      rcases List.sublist_cons_iff.mp hsub with h | ⟨r, hr, hrl⟩
      · have ha : x ≠ a := fun hxa => hnd.1 (hxa ▸ h.subset List.mem_cons_self)
        have hb : x ≠ b := fun hxb => hnd.1 (hxb ▸ h.subset (by simp))
        rw [List.idxOf_cons_ne _ ha, List.idxOf_cons_ne _ hb]
        exact Nat.succ_lt_succ (ih hnd.2 h)
      · obtain ⟨hxa, rfl⟩ : x = a ∧ r = [b] := by simpa using hr.symm
        subst hxa
        have hb : x ≠ b := fun hxb => hnd.1 (hxb ▸ List.singleton_sublist.mp hrl)
        rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hb]
        exact Nat.succ_pos _
  exact haux hord.nodup (hord.arc_sublist e)

/-- Position strictly increases along every nonempty reachability chain. -/
theorem IsTopoOrder.idxOf_lt_of_transGen [DecidableEq V] {G : Multidigraph V E} {ord : List V}
    (hord : IsTopoOrder G ord) {u v : V} (h : Relation.TransGen G.toDigraph.Adj u v) :
    ord.idxOf u < ord.idxOf v := by
  induction h with
  | single hab =>
    obtain ⟨e, rfl, rfl⟩ := (G.toDigraph_adj).mp hab
    exact hord.idxOf_lt_of_arc e
  | tail _ hbc ih =>
    obtain ⟨e, rfl, rfl⟩ := (G.toDigraph_adj).mp hbc
    exact ih.trans (hord.idxOf_lt_of_arc e)

/-- Position is nondecreasing along any reachability path `ReflTransGen`. -/
theorem IsTopoOrder.idxOf_le_of_reflTransGen [DecidableEq V] {G : Multidigraph V E} {ord : List V}
    (hord : IsTopoOrder G ord) {u v : V} (h : Relation.ReflTransGen G.toDigraph.Adj u v) :
    ord.idxOf u ≤ ord.idxOf v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih =>
    obtain ⟨e, rfl, rfl⟩ := (G.toDigraph_adj).mp hbc
    exact ih.trans (le_of_lt (hord.idxOf_lt_of_arc e))

/-- Any topological ordering certifies acyclicity of `G`. -/
theorem IsTopoOrder.isAcyclic {G : Multidigraph V E} {ord : List V}
    (hord : IsTopoOrder G ord) : G.IsAcyclic := by
  classical
  exact (G.isAcyclic_iff).mpr ⟨fun v hv => lt_irrefl _ (hord.idxOf_lt_of_transGen hv)⟩

/-- Vertex adjacency list induced by an arc adjacency list `outAdj`. -/
def vertAdj (G : Multidigraph V E) (outAdj : V → List E) (u : V) : List V :=
  (outAdj u).map G.tgt

theorem edge_vertAdj_iff {G : Multidigraph V E} {vs : List V} {outAdj : V → List E}
    (hrep : IsAdjRep G vs outAdj) {u v : V} :
    DFS.Edge (vertAdj G outAdj) u v ↔ G.toDigraph.Adj u v := by
  simp only [DFS.Edge, vertAdj, List.mem_map, hrep.mem_outAdj_iff, G.toDigraph_adj]

theorem isTopoOrder_iff_dfs {G : Multidigraph V E} {vs : List V} {outAdj : V → List E}
    (hrep : IsAdjRep G vs outAdj) (ord : List V) :
    IsTopoOrder G ord ↔ DFS.IsTopologicalOrder (vertAdj G outAdj) ord := by
  constructor
  · intro h
    refine ⟨h.nodup, h.mem, fun u v huv => ?_⟩
    obtain ⟨e, rfl, rfl⟩ := (G.toDigraph_adj).mp ((edge_vertAdj_iff hrep).mp huv)
    exact h.arc_sublist e
  · intro h
    refine ⟨h.nodup, h.mem, fun e => ?_⟩
    exact h.sublist (G.src e) (G.tgt e)
      ((edge_vertAdj_iff hrep).mpr ((G.toDigraph_adj).mpr ⟨e, rfl, rfl⟩))

/-! ### `TimeM ℕ`-instrumented DFS topological sort -/

/-- `TimeM ℕ`-instrumented DFS visit mirroring `Cslib.Algorithms.Lean.DFS.visit`, charging 1 tick
per recursive visit invocation. -/
def dfsVisitM [DecidableEq V] (adj : V → List V) :
    ℕ → V → DFS.State V → TimeM ℕ (DFS.State V)
  | 0, _, s => pure s
  | k + 1, u, s => do
    TimeM.tick 1
    if u ∈ s.visited then
      pure s
    else
      let t ← (adj u).foldlM (fun st w => dfsVisitM adj k w st) ⟨insert u s.visited, s.finished⟩
      pure ⟨t.visited, u :: t.finished⟩

/-- `TimeM ℕ`-instrumented topological sort via reverse DFS finishing order. -/
def topologicalSortDAG [DecidableEq V] (G : Multidigraph V E) (vs : List V)
    (outAdj : V → List E) : TimeM ℕ (List V) := do
  let adj := vertAdj G outAdj
  let st ← vs.foldlM (fun s u => dfsVisitM adj vs.length u s) ⟨∅, []⟩
  pure st.finished

private theorem foldlM_ret {α β : Type*} (f : α → β → TimeM ℕ α) (l : List β) (init : α) :
    (l.foldlM f init).ret = l.foldl (fun a b => (f a b).ret) init := by
  induction l generalizing init with
  | nil => simp [TimeM.ret_pure]
  | cons x rest ih =>
    simp only [List.foldlM_cons, List.foldl_cons, TimeM.ret_bind]
    exact ih (f init x).ret

private theorem dfsVisitM_ret [DecidableEq V] (adj : V → List V) :
    ∀ (k : ℕ) (u : V) (s : DFS.State V), (dfsVisitM adj k u s).ret = DFS.visit adj k u s
  | 0, _, _ => by simp [dfsVisitM, DFS.visit, TimeM.ret_pure]
  | k + 1, u, s => by
    simp only [dfsVisitM, DFS.visit, TimeM.ret_bind]
    by_cases hu : u ∈ s.visited
    · simp [hu, TimeM.ret_pure]
    · simp only [hu, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      have hfold :
          ((adj u).foldlM (fun st w => dfsVisitM adj k w st)
            ⟨insert u s.visited, s.finished⟩).ret =
          (adj u).foldl (fun st w => DFS.visit adj k w st) ⟨insert u s.visited, s.finished⟩ := by
        rw [foldlM_ret]
        congr 1
        funext st w
        exact dfsVisitM_ret adj k w st
      rw [hfold]

/-- `topologicalSortDAG` returns the exact same vertex ordering as
`Cslib.Algorithms.Lean.DFS.topologicalSort`. -/
theorem topologicalSortDAG_ret [DecidableEq V] (G : Multidigraph V E) (vs : List V)
    (outAdj : V → List E) :
    (topologicalSortDAG G vs outAdj).ret =
      DFS.topologicalSort (vertAdj G outAdj) vs := by
  simp only [topologicalSortDAG, DFS.topologicalSort, DFS.dfs, TimeM.ret_bind, TimeM.ret_pure]
  have hfold :
      (vs.foldlM (fun s u => dfsVisitM (vertAdj G outAdj) vs.length u s) ⟨∅, []⟩).ret =
        vs.foldl (fun s u => DFS.visit (vertAdj G outAdj) vs.length u s) ⟨∅, []⟩ := by
    rw [foldlM_ret]
    congr 1
    funext s u
    exact dfsVisitM_ret (vertAdj G outAdj) vs.length u s
  rw [hfold]

/-- On any acyclic multidigraph with faithful adjacency-list representation, `topologicalSortDAG`
produces a valid topological order. -/
theorem isTopoOrder_topologicalSortDAG [DecidableEq V] {G : Multidigraph V E} {vs : List V}
    {outAdj : V → List E} (hrep : IsAdjRep G vs outAdj) (hacyc : G.IsAcyclic) :
    IsTopoOrder G (topologicalSortDAG G vs outAdj).ret := by
  rw [topologicalSortDAG_ret, isTopoOrder_iff_dfs hrep,
    DFS.isTopologicalOrder_topologicalSort_iff hrep.vs_mem]
  have hrel : DFS.Edge (vertAdj G outAdj) = G.toDigraph.Adj := by
    funext u v
    exact propext (edge_vertAdj_iff hrep)
  rw [hrel]
  exact (G.isAcyclic_iff).mp hacyc

private theorem dfsVisitM_visited_subset_and_time [DecidableEq V] (adj : V → List V) :
    ∀ (k : ℕ) (u : V) (s : DFS.State V),
      s.visited ⊆ (dfsVisitM adj k u s).ret.visited ∧
      (dfsVisitM adj k u s).time ≤
        1 + ∑ v ∈ (dfsVisitM adj k u s).ret.visited \ s.visited, (adj v).length
  | 0, _, s => ⟨Finset.Subset.refl _, by simp [dfsVisitM, TimeM.time_pure]⟩
  | k + 1, u, s => by
    by_cases hu : u ∈ s.visited
    · simp [dfsVisitM, hu, TimeM.time_tick]
    · have hfold : ∀ (l : List V) (st : DFS.State V),
          st.visited ⊆ (l.foldlM (fun t w => dfsVisitM adj k w t) st).ret.visited ∧
          (l.foldlM (fun t w => dfsVisitM adj k w t) st).time ≤
            l.length + ∑ v ∈ (l.foldlM (fun t w => dfsVisitM adj k w t) st).ret.visited \
              st.visited, (adj v).length := by
        intro l
        induction l with
        | nil =>
          intro st
          simp [TimeM.ret_pure, TimeM.time_pure]
        | cons w rest ih =>
          intro st
          simp only [List.foldlM_cons, TimeM.ret_bind, TimeM.time_bind, List.length_cons]
          have h1 := dfsVisitM_visited_subset_and_time adj k w st
          have h2 := ih (dfsVisitM adj k w st).ret
          refine ⟨h1.1.trans h2.1, ?_⟩
          set s₁ := (dfsVisitM adj k w st).ret.visited
          set s₂ := (rest.foldlM (fun t z => dfsVisitM adj k z t)
            (dfsVisitM adj k w st).ret).ret.visited
          have hdisj : Disjoint (s₁ \ st.visited) (s₂ \ s₁) := by
            rw [Finset.disjoint_left]
            intro x hx₁ hx₂
            exact (Finset.mem_sdiff.mp hx₂).2 (Finset.mem_sdiff.mp hx₁).1
          have hunion : (s₁ \ st.visited) ∪ (s₂ \ s₁) = s₂ \ st.visited := by
            ext x
            simp only [Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro (⟨hx1, hns⟩ | ⟨hx2, hxns1⟩)
              · exact ⟨h2.1 hx1, hns⟩
              · exact ⟨hx2, fun hs => hxns1 (h1.1 hs)⟩
            · rintro ⟨hx2, hns⟩
              by_cases hx1 : x ∈ s₁
              · exact Or.inl ⟨hx1, hns⟩
              · exact Or.inr ⟨hx2, hx1⟩
          have hsum :
              ∑ v ∈ s₁ \ st.visited, (adj v).length + ∑ v ∈ s₂ \ s₁, (adj v).length =
                ∑ v ∈ s₂ \ st.visited, (adj v).length := by
            rw [← Finset.sum_union hdisj, hunion]
          omega
      have hf := hfold (adj u) ⟨insert u s.visited, s.finished⟩
      simp only [dfsVisitM, hu, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
        TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      set tVis := ((adj u).foldlM (fun st w => dfsVisitM adj k w st)
        ⟨insert u s.visited, s.finished⟩).ret.visited
      have hsub_u : s.visited ⊆ insert u s.visited := Finset.subset_insert u s.visited
      have hu_in : u ∈ tVis := hf.1 (Finset.mem_insert_self u s.visited)
      have hsplit : tVis \ s.visited = insert u (tVis \ insert u s.visited) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨hxt, hxns⟩
          by_cases hxu : x = u
          · exact Or.inl hxu
          · exact Or.inr ⟨hxt, fun h => h.elim hxu hxns⟩
        · rintro (rfl | ⟨hxt, hxni⟩)
          · exact ⟨hu_in, hu⟩
          · exact ⟨hxt, fun hxs => hxni (Or.inr hxs)⟩
      have hu_not_sdiff : u ∉ tVis \ insert u s.visited := by simp
      have hsum : ∑ v ∈ tVis \ s.visited, (adj v).length =
          (adj u).length + ∑ v ∈ tVis \ insert u s.visited, (adj v).length := by
        rw [hsplit, Finset.sum_insert hu_not_sdiff]
      have htime : ((adj u).foldlM (fun st w => dfsVisitM adj k w st)
          ⟨insert u s.visited, s.finished⟩).time ≤
          (adj u).length + ∑ v ∈ tVis \ insert u s.visited, (adj v).length := hf.2
      exact ⟨hsub_u.trans hf.1, by omega⟩

/-- Exact linear-time operation bound for `topologicalSortDAG`: at most `|V| + |A|` ticks. -/
theorem topologicalSortDAG_time_le [DecidableEq V] [Fintype V] [Fintype E]
    {G : Multidigraph V E} {vs : List V} {outAdj : V → List E}
    (hrep : IsAdjRep G vs outAdj) :
    (topologicalSortDAG G vs outAdj).time ≤ Fintype.card V + Fintype.card E := by
  let adj := vertAdj G outAdj
  have hfold : ∀ (l : List V) (st : DFS.State V),
      st.visited ⊆ (l.foldlM (fun t u => dfsVisitM adj vs.length u t) st).ret.visited ∧
      (l.foldlM (fun t u => dfsVisitM adj vs.length u t) st).time ≤
        l.length + ∑ v ∈ (l.foldlM (fun t u => dfsVisitM adj vs.length u t) st).ret.visited \
          st.visited, (adj v).length := by
    intro l
    induction l with
    | nil =>
      intro st
      simp [TimeM.ret_pure, TimeM.time_pure]
    | cons u rest ih =>
      intro st
      simp only [List.foldlM_cons, TimeM.ret_bind, TimeM.time_bind, List.length_cons]
      have h1 := dfsVisitM_visited_subset_and_time adj vs.length u st
      have h2 := ih (dfsVisitM adj vs.length u st).ret
      refine ⟨h1.1.trans h2.1, ?_⟩
      set s₁ := (dfsVisitM adj vs.length u st).ret.visited
      set s₂ := (rest.foldlM (fun t z => dfsVisitM adj vs.length z t)
        (dfsVisitM adj vs.length u st).ret).ret.visited
      have hdisj : Disjoint (s₁ \ st.visited) (s₂ \ s₁) := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        exact (Finset.mem_sdiff.mp hx₂).2 (Finset.mem_sdiff.mp hx₁).1
      have hunion : (s₁ \ st.visited) ∪ (s₂ \ s₁) = s₂ \ st.visited := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (⟨hx1, hns⟩ | ⟨hx2, hxns1⟩)
          · exact ⟨h2.1 hx1, hns⟩
          · exact ⟨hx2, fun hs => hxns1 (h1.1 hs)⟩
        · rintro ⟨hx2, hns⟩
          by_cases hx1 : x ∈ s₁
          · exact Or.inl ⟨hx1, hns⟩
          · exact Or.inr ⟨hx2, hx1⟩
      have hsum :
          ∑ v ∈ s₁ \ st.visited, (adj v).length + ∑ v ∈ s₂ \ s₁, (adj v).length =
            ∑ v ∈ s₂ \ st.visited, (adj v).length := by
        rw [← Finset.sum_union hdisj, hunion]
      omega
  have hf := (hfold vs ⟨∅, []⟩).2
  have hsum_le :
      ∑ v ∈ (vs.foldlM (fun t u => dfsVisitM adj vs.length u t) ⟨∅, []⟩).ret.visited \ ∅,
        (adj v).length ≤ ∑ v : V, (adj v).length :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hsum_univ : ∑ v : V, (adj v).length = Fintype.card E := by
    have hcard := hrep.sum_outAdj_length hrep.vs_nodup hrep.vs_mem
    have hEq : (vs.map fun u => (outAdj u).length).sum = ∑ v : V, (adj v).length := by
      have huniv : vs.toFinset = Finset.univ := by ext v; simp [hrep.vs_mem v]
      rw [← huniv, List.sum_toFinset _ hrep.vs_nodup]
      simp [adj, vertAdj]
    omega
  simp only [topologicalSortDAG, TimeM.time_bind, TimeM.time_pure, add_zero]
  have hlen : vs.length = Fintype.card V := hrep.length_vs
  rw [Finset.sdiff_empty] at hf hsum_le
  exact le_trans hf (by omega)

end GraphRep

/-! ### Constrained Shortest Path (`CSP`) dynamic program on DAGs (`TimeM ℕ`) -/

section CSPDAG

variable {V E W : Type*} [DecidableEq V] [LinearOrder W] [AddCommMonoid W] [IsOrderedAddMonoid W]

/-- Relax a single arc `e` at time budget `τ` in the CSP table `dp`, charging 1 tick. -/
def cspRelaxAt (G : Multidigraph V E) (c : E → W) (t : E → ℕ) (e : E) (τ : ℕ)
    (dp : V → ℕ → WithTop W) : TimeM ℕ (V → ℕ → WithTop W) := do
  TimeM.tick 1
  if t e ≤ τ then
    let cand := dp (G.src e) (τ - t e) + (c e : WithTop W)
    let v := G.tgt e
    pure fun x r => if x = v ∧ r = τ then min (dp v τ) cand else dp x r
  else
    pure dp

/-- Relax arc `e` across all time budgets `0, 1, …, T`. -/
def cspRelaxArc (G : Multidigraph V E) (c : E → W) (t : E → ℕ) (T : ℕ) (e : E)
    (dp : V → ℕ → WithTop W) : TimeM ℕ (V → ℕ → WithTop W) :=
  (List.range (T + 1)).foldlM (fun d τ => cspRelaxAt G c t e τ d) dp

/-- Process vertex `u` in topological order by relaxing all outgoing arcs in `outAdj u`. -/
def cspProcessVertex (G : Multidigraph V E) (outAdj : V → List E) (c : E → W) (t : E → ℕ)
    (T : ℕ) (dp : V → ℕ → WithTop W) (u : V) : TimeM ℕ (V → ℕ → WithTop W) := do
  TimeM.tick 1
  (outAdj u).foldlM (fun d e => cspRelaxArc G c t T e d) dp

/-- **DAG Constrained Shortest Path (`cspDAG`)**: dynamic program along a topological ordering `ord`
computing, for every vertex `v` and budget `τ ≤ T`, the minimum cost of an `s`–`v` path of
transition time `≤ τ` (or `⊤` if none exists). Supports zero-time arcs and arbitrary costs. -/
def cspDAG (G : Multidigraph V E) (outAdj : V → List E) (ord : List V)
    (c : E → W) (t : E → ℕ) (s : V) (T : ℕ) : TimeM ℕ (V → ℕ → WithTop W) :=
  let init : V → ℕ → WithTop W := fun v _ => if v = s then (0 : W) else ⊤
  ord.foldlM (cspProcessVertex G outAdj c t T) init

omit [IsOrderedAddMonoid W] in
private theorem cspRelaxAt_time (G : Multidigraph V E) (c : E → W) (t : E → ℕ) (e : E) (τ : ℕ)
    (dp : V → ℕ → WithTop W) :
    (cspRelaxAt G c t e τ dp).time = 1 := by
  unfold cspRelaxAt
  by_cases h : t e ≤ τ <;> simp [h, TimeM.time_tick]

omit [IsOrderedAddMonoid W] in
private theorem cspRelaxArc_time (G : Multidigraph V E) (c : E → W) (t : E → ℕ) (T : ℕ) (e : E)
    (dp : V → ℕ → WithTop W) :
    (cspRelaxArc G c t T e dp).time = T + 1 := by
  have haux : ∀ (l : List ℕ) (d : V → ℕ → WithTop W),
      (l.foldlM (fun d τ => cspRelaxAt G c t e τ d) d).time = l.length := by
    intro l
    induction l with
    | nil => intro d; simp [TimeM.time_pure]
    | cons τ rest ih =>
      intro d
      simp only [List.foldlM_cons, TimeM.time_bind, cspRelaxAt_time, ih, List.length_cons]
      omega
  simpa [cspRelaxArc] using haux (List.range (T + 1)) dp

omit [IsOrderedAddMonoid W] in
private theorem cspProcessVertex_time (G : Multidigraph V E) (outAdj : V → List E) (c : E → W)
    (t : E → ℕ) (T : ℕ) (dp : V → ℕ → WithTop W) (u : V) :
    (cspProcessVertex G outAdj c t T dp u).time = 1 + (outAdj u).length * (T + 1) := by
  have haux : ∀ (l : List E) (d : V → ℕ → WithTop W),
      (l.foldlM (fun d e => cspRelaxArc G c t T e d) d).time = l.length * (T + 1) := by
    intro l
    induction l with
    | nil => intro d; simp [TimeM.time_pure]
    | cons e rest ih =>
      intro d
      simp only [List.foldlM_cons, TimeM.time_bind, cspRelaxArc_time, ih, List.length_cons]
      ring
  simp only [cspProcessVertex, TimeM.time_bind, TimeM.time_tick, haux]

omit [IsOrderedAddMonoid W] in
/-- Exact operation count of `cspDAG`: `|V| + |A| · (T + 1)` ticks. -/
theorem cspDAG_time [Fintype V] [Fintype E] {G : Multidigraph V E} {vs : List V}
    {outAdj : V → List E} (hrep : IsAdjRep G vs outAdj) {ord : List V}
    (hord : IsTopoOrder G ord) (c : E → W) (t : E → ℕ) (s : V) (T : ℕ) :
    (cspDAG G outAdj ord c t s T).time = Fintype.card V + Fintype.card E * (T + 1) := by
  have haux : ∀ (l : List V) (d : V → ℕ → WithTop W),
      (l.foldlM (cspProcessVertex G outAdj c t T) d).time =
        l.length + (l.map fun u => (outAdj u).length).sum * (T + 1) := by
    intro l
    induction l with
    | nil => intro d; simp [TimeM.time_pure]
    | cons u rest ih =>
      intro d
      simp only [List.foldlM_cons, TimeM.time_bind, cspProcessVertex_time, ih,
        List.length_cons, List.map_cons, List.sum_cons]
      ring
  rw [cspDAG, haux]
  have hlen : ord.length = Fintype.card V := by
    classical
    have huniv : ord.toFinset = Finset.univ := by ext v; simp [hord.mem v]
    rw [← List.toFinset_card_of_nodup hord.nodup, huniv, Finset.card_univ]
  rw [hlen, hrep.sum_outAdj_length hord.nodup hord.mem]

/-! #### Correctness of `cspDAG` -/

private def CSPSound (G : Multidigraph V E) (c : E → W) (t : E → ℕ) (s : V)
    (dp : V → ℕ → WithTop W) : Prop :=
  ∀ v τ (w : W), dp v τ = (w : WithTop W) →
    ∃ q, G.IsCSPFeasible t s v τ q ∧ Multidigraph.pathCost c q = w

omit [IsOrderedAddMonoid W] in
private theorem cspRelaxAt_le (G : Multidigraph V E) (c : E → W) (t : E → ℕ) (e : E) (τ : ℕ)
    (dp : V → ℕ → WithTop W) (x : V) (r : ℕ) :
    (cspRelaxAt G c t e τ dp).ret x r ≤ dp x r := by
  unfold cspRelaxAt
  by_cases h₁ : t e ≤ τ
  · simp only [h₁, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
    split_ifs with h₂
    · obtain ⟨rfl, rfl⟩ := h₂
      exact min_le_left _ _
    · exact le_rfl
  · simp [h₁]

omit [IsOrderedAddMonoid W] in
private theorem cspRelaxAt_apply_le (G : Multidigraph V E) (c : E → W) (t : E → ℕ) (e : E)
    {τ : ℕ} (hτ : t e ≤ τ) (dp : V → ℕ → WithTop W) :
    (cspRelaxAt G c t e τ dp).ret (G.tgt e) τ ≤ dp (G.src e) (τ - t e) + (c e : WithTop W) := by
  unfold cspRelaxAt
  simp [hτ]

omit [IsOrderedAddMonoid W] in
private theorem cspRelaxAt_sound {G : Multidigraph V E} (hacyc : G.IsAcyclic)
    (c : E → W) (t : E → ℕ) (s : V) (e : E) (τ : ℕ) {dp : V → ℕ → WithTop W}
    (hsound : CSPSound G c t s dp) :
    CSPSound G c t s (cspRelaxAt G c t e τ dp).ret := by
  intro x r w hw
  unfold cspRelaxAt at hw
  simp only [TimeM.ret_bind] at hw
  by_cases hte : t e ≤ τ
  · simp only [hte, ↓reduceIte, TimeM.ret_pure] at hw
    by_cases hxr : x = G.tgt e ∧ r = τ
    · obtain ⟨rfl, rfl⟩ := hxr
      simp only [and_self, ↓reduceIte] at hw
      rcases le_total (dp (G.tgt e) r) (dp (G.src e) (r - t e) + (c e : WithTop W)) with hle | hle
      · rw [min_eq_left hle] at hw
        exact hsound (G.tgt e) r w hw
      · rw [min_eq_right hle] at hw
        cases hsrc : dp (G.src e) (r - t e) with
        | top =>
          rw [hsrc, WithTop.top_add] at hw
          exact absurd hw (by simp)
        | coe w₁ =>
          rw [hsrc, ← WithTop.coe_add] at hw
          have heq : w₁ + c e = w := WithTop.coe_inj.mp hw
          obtain ⟨q₁, hq₁, hq₁c⟩ := hsound (G.src e) (r - t e) w₁ hsrc
          obtain ⟨hq₁dp, hq₁t⟩ := (G.isCSPFeasible_iff t s (G.src e) (r - t e) q₁).mp hq₁
          refine ⟨q₁ ++ [e], (G.isCSPFeasible_iff t s (G.tgt e) r (q₁ ++ [e])).mpr
            ⟨hacyc.isDipath_append hq₁dp (hacyc.isDipath_singleton e), ?_⟩, ?_⟩
          · simp only [Multidigraph.pathTime_append, Multidigraph.pathTime_cons,
              Multidigraph.pathTime_nil, add_zero]
            omega
          · simp only [Multidigraph.pathCost_append, Multidigraph.pathCost_cons,
              Multidigraph.pathCost_nil, add_zero, hq₁c, heq]
    · simp only [hxr, ↓reduceIte] at hw
      exact hsound x r w hw
  · simp only [hte, ↓reduceIte, TimeM.ret_pure] at hw
    exact hsound x r w hw

omit [IsOrderedAddMonoid W] in
private theorem cspRelaxAt_eq_of_ne_tgt (G : Multidigraph V E) (c : E → W) (t : E → ℕ) (e : E)
    (τ : ℕ) (dp : V → ℕ → WithTop W) {x : V} (hx : x ≠ G.tgt e) (r : ℕ) :
    (cspRelaxAt G c t e τ dp).ret x r = dp x r := by
  unfold cspRelaxAt
  simp only [TimeM.ret_bind]
  split_ifs <;> simp [TimeM.ret_pure, hx]

omit [IsOrderedAddMonoid W] in
private theorem cspRelaxArc_le (G : Multidigraph V E) (c : E → W) (t : E → ℕ) (T : ℕ) (e : E)
    (dp : V → ℕ → WithTop W) (x : V) (r : ℕ) :
    (cspRelaxArc G c t T e dp).ret x r ≤ dp x r := by
  have haux : ∀ (l : List ℕ) (d : V → ℕ → WithTop W),
      (l.foldlM (fun d τ => cspRelaxAt G c t e τ d) d).ret x r ≤ d x r := by
    intro l
    induction l with
    | nil => intro d; simp [TimeM.ret_pure]
    | cons τ rest ih =>
      intro d
      simp only [List.foldlM_cons, TimeM.ret_bind]
      exact (ih _).trans (cspRelaxAt_le G c t e τ d x r)
  exact haux (List.range (T + 1)) dp

omit [IsOrderedAddMonoid W] in
private theorem cspRelaxArc_eq_of_ne_tgt (G : Multidigraph V E) (c : E → W) (t : E → ℕ) (T : ℕ)
    (e : E) (dp : V → ℕ → WithTop W) {x : V} (hx : x ≠ G.tgt e) (r : ℕ) :
    (cspRelaxArc G c t T e dp).ret x r = dp x r := by
  have haux : ∀ (l : List ℕ) (d : V → ℕ → WithTop W),
      (l.foldlM (fun d τ => cspRelaxAt G c t e τ d) d).ret x r = d x r := by
    intro l
    induction l with
    | nil => intro d; simp [TimeM.ret_pure]
    | cons τ rest ih =>
      intro d
      simp only [List.foldlM_cons, TimeM.ret_bind]
      rw [ih, cspRelaxAt_eq_of_ne_tgt G c t e τ d hx r]
  exact haux (List.range (T + 1)) dp

omit [IsOrderedAddMonoid W] in
private theorem cspRelaxArc_apply_le {G : Multidigraph V E} (hacyc : G.IsAcyclic)
    (c : E → W) (t : E → ℕ) (T : ℕ) (e : E) (dp : V → ℕ → WithTop W)
    {τ : ℕ} (hτT : τ ≤ T) (hte : t e ≤ τ) :
    (cspRelaxArc G c t T e dp).ret (G.tgt e) τ ≤ dp (G.src e) (τ - t e) + (c e : WithTop W) := by
  have haux : ∀ (l : List ℕ) (d : V → ℕ → WithTop W), τ ∈ l →
      (l.foldlM (fun d r => cspRelaxAt G c t e r d) d).ret (G.tgt e) τ ≤
        d (G.src e) (τ - t e) + (c e : WithTop W) := by
    intro l
    induction l with
    | nil => intro _ hmem; simp at hmem
    | cons r rest ih =>
      intro d hmem
      simp only [List.foldlM_cons, TimeM.ret_bind]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have hle : ∀ (m : List ℕ) (d' : V → ℕ → WithTop W),
            (m.foldlM (fun d' r' => cspRelaxAt G c t e r' d') d').ret (G.tgt e) τ ≤
              d' (G.tgt e) τ := by
          intro m
          induction m with
          | nil => intro d'; simp [TimeM.ret_pure]
          | cons r' m' ihm =>
            intro d'
            simp only [List.foldlM_cons, TimeM.ret_bind]
            exact (ihm _).trans (cspRelaxAt_le G c t e r' d' (G.tgt e) τ)
        exact (hle rest _).trans (cspRelaxAt_apply_le G c t e hte d)
      · have hsrc_eq : (cspRelaxAt G c t e r d).ret (G.src e) (τ - t e) =
            d (G.src e) (τ - t e) :=
          cspRelaxAt_eq_of_ne_tgt G c t e r d (hacyc.src_ne_tgt e) (τ - t e)
        simpa [hsrc_eq] using ih (cspRelaxAt G c t e r d).ret hrest
  exact haux (List.range (T + 1)) dp (List.mem_range.mpr (Nat.lt_succ_of_le hτT))

omit [IsOrderedAddMonoid W] in
private theorem cspRelaxArc_sound {G : Multidigraph V E} (hacyc : G.IsAcyclic)
    (c : E → W) (t : E → ℕ) (s : V) (T : ℕ) (e : E) {dp : V → ℕ → WithTop W}
    (hsound : CSPSound G c t s dp) :
    CSPSound G c t s (cspRelaxArc G c t T e dp).ret := by
  have haux : ∀ (l : List ℕ) (d : V → ℕ → WithTop W),
      CSPSound G c t s d →
      CSPSound G c t s (l.foldlM (fun d τ => cspRelaxAt G c t e τ d) d).ret := by
    intro l
    induction l with
    | nil => intro d hd; simpa [TimeM.ret_pure] using hd
    | cons τ rest ih =>
      intro d hd
      simp only [List.foldlM_cons, TimeM.ret_bind]
      exact ih _ (cspRelaxAt_sound hacyc c t s e τ hd)
  exact haux (List.range (T + 1)) dp hsound

omit [IsOrderedAddMonoid W] in
private theorem cspProcessVertex_le (G : Multidigraph V E) (outAdj : V → List E)
    (c : E → W) (t : E → ℕ) (T : ℕ) (dp : V → ℕ → WithTop W) (u x : V) (r : ℕ) :
    (cspProcessVertex G outAdj c t T dp u).ret x r ≤ dp x r := by
  have haux : ∀ (l : List E) (d : V → ℕ → WithTop W),
      (l.foldlM (fun d e => cspRelaxArc G c t T e d) d).ret x r ≤ d x r := by
    intro l
    induction l with
    | nil => intro d; simp [TimeM.ret_pure]
    | cons e rest ih =>
      intro d
      simp only [List.foldlM_cons, TimeM.ret_bind]
      exact (ih _).trans (cspRelaxArc_le G c t T e d x r)
  simpa [cspProcessVertex, TimeM.ret_bind, TimeM.ret_tick] using haux (outAdj u) dp

omit [IsOrderedAddMonoid W] in
private theorem cspProcessVertex_apply_le {G : Multidigraph V E} {vs : List V}
    {outAdj : V → List E} (hrep : IsAdjRep G vs outAdj) (hacyc : G.IsAcyclic)
    (c : E → W) (t : E → ℕ) (T : ℕ) (dp : V → ℕ → WithTop W)
    {u : V} {e : E} (he : G.src e = u) {τ : ℕ} (hτT : τ ≤ T) (hte : t e ≤ τ) :
    (cspProcessVertex G outAdj c t T dp u).ret (G.tgt e) τ ≤
      dp u (τ - t e) + (c e : WithTop W) := by
  have haux : ∀ (l : List E) (d : V → ℕ → WithTop W),
      (∀ e' ∈ l, G.src e' = u) → e ∈ l →
      (l.foldlM (fun d e' => cspRelaxArc G c t T e' d) d).ret (G.tgt e) τ ≤
        d u (τ - t e) + (c e : WithTop W) := by
    intro l
    induction l with
    | nil => intro _ _ hmem; simp at hmem
    | cons e' rest ih =>
      intro d hall hmem
      simp only [List.foldlM_cons, TimeM.ret_bind]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have hle : ∀ (m : List E) (d' : V → ℕ → WithTop W),
            (m.foldlM (fun d' a => cspRelaxArc G c t T a d') d').ret (G.tgt e) τ ≤
              d' (G.tgt e) τ := by
          intro m
          induction m with
          | nil => intro d'; simp [TimeM.ret_pure]
          | cons a m' ihm =>
            intro d'
            simp only [List.foldlM_cons, TimeM.ret_bind]
            exact (ihm _).trans (cspRelaxArc_le G c t T a d' (G.tgt e) τ)
        exact (hle rest _).trans (he ▸ cspRelaxArc_apply_le hacyc c t T e d hτT hte)
      · have he'_src : G.src e' = u := hall e' List.mem_cons_self
        have hu_ne : u ≠ G.tgt e' := he'_src ▸ hacyc.src_ne_tgt e'
        have hu_eq : (cspRelaxArc G c t T e' d).ret u (τ - t e) = d u (τ - t e) :=
          cspRelaxArc_eq_of_ne_tgt G c t T e' d hu_ne (τ - t e)
        simpa [hu_eq] using ih (cspRelaxArc G c t T e' d).ret
          (fun a ha => hall a (List.mem_cons_of_mem e' ha)) hrest
  simpa [cspProcessVertex, TimeM.ret_bind, TimeM.ret_tick] using
    haux (outAdj u) dp (fun e' he' => (hrep.mem_outAdj_iff u e').mp he')
      ((hrep.mem_outAdj_iff u e).mpr he)

omit [IsOrderedAddMonoid W] in
private theorem cspProcessVertex_sound {G : Multidigraph V E} (hacyc : G.IsAcyclic)
    (outAdj : V → List E) (c : E → W) (t : E → ℕ) (s : V) (T : ℕ) (u : V)
    {dp : V → ℕ → WithTop W} (hsound : CSPSound G c t s dp) :
    CSPSound G c t s (cspProcessVertex G outAdj c t T dp u).ret := by
  have haux : ∀ (l : List E) (d : V → ℕ → WithTop W),
      CSPSound G c t s d →
      CSPSound G c t s (l.foldlM (fun d e => cspRelaxArc G c t T e d) d).ret := by
    intro l
    induction l with
    | nil => intro d hd; simpa [TimeM.ret_pure] using hd
    | cons e rest ih =>
      intro d hd
      simp only [List.foldlM_cons, TimeM.ret_bind]
      exact ih _ (cspRelaxArc_sound hacyc c t s T e hd)
  simpa [cspProcessVertex, TimeM.ret_bind, TimeM.ret_tick] using haux (outAdj u) dp hsound

omit [DecidableEq V] in
/-- Split a nonempty dipath `q` from `s` to `v` into its prefix `q_init` and last arc `e_last`. -/
private theorem isDipath_dropLast_concat {G : Multidigraph V E} {s v : V} {q : List E}
    (hq : G.IsDipath s v q) (hne : q ≠ []) :
    ∃ (qInit : List E) (eLast : E),
      q = qInit ++ [eLast] ∧ G.IsDipath s (G.src eLast) qInit ∧ G.tgt eLast = v := by
  have hsplit : q = q.dropLast ++ [q.getLast hne] := (List.dropLast_append_getLast hne).symm
  set eLast := q.getLast hne
  set qInit := q.dropLast
  have htgt : G.tgt eLast = v := hq.2.2.2.2 eLast (List.getLast?_eq_some_getLast hne)
  have hnd : (s :: qInit.map G.tgt).Nodup := by
    have hsub : (s :: qInit.map G.tgt) <+ (s :: q.map G.tgt) := by
      rw [hsplit, List.map_append]
      exact List.Sublist.cons_cons s (List.sublist_append_left _ _)
    exact hq.2.1.sublist hsub
  have hchain : qInit.IsChain (fun a b => G.tgt a = G.src b) := by
    have hch := hq.1
    rw [hsplit] at hch
    exact (List.isChain_append.mp hch).1
  have hhd : ∀ e ∈ qInit.head?, G.src e = s := by
    intro e he
    have : e ∈ q.head? := by
      rw [hsplit]
      cases hqI : qInit with
      | nil => simp only [hqI, List.head?_nil, Option.not_mem_none] at he
      | cons a rest =>
        simp only [hqI, List.head?_cons, List.cons_append] at he ⊢
        exact he
    exact hq.2.2.1 e this
  have hnil : qInit = [] → s = G.src eLast := by
    intro hI
    have hq_eq : q = [eLast] := by simpa [hI] using hsplit
    exact (hq.2.2.1 eLast (by simp [hq_eq])).symm
  have hlt : ∀ e ∈ qInit.getLast?, G.tgt e = G.src eLast := by
    intro e he
    have hch := hq.1
    rw [hsplit] at hch
    exact (List.isChain_append.mp hch).2.2 e he eLast rfl
  exact ⟨qInit, eLast, hsplit, ⟨hchain, hnd, hhd, hnil, hlt⟩, htgt⟩

omit [DecidableEq V] in
private theorem transGen_of_transGen_reflTransGen {r : V → V → Prop} {a b c : V}
    (h₁ : Relation.TransGen r a b) (h₂ : Relation.ReflTransGen r b c) :
    Relation.TransGen r a c := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hxy ih => exact ih.tail hxy

omit [DecidableEq V] [LinearOrder W] [AddCommMonoid W] [IsOrderedAddMonoid W] in
/-- In a topological prefix `pref ++ [u]`, if the last arc `eLast` of `q = qInit ++ [eLast]` has
`G.src eLast ∈ pref`, then every arc of `q` has source in `pref`. -/
private theorem prefix_arcs_of_last_in_prefix {G : Multidigraph V E} {ord pref suff : List V}
    (hord : IsTopoOrder G ord) {u : V} (hEq : ord = pref ++ [u] ++ suff)
    {s : V} {q qInit : List E} {eLast : E}
    (hqEq : q = qInit ++ [eLast]) (hqInit : G.IsDipath s (G.src eLast) qInit)
    (hpref : ∀ e ∈ q, G.src e ∈ pref ++ [u]) (hsrc_pref : G.src eLast ∈ pref) :
    ∀ e ∈ q, G.src e ∈ pref := by
  classical
  have hnd : ord.Nodup := hord.nodup
  rw [hEq] at hnd
  have hu_not_pref : u ∉ pref := by
    have hnd' := (List.nodup_append.mp hnd).1
    have hnd'' := List.nodup_append.mp hnd'
    exact fun h => hnd''.2.2 u h u List.mem_cons_self rfl
  have hidx_u : ord.idxOf u = pref.length := by
    rw [hEq, List.append_assoc, List.idxOf_append_of_notMem hu_not_pref,
      List.singleton_append, List.idxOf_cons_self]
    omega
  intro e he
  rcases List.mem_append.mp (hpref e he) with hp | hu
  · exact hp
  · have heu : G.src e = u := by simpa using hu
    rw [hqEq] at he
    rcases List.mem_append.mp he with heInit | heLast
    · obtain ⟨_, qb, _, _, hqb⟩ := hqInit.split_at_vertex (hqInit.src_mem_vertices e heInit)
      have hne' : qb ≠ [] := fun hnil =>
        hu_not_pref (heu ▸ (hqb.2.2.2.1 hnil) ▸ hsrc_pref)
      have hlt : ord.idxOf u < ord.idxOf (G.src eLast) :=
        heu ▸ hord.idxOf_lt_of_transGen (hqb.isArcWalk.transGen_of_ne_nil hne')
      have hidx_pref : ord.idxOf (G.src eLast) < pref.length := by
        rw [hEq, List.append_assoc, List.idxOf_append_of_mem hsrc_pref]
        exact List.idxOf_lt_length_of_mem hsrc_pref
      omega
    · have heEq : e = eLast := by simpa using heLast
      exact absurd (heu ▸ heEq ▸ hsrc_pref) hu_not_pref

omit [DecidableEq V] [LinearOrder W] [AddCommMonoid W] [IsOrderedAddMonoid W] in
/-- In a topological prefix `pref ++ [u]`, if the last arc `eLast` of `q = qInit ++ [eLast]`
leaves `u`, then every arc of `qInit` has source strictly inside `pref`. -/
private theorem prefix_init_arcs_of_last_eq {G : Multidigraph V E} (hacyc : G.IsAcyclic)
    {pref : List V} {u s : V} {q qInit : List E} {eLast : E}
    (hqEq : q = qInit ++ [eLast]) (hqInit : G.IsDipath s (G.src eLast) qInit)
    (hpref : ∀ e ∈ q, G.src e ∈ pref ++ [u]) (hsrc_eq : G.src eLast = u) :
    ∀ e ∈ qInit, G.src e ∈ pref := by
  intro e he
  rcases List.mem_append.mp (hpref e (by rw [hqEq]; exact List.mem_append_left _ he)) with hp | hu
  · exact hp
  · have heu : G.src e = u := by simpa using hu
    obtain ⟨_, qb, _, _, hqb⟩ := hqInit.split_at_vertex (hqInit.src_mem_vertices e he)
    have hne' : qb ≠ [] := by
      intro hnil
      have hse_eq : G.src e = G.src eLast := hqb.2.2.2.1 hnil
      have hreach₁ : Relation.TransGen G.toDigraph.Adj (G.src e) (G.tgt e) :=
        Relation.TransGen.single ((G.toDigraph_adj).mpr ⟨e, rfl, rfl⟩)
      obtain ⟨_, qc, _, _, hqc⟩ :=
        hqInit.split_at_vertex (List.mem_cons_of_mem s (List.mem_map_of_mem he))
      exact hacyc.irrefl (G.src e)
        (transGen_of_transGen_reflTransGen hreach₁ (hse_eq ▸ hqc.reflTransGen))
    have hcyc : Relation.TransGen G.toDigraph.Adj (G.src e) (G.src e) := by
      have h1 := hqb.isArcWalk.transGen_of_ne_nil hne'
      rwa [hsrc_eq, ← heu] at h1
    exact False.elim (hacyc.irrefl (G.src e) hcyc)

/-- **Correctness of `cspDAG`**: on any finite acyclic multidigraph with faithful adjacency-list
representation and topological order `ord`, `(cspDAG G outAdj ord c t s T).ret v τ` is the exact
minimum cost of an `s`–`v` path of transition time `≤ τ`, for every vertex `v` and every
`τ ≤ T`. -/
theorem cspDAG_correct {G : Multidigraph V E} {vs : List V} {outAdj : V → List E}
    (hrep : IsAdjRep G vs outAdj) {ord : List V} (hord : IsTopoOrder G ord)
    (c : E → W) (t : E → ℕ) (s : V) (T : ℕ) (v : V) {τ : ℕ} (hτ : τ ≤ T) :
    G.IsMinCSPCost c t s v τ ((cspDAG G outAdj ord c t s T).ret v τ) := by
  have hacyc : G.IsAcyclic := hord.isAcyclic
  let init : V → ℕ → WithTop W := fun x _ => if x = s then (0 : W) else ⊤
  have hinit_sound : CSPSound G c t s init := by
    intro x r w hw
    simp only [init] at hw
    by_cases hxs : x = s
    · subst hxs
      simp only [↓reduceIte, WithTop.coe_inj] at hw
      exact ⟨[], (G.isCSPFeasible_iff t x x r []).mpr ⟨(G.isDipath_nil_iff).mpr rfl, by simp⟩,
        by simp [hw]⟩
    · simp only [hxs, ↓reduceIte] at hw
      exact absurd hw (by simp)
  have hinv : ∀ (pref suff : List V), ord = pref ++ suff →
      let dp := (pref.foldlM (cspProcessVertex G outAdj c t T) init).ret
      CSPSound G c t s dp ∧
      (∀ x r, r ≤ T → ∀ q, G.IsCSPFeasible t s x r q →
        (∀ e ∈ q, G.src e ∈ pref) → dp x r ≤ ((Multidigraph.pathCost c q : W) : WithTop W)) := by
    intro pref
    induction pref using List.reverseRecOn with
    | nil =>
      intro suff _
      refine ⟨by simpa [TimeM.ret_pure] using hinit_sound, ?_⟩
      intro x r _ q hq hpref
      obtain ⟨hqdp, _⟩ := (G.isCSPFeasible_iff t s x r q).mp hq
      cases q with
      | nil =>
        obtain rfl : s = x := hqdp.2.2.2.1 rfl
        simp [init, TimeM.ret_pure]
      | cons e _ =>
        exact False.elim (by simpa using hpref e List.mem_cons_self)
    | append_singleton pref u ih =>
      intro suff hEq
      have hIH := ih (u :: suff) (by simpa [List.append_assoc] using hEq)
      set dp0 := (pref.foldlM (cspProcessVertex G outAdj c t T) init).ret
      have hfold_eq :
          ((pref ++ [u]).foldlM (cspProcessVertex G outAdj c t T) init).ret =
            (cspProcessVertex G outAdj c t T dp0 u).ret := by
        simp [List.foldlM_append, TimeM.ret_bind, dp0]
      rw [hfold_eq]
      refine ⟨cspProcessVertex_sound hacyc outAdj c t s T u hIH.1, ?_⟩
      intro x r hr q hq hpref
      obtain ⟨hqdp, hqt⟩ := (G.isCSPFeasible_iff t s x r q).mp hq
      by_cases hqnil : q = []
      · subst hqnil
        have hle := cspProcessVertex_le G outAdj c t T dp0 u x r
        exact hle.trans (hIH.2 x r hr [] ((G.isCSPFeasible_iff t s x r []).mpr ⟨hqdp, hqt⟩)
          (by simp))
      · obtain ⟨qInit, eLast, hqEq, hqInit, htgt⟩ := isDipath_dropLast_concat hqdp hqnil
        have hsrc_mem : G.src eLast ∈ pref ++ [u] :=
          hpref eLast (by rw [hqEq]; exact List.mem_append_right _ List.mem_cons_self)
        rcases List.mem_append.mp hsrc_mem with hsrc_pref | hsrc_u
        · have hall_pref :=
            prefix_arcs_of_last_in_prefix hord hEq hqEq hqInit hpref hsrc_pref
          exact (cspProcessVertex_le G outAdj c t T dp0 u x r).trans
            (hIH.2 x r hr q ((G.isCSPFeasible_iff t s x r q).mpr ⟨hqdp, hqt⟩) hall_pref)
        · have hsrc_eq : G.src eLast = u := by simpa using hsrc_u
          have hqt_split : Multidigraph.pathTime t qInit + t eLast ≤ r := by
            rw [hqEq, Multidigraph.pathTime_append, Multidigraph.pathTime_cons,
              Multidigraph.pathTime_nil, add_zero] at hqt
            exact hqt
          have hte_le : t eLast ≤ r := by omega
          have hqInit_t : Multidigraph.pathTime t qInit ≤ r - t eLast := by omega
          have hqInit_pref :=
            prefix_init_arcs_of_last_eq hacyc hqEq hqInit hpref hsrc_eq
          have hdp0_le : dp0 u (r - t eLast) ≤ ((Multidigraph.pathCost c qInit : W) : WithTop W) :=
            hsrc_eq ▸ hIH.2 (G.src eLast) (r - t eLast) (by omega) qInit
              ((G.isCSPFeasible_iff t s (G.src eLast) (r - t eLast) qInit).mpr ⟨hqInit, hqInit_t⟩)
              hqInit_pref
          have hstep := cspProcessVertex_apply_le hrep hacyc c t T dp0 hsrc_eq hr hte_le
          rw [htgt] at hstep
          calc (cspProcessVertex G outAdj c t T dp0 u).ret x r
              ≤ dp0 u (r - t eLast) + (c eLast : WithTop W) := hstep
            _ ≤ ((Multidigraph.pathCost c qInit : W) : WithTop W) + (c eLast : WithTop W) :=
                add_le_add hdp0_le le_rfl
            _ = ((Multidigraph.pathCost c q : W) : WithTop W) := by
                rw [hqEq, Multidigraph.pathCost_append, Multidigraph.pathCost_cons,
                  Multidigraph.pathCost_nil, add_zero, WithTop.coe_add]
  obtain ⟨hsound, hcomp⟩ := hinv ord [] (by simp)
  rw [G.isMinCSPCost_iff]
  exact ⟨fun q hq => hcomp v τ hτ q hq (fun e _ => hord.mem (G.src e)),
    fun w hw => hsound v τ w hw⟩

/-! ### Single-source DAG shortest path with parent arc pointers (`spDAGParent`) -/

/-- State of `spDAGParent`: current shortest distance `dist` and parent arc pointer `pred`. -/
structure SPState (V E W : Type*) where
  /-- Shortest distance estimate from the source. -/
  dist : V → WithTop W
  /-- Incoming arc on a shortest path to each vertex, or `none` if unreached / source. -/
  pred : V → Option E

/-- Relax a single arc `e` in `SPState`, charging 1 tick. -/
def spRelaxArc (G : Multidigraph V E) (c : E → W) (st : SPState V E W) (e : E) :
    TimeM ℕ (SPState V E W) := do
  TimeM.tick 1
  let cand := st.dist (G.src e) + (c e : WithTop W)
  let v := G.tgt e
  if cand < st.dist v then
    pure ⟨fun x => if x = v then cand else st.dist x,
      fun x => if x = v then some e else st.pred x⟩
  else
    pure st

/-- Process vertex `u` in `spDAGParent` by relaxing all outgoing arcs `outAdj u`. -/
def spProcessVertex (G : Multidigraph V E) (outAdj : V → List E) (c : E → W)
    (st : SPState V E W) (u : V) : TimeM ℕ (SPState V E W) := do
  TimeM.tick 1
  (outAdj u).foldlM (spRelaxArc G c) st

/-- **Single-source DAG shortest paths with parent pointers**: computes shortest distances and
parent arc pointers from `s` in `|V| + |A|` ticks along a topological order `ord`. -/
def spDAGParent (G : Multidigraph V E) (outAdj : V → List E) (ord : List V)
    (c : E → W) (s : V) : TimeM ℕ (SPState V E W) :=
  let init : SPState V E W := ⟨fun v => if v = s then (0 : W) else ⊤, fun _ => none⟩
  ord.foldlM (spProcessVertex G outAdj c) init

omit [IsOrderedAddMonoid W] in
private theorem spRelaxArc_time (G : Multidigraph V E) (c : E → W)
    (st : SPState V E W) (e : E) : (spRelaxArc G c st e).time = 1 := by
  unfold spRelaxArc
  by_cases h : st.dist (G.src e) + (c e : WithTop W) < st.dist (G.tgt e) <;>
    simp [h, TimeM.time_tick]

omit [IsOrderedAddMonoid W] in
private theorem spProcessVertex_time (G : Multidigraph V E) (outAdj : V → List E) (c : E → W)
    (st : SPState V E W) (u : V) :
    (spProcessVertex G outAdj c st u).time = 1 + (outAdj u).length := by
  have haux : ∀ (l : List E) (st : SPState V E W),
      (l.foldlM (spRelaxArc G c) st).time = l.length := by
    intro l
    induction l with
    | nil => intro st; simp [TimeM.time_pure]
    | cons e rest ih =>
      intro st
      simp only [List.foldlM_cons, TimeM.time_bind, spRelaxArc_time, ih, List.length_cons]
      omega
  simp only [spProcessVertex, TimeM.time_bind, TimeM.time_tick, haux]

omit [IsOrderedAddMonoid W] in
/-- Exact operation count of `spDAGParent`: `|V| + |A|` ticks. -/
theorem spDAGParent_time [Fintype V] [Fintype E] {G : Multidigraph V E} {vs : List V}
    {outAdj : V → List E} (hrep : IsAdjRep G vs outAdj) {ord : List V}
    (hord : IsTopoOrder G ord) (c : E → W) (s : V) :
    (spDAGParent G outAdj ord c s).time = Fintype.card V + Fintype.card E := by
  have haux : ∀ (l : List V) (st : SPState V E W),
      (l.foldlM (spProcessVertex G outAdj c) st).time =
        l.length + (l.map fun u => (outAdj u).length).sum := by
    intro l
    induction l with
    | nil => intro st; simp [TimeM.time_pure]
    | cons u rest ih =>
      intro st
      simp only [List.foldlM_cons, TimeM.time_bind, spProcessVertex_time, ih,
        List.length_cons, List.map_cons, List.sum_cons]
      omega
  rw [spDAGParent, haux]
  have hlen : ord.length = Fintype.card V := by
    classical
    have huniv : ord.toFinset = Finset.univ := by ext v; simp [hord.mem v]
    rw [← List.toFinset_card_of_nodup hord.nodup, huniv, Finset.card_univ]
  rw [hlen, hrep.sum_outAdj_length hord.nodup hord.mem]

/-- Parent-pointer invariant of `SPState`: every stored distance is witnessed by a path, and
every finite non-source distance has a matching parent arc whose source has strictly smaller
topological index and matching cumulative cost. -/
structure SPStateSound (G : Multidigraph V E) (c : E → W) (s : V)
    (st : SPState V E W) : Prop where
  /-- Distance at `s` is `0`. -/
  dist_source : st.dist s = (0 : W)
  /-- `s` has no parent arc. -/
  pred_source : st.pred s = none
  /-- Every finite `dist v = ↑w` is realized by some dipath from `s` to `v`. -/
  realizable : ∀ v (w : W), st.dist v = (w : WithTop W) →
    ∃ q, G.IsDipath s v q ∧ Multidigraph.pathCost c q = w
  /-- Every non-source vertex with finite distance has a parent arc `e`. -/
  pred_some_of_ne_top : ∀ v, v ≠ s → st.dist v ≠ ⊤ → ∃ e, st.pred v = some e
  /-- Every parent arc `st.pred v = some e` enters `v` and satisfies `dist (src e) + c e = dist v`
  with finite `dist (src e)`. -/
  pred_spec : ∀ v e, st.pred v = some e →
    G.tgt e = v ∧ st.dist (G.src e) ≠ ⊤ ∧ st.dist (G.src e) + (c e : WithTop W) = st.dist v

omit [IsOrderedAddMonoid W] in
private theorem spRelaxArc_dist_le (G : Multidigraph V E) (c : E → W)
    (st : SPState V E W) (e : E) (x : V) :
    (spRelaxArc G c st e).ret.dist x ≤ st.dist x := by
  unfold spRelaxArc
  simp only [TimeM.ret_bind]
  by_cases h₁ : st.dist (G.src e) + (c e : WithTop W) < st.dist (G.tgt e)
  · simp only [h₁, ↓reduceIte, TimeM.ret_pure]
    by_cases h₂ : x = G.tgt e
    · subst h₂
      simp only [↓reduceIte]
      exact le_of_lt h₁
    · simp only [h₂, ↓reduceIte, le_rfl]
  · simp only [h₁, ↓reduceIte, TimeM.ret_pure, le_rfl]

omit [IsOrderedAddMonoid W] in
private theorem spRelaxArc_apply_le (G : Multidigraph V E) (c : E → W)
    (st : SPState V E W) (e : E) :
    (spRelaxArc G c st e).ret.dist (G.tgt e) ≤ st.dist (G.src e) + (c e : WithTop W) := by
  unfold spRelaxArc
  simp only [TimeM.ret_bind]
  split_ifs with h
  · simp [TimeM.ret_pure]
  · simp only [TimeM.ret_pure]
    exact le_of_not_gt h

omit [IsOrderedAddMonoid W] in
private theorem spRelaxArc_dist_eq_of_ne_tgt (G : Multidigraph V E) (c : E → W)
    (st : SPState V E W) (e : E) {x : V} (hx : x ≠ G.tgt e) :
    (spRelaxArc G c st e).ret.dist x = st.dist x := by
  unfold spRelaxArc
  simp only [TimeM.ret_bind]
  split_ifs <;> simp [TimeM.ret_pure, hx]

omit [IsOrderedAddMonoid W] in
private theorem spRelaxArc_sound {G : Multidigraph V E} (hacyc : G.IsAcyclic)
    (c : E → W) (s : V) {st : SPState V E W} (hsound : SPStateSound G c s st)
    (e : E) (hno_back : ∀ v e', st.pred v = some e' → G.src e' ≠ G.tgt e) :
    SPStateSound G c s (spRelaxArc G c st e).ret := by
  unfold spRelaxArc
  simp only [TimeM.ret_bind]
  split_ifs with hlt
  · simp only [TimeM.ret_pure]
    have hsrc_fin : st.dist (G.src e) ≠ ⊤ := by
      intro htop
      rw [htop, WithTop.top_add] at hlt
      exact not_top_lt hlt
    have htgt_ne_s : G.tgt e ≠ s := by
      intro heq
      cases hdist : st.dist (G.src e) with
      | top => exact hsrc_fin hdist
      | coe w₁ =>
        obtain ⟨q₁, hq₁, _⟩ := hsound.realizable (G.src e) w₁ hdist
        have hstep : G.toDigraph.Adj (G.src e) s := (G.toDigraph_adj).mpr ⟨e, rfl, heq⟩
        have hcyc : Relation.TransGen G.toDigraph.Adj s s := by
          cases hq₁.reflTransGen with
          | refl => exact Relation.TransGen.single hstep
          | tail hr hab => exact (Relation.TransGen.tail' hr hab).tail hstep
        exact hacyc.irrefl s hcyc
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [htgt_ne_s.symm, hsound.dist_source]
    · simp [htgt_ne_s.symm, hsound.pred_source]
    · intro x w hw
      by_cases hxv : x = G.tgt e
      · subst hxv
        simp only [↓reduceIte] at hw
        cases hdist : st.dist (G.src e) with
        | top => exact absurd hdist hsrc_fin
        | coe w₁ =>
          rw [hdist, ← WithTop.coe_add] at hw
          have heq : w₁ + c e = w := WithTop.coe_inj.mp hw
          obtain ⟨q₁, hq₁, hq₁c⟩ := hsound.realizable (G.src e) w₁ hdist
          exact ⟨q₁ ++ [e], hacyc.isDipath_append hq₁ (hacyc.isDipath_singleton e),
            by simp [hq₁c, heq]⟩
      · simp only [hxv, ↓reduceIte] at hw
        exact hsound.realizable x w hw
    · intro x hxs hxfin
      by_cases hxv : x = G.tgt e
      · exact ⟨e, by simp [hxv]⟩
      · simp only [hxv, ↓reduceIte] at hxfin ⊢
        exact hsound.pred_some_of_ne_top x hxs hxfin
    · intro x e' hpred
      by_cases hxv : x = G.tgt e
      · subst hxv
        simp only [↓reduceIte, Option.some.injEq] at hpred
        subst hpred
        have hne : G.src e ≠ G.tgt e := hacyc.src_ne_tgt e
        simp [hne, hsrc_fin]
      · simp only [hxv, ↓reduceIte] at hpred
        obtain ⟨htgt', hfin', heq'⟩ := hsound.pred_spec x e' hpred
        have hne : G.src e' ≠ G.tgt e := hno_back x e' hpred
        simp [htgt', hne, hxv, hfin', heq']
  · simpa [TimeM.ret_pure] using hsound

/-- Reconstruct a path backward from `v` to `s` following parent arc pointers `pred` with step
budget `fuel`, returning the arc list in forward `s`–`v` order. -/
def reconstructPath (G : Multidigraph V E) (pred : V → Option E) (s : V) :
    ℕ → V → List E
  | 0, _ => []
  | fuel + 1, v =>
    if v = s then []
    else
      match pred v with
      | none => []
      | some e => reconstructPath G pred s fuel (G.src e) ++ [e]

omit [LinearOrder W] [AddCommMonoid W] [IsOrderedAddMonoid W] in
@[simp]
theorem reconstructPath_zero (G : Multidigraph V E) (pred : V → Option E) (s v : V) :
    reconstructPath G pred s 0 v = [] := by
  simp [reconstructPath]

omit [LinearOrder W] [AddCommMonoid W] [IsOrderedAddMonoid W] in
theorem reconstructPath_succ (G : Multidigraph V E) (pred : V → Option E) (s : V)
    (fuel : ℕ) (v : V) :
    reconstructPath G pred s (fuel + 1) v =
      if v = s then []
      else match pred v with
        | none => []
        | some e => reconstructPath G pred s fuel (G.src e) ++ [e] := by
  rfl

omit [LinearOrder W] [IsOrderedAddMonoid W] in
/-- Path reconstruction correctness: given a sound `SPState` on a DAG with topological order `ord`,
if `st.dist v = ↑w` and `ord.idxOf v - ord.idxOf s ≤ fuel`, then `reconstructPath` produces a
genuine `s`–`v` dipath of exact cost `w`. -/
theorem reconstructPath_spec {G : Multidigraph V E} {ord : List V} (hord : IsTopoOrder G ord)
    {c : E → W} {s : V} {st : SPState V E W} (hsound : SPStateSound G c s st) :
    ∀ (fuel : ℕ) (v : V) (w : W),
      st.dist v = (w : WithTop W) →
      ord.idxOf v - ord.idxOf s ≤ fuel →
      G.IsDipath s v (reconstructPath G st.pred s fuel v) ∧
        Multidigraph.pathCost c (reconstructPath G st.pred s fuel v) = w := by
  have hacyc : G.IsAcyclic := hord.isAcyclic
  intro fuel
  induction fuel with
  | zero =>
    intro v w hw hfuel
    obtain ⟨q, hq, _⟩ := hsound.realizable v w hw
    have hle : ord.idxOf s ≤ ord.idxOf v := hord.idxOf_le_of_reflTransGen hq.reflTransGen
    have heq_idx : ord.idxOf v = ord.idxOf s := by omega
    have hvs : v = s := by
      have hv_lt : ord.idxOf v < ord.length := List.idxOf_lt_length_of_mem (hord.mem v)
      have hs_lt : ord.idxOf s < ord.length := List.idxOf_lt_length_of_mem (hord.mem s)
      calc v = ord[ord.idxOf v] := (List.getElem_idxOf hv_lt).symm
        _ = ord[ord.idxOf s] := by simp [heq_idx]
        _ = s := List.getElem_idxOf hs_lt
    subst hvs
    rw [hsound.dist_source] at hw
    have hw0 : w = 0 := (WithTop.coe_inj.mp hw).symm
    exact ⟨(G.isDipath_nil_iff).mpr rfl, by simp [reconstructPath, hw0]⟩
  | succ fuel ih =>
    intro v w hw hfuel
    by_cases hvs : v = s
    · subst hvs
      rw [hsound.dist_source] at hw
      have hw0 : w = 0 := (WithTop.coe_inj.mp hw).symm
      simp only [reconstructPath, ↓reduceIte]
      exact ⟨(G.isDipath_nil_iff).mpr rfl, by simp [hw0]⟩
    · have hvfin : st.dist v ≠ ⊤ := by simp [hw]
      obtain ⟨e, he⟩ := hsound.pred_some_of_ne_top v hvs hvfin
      obtain ⟨htgt, hsrc_fin, hcost_eq⟩ := hsound.pred_spec v e he
      cases hdist_src : st.dist (G.src e) with
      | top => exact absurd hdist_src hsrc_fin
      | coe w₁ =>
        obtain ⟨q₁, hq₁, _⟩ := hsound.realizable (G.src e) w₁ hdist_src
        have hle_s : ord.idxOf s ≤ ord.idxOf (G.src e) :=
          hord.idxOf_le_of_reflTransGen hq₁.reflTransGen
        have hlt_e : ord.idxOf (G.src e) < ord.idxOf v := htgt ▸ hord.idxOf_lt_of_arc e
        have hfuel' : ord.idxOf (G.src e) - ord.idxOf s ≤ fuel := by omega
        obtain ⟨hp_dp, hp_cost⟩ := ih (G.src e) w₁ hdist_src hfuel'
        have hw_eq : w₁ + c e = w := by
          rw [hdist_src, hw, ← WithTop.coe_add] at hcost_eq
          exact WithTop.coe_inj.mp hcost_eq
        simp only [reconstructPath, hvs, ↓reduceIte, he]
        refine ⟨hacyc.isDipath_append hp_dp (htgt ▸ hacyc.isDipath_singleton e), ?_⟩
        simp [hp_cost, hw_eq]

/-- **Correctness of `spDAGParent`**: on any finite acyclic multidigraph with faithful
adjacency-list representation and topological order `ord`, `spDAGParent` produces a sound
`SPState` whose distances attain the exact shortest path costs `IsMinSPCost G c s v`. -/
theorem spDAGParent_correct {G : Multidigraph V E} {vs : List V} {outAdj : V → List E}
    (hrep : IsAdjRep G vs outAdj) {ord : List V} (hord : IsTopoOrder G ord)
    (c : E → W) (s : V) :
    let st := (spDAGParent G outAdj ord c s).ret
    SPStateSound G c s st ∧ ∀ v : V, G.IsMinSPCost c s v (st.dist v) := by
  have hacyc : G.IsAcyclic := hord.isAcyclic
  let init : SPState V E W := ⟨fun x => if x = s then (0 : W) else ⊤, fun _ => none⟩
  have hinit_sound : SPStateSound G c s init :=
    ⟨by simp [init], rfl, fun v w hw => by
      simp only [init] at hw
      by_cases hvs : v = s
      · subst hvs
        simp only [↓reduceIte, WithTop.coe_inj] at hw
        exact ⟨[], (G.isDipath_nil_iff).mpr rfl, by simp [hw]⟩
      · simp only [hvs, ↓reduceIte] at hw; exact absurd hw (by simp),
    fun v hvs hfin => by simp [init, hvs] at hfin,
    fun _ _ h => by simp [init] at h⟩
  -- Helper: when processing vertex `u` after prefix `pref`, all existing `pred` sources lie in
  -- `pref`, whereas every arc `e ∈ outAdj u` has `ord.idxOf (G.tgt e) > ord.idxOf u ≥ pref.length`.
  have hinv : ∀ (pref suff : List V), ord = pref ++ suff →
      let st := (pref.foldlM (spProcessVertex G outAdj c) init).ret
      SPStateSound G c s st ∧
      (∀ v e, st.pred v = some e → G.src e ∈ pref) ∧
      (∀ x q, G.IsDipath s x q → (∀ e ∈ q, G.src e ∈ pref) →
        st.dist x ≤ ((Multidigraph.pathCost c q : W) : WithTop W)) := by
    intro pref
    induction pref using List.reverseRecOn with
    | nil =>
      intro suff _
      refine ⟨by simpa [TimeM.ret_pure] using hinit_sound,
        fun _ _ h => by simp [init, TimeM.ret_pure] at h, ?_⟩
      intro x q hq hpref
      cases q with
      | nil =>
        obtain rfl : s = x := hq.2.2.2.1 rfl
        simp [init, TimeM.ret_pure]
      | cons e _ =>
        exact False.elim (by simpa using hpref e List.mem_cons_self)
    | append_singleton pref u ih =>
      intro suff hEq
      have hIH := ih (u :: suff) (by simpa [List.append_assoc] using hEq)
      set st0 := (pref.foldlM (spProcessVertex G outAdj c) init).ret
      have hfold_eq :
          ((pref ++ [u]).foldlM (spProcessVertex G outAdj c) init).ret =
            (spProcessVertex G outAdj c st0 u).ret := by
        simp [List.foldlM_append, TimeM.ret_bind, st0]
      rw [hfold_eq]
      have hnd : ord.Nodup := hord.nodup
      rw [hEq] at hnd
      have hu_not_pref : u ∉ pref := by
        have hnd' := (List.nodup_append.mp hnd).1
        have hnd'' := List.nodup_append.mp hnd'
        exact fun h => hnd''.2.2 u h u List.mem_cons_self rfl
      have hidx_u : ord.idxOf u = pref.length := by
        rw [hEq, List.append_assoc, List.idxOf_append_of_notMem hu_not_pref,
          List.singleton_append, List.idxOf_cons_self]
        omega
      have hlist : ∀ (l : List E) (st : SPState V E W),
          (∀ e ∈ l, G.src e = u) →
          SPStateSound G c s st →
          (∀ v e', st.pred v = some e' → G.src e' ∈ pref ++ [u]) →
          let st' := (l.foldlM (spRelaxArc G c) st).ret
          SPStateSound G c s st' ∧
          (∀ v e', st'.pred v = some e' → G.src e' ∈ pref ++ [u]) ∧
          (∀ x, st'.dist x ≤ st.dist x) ∧
          (st'.dist u = st.dist u) ∧
          (∀ e ∈ l, st'.dist (G.tgt e) ≤ st.dist u + (c e : WithTop W)) := by
        intro l
        induction l with
        | nil =>
          intro st _ hS hP
          exact ⟨by simpa [TimeM.ret_pure] using hS, by simpa [TimeM.ret_pure] using hP,
            fun _ => by simp [TimeM.ret_pure], by simp [TimeM.ret_pure], by simp⟩
        | cons e rest ihl =>
          intro st hall hS hP
          have he_src : G.src e = u := hall e List.mem_cons_self
          have hno_back : ∀ v e', st.pred v = some e' → G.src e' ≠ G.tgt e := by
            intro v e' hpe' hEq'
            have hmem' := hP v e' hpe'
            have hle_idx : ord.idxOf (G.src e') ≤ pref.length := by
              rcases List.mem_append.mp hmem' with hp | hu'
              · rw [hEq, List.append_assoc, List.idxOf_append_of_mem hp]
                exact le_of_lt (List.idxOf_lt_length_of_mem hp)
              · have : G.src e' = u := by simpa using hu'
                rw [this, hidx_u]
            rw [hEq'] at hle_idx
            have hlt_e : ord.idxOf u < ord.idxOf (G.tgt e) := he_src ▸ hord.idxOf_lt_of_arc e
            omega
          have hS1 : SPStateSound G c s (spRelaxArc G c st e).ret :=
            spRelaxArc_sound hacyc c s hS e hno_back
          have hP1 : ∀ v e', (spRelaxArc G c st e).ret.pred v = some e' →
              G.src e' ∈ pref ++ [u] := by
            intro v e' hpe'
            unfold spRelaxArc at hpe'
            simp only [TimeM.ret_bind] at hpe'
            split_ifs at hpe' with hlt
            · simp only [TimeM.ret_pure] at hpe'
              split_ifs at hpe' with hxv
              · have heEq : e = e' := Option.some.inj hpe'
                rw [← heEq, he_src]
                exact List.mem_append_right _ List.mem_cons_self
              · exact hP v e' hpe'
            · simp only [TimeM.ret_pure] at hpe'
              exact hP v e' hpe'
          have hu_eq1 : (spRelaxArc G c st e).ret.dist u = st.dist u :=
            spRelaxArc_dist_eq_of_ne_tgt G c st e (he_src ▸ hacyc.src_ne_tgt e)
          have h2 := ihl (spRelaxArc G c st e).ret
            (fun a ha => hall a (List.mem_cons_of_mem e ha)) hS1 hP1
          simp only [List.foldlM_cons, TimeM.ret_bind]
          refine ⟨h2.1, h2.2.1, fun x => (h2.2.2.1 x).trans (spRelaxArc_dist_le G c st e x),
            h2.2.2.2.1.trans hu_eq1, ?_⟩
          intro a ha
          rcases List.mem_cons.mp ha with rfl | hrest
          · exact (h2.2.2.1 (G.tgt a)).trans (he_src ▸ spRelaxArc_apply_le G c st a)
          · exact hu_eq1 ▸ h2.2.2.2.2 a hrest
      have hstep := hlist (outAdj u) st0
        (fun e he => (hrep.mem_outAdj_iff u e).mp he) hIH.1
        (fun v e' hp => List.mem_append_left _ (hIH.2.1 v e' hp))
      simp only [spProcessVertex, TimeM.ret_bind]
      refine ⟨hstep.1, hstep.2.1, ?_⟩
      intro x q hq hpref
      by_cases hqnil : q = []
      · subst hqnil
        exact (hstep.2.2.1 x).trans (hIH.2.2 x [] hq (by simp))
      · obtain ⟨qInit, eLast, hqEq, hqInit, htgt⟩ := isDipath_dropLast_concat hq hqnil
        have hsrc_mem : G.src eLast ∈ pref ++ [u] :=
          hpref eLast (by rw [hqEq]; exact List.mem_append_right _ List.mem_cons_self)
        rcases List.mem_append.mp hsrc_mem with hsrc_pref | hsrc_u
        · have hall_pref :=
            prefix_arcs_of_last_in_prefix hord hEq hqEq hqInit hpref hsrc_pref
          exact (hstep.2.2.1 x).trans (hIH.2.2 x q hq hall_pref)
        · have hsrc_eq : G.src eLast = u := by simpa using hsrc_u
          have hqInit_pref :=
            prefix_init_arcs_of_last_eq hacyc hqEq hqInit hpref hsrc_eq
          have hst0_le : st0.dist u ≤ ((Multidigraph.pathCost c qInit : W) : WithTop W) :=
            hsrc_eq ▸ hIH.2.2 (G.src eLast) qInit hqInit hqInit_pref
          have hrel := hstep.2.2.2.2 eLast ((hrep.mem_outAdj_iff u eLast).mpr hsrc_eq)
          rw [htgt] at hrel
          calc ((outAdj u).foldlM (spRelaxArc G c) st0).ret.dist x
              ≤ st0.dist u + (c eLast : WithTop W) := hrel
            _ ≤ ((Multidigraph.pathCost c qInit : W) : WithTop W) + (c eLast : WithTop W) :=
                add_le_add hst0_le le_rfl
            _ = ((Multidigraph.pathCost c q : W) : WithTop W) := by
                rw [hqEq, Multidigraph.pathCost_append, Multidigraph.pathCost_cons,
                  Multidigraph.pathCost_nil, add_zero, WithTop.coe_add]
  obtain ⟨hsound, _, hcomp⟩ := hinv ord [] (by simp)
  refine ⟨hsound, fun v => (G.isMinSPCost_iff c s v _).mpr
    ⟨fun q hq => hcomp v q hq (fun e _ => hord.mem (G.src e)),
      fun w hw => hsound.realizable v w hw⟩⟩

end CSPDAG

end Papers.arxiv_2309_02816
