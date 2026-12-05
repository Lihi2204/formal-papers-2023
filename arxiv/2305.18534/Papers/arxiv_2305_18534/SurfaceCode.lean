module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Chan, Simon C. Benjamin, "Actis: A
   Strictly Local Union-Find Decoder", arXiv:2305.18534, https://arxiv.org/abs/2305.18534, DOI:
   https://doi.org/10.22331/q-2023-11-14-1183. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2305_18534.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Surface-Code Background Lemmas: Leftover Structure, 3D Faulty Measurements, and Cluster Activity

Formalization of the graph-theoretic background results in Section 2 and Appendices A–B of Tim
Chan and Simon C. Benjamin, *"Actis: A Strictly Local Union-Find Decoder"* (`arXiv:2305.18534`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2305_18534.IsLeftoverDecomp`: edge-disjoint decomposition of a leftover edge set
  `L` into simple cycles and simple paths between distinct boundary nodes.
* `Papers.arxiv_2305_18534.cumulativeSheet`, `Papers.arxiv_2305_18534.differenceSheet`,
  `Papers.arxiv_2305_18534.error3DHorizontal`, and `Papers.arxiv_2305_18534.error3DVertical`:
  cumulative 2D measurement sheets, difference sheets, and combined 3D spacetime errors
  (`main.tex`, `eq:2D_sheet`, `eq:2D_difference_sheet`).
* `Papers.arxiv_2305_18534.ClusterInactive` and `Papers.arxiv_2305_18534.ClusterActive`: local
  correctability of a connected cluster subgraph `C` (`main.tex`, Section 2.2.1).

## Main results

* `Papers.arxiv_2305_18534.leftover_decomposition` (**Lemma 1**, `lem:leftover`,
  `main.tex:340–343`, Appendix A `main.tex:1792–1809`): for any error `E` and valid correction `C`
  with `σ(C) = σ(E)`, the leftover `L = E ∆ C` decomposes into pairwise edge-disjoint simple cycles
  and simple paths between distinct boundary nodes.
* `Papers.arxiv_2305_18534.differenceSheet_eq` (`eq:2D_difference_sheet`) and
  `Papers.arxiv_2305_18534.syndrome_error3DOfSheets`: exact algebraic identity for difference
  sheets and equivalence with the 3D surface-code lattice syndrome under global decoding.
* `Papers.arxiv_2305_18534.cluster_inactive_iff` (**Appendix B Lemma**, `main.tex:1814–1862`)
  and `Papers.arxiv_2305_18534.cluster_active_iff` (**Lemma 2**, `lem:cluster_activity`,
  `main.tex:573–581`): a connected cluster is active iff it contains an odd number of defects and
  touches no boundary node.
-/

public section

namespace Papers.arxiv_2305_18534

open scoped symmDiff

section LeftoverLemma

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An edge set `L` admits a leftover decomposition in `dg` iff it is a pairwise edge-disjoint
union of simple paths between distinct boundary nodes and simple cycles (`main.tex`,
`lem:leftover`). -/
def IsLeftoverDecomp (dg : DecodingGraph V) (L : Finset (Sym2 V)) : Prop :=
  ∃ (m : ℕ) (u v : Fin m → V) (p : ∀ i, dg.graph.Walk (u i) (v i))
    (k : ℕ) (w : Fin k → V) (c : ∀ j, dg.graph.Walk (w j) (w j)),
    (∀ i, (p i).IsPath ∧ u i ∈ dg.boundary ∧ v i ∈ dg.boundary ∧ u i ≠ v i) ∧
    (∀ j, (c j).IsCycle) ∧
    Pairwise (fun i₁ i₂ ↦ Disjoint (p i₁).edgeSet (p i₂).edgeSet) ∧
    Pairwise (fun j₁ j₂ ↦ Disjoint (c j₁).edgeSet (c j₂).edgeSet) ∧
    (∀ i j, Disjoint (p i).edgeSet (c j).edgeSet) ∧
    (L : Set (Sym2 V)) = (⋃ i, (p i).edgeSet) ∪ (⋃ j, (c j).edgeSet)

/-- For any error `E` and correction `C` with the same syndrome `σ(C) = σ(E)`, the leftover
`L = E ∆ C` has empty syndrome (`main.tex`, Appendix A, L1794–1802). -/
theorem leftover_syndrome_empty (dg : DecodingGraph V) {E C : Finset (Sym2 V)}
    (hC : dg.syndrome C = dg.syndrome E) :
    dg.syndrome (E ∆ C) = ∅ := by
  rw [dg.syndrome_symmDiff, hC, symmDiff_self, Finset.bot_eq_empty]

/-- Every bulk node has even degree in the leftover graph `dg.edgeSubgraph (E ∆ C)`
(`main.tex`, L1803). -/
theorem leftover_even_bulk_degree (dg : DecodingGraph V) {E C : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, e ∈ dg.graph.edgeSet) (hC_sub : ∀ e ∈ C, e ∈ dg.graph.edgeSet)
    (hC : dg.syndrome C = dg.syndrome E)
    [DecidableRel (dg.edgeSubgraph (E ∆ C)).Adj] {v : V} (hv : v ∈ dg.bulk) :
    Even ((dg.edgeSubgraph (E ∆ C)).degree v) := by
  have hL : ∀ e ∈ E ∆ C, e ∈ dg.graph.edgeSet := by
    intro e he
    rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hE e h1
    · exact hC_sub e h2
  have hzero : v ∉ dg.syndrome (E ∆ C) := by
    rw [leftover_syndrome_empty dg hC]
    exact Finset.notMem_empty v
  rw [dg.mem_syndrome_iff] at hzero
  have hnotodd : ¬ Odd ((E ∆ C).filter (fun e ↦ v ∈ e)).card := fun ho ↦ hzero ⟨hv, ho⟩
  rw [dg.degree_edgeSubgraph_eq_card_filter hL v]
  exact Nat.not_odd_iff_even.mp hnotodd

/-- Every boundary node has degree at most `1` in `dg.edgeSubgraph L` whenever boundary nodes
have degree at most `1` in `dg.graph`. -/
theorem edgeSubgraph_degree_le (dg : DecodingGraph V) [DecidableRel dg.graph.Adj]
    (L : Finset (Sym2 V)) [DecidableRel (dg.edgeSubgraph L).Adj] (v : V) :
    (dg.edgeSubgraph L).degree v ≤ dg.graph.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro w hw
  rw [SimpleGraph.mem_neighborFinset] at hw ⊢
  exact dg.edgeSubgraph_le L hw

omit [Fintype V] [DecidableEq V] in
/-- Mapping a cycle along `≤` preserves `IsCycle`. -/
private theorem isCycle_mapLe {G H : SimpleGraph V} (hGH : G ≤ H) {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) : (c.mapLe hGH).IsCycle := by
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · rw [SimpleGraph.Walk.edges_mapLe_eq_edges]; exact hc.edges_nodup
  · cases c with
    | nil => exact absurd rfl hc.ne_nil
    | cons _ _ => intro h; cases h
  · rw [SimpleGraph.Walk.support_mapLe_eq_support]; exact hc.support_nodup

omit [Fintype V] [DecidableEq V] in
/-- Mapping a path along `≤` preserves `IsPath`. -/
private theorem isPath_mapLe {G H : SimpleGraph V} (hGH : G ≤ H) {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : (p.mapLe hGH).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_mapLe_eq_support]
  exact hp.support_nodup

omit [DecidableEq V] in
/-- Helper: in any finite simple graph `H`, a vertex of odd degree is reachable from a distinct
vertex of odd degree (via handshaking in its connected component). -/
private theorem exists_ne_reachable_odd_degree {H : SimpleGraph V} [DecidableRel H.Adj]
    {u : V} (hu : Odd (H.degree u)) :
    ∃ v : V, v ≠ u ∧ H.Reachable u v ∧ Odd (H.degree v) := by
  classical
  let K : H.ConnectedComponent := H.connectedComponentMk u
  have huK : u ∈ K.supp := rfl
  let KGraph : SimpleGraph K.supp := K.toSimpleGraph
  have hdeg : ∀ x : K.supp, KGraph.degree x = H.degree x.val := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ ↦ y.val) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact hy
    · intro y₁ _ y₂ _ hEq
      exact Subtype.ext hEq
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hxK : H.connectedComponentMk x.val = K := x.prop
      have hwK : w ∈ K.supp := by
        change H.connectedComponentMk w = K
        rw [← hxK]
        exact SimpleGraph.ConnectedComponent.eq.mpr hw.symm.reachable
      exact ⟨⟨w, hwK⟩, by rw [SimpleGraph.mem_neighborFinset]; exact hw, rfl⟩
  have hu' : Odd (KGraph.degree ⟨u, huK⟩) := by rw [hdeg]; exact hu
  obtain ⟨⟨v, hvK⟩, hne, hv'⟩ := KGraph.exists_ne_odd_degree_of_exists_odd_degree ⟨u, huK⟩ hu'
  have hne' : v ≠ u := fun h ↦ hne (Subtype.ext h)
  have hreach : H.Reachable u v := by
    have hvK' : H.connectedComponentMk v = H.connectedComponentMk u := hvK
    exact (SimpleGraph.ConnectedComponent.eq.mp hvK').symm
  exact ⟨v, hne', hreach, by rwa [hdeg] at hv'⟩

omit [DecidableEq V] in
/-- Helper: in any finite simple graph `H` where every vertex has even degree and `H` has at
least one edge, `H` contains a simple cycle. -/
private theorem exists_cycle_of_even_degree {H : SimpleGraph V} [DecidableRel H.Adj]
    (heven : ∀ v : V, Even (H.degree v)) {a b : V} (hab : H.Adj a b) :
    ∃ (u : V) (c : H.Walk u u), c.IsCycle := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ (x y : V) (p : H.Walk x y), p.IsPath ∧ p.length = n
  have hP1 : P 1 := ⟨a, b, hab.toWalk, SimpleGraph.Walk.IsPath.of_adj hab, rfl⟩
  have hPbdd : ∀ n, P n → n ≤ Fintype.card V := by
    rintro n ⟨_, _, p, hp, rfl⟩
    exact le_of_lt (by simpa [Nat.card_eq_fintype_card] using hp.length_lt_natCard)
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter P
  have hSne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    have := hPbdd 1 hP1; omega), hP1⟩⟩
  let m := S.max' hSne
  have hm_mem : m ∈ S := Finset.max'_mem S hSne
  have hm_ge1 : 1 ≤ m := Finset.le_max' S 1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    have := hPbdd 1 hP1; omega), hP1⟩)
  obtain ⟨x, y, p, hp, hplen⟩ := (Finset.mem_filter.mp hm_mem).2
  cases p with
  | nil =>
    simp only [SimpleGraph.Walk.length_nil] at hplen
    omega
  | @cons _ z _ hxz q =>
    have hz_mem : z ∈ H.neighborFinset x := by rw [SimpleGraph.mem_neighborFinset]; exact hxz
    have hdeg_pos : 0 < H.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨z, hz_mem⟩
    have hdeg_ge2 : 2 ≤ H.degree x := by
      rcases heven x with ⟨r, hr⟩
      omega
    have hcard_erase : 0 < ((H.neighborFinset x).erase z).card := by
      rw [Finset.card_erase_of_mem hz_mem, SimpleGraph.card_neighborFinset_eq_degree]
      omega
    obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp hcard_erase
    have hw_ne_z : w ≠ z := (Finset.mem_erase.mp hw_mem).1
    have hxw : H.Adj x w := by
      rw [← SimpleGraph.mem_neighborFinset]
      exact (Finset.mem_erase.mp hw_mem).2
    have hw_supp : w ∈ (SimpleGraph.Walk.cons hxz q).support := by
      by_contra hw_not
      have hlonger : (SimpleGraph.Walk.cons hxw.symm (SimpleGraph.Walk.cons hxz q)).IsPath :=
        hp.cons hw_not
      have hlen' :
          (SimpleGraph.Walk.cons hxw.symm (SimpleGraph.Walk.cons hxz q)).length = m + 1 := by
        rw [SimpleGraph.Walk.length_cons, hplen]
      have hPm1 : P (m + 1) := ⟨w, y, _, hlonger, hlen'⟩
      have hm1_in : m + 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := hPbdd (m + 1) hPm1; omega), hPm1⟩
      have hle := Finset.le_max' S (m + 1) hm1_in
      omega
    have hw_ne_x : w ≠ x := hxw.ne.symm
    have hw_q : w ∈ q.support := by
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw_supp
      exact hw_supp.resolve_left hw_ne_x
    let r : H.Walk x w := SimpleGraph.Walk.cons hxz (q.takeUntil w hw_q)
    have hq_path : q.IsPath := hp.of_cons
    have hqt_path : (q.takeUntil w hw_q).IsPath := hq_path.takeUntil hw_q
    have hx_not_q : x ∉ q.support := (SimpleGraph.Walk.cons_isPath_iff hxz q).mp hp |>.2
    have hx_not_qt : x ∉ (q.takeUntil w hw_q).support :=
      fun h ↦ hx_not_q (SimpleGraph.Walk.support_takeUntil_subset_support q hw_q h)
    have hr_path : r.IsPath := hqt_path.cons hx_not_qt
    have hnotmem_edge : s(w, x) ∉ r.edges := by
      simp only [r, SimpleGraph.Walk.edges_cons, List.mem_cons]
      rintro (h1 | h2)
      · rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨h1a, _⟩ | ⟨h1a, _⟩
        · exact hw_ne_x h1a
        · exact hw_ne_z h1a
      · exact hx_not_qt (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ h2)
    let cyc : H.Walk w w := SimpleGraph.Walk.cons hxw.symm r
    refine ⟨w, cyc, ?_⟩
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
      exact ⟨hnotmem_edge, hr_path.isTrail.edges_nodup⟩
    · simp [cyc]
    · simp only [cyc, SimpleGraph.Walk.support_cons, List.tail_cons]
      exact hr_path.support_nodup

/-- Helper: every edge set `L ⊆ G.edgeSet` in which every vertex has even degree decomposes into
pairwise edge-disjoint simple cycles in `G` (Veblen's theorem). -/
private theorem exists_cycle_decomp_of_even_degree (dg : DecodingGraph V) :
    ∀ (m : ℕ) (L : Finset (Sym2 V)),
      L.card ≤ m →
      (∀ e ∈ L, e ∈ dg.graph.edgeSet) →
      (∀ [DecidableRel (dg.edgeSubgraph L).Adj] (v : V),
        Even ((dg.edgeSubgraph L).degree v)) →
      ∃ (k : ℕ) (w : Fin k → V) (c : ∀ j, dg.graph.Walk (w j) (w j)),
        (∀ j, (c j).IsCycle) ∧
        Pairwise (fun j₁ j₂ ↦ Disjoint (c j₁).edgeSet (c j₂).edgeSet) ∧
        (L : Set (Sym2 V)) = ⋃ j, (c j).edgeSet := by
  intro m
  induction m with
  | zero =>
    intro L hcard _ _
    have hL0 : L = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, ?_⟩
    simp [hL0]
  | succ m ih =>
    intro L hcard hL heven
    classical
    by_cases hL0 : L = ∅
    · refine ⟨0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, ?_⟩
      simp [hL0]
    · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hL0
      have he₀H : e₀ ∈ (dg.edgeSubgraph L).edgeSet :=
        (dg.mem_edgeSet_edgeSubgraph_iff L).mpr ⟨hL e₀ he₀, he₀⟩
      induction e₀ using Sym2.ind with
      | _ a b =>
        have hab : (dg.edgeSubgraph L).Adj a b := by
          simpa [SimpleGraph.mem_edgeSet] using he₀H
        obtain ⟨u₀, c₀H, hc₀H⟩ := exists_cycle_of_even_degree heven hab
        let c₀ : dg.graph.Walk u₀ u₀ := c₀H.mapLe (dg.edgeSubgraph_le L)
        have hc₀ : c₀.IsCycle := isCycle_mapLe (dg.edgeSubgraph_le L) hc₀H
        let C : Finset (Sym2 V) := c₀.edges.toFinset
        have hC_sub : C ⊆ L := by
          intro e he
          have he' : e ∈ c₀H.edges := by
            simpa [C, c₀, SimpleGraph.Walk.edges_mapLe_eq_edges] using he
          exact (dg.mem_edgeSet_edgeSubgraph_iff L).mp
            (SimpleGraph.Walk.edges_subset_edgeSet c₀H he') |>.2
        have hC_ne : C.Nonempty := by
          cases hc₀_cases : c₀ with
          | nil => exact absurd hc₀_cases hc₀.ne_nil
          | @cons _ z _ _ _ => exact ⟨s(u₀, z), by simp [C, hc₀_cases]⟩
        let L' := L \ C
        have hL'_card : L'.card ≤ m := by
          have h1 : L'.card + C.card = L.card := by
            rw [Finset.card_sdiff_add_card_eq_card hC_sub]
          have h2 : 0 < C.card := Finset.card_pos.mpr hC_ne
          omega
        have hL'_sub : ∀ e ∈ L', e ∈ dg.graph.edgeSet :=
          fun e he ↦ hL e (Finset.mem_sdiff.mp he).1
        -- Every vertex has even incidence in `C` via `syndrome_trail_edges` on closed trail `c₀`.
        have hC_even : ∀ x : V, Even (C.filter (fun e ↦ x ∈ e)).card := by
          intro x
          let dgAll : DecodingGraph V := ⟨dg.graph, Finset.univ⟩
          have hsyn := dgAll.syndrome_trail_edges (p := c₀) hc₀.isTrail
          have hzero : dgAll.syndrome C = ∅ := by
            change dgAll.syndrome c₀.edges.toFinset = ∅
            rw [hsyn, symmDiff_self, Finset.bot_eq_empty, Finset.inter_empty]
          have hx : x ∉ dgAll.syndrome C := by rw [hzero]; exact Finset.notMem_empty x
          rw [dgAll.mem_syndrome_iff] at hx
          exact Nat.not_odd_iff_even.mp (fun ho ↦ hx ⟨Finset.mem_univ x, ho⟩)
        have hL'_even : ∀ [DecidableRel (dg.edgeSubgraph L').Adj] (x : V),
            Even ((dg.edgeSubgraph L').degree x) := by
          intro inst x
          have hdisj : Disjoint (L'.filter (fun e ↦ x ∈ e)) (C.filter (fun e ↦ x ∈ e)) := by
            rw [Finset.disjoint_left]
            intro e he1 he2
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he1).1).2 (Finset.mem_filter.mp he2).1
          have hunion : L.filter (fun e ↦ x ∈ e) =
              (L'.filter (fun e ↦ x ∈ e)) ∪ (C.filter (fun e ↦ x ∈ e)) := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_union, L', Finset.mem_sdiff]
            constructor
            · intro ⟨heL, hxe⟩
              by_cases heC : e ∈ C
              · exact Or.inr ⟨heC, hxe⟩
              · exact Or.inl ⟨⟨heL, heC⟩, hxe⟩
            · rintro (⟨⟨heL, _⟩, hxe⟩ | ⟨heC, hxe⟩)
              · exact ⟨heL, hxe⟩
              · exact ⟨hC_sub heC, hxe⟩
          have hsum : (dg.edgeSubgraph L').degree x + (C.filter (fun e ↦ x ∈ e)).card =
              (dg.edgeSubgraph L).degree x := by
            rw [dg.degree_edgeSubgraph_eq_card_filter hL'_sub x,
              dg.degree_edgeSubgraph_eq_card_filter hL x, hunion,
              Finset.card_union_of_disjoint hdisj]
          rcases hC_even x with ⟨a, ha⟩
          rcases heven x with ⟨b, hb⟩
          exact ⟨b - a, by omega⟩
        obtain ⟨k, w, c, hc_cyc, hc_disj, hc_union⟩ := ih L' hL'_card hL'_sub hL'_even
        have hC_edgeSet : c₀.edgeSet = (C : Set (Sym2 V)) := by
          ext e; simp [C, SimpleGraph.Walk.edgeSet]
        have hC_disj_L' : Disjoint c₀.edgeSet (L' : Set (Sym2 V)) := by
          rw [hC_edgeSet, Set.disjoint_left]
          intro e heC heL'
          exact (Finset.mem_sdiff.mp heL').2 heC
        let ws : Fin (k + 1) → V := Fin.cons u₀ w
        let cs : ∀ j : Fin (k + 1), dg.graph.Walk (ws j) (ws j) :=
          Fin.cases (motive := fun j ↦ dg.graph.Walk (ws j) (ws j)) c₀ c
        refine ⟨k + 1, ws, cs, ?_, ?_, ?_⟩
        · intro j
          exact Fin.cases (motive := fun j ↦ (cs j).IsCycle) hc₀ hc_cyc j
        · intro j₁ j₂
          refine Fin.cases ?_ (fun j₁' ↦ ?_) j₁
          · refine Fin.cases (fun h ↦ absurd rfl h) (fun j₂' _ ↦ ?_) j₂
            have hsub : (c j₂').edgeSet ⊆ (L' : Set (Sym2 V)) := by
              rw [hc_union]; exact Set.subset_iUnion (fun j ↦ (c j).edgeSet) j₂'
            exact hC_disj_L'.mono_right hsub
          · refine Fin.cases (fun _ ↦ ?_) (fun j₂' hne' ↦ ?_) j₂
            · have hsub : (c j₁').edgeSet ⊆ (L' : Set (Sym2 V)) := by
                rw [hc_union]; exact Set.subset_iUnion (fun j ↦ (c j).edgeSet) j₁'
              exact (hC_disj_L'.mono_right hsub).symm
            · exact hc_disj (fun h ↦ hne' (congrArg Fin.succ h))
        · have hL_union : (L : Set (Sym2 V)) = (C : Set (Sym2 V)) ∪ (L' : Set (Sym2 V)) := by
            ext e
            simp only [Finset.mem_coe, Set.mem_union, L', Finset.mem_sdiff]
            constructor
            · intro heL
              by_cases heC : e ∈ C
              · exact Or.inl heC
              · exact Or.inr ⟨heL, heC⟩
            · rintro (heC | ⟨heL, _⟩)
              · exact hC_sub heC
              · exact heL
          have hiUnion : (⋃ j : Fin (k + 1), (cs j).edgeSet) =
              c₀.edgeSet ∪ (⋃ j : Fin k, (c j).edgeSet) := by
            ext e
            simp only [Set.mem_iUnion, Set.mem_union]
            constructor
            · rintro ⟨j, hj⟩
              rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
              · exact Or.inl hj
              · exact Or.inr ⟨j', hj⟩
            · rintro (h | ⟨j', h⟩)
              · exact ⟨0, h⟩
              · exact ⟨j'.succ, h⟩
          rw [hL_union, ← hC_edgeSet, hc_union, hiUnion]

/-- Core induction for Lemma 1 (`lem:leftover`): any edge subset `L ⊆ G.edgeSet` in which every
bulk vertex has even degree and every boundary vertex has degree `≤ 1` admits a pairwise
edge-disjoint decomposition into simple boundary-to-boundary paths and simple cycles. -/
theorem isLeftoverDecomp_of_degrees (dg : DecodingGraph V) :
    ∀ (n : ℕ) (L : Finset (Sym2 V)),
      (∀ e ∈ L, e ∈ dg.graph.edgeSet) →
      (∀ [DecidableRel (dg.edgeSubgraph L).Adj],
        (∀ v ∈ dg.bulk, Even ((dg.edgeSubgraph L).degree v)) ∧
        (∀ b ∈ dg.boundary, (dg.edgeSubgraph L).degree b ≤ 1) ∧
        (dg.boundary.filter (fun b ↦ (dg.edgeSubgraph L).degree b = 1)).card ≤ n) →
      IsLeftoverDecomp dg L := by
  intro n
  induction n with
  | zero =>
    intro L hL hdeg
    have hH_even : ∀ [DecidableRel (dg.edgeSubgraph L).Adj] (v : V),
        Even ((dg.edgeSubgraph L).degree v) := by
      intro inst v
      obtain ⟨hbulk, hbdry, hcard⟩ := hdeg
      by_cases hv : v ∈ dg.bulk
      · exact hbulk v hv
      · have hvb : v ∈ dg.boundary := dg.mem_boundary_iff.mpr hv
        have hle1 : (dg.edgeSubgraph L).degree v ≤ 1 := hbdry v hvb
        have hne1 : (dg.edgeSubgraph L).degree v ≠ 1 := by
          intro h1
          have hmem : v ∈ dg.boundary.filter (fun b ↦ (dg.edgeSubgraph L).degree b = 1) :=
            Finset.mem_filter.mpr ⟨hvb, h1⟩
          have hpos : 0 < (dg.boundary.filter (fun b ↦ (dg.edgeSubgraph L).degree b = 1)).card :=
            Finset.card_pos.mpr ⟨v, hmem⟩
          omega
        have hzero : (dg.edgeSubgraph L).degree v = 0 := by omega
        rw [hzero]
        exact ⟨0, rfl⟩
    obtain ⟨k, w, c, hc_cyc, hc_disj, hc_union⟩ :=
      exists_cycle_decomp_of_even_degree dg L.card L le_rfl hL hH_even
    refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, k, w, c,
      fun i ↦ i.elim0, hc_cyc, fun i ↦ i.elim0, hc_disj, fun i ↦ i.elim0, ?_⟩
    simpa only [Set.iUnion_of_empty, Set.empty_union] using hc_union
  | succ n ih =>
    intro L hL hdeg
    classical
    obtain ⟨hbulk, hbdry, hcard⟩ := hdeg
    let oddBdry := dg.boundary.filter (fun b ↦ (dg.edgeSubgraph L).degree b = 1)
    by_cases hempty : oddBdry = ∅
    · refine ih L hL ?_
      intro inst
      have hcard0 : (dg.boundary.filter (fun b ↦ (dg.edgeSubgraph L).degree b = 1)).card = 0 := by
        convert Finset.card_empty
        ext b
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        intro ⟨hb, hd⟩
        have : b ∈ oddBdry := Finset.mem_filter.mpr ⟨hb, by convert hd⟩
        rw [hempty] at this
        exact Finset.notMem_empty b this
      refine ⟨fun v hv ↦ ?_, fun b hb ↦ ?_, by omega⟩
      · convert hbulk v hv
      · convert hbdry b hb
    · obtain ⟨b₁, hb₁_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hb₁_bdry : b₁ ∈ dg.boundary := (Finset.mem_filter.mp hb₁_mem).1
      have hb₁_deg : (dg.edgeSubgraph L).degree b₁ = 1 := (Finset.mem_filter.mp hb₁_mem).2
      have hb₁_odd : Odd ((dg.edgeSubgraph L).degree b₁) := by rw [hb₁_deg]; exact odd_one
      obtain ⟨b₂, hb₂_ne, hreach, hb₂_odd⟩ := exists_ne_reachable_odd_degree hb₁_odd
      have hb₂_bdry : b₂ ∈ dg.boundary := by
        rw [dg.mem_boundary_iff]
        intro hbulk2
        exact (Nat.not_odd_iff_even.mpr (hbulk b₂ hbulk2)) hb₂_odd
      have hb₂_deg : (dg.edgeSubgraph L).degree b₂ = 1 := by
        have hle := hbdry b₂ hb₂_bdry
        rcases hb₂_odd with ⟨r, hr⟩
        omega
      obtain ⟨w₀⟩ := hreach
      let p₀H := w₀.toPath
      have hp₀H_path : p₀H.1.IsPath := p₀H.2
      let p₀ : dg.graph.Walk b₁ b₂ := p₀H.1.mapLe (dg.edgeSubgraph_le L)
      have hp₀_path : p₀.IsPath := isPath_mapLe (dg.edgeSubgraph_le L) hp₀H_path
      let P : Finset (Sym2 V) := p₀.edges.toFinset
      have hP_sub : P ⊆ L := by
        intro e he
        have he' : e ∈ p₀H.1.edges := by
          simpa [P, p₀, SimpleGraph.Walk.edges_mapLe_eq_edges] using he
        have heH : e ∈ (dg.edgeSubgraph L).edgeSet :=
          SimpleGraph.Walk.edges_subset_edgeSet p₀H.1 he'
        exact (dg.mem_edgeSet_edgeSubgraph_iff L).mp heH |>.2
      let L' : Finset (Sym2 V) := L \ P
      have hL'_sub : ∀ e ∈ L', e ∈ dg.graph.edgeSet :=
        fun e he ↦ hL e (Finset.mem_sdiff.mp he).1
      -- Incident edge count splits additively between `L'` and `P`.
      have hcount_add : ∀ x : V,
          (L.filter (fun e ↦ x ∈ e)).card =
            (L'.filter (fun e ↦ x ∈ e)).card + (P.filter (fun e ↦ x ∈ e)).card := by
        intro x
        have hdisj : Disjoint (L'.filter (fun e ↦ x ∈ e)) (P.filter (fun e ↦ x ∈ e)) := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he1).1).2 (Finset.mem_filter.mp he2).1
        have hunion : L.filter (fun e ↦ x ∈ e) =
            (L'.filter (fun e ↦ x ∈ e)) ∪ (P.filter (fun e ↦ x ∈ e)) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_union, L', Finset.mem_sdiff]
          constructor
          · intro ⟨heL, hxe⟩
            by_cases heP : e ∈ P
            · exact Or.inr ⟨heP, hxe⟩
            · exact Or.inl ⟨⟨heL, heP⟩, hxe⟩
          · rintro (⟨⟨heL, _⟩, hxe⟩ | ⟨heP, hxe⟩)
            · exact ⟨heL, hxe⟩
            · exact ⟨hP_sub heP, hxe⟩
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      -- Parity of incident edges of `P` at each vertex `x` via `syndrome_trail_edges`.
      have hP_parity : ∀ x : V,
          Odd (P.filter (fun e ↦ x ∈ e)).card ↔ x = b₁ ∨ x = b₂ := by
        intro x
        let dgAll : DecodingGraph V := ⟨dg.graph, Finset.univ⟩
        have hsyn := dgAll.syndrome_trail_edges (p := p₀) hp₀_path.isTrail
        have hmem := dgAll.mem_syndrome_iff P x
        have hx_in : x ∈ dgAll.syndrome P ↔ x = b₁ ∨ x = b₂ := by
          change x ∈ dgAll.syndrome p₀.edges.toFinset ↔ _
          rw [hsyn]
          simp only [dgAll, Finset.univ_inter, Finset.mem_symmDiff, Finset.mem_singleton]
          constructor
          · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact Or.inl ⟨rfl, hb₂_ne.symm⟩
            · exact Or.inr ⟨rfl, hb₂_ne⟩
        simpa [dgAll] using hmem.symm.trans hx_in
      -- Degrees in `dg.edgeSubgraph L'` satisfy the IH hypotheses.
      have hdegL' : ∀ x : V,
          (dg.edgeSubgraph L').degree x + (P.filter (fun e ↦ x ∈ e)).card =
            (dg.edgeSubgraph L).degree x := by
        intro x
        rw [dg.degree_edgeSubgraph_eq_card_filter hL'_sub x,
          dg.degree_edgeSubgraph_eq_card_filter hL x, hcount_add x]
      have hL'_bulk : ∀ v ∈ dg.bulk, Even ((dg.edgeSubgraph L').degree v) := by
        intro v hv
        have hne1 : v ≠ b₁ := fun h ↦ (dg.mem_boundary_iff.mp hb₁_bdry) (h ▸ hv)
        have hne2 : v ≠ b₂ := fun h ↦ (dg.mem_boundary_iff.mp hb₂_bdry) (h ▸ hv)
        have hPeven : Even (P.filter (fun e ↦ v ∈ e)).card := by
          rw [← Nat.not_odd_iff_even, hP_parity v]
          tauto
        have hLeven := hbulk v hv
        have hsum := hdegL' v
        rcases hPeven with ⟨a, ha⟩
        rcases hLeven with ⟨c, hc⟩
        exact ⟨c - a, by omega⟩
      have hL'_bdry : ∀ b ∈ dg.boundary, (dg.edgeSubgraph L').degree b ≤ 1 := by
        intro b hb
        have hsum := hdegL' b
        have hle := hbdry b hb
        omega
      have hL'_b₁ : (dg.edgeSubgraph L').degree b₁ = 0 := by
        have hsum := hdegL' b₁
        have hodd : Odd (P.filter (fun e ↦ b₁ ∈ e)).card := (hP_parity b₁).mpr (Or.inl rfl)
        rcases hodd with ⟨r, hr⟩
        omega
      have hL'_card :
          (dg.boundary.filter (fun b ↦ (dg.edgeSubgraph L').degree b = 1)).card ≤ n := by
        have hsub : dg.boundary.filter (fun b ↦ (dg.edgeSubgraph L').degree b = 1) ⊆
            oddBdry.erase b₁ := by
          intro b hb
          rw [Finset.mem_filter] at hb
          rw [Finset.mem_erase]
          refine ⟨fun hEq ↦ by rw [hEq, hL'_b₁] at hb; omega, ?_⟩
          rw [Finset.mem_filter]
          have hsum := hdegL' b
          have hle := hbdry b hb.1
          exact ⟨hb.1, by omega⟩
        have hle1 := Finset.card_le_card hsub
        have herase := Finset.card_erase_of_mem hb₁_mem
        have hodd_le : oddBdry.card ≤ n + 1 := hcard
        omega
      have hdecompL' : IsLeftoverDecomp dg L' := by
        refine ih L' hL'_sub ?_
        intro inst
        refine ⟨fun v hv ↦ ?_, fun b hb ↦ ?_, ?_⟩
        · convert hL'_bulk v hv
        · convert hL'_bdry b hb
        · convert hL'_card
      -- Prepend `p₀` to the decomposition of `L'`.
      obtain ⟨m, u, v, p, k, w, c, hp, hc, hp_disj, hc_disj, hpc_disj, hL'_eq⟩ := hdecompL'
      have hP_edgeSet : p₀.edgeSet = (P : Set (Sym2 V)) := by
        ext e
        simp [P, SimpleGraph.Walk.edgeSet]
      have hP_disj_L' : Disjoint p₀.edgeSet (L' : Set (Sym2 V)) := by
        rw [hP_edgeSet, Set.disjoint_left]
        intro e heP heL'
        exact (Finset.mem_sdiff.mp heL').2 heP
      let us : Fin (m + 1) → V := Fin.cons b₁ u
      let vs : Fin (m + 1) → V := Fin.cons b₂ v
      let ps : ∀ i : Fin (m + 1), dg.graph.Walk (us i) (vs i) :=
        Fin.cases (motive := fun i ↦ dg.graph.Walk (us i) (vs i)) p₀ p
      refine ⟨m + 1, us, vs, ps, k, w, c, ?_, hc, ?_, hc_disj, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact ⟨hp₀_path, hb₁_bdry, hb₂_bdry, hb₂_ne.symm⟩
        · intro i'; exact hp i'
      · intro i₁ i₂
        refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁
        · refine Fin.cases (fun h ↦ absurd rfl h) (fun i₂' _ ↦ ?_) i₂
          have hsub : (p i₂').edgeSet ⊆ (L' : Set (Sym2 V)) := by
            rw [hL'_eq]
            exact Set.subset_union_of_subset_left (Set.subset_iUnion (fun i ↦ (p i).edgeSet) i₂') _
          exact hP_disj_L'.mono_right hsub
        · refine Fin.cases (fun _ ↦ ?_) (fun i₂' hne' ↦ ?_) i₂
          · have hsub : (p i₁').edgeSet ⊆ (L' : Set (Sym2 V)) := by
              rw [hL'_eq]
              exact Set.subset_union_of_subset_left
                (Set.subset_iUnion (fun i ↦ (p i).edgeSet) i₁') _
            exact (hP_disj_L'.mono_right hsub).symm
          · exact hp_disj (fun h ↦ hne' (congrArg Fin.succ h))
      · intro i j
        refine Fin.cases ?_ (fun i' ↦ hpc_disj i' j) i
        have hsub : (c j).edgeSet ⊆ (L' : Set (Sym2 V)) := by
          rw [hL'_eq]
          exact Set.subset_union_of_subset_right (Set.subset_iUnion (fun j ↦ (c j).edgeSet) j) _
        exact hP_disj_L'.mono_right hsub
      · have hL_union : (L : Set (Sym2 V)) = (P : Set (Sym2 V)) ∪ (L' : Set (Sym2 V)) := by
          ext e
          simp only [Finset.mem_coe, Set.mem_union, L', Finset.mem_sdiff]
          constructor
          · intro heL
            by_cases heP : e ∈ P
            · exact Or.inl heP
            · exact Or.inr ⟨heL, heP⟩
          · rintro (heP | ⟨heL, _⟩)
            · exact hP_sub heP
            · exact heL
        have hiUnion : (⋃ i : Fin (m + 1), (ps i).edgeSet) =
            p₀.edgeSet ∪ (⋃ i : Fin m, (p i).edgeSet) := by
          ext e
          simp only [Set.mem_iUnion, Set.mem_union]
          constructor
          · rintro ⟨i, hi⟩
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
            · exact Or.inl hi
            · exact Or.inr ⟨i', hi⟩
          · rintro (h | ⟨i', h⟩)
            · exact ⟨0, h⟩
            · exact ⟨i'.succ, h⟩
        rw [hL_union, ← hP_edgeSet, hL'_eq, hiUnion, Set.union_assoc]

/-- **Lemma 1** (`main.tex`, `lem:leftover`, L340–343; proof in Appendix A, L1792–1809):
for any decoding graph whose boundary nodes have degree at most `1`, any error `E` and valid
correction `C` satisfying `σ(C) = σ(E)` produce a leftover `L = E ∆ C` that decomposes into
pairwise edge-disjoint simple cycles and simple paths between distinct boundary nodes. -/
theorem leftover_decomposition (dg : DecodingGraph V) [DecidableRel dg.graph.Adj]
    (hbdry : ∀ b ∈ dg.boundary, dg.graph.degree b ≤ 1)
    {E C : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, e ∈ dg.graph.edgeSet) (hC_sub : ∀ e ∈ C, e ∈ dg.graph.edgeSet)
    (hC : dg.syndrome C = dg.syndrome E) :
    IsLeftoverDecomp dg (E ∆ C) := by
  have hL : ∀ e ∈ E ∆ C, e ∈ dg.graph.edgeSet := by
    intro e he
    rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hE e h1
    · exact hC_sub e h2
  refine isLeftoverDecomp_of_degrees dg dg.boundary.card (E ∆ C) hL ?_
  intro inst
  refine ⟨fun v hv ↦ leftover_even_bulk_degree dg hE hC_sub hC hv,
    fun b hb ↦ le_trans (edgeSubgraph_degree_le dg (E ∆ C) b) (hbdry b hb),
    Finset.card_filter_le _ _⟩

/-- Lemma 1 specialized to the 2D distance-`d` surface code (`d ≥ 1`). -/
theorem surfaceCode2D_leftover_decomposition {d : ℕ} (hd : 1 ≤ d)
    {E C : Finset (Sym2 (SurfaceVert2D d))}
    (hE : ∀ e ∈ E, e ∈ (surfaceCode2D d).graph.edgeSet)
    (hC_sub : ∀ e ∈ C, e ∈ (surfaceCode2D d).graph.edgeSet)
    (hC : (surfaceCode2D d).syndrome C = (surfaceCode2D d).syndrome E) :
    IsLeftoverDecomp (surfaceCode2D d) (E ∆ C) :=
  leftover_decomposition (surfaceCode2D d)
    (fun _ hb ↦ le_of_eq (surfaceCode2D_boundary_degree_one hd hb)) hE hC_sub hC

/-- Lemma 1 specialized to the 3D faulty-measurement surface code (`d ≥ 1`). -/
theorem surfaceCode3D_leftover_decomposition {d τ : ℕ} (hd : 1 ≤ d)
    {E C : Finset (Sym2 (SurfaceVert3D d τ))}
    (hE : ∀ e ∈ E, e ∈ (surfaceCode3D d τ).graph.edgeSet)
    (hC_sub : ∀ e ∈ C, e ∈ (surfaceCode3D d τ).graph.edgeSet)
    (hC : (surfaceCode3D d τ).syndrome C = (surfaceCode3D d τ).syndrome E) :
    IsLeftoverDecomp (surfaceCode3D d τ) (E ∆ C) :=
  leftover_decomposition (surfaceCode3D d τ)
    (fun _ hb ↦ le_of_eq (surfaceCode3D_boundary_degree_one hd hb)) hE hC_sub hC

end LeftoverLemma

section FaultyMeasurements

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cumulative 2D syndrome sheet at measurement round `t`:
`S_t = [⨂_{u=0}^t σ(E_u)] ∆ F_t` (`main.tex`, `eq:2D_sheet`, L416–419). -/
def cumulativeSheet (dg : DecodingGraph V) (E : ℕ → Finset (Sym2 V))
    (F : ℕ → Finset V) (t : ℕ) : Finset V :=
  bigSymmDiff (Finset.range (t + 1)) (fun u ↦ dg.syndrome (E u)) ∆ F t

/-- Consecutive syndrome difference sheet `ΔS_t := S_t ∆ S_{t - 1}`
(`main.tex`, `eq:2D_difference_sheet`, L423). -/
def differenceSheet (dg : DecodingGraph V) (E : ℕ → Finset (Sym2 V))
    (F : ℕ → Finset V) (t : ℕ) : Finset V :=
  cumulativeSheet dg E F t ∆ cumulativeSheet dg E F (t - 1)

/-- **Difference-sheet identity** (`main.tex`, `eq:2D_difference_sheet`, L422–428):
for all `t ≥ 1`, `ΔS_t = σ(E_t) ∆ F_t ∆ F_{t - 1}`. -/
theorem differenceSheet_eq (dg : DecodingGraph V) (E : ℕ → Finset (Sym2 V))
    (F : ℕ → Finset V) {t : ℕ} (ht : 1 ≤ t) :
    differenceSheet dg E F t = dg.syndrome (E t) ∆ F t ∆ F (t - 1) := by
  unfold differenceSheet cumulativeSheet
  have hrange : Finset.range (t + 1) = insert t (Finset.range t) := Finset.range_add_one
  have hpred : t - 1 + 1 = t := Nat.sub_add_cancel ht
  rw [hpred, hrange, bigSymmDiff_insert Finset.notMem_range_self]
  ext v
  simp only [Finset.mem_symmDiff]
  tauto

/-- Horizontal (spatial) 3D edge set built from per-sheet 2D errors
`E : Fin τ → Finset (Sym2 (SurfaceVert2D d))` (`main.tex`, Section 2.1.2, L441–466). -/
def error3DHorizontal (d τ : ℕ) (E : Fin τ → Finset (Sym2 (SurfaceVert2D d))) :
    Finset (Sym2 (SurfaceVert3D d τ)) :=
  Finset.univ.biUnion fun t : Fin τ ↦ (E t).image (Sym2.map fun v ↦ (t, v))

/-- Vertical timelike edge set corresponding to measurement faults `F (t + 1)` between sheets `t`
and `t + 1` (`0 ≤ t < τ - 1`). -/
def error3DVertical (d τ : ℕ) (F : ℕ → Finset (SurfaceVert2D d)) :
    Finset (Sym2 (SurfaceVert3D d τ)) :=
  (Finset.univ : Finset (Fin (τ - 1))).biUnion fun t ↦
    (F (t.val + 1)).image fun v ↦
      s((⟨t.val, by omega⟩, v), (⟨t.val + 1, by omega⟩, v))

/-- Equivalence of the 3D surface-code syndrome with the stacked 2D difference sheets under
global decoding (`F 0 = ∅`, `F τ = ∅`, `F k ⊆ bulk`, `main.tex`, Section 2.1.2, L449–476):
on sheet `t : Fin τ`, `(t, v) ∈ σ_{3D}(E_horiz ∪ E_vert) ↔ v ∈ σ_{2D}(E t) ∆ F (t + 1) ∆ F t`. -/
theorem syndrome_surfaceCode3D_eq_differenceSheets (d τ : ℕ)
    (E : Fin τ → Finset (Sym2 (SurfaceVert2D d)))
    (F : ℕ → Finset (SurfaceVert2D d))
    (hF0 : F 0 = ∅) (hFτ : F τ = ∅)
    (hFbulk : ∀ k, F k ⊆ (surfaceCode2D d).bulk)
    (t : Fin τ) (v : SurfaceVert2D d) :
    (t, v) ∈ (surfaceCode3D d τ).syndrome
        (error3DHorizontal d τ E ∪ error3DVertical d τ F) ↔
      v ∈ (surfaceCode2D d).syndrome (E t) ∆ F (t.val + 1) ∆ F t.val := by
  -- Horizontal and vertical edge sets are disjoint because horizontal edges stay within one sheet
  -- whereas vertical edges connect distinct sheets `t` and `t + 1`.
  have hdisjHV : Disjoint (error3DHorizontal d τ E) (error3DVertical d τ F) := by
    rw [Finset.disjoint_left]
    intro e heH heV
    simp only [error3DHorizontal, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at heH
    simp only [error3DVertical, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at heV
    rcases heH with ⟨s, e₂, _, rfl⟩
    rcases heV with ⟨r, w, _, hEq⟩
    induction e₂ using Sym2.ind with
    | _ x y =>
      rw [Sym2.map_mk, Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' := congrArg (fun p : SurfaceVert3D d τ ↦ p.1.val) h1
        have h2' := congrArg (fun p : SurfaceVert3D d τ ↦ p.1.val) h2
        simp at h1' h2'; omega
      · have h1' := congrArg (fun p : SurfaceVert3D d τ ↦ p.1.val) h1
        have h2' := congrArg (fun p : SurfaceVert3D d τ ↦ p.1.val) h2
        simp at h1' h2'; omega
  rw [← Finset.symmDiff_eq_union hdisjHV, DecodingGraph.syndrome_symmDiff]
  -- Compute horizontal contribution at `(t, v)`.
  have hHoriz : (t, v) ∈ (surfaceCode3D d τ).syndrome (error3DHorizontal d τ E) ↔
      v ∈ (surfaceCode2D d).syndrome (E t) := by
    rw [DecodingGraph.mem_syndrome_iff, DecodingGraph.mem_syndrome_iff,
      mem_surfaceBulk3D_iff, mem_surfaceBulk2D_iff]
    refine and_congr Iff.rfl ?_
    have hcard : ((error3DHorizontal d τ E).filter (fun e ↦ (t, v) ∈ e)).card =
        ((E t).filter (fun e ↦ v ∈ e)).card := by
      refine Finset.card_bij (fun e _ ↦ Sym2.map Prod.snd e) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, error3DHorizontal, Finset.mem_biUnion, Finset.mem_univ,
          true_and, Finset.mem_image] at he ⊢
        rcases he with ⟨⟨s, e₂, he₂, rfl⟩, htv⟩
        induction e₂ using Sym2.ind with
        | _ x y =>
          change (t, v) ∈ s((s, x), (s, y)) at htv
          change s(x, y) ∈ E t ∧ v ∈ s(x, y)
          simp only [Sym2.mem_iff, Prod.mk.injEq] at htv ⊢
          rcases htv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨he₂, Or.inl rfl⟩
          · exact ⟨he₂, Or.inr rfl⟩
      · intro e₁ he₁ e₂ he₂ hEq
        simp only [Finset.mem_filter, error3DHorizontal, Finset.mem_biUnion, Finset.mem_univ,
          true_and, Finset.mem_image] at he₁ he₂
        rcases he₁ with ⟨⟨s₁, a₁, _, rfl⟩, htv₁⟩
        rcases he₂ with ⟨⟨s₂, a₂, _, rfl⟩, htv₂⟩
        induction a₁ using Sym2.ind with
        | _ x₁ y₁ =>
          induction a₂ using Sym2.ind with
          | _ x₂ y₂ =>
            change (t, v) ∈ s((s₁, x₁), (s₁, y₁)) at htv₁
            change (t, v) ∈ s((s₂, x₂), (s₂, y₂)) at htv₂
            change s(x₁, y₁) = s(x₂, y₂) at hEq
            simp only [Sym2.mem_iff, Prod.mk.injEq] at htv₁ htv₂
            have hs₁ : s₁ = t := by rcases htv₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.symm
            have hs₂ : s₂ = t := by rcases htv₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.symm
            rw [hs₁, hs₂]
            exact congrArg (Sym2.map fun w ↦ (t, w)) hEq
      · intro e₂ he₂
        simp only [Finset.mem_filter] at he₂
        refine ⟨Sym2.map (fun w ↦ (t, w)) e₂, ?_, ?_⟩
        · simp only [Finset.mem_filter, error3DHorizontal, Finset.mem_biUnion, Finset.mem_univ,
            true_and, Finset.mem_image]
          refine ⟨⟨t, e₂, he₂.1, rfl⟩, ?_⟩
          induction e₂ using Sym2.ind with
          | _ x y =>
            change (t, v) ∈ s((t, x), (t, y))
            simp only [Sym2.mem_iff] at he₂ ⊢
            rcases he₂.2 with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
        · induction e₂ using Sym2.ind with
          | _ x y => rfl
    rw [hcard]
  -- Compute vertical contribution at `(t, v)`.
  have hVert : (t, v) ∈ (surfaceCode3D d τ).syndrome (error3DVertical d τ F) ↔
      v ∈ F (t.val + 1) ∆ F t.val := by
    -- Express the filtered vertical edges incident to `(t, v)` explicitly.
    have hVertFilt :
        (error3DVertical d τ F).filter (fun e ↦ (t, v) ∈ e) =
          (if h1 : t.val + 1 < τ ∧ v ∈ F (t.val + 1) then
              {s((t, v), (⟨t.val + 1, h1.1⟩, v))} else ∅) ∪
          (if h2 : 0 < t.val ∧ v ∈ F t.val then
              {s((⟨t.val - 1, by omega⟩, v), (t, v))} else ∅) := by
      ext e
      simp only [Finset.mem_filter, error3DVertical, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_image, Finset.mem_union]
      constructor
      · rintro ⟨⟨r, w, hw, rfl⟩, htv⟩
        simp only [Sym2.mem_iff, Prod.mk.injEq] at htv
        rcases htv with ⟨h1, rfl⟩ | ⟨h2, rfl⟩
        · have hr : r.val = t.val := (congrArg Fin.val h1).symm
          have hlt : t.val + 1 < τ := by omega
          have hmem : v ∈ F (t.val + 1) := by simpa [hr] using hw
          left
          simp only [hlt, hmem, and_self, ↓reduceDIte, Finset.mem_singleton]
          congr 1 <;> exact Prod.ext (Fin.ext (by simp; omega)) rfl
        · have hr : r.val + 1 = t.val := (congrArg Fin.val h2).symm
          have hpos : 0 < t.val := by omega
          have hmem : v ∈ F t.val := by simpa [hr] using hw
          right
          simp only [hpos, hmem, and_self, ↓reduceDIte, Finset.mem_singleton]
          congr 1 <;> exact Prod.ext (Fin.ext (by simp; omega)) rfl
      · rintro (hL | hR)
        · split_ifs at hL with h1
          · rw [Finset.mem_singleton] at hL; subst hL
            refine ⟨⟨⟨t.val, by omega⟩, v, h1.2, rfl⟩, Sym2.mem_mk_left _ _⟩
          · exact absurd hL (Finset.notMem_empty e)
        · split_ifs at hR with h2
          · rw [Finset.mem_singleton] at hR; subst hR
            refine ⟨⟨⟨t.val - 1, by omega⟩, v, by simpa [Nat.sub_add_cancel h2.1] using h2.2, ?_⟩,
              Sym2.mem_mk_right _ _⟩
            congr 1; exact Prod.ext (Fin.ext (by simp; omega)) rfl
          · exact absurd hR (Finset.notMem_empty e)
    have hVertCard :
        ((error3DVertical d τ F).filter (fun e ↦ (t, v) ∈ e)).card =
          (if t.val + 1 < τ ∧ v ∈ F (t.val + 1) then 1 else 0) +
          (if 0 < t.val ∧ v ∈ F t.val then 1 else 0) := by
      rw [hVertFilt, Finset.card_union_of_disjoint]
      · congr 1
        · split_ifs <;> simp
        · split_ifs <;> simp
      · split_ifs with h1 h2
        · rw [Finset.disjoint_singleton]
          intro hEq
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨_, hb⟩ | ⟨_, hb⟩
          · have hb' := congrArg (fun p : SurfaceVert3D d τ ↦ p.1.val) hb; simp at hb'
          · have hb' := congrArg (fun p : SurfaceVert3D d τ ↦ p.1.val) hb; simp at hb'; omega
        · exact Finset.disjoint_empty_right _
        · exact Finset.disjoint_empty_left _
        · exact Finset.disjoint_empty_left _
    have hmem1 : (t.val + 1 < τ ∧ v ∈ F (t.val + 1)) ↔ v ∈ F (t.val + 1) := by
      constructor
      · exact fun h ↦ h.2
      · intro hv
        have htlt := t.isLt
        by_cases hEq : t.val + 1 = τ
        · rw [hEq, hFτ] at hv; exact absurd hv (Finset.notMem_empty v)
        · exact ⟨by omega, hv⟩
    have hmem2 : (0 < t.val ∧ v ∈ F t.val) ↔ v ∈ F t.val := by
      constructor
      · exact fun h ↦ h.2
      · intro hv
        by_cases hEq : t.val = 0
        · rw [hEq, hF0] at hv; exact absurd hv (Finset.notMem_empty v)
        · exact ⟨by omega, hv⟩
    rw [DecodingGraph.mem_syndrome_iff, mem_surfaceBulk3D_iff, hVertCard]
    simp only [hmem1, hmem2, Finset.mem_symmDiff]
    by_cases h1 : v ∈ F (t.val + 1) <;> by_cases h2 : v ∈ F t.val
    · simp [h1, h2]
    · have hvb : 0 < v.2.val ∧ v.2.val < d :=
        (mem_surfaceBulk2D_iff d v).mp (hFbulk (t.val + 1) h1)
      simp [h1, h2, hvb]
    · have hvb : 0 < v.2.val ∧ v.2.val < d :=
        (mem_surfaceBulk2D_iff d v).mp (hFbulk t.val h2)
      simp [h1, h2, hvb]
    · simp [h1, h2]
  rw [Finset.mem_symmDiff, hHoriz, hVert, Finset.mem_symmDiff]
  simp only [Finset.mem_symmDiff]
  tauto

end FaultyMeasurements

section ClusterActivity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A cluster `C` (a subgraph of `dg.graph`) is *inactive* with respect to syndrome `S` iff there
exists a local correction `corr ⊆ E_C` whose syndrome equals `S ∩ V_C`
(`main.tex`, Section 2.2.1, L562–565). -/
def ClusterInactive (dg : DecodingGraph V) (S : Finset V) (C : dg.graph.Subgraph) : Prop :=
  ∃ corr : Finset (Sym2 V),
    (∀ e ∈ corr, e ∈ C.edgeSet) ∧ (dg.syndrome corr : Set V) = (S : Set V) ∩ C.verts

/-- A cluster `C` is *active* iff it is not inactive (`main.tex`, Section 2.2.1, L562–565). -/
def ClusterActive (dg : DecodingGraph V) (S : Finset V) (C : dg.graph.Subgraph) : Prop :=
  ¬ ClusterInactive dg S C

omit [Fintype V] [DecidableEq V] in
/-- Helper: given a connected subgraph `C` and vertices `u, v ∈ C.verts`, there exists a simple
path in `dg.graph` from `u` to `v` whose edges all lie in `C.edgeSet`. -/
private theorem exists_path_in_subgraph {G : SimpleGraph V} {C : G.Subgraph} (hC : C.Connected)
    {u v : V} (hu : u ∈ C.verts) (hv : v ∈ C.verts) :
    ∃ p : G.Walk u v, p.IsPath ∧ ∀ e ∈ p.edges, e ∈ C.edgeSet := by
  classical
  have hreach : C.coe.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := hC ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨w⟩ := hreach
  let q := w.toPath
  have hpath : (q.1.map C.hom).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact q.2.support_nodup.map Subtype.val_injective
  have hedges : ∀ e ∈ (q.1.map C.hom).edges, e ∈ C.edgeSet := by
    intro e he
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    have heC : e' ∈ C.coe.edgeSet := SimpleGraph.Walk.edges_subset_edgeSet q.1 he'
    rw [← SimpleGraph.Subgraph.image_coe_edgeSet_coe]
    exact ⟨e', heC, rfl⟩
  refine ⟨(q.1.map C.hom).copy rfl rfl,
    (SimpleGraph.Walk.isPath_copy _ rfl rfl).mpr hpath,
    fun e he ↦ hedges e he⟩

/-- Helper: given a connected cluster `C` and any even-cardinality finset `D ⊆ V_bulk ∩ V_C`,
there exists an edge subset `corr ⊆ E_C` with `σ(corr) = D`. -/
private theorem exists_corr_of_even_card (dg : DecodingGraph V) {C : dg.graph.Subgraph}
    (hC : C.Connected) :
    ∀ (k : ℕ) (D : Finset V),
      D.card = 2 * k →
      D ⊆ dg.bulk →
      (D : Set V) ⊆ C.verts →
      ∃ corr : Finset (Sym2 V), (∀ e ∈ corr, e ∈ C.edgeSet) ∧ dg.syndrome corr = D := by
  intro k
  induction k with
  | zero =>
    intro D hcard _ _
    have hD : D = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp [hD]⟩
  | succ k ih =>
    intro D hcard hDbulk hDC
    have hne : D.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, huD⟩ := hne
    have hne2 : (D.erase u).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem huD]
      omega
    obtain ⟨v, hvD'⟩ := hne2
    have hvu : v ≠ u := (Finset.mem_erase.mp hvD').1
    have hvD : v ∈ D := (Finset.mem_erase.mp hvD').2
    have huC : u ∈ C.verts := hDC huD
    have hvC : v ∈ C.verts := hDC hvD
    obtain ⟨q, hq_path, hq_edges_list⟩ := exists_path_in_subgraph hC huC hvC
    have hq_edges : ∀ e ∈ q.edges.toFinset, e ∈ C.edgeSet :=
      fun e he ↦ hq_edges_list e (List.mem_toFinset.mp he)
    have hq_syn : dg.syndrome q.edges.toFinset = {u, v} :=
      dg.syndrome_path_bulk (hDbulk huD) (hDbulk hvD) hvu.symm hq_path
    let D' := (D.erase u).erase v
    have hD'_card : D'.card = 2 * k := by
      rw [Finset.card_erase_of_mem hvD', Finset.card_erase_of_mem huD]
      omega
    have hD'_sub : D' ⊆ D :=
      (Finset.erase_subset v _).trans (Finset.erase_subset u D)
    obtain ⟨corr', hcorr'_edges, hcorr'_syn⟩ :=
      ih D' hD'_card (hD'_sub.trans hDbulk) ((Finset.coe_subset.mpr hD'_sub).trans hDC)
    refine ⟨corr' ∆ q.edges.toFinset, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hcorr'_edges e h1
      · exact hq_edges e h2
    · rw [dg.syndrome_symmDiff, hcorr'_syn, hq_syn]
      ext x
      simp only [D', Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases hxu : x = u
      · subst hxu; simp [huD, hvu.symm]
      · by_cases hxv : x = v
        · subst hxv; simp [hvD, hvu]
        · simp [hxu, hxv]

/-- **Appendix B Lemma** (`main.tex`, L1814–1862): a connected cluster `C` is inactive iff it has
an even number of defects or touches a boundary node. -/
theorem cluster_inactive_iff (dg : DecodingGraph V) {S : Finset V} (hS : S ⊆ dg.bulk)
    {C : dg.graph.Subgraph} (hC : C.Connected) :
    ClusterInactive dg S C ↔
      Even ((S : Set V) ∩ C.verts).ncard ∨ ((dg.boundary : Set V) ∩ C.verts).Nonempty := by
  classical
  let D : Finset V := S.filter (fun v ↦ v ∈ C.verts)
  have hD_coe : (D : Set V) = (S : Set V) ∩ C.verts := by
    ext x; simp [D]
  have hD_card : ((S : Set V) ∩ C.verts).ncard = D.card := by
    rw [← hD_coe, Set.ncard_coe_finset]
  constructor
  · rintro ⟨corr, hcorr_edges, hcorr_syn⟩
    by_cases hbdry : ((dg.boundary : Set V) ∩ C.verts).Nonempty
    · exact Or.inr hbdry
    · left
      rw [hD_card]
      have hCbulk : ∀ v ∈ C.verts, v ∈ dg.bulk := by
        intro v hv
        by_contra hnb
        exact hbdry ⟨v, dg.mem_boundary_iff.mpr hnb, hv⟩
      have hsyn_eq : dg.syndrome corr = D := by
        rw [← Finset.coe_inj, hcorr_syn, hD_coe]
      rw [← hsyn_eq]
      have hcorr_eq : dg.syndrome corr = bigSymmDiff corr (fun e ↦ dg.syndrome {e}) := by
        have h := dg.syndrome_bigSymmDiff_finset corr (fun e ↦ {e})
        have hfold : bigSymmDiff corr (fun e : Sym2 V ↦ ({e} : Finset (Sym2 V))) = corr := by
          ext e
          rw [mem_bigSymmDiff_iff]
          by_cases he : e ∈ corr
          · have hfilt : corr.filter (fun i ↦ e ∈ ({i} : Finset (Sym2 V))) = {e} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
              exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ he, h.symm⟩⟩
            rw [hfilt, Finset.card_singleton]
            simp [he]
          · have hfilt : corr.filter (fun i ↦ e ∈ ({i} : Finset (Sym2 V))) = ∅ := by
              ext i; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
                iff_false, not_and]
              intro hi hEq; exact he (hEq ▸ hi)
            rw [hfilt, Finset.card_empty]
            simp [he]
        rwa [hfold] at h
      rw [hcorr_eq]
      apply even_card_bigSymmDiff
      intro e he
      have heC : e ∈ C.edgeSet := hcorr_edges e he
      have heG : e ∈ dg.graph.edgeSet := C.edgeSet_subset heC
      have hsub : e.toFinset ⊆ dg.bulk := by
        intro v hv
        exact hCbulk v (C.mem_verts_of_mem_edge heC (Sym2.mem_toFinset.mp hv))
      rw [dg.syndrome_singleton, Finset.inter_eq_right.mpr hsub,
        card_toFinset_of_not_isDiag (dg.graph.not_isDiag_of_mem_edgeSet heG)]
      exact even_two
  · intro h
    have hDbulk : D ⊆ dg.bulk := (Finset.filter_subset _ S).trans hS
    have hDC : (D : Set V) ⊆ C.verts := by
      intro x hx
      rw [hD_coe] at hx
      exact hx.2
    rcases h with heven | ⟨b, hb_bdry, hbC⟩
    · rw [hD_card] at heven
      rcases heven with ⟨k, hk⟩
      obtain ⟨corr, hcorr_edges, hcorr_syn⟩ :=
        exists_corr_of_even_card dg hC k D (by omega) hDbulk hDC
      exact ⟨corr, hcorr_edges, by rw [hcorr_syn, hD_coe]⟩
    · by_cases heven : Even D.card
      · rcases heven with ⟨k, hk⟩
        obtain ⟨corr, hcorr_edges, hcorr_syn⟩ :=
          exists_corr_of_even_card dg hC k D (by omega) hDbulk hDC
        exact ⟨corr, hcorr_edges, by rw [hcorr_syn, hD_coe]⟩
      · have hodd : Odd D.card := Nat.not_even_iff_odd.mp heven
        rcases hodd with ⟨k, hk⟩
        have hne : D.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨u, huD⟩ := hne
        have huC : u ∈ C.verts := hDC huD
        obtain ⟨q, hq_path, hq_edges_list⟩ := exists_path_in_subgraph hC huC hbC
        have hq_edges : ∀ e ∈ q.edges.toFinset, e ∈ C.edgeSet :=
          fun e he ↦ hq_edges_list e (List.mem_toFinset.mp he)
        have hq_syn : dg.syndrome q.edges.toFinset = {u} :=
          dg.syndrome_path_bulk_boundary (hDbulk huD) hb_bdry hq_path
        let D' := D.erase u
        have hD'_card : D'.card = 2 * k := by
          rw [Finset.card_erase_of_mem huD]; omega
        have hD'_sub : D' ⊆ D := Finset.erase_subset u D
        obtain ⟨corr', hcorr'_edges, hcorr'_syn⟩ :=
          exists_corr_of_even_card dg hC k D' hD'_card (hD'_sub.trans hDbulk)
            ((Finset.coe_subset.mpr hD'_sub).trans hDC)
        refine ⟨corr' ∆ q.edges.toFinset, ?_, ?_⟩
        · intro e he
          rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hcorr'_edges e h1
          · exact hq_edges e h2
        · rw [dg.syndrome_symmDiff, hcorr'_syn, hq_syn, ← hD_coe]
          congr 1
          ext x
          simp only [D', Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_singleton]
          by_cases hxu : x = u
          · subst hxu; simp [huD]
          · simp [hxu]

/-- **Lemma 2** (`main.tex`, `lem:cluster_activity`, L573–581): a connected cluster `C` is active
iff it has an odd number of defects and touches no boundary node. -/
theorem cluster_active_iff (dg : DecodingGraph V) {S : Finset V} (hS : S ⊆ dg.bulk)
    {C : dg.graph.Subgraph} (hC : C.Connected) :
    ClusterActive dg S C ↔
      Odd ((S : Set V) ∩ C.verts).ncard ∧ Disjoint (dg.boundary : Set V) C.verts := by
  rw [ClusterActive, cluster_inactive_iff dg hS hC, not_or, Nat.not_even_iff_odd,
    Set.not_nonempty_iff_eq_empty, Set.disjoint_iff_inter_eq_empty]

/-- Finset-typed version of Lemma 2 (`lem:cluster_activity`) for clusters with decidable vertex
membership. -/
theorem cluster_active_iff_finset (dg : DecodingGraph V) {S : Finset V} (hS : S ⊆ dg.bulk)
    {C : dg.graph.Subgraph} (hC : C.Connected) [DecidablePred (· ∈ C.verts)] :
    ClusterActive dg S C ↔
      Odd (S.filter (fun v ↦ v ∈ C.verts)).card ∧
      Disjoint dg.boundary (Finset.univ.filter (fun v ↦ v ∈ C.verts)) := by
  rw [cluster_active_iff dg hS hC]
  have h1 : ((S : Set V) ∩ C.verts).ncard = (S.filter (fun v ↦ v ∈ C.verts)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x; simp
  have h2 : Disjoint (dg.boundary : Set V) C.verts ↔
      Disjoint dg.boundary (Finset.univ.filter (fun v ↦ v ∈ C.verts)) := by
    rw [Set.disjoint_left, Finset.disjoint_left]
    simp
  rw [h1, h2]

end ClusterActivity

end Papers.arxiv_2305_18534
