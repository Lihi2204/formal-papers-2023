module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Binlong Li, Nika Salia, Casey
   Tompkins, Kitti Varga, Manran Zhu, "On graphs without cycles of length 0 modulo 4",
   arXiv:2312.09999 (v1), https://arxiv.org/abs/2312.09999v1, DOI:
   https://doi.org/10.1016/j.jctb.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Tactic.FinCases

/-!
# Extremal Block Graphs Avoiding Cycles of Length Divisible by Four

This module constructs the extremal block graphs `l8Graph` ($L_8$) and `l13Graph` ($L_{13}$)
avoiding cycles of length $0 \pmod 4$, and establishes their connectivity, exact edge counts, and
cycle-length properties.

## Main declarations

* `Papers.arxiv_2312_09999.l8Graph`, `Papers.arxiv_2312_09999.l8Graph_def`,
  `Papers.arxiv_2312_09999.l8Graph_adj`, `Papers.arxiv_2312_09999.instDecidableRelL8GraphAdj`:
  the $8$-vertex, $11$-edge block $L_8$, together with `card_edgeFinset_l8Graph`,
  `connected_l8Graph`, `exists_isCycle_l8Graph`, and `not_dvd_four_length_isCycle_l8Graph`.
* `Papers.arxiv_2312_09999.l13Graph`, `Papers.arxiv_2312_09999.l13Graph_def`,
  `Papers.arxiv_2312_09999.l13Graph_adj`,
  `Papers.arxiv_2312_09999.instDecidableRelL13GraphAdj`: the $13$-vertex, $19$-edge block
  $L_{13}$, together with `card_edgeFinset_l13Graph`, `connected_l13Graph`,
  `exists_isCycle_l13Graph`, and `not_dvd_four_length_isCycle_l13Graph`.

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 4 (`\label{extremal}`, Figure 6
  `\label{FiL8L13}`, lines 618–645): `l8Graph`, `l13Graph`, and their connectivity, edge-count,
  and cycle-length theorems.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. The 8-Vertex Block `l8Graph` ($L_8$) -/

private def l8Edges : Finset (Sym2 (Fin 8)) :=
  {s(0, 4), s(0, 1), s(2, 3), s(3, 6), s(4, 5), s(2, 0),
   s(2, 4), s(6, 1), s(6, 5), s(4, 7), s(5, 7)}

/-- The $8$-vertex, $11$-edge simple graph $L_8$ avoiding cycles of length divisible by $4$. -/
def l8Graph : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet
    ({s(0, 4), s(0, 1), s(2, 3), s(3, 6), s(4, 5), s(2, 0),
      s(2, 4), s(6, 1), s(6, 5), s(4, 7), s(5, 7)} : Set (Sym2 (Fin 8)))

lemma l8Graph_def :
    l8Graph =
      SimpleGraph.fromEdgeSet
        ({s(0, 4), s(0, 1), s(2, 3), s(3, 6), s(4, 5), s(2, 0),
          s(2, 4), s(6, 1), s(6, 5), s(4, 7), s(5, 7)} : Set (Sym2 (Fin 8))) :=
  rfl

@[simp, grind =]
lemma l8Graph_adj (u v : Fin 8) :
    l8Graph.Adj u v ↔
      s(u, v) ∈ ({s(0, 4), s(0, 1), s(2, 3), s(3, 6), s(4, 5), s(2, 0),
        s(2, 4), s(6, 1), s(6, 5), s(4, 7), s(5, 7)} : Finset (Sym2 (Fin 8))) := by
  have heq : (l8Edges : Set (Sym2 (Fin 8))) =
      {s(0, 4), s(0, 1), s(2, 3), s(3, 6), s(4, 5), s(2, 0),
       s(2, 4), s(6, 1), s(6, 5), s(4, 7), s(5, 7)} := by
    simp [l8Edges]
  rw [l8Graph_def, ← heq, fromEdgeSet_adj, Finset.mem_coe]
  change (s(u, v) ∈ l8Edges ∧ u ≠ v) ↔ s(u, v) ∈ l8Edges
  rw [and_iff_left_of_imp]
  intro h hne
  subst hne
  revert u h
  decide

/-- Decidability of adjacency in `l8Graph`. -/
instance instDecidableRelL8GraphAdj : DecidableRel l8Graph.Adj := fun u v ↦
  decidable_of_iff' _ (l8Graph_adj u v)

/-- The graph `l8Graph` has both adjacent and non-adjacent pairs of distinct vertices. -/
private lemma exists_adj_and_not_adj_l8Graph :
    (∃ u v : Fin 8, u ≠ v ∧ l8Graph.Adj u v) ∧
      (∃ u v : Fin 8, u ≠ v ∧ ¬ l8Graph.Adj u v) :=
  ⟨⟨0, 4, by decide, by decide⟩, ⟨0, 3, by decide, by decide⟩⟩

/-- The graph `l8Graph` has exactly $11$ edges. -/
theorem card_edgeFinset_l8Graph : l8Graph.edgeFinset.card = 11 := by
  have heq : l8Graph.edgeFinset = l8Edges := by
    ext e
    refine Sym2.ind (fun u v ↦ ?_) e
    simp [l8Edges]
  rw [heq]
  decide

/-- The graph `l8Graph` is connected. -/
theorem connected_l8Graph : l8Graph.Connected := by
  refine Connected.mk fun u v ↦ ?_
  suffices h0 : ∀ w : Fin 8, l8Graph.Reachable 0 w from (h0 u).symm.trans (h0 v)
  have r0 : l8Graph.Reachable 0 0 := Reachable.rfl
  have r1 : l8Graph.Reachable 0 1 := Adj.reachable (by decide)
  have r2 : l8Graph.Reachable 0 2 := Adj.reachable (by decide)
  have r4 : l8Graph.Reachable 0 4 := Adj.reachable (by decide)
  have r3 : l8Graph.Reachable 0 3 := r2.trans (Adj.reachable (by decide))
  have r5 : l8Graph.Reachable 0 5 := r4.trans (Adj.reachable (by decide))
  have r6 : l8Graph.Reachable 0 6 := r1.trans (Adj.reachable (by decide))
  have r7 : l8Graph.Reachable 0 7 := r4.trans (Adj.reachable (by decide))
  intro w
  fin_cases w
  exacts [r0, r1, r2, r3, r4, r5, r6, r7]

/-- The graph `l8Graph` contains a cycle (exhibiting non-vacuity of cycle-length theorems). -/
theorem exists_isCycle_l8Graph : ∃ (v : Fin 8) (c : l8Graph.Walk v v), c.IsCycle := by
  refine ⟨0, Walk.cons (u := 0) (v := 2) (by decide)
    (Walk.cons (u := 2) (v := 4) (by decide)
      (Walk.cons (u := 4) (v := 0) (by decide) Walk.nil)), ?_⟩
  rw [Walk.cons_isCycle_iff]
  refine ⟨?_, by decide⟩
  rw [Walk.cons_isPath_iff]
  exact ⟨Walk.IsPath.mk' (by decide), by decide⟩

private lemma l8Graph_no_four_cycle (a b d e : Fin 8)
    (hab : l8Graph.Adj a b) (hbd : l8Graph.Adj b d)
    (hde : l8Graph.Adj d e) (hea : l8Graph.Adj e a)
    (hbe : b ≠ e) (had : a ≠ d) : False := by
  have h1 : ∀ a : Fin 8, ∀ b ∈ l8Graph.neighborFinset a, ∀ d ∈ l8Graph.neighborFinset b,
      ∀ e ∈ l8Graph.neighborFinset d,
      l8Graph.Adj e a → b ≠ e → a ≠ d → False := by decide
  exact h1 a b (by simpa using hab) d (by simpa using hbd) e (by simpa using hde) hea hbe had

private lemma deg_two_cycle_edges {V : Type*} {G : SimpleGraph V}
    {v : V} {c : G.Walk v v} (hc : c.IsCycle)
    {u x y : V} (hu : u ∈ c.support)
    (hdeg : ∀ w, G.Adj u w → w = x ∨ w = y) :
    s(u, x) ∈ c.edges ∧ s(u, y) ∈ c.edges := by
  classical
  let c' := c.rotate u hu
  have hc' : c'.IsCycle := hc.rotate hu
  have hadj_snd : G.Adj u c'.snd := c'.adj_snd hc'.not_nil
  have hadj_pen : G.Adj c'.penultimate u := c'.adj_penultimate hc'.not_nil
  have hne : c'.snd ≠ c'.penultimate := hc'.snd_ne_penultimate
  have hsnd_mem : s(u, c'.snd) ∈ c'.edges := c'.mk_start_snd_mem_edges hc'.not_nil
  have hpen_mem : s(u, c'.penultimate) ∈ c'.edges := by
    rw [Sym2.eq_swap]
    exact c'.mk_penultimate_end_mem_edges hc'.not_nil
  have hrot : ∀ e, e ∈ c'.edges ↔ e ∈ c.edges := fun e ↦ (c.rotate_edges u hu).mem_iff
  rcases hdeg c'.snd hadj_snd with hs | hs <;>
    rcases hdeg c'.penultimate hadj_pen.symm with hp | hp
  · exact (hne (hs.trans hp.symm)).elim
  · rw [hs] at hsnd_mem; rw [hp] at hpen_mem
    exact ⟨(hrot _).mp hsnd_mem, (hrot _).mp hpen_mem⟩
  · rw [hs] at hsnd_mem; rw [hp] at hpen_mem
    exact ⟨(hrot _).mp hpen_mem, (hrot _).mp hsnd_mem⟩
  · exact (hne (hs.trans hp.symm)).elim

private lemma not_mem_edges_of_two_other_edges {V : Type*} {G : SimpleGraph V}
    {v : V} {c : G.Walk v v} (hc : c.IsCycle)
    {u x y z : V} (hx : s(u, x) ∈ c.edges) (hy : s(u, y) ∈ c.edges)
    (hxy : x ≠ y) (hxz : z ≠ x) (hyz : z ≠ y) :
    s(u, z) ∉ c.edges := by
  classical
  intro hz
  have hu : u ∈ c.support := c.fst_mem_support_of_mem_edges hx
  let c' := c.rotate u hu
  have hc' : c'.IsCycle := hc.rotate hu
  have hrot : ∀ e, e ∈ c'.edges ↔ e ∈ c.edges := fun e ↦ (c.rotate_edges u hu).mem_iff
  have hx' : x ∈ c'.toSubgraph.neighborSet u := by
    rw [Subgraph.mem_neighborSet, ← Subgraph.mem_edgeSet, Walk.mem_edges_toSubgraph]
    exact (hrot _).mpr hx
  have hy' : y ∈ c'.toSubgraph.neighborSet u := by
    rw [Subgraph.mem_neighborSet, ← Subgraph.mem_edgeSet, Walk.mem_edges_toSubgraph]
    exact (hrot _).mpr hy
  have hz' : z ∈ c'.toSubgraph.neighborSet u := by
    rw [Subgraph.mem_neighborSet, ← Subgraph.mem_edgeSet, Walk.mem_edges_toSubgraph]
    exact (hrot _).mpr hz
  rw [hc'.neighborSet_toSubgraph_endpoint] at hx' hy' hz'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx' hy' hz'
  rcases hx' with rfl | rfl <;> rcases hy' with hy1 | hy2 <;> rcases hz' with hz1 | hz2
  · exact hxy hy1.symm
  · exact hxy hy1.symm
  · exact hxz hz1
  · exact hyz (hz2.trans hy2.symm)
  · exact hyz (hz1.trans hy1.symm)
  · exact hxz hz2
  · exact hxy hy2.symm
  · exact hxy hy2.symm

private lemma triangle_in_cycle_length_eq_three {V : Type*} {G : SimpleGraph V}
    {v : V} {c : G.Walk v v} (hc : c.IsCycle)
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hexy : s(x, y) ∈ c.edges) (hexz : s(x, z) ∈ c.edges) (heyz : s(y, z) ∈ c.edges) :
    c.length = 3 := by
  classical
  have hx : x ∈ c.support := c.fst_mem_support_of_mem_edges hexy
  let c0 := c.rotate x hx
  have hc0 : c0.IsCycle := hc.rotate hx
  have hrot0 : ∀ e, e ∈ c0.edges ↔ e ∈ c.edges := fun e ↦ (c.rotate_edges x hx).mem_iff
  have hxy0 : s(x, y) ∈ c0.edges := (hrot0 _).mpr hexy
  have hxz0 : s(x, z) ∈ c0.edges := (hrot0 _).mpr hexz
  have hyz0 : s(y, z) ∈ c0.edges := (hrot0 _).mpr heyz
  have hlen0 : c0.length = c.length := c.length_rotate x hx
  suffices h3 : ∀ (w : G.Walk x x), w.IsCycle →
      s(x, y) ∈ w.edges → s(x, z) ∈ w.edges → s(y, z) ∈ w.edges → w.length = 3 by
    rw [← hlen0]
    exact h3 c0 hc0 hxy0 hxz0 hyz0
  have aux : ∀ {a b : V} (hxa : x ≠ a) (hxb : x ≠ b) (hab' : a ≠ b) (w : G.Walk x x),
      w.IsCycle → w.snd = a → s(x, b) ∈ w.edges → s(a, b) ∈ w.edges → w.length = 3 := by
    intro a b hxa hxb hab' w hw hsnd hxb_e hab_e
    cases w with
    | nil => exact (hw.not_nil Walk.Nil.nil).elim
    | @cons _ a' _ hxa_adj p =>
      have ha' : a' = a := by simpa using hsnd
      subst ha'
      have hp_path : p.IsPath := (Walk.cons_isCycle_iff p hxa_adj).mp hw |>.1
      cases p with
      | nil => exact (hxa rfl).elim
      | @cons _ b' _ hab'_adj q =>
        have hab_in_p : s(a', b) ∈ (Walk.cons hab'_adj q).edges := by
          rw [Walk.edges_cons, List.mem_cons] at hab_e
          refine hab_e.resolve_left ?_
          intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, _⟩ | ⟨_, hxb_eq⟩
          · exact hxa rfl
          · exact hxb hxb_eq.symm
        have hb'_eq : b = b' := by simpa using hp_path.eq_snd_of_mem_edges hab_in_p
        subst hb'_eq
        have hbx_in_p : s(x, b) ∈ (Walk.cons hab'_adj q).edges := by
          rw [Walk.edges_cons, List.mem_cons] at hxb_e
          refine hxb_e.resolve_left ?_
          intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, hba⟩ | ⟨hxa_eq, _⟩
          · exact hab' hba.symm
          · exact hxa hxa_eq
        have hxb_in_q : s(b, x) ∈ q.edges := by
          rw [Sym2.eq_swap] at hbx_in_p
          rw [Walk.edges_cons, List.mem_cons] at hbx_in_p
          refine hbx_in_p.resolve_left ?_
          intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hba, _⟩ | ⟨_, hxa_eq⟩
          · exact hab' hba.symm
          · exact hxa hxa_eq
        have hq_path : q.IsPath := hp_path.of_cons
        have hq_len : q.length = 1 := hq_path.length_eq_one_of_mem_edges hxb_in_q
        simp [Walk.length_cons, hq_len]
  intro w hw hxy_w hxz_w hyz_w
  have hy_end := hw.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges hxy_w
  have hz_end := hw.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges hxz_w
  rcases hy_end with hy_s | hy_p
  · exact aux hxy hxz hyz w hw hy_s.symm hxz_w hyz_w
  · rcases hz_end with hz_s | hz_p
    · exact aux hxz hxy hyz.symm w hw hz_s.symm hxy_w (by rwa [Sym2.eq_swap])
    · exact (hyz (hy_p.trans hz_p.symm)).elim

/-- Every cycle in `l8Graph` has length not divisible by $4$. -/
theorem not_dvd_four_length_isCycle_l8Graph (v : Fin 8) (c : l8Graph.Walk v v)
    (hc : c.IsCycle) : ¬ 4 ∣ c.length := by
  intro hdvd
  have h3 : 3 ≤ c.length := hc.three_le_length
  have h8 : c.length ≤ 8 := by
    have hlt := hc.isPath_tail.length_lt
    have hlen := c.length_tail_add_one hc.not_nil
    simp only [Fintype.card_fin] at hlt
    omega
  have h48 : c.length = 4 ∨ c.length = 8 := by omega
  rcases h48 with hlen4 | hlen8
  · cases c with
    | nil => simp at hc
    | @cons _ b _ hab p1 =>
      cases p1 with
      | nil => simp at hlen4
      | @cons _ d _ hbd p2 =>
        cases p2 with
        | nil => simp at hlen4
        | @cons _ e _ hde p3 =>
          cases p3 with
          | nil => simp at hlen4
          | @cons _ f _ hef p4 =>
            cases p4 with
            | cons _ _ => simp [Walk.length_cons] at hlen4
            | nil =>
              have hnodup : [b, d, e, v].Nodup := by simpa using hc.support_nodup
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnodup
              have hbe : b ≠ e := fun h ↦ hnodup.1 (Or.inr (Or.inl h))
              have hdv : d ≠ v := fun h ↦ hnodup.2.1 (Or.inr h)
              exact l8Graph_no_four_cycle v b d e hab hbd hde hef hbe hdv.symm
  · have hham : c.IsHamiltonianCycle := by
      rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
      simpa using ⟨hc, hlen8⟩
    have h1 := deg_two_cycle_edges hc (hham.mem_support 1) (x := 0) (y := 6)
      (by intro w hw; revert w hw; decide)
    have h3' := deg_two_cycle_edges hc (hham.mem_support 3) (x := 2) (y := 6)
      (by intro w hw; revert w hw; decide)
    have h7 := deg_two_cycle_edges hc (hham.mem_support 7) (x := 4) (y := 5)
      (by intro w hw; revert w hw; decide)
    have h61 : s((6 : Fin 8), 1) ∈ c.edges := by rw [Sym2.eq_swap]; exact h1.2
    have h63 : s((6 : Fin 8), 3) ∈ c.edges := by rw [Sym2.eq_swap]; exact h3'.2
    have hno65 : s((6 : Fin 8), 5) ∉ c.edges :=
      not_mem_edges_of_two_other_edges hc h61 h63 (by decide) (by decide) (by decide)
    have hno56 : s((5 : Fin 8), 6) ∉ c.edges := by rwa [Sym2.eq_swap]
    let c5 := c.rotate 5 (hham.mem_support 5)
    have hc5 : c5.IsCycle := hc.rotate _
    have hrot5 : ∀ e, e ∈ c5.edges ↔ e ∈ c.edges := fun e ↦ (c.rotate_edges 5 _).mem_iff
    have hsnd5_adj : l8Graph.Adj 5 c5.snd := c5.adj_snd hc5.not_nil
    have hpen5_adj : l8Graph.Adj c5.penultimate 5 := c5.adj_penultimate hc5.not_nil
    have hsnd5_ne6 : c5.snd ≠ 6 := fun h ↦
      hno56 ((hrot5 _).mp (h ▸ c5.mk_start_snd_mem_edges hc5.not_nil))
    have hpen5_ne6 : c5.penultimate ≠ 6 := fun h ↦
      hno65 ((hrot5 _).mp (h ▸ c5.mk_penultimate_end_mem_edges hc5.not_nil))
    have hadj5_47 : ∀ w : Fin 8, l8Graph.Adj 5 w → w ≠ 6 → w = 4 ∨ w = 7 := by decide
    have hsnd5_47 : c5.snd = 4 ∨ c5.snd = 7 := hadj5_47 c5.snd hsnd5_adj hsnd5_ne6
    have hpen5_47 : c5.penultimate = 4 ∨ c5.penultimate = 7 :=
      hadj5_47 c5.penultimate hpen5_adj.symm hpen5_ne6
    have hne5 : c5.snd ≠ c5.penultimate := hc5.snd_ne_penultimate
    have h54 : s((5 : Fin 8), 4) ∈ c.edges := by
      rcases hsnd5_47 with hs | hs <;> rcases hpen5_47 with hp | hp
      · exact (hne5 (hs.trans hp.symm)).elim
      · exact (hrot5 _).mp (hs ▸ c5.mk_start_snd_mem_edges hc5.not_nil)
      · rw [Sym2.eq_swap]; exact (hrot5 _).mp (hp ▸ c5.mk_penultimate_end_mem_edges hc5.not_nil)
      · exact (hne5 (hs.trans hp.symm)).elim
    have h45 : s((4 : Fin 8), 5) ∈ c.edges := by rwa [Sym2.eq_swap] at h54
    have h47 : s((4 : Fin 8), 7) ∈ c.edges := by rw [Sym2.eq_swap]; exact h7.1
    have h57 : s((5 : Fin 8), 7) ∈ c.edges := by rw [Sym2.eq_swap]; exact h7.2
    have hlen3 := triangle_in_cycle_length_eq_three hc (by decide) (by decide) (by decide)
      h45 h47 h57
    omega

/-! ### 2. The 13-Vertex Block `l13Graph` ($L_{13}$) -/

private def l13Edges : Finset (Sym2 (Fin 13)) :=
  {s(0, 1), s(1, 2), s(0, 3), s(3, 4), s(2, 4), s(2, 5), s(4, 5),
   s(7, 8), s(8, 9), s(7, 10), s(10, 11), s(9, 11), s(9, 12), s(11, 12),
   s(0, 7), s(0, 6), s(5, 6), s(6, 7), s(6, 12)}

/-- The $13$-vertex, $19$-edge simple graph $L_{13}$ avoiding cycles of length divisible by $4$. -/
def l13Graph : SimpleGraph (Fin 13) :=
  SimpleGraph.fromEdgeSet
    ↑({s(0, 1), s(1, 2), s(0, 3), s(3, 4), s(2, 4), s(2, 5), s(4, 5),
       s(7, 8), s(8, 9), s(7, 10), s(10, 11), s(9, 11), s(9, 12), s(11, 12),
       s(0, 7), s(0, 6), s(5, 6), s(6, 7), s(6, 12)} : Finset (Sym2 (Fin 13)))

lemma l13Graph_def :
    l13Graph =
      SimpleGraph.fromEdgeSet
        ↑({s(0, 1), s(1, 2), s(0, 3), s(3, 4), s(2, 4), s(2, 5), s(4, 5),
           s(7, 8), s(8, 9), s(7, 10), s(10, 11), s(9, 11), s(9, 12), s(11, 12),
           s(0, 7), s(0, 6), s(5, 6), s(6, 7), s(6, 12)} : Finset (Sym2 (Fin 13))) :=
  rfl

@[simp, grind =]
lemma l13Graph_adj (u v : Fin 13) :
    l13Graph.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(0, 3), s(3, 4), s(2, 4), s(2, 5), s(4, 5),
        s(7, 8), s(8, 9), s(7, 10), s(10, 11), s(9, 11), s(9, 12), s(11, 12),
        s(0, 7), s(0, 6), s(5, 6), s(6, 7), s(6, 12)} : Finset (Sym2 (Fin 13))) := by
  rw [l13Graph_def, fromEdgeSet_adj, Finset.mem_coe]
  change (s(u, v) ∈ l13Edges ∧ u ≠ v) ↔ s(u, v) ∈ l13Edges
  rw [and_iff_left_of_imp]
  intro h hne
  subst hne
  have hdiag : ∀ w : Fin 13, s(w, w) ∉ l13Edges := by decide
  exact hdiag u h

/-- Decidability of adjacency in `l13Graph`. -/
instance instDecidableRelL13GraphAdj : DecidableRel l13Graph.Adj := fun u v ↦
  decidable_of_iff' _ (l13Graph_adj u v)

/-- The graph `l13Graph` has both adjacent and non-adjacent pairs of distinct vertices. -/
private lemma exists_adj_and_not_adj_l13Graph :
    (∃ u v : Fin 13, u ≠ v ∧ l13Graph.Adj u v) ∧
      (∃ u v : Fin 13, u ≠ v ∧ ¬ l13Graph.Adj u v) :=
  ⟨⟨0, 1, by decide, by decide⟩, ⟨0, 2, by decide, by decide⟩⟩

/-- The graph `l13Graph` has exactly $19$ edges. -/
theorem card_edgeFinset_l13Graph : l13Graph.edgeFinset.card = 19 := by
  have heq : l13Graph.edgeFinset = l13Edges := by
    ext e
    refine Sym2.ind (fun u v ↦ ?_) e
    rw [mem_edgeFinset, mem_edgeSet, l13Graph_adj]
    rfl
  rw [heq]
  decide

/-- The graph `l13Graph` is connected. -/
theorem connected_l13Graph : l13Graph.Connected := by
  refine Connected.mk fun u v ↦ ?_
  suffices h0 : ∀ w : Fin 13, l13Graph.Reachable 0 w from (h0 u).symm.trans (h0 v)
  have r0 : l13Graph.Reachable 0 0 := Reachable.rfl
  have r1 : l13Graph.Reachable 0 1 := Adj.reachable (by decide)
  have r3 : l13Graph.Reachable 0 3 := Adj.reachable (by decide)
  have r6 : l13Graph.Reachable 0 6 := Adj.reachable (by decide)
  have r7 : l13Graph.Reachable 0 7 := Adj.reachable (by decide)
  have r2 : l13Graph.Reachable 0 2 := r1.trans (Adj.reachable (by decide))
  have r4 : l13Graph.Reachable 0 4 := r3.trans (Adj.reachable (by decide))
  have r5 : l13Graph.Reachable 0 5 := r6.trans (Adj.reachable (by decide))
  have r8 : l13Graph.Reachable 0 8 := r7.trans (Adj.reachable (by decide))
  have r10 : l13Graph.Reachable 0 10 := r7.trans (Adj.reachable (by decide))
  have r12 : l13Graph.Reachable 0 12 := r6.trans (Adj.reachable (by decide))
  have r9 : l13Graph.Reachable 0 9 := r8.trans (Adj.reachable (by decide))
  have r11 : l13Graph.Reachable 0 11 := r10.trans (Adj.reachable (by decide))
  intro w
  fin_cases w
  exacts [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]

/-- The graph `l13Graph` contains a cycle (exhibiting non-vacuity of cycle-length theorems). -/
theorem exists_isCycle_l13Graph : ∃ (v : Fin 13) (c : l13Graph.Walk v v), c.IsCycle := by
  refine ⟨2, Walk.cons (u := 2) (v := 4) (by decide)
    (Walk.cons (u := 4) (v := 5) (by decide)
      (Walk.cons (u := 5) (v := 2) (by decide) Walk.nil)), ?_⟩
  rw [Walk.cons_isCycle_iff]
  refine ⟨?_, by decide⟩
  rw [Walk.cons_isPath_iff]
  exact ⟨Walk.IsPath.mk' (by decide), by decide⟩

private def l13AdjB (a b : Fin 13) : Bool :=
  match a.val, b.val with
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 0, 3 | 3, 0 | 3, 4 | 4, 3
  | 2, 4 | 4, 2 | 2, 5 | 5, 2 | 4, 5 | 5, 4
  | 7, 8 | 8, 7 | 8, 9 | 9, 8 | 7, 10 | 10, 7 | 10, 11 | 11, 10
  | 9, 11 | 11, 9 | 9, 12 | 12, 9 | 11, 12 | 12, 11
  | 0, 7 | 7, 0 | 0, 6 | 6, 0 | 5, 6 | 6, 5 | 6, 7 | 7, 6 | 6, 12 | 12, 6 => true
  | _, _ => false

private lemma l13Graph_adj_iff_l13AdjB (a b : Fin 13) :
    l13Graph.Adj a b ↔ l13AdjB a b = true := by
  revert a b; decide

private lemma l13AdjB_symm (u v : Fin 13) : l13AdjB u v = l13AdjB v u := by
  revert u v; decide

private lemma l13AdjB_common_neighbors_le_one (a d : Fin 13) (had : a ≠ d) :
    (Finset.univ.filter (fun x ↦ l13AdjB a x && l13AdjB x d)).card ≤ 1 := by
  revert a d had; decide

private lemma l13Graph_no_four_cycle (a b d e : Fin 13)
    (hab : l13Graph.Adj a b) (hbd : l13Graph.Adj b d)
    (hde : l13Graph.Adj d e) (hea : l13Graph.Adj e a)
    (hbe : b ≠ e) (had : a ≠ d) : False := by
  rw [l13Graph_adj_iff_l13AdjB] at hab hbd hde hea
  let N : Finset (Fin 13) := Finset.univ.filter (fun x ↦ l13AdjB a x && l13AdjB x d)
  have hbN : b ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hab, hbd]⟩
  have heN : e ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [l13AdjB_symm a e, l13AdjB_symm e d]; simp [hea, hde]⟩
  exact hbe (Finset.card_le_one_iff.mp (l13AdjB_common_neighbors_le_one a d had) hbN heN)

/-! #### Top-level finite structural facts on `Fin 13` (`by decide`) -/

private lemma l13_adj_one (w : Fin 13) (hw : l13Graph.Adj 1 w) : w = 0 ∨ w = 2 := by
  revert w hw; decide

private lemma l13_adj_three (w : Fin 13) (hw : l13Graph.Adj 3 w) : w = 0 ∨ w = 4 := by
  revert w hw; decide

private lemma l13_adj_eight (w : Fin 13) (hw : l13Graph.Adj 8 w) : w = 7 ∨ w = 9 := by
  revert w hw; decide

private lemma l13_adj_ten (w : Fin 13) (hw : l13Graph.Adj 10 w) : w = 7 ∨ w = 11 := by
  revert w hw; decide

private lemma l13_adj_zero_of_ne (w : Fin 13) (hw : l13Graph.Adj 0 w) (h6 : w ≠ 6) (h7 : w ≠ 7) :
    w = 1 ∨ w = 3 := by
  revert w hw h6 h7; decide

private lemma l13_adj_five_of_ne (w : Fin 13) (hw : l13Graph.Adj 5 w) (h6 : w ≠ 6) :
    w = 2 ∨ w = 4 := by
  revert w hw h6; decide

private lemma l13_adj_seven_of_ne (w : Fin 13) (hw : l13Graph.Adj 7 w) (h6 : w ≠ 6) (h0 : w ≠ 0) :
    w = 8 ∨ w = 10 := by
  revert w hw h6 h0; decide

private lemma l13_adj_twelve_of_ne (w : Fin 13) (hw : l13Graph.Adj 12 w) (h6 : w ≠ 6) :
    w = 9 ∨ w = 11 := by
  revert w hw h6; decide

private lemma l13_cut_le_five (a b : Fin 13) (hab : l13Graph.Adj a b)
    (hne : decide (a.val ≤ 5) ≠ decide (b.val ≤ 5)) :
    s(a, b) = s(0, 6) ∨ s(a, b) = s(0, 7) ∨ s(a, b) = s(5, 6) := by
  revert a b hab hne; decide

private lemma l13_cut_one_to_five (a b : Fin 13) (hab : l13Graph.Adj a b)
    (hne : decide (1 ≤ a.val ∧ a.val ≤ 5) ≠ decide (1 ≤ b.val ∧ b.val ≤ 5)) :
    s(a, b) = s(0, 1) ∨ s(a, b) = s(0, 3) ∨ s(a, b) = s(5, 6) := by
  revert a b hab hne; decide

private lemma l13_cut_ge_seven (a b : Fin 13) (hab : l13Graph.Adj a b)
    (hne : decide (7 ≤ a.val) ≠ decide (7 ≤ b.val)) :
    s(a, b) = s(7, 0) ∨ s(a, b) = s(7, 6) ∨ s(a, b) = s(6, 12) := by
  revert a b hab hne; decide

private lemma l13_cut_ge_eight (a b : Fin 13) (hab : l13Graph.Adj a b)
    (hne : decide (8 ≤ a.val) ≠ decide (8 ≤ b.val)) :
    s(a, b) = s(7, 8) ∨ s(a, b) = s(7, 10) ∨ s(a, b) = s(6, 12) := by
  revert a b hab hne; decide

private lemma l13_mem_left_of_le_five (u : Fin 13) (hu : u.val ≤ 5) :
    u ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 13)) := by
  revert u hu; decide

private lemma l13_mem_right_of_ge_seven (u : Fin 13) (hu : 7 ≤ u.val) :
    u ∈ ({7, 8, 9, 10, 11, 12} : Finset (Fin 13)) := by
  revert u hu; decide

private lemma l13_card_nine_of_mem (a b d f : Fin 13)
    (ha : a ∈ ({1, 3} : Finset (Fin 13))) (hb : b ∈ ({2, 4} : Finset (Fin 13)))
    (hd : d ∈ ({8, 10} : Finset (Fin 13))) (hf : f ∈ ({9, 11} : Finset (Fin 13))) :
    ({0, a, b, 5, 6, 7, d, f, 12} : Finset (Fin 13)).card = 9 := by
  revert a b d f ha hb hd hf; decide

private lemma l13_disj_13_810 (a b : Fin 13)
    (ha : a ∈ ({1, 3} : Finset (Fin 13))) (hb : b ∈ ({8, 10} : Finset (Fin 13))) :
    a ≠ b := by
  revert a b ha hb; decide

/-! #### Parity-crossing and cut-edge helpers -/

private lemma list_count_crossing_even {α : Type*} (P : α → Bool) :
    ∀ (a : α) (l : List α), (a :: l).getLast (List.cons_ne_nil a l) = a →
      (∃ b ∈ l, P b ≠ P a) →
      2 ≤ ((a :: l).zip l).countP (fun p ↦ P p.1 != P p.2) := by
  intro a l hlast ⟨b, hbl, hPba⟩
  have hparity : ∀ (x : α) (ys : List α),
      (((x :: ys).zip ys).countP (fun p ↦ P p.1 != P p.2)) % 2 =
        if P x == P ((x :: ys).getLast (List.cons_ne_nil x ys)) then 0 else 1 := by
    intro x ys
    induction ys generalizing x with
    | nil => simp
    | cons y ys ih =>
      have ih' := ih y
      have hlt :
          (((y :: ys).zip ys).countP (fun p ↦ P p.1 != P p.2)) % 2 < 2 :=
        Nat.mod_lt _ (by decide)
      simp only [List.zip_cons_cons, List.countP_cons,
        List.getLast_cons (List.cons_ne_nil y ys)] at ih' ⊢
      cases hPx : P x <;> cases hPy : P y <;>
        cases hPl : P ((y :: ys).getLast (List.cons_ne_nil y ys))
      · rw [hPy, hPl] at ih'
        simpa using ih'
      · rw [hPy, hPl] at ih'
        simpa using ih'
      · rw [hPy, hPl] at ih'
        have h1 : (false != true) = true := rfl
        have h2 : (true == false) = false := rfl
        have h3 : (false == false) = true := rfl
        simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at ih' ⊢
        omega
      · rw [hPy, hPl] at ih'
        have h1 : (false != true) = true := rfl
        have h2 : (true == true) = true := rfl
        have h3 : (false == true) = false := rfl
        simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at ih' ⊢
        omega
      · rw [hPy, hPl] at ih'
        have h1 : (true != false) = true := rfl
        have h2 : (false == false) = true := rfl
        have h3 : (true == false) = false := rfl
        simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at ih' ⊢
        omega
      · rw [hPy, hPl] at ih'
        have h1 : (true != false) = true := rfl
        have h2 : (false == true) = false := rfl
        have h3 : (true == true) = true := rfl
        simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at ih' ⊢
        omega
      · rw [hPy, hPl] at ih'
        simpa using ih'
      · rw [hPy, hPl] at ih'
        simpa using ih'
  have hpos : ∀ (x : α) (ys : List α), (∃ z ∈ ys, P z ≠ P x) →
      1 ≤ ((x :: ys).zip ys).countP (fun p ↦ P p.1 != P p.2) := by
    intro x ys
    induction ys generalizing x with
    | nil => rintro ⟨z, hz, _⟩; simp at hz
    | cons y ys ih =>
      rintro ⟨z, hz, hzx⟩
      simp only [List.zip_cons_cons, List.countP_cons]
      cases hxy : (P x != P y)
      · have hPxy : P x = P y := by simpa using hxy
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact (hzx hPxy.symm).elim
        · have ih' := ih y ⟨z, hzs, hPxy ▸ hzx⟩
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ih'
      · simp only [↓reduceIte]; omega
  have h1 := hpos a l ⟨b, hbl, hPba⟩
  have h2 := hparity a l
  rw [hlast] at h2
  simp only [beq_self_eq_true, ↓reduceIte] at h2
  omega

private lemma cycle_cut_two_edges {V : Type*} {G : SimpleGraph V}
    {v : V} {c : G.Walk v v} (hc : c.IsCycle) (P : V → Bool)
    {w : V} (hw : w ∈ c.support) (hPw : P w ≠ P v) :
    ∃ e₁ ∈ c.edges, ∃ e₂ ∈ c.edges, e₁ ≠ e₂ ∧
      (∃ x y, e₁ = s(x, y) ∧ P x ≠ P y) ∧
      (∃ x y, e₂ = s(x, y) ∧ P x ≠ P y) := by
  have hzip : ∀ {u z : V} (p : G.Walk u z),
      p.edges = (p.support.zip p.support.tail).map (fun q ↦ s(q.1, q.2)) := by
    intro u z p
    induction p with
    | nil => simp
    | @cons _ b _ hab q ih =>
      simp only [Walk.edges_cons, Walk.support_cons, List.tail_cons]
      cases q with
      | nil => simp
      | cons _ _ =>
        simp only [Walk.support_cons, List.zip_cons_cons, List.map_cons, List.tail_cons] at ih ⊢
        rw [ih]
  have htail : c.support = v :: c.support.tail := by
    have h1 := List.cons_head_tail c.support_ne_nil
    rw [c.head_support] at h1
    exact h1.symm
  have hlast : (v :: c.support.tail).getLast (List.cons_ne_nil v _) = v := by
    have hget := c.getLast_support
    have heq :
        (v :: c.support.tail).getLast (List.cons_ne_nil v _) =
          c.support.getLast c.support_ne_nil := by
      congr 1
      exact htail.symm
    exact heq.trans hget
  have hw_tail : w ∈ c.support.tail := by
    rw [htail, List.mem_cons] at hw
    exact hw.resolve_left fun h ↦ hPw (h ▸ rfl)
  have h2 := list_count_crossing_even P v c.support.tail hlast ⟨w, hw_tail, hPw⟩
  have hedge : c.edges =
      ((v :: c.support.tail).zip c.support.tail).map (fun q ↦ s(q.1, q.2)) := by
    have h := hzip c
    rwa [htail, List.tail_cons] at h
  let L := (v :: c.support.tail).zip c.support.tail
  let f : V × V → Bool := fun p ↦ P p.1 != P p.2
  have hex : ∀ (M : List (V × V)), 2 ≤ M.countP f →
      ∃ i j, ∃ (hi : i < M.length) (hj : j < M.length),
        i < j ∧ f M[i] = true ∧ f M[j] = true := by
    intro M
    induction M with
    | nil => simp
    | cons m Ms ih =>
      simp only [List.countP_cons, List.length_cons]
      cases hm : f m
      · intro h
        obtain ⟨i, j, hi, hj, hij, hfi, hfj⟩ := ih (by simpa using h)
        exact ⟨i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj,
          Nat.succ_lt_succ hij, hfi, hfj⟩
      · intro h
        have h1 : 1 ≤ Ms.countP f := by simp only [↓reduceIte] at h; omega
        have hex1 : ∀ (K : List (V × V)), 1 ≤ K.countP f →
            ∃ j, ∃ (hj : j < K.length), f K[j] = true := by
          intro K
          induction K with
          | nil => simp
          | cons k Ks ihk =>
            simp only [List.countP_cons, List.length_cons]
            cases hk : f k
            · intro hk1
              obtain ⟨j, hj, hfj⟩ := ihk (by simpa using hk1)
              exact ⟨j + 1, Nat.succ_lt_succ hj, hfj⟩
            · intro _
              exact ⟨0, Nat.zero_lt_succ _, hk⟩
        obtain ⟨j, hj, hfj⟩ := hex1 Ms h1
        exact ⟨0, j + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hj, Nat.zero_lt_succ _, hm, hfj⟩
  obtain ⟨i, j, hi, hj, hij, hfi, hfj⟩ := hex L h2
  have hlen_e : c.edges.length = L.length := by rw [hedge, List.length_map]
  have hnodup := hc.edges_nodup
  refine ⟨c.edges[i]'(hlen_e ▸ hi), List.getElem_mem _,
    c.edges[j]'(hlen_e ▸ hj), List.getElem_mem _, ?_, ?_, ?_⟩
  · intro heq
    have := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨i, hlen_e ▸ hi⟩) (a₂ := ⟨j, hlen_e ▸ hj⟩) heq
    simp only [Fin.ext_iff] at this
    omega
  · simp only [hedge, List.getElem_map]
    refine ⟨L[i].1, L[i].2, rfl, ?_⟩
    simpa [f] using hfi
  · simp only [hedge, List.getElem_map]
    refine ⟨L[j].1, L[j].2, rfl, ?_⟩
    simpa [f] using hfj

private lemma cycle_support_tail_card {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    c.support.tail.toFinset.card = c.length := by
  rw [List.toFinset_card_of_nodup hc.support_nodup]
  have hlen_s := c.length_support
  have hcons := List.cons_head_tail c.support_ne_nil
  have hlen_cons := congrArg List.length hcons
  simp only [List.length_cons] at hlen_cons
  omega

private lemma mem_cycle_support_tail_toFinset_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v : V} {c : G.Walk v v} (hc : c.IsCycle) (x : V) :
    x ∈ c.support.tail.toFinset ↔ x ∈ c.support := by
  simp only [List.mem_toFinset]
  refine ⟨List.mem_of_mem_tail, fun hx ↦ ?_⟩
  by_cases hxv : x = v
  · subst hxv
    exact c.end_mem_tail_support hc.not_nil
  · have hs : c.support = v :: c.support.tail := by
      have h1 := List.cons_head_tail c.support_ne_nil
      rw [c.head_support] at h1
      exact h1.symm
    exact (List.mem_cons.mp (hs ▸ hx)).resolve_left hxv

private lemma l13Graph_both_1_3_length_le_6 {v : Fin 13} {c : l13Graph.Walk v v} (hc : c.IsCycle)
    (h1 : (1 : Fin 13) ∈ c.support) (h3 : (3 : Fin 13) ∈ c.support) :
    c.length ≤ 6 := by
  have he1 := deg_two_cycle_edges hc h1 (x := 0) (y := 2) l13_adj_one
  have he3 := deg_two_cycle_edges hc h3 (x := 0) (y := 4) l13_adj_three
  have h01 : s((0 : Fin 13), 1) ∈ c.edges := by rw [Sym2.eq_swap]; exact he1.1
  have h03 : s((0 : Fin 13), 3) ∈ c.edges := by rw [Sym2.eq_swap]; exact he3.1
  have hno06 : s((0 : Fin 13), 6) ∉ c.edges :=
    not_mem_edges_of_two_other_edges hc h01 h03 (by decide) (by decide) (by decide)
  have hno07 : s((0 : Fin 13), 7) ∉ c.edges :=
    not_mem_edges_of_two_other_edges hc h01 h03 (by decide) (by decide) (by decide)
  have h0_mem : (0 : Fin 13) ∈ c.support := c.fst_mem_support_of_mem_edges h01
  let c0 := c.rotate 0 h0_mem
  have hc0 : c0.IsCycle := hc.rotate h0_mem
  have hrot0 : ∀ e, e ∈ c0.edges ↔ e ∈ c.edges := fun e ↦ (c.rotate_edges 0 h0_mem).mem_iff
  have hsub : ∀ u ∈ c.support, u.val ≤ 5 := by
    intro u hu
    by_contra! hu6
    have hu_c0 : u ∈ c0.support := (c.mem_support_rotate_iff 0 h0_mem).mpr hu
    obtain ⟨e₁, he₁, e₂, he₂, hne12, ⟨x₁, y₁, rfl, hxy₁⟩, ⟨x₂, y₂, rfl, hxy₂⟩⟩ :=
      cycle_cut_two_edges hc0 (fun z : Fin 13 ↦ decide (z.val ≤ 5)) hu_c0
        (by simp [show ¬ u.val ≤ 5 by omega])
    rcases l13_cut_le_five x₁ y₁ (c0.adj_of_mem_edges he₁) hxy₁ with h1' | h1' | h1'
    · exact hno06 ((hrot0 _).mp (h1' ▸ he₁))
    · exact hno07 ((hrot0 _).mp (h1' ▸ he₁))
    · rcases l13_cut_le_five x₂ y₂ (c0.adj_of_mem_edges he₂) hxy₂ with h2' | h2' | h2'
      · exact hno06 ((hrot0 _).mp (h2' ▸ he₂))
      · exact hno07 ((hrot0 _).mp (h2' ▸ he₂))
      · exact hne12 (h1'.trans h2'.symm)
  have hsub_fin : c.support.tail.toFinset ⊆ ({0, 1, 2, 3, 4, 5} : Finset (Fin 13)) := fun u hu ↦
    l13_mem_left_of_le_five u (hsub u (List.mem_of_mem_tail (List.mem_toFinset.mp hu)))
  have hcard : c.support.tail.toFinset.card ≤ 6 :=
    (Finset.card_le_card hsub_fin).trans (by decide)
  rwa [cycle_support_tail_card hc] at hcard

private lemma l13Graph_both_8_10_length_le_6 {v : Fin 13} {c : l13Graph.Walk v v} (hc : c.IsCycle)
    (h8 : (8 : Fin 13) ∈ c.support) (h10 : (10 : Fin 13) ∈ c.support) :
    c.length ≤ 6 := by
  have he8 := deg_two_cycle_edges hc h8 (x := 7) (y := 9) l13_adj_eight
  have he10 := deg_two_cycle_edges hc h10 (x := 7) (y := 11) l13_adj_ten
  have h78 : s((7 : Fin 13), 8) ∈ c.edges := by rw [Sym2.eq_swap]; exact he8.1
  have h710 : s((7 : Fin 13), 10) ∈ c.edges := by rw [Sym2.eq_swap]; exact he10.1
  have hno70 : s((7 : Fin 13), 0) ∉ c.edges :=
    not_mem_edges_of_two_other_edges hc h78 h710 (by decide) (by decide) (by decide)
  have hno76 : s((7 : Fin 13), 6) ∉ c.edges :=
    not_mem_edges_of_two_other_edges hc h78 h710 (by decide) (by decide) (by decide)
  have h7_mem : (7 : Fin 13) ∈ c.support := c.fst_mem_support_of_mem_edges h78
  let c7 := c.rotate 7 h7_mem
  have hc7 : c7.IsCycle := hc.rotate h7_mem
  have hrot7 : ∀ e, e ∈ c7.edges ↔ e ∈ c.edges := fun e ↦ (c.rotate_edges 7 h7_mem).mem_iff
  have hsub : ∀ u ∈ c.support, 7 ≤ u.val := by
    intro u hu
    by_contra! hu6
    have hu_c7 : u ∈ c7.support := (c.mem_support_rotate_iff 7 h7_mem).mpr hu
    obtain ⟨e₁, he₁, e₂, he₂, hne12, ⟨x₁, y₁, rfl, hxy₁⟩, ⟨x₂, y₂, rfl, hxy₂⟩⟩ :=
      cycle_cut_two_edges hc7 (fun z : Fin 13 ↦ decide (7 ≤ z.val)) hu_c7
        (by simp [show ¬ 7 ≤ u.val by omega])
    rcases l13_cut_ge_seven x₁ y₁ (c7.adj_of_mem_edges he₁) hxy₁ with h1' | h1' | h1'
    · exact hno70 ((hrot7 _).mp (h1' ▸ he₁))
    · exact hno76 ((hrot7 _).mp (h1' ▸ he₁))
    · rcases l13_cut_ge_seven x₂ y₂ (c7.adj_of_mem_edges he₂) hxy₂ with h2' | h2' | h2'
      · exact hno70 ((hrot7 _).mp (h2' ▸ he₂))
      · exact hno76 ((hrot7 _).mp (h2' ▸ he₂))
      · exact hne12 (h1'.trans h2'.symm)
  have hsub_fin : c.support.tail.toFinset ⊆ ({7, 8, 9, 10, 11, 12} : Finset (Fin 13)) :=
    fun u hu ↦ l13_mem_right_of_ge_seven u (hsub u (List.mem_of_mem_tail (List.mem_toFinset.mp hu)))
  have hcard : c.support.tail.toFinset.card ≤ 6 :=
    (Finset.card_le_card hsub_fin).trans (by decide)
  rwa [cycle_support_tail_card hc] at hcard

/-! #### Factored 8-cycle elimination on `l13Graph` -/

private lemma l13Graph_eight_cycle_wing_bounds {v : Fin 13} {c : l13Graph.Walk v v}
    (hc : c.IsCycle) (hlen : c.length = 8) :
    2 ≤ (c.support.tail.toFinset.filter (fun z ↦ z.val ≤ 5)).card ∧
      2 ≤ (c.support.tail.toFinset.filter (fun z ↦ 7 ≤ z.val)).card := by
  let S := c.support.tail.toFinset
  have hcard_S : S.card = 8 := (cycle_support_tail_card hc).trans hlen
  have hmem_S := mem_cycle_support_tail_toFinset_iff hc
  let SL := S.filter (fun z ↦ z.val ≤ 5)
  let SR := S.filter (fun z ↦ 7 ≤ z.val)
  let S6 := S.filter (fun z ↦ z = 6)
  have hSL_le : SL.card ≤ 5 := by
    have hnot13 : ¬ ((1 : Fin 13) ∈ S ∧ (3 : Fin 13) ∈ S) := fun ⟨h1, h3⟩ ↦ by
      have := l13Graph_both_1_3_length_le_6 hc ((hmem_S 1).mp h1) ((hmem_S 3).mp h3); omega
    let Lset : Finset (Fin 13) := {0, 1, 2, 3, 4, 5}
    have hsubL : SL ⊆ Lset := fun u hu ↦ l13_mem_left_of_le_five u (Finset.mem_filter.mp hu).2
    by_cases h1 : (1 : Fin 13) ∈ S
    · have h3 : (3 : Fin 13) ∉ SL := fun h ↦ hnot13 ⟨h1, (Finset.mem_filter.mp h).1⟩
      have hlt := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hsubL, fun heq ↦ h3 (heq ▸ by decide)⟩)
      have hL : Lset.card = 6 := by decide
      omega
    · have h1' : (1 : Fin 13) ∉ SL := fun h ↦ h1 (Finset.mem_filter.mp h).1
      have hlt := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hsubL, fun heq ↦ h1' (heq ▸ by decide)⟩)
      have hL : Lset.card = 6 := by decide
      omega
  have hSR_le : SR.card ≤ 5 := by
    have hnot810 : ¬ ((8 : Fin 13) ∈ S ∧ (10 : Fin 13) ∈ S) := fun ⟨h8, h10⟩ ↦ by
      have := l13Graph_both_8_10_length_le_6 hc ((hmem_S 8).mp h8) ((hmem_S 10).mp h10); omega
    let Rset : Finset (Fin 13) := {7, 8, 9, 10, 11, 12}
    have hsubR : SR ⊆ Rset := fun u hu ↦ l13_mem_right_of_ge_seven u (Finset.mem_filter.mp hu).2
    by_cases h8 : (8 : Fin 13) ∈ S
    · have h10 : (10 : Fin 13) ∉ SR := fun h ↦ hnot810 ⟨h8, (Finset.mem_filter.mp h).1⟩
      have hlt := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hsubR, fun heq ↦ h10 (heq ▸ by decide)⟩)
      have hR : Rset.card = 6 := by decide
      omega
    · have h8' : (8 : Fin 13) ∉ SR := fun h ↦ h8 (Finset.mem_filter.mp h).1
      have hlt := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hsubR, fun heq ↦ h8' (heq ▸ by decide)⟩)
      have hR : Rset.card = 6 := by decide
      omega
  have hS6_le : S6.card ≤ 1 := by
    refine (Finset.card_le_card (s := S6) (t := {6}) (fun x hx ↦ ?_)).trans (by decide)
    exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hx).2
  have hunion : S ⊆ SL ∪ S6 ∪ SR := by
    intro x hx
    simp only [SL, S6, SR, Finset.mem_union, Finset.mem_filter, Fin.ext_iff]
    have htri : x.val ≤ 5 ∨ x.val = (6 : Fin 13).val ∨ 7 ≤ x.val := by
      change x.val ≤ 5 ∨ x.val = 6 ∨ 7 ≤ x.val; omega
    rcases htri with h | h | h
    · exact Or.inl (Or.inl ⟨hx, h⟩)
    · exact Or.inl (Or.inr ⟨hx, h⟩)
    · exact Or.inr ⟨hx, h⟩
  have hcard_le : S.card ≤ SL.card + S6.card + SR.card :=
    (Finset.card_le_card hunion).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  change 2 ≤ SL.card ∧ 2 ≤ SR.card
  exact ⟨by omega, by omega⟩

private lemma l13Graph_eight_cycle_mem_5_6 {v : Fin 13} {c : l13Graph.Walk v v} (hc : c.IsCycle)
    (hSL : 2 ≤ (c.support.tail.toFinset.filter (fun z ↦ z.val ≤ 5)).card)
    (hSR : 2 ≤ (c.support.tail.toFinset.filter (fun z ↦ 7 ≤ z.val)).card) :
    s((5 : Fin 13), 6) ∈ c.edges := by
  by_contra hno56
  have hmem_S := mem_cycle_support_tail_toFinset_iff hc
  obtain ⟨uL, huL_SL, huL_ne0⟩ :
      ∃ u ∈ c.support.tail.toFinset.filter (fun z : Fin 13 ↦ z.val ≤ 5), u ≠ 0 := by
    rcases Finset.one_lt_card.mp hSL with ⟨a, ha, b, hb, hab⟩
    by_cases ha0 : a = 0
    · exact ⟨b, hb, fun h ↦ hab (ha0.trans h.symm)⟩
    · exact ⟨a, ha, ha0⟩
  obtain ⟨wR, hwR_SR⟩ := Finset.card_pos.mp (by omega :
    0 < (c.support.tail.toFinset.filter (fun z : Fin 13 ↦ 7 ≤ z.val)).card)
  have huL_sup : uL ∈ c.support := (hmem_S uL).mp (Finset.mem_filter.mp huL_SL).1
  have huL_le5 : uL.val ≤ 5 := (Finset.mem_filter.mp huL_SL).2
  have huL_ne0_val : uL.val ≠ 0 := fun h ↦ huL_ne0 (Fin.ext h)
  have huL_ge1 : 1 ≤ uL.val := Nat.pos_of_ne_zero huL_ne0_val
  have hwR_sup : wR ∈ c.support := (hmem_S wR).mp (Finset.mem_filter.mp hwR_SR).1
  have hwR_ge7 : 7 ≤ wR.val := (Finset.mem_filter.mp hwR_SR).2
  let cL := c.rotate uL huL_sup
  have hcL : cL.IsCycle := hc.rotate huL_sup
  have hrotL : ∀ e, e ∈ cL.edges ↔ e ∈ c.edges := fun e ↦ (c.rotate_edges uL huL_sup).mem_iff
  have hwR_cL : wR ∈ cL.support := (c.mem_support_rotate_iff uL huL_sup).mpr hwR_sup
  have hP_ne : decide (wR.val ≤ 5) ≠ decide (uL.val ≤ 5) := by
    rw [decide_eq_true huL_le5, decide_eq_false (by omega)]; decide
  obtain ⟨e₁, he₁, e₂, he₂, hne12, ⟨x₁, y₁, rfl, hxy₁⟩, ⟨x₂, y₂, rfl, hxy₂⟩⟩ :=
    cycle_cut_two_edges hcL (fun z : Fin 13 ↦ decide (z.val ≤ 5)) hwR_cL hP_ne
  have he1 : s(x₁, y₁) = s(0, 6) ∨ s(x₁, y₁) = s(0, 7) :=
    (l13_cut_le_five x₁ y₁ (cL.adj_of_mem_edges he₁) hxy₁).elim Or.inl fun h ↦
      h.elim Or.inr fun h56 ↦ (hno56 ((hrotL _).mp (h56 ▸ he₁))).elim
  have he2 : s(x₂, y₂) = s(0, 6) ∨ s(x₂, y₂) = s(0, 7) :=
    (l13_cut_le_five x₂ y₂ (cL.adj_of_mem_edges he₂) hxy₂).elim Or.inl fun h ↦
      h.elim Or.inr fun h56 ↦ (hno56 ((hrotL _).mp (h56 ▸ he₂))).elim
  have h06_in : s((0 : Fin 13), 6) ∈ c.edges := by
    rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
    · exact (hne12 (h1.trans h2.symm)).elim
    · exact (hrotL _).mp (h1 ▸ he₁)
    · exact (hrotL _).mp (h2 ▸ he₂)
    · exact (hne12 (h1.trans h2.symm)).elim
  have h07_in : s((0 : Fin 13), 7) ∈ c.edges := by
    rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
    · exact (hne12 (h1.trans h2.symm)).elim
    · exact (hrotL _).mp (h2 ▸ he₂)
    · exact (hrotL _).mp (h1 ▸ he₁)
    · exact (hne12 (h1.trans h2.symm)).elim
  have hno01 := not_mem_edges_of_two_other_edges hc (z := 1) h06_in h07_in
    (by decide) (by decide) (by decide)
  have hno03 := not_mem_edges_of_two_other_edges hc (z := 3) h06_in h07_in
    (by decide) (by decide) (by decide)
  have hP2_ne : decide (1 ≤ wR.val ∧ wR.val ≤ 5) ≠ decide (1 ≤ uL.val ∧ uL.val ≤ 5) := by
    rw [decide_eq_false (by omega), decide_eq_true ⟨huL_ge1, huL_le5⟩]; decide
  obtain ⟨f₁, hf₁, _, _, _, ⟨a₁, b₁, rfl, hab₁⟩, _⟩ :=
    cycle_cut_two_edges hcL (fun z : Fin 13 ↦ decide (1 ≤ z.val ∧ z.val ≤ 5)) hwR_cL hP2_ne
  rcases l13_cut_one_to_five a₁ b₁ (cL.adj_of_mem_edges hf₁) hab₁ with h | h | h
  · exact hno01 ((hrotL _).mp (h ▸ hf₁))
  · exact hno03 ((hrotL _).mp (h ▸ hf₁))
  · exact hno56 ((hrotL _).mp (h ▸ hf₁))

private lemma l13Graph_eight_cycle_mem_6_12 {v : Fin 13} {c : l13Graph.Walk v v} (hc : c.IsCycle)
    (hSL : 2 ≤ (c.support.tail.toFinset.filter (fun z ↦ z.val ≤ 5)).card)
    (hSR : 2 ≤ (c.support.tail.toFinset.filter (fun z ↦ 7 ≤ z.val)).card) :
    s((6 : Fin 13), 12) ∈ c.edges := by
  by_contra hno612
  have hmem_S := mem_cycle_support_tail_toFinset_iff hc
  obtain ⟨uR, huR_SR, huR_ne7⟩ :
      ∃ u ∈ c.support.tail.toFinset.filter (fun z : Fin 13 ↦ 7 ≤ z.val), u ≠ 7 := by
    rcases Finset.one_lt_card.mp hSR with ⟨a, ha, b, hb, hab⟩
    by_cases ha7 : a = 7
    · exact ⟨b, hb, fun h ↦ hab (ha7.trans h.symm)⟩
    · exact ⟨a, ha, ha7⟩
  obtain ⟨wL, hwL_SL⟩ := Finset.card_pos.mp (by omega :
    0 < (c.support.tail.toFinset.filter (fun z : Fin 13 ↦ z.val ≤ 5)).card)
  have huR_sup : uR ∈ c.support := (hmem_S uR).mp (Finset.mem_filter.mp huR_SR).1
  have huR_ge7 : 7 ≤ uR.val := (Finset.mem_filter.mp huR_SR).2
  have huR_ne7_val : uR.val ≠ 7 := fun h ↦ huR_ne7 (Fin.ext h)
  have huR_ge8 : 8 ≤ uR.val := Nat.lt_of_le_of_ne huR_ge7 huR_ne7_val.symm
  have hwL_sup : wL ∈ c.support := (hmem_S wL).mp (Finset.mem_filter.mp hwL_SL).1
  have hwL_le5 : wL.val ≤ 5 := (Finset.mem_filter.mp hwL_SL).2
  let cR := c.rotate uR huR_sup
  have hcR : cR.IsCycle := hc.rotate huR_sup
  have hrotR : ∀ e, e ∈ cR.edges ↔ e ∈ c.edges := fun e ↦ (c.rotate_edges uR huR_sup).mem_iff
  have hwL_cR : wL ∈ cR.support := (c.mem_support_rotate_iff uR huR_sup).mpr hwL_sup
  have hP_ne : decide (7 ≤ wL.val) ≠ decide (7 ≤ uR.val) := by
    rw [decide_eq_true huR_ge7, decide_eq_false (by omega)]; decide
  obtain ⟨e₁, he₁, e₂, he₂, hne12, ⟨x₁, y₁, rfl, hxy₁⟩, ⟨x₂, y₂, rfl, hxy₂⟩⟩ :=
    cycle_cut_two_edges hcR (fun z : Fin 13 ↦ decide (7 ≤ z.val)) hwL_cR hP_ne
  have he1 : s(x₁, y₁) = s(7, 0) ∨ s(x₁, y₁) = s(7, 6) :=
    (l13_cut_ge_seven x₁ y₁ (cR.adj_of_mem_edges he₁) hxy₁).elim Or.inl fun h ↦
      h.elim Or.inr fun h612 ↦ (hno612 ((hrotR _).mp (h612 ▸ he₁))).elim
  have he2 : s(x₂, y₂) = s(7, 0) ∨ s(x₂, y₂) = s(7, 6) :=
    (l13_cut_ge_seven x₂ y₂ (cR.adj_of_mem_edges he₂) hxy₂).elim Or.inl fun h ↦
      h.elim Or.inr fun h612 ↦ (hno612 ((hrotR _).mp (h612 ▸ he₂))).elim
  have h70_in : s((7 : Fin 13), 0) ∈ c.edges := by
    rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
    · exact (hne12 (h1.trans h2.symm)).elim
    · exact (hrotR _).mp (h1 ▸ he₁)
    · exact (hrotR _).mp (h2 ▸ he₂)
    · exact (hne12 (h1.trans h2.symm)).elim
  have h76_in : s((7 : Fin 13), 6) ∈ c.edges := by
    rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
    · exact (hne12 (h1.trans h2.symm)).elim
    · exact (hrotR _).mp (h2 ▸ he₂)
    · exact (hrotR _).mp (h1 ▸ he₁)
    · exact (hne12 (h1.trans h2.symm)).elim
  have hno78 := not_mem_edges_of_two_other_edges hc (z := 8) h70_in h76_in
    (by decide) (by decide) (by decide)
  have hno710 := not_mem_edges_of_two_other_edges hc (z := 10) h70_in h76_in
    (by decide) (by decide) (by decide)
  have hP2_ne : decide (8 ≤ wL.val) ≠ decide (8 ≤ uR.val) := by
    rw [decide_eq_true huR_ge8, decide_eq_false (by omega)]; decide
  obtain ⟨f₁, hf₁, _, _, _, ⟨a₁, b₁, rfl, hab₁⟩, _⟩ :=
    cycle_cut_two_edges hcR (fun z : Fin 13 ↦ decide (8 ≤ z.val)) hwL_cR hP2_ne
  rcases l13_cut_ge_eight a₁ b₁ (cR.adj_of_mem_edges hf₁) hab₁ with h | h | h
  · exact hno78 ((hrotR _).mp (h ▸ hf₁))
  · exact hno710 ((hrotR _).mp (h ▸ hf₁))
  · exact hno612 ((hrotR _).mp (h ▸ hf₁))

private lemma cycle_exists_neighbor_avoiding_two {V : Type*} {G : SimpleGraph V}
    {v : V} {c : G.Walk v v} (hc : c.IsCycle)
    {u y₁ y₂ : V} (hu : u ∈ c.support) (hy₁ : s(u, y₁) ∉ c.edges) :
    ∃ w ∈ c.support, G.Adj u w ∧ w ≠ y₁ ∧ w ≠ y₂ := by
  classical
  let cu := c.rotate u hu
  have hcu : cu.IsCycle := hc.rotate hu
  have hrot : ∀ e, e ∈ cu.edges ↔ e ∈ c.edges := fun e ↦ (c.rotate_edges u hu).mem_iff
  have hsnd_ne1 : cu.snd ≠ y₁ := fun h ↦
    hy₁ ((hrot _).mp (h ▸ cu.mk_start_snd_mem_edges hcu.not_nil))
  have hpen_ne1 : cu.penultimate ≠ y₁ := fun h ↦
    hy₁ ((hrot _).mp (by
      rw [Sym2.eq_swap]
      exact h ▸ cu.mk_penultimate_end_mem_edges hcu.not_nil))
  by_cases hs2 : cu.snd = y₂
  · have hp2 : cu.penultimate ≠ y₂ := fun h ↦ hcu.snd_ne_penultimate (hs2.trans h.symm)
    exact ⟨cu.penultimate,
      (c.mem_support_rotate_iff u hu).mp
        (cu.fst_mem_support_of_mem_edges (cu.mk_penultimate_end_mem_edges hcu.not_nil)),
      (cu.adj_penultimate hcu.not_nil).symm, hpen_ne1, hp2⟩
  · exact ⟨cu.snd,
      (c.mem_support_rotate_iff u hu).mp
        (cu.snd_mem_support_of_mem_edges (cu.mk_start_snd_mem_edges hcu.not_nil)),
      cu.adj_snd hcu.not_nil, hsnd_ne1, hs2⟩

private lemma l13Graph_no_eight_cycle_on_both {v : Fin 13} {c : l13Graph.Walk v v} (hc : c.IsCycle)
    (hlen : c.length = 8) : False := by
  obtain ⟨hSL, hSR⟩ := l13Graph_eight_cycle_wing_bounds hc hlen
  have h56_in := l13Graph_eight_cycle_mem_5_6 hc hSL hSR
  have h612_in := l13Graph_eight_cycle_mem_6_12 hc hSL hSR
  have h65_in : s((6 : Fin 13), 5) ∈ c.edges := by rwa [Sym2.eq_swap]
  have hno60 : s((6 : Fin 13), 0) ∉ c.edges :=
    not_mem_edges_of_two_other_edges hc h65_in h612_in (by decide) (by decide) (by decide)
  have hno67 : s((6 : Fin 13), 7) ∉ c.edges :=
    not_mem_edges_of_two_other_edges hc h65_in h612_in (by decide) (by decide) (by decide)
  have hno06 : s((0 : Fin 13), 6) ∉ c.edges := by rwa [Sym2.eq_swap]
  have hno76 : s((7 : Fin 13), 6) ∉ c.edges := by rwa [Sym2.eq_swap]
  let S := c.support.tail.toFinset
  have hmem_S := mem_cycle_support_tail_toFinset_iff hc
  have h5_sup : (5 : Fin 13) ∈ c.support := c.fst_mem_support_of_mem_edges h56_in
  have h6_sup : (6 : Fin 13) ∈ c.support := c.fst_mem_support_of_mem_edges h65_in
  have h12_sup : (12 : Fin 13) ∈ c.support := c.snd_mem_support_of_mem_edges h612_in
  have h07_in : s((0 : Fin 13), 7) ∈ c.edges := by
    let c5 := c.rotate 5 h5_sup
    have hc5 : c5.IsCycle := hc.rotate h5_sup
    have hrot5 : ∀ e, e ∈ c5.edges ↔ e ∈ c.edges := fun e ↦ (c.rotate_edges 5 h5_sup).mem_iff
    have h12_c5 : (12 : Fin 13) ∈ c5.support :=
      (c.mem_support_rotate_iff 5 h5_sup).mpr h12_sup
    obtain ⟨e₁, he₁, e₂, he₂, hne12, ⟨x₁, y₁, rfl, hxy₁⟩, ⟨x₂, y₂, rfl, hxy₂⟩⟩ :=
      cycle_cut_two_edges hc5 (fun z : Fin 13 ↦ decide (z.val ≤ 5)) h12_c5 (by decide)
    have h1 : s(x₁, y₁) = s(0, 7) ∨ s(x₁, y₁) = s(5, 6) :=
      (l13_cut_le_five x₁ y₁ (c5.adj_of_mem_edges he₁) hxy₁).resolve_left fun h ↦
        hno06 ((hrot5 _).mp (h ▸ he₁))
    have h2 : s(x₂, y₂) = s(0, 7) ∨ s(x₂, y₂) = s(5, 6) :=
      (l13_cut_le_five x₂ y₂ (c5.adj_of_mem_edges he₂) hxy₂).resolve_left fun h ↦
        hno06 ((hrot5 _).mp (h ▸ he₂))
    rcases h1 with h1' | h1'
    · exact (hrot5 _).mp (h1' ▸ he₁)
    · rcases h2 with h2' | h2'
      · exact (hrot5 _).mp (h2' ▸ he₂)
      · exact (hne12 (h1'.trans h2'.symm)).elim
  have h0_sup : (0 : Fin 13) ∈ c.support := c.fst_mem_support_of_mem_edges h07_in
  have h7_sup : (7 : Fin 13) ∈ c.support := c.snd_mem_support_of_mem_edges h07_in
  have hno50 : s((5 : Fin 13), 0) ∉ c.edges := fun h ↦ (by decide : ¬ l13Graph.Adj 5 0)
    (c.adj_of_mem_edges h)
  have hno120 : s((12 : Fin 13), 0) ∉ c.edges := fun h ↦ (by decide : ¬ l13Graph.Adj 12 0)
    (c.adj_of_mem_edges h)
  obtain ⟨a, ha_sup, ha_adj, ha6, ha7⟩ :=
    cycle_exists_neighbor_avoiding_two hc h0_sup hno06 (y₂ := 7)
  obtain ⟨b, hb_sup, hb_adj, _, hb6⟩ :=
    cycle_exists_neighbor_avoiding_two hc h5_sup hno50 (y₂ := 6)
  obtain ⟨d, hd_sup, hd_adj, hd6, hd0⟩ :=
    cycle_exists_neighbor_avoiding_two hc h7_sup hno76 (y₂ := 0)
  obtain ⟨f, hf_sup, hf_adj, _, hf6⟩ :=
    cycle_exists_neighbor_avoiding_two hc h12_sup hno120 (y₂ := 6)
  have ha13 : a ∈ ({1, 3} : Finset (Fin 13)) := by
    rcases l13_adj_zero_of_ne a ha_adj ha6 ha7 with rfl | rfl <;> decide
  have hb24 : b ∈ ({2, 4} : Finset (Fin 13)) := by
    rcases l13_adj_five_of_ne b hb_adj hb6 with rfl | rfl <;> decide
  have hd810 : d ∈ ({8, 10} : Finset (Fin 13)) := by
    rcases l13_adj_seven_of_ne d hd_adj hd6 hd0 with rfl | rfl <;> decide
  have hf911 : f ∈ ({9, 11} : Finset (Fin 13)) := by
    rcases l13_adj_twelve_of_ne f hf_adj hf6 with rfl | rfl <;> decide
  have hsub9 : {0, a, b, 5, 6, 7, d, f, 12} ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h | h | h | h | h | h <;> rw [h]
    · exact (hmem_S 0).mpr h0_sup
    · exact (hmem_S a).mpr ha_sup
    · exact (hmem_S b).mpr hb_sup
    · exact (hmem_S 5).mpr h5_sup
    · exact (hmem_S 6).mpr h6_sup
    · exact (hmem_S 7).mpr h7_sup
    · exact (hmem_S d).mpr hd_sup
    · exact (hmem_S f).mpr hf_sup
    · exact (hmem_S 12).mpr h12_sup
  have hcard9 := l13_card_nine_of_mem a b d f ha13 hb24 hd810 hf911
  have hcard_S : S.card = 8 := (cycle_support_tail_card hc).trans hlen
  have h9le8 : 9 ≤ S.card := hcard9 ▸ Finset.card_le_card hsub9
  omega

/-- Every cycle in `l13Graph` has length not divisible by $4$. -/
theorem not_dvd_four_length_isCycle_l13Graph (v : Fin 13) (c : l13Graph.Walk v v)
    (hc : c.IsCycle) : ¬ 4 ∣ c.length := by
  intro hdvd
  have h3 : 3 ≤ c.length := hc.three_le_length
  have h13 : c.length ≤ 13 := by
    have hlt := hc.isPath_tail.length_lt
    have hlen := c.length_tail_add_one hc.not_nil
    simp only [Fintype.card_fin] at hlt
    omega
  have h4812 : c.length = 4 ∨ c.length = 8 ∨ c.length = 12 := by omega
  rcases h4812 with hlen4 | hlen8 | hlen12
  · cases c with
    | nil => simp at hc
    | @cons _ b _ hab p1 =>
      cases p1 with
      | nil => simp at hlen4
      | @cons _ d _ hbd p2 =>
        cases p2 with
        | nil => simp at hlen4
        | @cons _ e _ hde p3 =>
          cases p3 with
          | nil => simp at hlen4
          | @cons _ f _ hef p4 =>
            cases p4 with
            | cons _ _ => simp [Walk.length_cons] at hlen4
            | nil =>
              have hnd : [b, d, e, v].Nodup := by simpa using hc.support_nodup
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
              have hbe : b ≠ e := fun h ↦ hnd.1 (Or.inr (Or.inl h))
              have hdv : d ≠ v := fun h ↦ hnd.2.1 (Or.inr h)
              exact l13Graph_no_four_cycle v b d e hab hbd hde hef hbe hdv.symm
  · exact l13Graph_no_eight_cycle_on_both hc hlen8
  · let S : Finset (Fin 13) := c.support.tail.toFinset
    have hcard_S : S.card = 12 := (cycle_support_tail_card hc).trans hlen12
    have hmem_S := mem_cycle_support_tail_toFinset_iff hc
    have hnot13 : ¬ ((1 : Fin 13) ∈ S ∧ (3 : Fin 13) ∈ S) := fun ⟨h1, h3⟩ ↦ by
      have := l13Graph_both_1_3_length_le_6 hc ((hmem_S 1).mp h1) ((hmem_S 3).mp h3)
      omega
    have hnot810 : ¬ ((8 : Fin 13) ∈ S ∧ (10 : Fin 13) ∈ S) := fun ⟨h8, h10⟩ ↦ by
      have := l13Graph_both_8_10_length_le_6 hc ((hmem_S 8).mp h8) ((hmem_S 10).mp h10)
      omega
    obtain ⟨x, hx13, hxS⟩ : ∃ x ∈ ({1, 3} : Finset (Fin 13)), x ∉ S := by
      by_cases h1 : (1 : Fin 13) ∈ S
      · exact ⟨3, by decide, fun h ↦ hnot13 ⟨h1, h⟩⟩
      · exact ⟨1, by decide, h1⟩
    obtain ⟨y, hy810, hyS⟩ : ∃ y ∈ ({8, 10} : Finset (Fin 13)), y ∉ S := by
      by_cases h8 : (8 : Fin 13) ∈ S
      · exact ⟨10, by decide, fun h ↦ hnot810 ⟨h8, h⟩⟩
      · exact ⟨8, by decide, h8⟩
    have hne_xy : x ≠ y := l13_disj_13_810 x y hx13 hy810
    have hsub : S ⊆ (Finset.univ \ {x, y}) := by
      intro z hz
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact hxS hz
      · exact hyS hz
    have hle11 : S.card ≤ 11 := by
      have hcard_diff : (Finset.univ \ ({x, y} : Finset (Fin 13))).card = 11 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_pair hne_xy]
      exact (Finset.card_le_card hsub).trans hcard_diff.le
    omega

end Papers.arxiv_2312_09999
