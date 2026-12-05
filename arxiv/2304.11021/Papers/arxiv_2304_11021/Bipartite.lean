module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Robert
   Lewis, James Tuite, "Mutually avoiding Eulerian circuits", arXiv:2304.11021,
   https://arxiv.org/abs/2304.11021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11021.Defs

import Mathlib.Tactic.FinCases

/-!
# Bipartite Edge-Maximal Doubly Eulerian Graphs (Section 3 of arXiv:2304.11021)

This module formalizes Section 3 of G. Erskine, T. Griggs, R. Lewis,
and J. Tuite, *Mutually avoiding Eulerian circuits* (`arXiv:2304.11021`):

1. **General bipartite $K_{3,2}$-removal criterion (`lem:bipgeneral`)**: if `G` is a bipartite
   Eulerian graph containing a $K_{3,2}$ subgraph `K` whose edge deletion leaves `G` connected,
   then `G` admits a pair of avoiding Eulerian circuits starting and ending at any vertex `v` in
   the size-3 part of `K`.
2. **Even complete bipartite graphs (`thm:bipeven`)**: $K_{2r,2s}$ is doubly Eulerian for all
   `r, s ≥ 2`, whereas $K_{2,2s}$ is not doubly Eulerian for any `s ≥ 1`.
3. **Odd crown graphs (`thm:bipodd`)**: the bipartite crown graph $K^*_{2r+1,2r+1}$
   (`SimpleGraph.crownGraph (2 * r + 1)`) is doubly Eulerian for all `r ≥ 2`, whereas
   `crownGraph 3` is isomorphic to $C_6$ (`cycleGraph 6`) and is not doubly Eulerian.

## Main declarations

- `Papers.arxiv_2304_11021.exists_avoidingPair_of_k32`: vertex-explicit form of `lem:bipgeneral`.
- `Papers.arxiv_2304_11021.exists_avoidingPair_of_copy_k32`: `Copy`-based form of
  `lem:bipgeneral`.
- `Papers.arxiv_2304_11021.isDoublyEulerian_completeBipartiteGraph_fin`,
  `Papers.arxiv_2304_11021.isDoublyEulerian_completeBipartiteGraph`: Theorem `thm:bipeven`.
- `Papers.arxiv_2304_11021.not_isDoublyEulerian_completeBipartiteGraph_two`: negative remark on
  $K_{2,2s}$ (`s ≥ 1`).
- `Papers.arxiv_2304_11021.isDoublyEulerian_crownGraph_odd`: Theorem `thm:bipodd`.
- `Papers.arxiv_2304_11021.crownGraph_three_iso_cycleGraph_six`,
  `Papers.arxiv_2304_11021.not_isDoublyEulerian_crownGraph_three`: $K^*_{3,3} \simeq_g C_6$
  and negative remark.

## Source correspondence

`Eulerian.tex` (`arXiv:2304.11021`, Section 3, lines 406–436):
- `\label{lem:bipgeneral}`: `exists_avoidingPair_of_k32`, `exists_avoidingPair_of_copy_k32`.
- `\label{thm:bipeven}`: `isDoublyEulerian_completeBipartiteGraph_fin`,
  `isDoublyEulerian_completeBipartiteGraph`.
- Remark on $K_{2,2s}$: `not_isDoublyEulerian_completeBipartiteGraph_two`.
- `\label{thm:bipodd}`: `isDoublyEulerian_crownGraph_odd`.
- Remark on $K^*_{3,3}$: `crownGraph_three_iso_cycleGraph_six`,
  `not_isDoublyEulerian_crownGraph_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11021

open SimpleGraph

/-! ### Auxiliary trail, vertex-visit counting, and bipartition lemmas -/

section Helpers

private lemma walk_isTrail_getVert_add_two_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsTrail) {j : ℕ} (hj : j + 2 ≤ p.length) :
    p.getVert (j + 2) ≠ p.getVert j := by
  intro heq
  have hj_lt : j < p.edges.length := by rw [Walk.length_edges]; omega
  have hj1_lt : j + 1 < p.edges.length := by rw [Walk.length_edges]; omega
  have he0 : p.edges[j]'hj_lt = s(p.getVert j, p.getVert (j + 1)) := Walk.getElem_edges _
  have he1 : p.edges[j + 1]'hj1_lt = s(p.getVert (j + 1), p.getVert (j + 2)) :=
    Walk.getElem_edges _
  have heq_edges : p.edges[j]'hj_lt = p.edges[j + 1]'hj1_lt := by
    rw [he0, he1, heq, Sym2.eq_swap]
  have hfin : (⟨j, hj_lt⟩ : Fin p.edges.length) = ⟨j + 1, hj1_lt⟩ :=
    List.nodup_iff_injective_getElem.mp hp.edges_nodup heq_edges
  simp at hfin

private lemma darts_countP_fst_add_eq {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {a b : V} (p : G.Walk a b) (x : V) :
    p.darts.countP (fun d ↦ d.fst = x) + (if b = x then 1 else 0) =
      p.darts.countP (fun d ↦ d.snd = x) + (if a = x then 1 else 0) := by
  induction p with
  | nil => simp
  | @cons u v w hadj q ih =>
    simp only [Walk.darts_cons, List.countP_cons, decide_eq_true_eq]
    split_ifs at ih ⊢ <;> omega

private lemma mem_dart_edge_iff {V : Type*} {G : SimpleGraph V} (d : G.Dart) (x : V) :
    x ∈ d.edge ↔ x = d.fst ∨ x = d.snd := by
  rcases d with ⟨⟨a, b⟩, _⟩
  exact Sym2.mem_iff

private lemma countP_edges_eq_two_mul_countP_fst {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {u : V} (p : G.Walk u u) (x : V) :
    p.edges.countP (fun e ↦ x ∈ e) = 2 * p.darts.countP (fun d ↦ d.fst = x) := by
  have hsum : p.edges.countP (fun e ↦ x ∈ e) =
      p.darts.countP (fun d ↦ d.fst = x) + p.darts.countP (fun d ↦ d.snd = x) := by
    rw [Walk.edges_eq_map_darts, List.countP_map]
    induction p.darts with
    | nil => simp
    | cons d ds ih =>
      simp only [List.countP_cons, Function.comp_apply, mem_dart_edge_iff, decide_eq_true_eq]
      have hne : d.fst ≠ d.snd := d.adj.ne
      by_cases h1 : x = d.fst <;> by_cases h2 : x = d.snd
      · exact absurd (h1.symm.trans h2) hne
      · subst h1; simp [Ne.symm h2, hne]; omega
      · subst h2; simp [Ne.symm h1, hne.symm]; omega
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]; omega
  have hbal := darts_countP_fst_add_eq p x
  omega

private lemma card_filter_range_getVert_eq_countP_fst {V : Type*} {G : SimpleGraph V}
    [DecidableEq V] {a b : V} (p : G.Walk a b) (x : V) :
    ((Finset.range p.length).filter (fun i ↦ p.getVert i = x)).card =
      p.darts.countP (fun d ↦ d.fst = x) := by
  induction p with
  | nil => rw [Walk.length_nil, Finset.range_zero, Finset.filter_empty, Finset.card_empty]; rfl
  | @cons u v w hadj q ih =>
    rw [Walk.length_cons, Walk.darts_cons, List.countP_cons]
    have hsplit :
        (Finset.range (q.length + 1)).filter (fun i ↦ (Walk.cons hadj q).getVert i = x) =
          (if u = x then {0} else ∅) ∪
            ((Finset.range q.length).filter (fun j ↦ q.getVert j = x)).map
              ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext i
      cases i with
      | zero =>
        simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and,
          Walk.getVert_zero, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
          Nat.succ_ne_zero, and_false, exists_false, or_false]
        by_cases h : u = x <;> simp [h]
      | succ j =>
        simp only [Finset.mem_filter, Finset.mem_range, Nat.succ_lt_succ_iff,
          Walk.getVert_cons_succ, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
          Nat.succ.injEq, exists_eq_right]
        by_cases h : u = x <;> simp [h]
    have hdisj : Disjoint (if u = x then ({0} : Finset ℕ) else ∅)
        (((Finset.range q.length).filter (fun j ↦ q.getVert j = x)).map
          ⟨Nat.succ, Nat.succ_injective⟩) := by
      by_cases h : u = x <;> simp [h]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, ih]
    by_cases h : u = x <;> simp [h, Nat.add_comm]

private lemma card_filter_range_getVert_eq_half_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {p : G.Walk u u}
    (hp : p.IsEulerian) (x : V) :
    ((Finset.range p.length).filter (fun i ↦ p.getVert i = x)).card = G.degree x / 2 := by
  have h1 := countP_edges_eq_two_mul_countP_fst p x
  have h2 := card_filter_range_getVert_eq_countP_fst p x
  have hdeg : p.edges.countP (fun e ↦ x ∈ e) = G.degree x := by
    rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter,
      ← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, ← hp.edgesFinset_eq]
    simp [Finset.card_def]
  omega

private lemma isBipartiteWith_getVert_even_mem {V : Type*} {G : SimpleGraph V} {s t : Set V}
    (hbip : G.IsBipartiteWith s t) {u v : V} (p : G.Walk u v) (hu : u ∈ s) :
    ∀ i : ℕ, i ≤ p.length →
      (Even i → p.getVert i ∈ s) ∧ (Odd i → p.getVert i ∈ t) := by
  have rec_step : ∀ {x y : V} (r : G.Walk x y) (m : ℕ), m ≤ r.length →
      (x ∈ s → (Even m → r.getVert m ∈ s) ∧ (Odd m → r.getVert m ∈ t)) ∧
      (x ∈ t → (Even m → r.getVert m ∈ t) ∧ (Odd m → r.getVert m ∈ s)) := by
    intro x y r
    induction r with
    | nil =>
      intro m hm
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0
      simp [Nat.not_odd_zero]
    | @cons x₀ z y₀ hxz r' ihr =>
      intro m hm
      cases m with
      | zero => simp [Nat.not_odd_zero]
      | succ m' =>
        have hm' := ihr m' (Nat.le_of_succ_le_succ hm)
        simp only [Walk.getVert_cons_succ, Nat.even_add_one, Nat.not_even_iff_odd,
          Nat.odd_add_one, Nat.not_odd_iff_even]
        exact ⟨fun hx₀ ↦ ⟨fun hodd ↦ (hm'.2 (hbip.mem_of_mem_adj hx₀ hxz)).2 hodd,
            fun hev ↦ (hm'.2 (hbip.mem_of_mem_adj hx₀ hxz)).1 hev⟩,
          fun hx₀ ↦ ⟨fun hodd ↦ (hm'.1 (hbip.mem_of_mem_adj' hx₀ hxz.symm)).2 hodd,
            fun hev ↦ (hm'.1 (hbip.mem_of_mem_adj' hx₀ hxz.symm)).1 hev⟩⟩
  exact fun i hi ↦ (rec_step p i hi).1 hu

end Helpers

/-! ### Lemma `lem:bipgeneral` -/

section BipGeneral

private lemma degree_deleteEdges_k32 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t u v w x : V}
    (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v) (hwx : w ≠ x)
    (htw : G.Adj t w) (htx : G.Adj t x) (huw : G.Adj u w)
    (hux : G.Adj u x) (hvw : G.Adj v w) (hvx : G.Adj v x) :
    let K : Set (Sym2 V) := {s(t, w), s(t, x), s(u, w), s(u, x), s(v, w), s(v, x)}
    (∀ z ∈ ({t, u, v} : Finset V), (G.deleteEdges K).degree z = G.degree z - 2) ∧
    (∀ z ∈ ({w, x} : Finset V), (G.deleteEdges K).degree z = G.degree z - 3) ∧
    (∀ z : V, z ≠ t → z ≠ u → z ≠ v → z ≠ w → z ≠ x →
      (G.deleteEdges K).degree z = G.degree z) := by
  classical
  intro K
  have hdisj : ∀ a ∈ ({t, u, v} : Finset V), ∀ b ∈ ({w, x} : Finset V), a ≠ b := by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl
    exacts [htw.ne, htx.ne, huw.ne, hux.ne, hvw.ne, hvx.ne]
  have hmemK_split : ∀ {p q : V}, s(p, q) ∈ K →
      (p ∈ ({t, u, v} : Finset V) ∧ q ∈ ({w, x} : Finset V)) ∨
      (q ∈ ({t, u, v} : Finset V) ∧ p ∈ ({w, x} : Finset V)) := by
    intro p q h
    simp only [K, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  have hmemK_mk : ∀ a ∈ ({t, u, v} : Finset V), ∀ b ∈ ({w, x} : Finset V), s(a, b) ∈ K := by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl <;> simp [K]
  have hleft : ∀ a ∈ ({t, u, v} : Finset V), G.Adj a w → G.Adj a x →
      (G.deleteEdges K).degree a = G.degree a - 2 := by
    intro a ha haw hax
    have hnb : (G.deleteEdges K).neighborFinset a = ((G.neighborFinset a).erase w).erase x := by
      ext y
      simp only [mem_neighborFinset, deleteEdges_adj, Finset.mem_erase]
      constructor
      · rintro ⟨hy, hnot⟩
        exact ⟨fun hyx ↦ hnot (by rw [hyx]; exact hmemK_mk a ha x (by simp)),
          fun hyw ↦ hnot (by rw [hyw]; exact hmemK_mk a ha w (by simp)), hy⟩
      · rintro ⟨hyx, hyw, hy⟩
        refine ⟨hy, fun h ↦ ?_⟩
        rcases hmemK_split h with ⟨_, hyb⟩ | ⟨_, ha_wx⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hyb
          rcases hyb with rfl | rfl <;> contradiction
        · exact hdisj a ha a ha_wx rfl
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hnb,
      Finset.card_erase_of_mem, Finset.card_erase_of_mem]
    · rfl
    · exact (mem_neighborFinset _ _ _).mpr haw
    · exact Finset.mem_erase.mpr ⟨hwx.symm, (mem_neighborFinset _ _ _).mpr hax⟩
  have hright : ∀ b ∈ ({w, x} : Finset V), G.Adj t b → G.Adj u b → G.Adj v b →
      (G.deleteEdges K).degree b = G.degree b - 3 := by
    intro b hb htb hub hvb
    have hnb : (G.deleteEdges K).neighborFinset b =
        (((G.neighborFinset b).erase t).erase u).erase v := by
      ext y
      simp only [mem_neighborFinset, deleteEdges_adj, Finset.mem_erase]
      constructor
      · rintro ⟨hy, hnot⟩
        exact ⟨fun hyv ↦ hnot (by rw [hyv, Sym2.eq_swap]; exact hmemK_mk v (by simp) b hb),
          fun hyu ↦ hnot (by rw [hyu, Sym2.eq_swap]; exact hmemK_mk u (by simp) b hb),
          fun hyt ↦ hnot (by rw [hyt, Sym2.eq_swap]; exact hmemK_mk t (by simp) b hb), hy⟩
      · rintro ⟨hyv, hyu, hyt, hy⟩
        refine ⟨hy, fun h ↦ ?_⟩
        rcases hmemK_split h with ⟨hb_tuv, _⟩ | ⟨hy_tuv, _⟩
        · exact hdisj b hb_tuv b hb rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hy_tuv
          rcases hy_tuv with rfl | rfl | rfl <;> contradiction
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hnb,
      Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem]
    · rfl
    · exact (mem_neighborFinset _ _ _).mpr htb.symm
    · exact Finset.mem_erase.mpr ⟨htu.symm, (mem_neighborFinset _ _ _).mpr hub.symm⟩
    · exact Finset.mem_erase.mpr ⟨huv.symm,
        Finset.mem_erase.mpr ⟨htv.symm, (mem_neighborFinset _ _ _).mpr hvb.symm⟩⟩
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hzt hzu hzv hzw hzx ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hleft z (by simp) htw htx
    · exact hleft z (by simp) huw hux
    · exact hleft z (by simp) hvw hvx
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hright z (by simp) htw huw hvw
    · exact hright z (by simp) htx hux hvx
  · rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp only [mem_neighborFinset, deleteEdges_adj]
    refine ⟨And.left, fun hy ↦ ⟨hy, fun h ↦ ?_⟩⟩
    rcases hmemK_split h with ⟨hz, _⟩ | ⟨_, hz⟩ <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz <;>
      rcases hz with rfl | rfl | rfl <;> contradiction

/-- **Lemma `lem:bipgeneral` (`Eulerian.tex:409-418`)**: Let `G` be a bipartite Eulerian graph
admitting a $K_{3,2}$ subgraph with distinct vertices `t, u, v` in the larger part and `w, x` in
the smaller part such that deleting its 6 edges keeps `G` connected. Then `G` admits a pair of
avoiding Eulerian circuits starting and ending at `v`. -/
theorem exists_avoidingPair_of_k32 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hbip : G.IsBipartite) (heul : G.IsEulerianGraph)
    {t u v w x : V} (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v) (hwx : w ≠ x)
    (htw : G.Adj t w) (htx : G.Adj t x) (huw : G.Adj u w)
    (hux : G.Adj u x) (hvw : G.Adj v w) (hvx : G.Adj v x)
    (hconn :
      (G.deleteEdges {s(t, w), s(t, x), s(u, w), s(u, x), s(v, w), s(v, x)}).Connected) :
    ∃ C₁ C₂ : G.Walk v v, G.IsAvoidingPair C₁ C₂ := by
  classical
  let K : Set (Sym2 V) := {s(t, w), s(t, x), s(u, w), s(u, x), s(v, w), s(v, x)}
  let G' : SimpleGraph V := G.deleteEdges K
  have hdeg := degree_deleteEdges_k32 htu htv huv hwx htw htx huw hux hvw hvx
  have hdeg2 : ∀ a : V, G.Adj a w → G.Adj a x → 2 ≤ G.degree a := fun a haw hax ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hsub : ({w, x} : Finset V) ⊆ G.neighborFinset a := fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [mem_neighborFinset]
      rcases hy with rfl | rfl <;> assumption
    exact Finset.card_pair hwx ▸ Finset.card_le_card hsub
  have hdeg3 : ∀ b : V, G.Adj t b → G.Adj u b → G.Adj v b → 3 ≤ G.degree b := fun b h1 h2 h3 ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hsub : ({t, u, v} : Finset V) ⊆ G.neighborFinset b := fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [mem_neighborFinset]
      rcases hy with rfl | rfl | rfl <;> exact Adj.symm ‹_›
    have h3c : ({t, u, v} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair huv]
      simp [htu, htv]
    exact h3c ▸ Finset.card_le_card hsub
  have hodd : {z : V | Odd (G'.degree z)} = {w, x} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hzt : z = t
    · subst hzt
      obtain ⟨k, hk⟩ := heul.even_degree z
      have hge := hdeg2 z htw htx
      rw [hdeg.1 z (by simp)]
      have hev' : Even (G.degree z - 2) := ⟨k - 1, by omega⟩
      simp [Nat.not_odd_iff_even.mpr hev', htw.ne, htx.ne]
    · by_cases hzu : z = u
      · subst hzu
        obtain ⟨k, hk⟩ := heul.even_degree z
        have hge := hdeg2 z huw hux
        rw [hdeg.1 z (by simp)]
        have hev' : Even (G.degree z - 2) := ⟨k - 1, by omega⟩
        simp [Nat.not_odd_iff_even.mpr hev', huw.ne, hux.ne]
      · by_cases hzv : z = v
        · subst hzv
          obtain ⟨k, hk⟩ := heul.even_degree z
          have hge := hdeg2 z hvw hvx
          rw [hdeg.1 z (by simp)]
          have hev' : Even (G.degree z - 2) := ⟨k - 1, by omega⟩
          simp [Nat.not_odd_iff_even.mpr hev', hvw.ne, hvx.ne]
        · by_cases hzw : z = w
          · subst hzw
            obtain ⟨k, hk⟩ := heul.even_degree z
            have hge := hdeg3 z htw huw hvw
            rw [hdeg.2.1 z (by simp)]
            have hodd_w : Odd (G.degree z - 3) := ⟨k - 2, by omega⟩
            simp [hodd_w]
          · by_cases hzx : z = x
            · subst hzx
              obtain ⟨k, hk⟩ := heul.even_degree z
              have hge := hdeg3 z htx hux hvx
              rw [hdeg.2.1 z (by simp)]
              have hodd_x : Odd (G.degree z - 3) := ⟨k - 2, by omega⟩
              simp [hodd_x]
            · rw [hdeg.2.2 z hzt hzu hzv hzw hzx]
              simp [Nat.not_odd_iff_even.mpr (heul.even_degree z), hzw, hzx]
  obtain ⟨T, hT_eul⟩ := (exists_open_isEulerian_iff hwx).mpr ⟨hconn.isActiveConnected, hodd⟩
  have hle : G' ≤ G := G.deleteEdges_le K
  let T' : G.Walk w x := T.mapLe hle
  let C₁ : G.Walk v v :=
    Walk.cons hvx (Walk.cons hux.symm (Walk.cons huw
      (T'.append (Walk.cons htx.symm (Walk.cons htw (Walk.cons hvw.symm Walk.nil))))))
  let C₂ : G.Walk v v :=
    Walk.cons hvw (Walk.cons htw.symm (Walk.cons htx
      (Walk.cons hux.symm (Walk.cons huw (T'.append (Walk.cons hvx.symm Walk.nil))))))
  have hT_edges_notMem : ∀ e ∈ T.edges, e ∉ K := fun e he heK ↦ by
    have heG' := T.edges_subset_edgeSet he
    rw [edgeSet_deleteEdges] at heG'
    exact heG'.2 heK
  let lf : Fin 3 → V
    | 0 => t | 1 => u | 2 => v
  let rf : Fin 2 → V
    | 0 => w | 1 => x
  let f : Fin 3 × Fin 2 → Sym2 V := fun p ↦ s(lf p.1, rf p.2)
  have hlf_inj : Function.Injective lf := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab htu
    · exact absurd hab htv
    · exact absurd hab htu.symm
    · rfl
    · exact absurd hab huv
    · exact absurd hab htv.symm
    · exact absurd hab huv.symm
    · rfl
  have hrf_inj : Function.Injective rf := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hwx
    · exact absurd hab hwx.symm
    · rfl
  have hdisj_lr : ∀ a : Fin 3, ∀ b : Fin 2, lf a ≠ rf b := by
    intro a b
    fin_cases a <;> fin_cases b
    exacts [htw.ne, htx.ne, huw.ne, hux.ne, hvw.ne, hvx.ne]
  have hf_inj : Function.Injective f := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab
    rcases Sym2.eq_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, _⟩
    · exact Prod.ext (hlf_inj ha) (hrf_inj hb)
    · exact absurd ha (hdisj_lr a₁ b₂)
  let p₁ : List (Fin 3 × Fin 2) := [(2, 1), (1, 1), (1, 0), (0, 1), (0, 0), (2, 0)]
  let p₂ : List (Fin 3 × Fin 2) := [(2, 0), (0, 0), (0, 1), (1, 1), (1, 0), (2, 1)]
  have hL₁_eq : [s(v, x), s(x, u), s(u, w), s(x, t), s(t, w), s(w, v)] = p₁.map f := by
    simp [p₁, f, lf, rf, Sym2.eq_swap]
  have hL₂_eq : [s(v, w), s(w, t), s(t, x), s(x, u), s(u, w), s(x, v)] = p₂.map f := by
    simp [p₂, f, lf, rf, Sym2.eq_swap]
  have hnd₁ : [s(v, x), s(x, u), s(u, w), s(x, t), s(t, w), s(w, v)].Nodup :=
    hL₁_eq ▸ (by decide : p₁.Nodup).map hf_inj
  have hnd₂ : [s(v, w), s(w, t), s(t, x), s(x, u), s(u, w), s(x, v)].Nodup :=
    hL₂_eq ▸ (by decide : p₂.Nodup).map hf_inj
  have hK_mem : ∀ e ∈ K,
      e ∈ [s(v, x), s(x, u), s(u, w), s(x, t), s(t, w), s(w, v)] ∧
      e ∈ [s(v, w), s(w, t), s(t, x), s(x, u), s(u, w), s(x, v)] := by
    intro e he
    simp only [K, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by simp [Sym2.eq_swap], by simp [Sym2.eq_swap]⟩
  have hmem_K₁ : ∀ e ∈ [s(v, x), s(x, u), s(u, w), s(x, t), s(t, w), s(w, v)], e ∈ K := by
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [K, Sym2.eq_swap]
  have hmem_K₂ : ∀ e ∈ [s(v, w), s(w, t), s(t, x), s(x, u), s(u, w), s(x, v)], e ∈ K := by
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [K, Sym2.eq_swap]
  have hC₁_eul : C₁.IsEulerian := by
    have hperm : C₁.edges.Perm
        ([s(v, x), s(x, u), s(u, w), s(x, t), s(t, w), s(w, v)] ++ T.edges) := by
      simp only [C₁, Walk.edges_cons, Walk.edges_append, Walk.edges_nil,
        Walk.edges_mapLe_eq_edges, T']
      have hp1 := List.perm_append_comm (l₁ := T.edges) (l₂ := [s(x, t), s(t, w), s(w, v)])
      simp only [List.cons_append]
      exact ((hp1.cons _).cons _).cons _
    have hnd : C₁.edges.Nodup := by
      rw [hperm.nodup_iff, List.nodup_append]
      exact ⟨hnd₁, hT_eul.isTrail.edges_nodup, fun e heK e' heT heq ↦
        hT_edges_notMem e' heT (heq ▸ hmem_K₁ e heK)⟩
    refine Walk.IsTrail.isEulerian_of_forall_mem ⟨hnd⟩ fun e heG ↦ ?_
    by_cases heK : e ∈ K
    · exact hperm.mem_iff.mpr (List.mem_append_left _ (hK_mem e heK).1)
    · exact hperm.mem_iff.mpr (List.mem_append_right _
        (hT_eul.mem_edges_iff.mpr (by rw [edgeSet_deleteEdges]; exact ⟨heG, heK⟩)))
  have hC₂_eul : C₂.IsEulerian := by
    have hperm : C₂.edges.Perm
        ([s(v, w), s(w, t), s(t, x), s(x, u), s(u, w), s(x, v)] ++ T.edges) := by
      simp only [C₂, Walk.edges_cons, Walk.edges_append, Walk.edges_nil,
        Walk.edges_mapLe_eq_edges, T']
      have hp1 := List.perm_append_comm (l₁ := T.edges) (l₂ := [s(x, v)])
      simp only [List.cons_append]
      exact ((((hp1.cons _).cons _).cons _).cons _).cons _
    have hnd : C₂.edges.Nodup := by
      rw [hperm.nodup_iff, List.nodup_append]
      exact ⟨hnd₂, hT_eul.isTrail.edges_nodup, fun e heK e' heT heq ↦
        hT_edges_notMem e' heT (heq ▸ hmem_K₂ e heK)⟩
    refine Walk.IsTrail.isEulerian_of_forall_mem ⟨hnd⟩ fun e heG ↦ ?_
    by_cases heK : e ∈ K
    · exact hperm.mem_iff.mpr (List.mem_append_left _ (hK_mem e heK).2)
    · exact hperm.mem_iff.mpr (List.mem_append_right _
        (hT_eul.mem_edges_iff.mpr (by rw [edgeSet_deleteEdges]; exact ⟨heG, heK⟩)))
  obtain ⟨s, r, hbip_sr⟩ := isBipartite_iff_exists_isBipartiteWith.mp hbip
  have hT_pos : 1 ≤ T.length := by
    by_contra h0
    have hlen0 : T.length = 0 := by omega
    exact hwx (Walk.eq_of_length_eq_zero hlen0)
  have hT_even_len : 2 ≤ T.length := by
    by_contra hlt
    have hT1 : T.length = 1 := by omega
    have hadj_wx' : G'.Adj w x := by
      have h := T.adj_getVert_succ (i := 0) (by omega)
      have h0 : T.getVert 0 = w := T.getVert_zero
      have h1 : T.getVert (0 + 1) = x := by rw [Nat.zero_add, ← hT1, T.getVert_length]
      rwa [h0, h1] at h
    have hadj_wx : G.Adj w x := hle hadj_wx'
    rcases hbip_sr.mem_of_adj hvw with ⟨hvs, hwr⟩ | ⟨hvr, hws⟩
    · exact Set.disjoint_left.mp hbip_sr.disjoint (hbip_sr.mem_of_mem_adj' hwr hadj_wx.symm)
        (hbip_sr.mem_of_mem_adj hvs hvx)
    · exact Set.disjoint_left.mp hbip_sr.disjoint (hbip_sr.mem_of_mem_adj' hvr hvx.symm)
        (hbip_sr.mem_of_mem_adj hws hadj_wx)
  have hT1_ne_u : T.getVert 1 ≠ u := by
    intro h1
    have hadj1 : G'.Adj w (T.getVert 1) := by
      simpa only [Walk.getVert_zero, Nat.zero_add] using T.adj_getVert_succ (i := 0) (by omega)
    rw [h1] at hadj1
    exact (deleteEdges_adj.mp hadj1).2 (by simp [K, Sym2.eq_swap])
  have hTpen_ne_t : T.getVert (T.length - 1) ≠ t := by
    intro hpen
    have hadj_last : G'.Adj (T.getVert (T.length - 1)) x := by
      have h := T.adj_getVert_succ (i := T.length - 1) (by omega)
      rwa [show T.length - 1 + 1 = T.length by omega, Walk.getVert_length] at h
    rw [hpen] at hadj_last
    exact (deleteEdges_adj.mp hadj_last).2 (by simp [K])
  have hlen1 : C₁.length = T.length + 6 := by
    simp [C₁, T', Walk.length_append]
  have hlen2 : C₂.length = T.length + 6 := by
    simp [C₂, T', Walk.length_append]
  have hget1 : ∀ i : ℕ,
      C₁.getVert i =
        if i = 0 then v else if i = 1 then x else if i = 2 then u
        else if i ≤ T.length + 3 then T.getVert (i - 3)
        else if i = T.length + 4 then t else if i = T.length + 5 then w else v := by
    intro i
    rcases i with _ | _ | _ | j
    · rfl
    · rfl
    · rfl
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        show j + 3 ≠ 1 by omega, show j + 3 ≠ 2 by omega]
      rw [Walk.getVert_cons_succ, Walk.getVert_cons_succ, Walk.getVert_cons_succ,
        Walk.getVert_append', Walk.length_mapLe]
      by_cases hj : j ≤ T.length
      · have hj3 : j + 3 ≤ T.length + 3 := by omega
        simp [hj, hj3, T', Walk.getVert_map]
      · have hj3 : ¬ j + 3 ≤ T.length + 3 := by omega
        simp only [hj, hj3, ↓reduceIte]
        have hd : j - T.length = 1 ∨ j - T.length = 2 ∨ 3 ≤ j - T.length := by omega
        rcases hd with hd1 | hd2 | hd3
        · rw [hd1]; simp [show j + 3 = T.length + 4 by omega]
        · rw [hd2]; simp [show j + 3 = T.length + 5 by omega]
        · simp only [show j + 3 ≠ T.length + 4 by omega, show j + 3 ≠ T.length + 5 by omega,
            ↓reduceIte]
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hd3
          rw [hk]; rfl
  have hget2 : ∀ i : ℕ,
      C₂.getVert i =
        if i = 0 then v else if i = 1 then w else if i = 2 then t
        else if i = 3 then x else if i = 4 then u
        else if i ≤ T.length + 5 then T.getVert (i - 5) else v := by
    intro i
    rcases i with _ | _ | _ | _ | _ | j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [show j + 5 ≠ 0 by omega, show j + 5 ≠ 1 by omega, show j + 5 ≠ 2 by omega,
        show j + 5 ≠ 3 by omega, show j + 5 ≠ 4 by omega, ↓reduceIte]
      iterate 5 rw [Walk.getVert_cons_succ]
      rw [Walk.getVert_append', Walk.length_mapLe]
      by_cases hj : j ≤ T.length
      · have hj5 : j + 5 ≤ T.length + 5 := by omega
        simp [hj, hj5, T', Walk.getVert_map]
      · have hj5 : ¬ j + 5 ≤ T.length + 5 := by omega
        simp only [hj, hj5, ↓reduceIte]
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j - T.length)
        rw [hk]; rfl
  refine ⟨C₁, C₂, hC₁_eul, hC₂_eul,
    AreAvoidingWalks.of_isBipartiteWith hbip_sr (hlen1.trans hlen2.symm) fun i hi1 hi2 ↦ ?_⟩
  rw [hlen1] at hi2
  rw [hget1 i, hget2 i]
  have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ (5 ≤ i ∧ i ≤ T.length + 3) ∨
      i = T.length + 4 ∨ i = T.length + 5 := by omega
  rcases hi_cases with rfl | rfl | rfl | rfl | ⟨hi5, hiT⟩ | rfl | rfl
  · simp [hwx.symm]
  · simp [htu.symm]
  · simp [hwx]
  · have h4 : 4 ≤ T.length + 3 := by omega
    simp [h4, hT1_ne_u]
  · have h5 : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4 := by omega
    have h6 : i ≤ T.length + 5 := by omega
    simp only [h5, ↓reduceIte, hiT, h6]
    have hj : (i - 5) + 2 ≤ T.length := by omega
    rw [show i - 3 = (i - 5) + 2 by omega]
    exact walk_isTrail_getVert_add_two_ne hT_eul.isTrail hj
  · have hne : T.length + 4 ≠ 0 ∧ T.length + 4 ≠ 1 ∧ T.length + 4 ≠ 2 ∧
        T.length + 4 ≠ 3 ∧ T.length + 4 ≠ 4 ∧ ¬ T.length + 4 ≤ T.length + 3 := by omega
    have hle5 : T.length + 4 ≤ T.length + 5 := by omega
    have hsub5 : T.length + 4 - 5 = T.length - 1 := by omega
    simp only [hne, ↓reduceIte, hle5, hsub5]
    exact hTpen_ne_t.symm
  · have hne : T.length + 5 ≠ 0 ∧ T.length + 5 ≠ 1 ∧ T.length + 5 ≠ 2 ∧
        T.length + 5 ≠ 3 ∧ T.length + 5 ≠ 4 ∧ ¬ T.length + 5 ≤ T.length + 3 ∧
        T.length + 5 ≠ T.length + 4 := by omega
    have hle5 : T.length + 5 ≤ T.length + 5 := le_rfl
    have hsub5 : T.length + 5 - 5 = T.length := by omega
    simp only [hne, ↓reduceIte, hle5, hsub5, Walk.getVert_length]
    exact hwx

/-- `Copy`-based formulation of Lemma `lem:bipgeneral` (`Eulerian.tex:409-418`). -/
theorem exists_avoidingPair_of_copy_k32 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hbip : G.IsBipartite) (heul : G.IsEulerianGraph)
    (K : Copy (completeBipartiteGraph (Fin 3) (Fin 2)) G) (i : Fin 3)
    (hconn : (G.deleteEdges K.toSubgraph.edgeSet).Connected) :
    ∃ C₁ C₂ : G.Walk (K (.inl i)) (K (.inl i)), G.IsAvoidingPair C₁ C₂ := by
  let i1 : Fin 3 := i + 1
  let i2 : Fin 3 := i + 2
  have hi01 : i ≠ i1 := by fin_cases i <;> decide
  have hi02 : i ≠ i2 := by fin_cases i <;> decide
  have hi12 : i1 ≠ i2 := by fin_cases i <;> decide
  let t := K (.inl i1)
  let u := K (.inl i2)
  let v := K (.inl i)
  let w := K (.inr 0)
  let x := K (.inr 1)
  have htu : t ≠ u := K.injective.ne (by simp [hi12])
  have htv : t ≠ v := K.injective.ne (by simp [hi01.symm])
  have huv : u ≠ v := K.injective.ne (by simp [hi02.symm])
  have hwx : w ≠ x := K.injective.ne (by decide)
  have hadj : ∀ a : Fin 3, ∀ b : Fin 2, G.Adj (K (.inl a)) (K (.inr b)) :=
    fun a b ↦ K.toHom.map_adj (by simp)
  have hedge_eq : K.toSubgraph.edgeSet =
      {s(t, w), s(t, x), s(u, w), s(u, x), s(v, w), s(v, x)} := by
    ext e
    induction e using Sym2.ind with | _ y z =>
      simp only [Copy.toSubgraph, Subgraph.edgeSet_map, Subgraph.edgeSet_top,
        Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨e', he', heq⟩
        induction e' using Sym2.ind with | _ y' z' =>
          have he'' : (completeBipartiteGraph (Fin 3) (Fin 2)).Adj y' z' := by simpa using he'
          have heq' : s(K y', K z') = s(y, z) := heq
          rw [← heq']
          rcases y' with a | b <;> rcases z' with a' | b'
          · simp at he''
          · have ha : a = i ∨ a = i1 ∨ a = i2 := by fin_cases i <;> fin_cases a <;> decide
            have hb : b' = 0 ∨ b' = 1 := by fin_cases b' <;> decide
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl <;>
              simp [t, u, v, w, x]
          · have ha : a' = i ∨ a' = i1 ∨ a' = i2 := by fin_cases i <;> fin_cases a' <;> decide
            have hb : b = 0 ∨ b = 1 := by fin_cases b <;> decide
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl <;>
              simp [t, u, v, w, x, Sym2.eq_swap]
          · simp at he''
      · rintro (he | he | he | he | he | he)
        · exact ⟨s(.inl i1, .inr 0), by simp, by simp [t, w, ← he]⟩
        · exact ⟨s(.inl i1, .inr 1), by simp, by simp [t, x, ← he]⟩
        · exact ⟨s(.inl i2, .inr 0), by simp, by simp [u, w, ← he]⟩
        · exact ⟨s(.inl i2, .inr 1), by simp, by simp [u, x, ← he]⟩
        · exact ⟨s(.inl i, .inr 0), by simp, by simp [v, w, ← he]⟩
        · exact ⟨s(.inl i, .inr 1), by simp, by simp [v, x, ← he]⟩
  rw [hedge_eq] at hconn
  exact exists_avoidingPair_of_k32 hbip heul htu htv huv hwx
    (hadj i1 0) (hadj i1 1) (hadj i2 0) (hadj i2 1) (hadj i 0) (hadj i 1) hconn

end BipGeneral

/-! ### Theorem `thm:bipeven` and negative remark on $K_{2,2s}$ -/

section BipEven

private lemma isEulerianGraph_completeBipartiteGraph_even {r s : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * s))).Adj]
    (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * s))).IsEulerianGraph := by
  have h0 : Fin (2 * r) := ⟨0, by omega⟩
  have h0' : Fin (2 * s) := ⟨0, by omega⟩
  have : Nonempty (Fin (2 * r) ⊕ Fin (2 * s)) := ⟨.inl h0⟩
  have hconn : (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * s))).Connected := by
    refine Connected.mk (fun a b ↦ ?_)
    rcases a with a | a <;> rcases b with b | b
    · exact (by simp : (completeBipartiteGraph _ _).Adj (.inl a) (.inr h0')).reachable.trans
        (by simp : (completeBipartiteGraph _ _).Adj (.inr h0') (.inl b)).reachable
    · exact (by simp : (completeBipartiteGraph _ _).Adj (.inl a) (.inr b)).reachable
    · exact (by simp : (completeBipartiteGraph _ _).Adj (.inr a) (.inl b)).reachable
    · exact (by simp : (completeBipartiteGraph _ _).Adj (.inr a) (.inl h0)).reachable.trans
        (by simp : (completeBipartiteGraph _ _).Adj (.inl h0) (.inr b)).reachable
  refine isEulerianGraph_iff.mpr ⟨hconn, fun v ↦ ?_⟩
  rcases v with i | j
  · have hnb : (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * s))).neighborFinset (.inl i) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext z; rcases z with k | k <;> simp
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    exact ⟨s, by omega⟩
  · have hnb : (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * s))).neighborFinset (.inr j) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext z; rcases z with k | k <;> simp
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    exact ⟨r, by omega⟩

private lemma exists_avoidingPair_completeBipartiteGraph_inl {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (v₀ : Fin (2 * r)) :
    ∃ C₁ C₂ : (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * s))).Walk (.inl v₀) (.inl v₀),
      (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * s))).IsAvoidingPair C₁ C₂ := by
  classical
  let G := completeBipartiteGraph (Fin (2 * r)) (Fin (2 * s))
  have h2r : 4 ≤ 2 * r := by omega
  have h2s : 4 ≤ 2 * s := by omega
  have hpick : ∀ S : Finset (Fin (2 * r)), S.card ≤ 3 → ∃ z : Fin (2 * r), z ∉ S := fun S hS ↦ by
    have hpos : 0 < (Finset.univ \ S).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    exact ⟨z, (Finset.mem_sdiff.mp hz).2⟩
  obtain ⟨t₀, ht₀⟩ := hpick {v₀} (by simp)
  obtain ⟨u₀, hu₀⟩ := hpick {v₀, t₀} (Finset.card_le_two.trans (by omega))
  obtain ⟨a₀, ha₀⟩ := hpick ({v₀, t₀, u₀} : Finset _)
    ((Finset.card_insert_le _ _).trans (by have := Finset.card_le_two (a := t₀) (b := u₀); omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht₀ hu₀ ha₀
  have htu₀ : t₀ ≠ u₀ := fun h ↦ hu₀.2 h.symm
  have htv₀ : t₀ ≠ v₀ := ht₀
  have huv₀ : u₀ ≠ v₀ := hu₀.1
  have ha_t : a₀ ≠ t₀ := ha₀.2.1
  have ha_u : a₀ ≠ u₀ := ha₀.2.2
  have ha_v : a₀ ≠ v₀ := ha₀.1
  have hf_ne : ∀ {k l : ℕ} (hk : k < 2 * s) (hl : l < 2 * s), k ≠ l →
      (⟨k, hk⟩ : Fin (2 * s)) ≠ ⟨l, hl⟩ := fun _ _ hne h ↦ hne (congrArg Fin.val h)
  let w₀ : Fin (2 * s) := ⟨0, by omega⟩
  let x₀ : Fin (2 * s) := ⟨1, by omega⟩
  let b₀ : Fin (2 * s) := ⟨2, by omega⟩
  have hwx₀ : w₀ ≠ x₀ := hf_ne _ _ (by decide)
  have hbw : b₀ ≠ w₀ := hf_ne _ _ (by decide)
  have hbx : b₀ ≠ x₀ := hf_ne _ _ (by decide)
  let t : Fin (2 * r) ⊕ Fin (2 * s) := .inl t₀
  let u : Fin (2 * r) ⊕ Fin (2 * s) := .inl u₀
  let v : Fin (2 * r) ⊕ Fin (2 * s) := .inl v₀
  let w : Fin (2 * r) ⊕ Fin (2 * s) := .inr w₀
  let x : Fin (2 * r) ⊕ Fin (2 * s) := .inr x₀
  let K : Set (Sym2 (Fin (2 * r) ⊕ Fin (2 * s))) :=
    {s(t, w), s(t, x), s(u, w), s(u, x), s(v, w), s(v, x)}
  let G' := G.deleteEdges K
  have : Nonempty (Fin (2 * r) ⊕ Fin (2 * s)) := ⟨v⟩
  have hconn : G'.Connected := by
    have hreach_b : ∀ z : Fin (2 * r) ⊕ Fin (2 * s), G'.Reachable z (.inr b₀) := by
      rintro (i | j)
      · refine Adj.reachable ?_
        rw [deleteEdges_adj]
        refine ⟨by simp [G], ?_⟩
        simp [K, t, u, v, w, x, hbw, hbx]
      · have hadj_ja : G'.Adj (.inr j) (.inl a₀) := by
          rw [deleteEdges_adj]
          refine ⟨by simp [G], ?_⟩
          simp [K, t, u, v, w, x, ha_t, ha_u, ha_v]
        have hadj_ab : G'.Adj (.inl a₀) (.inr b₀) := by
          rw [deleteEdges_adj]
          refine ⟨by simp [G], ?_⟩
          simp [K, t, u, v, w, x, ha_t, ha_u, ha_v]
        exact hadj_ja.reachable.trans hadj_ab.reachable
    exact Connected.mk (fun z₁ z₂ ↦ (hreach_b z₁).trans (hreach_b z₂).symm)
  exact exists_avoidingPair_of_k32 (IsBipartite.completeBipartiteGraph _ _)
    (isEulerianGraph_completeBipartiteGraph_even (by omega) (by omega))
    (by simp [t, u, htu₀]) (by simp [t, htv₀]) (by simp [u, huv₀])
    (by simp [w, x, hwx₀]) (by simp [t, w]) (by simp [t, x])
    (by simp [u, w]) (by simp [u, x]) (by simp [w]) (by simp [x]) hconn

/-- **Theorem `thm:bipeven` (`Eulerian.tex:419-424`)**: the complete bipartite graph $K_{2r,2s}$
is doubly Eulerian for all `r ≥ 2` and `s ≥ 2`. -/
theorem isDoublyEulerian_completeBipartiteGraph_fin {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    [DecidableRel (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * s))).Adj] :
    (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * s))).IsDoublyEulerian := by
  refine isDoublyEulerian_iff.mpr
    ⟨isEulerianGraph_completeBipartiteGraph_even (by omega) (by omega), fun z ↦ ?_⟩
  rcases z with i | j
  · exact exists_avoidingPair_completeBipartiteGraph_inl hr hs i
  · let φ : completeBipartiteGraph (Fin (2 * s)) (Fin (2 * r)) ≃g
        completeBipartiteGraph (Fin (2 * r)) (Fin (2 * s)) :=
      ⟨Equiv.sumComm _ _, by intro a b; rcases a with _ | _ <;> rcases b with _ | _ <;> simp⟩
    obtain ⟨C₁, C₂, h1, h2, hav⟩ := exists_avoidingPair_completeBipartiteGraph_inl hs hr j
    exact ⟨C₁.map φ.toHom, C₂.map φ.toHom, h1.map_iso φ, h2.map_iso φ, hav.map_iso φ⟩

/-- General vertex-type form of Theorem `thm:bipeven`: any complete bipartite graph
`completeBipartiteGraph V W` with finite parts of even sizes `2 * r` and `2 * s` (`r, s ≥ 2`) is
doubly Eulerian. -/
theorem isDoublyEulerian_completeBipartiteGraph {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {r s : ℕ} (hV : Fintype.card V = 2 * r)
    (hW : Fintype.card W = 2 * s) (hr : 2 ≤ r) (hs : 2 ≤ s)
    [DecidableRel (completeBipartiteGraph V W).Adj] :
    (completeBipartiteGraph V W).IsDoublyEulerian := by
  classical
  let φ := completeBipartiteGraphCongr (Fintype.equivFinOfCardEq hV)
    (Fintype.equivFinOfCardEq hW)
  exact φ.isDoublyEulerian_iff.mpr (isDoublyEulerian_completeBipartiteGraph_fin hr hs)

/-- **Negative remark on $K_{2,2s}$ (`Eulerian.tex:426`)**: for every `s ≥ 1`, `K_{2,2s}` is
Eulerian yet not doubly Eulerian, because any two Eulerian circuits starting at `.inl 0` must
simultaneously visit `.inl 1` at some interior even step. -/
theorem not_isDoublyEulerian_completeBipartiteGraph_two {s : ℕ} (hs : 1 ≤ s)
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin (2 * s))).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin (2 * s))).IsEulerianGraph ∧
      ¬ (completeBipartiteGraph (Fin 2) (Fin (2 * s))).IsDoublyEulerian := by
  have heul : (completeBipartiteGraph (Fin 2) (Fin (2 * s))).IsEulerianGraph := by
    simpa using isEulerianGraph_completeBipartiteGraph_even (r := 1) (s := s) le_rfl hs
  refine ⟨heul, fun hdoub ↦ ?_⟩
  let G := completeBipartiteGraph (Fin 2) (Fin (2 * s))
  obtain ⟨C₁, C₂, h1, h2, hav⟩ := (isDoublyEulerian_iff.mp hdoub).2 (Sum.inl (0 : Fin 2))
  have hdeg_inl : ∀ i : Fin 2, G.degree (.inl i) = 2 * s := fun i ↦ by
    have hnb : G.neighborFinset (.inl i) = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext z; rcases z with k | k <;> simp [G]
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hdeg_inr : ∀ j : Fin (2 * s), G.degree (.inr j) = 2 := fun j ↦ by
    have hnb : G.neighborFinset (.inr j) = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext z; rcases z with k | k <;> simp [G]
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcardE : G.edgeFinset.card = 4 * s := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_sum_type] at hsum
    simp [hdeg_inl, hdeg_inr] at hsum
    omega
  have hlen1 : C₁.length = 4 * s := by rw [h1.length_eq_card_edgeFinset, hcardE]
  have hlen2 : C₂.length = 4 * s := by rw [h2.length_eq_card_edgeFinset, hcardE]
  have hdeg1 : G.degree (.inl 1) = 2 * s := hdeg_inl 1
  have hcnt : ∀ (C : G.Walk (.inl 0) (.inl 0)), C.IsEulerian → C.length = 4 * s →
      ((Finset.Ico 1 (4 * s)).filter (fun i ↦ C.getVert i = .inl 1)).card = s := by
    intro C hC hlen
    have hfilt : (Finset.Ico 1 (4 * s)).filter (fun i ↦ C.getVert i = .inl 1) =
        (Finset.range C.length).filter (fun i ↦ C.getVert i = .inl 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range, hlen]
      refine ⟨fun ⟨hi, hCi⟩ ↦ ⟨hi.2, hCi⟩, fun ⟨hi, hCi⟩ ↦ ⟨⟨?_, hi⟩, hCi⟩⟩
      by_contra hi0
      have hi_eq : i = 0 := by omega
      subst hi_eq
      simp at hCi
    rw [hfilt, card_filter_range_getVert_eq_half_degree hC (.inl 1), hdeg1]
    omega
  have hcnt1 := hcnt C₁ h1 hlen1
  have hcnt2 := hcnt C₂ h2 hlen2
  have hbip := IsBipartiteWith.completeBipartiteGraph (Fin 2) (Fin (2 * s))
  let E := (Finset.Ico 1 (4 * s)).filter Even
  have hsub_even : ∀ (C : G.Walk (.inl 0) (.inl 0)), C.length = 4 * s →
      (Finset.Ico 1 (4 * s)).filter (fun i ↦ C.getVert i = .inl 1) ⊆ E := by
    intro C hlen i hi
    simp only [Finset.mem_filter, Finset.mem_Ico, E] at hi ⊢
    refine ⟨hi.1, ?_⟩
    by_contra hnot_even
    have hmem := (isBipartiteWith_getVert_even_mem hbip C ⟨0, rfl⟩ i (by omega)).2
      (Nat.not_even_iff_odd.mp hnot_even)
    rw [hi.2] at hmem
    simp at hmem
  have hdisj : Disjoint
      ((Finset.Ico 1 (4 * s)).filter (fun i ↦ C₁.getVert i = .inl 1))
      ((Finset.Ico 1 (4 * s)).filter (fun i ↦ C₂.getVert i = .inl 1)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi1 hi2
    exact (hav.2 i hi1.1.1 (by omega)).1 (hi1.2.trans hi2.2.symm)
  have hcard_E : E.card = 2 * s - 1 := by
    have hbij : Finset.card (Finset.Ico 1 (2 * s)) = E.card := by
      refine Finset.card_bij (fun k _ ↦ 2 * k) (fun k hk ↦ ?_) (fun a _ b _ h ↦ by omega)
        (fun i hi ↦ ?_)
      · simp only [Finset.mem_Ico, Finset.mem_filter, E] at hk ⊢
        exact ⟨⟨by omega, by omega⟩, even_two_mul k⟩
      · simp only [Finset.mem_filter, Finset.mem_Ico, E] at hi
        obtain ⟨k, hk⟩ := hi.2
        exact ⟨k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    rw [← hbij, Nat.card_Ico]
  have hle := Finset.card_le_card (Finset.union_subset (hsub_even C₁ hlen1) (hsub_even C₂ hlen2))
  rw [Finset.card_union_of_disjoint hdisj, hcnt1, hcnt2, hcard_E] at hle
  omega

end BipEven

/-! ### Theorem `thm:bipodd` and negative remark $K^*_{3,3} \simeq_g C_6$ -/

section BipOdd

private lemma isEulerianGraph_crownGraph_odd {r : ℕ} (hr : 1 ≤ r) :
    (crownGraph (2 * r + 1)).IsEulerianGraph := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hf_ne : ∀ {k l : ℕ} (hk : k < 2 * r + 1) (hl : l < 2 * r + 1), k ≠ l →
      (⟨k, hk⟩ : Fin (2 * r + 1)) ≠ ⟨l, hl⟩ := fun _ _ hne h ↦ hne (congrArg Fin.val h)
  have hconn : (crownGraph (2 * r + 1)).Connected := by
    have hreach0 : ∀ z : Fin 2 × Fin (2 * r + 1),
        (crownGraph (2 * r + 1)).Reachable (0, ⟨0, by omega⟩) z := by
      rintro ⟨c, i⟩
      have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
      rcases hc with rfl | rfl
      · by_cases hi : i.val = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi]
        · have hstep : ∀ j : Fin (2 * r + 1), j.val ≠ 0 → j ≠ i →
              (crownGraph (2 * r + 1)).Reachable (0, ⟨0, by omega⟩) (0, i) := by
            intro j hj0 hji
            have h1 : (crownGraph (2 * r + 1)).Adj (0, ⟨0, by omega⟩) (1, j) :=
              crownGraph_adj.mpr ⟨h01, Fin.ne_of_val_ne hj0.symm⟩
            have h2 : (crownGraph (2 * r + 1)).Adj (1, j) (0, i) :=
              crownGraph_adj.mpr ⟨h10, hji⟩
            exact h1.reachable.trans h2.reachable
          rcases eq_or_ne i.val 1 with hi1 | hi1
          · exact hstep ⟨2, by omega⟩ (by simp) (Fin.ne_of_val_ne (by simp; omega))
          · exact hstep ⟨1, by omega⟩ (by simp) (Fin.ne_of_val_ne (by simp; omega))
      · by_cases hi : i.val = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi]
          have h1 : (crownGraph (2 * r + 1)).Adj (0, ⟨0, by omega⟩) (1, ⟨1, by omega⟩) :=
            crownGraph_adj.mpr ⟨h01, hf_ne _ _ (by decide)⟩
          have h2 : (crownGraph (2 * r + 1)).Adj (1, ⟨1, by omega⟩) (0, ⟨2, by omega⟩) :=
            crownGraph_adj.mpr ⟨h10, hf_ne _ _ (by decide)⟩
          have h3 : (crownGraph (2 * r + 1)).Adj (0, ⟨2, by omega⟩) (1, ⟨0, by omega⟩) :=
            crownGraph_adj.mpr ⟨h01, hf_ne _ _ (by decide)⟩
          exact (h1.reachable.trans h2.reachable).trans h3.reachable
        · exact (crownGraph_adj.mpr ⟨h01, Fin.ne_of_val_ne (Ne.symm hi)⟩).reachable
    exact Connected.mk (fun a b ↦ (hreach0 a).symm.trans (hreach0 b))
  refine isEulerianGraph_iff.mpr ⟨hconn, fun u ↦ ?_⟩
  rw [degree_crownGraph]
  exact ⟨r, by omega⟩

private lemma crownGraph_vertex_transitive (p : ℕ) :
    ∀ u v : Fin 2 × Fin p, ∃ φ : crownGraph p ≃g crownGraph p, φ u = v := by
  intro u v
  let σ : Fin 2 × Fin p ≃ Fin 2 × Fin p :=
    Equiv.prodCongr (Equiv.swap u.1 v.1) (Equiv.swap u.2 v.2)
  refine ⟨⟨σ, fun {a b} ↦ ?_⟩, ?_⟩
  · simp [σ, (Equiv.swap u.1 v.1).injective.eq_iff, (Equiv.swap u.2 v.2).injective.eq_iff]
  · simp [σ, Prod.ext_iff]

/-- **Theorem `thm:bipodd` (`Eulerian.tex:428-433`)**: for every `r ≥ 2`, the bipartite crown graph
$K^*_{2r+1,2r+1}$ (`SimpleGraph.crownGraph (2 * r + 1)`) is doubly Eulerian. -/
theorem isDoublyEulerian_crownGraph_odd {r : ℕ} (hr : 2 ≤ r) :
    (crownGraph (2 * r + 1)).IsDoublyEulerian := by
  have h5 : 5 ≤ 2 * r + 1 := by omega
  let G := crownGraph (2 * r + 1)
  have hbip : G.IsBipartite := ⟨fun x ↦ x.1, fun hadj ↦ (crownGraph_adj.mp hadj).1⟩
  have heul : G.IsEulerianGraph := isEulerianGraph_crownGraph_odd (by omega)
  let v : Fin 2 × Fin (2 * r + 1) := (0, ⟨0, by omega⟩)
  let t : Fin 2 × Fin (2 * r + 1) := (0, ⟨1, by omega⟩)
  let u : Fin 2 × Fin (2 * r + 1) := (0, ⟨2, by omega⟩)
  let w : Fin 2 × Fin (2 * r + 1) := (1, ⟨3, by omega⟩)
  let x : Fin 2 × Fin (2 * r + 1) := (1, ⟨4, by omega⟩)
  let K : Set (Sym2 (Fin 2 × Fin (2 * r + 1))) :=
    {s(t, w), s(t, x), s(u, w), s(u, x), s(v, w), s(v, x)}
  let G' := G.deleteEdges K
  let b₀ : Fin 2 × Fin (2 * r + 1) := (1, ⟨0, by omega⟩)
  let b₁ : Fin 2 × Fin (2 * r + 1) := (1, ⟨1, by omega⟩)
  let a₃ : Fin 2 × Fin (2 * r + 1) := (0, ⟨3, by omega⟩)
  let a₄ : Fin 2 × Fin (2 * r + 1) := (0, ⟨4, by omega⟩)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hf_ne : ∀ {k l : ℕ} (hk : k < 2 * r + 1) (hl : l < 2 * r + 1), k ≠ l →
      (⟨k, hk⟩ : Fin (2 * r + 1)) ≠ ⟨l, hl⟩ := fun _ _ hne h ↦ hne (congrArg Fin.val h)
  have hp1_ne : ∀ {c₁ c₂ : Fin 2} {i₁ i₂ : Fin (2 * r + 1)},
      c₁ ≠ c₂ → (c₁, i₁) ≠ (c₂, i₂) := fun hc h ↦ hc (congrArg Prod.fst h)
  have hp2_ne : ∀ {c : Fin 2} {k l : ℕ} (hk : k < 2 * r + 1) (hl : l < 2 * r + 1),
      k ≠ l → (c, (⟨k, hk⟩ : Fin (2 * r + 1))) ≠ (c, ⟨l, hl⟩) :=
    fun _ _ hne h ↦ hne (congrArg (Fin.val ∘ Prod.snd) h)
  have hG'_adj : ∀ p q : Fin 2 × Fin (2 * r + 1),
      p.1 ≠ q.1 → p.2 ≠ q.2 → (p ≠ t ∧ p ≠ u ∧ p ≠ v ∨ q ≠ w ∧ q ≠ x) →
      (q ≠ t ∧ q ≠ u ∧ q ≠ v ∨ p ≠ w ∧ p ≠ x) → G'.Adj p q := by
    intro p q h1 h2 hpq hqp
    rw [deleteEdges_adj]
    refine ⟨⟨h1, h2⟩, ?_⟩
    simp only [K, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    all_goals simp_all
  have ha3_b0 : G'.Adj a₃ b₀ :=
    hG'_adj a₃ b₀ h01 (hf_ne _ _ (by decide))
      (.inl ⟨hp2_ne _ _ (by decide), hp2_ne _ _ (by decide), hp2_ne _ _ (by decide)⟩)
      (.inl ⟨hp1_ne h10, hp1_ne h10, hp1_ne h10⟩)
  have ha4_b0 : G'.Adj a₄ b₀ :=
    hG'_adj a₄ b₀ h01 (hf_ne _ _ (by decide))
      (.inl ⟨hp2_ne _ _ (by decide), hp2_ne _ _ (by decide), hp2_ne _ _ (by decide)⟩)
      (.inl ⟨hp1_ne h10, hp1_ne h10, hp1_ne h10⟩)
  have hreach_b0 : ∀ z : Fin 2 × Fin (2 * r + 1), G'.Reachable z b₀ := by
    rintro ⟨c, i⟩
    have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    rcases hc with rfl | rfl
    · by_cases hi : i.val = 0
      · rw [show (0, i) = v from Prod.ext rfl (Fin.ext hi)]
        have hvb1 : G'.Adj v b₁ :=
          hG'_adj v b₁ h01 (hf_ne _ _ (by decide))
            (.inr ⟨hp2_ne _ _ (by decide), hp2_ne _ _ (by decide)⟩)
            (.inl ⟨hp1_ne h10, hp1_ne h10, hp1_ne h10⟩)
        have hb1a3 : G'.Adj b₁ a₃ :=
          hG'_adj b₁ a₃ h10 (hf_ne _ _ (by decide))
            (.inl ⟨hp1_ne h10, hp1_ne h10, hp1_ne h10⟩)
            (.inr ⟨hp2_ne _ _ (by decide), hp2_ne _ _ (by decide)⟩)
        exact (hvb1.reachable.trans hb1a3.reachable).trans ha3_b0.reachable
      · exact (hG'_adj (0, i) b₀ h01 (Fin.ne_of_val_ne hi)
          (.inr ⟨hp2_ne _ _ (by decide), hp2_ne _ _ (by decide)⟩)
          (.inl ⟨hp1_ne h10, hp1_ne h10, hp1_ne h10⟩)).reachable
    · by_cases hi3 : i.val = 3
      · rw [show (1, i) = w from Prod.ext rfl (Fin.ext hi3)]
        have hwa4 : G'.Adj w a₄ :=
          hG'_adj w a₄ h10 (hf_ne _ _ (by decide))
            (.inl ⟨hp1_ne h10, hp1_ne h10, hp1_ne h10⟩)
            (.inl ⟨hp2_ne _ _ (by decide), hp2_ne _ _ (by decide), hp2_ne _ _ (by decide)⟩)
        exact hwa4.reachable.trans ha4_b0.reachable
      · have hja3 : G'.Adj (1, i) a₃ :=
          hG'_adj (1, i) a₃ h10 (Fin.ne_of_val_ne hi3)
            (.inl ⟨hp1_ne h10, hp1_ne h10, hp1_ne h10⟩)
            (.inl ⟨hp2_ne _ _ (by decide), hp2_ne _ _ (by decide), hp2_ne _ _ (by decide)⟩)
        exact hja3.reachable.trans ha3_b0.reachable
  have hconn : G'.Connected := Connected.mk (fun p q ↦ (hreach_b0 p).trans (hreach_b0 q).symm)
  obtain ⟨C₁, C₂, h1, h2, hav⟩ := exists_avoidingPair_of_k32 hbip heul
    (hp2_ne _ _ (by decide)) (hp2_ne _ _ (by decide)) (hp2_ne _ _ (by decide))
    (hp2_ne _ _ (by decide))
    (crownGraph_adj.mpr ⟨h01, hf_ne _ _ (by decide)⟩)
    (crownGraph_adj.mpr ⟨h01, hf_ne _ _ (by decide)⟩)
    (crownGraph_adj.mpr ⟨h01, hf_ne _ _ (by decide)⟩)
    (crownGraph_adj.mpr ⟨h01, hf_ne _ _ (by decide)⟩)
    (crownGraph_adj.mpr ⟨h01, hf_ne _ _ (by decide)⟩)
    (crownGraph_adj.mpr ⟨h01, hf_ne _ _ (by decide)⟩) hconn
  refine isDoublyEulerian_iff.mpr ⟨heul, fun z ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := crownGraph_vertex_transitive (2 * r + 1) v z
  subst hφ
  exact ⟨C₁.map φ.toHom, C₂.map φ.toHom, h1.map_iso φ, h2.map_iso φ, hav.map_iso φ⟩

/-- Isomorphism $K^*_{3,3} \simeq_g C_6$ (`Eulerian.tex:435`). -/
theorem crownGraph_three_iso_cycleGraph_six : Nonempty (crownGraph 3 ≃g cycleGraph 6) := by
  let f : Fin 6 → Fin 2 × Fin 3 := fun k ↦ (⟨k.val % 2, by omega⟩, ⟨k.val % 3, by omega⟩)
  let g : Fin 2 × Fin 3 → Fin 6 := fun p ↦
    if p.1 = 0 then
      if p.2 = 0 then 0 else if p.2 = 1 then 4 else 2
    else
      if p.2 = 0 then 3 else if p.2 = 1 then 1 else 5
  have hfg : ∀ p, f (g p) = p := by decide
  have hgf : ∀ k, g (f k) = k := by decide
  have hadj : ∀ k₁ k₂ : Fin 6, (crownGraph 3).Adj (f k₁) (f k₂) ↔ (cycleGraph 6).Adj k₁ k₂ := by
    decide
  exact ⟨(⟨⟨f, g, hgf, hfg⟩, fun {a b} ↦ hadj a b⟩ : cycleGraph 6 ≃g crownGraph 3).symm⟩

/-- **Negative remark on $K^*_{3,3}$ (`Eulerian.tex:435`)**: `crownGraph 3` is Eulerian (isomorphic
to $C_6$) yet not doubly Eulerian. -/
theorem not_isDoublyEulerian_crownGraph_three :
    (crownGraph 3).IsEulerianGraph ∧ ¬ (crownGraph 3).IsDoublyEulerian := by
  have heul : (crownGraph 3).IsEulerianGraph := isEulerianGraph_crownGraph_odd (r := 1) le_rfl
  refine ⟨heul, fun hdoub ↦ ?_⟩
  obtain ⟨φ⟩ := crownGraph_three_iso_cycleGraph_six
  have hC6 := φ.isDoublyEulerian_iff.mp hdoub
  obtain ⟨C₁, C₂, h1, h2, hav⟩ := (isDoublyEulerian_iff.mp hC6).2 (0 : Fin 6)
  have hlen1 : C₁.length = 6 := by rw [h1.length_eq_card_edgeFinset]; decide
  have step_det : ∀ (C : (cycleGraph 6).Walk 0 0) (hC : C.IsEulerian),
      (C.getVert 1 = 1 ∧ C.getVert 2 = 2 ∧ C.getVert 3 = 3) ∨
      (C.getVert 1 = 5 ∧ C.getVert 2 = 4 ∧ C.getVert 3 = 3) := by
    intro C hC
    have hlen : C.length = 6 := by rw [hC.length_eq_card_edgeFinset]; decide
    have ha01 : (cycleGraph 6).Adj 0 (C.getVert 1) := by
      simpa using C.adj_getVert_succ (i := 0) (by omega)
    have ha12 : (cycleGraph 6).Adj (C.getVert 1) (C.getVert 2) :=
      C.adj_getVert_succ (i := 1) (by omega)
    have ha23 : (cycleGraph 6).Adj (C.getVert 2) (C.getVert 3) :=
      C.adj_getVert_succ (i := 2) (by omega)
    have hne2 : C.getVert 2 ≠ 0 := by
      simpa using walk_isTrail_getVert_add_two_ne hC.isTrail (j := 0) (by omega)
    have hne3 : C.getVert 3 ≠ C.getVert 1 :=
      walk_isTrail_getVert_add_two_ne hC.isTrail (j := 1) (by omega)
    have hfin : ∀ a b c : Fin 6,
        (cycleGraph 6).Adj 0 a → (cycleGraph 6).Adj a b → (cycleGraph 6).Adj b c →
        b ≠ 0 → c ≠ a → (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 5 ∧ b = 4 ∧ c = 3) := by
      decide
    exact hfin (C.getVert 1) (C.getVert 2) (C.getVert 3) ha01 ha12 ha23 hne2 hne3
  have h3_1 : C₁.getVert 3 = 3 := by rcases step_det C₁ h1 with h | h <;> exact h.2.2
  have h3_2 : C₂.getVert 3 = 3 := by rcases step_det C₂ h2 with h | h <;> exact h.2.2
  exact (hav.2 3 (by decide) (by omega)).1 (h3_1.trans h3_2.symm)

end BipOdd

end Papers.arxiv_2304_11021
