module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaser Alizadeh, Sandi Klavžar, Zohre
   Molaee, "Generalized stepwise transmission irregular graphs", arXiv:2306.05699,
   https://arxiv.org/abs/2306.05699. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_05699.Properties
public import Mathlib.Combinatorics.SimpleGraph.Diam

import TauCeti.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic.FinCases

/-!
# Diameter Bounds and Extremal Characterization for $k$-STI Graphs

This module formalizes the sharp diameter bounds and left-equality characterization for
$k$-stepwise transmission irregular ($k$-STI) graphs of order $n \ge 5$ from Section 2 of
`arXiv:2306.05699` under standard Lean axioms:

$$2 \le \mathrm{diam}(G) \le \frac{n + k}{2} - 1,$$

with $\mathrm{diam}(G) = 2$ if and only if $G \cong K_{(n + k)/2, (n - k)/2}$.

## Main declarations

* `Papers.arxiv_2306_05699.IsKSTI.two_le_diam_of_five_le_card`: lower bound
  $2 \le \mathrm{diam}(G)$ for $k$-STI graphs of order $n \ge 5$.
* `Papers.arxiv_2306_05699.IsKSTI.diam_le_of_five_le_card`: upper bound
  $\mathrm{diam}(G) \le (n + k) / 2 - 1$ for $k$-STI graphs of order $n \ge 5$.
* `Papers.arxiv_2306_05699.IsKSTI.diam_eq_two_iff`: characterization $\mathrm{diam}(G) = 2$
  if and only if $G \cong K_{(n + k)/2, (n - k)/2}$.
* `Papers.arxiv_2306_05699.diameter_bounds_and_eq`: bundled statement combining the lower
  bound, upper bound, and equality characterization.

## Source correspondence

* Section 2 (`arXiv:2306.05699`, lines 231–245): Theorem 2.4. (The sporadic
  $k = 3$ upper-bound witness $2C_4(0)$ of order $7$ and diameter $4$ noted after the proof is
  formalized in `Papers.arxiv_2306_05699.GluedFamilies`.)

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Theorem 2.1(i)).
-/

public section

namespace Papers.arxiv_2306_05699

open SimpleGraph Finset

section Helpers

private lemma dist_eq_one_of_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) : G.dist u v = 1 :=
  G.dist_eq_one_iff_adj.mpr hadj

private lemma exists_adj_of_connected_nontrivial {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) [Nontrivial V] : ∃ u v : V, G.Adj u v := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hadj _ => exact ⟨u, w, hadj⟩

private lemma not_adj_of_isBipartite_of_adj_adj {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) : ¬ G.Adj u w := by
  obtain ⟨c⟩ := hbip
  intro huw
  have := c.valid huv
  have := c.valid hvw
  have := c.valid huw
  omega

private lemma exists_neighbor_ne {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v u : V} (hdeg : 2 ≤ G.degree v) (hadj : G.Adj v u) :
    ∃ w : V, G.Adj v w ∧ w ≠ u := by
  classical
  have hu : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj
  have hcard : 1 ≤ (G.neighborFinset v \ {u}).card := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hu),
      Finset.card_singleton, G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
  rw [Finset.mem_sdiff, Finset.mem_singleton, G.mem_neighborFinset] at hw
  exact ⟨w, hw⟩

private lemma closerSet_eq_singleton_of_adj_unique {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {v u : V} (hadj : G.Adj v u) (huniq : ∀ z : V, G.Adj v z → z = u) :
    G.closerSet v u = {v} := by
  ext z
  rw [hconn.mem_closerSet_iff, Set.mem_singleton_iff]
  constructor
  · intro hlt
    by_contra hne
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v z
    cases p with
    | nil => exact hne rfl
    | @cons _ w _ hvw q =>
      have hw : w = u := huniq w hvw
      have hdist_vz : G.dist v z = q.length + 1 := by rw [← hp, Walk.length_cons]
      have hdist_uz : G.dist u z ≤ q.length := hw ▸ G.dist_le q
      have : G.dist z v = G.dist v z := G.dist_comm
      have : G.dist z u = G.dist u z := G.dist_comm
      omega
  · rintro rfl
    rw [G.dist_self, dist_eq_one_of_adj hadj]
    omega

private lemma closerSet_eq_singleton_of_degree_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {v : V}
    (hdeg : G.degree v = 1) : ∃ u : V, G.Adj v u ∧ G.closerSet v u = {v} := by
  rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg
  obtain ⟨u, hu⟩ := hdeg
  have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp (by rw [hu]; simp)
  have huniq : ∀ z : V, G.Adj v z → z = u := fun z hzv ↦ by
    have hz : z ∈ G.neighborFinset v := (G.mem_neighborFinset v z).mpr hzv
    rw [hu, Finset.mem_singleton] at hz
    exact hz
  exact ⟨u, hadj, closerSet_eq_singleton_of_adj_unique hconn hadj huniq⟩

private lemma closerSet_sum_and_dist {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSTI G k) {u v : V} (hadj : G.Adj u v) :
    (G.closerSet u v).ncard + (G.closerSet v u).ncard = Fintype.card V ∧
      ((G.closerSet u v).ncard - (G.closerSet v u).ncard) +
        ((G.closerSet v u).ncard - (G.closerSet u v).ncard) = k := by
  refine ⟨Connected.ncard_closerSet_add_ncard_closerSet_eq_of_isBipartite_of_adj
    hG.connected hG.isBipartite hadj, ?_⟩
  have himb := entringer_transmissionImbalance hG.connected hG.isBipartite hadj
  rw [hG.imbalance_eq hadj, Nat.dist] at himb
  exact himb.symm

private lemma mem_closerSet_or_mem_closerSet_of_adj {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite) {u v : V} (hadj : G.Adj u v) (x : V) :
    x ∈ G.closerSet u v ∨ x ∈ G.closerSet v u := by
  have huniv : x ∈ G.closerSet u v ∪ G.closerSet v u ∪ G.equidistantSet u v := by
    rw [G.closerSet_union_closerSet_union_equidistantSet u v]
    exact Set.mem_univ x
  rw [hconn.equidistantSet_eq_empty_of_isBipartite_of_adj hbip hadj, Set.union_empty] at huniv
  exact huniv

private lemma ncard_setOf_mem_list {V : Type*} [Finite V] :
    ∀ {l : List V}, l.Nodup → {x : V | x ∈ l}.ncard = l.length
  | [], _ => by simp
  | a :: t, hl => by
    rw [List.nodup_cons] at hl
    have hset : {x : V | x ∈ a :: t} = insert a {x : V | x ∈ t} := by
      ext x
      simp
    rw [hset, Set.ncard_insert_of_notMem hl.1 (Set.toFinite _),
      ncard_setOf_mem_list hl.2, List.length_cons]

private lemma dist_eq_length_of_append {V : Type*} {G : SimpleGraph V} {u x w : V}
    (hconn : G.Connected) {p : G.Walk u w} (hp : p.length = G.dist u w)
    {p₁ : G.Walk u x} {p₂ : G.Walk x w} (happ : p = p₁.append p₂) :
    G.dist u x = p₁.length ∧ G.dist x w = p₂.length := by
  have hlen : p.length = p₁.length + p₂.length := by rw [happ, Walk.length_append]
  have h1 : G.dist u x ≤ p₁.length := G.dist_le p₁
  have h2 : G.dist x w ≤ p₂.length := G.dist_le p₂
  have htri : G.dist u w ≤ G.dist u x + G.dist x w := hconn.dist_triangle
  omega

private lemma mem_closerSet_of_mem_tail_shortest_cons {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {v v' w : V} (hvv' : G.Adj v v') (q : G.Walk v' w)
    (hp : (Walk.cons hvv' q).length = G.dist v w) {x : V} (hx : x ∈ q.support) :
    x ∈ G.closerSet v' v := by
  obtain ⟨q₁, q₂, hq⟩ := Walk.mem_support_iff_exists_append.mp hx
  have happ : Walk.cons hvv' q = (Walk.cons hvv' q₁).append q₂ := by
    rw [hq, Walk.cons_append]
  obtain ⟨hdvx, _⟩ := dist_eq_length_of_append hconn hp happ
  have hdv'x : G.dist v' x ≤ q₁.length := G.dist_le q₁
  rw [hconn.mem_closerSet_iff, G.dist_comm (u := x) (v := v'), G.dist_comm (u := x) (v := v),
    hdvx, Walk.length_cons]
  omega

private lemma diam_le_of_closerSet_ge_succ {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSTI G k) {u₁ u₂ : V} (hadj : G.Adj u₁ u₂)
    (hcard : G.diam + 1 ≤ (G.closerSet u₁ u₂).ncard) :
    G.diam ≤ (Fintype.card V + k) / 2 - 1 := by
  obtain ⟨hsum, himb⟩ := closerSet_sum_and_dist hG hadj
  omega

private lemma diam_le_of_both_closerSet_ge {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSTI G k) {u₁ u₂ : V} (hadj : G.Adj u₁ u₂)
    (h1 : G.diam ≤ (G.closerSet u₁ u₂).ncard) (h2 : G.diam ≤ (G.closerSet u₂ u₁).ncard) :
    G.diam ≤ (Fintype.card V + k) / 2 - 1 := by
  have hk1 : 1 ≤ k := hG.one_le
  obtain ⟨hsum, himb⟩ := closerSet_sum_and_dist hG hadj
  omega

private lemma diam_add_two_le_card_of_three_le_diam {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hG : IsKSTI G k) (hn : 5 ≤ Fintype.card V) :
    G.diam + 2 ≤ Fintype.card V := by
  have : Nonempty V := hG.connected.nonempty
  obtain ⟨v, w, hvw⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp_path, hp_len⟩ := hG.connected.exists_path_of_dist v w
  rw [hvw] at hp_len
  have hnodup : p.support.Nodup := hp_path.support_nodup
  have hsup_len : p.support.length = G.diam + 1 := by rw [Walk.length_support, hp_len]
  have hle_card : G.diam + 1 ≤ Fintype.card V := by
    have hsub : {x : V | x ∈ p.support}.ncard ≤ Fintype.card V := by
      calc {x : V | x ∈ p.support}.ncard ≤ (Set.univ : Set V).ncard :=
            Set.ncard_le_ncard (Set.subset_univ _)
        _ = Fintype.card V := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    rw [ncard_setOf_mem_list hnodup, hsup_len] at hsub
    exact hsub
  by_contra hnot
  have hcard_eq : Fintype.card V = G.diam + 1 := by omega
  have hd4 : 4 ≤ G.diam := by omega
  cases p with
  | nil => simp at hp_len; omega
  | @cons _ v₁ _ h01 p₁ =>
    cases p₁ with
    | nil => simp at hp_len; omega
    | @cons _ v₂ _ h12 q =>
      have hp_short : (Walk.cons h01 (Walk.cons h12 q)).length = G.dist v w :=
        hp_len.trans hvw.symm
      have hnodup' : (v :: v₁ :: q.support).Nodup := by
        simpa only [Walk.support_cons] using hnodup
      rw [List.nodup_cons, List.mem_cons, not_or, List.nodup_cons] at hnodup'
      obtain ⟨⟨hv_ne_v₁, hv_not_q⟩, hv₁_not_q, hq_nodup⟩ := hnodup'
      have hq_len : q.length + 2 = G.diam := by
        simpa only [Walk.length_cons] using hp_len
      have hsub1 : {x : V | x ∈ (Walk.cons h12 q).support} ⊆ G.closerSet v₁ v :=
        fun x hx ↦
          mem_closerSet_of_mem_tail_shortest_cons hG.connected h01 (Walk.cons h12 q) hp_short hx
      have hnodup1 : (Walk.cons h12 q).support.Nodup := by
        rw [Walk.support_cons]
        exact List.nodup_cons.mpr ⟨hv₁_not_q, hq_nodup⟩
      have hcard1_ge : G.diam ≤ (G.closerSet v₁ v).ncard := by
        calc G.diam = (Walk.cons h12 q).support.length := by
              rw [Walk.length_support, Walk.length_cons]; omega
          _ = {x : V | x ∈ (Walk.cons h12 q).support}.ncard :=
              (ncard_setOf_mem_list hnodup1).symm
          _ ≤ (G.closerSet v₁ v).ncard := Set.ncard_le_ncard hsub1
      have hcard0_ge : 1 ≤ (G.closerSet v v₁).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, self_mem_closerSet_of_ne h01.ne⟩
      obtain ⟨hsum01, himb01⟩ := closerSet_sum_and_dist hG h01
      have hk_eq1 : k = G.diam - 1 := by omega
      have hsub2 : {x : V | x ∈ q.support} ⊆ G.closerSet v₂ v₁ := by
        intro x hx
        obtain ⟨q₁, q₂, hq_app⟩ := Walk.mem_support_iff_exists_append.mp hx
        have happ : Walk.cons h01 (Walk.cons h12 q) =
            (Walk.cons h01 (Walk.cons h12 q₁)).append q₂ := by
          rw [hq_app, Walk.cons_append, Walk.cons_append]
        obtain ⟨hdvx, _⟩ := dist_eq_length_of_append hG.connected hp_short happ
        have hdv₂x : G.dist v₂ x ≤ q₁.length := G.dist_le q₁
        have htri : G.dist v x ≤ G.dist v v₁ + G.dist v₁ x := hG.connected.dist_triangle
        rw [dist_eq_one_of_adj h01, hdvx, Walk.length_cons, Walk.length_cons] at htri
        rw [hG.connected.mem_closerSet_iff, G.dist_comm (u := x) (v := v₂),
          G.dist_comm (u := x) (v := v₁)]
        omega
      have hcard2_ge : G.diam - 1 ≤ (G.closerSet v₂ v₁).ncard := by
        calc G.diam - 1 = q.support.length := by rw [Walk.length_support]; omega
          _ = {x : V | x ∈ q.support}.ncard := (ncard_setOf_mem_list hq_nodup).symm
          _ ≤ (G.closerSet v₂ v₁).ncard := Set.ncard_le_ncard hsub2
      have hv_closer : v ∈ G.closerSet v₁ v₂ := by
        rw [hG.connected.mem_closerSet_iff, dist_eq_one_of_adj h01]
        have hv_ne_v₂ : v ≠ v₂ := fun heq ↦ hv_not_q (heq ▸ Walk.start_mem_support q)
        exact hG.connected.one_lt_dist_of_ne_of_not_adj hv_ne_v₂
          (not_adj_of_isBipartite_of_adj_adj hG.isBipartite h01 h12)
      have hv₁_closer : v₁ ∈ G.closerSet v₁ v₂ := self_mem_closerSet_of_ne h12.ne
      have hpair_sub : ({v, v₁} : Set V) ⊆ G.closerSet v₁ v₂ := by
        intro x hx
        rcases hx with rfl | rfl <;> assumption
      have hcard12_ge : 2 ≤ (G.closerSet v₁ v₂).ncard :=
        (Set.ncard_pair hv_ne_v₁).symm.trans_le (Set.ncard_le_ncard hpair_sub)
      obtain ⟨hsum12, himb12⟩ := closerSet_sum_and_dist hG h12
      omega

private lemma diam_completeBipartiteGraph {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    (completeBipartiteGraph (Fin a) (Fin b)).diam = 2 := by
  let H := completeBipartiteGraph (Fin a) (Fin b)
  let a₀ : Fin a := ⟨0, by omega⟩
  let a₁ : Fin a := ⟨1, by omega⟩
  let b₀ : Fin b := ⟨0, by omega⟩
  have : Nonempty (Fin a) := ⟨a₀⟩
  have : Nonempty (Fin b) := ⟨b₀⟩
  have hconn : H.Connected := connected_completeBipartiteGraph
  have hed : H.ediam ≠ ⊤ := H.connected_iff_ediam_ne_top.mp hconn
  have hge : 2 ≤ H.diam := by
    have hne : (Sum.inl a₀ : Fin a ⊕ Fin b) ≠ Sum.inl a₁ := by
      intro h
      have hv : a₀.val = a₁.val := congrArg Fin.val (Sum.inl.inj h)
      simp [a₀, a₁] at hv
    have hnadj : ¬ H.Adj (.inl a₀) (.inl a₁) := by simp [H]
    have hlt : 1 < H.dist (.inl a₀) (.inl a₁) := hconn.one_lt_dist_of_ne_of_not_adj hne hnadj
    exact le_trans hlt (H.dist_le_diam hed)
  have hle : H.diam ≤ 2 := by
    obtain ⟨x, y, hxy⟩ := H.exists_dist_eq_diam
    rw [← hxy]
    rcases x with i | j <;> rcases y with i' | j'
    · have hadj1 : H.Adj (.inl i) (.inr b₀) := by simp [H]
      have hadj2 : H.Adj (.inr b₀) (.inl i') := by simp [H]
      exact (H.dist_le (Walk.cons hadj1 (Walk.cons hadj2 .nil))).trans (by simp)
    · have hadj : H.Adj (.inl i) (.inr j') := by simp [H]
      exact (H.dist_le hadj.toWalk).trans (by simp)
    · have hadj : H.Adj (.inr j) (.inl i') := by simp [H]
      exact (H.dist_le hadj.toWalk).trans (by simp)
    · have hadj1 : H.Adj (.inr j) (.inl a₀) := by simp [H]
      have hadj2 : H.Adj (.inl a₀) (.inr j') := by simp [H]
      exact (H.dist_le (Walk.cons hadj1 (Walk.cons hadj2 .nil))).trans (by simp)
  change H.diam = 2
  omega

private lemma iso_diam_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (e : G ≃g H) :
    G.diam = H.diam := by
  have : Nonempty V := hG.nonempty
  have : Nonempty W := ⟨e Classical.ofNonempty⟩
  have hH : H.Connected := e.connected_iff.mp hG
  have hedG : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hG
  have hedH : H.ediam ≠ ⊤ := H.connected_iff_ediam_ne_top.mp hH
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨x, y, hxy⟩ := H.exists_dist_eq_diam
  have h1 : G.diam ≤ H.diam := by
    rw [← huv, ← e.dist_eq u v]
    exact H.dist_le_diam hedH
  have h2 : H.diam ≤ G.diam := by
    rw [← hxy, ← e.symm.dist_eq x y]
    exact G.dist_le_diam hedG
  omega

private def completeBipartiteGraphIso {α₁ β₁ α₂ β₂ : Type*}
    (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂) :
    completeBipartiteGraph α₁ β₁ ≃g completeBipartiteGraph α₂ β₂ where
  toEquiv := Equiv.sumCongr e₁ e₂
  map_rel_iff' {a b} := by rcases a with a₁ | b₁ <;> rcases b with a₂ | b₂ <;> simp

private def completeBipartiteGraphSwapIso (α β : Type*) :
    completeBipartiteGraph α β ≃g completeBipartiteGraph β α where
  toEquiv := Equiv.sumComm α β
  map_rel_iff' {a b} := by rcases a with a | a <;> rcases b with b | b <;> simp

end Helpers

/-! ### Diameter Bounds and Equality Characterization -/

section Diameter

/-- Every $k$-STI graph of order at least $5$ has diameter at least $2$. -/
theorem IsKSTI.two_le_diam_of_five_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSTI G k) (hn : 5 ≤ Fintype.card V) : 2 ≤ G.diam := by
  have : Nontrivial V := hG.nontrivial
  have hd0 : G.diam ≠ 0 := G.connected_iff_diam_ne_zero.mp hG.connected
  have hd1 : G.diam ≠ 1 := by
    intro h1
    have htop : G = ⊤ := G.diam_eq_one.mp h1
    obtain ⟨c⟩ := hG.isBipartite
    have hinj : Function.Injective c := by
      intro x y hxy
      by_contra hne
      exact c.valid (by rw [htop]; exact hne) hxy
    have hle := Fintype.card_le_of_injective c hinj
    simp only [Fintype.card_fin] at hle
    omega
  omega

/-- Every $k$-STI graph `G` of order $n \ge 5$ satisfies
$\mathrm{diam}(G) \le (n + k) / 2 - 1$. -/
theorem IsKSTI.diam_le_of_five_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSTI G k) (hn : 5 ≤ Fintype.card V) : G.diam ≤ (Fintype.card V + k) / 2 - 1 := by
  classical
  have : Nontrivial V := hG.nontrivial
  have hk1 : 1 ≤ k := hG.one_le
  by_cases hd_small : G.diam ≤ 2
  · omega
  have hd3 : 3 ≤ G.diam := by omega
  have hd_add2 : G.diam + 2 ≤ Fintype.card V := diam_add_two_le_card_of_three_le_diam hG hn
  have : Nonempty V := hG.connected.nonempty
  have hed : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hG.connected
  obtain ⟨v, w, hvw⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp_path, hp_len⟩ := hG.connected.exists_path_of_dist v w
  rw [hvw] at hp_len
  have hp_short : p.length = G.dist v w := hp_len.trans hvw.symm
  cases hpeq : p with
  | nil => rw [hpeq] at hp_len; simp at hp_len; omega
  | @cons _ v' _ hvv' p_tail =>
    have hp_short' : (Walk.cons hvv' p_tail).length = G.dist v w := hpeq ▸ hp_short
    have hnodup_p : (v :: p_tail.support).Nodup := by
      have := hp_path.support_nodup
      rwa [hpeq, Walk.support_cons] at this
    rw [List.nodup_cons] at hnodup_p
    obtain ⟨hv_not_tail, htail_nodup⟩ := hnodup_p
    have htail_len : p_tail.length + 1 = G.diam := by
      have := congrArg Walk.length hpeq
      rw [Walk.length_cons] at this
      omega
    have hsub_v'v : {x : V | x ∈ p_tail.support} ⊆ G.closerSet v' v :=
      fun x hx ↦ mem_closerSet_of_mem_tail_shortest_cons hG.connected hvv' p_tail hp_short' hx
    have hcard_v'v : G.diam ≤ (G.closerSet v' v).ncard := by
      calc G.diam = p_tail.support.length := by rw [Walk.length_support]; omega
        _ = {x : V | x ∈ p_tail.support}.ncard := (ncard_setOf_mem_list htail_nodup).symm
        _ ≤ (G.closerSet v' v).ncard := Set.ncard_le_ncard hsub_v'v
    by_cases hdeg_v : G.degree v = 1
    · obtain ⟨u, huv_adj, hcloser_vu⟩ :=
        closerSet_eq_singleton_of_degree_eq_one hG.connected hdeg_v
      obtain ⟨hsum_vu, _⟩ := closerSet_sum_and_dist hG huv_adj
      rw [hcloser_vu, Set.ncard_singleton] at hsum_vu
      exact diam_le_of_closerSet_ge_succ hG huv_adj.symm (by omega)
    by_cases hdeg_w : G.degree w = 1
    · obtain ⟨u, hwu_adj, hcloser_wu⟩ :=
        closerSet_eq_singleton_of_degree_eq_one hG.connected hdeg_w
      obtain ⟨hsum_wu, _⟩ := closerSet_sum_and_dist hG hwu_adj
      rw [hcloser_wu, Set.ncard_singleton] at hsum_wu
      exact diam_le_of_closerSet_ge_succ hG hwu_adj.symm (by omega)
    have hdeg_v2 : 2 ≤ G.degree v := by
      have hpos : 0 < G.degree v :=
        lt_of_lt_of_le hG.connected.preconnected.minDegree_pos_of_nontrivial
          (G.minDegree_le_degree v)
      omega
    have hdeg_w2 : 2 ≤ G.degree w := by
      have hpos : 0 < G.degree w :=
        lt_of_lt_of_le hG.connected.preconnected.minDegree_pos_of_nontrivial
          (G.minDegree_le_degree w)
      omega
    cases hrev_eq : p.reverse with
    | nil =>
      have := congrArg Walk.length hrev_eq
      rw [Walk.length_reverse, Walk.length_nil] at this
      omega
    | @cons _ w' _ hww' p_rev_tail =>
      obtain ⟨w'', hww'', hw_ne⟩ := exists_neighbor_ne hdeg_w2 hww'
      have hw''_not_p : w'' ∉ p.support := by
        intro hw''_mem
        obtain ⟨p₁, p₂, happ⟩ := Walk.mem_support_iff_exists_append.mp hw''_mem
        cases p₂ with
        | nil => exact hww''.ne rfl
        | @cons _ z _ hw''z p₃ =>
          cases p₃ with
          | nil =>
            have hrev' : p.reverse = Walk.cons hw''z.symm p₁.reverse := by
              rw [happ]
              simp
            rw [hrev_eq] at hrev'
            injection hrev' with _ hw_eq
            exact hw_ne hw_eq.symm
          | @cons _ z' _ hzz' p₄ =>
            have hp₁_le : p₁.length + 2 ≤ G.diam := by
              have hlen := congrArg Walk.length happ
              rw [Walk.length_append, Walk.length_cons, Walk.length_cons] at hlen
              omega
            have hdist1 : G.dist v w'' ≤ p₁.length := G.dist_le p₁
            have htri : G.dist v w ≤ G.dist v w'' + G.dist w'' w := hG.connected.dist_triangle
            rw [dist_eq_one_of_adj hww''.symm, hvw] at htri
            omega
      rcases mem_closerSet_or_mem_closerSet_of_adj hG.connected hG.isBipartite hvv'.symm w''
        with hw''_v'v | hw''_vv'
      · have hw''_not_tail : w'' ∉ p_tail.support := by
          intro hmem
          apply hw''_not_p
          rw [hpeq, Walk.support_cons]
          exact List.mem_cons_of_mem v hmem
        have hsub_ins : insert w'' {x : V | x ∈ p_tail.support} ⊆ G.closerSet v' v := by
          intro x hx
          rcases hx with rfl | hx
          · exact hw''_v'v
          · exact hsub_v'v hx
        have hcard_ins : G.diam + 1 ≤ (G.closerSet v' v).ncard := by
          calc G.diam + 1 = {x : V | x ∈ p_tail.support}.ncard + 1 := by
                rw [ncard_setOf_mem_list htail_nodup, Walk.length_support]; omega
            _ = (insert w'' {x : V | x ∈ p_tail.support}).ncard :=
                (Set.ncard_insert_of_notMem hw''_not_tail (Set.toFinite _)).symm
            _ ≤ (G.closerSet v' v).ncard := Set.ncard_le_ncard hsub_ins
        exact diam_le_of_closerSet_ge_succ hG hvv'.symm hcard_ins
      · rw [hG.connected.mem_closerSet_iff, G.dist_comm (u := w'') (v := v),
          G.dist_comm (u := w'') (v := v')] at hw''_vv'
        have hdv'w''_le : G.dist v' w'' ≤ G.diam := G.dist_le_diam hed
        have htri_vw : G.dist v w ≤ G.dist v w'' + G.dist w'' w := hG.connected.dist_triangle
        rw [dist_eq_one_of_adj hww''.symm, hvw] at htri_vw
        have hdvw''_eq : G.dist v w'' = G.diam - 1 := by omega
        obtain ⟨q, hq_path, hq_len⟩ := hG.connected.exists_path_of_dist v w''
        have hsub_vv' : {y : V | y ∈ q.support} ⊆ G.closerSet v v' := by
          intro y hy
          rcases mem_closerSet_or_mem_closerSet_of_adj hG.connected hG.isBipartite hvv' y
            with hy_vv' | hy_v'v
          · exact hy_vv'
          · exfalso
            obtain ⟨q₁, q₂, hq_app⟩ := Walk.mem_support_iff_exists_append.mp hy
            obtain ⟨hdvy, hdyw''⟩ := dist_eq_length_of_append hG.connected hq_len hq_app
            have hq_sum : q.length = q₁.length + q₂.length := by rw [hq_app, Walk.length_append]
            rw [hG.connected.mem_closerSet_iff, G.dist_comm (u := y) (v := v'),
              G.dist_comm (u := y) (v := v)] at hy_v'v
            have htri_v' : G.dist v' w'' ≤ G.dist v' y + G.dist y w'' :=
              hG.connected.dist_triangle
            omega
        have hcard_vv' : G.diam ≤ (G.closerSet v v').ncard := by
          calc G.diam = q.support.length := by rw [Walk.length_support, hq_len]; omega
            _ = {y : V | y ∈ q.support}.ncard := (ncard_setOf_mem_list hq_path.support_nodup).symm
            _ ≤ (G.closerSet v v').ncard := Set.ncard_le_ncard hsub_vv'
        exact diam_le_of_both_closerSet_ge hG hvv'.symm hcard_v'v hcard_vv'

/-- A $k$-STI graph `G` of order $n \ge 5$ has diameter $2$ if and only if it is isomorphic to the
complete bipartite graph $K_{(n + k)/2, (n - k)/2}$. -/
theorem IsKSTI.diam_eq_two_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSTI G k) (hn : 5 ≤ Fintype.card V) :
    G.diam = 2 ↔
      Nonempty (G ≃g completeBipartiteGraph (Fin ((Fintype.card V + k) / 2))
        (Fin ((Fintype.card V - k) / 2))) := by
  classical
  have hk1 : 1 ≤ k := hG.one_le
  have hk_le : k ≤ Fintype.card V - 2 := hG.le_card_sub_two
  constructor
  · intro hdiam
    have : Nonempty V := hG.connected.nonempty
    have hed : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hG.connected
    obtain ⟨c₀⟩ := hG.isBipartite
    let c : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv c₀
    have hadj_iff : ∀ u v : V, G.Adj u v ↔ c u ≠ c v := by
      intro u v
      refine ⟨fun hadj ↦ c.valid hadj, fun hcne ↦ ?_⟩
      obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist u v
      have hle : p.length ≤ 2 := by
        rw [hp, ← hdiam]
        exact G.dist_le_diam hed
      have hodd : ¬ Even p.length := by
        intro hev
        have hiff := (c.even_length_iff_congr p).mp hev
        cases hu : c u <;> cases hv : c v <;> simp_all
      have hlen1 : p.length = 1 := by
        rcases Nat.even_or_odd p.length with hev | ⟨m, hm⟩
        · exact absurd hev hodd
        · omega
      exact G.dist_eq_one_iff_adj.mp (hp.symm.trans hlen1)
    let e₀ : V ≃ {x : V // c x = false} ⊕ {x : V // c x = true} :=
      { toFun := fun x ↦
          if h : c x = false then Sum.inl ⟨x, h⟩
          else Sum.inr ⟨x, by cases hx : c x <;> simp_all⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun x ↦ by dsimp only; split_ifs <;> rfl
        right_inv := fun s ↦ by
          rcases s with ⟨x, hx⟩ | ⟨x, hx⟩ <;> simp [hx] }
    have h_iso₀ : G ≃g completeBipartiteGraph {x : V // c x = false} {x : V // c x = true} :=
      { toEquiv := e₀
        map_rel_iff' := fun {u v} ↦ by
          by_cases hu : c u = false <;> by_cases hv : c v = false <;>
            simp [e₀, hadj_iff, hu, hv] }
    let p := Fintype.card {x : V // c x = false}
    let q := Fintype.card {x : V // c x = true}
    let φ : G ≃g completeBipartiteGraph (Fin p) (Fin q) :=
      h_iso₀.trans (completeBipartiteGraphIso (Fintype.equivFin _) (Fintype.equivFin _))
    have hKpq : IsKSTI (completeBipartiteGraph (Fin p) (Fin q)) k := (Iso.isKSTI_iff φ k).mp hG
    have : Nontrivial (Fin p ⊕ Fin q) := hKpq.nontrivial
    have hsum : p + q = Fintype.card V := by
      have hc := Fintype.card_congr φ.toEquiv
      simp only [Fintype.card_sum, Fintype.card_fin] at hc
      exact hc.symm
    obtain ⟨u, v, huv⟩ := exists_adj_of_connected_nontrivial hKpq.connected
    have hpq_pos : 1 ≤ p ∧ 1 ≤ q := by
      rcases u with i | j <;> rcases v with i' | j'
      · simp at huv
      · have := i.isLt; have := j'.isLt; exact ⟨by omega, by omega⟩
      · have := i'.isLt; have := j.isLt; exact ⟨by omega, by omega⟩
      · simp at huv
    obtain ⟨hp1, hq1⟩ := hpq_pos
    let a₀ : Fin p := ⟨0, by omega⟩
    let b₀ : Fin q := ⟨0, by omega⟩
    have : Nonempty (Fin p) := ⟨a₀⟩
    have : Nonempty (Fin q) := ⟨b₀⟩
    have hadj₀ : (completeBipartiteGraph (Fin p) (Fin q)).Adj (.inl a₀) (.inr b₀) := by simp
    have himb := hKpq.imbalance_eq hadj₀
    rw [transmissionImbalance_def, transmission_completeBipartiteGraph_inl,
      transmission_completeBipartiteGraph_inr, Fintype.card_fin, Fintype.card_fin,
      Nat.dist] at himb
    rcases le_total q p with hqp | hpq
    · have hp_eq : p = (Fintype.card V + k) / 2 := by omega
      have hq_eq : q = (Fintype.card V - k) / 2 := by omega
      exact ⟨hp_eq ▸ hq_eq ▸ φ⟩
    · have hp_eq : p = (Fintype.card V - k) / 2 := by omega
      have hq_eq : q = (Fintype.card V + k) / 2 := by omega
      exact ⟨hq_eq ▸ hp_eq ▸ φ.trans (completeBipartiteGraphSwapIso (Fin p) (Fin q))⟩
  · rintro ⟨e⟩
    rw [iso_diam_eq hG.connected e]
    exact diam_completeBipartiteGraph (by omega) (by omega)

/-- Sharp diameter bounds and equality characterization for $k$-STI graphs of order $n \ge 5$. -/
theorem diameter_bounds_and_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSTI G k) (hn : 5 ≤ Fintype.card V) :
    (2 ≤ G.diam ∧ G.diam ≤ (Fintype.card V + k) / 2 - 1) ∧
      (G.diam = 2 ↔
        Nonempty (G ≃g completeBipartiteGraph (Fin ((Fintype.card V + k) / 2))
          (Fin ((Fintype.card V - k) / 2)))) :=
  ⟨⟨hG.two_le_diam_of_five_le_card hn, hG.diam_le_of_five_le_card hn⟩, hG.diam_eq_two_iff hn⟩

end Diameter

end Papers.arxiv_2306_05699
