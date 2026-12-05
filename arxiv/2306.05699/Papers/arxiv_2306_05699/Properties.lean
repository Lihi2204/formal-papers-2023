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

public import Papers.arxiv_2306_05699.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases

/-!
# Structural Properties of $k$-Stepwise Transmission Irregular Graphs

This module formalizes Section 2 of `arXiv:2306.05699` under standard
Lean axioms:

* **Theorem 2.1(i)–(iv)**:
  - Every $k$-STI graph is bipartite (`IsKSTI.isBipartite`) and true-twin-free
    (`IsKSTI.isTrueTwinFree`). Complete bipartite graphs $K_{3,2}$ and $K_{4,2}$ provide explicit
    counterexamples to the literal twin-free claim when false twins are allowed.
  - $n(G) + k$ is even (`IsKSTI.even_card_add`, `IsKSTI.card_mod_two`).
  - If $\delta(G) \ge 2$, then $G$ has no bridges and is $2$-edge-connected
    (`IsKSTI.not_isBridge_of_two_le_minDegree`, `IsKSTI.isEdgeConnected_two`).
  - For $k \in \{1, 2\}$, $G$ is $2$-connected or isomorphic to $P_3$ or $K_{1,3}$
    (`IsKSTI.isVertexConnected_two_or_iso`), with $P_3$ and $K_{1,3}$ verified as $1$-STI and
    $2$-STI non-$2$-connected witnesses.
* **Theorem 2.2**: $k \le n(G) - 2$, with equality if and only if
  $G \cong K_{1, k + 1}$ (`IsKSTI.le_card_sub_two`, `IsKSTI.eq_card_sub_two_iff`,
  `maxOrder_bound_and_eq`).
* **Corollary 2.3**: A finite tree $T$ is $k$-STI ($k \ge 1$) if and only if
  $T \cong K_{1, k + 1}$ (`IsTree.isKSTI_iff`).

## Source correspondence

* Section 2 (`arXiv:2306.05699`, lines 176–227): Theorem 2.1, Theorem 2.2, and Corollary 2.3.

## Formalization Notes

* Theorem 2.1(i) (`\label{thm:base}` (i)) states that every $k$-STI graph is twin-free (under a
  definition allowing non-adjacent false twins). This fails for $K_{3,2}$ ($1$-STI) and $K_{4,2}$
  ($2$-STI); the valid property established by the proof is `IsTrueTwinFree`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2306_05699

open SimpleGraph Finset

section Helpers

private lemma dist_eq_one_of_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) : G.dist u v = 1 := by
  have hcast : (G.dist u v : ℕ∞) = (1 : ℕ) := by
    rw [hadj.reachable.coe_dist_eq_edist, edist_eq_one_iff_adj.mpr hadj]
    rfl
  exact Nat.cast_injective hcast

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

private def completeBipartiteGraphSwapIso (α β : Type*) :
    completeBipartiteGraph α β ≃g completeBipartiteGraph β α where
  toEquiv := Equiv.sumComm α β
  map_rel_iff' {a b} := by rcases a with a | a <;> rcases b with b | b <;> simp

private def completeBipartiteGraphOneTwoIsoPathThree :
    completeBipartiteGraph (Fin 1) (Fin 2) ≃g pathGraph 3 where
  toFun s := match s with | Sum.inl _ => 1 | Sum.inr 0 => 0 | Sum.inr 1 => 2
  invFun i := match i with | 0 => Sum.inr 0 | 1 => Sum.inl 0 | 2 => Sum.inr 1
  left_inv s := by
    rcases s with i | j
    · fin_cases i; rfl
    · fin_cases j <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {a b} := by
    rcases a with i | j <;> rcases b with i' | j'
    · fin_cases i; fin_cases i'; simp
    · fin_cases i; fin_cases j' <;> simp [pathGraph_adj]
    · fin_cases j <;> fin_cases i' <;> simp [pathGraph_adj]
    · fin_cases j <;> fin_cases j' <;> simp [pathGraph_adj]

end Helpers

/-! ### Bipartiteness, True-Twin-Freeness, and Parity -/

section BipartiteAndParity

private lemma two_mul_dvd_transmission_sub_of_walk {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hG : IsKSTI G k) {u v : V} (w : G.Walk u v) :
    (2 * (k : ℤ)) ∣
      (G.transmission u : ℤ) - (G.transmission v : ℤ) - (k : ℤ) * (w.length : ℤ) := by
  induction w with
  | nil => simp
  | @cons x y z hadj w' ih =>
    have himb : |(G.transmission x : ℤ) - (G.transmission y : ℤ)| = (k : ℤ) := by
      rw [← coe_transmissionImbalance_eq_abs, hG.imbalance_eq hadj]
    have hstep : (2 * (k : ℤ)) ∣
        (G.transmission x : ℤ) - (G.transmission y : ℤ) - (k : ℤ) := by
      rcases abs_eq (Int.natCast_nonneg k) |>.mp himb with hpos | hneg
      · rw [hpos, sub_self]; exact dvd_zero _
      · exact ⟨-1, by linarith⟩
    have hcomb :
        (G.transmission x : ℤ) - (G.transmission z : ℤ) -
            (k : ℤ) * ((Walk.cons hadj w').length : ℤ) =
          ((G.transmission x : ℤ) - (G.transmission y : ℤ) - (k : ℤ)) +
          ((G.transmission y : ℤ) - (G.transmission z : ℤ) - (k : ℤ) * (w'.length : ℤ)) := by
      simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]; ring
    rw [hcomb]
    exact dvd_add hstep ih

/-- Every $k$-STI graph is bipartite. -/
theorem IsKSTI.isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSTI G k) : G.IsBipartite := by
  rw [isBipartite_iff_forall_walk_even]
  intro u w
  have hdvd := two_mul_dvd_transmission_sub_of_walk hG w
  rw [sub_self, zero_sub] at hdvd
  rcases hdvd with ⟨m, hm⟩
  have hk0 : (k : ℤ) ≠ 0 := by have := hG.one_le; omega
  have hlen : (w.length : ℤ) = 2 * (-m) :=
    mul_left_cancel₀ hk0 (by linarith : (k : ℤ) * (w.length : ℤ) = (k : ℤ) * (2 * (-m)))
  exact ⟨(-m).natAbs, by omega⟩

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

/-- Every $k$-STI graph is true-twin-free (contains no pair of adjacent twin vertices). -/
theorem IsKSTI.isTrueTwinFree {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSTI G k) : IsTrueTwinFree G := by
  rw [isTrueTwinFree_def]
  exact fun _ _ ↦ not_isTrueTwin_of_isKSTI hG

private lemma not_isTwinFree_completeBipartiteGraph_of_nontrivial_left {α β : Type*}
    [Nontrivial α] : ¬ IsTwinFree (completeBipartiteGraph α β) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  rw [isTwinFree_iff]
  push Not
  refine ⟨Sum.inl x, Sum.inl y, areTwins_iff.mpr ⟨by simp [hxy], fun w _ _ ↦ ?_⟩⟩
  cases w <;> simp

/-- The complete bipartite graph $K_{3,2}$ is $1$-STI yet not twin-free (its left part contains
false twins), refuting the unrestricted twin-free claim. -/
theorem completeBipartiteGraph_three_two_isKSTI_and_not_isTwinFree :
    IsKSTI (completeBipartiteGraph (Fin 3) (Fin 2)) 1 ∧
      ¬ IsTwinFree (completeBipartiteGraph (Fin 3) (Fin 2)) :=
  ⟨isKSTI_completeBipartiteGraph (by decide : 1 ≤ 2) (by decide : 2 < 3),
   not_isTwinFree_completeBipartiteGraph_of_nontrivial_left⟩

/-- The complete bipartite graph $K_{4,2}$ is $2$-STI yet not twin-free (its left part contains
false twins), refuting the unrestricted twin-free claim. -/
theorem completeBipartiteGraph_four_two_isKSTI_and_not_isTwinFree :
    IsKSTI (completeBipartiteGraph (Fin 4) (Fin 2)) 2 ∧
      ¬ IsTwinFree (completeBipartiteGraph (Fin 4) (Fin 2)) :=
  ⟨isKSTI_completeBipartiteGraph (by decide : 1 ≤ 2) (by decide : 2 < 4),
   not_isTwinFree_completeBipartiteGraph_of_nontrivial_left⟩

/-- For any $k$-STI graph `G` on `V`, `Fintype.card V + k` is even. -/
theorem IsKSTI.even_card_add {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSTI G k) : Even (Fintype.card V + k) := by
  have : Nontrivial V := hG.nontrivial
  obtain ⟨u, v, hadj⟩ := exists_adj_of_connected_nontrivial hG.connected
  obtain ⟨hsum, himb⟩ := closerSet_sum_and_dist hG hadj
  rcases le_total (G.closerSet u v).ncard (G.closerSet v u).ncard with h | h
  · exact ⟨(G.closerSet v u).ncard, by omega⟩
  · exact ⟨(G.closerSet u v).ncard, by omega⟩

/-- For any $k$-STI graph `G` on `V`, `Fintype.card V % 2 = k % 2`. -/
theorem IsKSTI.card_mod_two {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSTI G k) : Fintype.card V % 2 = k % 2 := by
  rcases hG.even_card_add with ⟨m, hm⟩
  omega

end BipartiteAndParity

/-! ### Bridges and $2$-Edge-Connectivity -/

section EdgeConnectivity

private lemma bridge_cut_dist_le_length {V : Type*} {G : SimpleGraph V}
    {u v : V} (hbr : G.IsBridge s(u, v)) :
    let G' := G.deleteEdges {s(u, v)}
    let S₁ : Set V := {x : V | G'.Reachable u x}
    ∀ {x y : V}, x ∈ S₁ → y ∉ S₁ → ∀ p : G.Walk x y, G.dist x u + 1 + G.dist v y ≤ p.length := by
  intro G' S₁ x y hx hy p
  induction p with
  | nil => exact (hy hx).elim
  | @cons x z y hxz q ih =>
    by_cases hz : z ∈ S₁
    · have ihq := ih hz hy
      have htri : G.dist x u ≤ 1 + G.dist z u := by
        calc G.dist x u ≤ G.dist x z + G.dist z u := hxz.reachable.dist_triangle_left u
          _ = 1 + G.dist z u := by rw [dist_eq_one_of_adj hxz]
      rw [Walk.length_cons]; omega
    · have he : s(x, z) = s(u, v) := by
        by_contra hne
        exact hz (hx.trans ((deleteEdges_adj).mpr ⟨hxz, by simp [hne]⟩).reachable)
      have hxv : x ≠ v := by intro h; subst h; exact (isBridge_iff.mp hbr) hx
      rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨h1, _⟩
      · have := G.dist_le q; rw [G.dist_self, Walk.length_cons]; omega
      · exact (hxv h1).elim

private lemma bridge_reachable_left_or_right {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} :
    ∀ x : V, (G.deleteEdges {s(u, v)}).Reachable u x ∨
      (G.deleteEdges {s(u, v)}).Reachable v x := by
  intro x
  obtain ⟨p⟩ := hconn u x
  have hgen : ∀ {a b : V} (q : G.Walk a b),
      ((G.deleteEdges {s(u, v)}).Reachable u a ∨ (G.deleteEdges {s(u, v)}).Reachable v a) →
      ((G.deleteEdges {s(u, v)}).Reachable u b ∨ (G.deleteEdges {s(u, v)}).Reachable v b) := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons a c b hac q ih =>
      intro ha
      apply ih
      by_cases he : s(a, c) = s(u, v)
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr Reachable.rfl
        · exact Or.inl Reachable.rfl
      · have hadj' : (G.deleteEdges {s(u, v)}).Adj a c :=
          (deleteEdges_adj).mpr ⟨hac, by simp [he]⟩
        exact ha.elim (fun h ↦ Or.inl (h.trans hadj'.reachable))
          (fun h ↦ Or.inr (h.trans hadj'.reachable))
  exact hgen p (Or.inl Reachable.rfl)

private lemma not_isBridge_of_two_le_minDegree_aux {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : IsKSTI G k)
    (hmin : 2 ≤ G.minDegree) {u v : V} (hb : G.IsBridge s(u, v))
    (hcard : ({x : V | (G.deleteEdges {s(u, v)}).Reachable v x}).ncard ≤
      ({x : V | (G.deleteEdges {s(u, v)}).Reachable u x}).ncard) : False := by
  let G' := G.deleteEdges {s(u, v)}
  let S₁ : Set V := {x : V | G'.Reachable u x}
  let S₂ : Set V := {x : V | G'.Reachable v x}
  have huv_adj : G.Adj u v := by
    obtain ⟨p⟩ := hG.connected u v
    exact p.edges_subset_edgeSet (isBridge_iff_forall_walk_mem_edges.mp hb p)
  have hS₂_eq : S₂ = S₁ᶜ := by
    ext x
    exact ⟨fun hx hx1 ↦ (isBridge_iff.mp hb) (hx1.trans hx.symm),
      fun hx1 ↦ (bridge_reachable_left_or_right hG.connected x).resolve_left hx1⟩
  have hdist_cut : ∀ {x y : V}, x ∈ S₁ → y ∈ S₂ →
      G.dist x y = G.dist x u + 1 + G.dist v y := by
    intro x y hx hy
    have hy' : y ∉ S₁ := by rw [hS₂_eq] at hy; exact hy
    obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist x y
    have hge := bridge_cut_dist_le_length hb hx hy' p
    have hle : G.dist x y ≤ G.dist x u + 1 + G.dist v y := by
      calc G.dist x y ≤ G.dist x u + G.dist u y := hG.connected.dist_triangle
        _ ≤ G.dist x u + (G.dist u v + G.dist v y) :=
            Nat.add_le_add_left hG.connected.dist_triangle _
        _ = G.dist x u + 1 + G.dist v y := by rw [dist_eq_one_of_adj huv_adj]; omega
    omega
  have hcloser_uv : G.closerSet u v = S₁ := by
    ext x; rw [hG.connected.mem_closerSet_iff]
    refine ⟨fun hlt ↦ ?_, fun hx1 ↦ ?_⟩
    · by_contra hx1
      have hdist_ux := hdist_cut (Reachable.rfl : u ∈ S₁) (by rw [hS₂_eq]; exact hx1)
      have : G.dist x u = G.dist u x := G.dist_comm
      have : G.dist x v = G.dist v x := G.dist_comm
      rw [G.dist_self, zero_add] at hdist_ux; omega
    · have hdist_xv := hdist_cut hx1 (Reachable.rfl : v ∈ S₂)
      rw [G.dist_self, add_zero] at hdist_xv; omega
  have hcloser_vu : G.closerSet v u = S₂ := by
    ext y; rw [hG.connected.mem_closerSet_iff]
    refine ⟨fun hlt ↦ ?_, fun hy2 ↦ ?_⟩
    · by_contra hy2
      have hdist_yv := hdist_cut (by rw [hS₂_eq] at hy2; simpa using hy2) (Reachable.rfl : v ∈ S₂)
      rw [G.dist_self, add_zero] at hdist_yv; omega
    · have hdist_uy := hdist_cut (Reachable.rfl : u ∈ S₁) hy2
      have : G.dist y u = G.dist u y := G.dist_comm
      have : G.dist y v = G.dist v y := G.dist_comm
      rw [G.dist_self, zero_add] at hdist_uy; omega
  obtain ⟨hsum, hk_eq⟩ := closerSet_sum_and_dist hG huv_adj
  rw [hcloser_uv, hcloser_vu] at hsum hk_eq
  have hle : S₂.ncard ≤ S₁.ncard := hcard
  obtain ⟨w, hvw_adj, hwu⟩ :=
    exists_neighbor_ne (le_trans hmin (G.minDegree_le_degree v)) huv_adj.symm
  have hw2 : w ∈ S₂ := by
    refine (deleteEdges_adj.mpr ⟨hvw_adj, ?_⟩).reachable
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨_, h⟩ | ⟨_, rfl⟩) <;> [exact hvw_adj.ne h.symm; exact hwu rfl]
  have hv1 : v ∉ S₁ := fun hv1 ↦ (isBridge_iff.mp hb) hv1
  have hsub : insert v S₁ ⊆ G.closerSet v w := by
    intro x hx
    rcases hx with rfl | hx1
    · exact self_mem_closerSet_of_ne hvw_adj.ne
    · rw [hG.connected.mem_closerSet_iff]
      have hdv := hdist_cut hx1 (Reachable.rfl : v ∈ S₂)
      have hdw := hdist_cut hx1 hw2
      rw [G.dist_self, add_zero] at hdv; rw [dist_eq_one_of_adj hvw_adj] at hdw; omega
  have hS₂_pos : 1 ≤ S₂.ncard := (Set.ncard_pos (Set.toFinite S₂)).mpr ⟨v, Reachable.rfl⟩
  have hle_closer : S₁.ncard + 1 ≤ (G.closerSet v w).ncard :=
    (Set.ncard_insert_of_notMem hv1).symm.trans_le (Set.ncard_le_ncard hsub)
  obtain ⟨hsum_vw, himb_vw⟩ := closerSet_sum_and_dist hG hvw_adj
  omega

/-- No $k$-STI graph with minimum degree at least $2$ has a bridge. -/
theorem IsKSTI.not_isBridge_of_two_le_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : IsKSTI G k) (hmin : 2 ≤ G.minDegree)
    (e : Sym2 V) : ¬ G.IsBridge e := by
  induction e using Sym2.ind with | _ u v =>
  intro hb
  rcases le_total
      ({x : V | (G.deleteEdges {s(u, v)}).Reachable v x}).ncard
      ({x : V | (G.deleteEdges {s(u, v)}).Reachable u x}).ncard with h | h
  · exact not_isBridge_of_two_le_minDegree_aux hG hmin hb h
  · have hb' : G.IsBridge s(v, u) := by rwa [Sym2.eq_swap]
    have h' : ({x : V | (G.deleteEdges {s(v, u)}).Reachable u x}).ncard ≤
        ({x : V | (G.deleteEdges {s(v, u)}).Reachable v x}).ncard := by
      simpa [Sym2.eq_swap] using h
    exact not_isBridge_of_two_le_minDegree_aux hG hmin hb' h'

/-- Every $k$-STI graph with minimum degree at least $2$ is $2$-edge-connected. -/
theorem IsKSTI.isEdgeConnected_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : IsKSTI G k) (hmin : 2 ≤ G.minDegree) :
    G.IsEdgeConnected 2 :=
  isEdgeConnected_two_iff_forall_not_isBridge.mpr (hG.not_isBridge_of_two_le_minDegree hmin)

end EdgeConnectivity

/-! ### Maximum Order and Characterization of Stars and Trees -/

section MaxOrderAndTrees

/-- In any $k$-STI graph `G` on `V`, `k ≤ Fintype.card V - 2`. -/
theorem IsKSTI.le_card_sub_two {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSTI G k) : k ≤ Fintype.card V - 2 := by
  have : Nontrivial V := hG.nontrivial
  obtain ⟨u, v, hadj⟩ := exists_adj_of_connected_nontrivial hG.connected
  obtain ⟨hsum, himb⟩ := closerSet_sum_and_dist hG hadj
  have hu : 1 ≤ (G.closerSet u v).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, self_mem_closerSet_of_ne hadj.ne⟩
  have hv : 1 ≤ (G.closerSet v u).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, self_mem_closerSet_of_ne hadj.ne.symm⟩
  omega

private lemma adj_unique_of_closerSet_ncard_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hG : IsKSTI G k) {a b : V} (hadj : G.Adj a b)
    (hcard : (G.closerSet b a).ncard = 1) : ∀ z : V, G.Adj b z → z = a := by
  intro z hbz
  by_contra hne
  have hnot_adj : ¬ G.Adj z a :=
    not_adj_of_isBipartite_of_adj_adj hG.isBipartite hbz.symm hadj.symm
  have hdzb : G.dist z b = 1 := dist_eq_one_of_adj hbz.symm
  have hdza : 1 < G.dist z a := hG.connected.one_lt_dist_of_ne_of_not_adj hne hnot_adj
  have hz_mem : z ∈ G.closerSet b a := by rw [hG.connected.mem_closerSet_iff]; omega
  have hb_mem : b ∈ G.closerSet b a := self_mem_closerSet_of_ne hadj.ne.symm
  have hsub : {b, z} ⊆ G.closerSet b a := fun t ht ↦ by rcases ht with rfl | rfl <;> assumption
  have htwo : 2 ≤ (G.closerSet b a).ncard :=
    (Set.ncard_pair hbz.ne).symm.trans_le (Set.ncard_le_ncard hsub)
  omega

/-- A $k$-STI graph `G` on `V` attains `k = Fintype.card V - 2` if and only if `G` is
isomorphic to the star $K_{1, k + 1}$. -/
theorem IsKSTI.eq_card_sub_two_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSTI G k) :
    k = Fintype.card V - 2 ↔ Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin (k + 1))) := by
  constructor
  · intro hk_eq
    have : Nontrivial V := hG.nontrivial
    have hcard_ge : 2 ≤ Fintype.card V := Fintype.one_lt_card
    have hcard_eq : Fintype.card V = k + 2 := by omega
    obtain ⟨u, v, huv⟩ := exists_adj_of_connected_nontrivial hG.connected
    obtain ⟨hsum, himb⟩ := closerSet_sum_and_dist hG huv
    have hu : 1 ≤ (G.closerSet u v).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, self_mem_closerSet_of_ne huv.ne⟩
    have hv : 1 ≤ (G.closerSet v u).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, self_mem_closerSet_of_ne huv.ne.symm⟩
    have hex : ∃ c x : V, G.Adj c x ∧ (G.closerSet x c).ncard = 1 := by
      rcases le_total (G.closerSet u v).ncard (G.closerSet v u).ncard with h | h
      · exact ⟨v, u, huv.symm, by omega⟩
      · exact ⟨u, v, huv, by omega⟩
    obtain ⟨c, x, hcx, hxc_one⟩ := hex
    have hx_uniq := adj_unique_of_closerSet_ncard_eq_one hG hcx hxc_one
    have hw_uniq : ∀ w : V, G.Adj c w → ∀ z : V, G.Adj w z → z = c := by
      intro w hcw
      by_cases hwx : w = x
      · subst hwx; exact hx_uniq
      · obtain ⟨hsum_cw, himb_cw⟩ := closerSet_sum_and_dist hG hcw
        have hcw_ne_one : (G.closerSet c w).ncard ≠ 1 := fun h1 ↦
          hwx (adj_unique_of_closerSet_ncard_eq_one hG hcw.symm h1 x hcx).symm
        exact adj_unique_of_closerSet_ncard_eq_one hG hcw (by omega)
    have hadj_c : ∀ y : V, y ≠ c → G.Adj c y := by
      intro y hyc
      obtain ⟨p, hp, _⟩ := hG.connected.exists_path_of_dist c y
      cases p with
      | nil => exact (hyc rfl).elim
      | @cons _ w _ hcw q =>
        cases q with
        | nil => exact hcw
        | @cons _ z _ hwz q' =>
          have hzc : z = c := hw_uniq w hcw z hwz
          subst hzc
          have hnodup := hp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
          exact (hnodup.1 (Or.inr (Walk.start_mem_support _))).elim
    have hadj_iff : ∀ a b : V, G.Adj a b ↔ (a = c ∧ b ≠ c) ∨ (b = c ∧ a ≠ c) := by
      refine fun a b ↦ ⟨fun hab ↦ ?_, ?_⟩
      · by_cases hac : a = c
        · exact Or.inl ⟨hac, fun hbc ↦ G.ne_of_adj hab (hac.trans hbc.symm)⟩
        · by_cases hbc : b = c
          · exact Or.inr ⟨hbc, hac⟩
          · exact (hbc (hw_uniq a (hadj_c a hac) b hab)).elim
      · rintro (⟨rfl, hb⟩ | ⟨rfl, ha⟩)
        · exact hadj_c b hb
        · exact (hadj_c a ha).symm
    classical
    have hc_card : Fintype.card {y : V // y ≠ c} = k + 1 := by
      have h : Fintype.card {y : V // y ≠ c} = Fintype.card V - 1 := Set.card_ne_eq c
      omega
    let eSub : {y : V // y ≠ c} ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hc_card
    let eVert : V ≃ Fin 1 ⊕ Fin (k + 1) :=
      { toFun := fun y ↦ if hy : y = c then Sum.inl 0 else Sum.inr (eSub ⟨y, hy⟩)
        invFun := fun s ↦ match s with | Sum.inl _ => c | Sum.inr i => (eSub.symm i).1
        left_inv := fun y ↦ by by_cases hy : y = c <;> simp [hy]
        right_inv := fun s ↦ by
          rcases s with i | i
          · fin_cases i; simp
          · simp [(eSub.symm i).2] }
    refine ⟨⟨eVert, fun {a b} ↦ ?_⟩⟩
    rw [hadj_iff a b]
    by_cases ha : a = c <;> by_cases hb : b = c <;> simp [eVert, ha, hb]
  · rintro ⟨e⟩
    have hcard := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard
    omega

/-- Upper bound $k \le n(G) - 2$ and star equality characterization for $k$-STI graphs. -/
theorem maxOrder_bound_and_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSTI G k) :
    k ≤ Fintype.card V - 2 ∧
      (k = Fintype.card V - 2 ↔ Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin (k + 1)))) :=
  ⟨hG.le_card_sub_two, hG.eq_card_sub_two_iff⟩

/-- A finite tree $T$ is $k$-STI (for $k \ge 1$) if and only if $T \cong K_{1, k + 1}$. -/
theorem IsTree.isKSTI_iff {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {k : ℕ} (hk : 1 ≤ k) :
    IsKSTI T k ↔ Nonempty (T ≃g completeBipartiteGraph (Fin 1) (Fin (k + 1))) := by
  constructor
  · intro hK
    classical
    have : Nontrivial V := hK.nontrivial
    obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨u, hadj, hcloser⟩ := closerSet_eq_singleton_of_degree_eq_one hT.connected hv
    obtain ⟨hsum, himb⟩ := closerSet_sum_and_dist hK hadj
    rw [hcloser, Set.ncard_singleton] at hsum himb
    have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
    exact hK.eq_card_sub_two_iff.mp (by omega)
  · rintro ⟨e⟩
    have hswap : IsKSTI (completeBipartiteGraph (Fin (k + 1)) (Fin 1)) k := by
      simpa [Nat.add_sub_cancel] using
        isKSTI_completeBipartiteGraph (p := k + 1) (q := 1) le_rfl (by omega)
    have hstar : IsKSTI (completeBipartiteGraph (Fin 1) (Fin (k + 1))) k :=
      (Iso.isKSTI_iff (completeBipartiteGraphSwapIso (Fin 1) (Fin (k + 1))) k).mpr hswap
    exact (Iso.isKSTI_iff e k).mpr hstar

end MaxOrderAndTrees

/-! ### Small-$k$ Vertex Connectivity Characterization ($k \in \{1, 2\}$) -/

section VertexConnectivity

/-- The path graph $P_3$ is a $1$-STI graph. -/
theorem isKSTI_pathGraph_three : IsKSTI (pathGraph 3) 1 := by
  have h21 : IsKSTI (completeBipartiteGraph (Fin 2) (Fin 1)) 1 :=
    isKSTI_completeBipartiteGraph (by decide : 1 ≤ 1) (by decide : 1 < 2)
  have h12 : IsKSTI (completeBipartiteGraph (Fin 1) (Fin 2)) 1 :=
    (Iso.isKSTI_iff (completeBipartiteGraphSwapIso (Fin 1) (Fin 2)) 1).mpr h21
  exact (Iso.isKSTI_iff completeBipartiteGraphOneTwoIsoPathThree 1).mp h12

/-- The path graph $P_3$ is not $2$-vertex-connected. -/
theorem not_isVertexConnected_two_pathGraph_three : ¬ (pathGraph 3).IsVertexConnected 2 := by
  rw [isVertexConnected_two_iff]
  rintro ⟨_, _, hncut⟩
  refine hncut 1 (isCutVertex_iff_exists_forall_walk_mem_support.mpr ⟨0, 2, by decide, by decide,
    (by simp [pathGraph_adj] : (pathGraph 3).Adj 0 1).reachable.trans
      (by simp [pathGraph_adj] : (pathGraph 3).Adj 1 2).reachable, fun p ↦ ?_⟩)
  cases p with
  | @cons _ w _ h0w _ =>
    have hw : w = 1 := by
      fin_cases w
      · exact absurd h0w (fun h ↦ (pathGraph 3).ne_of_adj h rfl)
      · rfl
      · simp [pathGraph_adj] at h0w
    subst hw
    simp

/-- The star $K_{1,3}$ is a $2$-STI graph. -/
theorem isKSTI_completeBipartiteGraph_one_three :
    IsKSTI (completeBipartiteGraph (Fin 1) (Fin 3)) 2 := by
  have h31 : IsKSTI (completeBipartiteGraph (Fin 3) (Fin 1)) 2 :=
    isKSTI_completeBipartiteGraph (by decide : 1 ≤ 1) (by decide : 1 < 3)
  exact (Iso.isKSTI_iff (completeBipartiteGraphSwapIso (Fin 1) (Fin 3)) 2).mpr h31

/-- The star $K_{1,3}$ is not $2$-vertex-connected. -/
theorem not_isVertexConnected_two_completeBipartiteGraph_one_three :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).IsVertexConnected 2 := by
  rw [isVertexConnected_two_iff]
  rintro ⟨_, _, hncut⟩
  refine hncut (Sum.inl 0) (isCutVertex_iff_exists_forall_walk_mem_support.mpr
    ⟨Sum.inr 0, Sum.inr 1, by simp, by simp,
      (by simp : (completeBipartiteGraph (Fin 1) (Fin 3)).Adj (.inr 0) (.inl 0)).reachable.trans
        (by simp : (completeBipartiteGraph (Fin 1) (Fin 3)).Adj (.inl 0) (.inr 1)).reachable,
      fun p ↦ ?_⟩)
  cases p with
  | @cons _ w _ h0w _ =>
    rcases w with i | _
    · fin_cases i; simp
    · simp at h0w

private lemma not_mem_support_map_induce {V : Type*} {G : SimpleGraph V} {s : Set V}
    {v : V} (hv : v ∉ s) :
    ∀ {a b : s} (q : (G.induce s).Walk a b),
      v ∉ (q.map (Embedding.induce s).toHom).support
  | a, _, .nil => by
    intro h
    simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at h
    exact hv (h ▸ a.2)
  | a, _, .cons _ q => by
    simp only [Walk.map_cons, Walk.support_cons, List.mem_cons, not_or]
    exact ⟨fun h ↦ hv (h ▸ a.2), not_mem_support_map_induce hv q⟩

private lemma cut_component_dist_le_length {V : Type*} {G : SimpleGraph V}
    {v z : V} {C : Set V} (hzC : z ∈ C)
    (hclosed : ∀ ⦃x y : V⦄, x ∈ C → y ≠ v → G.Adj x y → y ∈ C) :
    ∀ {x : V}, x ∉ C → ∀ p : G.Walk x z, G.dist x v + G.dist v z ≤ p.length
  | x, hx, .nil => (hx hzC).elim
  | x, hx, .cons (v := y) hxy q => by
    by_cases hxv : x = v
    · subst hxv; rw [G.dist_self, zero_add]; exact G.dist_le (Walk.cons hxy q)
    · by_cases hyv : y = v
      · subst hyv
        have := dist_eq_one_of_adj hxy
        have := G.dist_le q
        rw [Walk.length_cons]; omega
      · have hyC : y ∉ C := fun hy ↦ hx (hclosed hy hxv hxy.symm)
        have ihq := cut_component_dist_le_length hzC hclosed hyC q
        have htri : G.dist x v ≤ 1 + G.dist y v := by
          calc G.dist x v ≤ G.dist x y + G.dist y v := hxy.reachable.dist_triangle_left v
            _ = 1 + G.dist y v := by rw [dist_eq_one_of_adj hxy]
        rw [Walk.length_cons]; omega

private lemma exists_adj_of_walk_to_cut {V : Type*} {G : SimpleGraph V}
    {v : V} {C : Set V} (hvC : v ∉ C)
    (hclosed : ∀ ⦃x y : V⦄, x ∈ C → y ≠ v → G.Adj x y → y ∈ C) :
    ∀ {x : V}, x ∈ C → G.Walk x v → ∃ w ∈ C, G.Adj v w
  | _, hx, .nil => (hvC hx).elim
  | x, hx, .cons (v := z) hxz q => by
    classical
    by_cases hzv : z = v
    · exact ⟨x, hx, hzv ▸ hxz.symm⟩
    · exact exists_adj_of_walk_to_cut hvC hclosed (hclosed hx hzv hxz) q

/-- Every $k$-STI graph with $k \in \{1, 2\}$ is either $2$-vertex-connected or isomorphic to
$P_3$ or $K_{1,3}$. -/
theorem IsKSTI.isVertexConnected_two_or_iso {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hG : IsKSTI G k) (hk : k = 1 ∨ k = 2) :
    G.IsVertexConnected 2 ∨
      Nonempty (G ≃g pathGraph 3) ∨ Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin 3)) := by
  classical
  have hle : k ≤ Fintype.card V - 2 := hG.le_card_sub_two
  have hmod : Fintype.card V % 2 = k % 2 := hG.card_mod_two
  by_cases hsmall : Fintype.card V ≤ 4
  · rcases hk with rfl | rfl
    · have hcard3 : Fintype.card V = 3 := by omega
      obtain ⟨e⟩ := hG.eq_card_sub_two_iff.mp (by omega : 1 = Fintype.card V - 2)
      exact Or.inr (Or.inl ⟨e.trans completeBipartiteGraphOneTwoIsoPathThree⟩)
    · have hcard4 : Fintype.card V = 4 := by omega
      exact Or.inr (Or.inr (hG.eq_card_sub_two_iff.mp (by omega : 2 = Fintype.card V - 2)))
  · have h5 : 5 ≤ Fintype.card V := by omega
    have hk2 : k ≤ 2 := by rcases hk with rfl | rfl <;> omega
    have hdeg2 : ∀ x : V, 2 ≤ G.degree x := by
      intro x
      by_contra hlt
      have hpos : 0 < G.degree x := by
        have : Nontrivial V := hG.nontrivial
        exact lt_of_lt_of_le hG.connected.preconnected.minDegree_pos_of_nontrivial
          (G.minDegree_le_degree x)
      have hdeg1 : G.degree x = 1 := by omega
      obtain ⟨y, hadj, hcloser⟩ := closerSet_eq_singleton_of_degree_eq_one hG.connected hdeg1
      obtain ⟨hsum, himb⟩ := closerSet_sum_and_dist hG hadj
      rw [hcloser, Set.ncard_singleton] at hsum himb
      omega
    by_cases hconn2 : G.IsVertexConnected 2
    · exact Or.inl hconn2
    · exfalso
      rw [isVertexConnected_two_iff] at hconn2
      have hcard3 : (3 : ℕ∞) ≤ ENat.card V := by
        rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast (by omega : 3 ≤ Fintype.card V)
      obtain ⟨v, hv⟩ := show ∃ v : V, G.IsCutVertex v by
        by_contra hno; push Not at hno; exact hconn2 ⟨hcard3, hG.connected, hno⟩
      rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv
      obtain ⟨a, b, hav, hbv, _, hwalk⟩ := hv
      let H := G.induce ({v}ᶜ : Set V)
      let a' : ({v}ᶜ : Set V) := ⟨a, hav⟩
      let b' : ({v}ᶜ : Set V) := ⟨b, hbv⟩
      have hnreach : ¬ H.Reachable a' b' := fun ⟨q⟩ ↦
        not_mem_support_map_induce (by simp : v ∉ ({v}ᶜ : Set V)) q (hwalk _)
      let C₁ : Set V := Subtype.val '' (H.connectedComponentMk a').supp
      let C₂ : Set V := Subtype.val '' (H.connectedComponentMk b').supp
      have hdisj : Disjoint C₁ C₂ := by
        rw [Set.disjoint_left]
        rintro x ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hx2eq⟩
        obtain rfl : x₁ = x₂ := Subtype.ext hx2eq.symm
        rw [ConnectedComponent.mem_supp_iff] at hx₁ hx₂
        exact hnreach (ConnectedComponent.eq.mp (hx₁.symm.trans hx₂))
      have hsum_comp : C₁.ncard + C₂.ncard + 1 ≤ Fintype.card V := by
        have h12 : C₁.ncard + C₂.ncard ≤ ({v}ᶜ : Set V).ncard := by
          rw [← Set.ncard_union_eq hdisj]
          exact Set.ncard_le_ncard (Set.union_subset (by rintro _ ⟨x, _, rfl⟩; exact x.2)
            (by rintro _ ⟨x, _, rfl⟩; exact x.2))
        have hvc : ({v}ᶜ : Set V).ncard = Fintype.card V - 1 := by
          rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card]
        omega
      obtain ⟨u₀, hC_bound⟩ := show ∃ u₀ : ({v}ᶜ : Set V),
          2 * (Subtype.val '' (H.connectedComponentMk u₀).supp).ncard + 1 ≤ Fintype.card V by
        rcases le_total C₁.ncard C₂.ncard with h12 | h21
        · exact ⟨a', by change 2 * C₁.ncard + 1 ≤ Fintype.card V; omega⟩
        · exact ⟨b', by change 2 * C₂.ncard + 1 ≤ Fintype.card V; omega⟩
      let C : Set V := Subtype.val '' (H.connectedComponentMk u₀).supp
      change 2 * C.ncard + 1 ≤ Fintype.card V at hC_bound
      have hu₀C : u₀.1 ∈ C := ⟨u₀, (ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩
      have hvC : v ∉ C := by rintro ⟨x, _, hxv⟩; exact x.2 hxv
      have hclosed : ∀ ⦃x y : V⦄, x ∈ C → y ≠ v → G.Adj x y → y ∈ C := by
        rintro x y ⟨x', hx', rfl⟩ hy hxy
        rw [ConnectedComponent.mem_supp_iff] at hx'
        have hadjH : H.Adj x' ⟨y, hy⟩ := hxy
        exact ⟨⟨y, hy⟩, (ConnectedComponent.mem_supp_iff _ _).mpr
          ((ConnectedComponent.sound hadjH.reachable).symm.trans hx'), rfl⟩
      obtain ⟨p_u₀v⟩ := hG.connected u₀.1 v
      obtain ⟨w, hwC, hvw_adj⟩ := exists_adj_of_walk_to_cut hvC hclosed hu₀C p_u₀v
      obtain ⟨z, hwz_adj, hzv⟩ := exists_neighbor_ne (hdeg2 w) hvw_adj.symm
      have hzC : z ∈ C := hclosed hwC hzv hwz_adj
      have hvz_dist : 2 ≤ G.dist v z := hG.connected.one_lt_dist_of_ne_of_not_adj
        (Ne.symm hzv) (not_adj_of_isBipartite_of_adj_adj hG.isBipartite hvw_adj hwz_adj)
      have hsub_closer : insert w Cᶜ ⊆ G.closerSet w z := by
        intro x hx
        rcases hx with rfl | hx_compl
        · exact self_mem_closerSet_of_ne hwz_adj.ne
        · rw [hG.connected.mem_closerSet_iff]
          obtain ⟨q, hq⟩ := hG.connected.exists_walk_length_eq_dist x z
          have hcut := cut_component_dist_le_length hzC hclosed hx_compl q
          rw [hq] at hcut
          have hxw : G.dist x w ≤ G.dist x v + 1 := by
            calc G.dist x w ≤ G.dist x v + G.dist v w := hG.connected.dist_triangle
              _ = G.dist x v + 1 := by rw [dist_eq_one_of_adj hvw_adj]
          omega
      have hC_pos : 1 ≤ C.ncard := (Set.ncard_pos (Set.toFinite C)).mpr ⟨w, hwC⟩
      have hle_closer : Fintype.card V - C.ncard + 1 ≤ (G.closerSet w z).ncard := by
        calc Fintype.card V - C.ncard + 1 = (insert w Cᶜ).ncard := by
              rw [Set.ncard_insert_of_notMem (by simp [hwC]), Set.ncard_compl,
                Nat.card_eq_fintype_card]
          _ ≤ (G.closerSet w z).ncard := Set.ncard_le_ncard hsub_closer
      obtain ⟨hsum_wz, himb_wz⟩ := closerSet_sum_and_dist hG hwz_adj
      omega

end VertexConnectivity

end Papers.arxiv_2306_05699
