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

public import PaperLib.Combinatorics.SimpleGraph.DistanceBalanced
public import PaperLib.Combinatorics.SimpleGraph.WienerIndex
public import PaperLib.Combinatorics.StructuralDecomposition.Twin
public import Mathlib.Data.Nat.Dist

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Bipartite

/-!
# Generalized Stepwise Transmission Irregular Graphs: Core Definitions and Entringer's Theorem

This module introduces edge transmission imbalance, $k$-stepwise transmission irregular ($k$-STI)
graphs, generalized STI graphs, and twin-freeness predicates on canonical `SimpleGraph` carriers
(reusing `SimpleGraph.AreTwins`, `SimpleGraph.IsTrueTwin`, and `SimpleGraph.HasTwinPair` from
`PaperLib`), proves Entringer's edge-transmission identity on connected bipartite graphs,
establishes that complete bipartite graphs $K_{p,q}$ ($p > q \ge 1$) are $(p - q)$-STI, and
constructs the concrete $2$-STI and $3$-STI graphs from Figure 1 of `arXiv:2306.05699`.

## Main declarations

* `Papers.arxiv_2306_05699.transmissionImbalance`, `Papers.arxiv_2306_05699.IsKSTI`,
  `Papers.arxiv_2306_05699.IsGeneralizedSTI`, `Papers.arxiv_2306_05699.IsTwinFree`,
  `Papers.arxiv_2306_05699.IsTrueTwinFree`
* `Papers.arxiv_2306_05699.transmission_eq_of_areTwins`,
  `Papers.arxiv_2306_05699.not_isTrueTwin_of_isKSTI`
* `Papers.arxiv_2306_05699.entringer_transmission_sub_eq`,
  `Papers.arxiv_2306_05699.entringer_transmissionImbalance`
* `Papers.arxiv_2306_05699.isKSTI_completeBipartiteGraph`
* `Papers.arxiv_2306_05699.fig1TwoSTIGraph`, `Papers.arxiv_2306_05699.isKSTI_fig1TwoSTIGraph`,
  `Papers.arxiv_2306_05699.fig1ThreeSTIGraph`,
  `Papers.arxiv_2306_05699.isKSTI_fig1ThreeSTIGraph`

## Source correspondence

* Section 1 (`arXiv:2306.05699`): definitions of transmission imbalance $I(e)$, $k$-STI graphs,
  generalized STI graphs, and Theorem 1.1.
* Figure 1: `fig1TwoSTIGraph` and `fig1ThreeSTIGraph`.
* Section 2 (`arXiv:2306.05699`): complete bipartite family $K_{p,q}$ ($p > q \ge 1$) and
  twin-free / true-twin-free definitions.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Theorem 2.1(i); note also that
the prose in Section 2 before Theorem 2.1 states the vertex transmissions of $K_{p,q}$ as
$q + 2p$ and $p + 2q$ instead of $q + 2(p - 1)$ and $p + 2(q - 1)$, whose difference is
unchanged).
-/

@[expose] public section

namespace Papers.arxiv_2306_05699

open SimpleGraph Finset

section Definitions

variable {V W : Type*}

/-- The *transmission imbalance* $I_G(uv) = \lvert\mathrm{Tr}_G(u) - \mathrm{Tr}_G(v)\rvert$ of two
vertices `u` and `v` in a finite simple graph `G`. -/
noncomputable def transmissionImbalance (G : SimpleGraph V) [Fintype V] (u v : V) : ℕ :=
  Nat.dist (G.transmission u) (G.transmission v)

theorem transmissionImbalance_def (G : SimpleGraph V) [Fintype V] (u v : V) :
    transmissionImbalance G u v = Nat.dist (G.transmission u) (G.transmission v) := rfl

@[simp, grind =]
theorem transmissionImbalance_self (G : SimpleGraph V) [Fintype V] (u : V) :
    transmissionImbalance G u u = 0 :=
  Nat.dist_self _

/-- Symmetry of `transmissionImbalance`. -/
theorem transmissionImbalance_comm (G : SimpleGraph V) [Fintype V] (u v : V) :
    transmissionImbalance G u v = transmissionImbalance G v u :=
  Nat.dist_comm _ _

/-- Transmission imbalance vanishes if and only if the two vertices have equal transmission. -/
theorem transmissionImbalance_eq_zero_iff (G : SimpleGraph V) [Fintype V] (u v : V) :
    transmissionImbalance G u v = 0 ↔ G.transmission u = G.transmission v := by
  rw [transmissionImbalance_def, Nat.dist]
  omega

/-- Integer-cast identity expressing `transmissionImbalance G u v` as an integer absolute value. -/
theorem coe_transmissionImbalance_eq_abs (G : SimpleGraph V) [Fintype V] (u v : V) :
    (transmissionImbalance G u v : ℤ) =
      |(G.transmission u : ℤ) - (G.transmission v : ℤ)| := by
  rw [transmissionImbalance_def, Nat.dist]
  rcases le_total (G.transmission u) (G.transmission v) with h | h
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

/-- Graph isomorphisms preserve `transmissionImbalance`. -/
theorem Iso.transmissionImbalance_eq [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u v : V) :
    transmissionImbalance H (e u) (e v) = transmissionImbalance G u v := by
  simp only [transmissionImbalance_def, e.transmission_eq]

/-- A finite simple graph `G` is a *$k$-stepwise transmission irregular* ($k$-STI) graph if it is
connected, nontrivial (at least two vertices, so its edge set is nonempty), `1 ≤ k`, and every edge
`u ~ v` satisfies $\lvert\mathrm{Tr}_G(u) - \mathrm{Tr}_G(v)\rvert = k$. -/
structure IsKSTI (G : SimpleGraph V) [Fintype V] (k : ℕ) : Prop where
  connected : G.Connected
  nontrivial : Nontrivial V
  one_le : 1 ≤ k
  imbalance_eq : ∀ ⦃u v : V⦄, G.Adj u v → transmissionImbalance G u v = k

theorem isKSTI_def (G : SimpleGraph V) [Fintype V] (k : ℕ) :
    IsKSTI G k ↔ G.Connected ∧ Nontrivial V ∧ 1 ≤ k ∧
      ∀ ⦃u v : V⦄, G.Adj u v → transmissionImbalance G u v = k :=
  ⟨fun h ↦ ⟨h.connected, h.nontrivial, h.one_le, h.imbalance_eq⟩,
   fun ⟨hc, hn, hk, hi⟩ ↦ ⟨hc, hn, hk, hi⟩⟩

theorem Iso.isKSTI_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : IsKSTI G k ↔ IsKSTI H k := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨e.connected_iff.mp h.connected, e.toEquiv.nontrivial_congr.mp h.nontrivial,
      h.one_le, fun u v hadj ↦ ?_⟩
    have hadj' : G.Adj (e.symm u) (e.symm v) := e.symm.map_rel_iff.mpr hadj
    have himb := h.imbalance_eq hadj'
    rw [← Iso.transmissionImbalance_eq e (e.symm u) (e.symm v), e.apply_symm_apply,
      e.apply_symm_apply] at himb
    exact himb
  · refine ⟨e.connected_iff.mpr h.connected, e.symm.toEquiv.nontrivial_congr.mp h.nontrivial,
      h.one_le, fun u v hadj ↦ ?_⟩
    have himb := h.imbalance_eq (e.map_rel_iff.mpr hadj)
    rwa [Iso.transmissionImbalance_eq e] at himb

/-- A finite simple graph `G` is a *generalized STI graph* if it is a $k$-STI graph for some
`k ≥ 1`. -/
def IsGeneralizedSTI (G : SimpleGraph V) [Fintype V] : Prop :=
  ∃ k : ℕ, IsKSTI G k

theorem isGeneralizedSTI_def (G : SimpleGraph V) [Fintype V] :
    IsGeneralizedSTI G ↔ ∃ k : ℕ, IsKSTI G k := Iff.rfl

theorem Iso.isGeneralizedSTI_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsGeneralizedSTI G ↔ IsGeneralizedSTI H :=
  exists_congr fun k ↦ Iso.isKSTI_iff e k

/-- A simple graph `G` is *twin-free* if it contains no pair of twin vertices
(`SimpleGraph.AreTwins`). -/
def IsTwinFree (G : SimpleGraph V) : Prop :=
  ¬ G.HasTwinPair

theorem isTwinFree_def (G : SimpleGraph V) :
    IsTwinFree G ↔ ¬ G.HasTwinPair := Iff.rfl

theorem isTwinFree_iff (G : SimpleGraph V) :
    IsTwinFree G ↔ ∀ ⦃u v : V⦄, ¬ G.AreTwins u v := by
  simp only [isTwinFree_def, hasTwinPair_iff, not_exists]

/-- A simple graph `G` is *true-twin-free* if it contains no pair of adjacent (true) twin
vertices (`SimpleGraph.IsTrueTwin`). -/
def IsTrueTwinFree (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, ¬ G.IsTrueTwin u v

theorem isTrueTwinFree_def (G : SimpleGraph V) :
    IsTrueTwinFree G ↔ ∀ ⦃u v : V⦄, ¬ G.IsTrueTwin u v := Iff.rfl

/-- Swapping a pair of twin vertices defines a graph automorphism of `G`. -/
def areTwinsSwapIso [DecidableEq V] {G : SimpleGraph V} {u v : V} (h : G.AreTwins u v) :
    G ≃g G where
  toEquiv := Equiv.swap u v
  map_rel_iff' {a b} := by
    change G.Adj (Equiv.swap u v a) (Equiv.swap u v b) ↔ G.Adj a b
    by_cases ha : a = u ∨ a = v <;> by_cases hb : b = u ∨ b = v
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · simp
      · simp [Equiv.swap_apply_left, Equiv.swap_apply_right, adj_comm]
      · simp [Equiv.swap_apply_left, Equiv.swap_apply_right, adj_comm]
      · simp
    · push Not at hb
      rcases ha with rfl | rfl
      · simpa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb.1 hb.2] using
          (h.adj_iff hb.1 hb.2).symm
      · simpa [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb.1 hb.2] using
          h.adj_iff hb.1 hb.2
    · push Not at ha
      rcases hb with rfl | rfl
      · simpa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha.1 ha.2, adj_comm] using
          (h.adj_iff ha.1 ha.2).symm
      · simpa [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha.1 ha.2, adj_comm] using
          h.adj_iff ha.1 ha.2
    · push Not at ha hb
      rw [Equiv.swap_apply_of_ne_of_ne ha.1 ha.2, Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]

@[simp, grind =]
theorem areTwinsSwapIso_apply [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (h : G.AreTwins u v) (w : V) :
    areTwinsSwapIso h w = Equiv.swap u v w := rfl

/-- Twin vertices in any finite simple graph have equal transmissions. -/
theorem transmission_eq_of_areTwins [Fintype V] {G : SimpleGraph V} {u v : V}
    (h : G.AreTwins u v) : G.transmission u = G.transmission v := by
  classical
  have htr := (areTwinsSwapIso h).transmission_eq u
  simpa using htr.symm

/-- A $k$-STI graph cannot contain a pair of adjacent (true) twins. -/
theorem not_isTrueTwin_of_isKSTI [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSTI G k) {u v : V} : ¬ G.IsTrueTwin u v := by
  intro htwin
  have himb := hG.imbalance_eq htwin.adj
  have heq : transmissionImbalance G u v = 0 :=
    (transmissionImbalance_eq_zero_iff G u v).mpr (transmission_eq_of_areTwins htwin.areTwins)
  have hk := hG.one_le
  omega

end Definitions

/-! ### Entringer's Edge-Transmission Theorem -/

section Entringer

variable {V : Type*}

/-- In a connected bipartite graph, for every edge `u ~ v`, the closer sets `G.closerSet u v` and
`G.closerSet v u` partition the vertex set so their cardinalities sum to `Fintype.card V`. -/
theorem Connected.ncard_closerSet_add_ncard_closerSet_eq_of_isBipartite_of_adj [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite)
    {u v : V} (hadj : G.Adj u v) :
    (G.closerSet u v).ncard + (G.closerSet v u).ncard = Fintype.card V := by
  have hpart := G.ncard_closerSet_add_ncard_closerSet_add_ncard_equidistantSet u v
  rw [hconn.equidistantSet_eq_empty_of_isBipartite_of_adj hbip hadj, Set.ncard_empty, add_zero,
    Nat.card_eq_fintype_card] at hpart
  exact hpart

private lemma dist_eq_one_of_adj {W : Type*} {G : SimpleGraph W} {u v : W} (hadj : G.Adj u v) :
    G.dist u v = 1 := by
  have hed1 : G.edist u v = 1 := edist_eq_one_iff_adj.mpr hadj
  have hcast : (G.dist u v : ℕ∞) = (1 : ℕ) := by
    rw [hadj.reachable.coe_dist_eq_edist, hed1]; rfl
  exact Nat.cast_injective hcast

/-- In a connected bipartite graph, for any edge `u ~ v` and any vertex `x`, the distance step
`G.dist x u - G.dist x v` equals `-1` if `x ∈ G.closerSet u v` and `1` if
`x ∈ G.closerSet v u`. -/
private lemma dist_sub_dist_of_isBipartite_of_adj
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite)
    {u v : V} (hadj : G.Adj u v) (x : V) [Decidable (x ∈ G.closerSet v u)] :
    (G.dist u x : ℤ) - (G.dist v x : ℤ) =
      if x ∈ G.closerSet v u then 1 else -1 := by
  obtain ⟨c⟩ := hbip
  let cBool : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv c
  obtain ⟨pu, hpu⟩ := hconn.exists_walk_length_eq_dist u x
  obtain ⟨pv, hpv⟩ := hconn.exists_walk_length_eq_dist v x
  let closed : G.Walk u u := pu.append (pv.reverse.append (Adj.symm hadj).toWalk)
  have hlen : closed.length = G.dist u x + G.dist v x + 1 := by
    simp only [closed, Walk.length_append, Walk.length_reverse, Walk.length_cons, Walk.length_nil]
    omega
  have heven : Even closed.length := (cBool.even_length_iff_congr closed).mpr Iff.rfl
  have hdiff1 : G.dist x u ≤ G.dist x v + 1 := by
    calc G.dist x u ≤ G.dist x v + G.dist v u := hconn.dist_triangle
      _ = G.dist x v + 1 := by rw [dist_eq_one_of_adj (Adj.symm hadj)]
  have hdiff2 : G.dist x v ≤ G.dist x u + 1 := by
    calc G.dist x v ≤ G.dist x u + G.dist u v := hconn.dist_triangle
      _ = G.dist x u + 1 := by rw [dist_eq_one_of_adj hadj]
  have hux : G.dist u x = G.dist x u := G.dist_comm
  have hvx : G.dist v x = G.dist x v := G.dist_comm
  have hne : G.dist x u ≠ G.dist x v := by
    intro heq
    rw [hux, hvx, heq] at hlen
    rw [hlen] at heven
    rcases heven with ⟨m, hm⟩
    omega
  rw [hux, hvx]
  by_cases hlt : x ∈ G.closerSet v u
  · simp only [hlt, ↓reduceIte]
    rw [hconn.mem_closerSet_iff] at hlt
    omega
  · simp only [hlt, ↓reduceIte]
    rw [hconn.mem_closerSet_iff] at hlt
    omega

/-- Entringer–Jackson–Snyder edge-transmission formula: if `G` is a connected bipartite graph and
`u ~ v` is an edge of `G`, then
$\mathrm{Tr}_G(u) - \mathrm{Tr}_G(v) = \lvert N_v(uv)\rvert - \lvert N_u(uv)\rvert$. -/
theorem entringer_transmission_sub_eq [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite)
    {u v : V} (hadj : G.Adj u v) :
    (G.transmission u : ℤ) - (G.transmission v : ℤ) =
      ((G.closerSet v u).ncard : ℤ) - ((G.closerSet u v).ncard : ℤ) := by
  classical
  have hsum : (G.transmission u : ℤ) - (G.transmission v : ℤ) =
      ∑ x : V, ((G.dist u x : ℤ) - (G.dist v x : ℤ)) := by
    simp only [transmission_def, Nat.cast_sum, Finset.sum_sub_distrib]
  rw [hsum]
  simp_rw [dist_sub_dist_of_isBipartite_of_adj hconn hbip hadj]
  have hsplit : ∑ x : V, (if x ∈ G.closerSet v u then (1 : ℤ) else -1) =
      ((Finset.univ.filter fun x : V ↦ x ∈ G.closerSet v u).card : ℤ) -
        ((Finset.univ.filter fun x : V ↦ x ∉ G.closerSet v u).card : ℤ) := by
    have h1 : ∀ x : V, (if x ∈ G.closerSet v u then (1 : ℤ) else -1) =
        (if x ∈ G.closerSet v u then 1 else 0) - (if x ∉ G.closerSet v u then 1 else 0) := by
      intro x; split_ifs <;> simp
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsplit]
  have hvu : (Finset.univ.filter fun x : V ↦ x ∈ G.closerSet v u).card =
      (G.closerSet v u).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  have huv : (Finset.univ.filter fun x : V ↦ x ∉ G.closerSet v u).card =
      (G.closerSet u v).ncard := by
    have hcomp : {x : V | x ∉ G.closerSet v u} = G.closerSet u v := by
      ext x
      simp only [Set.mem_ofPred_eq, hconn.mem_closerSet_iff, not_lt]
      refine ⟨fun hle ↦ lt_of_le_of_ne hle fun heq ↦ ?_, le_of_lt⟩
      have hmem : x ∈ G.equidistantSet u v := hconn.mem_equidistantSet_iff.mpr heq
      rw [hconn.equidistantSet_eq_empty_of_isBipartite_of_adj hbip hadj] at hmem
      exact hmem
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    rw [Finset.mem_coe, Finset.mem_filter, ← hcomp]
    simp
  rw [hvu, huv]

/-- Unsigned form of Entringer's theorem: for any edge `u ~ v` in a connected bipartite graph `G`,
$I_G(uv) = \lvert n_u(uv) - n_v(uv)\rvert$. -/
theorem entringer_transmissionImbalance [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite)
    {u v : V} (hadj : G.Adj u v) :
    transmissionImbalance G u v =
      Nat.dist (G.closerSet u v).ncard (G.closerSet v u).ncard := by
  have hint := entringer_transmission_sub_eq hconn hbip hadj
  rw [transmissionImbalance_def, Nat.dist, Nat.dist]
  omega

end Entringer

/-! ### Complete Bipartite Graphs $K_{p,q}$ -/

section CompleteBipartite

/-- For `1 ≤ q` and `q < p`, the complete bipartite graph `completeBipartiteGraph (Fin p) (Fin q)`
is a `(p - q)`-STI graph. -/
theorem isKSTI_completeBipartiteGraph {p q : ℕ} (hq : 1 ≤ q) (hqp : q < p) :
    IsKSTI (completeBipartiteGraph (Fin p) (Fin q)) (p - q) := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  refine ⟨connected_completeBipartiteGraph, inferInstance, by omega, fun u v hadj ↦ ?_⟩
  rcases u with a | b <;> rcases v with a' | b'
  · simp at hadj
  · rw [transmissionImbalance_def, transmission_completeBipartiteGraph_inl,
      transmission_completeBipartiteGraph_inr, Nat.dist]
    simp only [Fintype.card_fin]
    omega
  · rw [transmissionImbalance_def, transmission_completeBipartiteGraph_inr,
      transmission_completeBipartiteGraph_inl, Nat.dist]
    simp only [Fintype.card_fin]
    omega
  · simp at hadj

end CompleteBipartite

/-! ### Concrete $2$-STI and $3$-STI Graphs from Figure 1 -/

section FigureOneWitnesses

/-- Boolean adjacency predicate for a $10$-vertex $2$-STI graph on an $8$-cycle with two
antipodal subdivided chords. -/
def fig1TwoAdj (u v : Fin 10) : Bool :=
  let a := u.val
  let b := v.val
  (a != b) &&
  ((a + 1) % 8 == b && a < 8 && b < 8 ||
   (b + 1) % 8 == a && a < 8 && b < 8 ||
   (a == 8 && (b == 1 || b == 5)) ||
   (b == 8 && (a == 1 || a == 5)) ||
   (a == 9 && (b == 3 || b == 7)) ||
   (b == 9 && (a == 3 || a == 7)))

/-- Concrete $10$-vertex $2$-STI graph formed by an $8$-cycle $0 - 1 - 2 - 3 - 4 - 5 - 6 - 7 - 0$
together with two antipodal subdivided chords $1 - 8 - 5$ and $3 - 9 - 7$. -/
def fig1TwoSTIGraph : SimpleGraph (Fin 10) where
  Adj u v := fig1TwoAdj u v = true
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

/-- Decidable adjacency for `fig1TwoSTIGraph`. -/
instance instDecidableRelFig1TwoSTIGraphAdj : DecidableRel fig1TwoSTIGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (fig1TwoAdj u v = true))

/-- Boolean adjacency predicate for a $9$-vertex $3$-STI graph on an $8$-cycle with a central hub
adjacent to the four odd-indexed cycle vertices. -/
def fig1ThreeAdj (u v : Fin 9) : Bool :=
  let a := u.val
  let b := v.val
  (a != b) &&
  ((a + 1) % 8 == b && a < 8 && b < 8 ||
   (b + 1) % 8 == a && a < 8 && b < 8 ||
   (a == 8 && (b == 1 || b == 3 || b == 5 || b == 7)) ||
   (b == 8 && (a == 1 || a == 3 || a == 5 || a == 7)))

/-- Concrete $9$-vertex $3$-STI graph formed by an $8$-cycle $0 - 1 - 2 - 3 - 4 - 5 - 6 - 7 - 0$
together with a central hub vertex $8$ adjacent to $1, 3, 5, 7$. -/
def fig1ThreeSTIGraph : SimpleGraph (Fin 9) where
  Adj u v := fig1ThreeAdj u v = true
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

/-- Decidable adjacency for `fig1ThreeSTIGraph`. -/
instance instDecidableRelFig1ThreeSTIGraphAdj : DecidableRel fig1ThreeSTIGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (fig1ThreeAdj u v = true))

private def approxDist4 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] (u v : V) : ℕ :=
  if u = v then 0
  else if G.Adj u v then 1
  else if ∃ x : V, G.Adj u x ∧ G.Adj x v then 2
  else if ∃ x y : V, G.Adj u x ∧ G.Adj x y ∧ G.Adj y v then 3
  else 4

private lemma dist_eq_approxDist4 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj]
    (hstep : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      ∃ w : V, G.Adj u w ∧ approxDist4 G w v + 1 = approxDist4 G u v)
    (u v : V) :
    G.dist u v = approxDist4 G u v := by
  by_cases huv : u = v
  · subst huv; simp [approxDist4]
  by_cases hadj : G.Adj u v
  · simp [approxDist4, huv, hadj, dist_eq_one_of_adj hadj]
  have hle_and_reach : G.dist u v ≤ approxDist4 G u v ∧ G.Reachable u v := by
    by_cases h2 : ∃ x : V, G.Adj u x ∧ G.Adj x v
    · have ha : approxDist4 G u v = 2 := by simp only [approxDist4, huv, hadj, h2, ↓reduceIte]
      obtain ⟨x, hx1, hx2⟩ := h2
      rw [ha]
      refine ⟨?_, hx1.reachable.trans hx2.reachable⟩
      calc G.dist u v ≤ G.dist u x + G.dist x v := hx1.reachable.dist_triangle_left v
        _ = 1 + 1 := by rw [dist_eq_one_of_adj hx1, dist_eq_one_of_adj hx2]
    by_cases h3 : ∃ x y : V, G.Adj u x ∧ G.Adj x y ∧ G.Adj y v
    · have ha : approxDist4 G u v = 3 := by
        simp only [approxDist4, huv, hadj, h2, h3, ↓reduceIte]
      obtain ⟨x, y, hx1, hxy, hy2⟩ := h3
      rw [ha]
      refine ⟨?_, hx1.reachable.trans (hxy.reachable.trans hy2.reachable)⟩
      calc G.dist u v ≤ G.dist u x + G.dist x v := hx1.reachable.dist_triangle_left v
        _ ≤ G.dist u x + (G.dist x y + G.dist y v) :=
            Nat.add_le_add_left (hxy.reachable.dist_triangle_left v) _
        _ = 1 + (1 + 1) := by
            rw [dist_eq_one_of_adj hx1, dist_eq_one_of_adj hxy, dist_eq_one_of_adj hy2]
    have ha : approxDist4 G u v = 4 := by
      simp only [approxDist4, huv, hadj, h2, h3, ↓reduceIte]
    rw [ha]
    obtain ⟨w, hw, hwstep⟩ := hstep u v huv hadj
    rw [ha] at hwstep
    have hwnv : w ≠ v := fun hweq ↦ hadj (hweq ▸ hw)
    have hwnadj : ¬ G.Adj w v := fun hwa ↦ h2 ⟨w, hw, hwa⟩
    have hwn2 : ¬ ∃ x : V, G.Adj w x ∧ G.Adj x v := fun ⟨x, hwx, hxv⟩ ↦ h3 ⟨w, x, hw, hwx, hxv⟩
    have hw3 : ∃ x y : V, G.Adj w x ∧ G.Adj x y ∧ G.Adj y v := by
      by_contra hwn3
      have : approxDist4 G w v = 4 := by
        simp only [approxDist4, hwnv, hwnadj, hwn2, hwn3, ↓reduceIte]
      omega
    obtain ⟨x, y, hwx, hxy, hyv⟩ := hw3
    refine ⟨?_, hw.reachable.trans (hwx.reachable.trans (hxy.reachable.trans hyv.reachable))⟩
    calc G.dist u v ≤ G.dist u w + G.dist w v := hw.reachable.dist_triangle_left v
      _ ≤ G.dist u w + (G.dist w x + (G.dist x y + G.dist y v)) := by
          refine Nat.add_le_add_left ?_ _
          calc G.dist w v ≤ G.dist w x + G.dist x v := hwx.reachable.dist_triangle_left v
            _ ≤ G.dist w x + (G.dist x y + G.dist y v) :=
                Nat.add_le_add_left (hxy.reachable.dist_triangle_left v) _
      _ = 1 + (1 + (1 + 1)) := by
          rw [dist_eq_one_of_adj hw, dist_eq_one_of_adj hwx,
            dist_eq_one_of_adj hxy, dist_eq_one_of_adj hyv]
  obtain ⟨hle, hreach⟩ := hle_and_reach
  have hge : approxDist4 G u v ≤ G.dist u v := by
    have hpos : G.dist u v ≠ 0 := by
      intro h0
      exact huv ((hreach.dist_eq_zero_iff).mp h0)
    have hne1 : G.dist u v ≠ 1 := by
      intro h1
      have hed1 : G.edist u v = 1 := by rw [← hreach.coe_dist_eq_edist, h1]; rfl
      exact hadj (edist_eq_one_iff_adj.mp hed1)
    by_cases h2 : ∃ x : V, G.Adj u x ∧ G.Adj x v
    · have ha : approxDist4 G u v = 2 := by simp only [approxDist4, huv, hadj, h2, ↓reduceIte]
      omega
    have hne2 : G.dist u v ≠ 2 := by
      intro hd2
      obtain ⟨p, hp⟩ := exists_walk_of_dist_ne_zero (by omega : G.dist u v ≠ 0)
      rw [hd2] at hp
      match p with
      | .cons h1 (.cons h2' .nil) => exact h2 ⟨_, h1, h2'⟩
    by_cases h3 : ∃ x y : V, G.Adj u x ∧ G.Adj x y ∧ G.Adj y v
    · have ha : approxDist4 G u v = 3 := by simp only [approxDist4, huv, hadj, h2, h3, ↓reduceIte]
      omega
    have hne3 : G.dist u v ≠ 3 := by
      intro hd3
      obtain ⟨p, hp⟩ := exists_walk_of_dist_ne_zero (by omega : G.dist u v ≠ 0)
      rw [hd3] at hp
      match p with
      | .cons h1 (.cons h2' (.cons h3' .nil)) => exact h3 ⟨_, _, h1, h2', h3'⟩
    have ha : approxDist4 G u v = 4 := by simp only [approxDist4, huv, hadj, h2, h3, ↓reduceIte]
    omega
  exact le_antisymm hle hge

private lemma fig1TwoSTIGraph_step (u v : Fin 10) (huv : u ≠ v) (hadj : ¬ fig1TwoSTIGraph.Adj u v) :
    ∃ w : Fin 10, fig1TwoSTIGraph.Adj u w ∧
      approxDist4 fig1TwoSTIGraph w v + 1 = approxDist4 fig1TwoSTIGraph u v := by
  revert huv hadj
  fin_cases u <;> fin_cases v <;> dsimp only <;> decide

private lemma fig1TwoSTIGraph_dist (u v : Fin 10) :
    fig1TwoSTIGraph.dist u v = approxDist4 fig1TwoSTIGraph u v :=
  dist_eq_approxDist4 fig1TwoSTIGraph_step u v

private lemma fig1TwoSTIGraph_connected : fig1TwoSTIGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  rcases eq_or_ne u v with rfl | huv
  · exact Reachable.rfl
  · have hpos : 0 < fig1TwoSTIGraph.dist u v := by
      rw [fig1TwoSTIGraph_dist]
      revert huv
      fin_cases u <;> fin_cases v <;> dsimp only <;> decide
    exact Reachable.of_dist_ne_zero (Nat.ne_of_gt hpos)

/-- The $10$-vertex graph `fig1TwoSTIGraph` is a $2$-STI graph. -/
theorem isKSTI_fig1TwoSTIGraph : IsKSTI fig1TwoSTIGraph 2 := by
  refine ⟨fig1TwoSTIGraph_connected, inferInstance, by decide, fun u v hadj ↦ ?_⟩
  rw [transmissionImbalance_def, transmission_def, transmission_def]
  simp_rw [fig1TwoSTIGraph_dist]
  revert hadj
  fin_cases u <;> fin_cases v <;> dsimp only <;> decide

private lemma fig1ThreeSTIGraph_step (u v : Fin 9) (huv : u ≠ v)
    (hadj : ¬ fig1ThreeSTIGraph.Adj u v) :
    ∃ w : Fin 9, fig1ThreeSTIGraph.Adj u w ∧
      approxDist4 fig1ThreeSTIGraph w v + 1 = approxDist4 fig1ThreeSTIGraph u v := by
  revert huv hadj
  fin_cases u <;> fin_cases v <;> dsimp only <;> decide

private lemma fig1ThreeSTIGraph_dist (u v : Fin 9) :
    fig1ThreeSTIGraph.dist u v = approxDist4 fig1ThreeSTIGraph u v :=
  dist_eq_approxDist4 fig1ThreeSTIGraph_step u v

private lemma fig1ThreeSTIGraph_connected : fig1ThreeSTIGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  rcases eq_or_ne u v with rfl | huv
  · exact Reachable.rfl
  · have hpos : 0 < fig1ThreeSTIGraph.dist u v := by
      rw [fig1ThreeSTIGraph_dist]
      revert huv
      fin_cases u <;> fin_cases v <;> dsimp only <;> decide
    exact Reachable.of_dist_ne_zero (Nat.ne_of_gt hpos)

/-- The $9$-vertex graph `fig1ThreeSTIGraph` is a $3$-STI graph. -/
theorem isKSTI_fig1ThreeSTIGraph : IsKSTI fig1ThreeSTIGraph 3 := by
  refine ⟨fig1ThreeSTIGraph_connected, inferInstance, by decide, fun u v hadj ↦ ?_⟩
  rw [transmissionImbalance_def, transmission_def, transmission_def]
  simp_rw [fig1ThreeSTIGraph_dist]
  revert hadj
  fin_cases u <;> fin_cases v <;> dsimp only <;> decide

end FigureOneWitnesses

end Papers.arxiv_2306_05699
