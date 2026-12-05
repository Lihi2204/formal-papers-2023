/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Carme Alvarez, Arnau Messegué,
   "The Diameter of Sum Basic Equilibria Games", arXiv:2304.12795,
   https://arxiv.org/abs/2304.12795v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.ENat.BigOperators

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Core Model Definitions: Single-Edge Swaps and Sum Basic Equilibria

Core definitions and basic invariance properties for Aida Abiad, Carme Alvarez, and Arnau Messegué,
*The Diameter of Sum Basic Equilibria Games* (`arXiv:2304.12795`, Section 1):

- Single-edge swap `swapEdge G u v v'`, walk transport `walkToSwapEdge`, isomorphism
  equivariance `swapEdgeIso`, and connectedness preservation (`connected_swapEdge_of_adj_of_ne`,
  `connected_swapEdge_of_unique_adj`).
- Distance sums `totalEDist`, `totalDist`, `subgraphEDist`, `subgraphDist`.
- Equilibrium predicate `IsSumBasicEquilibrium` and basic consequences.

## Source correspondence

Corresponds to `main.tex`, Section 1 (model and notation
definitions).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_12795

open SimpleGraph

section SwapAndEquilibrium

variable {V W : Type*}

/-- The deviated graph obtained from `G` when vertex `u` swaps the edge `s(u, v)` for `s(u, v')`.
If `u = v'`, no new edge is inserted (since simple graphs are loopless); if `u ≠ v'` and `v' ≠ v`,
`s(u, v)` is removed and `s(u, v')` is present. -/
def swapEdge (G : SimpleGraph V) (u v v' : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((G.Adj x y ∧ s(x, y) ≠ s(u, v)) ∨ s(x, y) = s(u, v'))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by simpa [Sym2.eq_swap, adj_comm] using h⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `swapEdge`. -/
theorem swapEdge_def (G : SimpleGraph V) (u v v' : V) :
    (swapEdge G u v v').Adj =
      fun x y ↦ x ≠ y ∧ ((G.Adj x y ∧ s(x, y) ≠ s(u, v)) ∨ s(x, y) = s(u, v')) :=
  rfl

/-- Adjacency characterization in `swapEdge G u v v'`. -/
@[simp, grind =]
theorem swapEdge_adj {G : SimpleGraph V} {u v v' x y : V} :
    (swapEdge G u v v').Adj x y ↔
      x ≠ y ∧ ((G.Adj x y ∧ s(x, y) ≠ s(u, v)) ∨ s(x, y) = s(u, v')) :=
  Iff.rfl

/-- Decidable adjacency instance for `swapEdge`. -/
instance instDecidableRelSwapEdgeAdj (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (u v v' : V) : DecidableRel (swapEdge G u v v').Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable (x ≠ y ∧ ((G.Adj x y ∧ s(x, y) ≠ s(u, v)) ∨ s(x, y) = s(u, v'))))

/-- If `s(u, v')` is already an edge of `G` with `v' ≠ v`, then `swapEdge G u v v'` equals
`G.deleteEdges {s(u, v)}`, and in particular is a spanning subgraph of `G`. -/
theorem swapEdge_eq_deleteEdges_of_adj {G : SimpleGraph V} {u v v' : V} (hadj : G.Adj u v')
    (hne : v' ≠ v) : swapEdge G u v v' = G.deleteEdges {s(u, v)} := by
  ext x y
  simp only [swapEdge_adj, deleteEdges_adj, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxy, ⟨h1, h2⟩ | h1⟩
    · exact ⟨h1, h2⟩
    · have hadj' : G.Adj x y := by
        rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj
        · exact hadj.symm
      refine ⟨hadj', fun h2 ↦ ?_⟩
      have heq := h1.symm.trans h2
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
      · exact hne h
      · exact hadj.ne h.symm
  · rintro ⟨h1, h2⟩
    exact ⟨h1.ne, Or.inl ⟨h1, h2⟩⟩

/-- Every walk in `G` avoiding `s(u, v)` survives in `swapEdge G u v v'`. -/
def walkToSwapEdge {G : SimpleGraph V} {u v v' a b : V} (p : G.Walk a b)
    (hp : s(u, v) ∉ p.edges) : (swapEdge G u v v').Walk a b :=
  (p.toDeleteEdges {s(u, v)} (fun _ he hmem ↦ hp (Set.mem_singleton_iff.mp hmem ▸ he))).mapLe
    (fun _ _ h ↦ swapEdge_adj.mpr ⟨(deleteEdges_adj.mp h).1.ne, Or.inl (deleteEdges_adj.mp h)⟩)

/-- `walkToSwapEdge` preserves walk length. -/
@[simp]
theorem length_walkToSwapEdge {G : SimpleGraph V} {u v v' a b : V} (p : G.Walk a b)
    (hp : s(u, v) ∉ p.edges) : (walkToSwapEdge (v' := v') p hp).length = p.length := by
  dsimp only [walkToSwapEdge]
  rw [Walk.length_mapLe]
  induction p with
  | nil => rfl
  | cons _ q ih =>
    simp only [Walk.toDeleteEdges_cons, Walk.length_cons]
    exact congrArg Nat.succ (ih fun he ↦ hp (List.mem_cons_of_mem _ he))

/-- Graph isomorphisms commute with `swapEdge`. -/
def swapEdgeIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u v v' : V) :
    swapEdge G u v v' ≃g swapEdge H (e u) (e v) (e v') where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by
    simp only [RelIso.coe_fn_toEquiv, swapEdge_adj, e.injective.ne_iff, e.map_adj_iff]
    refine and_congr_right fun _ ↦ or_congr (and_congr_right fun _ ↦ not_congr ?_) ?_
    · change s(e x, e y) = s(e u, e v) ↔ s(x, y) = s(u, v)
      rw [← Sym2.map_mk, ← Sym2.map_mk, (Sym2.map.injective e.injective).eq_iff]
    · change s(e x, e y) = s(e u, e v') ↔ s(x, y) = s(u, v')
      rw [← Sym2.map_mk, ← Sym2.map_mk, (Sym2.map.injective e.injective).eq_iff]

/-- Swapping `s(u, v)` for `s(u, v')` when `G.Adj v v'` and `v' ≠ u` preserves connectedness. -/
theorem connected_swapEdge_of_adj_of_ne {G : SimpleGraph V} (hG : G.Connected) {u v v' : V}
    (hvv' : G.Adj v v') (hv'u : v' ≠ u) : (swapEdge G u v v').Connected := by
  have : Nonempty V := hG.nonempty
  refine ⟨fun a b ↦ ?_⟩
  have hreach (x : V) : (swapEdge G u v v').Reachable u x := by
    obtain ⟨p, hp⟩ := hG.exists_isPath u x
    by_cases hmem : s(u, v) ∈ p.edges
    · cases p with
      | nil => simp at hmem
      | @cons _ y _ huy q =>
        have hu_notMem_q : u ∉ q.support := by
          have hnd := hp.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hq_edges : s(u, v) ∉ q.edges := fun he ↦
          hu_notMem_q (q.fst_mem_support_of_mem_edges he)
        have hyeq : y = v := by
          rw [Walk.edges_cons, List.mem_cons] at hmem
          rcases hmem with he | he
          · rcases Sym2.eq_iff.mp he with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2.symm
            · exact (huy.ne h1).elim
          · exact (hq_edges he).elim
        subst y
        have huv'_adj : (swapEdge G u v v').Adj u v' :=
          ⟨hv'u.symm, Or.inr rfl⟩
        have hv'v_adj : (swapEdge G u v v').Adj v' v := by
          refine ⟨hvv'.ne', Or.inl ⟨hvv'.symm, fun heq ↦ ?_⟩⟩
          rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
          · exact hv'u h
          · exact hvv'.ne' h
        exact huv'_adj.reachable.trans
          (hv'v_adj.reachable.trans ⟨walkToSwapEdge q hq_edges⟩)
    · exact ⟨walkToSwapEdge p hmem⟩
  exact (hreach a).symm.trans (hreach b)

/-- Swapping `s(u, v)` for `s(u, v')` when `v` is the unique neighbor of `u` and `v' ≠ u`
preserves connectedness. -/
theorem connected_swapEdge_of_unique_adj {G : SimpleGraph V} (hG : G.Connected) {u v v' : V}
    (huniq : ∀ z, G.Adj u z → z = v) (hv'u : v' ≠ u) : (swapEdge G u v v').Connected := by
  classical
  have : Nonempty V := hG.nonempty
  refine ⟨fun a b ↦ ?_⟩
  have huv'_adj : (swapEdge G u v v').Adj u v' := ⟨hv'u.symm, Or.inr rfl⟩
  have hreach (x : V) : (swapEdge G u v v').Reachable u x := by
    by_cases hxu : x = u
    · subst hxu; rfl
    · obtain ⟨p, hp⟩ := hG.exists_isPath v' x
      have hu_notMem : u ∉ p.support := by
        intro hu
        let p₁ := p.takeUntil u hu
        let p₂ := p.dropUntil u hu
        have hspec : p₁.append p₂ = p := p.take_spec hu
        have hp₁_nil : ¬p₁.Nil := Walk.not_nil_of_ne (by simpa [p₁] using hv'u)
        have hp₂_nil : ¬p₂.Nil := Walk.not_nil_of_ne (by simpa [p₂] using Ne.symm hxu)
        have hadj₁ : G.Adj u p₁.penultimate := (p₁.adj_penultimate hp₁_nil).symm
        have hadj₂ : G.Adj u p₂.snd := p₂.adj_snd hp₂_nil
        have hpen_eq : p₁.penultimate = v := huniq _ hadj₁
        have hsnd_eq : p₂.snd = v := huniq _ hadj₂
        have hmem₁ : v ∈ p₁.support := hpen_eq ▸ p₁.getVert_mem_support (p₁.length - 1)
        have hmem₂ : v ∈ p₂.support := hsnd_eq ▸ p₂.getVert_mem_support 1
        have hvu : v ≠ u := fun heq ↦
          (p₁.adj_penultimate hp₁_nil).ne (hpen_eq.trans heq)
        exact (hspec ▸ hp).ne_of_mem_support_of_append hvu hmem₁ hmem₂ rfl
      have hp_avoid : s(u, v) ∉ p.edges := fun he ↦
        hu_notMem (p.fst_mem_support_of_mem_edges he)
      exact huv'_adj.reachable.trans ⟨walkToSwapEdge p hp_avoid⟩
  exact (hreach a).symm.trans (hreach b)

/-- Extended sum of distances from `u` to all vertices in `G` (equals `⊤` if `G` is not
connected). -/
noncomputable def totalEDist (G : SimpleGraph V) [Fintype V] (u : V) : ℕ∞ :=
  ∑ v : V, G.edist u v

/-- Definitional expansion of `totalEDist`. -/
theorem totalEDist_def (G : SimpleGraph V) [Fintype V] (u : V) :
    totalEDist G u = ∑ v : V, G.edist u v :=
  rfl

/-- Natural-number sum of distances from `u` to all vertices in `G`. -/
noncomputable def totalDist (G : SimpleGraph V) [Fintype V] (u : V) : ℕ :=
  ∑ v : V, G.dist u v

/-- Definitional expansion of `totalDist`. -/
theorem totalDist_def (G : SimpleGraph V) [Fintype V] (u : V) :
    totalDist G u = ∑ v : V, G.dist u v :=
  rfl

/-- Extended sum of distances from `u` to vertices in a subset `S`. -/
noncomputable def subgraphEDist (G : SimpleGraph V) (S : Set V) [Fintype S] (u : V) : ℕ∞ :=
  ∑ v : S, G.edist u v.1

/-- Definitional expansion of `subgraphEDist`. -/
theorem subgraphEDist_def (G : SimpleGraph V) (S : Set V) [Fintype S] (u : V) :
    subgraphEDist G S u = ∑ v : S, G.edist u v.1 :=
  rfl

/-- Natural-number sum of distances from `u` to vertices in a subset `S`. -/
noncomputable def subgraphDist (G : SimpleGraph V) (S : Set V) [Fintype S] (u : V) : ℕ :=
  ∑ v : S, G.dist u v.1

/-- Definitional expansion of `subgraphDist`. -/
theorem subgraphDist_def (G : SimpleGraph V) (S : Set V) [Fintype S] (u : V) :
    subgraphDist G S u = ∑ v : S, G.dist u v.1 :=
  rfl

/-- In a connected graph, `totalEDist G u` equals `(totalDist G u : ℕ∞)`. -/
theorem totalEDist_eq_coe_totalDist {G : SimpleGraph V} [Fintype V]
    (hG : G.Connected) (u : V) :
    totalEDist G u = (totalDist G u : ℕ∞) := by
  rw [totalEDist_def, totalDist_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  exact (hG.preconnected u v).coe_dist_eq_edist.symm

/-- If a vertex `v` is unreachable from `u`, then `totalEDist G u = ⊤`. -/
theorem totalEDist_eq_top_of_not_reachable {G : SimpleGraph V} [Fintype V] {u v : V}
    (h : ¬G.Reachable u v) : totalEDist G u = ⊤ := by
  rw [totalEDist_def, ← top_le_iff]
  calc (⊤ : ℕ∞) = G.edist u v := (edist_eq_top_of_not_reachable h).symm
    _ ≤ ∑ x : V, G.edist u x := Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ v)

/-- `totalEDist` summed over `Finset.univ.erase u`. -/
theorem totalEDist_eq_sum_erase (G : SimpleGraph V) [Fintype V] [DecidableEq V] (u : V) :
    totalEDist G u = ∑ v ∈ Finset.univ.erase u, G.edist u v := by
  rw [totalEDist_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), edist_self, zero_add]

/-- `totalDist` summed over `Finset.univ.erase u`. -/
theorem totalDist_eq_sum_erase (G : SimpleGraph V) [Fintype V] [DecidableEq V] (u : V) :
    totalDist G u = ∑ v ∈ Finset.univ.erase u, G.dist u v := by
  rw [totalDist_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), dist_self, zero_add]

/-- Graph isomorphisms preserve `totalEDist`. -/
theorem totalEDist_iso_eq {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W]
    (e : G ≃g H) (u : V) :
    totalEDist H (e u) = totalEDist G u := by
  rw [totalEDist_def, totalEDist_def]
  refine (Fintype.sum_equiv e.toEquiv _ _ fun x ↦ ?_).symm
  exact (e.edist_eq u x).symm

/-- Graph isomorphisms preserve `totalDist`. -/
theorem totalDist_iso_eq {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W]
    (e : G ≃g H) (u : V) :
    totalDist H (e u) = totalDist G u := by
  rw [totalDist_def, totalDist_def]
  refine (Fintype.sum_equiv e.toEquiv _ _ fun x ↦ ?_).symm
  exact (e.dist_eq u x).symm

/-- A finite simple graph `G` is a **sum basic equilibrium** iff it is connected and no single-edge
swap `s(u, v)` to `s(u, v')` (`v' ≠ u, v`) strictly reduces `u`'s sum of distances to all vertices
(measured in `ℕ∞`, so disconnected deviated graphs have cost `⊤`). -/
def IsSumBasicEquilibrium (G : SimpleGraph V) [Fintype V] : Prop :=
  G.Connected ∧ ∀ ⦃u v v' : V⦄, G.Adj u v → v' ≠ u → v' ≠ v →
    totalEDist G u ≤ totalEDist (swapEdge G u v v') u

/-- Definitional expansion of `IsSumBasicEquilibrium`. -/
theorem isSumBasicEquilibrium_def (G : SimpleGraph V) [Fintype V] :
    IsSumBasicEquilibrium G =
      (G.Connected ∧ ∀ ⦃u v v' : V⦄, G.Adj u v → v' ≠ u → v' ≠ v →
        totalEDist G u ≤ totalEDist (swapEdge G u v v') u) :=
  rfl

/-- Logical characterization of `IsSumBasicEquilibrium`. -/
@[simp, grind =]
theorem isSumBasicEquilibrium_iff (G : SimpleGraph V) [Fintype V] :
    IsSumBasicEquilibrium G ↔
      G.Connected ∧ ∀ ⦃u v v' : V⦄, G.Adj u v → v' ≠ u → v' ≠ v →
        totalEDist G u ≤ totalEDist (swapEdge G u v v') u :=
  Iff.rfl

/-- Every sum basic equilibrium graph is connected. -/
theorem IsSumBasicEquilibrium.connected {G : SimpleGraph V} [Fintype V]
    (hG : IsSumBasicEquilibrium G) : G.Connected :=
  hG.1

/-- For any deviation `(u, v, v')` preserving connectedness in a sum basic equilibrium graph,
the natural-number distance sum `totalDist G u` does not decrease. -/
theorem IsSumBasicEquilibrium.totalDist_le_swapEdge {G : SimpleGraph V} [Fintype V]
    (hG : IsSumBasicEquilibrium G) {u v v' : V} (huv : G.Adj u v) (hv'u : v' ≠ u) (hv'v : v' ≠ v)
    (hconn' : (swapEdge G u v v').Connected) :
    totalDist G u ≤ totalDist (swapEdge G u v v') u := by
  have hle := hG.2 huv hv'u hv'v
  rw [totalEDist_eq_coe_totalDist hG.connected, totalEDist_eq_coe_totalDist hconn'] at hle
  exact Nat.cast_le.mp hle

/-- Integer-cast sum inequality for a connectedness-preserving deviation in a sum basic
equilibrium graph. -/
theorem IsSumBasicEquilibrium.sum_dist_le_swapEdge {G : SimpleGraph V} [Fintype V]
    (hG : IsSumBasicEquilibrium G) {u v v' : V} (huv : G.Adj u v) (hv'u : v' ≠ u) (hv'v : v' ≠ v)
    (hconn' : (swapEdge G u v v').Connected) :
    ∑ z : V, (G.dist u z : ℤ) ≤ ∑ z : V, ((swapEdge G u v v').dist u z : ℤ) := by
  have hle := hG.totalDist_le_swapEdge huv hv'u hv'v hconn'
  rw [totalDist_def, totalDist_def] at hle
  exact_mod_cast hle

private lemma isSumBasicEquilibrium_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] (e : G ≃g H) (hG : IsSumBasicEquilibrium G) :
    IsSumBasicEquilibrium H := by
  refine ⟨e.connected_iff.mp hG.1, fun x y y' hxy hy'x hy'y ↦ ?_⟩
  have heq_x : e (e.symm x) = x := e.apply_symm_apply x
  have heq_y : e (e.symm y) = y := e.apply_symm_apply y
  have heq_y' : e (e.symm y') = y' := e.apply_symm_apply y'
  have hle := hG.2 (e.symm.map_adj_iff.mpr hxy) (e.symm.injective.ne hy'x)
    (e.symm.injective.ne hy'y)
  let φ := swapEdgeIso e (e.symm x) (e.symm y) (e.symm y')
  have h1 : totalEDist H x = totalEDist G (e.symm x) := by
    have h := totalEDist_iso_eq e (e.symm x)
    rwa [heq_x] at h
  have h2 : totalEDist (swapEdge H x y y') x =
      totalEDist (swapEdge G (e.symm x) (e.symm y) (e.symm y')) (e.symm x) := by
    have hφ := totalEDist_iso_eq φ (e.symm x)
    dsimp only [φ, swapEdgeIso] at hφ
    simpa [heq_x, heq_y, heq_y'] using hφ
  rw [h1, h2]
  exact hle

/-- Sum basic equilibrium is invariant under graph isomorphism. -/
theorem isSumBasicEquilibrium_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] (e : G ≃g H) :
    IsSumBasicEquilibrium H ↔ IsSumBasicEquilibrium G :=
  ⟨isSumBasicEquilibrium_of_iso e.symm, isSumBasicEquilibrium_of_iso e⟩

end SwapAndEquilibrium

end Papers.arxiv_2304_12795
