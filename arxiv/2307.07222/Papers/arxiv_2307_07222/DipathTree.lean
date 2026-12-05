module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiri Chechik, Shay Mozes, Oren Weimann,
   "Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs", arXiv:2307.07222,
   https://arxiv.org/abs/2307.07222. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07222.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

/-!
# Minor-Closed Planarity and Bounded-Dipath Spanning Trees (Section 2, Preliminaries)

This module provides two foundational geometric/graph-theoretic ingredients for Section 2 of
Chechik--Mozes--Weimann (`arXiv:2307.07222`):

## Main definitions

* `Papers.arxiv_2307_07222.DipathSpanningTree`: an undirected spanning tree of
  `G.toSimpleGraphInclusive` whose every simple path partitions into at most `6` nonempty
  contiguous sublists, each a directed path (forward or reversed) of `G`.

## Main results

* `Papers.arxiv_2307_07222.isTopologicallyPlanar_of_isMinor`: closure of finite topological
  planarity under graph minors, strictly under standard Lean axioms.
* `Papers.arxiv_2307_07222.exists_dipathSpanningTree_of_threeLayers`: every digraph with a
  3-layer forward/backward/forward reachability hierarchy from a root admits a `DipathSpanningTree`.

## References

* Mikkel Thorup, *"Compact oracles for reachability and approximate distances in planar digraphs"*,
  Journal of the ACM **51**(6) (2004), 993--1024, Lemma 2.2.
* Shiri Chechik, Shay Mozes, Oren Weimann,
  *"Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs"*, arXiv:2307.07222 (2023).
-/

public section

namespace Papers.arxiv_2307_07222

open Relation SimpleGraph

section PlanarityMinor

/-- Finite topological planarity is closed under graph minors, strictly under standard Lean axioms
(via Kuratowski/Wagner equivalence in `PlanarColoring`). -/
theorem isTopologicallyPlanar_of_isMinor {W V : Type*} [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V}
    (hHG : SimpleGraph.IsMinor H G) (hG : G.IsTopologicallyPlanar) :
    H.IsTopologicallyPlanar := by
  have hWG : G.IsWagnerPlanar :=
    ((SimpleGraph.isTopologicallyPlanar_iff_isKuratowskiPlanar G).mp hG).isWagnerPlanar
  have hWH : H.IsWagnerPlanar :=
    ⟨fun h5 ↦ hWG.1 (h5.trans hHG), fun h33 ↦ hWG.2 (h33.trans hHG)⟩
  exact (SimpleGraph.isTopologicallyPlanar_iff_isKuratowskiPlanar H).mpr hWH.isKuratowskiPlanar

end PlanarityMinor

section DipathTree

variable {V : Type*}

/-- An undirected spanning tree `tree` of `G.toSimpleGraphInclusive` such that every simple path in
`tree` partitions into at most `6` nonempty contiguous sublists, each of which is a directed path
(forward or reversed) in `G`. -/
structure DipathSpanningTree (G : Digraph V) where
  /-- The underlying undirected spanning tree of `G.toSimpleGraphInclusive`. -/
  tree : SimpleGraph V
  tree_le : tree ≤ G.toSimpleGraphInclusive
  isTree : tree.IsTree
  sliceCover : ∀ (u v : V) (p : tree.Walk u v), p.IsPath →
    ∃ slices : List (List V × Bool),
      slices.length ≤ 6 ∧
      (slices.map Prod.fst).flatten = p.support ∧
      ∀ s ∈ slices, s.1 ≠ [] ∧ (if s.2 then s.1.IsChain G.Adj else s.1.reverse.IsChain G.Adj)

/-- Helper record encoding a 3-layer BFS parent tree rooted at `root`. -/
private structure ThreeLayerParentTree (G : Digraph V) where
  root : V
  layerTag : V → ℕ
  parent : V → V
  rank : V → ℕ
  layerTag_le : ∀ v, layerTag v ≤ 3
  layerTag_zero_iff : ∀ v, layerTag v = 0 ↔ v = root
  parent_root : parent root = root
  rank_parent_lt : ∀ v, v ≠ root → rank (parent v) < rank v
  adj_layer1 : ∀ v, layerTag v = 1 →
    G.Adj (parent v) v ∧ layerTag (parent v) ≤ 1
  adj_layer2 : ∀ v, layerTag v = 2 →
    G.Adj v (parent v) ∧ layerTag (parent v) ≤ 2
  adj_layer3 : ∀ v, layerTag v = 3 →
    G.Adj (parent v) v ∧ layerTag (parent v) ≤ 3

private lemma ThreeLayerParentTree.parent_ne_self {G : Digraph V} (T : ThreeLayerParentTree G)
    {v : V} (hv : v ≠ T.root) : T.parent v ≠ v := by
  intro heq
  have := T.rank_parent_lt v hv
  rw [heq] at this
  exact lt_irrefl _ this

private lemma ThreeLayerParentTree.layerTag_parent_le {G : Digraph V} (T : ThreeLayerParentTree G)
    (v : V) : T.layerTag (T.parent v) ≤ T.layerTag v := by
  have hle := T.layerTag_le v
  by_cases h0 : T.layerTag v = 0
  · rw [h0, (T.layerTag_zero_iff v).mp h0, T.parent_root, (T.layerTag_zero_iff T.root).mpr rfl]
  · by_cases h1 : T.layerTag v = 1
    · have := (T.adj_layer1 v h1).2; omega
    · by_cases h2 : T.layerTag v = 2
      · have := (T.adj_layer2 v h2).2; omega
      · have h3 : T.layerTag v = 3 := by omega
        have := (T.adj_layer3 v h3).2; omega

private lemma ThreeLayerParentTree.adj_undir {G : Digraph V} (T : ThreeLayerParentTree G)
    {v : V} (hv : v ≠ T.root) : G.toSimpleGraphInclusive.Adj (T.parent v) v := by
  have hne : T.parent v ≠ v := T.parent_ne_self hv
  have hle := T.layerTag_le v
  have h0 : T.layerTag v ≠ 0 := fun h ↦ hv ((T.layerTag_zero_iff v).mp h)
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  refine ⟨hne, ?_⟩
  by_cases h1 : T.layerTag v = 1
  · exact Or.inl (T.adj_layer1 v h1).1
  · by_cases h2 : T.layerTag v = 2
    · exact Or.inr (T.adj_layer2 v h2).1
    · exact Or.inl (T.adj_layer3 v (by omega)).1

/-- Partition a list whose `f`-values are monotone non-increasing in `{0, 1, 2, 3}` into at most 3
contiguous blocks (`f = 3`, `f = 2`, `f ≤ 1`), dropping empty blocks. -/
private def splitMonotoneDown (f : V → ℕ) (l : List V) : List (List V × Bool) :=
  let b3 := l.filter (fun x ↦ decide (f x = 3))
  let b2 := l.filter (fun x ↦ decide (f x = 2))
  let b1 := l.filter (fun x ↦ decide (f x ≤ 1))
  ([ (b3, false), (b2, true), (b1, false) ]).filter (fun s ↦ !s.1.isEmpty)

/-- Partition a list whose `f`-values are monotone non-decreasing in `{0, 1, 2, 3}` into at most 3
contiguous blocks (`f ≤ 1`, `f = 2`, `f = 3`), dropping empty blocks. -/
private def splitMonotoneUp (f : V → ℕ) (l : List V) : List (List V × Bool) :=
  let b1 := l.filter (fun x ↦ decide (f x ≤ 1))
  let b2 := l.filter (fun x ↦ decide (f x = 2))
  let b3 := l.filter (fun x ↦ decide (f x = 3))
  ([ (b1, true), (b2, false), (b3, true) ]).filter (fun s ↦ !s.1.isEmpty)

private lemma filter_append_of_monotone_down {f : V → ℕ} {l : List V}
    (hanti : ∀ i, ∀ hi : i + 1 < l.length, f (l[i + 1]'hi) ≤ f (l[i]'(by omega)))
    (hle3 : ∀ x ∈ l, f x ≤ 3) :
    l.filter (fun x ↦ decide (f x = 3)) ++
      l.filter (fun x ↦ decide (f x = 2)) ++
      l.filter (fun x ↦ decide (f x ≤ 1)) = l := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have htl_anti : ∀ i, ∀ hi : i + 1 < tl.length, f (tl[i + 1]'hi) ≤ f (tl[i]'(by omega)) :=
      fun i hi ↦ hanti (i + 1) (by simpa using hi)
    have htl_le3 : ∀ x ∈ tl, f x ≤ 3 := fun x hx ↦ hle3 x (List.mem_cons_of_mem _ hx)
    have ha_le : ∀ x ∈ tl, f x ≤ f a := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have haux : ∀ m, ∀ hm : m < tl.length, f (tl[m]'hm) ≤ f a := by
        intro m
        induction m with
        | zero => intro hm; exact hanti 0 (by simpa using hm)
        | succ m ihm => intro hm; exact le_trans (htl_anti m hm) (ihm (by omega))
      exact haux k hk
    have ha3 : f a ≤ 3 := hle3 a (List.mem_cons_self ..)
    have hrec := ih htl_anti htl_le3
    by_cases h3 : f a = 3
    · simp [h3, hrec]
    · by_cases h2 : f a = 2
      · have hnil3 : tl.filter (fun x ↦ decide (f x = 3)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx; have := ha_le x hx; simp; omega
        rw [hnil3, List.nil_append] at hrec
        simp [h2, hnil3, hrec]
      · have h1 : f a ≤ 1 := by omega
        have hnil3 : tl.filter (fun x ↦ decide (f x = 3)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx; have := ha_le x hx; simp; omega
        have hnil2 : tl.filter (fun x ↦ decide (f x = 2)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx; have := ha_le x hx; simp; omega
        rw [hnil3, hnil2, List.nil_append, List.nil_append] at hrec
        simp [h3, h2, h1, hnil3, hnil2, hrec]

private lemma filter_append_of_monotone_up {f : V → ℕ} {l : List V}
    (hmono : ∀ i, ∀ hi : i + 1 < l.length, f (l[i]'(by omega)) ≤ f (l[i + 1]'hi))
    (hle3 : ∀ x ∈ l, f x ≤ 3) :
    l.filter (fun x ↦ decide (f x ≤ 1)) ++
      l.filter (fun x ↦ decide (f x = 2)) ++
      l.filter (fun x ↦ decide (f x = 3)) = l := by
  have hrev_anti : ∀ i, ∀ hi : i + 1 < l.reverse.length,
      f (l.reverse[i + 1]'hi) ≤ f (l.reverse[i]'(by omega)) := by
    intro i hi
    simp only [List.length_reverse] at hi
    simp only [List.getElem_reverse]
    have hidx : l.length - 1 - (i + 1) + 1 = l.length - 1 - i := by omega
    simpa [hidx] using hmono (l.length - 1 - (i + 1)) (by omega)
  have hrev_le3 : ∀ x ∈ l.reverse, f x ≤ 3 := fun x hx ↦ hle3 x (List.mem_reverse.mp hx)
  have h := congrArg List.reverse (filter_append_of_monotone_down hrev_anti hrev_le3)
  simp only [List.reverse_append, List.filter_reverse, List.reverse_reverse, List.append_assoc] at h
  simpa [List.append_assoc] using h

private lemma isChain_of_contiguous_sublist {R : V → V → Prop} {a b c : List V}
    (hch : (a ++ b ++ c).IsChain R) : b.IsChain R := by
  rw [List.isChain_iff_getElem] at hch ⊢
  intro i hi
  have h1 := hch (a.length + i) (by simp; omega)
  have hget1 : (a ++ b ++ c)[a.length + i]'(by simp; omega) = b[i]'(by omega) := by
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    simp
  have hget2 : (a ++ b ++ c)[a.length + i + 1]'(by simp; omega) = b[i + 1]'hi := by
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    simp [show a.length + i + 1 - a.length = i + 1 by omega]
  rw [hget1, hget2] at h1
  exact h1

private lemma isChain_reverse_iff {R : V → V → Prop} {l : List V} :
    l.reverse.IsChain R ↔ l.IsChain (fun x y ↦ R y x) := by
  rw [List.isChain_iff_getElem, List.isChain_iff_getElem]
  constructor
  · intro h i hi
    have h' := h (l.length - 1 - (i + 1)) (by simp; omega)
    simp only [List.getElem_reverse] at h'
    have h1 : l.length - 1 - (l.length - 1 - (i + 1)) = i + 1 := by omega
    have h2 : l.length - 1 - (l.length - 1 - (i + 1) + 1) = i := by omega
    simpa [h1, h2] using h'
  · intro h i hi
    simp only [List.length_reverse] at hi
    simp only [List.getElem_reverse]
    have hidx : l.length - 1 - (i + 1) + 1 = l.length - 1 - i := by omega
    simpa [hidx] using h (l.length - 1 - (i + 1)) (by omega)

/-- Build a `DipathSpanningTree G` from any `ThreeLayerParentTree G`. -/
private def ThreeLayerParentTree.toDipathSpanningTree {G : Digraph V}
    (T : ThreeLayerParentTree G) : DipathSpanningTree G := by
  let tree : SimpleGraph V :=
    { Adj := fun x y ↦ x ≠ y ∧ (T.parent x = y ∨ T.parent y = x)
      symm := ⟨fun x y ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
      loopless := ⟨fun x ⟨hne, _⟩ ↦ hne rfl⟩ }
  have htree_le : tree ≤ G.toSimpleGraphInclusive := by
    intro x y ⟨hne, h⟩
    rcases h with rfl | rfl
    · exact (T.adj_undir (v := x) (fun hx ↦ hne (by rw [hx, T.parent_root]))).symm
    · exact T.adj_undir (v := y) (fun hy ↦ hne (by rw [hy, T.parent_root]))
  have hconn : tree.Connected := by
    have hreach_root : ∀ n : ℕ, ∀ v : V, T.rank v ≤ n → tree.Reachable v T.root := by
      intro n
      induction n with
      | zero =>
        intro v hv
        by_cases hvr : v = T.root
        · rw [hvr]
        · have := T.rank_parent_lt v hvr; omega
      | succ k ih =>
        intro v hv
        by_cases hvr : v = T.root
        · rw [hvr]
        · have hadj : tree.Adj v (T.parent v) := ⟨(T.parent_ne_self hvr).symm, Or.inl rfl⟩
          exact hadj.reachable.trans (ih (T.parent v) (by have := T.rank_parent_lt v hvr; omega))
    have : Nonempty V := ⟨T.root⟩
    exact SimpleGraph.Connected.mk fun u v ↦ (hreach_root (T.rank u) u le_rfl).trans
      (hreach_root (T.rank v) v le_rfl).symm
  have hacyc : tree.IsAcyclic := by
    intro v c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    let L := c.support.dropLast
    have hL_len : L.length = c.length := by simp [L, Walk.length_support]
    have hsupp_eq : c.support = L ++ [v] := by
      have hlast : c.support.getLast (Walk.support_ne_nil c) = v := Walk.getLast_support c
      exact (List.dropLast_append_getLast (Walk.support_ne_nil c)).symm.trans (by rw [hlast])
    have hL_nodup : L.Nodup := by
      cases hL : L with
      | nil => exact List.nodup_nil
      | cons x xs =>
        have hsupp2 : c.support = x :: (xs ++ [v]) := by rw [hsupp_eq, hL]; rfl
        have hxv : x = v := by
          have h0 := Walk.head_support c
          simpa [hsupp2] using h0
        have htail : c.support.tail = xs ++ [v] := by rw [hsupp2]; rfl
        have hnd : (xs ++ [v]).Nodup := htail ▸ hc.support_nodup
        rw [hxv]
        exact (List.perm_append_singleton v xs).nodup_iff.mp hnd
    have hL_ne : L ≠ [] := by intro h0; rw [h0] at hL_len; simp at hL_len; omega
    let idxSet : Finset (Fin L.length) := Finset.univ
    have hne_fin : idxSet.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨i, _, hi_max⟩ :=
      Finset.exists_max_image idxSet (fun j ↦ T.rank (L[j.val]'j.isLt)) hne_fin
    let prev : Fin L.length := ⟨(i.val + L.length - 1) % L.length, Nat.mod_lt _ (by omega)⟩
    let next : Fin L.length := ⟨(i.val + 1) % L.length, Nat.mod_lt _ (by omega)⟩
    have hprev_ne_next : prev ≠ next := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [prev, next] at hv
      have : (i.val + L.length - 1) % L.length ≠ (i.val + 1) % L.length := by
        by_cases hi0 : i.val = 0
        · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        · by_cases hil : i.val + 1 = L.length
          · rw [hil, Nat.mod_self, show i.val + L.length - 1 = L.length + (i.val - 1) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            omega
          · rw [show i.val + L.length - 1 = L.length + (i.val - 1) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
      exact this hv
    have hch_supp : c.support.IsChain tree.Adj := c.isChain_adj_support
    have hhead : L[0]'(by omega) = v := by
      have h0 : c.support[0]'(List.length_pos_of_ne_nil (Walk.support_ne_nil c)) = v := by
        rw [← List.head_eq_getElem_zero]; exact Walk.head_support c
      simpa [hsupp_eq, List.getElem_append_left (by omega : 0 < L.length)] using h0
    have hadj_cyc : ∀ j : Fin L.length,
        tree.Adj (L[j.val]'j.isLt) (L[(j.val + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
      intro j
      rw [List.isChain_iff_getElem] at hch_supp
      have h1 := hch_supp j.val (by rw [Walk.length_support]; omega)
      have hget_j : c.support[j.val]'(by rw [Walk.length_support]; omega) = L[j.val]'j.isLt := by
        simp only [hsupp_eq, List.getElem_append_left j.isLt]
      by_cases hjlast : j.val + 1 = L.length
      · have hmod : (j.val + 1) % L.length = 0 := by rw [hjlast, Nat.mod_self]
        have hget_n : c.support[j.val + 1]'(by rw [Walk.length_support]; omega) = v := by
          simp only [hsupp_eq]
          rw [List.getElem_append_right (by omega : L.length ≤ j.val + 1)]
          simp [hjlast]
        simpa [hget_j, hget_n, hmod, hhead] using h1
      · have hmod : (j.val + 1) % L.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hget_n : c.support[j.val + 1]'(by rw [Walk.length_support]; omega) =
            L[j.val + 1]'(by omega) := by
          simp only [hsupp_eq, List.getElem_append_left (by omega : j.val + 1 < L.length)]
        simpa [hget_j, hget_n, hmod] using h1
    have hadj_next : tree.Adj (L[i.val]'i.isLt) (L[next.val]'next.isLt) := hadj_cyc i
    have hadj_prev : tree.Adj (L[prev.val]'prev.isLt) (L[i.val]'i.isLt) := by
      have hmod : (prev.val + 1) % L.length = i.val := by
        dsimp only [prev]
        by_cases hi0 : i.val = 0
        · rw [hi0, zero_add]
          have h1 : (L.length - 1) % L.length = L.length - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
        · have h1 : (i.val + L.length - 1) % L.length = i.val - 1 := by
            rw [show i.val + L.length - 1 = L.length + (i.val - 1) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.isLt]
      simpa [hmod] using hadj_cyc prev
    have hpar_eq : ∀ w : Fin L.length, tree.Adj (L[i.val]'i.isLt) (L[w.val]'w.isLt) →
        L[w.val]'w.isLt = T.parent (L[i.val]'i.isLt) := by
      intro w ⟨hne, hor⟩
      rcases hor with hp | hp
      · exact hp.symm
      · exfalso
        have hwr : L[w.val]'w.isLt ≠ T.root := fun h ↦ hne (by rw [← hp, h, T.parent_root])
        have hlt := T.rank_parent_lt (L[w.val]'w.isLt) hwr
        rw [hp] at hlt
        have hle := hi_max w (Finset.mem_univ w)
        omega
    have heq1 := hpar_eq next hadj_next
    have heq2 := hpar_eq prev hadj_prev.symm
    have hval_eq : L[prev.val]'prev.isLt = L[next.val]'next.isLt := heq2.trans heq1.symm
    exact hprev_ne_next ((List.nodup_iff_injective_getElem.mp hL_nodup) hval_eq)
  refine ⟨tree, htree_le, ⟨hconn, hacyc⟩, ?_⟩
  intro u v p hp
  let L := p.support
  have hL_nodup : L.Nodup := hp.support_nodup
  have hL_ne : L ≠ [] := Walk.support_ne_nil p
  have hch : L.IsChain tree.Adj := p.isChain_adj_support
  let idxSet : Finset (Fin L.length) := Finset.univ
  have hne_fin : idxSet.Nonempty := ⟨⟨0, List.length_pos_of_ne_nil hL_ne⟩, Finset.mem_univ _⟩
  obtain ⟨m, _, hm_min⟩ :=
    Finset.exists_min_image idxSet (fun j ↦ T.rank (L[j.val]'j.isLt)) hne_fin
  have hadj_dir : ∀ i, ∀ hi : i + 1 < L.length,
      (T.parent (L[i]'(by omega)) = L[i + 1]'hi ∧
        T.rank (L[i + 1]'hi) < T.rank (L[i]'(by omega))) ∨
      (T.parent (L[i + 1]'hi) = L[i]'(by omega) ∧
        T.rank (L[i]'(by omega)) < T.rank (L[i + 1]'hi)) := by
    intro i hi
    have ⟨hne, hor⟩ := List.isChain_iff_getElem.mp hch i hi
    rcases hor with h | h
    · left
      have hnr : L[i]'(by omega) ≠ T.root := fun hr ↦ hne (by rw [← h, hr, T.parent_root])
      exact ⟨h, h ▸ T.rank_parent_lt _ hnr⟩
    · right
      have hnr : L[i + 1]'hi ≠ T.root := fun hr ↦ hne (by rw [← h, hr, T.parent_root])
      exact ⟨h, h ▸ T.rank_parent_lt _ hnr⟩
  have hno_peak : ∀ i, ∀ hi : i + 2 < L.length,
      ¬ (T.parent (L[i + 1]'(by omega)) = L[i]'(by omega) ∧
         T.parent (L[i + 1]'(by omega)) = L[i + 2]'hi) := by
    intro i hi ⟨h1, h2⟩
    have heq : L[i]'(by omega) = L[i + 2]'hi := h1.symm.trans h2
    have hfin := (List.nodup_iff_injective_getElem.mp hL_nodup)
      (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i + 2, hi⟩) heq
    have : i = i + 2 := congrArg Fin.val hfin
    omega
  have hup : ∀ i, ∀ hi : i + 1 ≤ m.val,
      T.parent (L[i]'(by omega)) = L[i + 1]'(by omega) := by
    intro i hi
    have hm_lt := m.isLt
    suffices ∀ d, ∀ j, ∀ (hjm : j + 1 + d = m.val),
        T.parent (L[j]'(by omega)) = L[j + 1]'(by omega) from
      this (m.val - (i + 1)) i (by omega)
    intro d
    induction d with
    | zero =>
      intro j hj'
      have hjm : j + 1 = m.val := by omega
      rcases hadj_dir j (by omega) with ⟨h, _⟩ | ⟨_, hlt⟩
      · exact h
      · exfalso
        have hle := hm_min ⟨j, by omega⟩ (Finset.mem_univ _)
        dsimp only at hle
        simp only [hjm] at hlt
        omega
    | succ d ih =>
      intro j hj'
      have hnext := ih (j + 1) (by omega)
      rcases hadj_dir j (by omega) with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exfalso; exact hno_peak j (by omega) ⟨h, hnext⟩
  have hdown : ∀ i, ∀ hi : i + 1 < L.length, m.val ≤ i →
      T.parent (L[i + 1]'hi) = L[i]'(by omega) := by
    intro i hi hmi
    suffices ∀ d, ∀ j, j = m.val + d → ∀ hj_lt : j + 1 < L.length,
        T.parent (L[j + 1]'hj_lt) = L[j]'(by omega) from this (i - m.val) i (by omega) hi
    intro d
    induction d with
    | zero =>
      intro j hj' hj_lt
      have hjm : j = m.val := by omega
      rcases hadj_dir j hj_lt with ⟨_, hlt⟩ | ⟨h, _⟩
      · exfalso
        have hle := hm_min ⟨j + 1, hj_lt⟩ (Finset.mem_univ _)
        dsimp only at hle
        simp only [hjm] at hle hlt
        omega
      · exact h
    | succ d ih =>
      intro j hj' hj_lt
      have hprev := ih (j - 1) (by omega) (by omega)
      have hidx : j - 1 + 1 = j := by omega
      have hidx2 : j - 1 + 2 = j + 1 := by omega
      rcases hadj_dir j hj_lt with ⟨h, _⟩ | ⟨h, _⟩
      · exfalso
        have hprev' : T.parent (L[j]'(by omega)) = L[j - 1]'(by omega) := by
          simpa [hidx] using hprev
        exact hno_peak (j - 1) (by omega) ⟨by simpa [hidx] using hprev',
          by simpa [hidx, hidx2] using h⟩
      · exact h
  let L_up := L.take (m.val + 1)
  let L_down := L.drop (m.val + 1)
  have hL_split : L_up ++ L_down = L := List.take_append_drop (m.val + 1) L
  have hLup_len : L_up.length = m.val + 1 := by
    simp [L_up, List.length_take]
  have hLup_anti : ∀ i, ∀ hi : i + 1 < L_up.length,
      T.layerTag (L_up[i + 1]'hi) ≤ T.layerTag (L_up[i]'(by omega)) := by
    intro i hi
    simp only [L_up, List.getElem_take]
    rw [hLup_len] at hi
    rw [← hup i (by omega)]
    exact T.layerTag_parent_le _
  have hLdown_mono : ∀ i, ∀ hi : i + 1 < L_down.length,
      T.layerTag (L_down[i]'(by omega)) ≤ T.layerTag (L_down[i + 1]'hi) := by
    intro i hi
    simp only [L_down, List.length_drop] at hi
    simp only [L_down, List.getElem_drop]
    have hpar := hdown (m.val + 1 + i) (by omega) (by omega)
    have hidx : m.val + 1 + i + 1 = m.val + 1 + (i + 1) := by omega
    rw [← hpar]
    simpa [hidx] using T.layerTag_parent_le (L[m.val + 1 + (i + 1)]'(by omega))
  let s_up := splitMonotoneDown T.layerTag L_up
  let s_down := splitMonotoneUp T.layerTag L_down
  refine ⟨s_up ++ s_down, ?_, ?_, ?_⟩
  · have h1 : s_up.length ≤ 3 := by
      have := List.length_filter_le (fun s : List V × Bool ↦ !s.1.isEmpty)
        [(L_up.filter (fun x ↦ decide (T.layerTag x = 3)), false),
         (L_up.filter (fun x ↦ decide (T.layerTag x = 2)), true),
         (L_up.filter (fun x ↦ decide (T.layerTag x ≤ 1)), false)]
      simpa [s_up, splitMonotoneDown] using this
    have h2 : s_down.length ≤ 3 := by
      have := List.length_filter_le (fun s : List V × Bool ↦ !s.1.isEmpty)
        [(L_down.filter (fun x ↦ decide (T.layerTag x ≤ 1)), true),
         (L_down.filter (fun x ↦ decide (T.layerTag x = 2)), false),
         (L_down.filter (fun x ↦ decide (T.layerTag x = 3)), true)]
      simpa [s_down, splitMonotoneUp] using this
    rw [List.length_append]; omega
  · have hflat_filter : ∀ (xs : List (List V × Bool)),
        ((xs.filter (fun s ↦ !s.1.isEmpty)).map Prod.fst).flatten =
          (xs.map Prod.fst).flatten := by
      intro xs
      induction xs with
      | nil => simp
      | cons a tl ih =>
        cases ha : a.1 with
        | nil => simp [ha, ih]
        | cons b bs => simp [ha, ih]
    rw [List.map_append, List.flatten_append]
    dsimp only [s_up, s_down, splitMonotoneDown, splitMonotoneUp]
    rw [hflat_filter, hflat_filter]
    have h1 := filter_append_of_monotone_down hLup_anti (fun x _ ↦ T.layerTag_le x)
    have h2 := filter_append_of_monotone_up hLdown_mono (fun x _ ↦ T.layerTag_le x)
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      ← List.append_assoc]
    rw [h1]
    simp only [List.append_assoc]
    rw [← List.append_assoc _ (List.filter (fun x ↦ decide (T.layerTag x = 2)) L_down), h2]
    exact hL_split
  · have hLup_par : L_up.IsChain (fun a b ↦ T.parent a = b ∧ a ≠ T.root) := by
      rw [List.isChain_iff_getElem]
      intro i hi
      rw [hLup_len] at hi
      simp only [L_up, List.getElem_take]
      have hp := hup i (by omega)
      have hne : (L[i]'(by omega)) ≠ (L[i + 1]'(by omega)) :=
        (List.isChain_iff_getElem.mp hch i (by omega)).1
      exact ⟨hp, fun hr ↦ hne (by rw [← hp, hr, T.parent_root])⟩
    have hLdown_par : L_down.IsChain (fun a b ↦ T.parent b = a ∧ b ≠ T.root) := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [L_down, List.length_drop] at hi
      simp only [L_down, List.getElem_drop]
      have hp := hdown (m.val + 1 + i) (by omega) (by omega)
      have hne : (L[m.val + 1 + i]'(by omega)) ≠ (L[m.val + 1 + (i + 1)]'(by omega)) := by
        simpa [Nat.add_assoc] using (List.isChain_iff_getElem.mp hch (m.val + 1 + i) (by omega)).1
      refine ⟨by simpa [Nat.add_assoc] using hp, fun hr ↦ hne ?_⟩
      have hp' : T.parent (L[m.val + 1 + (i + 1)]'(by omega)) = L[m.val + 1 + i]'(by omega) := by
        simpa [Nat.add_assoc] using hp
      rw [← hp', hr, T.parent_root]
    have hLup_eq := filter_append_of_monotone_down hLup_anti (fun x _ ↦ T.layerTag_le x)
    have hLdown_eq := filter_append_of_monotone_up hLdown_mono (fun x _ ↦ T.layerTag_le x)
    intro s hs
    rcases List.mem_append.mp hs with hs1 | hs2
    · simp only [s_up, splitMonotoneDown, List.mem_filter] at hs1
      have hne : s.1 ≠ [] := by intro h0; simp [h0] at hs1
      refine ⟨hne, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs1
      rcases hs1.1 with rfl | rfl | rfl
      · simp only [Bool.false_eq_true, ↓reduceIte, isChain_reverse_iff]
        have hch3 : (L_up.filter (fun x ↦ decide (T.layerTag x = 3))).IsChain
            (fun a b ↦ T.parent a = b ∧ a ≠ T.root) := by
          refine isChain_of_contiguous_sublist (a := [])
            (b := L_up.filter (fun x ↦ decide (T.layerTag x = 3)))
            (c := L_up.filter (fun x ↦ decide (T.layerTag x = 2)) ++
              L_up.filter (fun x ↦ decide (T.layerTag x ≤ 1))) ?_
          rw [List.nil_append, ← List.append_assoc, hLup_eq]
          exact hLup_par
        rw [List.isChain_iff_getElem] at hch3 ⊢
        intro i hi
        have htag :
            T.layerTag ((L_up.filter (fun x ↦ decide (T.layerTag x = 3)))[i]'(by omega)) = 3 := by
          have hmem := (List.mem_filter.mp
            (List.getElem_mem (l := L_up.filter (fun x ↦ decide (T.layerTag x = 3))) (n := i)
              (by omega))).2
          exact of_decide_eq_true hmem
        have ⟨hp, _⟩ := hch3 i hi
        rw [← hp]
        exact (T.adj_layer3 _ htag).1
      · simp only [↓reduceIte]
        have hch2 : (L_up.filter (fun x ↦ decide (T.layerTag x = 2))).IsChain
            (fun a b ↦ T.parent a = b ∧ a ≠ T.root) := by
          refine isChain_of_contiguous_sublist
            (a := L_up.filter (fun x ↦ decide (T.layerTag x = 3)))
            (b := L_up.filter (fun x ↦ decide (T.layerTag x = 2)))
            (c := L_up.filter (fun x ↦ decide (T.layerTag x ≤ 1))) ?_
          rw [hLup_eq]
          exact hLup_par
        rw [List.isChain_iff_getElem] at hch2 ⊢
        intro i hi
        have htag :
            T.layerTag ((L_up.filter (fun x ↦ decide (T.layerTag x = 2)))[i]'(by omega)) = 2 := by
          have hmem := (List.mem_filter.mp
            (List.getElem_mem (l := L_up.filter (fun x ↦ decide (T.layerTag x = 2))) (n := i)
              (by omega))).2
          exact of_decide_eq_true hmem
        have ⟨hp, _⟩ := hch2 i hi
        rw [← hp]
        exact (T.adj_layer2 _ htag).1
      · simp only [Bool.false_eq_true, ↓reduceIte, isChain_reverse_iff]
        have hch1 : (L_up.filter (fun x ↦ decide (T.layerTag x ≤ 1))).IsChain
            (fun a b ↦ T.parent a = b ∧ a ≠ T.root) := by
          refine isChain_of_contiguous_sublist
            (a := L_up.filter (fun x ↦ decide (T.layerTag x = 3)) ++
              L_up.filter (fun x ↦ decide (T.layerTag x = 2)))
            (b := L_up.filter (fun x ↦ decide (T.layerTag x ≤ 1))) (c := []) ?_
          rw [List.append_nil, hLup_eq]
          exact hLup_par
        rw [List.isChain_iff_getElem] at hch1 ⊢
        intro i hi
        have hle1 :
            T.layerTag ((L_up.filter (fun x ↦ decide (T.layerTag x ≤ 1)))[i]'(by omega)) ≤ 1 := by
          have hmem := (List.mem_filter.mp
            (List.getElem_mem (l := L_up.filter (fun x ↦ decide (T.layerTag x ≤ 1))) (n := i)
              (by omega))).2
          exact of_decide_eq_true hmem
        have ⟨hp, hnr⟩ := hch1 i hi
        have hne0 :
            T.layerTag ((L_up.filter (fun x ↦ decide (T.layerTag x ≤ 1)))[i]'(by omega)) ≠ 0 :=
          fun h0 ↦ hnr ((T.layerTag_zero_iff _).mp h0)
        rw [← hp]
        exact (T.adj_layer1 _ (by omega)).1
    · simp only [s_down, splitMonotoneUp, List.mem_filter] at hs2
      have hne : s.1 ≠ [] := by intro h0; simp [h0] at hs2
      refine ⟨hne, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs2
      rcases hs2.1 with rfl | rfl | rfl
      · simp only [↓reduceIte]
        have hch1 : (L_down.filter (fun x ↦ decide (T.layerTag x ≤ 1))).IsChain
            (fun a b ↦ T.parent b = a ∧ b ≠ T.root) := by
          refine isChain_of_contiguous_sublist (a := [])
            (b := L_down.filter (fun x ↦ decide (T.layerTag x ≤ 1)))
            (c := L_down.filter (fun x ↦ decide (T.layerTag x = 2)) ++
              L_down.filter (fun x ↦ decide (T.layerTag x = 3))) ?_
          rw [List.nil_append, ← List.append_assoc, hLdown_eq]
          exact hLdown_par
        rw [List.isChain_iff_getElem] at hch1 ⊢
        intro i hi
        have hle1 :
            T.layerTag ((L_down.filter (fun x ↦ decide (T.layerTag x ≤ 1)))[i + 1]'hi) ≤ 1 := by
          have hmem := (List.mem_filter.mp (List.getElem_mem hi)).2
          exact of_decide_eq_true hmem
        have ⟨hp, hnr⟩ := hch1 i hi
        have hne0 :
            T.layerTag ((L_down.filter (fun x ↦ decide (T.layerTag x ≤ 1)))[i + 1]'hi) ≠ 0 :=
          fun h0 ↦ hnr ((T.layerTag_zero_iff _).mp h0)
        rw [← hp]
        exact (T.adj_layer1 _ (by omega)).1
      · simp only [Bool.false_eq_true, ↓reduceIte, isChain_reverse_iff]
        have hch2 : (L_down.filter (fun x ↦ decide (T.layerTag x = 2))).IsChain
            (fun a b ↦ T.parent b = a ∧ b ≠ T.root) := by
          refine isChain_of_contiguous_sublist
            (a := L_down.filter (fun x ↦ decide (T.layerTag x ≤ 1)))
            (b := L_down.filter (fun x ↦ decide (T.layerTag x = 2)))
            (c := L_down.filter (fun x ↦ decide (T.layerTag x = 3))) ?_
          rw [hLdown_eq]
          exact hLdown_par
        rw [List.isChain_iff_getElem] at hch2 ⊢
        intro i hi
        have htag :
            T.layerTag ((L_down.filter (fun x ↦ decide (T.layerTag x = 2)))[i + 1]'hi) = 2 := by
          have hmem := (List.mem_filter.mp (List.getElem_mem hi)).2
          exact of_decide_eq_true hmem
        have ⟨hp, _⟩ := hch2 i hi
        rw [← hp]
        exact (T.adj_layer2 _ htag).1
      · simp only [↓reduceIte]
        have hch3 : (L_down.filter (fun x ↦ decide (T.layerTag x = 3))).IsChain
            (fun a b ↦ T.parent b = a ∧ b ≠ T.root) := by
          refine isChain_of_contiguous_sublist
            (a := L_down.filter (fun x ↦ decide (T.layerTag x ≤ 1)) ++
              L_down.filter (fun x ↦ decide (T.layerTag x = 2)))
            (b := L_down.filter (fun x ↦ decide (T.layerTag x = 3))) (c := []) ?_
          rw [List.append_nil, hLdown_eq]
          exact hLdown_par
        rw [List.isChain_iff_getElem] at hch3 ⊢
        intro i hi
        have htag :
            T.layerTag ((L_down.filter (fun x ↦ decide (T.layerTag x = 3)))[i + 1]'hi) = 3 := by
          have hmem := (List.mem_filter.mp (List.getElem_mem hi)).2
          exact of_decide_eq_true hmem
        have ⟨hp, _⟩ := hch3 i hi
        rw [← hp]
        exact (T.adj_layer3 _ htag).1

/-- BFS distance of a directed walk in `G[S]` from a source set `A` to `v`. -/
private noncomputable def distFromSet (G : Digraph V) (S A : Set V) (v : V) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, ∃ l : List V, l.length = n + 1 ∧ l.IsChain G.Adj ∧
      (∃ a ∈ A, l.head? = some a) ∧ l.getLast? = some v ∧ ∀ x ∈ l, x ∈ S then
    Nat.find h
  else
    0

private lemma exists_inNeighbor_distFromSet {G : Digraph V} {S A : Set V} {v : V}
    (hreach : ∃ a ∈ A, ReachableIn G S a v) (hvA : v ∉ A) :
    ∃ p ∈ S, G.Adj p v ∧ distFromSet G S A p < distFromSet G S A v := by
  classical
  have hex : ∃ n : ℕ, ∃ l : List V, l.length = n + 1 ∧ l.IsChain G.Adj ∧
      (∃ a ∈ A, l.head? = some a) ∧ l.getLast? = some v ∧ ∀ x ∈ l, x ∈ S := by
    rcases hreach with ⟨a, haA, h⟩
    obtain ⟨l, hch, hh, hl, hS⟩ := reachableIn_iff_exists_list.mp h
    have hne : l ≠ [] := fun h0 ↦ by simp [h0] at hh
    exact ⟨l.length - 1, l, (Nat.sub_add_cancel (List.length_pos_of_ne_nil hne)).symm, hch,
      ⟨a, haA, hh⟩, hl, hS⟩
  let d := Nat.find hex
  obtain ⟨l, hlen, hch, ⟨a, haA, hh⟩, hl, hS⟩ := Nat.find_spec hex
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    change l.length = d + 1 at hlen
    rw [hd0] at hlen
    cases l with
    | nil => simp at hlen
    | cons x tl =>
      cases tl with
      | nil =>
        simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
        exact hvA (hl ▸ hh ▸ haA)
      | cons _ _ => simp at hlen
  let p := l[d - 1]'(by omega)
  have hpS : p ∈ S := hS p (List.getElem_mem (by omega))
  have hadj : G.Adj p v := by
    have h1 := List.isChain_iff_getElem.mp hch (d - 1) (by omega)
    have hlast : l[d]'(by omega) = v := by
      have := List.getLast?_eq_getElem? (l := l)
      rw [hl, hlen, Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this.symm
    simpa [p, Nat.sub_add_cancel hd_pos, hlast] using h1
  have hp_wit : ∃ l' : List V, l'.length = (d - 1) + 1 ∧ l'.IsChain G.Adj ∧
      (∃ a' ∈ A, l'.head? = some a') ∧ l'.getLast? = some p ∧ ∀ x ∈ l', x ∈ S := by
    have htake_len : (l.take d).length = d := by
      rw [List.length_take, hlen, Nat.min_eq_left (by omega)]
    refine ⟨l.take d, by omega, ?_, ?_, ?_, fun x hx ↦ hS x (List.mem_of_mem_take hx)⟩
    · rw [List.isChain_iff_getElem] at hch ⊢
      intro k hk
      rw [htake_len] at hk
      simp only [List.getElem_take]
      exact hch k (by omega)
    · exact ⟨a, haA, by rw [List.head?_take, ite_eq_right_iff.mpr (fun _ ↦ by omega), hh]⟩
    · rw [List.getLast?_eq_getElem?, htake_len,
        List.getElem?_eq_getElem (by omega : d - 1 < (l.take d).length), List.getElem_take]
  have hex_p : ∃ n : ℕ, ∃ l' : List V, l'.length = n + 1 ∧ l'.IsChain G.Adj ∧
      (∃ a' ∈ A, l'.head? = some a') ∧ l'.getLast? = some p ∧ ∀ x ∈ l', x ∈ S := ⟨d - 1, hp_wit⟩
  have hp_dist : distFromSet G S A p ≤ d - 1 := by
    simp only [distFromSet, hex_p, ↓reduceDIte]
    exact Nat.find_min' hex_p hp_wit
  have hv_dist : distFromSet G S A v = d := by
    simp only [distFromSet, hex, ↓reduceDIte]; rfl
  exact ⟨p, hpS, hadj, by omega⟩

/-- Every digraph `H` possessing a 3-layer forward/backward/forward reachability hierarchy from a
root `r0` admits a `DipathSpanningTree H`. -/
theorem exists_dipathSpanningTree_of_threeLayers {W : Type*} (H : Digraph W) (r0 : W)
    (S1 S2 : Set W)
    (hS1 : ∀ v ∈ S1, ReachableIn H S1 r0 v)
    (hS2 : ∀ v ∈ S2, ∃ u ∈ S1, ReachableIn H S2 v u)
    (hS3 : ∀ v : W, ∃ u ∈ S2, ReachableIn H Set.univ u v) :
    Nonempty (DipathSpanningTree H) := by
  classical
  let tag : W → ℕ := fun v ↦
    if v = r0 then 0 else if v ∈ S1 then 1 else if v ∈ S2 then 2 else 3
  let d1 : W → ℕ := fun v ↦ distFromSet H S1 {r0} v
  let d2 : W → ℕ := fun v ↦ distFromSet (revDigraph H) S2 S1 v
  let d3 : W → ℕ := fun v ↦ distFromSet H Set.univ S2 v
  have hpar1 : ∀ v, tag v = 1 →
      ∃ p ∈ S1, H.Adj p v ∧ d1 p < d1 v := fun v hv ↦ by
    have hne : v ≠ r0 := fun h ↦ by simp [tag, h] at hv
    have hv1 : v ∈ S1 := by
      simp only [tag, hne, ↓reduceIte] at hv; split_ifs at hv <;> [assumption; omega; omega]
    exact exists_inNeighbor_distFromSet ⟨r0, Set.mem_singleton r0, hS1 v hv1⟩ (fun h ↦ hne h)
  have hpar2 : ∀ v, tag v = 2 →
      ∃ p ∈ S2, H.Adj v p ∧ d2 p < d2 v := fun v hv ↦ by
    have hne : v ≠ r0 := fun h ↦ by simp [tag, h] at hv
    have hv1 : v ∉ S1 := by
      simp only [tag, hne, ↓reduceIte] at hv; split_ifs at hv <;> [omega; assumption; assumption]
    have hv2 : v ∈ S2 := by
      simp only [tag, hne, hv1, ↓reduceIte] at hv; split_ifs at hv <;> [assumption; omega]
    obtain ⟨u, hu1, hvu⟩ := hS2 v hv2
    obtain ⟨p, hp2, hadj, hlt⟩ := exists_inNeighbor_distFromSet (G := revDigraph H)
      ⟨u, hu1, reachableIn_revDigraph_iff.mpr hvu⟩ hv1
    exact ⟨p, hp2, (revDigraph_adj H p v).mp hadj, hlt⟩
  have hpar3 : ∀ v, tag v = 3 →
      ∃ p, H.Adj p v ∧ d3 p < d3 v := fun v hv ↦ by
    have hne : v ≠ r0 := fun h ↦ by simp [tag, h] at hv
    have hv1 : v ∉ S1 := by
      simp only [tag, hne, ↓reduceIte] at hv; split_ifs at hv <;> [omega; assumption; assumption]
    have hv2 : v ∉ S2 := by
      simp only [tag, hne, hv1, ↓reduceIte] at hv; split_ifs at hv <;> [omega; assumption]
    obtain ⟨u, hu2, huv⟩ := hS3 v
    obtain ⟨p, _, hadj, hlt⟩ := exists_inNeighbor_distFromSet ⟨u, hu2, huv⟩ hv2
    exact ⟨p, hadj, hlt⟩
  let parent : W → W := fun v ↦
    if h1 : tag v = 1 then (hpar1 v h1).choose
    else if h2 : tag v = 2 then (hpar2 v h2).choose
    else if h3 : tag v = 3 then (hpar3 v h3).choose
    else r0
  let depth2 : W → ℕ := fun v ↦
    WellFounded.fix (InvImage.wf d2 Nat.lt_wfRel.wf)
      (fun x rec ↦
        if h2 : tag x = 2 then
          1 + rec (hpar2 x h2).choose (hpar2 x h2).choose_spec.2.2
        else d1 x) v
  have hdepth2_eq : ∀ v, depth2 v =
      if h2 : tag v = 2 then 1 + depth2 (hpar2 v h2).choose else d1 v := fun v ↦
    WellFounded.fix_eq (InvImage.wf d2 Nat.lt_wfRel.wf) _ v
  let rank : W → ℕ := fun v ↦
    WellFounded.fix (InvImage.wf d3 Nat.lt_wfRel.wf)
      (fun x rec ↦
        if h3 : tag x = 3 then
          1 + rec (hpar3 x h3).choose (hpar3 x h3).choose_spec.2
        else depth2 x) v
  have hrank_eq : ∀ v, rank v =
      if h3 : tag v = 3 then 1 + rank (hpar3 v h3).choose else depth2 v := fun v ↦
    WellFounded.fix_eq (InvImage.wf d3 Nat.lt_wfRel.wf) _ v
  refine ⟨ThreeLayerParentTree.toDipathSpanningTree
    { root := r0
      layerTag := tag
      parent := parent
      rank := rank
      layerTag_le := fun v ↦ by simp only [tag]; split_ifs <;> omega
      layerTag_zero_iff := fun v ↦ by simp only [tag]; split_ifs <;> simp [*]
      parent_root := by
        have h0 : tag r0 = 0 := by simp [tag]
        simp [parent, h0]
      rank_parent_lt := fun v hv ↦ by
        by_cases h1 : tag v = 1
        · have hp_spec := (hpar1 v h1).choose_spec
          have hpar_eq : parent v = (hpar1 v h1).choose := by simp [parent, h1]
          have hp_tag : tag (parent v) = 0 ∨ tag (parent v) = 1 := by
            simp only [hpar_eq, tag]
            split_ifs with h0 h1'
            · left; rfl
            · right; rfl
            · exact (h1' hp_spec.1).elim
            · exact (h1' hp_spec.1).elim
          rw [hrank_eq v, dite_eq_right (by omega), hdepth2_eq v, dite_eq_right (by omega),
            hrank_eq (parent v), dite_eq_right (by omega), hdepth2_eq (parent v),
            dite_eq_right (by omega), hpar_eq]
          exact hp_spec.2.2
        · by_cases h2 : tag v = 2
          · have hp_spec := (hpar2 v h2).choose_spec
            have hpar_eq : parent v = (hpar2 v h2).choose := by simp [parent, h2]
            have hp_tag : tag (parent v) ≤ 2 := by
              simp only [hpar_eq, tag]; split_ifs with h0 h1' h2'
              · omega
              · omega
              · omega
              · exact (h2' hp_spec.1).elim
            rw [hrank_eq v, dite_eq_right (by omega), hdepth2_eq v, dite_eq_left h2,
              hrank_eq (parent v), dite_eq_right (by omega), hpar_eq]
            omega
          · have h3 : tag v = 3 := by
              have h0 : tag v ≠ 0 := by
                simp only [tag, hv, ↓reduceIte]; split_ifs <;> omega
              have := (show tag v ≤ 3 by simp only [tag]; split_ifs <;> omega)
              omega
            have hpar_eq : parent v = (hpar3 v h3).choose := by simp [parent, h3]
            rw [hrank_eq v, dite_eq_left h3, hpar_eq]
            omega
      adj_layer1 := fun v h1 ↦ by
        have hp_spec := (hpar1 v h1).choose_spec
        have hpar_eq : parent v = (hpar1 v h1).choose := by simp [parent, h1]
        rw [hpar_eq]
        refine ⟨hp_spec.2.1, ?_⟩
        simp only [tag]
        split_ifs with h0 h1'
        · omega
        · omega
        · exact (h1' hp_spec.1).elim
        · exact (h1' hp_spec.1).elim
      adj_layer2 := fun v h2 ↦ by
        have hp_spec := (hpar2 v h2).choose_spec
        have hpar_eq : parent v = (hpar2 v h2).choose := by simp [parent, h2]
        rw [hpar_eq]
        refine ⟨hp_spec.2.1, ?_⟩
        simp only [tag]
        split_ifs with h0 h1' h2'
        · omega
        · omega
        · omega
        · exact (h2' hp_spec.1).elim
      adj_layer3 := fun v h3 ↦ by
        have hp_spec := (hpar3 v h3).choose_spec
        have hpar_eq : parent v = (hpar3 v h3).choose := by simp [parent, h3]
        rw [hpar_eq]
        refine ⟨hp_spec.1, ?_⟩
        simp only [tag]; split_ifs <;> omega }⟩

end DipathTree

end Papers.arxiv_2307_07222
