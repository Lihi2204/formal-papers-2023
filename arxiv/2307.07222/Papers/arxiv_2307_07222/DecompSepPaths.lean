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

public import Papers.arxiv_2307_07222.DecompositionTree

import Mathlib.Tactic.Linarith

/-!
# Separation, Unique Home Pieces, and Separator Path Partitions (Section 2)

This module proves topological separation of piece interiors by $\partial H$, the global partition
of $V(G)$ into piece separators (`DecompTree.home`), the tree-path intersection interval lemma, and
the $O(\log n)$-size forward directed-path decomposition `DecompTree.sepPaths` of each separator.

## Main definitions

* `Papers.arxiv_2307_07222.DecompTree.home`: unique piece `p` with `v ∈ sepVerts p`.
* `Papers.arxiv_2307_07222.SepPathEntry` and `Papers.arxiv_2307_07222.DecompTree.sepPaths`:
  $O(\log n)$ nonempty pairwise-disjoint forward directed paths partitioning `sepVerts p`.

## Main results

* `Papers.arxiv_2307_07222.DecompTree.edge_in_pieceVerts_of_mem_interior` and
  `walk_first_exit_mem_bdry` / `walk_last_entry_mem_bdry`: boundary separation of piece interiors.
* `Papers.arxiv_2307_07222.DecompTree.exists_unique_home`: exact global partition of `V` by
  `sepVerts`.
* `Papers.arxiv_2307_07222.treePath_inter_contiguous`: intersection of any two spanning-tree
  paths is a single contiguous interval.
* `Papers.arxiv_2307_07222.DecompTree.exists_sepPaths`: $\le 6(\mathrm{depth}+1)$ strict
  cycle-sublist directed paths covering `sepVerts p`.

## References

* Mikkel Thorup, *"Compact oracles for reachability and approximate distances in planar digraphs"*,
  Journal of the ACM **51**(6) (2004), 993--1024, Section 2.
* Shiri Chechik, Shay Mozes, Oren Weimann,
  *"Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs"*, arXiv:2307.07222 (2023).
-/

public section

namespace Papers.arxiv_2307_07222

open SimpleGraph TauCeti ChenYuPlanar

section SeparationAndHome

variable {V : Type*} {G : Digraph V}
variable {Tri : PlanarTriangulation G.toSimpleGraphInclusive} {T : DipathSpanningTree G}

/-- Every face containing a vertex `u ∈ DT.interior p` belongs to `DT.pieceFaces p`! -/
lemma DecompTree.face_mem_pieceFaces_of_mem_interior [Finite V]
    (DT : DecompTree Tri T Finset.univ) {p : PieceId} (hp : p ∈ DT.allPieces)
    {u : V} (hu : u ∈ DT.interior p) {f : Tri.Face} (huf : u ∈ Tri.faceVerts f) :
    f ∈ DT.pieceFaces p := by
  classical
  obtain ⟨hu_verts, hu_notC⟩ := DT.mem_interior_iff.mp hu
  rw [DT.mem_pieceVerts_iff] at hu_verts
  obtain ⟨f₀, hf₀_p, hu_f₀⟩ := hu_verts
  rw [DT.mem_pieceFaces_iff_ancestors hp] at hf₀_p ⊢
  intro k hk
  obtain ⟨C, hC, hside₀⟩ := hf₀_p k hk
  refine ⟨C, hC, ?_⟩
  have hSC := (DT.nodeCycle_spec hC).choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hu_not : u ∉ C :=
    hu_notC (p.take k) (mem_strictAncestors_iff.mpr
      ⟨List.take_prefix k p, fun heq ↦ by
        have := congrArg List.length heq
        rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)] at this; omega⟩) C hC
  cases hb : p[k]'hk
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hside₀ ⊢
    rcases mem_facesIn_or_facesOut Tri hSC f with hin | hout
    · exact (hu_not (vertex_mem_cycle_of_both_sides Tri hSC hin hside₀ huf hu_f₀)).elim
    · exact hout
  · simp only [hb, ↓reduceIte] at hside₀ ⊢
    rcases mem_facesIn_or_facesOut Tri hSC f with hin | hout
    · exact hin
    · exact (hu_not (vertex_mem_cycle_of_both_sides Tri hSC hside₀ hout hu_f₀ huf)).elim

/-- **Topological interior separation**: every triangulation edge incident to `u ∈ H^\circ` has
its other endpoint inside `V(H)`. -/
theorem DecompTree.edge_in_pieceVerts_of_mem_interior [Finite V]
    (DT : DecompTree Tri T Finset.univ) {p : PieceId} (hp : p ∈ DT.allPieces)
    {u w : V} (hu : u ∈ DT.interior p) (huw : Tri.M.Adj u w) :
    w ∈ DT.pieceVerts p := by
  classical
  obtain ⟨f₁, _, _, hiff⟩ := Tri.edge_incident_two_faces huw
  have hf1 : Tri.edgeOnFace f₁ u w := (hiff f₁).mpr (Or.inl rfl)
  have ⟨huf1, hwf1⟩ := mem_of_mem_cycleEdgeSet ((Tri.edgeOnFace_iff_mem_cycleEdgeSet).mp hf1)
  have hf1_p : f₁ ∈ DT.pieceFaces p := DT.face_mem_pieceFaces_of_mem_interior hp hu huf1
  exact DT.mem_pieceVerts_iff.mpr ⟨f₁, hf1_p, hwf1⟩

lemma DecompTree.adj_in_pieceVerts_of_mem_interior [Finite V]
    (DT : DecompTree Tri T Finset.univ) {p : PieceId} (hp : p ∈ DT.allPieces)
    {u w : V} (hu : u ∈ DT.interior p) (huw : G.Adj u w ∨ G.Adj w u) :
    w ∈ DT.pieceVerts p := by
  by_cases heq : u = w
  · subst heq; exact DT.interior_subset_pieceVerts p hu
  · have hM : Tri.M.Adj u w :=
      Tri.le_M (by rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]; exact ⟨heq, huw⟩)
    exact DT.edge_in_pieceVerts_of_mem_interior hp hu hM

/-- Any directed list-walk in `G` starting in `DT.interior p` and visiting a vertex outside
`DT.interior p` has a first vertex outside `DT.interior p`, and that vertex lies in `DT.bdry p`. -/
theorem DecompTree.walk_first_exit_mem_bdry [Finite V]
    (DT : DecompTree Tri T Finset.univ) {p : PieceId} (hp : p ∈ DT.allPieces)
    {l : List V} (hch : l.IsChain G.Adj) (hne : l ≠ [])
    (hhead : l.head hne ∈ DT.interior p)
    (hexit : ∃ k, ∃ hk : k < l.length, l[k]'hk ∉ DT.interior p) :
    ∃ (k : ℕ) (hk : k < l.length),
      0 < k ∧ l[k]'hk ∈ DT.bdry p ∧
      ∀ i, ∀ hi : i < k, l[i]'(lt_trans hi hk) ∈ DT.interior p := by
  classical
  let k := Nat.find hexit
  obtain ⟨hk, hk_not⟩ := Nat.find_spec hexit
  have hk0 : 0 < k := by
    by_contra h0
    have : k = 0 := by omega
    have : l[k]'hk = l.head hne := by rw [List.head_eq_getElem_zero]; congr 1
    exact hk_not (this ▸ hhead)
  have hprev_in : l[k - 1]'(by omega) ∈ DT.interior p := by
    by_contra hnot
    exact Nat.find_min hexit (show k - 1 < k by omega) ⟨by omega, hnot⟩
  have hadj : G.Adj (l[k - 1]'(by omega)) (l[k]'hk) := by
    have := List.isChain_iff_getElem.mp hch (k - 1) (by omega)
    simpa [Nat.sub_add_cancel hk0] using this
  have hmem_verts : l[k]'hk ∈ DT.pieceVerts p :=
    DT.adj_in_pieceVerts_of_mem_interior hp hprev_in (Or.inl hadj)
  have hmem_bdry : l[k]'hk ∈ DT.bdry p := by
    by_contra hnb
    exact hk_not (DT.mem_interior_iff_notMem_bdry.mpr ⟨hmem_verts, hnb⟩)
  refine ⟨k, hk, hk0, hmem_bdry, fun i hi ↦ ?_⟩
  by_contra hnot
  exact Nat.find_min hexit hi ⟨lt_trans hi hk, hnot⟩

/-- Symmetric last-entry lemma: any directed list-walk in `G` ending in `DT.interior p` and
visiting a vertex outside `DT.interior p` has a last vertex outside `DT.interior p`, which lies in
`DT.bdry p`, and every subsequent vertex stays in `DT.interior p`. -/
theorem DecompTree.walk_last_entry_mem_bdry [Finite V]
    (DT : DecompTree Tri T Finset.univ) {p : PieceId} (hp : p ∈ DT.allPieces)
    {l : List V} (hch : l.IsChain G.Adj) (hne : l ≠ [])
    (hlast : l.getLast hne ∈ DT.interior p)
    (hexit : ∃ k, ∃ hk : k < l.length, l[k]'hk ∉ DT.interior p) :
    ∃ (k : ℕ) (hk : k < l.length),
      k + 1 < l.length ∧ l[k]'hk ∈ DT.bdry p ∧
      ∀ i, ∀ hi : i < l.length, k < i → l[i]'hi ∈ DT.interior p := by
  classical
  let bad : Finset ℕ := (Finset.range l.length).filter fun k ↦
    ∃ hk : k < l.length, l[k]'hk ∉ DT.interior p
  obtain ⟨k0, hk0, hk0_not⟩ := hexit
  have hbad_ne : bad.Nonempty :=
    ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk0, hk0, hk0_not⟩⟩
  let k := bad.max' hbad_ne
  have hk_mem := Finset.mem_filter.mp (Finset.max'_mem bad hbad_ne)
  obtain ⟨hk, hk_not⟩ := hk_mem.2
  have hk_lt_last : k + 1 < l.length := by
    by_contra hge
    have heq : k = l.length - 1 := by omega
    have : l[k]'hk = l.getLast hne := by rw [List.getLast_eq_getElem]; congr 1
    exact hk_not (this ▸ hlast)
  have hafter : ∀ i, ∀ hi : i < l.length, k < i → l[i]'hi ∈ DT.interior p := by
    intro i hi hki
    by_contra hnot
    have hi_mem : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hnot⟩
    have := Finset.le_max' bad i hi_mem
    omega
  have hnext_in : l[k + 1]'hk_lt_last ∈ DT.interior p := hafter (k + 1) hk_lt_last (by omega)
  have hadj : G.Adj (l[k]'hk) (l[k + 1]'hk_lt_last) :=
    List.isChain_iff_getElem.mp hch k hk_lt_last
  have hmem_verts : l[k]'hk ∈ DT.pieceVerts p :=
    DT.adj_in_pieceVerts_of_mem_interior hp hnext_in (Or.inr hadj)
  have hmem_bdry : l[k]'hk ∈ DT.bdry p := by
    by_contra hnb
    exact hk_not (DT.mem_interior_iff_notMem_bdry.mpr ⟨hmem_verts, hnb⟩)
  exact ⟨k, hk, hk_lt_last, hmem_bdry, hafter⟩

/-- For an internal piece `p`, every `v ∈ DT.sepVerts p` belongs to BOTH children of `p`. -/
lemma DecompTree.mem_both_children_of_mem_sepVerts [Finite V]
    (DT : DecompTree Tri T Finset.univ) {p : PieceId} (hp : p ∈ DT.allPieces)
    (hnl : DT.isLeaf p = false) {v : V} (hv : v ∈ DT.sepVerts p) :
    v ∈ DT.pieceVerts (p ++ [true]) ∧ v ∈ DT.pieceVerts (p ++ [false]) := by
  classical
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp ((DT.nodeCycle_isSome_iff hp).mpr hnl)
  obtain ⟨_, _, _, _, _, hSC, _, hL, hR, _, _⟩ := DT.nodeCycle_spec hC
  rw [DT.mem_sepVerts_iff_of_nodeCycle hC] at hv
  obtain ⟨hv_int, hvC⟩ := hv
  obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hvC
  have hlen3 := hSC.2.1
  let w := C[(k + 1) % C.length]'(Nat.mod_lt _ (by omega))
  have hvw : Tri.M.Adj v w := by simpa [hvk] using hSC.2.2 k hk
  have hvwC : s(v, w) ∈ cycleEdgeSet C := ⟨k, hk, by simp [hvk, w]⟩
  obtain ⟨f₁, f₂, hfne, hiff⟩ := Tri.edge_incident_two_faces hvw
  have hf1_on : Tri.edgeOnFace f₁ v w := (hiff f₁).mpr (Or.inl rfl)
  have hf2_on : Tri.edgeOnFace f₂ v w := (hiff f₂).mpr (Or.inr rfl)
  have hv_f1 : v ∈ Tri.faceVerts f₁ :=
    (mem_of_mem_cycleEdgeSet ((Tri.edgeOnFace_iff_mem_cycleEdgeSet).mp hf1_on)).1
  have hv_f2 : v ∈ Tri.faceVerts f₂ :=
    (mem_of_mem_cycleEdgeSet ((Tri.edgeOnFace_iff_mem_cycleEdgeSet).mp hf2_on)).1
  have hf1_p : f₁ ∈ DT.pieceFaces p := DT.face_mem_pieceFaces_of_mem_interior hp hv_int hv_f1
  have hf2_p : f₂ ∈ DT.pieceFaces p := DT.face_mem_pieceFaces_of_mem_interior hp hv_int hv_f2
  rcases edge_opposite_sides_of_mem_cycleEdgeSet Tri hSC hvw hvwC hfne hf1_on hf2_on with
    ⟨h1i, h2o⟩ | ⟨h1o, h2i⟩
  · exact ⟨DT.mem_pieceVerts_iff.mpr ⟨f₁, (hL f₁).mpr ⟨hf1_p, h1i⟩, hv_f1⟩,
      DT.mem_pieceVerts_iff.mpr ⟨f₂, (hR f₂).mpr ⟨hf2_p, h2o⟩, hv_f2⟩⟩
  · exact ⟨DT.mem_pieceVerts_iff.mpr ⟨f₂, (hL f₂).mpr ⟨hf2_p, h2i⟩, hv_f2⟩,
      DT.mem_pieceVerts_iff.mpr ⟨f₁, (hR f₁).mpr ⟨hf1_p, h1o⟩, hv_f1⟩⟩

/-- For an internal piece `p`, `DT.interior p \ DT.sepVerts p` is the disjoint union of the two
child interiors `DT.interior (p ++ [true])` and `DT.interior (p ++ [false])`. -/
lemma DecompTree.interior_sdiff_sepVerts_eq_union_children [Finite V]
    (DT : DecompTree Tri T Finset.univ) {p : PieceId} (hp : p ∈ DT.allPieces)
    (hnl : DT.isLeaf p = false) :
    let _ := Classical.decEq V
    DT.interior p \ DT.sepVerts p =
      DT.interior (p ++ [true]) ∪ DT.interior (p ++ [false]) ∧
    Disjoint (DT.interior (p ++ [true])) (DT.interior (p ++ [false])) := by
  classical
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp ((DT.nodeCycle_isSome_iff hp).mpr hnl)
  obtain ⟨_, _, _, _, _, hSC, _, hL, hR, _, _⟩ := DT.nodeCycle_spec hC
  have hanc_child : ∀ b : Bool, ∀ a : PieceId,
      a ∈ strictAncestors (p ++ [b]) ↔ a ∈ strictAncestors p ∨ a = p := by
    intro b a
    simp only [mem_strictAncestors_iff]
    constructor
    · rintro ⟨⟨t, ht⟩, hne⟩
      cases t using List.reverseRecOn with
      | nil => exact (hne (by simpa using ht)).elim
      | append_singleton t' b' =>
        rw [← List.append_assoc] at ht
        have hpt := List.append_inj_left' ht (by simp)
        by_cases ht0 : t' = []
        · right; subst ht0; simpa using hpt
        · left; exact ⟨⟨t', hpt⟩, fun heq ↦ ht0 (by rw [heq] at hpt; simpa using hpt.symm)⟩
    · rintro (⟨hpre, _⟩ | rfl)
      · refine ⟨hpre.trans ⟨[b], rfl⟩, fun heq ↦ ?_⟩
        have := hpre.length_le; rw [heq] at this; simp at this
      · exact ⟨⟨[b], rfl⟩, fun heq ↦ by have := congrArg List.length heq; simp at this⟩
  have hdisj : Disjoint (DT.interior (p ++ [true])) (DT.interior (p ++ [false])) := by
    refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
    obtain ⟨hv1_v, hv1_nc⟩ := DT.mem_interior_iff.mp hv1
    obtain ⟨hv2_v, _⟩ := DT.mem_interior_iff.mp hv2
    rw [DT.mem_pieceVerts_iff] at hv1_v hv2_v
    obtain ⟨f₁, hf1, hvf1⟩ := hv1_v
    obtain ⟨f₂, hf2, hvf2⟩ := hv2_v
    have hvC : v ∈ C :=
      vertex_mem_cycle_of_both_sides Tri hSC ((hL f₁).mp hf1).2 ((hR f₂).mp hf2).2 hvf1 hvf2
    exact hv1_nc p ((hanc_child true p).mpr (Or.inr rfl)) C hC hvC
  refine ⟨?_, hdisj⟩
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_union, DT.mem_sepVerts_iff_of_nodeCycle hC,
    DT.mem_interior_iff, not_and]
  constructor
  · rintro ⟨⟨hv_p, hv_nc⟩, hv_notC⟩
    have hv_nC : v ∉ C := hv_notC ⟨hv_p, hv_nc⟩
    have hv_union : v ∈ DT.pieceVerts (p ++ [true]) ∪ DT.pieceVerts (p ++ [false]) := by
      rw [← DT.pieceVerts_eq_union_children hp hnl]; exact hv_p
    rcases Finset.mem_union.mp hv_union with hv1 | hv2
    · left
      refine ⟨hv1, fun a ha C' hC' ↦ ?_⟩
      rcases (hanc_child true a).mp ha with ha' | rfl
      · exact hv_nc a ha' C' hC'
      · rw [hC] at hC'; rw [← Option.some.inj hC']; exact hv_nC
    · right
      refine ⟨hv2, fun a ha C' hC' ↦ ?_⟩
      rcases (hanc_child false a).mp ha with ha' | rfl
      · exact hv_nc a ha' C' hC'
      · rw [hC] at hC'; rw [← Option.some.inj hC']; exact hv_nC
  · rintro (⟨hv1, hv1_nc⟩ | ⟨hv2, hv2_nc⟩)
    · have hv_p : v ∈ DT.pieceVerts p :=
        DT.pieceVerts_subset_of_prefix ⟨[true], rfl⟩
          (DT.child_mem_allPieces_of_not_isLeaf hp hnl true) hv1
      have hv_nc : ∀ a ∈ strictAncestors p, ∀ C', DT.nodeCycle a = some C' → v ∉ C' :=
        fun a ha ↦ hv1_nc a ((hanc_child true a).mpr (Or.inl ha))
      have hv_nC : v ∉ C := hv1_nc p ((hanc_child true p).mpr (Or.inr rfl)) C hC
      exact ⟨⟨hv_p, hv_nc⟩, fun _ ↦ hv_nC⟩
    · have hv_p : v ∈ DT.pieceVerts p :=
        DT.pieceVerts_subset_of_prefix ⟨[false], rfl⟩
          (DT.child_mem_allPieces_of_not_isLeaf hp hnl false) hv2
      have hv_nc : ∀ a ∈ strictAncestors p, ∀ C', DT.nodeCycle a = some C' → v ∉ C' :=
        fun a ha ↦ hv2_nc a ((hanc_child false a).mpr (Or.inl ha))
      have hv_nC : v ∉ C := hv2_nc p ((hanc_child false p).mpr (Or.inr rfl)) C hC
      exact ⟨⟨hv_p, hv_nc⟩, fun _ ↦ hv_nC⟩

/-- If two pieces `p, q` are incomparable in the decomposition tree, any vertex shared by `V(p)`
and `V(q)` lies on the cycle of `commonPrefix p q` and hence cannot lie in `DT.interior p`. -/
private lemma DecompTree.not_mem_interior_of_incomparable [Finite V]
    (DT : DecompTree Tri T Finset.univ) {p q : PieceId} (hp : p ∈ DT.allPieces)
    (hq : q ∈ DT.allPieces) (hpq : ¬ p <+: q) (hqp : ¬ q <+: p) {v : V}
    (hv_p : v ∈ DT.interior p) (hv_q : v ∈ DT.pieceVerts q) : False := by
  obtain ⟨b, hb_p, hb_q⟩ := exists_opposite_children_of_incomparable hpq hqp
  set a := commonPrefix p q
  have ha : a ∈ DT.allPieces := DT.prefix_mem_allPieces (commonPrefix_isPrefix_left p q) hp
  have hap_ne : a ≠ p := fun heq ↦ hpq (heq ▸ commonPrefix_isPrefix_right p q)
  have hnl : DT.isLeaf a = false :=
    DT.isLeaf_eq_false_of_child_mem (DT.prefix_mem_allPieces hb_p hp)
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp ((DT.nodeCycle_isSome_iff ha).mpr hnl)
  obtain ⟨_, _, _, _, _, hSC, _, hL, hR, _, _⟩ := DT.nodeCycle_spec hC
  have hv_ab : v ∈ DT.pieceVerts (a ++ [b]) :=
    DT.pieceVerts_subset_of_prefix hb_p hp (DT.interior_subset_pieceVerts p hv_p)
  have hv_anb : v ∈ DT.pieceVerts (a ++ [!b]) :=
    DT.pieceVerts_subset_of_prefix hb_q hq hv_q
  rw [DT.mem_pieceVerts_iff] at hv_ab hv_anb
  obtain ⟨f₁, hf1, hvf1⟩ := hv_ab
  obtain ⟨f₂, hf2, hvf2⟩ := hv_anb
  have hvC : v ∈ C := by
    cases b
    · exact vertex_mem_cycle_of_both_sides Tri hSC ((hL f₂).mp hf2).2 ((hR f₁).mp hf1).2 hvf2 hvf1
    · exact vertex_mem_cycle_of_both_sides Tri hSC ((hL f₁).mp hf1).2 ((hR f₂).mp hf2).2 hvf1 hvf2
  exact (DT.mem_interior_iff.mp hv_p).2 a
    (mem_strictAncestors_iff.mpr ⟨commonPrefix_isPrefix_left p q, hap_ne⟩) C hC hvC

/-- **Partition theorem**: the separator sets `DT.sepVerts p` (`p ∈ DT.allPieces`) are pairwise
disjoint and cover `V`, so every vertex `v : V` has a unique home piece `p`. -/
theorem DecompTree.exists_unique_home [Finite V] (DT : DecompTree Tri T Finset.univ) (v : V) :
    ∃! p : PieceId, p ∈ DT.allPieces ∧ v ∈ DT.sepVerts p := by
  classical
  -- Existence: walk down from `[]` maintaining `v ∈ DT.interior p`
  have hex : ∀ p ∈ DT.allPieces, v ∈ DT.interior p →
      ∃ q ∈ DT.allPieces, p <+: q ∧ v ∈ DT.sepVerts q := by
    intro p hp hv
    have haux : ∀ k : ℕ, ∀ p ∈ DT.allPieces, DT.depth - p.length ≤ k →
        v ∈ DT.interior p → ∃ q ∈ DT.allPieces, p <+: q ∧ v ∈ DT.sepVerts q := by
      intro k
      induction k with
      | zero =>
        intro p hp hlen hv
        by_cases hleaf : DT.isLeaf p = true
        · refine ⟨p, hp, List.prefix_rfl, ?_⟩
          rw [DT.sepVerts_eq_interior_of_none (DT.nodeCycle_eq_none_of_isLeaf hp hleaf)]
          exact hv
        · have hnl : DT.isLeaf p = false := Bool.eq_false_iff.mpr hleaf
          have hc := DT.child_mem_allPieces_of_not_isLeaf hp hnl true
          have hlc := DT.length_le_depth hc
          have hlp := DT.length_le_depth hp
          simp only [List.length_append, List.length_singleton] at hlc
          omega
      | succ k ih =>
        intro p hp hlen hv
        by_cases hsep : v ∈ DT.sepVerts p
        · exact ⟨p, hp, List.prefix_rfl, hsep⟩
        · have hnl : DT.isLeaf p = false := by
            by_contra hleaf
            have hlt : DT.isLeaf p = true := by cases h : DT.isLeaf p <;> simp_all
            rw [DT.sepVerts_eq_interior_of_none (DT.nodeCycle_eq_none_of_isLeaf hp hlt)] at hsep
            exact hsep hv
          have hmem_u : v ∈ DT.interior (p ++ [true]) ∪ DT.interior (p ++ [false]) := by
            rw [← (DT.interior_sdiff_sepVerts_eq_union_children hp hnl).1]
            exact Finset.mem_sdiff.mpr ⟨hv, hsep⟩
          rcases Finset.mem_union.mp hmem_u with h1 | h2
          · have hc := DT.child_mem_allPieces_of_not_isLeaf hp hnl true
            obtain ⟨q, hq, hpre, hqsep⟩ := ih (p ++ [true]) hc (by simp; omega) h1
            exact ⟨q, hq, List.IsPrefix.trans ⟨[true], rfl⟩ hpre, hqsep⟩
          · have hc := DT.child_mem_allPieces_of_not_isLeaf hp hnl false
            obtain ⟨q, hq, hpre, hqsep⟩ := ih (p ++ [false]) hc (by simp; omega) h2
            exact ⟨q, hq, List.IsPrefix.trans ⟨[false], rfl⟩ hpre, hqsep⟩
    exact haux (DT.depth - p.length) p hp le_rfl hv
  have hv_root : v ∈ DT.interior [] := DT.mem_interior_root v
  obtain ⟨p, hp, _, hv_p⟩ := hex [] DT.root_mem_allPieces hv_root
  refine ⟨p, ⟨hp, hv_p⟩, fun q ⟨hq, hv_q⟩ ↦ ?_⟩
  by_contra hne
  have hv_int_p : v ∈ DT.interior p := DT.sepVerts_subset_interior p hv_p
  have hv_int_q : v ∈ DT.interior q := DT.sepVerts_subset_interior q hv_q
  by_cases hpq : p <+: q
  · -- `p` is a strict ancestor of `q`, so `p` is internal and `v ∈ C(p)` contradicts `v ∈ int q`
    obtain ⟨b, hb⟩ := exists_child_prefix_of_strictPrefix hpq (Ne.symm hne)
    have hnl : DT.isLeaf p = false :=
      DT.isLeaf_eq_false_of_child_mem (DT.prefix_mem_allPieces hb hq)
    obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp ((DT.nodeCycle_isSome_iff hp).mpr hnl)
    rw [DT.mem_sepVerts_iff_of_nodeCycle hC] at hv_p
    exact (DT.mem_interior_iff.mp hv_int_q).2 p
      (mem_strictAncestors_iff.mpr ⟨hpq, Ne.symm hne⟩) C hC hv_p.2
  · by_cases hqp : q <+: p
    · obtain ⟨b, hb⟩ := exists_child_prefix_of_strictPrefix hqp hne
      have hnl : DT.isLeaf q = false :=
        DT.isLeaf_eq_false_of_child_mem (DT.prefix_mem_allPieces hb hp)
      obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp ((DT.nodeCycle_isSome_iff hq).mpr hnl)
      rw [DT.mem_sepVerts_iff_of_nodeCycle hC] at hv_q
      exact (DT.mem_interior_iff.mp hv_int_p).2 q
        (mem_strictAncestors_iff.mpr ⟨hqp, hne⟩) C hC hv_q.2
    · exact DT.not_mem_interior_of_incomparable hp hq hpq hqp hv_int_p
        (DT.interior_subset_pieceVerts q hv_int_q)

/-- The unique piece `p ∈ DT.allPieces` such that `v ∈ DT.sepVerts p`. -/
noncomputable def DecompTree.home [Finite V] (DT : DecompTree Tri T Finset.univ) (v : V) :
    PieceId :=
  (DT.exists_unique_home v).choose

lemma DecompTree.home_mem_allPieces [Finite V] (DT : DecompTree Tri T Finset.univ) (v : V) :
    DT.home v ∈ DT.allPieces :=
  (DT.exists_unique_home v).choose_spec.1.1

lemma DecompTree.mem_sepVerts_home [Finite V] (DT : DecompTree Tri T Finset.univ) (v : V) :
    v ∈ DT.sepVerts (DT.home v) :=
  (DT.exists_unique_home v).choose_spec.1.2

lemma DecompTree.eq_home_of_mem_sepVerts [Finite V] (DT : DecompTree Tri T Finset.univ)
    {p : PieceId} (hp : p ∈ DT.allPieces) {v : V} (hv : v ∈ DT.sepVerts p) :
    p = DT.home v :=
  (DT.exists_unique_home v).choose_spec.2 p ⟨hp, hv⟩

/-- Every weak ancestor `p` of `DT.home v` contains `v` in its interior `DT.interior p`. -/
lemma DecompTree.mem_interior_of_prefix_home [Finite V] (DT : DecompTree Tri T Finset.univ)
    {p : PieceId} {v : V} (hpre : p <+: DT.home v) :
    v ∈ DT.interior p := by
  have hvh := DT.sepVerts_subset_interior (DT.home v) (DT.mem_sepVerts_home v)
  obtain ⟨hv_v, hv_nc⟩ := DT.mem_interior_iff.mp hvh
  refine DT.mem_interior_iff.mpr
    ⟨DT.pieceVerts_subset_of_prefix hpre (DT.home_mem_allPieces v) hv_v, fun a ha C hC ↦ ?_⟩
  obtain ⟨hap, hne⟩ := mem_strictAncestors_iff.mp ha
  refine hv_nc a (mem_strictAncestors_iff.mpr ⟨hap.trans hpre, fun heq ↦ ?_⟩) C hC
  have h1 := hap.length_le; have h2 := hpre.length_le; rw [← heq] at h2
  exact hne (List.IsPrefix.eq_of_length hap (le_antisymm h1 h2))

/-- Conversely, `v ∈ DT.interior p` implies `p <+: DT.home v`! -/
lemma DecompTree.prefix_home_of_mem_interior [Finite V] (DT : DecompTree Tri T Finset.univ)
    {p : PieceId} (hp : p ∈ DT.allPieces) {v : V} (hv : v ∈ DT.interior p) :
    p <+: DT.home v := by
  by_contra hnot
  have hvh := DT.sepVerts_subset_interior (DT.home v) (DT.mem_sepVerts_home v)
  by_cases hhp : DT.home v <+: p
  · have hne : DT.home v ≠ p := fun heq ↦ hnot (heq ▸ List.prefix_rfl)
    obtain ⟨b, hb⟩ := exists_child_prefix_of_strictPrefix hhp hne
    have hnl : DT.isLeaf (DT.home v) = false :=
      DT.isLeaf_eq_false_of_child_mem (DT.prefix_mem_allPieces hb hp)
    obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp
      ((DT.nodeCycle_isSome_iff (DT.home_mem_allPieces v)).mpr hnl)
    have hv_sep := DT.mem_sepVerts_home v
    rw [DT.mem_sepVerts_iff_of_nodeCycle hC] at hv_sep
    exact (DT.mem_interior_iff.mp hv).2 (DT.home v)
      (mem_strictAncestors_iff.mpr ⟨hhp, hne⟩) C hC hv_sep.2
  · exact DT.not_mem_interior_of_incomparable hp (DT.home_mem_allPieces v) hnot hhp hv
      (DT.interior_subset_pieceVerts _ hvh)

lemma DecompTree.mem_interior_iff_prefix_home [Finite V] (DT : DecompTree Tri T Finset.univ)
    {p : PieceId} (hp : p ∈ DT.allPieces) {v : V} :
    v ∈ DT.interior p ↔ p <+: DT.home v :=
  ⟨DT.prefix_home_of_mem_interior hp, DT.mem_interior_of_prefix_home⟩

/-- Exact characterization of `v ∈ DT.bdry p`: `v ∈ V(p)` and `home v` is a strict ancestor of `p`.
-/
lemma DecompTree.mem_bdry_iff_home_strictPrefix [Finite V] (DT : DecompTree Tri T Finset.univ)
    {p : PieceId} (hp : p ∈ DT.allPieces) {v : V} :
    v ∈ DT.bdry p ↔ v ∈ DT.pieceVerts p ∧ DT.home v ∈ strictAncestors p := by
  classical
  constructor
  · intro hvb
    have hv_p : v ∈ DT.pieceVerts p := (DT.mem_bdry_iff.mp hvb).1
    have hnot_int : v ∉ DT.interior p := fun hi ↦ (DT.mem_interior_iff_notMem_bdry.mp hi).2 hvb
    refine ⟨hv_p, mem_strictAncestors_iff.mpr ⟨?_, ?_⟩⟩
    · by_contra hnot
      have hnp : ¬ p <+: DT.home v := fun h ↦ hnot_int (DT.mem_interior_of_prefix_home h)
      exact DT.not_mem_interior_of_incomparable (DT.home_mem_allPieces v) hp hnot hnp
        (DT.sepVerts_subset_interior _ (DT.mem_sepVerts_home v)) hv_p
    · intro heq
      exact hnot_int (DT.mem_interior_of_prefix_home (heq ▸ List.prefix_rfl))
  · rintro ⟨hv_p, hanc⟩
    obtain ⟨hhp, hne⟩ := mem_strictAncestors_iff.mp hanc
    obtain ⟨b, hb⟩ := exists_child_prefix_of_strictPrefix hhp hne
    have hnl : DT.isLeaf (DT.home v) = false :=
      DT.isLeaf_eq_false_of_child_mem (DT.prefix_mem_allPieces hb hp)
    obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp
      ((DT.nodeCycle_isSome_iff (DT.home_mem_allPieces v)).mpr hnl)
    have hv_sep := DT.mem_sepVerts_home v
    rw [DT.mem_sepVerts_iff_of_nodeCycle hC] at hv_sep
    exact DT.mem_bdry_iff.mpr ⟨hv_p, DT.home v, hanc, C, hC, hv_sep.2⟩

/-- For every `p ∈ DT.allPieces` and `q ∈ DT.allPieces`, `DT.sepVerts q` is either contained in
`DT.interior p` (when `p <+: q`) or disjoint from `DT.interior p` (otherwise). -/
lemma DecompTree.sepVerts_subset_or_disjoint_interior [Finite V]
    (DT : DecompTree Tri T Finset.univ) {p q : PieceId}
    (hp : p ∈ DT.allPieces) (hq : q ∈ DT.allPieces) :
    (p <+: q ∧ DT.sepVerts q ⊆ DT.interior p) ∨
    (¬ p <+: q ∧ Disjoint (DT.sepVerts q) (DT.interior p)) := by
  by_cases hpq : p <+: q
  · left
    refine ⟨hpq, fun v hv ↦ ?_⟩
    have hqv : q = DT.home v := DT.eq_home_of_mem_sepVerts hq hv
    exact DT.mem_interior_of_prefix_home (hqv ▸ hpq)
  · right
    refine ⟨hpq, Finset.disjoint_left.mpr fun v hvq hvp ↦ ?_⟩
    have hqv : q = DT.home v := DT.eq_home_of_mem_sepVerts hq hvq
    exact hpq (hqv ▸ DT.prefix_home_of_mem_interior hp hvp)

/-- For every `v ∈ DT.pieceVerts p`, `DT.home v` is comparable with `p` (`home v <+: p` or
`p <+: home v`). -/
lemma DecompTree.home_comparable_of_mem_pieceVerts [Finite V]
    (DT : DecompTree Tri T Finset.univ) {p : PieceId} (hp : p ∈ DT.allPieces)
    {v : V} (hv : v ∈ DT.pieceVerts p) :
    p <+: DT.home v ∨ (DT.home v <+: p ∧ DT.home v ≠ p) := by
  by_cases hint : v ∈ DT.interior p
  · exact Or.inl (DT.prefix_home_of_mem_interior hp hint)
  · have hvb : v ∈ DT.bdry p := by
      by_contra hnb
      exact hint (DT.mem_interior_iff_notMem_bdry.mpr ⟨hv, hnb⟩)
    exact Or.inr (mem_strictAncestors_iff.mp ((DT.mem_bdry_iff_home_strictPrefix hp).mp hvb).2)

/-- For any internal piece `p`, if `f ∉ C(p)` and `p ++ [b_f] <+: DT.home f`, then
`f ∉ DT.pieceVerts (p ++ [!b_f])`. -/
lemma DecompTree.notMem_other_child_of_child_prefix_home [Finite V]
    (DT : DecompTree Tri T Finset.univ) {p : PieceId} (hp : p ∈ DT.allPieces)
    (hnl : DT.isLeaf p = false) {b : Bool} {f : V} (hf : p ++ [b] <+: DT.home f) :
    f ∉ DT.pieceVerts (p ++ [!b]) := by
  intro hf_other
  have hnb := DT.child_mem_allPieces_of_not_isLeaf hp hnl (!b)
  rcases DT.home_comparable_of_mem_pieceVerts hnb hf_other with h1 | ⟨h2, _⟩
  · have hsub : commonPrefix (p ++ [b]) (p ++ [!b]) = p := commonPrefix_append_opposite p b
    have hpre : p ++ [b] <+: p ++ [!b] ∨ p ++ [!b] <+: p ++ [b] := by
      obtain ⟨t1, ht1⟩ := hf; obtain ⟨t2, ht2⟩ := h1
      have heq : (p ++ [b]) ++ t1 = (p ++ [!b]) ++ t2 := ht1.trans ht2.symm
      simp only [List.append_assoc, List.cons_append, List.nil_append] at heq
      have htail := List.append_cancel_left heq
      have hbeq : b = !b := (List.cons.inj htail).1
      cases b <;> simp at hbeq
    rcases hpre with h | h
    · have hc : p ++ [b] <+: commonPrefix (p ++ [b]) (p ++ [!b]) :=
        isPrefix_commonPrefix_iff.mpr ⟨List.prefix_rfl, h⟩
      rw [hsub] at hc
      have := hc.length_le; simp at this
    · have hc : p ++ [!b] <+: commonPrefix (p ++ [b]) (p ++ [!b]) :=
        isPrefix_commonPrefix_iff.mpr ⟨h, List.prefix_rfl⟩
      rw [hsub] at hc
      have := hc.length_le; simp at this
  · have h2len := h2.length_le
    simp only [List.length_append, List.length_singleton] at h2len
    have heq : p ++ [b] = DT.home f :=
      List.IsPrefix.eq_of_length hf (le_antisymm hf.length_le (by simp; omega))
    rw [← heq] at h2
    have h2' := List.IsPrefix.eq_of_length h2 (by simp)
    have htail := List.append_cancel_left h2'
    have hbeq : b = !b := (List.cons.inj htail).1
    cases b <;> simp at hbeq

end SeparationAndHome

section TreePathIntersectionAndSepPaths

variable {V : Type*} {G : Digraph V}
variable {Tri : PlanarTriangulation G.toSimpleGraphInclusive} {T : DipathSpanningTree G}

/-- **Tree-path intersection interval lemma**: for any two simple paths `p₁, p₂` in a tree
`T.tree`, the set of indices along `p₁.support` belonging to `p₂.support` is a contiguous
interval! -/
theorem treePath_inter_contiguous {u₁ v₁ u₂ v₂ : V}
    (p₁ : T.tree.Walk u₁ v₁) (hp₁ : p₁.IsPath)
    (p₂ : T.tree.Walk u₂ v₂) (hp₂ : p₂.IsPath)
    {i j k : ℕ} (hi : i < p₁.support.length) (hk : k < p₁.support.length)
    (hij : i ≤ j) (hjk : j ≤ k)
    (hmi : p₁.support[i]'hi ∈ p₂.support) (hmk : p₁.support[k]'hk ∈ p₂.support) :
    p₁.support[j]'(by omega) ∈ p₂.support := by
  classical
  set a := p₁.support[i]'hi
  set b := p₁.support[k]'hk
  set c := p₁.support[j]'(by omega)
  have ha1 : a ∈ p₁.support := List.getElem_mem hi
  have hb1 : b ∈ p₁.support := List.getElem_mem hk
  -- Extract the simple subpath `q₁` of `p₁` from `a` to `b`
  have hsupp_d : p₁.support =
      (p₁.takeUntil a ha1).support.dropLast ++ (p₁.dropUntil a ha1).support := by
    have hts := congrArg Walk.support (p₁.take_spec ha1)
    rw [Walk.support_append] at hts
    have hne_t : (p₁.takeUntil a ha1).support ≠ [] := Walk.support_ne_nil _
    have hne_d : (p₁.dropUntil a ha1).support ≠ [] := Walk.support_ne_nil _
    have hdt : (p₁.takeUntil a ha1).support =
        (p₁.takeUntil a ha1).support.dropLast ++ [a] :=
      calc (p₁.takeUntil a ha1).support
          = (p₁.takeUntil a ha1).support.dropLast ++
              [(p₁.takeUntil a ha1).support.getLast hne_t] :=
              (List.dropLast_append_getLast hne_t).symm
        _ = (p₁.takeUntil a ha1).support.dropLast ++ [a] := by rw [Walk.getLast_support]
    have hdh : (p₁.dropUntil a ha1).support =
        a :: (p₁.dropUntil a ha1).support.tail :=
      calc (p₁.dropUntil a ha1).support
          = (p₁.dropUntil a ha1).support.head hne_d :: (p₁.dropUntil a ha1).support.tail :=
              (List.cons_head_tail hne_d).symm
        _ = a :: (p₁.dropUntil a ha1).support.tail := by rw [Walk.head_support]
    exact hts.symm.trans ((congrArg (· ++ (p₁.dropUntil a ha1).support.tail) hdt).trans
      ((List.append_assoc _ _ _).trans
        (congrArg ((p₁.takeUntil a ha1).support.dropLast ++ ·) hdh.symm)))
  have hnd := hp₁.support_nodup
  have hlen_t : (p₁.takeUntil a ha1).support.length = i + 1 := by
    have hpre : (p₁.takeUntil a ha1).support <+: p₁.support := by
      have := congrArg Walk.support (p₁.take_spec ha1)
      rw [Walk.support_append] at this
      exact ⟨_, this⟩
    have hpos : 0 < (p₁.takeUntil a ha1).support.length := by simp
    have hget : p₁.support[(p₁.takeUntil a ha1).support.length - 1]'(by
        have := hpre.length_le; omega) = a := by
      rw [← hpre.getElem (by omega), ← List.getLast_eq_getElem (Walk.support_ne_nil _),
        Walk.getLast_support]
    have := (List.Nodup.getElem_inj_iff hnd).mp hget
    omega
  have hdl_len : (p₁.takeUntil a ha1).support.dropLast.length = i := by
    rw [List.length_dropLast, hlen_t]; omega
  have hget_b : (p₁.dropUntil a ha1).support[k - i]'(by
      have := congrArg List.length hsupp_d; rw [List.length_append, hdl_len] at this; omega) =
        b := by
    have h1 := congrArg (fun l ↦ l[k]?) hsupp_d
    rw [List.getElem?_eq_getElem hk, List.getElem?_append_right (by omega), hdl_len,
      List.getElem?_eq_getElem (by
        have := congrArg List.length hsupp_d; rw [List.length_append,
          hdl_len] at this; omega)] at h1
    exact Option.some.inj h1.symm
  have hb_drop1 : b ∈ (p₁.dropUntil a ha1).support := hget_b ▸ List.getElem_mem _
  -- Similarly `c` lies in the support of `q₁ := (p₁.dropUntil a ha1).takeUntil b hb_drop1`!
  let q₁ : T.tree.Walk a b := (p₁.dropUntil a ha1).takeUntil b hb_drop1
  have hq₁_path : q₁.IsPath := (hp₁.dropUntil ha1).takeUntil hb_drop1
  have hc_in_q1 : c ∈ q₁.support := by
    have hnd_d : (p₁.dropUntil a ha1).support.Nodup := (hp₁.dropUntil ha1).support_nodup
    have hget_c : (p₁.dropUntil a ha1).support[j - i]'(by
        have := congrArg List.length hsupp_d; rw [List.length_append, hdl_len] at this; omega) =
          c := by
      have h1 := congrArg (fun l ↦ l[j]?) hsupp_d
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_append_right (by omega), hdl_len,
        List.getElem?_eq_getElem (by
          have := congrArg List.length hsupp_d; rw [List.length_append,
            hdl_len] at this; omega)] at h1
      exact Option.some.inj h1.symm
    have hpre_q : q₁.support <+: (p₁.dropUntil a ha1).support := by
      have := congrArg Walk.support ((p₁.dropUntil a ha1).take_spec hb_drop1)
      rw [Walk.support_append] at this
      exact ⟨_, this⟩
    have hlen_q : q₁.support.length = k - i + 1 := by
      have hpos : 0 < q₁.support.length := by simp
      have hget : (p₁.dropUntil a ha1).support[q₁.support.length - 1]'(by
          have := hpre_q.length_le; omega) = b := by
        rw [← hpre_q.getElem (by omega), ← List.getLast_eq_getElem (Walk.support_ne_nil _),
          Walk.getLast_support]
      have := (List.Nodup.getElem_inj_iff hnd_d).mp (hget.trans hget_b.symm)
      omega
    have hj_lt_q : j - i < q₁.support.length := by omega
    have : q₁.support[j - i]'hj_lt_q = c := by
      rw [hpre_q.getElem hj_lt_q, hget_c]
    exact this ▸ List.getElem_mem hj_lt_q
  -- Extract a simple walk `q₂ : T.tree.Walk a b` whose support is contained in `p₂.support`
  obtain ⟨ia, hia, hget_ia⟩ := List.getElem_of_mem hmi
  obtain ⟨ib, hib, hget_ib⟩ := List.getElem_of_mem hmk
  have hex_q2 : ∃ q₂ : T.tree.Walk a b, q₂.IsPath ∧ ∀ w ∈ q₂.support, w ∈ p₂.support := by
    -- Either `b ∈ (p₂.dropUntil a hmi).support` or `a ∈ (p₂.dropUntil b hmk).support`!
    by_cases hbd : b ∈ (p₂.dropUntil a hmi).support
    · refine ⟨(p₂.dropUntil a hmi).takeUntil b hbd, (hp₂.dropUntil hmi).takeUntil hbd,
        fun w hw ↦ ?_⟩
      exact Walk.support_dropUntil_subset_support _ hmi
        (Walk.support_takeUntil_subset_support _ hbd hw)
    · have had : a ∈ (p₂.dropUntil b hmk).support := by
        have hb_t : b ∈ (p₂.takeUntil a hmi).support := by
          have := congrArg Walk.support (p₂.take_spec hmi)
          rw [Walk.support_append] at this
          have hmem : b ∈ (p₂.takeUntil a hmi).support ++ (p₂.dropUntil a hmi).support.tail := by
            rw [this]; exact hmk
          rcases List.mem_append.mp hmem with h1 | h2
          · exact h1
          · exact (hbd (List.mem_of_mem_tail h2)).elim
        by_contra hna
        have ha_t : a ∈ (p₂.takeUntil b hmk).support := by
          have := congrArg Walk.support (p₂.take_spec hmk)
          rw [Walk.support_append] at this
          have hmem : a ∈ (p₂.takeUntil b hmk).support ++ (p₂.dropUntil b hmk).support.tail := by
            rw [this]; exact hmi
          rcases List.mem_append.mp hmem with h1 | h2
          · exact h1
          · exact (hna (List.mem_of_mem_tail h2)).elim
        have hab : a = b := by
          have hpre_a : (p₂.takeUntil a hmi).support <+: p₂.support := by
            have := congrArg Walk.support (p₂.take_spec hmi)
            rw [Walk.support_append] at this; exact ⟨_, this⟩
          have hpre_b : (p₂.takeUntil b hmk).support <+: p₂.support := by
            have := congrArg Walk.support (p₂.take_spec hmk)
            rw [Walk.support_append] at this; exact ⟨_, this⟩
          have hnd2 := hp₂.support_nodup
          have hlen_a : (p₂.takeUntil a hmi).support.length = ia + 1 := by
            have hpos : 0 < (p₂.takeUntil a hmi).support.length := by simp
            have hget : p₂.support[(p₂.takeUntil a hmi).support.length - 1]'(by
                have := hpre_a.length_le; omega) = a := by
              rw [← hpre_a.getElem (by omega), ← List.getLast_eq_getElem (Walk.support_ne_nil _),
                Walk.getLast_support]
            have := (List.Nodup.getElem_inj_iff hnd2).mp (hget.trans hget_ia.symm)
            omega
          have hlen_b : (p₂.takeUntil b hmk).support.length = ib + 1 := by
            have hpos : 0 < (p₂.takeUntil b hmk).support.length := by simp
            have hget : p₂.support[(p₂.takeUntil b hmk).support.length - 1]'(by
                have := hpre_b.length_le; omega) = b := by
              rw [← hpre_b.getElem (by omega), ← List.getLast_eq_getElem (Walk.support_ne_nil _),
                Walk.getLast_support]
            have := (List.Nodup.getElem_inj_iff hnd2).mp (hget.trans hget_ib.symm)
            omega
          obtain ⟨ja, hja, hja_eq⟩ := List.getElem_of_mem ha_t
          obtain ⟨jb, hjb, hjb_eq⟩ := List.getElem_of_mem hb_t
          have h1 := (List.Nodup.getElem_inj_iff hnd2).mp
            ((hpre_b.getElem hja).symm.trans (hja_eq.trans hget_ia.symm))
          have h2 := (List.Nodup.getElem_inj_iff hnd2).mp
            ((hpre_a.getElem hjb).symm.trans (hjb_eq.trans hget_ib.symm))
          have hiab : ia = ib := by omega
          rw [← hget_ia, ← hget_ib]; congr 1
        rw [← hab] at hbd
        exact hbd (Walk.start_mem_support _)
      refine ⟨((p₂.dropUntil b hmk).takeUntil a had).reverse,
        ((hp₂.dropUntil hmk).takeUntil had).reverse, fun w hw ↦ ?_⟩
      rw [Walk.support_reverse, List.mem_reverse] at hw
      exact Walk.support_dropUntil_subset_support _ hmk
        (Walk.support_takeUntil_subset_support _ had hw)
  obtain ⟨q₂, hq₂_path, hq₂_sub⟩ := hex_q2
  have hq_eq : q₁ = q₂ := (T.isTree.existsUnique_path a b).unique hq₁_path hq₂_path
  exact hq₂_sub c (hq_eq ▸ hc_in_q1)

/-- Convert a reversed contiguous slice of `C` into a forward `DirectedPath G` that is a contiguous
sublist of `C.reverse`. -/
private lemma directedPath_of_slice {C : List V} (hC : IsSimpleCycle Tri.M C)
    {s : List V} {fwd : Bool}
    (hsub : ∃ off, off + s.length ≤ C.length ∧
      ∀ i, ∀ hi : i < s.length, ∀ hbound : off + i < C.length, C[off + i]'hbound = s[i]'hi)
    (hlen_lt : s.length < C.length)
    (hch : if fwd then s.IsChain G.Adj else s.reverse.IsChain G.Adj) :
    ∃ (P : DirectedPath G) (C' : List V) (off' : ℕ),
      (C' = C ∨ C' = C.reverse) ∧
      P.verts.length = s.length ∧
      (∀ v, v ∈ P.verts ↔ v ∈ s) ∧
      P.verts.length < C'.length ∧
      off' + P.verts.length ≤ C'.length ∧
      ∀ i, ∀ hi : i < P.verts.length, ∀ hbound : off' + i < C'.length,
        C'[off' + i]'hbound = P.verts[i]'hi := by
  obtain ⟨off, hoff, hget⟩ := hsub
  have hs_nd : s.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hCeq : C[off + i]'(by omega) = C[off + j]'(by omega) := by
      rw [hget i hi (by omega), hget j hj (by omega)]; exact heq
    have := (List.Nodup.getElem_inj_iff hC.1).mp hCeq
    exact Fin.ext (by dsimp at *; omega)
  cases fwd
  · simp only [Bool.false_eq_true, ↓reduceIte] at hch
    refine ⟨⟨s.reverse, List.nodup_reverse.mpr hs_nd, hch⟩, C.reverse,
      C.length - (off + s.length), Or.inr rfl, List.length_reverse,
      fun v ↦ List.mem_reverse, by simp [hlen_lt], by simp; omega, fun i hi hbound ↦ ?_⟩
    simp only [List.length_reverse] at hi
    rw [List.getElem_reverse, List.getElem_reverse]
    have hidx : C.length - 1 - (C.length - (off + s.length) + i) = off + (s.length - 1 - i) := by
      omega
    simpa [hidx] using hget (s.length - 1 - i) (by omega) (by omega)
  · simp only [↓reduceIte] at hch
    exact ⟨⟨s, hs_nd, hch⟩, C, off, Or.inl rfl, rfl, fun _ ↦ Iff.rfl, hlen_lt, hoff, hget⟩

/-- Helper: given a `DirectedPath G` embedded as a contiguous sublist of a simple cycle `C'`
(which is `C(p)` or `C(p).reverse` for an internal piece `p`), every contiguous run of
`P.verts \ ⋃_{a < p} C(a)` is either completely inside `DT.pieceVerts p` or completely disjoint
from `DT.pieceVerts p`. -/
private lemma run_uniform_in_pieceVerts [Finite V] (DT : DecompTree Tri T Finset.univ)
    {p : PieceId} (hp : p ∈ DT.allPieces)
    {r : List V} (hch : r.IsChain G.Adj)
    (hnotC : ∀ v ∈ r, ∀ a ∈ strictAncestors p, ∀ C, DT.nodeCycle a = some C → v ∉ C)
    {v₀ : V} (hv₀ : v₀ ∈ r) (hv₀_p : v₀ ∈ DT.pieceVerts p) :
    ∀ v ∈ r, v ∈ DT.interior p := by
  intro v hv
  obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem hv₀
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hstep : ∀ k, ∀ hk : k + 1 < r.length,
      (r[k]'(by omega) ∈ DT.interior p ↔ r[k + 1]'hk ∈ DT.interior p) := by
    intro k hk
    have hadj : G.Adj (r[k]'(by omega)) (r[k + 1]'hk) := List.isChain_iff_getElem.mp hch k hk
    constructor
    · intro h1
      exact DT.mem_interior_iff.mpr
        ⟨DT.adj_in_pieceVerts_of_mem_interior hp h1 (Or.inl hadj),
          hnotC _ (List.getElem_mem hk)⟩
    · intro h2
      exact DT.mem_interior_iff.mpr
        ⟨DT.adj_in_pieceVerts_of_mem_interior hp h2 (Or.inr hadj),
          hnotC _ (List.getElem_mem (by omega))⟩
  have h0_int : r[i₀]'hi₀ ∈ DT.interior p :=
    DT.mem_interior_iff.mpr ⟨hv₀_p, hnotC _ (List.getElem_mem hi₀)⟩
  have hwalk : ∀ a b, ∀ ha : a < r.length, ∀ hb : b < r.length, a ≤ b →
      (r[a]'ha ∈ DT.interior p ↔ r[b]'hb ∈ DT.interior p) := by
    intro a b ha hb hab
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; rfl
    | succ b' ih =>
      by_cases hab' : a ≤ b'
      · exact (ih (by omega) hab').trans (hstep b' hb)
      · have : a = b' + 1 := by omega
        subst this; rfl
  rcases le_total i₀ i with hle | hle
  · exact (hwalk i₀ i hi₀ hi hle).mp h0_int
  · exact (hwalk i i₀ hi hi₀ hle).mpr h0_int

/-- Exact specification of a separator path decomposition at piece `p`. -/
structure SepPathEntry (Tri : PlanarTriangulation G.toSimpleGraphInclusive)
    (T : DipathSpanningTree G) (DT : DecompTree Tri T Finset.univ) (p : PieceId) where
  /-- Forward directed path in `G` whose vertices lie in `DT.sepVerts p`. -/
  path : DirectedPath G
  nonempty : 0 < path.verts.length
  subset_sepVerts : ∀ v ∈ path.verts, v ∈ DT.sepVerts p
  /-- At an internal piece `p` with cycle `C`, `path` is a strict contiguous sublist of `C` or
  `C.reverse`. -/
  embed_in_cycle : ∀ C, DT.nodeCycle p = some C →
    ∃ (C' : List V) (off : ℕ),
      (C' = C ∨ C' = C.reverse) ∧
      path.verts.length < C'.length ∧
      off + path.verts.length ≤ C'.length ∧
      ∀ i, ∀ hi : i < path.verts.length, ∀ hbound : off + i < C'.length,
        C'[off + i]'hbound = path.verts[i]'hi

/-- Construct the $O(\log n)$-size list of pairwise-disjoint nonempty forward `DirectedPath G`s
partitioning `DT.sepVerts p`. -/
theorem DecompTree.exists_sepPaths [Finite V] (DT : DecompTree Tri T Finset.univ)
    {p : PieceId} (hp : p ∈ DT.allPieces) :
    ∃ L : List (SepPathEntry Tri T DT p),
      L.length ≤ 6 * (DT.depth + 1) ∧
      (∀ v, v ∈ DT.sepVerts p ↔ ∃ e ∈ L, v ∈ e.path.verts) ∧
      (∀ i j, ∀ hi : i < L.length, ∀ hj : j < L.length, i ≠ j →
        ∀ v, v ∈ (L[i]'hi).path.verts → v ∉ (L[j]'hj).path.verts) := by
  classical
  cases hC : DT.nodeCycle p with
  | none =>
    -- Leaf piece: `DT.sepVerts p ⊆ DT.pieceVerts p` has at most 3 vertices (1 triangle face)!
    have hleaf : DT.isLeaf p = true := DT.isLeaf_of_nodeCycle_eq_none hp hC
    have hcard_le3 : (DT.sepVerts p).card ≤ 3 :=
      (Finset.card_le_card ((DT.sepVerts_subset_interior p).trans
        (DT.interior_subset_pieceVerts p))).trans
        (DT.card_pieceVerts_le_three_of_isLeaf hp hleaf)
    let verts := (DT.sepVerts p).toList
    have hverts_nd : verts.Nodup := Finset.nodup_toList _
    let mkEntry : (v : V) → v ∈ DT.sepVerts p → SepPathEntry Tri T DT p := fun v hv ↦
      { path := ⟨[v], by simp, by simp⟩
        nonempty := by simp
        subset_sepVerts := fun w hw ↦ by simp only [List.mem_singleton] at hw; rwa [hw]
        embed_in_cycle := fun _ hC' ↦ by rw [hC] at hC'; simp at hC' }
    let L : List (SepPathEntry Tri T DT p) :=
      verts.attach.map fun ⟨v, hv⟩ ↦ mkEntry v (Finset.mem_toList.mp hv)
    refine ⟨L, ?_, ?_, ?_⟩
    · simp only [L, List.length_map, List.length_attach, verts, Finset.length_toList]
      omega
    · intro v
      simp only [L, List.mem_map, List.mem_attach, true_and, Subtype.exists, verts,
        Finset.mem_toList]
      constructor
      · intro hv
        exact ⟨mkEntry v hv, ⟨v, hv, rfl⟩, by simp [mkEntry]⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, hvw⟩
        simp only [mkEntry, List.mem_singleton] at hvw
        rwa [hvw]
    · intro i j hi hj hne v hvi hvj
      simp only [L, List.getElem_map, List.getElem_attach, mkEntry, List.mem_singleton] at hvi hvj
      have hlen_v : i < verts.length ∧ j < verts.length := by
        simp only [L, List.length_map, List.length_attach] at hi hj; exact ⟨hi, hj⟩
      have heq : verts[i]'hlen_v.1 = verts[j]'hlen_v.2 := hvi.symm.trans hvj
      exact hne ((List.Nodup.getElem_inj_iff hverts_nd).mp heq)
  | some C =>
    obtain ⟨u, v, huv, hnT, rfl, hSC, _, _, _, _, _⟩ := DT.nodeCycle_spec hC
    obtain ⟨slices, hsl_len, hsl_flat, hsl_props⟩ :=
      fundamentalCycle_strict_sliceCover Tri T huv hnT
    -- Compute each slice's offset in `C`
    have hslice_offsets : ∀ k, ∀ hk : k < slices.length,
        let off := ((slices.take k).map fun s ↦ s.1.length).sum
        off + (slices[k]'hk).1.length ≤ (fundamentalCycle Tri T huv hnT).length ∧
        ∀ i, ∀ hi : i < (slices[k]'hk).1.length,
          ∀ hbound : off + i < (fundamentalCycle Tri T huv hnT).length,
            (fundamentalCycle Tri T huv hnT)[off + i]'hbound = (slices[k]'hk).1[i]'hi := by
      intro k hk
      have hsplit : slices = slices.take k ++ (slices[k]'hk :: slices.drop (k + 1)) := by
        simp
      have hCeq : fundamentalCycle Tri T huv hnT =
          ((slices.take k).map Prod.fst).flatten ++ (slices[k]'hk).1 ++
          ((slices.drop (k + 1)).map Prod.fst).flatten := by
        rw [← hsl_flat]
        conv_lhs => rw [hsplit]
        rw [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
          List.append_assoc]
      have hoff_eq : (((slices.take k).map Prod.fst).flatten).length =
          ((slices.take k).map fun s ↦ s.1.length).sum := by
        rw [List.length_flatten, List.map_map]; rfl
      refine ⟨by rw [hCeq]; simp only [List.length_append, hoff_eq]; omega, fun i hi hbound ↦ ?_⟩
      have hget1 : (fundamentalCycle Tri T huv hnT)[((slices.take k).map fun s ↦ s.1.length).sum +
        i]? =
          some ((slices[k]'hk).1[i]'hi) := by
        conv_lhs => rw [hCeq]
        rw [List.getElem?_append_left (by simp only [List.length_append, hoff_eq]; omega),
          List.getElem?_append_right (by rw [hoff_eq]; omega), hoff_eq,
          Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi]
      rw [List.getElem?_eq_getElem hbound] at hget1
      exact Option.some.inj hget1
    -- For each slice `k`, build its forward `DirectedPath G` `P_k` embedded in `C` or `C.reverse`,
    -- and extract the `≤ DT.depth + 1` contiguous runs of `P_k` avoiding `ancCycles` and meeting
    -- `V(p)`.
    have hper_slice : ∀ k : Fin slices.length,
        ∃ Lk : List (SepPathEntry Tri T DT p),
          Lk.length ≤ DT.depth + 1 ∧
          (∀ w, w ∈ (slices[k.val]'k.isLt).1 ∧ w ∈ DT.sepVerts p ↔
            ∃ e ∈ Lk, w ∈ e.path.verts) ∧
          (∀ e ∈ Lk, ∀ w ∈ e.path.verts, w ∈ (slices[k.val]'k.isLt).1) ∧
          (∀ i j, ∀ hi : i < Lk.length, ∀ hj : j < Lk.length, i ≠ j →
            ∀ w, w ∈ (Lk[i]'hi).path.verts → w ∉ (Lk[j]'hj).path.verts) := by
      intro k
      have hsk := hsl_props (slices[k.val]'k.isLt) (List.getElem_mem k.isLt)
      obtain ⟨Pk, C', off', hC'_or, hPk_len, hPk_mem, hPk_lt, hoff'_le, hPk_get⟩ :=
        directedPath_of_slice hSC ⟨_, hslice_offsets k.val k.isLt⟩ hsk.2.1 hsk.2.2
      -- Predicate: vertex does NOT belong to any strict ancestor cycle of `p`
      let keepPred : V → Bool := fun w ↦
        decide (∀ a ∈ strictAncestors p, ∀ Ca, DT.nodeCycle a = some Ca → w ∉ Ca)
      let allRuns := contiguousRuns keepPred Pk.verts
      have ⟨hr1, hr2, hr3⟩ := contiguousRunsAux_spec keepPred Pk.verts 0
      have hruns : allRuns = contiguousRunsAux keepPred 0 Pk.verts := contiguousRuns_eq _ _
      rw [← hruns] at hr1 hr2 hr3
      -- Bound `allRuns.length ≤ DT.depth + 1` via `treePath_inter_contiguous`!
      have hallRuns_le : allRuns.length ≤ DT.depth + 1 := by
        -- For each strict ancestor `a ∈ strictAncestors p` whose `C(a)` meets `Pk.verts`,
        -- `{i | Pk.verts[i] ∈ C(a)}` is a contiguous interval `[lo_a, hi_a]`!
        let ancList := strictAncestors p
        let intervalOf : PieceId → Option (ℕ × ℕ) := fun a ↦
          match DT.nodeCycle a with
          | none => none
          | some Ca =>
            let idxs := (Finset.range Pk.verts.length).filter fun i ↦
              ∃ hi : i < Pk.verts.length, Pk.verts[i]'hi ∈ Ca
            if hne : idxs.Nonempty then
              some (idxs.min' hne, idxs.max' hne)
            else none
        let badInts : List (ℕ × ℕ) := ancList.filterMap intervalOf
        have hbad_len : badInts.length ≤ DT.depth := by
          calc badInts.length ≤ ancList.length := List.length_filterMap_le _ _
            _ = p.length := length_strictAncestors p
            _ ≤ DT.depth := DT.length_le_depth hp
        -- Prove interval contiguity cleanly by splitting on `hC'_or` ONCE!
        have hinter_contig : ∀ (Ca : List V),
            (∃ ua va, ∃ hua : Tri.M.Adj ua va, ∃ hna : ¬ T.tree.Adj ua va,
              Ca = fundamentalCycle Tri T hua hna) →
            ∀ i j m, ∀ hi : i < Pk.verts.length, ∀ hm : m < Pk.verts.length,
              ∀ (_hij : i ≤ j) (_hjm : j ≤ m), Pk.verts[i]'hi ∈ Ca → Pk.verts[m]'hm ∈ Ca →
              Pk.verts[j]'(by omega) ∈ Ca := by
          rintro Ca ⟨ua, va, hua, hna, rfl⟩ i j m hi hm hij hjm hmi hmm
          have hfc_eq := fundamentalCycle_eq Tri T huv hnT
          have hfc_a := fundamentalCycle_eq Tri T hua hna
          rw [hfc_a] at hmi hmm ⊢
          rcases hC'_or with rfl | rfl
          · simp only [hfc_eq] at hoff'_le hPk_get
            have h1 := hPk_get i hi (by omega)
            have h2 := hPk_get m hm (by omega)
            have h3 := hPk_get j (by omega) (by omega)
            rw [← h3]
            exact treePath_inter_contiguous (treePath T u v).1 (treePath T u v).2
              (treePath T ua va).1 (treePath T ua va).2 (by omega) (by omega)
              (by omega) (by omega) (h1.symm ▸ hmi) (h2.symm ▸ hmm)
          · simp only [hfc_eq, List.length_reverse] at hoff'_le hPk_get
            have h1 := hPk_get i hi (by omega)
            have h2 := hPk_get m hm (by omega)
            have h3 := hPk_get j (by omega) (by omega)
            rw [List.getElem_reverse] at h1 h2 h3
            rw [← h3]
            exact treePath_inter_contiguous (treePath T u v).1 (treePath T u v).2
              (treePath T ua va).1 (treePath T ua va).2 (by omega) (by omega)
              (by omega) (by omega) (h2.symm ▸ hmm) (h1.symm ▸ hmi)
        have hle := length_contiguousRuns_le_of_false_intervals keepPred Pk.verts badInts
          (fun j hj hfalse ↦ by
            simp only [keepPred, decide_eq_false_iff_not, not_forall, not_not] at hfalse
            obtain ⟨a, ha, Ca, hCa, hjCa⟩ := hfalse
            let idxs := (Finset.range Pk.verts.length).filter fun i ↦
              ∃ hi : i < Pk.verts.length, Pk.verts[i]'hi ∈ Ca
            have hj_in : j ∈ idxs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hj, hjCa⟩
            have hne : idxs.Nonempty := ⟨j, hj_in⟩
            refine ⟨(idxs.min' hne, idxs.max' hne), ?_, Finset.min'_le _ _ hj_in,
              Finset.le_max' _ _ hj_in⟩
            exact List.mem_filterMap.mpr ⟨a, ha, by simp [intervalOf, hCa, idxs, hne]⟩)
          (fun I hI j hj hI1 hI2 ↦ by
            obtain ⟨a, ha, hIa⟩ := List.mem_filterMap.mp hI
            simp only [intervalOf] at hIa
            cases hCa : DT.nodeCycle a with
            | none => simp [hCa] at hIa
            | some Ca =>
              simp only [hCa] at hIa
              split_ifs at hIa with hne
              have heq := Option.some.inj hIa
              subst heq
              let idxs := (Finset.range Pk.verts.length).filter fun i ↦
                ∃ hi : i < Pk.verts.length, Pk.verts[i]'hi ∈ Ca
              have hmin_mem := Finset.mem_filter.mp (Finset.min'_mem idxs hne)
              have hmax_mem := Finset.mem_filter.mp (Finset.max'_mem idxs hne)
              obtain ⟨hmin_lt, hmin_Ca⟩ := hmin_mem.2
              obtain ⟨hmax_lt, hmax_Ca⟩ := hmax_mem.2
              obtain ⟨ua, va, hua, hna, rfl, _, _, _, _, _, _⟩ := DT.nodeCycle_spec hCa
              have hjCa := hinter_contig _ ⟨ua, va, hua, hna, rfl⟩ _ j _ hmin_lt hmax_lt
                hI1 hI2 hmin_Ca hmax_Ca
              simp only [keepPred, decide_eq_false_iff_not, not_forall, not_not]
              exact ⟨a, ha, _, hCa, hjCa⟩)
        change allRuns.length ≤ badInts.length + 1 at hle
        omega
      -- Filter `allRuns` to those whose first vertex lies in `DT.pieceVerts p`
      let goodRuns := allRuns.filter fun e ↦ decide (∃ w ∈ e.2, w ∈ DT.pieceVerts p)
      have hgood_le : goodRuns.length ≤ DT.depth + 1 :=
        le_trans (List.length_filter_le _ _) hallRuns_le
      let hmk : ∀ e ∈ goodRuns, SepPathEntry Tri T DT p := fun e he ↦
        have he_all : e ∈ allRuns := (List.mem_filter.mp he).1
        have he_meet : ∃ w ∈ e.2, w ∈ DT.pieceVerts p :=
          of_decide_eq_true (List.mem_filter.mp he).2
        have hspec := hr1 e he_all
        have he_sub_Pk : ∀ i, ∀ hi : i < e.2.length,
            Pk.verts[e.1 + i]'(by omega) = e.2[i]'hi := fun i hi ↦ by
          simpa [Nat.sub_zero] using hspec.2.2.2.1 i hi (by omega)
        have he_nd : e.2.Nodup := by
          rw [List.nodup_iff_injective_getElem]
          intro ⟨i, hi⟩ ⟨j, hj⟩ heq
          have := (List.Nodup.getElem_inj_iff Pk.nodup).mp
            ((he_sub_Pk i hi).trans (heq.trans (he_sub_Pk j hj).symm))
          exact Fin.ext (by dsimp at *; omega)
        have he_ch : e.2.IsChain G.Adj := by
          rw [List.isChain_iff_getElem]
          intro i hi
          rw [← he_sub_Pk i (by omega), ← he_sub_Pk (i + 1) hi]
          have := List.isChain_iff_getElem.mp Pk.chain (e.1 + i) (by omega)
          simpa [Nat.add_assoc] using this
        have hnotC : ∀ w ∈ e.2, ∀ a ∈ strictAncestors p, ∀ Ca, DT.nodeCycle a = some Ca → w ∉ Ca :=
          fun w hw ↦ of_decide_eq_true (hspec.2.2.2.2 w hw)
        { path := ⟨e.2, he_nd, he_ch⟩
          nonempty := List.length_pos_of_ne_nil hspec.1
          subset_sepVerts := fun w hw ↦ by
            obtain ⟨w₀, hw₀_e, hw₀_p⟩ := he_meet
            have hall_int := run_uniform_in_pieceVerts DT hp he_ch hnotC hw₀_e hw₀_p
            rw [DT.mem_sepVerts_iff_of_nodeCycle hC]
            refine ⟨hall_int w hw, ?_⟩
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
            dsimp only at hi
            have hmem_Pk : Pk.verts[e.1 + i]'(by omega) ∈ Pk.verts := List.getElem_mem _
            rw [he_sub_Pk i hi] at hmem_Pk
            have hmem_s := hPk_mem _ |>.mp hmem_Pk
            rw [← hsl_flat]
            exact List.mem_flatten.mpr ⟨(slices[k.val]'k.isLt).1,
              List.mem_map.mpr ⟨slices[k.val]'k.isLt, List.getElem_mem k.isLt, rfl⟩, hmem_s⟩
          embed_in_cycle := fun C'' hC'' ↦ by
            rw [hC] at hC''
            have hCeq := Option.some.inj hC''
            subst hCeq
            refine ⟨C', off' + e.1, hC'_or, by dsimp; omega, by dsimp; omega,
              fun i hi hbound ↦ ?_⟩
            dsimp only at hi hbound ⊢
            have h1 := hPk_get (e.1 + i) (by omega) (by omega)
            have h2 := he_sub_Pk i hi
            simpa [Nat.add_assoc] using h1.trans h2 }
      let Lk := goodRuns.attach.map fun ⟨e, he⟩ ↦ hmk e he
      have hmk_verts : ∀ e he, (hmk e he).path.verts = e.2 := fun _ _ ↦ rfl
      refine ⟨Lk, by simpa [Lk] using hgood_le, ?_, ?_, ?_⟩
      · intro w
        constructor
        · rintro ⟨hw_s, hw_sep⟩
          have hw_Pk : w ∈ Pk.verts := hPk_mem w |>.mpr hw_s
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw_Pk
          have hw_int : Pk.verts[j]'hj ∈ DT.interior p := DT.sepVerts_subset_interior p hw_sep
          have hkeep : keepPred (Pk.verts[j]'hj) = true :=
            decide_eq_true (DT.mem_interior_iff.mp hw_int).2
          obtain ⟨e, he_all, hle, hlt⟩ := hr2 j hj hkeep
          have hspec := hr1 e he_all
          have hw_e : Pk.verts[j]'hj ∈ e.2 := by
            have hget := hspec.2.2.2.1 (j - e.1) (by omega) (by omega)
            have hidx : e.1 - 0 + (j - e.1) = j := by omega
            simp only [hidx] at hget
            exact hget ▸ List.getElem_mem (by omega)
          have he_good : e ∈ goodRuns :=
            List.mem_filter.mpr ⟨he_all, decide_eq_true ⟨_, hw_e,
              DT.interior_subset_pieceVerts p hw_int⟩⟩
          exact ⟨hmk e he_good, List.mem_map.mpr ⟨⟨e, he_good⟩, List.mem_attach _ _, rfl⟩, hw_e⟩
        · rintro ⟨e, he, hw⟩
          obtain ⟨⟨r, hr⟩, _, rfl⟩ := List.mem_map.mp he
          refine ⟨?_, (hmk r hr).subset_sepVerts w hw⟩
          have hspec := hr1 r (List.mem_filter.mp hr).1
          rw [hmk_verts r hr] at hw
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
          have hget := hspec.2.2.2.1 i hi (by omega)
          have hmem_Pk : r.2[i]'hi ∈ Pk.verts := hget ▸ List.getElem_mem _
          exact hPk_mem _ |>.mp hmem_Pk
      · intro e he w hw
        obtain ⟨⟨r, hr⟩, _, rfl⟩ := List.mem_map.mp he
        have hspec := hr1 r (List.mem_filter.mp hr).1
        rw [hmk_verts r hr] at hw
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        have hget := hspec.2.2.2.1 i hi (by omega)
        exact hPk_mem _ |>.mp (hget ▸ List.getElem_mem _)
      · intro i j hi hj hne w hwi hwj
        wlog hlt : i < j generalizing i j
        · exact this j i hj hi (Ne.symm hne) hwj hwi (by omega)
        simp only [Lk, List.length_map, List.length_attach] at hi hj
        simp only [Lk, List.getElem_map, List.getElem_attach, hmk_verts] at hwi hwj
        have hpw_g : List.Pairwise (fun a b : ℕ × List V ↦ a.1 + a.2.length < b.1) goodRuns :=
          hr3.filter _
        have hgap := (List.pairwise_iff_getElem.mp hpw_g) i j hi hj hlt
        have hsi := hr1 (goodRuns[i]'hi) (List.mem_filter.mp (List.getElem_mem hi)).1
        have hsj := hr1 (goodRuns[j]'hj) (List.mem_filter.mp (List.getElem_mem hj)).1
        obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hwi
        obtain ⟨b, hb, hwb⟩ := List.getElem_of_mem hwj
        have hga := hsi.2.2.2.1 a ha (by omega)
        have hgb := hsj.2.2.2.1 b hb (by omega)
        have heq := (List.Nodup.getElem_inj_iff Pk.nodup).mp (hga.trans (hwb.symm.trans hgb.symm))
        omega
    -- Concatenate `Lk` across all `k : Fin slices.length` (`slices.length ≤ 6`)!
    let blocks : List (List (SepPathEntry Tri T DT p)) :=
      (List.finRange slices.length).map fun k ↦ (hper_slice k).choose
    let L := blocks.flatten
    have hblocks_len : ∀ k : Fin slices.length,
        ((hper_slice k).choose).length ≤ DT.depth + 1 := fun k ↦ (hper_slice k).choose_spec.1
    refine ⟨L, ?_, ?_, ?_⟩
    · have hflat_len : L.length = (blocks.map List.length).sum := List.length_flatten
      rw [hflat_len]
      have hsum_le : (blocks.map List.length).sum ≤ blocks.length * (DT.depth + 1) := by
        have hle_all : ∀ x ∈ blocks.map List.length, x ≤ DT.depth + 1 := by
          intro x hx
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
          obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
          exact hblocks_len k
        have hgen : ∀ (l : List ℕ) (B : ℕ), (∀ x ∈ l, x ≤ B) → l.sum ≤ l.length * B := by
          intro l B
          induction l with
          | nil => intro _; simp
          | cons y ys ih =>
            intro h
            simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
            have h1 := h y (List.mem_cons_self ..)
            have h2 := ih fun z hz ↦ h z (List.mem_cons_of_mem _ hz)
            omega
        have := hgen (blocks.map List.length) (DT.depth + 1) hle_all
        simpa using this
      have hbl : blocks.length ≤ 6 := by simpa [blocks] using hsl_len
      calc (blocks.map List.length).sum ≤ blocks.length * (DT.depth + 1) := hsum_le
        _ ≤ 6 * (DT.depth + 1) := Nat.mul_le_mul_right _ hbl
    · intro w
      constructor
      · intro hw
        have hwC : w ∈ fundamentalCycle Tri T huv hnT := by
          rw [DT.mem_sepVerts_iff_of_nodeCycle hC] at hw; exact hw.2
        rw [← hsl_flat] at hwC
        obtain ⟨sl, hsl_m, hw_sl⟩ := List.mem_flatten.mp hwC
        obtain ⟨s, hs_m, rfl⟩ := List.mem_map.mp hsl_m
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs_m
        obtain ⟨e, he, hwe⟩ := ((hper_slice ⟨k, hk⟩).choose_spec.2.1 w).mp ⟨hw_sl, hw⟩
        exact ⟨e, List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩,
          he⟩, hwe⟩
      · rintro ⟨e, he, hwe⟩
        exact e.subset_sepVerts w hwe
    · -- Pairwise vertex-disjoint across all entries of `L`!
      have hflat_idx : ∀ i, ∀ hi : i < L.length,
          ∃ (k : Fin slices.length) (r : ℕ) (hr : r < ((hper_slice k).choose).length),
            L[i]'hi = ((hper_slice k).choose)[r]'hr ∧
            i = (((List.finRange slices.length).take k.val).map
                  (fun m ↦ ((hper_slice m).choose).length)).sum + r := by
        -- Prove via general flatten index decomposition on `blocks`
        have hgen : ∀ (bs : List (List (SepPathEntry Tri T DT p))) (i : ℕ)
          (hi : i < bs.flatten.length),
            ∃ (k : ℕ) (hk : k < bs.length) (r : ℕ) (hr : r < (bs[k]'hk).length),
              bs.flatten[i]'hi = (bs[k]'hk)[r]'hr ∧
              i = ((bs.take k).map List.length).sum + r := by
          intro bs
          induction bs with
          | nil => intro _ hi; simp at hi
          | cons b rest ih =>
            intro i hi
            rw [List.flatten_cons] at hi
            by_cases hib : i < b.length
            · refine ⟨0, by simp, i, hib, ?_, by simp⟩
              simp [List.getElem_append_left hib]
            · obtain ⟨k, hk, r, hr, hget, hidx⟩ :=
              ih (i - b.length) (by rw [List.length_append] at hi; omega)
              refine ⟨k + 1, by simpa using Nat.succ_lt_succ hk, r, hr, ?_, ?_⟩
              · simp only [List.flatten_cons, List.getElem_append_right (by omega : b.length ≤ i)]
                exact hget
              · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
                omega
        intro i hi
        obtain ⟨k, hk, r, hr, hget, hidx⟩ := hgen blocks i hi
        have hk' : k < slices.length := by simpa [blocks] using hk
        refine ⟨⟨k, hk'⟩, r, ?_, ?_, ?_⟩
        · simpa [blocks] using hr
        · simpa [blocks] using hget
        · convert hidx using 2
          simp only [blocks, List.map_take, List.map_map]
          rfl
      -- Slices are pairwise disjoint because `C = (slices.map Prod.fst).flatten` is `Nodup`!
      have hslices_disj : ∀ k₁ k₂ : Fin slices.length, k₁ ≠ k₂ →
          ∀ w, w ∈ (slices[k₁.val]'k₁.isLt).1 → w ∉ (slices[k₂.val]'k₂.isLt).1 := by
        intro k₁ k₂ hne w hw1 hw2
        have hndC : ((slices.map Prod.fst).flatten).Nodup := hsl_flat.symm ▸ hSC.1
        have hpw := List.nodup_flatten.mp hndC |>.2
        wlog hlt : k₁.val < k₂.val generalizing k₁ k₂
        · exact this k₂ k₁ (Ne.symm hne) hw2 hw1 (by omega)
        have hdisj := (List.pairwise_iff_getElem.mp hpw) k₁.val k₂.val
          (by simp) (by simp) hlt
        simp only [List.getElem_map] at hdisj
        exact hdisj hw1 hw2
      intro i j hi hj hne w hwi hwj
      obtain ⟨k₁, r₁, hr₁, heq₁, hidx₁⟩ := hflat_idx i hi
      obtain ⟨k₂, r₂, hr₂, heq₂, hidx₂⟩ := hflat_idx j hj
      rw [heq₁] at hwi; rw [heq₂] at hwj
      by_cases hk : k₁ = k₂
      · subst hk
        have hr_ne : r₁ ≠ r₂ := by omega
        exact (hper_slice k₁).choose_spec.2.2.2 r₁ r₂ hr₁ hr₂ hr_ne w hwi hwj
      · have hw1 := (hper_slice k₁).choose_spec.2.2.1 _ (List.getElem_mem hr₁) w hwi
        have hw2 := (hper_slice k₂).choose_spec.2.2.1 _ (List.getElem_mem hr₂) w hwj
        exact hslices_disj k₁ k₂ hk w hw1 hw2

/-- Canonical chosen separator-path decomposition of piece `p ∈ DT.allPieces`. -/
noncomputable def DecompTree.sepPaths [Finite V] (DT : DecompTree Tri T Finset.univ)
    (p : PieceId) : List (SepPathEntry Tri T DT p) :=
  if hp : p ∈ DT.allPieces then (DT.exists_sepPaths hp).choose else []

lemma DecompTree.length_sepPaths_le [Finite V] (DT : DecompTree Tri T Finset.univ)
    (p : PieceId) : (DT.sepPaths p).length ≤ 6 * (DT.depth + 1) := by
  by_cases hp : p ∈ DT.allPieces
  · simp only [DecompTree.sepPaths, hp, ↓reduceDIte]
    exact (DT.exists_sepPaths hp).choose_spec.1
  · simp [DecompTree.sepPaths, hp]

lemma DecompTree.mem_sepVerts_iff_exists_sepPaths [Finite V]
    (DT : DecompTree Tri T Finset.univ) {p : PieceId} (hp : p ∈ DT.allPieces) (v : V) :
    v ∈ DT.sepVerts p ↔ ∃ e ∈ DT.sepPaths p, v ∈ e.path.verts := by
  simp only [DecompTree.sepPaths, hp, ↓reduceDIte]
  exact (DT.exists_sepPaths hp).choose_spec.2.1 v

lemma DecompTree.sepPaths_pairwise_disjoint [Finite V] (DT : DecompTree Tri T Finset.univ)
    {p : PieceId} (hp : p ∈ DT.allPieces) {i j : ℕ}
    (hi : i < (DT.sepPaths p).length) (hj : j < (DT.sepPaths p).length) (hne : i ≠ j)
    {v : V} (hvi : v ∈ ((DT.sepPaths p)[i]'hi).path.verts) :
    v ∉ ((DT.sepPaths p)[j]'hj).path.verts := by
  simp only [DecompTree.sepPaths, hp, ↓reduceDIte] at hi hj hvi ⊢
  exact (DT.exists_sepPaths hp).choose_spec.2.2 i j hi hj hne v hvi

end TreePathIntersectionAndSepPaths

end Papers.arxiv_2307_07222
