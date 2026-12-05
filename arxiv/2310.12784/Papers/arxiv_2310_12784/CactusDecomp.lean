module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhuang Xiong, "The nullity of the net Laplacian matrix of a signed graph", arXiv:2310.12784 (v1),
https://arxiv.org/abs/2310.12784v1. Original paper copyright (c) 2023 Zhuang Xiong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.CactusGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SpectralGraph.NetLaplacian.Coalescence

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Paths

/-!
# Cactus Graph Leaf-Block Decomposition and Edge-Deletion Structure

Auxiliary structural graph decompositions for Section 3 of
`Nullity_N_Signed_graph.tex`, `arXiv:2310.12784v1`, placed inside `Papers.arxiv_2310_12784`.

## Main declarations

- **Leaf-block existence and coalescence decomposition**:
  `exists_leaf_isBlock_of_exists_isCutVertex`,
  `not_adj_of_mem_compl_union_singleton_of_mem_isBlock`,
  `sep_compl_union_singleton_of_leaf_isBlock`,
  `connected_induce_compl_union_singleton_of_leaf_isBlock`,
  `two_le_card_compl_union_singleton_of_isCutVertex`,
  `two_le_card_isBlock_of_isCutVertex`,
  `card_compl_union_singleton_lt_of_isCutVertex`,
  `card_isBlock_lt_of_isCutVertex`.
- **Separating decompositions**:
  `connected_of_sep`, `isCactus_induce_of_sep`,
  `cyclomaticNumber_eq_add_of_sep`, `simpleCycle_mem_left_or_right_of_sep`,
  `sym2ValEmb`, `simpleCycleMapInduce`, `edges_simpleCycleMapInduce`,
  `exists_simpleCycleMapInduce_eq`, `forall_simpleCycle_iff_of_sep`.
- **Cycle-block recognition and cactus edge deletion**:
  `isTree_completeGraph_two`, `isUnicyclic_cycleGraph`,
  `isTree_induce_of_isEdgeBlock`, `isUnicyclic_induce_of_isCycleBlock`,
  `isCycleBlock_univ_iff_isUnicyclic_and_not_isCutVertex`,
  `isCycleBlock_univ_iff_isUnicyclic`,
  `deleteEdges_singleton_of_mem_cycle_of_isCactus`.
- **Signed graph decomposition corollaries**:
  `isCoalescenceDecomp_compl_union_singleton_of_leaf_isBlock`,
  `posEdgeCount_induce_map`, `negEdgeCount_induce_map`,
  `forall_simpleCycle_iff_sep`,
  `toSimpleGraph_deleteEdges_isCactus_of_mem_cycle`,
  `forall_simpleCycle_deleteEdges`.

## Source correspondence

Auxiliary structural graph decompositions for Section 3 of
`Nullity_N_Signed_graph.tex`, `arXiv:2310.12784v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_12784

open Set

section LeafBlock

variable {V : Type*}

private lemma two_le_degree_blockCutGraph_cutVertex [Finite V] {G : SimpleGraph V}
    [Fintype G.BlockCutVertex] [DecidableRel G.blockCutGraph.Adj] (c : G.CutVertex) :
    2 ≤ G.blockCutGraph.degree (.inr c) := by
  classical
  obtain ⟨B, C, hB, hC, hBC, hcB, hcC⟩ := c.2.exists_isBlock_ne
  let vB : G.BlockCutVertex := .inl ⟨B, hB⟩
  let vC : G.BlockCutVertex := .inl ⟨C, hC⟩
  have hne : vB ≠ vC := fun h ↦ hBC (congrArg Subtype.val (Sum.inl.inj h))
  have hsub : ({vB, vC} : Finset G.BlockCutVertex) ⊆ G.blockCutGraph.neighborFinset (.inr c) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((G.blockCutGraph_adj_cutVertex_block c ⟨B, hB⟩).2 hcB)
    · rw [Finset.mem_singleton.mp hz]
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((G.blockCutGraph_adj_cutVertex_block c ⟨C, hC⟩).2 hcC)
  calc 2 = ({vB, vC} : Finset G.BlockCutVertex).card := (Finset.card_pair hne).symm
    _ ≤ (G.blockCutGraph.neighborFinset (.inr c)).card := Finset.card_le_card hsub
    _ = G.blockCutGraph.degree (.inr c) := G.blockCutGraph.card_neighborFinset_eq_degree _

/-- Every finite connected simple graph possessing a cut vertex contains a leaf block: a block `B`
containing a unique cut vertex `w` of `G`. -/
theorem exists_leaf_isBlock_of_exists_isCutVertex [Finite V] {G : SimpleGraph V}
    (hConn : G.Connected) (hCut : ∃ v, G.IsCutVertex v) :
    ∃ B : Set V, ∃ w : V, G.IsBlock B ∧ w ∈ B ∧ G.IsCutVertex w ∧
      ∀ y ∈ B, G.IsCutVertex y → y = w := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.BlockCutVertex := Fintype.ofFinite G.BlockCutVertex
  have hTree : G.blockCutGraph.IsTree := G.blockCutGraph_isTree_iff.mpr hConn
  obtain ⟨v₀, hv₀⟩ := hCut
  obtain ⟨B₀, hB₀, -⟩ := G.exists_isBlock_mem v₀
  have hnt : Nontrivial G.BlockCutVertex := ⟨⟨.inl ⟨B₀, hB₀⟩, .inr ⟨v₀, hv₀⟩, by simp⟩⟩
  obtain ⟨x, _, _, hx_deg, -⟩ := hTree.exists_ne_and_degree_eq_one
  rcases x with B | c
  · obtain ⟨z, hBz, hz_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hx_deg
    rcases z with C | w
    · simp at hBz
    · refine ⟨B.1, w.1, B.2, (G.blockCutGraph_adj_block_cutVertex B w).1 hBz, w.2,
        fun y hyB hycut ↦ congrArg Subtype.val (Sum.inr.inj (hz_uniq _
          ((G.blockCutGraph_adj_block_cutVertex B ⟨y, hycut⟩).2 hyB)))⟩
  · have h2 := two_le_degree_blockCutGraph_cutVertex c; omega

/-- In a finite graph, if `B` is a block whose only cut vertex of `G` is `w`, then no edge joins
a vertex of `Bᶜ \ {w}` to a vertex of `B \ {w}`. -/
theorem not_adj_of_mem_compl_union_singleton_of_mem_isBlock [Finite V] {G : SimpleGraph V}
    {B : Set V} {w : V} (hB : G.IsBlock B) (huniq : ∀ y ∈ B, G.IsCutVertex y → y = w)
    {x y : V} (hx : x ∈ Bᶜ ∪ {w}) (hy : y ∈ B) (hxw : x ≠ w) (hyw : y ≠ w) : ¬G.Adj x y := by
  intro hadj
  have hxB : x ∉ B := hx.elim id (fun h ↦ (hxw h).elim)
  obtain ⟨C, hC, hxyC⟩ := hadj.exists_isBlock_superset_pair
  have hCB : C ≠ B := fun h ↦ hxB (h ▸ hxyC (by simp))
  exact hyw (huniq y hy (hB.isCutVertex_of_ne hC hCB.symm hy (hxyC (by simp))))

/-- For a leaf block `B` containing `w` in a finite graph `G`, `Bᶜ ∪ {w}` and `B` cover
`Set.univ`, intersect at `{w}`, and have no edges between `(Bᶜ ∪ {w}) \ {w}` and `B \ {w}`. -/
theorem sep_compl_union_singleton_of_leaf_isBlock [Finite V] {G : SimpleGraph V}
    {B : Set V} {w : V} (hB : G.IsBlock B) (hw : w ∈ B)
    (huniq : ∀ y ∈ B, G.IsCutVertex y → y = w) :
    (Bᶜ ∪ {w}) ∪ B = Set.univ ∧ (Bᶜ ∪ {w}) ∩ B = {w} ∧
      ∀ x ∈ Bᶜ ∪ {w}, ∀ y ∈ B, x ≠ w → y ≠ w → ¬G.Adj x y := by
  refine ⟨?_, ?_, fun x hx y hy hxw hyw ↦
    not_adj_of_mem_compl_union_singleton_of_mem_isBlock hB huniq hx hy hxw hyw⟩
  · ext v; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ,
      iff_true]; tauto
  · ext v; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, hvB⟩ ↦ h1.elim (fun h ↦ (h hvB).elim) id,
      fun h ↦ by subst h; exact ⟨Or.inr rfl, hw⟩⟩

private lemma mem_compl_union_singleton_of_isPath_walk [Finite V] {G : SimpleGraph V}
    {B : Set V} {w : V} (hB : G.IsBlock B) (hw : w ∈ B)
    (huniq : ∀ y ∈ B, G.IsCutVertex y → y = w) :
    ∀ {a : V} (p : G.Walk a w), p.IsPath → a ∈ Bᶜ → ∀ z ∈ p.support, z ∈ Bᶜ ∪ {w}
  | _, .nil, _, _, z, hz => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ Or.inr rfl
  | a, .cons (v := b) hadj r, hp, ha, z, hz => by
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact Or.inl ha
    · by_cases hbw : b = w
      · subst hbw
        cases r with
        | nil =>
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          exact hz ▸ Or.inr rfl
        | cons _ _ =>
          have hdup := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hdup
          exact (hdup.2.1 (by simp)).elim
      · have hb : b ∈ Bᶜ := fun hbB ↦ not_adj_of_mem_compl_union_singleton_of_mem_isBlock
          hB huniq (Or.inl ha) hbB (fun h ↦ ha (h ▸ hw)) hbw hadj
        exact mem_compl_union_singleton_of_isPath_walk hB hw huniq r hp.of_cons hb z hz

/-- For a leaf block `B` with unique cut vertex `w` in a finite connected graph `G`, the induced
subgraph on `Bᶜ ∪ {w}` is connected. -/
theorem connected_induce_compl_union_singleton_of_leaf_isBlock [Finite V] {G : SimpleGraph V}
    (hConn : G.Connected) {B : Set V} {w : V} (hB : G.IsBlock B) (hw : w ∈ B)
    (huniq : ∀ y ∈ B, G.IsCutVertex y → y = w) :
    (G.induce (Bᶜ ∪ {w})).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨⟨w, Or.inr rfl⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  rcases eq_or_ne x w with rfl | hxw
  · exact SimpleGraph.Reachable.rfl
  · obtain ⟨p, hp⟩ := hConn.exists_isPath x w
    have hmem := mem_compl_union_singleton_of_isPath_walk hB hw huniq p hp (hx.resolve_right hxw)
    exact (p.induce (Bᶜ ∪ {w}) hmem).reachable.symm

private lemma exists_mem_isBlock_adj_and_compl_adj_of_isCutVertex [Finite V] {G : SimpleGraph V}
    {B : Set V} {w : V} (hB : G.IsBlock B) (hw : w ∈ B) (hwCut : G.IsCutVertex w) :
    (∃ u ∈ B, G.Adj w u) ∧ (∃ z ∈ Bᶜ, G.Adj w z) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hne, hwC₁, hwC₂⟩ := hwCut.exists_isBlock_ne
  obtain ⟨C, hC, hCB, hwC⟩ : ∃ C, G.IsBlock C ∧ C ≠ B ∧ w ∈ C :=
    if h1 : C₁ = B then ⟨C₂, hC₂, h1 ▸ hne.symm, hwC₂⟩ else ⟨C₁, hC₁, h1, hwC₁⟩
  obtain ⟨u, huB, hwu⟩ := hB.exists_adj_of_ne hC hCB.symm hw hwC
  obtain ⟨z, hzC, hwz⟩ := hC.exists_adj_of_ne hB hCB hwC hw
  exact ⟨⟨u, huB, hwu⟩, ⟨z, fun hzB ↦
    hwz.ne (hB.inter_subsingleton hC hCB.symm ⟨hw, hwC⟩ ⟨hzB, hzC⟩), hwz⟩⟩

/-- If `w ∈ B` is a cut vertex of a finite graph `G` and `B` is a block, then `Bᶜ ∪ {w}` has at
least two vertices. -/
theorem two_le_card_compl_union_singleton_of_isCutVertex [Finite V] {G : SimpleGraph V}
    {B : Set V} {w : V} [Fintype ↑(Bᶜ ∪ {w})] (hB : G.IsBlock B) (hw : w ∈ B)
    (hwCut : G.IsCutVertex w) : 2 ≤ Fintype.card ↑(Bᶜ ∪ {w}) := by
  obtain ⟨-, ⟨z, hzB, hwz⟩⟩ := exists_mem_isBlock_adj_and_compl_adj_of_isCutVertex hB hw hwCut
  have hlt : 1 < Fintype.card ↑(Bᶜ ∪ {w}) := Fintype.one_lt_card_iff.mpr
    ⟨⟨w, Or.inr rfl⟩, ⟨z, Or.inl hzB⟩, fun h ↦ hwz.ne (congrArg Subtype.val h)⟩
  omega

/-- If `w ∈ B` is a cut vertex of a finite graph `G` and `B` is a block, then `B` has at least
two vertices. -/
theorem two_le_card_isBlock_of_isCutVertex [Finite V] {G : SimpleGraph V} {B : Set V} {w : V}
    [Fintype B] (hB : G.IsBlock B) (hw : w ∈ B) (hwCut : G.IsCutVertex w) :
    2 ≤ Fintype.card B := by
  obtain ⟨⟨u, huB, hwu⟩, -⟩ := exists_mem_isBlock_adj_and_compl_adj_of_isCutVertex hB hw hwCut
  have hlt : 1 < Fintype.card B :=
    Fintype.one_lt_card_iff.mpr ⟨⟨w, hw⟩, ⟨u, huB⟩, fun h ↦ hwu.ne (congrArg Subtype.val h)⟩
  omega

/-- If `w ∈ B` is a cut vertex of a finite graph `G` and `B` is a block, then `Bᶜ ∪ {w}` has
strictly fewer vertices than `V`. -/
theorem card_compl_union_singleton_lt_of_isCutVertex [Fintype V] {G : SimpleGraph V}
    {B : Set V} {w : V} [Fintype ↑(Bᶜ ∪ {w})] (hB : G.IsBlock B) (hw : w ∈ B)
    (hwCut : G.IsCutVertex w) : Fintype.card ↑(Bᶜ ∪ {w}) < Fintype.card V := by
  obtain ⟨⟨u, huB, hwu⟩, -⟩ := exists_mem_isBlock_adj_and_compl_adj_of_isCutVertex hB hw hwCut
  refine Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (b := u) ?_
  rintro ⟨⟨y, hy | hy⟩, rfl⟩ <;> [exact hy huB; exact hwu.ne' hy]

/-- If `w ∈ B` is a cut vertex of a finite graph `G` and `B` is a block, then `B` has strictly
fewer vertices than `V`. -/
theorem card_isBlock_lt_of_isCutVertex [Fintype V] {G : SimpleGraph V} {B : Set V} {w : V}
    [Fintype B] (hB : G.IsBlock B) (hw : w ∈ B) (hwCut : G.IsCutVertex w) :
    Fintype.card B < Fintype.card V := by
  obtain ⟨-, ⟨z, hzB, -⟩⟩ := exists_mem_isBlock_adj_and_compl_adj_of_isCutVertex hB hw hwCut
  refine Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (b := z) ?_
  rintro ⟨⟨y, hy⟩, rfl⟩; exact hzB hy

end LeafBlock

section SeparatingDecomp

variable {V : Type*}

/-- If `V₁ ∪ V₂ = Set.univ`, `V₁ ∩ V₂ = {w}`, and both `G.induce V₁` and `G.induce V₂` are
connected, then `G` is connected. -/
theorem connected_of_sep {G : SimpleGraph V} {V₁ V₂ : Set V} {w : V}
    (huniv : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {w})
    (hConn₁ : (G.induce V₁).Connected) (hConn₂ : (G.induce V₂).Connected) :
    G.Connected := by
  have hw₁ : w ∈ V₁ := (hinter ▸ Set.mem_singleton w).1
  have hw₂ : w ∈ V₂ := (hinter ▸ Set.mem_singleton w).2
  refine (SimpleGraph.connected_iff_exists_forall_reachable G).mpr ⟨w, fun x ↦ ?_⟩
  rcases (Set.mem_union x V₁ V₂).mp (huniv ▸ Set.mem_univ x) with hx | hx
  · exact (hConn₁.preconnected ⟨w, hw₁⟩ ⟨x, hx⟩).map (SimpleGraph.Embedding.induce V₁).toHom
  · exact (hConn₂.preconnected ⟨w, hw₂⟩ ⟨x, hx⟩).map (SimpleGraph.Embedding.induce V₂).toHom

private def induceSubtypeIso {G : SimpleGraph V} {S : Set V} (D : Set S) :
    (G.induce S).induce D ≃g G.induce (Subtype.val '' D) where
  toFun x := ⟨x.1.1, Set.mem_image_of_mem _ x.2⟩
  invFun y :=
    ⟨⟨y.1, by obtain ⟨z, _, hzy⟩ := y.2; exact hzy ▸ z.2⟩,
      by obtain ⟨z, hz, hzy⟩ := y.2; exact (Subtype.ext hzy : z = ⟨y.1, _⟩) ▸ hz⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma isBlock_image_of_sep_left {G : SimpleGraph V} {V₁ V₂ : Set V} {w : V}
    (huniv : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {w})
    (hno : ∀ x ∈ V₁, ∀ y ∈ V₂, x ≠ w → y ≠ w → ¬G.Adj x y)
    {D : Set V₁} (hD : (G.induce V₁).IsBlock D) (hDn : D.Nontrivial) :
    G.IsBlock (Subtype.val '' D) := by
  have hw₁ : w ∈ V₁ := (hinter ▸ Set.mem_singleton w).1
  let B : Set V := Subtype.val '' D
  have hBn : B.Nontrivial := hDn.image Subtype.val_injective
  let φ := induceSubtypeIso (G := G) (S := V₁) D
  have hBconn : (G.induce B).Connected := φ.connected_iff.mp hD.connected
  have hBcut : ∀ z, ¬(G.induce B).IsCutVertex z := fun z ↦ by
    obtain ⟨u, rfl⟩ := φ.surjective z; rw [φ.isCutVertex_iff]; exact hD.not_isCutVertex u
  refine SimpleGraph.isBlock_iff.mpr ⟨hBconn, hBcut, fun C hCc hCu hBC ↦ ?_⟩
  have hCV₁ : C ⊆ V₁ := by
    intro y hyC; by_contra hy₁
    have hyw : y ≠ w := fun h ↦ hy₁ (h ▸ hw₁)
    obtain ⟨x, hxB, hxw⟩ := hBn.exists_ne w
    have hxC : x ∈ C := hBC hxB
    have hx₁ : x ∈ V₁ := by obtain ⟨⟨x', hx'⟩, _, rfl⟩ := hxB; exact hx'
    have hstep : ∀ q : (G.induce C).Walk ⟨x, hxC⟩ ⟨y, hyC⟩,
        ∃ d ∈ q.darts, d.fst.1 = w := fun q ↦ by
      obtain ⟨d, hdm, hdf, hds⟩ := q.exists_boundary_dart {z : C | z.1 ∈ V₁} hx₁ hy₁
      refine ⟨d, hdm, by_contra fun hdw ↦ ?_⟩
      have hds₁ : d.snd.1 ∉ V₁ := hds
      have hds₂ : d.snd.1 ∈ V₂ :=
        ((Set.mem_union d.snd.1 V₁ V₂).mp (huniv ▸ Set.mem_univ d.snd.1)).resolve_left hds₁
      exact hno d.fst.1 hdf d.snd.1 hds₂ hdw (fun h ↦ hds₁ (h ▸ hw₁))
        (SimpleGraph.induce_adj.mp d.adj)
    obtain ⟨q₀⟩ := hCc.preconnected ⟨x, hxC⟩ ⟨y, hyC⟩
    obtain ⟨d₀, -, hd₀⟩ := hstep q₀
    have hwC : w ∈ C := hd₀ ▸ d₀.fst.2
    refine hCu ⟨w, hwC⟩ (SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mpr
      ⟨⟨x, hxC⟩, ⟨y, hyC⟩, fun h ↦ hxw (congrArg Subtype.val h),
        fun h ↦ hyw (congrArg Subtype.val h), hCc.preconnected _ _, fun q ↦ ?_⟩)
    obtain ⟨d, hdm, hdw⟩ := hstep q
    exact (Subtype.ext hdw : d.fst = ⟨w, hwC⟩) ▸
      SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts q hdm
  let D' : Set V₁ := Subtype.val ⁻¹' C
  have hCD' : Subtype.val '' D' = C :=
    Set.ext fun z ↦ ⟨fun ⟨⟨_, _⟩, hzC, h⟩ ↦ h ▸ hzC, fun hzC ↦ ⟨⟨z, hCV₁ hzC⟩, hzC, rfl⟩⟩
  let ψ := induceSubtypeIso (G := G) (S := V₁) D'
  have hD'conn : ((G.induce V₁).induce D').Connected := ψ.connected_iff.mpr (hCD' ▸ hCc)
  rw [hD.eq_of_subset hD'conn
    (fun z ↦ by rw [← ψ.isCutVertex_iff]; exact (hCD' ▸ hCu) (ψ z))
    (fun z hzD ↦ hBC (Set.mem_image_of_mem _ hzD)), hCD']

private lemma isCactus_induce_left_of_sep {G : SimpleGraph V} {V₁ V₂ : Set V} {w : V}
    (huniv : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {w})
    (hno : ∀ x ∈ V₁, ∀ y ∈ V₂, x ≠ w → y ≠ w → ¬G.Adj x y)
    (hConn₁ : (G.induce V₁).Connected) (hCactus : G.IsCactus) :
    (G.induce V₁).IsCactus := by
  refine ⟨hConn₁, fun D hD ↦ ?_⟩
  by_cases hsub : D.Subsingleton
  · exact Or.inl hsub
  · have hDn : D.Nontrivial := Set.not_subsingleton_iff.mp hsub
    have hB : G.IsBlock (Subtype.val '' D) :=
      isBlock_image_of_sep_left huniv hinter hno hD hDn
    rcases hCactus.2 _ hB with hBsub | hBedge | hBcyc
    · exfalso; obtain ⟨x, hx, y, hy, hxy⟩ := hDn
      exact hxy (Subtype.ext (hBsub (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)))
    · refine Or.inr (Or.inl ⟨hD, ?_⟩)
      have hcard := hBedge.2
      rwa [Set.ncard_image_of_injective _ Subtype.val_injective] at hcard
    · obtain ⟨-, i, hi, ⟨ψ⟩⟩ := hBcyc
      exact Or.inr (Or.inr ⟨hD, i, hi, ⟨(induceSubtypeIso D).trans ψ⟩⟩)

/-- A separating coalescence decomposition of a cactus graph induces cactus graphs on both pieces.
-/
theorem isCactus_induce_of_sep {G : SimpleGraph V} {V₁ V₂ : Set V} {w : V}
    (huniv : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {w})
    (hno : ∀ x ∈ V₁, ∀ y ∈ V₂, x ≠ w → y ≠ w → ¬G.Adj x y)
    (hConn₁ : (G.induce V₁).Connected) (hConn₂ : (G.induce V₂).Connected)
    (hCactus : G.IsCactus) :
    (G.induce V₁).IsCactus ∧ (G.induce V₂).IsCactus :=
  ⟨isCactus_induce_left_of_sep huniv hinter hno hConn₁ hCactus,
    isCactus_induce_left_of_sep (Set.union_comm V₁ V₂ ▸ huniv) (Set.inter_comm V₁ V₂ ▸ hinter)
      (fun y hy x hx hyw hxw hadj ↦ hno x hx y hy hxw hyw hadj.symm) hConn₂ hCactus⟩

private lemma map_val_edge_ne_of_sep {G : SimpleGraph V} {V₁ V₂ : Set V} {w : V}
    (hinter : V₁ ∩ V₂ = {w}) {e₁ : (G.induce V₁).edgeSet} {e₂ : (G.induce V₂).edgeSet} :
    e₁.1.map Subtype.val ≠ e₂.1.map Subtype.val := by
  intro hval
  rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
  induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at hval
      have hc1 : c.1 ∈ V₁ := hval.elim (fun h ↦ h.1 ▸ a.2) (fun h ↦ h.2 ▸ b.2)
      have hd1 : d.1 ∈ V₁ := hval.elim (fun h ↦ h.2 ▸ b.2) (fun h ↦ h.1 ▸ a.2)
      have hcw : c.1 = w := Set.mem_singleton_iff.mp (hinter ▸ Set.mem_inter hc1 c.2)
      have hdw : d.1 = w := Set.mem_singleton_iff.mp (hinter ▸ Set.mem_inter hd1 d.2)
      exact (he₂ : G.Adj c.1 d.1).ne (hcw.trans hdw.symm)

private lemma mem_edgeSet_map_val {G : SimpleGraph V} {S : Set V} (e : (G.induce S).edgeSet) :
    e.1.map Subtype.val ∈ G.edgeSet := by
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ a b => exact he

private lemma edgeSet_sep_sum_card {G : SimpleGraph V} {V₁ V₂ : Set V} {w : V}
    [Fintype G.edgeSet] [Fintype (G.induce V₁).edgeSet] [Fintype (G.induce V₂).edgeSet]
    (huniv : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {w})
    (hno : ∀ x ∈ V₁, ∀ y ∈ V₂, x ≠ w → y ≠ w → ¬G.Adj x y) :
    Fintype.card (G.induce V₁).edgeSet + Fintype.card (G.induce V₂).edgeSet =
      Fintype.card G.edgeSet := by
  have hw₁ : w ∈ V₁ := (hinter ▸ Set.mem_singleton w).1
  have hw₂ : w ∈ V₂ := (hinter ▸ Set.mem_singleton w).2
  let f : (G.induce V₁).edgeSet ⊕ (G.induce V₂).edgeSet → G.edgeSet := Sum.elim
    (fun e ↦ ⟨e.1.map Subtype.val, mem_edgeSet_map_val e⟩)
    (fun e ↦ ⟨e.1.map Subtype.val, mem_edgeSet_map_val e⟩)
  have hbij : Function.Bijective f := by
    constructor
    · rintro (e₁ | e₁) (e₂ | e₂) h
      · exact congrArg Sum.inl (Subtype.ext
          (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)))
      · exact (map_val_edge_ne_of_sep hinter (congrArg Subtype.val h)).elim
      · exact (map_val_edge_ne_of_sep hinter (congrArg Subtype.val h).symm).elim
      · exact congrArg Sum.inr (Subtype.ext
          (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)))
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ x y =>
        have hx : x ∈ V₁ ∨ x ∈ V₂ := (Set.mem_union x V₁ V₂).mp (huniv ▸ Set.mem_univ x)
        have hy : y ∈ V₁ ∨ y ∈ V₂ := (Set.mem_union y V₁ V₂).mp (huniv ▸ Set.mem_univ y)
        by_cases hx1 : x ∈ V₁
        · by_cases hy1 : y ∈ V₁
          · exact ⟨.inl ⟨s(⟨x, hx1⟩, ⟨y, hy1⟩), he⟩, rfl⟩
          · have hy2 : y ∈ V₂ := hy.resolve_left hy1
            have hxw : x = w := by_contra fun h ↦ hno x hx1 y hy2 h (fun h' ↦ hy1 (h' ▸ hw₁)) he
            exact ⟨.inr ⟨s(⟨w, hw₂⟩, ⟨y, hy2⟩), hxw ▸ he⟩, by simp [f, hxw]⟩
        · have hx2 : x ∈ V₂ := hx.resolve_left hx1
          have hxw : x ≠ w := fun h ↦ hx1 (h ▸ hw₁)
          by_cases hy2 : y ∈ V₂
          · exact ⟨.inr ⟨s(⟨x, hx2⟩, ⟨y, hy2⟩), he⟩, rfl⟩
          · exact (hno y (hy.resolve_right hy2) x hx2
              (fun h ↦ hy2 (h ▸ hw₂)) hxw (he : G.Adj x y).symm).elim
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.ofBijective f hbij)

/-- The cyclomatic number adds over a separating coalescence decomposition. -/
theorem cyclomaticNumber_eq_add_of_sep {G : SimpleGraph V} [Fintype V]
    {V₁ V₂ : Set V} [Fintype V₁] [Fintype V₂] {w : V}
    [Fintype G.edgeSet] [Fintype (G.induce V₁).edgeSet] [Fintype (G.induce V₂).edgeSet]
    (huniv : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {w})
    (hno : ∀ x ∈ V₁, ∀ y ∈ V₂, x ≠ w → y ≠ w → ¬G.Adj x y)
    (hConn₁ : (G.induce V₁).Connected) (hConn₂ : (G.induce V₂).Connected) :
    G.cyclomaticNumber = (G.induce V₁).cyclomaticNumber + (G.induce V₂).cyclomaticNumber := by
  have hVcard : Fintype.card V₁ + Fintype.card V₂ = Fintype.card V + 1 := by
    have hnc := Set.ncard_union_add_ncard_inter V₁ V₂
    rw [huniv, hinter, Set.ncard_univ, Set.ncard_singleton, Nat.card_eq_fintype_card,
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card] at hnc; exact hnc.symm
  have hEcard := edgeSet_sep_sum_card huniv hinter hno
  have hcG := (connected_of_sep huniv hinter hConn₁ hConn₂).cyclomaticNumber_add_card_verts
  have hc1 := hConn₁.cyclomaticNumber_add_card_verts
  have hc2 := hConn₂.cyclomaticNumber_add_card_verts
  rw [G.edgeFinset_card] at hcG; rw [(G.induce V₁).edgeFinset_card] at hc1
  rw [(G.induce V₂).edgeFinset_card] at hc2; omega

private lemma dart_snd_mem_tail_support {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) {d : G.Dart}, d ∈ p.darts → d.snd ∈ p.support.tail
  | _, _, .nil, _, hd => by simp at hd
  | _, _, .cons _ q, d, hd => by
    simp only [SimpleGraph.Walk.darts_cons, List.mem_cons, SimpleGraph.Walk.support_cons,
      List.tail_cons] at hd ⊢
    rcases hd with rfl | hd
    · exact q.start_mem_support
    · exact List.mem_of_mem_tail (dart_snd_mem_tail_support q hd)

/-- Every unoriented simple cycle in a graph admitting a separating coalescence decomposition lies
entirely in `V₁` or entirely in `V₂`. -/
theorem simpleCycle_mem_left_or_right_of_sep {G : SimpleGraph V} {V₁ V₂ : Set V} {w : V}
    (huniv : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {w})
    (hno : ∀ x ∈ V₁, ∀ y ∈ V₂, x ≠ w → y ≠ w → ¬G.Adj x y) (C : G.SimpleCycle) :
    (∀ e ∈ C.edges, ∀ z ∈ e, z ∈ V₁) ∨ (∀ e ∈ C.edges, ∀ z ∈ e, z ∈ V₂) := by
  classical
  by_contra h; push Not at h
  obtain ⟨⟨e₁, he₁, a, hae₁, ha₁⟩, ⟨e₂, he₂, b, hbe₂, hb₂⟩⟩ := h
  have hw₁ : w ∈ V₁ := (hinter ▸ Set.mem_singleton w).1
  have hw₂ : w ∈ V₂ := (hinter ▸ Set.mem_singleton w).2
  have hbw : b ≠ w := fun h' ↦ hb₂ (h' ▸ hw₂)
  have hb₁ : b ∈ V₁ := ((Set.mem_union b V₁ V₂).mp (huniv ▸ Set.mem_univ b)).resolve_right hb₂
  obtain ⟨u₀, c, hc, rfl⟩ := C.exists_ofWalk_eq
  rw [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff] at he₁ he₂
  have mem_supp : ∀ {e z}, e ∈ c.edges → z ∈ e → z ∈ c.support := fun {e z} he hz ↦ by
    induction e using Sym2.ind with | _ x y =>
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      exacts [c.fst_mem_support_of_mem_edges he, c.snd_mem_support_of_mem_edges he]
  have ha_supp := mem_supp he₁ hae₁
  let c' := c.rotate a ha_supp
  have hc' : c'.IsCycle := hc.rotate ha_supp
  have hb' : b ∈ c'.support := (c.mem_support_rotate_iff a ha_supp).mpr (mem_supp he₂ hbe₂)
  let p₁ := c'.takeUntil b hb'
  let p₂ := c'.dropUntil b hb'
  obtain ⟨d₁, hd₁_mem, hd₁_fst, hd₁_snd⟩ := p₁.exists_boundary_dart V₁ᶜ ha₁ (not_not.mpr hb₁)
  have hd₁_snd_w : d₁.snd = w := by
    have h₁ : d₁.fst ∈ V₂ :=
      ((Set.mem_union d₁.fst V₁ V₂).mp (huniv ▸ Set.mem_univ d₁.fst)).resolve_left hd₁_fst
    exact by_contra fun hnw ↦
      hno d₁.snd (not_not.mp hd₁_snd) d₁.fst h₁ hnw (fun h' ↦ hd₁_fst (h' ▸ hw₁)) d₁.adj.symm
  obtain ⟨d₂, hd₂_mem, hd₂_fst, hd₂_snd⟩ := p₂.exists_boundary_dart V₁ hb₁ ha₁
  have hd₂_fst_w : d₂.fst = w := by
    have h₂ : d₂.snd ∈ V₂ :=
      ((Set.mem_union d₂.snd V₁ V₂).mp (huniv ▸ Set.mem_univ d₂.snd)).resolve_left hd₂_snd
    exact by_contra fun hnw ↦
      hno d₂.fst hd₂_fst d₂.snd h₂ hnw (fun h' ↦ hd₂_snd (h' ▸ hw₁)) d₂.adj
  have hw₁_tail : w ∈ p₁.support.tail := hd₁_snd_w ▸ dart_snd_mem_tail_support p₁ hd₁_mem
  have hw₂_tail : w ∈ p₂.support.tail := by
    have hmem : w ∈ p₂.support :=
      hd₂_fst_w ▸ SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts p₂ hd₂_mem
    rw [← SimpleGraph.Walk.cons_tail_support p₂] at hmem
    exact (List.mem_cons.mp hmem).resolve_left hbw.symm
  have hnd := hc'.support_nodup
  rw [← c'.take_spec hb', SimpleGraph.Walk.tail_support_append, List.nodup_append] at hnd
  exact hnd.2.2 w hw₁_tail w hw₂_tail rfl

/-- The canonical embedding `Sym2 S ↪ Sym2 V` induced by `Subtype.val`. -/
def sym2ValEmb (S : Set V) : Sym2 S ↪ Sym2 V where
  toFun := Sym2.map Subtype.val
  inj' := Sym2.map.injective Subtype.val_injective

@[simp]
theorem sym2ValEmb_apply (S : Set V) (e : Sym2 S) : sym2ValEmb S e = e.map Subtype.val :=
  rfl

/-- Lift an unoriented simple cycle of `G.induce S` to an unoriented simple cycle of `G`. -/
def simpleCycleMapInduce {G : SimpleGraph V} (S : Set V) (C : (G.induce S).SimpleCycle) :
    G.SimpleCycle :=
  ⟨C.edges.map (sym2ValEmb S), by
    obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
    refine ⟨_, c.map (SimpleGraph.Embedding.induce S).toHom, hc.map Subtype.val_injective,
      fun e ↦ ?_⟩
    simp only [Finset.mem_map, sym2ValEmb_apply, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff]
    rw [SimpleGraph.Walk.edges_map, List.mem_map]
    rfl⟩

@[simp]
theorem edges_simpleCycleMapInduce {G : SimpleGraph V} (S : Set V)
    (C : (G.induce S).SimpleCycle) :
    (simpleCycleMapInduce S C).edges = C.edges.map (sym2ValEmb S) :=
  rfl

private lemma mem_edges_of_mem_support_of_not_nil {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b), ¬p.Nil → ∀ z ∈ p.support, ∃ e ∈ p.edges, z ∈ e := by
  intro a b p hnil z hz
  induction p with
  | nil => exact (hnil SimpleGraph.Walk.Nil.nil).elim
  | @cons x y w _ q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨s(z, y), by simp, by simp⟩
    · cases q with
      | nil =>
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        exact ⟨s(x, y), by simp, by simp [hz]⟩
      | cons hadj' q' =>
        obtain ⟨e, he, hze⟩ := ih SimpleGraph.Walk.not_nil_cons hz
        exact ⟨e, List.mem_cons_of_mem _ he, hze⟩

private lemma isCycle_induce_of_isCycle {G : SimpleGraph V} {S : Set V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hmem : ∀ z ∈ c.support, z ∈ S) :
    (c.induce S hmem).IsCycle := by
  classical
  let c₁ := c.induce S hmem
  have hmap : c₁.map (SimpleGraph.Embedding.induce S).toHom = c :=
    SimpleGraph.Walk.map_induce c hmem
  have hne : c₁ ≠ .nil := fun h ↦ hc.not_nil (by
    have hn := (SimpleGraph.Walk.nil_map_iff (f := (SimpleGraph.Embedding.induce S).toHom)
      (p := c₁)).mpr (h ▸ SimpleGraph.Walk.Nil.nil)
    rwa [hmap] at hn)
  have htail : c₁.support.tail.Nodup := by
    have hs : c₁.support.tail.map Subtype.val = c.support.tail := by
      rw [List.map_tail]; simp [c₁]
    have hnd := hc.support_nodup; rw [← hs] at hnd; exact hnd.of_map _
  have hedges : c₁.edges.Nodup := by
    have he : c₁.edges.map (Sym2.map Subtype.val) = c.edges := by
      have hm := SimpleGraph.Walk.edges_map (SimpleGraph.Embedding.induce S).toHom c₁
      rw [hmap] at hm; exact hm.symm
    have hnd := hc.edges_nodup; rw [← he] at hnd; exact hnd.of_map _
  exact (SimpleGraph.Walk.isCycle_def c₁).mpr ⟨⟨hedges⟩, hne, htail⟩

/-- An unoriented simple cycle of `G` whose edges have all endpoints in `S` lifts to `G.induce S`.
-/
theorem exists_simpleCycleMapInduce_eq {G : SimpleGraph V} {S : Set V} {C : G.SimpleCycle}
    (hC : ∀ e ∈ C.edges, ∀ z ∈ e, z ∈ S) :
    ∃ C₁ : (G.induce S).SimpleCycle, simpleCycleMapInduce S C₁ = C := by
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
  have hmem : ∀ z ∈ c.support, z ∈ S := fun z hz ↦ by
    obtain ⟨e, he, hze⟩ := mem_edges_of_mem_support_of_not_nil c hc.not_nil z hz
    exact hC e ((SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff c hc e).mpr he) z hze
  refine ⟨SimpleGraph.SimpleCycle.ofWalk (c.induce S hmem) (isCycle_induce_of_isCycle hc hmem), ?_⟩
  ext e
  simp only [edges_simpleCycleMapInduce, Finset.mem_map, sym2ValEmb_apply,
    SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff]
  have heq : (c.induce S hmem).edges.map (Sym2.map Subtype.val) = c.edges := by
    have hm := SimpleGraph.Walk.edges_map (SimpleGraph.Embedding.induce S).toHom (c.induce S hmem)
    rw [SimpleGraph.Walk.map_induce] at hm; exact hm.symm
  rw [← heq, List.mem_map]

/-- Equivalence of universal quantification over simple cycles across a separating coalescence
decomposition. -/
theorem forall_simpleCycle_iff_of_sep {G : SimpleGraph V} {V₁ V₂ : Set V} {w : V}
    (huniv : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {w})
    (hno : ∀ x ∈ V₁, ∀ y ∈ V₂, x ≠ w → y ≠ w → ¬G.Adj x y)
    (P : Finset (Sym2 V) → Prop) :
    (∀ C : G.SimpleCycle, P C.edges) ↔
      (∀ C₁ : (G.induce V₁).SimpleCycle, P (C₁.edges.map (sym2ValEmb V₁))) ∧
      (∀ C₂ : (G.induce V₂).SimpleCycle, P (C₂.edges.map (sym2ValEmb V₂))) := by
  refine ⟨fun h ↦
    ⟨fun C₁ ↦ h (simpleCycleMapInduce V₁ C₁), fun C₂ ↦ h (simpleCycleMapInduce V₂ C₂)⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ C
  rcases simpleCycle_mem_left_or_right_of_sep huniv hinter hno C with hL | hR
  · obtain ⟨C₁, hC₁⟩ := exists_simpleCycleMapInduce_eq hL
    rw [← hC₁, edges_simpleCycleMapInduce]; exact h₁ C₁
  · obtain ⟨C₂, hC₂⟩ := exists_simpleCycleMapInduce_eq hR
    rw [← hC₂, edges_simpleCycleMapInduce]; exact h₂ C₂

end SeparatingDecomp

section CycleRecognitionAndDeletion

variable {V : Type*}

/-- `completeGraph (Fin 2)` is a tree. -/
theorem isTree_completeGraph_two : (SimpleGraph.completeGraph (Fin 2)).IsTree := by
  change (⊤ : SimpleGraph (Fin 2)).IsTree
  rw [← SimpleGraph.pathGraph_two_eq_top]
  exact SimpleGraph.isTree_pathGraph_add_one 1

/-- For `n ≥ 3`, `cycleGraph n` is unicyclic. -/
theorem isUnicyclic_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).IsUnicyclic := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [SimpleGraph.isUnicyclic_iff]
  refine ⟨SimpleGraph.connected_cycleGraph_add_one, ?_⟩
  have hsum := (SimpleGraph.cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin (m + 3), (SimpleGraph.cycleGraph (m + 3)).degree v = 2 :=
    fun _ ↦ SimpleGraph.cycleGraph_degree_three_le
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  rw [Fintype.card_fin]; omega

/-- The subgraph induced by an edge block (`K₂`) is a tree. -/
theorem isTree_induce_of_isEdgeBlock {G : SimpleGraph V} {B : Set V} (hB : G.IsEdgeBlock B) :
    (G.induce B).IsTree := by
  obtain ⟨e⟩ := (SimpleGraph.isEdgeBlock_iff_nonempty_iso_completeGraph_two.mp hB).2
  exact e.isTree_iff.mpr isTree_completeGraph_two

/-- The subgraph induced by a cycle block is unicyclic. -/
theorem isUnicyclic_induce_of_isCycleBlock {G : SimpleGraph V} {B : Set V} [Fintype B]
    [DecidableRel (G.induce B).Adj] (hB : G.IsCycleBlock B) :
    (G.induce B).IsUnicyclic := by
  obtain ⟨_, i, hi, ⟨e⟩⟩ := hB
  exact e.isUnicyclic_iff.mpr (isUnicyclic_cycleGraph hi)

private lemma two_le_degree_of_not_isCutVertex [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hcard : 3 ≤ Fintype.card V) (hcut : ∀ v, ¬G.IsCutVertex v) (v : V) :
    2 ≤ G.degree v := by
  classical
  by_contra hlt
  have hdeg : G.degree v = 0 ∨ G.degree v = 1 := by omega
  rcases hdeg with h0 | h1
  · have hemp : G.neighborFinset v = ∅ := Finset.card_eq_zero.mp (by simpa using h0)
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hwv⟩ := exists_ne v
    obtain ⟨p⟩ := hConn.preconnected v w
    cases p with
    | nil => exact hwv rfl
    | cons hadj _ =>
      have hmem : _ ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v _).mpr hadj
      rw [hemp] at hmem; simp at hmem
  · obtain ⟨u, hvu, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp h1
    have hcard_lt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
      have h2 := (Finset.card_insert_le u {v}).trans (by simp : ({v} : Finset V).card + 1 ≤ 2)
      rw [Finset.card_univ]; omega
    obtain ⟨z, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, not_or, true_and] at hz
    refine hcut u (SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mpr
      ⟨v, z, hvu.ne, hz.1, hConn.preconnected v z, fun p ↦ ?_⟩)
    cases p with
    | nil => exact (hz.2 rfl).elim
    | cons hadj q =>
      have heq : _ = u := huniq _ hadj; subst heq; exact List.mem_cons_of_mem _ q.start_mem_support

private lemma exists_iso_cycleGraph_of_isUnicyclic_of_not_isCutVertex [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hU : G.IsUnicyclic)
    (hcut : ∀ v, ¬G.IsCutVertex v) :
    ∃ i, 3 ≤ i ∧ Nonempty (G ≃g SimpleGraph.cycleGraph i) := by
  classical
  have hcard : 3 ≤ Fintype.card V := SimpleGraph.three_le_card_of_not_isAcyclic hU.not_isAcyclic
  have h2 : ∀ v : V, 2 ≤ G.degree v := two_le_degree_of_not_isCutVertex hU.1 hcard hcut
  have hsum_eq : ∑ _v : V, 2 = ∑ v : V, G.degree v := by
    rw [G.sum_degrees_eq_twice_card_edges, hU.2, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm]
  have hdeg2 : ∀ v : V, G.degree v = 2 := fun v ↦
    ((Finset.sum_eq_sum_iff_of_le (fun x _ ↦ h2 x)).mp hsum_eq v (Finset.mem_univ v)).symm
  have hnotAcyc := hU.not_isAcyclic; rw [SimpleGraph.not_isAcyclic_iff_exists_isCycle] at hnotAcyc
  obtain ⟨v₀, c, hc⟩ := hnotAcyc
  obtain ⟨m, hm⟩ : ∃ m, c.length = m + 3 := ⟨c.length - 3, by have := hc.three_le_length; omega⟩
  let g : Fin (m + 3) → V := fun i ↦ c.getVert i.1
  have hadj_succ : ∀ i : Fin (m + 3), G.Adj (g i) (g (i + 1)) := fun i ↦ by
    change G.Adj (c.getVert i.1) (c.getVert (i + 1).1)
    by_cases him : i.1 + 1 < m + 3
    · rw [show (i + 1).1 = i.1 + 1 from by rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt him]]
      exact c.adj_getVert_succ (by omega)
    · have hieq : i.1 = m + 2 := by omega
      have hi1 : (i + 1).1 = 0 := by
        rw [Fin.val_add, Fin.val_one, hieq, show m + 2 + 1 = m + 3 by omega, Nat.mod_self]
      have ha := c.adj_getVert_succ (i := m + 2) (by omega)
      have hv0 : c.getVert (m + 2 + 1) = c.getVert 0 := by
        rw [show m + 2 + 1 = c.length by omega, c.getVert_length, c.getVert_zero]
      rw [hi1, hieq]; rwa [hv0] at ha
  have hginj : Function.Injective g := fun i j hij ↦ Fin.ext
    (hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hij)
  have hneighbor : ∀ i : Fin (m + 3), G.neighborFinset (g i) = {g (i - 1), g (i + 1)} := by
    intro i
    have h1 : G.Adj (g i) (g (i + 1)) := hadj_succ i
    have h2 : G.Adj (g i) (g (i - 1)) := by simpa [sub_add_cancel] using (hadj_succ (i - 1)).symm
    have hne : g (i - 1) ≠ g (i + 1) := fun h ↦ by
      have h2eq : (2 : Fin (m + 3)) = 0 := by
        calc (2 : Fin (m + 3)) = (i + 1) - (i - 1) := by abel
        _ = (i - 1) - (i - 1) := by rw [hginj h]
        _ = 0 := sub_self _
      have hval := congrArg Fin.val h2eq; rw [Fin.val_zero, Fin.val_two] at hval; omega
    have hsub : ({g (i - 1), g (i + 1)} : Finset V) ⊆ G.neighborFinset (g i) := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr h2
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr ((Finset.mem_singleton.mp hx) ▸ h1)
    have hle : (G.neighborFinset (g i)).card ≤ ({g (i - 1), g (i + 1)} : Finset V).card := by
      rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree, hdeg2 (g i)]
    exact (Finset.eq_of_subset_of_card_le hsub hle).symm
  have hwalk_range : ∀ {a b : V} (p : G.Walk a b), a ∈ Set.range g → b ∈ Set.range g := by
    intro a b p ha; induction p with
    | nil => exact ha
    | cons hadj _ ih =>
      apply ih; obtain ⟨i, rfl⟩ := ha
      have hym : _ ∈ ({g (i - 1), g (i + 1)} : Finset V) :=
        hneighbor i ▸ (SimpleGraph.mem_neighborFinset G _ _).mpr hadj
      rcases Finset.mem_insert.mp hym with h | h
      · exact ⟨i - 1, h.symm⟩
      · exact ⟨i + 1, (Finset.mem_singleton.mp h).symm⟩
  let e : Fin (m + 3) ≃ V :=
    Equiv.ofBijective g ⟨hginj, fun z ↦ hwalk_range (hU.1.preconnected (g 0) z).some ⟨0, rfl⟩⟩
  refine ⟨m + 3, by omega, ⟨SimpleGraph.Iso.symm
    { toEquiv := e, map_rel_iff' {i j} := ⟨fun hadj ↦ ?_, fun hij ↦ ?_⟩ }⟩⟩
  · have hjmem : g j ∈ ({g (i - 1), g (i + 1)} : Finset V) :=
      hneighbor i ▸ (SimpleGraph.mem_neighborFinset G (g i) (g j)).mpr hadj
    rw [SimpleGraph.cycleGraph_adj]; rcases Finset.mem_insert.mp hjmem with hj1 | hj2
    · left; obtain rfl := hginj hj1; abel
    · right; obtain rfl := hginj (Finset.mem_singleton.mp hj2); abel
  · rw [SimpleGraph.cycleGraph_adj] at hij; rcases hij with hij | hij
    · obtain rfl := sub_eq_iff_eq_add'.mp hij; exact (hadj_succ j).symm
    · obtain rfl := sub_eq_iff_eq_add'.mp hij; exact hadj_succ i

/-- A graph has `Set.univ` as a cycle block if and only if it is unicyclic and has no cut vertex. -/
theorem isCycleBlock_univ_iff_isUnicyclic_and_not_isCutVertex [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsCycleBlock Set.univ ↔ G.IsUnicyclic ∧ ∀ v, ¬G.IsCutVertex v := by
  classical
  let _ : Fintype (Set.univ : Set V) := Fintype.ofFinite _
  refine ⟨fun hC ↦ ⟨G.induceUnivIso.isUnicyclic_iff.mp (isUnicyclic_induce_of_isCycleBlock hC),
    fun v ↦ (G.induceUnivIso.isCutVertex_iff (v := ⟨v, Set.mem_univ v⟩)).not.mpr
      (hC.1.not_isCutVertex ⟨v, Set.mem_univ v⟩)⟩, fun ⟨hU, hcut⟩ ↦ ?_⟩
  obtain ⟨i, hi, ⟨e⟩⟩ := exists_iso_cycleGraph_of_isUnicyclic_of_not_isCutVertex hU hcut
  exact ⟨SimpleGraph.isBlock_univ_of_forall_not_isCutVertex hU.1 hcut, i, hi,
    ⟨G.induceUnivIso.trans e⟩⟩

/-- A finite simple graph with no cut vertices has `Set.univ` as a cycle block if and only if it
is unicyclic. -/
theorem isCycleBlock_univ_iff_isUnicyclic [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcut : ∀ v, ¬G.IsCutVertex v) :
    G.IsCycleBlock Set.univ ↔ G.IsUnicyclic := by
  rw [isCycleBlock_univ_iff_isUnicyclic_and_not_isCutVertex]
  exact ⟨And.left, fun hU ↦ ⟨hU, hcut⟩⟩

private lemma not_isBridge_of_mem_simpleCycle {G : SimpleGraph V} {C : G.SimpleCycle}
    {e : Sym2 V} (he : e ∈ C.edges) : ¬G.IsBridge e := by
  obtain ⟨_, c, hc, rfl⟩ := C.exists_ofWalk_eq
  rw [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff] at he
  exact fun hbr ↦ hbr.notMem_edges_of_isCycle hc he

private lemma isCycleBlock_unique_pair_of_mem_simpleCycle [Finite V] {G : SimpleGraph V}
    (hG : G.IsCactus) {C : G.SimpleCycle} {u v : V} (he : s(u, v) ∈ C.edges) :
    ∃ B, G.IsCycleBlock B ∧ {u, v} ⊆ B := by
  have huv : G.Adj u v := C.edges_subset_edgeSet he
  have hnb : ¬G.IsBridge s(u, v) := not_isBridge_of_mem_simpleCycle he
  obtain ⟨B, ⟨hB, huvB⟩, -⟩ := huv.existsUnique_isBlock_superset_pair
  have hBn : B.Nontrivial := ⟨u, huvB (by simp), v, huvB (by simp), huv.ne⟩
  rcases hG.2 B hB with hsub | hedge | hcyc
  · exact (hBn.not_subsingleton hsub).elim
  · exfalso
    have hpair : B = {u, v} := (Set.eq_of_subset_of_ncard_le huvB
      (by rw [hedge.2, Set.ncard_pair huv.ne]) (Set.toFinite B)).symm
    obtain ⟨p, hp⟩ := (by_contra fun hn ↦ hnb (SimpleGraph.isBridge_iff.mpr hn) :
      (G.deleteEdges {s(u, v)}).Reachable u v).exists_isPath
    have hp_ne : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne huv.ne
    have hadj' := p.adj_snd hp_ne
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj'
    let p' := p.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le {s(u, v)}))
    have hBeq := hB.eq_of_subset
      (SimpleGraph.induce_union_connected hB.connected.preconnected
        p'.connected_induce_support.preconnected ⟨u, huvB (by simp), p'.start_mem_support⟩)
      ((hp.map Function.injective_id).not_isCutVertex_induce_union_support hB.connected
        hB.not_isCutVertex (huvB (by simp)) (huvB (by simp))) Set.subset_union_left
    have hsnd_mem : p.snd ∈ B := by
      rw [hBeq]; refine Or.inr ?_; change p.snd ∈ p'.support
      simp [p', List.mem_of_mem_tail (p.snd_mem_tail_support hp_ne)]
    rw [hpair] at hsnd_mem
    rcases hsnd_mem with h | h
    · exact hadj'.1.ne' h
    · rw [Set.mem_singleton_iff] at h; exact hadj'.2 (by rw [h])
  · exact ⟨B, hcyc, huvB⟩

private lemma subset_isBlock_of_isBlock_deleteEdges [Finite V] {G : SimpleGraph V}
    (hConn : G.Connected) {e : Sym2 V} {D : Set V} (hD : (G.deleteEdges {e}).IsBlock D)
    (hDn : D.Nontrivial) :
    ∃ B', G.IsBlock B' ∧ D ⊆ B' := by
  classical
  obtain ⟨a, haD, b, hbD, hab⟩ := hDn
  obtain ⟨v₁, hv₁D, hadj'⟩ := hD.exists_adj_of_mem_of_ne haD hbD hab
  have hadj : G.Adj a v₁ := SimpleGraph.deleteEdges_le {e} hadj'
  obtain ⟨B', ⟨hB', hav₁B'⟩, -⟩ := hadj.existsUnique_isBlock_superset_pair
  refine ⟨B', hB', fun z hzD ↦ by_contra fun hzB' ↦ ?_⟩
  obtain ⟨Bz, hBz, hzBz⟩ := G.exists_isBlock_mem z
  have hne_B : B' ≠ Bz := fun h ↦ hzB' (h ▸ hzBz)
  have hTree := G.blockCutGraph_isTree_iff.mpr hConn
  obtain ⟨q, hq, -⟩ := hTree.existsUnique_path (.inl ⟨B', hB'⟩) (.inl ⟨Bz, hBz⟩)
  have hq_nil : ¬q.Nil :=
    SimpleGraph.Walk.not_nil_of_ne (fun h ↦ hne_B (congrArg Subtype.val (Sum.inl.inj h)))
  cases hq_eq : q with
  | nil => exact (hq_nil (hq_eq ▸ SimpleGraph.Walk.Nil.nil)).elim
  | cons hbc q_rest =>
    rename_i y
    rcases y with C | c
    · simp at hbc
    · have hcB' : (c : V) ∈ B' := (G.blockCutGraph_adj_block_cutVertex ⟨B', hB'⟩ c).1 hbc
      have hzc : z ≠ c := fun h ↦ hzB' (h ▸ hcB')
      obtain ⟨x, hxD, hxB', hxc⟩ : ∃ x ∈ D, x ∈ B' ∧ x ≠ (c : V) :=
        if hac : a = c then ⟨v₁, hv₁D, hav₁B' (by simp), fun h ↦ hadj.ne (hac.trans h.symm)⟩
        else ⟨a, haD, hav₁B' (by simp), hac⟩
      obtain ⟨p', hp'⟩ := SimpleGraph.exists_walk_forall_mem_support_mem_and_ne
        hD.connected hD.not_isCutVertex hxD hzD hxc hzc
      let p : G.Walk x z := p'.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le {e}))
      have hcp : (c : V) ∉ p.support := by
        intro hc_mem; rw [SimpleGraph.Walk.support_map, List.mem_map] at hc_mem
        obtain ⟨y', hy', hy'_eq⟩ := hc_mem; exact (hp' y' hy').2 hy'_eq
      have h_all_bc : ∀ r : G.blockCutGraph.Walk (.inl ⟨B', hB'⟩) (.inl ⟨Bz, hBz⟩),
          (.inr c : G.BlockCutVertex) ∈ r.support := fun r ↦ by
        have hreq : r.bypass = q := (hTree.existsUnique_path _ _).unique r.bypass_isPath hq
        have hmem : (.inr c : G.BlockCutVertex) ∈ q.support := by
          rw [hq_eq]; exact List.mem_cons_of_mem _ q_rest.start_mem_support
        rw [← hreq] at hmem; exact r.support_bypass_subset_support hmem
      exact hcp ((SimpleGraph.CutVertex.forall_mem_support_iff_blockCutGraph
        c ⟨B', hB'⟩ ⟨Bz, hBz⟩ hxB' hzBz hxc hzc).mpr h_all_bc p)

private lemma isEdgeBlock_of_isAcyclic_induce [Finite V] {G : SimpleGraph V} {D : Set V}
    (hD : G.IsBlock D) (hDn : D.Nontrivial) (hAcyc : (G.induce D).IsAcyclic) :
    G.IsEdgeBlock D := by
  have hfin : D.Finite := Set.toFinite D
  have h2 : 2 ≤ D.ncard := by
    obtain ⟨a, ha, b, hb, hab⟩ := hDn
    exact (Set.one_lt_ncard_iff hfin).mpr ⟨a, b, ha, hb, hab⟩
  have hnot3 : ¬(3 ≤ D.ncard) := by
    intro h3
    have h3e : 3 ≤ D.encard := by rw [← hfin.cast_ncard_eq]; exact_mod_cast h3
    have hvc : (G.induce D).IsVertexConnected 2 := by
      rw [SimpleGraph.isVertexConnected_two_iff, ENat.card_coe_set_eq]
      exact ⟨h3e, hD.connected, hD.not_isCutVertex⟩
    have hnbr := SimpleGraph.isEdgeConnected_two_iff_forall_not_isBridge.mp hvc.isEdgeConnected
    obtain ⟨a, haD, b, hbD, hab⟩ := hDn
    obtain ⟨x, hxD, hadj⟩ := hD.exists_adj_of_mem_of_ne haD hbD hab
    exact hnbr _ (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hAcyc
      (SimpleGraph.induce_adj.mpr hadj : (G.induce D).Adj ⟨a, haD⟩ ⟨x, hxD⟩))
  exact ⟨hD, by omega⟩

/-- Deleting an edge belonging to a simple cycle of a finite cactus graph produces a cactus graph.
-/
theorem deleteEdges_singleton_of_mem_cycle_of_isCactus [Finite V] {G : SimpleGraph V}
    (hG : G.IsCactus) {C : G.SimpleCycle} {e : Sym2 V} (he : e ∈ C.edges) :
    (G.deleteEdges {e}).IsCactus := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨B, hBcyc, huvB⟩ := isCycleBlock_unique_pair_of_mem_simpleCycle hG he
    have hB : G.IsBlock B := hBcyc.1
    refine ⟨hG.1.preconnected.connected_deleteEdges_of_not_isBridge
      (not_isBridge_of_mem_simpleCycle he), fun D hD ↦ ?_⟩
    by_cases hsub : D.Subsingleton
    · exact Or.inl hsub
    · have hDn : D.Nontrivial := Set.not_subsingleton_iff.mp hsub
      obtain ⟨B', hB', hDB'⟩ := subset_isBlock_of_isBlock_deleteEdges hG.1 hD hDn
      by_cases hBB' : B' = B
      · subst hBB'
        let _ : Fintype B' := Fintype.ofFinite B'
        let eB : Sym2 B' := s(⟨u, huvB (by simp)⟩, ⟨v, huvB (by simp)⟩)
        have hcyc1 := (isUnicyclic_induce_of_isCycleBlock hBcyc).cyclomaticNumber_eq_one
        have h3e : 3 ≤ B'.encard := by
          rw [← (Set.toFinite B').cast_ncard_eq]; exact_mod_cast hBcyc.three_le_ncard
        have hnbrB := SimpleGraph.isEdgeConnected_two_iff_forall_not_isBridge.mp
          (hB.isVertexConnected_two h3e).isEdgeConnected eB
        have hcyc0 : ((G.induce B').deleteEdges {eB}).cyclomaticNumber = 0 := by
          have hdel := SimpleGraph.cyclomaticNumber_deleteEdges_singleton_of_not_isBridge
            (e := eB) (C.edges_subset_edgeSet he) hnbrB
          omega
        have hEq : (G.deleteEdges {s(u, v)}).induce B' = (G.induce B').deleteEdges {eB} := by
          ext x y
          simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
            and_congr_right_iff]
          intro _; rw [not_iff_not, Sym2.eq_iff, Sym2.eq_iff]; simp [Subtype.ext_iff]
        have hAcycB : ((G.deleteEdges {s(u, v)}).induce B').IsAcyclic :=
          hEq ▸ SimpleGraph.cyclomaticNumber_eq_zero_iff_isAcyclic.mp hcyc0
        exact Or.inr (Or.inl (isEdgeBlock_of_isAcyclic_induce hD hDn
          (hAcycB.embedding ((G.deleteEdges {s(u, v)}).induceHomOfLE hDB'))))
      · have hEq : (G.deleteEdges {s(u, v)}).induce B' = G.induce B' := by
          ext x y
          simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
            and_iff_left_iff_imp]
          intro _ hxy
          have huB' : u ∈ B' := by
            rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact x.2; exact y.2]
          have hvB' : v ∈ B' := by
            rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact y.2; exact x.2]
          exact hBB' (hB'.eq_of_adj_mem hB (C.edges_subset_edgeSet he) huB' hvB'
            (huvB (by simp)) (huvB (by simp)))
        have hDB'_eq : D = B' := hD.eq_of_subset
          (by rw [hEq]; exact hB'.connected) (by rw [hEq]; exact hB'.not_isCutVertex) hDB'
        subst hDB'_eq
        rcases hG.2 D hB' with hDsub | hDedge | ⟨-, i, hi, ⟨ψ⟩⟩
        · exact (hDn.not_subsingleton hDsub).elim
        · exact Or.inr (Or.inl ⟨hD, hDedge.2⟩)
        · exact Or.inr (Or.inr ⟨hD, i, hi, ⟨RelIso.trans
            { toEquiv := Equiv.refl _, map_rel_iff' := by rw [hEq]; exact Iff.rfl } ψ⟩⟩)

end CycleRecognitionAndDeletion

section SignedDecomp

variable {V : Type*}

/-- A leaf block `B` with unique cut vertex `w` in `Γ.toSimpleGraph` yields a signed coalescence
decomposition of `Γ` into `Bᶜ ∪ {w}` and `B` across `w`. -/
theorem isCoalescenceDecomp_compl_union_singleton_of_leaf_isBlock [Finite V]
    {Γ : SignedSimpleGraph V} {B : Set V} {w : V} (hB : Γ.toSimpleGraph.IsBlock B)
    (hw : w ∈ B) (huniq : ∀ y ∈ B, Γ.toSimpleGraph.IsCutVertex y → y = w) :
    Γ.IsCoalescenceDecomp w (Bᶜ ∪ {w}) B :=
  SignedSimpleGraph.isCoalescenceDecomp_iff.mpr
    (sep_compl_union_singleton_of_leaf_isBlock hB hw huniq)

private lemma card_filter_induce_map_eq {S : Set V} (H : SimpleGraph V) (E : Finset (Sym2 S))
    [DecidablePred (· ∈ (H.induce S).edgeSet)] [DecidablePred (· ∈ H.edgeSet)] :
    (E.filter fun e ↦ e ∈ (H.induce S).edgeSet).card =
      ((E.map (sym2ValEmb S)).filter fun e ↦ e ∈ H.edgeSet).card := by
  have heq : (E.filter fun e ↦ e ∈ (H.induce S).edgeSet).map (sym2ValEmb S) =
      (E.map (sym2ValEmb S)).filter fun e ↦ e ∈ H.edgeSet := by
    ext e; simp only [Finset.mem_map, Finset.mem_filter, sym2ValEmb_apply]
    constructor
    · rintro ⟨e₀, ⟨he₀, he₀_h⟩, rfl⟩
      exact ⟨⟨e₀, he₀, rfl⟩, by induction e₀ using Sym2.ind with | _ a b => exact he₀_h⟩
    · rintro ⟨⟨e₀, he₀, rfl⟩, he_h⟩
      exact ⟨e₀, ⟨he₀, by induction e₀ using Sym2.ind with | _ a b => exact he_h⟩, rfl⟩
  rw [← heq, Finset.card_map]

/-- Positive edge counts in `Γ.induce S` equal positive edge counts in `Γ` along
`sym2ValEmb S`. -/
@[simp]
theorem posEdgeCount_induce_map (Γ : SignedSimpleGraph V) (S : Set V) (E : Finset (Sym2 S)) :
    (Γ.induce S).posEdgeCount E = Γ.posEdgeCount (E.map (sym2ValEmb S)) := by
  classical
  rw [SignedSimpleGraph.posEdgeCount_def, SignedSimpleGraph.posEdgeCount_def,
    SignedSimpleGraph.pos_induce]
  exact card_filter_induce_map_eq Γ.pos E

/-- Negative edge counts in `Γ.induce S` equal negative edge counts in `Γ` along
`sym2ValEmb S`. -/
@[simp]
theorem negEdgeCount_induce_map (Γ : SignedSimpleGraph V) (S : Set V) (E : Finset (Sym2 S)) :
    (Γ.induce S).negEdgeCount E = Γ.negEdgeCount (E.map (sym2ValEmb S)) := by
  classical
  rw [SignedSimpleGraph.negEdgeCount_def, SignedSimpleGraph.negEdgeCount_def,
    SignedSimpleGraph.neg_induce]
  exact card_filter_induce_map_eq Γ.neg E

private lemma forall_simpleCycle_induce_iff {Γ : SignedSimpleGraph V} (S : Set V)
    (R : ℕ → ℕ → Prop) :
    (∀ C : (Γ.induce S).toSimpleGraph.SimpleCycle,
      R ((Γ.induce S).posEdgeCount C.edges) ((Γ.induce S).negEdgeCount C.edges)) ↔
      (∀ C : (Γ.toSimpleGraph.induce S).SimpleCycle,
        R (Γ.posEdgeCount (C.edges.map (sym2ValEmb S)))
          (Γ.negEdgeCount (C.edges.map (sym2ValEmb S)))) := by
  have heq := Γ.toSimpleGraph_induce S
  refine ⟨fun h C ↦ ?_, fun h C ↦ ?_⟩
  · have hC := h (⟨C.1, by rw [heq]; exact C.2⟩ : (Γ.induce S).toSimpleGraph.SimpleCycle)
    simp only [posEdgeCount_induce_map, negEdgeCount_induce_map,
      SimpleGraph.SimpleCycle.edges_def] at hC ⊢; exact hC
  · have hC := h (⟨C.1, by rw [← heq]; exact C.2⟩ : (Γ.toSimpleGraph.induce S).SimpleCycle)
    simp only [posEdgeCount_induce_map, negEdgeCount_induce_map,
      SimpleGraph.SimpleCycle.edges_def] at hC ⊢; exact hC

/-- A relation `R` between positive and negative edge counts holds on all simple cycles of `Γ` if
and only if it holds on all simple cycles of both pieces of a coalescence decomposition
`Γ.IsCoalescenceDecomp w V₁ V₂` (for instance `R = (· = ·)` or `R = (· ≠ ·)`). -/
theorem forall_simpleCycle_iff_sep {Γ : SignedSimpleGraph V} {w : V} {V₁ V₂ : Set V}
    (h : Γ.IsCoalescenceDecomp w V₁ V₂) (R : ℕ → ℕ → Prop) :
    (∀ C : Γ.toSimpleGraph.SimpleCycle,
        R (Γ.posEdgeCount C.edges) (Γ.negEdgeCount C.edges)) ↔
      (∀ C₁ : (Γ.induce V₁).toSimpleGraph.SimpleCycle,
        R ((Γ.induce V₁).posEdgeCount C₁.edges) ((Γ.induce V₁).negEdgeCount C₁.edges)) ∧
      (∀ C₂ : (Γ.induce V₂).toSimpleGraph.SimpleCycle,
        R ((Γ.induce V₂).posEdgeCount C₂.edges) ((Γ.induce V₂).negEdgeCount C₂.edges)) := by
  rw [forall_simpleCycle_induce_iff V₁ R, forall_simpleCycle_induce_iff V₂ R]
  exact forall_simpleCycle_iff_of_sep h.1 h.2.1 h.2.2
    (fun E ↦ R (Γ.posEdgeCount E) (Γ.negEdgeCount E))

/-- Deleting an edge of a simple cycle in a finite signed cactus graph leaves a signed graph whose
underlying simple graph is a cactus graph. -/
theorem toSimpleGraph_deleteEdges_isCactus_of_mem_cycle [Finite V] {Γ : SignedSimpleGraph V}
    (hΓ : Γ.toSimpleGraph.IsCactus) {C : Γ.toSimpleGraph.SimpleCycle} {e : Sym2 V}
    (he : e ∈ C.edges) :
    (Γ.deleteEdges {e}).toSimpleGraph.IsCactus := by
  rw [SignedSimpleGraph.toSimpleGraph_deleteEdges]
  exact deleteEdges_singleton_of_mem_cycle_of_isCactus hΓ he

private lemma card_filter_deleteEdges_eq {H : SimpleGraph V} {E : Set (Sym2 V)}
    {s : Finset (Sym2 V)} (hnot : ∀ e ∈ s, e ∉ E)
    {d₁ : DecidablePred (· ∈ (H.deleteEdges E).edgeSet)} {d₂ : DecidablePred (· ∈ H.edgeSet)} :
    (@Finset.filter _ (· ∈ (H.deleteEdges E).edgeSet) d₁ s).card =
      (@Finset.filter _ (· ∈ H.edgeSet) d₂ s).card := by
  classical
  rw [Finset.filter_congr_decidable (s := s) (h := d₁),
    Finset.filter_congr_decidable (s := s) (h := d₂)]
  congr 1; ext e
  simp only [Finset.mem_filter, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff]
  exact ⟨fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, hb, hnot e ha⟩⟩

/-- Any property of `(Γ.posEdgeCount C.edges, Γ.negEdgeCount C.edges)` holding for all simple
cycles of `Γ` is preserved under deleting any edge set `E`. -/
theorem forall_simpleCycle_deleteEdges {Γ : SignedSimpleGraph V} (E : Set (Sym2 V))
    (R : ℕ → ℕ → Prop) (hR : ∀ C : Γ.toSimpleGraph.SimpleCycle,
      R (Γ.posEdgeCount C.edges) (Γ.negEdgeCount C.edges)) :
    ∀ C' : (Γ.deleteEdges E).toSimpleGraph.SimpleCycle,
      R ((Γ.deleteEdges E).posEdgeCount C'.edges) ((Γ.deleteEdges E).negEdgeCount C'.edges) := by
  classical
  intro C'
  have hle : (Γ.deleteEdges E).toSimpleGraph ≤ Γ.toSimpleGraph :=
    (SignedSimpleGraph.toSimpleGraph_deleteEdges Γ E).symm ▸ SimpleGraph.deleteEdges_le E
  let C : Γ.toSimpleGraph.SimpleCycle := ⟨C'.edges, by
    obtain ⟨u, c, hc, rfl⟩ := C'.exists_ofWalk_eq
    refine ⟨u, c.mapLe hle, hc.map Function.injective_id, fun e ↦ ?_⟩; simp⟩
  have hnot : ∀ e ∈ C'.edges, e ∉ E := fun e he heE ↦ by
    have heset := C'.edges_subset_edgeSet he
    rw [SignedSimpleGraph.toSimpleGraph_deleteEdges, SimpleGraph.edgeSet_deleteEdges] at heset
    exact heset.2 heE
  have hpos : (Γ.deleteEdges E).posEdgeCount C'.edges = Γ.posEdgeCount C.edges := by
    rw [SignedSimpleGraph.posEdgeCount_def, SignedSimpleGraph.posEdgeCount_def,
      SignedSimpleGraph.pos_deleteEdges]
    exact card_filter_deleteEdges_eq hnot
  have hneg : (Γ.deleteEdges E).negEdgeCount C'.edges = Γ.negEdgeCount C.edges := by
    rw [SignedSimpleGraph.negEdgeCount_def, SignedSimpleGraph.negEdgeCount_def,
      SignedSimpleGraph.neg_deleteEdges]
    exact card_filter_deleteEdges_eq hnot
  rw [hpos, hneg]; exact hR C

end SignedDecomp

end Papers.arxiv_2310_12784
