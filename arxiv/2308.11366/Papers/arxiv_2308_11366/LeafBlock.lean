module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, "A class of graphs of zero
   Turán density in a hypercube", arXiv:2308.11366 (v1), https://arxiv.org/abs/2308.11366v1 (DOI:
   https://doi.org/10.1017/s0963548324000063; Combinatorics, Probability and Computing, 2024).
   Original paper copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.CactusGraph.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.PartiteRepresentation

import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest

/-!
# Leaf-Block Decomposition and Bridge-Path Supergraph Completion

This module establishes the block-tree decomposition and component-bridging infrastructure for
finite graphs whose blocks admit partite representations, formalizing the structural reductions in
Maria Axenovich, *"A class of graphs of zero Turán density in a hypercube"*
(`arXiv:2308.11366v1`):

1. **Block-count lower bound and single-block case**: every finite connected graph satisfies
   `1 ≤ H.blockCount`, and when `H.blockCount = 1` the entire vertex set `Set.univ` forms the
   unique block of `H`, transferring `HasKPartiteRep` and `HasPartiteRep` from `H.induce Set.univ`
   to `H`.
2. **Induced-subgraph isomorphisms and edge-separated copy gluing**: canonical graph isomorphism
   `(H.induce S).induce D ≃g H.induce (Subtype.val '' D)`, inclusion copy `induceSubsetCopy`, and
   copy-gluing combinator `glueCopyOfEdgeSep` assembling copies of `H.induce S'` and `H.induce B₀`
   agreeing on their shared vertex `v'` and disjoint elsewhere.
3. **Leaf-block decomposition (`2 ≤ H.blockCount`)**: via `blockCutGraph_isTree_iff`, every finite
   connected graph with at least two blocks possesses a leaf block `B₀` containing a unique cut
   vertex `v'` of `H`; setting `S' = (Set.univ \ B₀) ∪ {v'}` yields a connected induced subgraph
   `H.induce S'` edge-separated from `B₀` at `v'`, with
   `(H.induce S').blockCount = H.blockCount - 1` and every block of `H.induce S'` mapping
   bijectively to a block `C ≠ B₀` of `H`.
4. **Bipartiteness and bridge-path connected supergraph completion**: every finite connected graph
   whose blocks are bipartite is itself bipartite (pasting `Fin 2`-colorings across leaf-block
   decompositions), and every finite nonempty graph whose blocks admit partite representations
   extends via bridge edges to a connected bipartite spanning supergraph whose blocks all admit
   partite representations.

## Main declarations

- `Papers.arxiv_2308_11366.one_le_blockCount_of_connected`,
  `Papers.arxiv_2308_11366.isBlock_univ_of_blockCount_eq_one`,
  `Papers.arxiv_2308_11366.hasKPartiteRep_of_blockCount_eq_one`,
  `Papers.arxiv_2308_11366.hasPartiteRep_of_blockCount_eq_one`.
- `Papers.arxiv_2308_11366.induceInduceImageIso`,
  `Papers.arxiv_2308_11366.induceSubsetCopy`,
  `Papers.arxiv_2308_11366.glueCopyOfEdgeSep`.
- `Papers.arxiv_2308_11366.exists_leaf_block`,
  `Papers.arxiv_2308_11366.exists_leaf_block_decomposition`,
  `Papers.arxiv_2308_11366.hasPartiteRep_induce_of_isBlock_image`,
  `Papers.arxiv_2308_11366.hasKPartiteRep_induce_of_isBlock_image`.
- `Papers.arxiv_2308_11366.isBipartite_of_connected_forall_isBlock_isBipartite`,
  `Papers.arxiv_2308_11366.isBipartite_of_forall_isBlock_hasPartiteRep`,
  `Papers.arxiv_2308_11366.exists_connected_bipartite_supergraph_of_forall_isBlock_hasPartiteRep`,
  `Papers.arxiv_2308_11366.hasZeroHypercubeTuranDensity_of_isEmpty`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.11366v1`):
- Proof of  (base case $\ell = 1$, leaf-block decomposition $H = H' \cup H''$ at
  $v'$ for $\ell \ge 2$, and copy assembly $H^* \cup F_i^*$):
  `one_le_blockCount_of_connected`, `isBlock_univ_of_blockCount_eq_one`,
  `hasPartiteRep_of_blockCount_eq_one`, `exists_leaf_block_decomposition`, `glueCopyOfEdgeSep`.
-  (reduction of arbitrary finite graphs whose blocks admit partite representations
  to connected bipartite graphs): `isBipartite_of_forall_isBlock_hasPartiteRep`,
  `exists_connected_bipartite_supergraph_of_forall_isBlock_hasPartiteRep`,
  `hasZeroHypercubeTuranDensity_of_isEmpty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_11366

open Set SimpleGraph

/-! ### 1. Block-Count Lower Bound and Single-Block Graphs -/

section SingleBlock

/-- Every finite connected simple graph has at least one block. -/
theorem one_le_blockCount_of_connected {W : Type*} [Finite W] {H : SimpleGraph W}
    (hconn : H.Connected) : 1 ≤ H.blockCount := by
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨B, hB, -⟩ := H.exists_isBlock_mem v₀
  rw [blockCount_def]
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨B, hB⟩

/-- A finite simple graph with at most one block has no cut vertices. -/
theorem not_isCutVertex_of_blockCount_le_one {W : Type*} [Finite W] {H : SimpleGraph W}
    (h1 : H.blockCount ≤ 1) (v : W) : ¬H.IsCutVertex v := by
  intro hv
  obtain ⟨B, C, hB, hC, hBC, -, -⟩ := hv.exists_isBlock_ne
  have hsub : ({B, C} : Set (Set W)) ⊆ {D : Set W | H.IsBlock D} := by
    intro D hD
    rcases Set.mem_insert_iff.mp hD with rfl | hDC
    · exact hB
    · exact (Set.mem_singleton_iff.mp hDC) ▸ hC
  have hle : ({B, C} : Set (Set W)).ncard ≤ H.blockCount := by
    rw [blockCount_def]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair hBC] at hle
  omega

/-- If a finite connected graph `H` has `H.blockCount = 1`, then `Set.univ` is a block of `H`. -/
theorem isBlock_univ_of_blockCount_eq_one {W : Type*} [Finite W] {H : SimpleGraph W}
    (hconn : H.Connected) (h1 : H.blockCount = 1) : H.IsBlock Set.univ :=
  isBlock_univ_of_forall_not_isCutVertex hconn
    (not_isCutVertex_of_blockCount_le_one h1.le)

/-- If a finite connected graph `H` has `H.blockCount = 1` and every block of `H` admits a
`k`-partite representation, then `H` itself admits a `k`-partite representation. -/
theorem hasKPartiteRep_of_blockCount_eq_one {W : Type*} [Finite W] {H : SimpleGraph W} {k : ℕ}
    (hconn : H.Connected) (h1 : H.blockCount = 1)
    (hblocks : ∀ B : Set W, H.IsBlock B → (H.induce B).HasKPartiteRep k) :
    H.HasKPartiteRep k :=
  H.induceUnivIso.hasKPartiteRep_iff.mp
    (hblocks Set.univ (isBlock_univ_of_blockCount_eq_one hconn h1))

/-- If a finite connected graph `H` has `H.blockCount = 1` and every block of `H` admits a partite
representation, then `H` itself admits a partite representation. -/
theorem hasPartiteRep_of_blockCount_eq_one {W : Type*} [Finite W] {H : SimpleGraph W}
    (hconn : H.Connected) (h1 : H.blockCount = 1)
    (hblocks : ∀ B : Set W, H.IsBlock B → (H.induce B).HasPartiteRep) :
    H.HasPartiteRep :=
  H.induceUnivIso.hasPartiteRep_iff.mp
    (hblocks Set.univ (isBlock_univ_of_blockCount_eq_one hconn h1))

end SingleBlock

/-! ### 2. Induced-Subgraph Isomorphisms and Edge-Separated Copy Gluing -/

section GluingAndInduce

/-- Canonical graph isomorphism between the iterated induced subgraph `(H.induce S).induce D` and
`H.induce (Subtype.val '' D)`. -/
noncomputable def induceInduceImageIso {W : Type*} (H : SimpleGraph W) (S : Set W) (D : Set S) :
    (H.induce S).induce D ≃g H.induce (Subtype.val '' D) where
  toFun x := ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y :=
    let z := y.2.choose
    let hz := y.2.choose_spec
    ⟨⟨y.1, hz.2 ▸ z.2⟩, (Subtype.ext hz.2 : z = ⟨y.1, hz.2 ▸ z.2⟩) ▸ hz.1⟩
  left_inv _ := by ext1; ext1; rfl
  right_inv _ := by ext1; rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem induceInduceImageIso_apply_coe {W : Type*} (H : SimpleGraph W) (S : Set W) (D : Set S)
    (x : D) : ((induceInduceImageIso H S D x : Subtype.val '' D) : W) = x.1.1 := rfl

@[simp]
theorem induceInduceImageIso_symm_apply_coe {W : Type*} (H : SimpleGraph W) (S : Set W)
    (D : Set S) (y : Subtype.val '' D) :
    (((induceInduceImageIso H S D).symm y : D).1 : W) = y.1 := rfl

/-- Canonical subgraph copy of `H.induce A` inside `H.induce B` when `A ⊆ B`. -/
def induceSubsetCopy {W : Type*} (H : SimpleGraph W) {A B : Set W} (hAB : A ⊆ B) :
    (H.induce A).Copy (H.induce B) where
  toHom := ⟨fun x ↦ ⟨x.1, hAB x.2⟩, fun h ↦ h⟩
  injective' x y h := by cases x; cases y; cases h; rfl

@[simp]
theorem induceSubsetCopy_apply_coe {W : Type*} (H : SimpleGraph W) {A B : Set W} (hAB : A ⊆ B)
    (x : A) : ((induceSubsetCopy H hAB x : B) : W) = x.1 := rfl

/-- Underlying vertex map gluing `f₁ : (H.induce S').Copy G` and `f₂ : (H.induce B₀).Copy G` on a
covering `S' ∪ B₀ = Set.univ`. -/
noncomputable def glueCopyMap {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {S' B₀ : Set W} (hunion : S' ∪ B₀ = Set.univ)
    (f₁ : (H.induce S').Copy G) (f₂ : (H.induce B₀).Copy G) (x : W) : V := by
  classical
  exact if hx : x ∈ S' then f₁ ⟨x, hx⟩
    else f₂ ⟨x, (hunion ▸ Set.mem_univ x).resolve_left hx⟩

private lemma glueCopyMap_of_mem_left {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {S' B₀ : Set W} (hunion : S' ∪ B₀ = Set.univ)
    (f₁ : (H.induce S').Copy G) (f₂ : (H.induce B₀).Copy G) {x : W} (hx : x ∈ S') :
    glueCopyMap hunion f₁ f₂ x = f₁ ⟨x, hx⟩ := by
  classical
  dsimp only [glueCopyMap]
  split_ifs
  rfl

private lemma glueCopyMap_of_mem_right {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {S' B₀ : Set W} {v' : W} (hv'S' : v' ∈ S') (hv'B₀ : v' ∈ B₀)
    (hunion : S' ∪ B₀ = Set.univ) (hinter : S' ∩ B₀ = {v'})
    (f₁ : (H.induce S').Copy G) (f₂ : (H.induce B₀).Copy G)
    (hagree : f₁ ⟨v', hv'S'⟩ = f₂ ⟨v', hv'B₀⟩) {y : W} (hy : y ∈ B₀) :
    glueCopyMap hunion f₁ f₂ y = f₂ ⟨y, hy⟩ := by
  classical
  dsimp only [glueCopyMap]
  split_ifs with hyS
  · have hyv : y = v' := Set.mem_singleton_iff.mp (hinter ▸ ⟨hyS, hy⟩)
    subst hyv
    exact hagree
  · rfl

/-- Glue copies `f₁ : (H.induce S').Copy G` and `f₂ : (H.induce B₀).Copy G` of two induced
subgraphs covering `Set.univ`, intersecting in `{v'}`, and separating all edges of `H`, provided
`f₁` and `f₂` agree at `v'` and have disjoint images away from `v'`. -/
noncomputable def glueCopyOfEdgeSep {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {S' B₀ : Set W} {v' : W} (hv'S' : v' ∈ S') (hv'B₀ : v' ∈ B₀)
    (hunion : S' ∪ B₀ = Set.univ) (hinter : S' ∩ B₀ = {v'})
    (hedgeSep : ∀ ⦃x y : W⦄, H.Adj x y → (x ∈ S' ∧ y ∈ S') ∨ (x ∈ B₀ ∧ y ∈ B₀))
    (f₁ : (H.induce S').Copy G) (f₂ : (H.induce B₀).Copy G)
    (hagree : f₁ ⟨v', hv'S'⟩ = f₂ ⟨v', hv'B₀⟩)
    (hdisj : ∀ x (hx : x ∈ S'), x ≠ v' → ∀ y (hy : y ∈ B₀), y ≠ v' → f₁ ⟨x, hx⟩ ≠ f₂ ⟨y, hy⟩) :
    H.Copy G where
  toHom :=
    { toFun := glueCopyMap hunion f₁ f₂
      map_rel' := by
        intro x y hadj
        rcases hedgeSep hadj with ⟨hxS, hyS⟩ | ⟨hxB, hyB⟩
        · rw [glueCopyMap_of_mem_left hunion f₁ f₂ hxS, glueCopyMap_of_mem_left hunion f₁ f₂ hyS]
          exact f₁.toHom.map_adj hadj
        · rw [glueCopyMap_of_mem_right hv'S' hv'B₀ hunion hinter f₁ f₂ hagree hxB,
            glueCopyMap_of_mem_right hv'S' hv'B₀ hunion hinter f₁ f₂ hagree hyB]
          exact f₂.toHom.map_adj hadj }
  injective' := by
    intro x y hxy
    change glueCopyMap hunion f₁ f₂ x = glueCopyMap hunion f₁ f₂ y at hxy
    by_cases hxS : x ∈ S' <;> by_cases hyS : y ∈ S'
    · rw [glueCopyMap_of_mem_left hunion f₁ f₂ hxS,
        glueCopyMap_of_mem_left hunion f₁ f₂ hyS] at hxy
      exact Subtype.ext_iff.mp (f₁.injective hxy)
    · have hyB : y ∈ B₀ := (hunion ▸ Set.mem_univ y).resolve_left hyS
      have hyv : y ≠ v' := fun h ↦ hyS (h ▸ hv'S')
      rw [glueCopyMap_of_mem_left hunion f₁ f₂ hxS,
        glueCopyMap_of_mem_right hv'S' hv'B₀ hunion hinter f₁ f₂ hagree hyB] at hxy
      by_cases hxv : x = v'
      · subst hxv
        rw [hagree] at hxy
        exact (hyv (Subtype.ext_iff.mp (f₂.injective hxy)).symm).elim
      · exact (hdisj x hxS hxv y hyB hyv hxy).elim
    · have hxB : x ∈ B₀ := (hunion ▸ Set.mem_univ x).resolve_left hxS
      have hxv : x ≠ v' := fun h ↦ hxS (h ▸ hv'S')
      rw [glueCopyMap_of_mem_right hv'S' hv'B₀ hunion hinter f₁ f₂ hagree hxB,
        glueCopyMap_of_mem_left hunion f₁ f₂ hyS] at hxy
      by_cases hyv : y = v'
      · subst hyv
        rw [hagree] at hxy
        exact (hxv (Subtype.ext_iff.mp (f₂.injective hxy))).elim
      · exact (hdisj y hyS hyv x hxB hxv hxy.symm).elim
    · have hxB : x ∈ B₀ := (hunion ▸ Set.mem_univ x).resolve_left hxS
      have hyB : y ∈ B₀ := (hunion ▸ Set.mem_univ y).resolve_left hyS
      rw [glueCopyMap_of_mem_right hv'S' hv'B₀ hunion hinter f₁ f₂ hagree hxB,
        glueCopyMap_of_mem_right hv'S' hv'B₀ hunion hinter f₁ f₂ hagree hyB] at hxy
      exact Subtype.ext_iff.mp (f₂.injective hxy)

@[simp]
theorem glueCopyOfEdgeSep_apply_of_mem_left {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {S' B₀ : Set W} {v' : W} (hv'S' : v' ∈ S') (hv'B₀ : v' ∈ B₀)
    (hunion : S' ∪ B₀ = Set.univ) (hinter : S' ∩ B₀ = {v'})
    (hedgeSep : ∀ ⦃x y : W⦄, H.Adj x y → (x ∈ S' ∧ y ∈ S') ∨ (x ∈ B₀ ∧ y ∈ B₀))
    (f₁ : (H.induce S').Copy G) (f₂ : (H.induce B₀).Copy G)
    (hagree : f₁ ⟨v', hv'S'⟩ = f₂ ⟨v', hv'B₀⟩)
    (hdisj : ∀ x (hx : x ∈ S'), x ≠ v' → ∀ y (hy : y ∈ B₀), y ≠ v' → f₁ ⟨x, hx⟩ ≠ f₂ ⟨y, hy⟩)
    {x : W} (hx : x ∈ S') :
    glueCopyOfEdgeSep hv'S' hv'B₀ hunion hinter hedgeSep f₁ f₂ hagree hdisj x = f₁ ⟨x, hx⟩ :=
  glueCopyMap_of_mem_left hunion f₁ f₂ hx

@[simp]
theorem glueCopyOfEdgeSep_apply_of_mem_right {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {S' B₀ : Set W} {v' : W} (hv'S' : v' ∈ S') (hv'B₀ : v' ∈ B₀)
    (hunion : S' ∪ B₀ = Set.univ) (hinter : S' ∩ B₀ = {v'})
    (hedgeSep : ∀ ⦃x y : W⦄, H.Adj x y → (x ∈ S' ∧ y ∈ S') ∨ (x ∈ B₀ ∧ y ∈ B₀))
    (f₁ : (H.induce S').Copy G) (f₂ : (H.induce B₀).Copy G)
    (hagree : f₁ ⟨v', hv'S'⟩ = f₂ ⟨v', hv'B₀⟩)
    (hdisj : ∀ x (hx : x ∈ S'), x ≠ v' → ∀ y (hy : y ∈ B₀), y ≠ v' → f₁ ⟨x, hx⟩ ≠ f₂ ⟨y, hy⟩)
    {y : W} (hy : y ∈ B₀) :
    glueCopyOfEdgeSep hv'S' hv'B₀ hunion hinter hedgeSep f₁ f₂ hagree hdisj y = f₂ ⟨y, hy⟩ :=
  glueCopyMap_of_mem_right hv'S' hv'B₀ hunion hinter f₁ f₂ hagree hy

end GluingAndInduce

/-! ### 3. Leaf-Block Existence and Decomposition -/

section LeafBlockDecomposition

/-- Every finite connected graph `H` with `2 ≤ H.blockCount` contains a leaf block `B₀`, namely a
block of `H` containing a unique cut vertex `v'` of `H`. -/
theorem exists_leaf_block {W : Type*} [Finite W] {H : SimpleGraph W}
    (hconn : H.Connected) (h2 : 2 ≤ H.blockCount) :
    ∃ B₀ : Set W, ∃ v' : W, H.IsBlock B₀ ∧ v' ∈ B₀ ∧ H.IsCutVertex v' ∧
      ∀ w ∈ B₀, H.IsCutVertex w → w = v' := by
  classical
  have hlt : 1 < ({B : Set W | H.IsBlock B}).ncard := by
    rw [← blockCount_def]
    omega
  obtain ⟨B₁, B₂, hB₁, hB₂, hBne⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp hlt
  have hnt : Nontrivial H.BlockCutVertex :=
    ⟨.inl ⟨B₁, hB₁⟩, .inl ⟨B₂, hB₂⟩, fun h ↦ hBne (congrArg Subtype.val (Sum.inl.inj h))⟩
  cases nonempty_fintype H.BlockCutVertex
  have hTree : H.blockCutGraph.IsTree := H.blockCutGraph_isTree_iff.mpr hconn
  obtain ⟨x, hdeg⟩ := hTree.exists_vert_degree_one_of_nontrivial
  rw [SimpleGraph.degree, Finset.card_eq_one] at hdeg
  obtain ⟨y, hy⟩ := hdeg
  have hadj_iff : ∀ z : H.BlockCutVertex, H.blockCutGraph.Adj x z ↔ z = y := by
    intro z
    have hz := Finset.ext_iff.mp hy z
    simpa only [mem_neighborFinset, Finset.mem_singleton] using hz
  rcases x with B₀ | c
  · have hadj_y : H.blockCutGraph.Adj (.inl B₀) y := (hadj_iff y).mpr rfl
    rcases y with C | c
    · exact (H.not_blockCutGraph_adj_block_block B₀ C hadj_y).elim
    · have hcB₀ : (c : W) ∈ (B₀ : Set W) :=
        (H.blockCutGraph_adj_block_cutVertex B₀ c).mp hadj_y
      refine ⟨B₀.1, c.1, B₀.2, hcB₀, c.2, fun w hwB₀ hwcut ↦ ?_⟩
      have hw_adj : H.blockCutGraph.Adj (.inl B₀) (.inr ⟨w, hwcut⟩) :=
        (H.blockCutGraph_adj_block_cutVertex B₀ ⟨w, hwcut⟩).mpr hwB₀
      exact congrArg Subtype.val (Sum.inr.inj ((hadj_iff _).mp hw_adj))
  · obtain ⟨B, C, hB, hC, hBC, hvB, hvC⟩ := c.2.exists_isBlock_ne
    have hBy : (.inl ⟨B, hB⟩ : H.BlockCutVertex) = y :=
      (hadj_iff _).mp ((H.blockCutGraph_adj_cutVertex_block c ⟨B, hB⟩).mpr hvB)
    have hCy : (.inl ⟨C, hC⟩ : H.BlockCutVertex) = y :=
      (hadj_iff _).mp ((H.blockCutGraph_adj_cutVertex_block c ⟨C, hC⟩).mpr hvC)
    exact (hBC (congrArg Subtype.val (Sum.inl.inj (hBy.trans hCy.symm)))).elim

private lemma subset_leafCompl_of_isBlock_ne {W : Type*} {H : SimpleGraph W} {B₀ C : Set W}
    {v' : W} (hB₀ : H.IsBlock B₀) (huniq : ∀ w ∈ B₀, H.IsCutVertex w → w = v')
    (hC : H.IsBlock C) (hCne : C ≠ B₀) :
    C ⊆ (Set.univ \ B₀) ∪ {v'} := by
  intro x hxC
  by_cases hxB₀ : x ∈ B₀
  · exact Or.inr (Set.mem_singleton_iff.mpr
      (huniq x hxB₀ (hB₀.isCutVertex_of_ne hC hCne.symm hxB₀ hxC)))
  · exact Or.inl ⟨Set.mem_univ x, hxB₀⟩

private lemma leafCompl_inter {W : Type*} {B₀ : Set W} {v' : W} (hv'B₀ : v' ∈ B₀) :
    ((Set.univ \ B₀) ∪ {v'}) ∩ B₀ = {v'} := by
  ext x
  simp only [mem_inter_iff, mem_union, mem_sdiff, mem_univ, true_and, mem_singleton_iff]
  refine ⟨fun ⟨h, hxB⟩ ↦ h.elim (fun hnx ↦ (hnx hxB).elim) id, ?_⟩
  rintro rfl
  exact ⟨Or.inr rfl, hv'B₀⟩

private lemma exists_isBlock_ne_mem_of_isCutVertex {W : Type*} [Finite W] {H : SimpleGraph W}
    (B₀ : Set W) {v' : W} (hv'cut : H.IsCutVertex v') :
    ∃ C : Set W, H.IsBlock C ∧ C ≠ B₀ ∧ v' ∈ C := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hC₁₂, hv'C₁, hv'C₂⟩ := hv'cut.exists_isBlock_ne
  by_cases h1 : C₁ = B₀
  · exact ⟨C₂, hC₂, fun h2 ↦ hC₁₂ (h1.trans h2.symm), hv'C₂⟩
  · exact ⟨C₁, hC₁, h1, hv'C₁⟩

private lemma notMem_leafCompl_imp_mem_right {W : Type*} [Finite W] {H : SimpleGraph W}
    {B₀ : Set W} {v' x y : W} (hB₀ : H.IsBlock B₀)
    (huniq : ∀ w ∈ B₀, H.IsCutVertex w → w = v') (hadj : H.Adj x y)
    (hxS : x ∉ (Set.univ \ B₀) ∪ {v'}) : x ∈ B₀ ∧ y ∈ B₀ := by
  have hxB₀ : x ∈ B₀ := by
    by_contra hnx
    exact hxS (Or.inl ⟨Set.mem_univ x, hnx⟩)
  refine ⟨hxB₀, ?_⟩
  by_contra hny
  obtain ⟨C, hC, hpair⟩ := hadj.exists_isBlock_superset_pair
  have hxC : x ∈ C := hpair (Or.inl rfl)
  have hCne : C ≠ B₀ := fun h ↦ hny (h ▸ hpair (Or.inr rfl))
  exact hxS (subset_leafCompl_of_isBlock_ne hB₀ huniq hC hCne hxC)

private lemma edgeSep_leafCompl {W : Type*} [Finite W] {H : SimpleGraph W} {B₀ : Set W} {v' : W}
    (hB₀ : H.IsBlock B₀) (huniq : ∀ w ∈ B₀, H.IsCutVertex w → w = v')
    ⦃x y : W⦄ (hadj : H.Adj x y) :
    (x ∈ (Set.univ \ B₀) ∪ {v'} ∧ y ∈ (Set.univ \ B₀) ∪ {v'}) ∨ (x ∈ B₀ ∧ y ∈ B₀) := by
  by_cases hxS : x ∈ (Set.univ \ B₀) ∪ {v'}
  · by_cases hyS : y ∈ (Set.univ \ B₀) ∪ {v'}
    · exact Or.inl ⟨hxS, hyS⟩
    · exact Or.inr (notMem_leafCompl_imp_mem_right hB₀ huniq hadj.symm hyS).symm
  · exact Or.inr (notMem_leafCompl_imp_mem_right hB₀ huniq hadj hxS)

private noncomputable def leafProj {W : Type*} (B₀ : Set W) (v' : W) (x : W) :
    ((Set.univ \ B₀) ∪ {v'} : Set W) := by
  classical
  exact if hx : x ∈ (Set.univ \ B₀) ∪ {v'} then ⟨x, hx⟩ else ⟨v', Or.inr rfl⟩

private lemma leafProj_of_mem_left {W : Type*} {B₀ : Set W} {v' x : W}
    (hx : x ∈ (Set.univ \ B₀) ∪ {v'}) :
    leafProj B₀ v' x = ⟨x, hx⟩ := by
  classical
  dsimp only [leafProj]
  split_ifs
  rfl

private lemma leafProj_of_mem_right {W : Type*} {B₀ : Set W} {v' x : W} (hx : x ∈ B₀) :
    leafProj B₀ v' x = ⟨v', Or.inr rfl⟩ := by
  classical
  dsimp only [leafProj]
  split_ifs with hxS
  · rcases hxS with ⟨-, hnx⟩ | hxv
    · exact (hnx hx).elim
    · exact Subtype.ext (mem_singleton_iff.mp hxv)
  · rfl

private lemma connected_induce_leafCompl {W : Type*} [Finite W] {H : SimpleGraph W} {B₀ : Set W}
    {v' : W} (hconn : H.Connected) (hB₀ : H.IsBlock B₀)
    (huniq : ∀ w ∈ B₀, H.IsCutVertex w → w = v') :
    (H.induce ((Set.univ \ B₀) ∪ {v'})).Connected := by
  let S' : Set W := (Set.univ \ B₀) ∪ {v'}
  have hwalk : ∀ {x y : W}, H.Walk x y →
      (H.induce S').Reachable (leafProj B₀ v' x) (leafProj B₀ v' y) := by
    intro x y p
    induction p with
    | nil => exact .rfl
    | @cons a b c hadj _ ih =>
      rcases edgeSep_leafCompl hB₀ huniq hadj with ⟨haS, hbS⟩ | ⟨haB, hbB⟩
      · rw [leafProj_of_mem_left haS]
        have hstep : (H.induce S').Adj ⟨a, haS⟩ (leafProj B₀ v' b) := by
          rw [leafProj_of_mem_left hbS]; exact hadj
        exact hstep.reachable.trans ih
      · rwa [leafProj_of_mem_right haB, ← leafProj_of_mem_right hbB]
  have : Nonempty S' := ⟨⟨v', Or.inr rfl⟩⟩
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨p⟩ := hconn.preconnected a.1 b.1
  have hr := hwalk p
  rwa [leafProj_of_mem_left a.2, leafProj_of_mem_left b.2] at hr

private lemma isBlock_induce_leafCompl_iff {W : Type*} [Finite W] {H : SimpleGraph W} {B₀ : Set W}
    {v' : W} (hB₀ : H.IsBlock B₀) (hv'B₀ : v' ∈ B₀) (hv'cut : H.IsCutVertex v')
    (huniq : ∀ w ∈ B₀, H.IsCutVertex w → w = v') (D : Set ((Set.univ \ B₀) ∪ {v'} : Set W)) :
    (H.induce ((Set.univ \ B₀) ∪ {v'})).IsBlock D ↔
      H.IsBlock (Subtype.val '' D) ∧ Subtype.val '' D ≠ B₀ := by
  let S' : Set W := (Set.univ \ B₀) ∪ {v'}
  have hinter : S' ∩ B₀ = {v'} := leafCompl_inter hv'B₀
  obtain ⟨C₀, hC₀, hC₀ne, hv'C₀⟩ := exists_isBlock_ne_mem_of_isCutVertex B₀ hv'cut
  obtain ⟨u₀, hu₀C₀, hadj_v'u₀⟩ := hC₀.exists_adj_of_ne hB₀ hC₀ne hv'C₀ hv'B₀
  have hu₀S' : u₀ ∈ S' := subset_leafCompl_of_isBlock_ne hB₀ huniq hC₀ hC₀ne hu₀C₀
  have hnot_iso : ¬(H.induce S').IsIsolated ⟨v', Or.inr rfl⟩ :=
    exists_adj_iff_not_isIsolated.mp ⟨⟨u₀, hu₀S'⟩, hadj_v'u₀⟩
  have hind_prop : ∀ E : Set S',
      (((H.induce S').induce E).Connected ∧ ∀ w, ¬((H.induce S').induce E).IsCutVertex w) ↔
        ((H.induce (Subtype.val '' E)).Connected ∧
          ∀ z, ¬(H.induce (Subtype.val '' E)).IsCutVertex z) := fun E ↦ by
    let φ := induceInduceImageIso H S' E
    exact and_congr φ.connected_iff
      ⟨fun h z hz ↦ h (φ.symm z) ((φ.symm.isCutVertex_iff (v := z)).mpr hz),
       fun h w hw ↦ h (φ w) ((φ.isCutVertex_iff (v := w)).mpr hw)⟩
  constructor
  · intro hD
    obtain ⟨himg_conn, himg_cut⟩ := (hind_prop D).mp ⟨hD.connected, hD.not_isCutVertex⟩
    obtain ⟨C, hC, hDC⟩ := exists_isBlock_superset himg_conn himg_cut
    have hCne : C ≠ B₀ := by
      rintro rfl
      have hsub_v' : Subtype.val '' D ⊆ {v'} := fun x ⟨z, hzD, hzx⟩ ↦
        hinter ▸ ⟨hzx ▸ z.2, hDC ⟨z, hzD, hzx⟩⟩
      obtain ⟨z₀, hz₀⟩ := hD.nonempty
      have hDeq : D = {⟨v', Or.inr rfl⟩} := by
        ext z
        simp only [mem_singleton_iff]
        refine ⟨fun hz ↦ Subtype.ext (mem_singleton_iff.mp (hsub_v' ⟨z, hz, rfl⟩)), ?_⟩
        rintro rfl
        have hz₀eq : z₀ = ⟨v', Or.inr rfl⟩ :=
          Subtype.ext (mem_singleton_iff.mp (hsub_v' ⟨z₀, hz₀, rfl⟩))
        exact hz₀eq ▸ hz₀
      rw [hDeq, isBlock_singleton_iff_isIsolated] at hD
      exact hnot_iso hD
    have hCS' : C ⊆ S' := subset_leafCompl_of_isBlock_ne hB₀ huniq hC hCne
    have himg_pre : Subtype.val '' (Subtype.val ⁻¹' C : Set S') = C :=
      Set.image_preimage_eq_of_subset (by simpa [Subtype.range_coe] using hCS')
    have hpre_prop : ((H.induce S').induce (Subtype.val ⁻¹' C)).Connected ∧
        ∀ w, ¬((H.induce S').induce (Subtype.val ⁻¹' C)).IsCutVertex w := by
      apply (hind_prop (Subtype.val ⁻¹' C)).mpr
      rw [himg_pre]; exact ⟨hC.connected, hC.not_isCutVertex⟩
    have hDeq : D = Subtype.val ⁻¹' C :=
      hD.eq_of_subset hpre_prop.1 hpre_prop.2 (fun z hz ↦ hDC ⟨z, hz, rfl⟩)
    rw [hDeq, himg_pre]
    exact ⟨hC, hCne⟩
  · rintro ⟨hC, hCne⟩
    obtain ⟨hDconn, hDcut⟩ := (hind_prop D).mpr ⟨hC.connected, hC.not_isCutVertex⟩
    rw [isBlock_iff]
    refine ⟨hDconn, hDcut, fun {E} hEconn hEcut hDE ↦ ?_⟩
    obtain ⟨hEimg_conn, hEimg_cut⟩ := (hind_prop E).mp ⟨hEconn, hEcut⟩
    exact (Set.image_eq_image Subtype.val_injective).mp
      (hC.eq_of_subset hEimg_conn hEimg_cut (Set.image_mono hDE))

private lemma blockCount_induce_leafCompl {W : Type*} [Finite W] {H : SimpleGraph W} {B₀ : Set W}
    {v' : W} (hB₀ : H.IsBlock B₀) (hv'B₀ : v' ∈ B₀) (hv'cut : H.IsCutVertex v')
    (huniq : ∀ w ∈ B₀, H.IsCutVertex w → w = v') :
    (H.induce ((Set.univ \ B₀) ∪ {v'})).blockCount = H.blockCount - 1 := by
  let S' : Set W := (Set.univ \ B₀) ∪ {v'}
  have hinj : Function.Injective (fun D : Set S' ↦ Subtype.val '' D) :=
    Set.image_injective.mpr Subtype.val_injective
  have himg : (fun D : Set S' ↦ Subtype.val '' D) '' {D : Set S' | (H.induce S').IsBlock D} =
      {C : Set W | H.IsBlock C} \ {B₀} := by
    ext C
    simp only [mem_image, mem_ofPred_eq, mem_sdiff, mem_singleton_iff]
    refine ⟨fun ⟨D, hD, hDC⟩ ↦ hDC ▸ (isBlock_induce_leafCompl_iff hB₀ hv'B₀ hv'cut huniq D).mp hD,
      fun ⟨hC, hCne⟩ ↦ ?_⟩
    have hCS' : C ⊆ S' := subset_leafCompl_of_isBlock_ne hB₀ huniq hC hCne
    have himg_pre : Subtype.val '' (Subtype.val ⁻¹' C : Set S') = C :=
      Set.image_preimage_eq_of_subset (by simpa [Subtype.range_coe] using hCS')
    refine ⟨Subtype.val ⁻¹' C, ?_, himg_pre⟩
    rw [isBlock_induce_leafCompl_iff hB₀ hv'B₀ hv'cut huniq, himg_pre]
    exact ⟨hC, hCne⟩
  have hmem : B₀ ∈ {C : Set W | H.IsBlock C} := hB₀
  rw [blockCount_def, blockCount_def, ← Set.ncard_image_of_injective _ hinj, himg]
  exact Set.ncard_sdiff_singleton_of_mem hmem

/-- **Leaf-block decomposition**: every finite connected graph `H` with `2 ≤ H.blockCount`
decomposes into a leaf block `B₀` and `S' = (Set.univ \ B₀) ∪ {v'}` sharing a single vertex `v'`
such that both `S'` and `B₀` are nontrivial (with `v'` adjacent to vertices in both), all edges of
`H` lie inside `S'` or inside `B₀`, `H.induce S'` is connected with `H.blockCount - 1` blocks, and
every block of `H.induce S'` maps under `Subtype.val` to a block of `H` distinct from `B₀`. -/
theorem exists_leaf_block_decomposition {W : Type*} [Finite W] {H : SimpleGraph W}
    (hconn : H.Connected) (h2 : 2 ≤ H.blockCount) :
    ∃ (B₀ : Set W) (v' : W) (S' : Set W),
      S' = (Set.univ \ B₀) ∪ {v'} ∧
      H.IsBlock B₀ ∧
      v' ∈ B₀ ∧
      v' ∈ S' ∧
      S' ∪ B₀ = Set.univ ∧
      S' ∩ B₀ = {v'} ∧
      (∃ u ∈ S', H.Adj v' u) ∧
      (∃ u ∈ B₀, H.Adj v' u) ∧
      S'.Nontrivial ∧
      B₀.Nontrivial ∧
      (∀ ⦃x y : W⦄, H.Adj x y → (x ∈ S' ∧ y ∈ S') ∨ (x ∈ B₀ ∧ y ∈ B₀)) ∧
      (H.induce S').Connected ∧
      (H.induce S').blockCount = H.blockCount - 1 ∧
      (∀ D : Set S', (H.induce S').IsBlock D →
        H.IsBlock (Subtype.val '' D) ∧ Subtype.val '' D ≠ B₀) := by
  obtain ⟨B₀, v', hB₀, hv'B₀, hv'cut, huniq⟩ := exists_leaf_block hconn h2
  let S' : Set W := (Set.univ \ B₀) ∪ {v'}
  have hunion : S' ∪ B₀ = Set.univ := by
    ext x
    simp only [S', mem_union, mem_sdiff, mem_univ, true_and, mem_singleton_iff, iff_true]
    exact (em (x ∈ B₀)).elim Or.inr (Or.inl ∘ Or.inl)
  obtain ⟨C₀, hC₀, hC₀ne, hv'C₀⟩ := exists_isBlock_ne_mem_of_isCutVertex B₀ hv'cut
  obtain ⟨uS, huSC₀, hadj_uS⟩ := hC₀.exists_adj_of_ne hB₀ hC₀ne hv'C₀ hv'B₀
  have huSS' : uS ∈ S' := subset_leafCompl_of_isBlock_ne hB₀ huniq hC₀ hC₀ne huSC₀
  obtain ⟨uB, huBB₀, hadj_uB⟩ := hB₀.exists_adj_of_ne hC₀ hC₀ne.symm hv'B₀ hv'C₀
  refine ⟨B₀, v', S', rfl, hB₀, hv'B₀, Or.inr rfl, hunion, leafCompl_inter hv'B₀,
    ⟨uS, huSS', hadj_uS⟩, ⟨uB, huBB₀, hadj_uB⟩, ⟨v', Or.inr rfl, uS, huSS', hadj_uS.ne⟩,
    ⟨v', hv'B₀, uB, huBB₀, hadj_uB.ne⟩, edgeSep_leafCompl hB₀ huniq,
    connected_induce_leafCompl hconn hB₀ huniq,
    blockCount_induce_leafCompl hB₀ hv'B₀ hv'cut huniq, fun D hD ↦
      (isBlock_induce_leafCompl_iff hB₀ hv'B₀ hv'cut huniq D).mp hD⟩

/-- Transfer `HasKPartiteRep` from blocks of `H` to an induced block `D : Set S` whose image under
`Subtype.val` is a block of `H`. -/
theorem hasKPartiteRep_induce_of_isBlock_image {W : Type*} {H : SimpleGraph W} {S : Set W}
    {D : Set S} {k : ℕ} (hblocks : ∀ B : Set W, H.IsBlock B → (H.induce B).HasKPartiteRep k)
    (hD : H.IsBlock (Subtype.val '' D)) :
    ((H.induce S).induce D).HasKPartiteRep k :=
  (induceInduceImageIso H S D).hasKPartiteRep_iff.mpr (hblocks (Subtype.val '' D) hD)

/-- Transfer `HasPartiteRep` from blocks of `H` to an induced block `D : Set S` whose image under
`Subtype.val` is a block of `H`. -/
theorem hasPartiteRep_induce_of_isBlock_image {W : Type*} {H : SimpleGraph W} {S : Set W}
    {D : Set S} (hblocks : ∀ B : Set W, H.IsBlock B → (H.induce B).HasPartiteRep)
    (hD : H.IsBlock (Subtype.val '' D)) :
    ((H.induce S).induce D).HasPartiteRep :=
  (induceInduceImageIso H S D).hasPartiteRep_iff.mpr (hblocks (Subtype.val '' D) hD)

end LeafBlockDecomposition

/-! ### 4. Bipartiteness and Bridge-Path Connected Supergraph Completion -/

section SupergraphCompletion

private lemma isBipartite_of_connected_blockCount (n : ℕ) :
    ∀ {W : Type*} [Finite W] {H : SimpleGraph W}, H.blockCount = n → H.Connected →
      (∀ B : Set W, H.IsBlock B → (H.induce B).IsBipartite) → H.IsBipartite := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    intro W _ H hm hconn hbip
    classical
    have h1le : 1 ≤ m := hm ▸ one_le_blockCount_of_connected hconn
    rcases eq_or_lt_of_le h1le with rfl | h1lt
    · obtain ⟨c⟩ := hbip Set.univ (isBlock_univ_of_blockCount_eq_one hconn hm)
      exact ⟨c.comp H.induceUnivIso.symm.toHom⟩
    · have h2 : 2 ≤ H.blockCount := by omega
      obtain ⟨B₀, v', S', -, hB₀, hv'B₀, hv'S', hunion, hinter, -, -, -, -, hedgeSep, hS'conn,
        hS'count, hS'blocks⟩ := exists_leaf_block_decomposition hconn h2
      have hS'lt : (H.induce S').blockCount < m := by omega
      have hS'bip : (H.induce S').IsBipartite := by
        refine ih (H.induce S').blockCount hS'lt rfl hS'conn fun D hD ↦ ?_
        obtain ⟨cD⟩ := hbip (Subtype.val '' D) (hS'blocks D hD).1
        exact ⟨cD.comp (induceInduceImageIso H S' D).toHom⟩
      obtain ⟨c₁⟩ := hS'bip
      obtain ⟨c₂⟩ := hbip B₀ hB₀
      have hswap_eq : ∀ a b : Fin 2, a ≠ b → Equiv.swap 0 1 a = b := by decide
      let c₂' : B₀ → Fin 2 :=
        if c₂ ⟨v', hv'B₀⟩ = c₁ ⟨v', hv'S'⟩ then c₂ else fun z ↦ Equiv.swap 0 1 (c₂ z)
      have hc₂'_v' : c₂' ⟨v', hv'B₀⟩ = c₁ ⟨v', hv'S'⟩ := by
        dsimp only [c₂']
        split_ifs with heq
        · exact heq
        · exact hswap_eq _ _ heq
      have hc₂'_valid : ∀ {a b : B₀}, (H.induce B₀).Adj a b → c₂' a ≠ c₂' b := by
        intro a b hadj
        dsimp only [c₂']
        split_ifs
        · exact c₂.valid hadj
        · exact (Equiv.swap 0 1).injective.ne (c₂.valid hadj)
      let col : W → Fin 2 := fun x ↦
        if hx : x ∈ S' then c₁ ⟨x, hx⟩
        else c₂' ⟨x, (hunion ▸ Set.mem_univ x).resolve_left hx⟩
      have hcol_right : ∀ z (hz : z ∈ B₀), col z = c₂' ⟨z, hz⟩ := by
        intro z hz
        dsimp only [col]
        split_ifs with hzS
        · have hzv : z = v' := Set.mem_singleton_iff.mp (hinter ▸ ⟨hzS, hz⟩)
          subst hzv
          exact hc₂'_v'.symm
        · rfl
      refine ⟨Coloring.mk col fun {x y} hadj ↦ ?_⟩
      rcases hedgeSep hadj with ⟨hxS, hyS⟩ | ⟨hxB, hyB⟩
      · dsimp only [col]
        split_ifs
        exact c₁.valid hadj
      · rw [hcol_right x hxB, hcol_right y hyB]
        exact hc₂'_valid hadj

/-- Every finite connected graph whose blocks are bipartite is itself bipartite. -/
theorem isBipartite_of_connected_forall_isBlock_isBipartite {W : Type*} [Finite W]
    {H : SimpleGraph W} (hconn : H.Connected)
    (hbip : ∀ B : Set W, H.IsBlock B → (H.induce B).IsBipartite) :
    H.IsBipartite :=
  isBipartite_of_connected_blockCount H.blockCount rfl hconn hbip

/-- Every finite connected graph whose blocks admit partite representations is bipartite. -/
theorem isBipartite_of_connected_forall_isBlock_hasPartiteRep {W : Type*} [Finite W]
    {H : SimpleGraph W} (hconn : H.Connected)
    (hblocks : ∀ B : Set W, H.IsBlock B → (H.induce B).HasPartiteRep) :
    H.IsBipartite :=
  isBipartite_of_connected_forall_isBlock_isBipartite hconn
    fun B hB ↦ (hblocks B hB).isBipartite

/-- Adjoining a single edge `s(u, v)` between two unreachable vertices `u` and `v` of `H` creates a
bridge in `H ⊔ fromEdgeSet {s(u, v)}`. -/
theorem isBridge_sup_fromEdgeSet_of_not_reachable {W : Type*} {H : SimpleGraph W} {u v : W}
    (hnreach : ¬H.Reachable u v) :
    (H ⊔ fromEdgeSet {s(u, v)}).IsBridge s(u, v) := by
  have hdel : (H ⊔ fromEdgeSet {s(u, v)}).deleteEdges {s(u, v)} = H := by
    ext x y
    simp only [deleteEdges_adj, sup_adj, fromEdgeSet_adj, mem_singleton_iff]
    constructor
    · rintro ⟨hadj | ⟨hpair, -⟩, hne⟩
      · exact hadj
      · exact (hne hpair).elim
    · intro hadj
      refine ⟨Or.inl hadj, fun hpair ↦ hnreach ?_⟩
      rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj.reachable
      · exact hadj.symm.reachable
  rw [isBridge_iff, hdel]
  exact hnreach

/-- Adjoining a bridge edge `s(u, v)` between two unreachable vertices `u` and `v` preserves the
property that every block admits a partite representation. -/
theorem hasPartiteRep_induce_of_isBlock_sup_fromEdgeSet {W : Type*} [Finite W] {H : SimpleGraph W}
    {u v : W} (hnreach : ¬H.Reachable u v)
    (hblocks : ∀ B : Set W, H.IsBlock B → (H.induce B).HasPartiteRep)
    {B : Set W} (hB : (H ⊔ fromEdgeSet {s(u, v)}).IsBlock B) :
    ((H ⊔ fromEdgeSet {s(u, v)}).induce B).HasPartiteRep := by
  let H₁ : SimpleGraph W := H ⊔ fromEdgeSet {s(u, v)}
  have huv_ne : u ≠ v := fun h ↦ hnreach (h ▸ .rfl)
  have hadj_uv : H₁.Adj u v := Or.inr ((fromEdgeSet_adj _).mpr ⟨rfl, huv_ne⟩)
  have hB_pair : H₁.IsBlock ({u, v} : Set W) :=
    (isBridge_sup_fromEdgeSet_of_not_reachable hnreach).isBlock_pair hadj_uv
  by_cases hBeq : B = {u, v}
  · subst hBeq
    exact hasPartiteRep_induce_pair H₁ u v
  · have hnot_both : ¬(u ∈ B ∧ v ∈ B) := by
      rintro ⟨huB, hvB⟩
      exact hBeq (hB.eq_of_adj_mem hB_pair hadj_uv huB hvB (Or.inl rfl) (Or.inr rfl))
    have hind_eq : H₁.induce B = H.induce B := by
      ext x y
      simp only [H₁, comap_adj, Function.Embedding.coe_subtype, sup_adj, fromEdgeSet_adj,
        mem_singleton_iff]
      constructor
      · rintro (hadj | ⟨hpair, -⟩)
        · exact hadj
        · rcases Sym2.eq_iff.mp hpair with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · exact (hnot_both ⟨hx ▸ x.2, hy ▸ y.2⟩).elim
          · exact (hnot_both ⟨hy ▸ y.2, hx ▸ x.2⟩).elim
      · exact Or.inl
    have hHconn : (H.induce B).Connected := hind_eq ▸ hB.connected
    have hHcut : ∀ w : B, ¬(H.induce B).IsCutVertex w := fun w ↦ hind_eq ▸ hB.not_isCutVertex w
    obtain ⟨C, hC, hBC⟩ := exists_isBlock_superset hHconn hHcut
    rw [hind_eq]
    exact IsContained.hasPartiteRep ⟨induceSubsetCopy H hBC⟩ (hblocks C hC)

private lemma exists_supergraph_of_compl_edgeSet_ncard (m : ℕ) :
    ∀ {W : Type*} [Finite W] [Nonempty W] {H : SimpleGraph W},
      (H.edgeSetᶜ : Set (Sym2 W)).ncard = m →
      (∀ B : Set W, H.IsBlock B → (H.induce B).HasPartiteRep) →
      ∃ H' : SimpleGraph W, H ≤ H' ∧ H'.Connected ∧ H'.IsBipartite ∧
        ∀ B : Set W, H'.IsBlock B → (H'.induce B).HasPartiteRep := by
  induction m using Nat.strong_induction_on with
  | ind k ih =>
    intro W _ _ H hk hblocks
    by_cases hconn : H.Connected
    · exact ⟨H, le_rfl, hconn, isBipartite_of_connected_forall_isBlock_hasPartiteRep hconn hblocks,
        hblocks⟩
    · have hex_unreach : ∃ u v : W, ¬H.Reachable u v := by
        by_contra! hall
        exact hconn ⟨hall⟩
      obtain ⟨u, v, hnreach⟩ := hex_unreach
      let H₁ : SimpleGraph W := H ⊔ fromEdgeSet {s(u, v)}
      have huv_ne : u ≠ v := fun h ↦ hnreach (h ▸ .rfl)
      have hadj_H₁ : H₁.Adj u v := Or.inr ((fromEdgeSet_adj _).mpr ⟨rfl, huv_ne⟩)
      have hnot_adj_H : ¬H.Adj u v := fun h ↦ hnreach h.reachable
      have hssub : (H₁.edgeSetᶜ : Set (Sym2 W)) ⊂ H.edgeSetᶜ := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨Set.compl_subset_compl.mpr
          (SimpleGraph.edgeSet_mono le_sup_left), fun heq ↦ ?_⟩
        have hmem : s(u, v) ∈ (H.edgeSetᶜ : Set (Sym2 W)) := by
          simpa only [mem_compl_iff, mem_edgeSet] using hnot_adj_H
        rw [← heq, mem_compl_iff, mem_edgeSet] at hmem
        exact hmem hadj_H₁
      have hlt : (H₁.edgeSetᶜ : Set (Sym2 W)).ncard < k := by
        rw [← hk]
        exact Set.ncard_lt_ncard hssub (Set.toFinite _)
      obtain ⟨H', hle', hconn', hbip', hblocks'⟩ :=
        ih _ hlt rfl
          (fun B hB ↦ hasPartiteRep_induce_of_isBlock_sup_fromEdgeSet hnreach hblocks hB)
      exact ⟨H', le_sup_left.trans hle', hconn', hbip', hblocks'⟩

/-- **Bridge-path connected bipartite supergraph completion**: every finite nonempty simple graph
`H` whose blocks all admit partite representations extends to a spanning supergraph `H' ≥ H` on the
same vertex set `W` such that `H'` is connected, `H'` is bipartite, and every block of `H'` admits
a partite representation. -/
theorem exists_connected_bipartite_supergraph_of_forall_isBlock_hasPartiteRep
    {W : Type*} [Finite W] [Nonempty W] {H : SimpleGraph W}
    (hblocks : ∀ B : Set W, H.IsBlock B → (H.induce B).HasPartiteRep) :
    ∃ H' : SimpleGraph W, H ≤ H' ∧ H'.Connected ∧ H'.IsBipartite ∧
      ∀ B : Set W, H'.IsBlock B → (H'.induce B).HasPartiteRep :=
  exists_supergraph_of_compl_edgeSet_ncard (H.edgeSetᶜ : Set (Sym2 W)).ncard rfl hblocks

/-- Every finite simple graph whose blocks admit partite representations is bipartite. -/
theorem isBipartite_of_forall_isBlock_hasPartiteRep {W : Type*} [Finite W] {H : SimpleGraph W}
    (hblocks : ∀ B : Set W, H.IsBlock B → (H.induce B).HasPartiteRep) :
    H.IsBipartite := by
  rcases isEmpty_or_nonempty W with hE | _
  · exact ⟨Coloring.mk (fun x ↦ hE.elim x) (fun {x _} _ ↦ hE.elim x)⟩
  · obtain ⟨H', hle, -, ⟨c⟩, -⟩ :=
      exists_connected_bipartite_supergraph_of_forall_isBlock_hasPartiteRep hblocks
    exact ⟨Coloring.mk (fun x ↦ c x) (fun hadj ↦ c.valid (hle hadj))⟩

/-- Any simple graph on an empty vertex type has hypercube extremal number `0` in every dimension,
and hence has zero Turán density in a hypercube. -/
theorem hasZeroHypercubeTuranDensity_of_isEmpty {W : Type*} [IsEmpty W] (H : SimpleGraph W) :
    H.HasZeroHypercubeTuranDensity := by
  have hex_zero : ∀ n : ℕ, hypercubeExtremalNumber n H = 0 := by
    intro n
    refine Nat.eq_zero_of_le_zero ((hypercubeExtremalNumber_le_iff H 0).mpr fun G _ _ hfree ↦ ?_)
    exact (hfree ⟨⟨⟨fun x ↦ IsEmpty.elim ‹IsEmpty W› x,
      fun {x _} _ ↦ IsEmpty.elim ‹IsEmpty W› x⟩,
      fun x _ _ ↦ IsEmpty.elim ‹IsEmpty W› x⟩⟩).elim
  rw [hasZeroHypercubeTuranDensity_iff_forall_eps]
  intro ε hε
  refine ⟨0, fun n _ ↦ ?_⟩
  rw [hex_zero n, Nat.cast_zero]
  exact mul_nonneg hε.le (Nat.cast_nonneg _)

end SupergraphCompletion

end Papers.arxiv_2308_11366
