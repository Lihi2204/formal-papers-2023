module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Blanco, Linda Cook, Meike Hatzel,
   Claire Hilaire, Freddie Illingworth, Rose McCarty, "On tree decompositions whose trees are
   minors", arXiv:2302.12106, https://arxiv.org/abs/2302.12106, DOI:
   https://doi.org/10.1002/jgt.23083. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Mathlib.Algebra.Polynomial.Eval.Defs

import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge

/-!
# Dvořák's Question, Tree-Decomposition Conjectures, and Minor-to-Spanning-Tree Reduction

This module formalizes Question 1, Conjectures 2.2–2.4, and Lemma 2.5 from Section 1 and
Section 2 of `arXiv_20230223.tex`:

1. **Subgraph, minor, spanning-tree, and grounded spanning-tree questions and conjectures**:
   finiteness of minor index sets on finite host graphs (`isMinor_finite`), Dvořák's polynomial
   tree-subgraph decomposition question (`dvorakSubgraphQuestion`), the minor-tree, spanning-tree,
   and grounded spanning-tree decomposition conjectures (`minorTreeDecompositionConjecture`,
   `spanningTreeDecompositionConjecture`, `groundedSpanningTreeDecompositionConjecture`),
   universe-polymorphic `Type u` characterizations, and the direct implications among them.
2. **Minor-to-spanning-tree reduction**: every tree
   decomposition `(T, B)` of a finite connected graph `G` whose index tree `T` is a minor of `G`
   lifts to a spanning-tree decomposition `(T', B')` of `G` with `T' ≤ G`, `T'.IsTree`, and
   `Set.range B' = Set.range B` (`exists_spanning_tree_isTreeDecomposition_of_isMinor`,
   `exists_spanning_tree_isTreeDecompositionOfWidthLe_of_isMinor`), establishing the equivalence
   `minorTreeDecompositionConjecture_iff_spanningTreeDecompositionConjecture`.

## Main declarations

* `Papers.arxiv_2302_12106.isMinor_finite`,
  `Papers.arxiv_2302_12106.dvorakSubgraphQuestion`,
  `Papers.arxiv_2302_12106.minorTreeDecompositionConjecture`,
  `Papers.arxiv_2302_12106.spanningTreeDecompositionConjecture`,
  `Papers.arxiv_2302_12106.groundedSpanningTreeDecompositionConjecture`,
  `minorTreeDecompositionConjecture_of_dvorakSubgraphQuestion`,
  `minorTreeDecompositionConjecture_of_spanningTreeDecompositionConjecture`,
  `spanningTreeDecompositionConjecture_of_groundedSpanningTreeDecompositionConjecture`
* `exists_spanning_tree_isTreeDecomposition_of_isMinor`,
  `exists_spanning_tree_isTreeDecompositionOfWidthLe_of_isMinor`,
  `spanningTreeDecompositionConjecture_of_minorTreeDecompositionConjecture`,
  `minorTreeDecompositionConjecture_iff_spanningTreeDecompositionConjecture`

## Source correspondence

Corresponds to `arXiv_20230223.tex`:

* `\label{Dvorak}` — `dvorakSubgraphQuestion`, `dvorakSubgraphQuestion_def`,
  `dvorakSubgraphQuestion_iff`, `dvorakSubgraphQuestion_iff_univ`,
  `minorTreeDecompositionConjecture_of_dvorakSubgraphQuestion`.
* `\label{conj:minor}` — `isMinor_finite`, `minorTreeDecompositionConjecture`,
  `minorTreeDecompositionConjecture_def`, `minorTreeDecompositionConjecture_iff`,
  `minorTreeDecompositionConjecture_iff_univ`.
* `\label{conj:spanning}` — `spanningTreeDecompositionConjecture`,
  `spanningTreeDecompositionConjecture_def`, `spanningTreeDecompositionConjecture_iff`,
  `spanningTreeDecompositionConjecture_iff_univ`,
  `minorTreeDecompositionConjecture_of_spanningTreeDecompositionConjecture`.
* `\label{conj:strong}` — `groundedSpanningTreeDecompositionConjecture`,
  `groundedSpanningTreeDecompositionConjecture_def`,
  `groundedSpanningTreeDecompositionConjecture_iff`,
  `groundedSpanningTreeDecompositionConjecture_iff_univ`,
  `spanningTreeDecompositionConjecture_of_groundedSpanningTreeDecompositionConjecture`.
* `\label{lem:minor-to-subgraph-tree}` —
  `exists_spanning_tree_isTreeDecomposition_of_isMinor`,
  `exists_spanning_tree_isTreeDecompositionOfWidthLe_of_isMinor`,
  `spanningTreeDecompositionConjecture_of_minorTreeDecompositionConjecture`,
  `minorTreeDecompositionConjecture_iff_spanningTreeDecompositionConjecture`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_12106

open SimpleGraph

/-! ### Dvořák's Question and the Minor, Spanning, and Grounded Conjectures -/

section Conjectures

/-- If `H` is a minor of a graph `G` on a finite vertex type `V`, then the vertex type `W` of `H`
is also finite. -/
theorem isMinor_finite {W V : Type*} [Finite V] {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsMinor H G) : Finite W := by
  rw [isMinor_iff] at h
  rcases h with ⟨B, hB⟩
  let f : W → V := fun w ↦ (hB.nonempty w).some
  refine Finite.of_injective f fun w₁ w₂ heq ↦ ?_
  by_contra hne
  have hmem : f w₁ ∈ B w₂ := heq ▸ (hB.nonempty w₂).some_mem
  exact Set.disjoint_left.mp (hB.disjoint hne) (hB.nonempty w₁).some_mem hmem

private lemma isTreeDecompositionOfWidthLe_preimage {V₁ V₂ I : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {T : SimpleGraph I} {B : I → Set V₂} {k : ℕ} (φ : G₁ ≃g G₂)
    (h : G₂.IsTreeDecompositionOfWidthLe T B k) :
    G₁.IsTreeDecompositionOfWidthLe T (fun x ↦ φ ⁻¹' B x) k := by
  rcases isTreeDecompositionOfWidthLe_iff.mp h with ⟨hTD, hbags⟩
  refine isTreeDecompositionOfWidthLe_iff.mpr ⟨isTreeDecomposition_iff.mpr ⟨hTD.isTree, ?_, ?_,
    fun v ↦ ?_⟩, fun x ↦ ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    exact hTD.exists_mem_of_vertex (φ v)
  · intro u v hadj
    exact hTD.exists_bag_of_adj (φ.map_adj_iff.mpr hadj)
  · exact hTD.preconnected_fiber (φ v)
  · have himg : φ ⁻¹' B x = φ.symm '' B x := by
      ext v
      simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun hv ↦ ⟨φ v, hv, φ.symm_apply_apply v⟩,
        fun ⟨w, hw, hvw⟩ ↦ hvw ▸ (φ.apply_symm_apply w).symm ▸ hw⟩
    rw [himg]
    exact ⟨(hbags x).1.image φ.symm,
      (Set.ncard_image_of_injective _ φ.symm.injective).trans_le (hbags x).2⟩

private def subgraphComapIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ ≃g G₂) (H : G₂.Subgraph) : (H.comap φ.toHom).coe ≃g H.coe where
  toFun z := ⟨φ z.1, z.2⟩
  invFun w := ⟨φ.symm w.1, by simp⟩
  left_inv z := Subtype.ext (φ.symm_apply_apply z.1)
  right_inv w := Subtype.ext (φ.apply_symm_apply w.1)
  map_rel_iff' := by
    intro z₁ z₂
    exact ⟨fun h ↦ ⟨φ.map_rel_iff.mp (H.adj_sub h), h⟩, fun h ↦ h.2⟩

/-- **Dvořák's Subgraph Tree-Decomposition Question**: whether there exists a polynomial
`P ∈ ℕ[X]` such that every finite connected simple graph `G` admits a tree subgraph `H` of `G` and
a tree decomposition `(H.coe, B)` of `G` of width at most `P.eval G.treewidth`. -/
def dvorakSubgraphQuestion : Prop :=
  ∃ P : Polynomial ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ∃ (H : G.Subgraph) (B : H.verts → Set V),
      H.coe.IsTree ∧ G.IsTreeDecompositionOfWidthLe H.coe B (P.eval G.treewidth)

/-- Definitional expansion of `dvorakSubgraphQuestion`. -/
theorem dvorakSubgraphQuestion_def :
    dvorakSubgraphQuestion =
      ∃ P : Polynomial ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
        ∃ (H : G.Subgraph) (B : H.verts → Set V),
          H.coe.IsTree ∧ G.IsTreeDecompositionOfWidthLe H.coe B (P.eval G.treewidth) := rfl

@[simp, grind =]
theorem dvorakSubgraphQuestion_iff :
    dvorakSubgraphQuestion ↔
      ∃ P : Polynomial ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
        ∃ (H : G.Subgraph) (B : H.verts → Set V),
          H.coe.IsTree ∧ G.IsTreeDecompositionOfWidthLe H.coe B (P.eval G.treewidth) := Iff.rfl

private lemma transport_dvorak {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) {P : Polynomial ℕ}
    (h₂ : ∃ (H : G₂.Subgraph) (B : H.verts → Set V₂),
      H.coe.IsTree ∧ G₂.IsTreeDecompositionOfWidthLe H.coe B (P.eval G₂.treewidth)) :
    ∃ (H : G₁.Subgraph) (B : H.verts → Set V₁),
      H.coe.IsTree ∧ G₁.IsTreeDecompositionOfWidthLe H.coe B (P.eval G₁.treewidth) := by
  obtain ⟨H₂, B₂, hTree₂, hTD₂⟩ := h₂
  rw [← φ.treewidth_eq] at hTD₂
  let ψ := subgraphComapIso φ H₂
  have hTD₂' : G₂.IsTreeDecompositionOfWidthLe (H₂.comap φ.toHom).coe (B₂ ∘ ψ)
      (P.eval G₁.treewidth) :=
    isTreeDecompositionOfWidthLe_iff.mpr
      ⟨(isTreeDecompositionOfWidthLe_iff.mp hTD₂).1.comap_treeIso ψ,
        fun z ↦ (isTreeDecompositionOfWidthLe_iff.mp hTD₂).2 (ψ z)⟩
  exact ⟨H₂.comap φ.toHom, fun z ↦ φ ⁻¹' B₂ (ψ z), ψ.isTree_iff.mpr hTree₂,
    isTreeDecompositionOfWidthLe_preimage φ hTD₂'⟩

/-- Universe-polymorphic characterization of `dvorakSubgraphQuestion` across `Type u` via
`Fintype.equivFin`. -/
theorem dvorakSubgraphQuestion_iff_univ.{u} :
    dvorakSubgraphQuestion ↔
      ∃ P : Polynomial ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.Connected →
        ∃ (H : G.Subgraph) (B : H.verts → Set V),
          H.coe.IsTree ∧ G.IsTreeDecompositionOfWidthLe H.coe B (P.eval G.treewidth) := by
  refine ⟨fun ⟨P, hP⟩ ↦ ⟨P, fun V _ G hG ↦ ?_⟩, fun ⟨P, hP⟩ ↦ ⟨P, fun V _ G hG ↦ ?_⟩⟩
  · let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let φ : G ≃g G.map e := Iso.map e G
    exact transport_dvorak φ (hP (Fin (Fintype.card V)) (G.map e) (φ.connected_iff.mp hG))
  · let e : V ≃ ULift.{u} V := Equiv.ulift.symm
    let φ : G ≃g G.map e := Iso.map e G
    exact transport_dvorak φ (hP (ULift.{u} V) (G.map e) (φ.connected_iff.mp hG))

/-- **Minor Tree-Decomposition Conjecture**: there exists a function `f : ℕ → ℕ` such that every
finite connected simple graph `G` admits a tree decomposition `(T, B)` of width at most
`f G.treewidth` whose index tree `T` is a minor of `G`. -/
def minorTreeDecompositionConjecture : Prop :=
  ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ∃ (W : Type) (T : SimpleGraph W) (B : W → Set V),
      IsMinor T G ∧ G.IsTreeDecompositionOfWidthLe T B (f G.treewidth)

/-- Definitional expansion of `minorTreeDecompositionConjecture`. -/
theorem minorTreeDecompositionConjecture_def :
    minorTreeDecompositionConjecture =
      ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
        ∃ (W : Type) (T : SimpleGraph W) (B : W → Set V),
          IsMinor T G ∧ G.IsTreeDecompositionOfWidthLe T B (f G.treewidth) := rfl

@[simp, grind =]
theorem minorTreeDecompositionConjecture_iff :
    minorTreeDecompositionConjecture ↔
      ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
        ∃ (W : Type) (T : SimpleGraph W) (B : W → Set V),
          IsMinor T G ∧ G.IsTreeDecompositionOfWidthLe T B (f G.treewidth) := Iff.rfl

/-- Universe-polymorphic characterization of `minorTreeDecompositionConjecture` across host
universe `Type u` and minor-tree universe `Type w` via `Fintype.equivFin` and `isMinor_finite`. -/
theorem minorTreeDecompositionConjecture_iff_univ.{u, w} :
    minorTreeDecompositionConjecture ↔
      ∃ f : ℕ → ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.Connected →
        ∃ (W : Type w) (T : SimpleGraph W) (B : W → Set V),
          IsMinor T G ∧ G.IsTreeDecompositionOfWidthLe T B (f G.treewidth) := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, fun V _ G hG ↦ ?_⟩, fun ⟨f, hf⟩ ↦ ⟨f, fun V _ G hG ↦ ?_⟩⟩
  · let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let φ : G ≃g G.map eV := Iso.map eV G
    obtain ⟨W₀, T₀, B₀, hmin₀, hTD₀⟩ :=
      hf (Fin (Fintype.card V)) (G.map eV) (φ.connected_iff.mp hG)
    rw [← φ.treewidth_eq] at hTD₀
    let ψ : T₀.comap Equiv.ulift ≃g T₀ := Iso.comap Equiv.ulift T₀
    have hTD₀' : (G.map eV).IsTreeDecompositionOfWidthLe (T₀.comap Equiv.ulift) (B₀ ∘ ψ)
        (f G.treewidth) :=
      isTreeDecompositionOfWidthLe_iff.mpr
        ⟨(isTreeDecompositionOfWidthLe_iff.mp hTD₀).1.comap_treeIso ψ,
          fun z ↦ (isTreeDecompositionOfWidthLe_iff.mp hTD₀).2 (ψ z)⟩
    exact ⟨ULift.{w} W₀, T₀.comap Equiv.ulift, fun z ↦ eV ⁻¹' B₀ (ψ z),
      φ.isMinor_congr_right.mpr (ψ.isMinor_congr_left.mpr hmin₀),
      isTreeDecompositionOfWidthLe_preimage φ hTD₀'⟩
  · let eV : V ≃ ULift.{u} V := Equiv.ulift.symm
    let φ : G ≃g G.map eV := Iso.map eV G
    obtain ⟨W₁, T₁, B₁, hmin₁, hTD₁⟩ := hf (ULift.{u} V) (G.map eV) (φ.connected_iff.mp hG)
    rw [← φ.treewidth_eq] at hTD₁
    have _ : Finite W₁ := isMinor_finite hmin₁
    let _ : Fintype W₁ := Fintype.ofFinite W₁
    let eW : Fin (Fintype.card W₁) ≃ W₁ := (Fintype.equivFin W₁).symm
    let ψ : T₁.comap eW ≃g T₁ := Iso.comap eW T₁
    have hTD₁' : (G.map eV).IsTreeDecompositionOfWidthLe (T₁.comap eW) (B₁ ∘ ψ)
        (f G.treewidth) :=
      isTreeDecompositionOfWidthLe_iff.mpr
        ⟨(isTreeDecompositionOfWidthLe_iff.mp hTD₁).1.comap_treeIso ψ,
          fun z ↦ (isTreeDecompositionOfWidthLe_iff.mp hTD₁).2 (ψ z)⟩
    exact ⟨Fin (Fintype.card W₁), T₁.comap eW, fun z ↦ eV ⁻¹' B₁ (ψ z),
      φ.isMinor_congr_right.mpr (ψ.isMinor_congr_left.mpr hmin₁),
      isTreeDecompositionOfWidthLe_preimage φ hTD₁'⟩

/-- **Spanning-Tree Decomposition Conjecture**: there exists a function `f : ℕ → ℕ` such that every
finite connected simple graph `G` admits a spanning tree `T ≤ G` (`T.IsTree`) and a tree
decomposition `(T, B)` of `G` of width at most `f G.treewidth`. -/
def spanningTreeDecompositionConjecture : Prop :=
  ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ∃ (T : SimpleGraph V) (B : V → Set V),
      T ≤ G ∧ T.IsTree ∧ G.IsTreeDecompositionOfWidthLe T B (f G.treewidth)

/-- Definitional expansion of `spanningTreeDecompositionConjecture`. -/
theorem spanningTreeDecompositionConjecture_def :
    spanningTreeDecompositionConjecture =
      ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
        ∃ (T : SimpleGraph V) (B : V → Set V),
          T ≤ G ∧ T.IsTree ∧ G.IsTreeDecompositionOfWidthLe T B (f G.treewidth) := rfl

@[simp, grind =]
theorem spanningTreeDecompositionConjecture_iff :
    spanningTreeDecompositionConjecture ↔
      ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
        ∃ (T : SimpleGraph V) (B : V → Set V),
          T ≤ G ∧ T.IsTree ∧ G.IsTreeDecompositionOfWidthLe T B (f G.treewidth) := Iff.rfl

private lemma transport_spanning {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) {f : ℕ → ℕ} {T₂ : SimpleGraph V₂} {B₂ : V₂ → Set V₂}
    (hTG₂ : T₂ ≤ G₂) (hTree₂ : T₂.IsTree)
    (hTD₂ : G₂.IsTreeDecompositionOfWidthLe T₂ B₂ (f G₂.treewidth)) :
    (T₂.comap φ.toEquiv) ≤ G₁ ∧ (T₂.comap φ.toEquiv).IsTree ∧
      G₁.IsTreeDecompositionOfWidthLe (T₂.comap φ.toEquiv) (fun v ↦ φ ⁻¹' B₂ (φ v))
        (f G₁.treewidth) := by
  rw [← φ.treewidth_eq] at hTD₂
  let ψ : T₂.comap φ.toEquiv ≃g T₂ := Iso.comap φ.toEquiv T₂
  have hTD₂' : G₂.IsTreeDecompositionOfWidthLe (T₂.comap φ.toEquiv) (B₂ ∘ ψ) (f G₁.treewidth) :=
    isTreeDecompositionOfWidthLe_iff.mpr
      ⟨(isTreeDecompositionOfWidthLe_iff.mp hTD₂).1.comap_treeIso ψ,
        fun v ↦ (isTreeDecompositionOfWidthLe_iff.mp hTD₂).2 (ψ v)⟩
  exact ⟨fun u v hadj ↦ φ.map_rel_iff.mp (hTG₂ hadj), ψ.isTree_iff.mpr hTree₂,
    isTreeDecompositionOfWidthLe_preimage φ hTD₂'⟩

/-- Universe-polymorphic characterization of `spanningTreeDecompositionConjecture` across `Type u`
via `Fintype.equivFin`. -/
theorem spanningTreeDecompositionConjecture_iff_univ.{u} :
    spanningTreeDecompositionConjecture ↔
      ∃ f : ℕ → ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.Connected →
        ∃ (T : SimpleGraph V) (B : V → Set V),
          T ≤ G ∧ T.IsTree ∧ G.IsTreeDecompositionOfWidthLe T B (f G.treewidth) := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, fun V _ G hG ↦ ?_⟩, fun ⟨f, hf⟩ ↦ ⟨f, fun V _ G hG ↦ ?_⟩⟩
  · let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let φ : G ≃g G.map e := Iso.map e G
    obtain ⟨T₂, B₂, hTG₂, hTree₂, hTD₂⟩ :=
      hf (Fin (Fintype.card V)) (G.map e) (φ.connected_iff.mp hG)
    exact ⟨_, _, transport_spanning φ hTG₂ hTree₂ hTD₂⟩
  · let e : V ≃ ULift.{u} V := Equiv.ulift.symm
    let φ : G ≃g G.map e := Iso.map e G
    obtain ⟨T₂, B₂, hTG₂, hTree₂, hTD₂⟩ := hf (ULift.{u} V) (G.map e) (φ.connected_iff.mp hG)
    exact ⟨_, _, transport_spanning φ hTG₂ hTree₂ hTD₂⟩

/-- **Grounded Spanning-Tree Decomposition Conjecture**: there exists a function `f : ℕ → ℕ` such
that every finite connected simple graph `G` admits a spanning tree `T ≤ G` (`T.IsTree`) and a tree
decomposition `(T, B)` of `G` of width at most `f G.treewidth` satisfying `∀ v : V, v ∈ B v`. -/
def groundedSpanningTreeDecompositionConjecture : Prop :=
  ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ∃ (T : SimpleGraph V) (B : V → Set V),
      T ≤ G ∧ T.IsTree ∧ G.IsTreeDecompositionOfWidthLe T B (f G.treewidth) ∧ ∀ v : V, v ∈ B v

/-- Definitional expansion of `groundedSpanningTreeDecompositionConjecture`. -/
theorem groundedSpanningTreeDecompositionConjecture_def :
    groundedSpanningTreeDecompositionConjecture =
      ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
        ∃ (T : SimpleGraph V) (B : V → Set V),
          T ≤ G ∧ T.IsTree ∧ G.IsTreeDecompositionOfWidthLe T B (f G.treewidth) ∧
            ∀ v : V, v ∈ B v := rfl

@[simp, grind =]
theorem groundedSpanningTreeDecompositionConjecture_iff :
    groundedSpanningTreeDecompositionConjecture ↔
      ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
        ∃ (T : SimpleGraph V) (B : V → Set V),
          T ≤ G ∧ T.IsTree ∧ G.IsTreeDecompositionOfWidthLe T B (f G.treewidth) ∧
            ∀ v : V, v ∈ B v := Iff.rfl

/-- Universe-polymorphic characterization of `groundedSpanningTreeDecompositionConjecture` across
`Type u` via `Fintype.equivFin`. -/
theorem groundedSpanningTreeDecompositionConjecture_iff_univ.{u} :
    groundedSpanningTreeDecompositionConjecture ↔
      ∃ f : ℕ → ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.Connected →
        ∃ (T : SimpleGraph V) (B : V → Set V),
          T ≤ G ∧ T.IsTree ∧ G.IsTreeDecompositionOfWidthLe T B (f G.treewidth) ∧
            ∀ v : V, v ∈ B v := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, fun V _ G hG ↦ ?_⟩, fun ⟨f, hf⟩ ↦ ⟨f, fun V _ G hG ↦ ?_⟩⟩
  · let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let φ : G ≃g G.map e := Iso.map e G
    obtain ⟨T₂, B₂, hTG₂, hTree₂, hTD₂, hgr₂⟩ :=
      hf (Fin (Fintype.card V)) (G.map e) (φ.connected_iff.mp hG)
    obtain ⟨hTG₁, hTree₁, hTD₁⟩ := transport_spanning φ hTG₂ hTree₂ hTD₂
    exact ⟨_, _, hTG₁, hTree₁, hTD₁, fun v ↦ hgr₂ (φ v)⟩
  · let e : V ≃ ULift.{u} V := Equiv.ulift.symm
    let φ : G ≃g G.map e := Iso.map e G
    obtain ⟨T₂, B₂, hTG₂, hTree₂, hTD₂, hgr₂⟩ :=
      hf (ULift.{u} V) (G.map e) (φ.connected_iff.mp hG)
    obtain ⟨hTG₁, hTree₁, hTD₁⟩ := transport_spanning φ hTG₂ hTree₂ hTD₂
    exact ⟨_, _, hTG₁, hTree₁, hTD₁, fun v ↦ hgr₂ (φ v)⟩

/-- An affirmative answer to `dvorakSubgraphQuestion` implies
`minorTreeDecompositionConjecture`, since every subgraph of `G` is a minor of `G`. -/
theorem minorTreeDecompositionConjecture_of_dvorakSubgraphQuestion
    (h : dvorakSubgraphQuestion) : minorTreeDecompositionConjecture := by
  rcases dvorakSubgraphQuestion_iff.mp h with ⟨P, hP⟩
  refine minorTreeDecompositionConjecture_iff.mpr ⟨fun k ↦ P.eval k, fun V _ G hG ↦ ?_⟩
  obtain ⟨H, B, _hTree, hTD⟩ := hP V G hG
  exact ⟨H.verts, H.coe, B,
    IsMinor.of_injective_of_adj Subtype.coe_injective (fun _ _ hadj ↦ H.adj_sub hadj), hTD⟩

/-- `spanningTreeDecompositionConjecture` implies `minorTreeDecompositionConjecture`, since every
spanning tree `T ≤ G` is a minor of `G`. -/
theorem minorTreeDecompositionConjecture_of_spanningTreeDecompositionConjecture
    (h : spanningTreeDecompositionConjecture) : minorTreeDecompositionConjecture := by
  rcases spanningTreeDecompositionConjecture_iff.mp h with ⟨f, hf⟩
  refine minorTreeDecompositionConjecture_iff.mpr ⟨f, fun V _ G hG ↦ ?_⟩
  obtain ⟨T, B, hTG, _hTree, hTD⟩ := hf V G hG
  exact ⟨V, T, B, IsMinor.of_injective_of_adj Function.injective_id (fun _ _ hadj ↦ hTG hadj), hTD⟩

/-- `groundedSpanningTreeDecompositionConjecture` implies `spanningTreeDecompositionConjecture` by
forgetting the groundedness condition. -/
theorem spanningTreeDecompositionConjecture_of_groundedSpanningTreeDecompositionConjecture
    (h : groundedSpanningTreeDecompositionConjecture) : spanningTreeDecompositionConjecture := by
  rcases groundedSpanningTreeDecompositionConjecture_iff.mp h with ⟨f, hf⟩
  refine spanningTreeDecompositionConjecture_iff.mpr ⟨f, fun V _ G hG ↦ ?_⟩
  obtain ⟨T, B, hTG, hTree, hTD, _hgr⟩ := hf V G hG
  exact ⟨T, B, hTG, hTree, hTD⟩

end Conjectures

/-! ### Minor-to-Spanning-Tree Reduction -/

section MinorToSpanningTree

variable {I V : Type*}

private lemma connected_induce_insert_of_adj {G : SimpleGraph V} {S : Set V} {u w : V}
    (hS : (G.induce S).Connected) (hu : u ∈ S) (hadj : G.Adj u w) :
    (G.induce (insert w S)).Connected := by
  have to_u : ∀ z : (insert w S : Set V),
      (G.induce (insert w S)).Reachable ⟨u, Set.mem_insert_of_mem w hu⟩ z := by
    rintro ⟨z, rfl | hz⟩
    · exact Adj.reachable hadj
    · exact (hS ⟨u, hu⟩ ⟨z, hz⟩).map (G.induceHomOfLE (Set.subset_insert w S)).toHom
  exact (connected_iff _).mpr ⟨fun a b ↦ (to_u a).symm.trans (to_u b),
    ⟨⟨u, Set.mem_insert_of_mem w hu⟩⟩⟩

private lemma exists_partition_isMinorModel_aux [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {T : SimpleGraph I} [Nonempty I] :
    ∀ n : ℕ, ∀ {Q : I → Set V}, IsMinorModel T G Q → ((⋃ x, Q x)ᶜ).ncard = n →
      ∃ Q' : I → Set V, IsMinorModel T G Q' ∧ (⋃ x, Q' x) = Set.univ := by
  intro n
  induction n with
  | zero =>
    intro Q hQ hn
    have hempty : (⋃ x, Q x)ᶜ = ∅ := (Set.ncard_eq_zero (s := (⋃ x, Q x)ᶜ)).mp hn
    refine ⟨Q, hQ, Set.eq_univ_of_forall fun a ↦ ?_⟩
    by_contra ha
    exact Set.notMem_empty a (hempty ▸ ha)
  | succ m ih =>
    intro Q hQ hn
    classical
    have hne_compl : ((⋃ x, Q x)ᶜ).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      rintro hempty
      rw [hempty, Set.ncard_empty] at hn
      omega
    obtain ⟨z, hz⟩ := hne_compl
    let x_base : I := Classical.arbitrary I
    obtain ⟨v₀, hv₀⟩ := hQ.nonempty x_base
    have hv₀_mem : v₀ ∈ ⋃ x, Q x := Set.mem_iUnion.mpr ⟨x_base, hv₀⟩
    obtain ⟨w_walk⟩ := hG v₀ z
    obtain ⟨d, -, hd_mem, hd_notMem⟩ := w_walk.exists_boundary_dart (⋃ x, Q x) hv₀_mem hz
    obtain ⟨x₀, hx₀⟩ := Set.mem_iUnion.mp hd_mem
    let w : V := d.snd
    let Q₁ : I → Set V := fun x ↦ if x = x₀ then insert w (Q x₀) else Q x
    have hsub : ∀ x : I, Q x ⊆ Q₁ x := fun x a ha ↦ by
      by_cases h : x = x₀ <;> simp only [Q₁, h, ↓reduceIte]
      · exact Set.mem_insert_of_mem w (h ▸ ha)
      · exact ha
    have hQ₁ : IsMinorModel T G Q₁ := by
      rw [isMinorModel_iff]
      refine ⟨fun x ↦ (hQ.nonempty x).mono (hsub x), fun x ↦ ?_, fun x₁ x₂ hne ↦ ?_,
        fun u v huv ↦ ?_⟩
      · by_cases h : x = x₀
        · have hQ₁x : Q₁ x = insert w (Q x₀) := by simp [Q₁, h]
          rw [hQ₁x]
          exact connected_induce_insert_of_adj (hQ.connected x₀) hx₀ d.adj
        · have hQ₁x : Q₁ x = Q x := by simp [Q₁, h]
          rw [hQ₁x]
          exact hQ.connected x
      · have hw_not : ∀ y : I, w ∉ Q y := fun y hwy ↦ hd_notMem (Set.mem_iUnion.mpr ⟨y, hwy⟩)
        by_cases h₁ : x₁ = x₀ <;> by_cases h₂ : x₂ = x₀ <;>
          simp only [Q₁, h₁, h₂, ↓reduceIte]
        · exact absurd (h₁.trans h₂.symm) hne
        · exact Set.disjoint_insert_left.mpr ⟨hw_not x₂, hQ.disjoint (h₁ ▸ hne)⟩
        · exact Set.disjoint_insert_right.mpr ⟨hw_not x₁, hQ.disjoint (h₂ ▸ hne)⟩
        · exact hQ.disjoint hne
      · obtain ⟨a, ha, b, hb, hadj⟩ := hQ.exists_adj huv
        exact ⟨a, hsub u ha, b, hsub v hb, hadj⟩
    have hunion : (⋃ x, Q₁ x) = insert w (⋃ x, Q x) := by
      ext a
      simp only [Q₁, Set.mem_iUnion, Set.mem_insert_iff]
      constructor
      · rintro ⟨x, hx⟩
        split_ifs at hx with h
        · rcases hx with rfl | hx'
          · exact Or.inl rfl
          · exact Or.inr ⟨x₀, hx'⟩
        · exact Or.inr ⟨x, hx⟩
      · rintro (rfl | ⟨x, hx⟩)
        · exact ⟨x₀, by simp⟩
        · by_cases h : x = x₀
          · exact ⟨x₀, by simp [h ▸ hx]⟩
          · exact ⟨x, by simp [h, hx]⟩
    have hcompl : (⋃ x, Q₁ x)ᶜ = (⋃ x, Q x)ᶜ \ {w} := by
      ext a
      simp [hunion, and_comm]
    have hcard : ((⋃ x, Q₁ x)ᶜ).ncard = m := by
      rw [hcompl, Set.ncard_sdiff_singleton_of_mem hd_notMem]
      omega
    exact ih hQ₁ hcard

private noncomputable def minorPartitionGraph {T : SimpleGraph I} (Q' : I → Set V)
    (S : ∀ x : I, SimpleGraph (Q' x)) (aEdge bEdge : T.edgeSet → V) : SimpleGraph V where
  Adj a b := (∃ (x : I) (ha : a ∈ Q' x) (hb : b ∈ Q' x), (S x).Adj ⟨a, ha⟩ ⟨b, hb⟩) ∨
    (a ≠ b ∧ ∃ e : T.edgeSet, s(a, b) = s(aEdge e, bEdge e))
  symm := ⟨by
    rintro a b (⟨x, ha, hb, hadj⟩ | ⟨hne, e, heq⟩)
    · exact Or.inl ⟨x, hb, ha, hadj.symm⟩
    · exact Or.inr ⟨hne.symm, e, Sym2.eq_swap.trans heq⟩⟩
  loopless := ⟨by
    rintro a (⟨x, ha, _, hadj⟩ | ⟨hne, _⟩)
    · exact (S x).loopless.irrefl ⟨a, ha⟩ hadj
    · exact hne rfl⟩

private noncomputable def projMinorWalk [DecidableEq I] {T : SimpleGraph I} {Q' : I → Set V}
    {S : ∀ x : I, SimpleGraph (Q' x)} {aEdge bEdge : T.edgeSet → V} (idx : V → I)
    (hcross : ∀ {a b : V}, (minorPartitionGraph Q' S aEdge bEdge).Adj a b →
      idx a ≠ idx b → T.Adj (idx a) (idx b)) :
    ∀ {u w : V}, (minorPartitionGraph Q' S aEdge bEdge).Walk u w → T.Walk (idx u) (idx w)
  | _, _, .nil => .nil
  | u, _, .cons (v := v) hadj p =>
    let q := projMinorWalk idx hcross p
    if h : idx u = idx v then q.copy h.symm rfl else .cons (hcross hadj h) q

private lemma projMinorWalk_edges_sublist [DecidableEq I] {T : SimpleGraph I} {Q' : I → Set V}
    {S : ∀ x : I, SimpleGraph (Q' x)} {aEdge bEdge : T.edgeSet → V} (idx : V → I)
    (hcross : ∀ {a b : V}, (minorPartitionGraph Q' S aEdge bEdge).Adj a b →
      idx a ≠ idx b → T.Adj (idx a) (idx b))
    (crossEdge : Sym2 I → Sym2 V)
    (hcrossEdge : ∀ {a b : V}, (minorPartitionGraph Q' S aEdge bEdge).Adj a b →
      idx a ≠ idx b → crossEdge s(idx a, idx b) = s(a, b)) :
    ∀ {u w : V} (p : (minorPartitionGraph Q' S aEdge bEdge).Walk u w),
      ((projMinorWalk idx hcross p).edges.map crossEdge).Sublist p.edges
  | _, _, .nil => .slnil
  | u, _, .cons (v := v) hadj p => by
    by_cases h : idx u = idx v <;> simp only [projMinorWalk, h, ↓reduceDIte]
    · rw [Walk.edges_copy]
      exact (projMinorWalk_edges_sublist idx hcross crossEdge hcrossEdge p).cons _
    · simp only [Walk.edges_cons, List.map_cons, hcrossEdge hadj h]
      exact (projMinorWalk_edges_sublist idx hcross crossEdge hcrossEdge p).cons_cons _

private lemma idx_eq_of_projMinorWalk_nil [DecidableEq I] {T : SimpleGraph I} {Q' : I → Set V}
    {S : ∀ x : I, SimpleGraph (Q' x)} {aEdge bEdge : T.edgeSet → V} (idx : V → I)
    (hcross : ∀ {a b : V}, (minorPartitionGraph Q' S aEdge bEdge).Adj a b →
      idx a ≠ idx b → T.Adj (idx a) (idx b)) :
    ∀ {u w : V} (p : (minorPartitionGraph Q' S aEdge bEdge).Walk u w),
      (projMinorWalk idx hcross p).Nil → ∀ z ∈ p.support, idx z = idx w
  | _, _, .nil, _ => by simp
  | u, _, .cons (v := v) hadj p, hnil => by
    by_cases h : idx u = idx v <;> simp only [projMinorWalk, h, ↓reduceDIte] at hnil
    · have hnil' : (projMinorWalk idx hcross p).Nil := by
        rwa [Walk.nil_copy] at hnil
      intro z hz
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hzp
      · exact h.trans (idx_eq_of_projMinorWalk_nil idx hcross p hnil' v p.start_mem_support)
      · exact idx_eq_of_projMinorWalk_nil idx hcross p hnil' z hzp
    · simp at hnil

private lemma isAcyclic_minorPartitionGraph {T : SimpleGraph I} (hT : T.IsTree) [Nonempty V]
    (Q' : I → Set V) (S : ∀ x : I, SimpleGraph (Q' x)) (hS_tree : ∀ x : I, (S x).IsTree)
    (aEdge bEdge : T.edgeSet → V) (haEdge : ∀ e : T.edgeSet, aEdge e ∈ Q' e.1.out.1)
    (hbEdge : ∀ e : T.edgeSet, bEdge e ∈ Q' e.1.out.2) (idx : V → I)
    (hidx_eq : ∀ {a : V} {x : I}, idx a = x ↔ a ∈ Q' x) :
    (minorPartitionGraph Q' S aEdge bEdge).IsAcyclic := by
  classical
  let T' := minorPartitionGraph Q' S aEdge bEdge
  have hcross_eq : ∀ {a b : V}, T'.Adj a b → idx a ≠ idx b →
      ∃ e : T.edgeSet, e.1 = s(idx a, idx b) ∧ s(a, b) = s(aEdge e, bEdge e) := by
    rintro a b (⟨x, ha, hb, _⟩ | ⟨_, e, heq⟩) hne
    · exact absurd ((hidx_eq.mpr ha).trans (hidx_eq.mpr hb).symm) hne
    · refine ⟨e, ?_, heq⟩
      have hia : idx (aEdge e) = e.1.out.1 := hidx_eq.mpr (haEdge e)
      have hib : idx (bEdge e) = e.1.out.2 := hidx_eq.mpr (hbEdge e)
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hia, hib, Sym2.mk_fst_out_snd_out]
      · rw [hia, hib, Sym2.eq_swap, Sym2.mk_fst_out_snd_out]
  have hcross_adj : ∀ {a b : V}, T'.Adj a b → idx a ≠ idx b → T.Adj (idx a) (idx b) := by
    intro a b hadj hne
    obtain ⟨e, he, _⟩ := hcross_eq hadj hne
    exact T.mem_edgeSet.mp (he ▸ e.2)
  have hint_adj : ∀ {x : I} {a b : V} (ha : a ∈ Q' x) (hb : b ∈ Q' x),
      T'.Adj a b → (S x).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro x a b ha hb hadj
    rcases hadj with ⟨y, hay, hby, hadjS⟩ | ⟨_, e, heq⟩
    · have hxy : y = x := (hidx_eq.mpr hay).symm.trans (hidx_eq.mpr ha)
      subst hxy
      exact hadjS
    · have hadjT : T.Adj e.1.out.1 e.1.out.2 := by
        have he := e.2
        rwa [← Sym2.mk_fst_out_snd_out e.1, T.mem_edgeSet] at he
      have hia : idx (aEdge e) = e.1.out.1 := hidx_eq.mpr (haEdge e)
      have hib : idx (bEdge e) = e.1.out.2 := hidx_eq.mpr (hbEdge e)
      have hidx_ab : idx a = idx b := (hidx_eq.mpr ha).trans (hidx_eq.mpr hb).symm
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (hia.symm.trans (hidx_ab.trans hib)) hadjT.ne
      · exact absurd (hib.symm.trans (hidx_ab.trans hia)).symm hadjT.ne
  let v_def : V := Classical.arbitrary V
  let crossEdge : Sym2 I → Sym2 V := fun eT ↦
    if h : eT ∈ T.edgeSet then s(aEdge ⟨eT, h⟩, bEdge ⟨eT, h⟩) else s(v_def, v_def)
  have hcrossEdge : ∀ {a b : V}, T'.Adj a b → idx a ≠ idx b →
      crossEdge s(idx a, idx b) = s(a, b) := by
    intro a b hadj hne
    obtain ⟨e, he, hab⟩ := hcross_eq hadj hne
    have hmem : s(idx a, idx b) ∈ T.edgeSet := he ▸ e.2
    have he_sub : (⟨s(idx a, idx b), hmem⟩ : T.edgeSet) = e := Subtype.ext he.symm
    simp only [crossEdge, hmem, ↓reduceDIte, he_sub, hab]
  intro v₀ c hc
  have hsub := projMinorWalk_edges_sublist idx hcross_adj crossEdge hcrossEdge c
  have hnodup : (projMinorWalk idx hcross_adj c).edges.Nodup :=
    (hc.isTrail.edges_nodup.sublist hsub).of_map crossEdge
  rcases hp_cases : projMinorWalk idx hcross_adj c with _ | @⟨_, y, _, hadjT, r⟩
  · have hall := idx_eq_of_projMinorWalk_nil idx hcross_adj c (hp_cases ▸ Walk.Nil.nil)
    let x₀ : I := idx v₀
    have hsubQ : ∀ z ∈ c.support, z ∈ Q' x₀ := fun z hz ↦ hidx_eq.mp (hall z hz)
    let cQ := c.induce (Q' x₀) hsubQ
    have hcQ : cQ.IsCycle := Walk.IsCycle.of_map ((Walk.map_induce c hsubQ).symm ▸ hc)
    let f : T'.induce (Q' x₀) →g S x₀ :=
      { toFun := id
        map_rel' := fun {z₁ z₂} hadj ↦ hint_adj z₁.2 z₂.2 hadj }
    exact (hS_tree x₀).isAcyclic (cQ.map f) (hcQ.map Function.injective_id)
  · rw [hp_cases, Walk.edges_cons] at hnodup
    have hnotmem : s(idx v₀, y) ∉ r.edges := (List.nodup_cons.mp hnodup).1
    have hreach : (T.deleteEdges {s(idx v₀, y)}).Reachable (idx v₀) y :=
      ⟨(r.transfer (T.deleteEdges {s(idx v₀, y)}) fun e he ↦ by
        rw [edgeSet_deleteEdges]
        exact ⟨r.edges_subset_edgeSet he,
          fun h ↦ hnotmem (Set.mem_singleton_iff.mp h ▸ he)⟩).reverse⟩
    exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadjT) hreach

/-- Every tree decomposition `(T, B)` of a finite connected simple graph `G` whose index tree `T`
is a minor of `G` lifts to a tree decomposition `(T', B')` of `G` indexed by a spanning tree
`T' ≤ G` (`T'.IsTree`) with the exact same set of bags (`Set.range B' = Set.range B`). -/
theorem exists_spanning_tree_isTreeDecomposition_of_isMinor [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {T : SimpleGraph I} {B : I → Set V}
    (hTD : G.IsTreeDecomposition T B) (hminor : IsMinor T G) :
    ∃ (T' : SimpleGraph V) (B' : V → Set V),
      T' ≤ G ∧ T'.IsTree ∧ G.IsTreeDecomposition T' B' ∧ Set.range B' = Set.range B := by
  classical
  have hT : T.IsTree := hTD.isTree
  have _ : Nonempty I := hT.connected.nonempty
  have _ : Nonempty V := hG.nonempty
  obtain ⟨Q₀, hQ₀⟩ := (isMinor_iff T G).mp hminor
  obtain ⟨Q', hQ', hcov⟩ := exists_partition_isMinorModel_aux hG _ hQ₀ rfl
  have hex_idx : ∀ a : V, ∃ x : I, a ∈ Q' x := fun a ↦
    Set.mem_iUnion.mp (hcov ▸ Set.mem_univ a)
  let idx : V → I := fun a ↦ (hex_idx a).choose
  have hmem_idx : ∀ a : V, a ∈ Q' (idx a) := fun a ↦ (hex_idx a).choose_spec
  have hidx_eq : ∀ {a : V} {x : I}, idx a = x ↔ a ∈ Q' x := by
    refine fun {a x} ↦ ⟨fun h ↦ h ▸ hmem_idx a, fun hax ↦ ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hQ'.disjoint hne) (hmem_idx a) hax
  have hidx_surj : Function.Surjective idx := fun x ↦
    let ⟨a, ha⟩ := hQ'.nonempty x
    ⟨a, hidx_eq.mpr ha⟩
  have hexS : ∀ x : I, ∃ Sx : SimpleGraph (Q' x), Sx ≤ G.induce (Q' x) ∧ Sx.IsTree :=
    fun x ↦ (hQ'.connected x).exists_spanning_tree
  let S : ∀ x : I, SimpleGraph (Q' x) := fun x ↦ (hexS x).choose
  have hS_le : ∀ x : I, S x ≤ G.induce (Q' x) := fun x ↦ (hexS x).choose_spec.1
  have hS_tree : ∀ x : I, (S x).IsTree := fun x ↦ (hexS x).choose_spec.2
  have hex_cross : ∀ e : T.edgeSet,
      ∃ a ∈ Q' e.1.out.1, ∃ b ∈ Q' e.1.out.2, G.Adj a b := fun e ↦ by
    have he := e.2
    rw [← Sym2.mk_fst_out_snd_out e.1, T.mem_edgeSet] at he
    exact hQ'.exists_adj he
  let aEdge : T.edgeSet → V := fun e ↦ (hex_cross e).choose
  let bEdge : T.edgeSet → V := fun e ↦ (hex_cross e).choose_spec.2.choose
  have haEdge : ∀ e : T.edgeSet, aEdge e ∈ Q' e.1.out.1 := fun e ↦ (hex_cross e).choose_spec.1
  have hbEdge : ∀ e : T.edgeSet, bEdge e ∈ Q' e.1.out.2 :=
    fun e ↦ (hex_cross e).choose_spec.2.choose_spec.1
  have habG : ∀ e : T.edgeSet, G.Adj (aEdge e) (bEdge e) :=
    fun e ↦ (hex_cross e).choose_spec.2.choose_spec.2
  let T' : SimpleGraph V := minorPartitionGraph Q' S aEdge bEdge
  have hT'_le : T' ≤ G := by
    rintro a b (⟨x, ha, hb, hadj⟩ | ⟨_, e, heq⟩)
    · exact hS_le x hadj
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact habG e
      · exact (habG e).symm
  have reach_within : ∀ {A : Set I} {x : I} (hx : x ∈ A) {a b : V} (ha : idx a = x)
      (hb : idx b = x),
      (T'.induce {w : V | idx w ∈ A}).Reachable ⟨a, by simp [ha, hx]⟩ ⟨b, by simp [hb, hx]⟩ := by
    intro A x hx a b ha hb
    obtain ⟨p⟩ := (hS_tree x).connected ⟨a, hidx_eq.mp ha⟩ ⟨b, hidx_eq.mp hb⟩
    let φ : S x →g T'.induce {w : V | idx w ∈ A} :=
      { toFun := fun z ↦ ⟨z.1, by simp [hidx_eq.mpr z.2, hx]⟩
        map_rel' := fun hadj ↦ Or.inl ⟨x, _, _, hadj⟩ }
    exact ⟨p.map φ⟩
  have reach_walk : ∀ {A : Set I} {x y : A} (p : (T.induce A).Walk x y) {a b : V}
      (ha : idx a = x.1) (hb : idx b = y.1),
      (T'.induce {w : V | idx w ∈ A}).Reachable
        ⟨a, by simp [ha, x.2]⟩ ⟨b, by simp [hb, y.2]⟩ := by
    intro A x y p
    induction p with
    | @nil z =>
      intro a b ha hb
      exact reach_within z.2 ha hb
    | @cons x z y hxz q ih =>
      intro a b ha hb
      let e : T.edgeSet := ⟨s(x.1, z.1), T.mem_edgeSet.mpr hxz⟩
      have he_adj : T'.Adj (aEdge e) (bEdge e) := Or.inr ⟨(habG e).ne, e, rfl⟩
      have hout : s(e.1.out.1, e.1.out.2) = s(x.1, z.1) := Sym2.mk_fst_out_snd_out e.1
      rcases Sym2.eq_iff.mp hout with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · have hae : idx (aEdge e) = x.1 := (hidx_eq.mpr (haEdge e)).trans h₁
        have hbe : idx (bEdge e) = z.1 := (hidx_eq.mpr (hbEdge e)).trans h₂
        have hstep : (T'.induce {w : V | idx w ∈ A}).Adj
            ⟨aEdge e, by simp [hae, x.2]⟩ ⟨bEdge e, by simp [hbe, z.2]⟩ := he_adj
        exact (reach_within x.2 ha hae).trans (hstep.reachable.trans (ih hbe hb))
      · have hae : idx (aEdge e) = z.1 := (hidx_eq.mpr (haEdge e)).trans h₁
        have hbe : idx (bEdge e) = x.1 := (hidx_eq.mpr (hbEdge e)).trans h₂
        have hstep : (T'.induce {w : V | idx w ∈ A}).Adj
            ⟨bEdge e, by simp [hbe, x.2]⟩ ⟨aEdge e, by simp [hae, z.2]⟩ := he_adj.symm
        exact (reach_within x.2 ha hbe).trans (hstep.reachable.trans (ih hae hb))
  have hT'_conn : T'.Connected := by
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, hG.nonempty⟩
    obtain ⟨p₀⟩ := hT.connected (idx a) (idx b)
    have hr := reach_walk (A := Set.univ) (p₀.induce Set.univ fun _ _ ↦ trivial) rfl rfl
    exact hr.map (Embedding.induce Set.univ).toHom
  have hT'_tree : T'.IsTree :=
    ⟨hT'_conn, isAcyclic_minorPartitionGraph hT Q' S hS_tree aEdge bEdge haEdge hbEdge idx
      hidx_eq⟩
  let B' : V → Set V := B ∘ idx
  have hrange : Set.range B' = Set.range B := hidx_surj.range_comp B
  refine ⟨T', B', hT'_le, hT'_tree, isTreeDecomposition_iff.mpr ⟨hT'_tree, ?_, ?_, fun v ↦ ?_⟩,
    hrange⟩
  · rw [← Set.sUnion_range, hrange, Set.sUnion_range]
    exact hTD.iUnion_eq_univ
  · intro u v hadj
    obtain ⟨x, hu, hv⟩ := hTD.exists_bag_of_adj hadj
    obtain ⟨a, rfl⟩ := hidx_surj x
    exact ⟨a, hu, hv⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨p⟩ := hTD.preconnected_fiber v ⟨idx a, ha⟩ ⟨idx b, hb⟩
    exact reach_walk p rfl rfl

/-- **Minor-to-Spanning-Tree Reduction (Width-Bounded Form)**: if `G` is a finite connected simple
graph with a tree decomposition `(T, B)` of width at most `k` such that `T` is a minor of `G`, then
there exists a spanning tree `T' ≤ G` (`T'.IsTree`) and a tree decomposition `(T', B')` of `G` of
width at most `k` satisfying `Set.range B' = Set.range B` (preserving the exact bag sizes and width
of `(T, B)`). -/
theorem exists_spanning_tree_isTreeDecompositionOfWidthLe_of_isMinor [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {T : SimpleGraph I} {B : I → Set V} {k : ℕ}
    (hTD : G.IsTreeDecompositionOfWidthLe T B k) (hminor : IsMinor T G) :
    ∃ (T' : SimpleGraph V) (B' : V → Set V),
      T' ≤ G ∧ T'.IsTree ∧ G.IsTreeDecompositionOfWidthLe T' B' k ∧
        Set.range B' = Set.range B := by
  rcases isTreeDecompositionOfWidthLe_iff.mp hTD with ⟨hTD₀, hbags⟩
  obtain ⟨T', B', hle, htree, hTD', hrange⟩ :=
    exists_spanning_tree_isTreeDecomposition_of_isMinor hG hTD₀ hminor
  refine ⟨T', B', hle, htree, isTreeDecompositionOfWidthLe_iff.mpr ⟨hTD', fun a ↦ ?_⟩, hrange⟩
  have hmem : B' a ∈ Set.range B := hrange ▸ Set.mem_range_self a
  rcases hmem with ⟨x, hx⟩
  exact hx ▸ hbags x

/-- `minorTreeDecompositionConjecture` implies `spanningTreeDecompositionConjecture` by lifting
minor-indexed tree decompositions of finite connected graphs to spanning-tree decompositions of
the same width. -/
theorem spanningTreeDecompositionConjecture_of_minorTreeDecompositionConjecture
    (h : minorTreeDecompositionConjecture) : spanningTreeDecompositionConjecture := by
  rcases minorTreeDecompositionConjecture_iff.mp h with ⟨f, hf⟩
  refine spanningTreeDecompositionConjecture_iff.mpr ⟨f, fun V _ G hG ↦ ?_⟩
  obtain ⟨W, T, B, hminor, hTD⟩ := hf V G hG
  obtain ⟨T', B', hle, htree, hTD', _⟩ :=
    exists_spanning_tree_isTreeDecompositionOfWidthLe_of_isMinor hG hTD hminor
  exact ⟨T', B', hle, htree, hTD'⟩

/-- Equivalence between `minorTreeDecompositionConjecture` and
`spanningTreeDecompositionConjecture`. -/
theorem minorTreeDecompositionConjecture_iff_spanningTreeDecompositionConjecture :
    minorTreeDecompositionConjecture ↔ spanningTreeDecompositionConjecture :=
  ⟨spanningTreeDecompositionConjecture_of_minorTreeDecompositionConjecture,
    minorTreeDecompositionConjecture_of_spanningTreeDecompositionConjecture⟩

end MinorToSpanningTree

end Papers.arxiv_2302_12106

end
