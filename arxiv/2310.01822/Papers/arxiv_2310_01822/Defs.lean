module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Simón Piga, Bjarne Schülke,
   "Simplicial Tur\'an problems", arXiv:2310.01822, https://arxiv.org/abs/2310.01822. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.WeightedHypergraphTuran
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Foundational Definitions and Preliminaries for Simplicial Turán Problems

Foundational carriers, invariants, Turán extremal numbers, and named complexes/hypergraphs for
Conlon, Piga, and Schülke's *Simplicial Turán problems* (`arXiv:2310.01822`), formalized under
standard Lean axioms.

## Main declarations

- `SimplicialComplex`, `SimplicialComplex.toPreAbstractSimplicialComplex`,
  `emptySimplicialComplex`, `completeSimplex`, `ofGenerators`, `vertCount`, `edgeCount`, `layer`,
  `layerCount`, `HasDim`, `dim`, `IsEmbed`, `Embeds`, `IsFree`, `mapEquiv`, `IsIso`,
  `extremalNumber`, `familyExtremalNumber`.
- `uniformDegree`, `vertUniformDegree`, `vertGeDegree`, `vertDegree`, `maxPairDegree`,
  `setNeighbors`, `vertNeighbors`, `induce`, `deleteVerts`, `deleteVert`, `link`, `skeletonGraph`,
  `linkGraph`, `IsIsolatedSubcomplex`, `IsIsolatedTwoEdge`, `extremalNumber_completeSimplex`,
  `observation_lowerBound`, `bowtieComplex`, `matchedTriplesComplex`, `augment3Graph`,
  `IsProper3Graph`, `diamond3Graph`, `twoConnComplex`, `bollobasSimplicialComplex`,
  `hajnalFamily`, `linkFourCycle3Graph`, `cliqueComplex`, `uniformCopyCount`,
  `uniformGenExtremalNumber`.

## Source correspondence

`main.tex`: Section 1, Preliminaries, Section 2, Section 6.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2310_01822

/-! ### 1. Abstract Simplicial Complexes, Layers, and Dimension -/

/-- An abstract finite simplicial complex on `V`: a finite family `faces` closed under subsets. -/
@[ext]
structure SimplicialComplex (V : Type*) where
  /-- The finite set of faces (edges) of the simplicial complex. -/
  faces : Finset (Finset V)
  /-- Hereditary (downward) closure under subset inclusion. -/
  isLowerSet : IsLowerSet (faces : Set (Finset V))

namespace SimplicialComplex

variable {U V W : Type*}

lemma subset_mem {H : SimplicialComplex V} {e e' : Finset V}
    (hsub : e' ⊆ e) (he : e ∈ H.faces) : e' ∈ H.faces := H.isLowerSet hsub he
@[simp, grind =] lemma empty_mem_iff_nonempty (H : SimplicialComplex V) :
    ∅ ∈ H.faces ↔ H.faces.Nonempty :=
  ⟨fun h ↦ ⟨∅, h⟩, fun ⟨e, he⟩ ↦ H.subset_mem (Finset.empty_subset e) he⟩

/-- Forget the empty face of `H` to obtain the corresponding Mathlib
`PreAbstractSimplicialComplex V` consisting of the nonempty faces of `H`. -/
def toPreAbstractSimplicialComplex (H : SimplicialComplex V) :
    PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ s ∈ H.faces}
  isRelLowerSet_faces _ hs := ⟨hs.1, fun _ hts ht ↦ ⟨ht, H.subset_mem hts hs.2⟩⟩

@[simp, grind =] lemma mem_toPreAbstractSimplicialComplex (H : SimplicialComplex V)
    (s : Finset V) : s ∈ H.toPreAbstractSimplicialComplex ↔ s.Nonempty ∧ s ∈ H.faces := Iff.rfl

/-- The empty simplicial complex on `V`. -/
def emptySimplicialComplex (V : Type*) : SimplicialComplex V where
  faces := ∅; isLowerSet _ _ _ h := absurd h (Finset.notMem_empty _)
/-- The complete simplex on a finite vertex type `V`. -/
def completeSimplex (V : Type*) [Fintype V] : SimplicialComplex V where
  faces := Finset.univ; isLowerSet _ _ _ _ := Finset.mem_coe.mpr (Finset.mem_univ _)
@[simp] lemma mem_completeSimplex_faces [Fintype V] (e : Finset V) :
    e ∈ (completeSimplex V).faces := Finset.mem_univ e

/-- Downward closure of a generator family `G`. -/
def ofGenerators [DecidableEq V] (G : Finset (Finset V)) : SimplicialComplex V where
  faces := G.biUnion Finset.powerset
  isLowerSet _ _ hba ha :=
    let ⟨g, hg, hag⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp ha)
    Finset.mem_coe.mpr <| Finset.mem_biUnion.mpr
      ⟨g, hg, Finset.mem_powerset.mpr (hba.trans (Finset.mem_powerset.mp hag))⟩
@[simp, grind =] lemma mem_ofGenerators_iff [DecidableEq V] {G : Finset (Finset V)}
    {s : Finset V} : s ∈ (ofGenerators G).faces ↔ ∃ g ∈ G, s ⊆ g := by simp [ofGenerators]
lemma mem_ofGenerators_of_mem [DecidableEq V] {G : Finset (Finset V)} {g : Finset V}
    (hg : g ∈ G) : g ∈ (ofGenerators G).faces := mem_ofGenerators_iff.mpr ⟨g, hg, Subset.rfl⟩

/-- The vertex count `v(H) = |V|`. -/
def vertCount [Fintype V] (_H : SimplicialComplex V) : ℕ := Fintype.card V
/-- The total edge count `e(H) = |E(H)|`. -/
def edgeCount (H : SimplicialComplex V) : ℕ := #H.faces
lemma edgeCount_def (H : SimplicialComplex V) : H.edgeCount = #H.faces := rfl
lemma edgeCount_le_two_pow [Fintype V] (H : SimplicialComplex V) :
    H.edgeCount ≤ 2 ^ Fintype.card V :=
  (Finset.card_le_univ H.faces).trans_eq (by simp [Fintype.card_finset])

/-- The `k`-uniform layer `H_k` of `H`. -/
def layer (H : SimplicialComplex V) (k : ℕ) : TauCeti.UniformHypergraph k V where
  edges := H.faces.filter (fun e ↦ #e = k); edge_card _ he := (Finset.mem_filter.mp he).2
/-- The `k`-uniform edge count `e^{(k)}(H)`. -/
def layerCount (H : SimplicialComplex V) (k : ℕ) : ℕ := #(H.faces.filter (fun e ↦ #e = k))
lemma layerCount_def (H : SimplicialComplex V) (k : ℕ) :
    H.layerCount k = #(H.faces.filter (fun e ↦ #e = k)) := rfl
@[simp, grind =] lemma mem_layer_edges_iff {H : SimplicialComplex V} {k : ℕ} {e : Finset V} :
    e ∈ (H.layer k).edges ↔ e ∈ H.faces ∧ #e = k := by simp [layer]
@[simp, grind =] lemma card_layer_edges_eq_layerCount (H : SimplicialComplex V) (k : ℕ) :
    #(H.layer k).edges = H.layerCount k := rfl
lemma layerCount_le_choose [Fintype V] (H : SimplicialComplex V) (k : ℕ) :
    H.layerCount k ≤ (Fintype.card V).choose k :=
  card_layer_edges_eq_layerCount H k ▸ (H.layer k).card_edges_le
lemma layerCount_zero_le_one (H : SimplicialComplex V) : H.layerCount 0 ≤ 1 :=
  (Finset.card_le_card fun _ he ↦ by
    rw [Finset.mem_singleton, ← Finset.card_eq_zero]; exact (Finset.mem_filter.mp he).2).trans_eq
    (Finset.card_singleton ∅)
lemma layerCount_eq_zero_of_gt_card [Fintype V] (H : SimplicialComplex V) {k : ℕ}
    (hk : Fintype.card V < k) : H.layerCount k = 0 := by
  rw [layerCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun e _ hc ↦ absurd (Finset.card_le_univ e) (by omega)
lemma edgeCount_eq_sum_layerCount [Fintype V] (H : SimplicialComplex V) :
    H.edgeCount = ∑ k ∈ Finset.range (Fintype.card V + 1), H.layerCount k := by
  classical
  have hfib := Finset.sum_card_fiberwise_eq_card_filter H.faces
    (Finset.range (Fintype.card V + 1)) Finset.card
  rw [Finset.filter_eq_self.mpr fun e _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ e))] at hfib
  rw [edgeCount_def, ← hfib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [layerCount_def]

/-! ### 2. Dimension -/

/-- `H.HasDim d` holds when `H` has a `(d + 1)`-face and no larger face. -/
def HasDim (H : SimplicialComplex V) (d : ℕ) : Prop :=
  (H.faces.filter (fun e ↦ #e = d + 1)).Nonempty ∧ ∀ e ∈ H.faces, #e ≤ d + 1
lemma HasDim.nonempty {H : SimplicialComplex V} {d : ℕ} (hd : H.HasDim d) :
    H.faces.Nonempty := let ⟨e, he⟩ := hd.1; ⟨e, (Finset.mem_filter.mp he).1⟩
/-- The dimension `\dim(H) = \max\{k \ge 0 : E^{(k)} \ne \emptyset\} - 1` (`-1` if empty). -/
def dim (H : SimplicialComplex V) : ℤ :=
  if h : H.faces.Nonempty then ((H.faces.image Finset.card).max' (h.image _) : ℤ) - 1 else -1
lemma dim_def (H : SimplicialComplex V) : H.dim = if h : H.faces.Nonempty then
    ((H.faces.image Finset.card).max' (h.image _) : ℤ) - 1 else -1 := rfl
@[simp, grind =] lemma hasDim_iff_dim_eq {H : SimplicialComplex V} {d : ℕ} :
    H.HasDim d ↔ H.dim = (d : ℤ) := by
  rw [dim_def]; split_ifs with hne
  · constructor
    · rintro ⟨⟨e, he⟩, hle⟩; rcases Finset.mem_filter.mp he with ⟨heH, hcard⟩
      have hmax : (H.faces.image Finset.card).max' (hne.image _) = d + 1 :=
        le_antisymm (Finset.max'_le _ _ _ fun _ hc ↦ let ⟨e', he', h⟩ := Finset.mem_image.mp hc
          h ▸ hle e' he') (hcard ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem Finset.card heH))
      rw [hmax]; omega
    · intro hdim; have hmax : (H.faces.image Finset.card).max' (hne.image _) = d + 1 := by omega
      rcases Finset.mem_image.mp (Finset.max'_mem (H.faces.image Finset.card) (hne.image _)) with
        ⟨e, heH, hcard⟩
      exact ⟨⟨e, Finset.mem_filter.mpr ⟨heH, hmax ▸ hcard⟩⟩, fun e' he' ↦
        hmax ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem Finset.card he')⟩
  · exact iff_of_false (fun h ↦ hne h.nonempty) id
lemma hasDim_sub_one_iff_dim_eq {H : SimplicialComplex V} {k : ℕ} (hk : 1 ≤ k) :
    H.HasDim (k - 1) ↔ H.dim = (k : ℤ) - 1 := by
  rw [hasDim_iff_dim_eq, show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega]

/-! ### 3. Embeddings, Copy-Freeness, Isomorphisms, and Extremal Numbers -/

/-- An injective map `f : W → V` carrying every face of `F` to a face of `H`. -/
def IsEmbed [DecidableEq V] (F : SimplicialComplex W) (H : SimplicialComplex V)
    (f : W → V) : Prop := Function.Injective f ∧ ∀ e ∈ F.faces, e.image f ∈ H.faces
@[simp, grind =] lemma isEmbed_iff [DecidableEq V] {F : SimplicialComplex W}
    {H : SimplicialComplex V} {f : W → V} :
    F.IsEmbed H f ↔ Function.Injective f ∧ ∀ e ∈ F.faces, e.image f ∈ H.faces := Iff.rfl
/-- `F` embeds into `H` (`F \subseteq H`). -/
def Embeds [DecidableEq V] (F : SimplicialComplex W) (H : SimplicialComplex V) : Prop :=
  ∃ f : W → V, F.IsEmbed H f
@[simp, grind =] lemma embeds_iff [DecidableEq V] {F : SimplicialComplex W}
    {H : SimplicialComplex V} : F.Embeds H ↔ ∃ f : W → V, F.IsEmbed H f := Iff.rfl
/-- `H` is `F`-free (`F \not\subseteq H`). -/
def IsFree [DecidableEq V] (F : SimplicialComplex W) (H : SimplicialComplex V) : Prop :=
  ¬ F.Embeds H
@[simp, grind =] lemma isFree_iff [DecidableEq V] {F : SimplicialComplex W}
    {H : SimplicialComplex V} : F.IsFree H ↔ ¬ F.Embeds H := Iff.rfl

lemma Embeds.trans [DecidableEq V] [DecidableEq U] {F : SimplicialComplex W}
    {H : SimplicialComplex V} {K : SimplicialComplex U}
    (hFH : F.Embeds H) (hHK : H.Embeds K) : F.Embeds K :=
  let ⟨f, hf₁, hf₂⟩ := hFH; let ⟨g, hg₁, hg₂⟩ := hHK
  ⟨g ∘ f, hg₁.comp hf₁, fun e he ↦ by simpa [Finset.image_image] using hg₂ _ (hf₂ e he)⟩
lemma Embeds.layer [DecidableEq V] {F : SimplicialComplex W} {H : SimplicialComplex V}
    (h : F.Embeds H) (k : ℕ) : (F.layer k).Embeds (H.layer k) :=
  let ⟨f, hf₁, hf₂⟩ := h
  TauCeti.UniformHypergraph.embeds_iff.mpr ⟨f, TauCeti.UniformHypergraph.isEmbed_iff.mpr
    ⟨hf₁, TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦
      let ⟨heF, hc⟩ := mem_layer_edges_iff.mp he
      mem_layer_edges_iff.mpr ⟨hf₂ e heF, by rw [Finset.card_image_of_injective e hf₁, hc]⟩⟩⟩
lemma not_embeds_emptySimplicialComplex_of_nonempty [DecidableEq V] {F : SimplicialComplex W}
    (hne : F.faces.Nonempty) : ¬ F.Embeds (emptySimplicialComplex V) :=
  fun ⟨_, _, hf⟩ ↦ absurd (hf ∅ ((F.empty_mem_iff_nonempty).mpr hne))
    (by simp [emptySimplicialComplex])

/-- Pushforward of `H` along a vertex bijection `e : W ≃ V`. -/
def mapEquiv (e : W ≃ V) (H : SimplicialComplex W) : SimplicialComplex V where
  faces := H.faces.map (Finset.mapEmbedding e.toEmbedding).toEmbedding
  isLowerSet _ b hba ha := by
    rw [Finset.mem_coe, Finset.mem_map] at ha ⊢; rcases ha with ⟨f, hf, rfl⟩
    refine ⟨b.map e.symm.toEmbedding, H.subset_mem ?_ hf, by ext y; simp⟩
    intro x hx; rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    rcases Finset.mem_map.mp (hba hy) with ⟨z, hz, hzy⟩
    exact (show z = e.symm y from (hzy ▸ e.symm_apply_apply z).symm) ▸ hz
lemma mapEquiv_def (e : W ≃ V) (H : SimplicialComplex W) :
    (H.mapEquiv e).faces = H.faces.map (Finset.mapEmbedding e.toEmbedding).toEmbedding := rfl
@[simp, grind =] lemma mem_mapEquiv_faces_iff {e : W ≃ V} {H : SimplicialComplex W}
    {s : Finset V} : s ∈ (H.mapEquiv e).faces ↔ s.map e.symm.toEmbedding ∈ H.faces := by
  rw [mapEquiv_def, Finset.mem_map]
  refine ⟨fun ⟨f, hf, heq⟩ ↦ ?_, fun h ↦ ⟨s.map e.symm.toEmbedding, h, by ext y; simp⟩⟩
  simpa [← heq, show (f.map e.toEmbedding).map e.symm.toEmbedding = f by ext x; simp] using hf
@[grind =] lemma image_mem_mapEquiv_faces_iff [DecidableEq V] {e : W ≃ V}
    {H : SimplicialComplex W} {s : Finset W} : s.image e ∈ (H.mapEquiv e).faces ↔ s ∈ H.faces := by
  have himg : s.image e = s.map e.toEmbedding := (Finset.map_eq_image e.toEmbedding s).symm
  rw [himg, mem_mapEquiv_faces_iff,
    show (s.map e.toEmbedding).map e.symm.toEmbedding = s by ext x; simp]
lemma mapEquiv_ofGenerators [DecidableEq W] [DecidableEq V] (e : W ≃ V)
    (G : Finset (Finset W)) :
    (ofGenerators G).mapEquiv e = ofGenerators (G.image (Finset.image e)) := by
  ext s; rw [mem_mapEquiv_faces_iff, mem_ofGenerators_iff, mem_ofGenerators_iff]
  refine ⟨fun ⟨g, hg, hsub⟩ ↦ ⟨g.image e, Finset.mem_image_of_mem _ hg, fun y hy ↦
    Finset.mem_image.mpr ⟨e.symm y, hsub (Finset.mem_map.mpr ⟨y, hy, rfl⟩), e.apply_symm_apply y⟩⟩,
    fun ⟨_, hg', hsub⟩ ↦ ?_⟩
  rcases Finset.mem_image.mp hg' with ⟨g, hg, rfl⟩; refine ⟨g, hg, fun x hx ↦ ?_⟩
  rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
  rcases Finset.mem_image.mp (hsub hy) with ⟨z, hz, hzy⟩; exact (e.symm_apply_eq.mpr hzy.symm) ▸ hz
@[simp, grind =] lemma edgeCount_mapEquiv (e : W ≃ V) (H : SimplicialComplex W) :
    (H.mapEquiv e).edgeCount = H.edgeCount := by
  rw [edgeCount_def, edgeCount_def, mapEquiv_def, Finset.card_map]
lemma embeds_mapEquiv_right_iff [DecidableEq W] [DecidableEq V] {e : W ≃ V}
    {F : SimplicialComplex U} {H : SimplicialComplex W} : F.Embeds (H.mapEquiv e) ↔ F.Embeds H := by
  refine ⟨fun ⟨f, hi, hm⟩ ↦ ⟨e.symm ∘ f, e.symm.injective.comp hi, fun s hs ↦ ?_⟩,
    fun ⟨f, hi, hm⟩ ↦ ⟨e ∘ f, e.injective.comp hi, fun s hs ↦ ?_⟩⟩
  · have hmem := mem_mapEquiv_faces_iff.mp (hm s hs)
    rwa [show s.image (e.symm ∘ f) = (s.image f).map e.symm.toEmbedding by
      ext x; simp [e.symm_apply_eq]]
  · rw [← Finset.image_image, image_mem_mapEquiv_faces_iff]; exact hm s hs
lemma embeds_mapEquiv_left_iff [DecidableEq V] {e : W ≃ U}
    {F : SimplicialComplex W} {H : SimplicialComplex V} : (F.mapEquiv e).Embeds H ↔ F.Embeds H := by
  classical
  refine ⟨fun ⟨f, hi, hm⟩ ↦ ⟨f ∘ e, hi.comp e.injective, fun s hs ↦ ?_⟩,
    fun ⟨f, hi, hm⟩ ↦ ⟨f ∘ e.symm, hi.comp e.symm.injective, fun s hs ↦ ?_⟩⟩
  · rw [← Finset.image_image]; exact hm _ (image_mem_mapEquiv_faces_iff.mpr hs)
  · rw [show s.image (f ∘ e.symm) = (s.map e.symm.toEmbedding).image f by
      simp [Finset.map_eq_image, Finset.image_image]]; exact hm _ (mem_mapEquiv_faces_iff.mp hs)

/-- Isomorphism of simplicial complexes via vertex bijection. -/
def IsIso (F : SimplicialComplex W) (H : SimplicialComplex V) : Prop :=
  ∃ e : W ≃ V, F.mapEquiv e = H
lemma IsIso.embeds [DecidableEq V] {F : SimplicialComplex W} {H : SimplicialComplex V}
    (h : F.IsIso H) : F.Embeds H :=
  let ⟨e, he⟩ := h; he ▸ ⟨e, e.injective, fun _ hs ↦ image_mem_mapEquiv_faces_iff.mpr hs⟩

/-! ### 4. Extremal Numbers for Simplicial Complexes and Families -/

/-- The Turán extremal number `\mathrm{ex}(n, F)` of a simplicial complex `F`. -/
noncomputable def extremalNumber (n : ℕ) {W : Type*} (F : SimplicialComplex W) : ℕ :=
  sSup {m : ℕ | ∃ H : SimplicialComplex (Fin n), ¬ F.Embeds H ∧ H.edgeCount = m}
lemma extremalNumber_def (n : ℕ) (F : SimplicialComplex W) : extremalNumber n F =
    sSup {m : ℕ | ∃ H : SimplicialComplex (Fin n), ¬ F.Embeds H ∧ H.edgeCount = m} := rfl
lemma bddAbove_extremalNumber_set (n : ℕ) (F : SimplicialComplex W) : BddAbove
    {m : ℕ | ∃ H : SimplicialComplex (Fin n), ¬ F.Embeds H ∧ H.edgeCount = m} :=
  ⟨2 ^ n, fun _ ⟨H, _, h⟩ ↦ h ▸ by simpa using H.edgeCount_le_two_pow⟩
theorem edgeCount_le_extremalNumber [Fintype V] [DecidableEq V] {F : SimplicialComplex W}
    {H : SimplicialComplex V} (hfree : ¬ F.Embeds H) :
    H.edgeCount ≤ extremalNumber (Fintype.card V) F :=
  le_csSup (bddAbove_extremalNumber_set (Fintype.card V) F)
    ⟨H.mapEquiv (Fintype.equivFin V), fun h ↦ hfree (embeds_mapEquiv_right_iff.mp h),
      H.edgeCount_mapEquiv _⟩
theorem exists_not_embeds_edgeCount_eq_extremalNumber {n : ℕ} {F : SimplicialComplex W}
    (hF : F.faces.Nonempty) :
    ∃ H : SimplicialComplex (Fin n), ¬ F.Embeds H ∧ H.edgeCount = extremalNumber n F := by
  have hS : {m : ℕ | ∃ H : SimplicialComplex (Fin n), ¬ F.Embeds H ∧ H.edgeCount = m}.Nonempty :=
    ⟨0, emptySimplicialComplex (Fin n), not_embeds_emptySimplicialComplex_of_nonempty hF, rfl⟩
  exact Nat.sSup_mem hS (bddAbove_extremalNumber_set n F)
theorem extremalNumber_congr_iso {W' : Type*} {F : SimplicialComplex W}
    {F' : SimplicialComplex W'} (hiso : F.IsIso F') (n : ℕ) :
    extremalNumber n F = extremalNumber n F' := by
  rcases hiso with ⟨e, rfl⟩; simp only [extremalNumber_def, embeds_mapEquiv_left_iff]

/-- The Turán extremal number `\mathrm{ex}(n, \mathcal{F})` of a family `\mathcal{F}`. -/
noncomputable def familyExtremalNumber (n : ℕ) {W : Type*}
    (ℱ : Set (SimplicialComplex W)) : ℕ :=
  sSup {m : ℕ | ∃ H : SimplicialComplex (Fin n), (∀ F ∈ ℱ, ¬ F.Embeds H) ∧ H.edgeCount = m}
lemma familyExtremalNumber_def (n : ℕ) (ℱ : Set (SimplicialComplex W)) : familyExtremalNumber n ℱ =
    sSup {m : ℕ | ∃ H : SimplicialComplex (Fin n), (∀ F ∈ ℱ, ¬ F.Embeds H) ∧ H.edgeCount = m} :=
  rfl
lemma bddAbove_familyExtremalNumber_set (n : ℕ) (ℱ : Set (SimplicialComplex W)) : BddAbove
    {m : ℕ | ∃ H : SimplicialComplex (Fin n), (∀ F ∈ ℱ, ¬ F.Embeds H) ∧ H.edgeCount = m} :=
  ⟨2 ^ n, fun _ ⟨H, _, h⟩ ↦ h ▸ by simpa using H.edgeCount_le_two_pow⟩
theorem edgeCount_le_familyExtremalNumber [Fintype V] [DecidableEq V]
    {ℱ : Set (SimplicialComplex W)} {H : SimplicialComplex V} (hfree : ∀ F ∈ ℱ, ¬ F.Embeds H) :
    H.edgeCount ≤ familyExtremalNumber (Fintype.card V) ℱ :=
  le_csSup (bddAbove_familyExtremalNumber_set (Fintype.card V) ℱ)
    ⟨H.mapEquiv (Fintype.equivFin V), fun F hF h ↦ hfree F hF (embeds_mapEquiv_right_iff.mp h),
      H.edgeCount_mapEquiv _⟩
theorem exists_not_embeds_edgeCount_eq_familyExtremalNumber {n : ℕ}
    {ℱ : Set (SimplicialComplex W)} (hℱ : ∀ F ∈ ℱ, F.faces.Nonempty) :
    ∃ H : SimplicialComplex (Fin n),
      (∀ F ∈ ℱ, ¬ F.Embeds H) ∧ H.edgeCount = familyExtremalNumber n ℱ := by
  have hS : {m : ℕ | ∃ H : SimplicialComplex (Fin n),
      (∀ F ∈ ℱ, ¬ F.Embeds H) ∧ H.edgeCount = m}.Nonempty :=
    ⟨0, emptySimplicialComplex (Fin n),
      fun F hF ↦ not_embeds_emptySimplicialComplex_of_nonempty (hℱ F hF), rfl⟩
  exact Nat.sSup_mem hS (bddAbove_familyExtremalNumber_set n ℱ)
lemma familyExtremalNumber_le_extremalNumber {n : ℕ} {ℱ : Set (SimplicialComplex W)}
    {F : SimplicialComplex W} (hF : F ∈ ℱ) : familyExtremalNumber n ℱ ≤ extremalNumber n F := by
  rw [familyExtremalNumber_def, extremalNumber_def]
  by_cases hne : {m : ℕ | ∃ H : SimplicialComplex (Fin n),
      (∀ F' ∈ ℱ, ¬ F'.Embeds H) ∧ H.edgeCount = m}.Nonempty
  · exact csSup_le hne fun _ ⟨H, hfree, hm⟩ ↦
      hm ▸ le_csSup (bddAbove_extremalNumber_set n F) ⟨H, hfree F hF, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty, Nat.bot_eq_zero]; exact Nat.zero_le _

/-! ### 5. Degrees, Neighborhoods, Induced Subcomplexes, Links, and Isolated Subcomplexes -/

/-- Subset `i`-uniform degree `d^{(i)}(S)`. -/
def uniformDegree [DecidableEq V] (H : SimplicialComplex V) (i : ℕ) (S : Finset V) : ℕ :=
  #(H.faces.filter (fun e ↦ S ⊆ e ∧ #e = i))
lemma uniformDegree_def [DecidableEq V] (H : SimplicialComplex V) (i : ℕ) (S : Finset V) :
    H.uniformDegree i S = #(H.faces.filter (fun e ↦ S ⊆ e ∧ #e = i)) := rfl
lemma uniformDegree_le_layerCount [DecidableEq V] (H : SimplicialComplex V) (i : ℕ)
    (S : Finset V) : H.uniformDegree i S ≤ H.layerCount i :=
  Finset.card_le_card fun _ he ↦ let ⟨hH, _, hc⟩ := Finset.mem_filter.mp he
    Finset.mem_filter.mpr ⟨hH, hc⟩
/-- Vertex `i`-uniform degree `d^{(i)}(v)`. -/
def vertUniformDegree [DecidableEq V] (H : SimplicialComplex V) (i : ℕ) (v : V) : ℕ :=
  #(H.faces.filter (fun e ↦ v ∈ e ∧ #e = i))
lemma vertUniformDegree_def [DecidableEq V] (H : SimplicialComplex V) (i : ℕ) (v : V) :
    H.vertUniformDegree i v = #(H.faces.filter (fun e ↦ v ∈ e ∧ #e = i)) := rfl
lemma vertUniformDegree_eq_layer_degree [DecidableEq V] (H : SimplicialComplex V) (i : ℕ)
    (v : V) : H.vertUniformDegree i v = (H.layer i).degree v := by
  rw [vertUniformDegree_def, TauCeti.UniformHypergraph.degree_def,
    TauCeti.UniformHypergraph.incEdges_def]
  congr 1; ext e; simp [and_comm, and_left_comm, and_assoc]
theorem sum_vertUniformDegree_eq_mul_layerCount [DecidableEq V] [Fintype V]
    (H : SimplicialComplex V) (i : ℕ) :
    ∑ v : V, H.vertUniformDegree i v = i * H.layerCount i := by
  simp_rw [H.vertUniformDegree_eq_layer_degree i]
  rw [TauCeti.UniformHypergraph.sum_degree_eq_mul_card_edges, card_layer_edges_eq_layerCount]

/-- Degree `d^{(\ge i)}(v)` counting faces containing `v` of size at least `i`. -/
def vertGeDegree [DecidableEq V] (H : SimplicialComplex V) (i : ℕ) (v : V) : ℕ :=
  #(H.faces.filter (fun e ↦ v ∈ e ∧ i ≤ #e))
lemma vertGeDegree_def [DecidableEq V] (H : SimplicialComplex V) (i : ℕ) (v : V) :
    H.vertGeDegree i v = #(H.faces.filter (fun e ↦ v ∈ e ∧ i ≤ #e)) := rfl
lemma vertGeDegree_eq_sum [DecidableEq V] [Fintype V] (H : SimplicialComplex V) (i : ℕ) (v : V) :
    H.vertGeDegree i v = ∑ j ∈ Finset.Icc i (Fintype.card V), H.vertUniformDegree j v := by
  rw [vertGeDegree_def]
  have hfib := Finset.sum_card_fiberwise_eq_card_filter
    (H.faces.filter (fun e ↦ v ∈ e ∧ i ≤ #e)) (Finset.Icc i (Fintype.card V)) Finset.card
  rw [Finset.filter_eq_self.mpr fun e he ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp he).2.2, Finset.card_le_univ e⟩] at hfib
  rw [← hfib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [vertUniformDegree_def]; congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
  exact ⟨fun ⟨⟨he, hv, _⟩, hc⟩ ↦ ⟨he, hv, hc⟩, fun ⟨he, hv, hc⟩ ↦ ⟨⟨he, hv, hc ▸ hj.1⟩, hc⟩⟩

/-- Vertex degree `d(v)` counting edges containing `v` except `{v}`. -/
def vertDegree [DecidableEq V] (H : SimplicialComplex V) (v : V) : ℕ :=
  #(H.faces.filter (fun e ↦ v ∈ e ∧ 2 ≤ #e))
lemma vertDegree_def [DecidableEq V] (H : SimplicialComplex V) (v : V) :
    H.vertDegree v = #(H.faces.filter (fun e ↦ v ∈ e ∧ 2 ≤ #e)) := rfl
lemma vertDegree_eq_sum [DecidableEq V] [Fintype V] (H : SimplicialComplex V) (v : V) :
    H.vertDegree v = ∑ i ∈ Finset.Icc 2 (Fintype.card V), H.vertUniformDegree i v :=
  H.vertGeDegree_eq_sum 2 v
lemma vertDegree_eq_add_of_forall_card_le_three [DecidableEq V] (H : SimplicialComplex V)
    (v : V) (h3 : ∀ e ∈ H.faces, #e ≤ 3) :
    H.vertDegree v = H.vertUniformDegree 2 v + H.vertUniformDegree 3 v := by
  rw [vertDegree_def, vertUniformDegree_def, vertUniformDegree_def,
    ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h2 h3 ↦ by omega)]
  congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_union]
  refine ⟨fun ⟨he, hv, h2⟩ ↦ ?_, fun h ↦ by rcases h with ⟨he, hv, hc⟩ | ⟨he, hv, hc⟩ <;>
    exact ⟨he, hv, by omega⟩⟩
  rcases (by have := h3 e he; omega : #e = 2 ∨ #e = 3) with hc | hc <;>
    [exact Or.inl ⟨he, hv, hc⟩; exact Or.inr ⟨he, hv, hc⟩]

/-- Maximum pair `i`-degree `\Delta^{(i)} = \max_{xy \in V^{(2)}} d^{(i)}(xy)`. -/
def maxPairDegree [DecidableEq V] [Fintype V] (H : SimplicialComplex V) (i : ℕ) : ℕ :=
  ((Finset.univ : Finset V).powersetCard 2).sup (H.uniformDegree i)
lemma uniformDegree_pair_le_maxPairDegree [DecidableEq V] [Fintype V] (H : SimplicialComplex V)
    (i : ℕ) {x y : V} (hxy : x ≠ y) : H.uniformDegree i {x, y} ≤ H.maxPairDegree i :=
  Finset.le_sup (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hxy⟩)
lemma exists_pair_uniformDegree_eq_maxPairDegree [DecidableEq V] [Fintype V]
    (H : SimplicialComplex V) (i : ℕ) (hcard : 2 ≤ Fintype.card V) :
    ∃ x y : V, x ≠ y ∧ H.uniformDegree i {x, y} = H.maxPairDegree i := by
  have hne : ((Finset.univ : Finset V).powersetCard 2).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ]; exact Nat.choose_pos hcard
  rcases Finset.exists_mem_eq_sup _ hne (H.uniformDegree i) with ⟨p, hp, hsup⟩
  rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2 with ⟨x, y, hxy, rfl⟩
  exact ⟨x, y, hxy, hsup.symm⟩

/-- Neighborhood `N(S)` of a vertex subset `S`. -/
def setNeighbors [DecidableEq V] [Fintype V] (H : SimplicialComplex V) (S : Finset V) :
    Finset V := Finset.univ.filter (fun w ↦ w ∉ S ∧ ∃ e ∈ H.faces, S ⊆ e ∧ w ∈ e)
@[simp, grind =] lemma mem_setNeighbors_iff [DecidableEq V] [Fintype V] {H : SimplicialComplex V}
    {S : Finset V} {w : V} :
    w ∈ H.setNeighbors S ↔ w ∉ S ∧ ∃ e ∈ H.faces, S ⊆ e ∧ w ∈ e := by simp [setNeighbors]
/-- Neighborhood `N(v)` of a vertex `v`. -/
def vertNeighbors [DecidableEq V] [Fintype V] (H : SimplicialComplex V) (v : V) : Finset V :=
  H.setNeighbors {v}
@[simp, grind =] lemma mem_vertNeighbors_iff [DecidableEq V] [Fintype V] {H : SimplicialComplex V}
    {v w : V} : w ∈ H.vertNeighbors v ↔ w ≠ v ∧ ({v, w} : Finset V) ∈ H.faces := by
  rw [vertNeighbors, mem_setNeighbors_iff, Finset.mem_singleton]
  exact ⟨fun ⟨hwv, e, he, hve, hwe⟩ ↦ ⟨hwv, H.subset_mem (Finset.insert_subset_iff.mpr
    ⟨Finset.singleton_subset_iff.mp hve, Finset.singleton_subset_iff.mpr hwe⟩) he⟩,
    fun ⟨hwv, hvw⟩ ↦ ⟨hwv, {v, w}, hvw, Finset.singleton_subset_iff.mpr (by simp), by simp⟩⟩
lemma card_vertNeighbors_eq_vertUniformDegree [DecidableEq V] [Fintype V]
    (H : SimplicialComplex V) (v : V) : #(H.vertNeighbors v) = H.vertUniformDegree 2 v := by
  rw [vertUniformDegree_def]; refine Finset.card_bij (fun w _ ↦ ({v, w} : Finset V)) ?_ ?_ ?_
  · intro w hw; rcases mem_vertNeighbors_iff.mp hw with ⟨hwv, hvw⟩
    exact Finset.mem_filter.mpr ⟨hvw, by simp, Finset.card_pair hwv.symm⟩
  · intro w₁ hw₁ w₂ _ hEq
    rcases Finset.mem_insert.mp (hEq ▸ by simp : w₁ ∈ ({v, w₂} : Finset V)) with rfl | hw
    · exact absurd rfl (mem_vertNeighbors_iff.mp hw₁).1
    · exact Finset.mem_singleton.mp hw
  · intro e he; rcases Finset.mem_filter.mp he with ⟨heH, hv, hcard⟩
    rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, rfl⟩
    rcases Finset.mem_insert.mp hv with rfl | hvb
    · exact ⟨b, mem_vertNeighbors_iff.mpr ⟨hab.symm, heH⟩, rfl⟩
    · obtain rfl : v = b := Finset.mem_singleton.mp hvb
      exact ⟨a, mem_vertNeighbors_iff.mpr ⟨hab, by rwa [Finset.pair_comm]⟩, Finset.pair_comm v a⟩

private lemma subtype_map_subset [DecidableEq V] {S : Finset V} (b : Finset {x : V // x ∈ S}) :
    (b.map (Function.Embedding.subtype _)).subtype (· ∈ S) = b := by
  ext ⟨x, hx⟩; simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coe_subtype]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ (show y = ⟨x, hx⟩ from Subtype.ext hyx) ▸ hy, fun h ↦ ⟨⟨x, hx⟩, h, rfl⟩⟩

/-- The induced subcomplex `H[S]`. -/
def induce [DecidableEq V] (H : SimplicialComplex V) (S : Finset V) :
    SimplicialComplex {x : V // x ∈ S} where
  faces := (H.faces.filter (· ⊆ S)).image (Finset.subtype (· ∈ S))
  isLowerSet _ b hba ha := by
    rw [Finset.mem_coe, Finset.mem_image] at ha ⊢; rcases ha with ⟨e, he, rfl⟩
    refine ⟨b.map (Function.Embedding.subtype _), Finset.mem_filter.mpr
      ⟨H.subset_mem ?_ (Finset.mem_filter.mp he).1,
        fun _ hx ↦ let ⟨y, _, hy⟩ := Finset.mem_map.mp hx; hy ▸ y.2⟩, subtype_map_subset b⟩
    exact fun _ hx ↦ let ⟨_, hy, h⟩ := Finset.mem_map.mp hx; h ▸ Finset.mem_subtype.mp (hba hy)
@[simp, grind =] lemma mem_induce_faces_iff [DecidableEq V] {H : SimplicialComplex V}
    {S : Finset V} {e : Finset {x : V // x ∈ S}} :
    e ∈ (H.induce S).faces ↔ e.map (Function.Embedding.subtype _) ∈ H.faces := by
  simp only [induce, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨_, ⟨hfH, hfS⟩, h⟩ ↦ h ▸ (Finset.subtype_map_of_mem fun _ hx ↦ hfS hx).symm ▸ hfH,
    fun he ↦ ⟨e.map (Function.Embedding.subtype _),
      ⟨he, fun _ hx ↦ let ⟨y, _, hy⟩ := Finset.mem_map.mp hx; hy ▸ y.2⟩, subtype_map_subset e⟩⟩
lemma edgeCount_induce_eq [DecidableEq V] (H : SimplicialComplex V) (S : Finset V) :
    (H.induce S).edgeCount = #(H.faces.filter (· ⊆ S)) := by
  rw [edgeCount_def]; refine Finset.card_bij (fun e _ ↦ e.map (Function.Embedding.subtype _))
    (fun _ he ↦ Finset.mem_filter.mpr ⟨mem_induce_faces_iff.mp he,
      fun _ hx ↦ let ⟨y, _, hy⟩ := Finset.mem_map.mp hx; hy ▸ y.2⟩)
    (fun _ _ _ _ h ↦ (Finset.mapEmbedding (Function.Embedding.subtype _)).injective h) ?_
  intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfH, hfS⟩
  have hm := Finset.subtype_map_of_mem fun _ hx ↦ hfS hx
  exact ⟨f.subtype (· ∈ S), mem_induce_faces_iff.mpr (hm.symm ▸ hfH), hm⟩

/-- Vertex deletion `H - S`. -/
def deleteVerts [DecidableEq V] [Fintype V] (H : SimplicialComplex V) (S : Finset V) :
    SimplicialComplex {x : V // x ∈ Finset.univ \ S} := H.induce (Finset.univ \ S)
/-- Single-vertex deletion `H - v`. -/
def deleteVert [DecidableEq V] [Fintype V] (H : SimplicialComplex V) (v : V) :
    SimplicialComplex {x : V // x ∈ Finset.univ.erase v} := H.induce (Finset.univ.erase v)
@[simp, grind =] lemma mem_deleteVert_faces_iff [DecidableEq V] [Fintype V]
    {H : SimplicialComplex V} {v : V} {e : Finset {x : V // x ∈ Finset.univ.erase v}} :
    e ∈ (H.deleteVert v).faces ↔ e.map (Function.Embedding.subtype _) ∈ H.faces :=
  mem_induce_faces_iff
lemma edgeCount_deleteVert_eq [DecidableEq V] [Fintype V] (H : SimplicialComplex V) (v : V) :
    (H.deleteVert v).edgeCount = #(H.faces.filter (v ∉ ·)) := by
  rw [deleteVert, edgeCount_induce_eq]; congr 1; ext e; simp [Finset.subset_iff]

theorem edgeCount_deleteVert_add_vertDegree_add_ite [DecidableEq V] [Fintype V]
    (H : SimplicialComplex V) (v : V) :
    (H.deleteVert v).edgeCount + H.vertDegree v + (if ({v} : Finset V) ∈ H.faces then 1 else 0) =
      H.edgeCount := by
  rw [edgeCount_deleteVert_eq, vertDegree_def, edgeCount_def]
  have hpart := Finset.card_filter_add_card_filter_not (s := H.faces) (p := (v ∉ ·))
  simp only [not_not] at hpart
  have hsplit : H.faces.filter (v ∈ ·) =
      H.faces.filter (fun e ↦ v ∈ e ∧ 2 ≤ #e) ∪ H.faces.filter (· = ({v} : Finset V)) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨he, hv⟩ ↦ ?_, fun h ↦ by rcases h with ⟨he, hv, _⟩ | ⟨he, rfl⟩ <;>
      exact ⟨he, by simp_all⟩⟩
    rcases (by have := Finset.card_pos.mpr ⟨v, hv⟩; omega : #e = 1 ∨ 2 ≤ #e) with h1 | h2
    · rcases Finset.card_eq_one.mp h1 with ⟨_, rfl⟩
      exact Or.inr ⟨he, by rw [Finset.mem_singleton.mp hv]⟩
    · exact Or.inl ⟨he, hv, h2⟩
  have hdisj : Disjoint (H.faces.filter (fun e ↦ v ∈ e ∧ 2 ≤ #e))
      (H.faces.filter (· = ({v} : Finset V))) :=
    Finset.disjoint_filter.mpr fun _ _ ⟨_, h2⟩ heq ↦ by simp [heq] at h2
  rw [← hpart, hsplit, Finset.card_union_of_disjoint hdisj, Finset.filter_eq']
  split_ifs <;> simp; omega
theorem edgeCount_le_deleteVert_add_vertDegree_add_one [DecidableEq V] [Fintype V]
    (H : SimplicialComplex V) (v : V) :
    H.edgeCount ≤ (H.deleteVert v).edgeCount + H.vertDegree v + 1 := by
  have hid := H.edgeCount_deleteVert_add_vertDegree_add_ite v; split_ifs at hid <;> omega
lemma Embeds.of_induce [DecidableEq V] {W : Type*} {F : SimplicialComplex W}
    {H : SimplicialComplex V} {S : Finset V} (h : F.Embeds (H.induce S)) : F.Embeds H := by
  rcases h with ⟨f, hi, hm⟩
  refine ⟨Subtype.val ∘ f, Subtype.val_injective.comp hi, fun e he ↦ ?_⟩
  rw [show e.image (Subtype.val ∘ f) = (e.image f).map (Function.Embedding.subtype _) by
    rw [Finset.map_eq_image, Finset.image_image]; rfl]
  exact mem_induce_faces_iff.mp (hm e he)

private lemma insert_subtype_erase_eq [DecidableEq V] {v : V} {f : Finset V} (hvf : v ∈ f) :
    insert v (((f.erase v).subtype (· ≠ v)).map (Function.Embedding.subtype _)) = f := by
  ext x; simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_subtype, Finset.mem_erase,
    Function.Embedding.coe_subtype, Subtype.exists]
  refine ⟨fun h ↦ by rcases h with rfl | ⟨_, _, ⟨_, hy⟩, rfl⟩ <;> assumption, fun hxf ↦ ?_⟩
  by_cases hxv : x = v <;> [exact Or.inl hxv; exact Or.inr ⟨x, hxv, ⟨hxv, hxf⟩, rfl⟩]
private lemma subtype_ne_insert_map [DecidableEq V] (v : V) (b : Finset {w : V // w ≠ v}) :
    ((insert v (b.map (Function.Embedding.subtype _))).erase v).subtype (· ≠ v) = b := by
  ext ⟨x, hx⟩; simp only [Finset.mem_subtype, Finset.mem_erase, Finset.mem_insert,
    Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists]
  refine ⟨fun ⟨hxv, h⟩ ↦ ?_, fun h ↦ ⟨hx, Or.inr ⟨x, hx, h, rfl⟩⟩⟩
  rcases h with rfl | ⟨_, _, hyb, rfl⟩ <;> [exact absurd rfl hxv; exact hyb]
private lemma notMem_map_subtype_ne (v : V) (e : Finset {w : V // w ≠ v}) :
    v ∉ e.map (Function.Embedding.subtype _) := fun hv ↦
  let ⟨x, _, hxv⟩ := Finset.mem_map.mp hv; x.2 hxv

/-- The link `L_v` of a vertex `v` in `H`, on `{w : V // w ≠ v}`. -/
def link [DecidableEq V] (H : SimplicialComplex V) (v : V) :
    SimplicialComplex {w : V // w ≠ v} where
  faces := (H.faces.filter (v ∈ ·)).image (fun e ↦ (e.erase v).subtype (· ≠ v))
  isLowerSet _ b hba ha := by
    rw [Finset.mem_coe, Finset.mem_image] at ha ⊢; rcases ha with ⟨e, he, rfl⟩
    rcases Finset.mem_filter.mp he with ⟨heH, hve⟩
    refine ⟨insert v (b.map (Function.Embedding.subtype _)),
      Finset.mem_filter.mpr ⟨H.subset_mem ?_ heH, by simp⟩, subtype_ne_insert_map v b⟩
    exact fun _ hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hve) fun hx ↦
      let ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx; hyx ▸
        Finset.mem_of_mem_erase (Finset.mem_subtype.mp (hba hy))
@[simp, grind =] lemma mem_link_faces_iff [DecidableEq V] {H : SimplicialComplex V} {v : V}
    {e : Finset {w : V // w ≠ v}} :
    e ∈ (H.link v).faces ↔ insert v (e.map (Function.Embedding.subtype _)) ∈ H.faces := by
  simp only [link, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨_, ⟨hfH, hvf⟩, heq⟩ ↦ heq ▸ (insert_subtype_erase_eq hvf).symm ▸ hfH,
    fun he ↦ ⟨insert v (e.map (Function.Embedding.subtype _)), ⟨he, by simp⟩,
      subtype_ne_insert_map v e⟩⟩
theorem layerCount_link_eq_vertUniformDegree [DecidableEq V] (H : SimplicialComplex V) (v : V)
    (k : ℕ) : (H.link v).layerCount k = H.vertUniformDegree (k + 1) v := by
  rw [layerCount_def, vertUniformDegree_def]
  refine Finset.card_bij (fun e _ ↦ insert v (e.map (Function.Embedding.subtype _)))
    (fun e he ↦ let ⟨heL, hcard⟩ := Finset.mem_filter.mp he
      Finset.mem_filter.mpr ⟨mem_link_faces_iff.mp heL, by simp,
        by rw [Finset.card_insert_of_notMem (notMem_map_subtype_ne v e), Finset.card_map, hcard]⟩)
    (fun e₁ _ e₂ _ hEq ↦ (Finset.mapEmbedding (Function.Embedding.subtype _)).injective (by
      simpa [Finset.erase_insert (notMem_map_subtype_ne v e₁),
        Finset.erase_insert (notMem_map_subtype_ne v e₂)] using congrArg (Finset.erase · v) hEq)) ?_
  intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfH, hvf, hcard⟩
  let e := (f.erase v).subtype (· ≠ v); have heq := insert_subtype_erase_eq hvf
  have hc := congrArg Finset.card heq
  rw [Finset.card_insert_of_notMem (notMem_map_subtype_ne v e), Finset.card_map, hcard] at hc
  exact ⟨e, Finset.mem_filter.mpr ⟨mem_link_faces_iff.mpr (heq.symm ▸ hfH), by omega⟩, heq⟩
@[simp, grind =] lemma layerCount_link_two_eq [DecidableEq V] (H : SimplicialComplex V) (v : V) :
    (H.link v).layerCount 2 = H.vertUniformDegree 3 v := H.layerCount_link_eq_vertUniformDegree v 2

/-- The `1`-skeleton simple graph of `H`. -/
def skeletonGraph [DecidableEq V] (H : SimplicialComplex V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ({x, y} : Finset V) ∈ H.faces
  symm.symm _ _ h := ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
instance instDecidableRelSkeletonGraphAdj [DecidableEq V] (H : SimplicialComplex V) :
    DecidableRel H.skeletonGraph.Adj := fun _ _ ↦ instDecidableAnd
@[simp, grind =] lemma skeletonGraph_adj [DecidableEq V] {H : SimplicialComplex V} {x y : V} :
    H.skeletonGraph.Adj x y ↔ x ≠ y ∧ ({x, y} : Finset V) ∈ H.faces := Iff.rfl
/-- The `2`-uniform link graph of a vertex `v` in `H`. -/
def linkGraph [DecidableEq V] (H : SimplicialComplex V) (v : V) :
    SimpleGraph {w : V // w ≠ v} := (H.link v).skeletonGraph
instance instDecidableRelLinkGraphAdj [DecidableEq V] (H : SimplicialComplex V) (v : V) :
    DecidableRel (H.linkGraph v).Adj := fun _ _ ↦ instDecidableRelSkeletonGraphAdj (H.link v) _ _
@[simp, grind =] lemma linkGraph_adj [DecidableEq V] {H : SimplicialComplex V} {v : V}
    {x y : {w : V // w ≠ v}} :
    (H.linkGraph v).Adj x y ↔ x ≠ y ∧ ({v, x.1, y.1} : Finset V) ∈ H.faces := by
  rw [linkGraph, skeletonGraph_adj, mem_link_faces_iff,
    show insert v (({x, y} : Finset {w : V // w ≠ v}).map (Function.Embedding.subtype _)) =
      ({v, x.1, y.1} : Finset V) by ext z; simp [Finset.mem_insert]]
theorem card_skeletonGraph_edgeFinset [DecidableEq V] [Fintype V] (H : SimplicialComplex V) :
    #H.skeletonGraph.edgeFinset = H.layerCount 2 := by
  rw [← card_layer_edges_eq_layerCount]; refine Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_
  · intro e he; have hc := SimpleGraph.card_toFinset_mem_edgeFinset (G := H.skeletonGraph) ⟨e, he⟩
    induction e using Sym2.ind with | _ x y =>
    rw [show s(x, y).toFinset = {x, y} by ext z; simp] at hc ⊢
    exact mem_layer_edges_iff.mpr ⟨(SimpleGraph.mem_edgeFinset.mp he).2, hc⟩
  · intro e₁ he₁ e₂ _ hEq
    induction e₁ using Sym2.ind with | _ a b => induction e₂ using Sym2.ind with | _ c d =>
    have h1 : a ≠ b := H.skeletonGraph.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he₁)
    have hset : ({a, b} : Finset V) = {c, d} := by
      simpa [show s(a, b).toFinset = {a, b} by ext z; simp,
        show s(c, d).toFinset = {c, d} by ext z; simp] using hEq
    have ham : a ∈ ({c, d} : Finset V) := hset ▸ by simp
    have hbm : b ∈ ({c, d} : Finset V) := hset ▸ by simp
    rcases Finset.mem_insert.mp ham with rfl | ha' <;>
      rcases Finset.mem_insert.mp hbm with rfl | hb'
    · exact absurd rfl h1
    · rw [Finset.mem_singleton.mp hb']
    · rw [Finset.mem_singleton.mp ha', Sym2.eq_swap]
    · exact absurd ((Finset.mem_singleton.mp ha').trans (Finset.mem_singleton.mp hb').symm) h1
  · intro f hf; rcases mem_layer_edges_iff.mp hf with ⟨hfH, hcard⟩
    rcases Finset.card_eq_two.mp hcard with ⟨x, y, hxy, rfl⟩
    exact ⟨s(x, y), SimpleGraph.mem_edgeFinset.mpr ⟨hxy, hfH⟩, by ext z; simp⟩
lemma card_linkGraph_edgeFinset [DecidableEq V] [Fintype V] (H : SimplicialComplex V) (v : V) :
    #(H.linkGraph v).edgeFinset = H.vertUniformDegree 3 v := by
  change #((H.link v).skeletonGraph).edgeFinset = _
  rw [card_skeletonGraph_edgeFinset, layerCount_link_two_eq]

/-- `S` induces an isolated subcomplex in `F`. -/
def IsIsolatedSubcomplex (F : SimplicialComplex V) (S : Finset V) : Prop :=
  ∀ e ∈ F.faces, (∃ x ∈ S, x ∈ e) → (∃ y ∉ S, y ∈ e) → False
/-- `{w, x}` is an isolated `2`-edge in `H.link v`. -/
def IsIsolatedTwoEdge [DecidableEq V] (H : SimplicialComplex V) (v : V)
    (w x : {u : V // u ≠ v}) : Prop :=
  w ≠ x ∧ ({w, x} : Finset {u : V // u ≠ v}) ∈ (H.link v).faces ∧
    (H.link v).IsIsolatedSubcomplex {w, x}
lemma isIsolatedTwoEdge_iff_linkGraph [DecidableEq V] {H : SimplicialComplex V} {v : V}
    {w x : {u : V // u ≠ v}} :
    H.IsIsolatedTwoEdge v w x ↔ (H.linkGraph v).Adj w x ∧
      (∀ z, (H.linkGraph v).Adj w z → z = x) ∧ (∀ z, (H.linkGraph v).Adj x z → z = w) := by
  refine ⟨fun ⟨hwx, hm, hiso⟩ ↦ ⟨skeletonGraph_adj.mpr ⟨hwx, hm⟩, fun z hz ↦ ?_, fun z hz ↦ ?_⟩,
    fun ⟨hadj, hw, hx⟩ ↦ ?_⟩
  · rw [linkGraph, skeletonGraph_adj] at hz; by_contra hzx
    exact hiso {w, z} hz.2 ⟨w, by simp, by simp⟩ ⟨z, by simp [hz.1.symm, hzx], by simp⟩
  · rw [linkGraph, skeletonGraph_adj] at hz; by_contra hzw
    exact hiso {x, z} hz.2 ⟨x, by simp, by simp⟩ ⟨z, by simp [hzw, hz.1.symm], by simp⟩
  · rw [linkGraph, skeletonGraph_adj] at hadj
    refine ⟨hadj.1, hadj.2, fun e he ⟨a, haS, hae⟩ ⟨b, hbS, hbe⟩ ↦ ?_⟩
    have hab : (H.linkGraph v).Adj a b := skeletonGraph_adj.mpr ⟨fun h ↦ hbS (h ▸ haS),
      (H.link v).subset_mem (Finset.insert_subset_iff.mpr
        ⟨hae, Finset.singleton_subset_iff.mpr hbe⟩) he⟩
    rcases Finset.mem_insert.mp haS with rfl | ha'
    · exact hbS ((hw b hab) ▸ by simp)
    · exact hbS ((hx b (Finset.mem_singleton.mp ha' ▸ hab)) ▸ by simp)

end SimplicialComplex

/-! ### 6. Frankl's Complete-Simplex Formula and Observation 1.1 -/

variable {V : Type*}

/-- Simplicial complex on `V` containing all faces of size `< k` and the `k`-edges of `G`. -/
def addLowerLayers [DecidableEq V] [Fintype V] {k : ℕ}
    (G : TauCeti.UniformHypergraph k V) : SimplicialComplex V where
  faces := Finset.univ.filter (fun e : Finset V ↦ #e < k) ∪ G.edges
  isLowerSet a b hba ha := by
    rw [Finset.mem_coe, Finset.mem_union] at ha ⊢; rcases ha with ha | ha
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.card_le_card hba).trans_lt (Finset.mem_filter.mp ha).2⟩)
    · have hca := G.edge_card a ha; by_cases hlt : #b < k
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      · exact Or.inr (by rwa [Finset.eq_of_subset_of_card_le hba (by omega)])
lemma layer_addLowerLayers [DecidableEq V] [Fintype V] {k : ℕ}
    (G : TauCeti.UniformHypergraph k V) : (addLowerLayers G).layer k = G := by
  ext e; rw [SimplicialComplex.mem_layer_edges_iff]
  simp only [addLowerLayers, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨h, hc⟩ ↦ h.elim (fun hlt ↦ absurd hc (by omega)) id,
    fun heG ↦ ⟨Or.inr heG, G.edge_card e heG⟩⟩
private lemma card_filter_card_lt (V : Type*) [Fintype V] (k : ℕ) :
    #(Finset.univ.filter (fun e : Finset V ↦ #e < k)) =
      ∑ i ∈ Finset.range k, (Fintype.card V).choose i := by
  classical
  have hfib := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Finset V)) (Finset.range k) Finset.card
  simp only [Finset.mem_range] at hfib; rw [← hfib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (Finset.univ : Finset (Finset V)).filter (fun e ↦ #e = i) =
    (Finset.univ : Finset V).powersetCard i by ext e; simp,
    Finset.card_powersetCard, Finset.card_univ]
lemma edgeCount_addLowerLayers [DecidableEq V] [Fintype V] {k : ℕ}
    (G : TauCeti.UniformHypergraph k V) : (addLowerLayers G).edgeCount =
      #G.edges + ∑ i ∈ Finset.range k, (Fintype.card V).choose i := by
  rw [SimplicialComplex.edgeCount_def, addLowerLayers]
  have hdisj : Disjoint (Finset.univ.filter (fun e : Finset V ↦ #e < k)) G.edges :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := G.edge_card e h2; omega
  rw [Finset.card_union_of_disjoint hdisj, card_filter_card_lt, add_comm]

/-- Frankl's complete-simplex formula:
`\mathrm{ex}(n, K_{[s]}) = \sum_{i = 0}^{s - 1} \binom{n}{i}`. -/
theorem extremalNumber_completeSimplex (n s : ℕ) :
    SimplicialComplex.extremalNumber n (SimplicialComplex.completeSimplex (Fin s)) =
      ∑ i ∈ Finset.range s, n.choose i := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [Finset.range_zero, Finset.sum_empty, SimplicialComplex.extremalNumber_def]
    refine le_antisymm (csSup_le ⟨0, SimplicialComplex.emptySimplicialComplex (Fin n),
      SimplicialComplex.not_embeds_emptySimplicialComplex_of_nonempty ⟨∅, Finset.mem_univ _⟩,
      rfl⟩ fun m ⟨H, hfree, hm⟩ ↦ ?_) (Nat.zero_le _)
    by_contra hpos
    have hneH : H.faces.Nonempty := Finset.card_pos.mp
      (Nat.pos_of_ne_zero (by rw [← hm, SimplicialComplex.edgeCount_def] at hpos; omega))
    refine hfree ⟨Fin.elim0, fun a _ _ ↦ a.elim0, fun e _ ↦ ?_⟩
    have he0 : e = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x
    rw [he0, Finset.image_empty]; exact (H.empty_mem_iff_nonempty).mpr hneH
  · let H₀ := addLowerLayers (TauCeti.UniformHypergraph.empty s (Fin n))
    have hH₀_free : ¬ (SimplicialComplex.completeSimplex (Fin s)).Embeds H₀ := by
      rintro ⟨f, hfinj, hfmem⟩
      have himg' : Finset.univ.image f ∈
          Finset.univ.filter (fun e : Finset (Fin n) ↦ #e < s) := by
        simpa [H₀, addLowerLayers] using hfmem Finset.univ (Finset.mem_univ _)
      have hcard := (Finset.mem_filter.mp himg').2
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    have hH₀_cnt : H₀.edgeCount = ∑ i ∈ Finset.range s, n.choose i := by
      simp [H₀, edgeCount_addLowerLayers]
    refine le_antisymm ?_ (hH₀_cnt ▸ by
      simpa using SimplicialComplex.edgeCount_le_extremalNumber hH₀_free)
    rw [SimplicialComplex.extremalNumber_def]
    refine csSup_le ⟨H₀.edgeCount, H₀, hH₀_free, rfl⟩ ?_; rintro m ⟨H, hfree, rfl⟩
    rw [← hH₀_cnt]; refine Finset.card_le_card fun e he ↦ ?_; by_contra hnot
    have hlt : ¬ #e < s :=
      fun h ↦ hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    obtain ⟨e', he'sub, he'card⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_lt hlt)
    let eqv : Fin s ≃ e' := (Fintype.equivFinOfCardEq (by simp [he'card])).symm
    refine hfree ⟨Subtype.val ∘ eqv, Subtype.val_injective.comp eqv.injective, fun A _ ↦ ?_⟩
    exact H.subset_mem (fun x hx ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hx; hi ▸ (eqv i).2)
      (H.subset_mem he'sub he)

/-- General lower bound for a complex with nonempty `k`-layer. -/
theorem observation_lowerBound_of_layer_nonempty {W : Type*} {F : SimplicialComplex W}
    {k : ℕ} (hk : (F.layer k).edges.Nonempty) (n : ℕ) :
    TauCeti.UniformHypergraph.extremalNumber k n (F.layer k) +
        ∑ i ∈ Finset.range k, n.choose i ≤ SimplicialComplex.extremalNumber n F := by
  rcases TauCeti.UniformHypergraph.exists_not_embeds_card_edges_eq_extremalNumber
    ⟨TauCeti.UniformHypergraph.empty k (Fin n),
      TauCeti.UniformHypergraph.not_embeds_empty_of_edges_nonempty hk⟩ with ⟨G, hGfree, hGcard⟩
  have hHfree : ¬ F.Embeds (addLowerLayers G) := fun h ↦ by
    have hl := h.layer k; rw [layer_addLowerLayers] at hl; exact hGfree hl
  simpa [edgeCount_addLowerLayers, hGcard] using
    SimplicialComplex.edgeCount_le_extremalNumber hHfree
/-- Dimensional `HasDim` form of the general lower bound. -/
theorem observation_lowerBound_of_hasDim {W : Type*} {F : SimplicialComplex W} {k : ℕ}
    (hk : 1 ≤ k) (hdim : F.HasDim (k - 1)) (n : ℕ) :
    TauCeti.UniformHypergraph.extremalNumber k n (F.layer k) +
        ∑ i ∈ Finset.range k, n.choose i ≤ SimplicialComplex.extremalNumber n F :=
  observation_lowerBound_of_layer_nonempty
    (by simpa [SimplicialComplex.layer, Nat.sub_add_cancel hk] using hdim.1) n
/-- General lower bound for a `(k - 1)`-dimensional simplicial complex. -/
theorem observation_lowerBound {W : Type*} {F : SimplicialComplex W} {k : ℕ}
    (hdim : F.dim = (k : ℤ) - 1) (n : ℕ) :
    TauCeti.UniformHypergraph.extremalNumber k n (F.layer k) +
        ∑ i ∈ Finset.range k, n.choose i ≤ SimplicialComplex.extremalNumber n F := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · by_cases hneF : F.faces.Nonempty
    · exact observation_lowerBound_of_layer_nonempty
        ⟨∅, SimplicialComplex.mem_layer_edges_iff.mpr
          ⟨F.empty_mem_iff_nonempty.mpr hneF, Finset.card_empty⟩⟩ n
    · rw [Finset.range_zero, Finset.sum_empty, add_zero]
      have hfaces0 : F.faces = ∅ := Finset.not_nonempty_iff_eq_empty.mp hneF
      by_cases hinj : ∃ f : W → Fin n, Function.Injective f
      · rcases hinj with ⟨f, hfinj⟩
        have hall : ∀ G : TauCeti.UniformHypergraph 0 (Fin n), (F.layer 0).Embeds G := fun G ↦
          TauCeti.UniformHypergraph.embeds_iff.mpr ⟨f, TauCeti.UniformHypergraph.isEmbed_iff.mpr
            ⟨hfinj, TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦
              absurd (hfaces0 ▸ (SimplicialComplex.mem_layer_edges_iff.mp he).1)
                (Finset.notMem_empty _)⟩⟩
        have hemp : {m : ℕ | ∃ G : TauCeti.UniformHypergraph 0 (Fin n),
            ¬ (F.layer 0).Embeds G ∧ #G.edges = m} = ∅ := by
          ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
            not_and]
          exact fun G hG _ ↦ hG (hall G)
        rw [TauCeti.UniformHypergraph.extremalNumber_def, hemp, csSup_empty, Nat.bot_eq_zero]
        exact Nat.zero_le _
      · have hHfree : ¬ F.Embeds (SimplicialComplex.completeSimplex (Fin n)) :=
          fun ⟨f, hfinj, _⟩ ↦ hinj ⟨f, hfinj⟩
        have hex_ge : 1 ≤ SimplicialComplex.extremalNumber n F :=
          (Nat.one_le_pow n 2 (by decide)).trans
            (by simpa [SimplicialComplex.completeSimplex, SimplicialComplex.edgeCount_def,
              Fintype.card_finset] using SimplicialComplex.edgeCount_le_extremalNumber hHfree)
        have hex_le : TauCeti.UniformHypergraph.extremalNumber 0 n (F.layer 0) ≤ 1 := by
          rw [TauCeti.UniformHypergraph.extremalNumber_def]
          by_cases hne : {m : ℕ | ∃ G : TauCeti.UniformHypergraph 0 (Fin n),
              ¬ (F.layer 0).Embeds G ∧ #G.edges = m}.Nonempty
          · exact csSup_le hne fun _ ⟨G, _, hm⟩ ↦ hm ▸ (by simpa using G.card_edges_le)
          · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty, Nat.bot_eq_zero]; decide
        exact hex_le.trans hex_ge
  · exact observation_lowerBound_of_hasDim hk
      ((SimplicialComplex.hasDim_sub_one_iff_dim_eq hk).mpr hdim) n

/-! ### 7. Named Complexes, Hypergraphs, and Generalized Turán Counts -/

private lemma ofGenerators_isEmbed_of_forall {W V : Type*} [DecidableEq W] [DecidableEq V]
    {G : Finset (Finset W)} {H : SimplicialComplex V} {f : W → V}
    (hinj : Function.Injective f) (hG : ∀ g ∈ G, g.image f ∈ H.faces) :
    (SimplicialComplex.ofGenerators G).IsEmbed H f :=
  ⟨hinj, fun _ he ↦ let ⟨g, hg, hsub⟩ := SimplicialComplex.mem_ofGenerators_iff.mp he
    H.subset_mem (Finset.image_subset_image hsub) (hG g hg)⟩
private lemma ofGenerators_mem_image {W V : Type*} [DecidableEq W] [DecidableEq V]
    {G : Finset (Finset W)} {H : SimplicialComplex V} {f : W → V}
    (hf : ∀ e ∈ (SimplicialComplex.ofGenerators G).faces, e.image f ∈ H.faces)
    {g : Finset W} (hg : g ∈ G) : g.image f ∈ H.faces :=
  hf g (SimplicialComplex.mem_ofGenerators_of_mem hg)

/-- The bowtie simplicial complex `B = (\{v_1,\dots,v_5\}, \{v_3v_4, v_1v_2v_3, v_1v_4v_5\})`. -/
def bowtieComplex : SimplicialComplex (Fin 5) :=
  SimplicialComplex.ofGenerators {{2, 3}, {0, 1, 2}, {0, 3, 4}}
lemma embeds_bowtieComplex_iff {V : Type*} [DecidableEq V] (H : SimplicialComplex V) :
    bowtieComplex.Embeds H ↔ ∃ f : Fin 5 → V, Function.Injective f ∧
      ({f 2, f 3} : Finset V) ∈ H.faces ∧ ({f 0, f 1, f 2} : Finset V) ∈ H.faces ∧
      ({f 0, f 3, f 4} : Finset V) ∈ H.faces :=
  ⟨fun ⟨f, hi, hm⟩ ↦ ⟨f, hi,
    by simpa using ofGenerators_mem_image hm (g := {2, 3}) (by simp),
    by simpa [Finset.image_insert] using ofGenerators_mem_image hm (g := {0, 1, 2}) (by simp),
    by simpa [Finset.image_insert] using ofGenerators_mem_image hm (g := {0, 3, 4}) (by simp)⟩,
  fun ⟨f, hi, h23, h012, h034⟩ ↦ ⟨f, ofGenerators_isEmbed_of_forall hi fun g hg ↦ by
    rcases (by simpa using hg : g = {2, 3} ∨ g = {0, 1, 2} ∨ g = {0, 3, 4}) with
      rfl | rfl | rfl <;> simpa [Finset.image_insert]⟩⟩
lemma embeds_bowtieComplex_of_mem {V : Type*} [DecidableEq V] {H : SimplicialComplex V}
    {v₁ v₂ v₃ v₄ v₅ : V} (hnodup : [v₁, v₂, v₃, v₄, v₅].Nodup)
    (h34 : ({v₃, v₄} : Finset V) ∈ H.faces) (h123 : ({v₁, v₂, v₃} : Finset V) ∈ H.faces)
    (h145 : ({v₁, v₄, v₅} : Finset V) ∈ H.faces) : bowtieComplex.Embeds H :=
  (embeds_bowtieComplex_iff H).mpr ⟨![v₁, v₂, v₃, v₄, v₅], fun i j hij ↦ by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at hnodup; fin_cases i <;> fin_cases j <;> simp_all, h34, h123, h145⟩

/-- The matched-triples complex `(\{v_1,\dots,v_6\}, \{v_1v_2v_3, v_4v_5v_6, v_1v_4\})`. -/
def matchedTriplesComplex : SimplicialComplex (Fin 6) :=
  SimplicialComplex.ofGenerators {{0, 1, 2}, {3, 4, 5}, {0, 3}}
lemma embeds_matchedTriplesComplex_iff {V : Type*} [DecidableEq V] (H : SimplicialComplex V) :
    matchedTriplesComplex.Embeds H ↔ ∃ f : Fin 6 → V, Function.Injective f ∧
      ({f 0, f 1, f 2} : Finset V) ∈ H.faces ∧ ({f 3, f 4, f 5} : Finset V) ∈ H.faces ∧
      ({f 0, f 3} : Finset V) ∈ H.faces :=
  ⟨fun ⟨f, hi, hm⟩ ↦ ⟨f, hi,
    by simpa [Finset.image_insert] using ofGenerators_mem_image hm (g := {0, 1, 2}) (by simp),
    by simpa [Finset.image_insert] using ofGenerators_mem_image hm (g := {3, 4, 5}) (by simp),
    by simpa using ofGenerators_mem_image hm (g := {0, 3}) (by simp)⟩,
  fun ⟨f, hi, h012, h345, h03⟩ ↦ ⟨f, ofGenerators_isEmbed_of_forall hi fun g hg ↦ by
    rcases (by simpa using hg : g = {0, 1, 2} ∨ g = {3, 4, 5} ∨ g = {0, 3}) with
      rfl | rfl | rfl <;> simpa [Finset.image_insert]⟩⟩
lemma embeds_matchedTriplesComplex_of_mem {V : Type*} [DecidableEq V] {H : SimplicialComplex V}
    {v₁ v₂ v₃ v₄ v₅ v₆ : V} (hnodup : [v₁, v₂, v₃, v₄, v₅, v₆].Nodup)
    (h123 : ({v₁, v₂, v₃} : Finset V) ∈ H.faces) (h456 : ({v₄, v₅, v₆} : Finset V) ∈ H.faces)
    (h14 : ({v₁, v₄} : Finset V) ∈ H.faces) : matchedTriplesComplex.Embeds H :=
  (embeds_matchedTriplesComplex_iff H).mpr ⟨![v₁, v₂, v₃, v₄, v₅, v₆], fun i j hij ↦ by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at hnodup; fin_cases i <;> fin_cases j <;> simp_all, h123, h456, h14⟩

/-- The augmented simplicial complex `F^+` from a `3`-graph `F` and `A \subseteq V(F)`. -/
def augment3Graph {W : Type*} [DecidableEq W] (F : TauCeti.UniformHypergraph 3 W)
    (A : Finset W) : SimplicialComplex (Option W) :=
  SimplicialComplex.ofGenerators (F.edges.image (Finset.image Option.some) ∪
    A.image (fun x ↦ ({none, some x} : Finset (Option W))))
lemma embeds_augment3Graph_iff {W V : Type*} [DecidableEq W] [DecidableEq V]
    (F : TauCeti.UniformHypergraph 3 W) (A : Finset W) (H : SimplicialComplex V) :
    (augment3Graph F A).Embeds H ↔
      ∃ (f : W → V) (a : V), F.IsEmbed (H.layer 3) f ∧ (∀ w : W, f w ≠ a) ∧
        ∀ x ∈ A, ({a, f x} : Finset V) ∈ H.faces := by
  constructor
  · rintro ⟨g, hginj, hgmem⟩
    have hinj : Function.Injective (fun w ↦ g (some w)) :=
      fun _ _ h ↦ Option.some_injective _ (hginj h)
    refine ⟨fun w ↦ g (some w), g none, TauCeti.UniformHypergraph.isEmbed_iff.mpr
      ⟨hinj, TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩,
      fun w h ↦ Option.some_ne_none w (hginj h), fun x hx ↦ ?_⟩
    · have he' := ofGenerators_mem_image hgmem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
      rw [Finset.image_image] at he'
      exact SimplicialComplex.mem_layer_edges_iff.mpr ⟨he',
        by rw [Finset.card_image_of_injective _ hinj, F.edge_card e he]⟩
    · simpa using ofGenerators_mem_image hgmem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
  · rintro ⟨f, a, hfemb, hne, hA⟩
    rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hfemb with ⟨hfinj, hfhom⟩
    let g : Option W → V := (Option.elim · a f)
    have hginj : Function.Injective g := by
      rintro (_ | x) (_ | y) h
      exacts [rfl, absurd h.symm (hne y), absurd h (hne x), congrArg some (hfinj h)]
    refine ⟨g, ofGenerators_isEmbed_of_forall hginj fun gen hgen ↦ ?_⟩
    rcases Finset.mem_union.mp hgen with hF | hAx
    · rcases Finset.mem_image.mp hF with ⟨e, heF, rfl⟩; rw [Finset.image_image]
      exact (SimplicialComplex.mem_layer_edges_iff.mp
        ((TauCeti.UniformHypergraph.isHom_iff.mp hfhom) e heF)).1
    · rcases Finset.mem_image.mp hAx with ⟨x, hxA, rfl⟩; simpa [g] using hA x hxA

/-- Properness condition on a `3`-graph `F`. -/
def IsProper3Graph {W : Type*} (F : TauCeti.UniformHypergraph 3 W) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
    (1 + ε) * ((TauCeti.UniformHypergraph.extremalNumber 3 n F : ℝ) -
        (TauCeti.UniformHypergraph.extremalNumber 3 (n - 1) F : ℝ)) ≥
      (TauCeti.UniformHypergraph.extremalNumber 3 n F : ℝ) / (n : ℝ)

/-- The `3`-uniform diamond hypergraph on `4` vertices with edges `{0, 1, 2}` and `{1, 2, 3}`. -/
def diamond3Graph : TauCeti.UniformHypergraph 3 (Fin 4) where
  edges := {{0, 1, 2}, {1, 2, 3}}
  edge_card e he := by
    rcases (by simpa using he : e = {0, 1, 2} ∨ e = {1, 2, 3}) with rfl | rfl <;> decide

/-- The `2`-connected vertex simplicial complex on `5` vertices. -/
def twoConnComplex : SimplicialComplex (Fin 5) :=
  SimplicialComplex.ofGenerators {{0, 1, 2}, {1, 2, 3}, {1, 4}, {2, 4}}
lemma embeds_twoConnComplex_iff {V : Type*} [DecidableEq V] (H : SimplicialComplex V) :
    twoConnComplex.Embeds H ↔ ∃ f : Fin 5 → V, Function.Injective f ∧
      ({f 0, f 1, f 2} : Finset V) ∈ H.faces ∧ ({f 1, f 2, f 3} : Finset V) ∈ H.faces ∧
      ({f 1, f 4} : Finset V) ∈ H.faces ∧ ({f 2, f 4} : Finset V) ∈ H.faces :=
  ⟨fun ⟨f, hi, hm⟩ ↦ ⟨f, hi,
    by simpa [Finset.image_insert] using ofGenerators_mem_image hm (g := {0, 1, 2}) (by simp),
    by simpa [Finset.image_insert] using ofGenerators_mem_image hm (g := {1, 2, 3}) (by simp),
    by simpa using ofGenerators_mem_image hm (g := {1, 4}) (by simp),
    by simpa using ofGenerators_mem_image hm (g := {2, 4}) (by simp)⟩,
  fun ⟨f, hi, h012, h123, h14, h24⟩ ↦ ⟨f, ofGenerators_isEmbed_of_forall hi fun g hg ↦ by
    rcases (by simpa using hg : g = {0, 1, 2} ∨ g = {1, 2, 3} ∨ g = {1, 4} ∨ g = {2, 4}) with
      rfl | rfl | rfl | rfl <;> simpa [Finset.image_insert]⟩⟩
private def twoConnEquiv : Fin 5 ≃ Option (Fin 4) where
  toFun | 0 => some 0 | 1 => some 1 | 2 => some 2 | 3 => some 3 | 4 => none
  invFun | none => 4 | some 0 => 0 | some 1 => 1 | some 2 => 2 | some 3 => 3
  left_inv i := by revert i; decide
  right_inv o := by revert o; decide
theorem isIso_twoConnComplex_augment3Graph :
    twoConnComplex.IsIso (augment3Graph diamond3Graph {1, 2}) := ⟨twoConnEquiv, by
  rw [twoConnComplex, augment3Graph, diamond3Graph, SimplicialComplex.mapEquiv_ofGenerators]
  congr 1; decide⟩
theorem embeds_twoConnComplex_iff_augment3Graph {V : Type*} [DecidableEq V]
    (H : SimplicialComplex V) :
    twoConnComplex.Embeds H ↔ (augment3Graph diamond3Graph {1, 2}).Embeds H :=
  let ⟨_, he⟩ := isIso_twoConnComplex_augment3Graph
  he ▸ SimplicialComplex.embeds_mapEquiv_left_iff.symm
theorem extremalNumber_twoConnComplex_eq (n : ℕ) :
    SimplicialComplex.extremalNumber n twoConnComplex =
      SimplicialComplex.extremalNumber n (augment3Graph diamond3Graph {1, 2}) :=
  SimplicialComplex.extremalNumber_congr_iso isIso_twoConnComplex_augment3Graph n

/-- The Bollobás complex `(\{v_1, v_2, v_3, v_4\}, \{v_1v_2v_3, v_2v_3v_4, v_1v_4\})`. -/
def bollobasSimplicialComplex : SimplicialComplex (Fin 4) :=
  SimplicialComplex.ofGenerators {{0, 1, 2}, {1, 2, 3}, {0, 3}}
lemma embeds_bollobasSimplicialComplex_iff {V : Type*} [DecidableEq V] (H : SimplicialComplex V) :
    bollobasSimplicialComplex.Embeds H ↔ ∃ f : Fin 4 → V, Function.Injective f ∧
      ({f 0, f 1, f 2} : Finset V) ∈ H.faces ∧ ({f 1, f 2, f 3} : Finset V) ∈ H.faces ∧
      ({f 0, f 3} : Finset V) ∈ H.faces :=
  ⟨fun ⟨f, hi, hm⟩ ↦ ⟨f, hi,
    by simpa [Finset.image_insert] using ofGenerators_mem_image hm (g := {0, 1, 2}) (by simp),
    by simpa [Finset.image_insert] using ofGenerators_mem_image hm (g := {1, 2, 3}) (by simp),
    by simpa using ofGenerators_mem_image hm (g := {0, 3}) (by simp)⟩,
  fun ⟨f, hi, h012, h123, h03⟩ ↦ ⟨f, ofGenerators_isEmbed_of_forall hi fun g hg ↦ by
    rcases (by simpa using hg : g = {0, 1, 2} ∨ g = {1, 2, 3} ∨ g = {0, 3}) with
      rfl | rfl | rfl <;> simpa [Finset.image_insert]⟩⟩

/-- Hajnal's family `\mathcal{F}(k, d)`. -/
def hajnalFamily (k d : ℕ) : Set (SimplicialComplex (Fin k)) :=
  {F | F.edgeCount = 1 + ∑ i ∈ Finset.range (d + 1), k.choose i}
@[simp, grind =] lemma mem_hajnalFamily_iff {k d : ℕ} {F : SimplicialComplex (Fin k)} :
    F ∈ hajnalFamily k d ↔ F.edgeCount = 1 + ∑ i ∈ Finset.range (d + 1), k.choose i := Iff.rfl
lemma nonempty_faces_of_mem_hajnalFamily {k d : ℕ} {F : SimplicialComplex (Fin k)}
    (hF : F ∈ hajnalFamily k d) : F.faces.Nonempty := by
  rw [← Finset.card_pos, ← SimplicialComplex.edgeCount_def, mem_hajnalFamily_iff.mp hF]; omega

/-- The `3`-uniform hypergraph `LC_4^{(3)}` with hub `0` and link cycle `1–2–3–4`. -/
def linkFourCycle3Graph : TauCeti.UniformHypergraph 3 (Fin 5) where
  edges := {{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 1}}
  edge_card e he := by
    rcases (by simpa using he : e = {0, 1, 2} ∨ e = {0, 2, 3} ∨ e = {0, 3, 4} ∨ e = {0, 4, 1}) with
      rfl | rfl | rfl | rfl <;> decide
lemma embeds_linkFourCycle3Graph_iff {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) :
    linkFourCycle3Graph.Embeds H ↔ ∃ f : Fin 5 → V, Function.Injective f ∧
      ({f 0, f 1, f 2} : Finset V) ∈ H.edges ∧ ({f 0, f 2, f 3} : Finset V) ∈ H.edges ∧
      ({f 0, f 3, f 4} : Finset V) ∈ H.edges ∧ ({f 0, f 4, f 1} : Finset V) ∈ H.edges := by
  rw [TauCeti.UniformHypergraph.embeds_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ let ⟨hi, hm⟩ := TauCeti.UniformHypergraph.isEmbed_iff.mp hf
    let im (e) (he : e ∈ linkFourCycle3Graph.edges) : e.image f ∈ H.edges := hm.image_mem he
    ⟨f, hi,
      by simpa [Finset.image_insert] using im {0, 1, 2} (by simp [linkFourCycle3Graph]),
      by simpa [Finset.image_insert] using im {0, 2, 3} (by simp [linkFourCycle3Graph]),
      by simpa [Finset.image_insert] using im {0, 3, 4} (by simp [linkFourCycle3Graph]),
      by simpa [Finset.image_insert] using im {0, 4, 1} (by simp [linkFourCycle3Graph])⟩,
    fun ⟨f, hi, h12, h23, h34, h41⟩ ↦ ⟨f, TauCeti.UniformHypergraph.isEmbed_iff.mpr
      ⟨hi, TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦ by
        rcases (by simpa [linkFourCycle3Graph] using he :
          e = {0, 1, 2} ∨ e = {0, 2, 3} ∨ e = {0, 3, 4} ∨ e = {0, 4, 1}) with
          rfl | rfl | rfl | rfl <;> simpa [Finset.image_insert]⟩⟩⟩

/-- The simplicial complex `K(t, k)` generated by the `k`-uniform clique `K_t^{(k)}`. -/
def cliqueComplex (t k : ℕ) : SimplicialComplex (Fin t) :=
  SimplicialComplex.ofGenerators ((Finset.univ : Finset (Fin t)).powersetCard k)
lemma mem_cliqueComplex_faces_iff {t k : ℕ} (hkt : k ≤ t) {e : Finset (Fin t)} :
    e ∈ (cliqueComplex t k).faces ↔ #e ≤ k := by
  rw [cliqueComplex, SimplicialComplex.mem_ofGenerators_iff]
  refine ⟨fun ⟨_, hg, hsub⟩ ↦ (Finset.card_le_card hsub).trans_eq (Finset.mem_powersetCard.mp hg).2,
    fun hle ↦ ?_⟩
  obtain ⟨d, hdsub, hdcard⟩ := Finset.exists_subset_card_eq (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_univ e; omega : k - #e ≤ #(Finset.univ \ e))
  refine ⟨e ∪ d, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
    fun _ hxe hxd ↦ (Finset.mem_sdiff.mp (hdsub hxd)).2 hxe), hdcard]; omega
lemma layer_cliqueComplex_eq_complete {t k : ℕ} (hkt : k ≤ t) :
    (cliqueComplex t k).layer k = TauCeti.UniformHypergraph.complete k (Fin t) := by
  ext e; rw [SimplicialComplex.mem_layer_edges_iff, TauCeti.UniformHypergraph.mem_edges_complete,
    mem_cliqueComplex_faces_iff hkt]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_of_eq h, h⟩⟩

/-- Unlabelled copy count of `F` in `H` for `k`-uniform hypergraphs. -/
noncomputable def uniformCopyCount {k : ℕ} {U V : Type*} [DecidableEq V]
    (F : TauCeti.UniformHypergraph k U) (H : TauCeti.UniformHypergraph k V) : ℕ :=
  Nat.card {f : U ↪ V // F.IsEmbed H f} / Nat.card (F.Iso F)

private lemma card_iso_complete (k m : ℕ) :
    Nat.card ((TauCeti.UniformHypergraph.complete k (Fin m)).Iso
      (TauCeti.UniformHypergraph.complete k (Fin m))) = m.factorial := by
  let e : (TauCeti.UniformHypergraph.complete k (Fin m)).Iso
      (TauCeti.UniformHypergraph.complete k (Fin m)) ≃ Equiv.Perm (Fin m) :=
    ⟨fun φ ↦ φ.toEquiv,
      fun σ ↦ ⟨σ, fun _ _ ↦ by simp [TauCeti.UniformHypergraph.mem_edges_complete]⟩,
      fun φ ↦ by cases φ; rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

theorem uniformCopyCount_complete_eq {k m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph k V) :
    uniformCopyCount (TauCeti.UniformHypergraph.complete k (Fin m)) H =
      #(((Finset.univ : Finset V).powersetCard m).filter (fun S ↦ S.powersetCard k ⊆ H.edges)) := by
  classical
  let F := TauCeti.UniformHypergraph.complete k (Fin m)
  let T := {S : Finset V //
    S ∈ (Finset.univ : Finset V).powersetCard m ∧ S.powersetCard k ⊆ H.edges}
  let π : {f : Fin m ↪ V // F.IsEmbed H f} → T := fun f ↦
    ⟨Finset.univ.image f.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ f.1.injective, Finset.card_univ, Fintype.card_fin]⟩,
      fun e he ↦ let ⟨hs, hc⟩ := Finset.mem_powersetCard.mp he
        let ⟨e₀, _, h⟩ := Finset.subset_image_iff.mp hs; h ▸
        (TauCeti.UniformHypergraph.isEmbed_iff.mp f.2).2.image_mem
          (TauCeti.UniformHypergraph.mem_edges_complete.mpr
            (by rw [← Finset.card_image_of_injective e₀ f.1.injective, h, hc]))⟩
  have hfib (S : T) : {f // π f = S} ≃ Equiv.Perm (Fin m) := by
    let e₀ : Fin m ≃ S.1 :=
      (Fintype.equivFinOfCardEq (by simpa using (Finset.mem_powersetCard.mp S.2.1).2)).symm
    refine
      { toFun := fun f ↦ Equiv.ofBijective (fun i ↦ e₀.symm ⟨f.1.1 i, by
          rw [← congrArg Subtype.val f.2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
          ((Finite.injective_iff_bijective).mp fun i j h ↦
            f.1.1.injective (congrArg Subtype.val (e₀.symm.injective h)))
        invFun := fun σ ↦
          let f := σ.toEmbedding.trans (e₀.toEmbedding.trans (Function.Embedding.subtype _))
          ⟨⟨f, TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨f.injective,
            TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦ S.2.2 (Finset.mem_powersetCard.mpr
              ⟨fun _ hx ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hx; hi ▸ (e₀ (σ i)).2,
                by rw [Finset.card_image_of_injective _ f.injective, F.edge_card e he]⟩)⟩⟩,
            Subtype.ext <| Finset.ext fun x ↦ by
              simp only [π, f, Finset.mem_image, Finset.mem_univ, true_and,
                Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
              exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e₀ (σ i)).2,
                fun hx ↦ ⟨σ.symm (e₀.symm ⟨x, hx⟩), by simp⟩⟩⟩
        left_inv := fun _ ↦ Subtype.ext <| Subtype.ext <| DFunLike.ext _ _ fun _ ↦ by simp
        right_inv := fun _ ↦ by ext i; simp }
  have hcf (S : T) : Nat.card {f // π f = S} = m.factorial := by
    rw [Nat.card_congr (hfib S), Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have htot : Nat.card {f : Fin m ↪ V // F.IsEmbed H f} = m.factorial * Fintype.card T := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π), Nat.card_sigma]
    simp only [hcf, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [uniformCopyCount, card_iso_complete, htot,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos m), Fintype.card_subtype]; congr 1; ext S; simp

/-- The generalized Turán extremal number `\mathrm{ex}(n, F, G)`. -/
noncomputable def uniformGenExtremalNumber (k n : ℕ) {U W : Type*}
    (F : TauCeti.UniformHypergraph k U) (G : TauCeti.UniformHypergraph k W) : ℕ :=
  sSup {m : ℕ | ∃ H : TauCeti.UniformHypergraph k (Fin n), ¬ G.Embeds H ∧ uniformCopyCount F H = m}
lemma uniformGenExtremalNumber_def (k n : ℕ) {U W : Type*}
    (F : TauCeti.UniformHypergraph k U) (G : TauCeti.UniformHypergraph k W) :
    uniformGenExtremalNumber k n F G = sSup {m : ℕ |
      ∃ H : TauCeti.UniformHypergraph k (Fin n), ¬ G.Embeds H ∧ uniformCopyCount F H = m} := rfl
lemma bddAbove_uniformGenExtremalNumber_set (k n : ℕ) {U W : Type*}
    (F : TauCeti.UniformHypergraph k U) (G : TauCeti.UniformHypergraph k W) : BddAbove {m : ℕ |
      ∃ H : TauCeti.UniformHypergraph k (Fin n), ¬ G.Embeds H ∧ uniformCopyCount F H = m} := by
  classical
  refine ⟨Nat.card (U ↪ Fin n), fun _ ⟨H, _, hm⟩ ↦ ?_⟩; rw [← hm, uniformCopyCount]
  by_cases h : Nonempty (U ↪ Fin n)
  · have : Finite U := Finite.of_injective h.some h.some.injective
    exact (Nat.div_le_self _ _).trans
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
  · have : IsEmpty {f : U ↪ Fin n // F.IsEmbed H f} := ⟨fun x ↦ h ⟨x.1⟩⟩
    rw [Nat.card_of_isEmpty, Nat.zero_div]
    exact Nat.zero_le _

private lemma hyper_isEmbed_mapEquiv_iff {k : ℕ} {U V W : Type*} [DecidableEq V] [DecidableEq W]
    {F : TauCeti.UniformHypergraph k U} {H : TauCeti.UniformHypergraph k V} (e : V ≃ W)
    (f : U ↪ V) : F.IsEmbed (H.mapEquiv e) (f.trans e.toEmbedding) ↔ F.IsEmbed H f := by
  simp only [TauCeti.UniformHypergraph.isEmbed_iff, TauCeti.UniformHypergraph.isHom_iff,
    show ∀ s : Finset U, s.image (f.trans e.toEmbedding) = (s.image f).image e by
      intro s; ext x; simp, TauCeti.UniformHypergraph.image_mem_mapEquiv_edges_iff]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨f.injective, h⟩, fun ⟨_, h⟩ ↦ ⟨(f.trans e.toEmbedding).injective, h⟩⟩

theorem uniformCopyCount_le_uniformGenExtremalNumber {k : ℕ} {U V W : Type*}
    [Fintype V] [DecidableEq V] {F : TauCeti.UniformHypergraph k U}
    {G : TauCeti.UniformHypergraph k W} {H : TauCeti.UniformHypergraph k V} (hfree : ¬ G.Embeds H) :
    uniformCopyCount F H ≤ uniformGenExtremalNumber k (Fintype.card V) F G := by
  classical
  let e := Fintype.equivFin V; let H' := H.mapEquiv e
  have hfree' : ¬ G.Embeds H' := fun hemb ↦ by
    rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
    refine hfree (TauCeti.UniformHypergraph.embeds_iff.mpr ⟨e.symm ∘ f,
      TauCeti.UniformHypergraph.isEmbed_iff.mpr
        ⟨e.symm.injective.comp (TauCeti.UniformHypergraph.isEmbed_iff.mp hf).1,
          TauCeti.UniformHypergraph.isHom_iff.mpr fun s hs ↦ ?_⟩⟩)
    simpa [Finset.map_eq_image, Finset.image_image] using
      TauCeti.UniformHypergraph.mem_mapEquiv_edges_iff.mp
        ((TauCeti.UniformHypergraph.isEmbed_iff.mp hf).2.image_mem hs)
  have hcnt : uniformCopyCount F H' = uniformCopyCount F H := by
    rw [uniformCopyCount, uniformCopyCount]; congr 1
    exact Nat.card_congr
      { toFun := fun f ↦ ⟨f.1.trans e.symm.toEmbedding,
          (hyper_isEmbed_mapEquiv_iff e _).mp (by convert f.2; ext x; simp)⟩
        invFun := fun f ↦ ⟨f.1.trans e.toEmbedding, (hyper_isEmbed_mapEquiv_iff e f.1).mpr f.2⟩
        left_inv := fun _ ↦ Subtype.ext <| DFunLike.ext _ _ fun _ ↦ by simp
        right_inv := fun _ ↦ Subtype.ext <| DFunLike.ext _ _ fun _ ↦ by simp }
  rw [uniformGenExtremalNumber_def, ← hcnt]
  exact le_csSup (bddAbove_uniformGenExtremalNumber_set k (Fintype.card V) F G) ⟨H', hfree', rfl⟩

theorem exists_not_embeds_uniformCopyCount_eq_uniformGenExtremalNumber {k n : ℕ} {U W : Type*}
    (F : TauCeti.UniformHypergraph k U) {G : TauCeti.UniformHypergraph k W}
    (hG : G.edges.Nonempty) :
    ∃ H : TauCeti.UniformHypergraph k (Fin n),
      ¬ G.Embeds H ∧ uniformCopyCount F H = uniformGenExtremalNumber k n F G := by
  have hS : {m : ℕ | ∃ H : TauCeti.UniformHypergraph k (Fin n),
      ¬ G.Embeds H ∧ uniformCopyCount F H = m}.Nonempty :=
    ⟨uniformCopyCount F (TauCeti.UniformHypergraph.empty k (Fin n)),
      TauCeti.UniformHypergraph.empty k (Fin n),
      TauCeti.UniformHypergraph.not_embeds_empty_of_edges_nonempty hG, rfl⟩
  exact Nat.sSup_mem hS (bddAbove_uniformGenExtremalNumber_set k n F G)

/-! ### 8. Non-Vacuity Witnesses -/

theorem bowtieComplex_nonvacuity_witnesses :
    bowtieComplex.HasDim 2 ∧ bowtieComplex.dim = 2 ∧
      bowtieComplex.Embeds (SimplicialComplex.completeSimplex (Fin 5)) ∧
      ¬ bowtieComplex.Embeds (SimplicialComplex.emptySimplicialComplex (Fin 5)) := by
  have hdim : bowtieComplex.HasDim 2 :=
    ⟨⟨{0, 1, 2}, Finset.mem_filter.mpr
      ⟨SimplicialComplex.mem_ofGenerators_of_mem (by simp), by decide⟩⟩,
    fun _ he ↦ let ⟨g, hg, hsub⟩ := SimplicialComplex.mem_ofGenerators_iff.mp he
      (Finset.card_le_card hsub).trans (by
        rcases (by simpa using hg : g = {2, 3} ∨ g = {0, 1, 2} ∨ g = {0, 3, 4}) with
          rfl | rfl | rfl <;> decide)⟩
  exact ⟨hdim, (SimplicialComplex.hasDim_iff_dim_eq.mp hdim : _),
    ⟨id, Function.injective_id, fun _ _ ↦ SimplicialComplex.mem_completeSimplex_faces _⟩,
    SimplicialComplex.not_embeds_emptySimplicialComplex_of_nonempty
      ⟨{0, 1, 2}, SimplicialComplex.mem_ofGenerators_of_mem (by simp)⟩⟩

end Papers.arxiv_2310_01822
