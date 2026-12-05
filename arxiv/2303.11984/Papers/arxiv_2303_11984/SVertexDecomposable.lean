module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kengo Okura, "On the Homotopy Type of the
   Polyhedral Join over the Independence Complex of a Forest", arXiv:2303.11984,
   https://arxiv.org/abs/2303.11984. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.Connectedness
public import Papers.arxiv_2303_11984.VertexDecomposable
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import TauCeti.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# S-Vertex-Decomposable Simplicial Complexes

Formalization of the simplicial complex and graph preliminaries together with the full theory of
s-vertex-decomposable simplicial complexes from Kengo Okura, *On the Homotopy Type of the
Polyhedral Join over the Independence Complex of a Forest* (`arXiv:2303.11984v1`).

## Main declarations

- `Papers.arxiv_2303_11984.closedNeighborSet`: closed vertex neighborhood in a simple graph.
- `Papers.arxiv_2303_11984.indepComplex_closedStar_singleton`,
  `Papers.arxiv_2303_11984.indepComplex_deletion_singleton`,
  `Papers.arxiv_2303_11984.indepComplex_link_singleton`,
  `Papers.arxiv_2303_11984.indepComplex_induce_inter`: independence-complex identifications for
  stars, deletions, links, and induced subgraph intersections.
- `Papers.arxiv_2303_11984.IsSVertexDecomposable`,
  `Papers.arxiv_2303_11984.IsSSheddingVertex`,
  `Papers.arxiv_2303_11984.AbstractSimplicialComplex.IsSVertexDecomposable`,
  `Papers.arxiv_2303_11984.isSVertexDecomposable_map_iff`: s-vertex-decomposability and
  s-shedding vertices.
- `Papers.arxiv_2303_11984.theorem_3_2_forest_s_vertex_decomposable`: the independence complex of
  every finite acyclic graph is s-vertex-decomposable.
- `Papers.arxiv_2303_11984.counterexampleGraph`,
  `Papers.arxiv_2303_11984.rem_3_3_counterexample`: non-acyclic 4-vertex graph whose
  independence complex is s-vertex-decomposable.
- `Papers.arxiv_2303_11984.prop_3_4_non_connected`: structural decomposition of disconnected
  nonvoid s-vertex-decomposable complexes.
- `Papers.arxiv_2303_11984.lemma_3_5_link_inclusion`: link inclusion from `dl_K(v) = st_K(w)`.
- `Papers.arxiv_2303_11984.prop_3_6_isVertexDecomposable`: every s-vertex-decomposable complex
  is nonpure vertex-decomposable in the sense of Björner--Wachs.

## Source correspondence

- `main.tex` (`arXiv:2303.11984v1`):
  - Section 2 (`L325-390`): `closedNeighborSet`,
    `closedStar_inf_deletion_singleton`, `closedStar_sup_deletion_singleton`,
    `indepComplex_induce_le`, `indepComplex_induce_inter`, `indepComplex_closedStar_singleton`,
    `indepComplex_deletion_singleton`, `indepComplex_link_singleton`.
  - Section 3 (`L394-405`): `IsSVertexDecomposable`, `IsSSheddingVertex`.
  - `\label{forest s-v-d}` (`L408-421`): `theorem_3_2_forest_s_vertex_decomposable`.
  - `\label{forest counter example}` (`L423-458`): `counterexampleGraph`,
    `rem_3_3_counterexample`.
  - `\label{non-connected}` (`L460-475`): `prop_3_4_non_connected`.
  - `\label{link inclusion}` (`L488-503`): `lemma_3_5_link_inclusion`.
  - Proposition (`L505-523`): `prop_3_6_isVertexDecomposable`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_11984

open PreAbstractSimplicialComplex SimpleGraph

/-! ### 1. Graph neighborhoods and independence-complex star/deletion/link identities -/

section GraphAndComplexPrelims

variable {ι V : Type*}

/-- The closed neighborhood of a vertex `v` in a simple graph `G`, consisting of `v` and all
vertices adjacent to `v`. -/
def closedNeighborSet (G : SimpleGraph V) (v : V) : Set V := insert v (G.neighborSet v)

/-- Definitional formula for `closedNeighborSet`. -/
theorem closedNeighborSet_def (G : SimpleGraph V) (v : V) :
    closedNeighborSet G v = insert v (G.neighborSet v) := by rfl

/-- A vertex belongs to the closed neighborhood of `v` iff it equals `v` or is adjacent to `v`. -/
@[simp, grind =] theorem mem_closedNeighborSet {G : SimpleGraph V} {v u : V} :
    u ∈ closedNeighborSet G v ↔ u = v ∨ G.Adj v u := Iff.rfl

/-- Every vertex belongs to its own closed neighborhood. -/
theorem self_mem_closedNeighborSet (G : SimpleGraph V) (v : V) :
    v ∈ closedNeighborSet G v := Or.inl rfl

/-- The open neighborhood `G.neighborSet v` is contained in `closedNeighborSet G v`. -/
theorem neighborSet_subset_closedNeighborSet (G : SimpleGraph V) (v : V) :
    G.neighborSet v ⊆ closedNeighborSet G v := Set.subset_insert v (G.neighborSet v)

/-- The closed star and deletion of `{v}` in `K` intersect in the link of `{v}`. -/
theorem closedStar_inf_deletion_singleton [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)
    (v : ι) : K.closedStar {v} ⊓ K.deletion {v} = K.link {v} := by
  refine SetLike.ext fun σ ↦ ?_
  simp only [PreAbstractSimplicialComplex.mem_inf, mem_closedStar, mem_deletion, mem_link,
    Finset.singleton_subset_iff, Finset.disjoint_singleton_right]
  tauto

/-- The closed star and deletion of `{v}` in `K` cover `K`. -/
theorem closedStar_sup_deletion_singleton [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)
    (v : ι) : K.closedStar {v} ⊔ K.deletion {v} = K :=
  closedStar_sup_deletion

/-- If `v` is an active vertex of `K` with `K.link {v} = ⊥`, then `K.closedStar {v} = simplex {v}`.
-/
theorem closedStar_singleton_eq_simplex_singleton_of_link_eq_bot [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {v : ι} (hv : v ∈ K.vertices)
    (hlk : K.link {v} = ⊥) : K.closedStar {v} = simplex {v} := by
  refine SetLike.ext fun σ ↦ ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩
  · obtain ⟨hσne, hσv⟩ := mem_closedStar_nonempty.mp hσ
    refine mem_simplex.mpr ⟨hσne, fun x hx ↦ Finset.mem_singleton.mpr ?_⟩
    by_contra hxv
    have hmem : σ.erase v ∈ K.link {v} := mem_link_nonempty.mpr
      ⟨⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩⟩,
        Finset.disjoint_singleton_right.mpr (Finset.notMem_erase v σ),
        (K.isRelLowerSet_faces hσv).2
          (Finset.union_subset_union (Finset.erase_subset v σ) Finset.Subset.rfl)
          (Finset.union_nonempty.mpr (Or.inr (Finset.singleton_nonempty v)))⟩
    rw [hlk] at hmem
    exact hmem
  · obtain ⟨hσne, hσsub⟩ := mem_simplex.mp hσ
    have hσeq : σ = {v} := hσne.subset_singleton_iff.mp hσsub
    subst hσeq
    refine mem_closedStar.mpr ⟨mem_vertices.mp hv, ?_⟩
    simpa using mem_vertices.mp hv

/-- A nonempty finset `σ` lies in the pushforward of `(G.induce S).indepComplex` iff `σ` is a
nonempty independent set of `G` contained in `S`. -/
theorem mem_map_induce_indepComplex [DecidableEq V] {G : SimpleGraph V} {S : Set V}
    {σ : Finset V} :
    σ ∈ ((G.induce S).indepComplex.toPreAbstractSimplicialComplex).map Subtype.val ↔
      σ.Nonempty ∧ G.IsIndepSet (σ : Set V) ∧ (σ : Set V) ⊆ S := by
  rw [mem_map_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨τ, hτ, rfl⟩
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_indepComplex_iff] at hτ
    refine ⟨hτ.1.image _, fun u hu v hv huv hadj ↦ ?_, ?_⟩
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv
      obtain ⟨⟨x, hxS⟩, hxτ, rfl⟩ := hu
      obtain ⟨⟨y, hyS⟩, hyτ, rfl⟩ := hv
      exact hτ.2 hxτ hyτ (fun heq ↦ huv (congrArg Subtype.val heq)) hadj
    · intro x hx
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨⟨y, hyS⟩, _, rfl⟩ := hx
      exact hyS
  · rintro ⟨hσne, hind, hsub⟩
    classical
    refine ⟨σ.subtype (· ∈ S), ?_, ?_⟩
    · rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_indepComplex_iff]
      refine ⟨?_, fun x hx y hy hne hadj ↦ ?_⟩
      · obtain ⟨v, hv⟩ := hσne
        exact ⟨⟨v, hsub hv⟩, Finset.mem_subtype.mpr hv⟩
      · exact hind (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy)
          (fun heq ↦ hne (Subtype.ext heq)) hadj
    · ext x
      simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hsub hx, hx⟩⟩

/-- The independence complex of an induced subgraph `G.induce S` embeds as a subcomplex of
`G.indepComplex`. -/
theorem indepComplex_induce_le [DecidableEq V] (G : SimpleGraph V) (S : Set V) :
    ((G.induce S).indepComplex.toPreAbstractSimplicialComplex).map Subtype.val ≤
      G.indepComplex.toPreAbstractSimplicialComplex := by
  intro σ hσ
  obtain ⟨hσne, hind, _⟩ := mem_map_induce_indepComplex.mp hσ
  exact AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mpr
    (mem_indepComplex_iff.mpr ⟨hσne, hind⟩)

/-- If `S ⊆ T`, the independence complex of `G.induce S` is a subcomplex of that of
`G.induce T`. -/
theorem indepComplex_induce_mono [DecidableEq V] (G : SimpleGraph V) {S T : Set V}
    (hST : S ⊆ T) :
    ((G.induce S).indepComplex.toPreAbstractSimplicialComplex).map Subtype.val ≤
      ((G.induce T).indepComplex.toPreAbstractSimplicialComplex).map Subtype.val := by
  intro σ hσ
  obtain ⟨hσne, hind, hsub⟩ := mem_map_induce_indepComplex.mp hσ
  exact mem_map_induce_indepComplex.mpr ⟨hσne, hind, hsub.trans hST⟩

/-- The independence complex of an intersection of two induced subgraphs equals the intersection
of their independence complexes. -/
theorem indepComplex_induce_inter [DecidableEq V] (G : SimpleGraph V) (S T : Set V) :
    ((G.induce (S ∩ T)).indepComplex.toPreAbstractSimplicialComplex).map Subtype.val =
      ((G.induce S).indepComplex.toPreAbstractSimplicialComplex).map Subtype.val ⊓
        ((G.induce T).indepComplex.toPreAbstractSimplicialComplex).map Subtype.val := by
  refine SetLike.ext fun σ ↦ ?_
  simp only [PreAbstractSimplicialComplex.mem_inf, mem_map_induce_indepComplex,
    Set.subset_inter_iff]
  tauto

/-- Membership characterization for the closed star of `{v}` in `G.indepComplex`. -/
theorem mem_indepComplex_closedStar_singleton [DecidableEq V] {G : SimpleGraph V} {v : V}
    {σ : Finset V} :
    σ ∈ G.indepComplex.toPreAbstractSimplicialComplex.closedStar {v} ↔
      σ.Nonempty ∧ G.IsIndepSet (σ : Set V) ∧ (σ : Set V) ⊆ (G.neighborSet v)ᶜ := by
  rw [mem_closedStar_nonempty, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    mem_indepComplex_iff]
  refine ⟨fun ⟨hσne, hne_un, hind⟩ ↦ ?_, fun ⟨hσne, hind, hsub⟩ ↦ ?_⟩
  · refine ⟨hσne, hind.mono (Finset.coe_subset.mpr Finset.subset_union_left), fun u hu hadj ↦ ?_⟩
    have huv : u ≠ v := fun h ↦ by subst h; exact G.loopless.irrefl u hadj
    exact hind (Finset.mem_coe.mpr (Finset.mem_union_left _ hu))
      (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_singleton_self v))) huv hadj.symm
  · refine ⟨hσne, hσne.mono Finset.subset_union_left, fun x hx y hy hne hadj ↦ ?_⟩
    simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union, Set.mem_singleton_iff,
      Finset.mem_coe] at hx hy
    rcases hx with hxσ | rfl <;> rcases hy with hyσ | rfl
    · exact hind hxσ hyσ hne hadj
    · exact hsub hxσ hadj.symm
    · exact hsub hyσ hadj
    · exact hne rfl

/-- The closed star of `{v}` in `I(G)` equals the independence complex of `G \ N_G(v)`. -/
theorem indepComplex_closedStar_singleton [DecidableEq V] (G : SimpleGraph V) (v : V) :
    G.indepComplex.toPreAbstractSimplicialComplex.closedStar {v} =
      ((G.induce (G.neighborSet v)ᶜ).indepComplex.toPreAbstractSimplicialComplex).map
        Subtype.val := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_indepComplex_closedStar_singleton, mem_map_induce_indepComplex]

/-- Membership characterization for the deletion of `{v}` in `G.indepComplex`. -/
theorem mem_indepComplex_deletion_singleton {G : SimpleGraph V} {v : V} {σ : Finset V} :
    σ ∈ G.indepComplex.toPreAbstractSimplicialComplex.deletion {v} ↔
      σ.Nonempty ∧ G.IsIndepSet (σ : Set V) ∧ (σ : Set V) ⊆ ({v} : Set V)ᶜ := by
  rw [mem_deletion, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    mem_indepComplex_iff, Finset.singleton_subset_iff]
  simp only [Set.subset_compl_singleton_iff, Finset.mem_coe, and_assoc]

/-- The deletion of `{v}` in `I(G)` equals the independence complex of `G \ {v}`. -/
theorem indepComplex_deletion_singleton [DecidableEq V] (G : SimpleGraph V) (v : V) :
    G.indepComplex.toPreAbstractSimplicialComplex.deletion {v} =
      ((G.induce ({v}ᶜ : Set V)).indepComplex.toPreAbstractSimplicialComplex).map Subtype.val := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_indepComplex_deletion_singleton, mem_map_induce_indepComplex]

/-- Membership characterization for the link of `{v}` in `G.indepComplex`. -/
theorem mem_indepComplex_link_singleton [DecidableEq V] {G : SimpleGraph V} {v : V}
    {σ : Finset V} :
    σ ∈ G.indepComplex.toPreAbstractSimplicialComplex.link {v} ↔
      σ.Nonempty ∧ G.IsIndepSet (σ : Set V) ∧ (σ : Set V) ⊆ (closedNeighborSet G v)ᶜ := by
  rw [← closedStar_inf_deletion_singleton, PreAbstractSimplicialComplex.mem_inf,
    mem_indepComplex_closedStar_singleton, mem_indepComplex_deletion_singleton]
  refine ⟨fun ⟨⟨hσne, hind, hnbr⟩, _, _, hv⟩ ↦ ⟨hσne, hind, fun u hu hmem ↦ ?_⟩,
    fun ⟨hσne, hind, hsub⟩ ↦ ⟨⟨hσne, hind, fun u hu hadj ↦ hsub hu (Or.inr hadj)⟩,
      ⟨hσne, hind, fun u hu hEq ↦ hsub hu (Or.inl hEq)⟩⟩⟩
  rcases hmem with rfl | hadj
  · exact hv hu rfl
  · exact hnbr hu hadj

/-- The link of `{v}` in `I(G)` equals the independence complex of `G \ N_G[v]`. -/
theorem indepComplex_link_singleton [DecidableEq V] (G : SimpleGraph V) (v : V) :
    G.indepComplex.toPreAbstractSimplicialComplex.link {v} =
      ((G.induce (closedNeighborSet G v)ᶜ).indepComplex.toPreAbstractSimplicialComplex).map
        Subtype.val := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_indepComplex_link_singleton, mem_map_induce_indepComplex]

end GraphAndComplexPrelims

/-! ### 2. S-vertex-decomposable simplicial complexes -/

section SVertexDecomposable

variable {ι : Type*} [DecidableEq ι]

/-- A simplicial precomplex `K` is **s-vertex-decomposable** if `K = ⊥`, `K = simplex V`, or
there exist active vertices `v, w ∈ K.vertices` such that `K.deletion {v}` and `K.link {v}` are
s-vertex-decomposable and `K.deletion {v} = K.closedStar {w}`. -/
inductive IsSVertexDecomposable : PreAbstractSimplicialComplex ι → Prop
  | bot : IsSVertexDecomposable ⊥
  | simplex (V : Finset ι) : IsSVertexDecomposable (simplex V)
  | shed {K : PreAbstractSimplicialComplex ι} (v w : ι)
      (hv : v ∈ K.vertices) (hw : w ∈ K.vertices)
      (hdl : IsSVertexDecomposable (K.deletion {v}))
      (hlk : IsSVertexDecomposable (K.link {v}))
      (heq : K.deletion {v} = K.closedStar {w}) :
      IsSVertexDecomposable K

/-- A vertex `v` of `K` is an **s-shedding vertex** if `K.deletion {v}` and `K.link {v}` are
s-vertex-decomposable and `K.deletion {v} = K.closedStar {w}` for some `w ∈ K.vertices`. -/
def IsSSheddingVertex (K : PreAbstractSimplicialComplex ι) (v : ι) : Prop :=
  v ∈ K.vertices ∧ IsSVertexDecomposable (K.deletion {v}) ∧
    IsSVertexDecomposable (K.link {v}) ∧
    ∃ w ∈ K.vertices, K.deletion {v} = K.closedStar {w}

/-- Definitional characterization of `IsSSheddingVertex`. -/
theorem isSSheddingVertex_def (K : PreAbstractSimplicialComplex ι) (v : ι) :
    IsSSheddingVertex K v ↔
      v ∈ K.vertices ∧ IsSVertexDecomposable (K.deletion {v}) ∧
        IsSVertexDecomposable (K.link {v}) ∧
        ∃ w ∈ K.vertices, K.deletion {v} = K.closedStar {w} := Iff.rfl

/-- Unfolding characterization of `IsSSheddingVertex`. -/
theorem isSSheddingVertex_iff {K : PreAbstractSimplicialComplex ι} {v : ι} :
    IsSSheddingVertex K v ↔
      v ∈ K.vertices ∧ IsSVertexDecomposable (K.deletion {v}) ∧
        IsSVertexDecomposable (K.link {v}) ∧
        ∃ w ∈ K.vertices, K.deletion {v} = K.closedStar {w} := Iff.rfl

/-- A complex with an s-shedding vertex is s-vertex-decomposable. -/
theorem IsSSheddingVertex.isSVertexDecomposable {K : PreAbstractSimplicialComplex ι} {v : ι}
    (h : IsSSheddingVertex K v) : IsSVertexDecomposable K := by
  obtain ⟨hv, hdl, hlk, w, hw, heq⟩ := h
  exact .shed v w hv hw hdl hlk heq

/-- Unfolding characterization of `IsSVertexDecomposable`. -/
theorem isSVertexDecomposable_iff {K : PreAbstractSimplicialComplex ι} :
    IsSVertexDecomposable K ↔
      K = ⊥ ∨ (∃ V : Finset ι, K = simplex V) ∨
        ∃ v ∈ K.vertices, ∃ w ∈ K.vertices,
          IsSVertexDecomposable (K.deletion {v}) ∧
          IsSVertexDecomposable (K.link {v}) ∧
          K.deletion {v} = K.closedStar {w} := by
  constructor
  · intro h
    cases h with
    | bot => exact Or.inl rfl
    | simplex V => exact Or.inr (Or.inl ⟨V, rfl⟩)
    | shed v w hv hw hdl hlk heq =>
      exact Or.inr (Or.inr ⟨v, hv, w, hw, hdl, hlk, heq⟩)
  · rintro (rfl | ⟨V, rfl⟩ | ⟨v, hv, w, hw, hdl, hlk, heq⟩)
    · exact .bot
    · exact .simplex V
    · exact .shed v w hv hw hdl hlk heq

/-- The void simplicial precomplex `⊥` is s-vertex-decomposable. -/
theorem isSVertexDecomposable_bot :
    IsSVertexDecomposable (⊥ : PreAbstractSimplicialComplex ι) := .bot

/-- Every simplex `simplex V` is s-vertex-decomposable. -/
theorem isSVertexDecomposable_simplex (V : Finset ι) :
    IsSVertexDecomposable (simplex V) := .simplex V

/-- Every s-vertex-decomposable simplicial precomplex has a finite active vertex set. -/
theorem IsSVertexDecomposable.isFinite {K : PreAbstractSimplicialComplex ι}
    (hK : IsSVertexDecomposable K) : K.IsFinite := by
  induction hK with
  | bot => exact isFinite_bot
  | simplex V => rw [isFinite_def, vertices_simplex]; exact V.finite_toSet
  | @shed K v _ _ _ _ _ _ ihdl _ =>
    rw [isFinite_def] at ihdl ⊢
    refine (ihdl.insert v).subset fun w hw ↦ ?_
    by_cases hvw : w = v
    · subst hvw; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem v
        ((vertices_deletion_singleton K v).symm ▸ Set.mem_sdiff_singleton.mpr ⟨hw, hvw⟩)

/-- Every s-vertex-decomposable simplicial precomplex has finitely many faces. -/
theorem IsSVertexDecomposable.finite_faces {K : PreAbstractSimplicialComplex ι}
    (hK : IsSVertexDecomposable K) : K.faces.Finite :=
  isFinite_iff_faces_finite.mp hK.isFinite

omit [DecidableEq ι] in
private theorem map_deletion_of_injective {κ : Type*} [DecidableEq κ] (f : ι → κ)
    (hf : Function.Injective f) (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    (K.deletion σ).map f = (K.map f).deletion (σ.image f) := by
  refine SetLike.ext fun ω ↦ ⟨fun hω ↦ ?_, fun hω ↦ ?_⟩
  · obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.mp hω
    obtain ⟨hρK, hσρ⟩ := mem_deletion.mp hρ
    exact mem_deletion.mpr ⟨mem_map_iff.mpr ⟨ρ, hρK, rfl⟩,
      fun h ↦ hσρ ((Finset.image_subset_image_iff hf).mp h)⟩
  · obtain ⟨hωK, hσρ⟩ := mem_deletion.mp hω
    obtain ⟨ρ, hρK, rfl⟩ := mem_map_iff.mp hωK
    exact mem_map_iff.mpr ⟨ρ, mem_deletion.mpr ⟨hρK,
      fun h ↦ hσρ (Finset.image_subset_image h)⟩, rfl⟩

private theorem map_link_of_injective {κ : Type*} [DecidableEq κ] (f : ι → κ)
    (hf : Function.Injective f) (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    (K.link σ).map f = (K.map f).link (σ.image f) := by
  refine SetLike.ext fun ω ↦ ⟨fun hω ↦ ?_, fun hω ↦ ?_⟩
  · obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.mp hω
    obtain ⟨hρK, hdis, hρσ⟩ := mem_link.mp hρ
    refine mem_link.mpr ⟨mem_map_iff.mpr ⟨ρ, hρK, rfl⟩,
      Finset.disjoint_iff_ne.mpr fun _ ha _ hb heq ↦ ?_,
      mem_map_iff.mpr ⟨ρ ∪ σ, hρσ, Finset.image_union _ _⟩⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    exact Finset.disjoint_left.mp hdis ha' (hf heq ▸ hb')
  · obtain ⟨hωK, hdis, hωσ⟩ := mem_link.mp hω
    obtain ⟨ρ, hρK, rfl⟩ := mem_map_iff.mp hωK
    obtain ⟨τ, hτK, hτeq⟩ := mem_map_iff.mp hωσ
    have hdis' : Disjoint ρ σ := Finset.disjoint_left.mpr fun x hxρ hxσ ↦
      Finset.disjoint_left.mp hdis (Finset.mem_image_of_mem f hxρ)
        (Finset.mem_image_of_mem f hxσ)
    exact mem_map_iff.mpr ⟨ρ, mem_link.mpr ⟨hρK, hdis',
      ((Finset.image_inj hf).mp (hτeq.trans (Finset.image_union _ _).symm)) ▸ hτK⟩, rfl⟩

/-- Pushing forward a closed star along an injective vertex map equals the closed star of the
image. -/
theorem map_closedStar_of_injective {κ : Type*} [DecidableEq κ] (f : ι → κ)
    (hf : Function.Injective f) (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    (K.closedStar σ).map f = (K.map f).closedStar (σ.image f) := by
  refine SetLike.ext fun ω ↦ ⟨fun hω ↦ ?_, fun hω ↦ ?_⟩
  · obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.mp hω
    obtain ⟨hρK, hρσ⟩ := mem_closedStar.mp hρ
    exact mem_closedStar.mpr ⟨mem_map_iff.mpr ⟨ρ, hρK, rfl⟩,
      mem_map_iff.mpr ⟨ρ ∪ σ, hρσ, Finset.image_union _ _⟩⟩
  · obtain ⟨hωK, hωσ⟩ := mem_closedStar.mp hω
    obtain ⟨ρ, hρK, rfl⟩ := mem_map_iff.mp hωK
    obtain ⟨τ, hτK, hτeq⟩ := mem_map_iff.mp hωσ
    exact mem_map_iff.mpr ⟨ρ, mem_closedStar.mpr ⟨hρK,
      ((Finset.image_inj hf).mp (hτeq.trans (Finset.image_union _ _).symm)) ▸ hτK⟩, rfl⟩

omit [DecidableEq ι] in
/-- Mapping a simplicial precomplex along an injective vertex function is injective. -/
theorem map_injective_of_injective {κ : Type*} [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) :
    Function.Injective (fun K : PreAbstractSimplicialComplex ι ↦ K.map f) := by
  intro K₁ K₂ hEq
  refine SetLike.ext fun σ ↦ ?_
  have h1 : σ ∈ K₁ ↔ σ.image f ∈ K₁.map f :=
    ⟨fun h ↦ mem_map_iff.mpr ⟨σ, h, rfl⟩, fun h ↦ by
      obtain ⟨τ, hτ, hτeq⟩ := mem_map_iff.mp h
      rwa [(Finset.image_inj hf).mp hτeq] at hτ⟩
  have h2 : σ ∈ K₂ ↔ σ.image f ∈ K₂.map f :=
    ⟨fun h ↦ mem_map_iff.mpr ⟨σ, h, rfl⟩, fun h ↦ by
      obtain ⟨τ, hτ, hτeq⟩ := mem_map_iff.mp h
      rwa [(Finset.image_inj hf).mp hτeq] at hτ⟩
  dsimp only at hEq
  rw [h1, hEq, ← h2]

/-- Injective relabeling preserves s-vertex-decomposability. -/
theorem isSVertexDecomposable_map_of_injective {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {f : ι → κ} (hf : Function.Injective f)
    (hK : IsSVertexDecomposable K) : IsSVertexDecomposable (K.map f) := by
  induction hK with
  | bot => rw [PreAbstractSimplicialComplex.map_bot]; exact .bot
  | simplex V => rw [map_simplex]; exact .simplex (V.image f)
  | @shed K v w hv hw _ _ heq ihdl ihlk =>
    have hfv : f v ∈ (K.map f).vertices := by rw [vertices_map]; exact ⟨v, hv, rfl⟩
    have hfw : f w ∈ (K.map f).vertices := by rw [vertices_map]; exact ⟨w, hw, rfl⟩
    have hdel : (K.map f).deletion {f v} = (K.deletion {v}).map f := by
      rw [← Finset.image_singleton, map_deletion_of_injective f hf]
    have hlk : (K.map f).link {f v} = (K.link {v}).map f := by
      rw [← Finset.image_singleton, map_link_of_injective f hf]
    have hst : (K.map f).closedStar {f w} = (K.closedStar {w}).map f := by
      rw [← Finset.image_singleton, map_closedStar_of_injective f hf]
    refine .shed (f v) (f w) hfv hfw (hdel ▸ ihdl) (hlk ▸ ihlk) ?_
    rw [hdel, hst, heq]

private theorem isSVertexDecomposable_of_map_eq {κ : Type*} [DecidableEq κ]
    {L : PreAbstractSimplicialComplex κ} (hL : IsSVertexDecomposable L) :
    ∀ (K : PreAbstractSimplicialComplex ι) (f : ι → κ),
      Function.Injective f → L = K.map f → IsSVertexDecomposable K := by
  induction hL with
  | bot => intro K f _ heq; exact ((map_eq_bot_iff f).mp heq.symm) ▸ .bot
  | simplex W =>
    intro K f hf heq
    rcases W.eq_empty_or_nonempty with rfl | hW
    · rw [simplex_empty] at heq; exact ((map_eq_bot_iff f).mp heq.symm) ▸ .bot
    · obtain ⟨V, hVK, hVW⟩ := mem_map_iff.mp (heq ▸ self_mem_simplex.mpr hW)
      have hKV : K = simplex V := SetLike.ext fun σ ↦
        ⟨fun hσ ↦ mem_simplex.mpr ⟨(K.isRelLowerSet_faces hσ).1,
          (Finset.image_subset_image_iff hf).mp
            (hVW ▸ (mem_simplex.mp (heq ▸ mem_map_iff.mpr ⟨σ, hσ, rfl⟩)).2)⟩,
         fun hσ ↦ (K.isRelLowerSet_faces hVK).2 (mem_simplex.mp hσ).2 (mem_simplex.mp hσ).1⟩
      exact hKV ▸ .simplex V
  | @shed L w₁ w₂ hw₁ hw₂ _ _ heq ihdl ihlk =>
    intro K f hf hLmap
    subst hLmap
    rw [vertices_map] at hw₁ hw₂
    obtain ⟨v₁, hv₁, rfl⟩ := hw₁
    obtain ⟨v₂, hv₂, rfl⟩ := hw₂
    have hdel : (K.map f).deletion {f v₁} = (K.deletion {v₁}).map f := by
      rw [← Finset.image_singleton, map_deletion_of_injective f hf]
    have hlk : (K.map f).link {f v₁} = (K.link {v₁}).map f := by
      rw [← Finset.image_singleton, map_link_of_injective f hf]
    have hst : (K.map f).closedStar {f v₂} = (K.closedStar {v₂}).map f := by
      rw [← Finset.image_singleton, map_closedStar_of_injective f hf]
    refine .shed v₁ v₂ hv₁ hv₂ (ihdl (K.deletion {v₁}) f hf hdel)
      (ihlk (K.link {v₁}) f hf hlk) ?_
    exact map_injective_of_injective hf (hdel.symm.trans (heq.trans hst))

/-- Injective relabeling preserves and reflects s-vertex-decomposability. -/
@[simp] theorem isSVertexDecomposable_map_iff {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {f : ι → κ} (hf : Function.Injective f) :
    IsSVertexDecomposable (K.map f) ↔ IsSVertexDecomposable K :=
  ⟨fun h ↦ isSVertexDecomposable_of_map_eq h K f hf rfl,
    isSVertexDecomposable_map_of_injective hf⟩

/-- An abstract simplicial complex `K` is **s-vertex-decomposable** when its underlying precomplex
is s-vertex-decomposable. -/
def AbstractSimplicialComplex.IsSVertexDecomposable (K : AbstractSimplicialComplex ι) : Prop :=
  Papers.arxiv_2303_11984.IsSVertexDecomposable K.toPreAbstractSimplicialComplex

/-- Definitional bridge from `AbstractSimplicialComplex.IsSVertexDecomposable` to
`IsSVertexDecomposable`. -/
theorem AbstractSimplicialComplex.isSVertexDecomposable_def
    (K : AbstractSimplicialComplex ι) :
    AbstractSimplicialComplex.IsSVertexDecomposable K ↔
      Papers.arxiv_2303_11984.IsSVertexDecomposable K.toPreAbstractSimplicialComplex := Iff.rfl

/-- Unfolding characterization of `AbstractSimplicialComplex.IsSVertexDecomposable`. -/
theorem AbstractSimplicialComplex.isSVertexDecomposable_iff
    {K : AbstractSimplicialComplex ι} :
    AbstractSimplicialComplex.IsSVertexDecomposable K ↔
      K.toPreAbstractSimplicialComplex = ⊥ ∨
        (∃ V : Finset ι, K.toPreAbstractSimplicialComplex = simplex V) ∨
        ∃ v ∈ K.toPreAbstractSimplicialComplex.vertices,
          ∃ w ∈ K.toPreAbstractSimplicialComplex.vertices,
            Papers.arxiv_2303_11984.IsSVertexDecomposable
              (K.toPreAbstractSimplicialComplex.deletion {v}) ∧
            Papers.arxiv_2303_11984.IsSVertexDecomposable
              (K.toPreAbstractSimplicialComplex.link {v}) ∧
            K.toPreAbstractSimplicialComplex.deletion {v} =
              K.toPreAbstractSimplicialComplex.closedStar {w} :=
  Papers.arxiv_2303_11984.isSVertexDecomposable_iff

/-- The underlying precomplex of `K` is s-vertex-decomposable iff `K` is. -/
@[simp, grind =] theorem toPreAbstractSimplicialComplex_isSVertexDecomposable
    (K : AbstractSimplicialComplex ι) :
    Papers.arxiv_2303_11984.IsSVertexDecomposable K.toPreAbstractSimplicialComplex ↔
      AbstractSimplicialComplex.IsSVertexDecomposable K := Iff.rfl

end SVertexDecomposable

/-! ### 3. Independence complexes of forests and counterexample to the converse -/

section ForestAndCounterexample

private theorem indepComplex_isSVertexDecomposable_of_isAcyclic_aux :
    ∀ (n : ℕ) {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V},
      Nat.card V ≤ n → G.IsAcyclic →
      IsSVertexDecomposable G.indepComplex.toPreAbstractSimplicialComplex := by
  intro n
  induction n with
  | zero =>
    intro V _ _ G hcard _
    have hempty : IsEmpty V := by
      by_contra hne
      rw [not_isEmpty_iff] at hne
      have hpos : 0 < Nat.card V := Nat.card_pos
      omega
    have hbot : G.indepComplex.toPreAbstractSimplicialComplex = ⊥ :=
      eq_bot_iff.mpr fun σ hσ ↦ by
        obtain ⟨v, _⟩ := (G.indepComplex.toPreAbstractSimplicialComplex.isRelLowerSet_faces hσ).1
        exact (IsEmpty.false v).elim
    exact hbot ▸ .bot
  | succ n ih =>
    intro V _ _ G hcard hG
    by_cases hbot : G = ⊥
    · subst hbot
      let _ : Fintype V := Fintype.ofFinite V
      have htop : (⊥ : SimpleGraph V).indepComplex.toPreAbstractSimplicialComplex =
          simplex (Finset.univ : Finset V) := by
        rw [SimpleGraph.indepComplex_bot,
          AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex, simplex_univ]
      exact htop ▸ .simplex Finset.univ
    · obtain ⟨a, b, hadj_ab⟩ : ∃ a b : V, G.Adj a b := by
        by_contra hno
        push Not at hno
        exact hbot (SimpleGraph.ext (funext fun x ↦ funext fun y ↦
          propext ⟨fun h ↦ (hno x y h).elim, fun h ↦ h.elim⟩))
      let c : G.ConnectedComponent := G.connectedComponentMk a
      have ha_c : a ∈ c := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
      have hb_c : b ∈ c := c.mem_supp_of_adj_mem_supp ha_c hadj_ab
      have hnt : Nontrivial c := ⟨⟨⟨a, ha_c⟩, ⟨b, hb_c⟩, fun h ↦
        hadj_ab.ne (congrArg Subtype.val h)⟩⟩
      let _ : Fintype c := Fintype.ofFinite c
      classical
      have hT : c.toSimpleGraph.IsTree := hG.isTree_connectedComponent c
      obtain ⟨l₀, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨v₀, hadj_c, huniq_c⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
      let l : V := l₀.1
      let v : V := v₀.1
      have hadj : G.Adj l v := (c.toSimpleGraph_adj l₀.2 v₀.2).mp hadj_c
      have huniq : ∀ u : V, G.Adj l u → u = v := by
        intro u hlu
        have hu_c : u ∈ c := c.mem_supp_of_adj_mem_supp l₀.2 hlu
        have hc_adj : c.toSimpleGraph.Adj l₀ ⟨u, hu_c⟩ :=
          (c.toSimpleGraph_adj l₀.2 hu_c).mpr hlu
        exact congrArg Subtype.val (huniq_c ⟨u, hu_c⟩ hc_adj)
      have hnbr : G.neighborSet l = {v} := by
        ext u
        simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
        exact ⟨huniq u, fun h ↦ h ▸ hadj⟩
      let K := G.indepComplex.toPreAbstractSimplicialComplex
      have hvK : v ∈ K.vertices := by
        rw [mem_vertices, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
        exact G.indepComplex.singleton_mem v
      have hlK : l ∈ K.vertices := by
        rw [mem_vertices, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
        exact G.indepComplex.singleton_mem l
      have hdel_eq : K.deletion {v} = K.closedStar {l} := by
        rw [indepComplex_deletion_singleton, indepComplex_closedStar_singleton, hnbr]
      have hlt_del : Nat.card ({v}ᶜ : Set V) ≤ n := by
        have hss : ({v}ᶜ : Set V) ⊂ Set.univ :=
          ⟨Set.subset_univ _, fun hsub ↦ (hsub (Set.mem_univ v)) rfl⟩
        have hlt := Set.ncard_lt_ncard hss (Set.toFinite Set.univ)
        rw [Set.ncard_univ, ← Nat.card_coe_set_eq] at hlt
        omega
      have hlt_lk : Nat.card ((closedNeighborSet G v)ᶜ : Set V) ≤ n := by
        have hss : (closedNeighborSet G v)ᶜ ⊂ Set.univ :=
          ⟨Set.subset_univ _, fun hsub ↦ (hsub (Set.mem_univ v)) (self_mem_closedNeighborSet G v)⟩
        have hlt := Set.ncard_lt_ncard hss (Set.toFinite Set.univ)
        rw [Set.ncard_univ, ← Nat.card_coe_set_eq] at hlt
        omega
      have hdl : IsSVertexDecomposable (K.deletion {v}) := by
        rw [indepComplex_deletion_singleton, isSVertexDecomposable_map_iff Subtype.val_injective]
        exact ih hlt_del (hG.induce _)
      have hlk : IsSVertexDecomposable (K.link {v}) := by
        rw [indepComplex_link_singleton, isSVertexDecomposable_map_iff Subtype.val_injective]
        exact ih hlt_lk (hG.induce _)
      exact .shed v l hvK hlK hdl hlk hdel_eq

/-- The independence complex of every finite acyclic simple graph (forest) is
s-vertex-decomposable. -/
theorem theorem_3_2_forest_s_vertex_decomposable {V : Type*} [DecidableEq V] [Finite V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) :
    IsSVertexDecomposable G.indepComplex.toPreAbstractSimplicialComplex :=
  indepComplex_isSVertexDecomposable_of_isAcyclic_aux (Nat.card V) le_rfl hG

/-- Abstract-complex form: `G.indepComplex` is s-vertex-decomposable for any finite forest `G`. -/
theorem theorem_3_2_forest_abstract_s_vertex_decomposable {V : Type*} [DecidableEq V] [Finite V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) :
    AbstractSimplicialComplex.IsSVertexDecomposable G.indepComplex :=
  theorem_3_2_forest_s_vertex_decomposable hG

/-- The 4-vertex graph consisting of a triangle `{0, 1, 2}` and a pendant edge `{0, 3}`. -/
def counterexampleGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun x h ↦ by fin_cases x <;> simp at h⟩

/-- Definitional formula for `counterexampleGraph`. -/
theorem counterexampleGraph_def :
    counterexampleGraph =
      { Adj := fun u v ↦ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
        symm := ⟨fun _ _ h ↦ by tauto⟩
        loopless := ⟨fun x h ↦ by fin_cases x <;> simp at h⟩ } := by rfl

/-- Adjacency characterization for `counterexampleGraph`. -/
@[simp] theorem counterexampleGraph_adj {u v : Fin 4} :
    counterexampleGraph.Adj u v ↔
      (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := Iff.rfl

/-- `counterexampleGraph` contains the 3-cycle `0 - 1 - 2 - 0` and hence is not acyclic. -/
theorem not_isAcyclic_counterexampleGraph : ¬ counterexampleGraph.IsAcyclic := by
  rw [SimpleGraph.not_isAcyclic_iff_exists_isCycle]
  have h01 : counterexampleGraph.Adj 0 1 := by simp
  have h12 : counterexampleGraph.Adj 1 2 := by simp
  have h20 : counterexampleGraph.Adj 2 0 := by simp
  refine ⟨0, .cons h01 (.cons h12 (.cons h20 .nil)), ?_⟩
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨SimpleGraph.Walk.IsPath.mk ⟨by simp [SimpleGraph.Walk.edges]⟩
    (by simp [SimpleGraph.Walk.support]), ?_⟩
  simp

/-- Despite not being a forest, `counterexampleGraph.indepComplex` is s-vertex-decomposable. -/
theorem isSVertexDecomposable_indepComplex_counterexampleGraph :
    IsSVertexDecomposable counterexampleGraph.indepComplex.toPreAbstractSimplicialComplex := by
  let K := counterexampleGraph.indepComplex.toPreAbstractSimplicialComplex
  have hv0 : (0 : Fin 4) ∈ K.vertices := by
    rw [mem_vertices, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
    exact counterexampleGraph.indepComplex.singleton_mem 0
  have hv3 : (3 : Fin 4) ∈ K.vertices := by
    rw [mem_vertices, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
    exact counterexampleGraph.indepComplex.singleton_mem 3
  have hdel0_st3 : K.deletion {0} = K.closedStar {3} := by
    refine SetLike.ext fun σ ↦ ?_
    rw [mem_indepComplex_deletion_singleton, mem_indepComplex_closedStar_singleton]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h u hu hadj ↦ ?_, fun h u hu h0 ↦ ?_⟩
    · have hu0 : u ≠ 0 := fun heq ↦ h hu heq
      rw [SimpleGraph.mem_neighborSet, counterexampleGraph_adj] at hadj
      rcases hadj with ⟨h30, _⟩ | ⟨rfl, _⟩ | ⟨h31, _⟩ | ⟨h32, _⟩
      · exact absurd h30 (by decide)
      · exact hu0 rfl
      · exact absurd h31 (by decide)
      · exact absurd h32 (by decide)
    · subst h0
      exact h hu (by simp)
  have hlk0 : K.link {0} = ⊥ := by
    refine eq_bot_iff.mpr fun σ hσ ↦ ?_
    obtain ⟨⟨u, hu⟩, _, hsub⟩ := mem_indepComplex_link_singleton.mp hσ
    have hmem : u ∈ closedNeighborSet counterexampleGraph 0 := by
      fin_cases u <;> simp
    exact hsub hu hmem
  have hv1_del : (1 : Fin 4) ∈ (K.deletion {0}).vertices := by
    rw [vertices_deletion_singleton]
    refine Set.mem_sdiff_singleton.mpr ⟨?_, by decide⟩
    rw [mem_vertices, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
    exact counterexampleGraph.indepComplex.singleton_mem 1
  have hv2_del : (2 : Fin 4) ∈ (K.deletion {0}).vertices := by
    rw [vertices_deletion_singleton]
    refine Set.mem_sdiff_singleton.mpr ⟨?_, by decide⟩
    rw [mem_vertices, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
    exact counterexampleGraph.indepComplex.singleton_mem 2
  have hdel_1_eq : (K.deletion {0}).deletion {1} = simplex {2, 3} := by
    refine SetLike.ext fun σ ↦ ?_
    rw [mem_deletion, mem_indepComplex_deletion_singleton, mem_simplex, Finset.singleton_subset_iff]
    refine ⟨fun ⟨⟨hσne, hind, h0⟩, h1⟩ ↦ ⟨hσne, fun x hx ↦ ?_⟩,
      fun ⟨hσne, hsub⟩ ↦ ⟨⟨hσne, fun x hx y hy hne hadj ↦ ?_, fun x hx heq ↦ ?_⟩, ?_⟩⟩
    · have hx0 : x ≠ 0 := fun heq ↦ h0 hx heq
      have hx1 : x ≠ 1 := fun heq ↦ h1 (heq ▸ hx)
      fin_cases x <;> simp_all
    · have hxs := hsub hx
      have hys := hsub hy
      fin_cases x <;> fin_cases y <;> simp_all
    · subst heq
      have := hsub hx
      simp at this
    · intro h1
      have := hsub h1
      simp at this
  have hst_2_eq : (K.deletion {0}).closedStar {2} = simplex {2, 3} := by
    refine SetLike.ext fun σ ↦ ?_
    rw [mem_closedStar_nonempty, mem_indepComplex_deletion_singleton, mem_simplex]
    refine ⟨fun ⟨hσne, _, hind, h0⟩ ↦ ⟨hσne, fun x hx ↦ ?_⟩, fun ⟨hσne, hsub⟩ ↦ ?_⟩
    · have hx0 : x ≠ 0 := fun heq ↦ h0 (Finset.mem_union_left _ hx) heq
      by_cases hx1 : x = 1
      · subst hx1
        exact absurd (hind (Finset.mem_coe.mpr (Finset.mem_union_left _ hx))
          (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_singleton_self 2)))
          (by decide)) (by simp)
      · fin_cases x <;> simp_all
    · refine ⟨hσne, hσne.mono Finset.subset_union_left, fun x hx y hy hne hadj ↦ ?_,
        fun x hx h0 ↦ ?_⟩
      · simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union, Set.mem_singleton_iff,
          Finset.mem_coe] at hx hy
        rcases hx with hxσ | rfl <;> rcases hy with hyσ | rfl
        · have hxs := hsub hxσ; have hys := hsub hyσ
          fin_cases x <;> fin_cases y <;> simp_all
        · have hxs := hsub hxσ; fin_cases x <;> simp_all
        · have hys := hsub hyσ; fin_cases y <;> simp_all
        · exact hne rfl
      · subst h0
        rcases Finset.mem_union.mp hx with hxσ | hx2
        · have := hsub hxσ; simp at this
        · simp at hx2
  have hlk_1_eq : (K.deletion {0}).link {1} = simplex {3} := by
    refine SetLike.ext fun σ ↦ ?_
    rw [mem_link_nonempty, mem_indepComplex_deletion_singleton,
      Finset.disjoint_singleton_right, mem_simplex]
    refine ⟨fun ⟨hσne, h1, _, hind, h0⟩ ↦ ⟨hσne, fun x hx ↦ ?_⟩, fun ⟨hσne, hsub⟩ ↦ ?_⟩
    · have hx0 : x ≠ 0 := fun heq ↦ h0 (Finset.mem_union_left _ hx) heq
      have hx1 : x ≠ 1 := fun heq ↦ h1 (heq ▸ hx)
      by_cases hx2 : x = 2
      · subst hx2
        exact absurd (hind (Finset.mem_coe.mpr (Finset.mem_union_left _ hx))
          (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_singleton_self 1)))
          (by decide)) (by simp)
      · fin_cases x <;> simp_all
    · refine ⟨hσne, fun h1 ↦ by have := hsub h1; simp at this,
        hσne.mono Finset.subset_union_left, fun x hx y hy hne hadj ↦ ?_, fun x hx h0 ↦ ?_⟩
      · simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union, Set.mem_singleton_iff,
          Finset.mem_coe] at hx hy
        rcases hx with hxσ | rfl <;> rcases hy with hyσ | rfl
        · have hxs := hsub hxσ; have hys := hsub hyσ
          fin_cases x <;> fin_cases y <;> simp_all
        · have hxs := hsub hxσ; fin_cases x <;> simp_all
        · have hys := hsub hyσ; fin_cases y <;> simp_all
        · exact hne rfl
      · subst h0
        rcases Finset.mem_union.mp hx with hxσ | hx1
        · have := hsub hxσ; simp at this
        · simp at hx1
  have hdl0 : IsSVertexDecomposable (K.deletion {0}) :=
    .shed 1 2 hv1_del hv2_del (hdel_1_eq ▸ .simplex {2, 3}) (hlk_1_eq ▸ .simplex {3})
      (hdel_1_eq.trans hst_2_eq.symm)
  exact .shed 0 3 hv0 hv3 hdl0 (hlk0 ▸ .bot) hdel0_st3

/-- There exists a finite graph that is not acyclic (not a forest) whose independence complex is
nevertheless s-vertex-decomposable. -/
theorem rem_3_3_counterexample :
    ∃ G : SimpleGraph (Fin 4), ¬ G.IsAcyclic ∧
      IsSVertexDecomposable G.indepComplex.toPreAbstractSimplicialComplex :=
  ⟨counterexampleGraph, not_isAcyclic_counterexampleGraph,
    isSVertexDecomposable_indepComplex_counterexampleGraph⟩

end ForestAndCounterexample

/-! ### 4. Disconnected s-vertex-decomposable complexes and vertex-decomposability -/

section DisconnectedAndVertexDecomposable

variable {ι : Type*} [DecidableEq ι]

/-- A nonvoid, disconnected s-vertex-decomposable simplicial complex splits as the disjoint union
of a closed star `K.closedStar {w}` (which is connected) and an isolated vertex `simplex {v}`. -/
theorem prop_3_4_non_connected {K : PreAbstractSimplicialComplex ι}
    (hne : K ≠ ⊥) (hsvd : IsSVertexDecomposable K) (hnc : ¬ K.IsConnected) :
    ∃ v ∈ K.vertices, ∃ w ∈ K.vertices,
      K = K.closedStar {w} ⊔ simplex {v} ∧
      Disjoint (K.closedStar {w}).vertices ({v} : Set ι) := by
  cases hsvd with
  | bot => exact (hne rfl).elim
  | simplex V =>
    rcases V.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact (hne simplex_empty).elim
    · exact (hnc (isCone_simplex ha).isConnected).elim
  | shed v w hv hw hdl hlk heq =>
    have hsup : K = K.closedStar {v} ⊔ K.closedStar {w} := by
      rw [← heq, closedStar_sup_deletion]
    have hinf_eq : K.closedStar {v} ⊓ K.closedStar {w} = K.link {v} := by
      rw [← heq, closedStar_inf_deletion_singleton]
    have hlk_bot : K.link {v} = ⊥ := by
      by_contra hlk_ne
      have hconn : K.IsConnected := by
        rw [hsup]
        exact (isConnected_sup_iff_inf_ne_bot (isConnected_closedStar_singleton hv)
          (isConnected_closedStar_singleton hw)).mpr (hinf_eq ▸ hlk_ne)
      exact hnc hconn
    have hst_v : K.closedStar {v} = simplex {v} :=
      closedStar_singleton_eq_simplex_singleton_of_link_eq_bot hv hlk_bot
    have hK_eq : K = K.closedStar {w} ⊔ simplex {v} := by
      nth_rw 1 [hsup]
      rw [hst_v, sup_comm]
    have hdis : Disjoint (K.closedStar {w}).vertices ({v} : Set ι) := by
      rw [← Finset.coe_singleton v, ← vertices_simplex {v},
        ← inf_eq_bot_iff_disjoint_vertices, inf_comm, ← hst_v, hinf_eq, hlk_bot]
    exact ⟨v, hv, w, hw, hK_eq, hdis⟩

/-- When `K = K.closedStar {w} ⊔ simplex {v}` with `v ∉ (K.closedStar {w}).vertices`, the link
`K.link {v}` is void (`⊥`). -/
theorem link_singleton_eq_bot_of_eq_closedStar_sup_simplex {K : PreAbstractSimplicialComplex ι}
    {v w : ι} (hK : K = K.closedStar {w} ⊔ simplex {v})
    (hdis : Disjoint (K.closedStar {w}).vertices ({v} : Set ι)) : K.link {v} = ⊥ := by
  refine eq_bot_iff.mpr fun σ hσ ↦ ?_
  obtain ⟨hσne, hσdis, hσv⟩ := mem_link_nonempty.mp hσ
  have hv_not : v ∉ (K.closedStar {w}).vertices :=
    Set.disjoint_right.mp hdis (Set.mem_singleton v)
  have hmem : σ ∪ {v} ∈ K.closedStar {w} ⊔ simplex {v} := hK ▸ hσv
  rcases mem_sup.mp hmem with hcw | hsimp
  · exact (hv_not (mem_vertices_of_mem hcw (Finset.mem_union_right _
      (Finset.mem_singleton_self v)))).elim
  · obtain ⟨x, hx⟩ := hσne
    have hxv : x = v := Finset.mem_singleton.mp
      ((mem_simplex.mp hsimp).2 (Finset.mem_union_left _ hx))
    exact Finset.disjoint_singleton_right.mp hσdis (hxv ▸ hx)

/-- When `K = K.closedStar {w} ⊔ simplex {v}` with `v ∉ (K.closedStar {w}).vertices`, the
deletion `K.deletion {v}` equals `K.closedStar {w}`. -/
theorem deletion_singleton_eq_closedStar_of_eq_closedStar_sup_simplex
    {K : PreAbstractSimplicialComplex ι} {v w : ι} (hK : K = K.closedStar {w} ⊔ simplex {v})
    (hdis : Disjoint (K.closedStar {w}).vertices ({v} : Set ι)) :
    K.deletion {v} = K.closedStar {w} := by
  have hv_not : v ∉ (K.closedStar {w}).vertices :=
    Set.disjoint_right.mp hdis (Set.mem_singleton v)
  refine SetLike.ext fun σ ↦ ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩
  · obtain ⟨hσK, hvσ⟩ := mem_deletion.mp hσ
    rw [Finset.singleton_subset_iff] at hvσ
    have hmem : σ ∈ K.closedStar {w} ⊔ simplex {v} := hK ▸ hσK
    rcases mem_sup.mp hmem with hcw | hsimp
    · exact hcw
    · obtain ⟨hσne, hσsub⟩ := mem_simplex.mp hsimp
      rw [hσne.subset_singleton_iff.mp hσsub] at hvσ
      exact (hvσ (Finset.mem_singleton_self v)).elim
  · refine mem_deletion.mpr ⟨hK ▸ mem_sup.mpr (Or.inl hσ), ?_⟩
    rw [Finset.singleton_subset_iff]
    exact fun hvσ ↦ hv_not (mem_vertices_of_mem hσ hvσ)

/-- If `K.deletion {v} = K.closedStar {w}` for active vertices `v, w ∈ K.vertices`, then
`v ≠ w`, `K.link {w} = K.deletion {v} ⊓ K.deletion {w}`, and `K.link {v} ≤ K.link {w}`. -/
theorem lemma_3_5_link_inclusion {K : PreAbstractSimplicialComplex ι} {v w : ι}
    (hv : v ∈ K.vertices) (hw : w ∈ K.vertices) (heq : K.deletion {v} = K.closedStar {w}) :
    v ≠ w ∧ K.link {w} = K.deletion {v} ⊓ K.deletion {w} ∧ K.link {v} ≤ K.link {w} := by
  have hne : v ≠ w := by
    have hw_st : ({w} : Finset ι) ∈ K.closedStar {w} := by
      refine mem_closedStar.mpr ⟨mem_vertices.mp hw, ?_⟩
      simpa using mem_vertices.mp hw
    rw [← heq, mem_deletion, Finset.singleton_subset_iff, Finset.mem_singleton] at hw_st
    exact fun h ↦ hw_st.2 h
  have hlk_w : K.link {w} = K.deletion {v} ⊓ K.deletion {w} := by
    rw [← closedStar_inf_deletion_singleton, heq]
  have hle : K.link {v} ≤ K.link {w} := by
    rw [hlk_w]
    refine le_inf (link_le_deletion_of_nonempty (Finset.singleton_nonempty v)) fun σ hσ ↦ ?_
    obtain ⟨hσK, _, hσv⟩ := mem_link.mp hσ
    refine mem_deletion.mpr ⟨hσK, ?_⟩
    rw [Finset.singleton_subset_iff]
    intro hwσ
    have hvw_mem : ({v, w} : Finset ι) ∈ K := (K.isRelLowerSet_faces hσv).2
      (Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_singleton_self v))
        (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hwσ)))
      (Finset.insert_nonempty v {w})
    have hv_st : ({v} : Finset ι) ∈ K.closedStar {w} :=
      mem_closedStar.mpr ⟨mem_vertices.mp hv, by simpa [Finset.union_comm] using hvw_mem⟩
    rw [← heq, mem_deletion, Finset.singleton_subset_iff] at hv_st
    exact hv_st.2 (Finset.mem_singleton_self v)
  exact ⟨hne, hlk_w, hle⟩

/-- Distinctness projection of the link-inclusion lemma. -/
theorem ne_of_deletion_eq_closedStar {K : PreAbstractSimplicialComplex ι} {v w : ι}
    (hv : v ∈ K.vertices) (hw : w ∈ K.vertices) (heq : K.deletion {v} = K.closedStar {w}) :
    v ≠ w :=
  (lemma_3_5_link_inclusion hv hw heq).1

/-- Link-intersection projection of the link-inclusion lemma. -/
theorem link_eq_deletion_inf_deletion_of_deletion_eq_closedStar
    {K : PreAbstractSimplicialComplex ι} {v w : ι}
    (hv : v ∈ K.vertices) (hw : w ∈ K.vertices) (heq : K.deletion {v} = K.closedStar {w}) :
    K.link {w} = K.deletion {v} ⊓ K.deletion {w} :=
  (lemma_3_5_link_inclusion hv hw heq).2.1

/-- Link-inclusion projection of the link-inclusion lemma. -/
theorem link_le_link_of_deletion_eq_closedStar {K : PreAbstractSimplicialComplex ι} {v w : ι}
    (hv : v ∈ K.vertices) (hw : w ∈ K.vertices) (heq : K.deletion {v} = K.closedStar {w}) :
    K.link {v} ≤ K.link {w} :=
  (lemma_3_5_link_inclusion hv hw heq).2.2

/-- Every s-vertex-decomposable simplicial precomplex is nonpure vertex-decomposable. -/
theorem prop_3_6_isVertexDecomposable {K : PreAbstractSimplicialComplex ι}
    (hK : IsSVertexDecomposable K) : IsVertexDecomposable K := by
  induction hK with
  | bot => exact .bot
  | simplex V => exact .simplex V
  | @shed K v w hv hw _ _ heq ihdl ihlk =>
    refine .shed v hv ihdl ihlk fun σ hσlk hσdl ↦ ?_
    have hle := link_le_link_of_deletion_eq_closedStar hv hw heq
    obtain ⟨_, hdis, hσw⟩ := mem_link.mp (hle hσlk.mem)
    have hwσ : w ∉ σ := Finset.disjoint_singleton_right.mp hdis
    have hins_mem : insert w σ ∈ K.deletion {v} := by
      rw [heq]
      refine mem_closedStar.mpr ⟨?_, ?_⟩
      · rw [Finset.insert_eq, Finset.union_comm]
        exact hσw
      · have hEq : insert w σ ∪ {w} = insert w σ := by ext x; simp
        rw [hEq, Finset.insert_eq, Finset.union_comm]
        exact hσw
    have heq_ins : insert w σ = σ :=
      hσdl.eq_of_subset hins_mem (Finset.subset_insert w σ)
    exact hwσ (heq_ins ▸ Finset.mem_insert_self w σ)

/-- Every s-vertex-decomposable abstract simplicial complex is nonpure vertex-decomposable. -/
theorem abstract_isVertexDecomposable_of_isSVertexDecomposable
    {K : AbstractSimplicialComplex ι}
    (hK : AbstractSimplicialComplex.IsSVertexDecomposable K) :
    AbstractSimplicialComplex.IsVertexDecomposable K :=
  (AbstractSimplicialComplex.isVertexDecomposable_def K).mpr (prop_3_6_isVertexDecomposable hK)

end DisconnectedAndVertexDecomposable

end Papers.arxiv_2303_11984

end
