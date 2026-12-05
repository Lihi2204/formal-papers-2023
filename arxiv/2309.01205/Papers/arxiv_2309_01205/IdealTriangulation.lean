module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Xu, Chao Zheng, "Rigidity and
   deformation of generalized sphere packings on 3-dimensional manifolds with boundary",
   arXiv:2309.01205, https://arxiv.org/abs/2309.01205. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Homotopy
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.ZeroDimensional
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Link

/-!
# Ideal 3-Manifold Triangulations, Vertex Boundary Links, and Discrete Gauss–Bonnet

Combinatorial topology of ideally triangulated compact 3-dimensional manifolds with boundary on
`AbstractSimplicialComplex`, modeled on `TauCeti`'s simplicial complex and combinatorial manifold
library: vertex boundary links, combinatorial 2-manifold and pure 3-dimensional structure, edge
incidence in combinatorial 1-spheres and triangulated closed surfaces, finite simplicial face
counts, Euler characteristic of boundary components, and the discrete Gauss–Bonnet identity.

## Main declarations

- `Papers.arxiv_2309_01205.boundaryLink`, `Papers.arxiv_2309_01205.boundaryLink_def`,
  `Papers.arxiv_2309_01205.mem_boundaryLink_iff`: vertex link complex $\Sigma_i$ at a
  hyper-ideal vertex $i$.
- `Papers.arxiv_2309_01205.IsIdealThreeManifoldTriangulation`,
  `Papers.arxiv_2309_01205.isIdealThreeManifoldTriangulation_iff`,
  `Papers.arxiv_2309_01205.isCombinatorialManifold_boundaryLink`,
  `Papers.arxiv_2309_01205.isPure_boundaryLink`,
  `Papers.arxiv_2309_01205.card_le_three_of_mem_boundaryLink`,
  `Papers.arxiv_2309_01205.card_le_four_of_mem`,
  `Papers.arxiv_2309_01205.isPure_three`: typeclass for an ideal 3-manifold triangulation whose
  vertex links are nonempty connected closed combinatorial 2-manifolds, together with purity and
  simplex-dimension consequences.
- `Papers.arxiv_2309_01205.isCombinatorialSphere_link_singleton_of_one`,
  `Papers.arxiv_2309_01205.isCombinatorialSphere_link_edge_boundaryLink`,
  `Papers.arxiv_2309_01205.exists_two_opposite_vertices_of_edge_boundaryLink`,
  `Papers.arxiv_2309_01205.exists_two_triangles_containing_edge_boundaryLink`: every vertex link
  in a combinatorial 1-sphere is a combinatorial 0-sphere, so every edge in a boundary link
  belongs to exactly two boundary triangles.
- `Papers.arxiv_2309_01205.tetrahedra`, `Papers.arxiv_2309_01205.boundaryVertices`,
  `Papers.arxiv_2309_01205.boundaryEdges`, `Papers.arxiv_2309_01205.boundaryTriangles`,
  `Papers.arxiv_2309_01205.vertexTetraDegree`, `Papers.arxiv_2309_01205.boundaryEulerChar`,
  `Papers.arxiv_2309_01205.boundarySurfaceComplex`,
  `Papers.arxiv_2309_01205.eulerChar_realization_boundarySurfaceComplex`: finite face collections,
  tetrahedral vertex degree $d_i$, Euler characteristic $\chi(\Sigma_i)$, and realization
  identification.
- `Papers.arxiv_2309_01205.two_mul_card_boundaryEdges_eq_three_mul_card_boundaryTriangles`,
  `Papers.arxiv_2309_01205.two_mul_boundaryEulerChar_eq`,
  `Papers.arxiv_2309_01205.discrete_gauss_bonnet_identity`: surface handshaking identity,
  $2\chi(\Sigma_i) = 2\lvert V_i\rvert - d_i$, and the discrete Gauss–Bonnet formula for the
  combinatorial scalar curvature.
- `Papers.arxiv_2309_01205.instIsIdealThreeManifoldTriangulationStandardFourSimplexBoundary`,
  `Papers.arxiv_2309_01205.vertexTetraDegree_standardFourSimplexBoundary`,
  `Papers.arxiv_2309_01205.boundaryEulerChar_standardFourSimplexBoundary`,
  `Papers.arxiv_2309_01205.not_isIdealThreeManifoldTriangulation_top_fin4`: positive and negative
  `[Nontrivial]` witnesses on `Fin 5` and `Fin 4`.

## Source correspondence

- `tangential_sphere_packing.tex`:
  - Section 1 (lines 101–129): `boundaryLink`, `IsIdealThreeManifoldTriangulation`, `tetrahedra`,
    `boundaryVertices`, `boundaryEdges`, `boundaryTriangles`.
  - Section 1, `\label{Def: CSC}` (lines 166–182): `boundaryEulerChar`,
    `two_mul_boundaryEulerChar_eq`, `discrete_gauss_bonnet_identity`.
  - Section 5 (lines 959–964): `vertexTetraDegree`, `vertexTetraDegree_eq_card_boundaryTriangles`,
    `vertexTetraDegree_pos`.
-/

@[expose] public section

namespace Papers.arxiv_2309_01205

/-! ### 1. Vertex boundary links and ideal 3-manifold triangulations -/

section BoundaryLink

/-- The **vertex boundary link** $\Sigma_i$ of a vertex `i` in an abstract simplicial complex `K`,
defined as the simplicial link of `{i}` inside `K`. -/
def boundaryLink {V : Type*} [DecidableEq V] (K : AbstractSimplicialComplex V) (i : V) :
    PreAbstractSimplicialComplex V :=
  PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {i}

/-- Definitional equation for `boundaryLink`. -/
theorem boundaryLink_def {V : Type*} [DecidableEq V] (K : AbstractSimplicialComplex V) (i : V) :
    boundaryLink K i = PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {i} :=
  rfl

/-- A finset `ρ` belongs to `boundaryLink K i` iff `ρ ∈ K`, `i ∉ ρ`, and `insert i ρ ∈ K`. -/
@[simp, grind =]
theorem mem_boundaryLink_iff {V : Type*} [DecidableEq V] {K : AbstractSimplicialComplex V}
    {i : V} {ρ : Finset V} :
    ρ ∈ boundaryLink K i ↔ ρ ∈ K ∧ i ∉ ρ ∧ insert i ρ ∈ K := by
  rw [boundaryLink_def, PreAbstractSimplicialComplex.mem_link,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    Finset.disjoint_singleton_right, Finset.union_singleton]

/-- An **ideal 3-manifold triangulation** on vertex set `V` is an abstract simplicial complex `K`
such that every vertex link `boundaryLink K i` is nonempty, connected in its 1-skeleton, and has
combinatorial 1-spheres as its own vertex links (making each `boundaryLink K i` a closed
combinatorial 2-manifold). -/
class IsIdealThreeManifoldTriangulation {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) : Prop where
  /-- Every vertex boundary link is nonvoid. -/
  boundaryLink_ne_bot (i : V) : boundaryLink K i ≠ ⊥
  /-- Every vertex link inside a vertex boundary link is a combinatorial 1-sphere. -/
  isCombinatorialSphere_link_boundaryLink (i j : V) :
    ({j} : Finset V) ∈ boundaryLink K i →
    PreAbstractSimplicialComplex.IsCombinatorialSphere
      (PreAbstractSimplicialComplex.link (boundaryLink K i) {j}) 1
  /-- Every vertex boundary link is connected by edges. -/
  boundaryLink_connected (i j₁ j₂ : V) :
    ({j₁} : Finset V) ∈ boundaryLink K i →
    ({j₂} : Finset V) ∈ boundaryLink K i →
    Relation.ReflTransGen
      (fun u v ↦ u ≠ v ∧ ({u, v} : Finset V) ∈ boundaryLink K i) j₁ j₂

/-- Unfolding characterization of `IsIdealThreeManifoldTriangulation`. -/
@[simp, grind =]
theorem isIdealThreeManifoldTriangulation_iff {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} :
    IsIdealThreeManifoldTriangulation K ↔
      (∀ i : V, boundaryLink K i ≠ ⊥) ∧
      (∀ i j : V, ({j} : Finset V) ∈ boundaryLink K i →
        PreAbstractSimplicialComplex.IsCombinatorialSphere
          (PreAbstractSimplicialComplex.link (boundaryLink K i) {j}) 1) ∧
      (∀ i j₁ j₂ : V, ({j₁} : Finset V) ∈ boundaryLink K i →
        ({j₂} : Finset V) ∈ boundaryLink K i →
        Relation.ReflTransGen
          (fun u v ↦ u ≠ v ∧ ({u, v} : Finset V) ∈ boundaryLink K i) j₁ j₂) :=
  ⟨fun h ↦ ⟨h.boundaryLink_ne_bot, h.isCombinatorialSphere_link_boundaryLink,
      h.boundaryLink_connected⟩,
   fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- In an ideal 3-manifold triangulation, each vertex boundary link is a combinatorial
2-manifold. -/
theorem isCombinatorialManifold_boundaryLink {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K] (i : V) :
    PreAbstractSimplicialComplex.IsCombinatorialManifold (boundaryLink K i) 2 :=
  PreAbstractSimplicialComplex.isCombinatorialManifold_succ_iff.mpr fun j hj ↦
    Or.inl (IsIdealThreeManifoldTriangulation.isCombinatorialSphere_link_boundaryLink i j hj)

/-- In an ideal 3-manifold triangulation, each vertex boundary link is pure of dimension 2. -/
theorem isPure_boundaryLink {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K] (i : V) :
    PreAbstractSimplicialComplex.IsPure (boundaryLink K i) 2 :=
  (isCombinatorialManifold_boundaryLink K i).isPure

/-- Every face of a vertex boundary link in an ideal 3-manifold triangulation has at most 3
vertices. -/
theorem card_le_three_of_mem_boundaryLink {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} [IsIdealThreeManifoldTriangulation K]
    {i : V} {ρ : Finset V} (hρ : ρ ∈ boundaryLink K i) : ρ.card ≤ 3 :=
  (isPure_boundaryLink K i).card_le hρ

private theorem erase_mem_boundaryLink_of_mem {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} {σ : Finset V} {i : V}
    (hσ : σ ∈ K) (hi : i ∈ σ) (hne : (σ.erase i).Nonempty) :
    σ.erase i ∈ boundaryLink K i := by
  refine mem_boundaryLink_iff.mpr ⟨?_, Finset.notMem_erase i σ, ?_⟩
  · exact (K.isRelLowerSet_faces hσ).2 (Finset.erase_subset i σ) hne
  · rwa [Finset.insert_erase hi]

/-- Every face of an ideal 3-manifold triangulation has at most 4 vertices. -/
theorem card_le_four_of_mem {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} [IsIdealThreeManifoldTriangulation K]
    {σ : Finset V} (hσ : σ ∈ K) : σ.card ≤ 4 := by
  obtain ⟨i, hi⟩ := (K.isRelLowerSet_faces hσ).1
  rcases (σ.erase i).eq_empty_or_nonempty with herase | hne
  · have hσ_eq : σ = {i} := by
      rw [← Finset.insert_erase hi, herase, Finset.insert_empty]
    rw [hσ_eq, Finset.card_singleton]
    omega
  · have hcard := card_le_three_of_mem_boundaryLink (erase_mem_boundaryLink_of_mem hσ hi hne)
    rw [Finset.card_erase_of_mem hi] at hcard
    have hpos : 1 ≤ σ.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega

/-- An ideal 3-manifold triangulation is pure of dimension 3: every face lies in a 4-vertex
tetrahedron. -/
theorem isPure_three {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K] :
    PreAbstractSimplicialComplex.IsPure K.toPreAbstractSimplicialComplex 3 := by
  rw [PreAbstractSimplicialComplex.isPure_iff]
  intro σ hσ
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex] at hσ
  obtain ⟨i, hi⟩ := (K.isRelLowerSet_faces hσ).1
  rcases (σ.erase i).eq_empty_or_nonempty with herase | hne
  · have hσ_eq : σ = {i} := by
      rw [← Finset.insert_erase hi, herase, Finset.insert_empty]
    obtain ⟨ρ, hρ, -⟩ := IsConcreteLE.exists_of_lt
      (bot_lt_iff_ne_bot.mpr (IsIdealThreeManifoldTriangulation.boundaryLink_ne_bot (K := K) i))
    obtain ⟨η, hη, -, hcard⟩ := (isPure_boundaryLink K i).exists_coface hρ
    obtain ⟨-, hiη, hinsert⟩ := mem_boundaryLink_iff.mp hη
    refine ⟨insert i η, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mpr hinsert,
      ?_, ?_⟩
    · rw [hσ_eq]
      exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i η)
    · rw [Finset.card_insert_of_notMem hiη, hcard]
  · obtain ⟨η, hη, hsub, hcard⟩ :=
      (isPure_boundaryLink K i).exists_coface (erase_mem_boundaryLink_of_mem hσ hi hne)
    obtain ⟨-, hiη, hinsert⟩ := mem_boundaryLink_iff.mp hη
    refine ⟨insert i η, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mpr hinsert,
      ?_, ?_⟩
    · rw [← Finset.insert_erase hi]
      exact Finset.insert_subset_insert i hsub
    · rw [Finset.card_insert_of_notMem hiη, hcard]

end BoundaryLink

/-! ### 2. Combinatorial 1-sphere vertex links and boundary surface edge incidence -/

section OneSphereLink

private def IsClosedOneManifold {α : Type*} [DecidableEq α]
    (A : PreAbstractSimplicialComplex α) : Prop :=
  PreAbstractSimplicialComplex.dimension A = 1 ∧
    ∀ w : α, ({w} : Finset α) ∈ A →
      PreAbstractSimplicialComplex.IsCombinatorialSphere
        (PreAbstractSimplicialComplex.link A {w}) 0

private theorem isClosedOneManifold_simplexBoundary {α : Type*} [DecidableEq α] {V : Finset α}
    (hV : V.card = 3) :
    IsClosedOneManifold (PreAbstractSimplicialComplex.simplexBoundary V) := by
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rw [PreAbstractSimplicialComplex.dimension_simplexBoundary (by omega), hV]
    norm_num
  · have hwV : w ∈ V := (PreAbstractSimplicialComplex.singleton_mem_simplexBoundary.mp hw).1
    have hs := PreAbstractSimplicialComplex.isCombinatorialSphere_link_simplexBoundary (n := 1)
      (by omega) (Finset.singleton_subset_iff.mpr hwV) (by simp)
    simpa using hs

private theorem link_map_singleton_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : PreAbstractSimplicialComplex α) {f : α → β} (hf : Function.Injective f) (w : α) :
    PreAbstractSimplicialComplex.link (A.map f) {f w} =
      (PreAbstractSimplicialComplex.link A {w}).map f := by
  refine SetLike.ext fun τ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_link, PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨hτmap, hdis, hτfw⟩
    obtain ⟨σ, hσA, rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hτmap
    have hwσ : w ∉ σ := fun hw ↦
      Finset.disjoint_singleton_right.mp hdis (Finset.mem_image_of_mem f hw)
    rw [Finset.union_singleton, ← Finset.image_insert] at hτfw
    obtain ⟨ρ, hρA, hρeq⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hτfw
    have hρ_eq : ρ = insert w σ := (Finset.image_injective hf) hρeq
    refine ⟨σ, PreAbstractSimplicialComplex.mem_link.mpr ⟨hσA,
      Finset.disjoint_singleton_right.mpr hwσ, ?_⟩, rfl⟩
    rwa [Finset.union_singleton, ← hρ_eq]
  · rintro ⟨σ, hσlink, rfl⟩
    obtain ⟨hσA, hdis, hσw⟩ := PreAbstractSimplicialComplex.mem_link.mp hσlink
    have hwσ : w ∉ σ := Finset.disjoint_singleton_right.mp hdis
    refine ⟨PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨σ, hσA, rfl⟩,
      Finset.disjoint_singleton_right.mpr ?_, ?_⟩
    · exact fun hfw ↦ hwσ (hf.mem_finset_image.mp hfw)
    · rw [Finset.union_singleton, ← Finset.image_insert]
      exact PreAbstractSimplicialComplex.mem_map_iff.mpr
        ⟨insert w σ, by rwa [← Finset.union_singleton], rfl⟩

private theorem isCombinatorialSphere_zero_map_iff_of_injective {α β : Type*}
    [DecidableEq α] [DecidableEq β] {K : PreAbstractSimplicialComplex α}
    {f : α → β} (hf : Function.Injective f) :
    PreAbstractSimplicialComplex.IsCombinatorialSphere (K.map f) 0 ↔
      PreAbstractSimplicialComplex.IsCombinatorialSphere K 0 := by
  rw [PreAbstractSimplicialComplex.isCombinatorialSphere_zero_iff,
    PreAbstractSimplicialComplex.isCombinatorialSphere_zero_iff]
  constructor
  · rintro ⟨x, y, hxy, hmap⟩
    have hxmem : ({x} : Finset β) ∈ K.map f := by
      rw [hmap]
      exact PreAbstractSimplicialComplex.singleton_mem_simplexBoundary.mpr
        ⟨Finset.mem_insert_self x {y}, fun h ↦ by
          have hy : y ∈ ({x} : Finset β) :=
            h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
          exact hxy (Finset.mem_singleton.mp hy).symm⟩
    have hymem : ({y} : Finset β) ∈ K.map f := by
      rw [hmap]
      exact PreAbstractSimplicialComplex.singleton_mem_simplexBoundary.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self y), fun h ↦ by
          have hx : x ∈ ({y} : Finset β) := h ▸ Finset.mem_insert_self x {y}
          exact hxy (Finset.mem_singleton.mp hx)⟩
    obtain ⟨σ₁, hσ₁, hσ₁eq⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hxmem
    obtain ⟨σ₂, hσ₂, hσ₂eq⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hymem
    obtain ⟨u, huσ₁⟩ := (K.isRelLowerSet_faces hσ₁).1
    obtain ⟨v, hvσ₂⟩ := (K.isRelLowerSet_faces hσ₂).1
    have hfu : f u = x :=
      Finset.mem_singleton.mp (hσ₁eq ▸ Finset.mem_image_of_mem f huσ₁)
    have hfv : f v = y :=
      Finset.mem_singleton.mp (hσ₂eq ▸ Finset.mem_image_of_mem f hvσ₂)
    have huv : u ≠ v := fun huv_eq ↦ hxy (by rw [← hfu, ← hfv, huv_eq])
    refine ⟨u, v, huv, PreAbstractSimplicialComplex.ext ?_⟩
    rw [PreAbstractSimplicialComplex.faces_simplexBoundary_pair huv]
    ext τ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hτ
      have hτmap : τ.image f ∈ (K.map f).faces :=
        PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨τ, hτ, rfl⟩
      rw [hmap, PreAbstractSimplicialComplex.faces_simplexBoundary_pair hxy] at hτmap
      rcases hτmap with hx_eq | hy_eq
      · left
        apply Finset.image_injective hf
        rw [hx_eq, Finset.image_singleton, hfu]
      · right
        apply Finset.image_injective hf
        rw [hy_eq, Finset.image_singleton, hfv]
    · rintro (rfl | rfl)
      · exact PreAbstractSimplicialComplex.singleton_mem_of_mem hσ₁ huσ₁
      · exact PreAbstractSimplicialComplex.singleton_mem_of_mem hσ₂ hvσ₂
  · rintro ⟨u, v, huv, rfl⟩
    refine ⟨f u, f v, hf.ne huv, ?_⟩
    have h := PreAbstractSimplicialComplex.map_simplexBoundary {u, v} ⟨f, hf⟩
    simpa only [Function.Embedding.coeFn_mk, Finset.image_insert, Finset.image_singleton] using h

private theorem isClosedOneManifold_map_iff_of_injective {α β : Type*}
    [DecidableEq α] [DecidableEq β] {A : PreAbstractSimplicialComplex α}
    {f : α → β} (hf : Function.Injective f) :
    IsClosedOneManifold (A.map f) ↔ IsClosedOneManifold A := by
  simp only [IsClosedOneManifold,
    PreAbstractSimplicialComplex.dimension_map_of_injective f hf]
  refine and_congr_right fun _ ↦ ⟨fun h w hw ↦ ?_, fun h x hx ↦ ?_⟩
  · have hfw : ({f w} : Finset β) ∈ A.map f :=
      PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨{w}, hw, Finset.image_singleton f w⟩
    have hs := h (f w) hfw
    rw [link_map_singleton_of_injective A hf w] at hs
    exact (isCombinatorialSphere_zero_map_iff_of_injective hf).mp hs
  · obtain ⟨σ, hσA, hσeq⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hx
    obtain ⟨w, hwσ⟩ := (A.isRelLowerSet_faces hσA).1
    have hfw : f w = x :=
      Finset.mem_singleton.mp (hσeq ▸ Finset.mem_image_of_mem f hwσ)
    subst hfw
    have hwA : ({w} : Finset α) ∈ A :=
      PreAbstractSimplicialComplex.singleton_mem_of_mem hσA hwσ
    rw [link_map_singleton_of_injective A hf w]
    exact (isCombinatorialSphere_zero_map_iff_of_injective hf).mpr (h w hwA)

private theorem closedStar_inf_deletion_singleton_eq_link {α : Type*} [DecidableEq α]
    (A : PreAbstractSimplicialComplex α) (u : α) :
    PreAbstractSimplicialComplex.closedStar A {u} ⊓
        PreAbstractSimplicialComplex.deletion A {u} =
      PreAbstractSimplicialComplex.link A {u} := by
  refine SetLike.ext fun ρ ↦ ?_
  simp only [PreAbstractSimplicialComplex.mem_inf,
    PreAbstractSimplicialComplex.mem_closedStar, PreAbstractSimplicialComplex.mem_deletion,
    PreAbstractSimplicialComplex.mem_link, Finset.singleton_subset_iff,
    Finset.disjoint_singleton_right]
  tauto

private theorem isClosedOneManifold_iff_of_isStellarMove {α : Type*} [DecidableEq α]
    {A B : PreAbstractSimplicialComplex α}
    (hmove : PreAbstractSimplicialComplex.IsStellarMove A B) :
    IsClosedOneManifold A ↔ IsClosedOneManifold B := by
  obtain ⟨σ, v, hσ, hv, rfl⟩ := PreAbstractSimplicialComplex.isStellarMove_iff.mp hmove
  have hσne : σ.Nonempty := (A.isRelLowerSet_faces hσ).1
  have hdim_eq := PreAbstractSimplicialComplex.dimension_stellarSubdivision (K := A) hv hσne
  constructor
  · intro hA
    refine ⟨by rw [hdim_eq, hA.1], fun w hw ↦ ?_⟩
    by_cases hwv : w = v
    · subst hwv
      rw [PreAbstractSimplicialComplex.link_stellarSubdivision_singleton hv]
      have hcard_le : σ.card ≤ 2 := by
        have hle := PreAbstractSimplicialComplex.le_dimension hσ
        rw [hA.1] at hle
        have : σ.card - 1 ≤ 1 := by exact_mod_cast hle
        omega
      have hcard_pos : 1 ≤ σ.card := Finset.card_pos.mpr hσne
      rcases show σ.card = 1 ∨ σ.card = 2 by omega with h1 | h2
      · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
        rw [closedStar_inf_deletion_singleton_eq_link]
        exact hA.2 u hσ
      · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
        have hlink_bot : PreAbstractSimplicialComplex.link A {x, y} = ⊥ := by
          refine eq_bot_iff.mpr fun ρ hρ ↦ ?_
          obtain ⟨hρne, hdis, hρxy⟩ := PreAbstractSimplicialComplex.mem_link_nonempty.mp hρ
          have hle := PreAbstractSimplicialComplex.le_dimension hρxy
          rw [hA.1] at hle
          have hcard : (ρ ∪ {x, y}).card - 1 ≤ 1 := by exact_mod_cast hle
          rw [Finset.card_union_of_disjoint hdis, Finset.card_pair hxy] at hcard
          have hρpos : 1 ≤ ρ.card := Finset.card_pos.mpr hρne
          omega
        rw [PreAbstractSimplicialComplex.closedStar_inf_deletion_eq_simplexBoundary_of_link_eq_bot
          hσ hlink_bot]
        exact PreAbstractSimplicialComplex.isCombinatorialSphere_zero_iff.mpr ⟨x, y, hxy, rfl⟩
    · have hv_not : v ∉ ({w} : Finset α) := by simpa [eq_comm] using hwv
      obtain ⟨hwA, hnot⟩ :=
        (PreAbstractSimplicialComplex.mem_stellarSubdivision_iff_of_notMem hv_not).mp hw
      have he := PreAbstractSimplicialComplex.stellarEquivalent_link_stellarSubdivision_of_notMem
        (PreAbstractSimplicialComplex.notMem_link_of_notMem hv) hv_not
        (Finset.sdiff_nonempty.mpr hnot)
      exact PreAbstractSimplicialComplex.IsCombinatorialSphere.of_stellarEquivalentUpToRelabeling
        he.symm.stellarEquivalentUpToRelabeling (hA.2 w hwA)
  · intro hB
    refine ⟨by rw [← hdim_eq, hB.1], fun w hwA ↦ ?_⟩
    have hvB : ({v} : Finset α) ∈ PreAbstractSimplicialComplex.stellarSubdivision A σ v :=
      PreAbstractSimplicialComplex.singleton_mem_stellarSubdivision_iff.mpr hσ
    have hlinkv :
        PreAbstractSimplicialComplex.IsCombinatorialSphere
          (PreAbstractSimplicialComplex.closedStar A σ ⊓
            PreAbstractSimplicialComplex.deletion A σ) 0 := by
      rw [← PreAbstractSimplicialComplex.link_stellarSubdivision_singleton hv]
      exact hB.2 v hvB
    have hwv : w ≠ v := fun h ↦ hv (h ▸ hwA)
    have hv_not : v ∉ ({w} : Finset α) := by simpa [eq_comm] using hwv
    by_cases hsub : σ ⊆ {w}
    · have hσw : σ = {w} := hσne.subset_singleton_iff.mp hsub
      rw [← closedStar_inf_deletion_singleton_eq_link, ← hσw]
      exact hlinkv
    · have hwB : ({w} : Finset α) ∈ PreAbstractSimplicialComplex.stellarSubdivision A σ v :=
        (PreAbstractSimplicialComplex.mem_stellarSubdivision_iff_of_notMem hv_not).mpr ⟨hwA, hsub⟩
      have he := PreAbstractSimplicialComplex.stellarEquivalent_link_stellarSubdivision_of_notMem
        (PreAbstractSimplicialComplex.notMem_link_of_notMem hv) hv_not
        (Finset.sdiff_nonempty.mpr hsub)
      exact PreAbstractSimplicialComplex.IsCombinatorialSphere.of_stellarEquivalentUpToRelabeling
        he.stellarEquivalentUpToRelabeling (hB.2 w hwB)

private theorem isClosedOneManifold_iff_of_stellarEquivalent {α : Type*} [DecidableEq α]
    {A B : PreAbstractSimplicialComplex α}
    (h : PreAbstractSimplicialComplex.StellarEquivalent A B) :
    IsClosedOneManifold A ↔ IsClosedOneManifold B := by
  apply h.induction_on
  · intro X Y hmove
    exact isClosedOneManifold_iff_of_isStellarMove hmove
  · intro _
    rfl
  · intro _ _ ih
    exact ih.symm
  · intro _ _ _ ih₁ ih₂
    exact ih₁.trans ih₂

private theorem isClosedOneManifold_iff_of_stellarEquivalentUpToRelabeling {α : Type*}
    [DecidableEq α] {A B : PreAbstractSimplicialComplex α}
    (h : PreAbstractSimplicialComplex.StellarEquivalentUpToRelabeling A B) :
    IsClosedOneManifold A ↔ IsClosedOneManifold B := by
  apply h.induction_on
  · intro X Y f g he
    exact (isClosedOneManifold_map_iff_of_injective f.injective).symm.trans
      ((isClosedOneManifold_iff_of_stellarEquivalent he).trans
        (isClosedOneManifold_map_iff_of_injective g.injective))
  · intro _
    rfl
  · intro _ _ ih
    exact ih.symm
  · intro _ _ _ ih₁ ih₂
    exact ih₁.trans ih₂

/-- Every vertex link of a combinatorial 1-sphere is a combinatorial 0-sphere. -/
theorem isCombinatorialSphere_link_singleton_of_one {α : Type*} [DecidableEq α]
    {L : PreAbstractSimplicialComplex α}
    (hL : PreAbstractSimplicialComplex.IsCombinatorialSphere L 1)
    {w : α} (hw : ({w} : Finset α) ∈ L) :
    PreAbstractSimplicialComplex.IsCombinatorialSphere
      (PreAbstractSimplicialComplex.link L {w}) 0 := by
  obtain ⟨V, hV, he⟩ := PreAbstractSimplicialComplex.isCombinatorialSphere_iff.mp hL
  have hclosed : IsClosedOneManifold L :=
    (isClosedOneManifold_iff_of_stellarEquivalentUpToRelabeling he).mpr
      (isClosedOneManifold_simplexBoundary hV)
  exact hclosed.2 w hw

/-- In an ideal 3-manifold triangulation, the link of any 2-element edge `e` inside a vertex
boundary link `boundaryLink K i` is a combinatorial 0-sphere. -/
theorem isCombinatorialSphere_link_edge_boundaryLink {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} [IsIdealThreeManifoldTriangulation K]
    {i : V} {e : Finset V} (he : e ∈ boundaryLink K i) (hcard : e.card = 2) :
    PreAbstractSimplicialComplex.IsCombinatorialSphere
      (PreAbstractSimplicialComplex.link (boundaryLink K i) e) 0 := by
  obtain ⟨j, k, hjk, rfl⟩ := Finset.card_eq_two.mp hcard
  have hj : ({j} : Finset V) ∈ boundaryLink K i :=
    PreAbstractSimplicialComplex.singleton_mem_of_mem he (Finset.mem_insert_self j {k})
  have hk : ({k} : Finset V) ∈ boundaryLink K i :=
    PreAbstractSimplicialComplex.singleton_mem_of_mem he
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self k))
  have hlink_j := IsIdealThreeManifoldTriangulation.isCombinatorialSphere_link_boundaryLink i j hj
  have hk_link : ({k} : Finset V) ∈ PreAbstractSimplicialComplex.link (boundaryLink K i) {j} := by
    refine PreAbstractSimplicialComplex.mem_link.mpr
      ⟨hk, Finset.disjoint_singleton_right.mpr (by simpa [eq_comm] using hjk), ?_⟩
    simpa [Finset.union_comm] using he
  have h0 := isCombinatorialSphere_link_singleton_of_one hlink_j hk_link
  have hdis : Disjoint ({j} : Finset V) {k} := Finset.disjoint_singleton.mpr hjk
  rwa [PreAbstractSimplicialComplex.link_link hdis, Finset.singleton_union] at h0

/-- In an ideal 3-manifold triangulation, every edge `e` of `boundaryLink K i` has exactly two
opposite vertices `h` completing `e` to a face of `boundaryLink K i`. -/
theorem exists_two_opposite_vertices_of_edge_boundaryLink {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} [IsIdealThreeManifoldTriangulation K]
    {i : V} {e : Finset V} (he : e ∈ boundaryLink K i) (hcard : e.card = 2) :
    ∃ h₁ h₂ : V, h₁ ≠ h₂ ∧
      ∀ h : V, (h ∉ e ∧ insert h e ∈ boundaryLink K i) ↔ (h = h₁ ∨ h = h₂) := by
  have h0 := isCombinatorialSphere_link_edge_boundaryLink he hcard
  obtain ⟨u, v, huv, hlink⟩ := PreAbstractSimplicialComplex.isCombinatorialSphere_zero_iff.mp h0
  refine ⟨u, v, huv, fun h ↦ ?_⟩
  have hmem_iff : h ∉ e ∧ insert h e ∈ boundaryLink K i ↔
      ({h} : Finset V) ∈ PreAbstractSimplicialComplex.link (boundaryLink K i) e := by
    constructor
    · rintro ⟨hne, hmem⟩
      exact PreAbstractSimplicialComplex.mem_link.mpr
        ⟨PreAbstractSimplicialComplex.singleton_mem_of_mem hmem (Finset.mem_insert_self h e),
         Finset.disjoint_singleton_left.mpr hne, by simpa using hmem⟩
    · intro hmem
      obtain ⟨-, hdis, hmem'⟩ := PreAbstractSimplicialComplex.mem_link.mp hmem
      exact ⟨Finset.disjoint_singleton_left.mp hdis, by simpa using hmem'⟩
  rw [hmem_iff, hlink]
  change ({h} : Finset V) ∈ (PreAbstractSimplicialComplex.simplexBoundary {u, v}).faces ↔ _
  rw [PreAbstractSimplicialComplex.faces_simplexBoundary_pair huv]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.singleton_inj]

/-- In an ideal 3-manifold triangulation, every edge `e` of `boundaryLink K i` is contained in
exactly two triangles of `boundaryLink K i`. -/
theorem exists_two_triangles_containing_edge_boundaryLink {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} [IsIdealThreeManifoldTriangulation K]
    {i : V} {e : Finset V} (he : e ∈ boundaryLink K i) (hcard : e.card = 2) :
    ∃ τ₁ τ₂ : Finset V, τ₁ ≠ τ₂ ∧
      ∀ τ : Finset V, (τ ∈ boundaryLink K i ∧ τ.card = 3 ∧ e ⊆ τ) ↔ (τ = τ₁ ∨ τ = τ₂) := by
  obtain ⟨h₁, h₂, h12, hspec⟩ := exists_two_opposite_vertices_of_edge_boundaryLink he hcard
  have hh₁ := (hspec h₁).mpr (Or.inl rfl)
  have hh₂ := (hspec h₂).mpr (Or.inr rfl)
  have hne : insert h₁ e ≠ insert h₂ e := by
    intro heq
    have hmem : h₁ ∈ insert h₂ e := heq ▸ Finset.mem_insert_self h₁ e
    rcases Finset.mem_insert.mp hmem with h | h
    · exact h12 h
    · exact hh₁.1 h
  refine ⟨insert h₁ e, insert h₂ e, hne, fun τ ↦ ?_⟩
  constructor
  · rintro ⟨hτ, hτcard, heτ⟩
    have hdiff_card : (τ \ e).card = 1 := by
      rw [Finset.card_sdiff_of_subset heτ, hτcard, hcard]
    obtain ⟨h, hhdiff⟩ := Finset.card_eq_one.mp hdiff_card
    have hhe : h ∉ e := (Finset.mem_sdiff.mp (hhdiff ▸ Finset.mem_singleton_self h)).2
    have hτeq : insert h e = τ := by
      rw [← Finset.singleton_union, ← hhdiff, Finset.sdiff_union_of_subset heτ]
    rcases (hspec h).mp ⟨hhe, by rwa [hτeq]⟩ with rfl | rfl
    · exact Or.inl hτeq.symm
    · exact Or.inr hτeq.symm
  · rintro (rfl | rfl)
    · exact ⟨hh₁.2, by rw [Finset.card_insert_of_notMem hh₁.1, hcard], Finset.subset_insert h₁ e⟩
    · exact ⟨hh₂.2, by rw [Finset.card_insert_of_notMem hh₂.1, hcard], Finset.subset_insert h₂ e⟩

end OneSphereLink

/-! ### 3. Finite simplicial counts, Euler characteristic, and discrete Gauss–Bonnet -/

section FiniteCounts

section ClassicalFilter

attribute [local instance] Classical.propDecidable

/-- The finite set of 4-vertex tetrahedra in a simplicial complex `K` on a finite vertex type. -/
noncomputable def tetrahedra {V : Type*} [Fintype V]
    (K : AbstractSimplicialComplex V) : Finset (Finset V) :=
  Finset.univ.filter fun σ ↦ σ ∈ K ∧ σ.card = 4

/-- Definitional equation for `tetrahedra`. -/
theorem tetrahedra_def {V : Type*} [Fintype V]
    (K : AbstractSimplicialComplex V) :
    tetrahedra K = Finset.univ.filter fun σ ↦ σ ∈ K ∧ σ.card = 4 :=
  rfl

/-- Membership characterization for `tetrahedra`. -/
@[simp, grind =]
theorem mem_tetrahedra_iff {V : Type*} [Fintype V]
    {K : AbstractSimplicialComplex V} {σ : Finset V} :
    σ ∈ tetrahedra K ↔ σ ∈ K ∧ σ.card = 4 := by
  simp only [tetrahedra_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The finite set of vertices of the boundary link `boundaryLink K i`. -/
noncomputable def boundaryVertices {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (i : V) : Finset V :=
  Finset.univ.filter fun j ↦ ({j} : Finset V) ∈ boundaryLink K i

/-- Definitional equation for `boundaryVertices`. -/
theorem boundaryVertices_def {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (i : V) :
    boundaryVertices K i = Finset.univ.filter fun j ↦ ({j} : Finset V) ∈ boundaryLink K i :=
  rfl

/-- Membership characterization for `boundaryVertices`. -/
@[simp, grind =]
theorem mem_boundaryVertices_iff {V : Type*} [Fintype V] [DecidableEq V]
    {K : AbstractSimplicialComplex V} {i j : V} :
    j ∈ boundaryVertices K i ↔ j ≠ i ∧ ({i, j} : Finset V) ∈ K := by
  simp only [boundaryVertices_def, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_boundaryLink_iff, Finset.mem_singleton]
  exact ⟨fun ⟨_, hne, hpair⟩ ↦ ⟨fun h ↦ hne h.symm, hpair⟩,
    fun ⟨hne, hpair⟩ ↦ ⟨K.singleton_mem j, fun h ↦ hne h.symm, hpair⟩⟩

/-- The finite set of 2-vertex edges in the boundary link `boundaryLink K i`. -/
noncomputable def boundaryEdges {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (i : V) : Finset (Finset V) :=
  Finset.univ.filter fun e ↦ e ∈ boundaryLink K i ∧ e.card = 2

/-- Definitional equation for `boundaryEdges`. -/
theorem boundaryEdges_def {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (i : V) :
    boundaryEdges K i = Finset.univ.filter fun e ↦ e ∈ boundaryLink K i ∧ e.card = 2 :=
  rfl

/-- Membership characterization for `boundaryEdges`. -/
@[simp, grind =]
theorem mem_boundaryEdges_iff {V : Type*} [Fintype V] [DecidableEq V]
    {K : AbstractSimplicialComplex V} {i : V} {e : Finset V} :
    e ∈ boundaryEdges K i ↔ e ∈ boundaryLink K i ∧ e.card = 2 := by
  simp only [boundaryEdges_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The finite set of 3-vertex triangles in the boundary link `boundaryLink K i`. -/
noncomputable def boundaryTriangles {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (i : V) : Finset (Finset V) :=
  Finset.univ.filter fun τ ↦ τ ∈ boundaryLink K i ∧ τ.card = 3

/-- Definitional equation for `boundaryTriangles`. -/
theorem boundaryTriangles_def {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (i : V) :
    boundaryTriangles K i = Finset.univ.filter fun τ ↦ τ ∈ boundaryLink K i ∧ τ.card = 3 :=
  rfl

/-- Membership characterization for `boundaryTriangles`. -/
@[simp, grind =]
theorem mem_boundaryTriangles_iff {V : Type*} [Fintype V] [DecidableEq V]
    {K : AbstractSimplicialComplex V} {i : V} {τ : Finset V} :
    τ ∈ boundaryTriangles K i ↔ τ ∈ boundaryLink K i ∧ τ.card = 3 := by
  simp only [boundaryTriangles_def, Finset.mem_filter, Finset.mem_univ, true_and]

end ClassicalFilter

/-- Adjoining `i` to a finset `τ` not containing `i` produces a tetrahedron of `K` iff `τ` is a
triangle of `boundaryLink K i`. -/
theorem insert_mem_tetrahedra_iff_mem_boundaryTriangles {V : Type*} [Fintype V] [DecidableEq V]
    {K : AbstractSimplicialComplex V} {i : V} {τ : Finset V} (hi : i ∉ τ) :
    insert i τ ∈ tetrahedra K ↔ τ ∈ boundaryTriangles K i := by
  rw [mem_tetrahedra_iff, mem_boundaryTriangles_iff, mem_boundaryLink_iff,
    Finset.card_insert_of_notMem hi]
  constructor
  · rintro ⟨hins, hcard⟩
    have hτcard : τ.card = 3 := by omega
    have hτne : τ.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨⟨(K.isRelLowerSet_faces hins).2 (Finset.subset_insert i τ) hτne, hi, hins⟩, hτcard⟩
  · rintro ⟨⟨_, _, hins⟩, hτcard⟩
    exact ⟨hins, by omega⟩

/-- Symmetry of boundary-link adjacency between vertices. -/
theorem mem_boundaryVertices_comm {V : Type*} [Fintype V] [DecidableEq V]
    {K : AbstractSimplicialComplex V} {i j : V} :
    j ∈ boundaryVertices K i ↔ i ∈ boundaryVertices K j := by
  simp only [mem_boundaryVertices_iff, ne_comm, Finset.pair_comm]

/-- No vertex belongs to its own boundary vertex set. -/
theorem notMem_boundaryVertices_self {V : Type*} [Fintype V] [DecidableEq V]
    {K : AbstractSimplicialComplex V} {i : V} :
    i ∉ boundaryVertices K i := by
  simp

/-- A vertex `j` belongs to `boundaryVertices K i` iff `{j}` is a face of `boundaryLink K i`. -/
theorem mem_boundaryVertices_iff_singleton_mem {V : Type*} [Fintype V] [DecidableEq V]
    {K : AbstractSimplicialComplex V} {i j : V} :
    j ∈ boundaryVertices K i ↔ ({j} : Finset V) ∈ boundaryLink K i := by
  rw [mem_boundaryVertices_iff, mem_boundaryLink_iff]
  simp only [Finset.mem_singleton]
  exact ⟨fun ⟨hne, hpair⟩ ↦ ⟨K.singleton_mem j, fun h ↦ hne h.symm, hpair⟩,
    fun ⟨_, hne, hpair⟩ ↦ ⟨fun h ↦ hne h.symm, hpair⟩⟩

/-- Every element of a face in `boundaryLink K i` lies in `boundaryVertices K i`. -/
theorem mem_boundaryVertices_of_mem_boundaryLink {V : Type*} [Fintype V] [DecidableEq V]
    {K : AbstractSimplicialComplex V} {i j : V} {ρ : Finset V}
    (hρ : ρ ∈ boundaryLink K i) (hj : j ∈ ρ) : j ∈ boundaryVertices K i :=
  mem_boundaryVertices_iff_singleton_mem.mpr
    (PreAbstractSimplicialComplex.singleton_mem_of_mem hρ hj)

/-- Every face of `boundaryLink K i` omits the base vertex `i`. -/
theorem notMem_of_mem_boundaryLink {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} {i : V} {ρ : Finset V}
    (hρ : ρ ∈ boundaryLink K i) : i ∉ ρ :=
  (mem_boundaryLink_iff.mp hρ).2.1

/-- Every edge in `boundaryEdges K i` omits the base vertex `i`. -/
theorem notMem_of_mem_boundaryEdges {V : Type*} [Fintype V] [DecidableEq V]
    {K : AbstractSimplicialComplex V} {i : V} {e : Finset V}
    (he : e ∈ boundaryEdges K i) : i ∉ e :=
  notMem_of_mem_boundaryLink (mem_boundaryEdges_iff.mp he).1

/-- Every triangle in `boundaryTriangles K i` omits the base vertex `i`. -/
theorem notMem_of_mem_boundaryTriangles {V : Type*} [Fintype V] [DecidableEq V]
    {K : AbstractSimplicialComplex V} {i : V} {τ : Finset V}
    (hτ : τ ∈ boundaryTriangles K i) : i ∉ τ :=
  notMem_of_mem_boundaryLink (mem_boundaryTriangles_iff.mp hτ).1

/-- Any distinct vertex sharing a tetrahedron with `i` belongs to `boundaryVertices K i`. -/
theorem mem_boundaryVertices_of_mem_tetrahedra {V : Type*} [Fintype V] [DecidableEq V]
    {K : AbstractSimplicialComplex V} {σ : Finset V} (hσ : σ ∈ tetrahedra K)
    {i j : V} (hi : i ∈ σ) (hj : j ∈ σ) (hij : j ≠ i) :
    j ∈ boundaryVertices K i := by
  refine mem_boundaryVertices_iff.mpr ⟨hij, ?_⟩
  exact (K.isRelLowerSet_faces (mem_tetrahedra_iff.mp hσ).1).2
    (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))
    (Finset.insert_nonempty i {j})

/-- The **tetrahedral degree** $d_i$ of a vertex `i`, i.e., the number of tetrahedra in `K`
containing `i`. -/
noncomputable def vertexTetraDegree {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (i : V) : ℕ :=
  ((tetrahedra K).filter fun σ ↦ i ∈ σ).card

/-- Definitional equation for `vertexTetraDegree`. -/
theorem vertexTetraDegree_def {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (i : V) :
    vertexTetraDegree K i = ((tetrahedra K).filter fun σ ↦ i ∈ σ).card :=
  rfl

/-- The tetrahedral degree `vertexTetraDegree K i` equals the number of boundary triangles in
`boundaryLink K i`. -/
theorem vertexTetraDegree_eq_card_boundaryTriangles {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (i : V) :
    vertexTetraDegree K i = (boundaryTriangles K i).card := by
  rw [vertexTetraDegree_def]
  refine Finset.card_bij (fun σ _ ↦ σ.erase i) ?_ ?_ ?_
  · intro σ hσ
    rw [Finset.mem_filter] at hσ
    refine (insert_mem_tetrahedra_iff_mem_boundaryTriangles (Finset.notMem_erase i σ)).mp ?_
    rw [Finset.insert_erase hσ.2]
    exact hσ.1
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    rw [Finset.mem_filter] at hσ₁ hσ₂
    rw [← Finset.insert_erase hσ₁.2, ← Finset.insert_erase hσ₂.2, heq]
  · intro τ hτ
    have hiτ : i ∉ τ := (mem_boundaryLink_iff.mp (mem_boundaryTriangles_iff.mp hτ).1).2.1
    refine ⟨insert i τ, Finset.mem_filter.mpr
      ⟨(insert_mem_tetrahedra_iff_mem_boundaryTriangles hiτ).mpr hτ, Finset.mem_insert_self i τ⟩,
      Finset.erase_insert hiτ⟩

/-- In an ideal 3-manifold triangulation, every vertex lies in at least one tetrahedron. -/
theorem exists_mem_tetrahedra_of_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K] (i : V) :
    ∃ σ ∈ tetrahedra K, i ∈ σ := by
  obtain ⟨σ, hσ, hsub, hcard⟩ := (isPure_three K).exists_coface
    (AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mpr (K.singleton_mem i))
  exact ⟨σ, mem_tetrahedra_iff.mpr
    ⟨AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mp hσ, hcard⟩,
    hsub (Finset.mem_singleton_self i)⟩

/-- In an ideal 3-manifold triangulation, every vertex has positive tetrahedral degree. -/
theorem vertexTetraDegree_pos {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K] (i : V) :
    0 < vertexTetraDegree K i := by
  rw [vertexTetraDegree_def, Finset.card_pos]
  obtain ⟨σ, hσ, hi⟩ := exists_mem_tetrahedra_of_vertex K i
  exact ⟨σ, Finset.mem_filter.mpr ⟨hσ, hi⟩⟩

/-- In an ideal 3-manifold triangulation, every vertex has tetrahedral degree at least 1. -/
theorem one_le_vertexTetraDegree {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K] (i : V) :
    1 ≤ vertexTetraDegree K i :=
  vertexTetraDegree_pos K i

/-- In an ideal 3-manifold triangulation on a nonempty vertex type, there is at least one
tetrahedron. -/
theorem tetrahedra_nonempty {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K] :
    (tetrahedra K).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty V›
  obtain ⟨σ, hσ, -⟩ := exists_mem_tetrahedra_of_vertex K i
  exact ⟨σ, hσ⟩

/-- In an ideal 3-manifold triangulation, every vertex has at least one boundary triangle. -/
theorem boundaryTriangles_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K] (i : V) :
    (boundaryTriangles K i).Nonempty := by
  rw [← Finset.card_pos, ← vertexTetraDegree_eq_card_boundaryTriangles]
  exact vertexTetraDegree_pos K i

/-- In an ideal 3-manifold triangulation, every vertex has at least one boundary vertex. -/
theorem boundaryVertices_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K] (i : V) :
    (boundaryVertices K i).Nonempty := by
  obtain ⟨τ, hτ⟩ := boundaryTriangles_nonempty K i
  obtain ⟨hτlink, hτcard⟩ := mem_boundaryTriangles_iff.mp hτ
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < τ.card)
  exact ⟨j, mem_boundaryVertices_of_mem_boundaryLink hτlink hj⟩

/-- In an ideal 3-manifold triangulation, every vertex has at least one boundary edge. -/
theorem boundaryEdges_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K] (i : V) :
    (boundaryEdges K i).Nonempty := by
  obtain ⟨τ, hτ⟩ := boundaryTriangles_nonempty K i
  obtain ⟨hτlink, hτcard⟩ := mem_boundaryTriangles_iff.mp hτ
  obtain ⟨e, hesub, hecard⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ τ.card)
  have hene : e.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨e, mem_boundaryEdges_iff.mpr
    ⟨((boundaryLink K i).isRelLowerSet_faces hτlink).2 hesub hene, hecard⟩⟩

/-- In an ideal 3-manifold triangulation, each boundary edge belongs to exactly two boundary
triangles. -/
theorem card_boundaryTriangles_filter_subset_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {K : AbstractSimplicialComplex V} [IsIdealThreeManifoldTriangulation K]
    {i : V} {e : Finset V} (he : e ∈ boundaryEdges K i) :
    ((boundaryTriangles K i).filter fun τ ↦ e ⊆ τ).card = 2 := by
  obtain ⟨he_link, hcard⟩ := mem_boundaryEdges_iff.mp he
  obtain ⟨τ₁, τ₂, h12, hspec⟩ :=
    exists_two_triangles_containing_edge_boundaryLink he_link hcard
  have hfilter : (boundaryTriangles K i).filter (fun τ ↦ e ⊆ τ) = {τ₁, τ₂} := by
    ext τ
    simp only [Finset.mem_filter, mem_boundaryTriangles_iff, Finset.mem_insert,
      Finset.mem_singleton, and_assoc]
    exact hspec τ
  rw [hfilter, Finset.card_pair h12]

/-- Double-counting edge–triangle incidence on `boundaryLink K i`:
$2 \lvert E_i\rvert = 3 \lvert F_i\rvert$. -/
theorem two_mul_card_boundaryEdges_eq_three_mul_card_boundaryTriangles {V : Type*}
    [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] (i : V) :
    2 * (boundaryEdges K i).card = 3 * (boundaryTriangles K i).card := by
  have hswap :
      (∑ e ∈ boundaryEdges K i, ∑ τ ∈ boundaryTriangles K i, (if e ⊆ τ then (1 : ℕ) else 0)) =
      (∑ τ ∈ boundaryTriangles K i, ∑ e ∈ boundaryEdges K i, (if e ⊆ τ then (1 : ℕ) else 0)) :=
    Finset.sum_comm
  have hlhs :
      (∑ e ∈ boundaryEdges K i, ∑ τ ∈ boundaryTriangles K i, (if e ⊆ τ then (1 : ℕ) else 0)) =
        2 * (boundaryEdges K i).card := by
    have hinner (e : Finset V) (he : e ∈ boundaryEdges K i) :
        (∑ τ ∈ boundaryTriangles K i, (if e ⊆ τ then (1 : ℕ) else 0)) = 2 := by
      rw [← Finset.card_filter]
      exact card_boundaryTriangles_filter_subset_eq_two he
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  have hrhs :
      (∑ τ ∈ boundaryTriangles K i, ∑ e ∈ boundaryEdges K i, (if e ⊆ τ then (1 : ℕ) else 0)) =
        3 * (boundaryTriangles K i).card := by
    have hinner (τ : Finset V) (hτ : τ ∈ boundaryTriangles K i) :
        (∑ e ∈ boundaryEdges K i, (if e ⊆ τ then (1 : ℕ) else 0)) = 3 := by
      rw [← Finset.card_filter]
      obtain ⟨hτlink, hτcard⟩ := mem_boundaryTriangles_iff.mp hτ
      have hfilter : (boundaryEdges K i).filter (fun e ↦ e ⊆ τ) = τ.powersetCard 2 := by
        ext e
        simp only [Finset.mem_filter, mem_boundaryEdges_iff, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨_, hecard⟩, heτ⟩
          exact ⟨heτ, hecard⟩
        · rintro ⟨heτ, hecard⟩
          have hene : e.Nonempty := Finset.card_pos.mp (by omega)
          exact ⟨⟨((boundaryLink K i).isRelLowerSet_faces hτlink).2 heτ hene, hecard⟩, heτ⟩
      rw [hfilter, Finset.card_powersetCard, hτcard]
      decide
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- The **Euler characteristic** $\chi(\Sigma_i) = \lvert V_i\rvert - \lvert E_i\rvert +
\lvert F_i\rvert$ of the boundary link surface $\Sigma_i$ at vertex `i`. -/
noncomputable def boundaryEulerChar {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (i : V) : ℤ :=
  ((boundaryVertices K i).card : ℤ) - ((boundaryEdges K i).card : ℤ) +
    ((boundaryTriangles K i).card : ℤ)

/-- Definitional equation for `boundaryEulerChar`. -/
theorem boundaryEulerChar_def {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (i : V) :
    boundaryEulerChar K i = ((boundaryVertices K i).card : ℤ) -
      ((boundaryEdges K i).card : ℤ) + ((boundaryTriangles K i).card : ℤ) :=
  rfl

/-- The boundary link $\Sigma_i$ packaged as an `AbstractSimplicialComplex` on its active vertex
subtype `{j : V // j ∈ boundaryVertices K i}`. -/
def boundarySurfaceComplex {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (i : V) :
    AbstractSimplicialComplex {j : V // j ∈ boundaryVertices K i} where
  faces := {σ | σ.image Subtype.val ∈ boundaryLink K i}
  isRelLowerSet_faces := by
    intro σ hσ
    refine ⟨?_, fun {τ} hτσ hτ ↦ ?_⟩
    · exact Finset.image_nonempty.mp ((boundaryLink K i).isRelLowerSet_faces hσ).1
    · exact ((boundaryLink K i).isRelLowerSet_faces hσ).2
        (Finset.image_subset_image hτσ) (hτ.image Subtype.val)
  singleton_mem j := by
    change ({j} : Finset {j : V // j ∈ boundaryVertices K i}).image Subtype.val ∈ boundaryLink K i
    rw [Finset.image_singleton]
    exact mem_boundaryVertices_iff_singleton_mem.mp j.2

/-- Definitional characterization of `boundarySurfaceComplex`. -/
theorem boundarySurfaceComplex_def {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (i : V) :
    (boundarySurfaceComplex K i).faces = {σ | σ.image Subtype.val ∈ boundaryLink K i} :=
  rfl

/-- Membership characterization for `boundarySurfaceComplex`. -/
@[simp, grind =]
theorem mem_boundarySurfaceComplex_iff {V : Type*} [Fintype V] [DecidableEq V]
    {K : AbstractSimplicialComplex V} {i : V}
    {σ : Finset {j : V // j ∈ boundaryVertices K i}} :
    σ ∈ boundarySurfaceComplex K i ↔ σ.image Subtype.val ∈ boundaryLink K i :=
  Iff.rfl

/-- The CW/singular Euler characteristic of the realization of `boundarySurfaceComplex K i`
equals `boundaryEulerChar K i`. -/
theorem eulerChar_realization_boundarySurfaceComplex {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K] (i : V) :
    TauCeti.eulerChar (AbstractSimplicialComplex.Realization (boundarySurfaceComplex K i)) =
      boundaryEulerChar K i := by
  classical
  rw [AbstractSimplicialComplex.eulerChar_realization, finsum_eq_sum_of_fintype]
  let boundaryFaces : Finset (Finset V) := Finset.univ.filter fun ρ ↦ ρ ∈ boundaryLink K i
  have hmem_faces (ρ : Finset V) : ρ ∈ boundaryFaces ↔ ρ ∈ boundaryLink K i := by
    simp [boundaryFaces]
  have hsubtype_img (s : Finset V) (hs : ∀ j ∈ s, j ∈ boundaryVertices K i) :
      (s.subtype fun j ↦ j ∈ boundaryVertices K i).image Subtype.val = s := by
    ext x
    simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hs x hx, hx⟩⟩
  let eFace :
      TauCeti.SetLike.Face (boundarySurfaceComplex K i) ≃ {ρ : Finset V // ρ ∈ boundaryFaces} :=
    { toFun := fun σ ↦
        ⟨σ.1.image Subtype.val, (hmem_faces _).mpr (mem_boundarySurfaceComplex_iff.mp σ.2)⟩
      invFun := fun ρ ↦
        ⟨ρ.1.subtype (fun j ↦ j ∈ boundaryVertices K i), by
          rw [mem_boundarySurfaceComplex_iff,
            hsubtype_img ρ.1 fun j hj ↦
              mem_boundaryVertices_of_mem_boundaryLink ((hmem_faces _).mp ρ.2) hj]
          exact (hmem_faces _).mp ρ.2⟩
      left_inv := fun σ ↦ by
        apply Subtype.ext
        apply Finset.image_injective Subtype.val_injective
        refine hsubtype_img (σ.1.image Subtype.val) fun j hj ↦ ?_
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hj
        exact x.2
      right_inv := fun ρ ↦ by
        apply Subtype.ext
        exact hsubtype_img ρ.1 fun j hj ↦
          mem_boundaryVertices_of_mem_boundaryLink ((hmem_faces _).mp ρ.2) hj }
  have hsum :
      (∑ σ : TauCeti.SetLike.Face (boundarySurfaceComplex K i), (-1 : ℤ) ^ (σ.1.card + 1)) =
        ∑ ρ ∈ boundaryFaces, (-1 : ℤ) ^ (ρ.card + 1) := by
    rw [← Finset.sum_coe_sort boundaryFaces]
    refine Fintype.sum_equiv eFace _ _ fun σ ↦ ?_
    simp [eFace, Finset.card_image_of_injective _ Subtype.val_injective]
  rw [hsum]
  let f1 := boundaryFaces.filter fun ρ ↦ ρ.card = 1
  have hpart : boundaryFaces = f1 ∪ (boundaryEdges K i ∪ boundaryTriangles K i) := by
    ext ρ
    simp only [f1, Finset.mem_union, Finset.mem_filter, hmem_faces, mem_boundaryEdges_iff,
      mem_boundaryTriangles_iff]
    constructor
    · intro hρ
      have hpos : 1 ≤ ρ.card := Finset.card_pos.mpr ((boundaryLink K i).isRelLowerSet_faces hρ).1
      have hle : ρ.card ≤ 3 := card_le_three_of_mem_boundaryLink hρ
      rcases show ρ.card = 1 ∨ ρ.card = 2 ∨ ρ.card = 3 by omega with h1 | h2 | h3
      · exact Or.inl ⟨hρ, h1⟩
      · exact Or.inr (Or.inl ⟨hρ, h2⟩)
      · exact Or.inr (Or.inr ⟨hρ, h3⟩)
    · rintro (⟨hρ, -⟩ | ⟨hρ, -⟩ | ⟨hρ, -⟩) <;> exact hρ
  have hdisj1 : Disjoint f1 (boundaryEdges K i ∪ boundaryTriangles K i) := by
    rw [Finset.disjoint_left]
    intro ρ h1 h23
    simp only [f1, Finset.mem_filter] at h1
    simp only [Finset.mem_union, mem_boundaryEdges_iff, mem_boundaryTriangles_iff] at h23
    rcases h23 with ⟨_, h2⟩ | ⟨_, h3⟩ <;> omega
  have hdisj23 : Disjoint (boundaryEdges K i) (boundaryTriangles K i) := by
    rw [Finset.disjoint_left]
    intro ρ h2 h3
    rw [mem_boundaryEdges_iff] at h2
    rw [mem_boundaryTriangles_iff] at h3
    omega
  rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj23]
  have hf1_sum : (∑ ρ ∈ f1, (-1 : ℤ) ^ (ρ.card + 1)) = (f1.card : ℤ) := by
    have hterm : ∀ ρ ∈ f1, (-1 : ℤ) ^ (ρ.card + 1) = 1 := fun ρ hρ ↦ by
      rw [(Finset.mem_filter.mp hρ).2]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hf2_sum :
      (∑ ρ ∈ boundaryEdges K i, (-1 : ℤ) ^ (ρ.card + 1)) = -((boundaryEdges K i).card : ℤ) := by
    have hterm : ∀ ρ ∈ boundaryEdges K i, (-1 : ℤ) ^ (ρ.card + 1) = -1 := fun ρ hρ ↦ by
      rw [(mem_boundaryEdges_iff.mp hρ).2]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    ring
  have hf3_sum :
      (∑ ρ ∈ boundaryTriangles K i, (-1 : ℤ) ^ (ρ.card + 1)) =
        ((boundaryTriangles K i).card : ℤ) := by
    have hterm : ∀ ρ ∈ boundaryTriangles K i, (-1 : ℤ) ^ (ρ.card + 1) = 1 := fun ρ hρ ↦ by
      rw [(mem_boundaryTriangles_iff.mp hρ).2]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hf1_card : (boundaryVertices K i).card = f1.card := by
    refine Finset.card_bij (fun j _ ↦ ({j} : Finset V)) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr
        ⟨(hmem_faces {j}).mpr (mem_boundaryVertices_iff_singleton_mem.mp hj),
         Finset.card_singleton j⟩
    · intro j₁ _ j₂ _ heq
      exact Finset.singleton_inj.mp heq
    · intro ρ hρ
      have hρf := Finset.mem_filter.mp hρ
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hρf.2
      exact ⟨j, mem_boundaryVertices_iff_singleton_mem.mpr ((hmem_faces {j}).mp hρf.1), rfl⟩
  rw [hf1_sum, hf2_sum, hf3_sum, ← hf1_card, boundaryEulerChar_def]
  ring

/-- Relation between boundary Euler characteristic, vertex count, and tetrahedral vertex degree:
$2\chi(\Sigma_i) = 2\lvert V_i\rvert - d_i$. -/
theorem two_mul_boundaryEulerChar_eq {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K] (i : V) :
    2 * boundaryEulerChar K i =
      2 * ((boundaryVertices K i).card : ℤ) - (vertexTetraDegree K i : ℤ) := by
  rw [boundaryEulerChar_def, vertexTetraDegree_eq_card_boundaryTriangles]
  have hz :
      (2 : ℤ) * (boundaryEdges K i).card = 3 * (boundaryTriangles K i).card := by
    exact_mod_cast two_mul_card_boundaryEdges_eq_three_mul_card_boundaryTriangles K i
  omega

/-- **Discrete Gauss–Bonnet identity**: for any dihedral-angle assignment `β` and hyper-ideal
vertex `i`, summing the combinatorial Ricci curvatures over adjacent vertices `j ∈ V_i` gives
$2\pi \chi(\Sigma_i) + \sum_{\sigma \ni i} (\pi - \sum_{j \in \sigma \setminus \{i\}}
\beta_{\sigma, i, j})$. -/
theorem discrete_gauss_bonnet_identity {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K]
    (β : Finset V → V → V → ℝ) (i : V) :
    (∑ j ∈ boundaryVertices K i,
        (2 * Real.pi -
          ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ ∧ j ∈ σ), β σ i j)) =
      2 * Real.pi * (boundaryEulerChar K i : ℝ) +
        ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ),
          (Real.pi - ∑ j ∈ σ.erase i, β σ i j) := by
  have hswap :
      (∑ j ∈ boundaryVertices K i,
          ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ ∧ j ∈ σ), β σ i j) =
        ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ),
          ∑ j ∈ σ.erase i, β σ i j := by
    have hlhs :
        (∑ j ∈ boundaryVertices K i,
            ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ ∧ j ∈ σ), β σ i j) =
          ∑ j ∈ boundaryVertices K i,
            ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ),
              (if j ∈ σ.erase i then β σ i j else 0) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (mem_boundaryVertices_iff.mp hj).1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext σ
      simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
      tauto
    have hrhs :
        (∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ),
            ∑ j ∈ boundaryVertices K i, (if j ∈ σ.erase i then β σ i j else 0)) =
          ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ),
            ∑ j ∈ σ.erase i, β σ i j := by
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_filter, mem_boundaryVertices_iff, Finset.mem_erase, ne_eq]
      constructor
      · exact fun h ↦ h.2
      · rintro ⟨hji, hjσ⟩
        refine ⟨⟨hji, ?_⟩, ⟨hji, hjσ⟩⟩
        obtain ⟨hσK, _⟩ := mem_tetrahedra_iff.mp (Finset.mem_filter.mp hσ).1
        have hiσ := (Finset.mem_filter.mp hσ).2
        exact (K.isRelLowerSet_faces hσK).2
          (Finset.insert_subset hiσ (Finset.singleton_subset_iff.mpr hjσ))
          (Finset.insert_nonempty i {j})
    rw [hlhs, Finset.sum_comm, hrhs]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hswap]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hdeg : ((tetrahedra K).filter (fun σ ↦ i ∈ σ)).card = vertexTetraDegree K i :=
    (vertexTetraDegree_def K i).symm
  rw [hdeg]
  have heuler : (2 : ℝ) * (boundaryEulerChar K i : ℝ) =
      2 * ((boundaryVertices K i).card : ℝ) - (vertexTetraDegree K i : ℝ) := by
    exact_mod_cast two_mul_boundaryEulerChar_eq K i
  have hpi : 2 * Real.pi * (boundaryEulerChar K i : ℝ) =
      ((boundaryVertices K i).card : ℝ) * (2 * Real.pi) - (vertexTetraDegree K i : ℝ) * Real.pi :=
    calc
      2 * Real.pi * (boundaryEulerChar K i : ℝ) = Real.pi * (2 * (boundaryEulerChar K i : ℝ)) :=
        by ring
      _ = Real.pi * (2 * ((boundaryVertices K i).card : ℝ) - (vertexTetraDegree K i : ℝ)) := by
        rw [heuler]
      _ = ((boundaryVertices K i).card : ℝ) * (2 * Real.pi) -
          (vertexTetraDegree K i : ℝ) * Real.pi := by
        ring
  rw [hpi]
  ring

end FiniteCounts

/-! ### 4. Canonical nontrivial witnesses -/

section Witnesses

private theorem boundaryLink_standardFourSimplexBoundary (i : Fin 5) :
    boundaryLink (AbstractSimplicialComplex.standardSuccSimplexBoundary 3) i =
      PreAbstractSimplicialComplex.simplexBoundary (Finset.univ.erase i) := by
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_boundaryLink_iff, PreAbstractSimplicialComplex.mem_simplexBoundary,
    AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff,
    AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff]
  constructor
  · rintro ⟨⟨hρne, _⟩, hiρ, -, hins⟩
    refine ⟨hρne, Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
    · intro x hx
      exact Finset.mem_erase.mpr ⟨fun h ↦ hiρ (h ▸ hx), Finset.mem_univ x⟩
    · intro heq
      apply hins.ne
      rw [← Finset.insert_erase (Finset.mem_univ i), ← heq]
  · rintro ⟨hρne, hρsub⟩
    have hiρ : i ∉ ρ := fun h ↦ (Finset.mem_erase.mp (hρsub.subset h)).1 rfl
    refine ⟨⟨hρne, hρsub.trans_subset (Finset.erase_subset _ _)⟩, hiρ,
      Finset.insert_nonempty i ρ, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩⟩
    intro heq
    apply hρsub.ne
    rw [← Finset.erase_insert hiρ, heq]

private theorem card_univ_erase_fin5 (i : Fin 5) : (Finset.univ.erase i).card = 4 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

/-- Positive witness: the boundary $\partial \Delta^4$ of the standard 4-simplex on `Fin 5` is an
ideal 3-manifold triangulation (every vertex link is $\partial \Delta^3 \cong S^2$). -/
instance instIsIdealThreeManifoldTriangulationStandardFourSimplexBoundary :
    IsIdealThreeManifoldTriangulation
      (AbstractSimplicialComplex.standardSuccSimplexBoundary 3) where
  boundaryLink_ne_bot i := by
    rw [boundaryLink_standardFourSimplexBoundary i]
    have hcard := card_univ_erase_fin5 i
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase i).card)
    have hj_mem : ({j} : Finset (Fin 5)) ∈
        PreAbstractSimplicialComplex.simplexBoundary (Finset.univ.erase i) := by
      refine PreAbstractSimplicialComplex.singleton_mem_simplexBoundary.mpr ⟨hj, fun heq ↦ ?_⟩
      rw [heq, Finset.card_singleton] at hcard
      omega
    intro hbot
    rw [hbot] at hj_mem
    exact hj_mem
  isCombinatorialSphere_link_boundaryLink i j hj := by
    rw [boundaryLink_standardFourSimplexBoundary i] at hj ⊢
    have hj_mem : ({j} : Finset (Fin 5)) ⊆ Finset.univ.erase i :=
      Finset.singleton_subset_iff.mpr
        (PreAbstractSimplicialComplex.singleton_mem_simplexBoundary.mp hj).1
    have hcard : (Finset.univ.erase i).card = 2 + 2 := card_univ_erase_fin5 i
    exact PreAbstractSimplicialComplex.isCombinatorialSphere_link_simplexBoundary (n := 2) hcard
      hj_mem (by simp)
  boundaryLink_connected i j₁ j₂ hj₁ hj₂ := by
    by_cases h12 : j₁ = j₂
    · subst h12
      exact Relation.ReflTransGen.refl
    · apply Relation.ReflTransGen.single
      refine ⟨h12, ?_⟩
      rw [boundaryLink_standardFourSimplexBoundary i] at hj₁ hj₂ ⊢
      have h1 := (PreAbstractSimplicialComplex.singleton_mem_simplexBoundary.mp hj₁).1
      have h2 := (PreAbstractSimplicialComplex.singleton_mem_simplexBoundary.mp hj₂).1
      refine PreAbstractSimplicialComplex.mem_simplexBoundary.mpr
        ⟨Finset.insert_nonempty j₁ {j₂}, Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2), fun heq ↦ ?_⟩⟩
      have hcard := card_univ_erase_fin5 i
      rw [← heq, Finset.card_pair h12] at hcard
      omega

/-- Every vertex of $\partial\Delta^4$ has tetrahedral degree 4. -/
theorem vertexTetraDegree_standardFourSimplexBoundary (i : Fin 5) :
    vertexTetraDegree (AbstractSimplicialComplex.standardSuccSimplexBoundary 3) i = 4 := by
  rw [vertexTetraDegree_eq_card_boundaryTriangles]
  have hfilter : boundaryTriangles (AbstractSimplicialComplex.standardSuccSimplexBoundary 3) i =
      (Finset.univ.erase i).powersetCard 3 := by
    ext τ
    rw [mem_boundaryTriangles_iff, boundaryLink_standardFourSimplexBoundary i,
      PreAbstractSimplicialComplex.mem_simplexBoundary, Finset.mem_powersetCard]
    have hcard_erase := card_univ_erase_fin5 i
    constructor
    · rintro ⟨⟨-, hsub⟩, hcard⟩
      exact ⟨hsub.subset, hcard⟩
    · rintro ⟨hsub, hcard⟩
      refine ⟨⟨Finset.card_pos.mp (by omega), Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩⟩,
        hcard⟩
      intro heq
      rw [heq, hcard_erase] at hcard
      omega
  rw [hfilter, Finset.card_powersetCard, card_univ_erase_fin5 i]
  decide

/-- Every vertex link of $\partial\Delta^4$ is a 2-sphere with Euler characteristic 2. -/
theorem boundaryEulerChar_standardFourSimplexBoundary (i : Fin 5) :
    boundaryEulerChar (AbstractSimplicialComplex.standardSuccSimplexBoundary 3) i = 2 := by
  have hvis : boundaryVertices (AbstractSimplicialComplex.standardSuccSimplexBoundary 3) i =
      Finset.univ.erase i := by
    ext j
    rw [mem_boundaryVertices_iff_singleton_mem, boundaryLink_standardFourSimplexBoundary i,
      PreAbstractSimplicialComplex.singleton_mem_simplexBoundary, Finset.mem_erase,
      and_iff_left (Finset.mem_univ j)]
    constructor
    · exact fun ⟨hji, _⟩ ↦ hji
    · intro hji
      refine ⟨hji, fun heq ↦ ?_⟩
      have hcard := congrArg Finset.card heq
      rw [card_univ_erase_fin5 i, Finset.card_singleton] at hcard
      omega
  have h2 := two_mul_boundaryEulerChar_eq
    (AbstractSimplicialComplex.standardSuccSimplexBoundary 3) i
  rw [hvis, card_univ_erase_fin5 i, vertexTetraDegree_standardFourSimplexBoundary i] at h2
  omega

/-- Negative witness: the solid 3-simplex `⊤` on `Fin 4` is not an ideal 3-manifold triangulation
(its vertex links are closed 2-simplices, whose edge links are 1-balls rather than 1-spheres). -/
theorem not_isIdealThreeManifoldTriangulation_top_fin4 :
    ¬ IsIdealThreeManifoldTriangulation (⊤ : AbstractSimplicialComplex (Fin 4)) := by
  intro h
  have hlink0 :
      boundaryLink (⊤ : AbstractSimplicialComplex (Fin 4)) 0 =
        PreAbstractSimplicialComplex.simplex (Finset.univ.erase 0) := by
    refine SetLike.ext fun ρ ↦ ?_
    rw [mem_boundaryLink_iff, PreAbstractSimplicialComplex.mem_simplex,
      TauCeti.AbstractSimplicialComplex.mem_top_iff,
      TauCeti.AbstractSimplicialComplex.mem_top_iff]
    constructor
    · rintro ⟨hρne, h0ρ, -⟩
      exact ⟨hρne, fun x hx ↦ Finset.mem_erase.mpr ⟨fun hx0 ↦ h0ρ (hx0 ▸ hx), Finset.mem_univ x⟩⟩
    · rintro ⟨hρne, hsub⟩
      have h0ρ : (0 : Fin 4) ∉ ρ := fun h0 ↦ (Finset.mem_erase.mp (hsub h0)).1 rfl
      exact ⟨hρne, h0ρ, Finset.insert_nonempty 0 ρ⟩
  have h1mem : ({1} : Finset (Fin 4)) ∈ boundaryLink (⊤ : AbstractSimplicialComplex (Fin 4)) 0 := by
    rw [hlink0, PreAbstractSimplicialComplex.mem_simplex]
    exact ⟨Finset.singleton_nonempty 1,
      Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ 1⟩)⟩
  have hsphere := h.isCombinatorialSphere_link_boundaryLink 0 1 h1mem
  have hball :
      PreAbstractSimplicialComplex.IsCombinatorialBall
        (PreAbstractSimplicialComplex.link
          (boundaryLink (⊤ : AbstractSimplicialComplex (Fin 4)) 0) {1}) 1 := by
    rw [hlink0, PreAbstractSimplicialComplex.link_simplex
      (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ 1⟩))]
    apply PreAbstractSimplicialComplex.isCombinatorialBall_simplex
    rw [Finset.card_sdiff_of_subset
      (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ 1⟩)),
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin, Finset.card_singleton]
  exact hsphere.not_isCombinatorialBall hball

end Witnesses

end Papers.arxiv_2309_01205
