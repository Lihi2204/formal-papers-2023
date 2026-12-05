module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Xu, Chao Zheng, "Rigidity of generalized
   Thurston's sphere packings on 3-dimensional manifolds with boundary", arXiv:2309.02457,
   https://arxiv.org/abs/2309.02457, DOI: https://doi.org/10.1142/s0219199724500354. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Basic.Real.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Link

/-!
# Ideal 3-Manifold Triangulations, Link Euler Characteristic, and Combinatorial Reindexing

Combinatorial foundations for ideally triangulated compact $3$-dimensional manifolds with boundary
$(\Sigma, \mathcal{T})$ on a finite cone-vertex type `V`, finite simplex and incidence sets,
closed-surface vertex-link double counting and Euler characteristic identities, edge--tetrahedron
and neighbor--edge summation reindexing, canonical $4$-vertex and $6$-edge indexing of any
tetrahedron, and the concrete $5$-tetrahedron $3$-sphere witness given by the boundary of the
standard $4$-simplex. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_02457.IdealTriangulation3`: finite ideally triangulated compact
  $3$-manifold with boundary on cone-vertex set `V`, modeled as a nonempty closed weak
  $3$-pseudomanifold `AbstractSimplicialComplex V` whose vertex links are connected combinatorial
  $2$-manifolds (`IsPseudomanifold 2` and `IsCombinatorialManifold 2`).
- `Papers.arxiv_2309_02457.IdealTriangulation3.edges`,
  `Papers.arxiv_2309_02457.IdealTriangulation3.faces`,
  `Papers.arxiv_2309_02457.IdealTriangulation3.tetrahedra`,
  `Papers.arxiv_2309_02457.IdealTriangulation3.neighbors`,
  `Papers.arxiv_2309_02457.IdealTriangulation3.incidentTetrahedra`: finite simplex and
  incidence sets defined without requiring `[DecidableEq V]` binders.
- `Papers.arxiv_2309_02457.IdealTriangulation3.card_incidentTetrahedra_of_face`,
  `Papers.arxiv_2309_02457.IdealTriangulation3.two_mul_card_vertexLinkEdges_eq`,
  `Papers.arxiv_2309_02457.IdealTriangulation3.linkEulerChar`,
  `Papers.arxiv_2309_02457.IdealTriangulation3.two_mul_card_neighbors_eq`: interior $2$-face
  incidence degree $2$, closed-surface link edge--face relation
  $2\lvert E_i\rvert = 3\lvert F_i\rvert$, and the vertex-degree identity
  $2\lvert N(i)\rvert = 2\chi(\Sigma_i) + \lvert F_i\rvert$.
- `Papers.arxiv_2309_02457.IdealTriangulation3.two_mul_sum_edges_eq`,
  `Papers.arxiv_2309_02457.IdealTriangulation3.sum_edges_incidentTetrahedra_eq`,
  `Papers.arxiv_2309_02457.IdealTriangulation3.sum_neighbors_incidentTetrahedra_eq`:
  combinatorial double-sum reindexing across unordered edges, ordered neighbor pairs, and
  tetrahedra.
- `Papers.arxiv_2309_02457.tetraEquiv`, `Papers.arxiv_2309_02457.tetraEdgePair`,
  `Papers.arxiv_2309_02457.tetraEdge`, `Papers.arxiv_2309_02457.tetraEdgeEquiv`: canonical
  `Fin 4` vertex bijection and lexicographic `Fin 6` edge bijection onto `σ.powersetCard 2`.
- `Papers.arxiv_2309_02457.boundaryFourSimplex`: concrete `IdealTriangulation3 (Fin 5)` witness
  built from `AbstractSimplicialComplex.standardSuccSimplexBoundary 3` ($5$ tetrahedra, $10$
  edges, edge degree $3$, and vertex-link Euler characteristic $2$).

## Source correspondence

- Ideal triangulation $(\Sigma, \mathcal{T})$, cone vertices $V$, edges $E$, faces $F$, and
  hyper-ideal tetrahedra $T$ (`intersectant_sphere_packing0416.tex`,
  Section 1, lines 98--128, `arXiv:2309.02457`): `IdealTriangulation3`, `edges`, `faces`,
  `tetrahedra`, `neighbors`, `incidentTetrahedra`, `tetraEquiv`, `tetraEdgeEquiv`,
  `boundaryFourSimplex`.
- Tangential specialization and boundary-component Euler characteristic identity
  (`intersectant_sphere_packing0416.tex`, Remark 1.5,
  lines 226--235, `arXiv:2309.02457`): `vertexLinkVertices`, `vertexLinkEdges`,
  `vertexLinkFaces`, `linkEulerChar`, `two_mul_card_vertexLinkEdges_eq`,
  `two_mul_card_neighbors_eq`, `sum_neighbors_incidentTetrahedra_eq`.
-/

public section

namespace Papers.arxiv_2309_02457

section TriangulationStructure

/-- An ideally triangulated compact $3$-dimensional manifold with boundary $(\Sigma, \mathcal{T})$
on finite cone-vertex type `V`. Coning off the boundary components $\Sigma_v$ ($v \in V$) yields a
nonempty finite abstract simplicial complex whose underlying $3$-complex is a closed weak
$3$-pseudomanifold and whose vertex links $\Sigma_v$ are connected combinatorial $2$-manifolds
(closed surfaces of arbitrary genus). -/
structure IdealTriangulation3 (V : Type*) [Fintype V] where
  /-- Underlying abstract simplicial complex $\mathcal{T}$ on the cone-vertex set `V`. -/
  complex : AbstractSimplicialComplex V
  /-- The triangulation contains at least one simplex. -/
  nonempty_complex : complex.toPreAbstractSimplicialComplex ≠ ⊥
  /-- Pure $3$-dimensionality and exact two-tetrahedron incidence on every $2$-face. -/
  closed_three : complex.IsClosedWeakPseudomanifold 3
  /-- Each boundary component link $\Sigma_v$ is a strongly connected $2$-pseudomanifold. -/
  link_pseudomanifold :
    ∀ v : V,
      (@PreAbstractSimplicialComplex.link V (Classical.decEq V)
        complex.toPreAbstractSimplicialComplex {v}).IsPseudomanifold 2
  /-- Each boundary component link $\Sigma_v$ is a combinatorial $2$-manifold. -/
  link_manifold :
    ∀ v : V,
      @PreAbstractSimplicialComplex.IsCombinatorialManifold V (Classical.decEq V)
        (@PreAbstractSimplicialComplex.link V (Classical.decEq V)
          complex.toPreAbstractSimplicialComplex {v}) 2

end TriangulationStructure

namespace IdealTriangulation3

section SimplicesAndIncidence

variable {V : Type*} [Fintype V]

/-- Every cone point `v : V` forms a singleton vertex `{v}` of `T.complex`. -/
@[simp]
theorem mem_singleton (T : IdealTriangulation3 V) (v : V) :
    ({v} : Finset V) ∈ T.complex :=
  T.complex.singleton_mem v

/-- The vertex type `V` of any `IdealTriangulation3 V` is nonempty. -/
theorem nonempty_vertex (T : IdealTriangulation3 V) : Nonempty V := by
  by_contra hE
  rw [not_nonempty_iff] at hE
  apply T.nonempty_complex
  ext σ
  constructor
  · intro hσ
    obtain ⟨v, -⟩ := (T.complex.isRelLowerSet_faces hσ).1
    exact (IsEmpty.false v).elim
  · intro hσ
    exact False.elim hσ

/-- Every nonempty subset of a face of `T.complex` belongs to `T.complex`. -/
theorem mem_complex_of_subset (T : IdealTriangulation3 V) {σ τ : Finset V}
    (hσ : σ ∈ T.complex) (hτσ : τ ⊆ σ) (hτ : τ.Nonempty) : τ ∈ T.complex :=
  (T.complex.isRelLowerSet_faces hσ).2 hτσ hτ

/-- Underlying $3$-dimensional purity of `T.complex`. -/
theorem isPure_three (T : IdealTriangulation3 V) :
    T.complex.toPreAbstractSimplicialComplex.IsPure 3 :=
  (AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp
    (AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp T.closed_three).1).isPure

/-- Finite set $E$ of edges ($1$-simplices, cardinality $2$) of `T`. -/
noncomputable def edges (T : IdealTriangulation3 V) : Finset (Finset V) :=
  @Finset.filter _ (· ∈ T.complex) (Classical.decPred _)
    ((Finset.univ : Finset V).powersetCard 2)

/-- Definitional equation for `IdealTriangulation3.edges`. -/
theorem edges_def (T : IdealTriangulation3 V) :
    T.edges =
      @Finset.filter _ (· ∈ T.complex) (Classical.decPred _)
        ((Finset.univ : Finset V).powersetCard 2) := by
  rfl

/-- Membership in `T.edges`: `e` is a simplex of `T.complex` of cardinality `2`. -/
@[simp]
theorem mem_edges_iff (T : IdealTriangulation3 V) {e : Finset V} :
    e ∈ T.edges ↔ e ∈ T.complex ∧ e.card = 2 := by
  rw [edges_def, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powersetCard_univ]
  exact and_comm

/-- Finite set $F$ of triangular faces ($2$-simplices, cardinality $3$) of `T`. -/
noncomputable def faces (T : IdealTriangulation3 V) : Finset (Finset V) :=
  @Finset.filter _ (· ∈ T.complex) (Classical.decPred _)
    ((Finset.univ : Finset V).powersetCard 3)

/-- Definitional equation for `IdealTriangulation3.faces`. -/
theorem faces_def (T : IdealTriangulation3 V) :
    T.faces =
      @Finset.filter _ (· ∈ T.complex) (Classical.decPred _)
        ((Finset.univ : Finset V).powersetCard 3) := by
  rfl

/-- Membership in `T.faces`: `f` is a simplex of `T.complex` of cardinality `3`. -/
@[simp]
theorem mem_faces_iff (T : IdealTriangulation3 V) {f : Finset V} :
    f ∈ T.faces ↔ f ∈ T.complex ∧ f.card = 3 := by
  rw [faces_def, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powersetCard_univ]
  exact and_comm

/-- Finite set $T$ of tetrahedra ($3$-simplices, cardinality $4$) of `T`. -/
noncomputable def tetrahedra (T : IdealTriangulation3 V) : Finset (Finset V) :=
  @Finset.filter _ (· ∈ T.complex) (Classical.decPred _)
    ((Finset.univ : Finset V).powersetCard 4)

/-- Definitional equation for `IdealTriangulation3.tetrahedra`. -/
theorem tetrahedra_def (T : IdealTriangulation3 V) :
    T.tetrahedra =
      @Finset.filter _ (· ∈ T.complex) (Classical.decPred _)
        ((Finset.univ : Finset V).powersetCard 4) := by
  rfl

/-- Membership in `T.tetrahedra`: `σ` is a simplex of `T.complex` of cardinality `4`. -/
@[simp]
theorem mem_tetrahedra_iff (T : IdealTriangulation3 V) {σ : Finset V} :
    σ ∈ T.tetrahedra ↔ σ ∈ T.complex ∧ σ.card = 4 := by
  rw [tetrahedra_def, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powersetCard_univ]
  exact and_comm

/-- Finite set of vertices $j \in V$ joined to `i` by an edge in `T.edges`. -/
noncomputable def neighbors (T : IdealTriangulation3 V) (i : V) : Finset V :=
  @Finset.filter _ (fun j ↦ j ≠ i ∧ ∃ e ∈ T.edges, i ∈ e ∧ j ∈ e) (Classical.decPred _)
    (Finset.univ : Finset V)

/-- Definitional equation for `IdealTriangulation3.neighbors`. -/
theorem neighbors_def (T : IdealTriangulation3 V) (i : V) :
    T.neighbors i =
      @Finset.filter _ (fun j ↦ j ≠ i ∧ ∃ e ∈ T.edges, i ∈ e ∧ j ∈ e) (Classical.decPred _)
        (Finset.univ : Finset V) := by
  rfl

/-- Equality-free characterization of `j ∈ T.neighbors i`. -/
theorem mem_neighbors_iff_exists_edge (T : IdealTriangulation3 V) {i j : V} :
    j ∈ T.neighbors i ↔ j ≠ i ∧ ∃ e ∈ T.edges, i ∈ e ∧ j ∈ e := by
  rw [neighbors_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp

/-- Membership in `T.neighbors i` via the unordered pair `{i, j}`. -/
@[simp]
theorem mem_neighbors_iff [DecidableEq V] (T : IdealTriangulation3 V) {i j : V} :
    j ∈ T.neighbors i ↔ ({i, j} : Finset V) ∈ T.edges := by
  rw [mem_neighbors_iff_exists_edge]
  constructor
  · rintro ⟨hne, e, he, hi, hj⟩
    have hsub : ({i, j} : Finset V) ⊆ e :=
      Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩
    have hcard : ({i, j} : Finset V).card = 2 := Finset.card_pair hne.symm
    have hecard : e.card = 2 := (T.mem_edges_iff.mp he).2
    have heq : ({i, j} : Finset V) = e :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    exact heq ▸ he
  · intro he
    have hcard : ({i, j} : Finset V).card = 2 := (T.mem_edges_iff.mp he).2
    have hne : i ≠ j := by
      intro h
      subst h
      simp at hcard
    exact ⟨hne.symm, {i, j}, he, Finset.mem_insert_self i {j},
      Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩

/-- No vertex is a neighbor of itself. -/
theorem ne_of_mem_neighbors (T : IdealTriangulation3 V) {i j : V}
    (hj : j ∈ T.neighbors i) : j ≠ i :=
  (T.mem_neighbors_iff_exists_edge.mp hj).1

/-- Irreflexivity of `T.neighbors`. -/
@[simp]
theorem notMem_neighbors_self (T : IdealTriangulation3 V) (i : V) :
    i ∉ T.neighbors i :=
  fun h ↦ T.ne_of_mem_neighbors h rfl

/-- Symmetry of the neighbor relation in `T`. -/
theorem mem_neighbors_comm (T : IdealTriangulation3 V) {i j : V} :
    j ∈ T.neighbors i ↔ i ∈ T.neighbors j := by
  classical
  simp [Finset.pair_comm]

/-- Finite set of tetrahedra `σ ∈ T.tetrahedra` containing a given subset `s : Finset V`. -/
noncomputable def incidentTetrahedra (T : IdealTriangulation3 V) (s : Finset V) :
    Finset (Finset V) :=
  @Finset.filter _ (s ⊆ ·) (Classical.decPred _) T.tetrahedra

/-- Definitional equation for `IdealTriangulation3.incidentTetrahedra`. -/
theorem incidentTetrahedra_def (T : IdealTriangulation3 V) (s : Finset V) :
    T.incidentTetrahedra s =
      @Finset.filter _ (s ⊆ ·) (Classical.decPred _) T.tetrahedra := by
  rfl

/-- Membership in `T.incidentTetrahedra s`: `σ` is a tetrahedron of `T` containing `s`. -/
@[simp]
theorem mem_incidentTetrahedra_iff (T : IdealTriangulation3 V) {s σ : Finset V} :
    σ ∈ T.incidentTetrahedra s ↔ σ ∈ T.tetrahedra ∧ s ⊆ σ := by
  rw [incidentTetrahedra_def, @Finset.mem_filter _ _ (Classical.decPred _)]

end SimplicesAndIncidence

section StructuralAndEulerChar

variable {V : Type*} [Fintype V]

/-- Every simplex of `T.complex` is contained in at least one tetrahedron of `T`. -/
theorem exists_tetrahedron_of_mem_complex (T : IdealTriangulation3 V) {s : Finset V}
    (hs : s ∈ T.complex) : ∃ σ ∈ T.tetrahedra, s ⊆ σ := by
  obtain ⟨σ, hσK, hsσ, hσcard⟩ := T.isPure_three.exists_coface hs
  exact ⟨σ, T.mem_tetrahedra_iff.mpr ⟨hσK, hσcard⟩, hsσ⟩

/-- Every vertex `i : V` belongs to at least one tetrahedron of `T`. -/
theorem exists_tetrahedron_of_vertex (T : IdealTriangulation3 V) (i : V) :
    ∃ σ ∈ T.tetrahedra, i ∈ σ := by
  obtain ⟨σ, hσ, hiσ⟩ := T.exists_tetrahedron_of_mem_complex (T.mem_singleton i)
  exact ⟨σ, hσ, Finset.singleton_subset_iff.mp hiσ⟩

/-- Every edge `e ∈ T.edges` is contained in at least one tetrahedron of `T`. -/
theorem exists_tetrahedron_of_edge (T : IdealTriangulation3 V) {e : Finset V}
    (he : e ∈ T.edges) : ∃ σ ∈ T.tetrahedra, e ⊆ σ :=
  T.exists_tetrahedron_of_mem_complex (T.mem_edges_iff.mp he).1

/-- The set of tetrahedra of `T` is nonempty. -/
theorem tetrahedra_nonempty (T : IdealTriangulation3 V) : T.tetrahedra.Nonempty := by
  obtain ⟨i⟩ := T.nonempty_vertex
  obtain ⟨σ, hσ, -⟩ := T.exists_tetrahedron_of_vertex i
  exact ⟨σ, hσ⟩

/-- Every triangular face `f ∈ T.faces` is contained in exactly `2` tetrahedra of `T`. -/
theorem card_incidentTetrahedra_of_face (T : IdealTriangulation3 V) {f : Finset V}
    (hf : f ∈ T.faces) : (T.incidentTetrahedra f).card = 2 := by
  obtain ⟨hfK, hfcard⟩ := T.mem_faces_iff.mp hf
  have hridge : T.complex.toPreAbstractSimplicialComplex.IsRidge 3 f :=
    PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨hfK, hfcard⟩
  obtain ⟨hweakK, hbdryK⟩ :=
    AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp T.closed_three
  have hweak : T.complex.toPreAbstractSimplicialComplex.IsWeakPseudomanifold 3 :=
    AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp hweakK
  have hbdry : T.complex.toPreAbstractSimplicialComplex.pseudomanifoldBoundary 3 = ⊥ := by
    rwa [AbstractSimplicialComplex.pseudomanifoldBoundary_toPreAbstractSimplicialComplex]
  have hnot_bdry : ¬ T.complex.toPreAbstractSimplicialComplex.IsBoundaryRidge 3 f :=
    PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff.mp hbdry f
  have hint : T.complex.toPreAbstractSimplicialComplex.IsInteriorRidge 3 f :=
    (hweak.isInteriorRidge_iff_not_isBoundaryRidge).mpr ⟨hridge, hnot_bdry⟩
  have hencard : (T.complex.toPreAbstractSimplicialComplex.incidentFacets 3 f).encard = 2 :=
    (PreAbstractSimplicialComplex.isInteriorRidge_iff.mp hint).2
  have hset : (T.incidentTetrahedra f : Set (Finset V)) =
      T.complex.toPreAbstractSimplicialComplex.incidentFacets 3 f := by
    ext σ
    simp only [Finset.mem_coe, mem_incidentTetrahedra_iff, mem_tetrahedra_iff,
      PreAbstractSimplicialComplex.mem_incidentFacets_iff]
    tauto
  rw [← hset, ← (Finset.finite_toSet (T.incidentTetrahedra f)).cast_ncard_eq,
    Set.ncard_coe_finset] at hencard
  exact Nat.cast_injective (R := ℕ∞) hencard

/-- Vertex set of the boundary-surface link $\Sigma_i$ at cone vertex `i`, equal to
`T.neighbors i`. -/
noncomputable def vertexLinkVertices (T : IdealTriangulation3 V) (i : V) : Finset V :=
  T.neighbors i

/-- Definitional equation for `IdealTriangulation3.vertexLinkVertices`. -/
theorem vertexLinkVertices_def (T : IdealTriangulation3 V) (i : V) :
    T.vertexLinkVertices i = T.neighbors i := by
  rfl

/-- Membership in `T.vertexLinkVertices i`. -/
@[simp]
theorem mem_vertexLinkVertices_iff (T : IdealTriangulation3 V) {i j : V} :
    j ∈ T.vertexLinkVertices i ↔ j ∈ T.neighbors i := by
  rfl

/-- Edge set of the boundary-surface link $\Sigma_i$ at cone vertex `i`, consisting of edges
`e ∈ T.edges` avoiding `i` that span a face of `T` together with `i`. -/
noncomputable def vertexLinkEdges (T : IdealTriangulation3 V) (i : V) : Finset (Finset V) :=
  @Finset.filter _ (fun e ↦ i ∉ e ∧ ∃ f ∈ T.faces, i ∈ f ∧ e ⊆ f) (Classical.decPred _) T.edges

/-- Definitional equation for `IdealTriangulation3.vertexLinkEdges`. -/
theorem vertexLinkEdges_def (T : IdealTriangulation3 V) (i : V) :
    T.vertexLinkEdges i =
      @Finset.filter _ (fun e ↦ i ∉ e ∧ ∃ f ∈ T.faces, i ∈ f ∧ e ⊆ f) (Classical.decPred _)
        T.edges := by
  rfl

/-- Equality-free characterization of `e ∈ T.vertexLinkEdges i`. -/
theorem mem_vertexLinkEdges_iff_exists_face (T : IdealTriangulation3 V) {i : V}
    {e : Finset V} :
    e ∈ T.vertexLinkEdges i ↔ e ∈ T.edges ∧ i ∉ e ∧ ∃ f ∈ T.faces, i ∈ f ∧ e ⊆ f := by
  rw [vertexLinkEdges_def, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- Characterization of `e ∈ T.vertexLinkEdges i` via `insert i e ∈ T.faces`. -/
@[simp]
theorem mem_vertexLinkEdges_iff [DecidableEq V] (T : IdealTriangulation3 V) {i : V}
    {e : Finset V} :
    e ∈ T.vertexLinkEdges i ↔ e ∈ T.edges ∧ i ∉ e ∧ insert i e ∈ T.faces := by
  rw [mem_vertexLinkEdges_iff_exists_face]
  refine and_congr_right fun he ↦ and_congr_right fun hni ↦ ?_
  constructor
  · rintro ⟨f, hf, hif, hef⟩
    have hsub : insert i e ⊆ f := Finset.insert_subset_iff.mpr ⟨hif, hef⟩
    have hecard : e.card = 2 := (T.mem_edges_iff.mp he).2
    have hfcard : f.card = 3 := (T.mem_faces_iff.mp hf).2
    have hcard : (insert i e).card = 3 := by
      rw [Finset.card_insert_of_notMem hni, hecard]
    have heq : insert i e = f := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact heq ▸ hf
  · intro hins
    exact ⟨insert i e, hins, Finset.mem_insert_self i e, Finset.subset_insert i e⟩

/-- Face set of the boundary-surface link $\Sigma_i$ at cone vertex `i`, indexed by the incident
tetrahedra `T.incidentTetrahedra {i}` (whose vertex triangles $\triangle_i \subset \sigma$ form the
$2$-simplices of $\Sigma_i$). -/
noncomputable def vertexLinkFaces (T : IdealTriangulation3 V) (i : V) : Finset (Finset V) :=
  T.incidentTetrahedra {i}

/-- Definitional equation for `IdealTriangulation3.vertexLinkFaces`. -/
theorem vertexLinkFaces_def (T : IdealTriangulation3 V) (i : V) :
    T.vertexLinkFaces i = T.incidentTetrahedra {i} := by
  rfl

/-- Membership in `T.vertexLinkFaces i`: `σ` is a tetrahedron of `T` containing `i`. -/
@[simp]
theorem mem_vertexLinkFaces_iff (T : IdealTriangulation3 V) {i : V} {σ : Finset V} :
    σ ∈ T.vertexLinkFaces i ↔ σ ∈ T.tetrahedra ∧ i ∈ σ := by
  rw [vertexLinkFaces_def, mem_incidentTetrahedra_iff, Finset.singleton_subset_iff]

/-- Correspondence between `T.vertexLinkEdges i` and the $1$-simplices of the simplicial link
`T.complex.toPreAbstractSimplicialComplex.link {i}`. -/
theorem mem_vertexLinkEdges_iff_mem_link [DecidableEq V] (T : IdealTriangulation3 V) {i : V}
    {e : Finset V} :
    e ∈ T.vertexLinkEdges i ↔
      e ∈ T.complex.toPreAbstractSimplicialComplex.link {i} ∧ e.card = 2 := by
  rw [mem_vertexLinkEdges_iff, PreAbstractSimplicialComplex.mem_link_nonempty]
  constructor
  · rintro ⟨he, hni, hins⟩
    have hecard : e.card = 2 := (T.mem_edges_iff.mp he).2
    have hK : e ∪ {i} ∈ T.complex.toPreAbstractSimplicialComplex := by
      have heq : e ∪ {i} = insert i e := by ext x; simp
      rw [heq]
      exact (T.mem_faces_iff.mp hins).1
    exact ⟨⟨Finset.card_pos.mp (by omega), Finset.disjoint_singleton_right.mpr hni, hK⟩, hecard⟩
  · rintro ⟨⟨hene, hdisj, hK⟩, hecard⟩
    have hni : i ∉ e := Finset.disjoint_singleton_right.mp hdisj
    have heq : e ∪ {i} = insert i e := by ext x; simp
    rw [heq] at hK
    refine ⟨T.mem_edges_iff.mpr
      ⟨T.mem_complex_of_subset hK (Finset.subset_insert i e) hene, hecard⟩, hni, ?_⟩
    refine T.mem_faces_iff.mpr ⟨hK, ?_⟩
    rw [Finset.card_insert_of_notMem hni, hecard]

/-- Any `[DecidableEq V]` instance makes `T.complex.toPreAbstractSimplicialComplex.link {v}` a
connected $2$-pseudomanifold. -/
theorem link_isPseudomanifold [DecidableEq V] (T : IdealTriangulation3 V) (v : V) :
    (T.complex.toPreAbstractSimplicialComplex.link {v}).IsPseudomanifold 2 := by
  convert T.link_pseudomanifold v

/-- Any `[DecidableEq V]` instance makes `T.complex.toPreAbstractSimplicialComplex.link {v}` a
combinatorial $2$-manifold. -/
theorem link_isCombinatorialManifold [DecidableEq V] (T : IdealTriangulation3 V) (v : V) :
    (T.complex.toPreAbstractSimplicialComplex.link {v}).IsCombinatorialManifold 2 := by
  convert T.link_manifold v

/-- Every boundary component link $\Sigma_v$ has topological dimension `2` as a nonvoid
combinatorial $2$-manifold. -/
theorem dimension_link_eq_two [DecidableEq V] (T : IdealTriangulation3 V) (v : V) :
    PreAbstractSimplicialComplex.dimension
        (T.complex.toPreAbstractSimplicialComplex.link {v}) = (2 : WithBot ℕ∞) := by
  have hman := T.link_isCombinatorialManifold v
  have hne : T.complex.toPreAbstractSimplicialComplex.link {v} ≠ ⊥ := by
    obtain ⟨σ, hσ, hvσ⟩ := T.exists_tetrahedron_of_vertex v
    obtain ⟨hσK, hσcard⟩ := T.mem_tetrahedra_iff.mp hσ
    have herase_card : (σ.erase v).card = 3 := by
      rw [Finset.card_erase_of_mem hvσ, hσcard]
    have hmem : σ.erase v ∈ T.complex.toPreAbstractSimplicialComplex.link {v} := by
      rw [PreAbstractSimplicialComplex.mem_link_nonempty]
      refine ⟨Finset.card_pos.mp (by omega), Finset.disjoint_singleton_right.mpr
        (Finset.notMem_erase v σ), ?_⟩
      have hu : σ.erase v ∪ {v} = σ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro (⟨-, hx⟩ | rfl) <;> assumption
        · intro hx
          by_cases hxv : x = v
          · exact Or.inr hxv
          · exact Or.inl ⟨hxv, hx⟩
      rw [hu]
      exact hσK
    intro hbot
    rw [hbot] at hmem
    exact hmem
  exact hman.dimension_eq hne

/-- Every boundary component link $\Sigma_v$ is a closed weak $2$-pseudomanifold. -/
theorem link_isClosedWeakPseudomanifold [DecidableEq V] (T : IdealTriangulation3 V) (v : V) :
    (T.complex.toPreAbstractSimplicialComplex.link {v}).IsClosedWeakPseudomanifold 2 := by
  have hpm : (T.complex.toPreAbstractSimplicialComplex.link {v}).IsPseudomanifold 2 := by
    convert T.link_pseudomanifold v
  refine PreAbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mpr
    ⟨hpm.isWeakPseudomanifold, ?_⟩
  rw [PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff]
  intro e hbdry
  obtain ⟨hridge_raw, hencard⟩ := PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hbdry
  have hridge := PreAbstractSimplicialComplex.isRidge_iff.mp hridge_raw
  have he_vle : e ∈ T.vertexLinkEdges v :=
    (T.mem_vertexLinkEdges_iff_mem_link).mpr hridge
  obtain ⟨-, hnv, hins⟩ := T.mem_vertexLinkEdges_iff.mp he_vle
  have hcard2 : (T.incidentTetrahedra (insert v e)).card = 2 :=
    T.card_incidentTetrahedra_of_face hins
  obtain ⟨σ₁, σ₂, hne, hpair⟩ := Finset.card_eq_two.mp hcard2
  have hmem1 : σ₁ ∈ T.incidentTetrahedra (insert v e) := by
    rw [hpair]; exact Finset.mem_insert_self σ₁ {σ₂}
  have hmem2 : σ₂ ∈ T.incidentTetrahedra (insert v e) := by
    rw [hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self σ₂)
  obtain ⟨hσ₁, hsub₁⟩ := T.mem_incidentTetrahedra_iff.mp hmem1
  obtain ⟨hσ₂, hsub₂⟩ := T.mem_incidentTetrahedra_iff.mp hmem2
  have hv₁ : v ∈ σ₁ := hsub₁ (Finset.mem_insert_self v e)
  have hv₂ : v ∈ σ₂ := hsub₂ (Finset.mem_insert_self v e)
  have inc_erase : ∀ {σ : Finset V}, σ ∈ T.tetrahedra → insert v e ⊆ σ →
      σ.erase v ∈ (T.complex.toPreAbstractSimplicialComplex.link {v}).incidentFacets 2 e := by
    intro σ hσ hsub
    obtain ⟨hσK, hσc⟩ := T.mem_tetrahedra_iff.mp hσ
    have hvσ : v ∈ σ := hsub (Finset.mem_insert_self v e)
    have hcard_er : (σ.erase v).card = 3 := by rw [Finset.card_erase_of_mem hvσ, hσc]
    rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff]
    refine ⟨?_, ?_, hcard_er⟩
    · rw [PreAbstractSimplicialComplex.mem_link_nonempty]
      refine ⟨Finset.card_pos.mp (by omega),
        Finset.disjoint_singleton_right.mpr (Finset.notMem_erase v σ), ?_⟩
      have hu : σ.erase v ∪ {v} = σ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro (⟨-, hx⟩ | rfl) <;> assumption
        · intro hx
          exact if hxv : x = v then Or.inr hxv else Or.inl ⟨hxv, hx⟩
      rw [hu]; exact hσK
    · intro x hxe
      exact Finset.mem_erase.mpr ⟨fun hxv ↦ hnv (hxv ▸ hxe),
        hsub (Finset.mem_insert_of_mem hxe)⟩
  have h1 := inc_erase hσ₁ hsub₁
  have h2 := inc_erase hσ₂ hsub₂
  have hne_er : σ₁.erase v ≠ σ₂.erase v := by
    intro heq
    apply hne
    rw [← Finset.insert_erase hv₁, ← Finset.insert_erase hv₂, heq]
  have hsub_pair : ({σ₁.erase v, σ₂.erase v} : Set (Finset V)) ⊆
      (T.complex.toPreAbstractSimplicialComplex.link {v}).incidentFacets 2 e := by
    rintro τ (rfl | rfl)
    · exact h1
    · exact h2
  have hle : (2 : ℕ∞) ≤ 1 := by
    calc (2 : ℕ∞) = ({σ₁.erase v, σ₂.erase v} : Set (Finset V)).encard :=
          (Set.encard_pair hne_er).symm
      _ ≤ ((T.complex.toPreAbstractSimplicialComplex.link {v}).incidentFacets 2 e).encard :=
          Set.encard_mono hsub_pair
      _ = 1 := hencard
  exact absurd hle (by decide)

/-- Closed-surface link edge--face double-counting identity
`2 * (T.vertexLinkEdges i).card = 3 * (T.incidentTetrahedra {i}).card`. -/
theorem two_mul_card_vertexLinkEdges_eq (T : IdealTriangulation3 V) (i : V) :
    2 * (T.vertexLinkEdges i).card = 3 * (T.incidentTetrahedra {i}).card := by
  classical
  let Fi : Finset (Finset V) := T.faces.filter (i ∈ ·)
  have hcard_Fi : (T.vertexLinkEdges i).card = Fi.card := by
    refine Finset.card_bij (fun e _ ↦ insert i e) ?_ ?_ ?_
    · intro e he
      obtain ⟨-, -, hins⟩ := T.mem_vertexLinkEdges_iff.mp he
      exact Finset.mem_filter.mpr ⟨hins, Finset.mem_insert_self i e⟩
    · intro e₁ he₁ e₂ he₂ heq
      have hni₁ := (T.mem_vertexLinkEdges_iff.mp he₁).2.1
      have hni₂ := (T.mem_vertexLinkEdges_iff.mp he₂).2.1
      have her := congrArg (fun s : Finset V ↦ s.erase i) heq
      simpa [Finset.erase_insert hni₁, Finset.erase_insert hni₂] using her
    · intro f hf
      obtain ⟨hf_mem, hif⟩ := Finset.mem_filter.mp hf
      obtain ⟨hfK, hfcard⟩ := T.mem_faces_iff.mp hf_mem
      refine ⟨f.erase i, ?_, Finset.insert_erase hif⟩
      have her_card : (f.erase i).card = 2 := by
        rw [Finset.card_erase_of_mem hif, hfcard]
      have her_edge : f.erase i ∈ T.edges :=
        T.mem_edges_iff.mpr ⟨T.mem_complex_of_subset hfK (Finset.erase_subset i f)
          (Finset.card_pos.mp (by omega)), her_card⟩
      exact T.mem_vertexLinkEdges_iff.mpr
        ⟨her_edge, Finset.notMem_erase i f, (Finset.insert_erase hif).symm ▸ hf_mem⟩
  rw [hcard_Fi]
  have hsum_left :
      ∑ f ∈ Fi, ∑ σ ∈ T.incidentTetrahedra {i}, (if f ⊆ σ then (1 : ℕ) else 0) =
        2 * Fi.card := by
    have hterm : ∀ f ∈ Fi,
        ∑ σ ∈ T.incidentTetrahedra {i}, (if f ⊆ σ then (1 : ℕ) else 0) = 2 := by
      intro f hf
      obtain ⟨hf_mem, hif⟩ := Finset.mem_filter.mp hf
      rw [← Finset.card_filter]
      have hfilt : (T.incidentTetrahedra {i}).filter (f ⊆ ·) = T.incidentTetrahedra f := by
        ext σ
        simp only [Finset.mem_filter, mem_incidentTetrahedra_iff, Finset.singleton_subset_iff]
        exact ⟨fun ⟨⟨hσ, _⟩, hfσ⟩ ↦ ⟨hσ, hfσ⟩, fun ⟨hσ, hfσ⟩ ↦ ⟨⟨hσ, hfσ hif⟩, hfσ⟩⟩
      rw [hfilt, T.card_incidentTetrahedra_of_face hf_mem]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_right :
      ∑ σ ∈ T.incidentTetrahedra {i}, ∑ f ∈ Fi, (if f ⊆ σ then (1 : ℕ) else 0) =
        3 * (T.incidentTetrahedra {i}).card := by
    have hterm : ∀ σ ∈ T.incidentTetrahedra {i},
        ∑ f ∈ Fi, (if f ⊆ σ then (1 : ℕ) else 0) = 3 := by
      intro σ hσ
      rw [← Finset.card_filter]
      obtain ⟨hσ_tet, hiσ_sub⟩ := T.mem_incidentTetrahedra_iff.mp hσ
      have hiσ : i ∈ σ := Finset.singleton_subset_iff.mp hiσ_sub
      obtain ⟨hσK, hσcard⟩ := T.mem_tetrahedra_iff.mp hσ_tet
      have hbij : (Fi.filter (· ⊆ σ)).card = (σ.erase i).card := by
        symm
        refine Finset.card_bij (fun j _ ↦ σ.erase j) ?_ ?_ ?_
        · intro j hj
          obtain ⟨hji, hjσ⟩ := Finset.mem_erase.mp hj
          have hcard3 : (σ.erase j).card = 3 := by
            rw [Finset.card_erase_of_mem hjσ, hσcard]
          have hface : σ.erase j ∈ T.faces :=
            T.mem_faces_iff.mpr ⟨T.mem_complex_of_subset hσK (Finset.erase_subset j σ)
              (Finset.card_pos.mp (by omega)), hcard3⟩
          have hi_er : i ∈ σ.erase j := Finset.mem_erase.mpr ⟨hji.symm, hiσ⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hface, hi_er⟩,
            Finset.erase_subset j σ⟩
        · intro j₁ hj₁ j₂ hj₂ heq
          have hj₁σ : j₁ ∈ σ := (Finset.mem_erase.mp hj₁).2
          by_contra hne
          have hmem : j₁ ∈ σ.erase j₂ := Finset.mem_erase.mpr ⟨hne, hj₁σ⟩
          rw [← heq] at hmem
          exact Finset.notMem_erase j₁ σ hmem
        · intro f hf
          obtain ⟨hfFi, hfσ⟩ := Finset.mem_filter.mp hf
          obtain ⟨hf_mem, hif⟩ := Finset.mem_filter.mp hfFi
          have hfcard : f.card = 3 := (T.mem_faces_iff.mp hf_mem).2
          have hsdiff : (σ \ f).card = 1 := by
            rw [Finset.card_sdiff_of_subset hfσ, hσcard, hfcard]
          obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hsdiff
          have hj_mem : j ∈ σ \ f := hj ▸ Finset.mem_singleton_self j
          obtain ⟨hjσ, hjnf⟩ := Finset.mem_sdiff.mp hj_mem
          have hji : j ≠ i := fun h ↦ hjnf (h ▸ hif)
          refine ⟨j, Finset.mem_erase.mpr ⟨hji, hjσ⟩, ?_⟩
          have hsub : f ⊆ σ.erase j := fun x hxf ↦
            Finset.mem_erase.mpr ⟨fun hxj ↦ hjnf (hxj ▸ hxf), hfσ hxf⟩
          have hcard_er : (σ.erase j).card = 3 := by
            rw [Finset.card_erase_of_mem hjσ, hσcard]
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      rw [hbij, Finset.card_erase_of_mem hiσ, hσcard]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hsum_left, ← hsum_right, Finset.sum_comm]

/-- Combinatorial Euler characteristic $\chi(\Sigma_i) = \lvert V_i\rvert - \lvert E_i\rvert +
\lvert F_i\rvert$ of the boundary-surface link at cone vertex `i : V`. -/
noncomputable def linkEulerChar (T : IdealTriangulation3 V) (i : V) : ℤ :=
  ((T.neighbors i).card : ℤ) - ((T.vertexLinkEdges i).card : ℤ) +
    ((T.incidentTetrahedra {i}).card : ℤ)

/-- Definitional equation for `IdealTriangulation3.linkEulerChar`. -/
theorem linkEulerChar_def (T : IdealTriangulation3 V) (i : V) :
    T.linkEulerChar i =
      ((T.neighbors i).card : ℤ) - ((T.vertexLinkEdges i).card : ℤ) +
        ((T.incidentTetrahedra {i}).card : ℤ) := by
  rfl

/-- Integer form of the closed-surface link relation
`2 * (T.neighbors i).card = 2 * T.linkEulerChar i + (T.incidentTetrahedra {i}).card`. -/
theorem two_mul_card_neighbors_eq_int (T : IdealTriangulation3 V) (i : V) :
    (2 : ℤ) * ((T.neighbors i).card : ℤ) =
      2 * T.linkEulerChar i + ((T.incidentTetrahedra {i}).card : ℤ) := by
  have h23 : (2 : ℤ) * ((T.vertexLinkEdges i).card : ℤ) =
      3 * ((T.incidentTetrahedra {i}).card : ℤ) := by
    exact_mod_cast T.two_mul_card_vertexLinkEdges_eq i
  rw [linkEulerChar_def]
  linarith

/-- Real-valued vertex-degree identity
`2 * (T.neighbors i).card = 2 * T.linkEulerChar i + (T.incidentTetrahedra {i}).card`
expressing the sum of link vertex degrees in terms of $\chi(\Sigma_i)$ and the number of
tetrahedra incident to `i`. -/
theorem two_mul_card_neighbors_eq (T : IdealTriangulation3 V) (i : V) :
    (2 : ℝ) * ((T.neighbors i).card : ℝ) =
      2 * (T.linkEulerChar i : ℝ) + ((T.incidentTetrahedra {i}).card : ℝ) := by
  exact_mod_cast T.two_mul_card_neighbors_eq_int i

end StructuralAndEulerChar

section SummationReindexing

variable {V : Type*} [Fintype V]

/-- For a fixed vertex `i : V`, summing `F {i, j}` over `j ∈ T.neighbors i` equals summing `F e`
over all edges `e ∈ T.edges` incident to `i`. -/
theorem sum_neighbors_eq_sum_edges_filter [DecidableEq V] {M : Type*} [AddCommMonoid M]
    (T : IdealTriangulation3 V) (i : V) (F : Finset V → M) :
    ∑ j ∈ T.neighbors i, F {i, j} = ∑ e ∈ T.edges with i ∈ e, F e := by
  refine Finset.sum_bij (fun j _ ↦ ({i, j} : Finset V)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj
    exact Finset.mem_filter.mpr ⟨T.mem_neighbors_iff.mp hj, Finset.mem_insert_self i {j}⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    have hmem : j₁ ∈ ({i, j₂} : Finset V) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
    rcases Finset.mem_insert.mp hmem with rfl | h
    · exact (T.ne_of_mem_neighbors hj₁ rfl).elim
    · exact Finset.mem_singleton.mp h
  · intro e he
    obtain ⟨he_edge, hie⟩ := Finset.mem_filter.mp he
    have hecard : e.card = 2 := (T.mem_edges_iff.mp he_edge).2
    have her_card : (e.erase i).card = 1 := by
      rw [Finset.card_erase_of_mem hie, hecard]
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp her_card
    have heq : ({i, j} : Finset V) = e := by
      rw [← Finset.insert_erase hie, hj]
    exact ⟨j, T.mem_neighbors_iff.mpr (heq.symm ▸ he_edge), heq⟩

/-- Partition of an edge sum `∑ e ∈ T.edges, F e` into edges incident to `i` (indexed by
`j ∈ T.neighbors i`) and edges not containing `i`. -/
theorem sum_edges_eq_sum_neighbors_add [DecidableEq V] {M : Type*} [AddCommMonoid M]
    (T : IdealTriangulation3 V) (i : V) (F : Finset V → M) :
    ∑ e ∈ T.edges, F e =
      (∑ j ∈ T.neighbors i, F {i, j}) + ∑ e ∈ T.edges with i ∉ e, F e := by
  rw [T.sum_neighbors_eq_sum_edges_filter i F, Finset.sum_filter_add_sum_filter_not]

/-- Handshaking / double-sum identity over unordered edges `e ∈ T.edges` versus ordered neighbor
pairs `(i : V)` and `j ∈ T.neighbors i`. -/
theorem two_mul_sum_edges_eq [DecidableEq V] {R : Type*} [Semiring R]
    (T : IdealTriangulation3 V) (F : Finset V → R) :
    2 * ∑ e ∈ T.edges, F e = ∑ i : V, ∑ j ∈ T.neighbors i, F {i, j} := by
  simp_rw [T.sum_neighbors_eq_sum_edges_filter _ F, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ e ∈ T.edges, (∑ i : V, if i ∈ e then F e else 0) = 2 * F e := by
    intro e he
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset V).filter (· ∈ e) = e := by
      ext i; simp
    rw [hfilt, Finset.sum_const, (T.mem_edges_iff.mp he).2, two_smul, two_mul]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

/-- Every $2$-element subset of a tetrahedron `σ ∈ T.tetrahedra` is an edge of `T` incident to
`σ`. -/
theorem mem_edges_of_mem_powersetCard_two (T : IdealTriangulation3 V) {σ e : Finset V}
    (hσ : σ ∈ T.tetrahedra) (he : e ∈ σ.powersetCard 2) :
    e ∈ T.edges ∧ σ ∈ T.incidentTetrahedra e := by
  obtain ⟨heσ, hecard⟩ := Finset.mem_powersetCard.mp he
  obtain ⟨hσK, -⟩ := T.mem_tetrahedra_iff.mp hσ
  have heedge : e ∈ T.edges :=
    T.mem_edges_iff.mpr ⟨T.mem_complex_of_subset hσK heσ (Finset.card_pos.mp (by omega)), hecard⟩
  exact ⟨heedge, T.mem_incidentTetrahedra_iff.mpr ⟨hσ, heσ⟩⟩

/-- Double-sum reindexing between `(e ∈ T.edges, σ ∈ T.incidentTetrahedra e)` and
`(σ ∈ T.tetrahedra, e ∈ σ.powersetCard 2)`. -/
theorem sum_edges_incidentTetrahedra_eq {M : Type*} [AddCommMonoid M]
    (T : IdealTriangulation3 V) (F : Finset V → Finset V → M) :
    ∑ e ∈ T.edges, ∑ σ ∈ T.incidentTetrahedra e, F e σ =
      ∑ σ ∈ T.tetrahedra, ∑ e ∈ σ.powersetCard 2, F e σ := by
  classical
  have hlhs :
      ∑ e ∈ T.edges, ∑ σ ∈ T.incidentTetrahedra e, F e σ =
        ∑ e ∈ T.edges, ∑ σ ∈ T.tetrahedra, if e ⊆ σ then F e σ else 0 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_filter]
    have hfeq : T.incidentTetrahedra e = T.tetrahedra.filter (e ⊆ ·) := by ext σ; simp
    rw [hfeq]
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [← Finset.sum_filter]
  have hfilt : T.edges.filter (· ⊆ σ) = σ.powersetCard 2 := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨he, heσ⟩
      exact ⟨heσ, (T.mem_edges_iff.mp he).2⟩
    · intro he
      exact ⟨(T.mem_edges_of_mem_powersetCard_two hσ (Finset.mem_powersetCard.mpr he)).1, he.1⟩
  rw [hfilt]

/-- At a fixed vertex `i : V`, summing over neighbors `j ∈ T.neighbors i` and tetrahedra
`σ ∈ T.incidentTetrahedra {i, j}` equals summing over tetrahedra `σ ∈ T.incidentTetrahedra {i}`
and the three opposite vertices `j ∈ σ.erase i`. -/
theorem sum_neighbors_incidentTetrahedra_eq [DecidableEq V] {M : Type*} [AddCommMonoid M]
    (T : IdealTriangulation3 V) (i : V) (F : V → Finset V → M) :
    ∑ j ∈ T.neighbors i, ∑ σ ∈ T.incidentTetrahedra {i, j}, F j σ =
      ∑ σ ∈ T.incidentTetrahedra {i}, ∑ j ∈ σ.erase i, F j σ := by
  have hlhs :
      ∑ j ∈ T.neighbors i, ∑ σ ∈ T.incidentTetrahedra {i, j}, F j σ =
        ∑ j : V, ∑ σ ∈ T.tetrahedra,
          if j ∈ T.neighbors i ∧ {i, j} ⊆ σ then F j σ else 0 := by
    have hdom : T.neighbors i = (Finset.univ : Finset V).filter (· ∈ T.neighbors i) := by
      ext j; simp
    nth_rw 1 [hdom]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · have hinner : ∀ σ ∈ T.tetrahedra,
          (if j ∈ T.neighbors i ∧ {i, j} ⊆ σ then F j σ else 0) =
            if {i, j} ⊆ σ then F j σ else 0 := fun σ _ ↦ by simp [hj]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
      congr 1; ext σ; simp
    · symm
      refine Finset.sum_eq_zero fun σ _ ↦ ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ (hj h1).elim
  have hrhs :
      ∑ σ ∈ T.incidentTetrahedra {i}, ∑ j ∈ σ.erase i, F j σ =
        ∑ σ ∈ T.tetrahedra, ∑ j : V,
          if j ∈ T.neighbors i ∧ {i, j} ⊆ σ then F j σ else 0 := by
    symm
    have hsplit :
        ∑ σ ∈ T.tetrahedra, ∑ j : V,
            (if j ∈ T.neighbors i ∧ {i, j} ⊆ σ then F j σ else 0) =
          ∑ σ ∈ T.tetrahedra,
            if {i} ⊆ σ then ∑ j ∈ σ.erase i, F j σ else 0 := by
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      split_ifs with hiσ
      · rw [← Finset.sum_filter]
        have hfeq : (Finset.univ : Finset V).filter
            (fun j ↦ j ∈ T.neighbors i ∧ ({i, j} : Finset V) ⊆ σ) = σ.erase i := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          constructor
          · rintro ⟨hj_nb, hijσ⟩
            exact ⟨T.ne_of_mem_neighbors hj_nb,
              hijσ (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))⟩
          · rintro ⟨hji, hjσ⟩
            have hijσ : ({i, j} : Finset V) ⊆ σ :=
              Finset.insert_subset_iff.mpr
                ⟨Finset.singleton_subset_iff.mp hiσ, Finset.singleton_subset_iff.mpr hjσ⟩
            have hcard : ({i, j} : Finset V).card = 2 := Finset.card_pair hji.symm
            have hedge : ({i, j} : Finset V) ∈ T.edges :=
              (T.mem_edges_of_mem_powersetCard_two hσ
                (Finset.mem_powersetCard.mpr ⟨hijσ, hcard⟩)).1
            exact ⟨T.mem_neighbors_iff.mpr hedge, hijσ⟩
        rw [hfeq]
      · refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun ⟨_, hijσ⟩ ↦ ?_
        exact (hiσ (Finset.singleton_subset_iff.mpr (hijσ (Finset.mem_insert_self i {j})))).elim
    rw [hsplit, ← Finset.sum_filter]
    congr 1; ext σ; simp
  rw [hlhs, hrhs, Finset.sum_comm]

end SummationReindexing

end IdealTriangulation3

section TetrahedronIndexing

variable {V : Type*}

/-- Canonical bijection `Fin 4 ≃ {v : V // v ∈ σ}` for any $4$-element vertex set `σ : Finset V`,
requiring neither `[DecidableEq V]` nor `[LinearOrder V]`. -/
noncomputable def tetraEquiv {σ : Finset V} (hσ : σ.card = 4) : Fin 4 ≃ {v : V // v ∈ σ} :=
  Fintype.equivOfCardEq (by simp [hσ])

/-- Definitional equation for `tetraEquiv`. -/
theorem tetraEquiv_def {σ : Finset V} (hσ : σ.card = 4) :
    tetraEquiv hσ = Fintype.equivOfCardEq (by simp [hσ]) := by
  rfl

/-- Every tetrahedron `σ ∈ T.tetrahedra` admits a bijection `Fin 4 ≃ {v : V // v ∈ σ}`. -/
theorem nonempty_tetraEquiv_of_mem_tetrahedra [Fintype V] (T : IdealTriangulation3 V)
    {σ : Finset V} (hσ : σ ∈ T.tetrahedra) :
    Nonempty (Fin 4 ≃ {v : V // v ∈ σ}) :=
  ⟨tetraEquiv (T.mem_tetrahedra_iff.mp hσ).2⟩

/-- The `a`-th vertex (`a : Fin 4`) of a $4$-element set `σ : Finset V` under `tetraEquiv`. -/
noncomputable def tetraVertex {σ : Finset V} (hσ : σ.card = 4) (a : Fin 4) : V :=
  (tetraEquiv hσ a).1

/-- Definitional equation for `tetraVertex`. -/
theorem tetraVertex_def {σ : Finset V} (hσ : σ.card = 4) :
    tetraVertex hσ = fun a ↦ (tetraEquiv hσ a).1 := by
  rfl

/-- Applying `tetraVertex hσ` yields `(tetraEquiv hσ a).1`. -/
@[simp]
theorem tetraVertex_apply {σ : Finset V} (hσ : σ.card = 4) (a : Fin 4) :
    tetraVertex hσ a = (tetraEquiv hσ a).1 := by
  rfl

/-- Every indexed vertex `tetraVertex hσ a` belongs to `σ`. -/
theorem tetraVertex_mem {σ : Finset V} (hσ : σ.card = 4) (a : Fin 4) :
    tetraVertex hσ a ∈ σ :=
  (tetraEquiv hσ a).2

/-- `tetraVertex hσ` is injective on `Fin 4`. -/
theorem tetraVertex_injective {σ : Finset V} (hσ : σ.card = 4) :
    Function.Injective (tetraVertex hσ) :=
  fun _ _ h ↦ (tetraEquiv hσ).injective (Subtype.ext h)

/-- Mapping `Finset.univ : Finset (Fin 4)` along the embedding `tetraVertex hσ` recovers `σ`. -/
@[simp]
theorem map_univ_tetraVertex {σ : Finset V} (hσ : σ.card = 4) :
    (Finset.univ : Finset (Fin 4)).map ⟨tetraVertex hσ, tetraVertex_injective hσ⟩ = σ := by
  ext v
  simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    exact tetraVertex_mem hσ a
  · intro hv
    exact ⟨(tetraEquiv hσ).symm ⟨v, hv⟩,
      congrArg Subtype.val ((tetraEquiv hσ).apply_symm_apply ⟨v, hv⟩)⟩

/-- Lexicographic enumeration of the $6$ unordered edges of `Fin 4`:
`0 ↦ (0, 1)`, `1 ↦ (0, 2)`, `2 ↦ (0, 3)`, `3 ↦ (1, 2)`, `4 ↦ (1, 3)`, `5 ↦ (2, 3)`. -/
def tetraEdgePair : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

/-- Definitional equation for `tetraEdgePair`. -/
theorem tetraEdgePair_def :
    tetraEdgePair =
      fun k : Fin 6 ↦
        match k with
        | 0 => (0, 1)
        | 1 => (0, 2)
        | 2 => (0, 3)
        | 3 => (1, 2)
        | 4 => (1, 3)
        | 5 => (2, 3) := by
  rfl

/-- Explicit values of `tetraEdgePair` on the six indices of `Fin 6`. -/
@[simp] theorem tetraEdgePair_zero : tetraEdgePair 0 = (0, 1) := by rfl
@[simp] theorem tetraEdgePair_one : tetraEdgePair 1 = (0, 2) := by rfl
@[simp] theorem tetraEdgePair_two : tetraEdgePair 2 = (0, 3) := by rfl
@[simp] theorem tetraEdgePair_three : tetraEdgePair 3 = (1, 2) := by rfl
@[simp] theorem tetraEdgePair_four : tetraEdgePair 4 = (1, 3) := by rfl
@[simp] theorem tetraEdgePair_five : tetraEdgePair 5 = (2, 3) := by rfl

/-- Strict ordering `(tetraEdgePair k).1 < (tetraEdgePair k).2` for every `k : Fin 6`. -/
theorem tetraEdgePair_lt (k : Fin 6) : (tetraEdgePair k).1 < (tetraEdgePair k).2 := by
  revert k; decide

/-- Distinctness `(tetraEdgePair k).1 ≠ (tetraEdgePair k).2` for every `k : Fin 6`. -/
theorem tetraEdgePair_ne (k : Fin 6) : (tetraEdgePair k).1 ≠ (tetraEdgePair k).2 :=
  ne_of_lt (tetraEdgePair_lt k)

private def fin4EdgeFinset (k : Fin 6) : Finset (Fin 4) :=
  {(tetraEdgePair k).1, (tetraEdgePair k).2}

private lemma fin4EdgeFinset_mem (k : Fin 6) :
    fin4EdgeFinset k ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 := by
  revert k; decide

private lemma fin4EdgeFinset_injective : Function.Injective fin4EdgeFinset := by
  intro k₁ k₂ h
  revert k₁ k₂ h
  decide

private lemma fin4EdgeFinset_surjective :
    ∀ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ∃ k : Fin 6, fin4EdgeFinset k = s := by
  decide

/-- The `k`-th $2$-element edge subset (`k : Fin 6`) of a $4$-element set `σ : Finset V`, defined
via `Finset.map` along `tetraVertex hσ` without requiring `[DecidableEq V]`. -/
noncomputable def tetraEdge {σ : Finset V} (hσ : σ.card = 4) (k : Fin 6) : Finset V :=
  (fin4EdgeFinset k).map ⟨tetraVertex hσ, tetraVertex_injective hσ⟩

/-- Definitional equation for `tetraEdge` via `Finset.map` on the pair of `Fin 4` endpoints. -/
theorem tetraEdge_def {σ : Finset V} (hσ : σ.card = 4) (k : Fin 6) :
    tetraEdge hσ k =
      ({(tetraEdgePair k).1, (tetraEdgePair k).2} : Finset (Fin 4)).map
        ⟨tetraVertex hσ, tetraVertex_injective hσ⟩ := by
  rfl

/-- Under `[DecidableEq V]`, `tetraEdge hσ k` equals the two-element finset
`{tetraVertex hσ (tetraEdgePair k).1, tetraVertex hσ (tetraEdgePair k).2}`. -/
@[simp]
theorem tetraEdge_eq_pair [DecidableEq V] {σ : Finset V} (hσ : σ.card = 4) (k : Fin 6) :
    tetraEdge hσ k =
      {tetraVertex hσ (tetraEdgePair k).1, tetraVertex hσ (tetraEdgePair k).2} := by
  rw [tetraEdge_def]
  ext v
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl)
    · exact ⟨(tetraEdgePair k).1, Or.inl rfl, rfl⟩
    · exact ⟨(tetraEdgePair k).2, Or.inr rfl, rfl⟩

/-- Every `tetraEdge hσ k` belongs to `σ.powersetCard 2`. -/
theorem tetraEdge_mem_powersetCard {σ : Finset V} (hσ : σ.card = 4) (k : Fin 6) :
    tetraEdge hσ k ∈ σ.powersetCard 2 := by
  obtain ⟨-, hcard⟩ := Finset.mem_powersetCard.mp (fin4EdgeFinset_mem k)
  rw [Finset.mem_powersetCard]
  refine ⟨?_, by rw [tetraEdge, Finset.card_map, hcard]⟩
  intro v hv
  rw [tetraEdge, Finset.mem_map] at hv
  obtain ⟨a, -, rfl⟩ := hv
  exact tetraVertex_mem hσ a

/-- Injectivity of `tetraEdge hσ : Fin 6 → Finset V`. -/
theorem tetraEdge_injective {σ : Finset V} (hσ : σ.card = 4) :
    Function.Injective (tetraEdge hσ) := by
  intro k₁ k₂ h
  apply fin4EdgeFinset_injective
  ext a
  have hmem : tetraVertex hσ a ∈ tetraEdge hσ k₁ ↔ tetraVertex hσ a ∈ tetraEdge hσ k₂ := by
    rw [h]
  simp only [tetraEdge, Finset.mem_map, Function.Embedding.coeFn_mk,
    (tetraVertex_injective hσ).eq_iff, exists_eq_right] at hmem
  exact hmem

/-- Surjectivity of `tetraEdge hσ` onto `σ.powersetCard 2`. -/
theorem exists_tetraEdge_of_mem_powersetCard {σ : Finset V} (hσ : σ.card = 4) {e : Finset V}
    (he : e ∈ σ.powersetCard 2) : ∃ k : Fin 6, tetraEdge hσ k = e := by
  classical
  obtain ⟨heσ, hecard⟩ := Finset.mem_powersetCard.mp he
  let s : Finset (Fin 4) := (Finset.univ : Finset (Fin 4)).filter (fun a ↦ tetraVertex hσ a ∈ e)
  have hmap : s.map ⟨tetraVertex hσ, tetraVertex_injective hσ⟩ = e := by
    ext v
    simp only [s, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨a, hae, rfl⟩; exact hae
    · intro hve
      have hvσ : v ∈ σ := heσ hve
      refine ⟨(tetraEquiv hσ).symm ⟨v, hvσ⟩, ?_, ?_⟩
      · have hval : tetraVertex hσ ((tetraEquiv hσ).symm ⟨v, hvσ⟩) = v :=
          congrArg Subtype.val ((tetraEquiv hσ).apply_symm_apply ⟨v, hvσ⟩)
        exact hval.symm ▸ hve
      · exact congrArg Subtype.val ((tetraEquiv hσ).apply_symm_apply ⟨v, hvσ⟩)
  have hscard : s.card = 2 := by
    have := congrArg Finset.card hmap
    rwa [Finset.card_map, hecard] at this
  have hsmem : s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hscard⟩
  obtain ⟨k, hk⟩ := fin4EdgeFinset_surjective s hsmem
  refine ⟨k, ?_⟩
  rw [tetraEdge, hk, hmap]

/-- Canonical bijection `Fin 6 ≃ {e : Finset V // e ∈ σ.powersetCard 2}` mapping the $6$
lexicographic edges of `Fin 4` onto the $2$-element subsets of a tetrahedron `σ`. -/
noncomputable def tetraEdgeEquiv {σ : Finset V} (hσ : σ.card = 4) :
    Fin 6 ≃ {e : Finset V // e ∈ σ.powersetCard 2} :=
  Equiv.ofBijective (fun k ↦ ⟨tetraEdge hσ k, tetraEdge_mem_powersetCard hσ k⟩)
    ⟨fun _ _ h ↦ tetraEdge_injective hσ (congrArg Subtype.val h),
      fun ⟨e, he⟩ ↦ by
        obtain ⟨k, hk⟩ := exists_tetraEdge_of_mem_powersetCard hσ he
        exact ⟨k, Subtype.ext hk⟩⟩

/-- Definitional characterization of `(tetraEdgeEquiv hσ k).1`. -/
@[simp]
theorem tetraEdgeEquiv_apply_coe {σ : Finset V} (hσ : σ.card = 4) (k : Fin 6) :
    (tetraEdgeEquiv hσ k).1 = tetraEdge hσ k := by
  rfl

/-- Summing over `e ∈ σ.powersetCard 2` equals summing over `k : Fin 6` via `tetraEdge hσ`. -/
theorem sum_powersetCard_two_eq_sum_fin6 {M : Type*} [AddCommMonoid M] {σ : Finset V}
    (hσ : σ.card = 4) (F : Finset V → M) :
    ∑ e ∈ σ.powersetCard 2, F e = ∑ k : Fin 6, F (tetraEdge hσ k) := by
  symm
  refine Finset.sum_bij (fun k _ ↦ tetraEdge hσ k)
    (fun k _ ↦ tetraEdge_mem_powersetCard hσ k)
    (fun k₁ _ k₂ _ h ↦ tetraEdge_injective hσ h)
    (fun e he ↦ by
      obtain ⟨k, hk⟩ := exists_tetraEdge_of_mem_powersetCard hσ he
      exact ⟨k, Finset.mem_univ k, hk⟩)
    (fun _ _ ↦ rfl)

end TetrahedronIndexing

section BoundaryFourSimplexWitness

/-- Concrete intended-domain `IdealTriangulation3 (Fin 5)` witness given by the boundary of the
standard $4$-simplex (`AbstractSimplicialComplex.standardSuccSimplexBoundary 3`), modeling a
compact $3$-manifold obtained by removing $5$ disjoint open $3$-balls from $S^3$ ($5$ spherical
boundary components, $5$ hyper-ideal tetrahedra, and $10$ edges). -/
noncomputable def boundaryFourSimplex : IdealTriangulation3 (Fin 5) where
  complex := AbstractSimplicialComplex.standardSuccSimplexBoundary 3
  nonempty_complex := by
    intro hbot
    have h0 : ({0} : Finset (Fin 5)) ∈
        (AbstractSimplicialComplex.standardSuccSimplexBoundary 3).toPreAbstractSimplicialComplex :=
      (AbstractSimplicialComplex.standardSuccSimplexBoundary 3).singleton_mem 0
    rw [hbot] at h0
    exact h0
  closed_three := AbstractSimplicialComplex.isClosedWeakPseudomanifold_standardSuccSimplexBoundary 3
  link_pseudomanifold v := by
    rw [Subsingleton.elim (Classical.decEq (Fin 5)) inferInstance,
      AbstractSimplicialComplex.standardSuccSimplexBoundary_toPreAbstractSimplicialComplex,
      PreAbstractSimplicialComplex.link_simplexBoundary (Finset.subset_univ {v})]
    refine PreAbstractSimplicialComplex.isPseudomanifold_simplexBoundary ?_
    revert v; decide
  link_manifold v := by
    rw [Subsingleton.elim (Classical.decEq (Fin 5)) inferInstance,
      AbstractSimplicialComplex.standardSuccSimplexBoundary_toPreAbstractSimplicialComplex,
      PreAbstractSimplicialComplex.link_simplexBoundary (Finset.subset_univ {v})]
    refine PreAbstractSimplicialComplex.isCombinatorialManifold_simplexBoundary ?_
    revert v; decide

/-- Definitional equation for `boundaryFourSimplex.complex`. -/
theorem boundaryFourSimplex_complex_def :
    boundaryFourSimplex.complex = AbstractSimplicialComplex.standardSuccSimplexBoundary 3 := by
  rfl

/-- Membership in `boundaryFourSimplex.complex`: nonempty proper subsets of `Finset.univ`. -/
@[simp]
theorem mem_boundaryFourSimplex_complex_iff {σ : Finset (Fin 5)} :
    σ ∈ boundaryFourSimplex.complex ↔ σ.Nonempty ∧ σ ⊂ Finset.univ :=
  AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff

/-- The edges of `boundaryFourSimplex` are all $2$-element subsets of `Fin 5`. -/
theorem boundaryFourSimplex_edges :
    boundaryFourSimplex.edges = (Finset.univ : Finset (Fin 5)).powersetCard 2 := by
  ext e
  simp only [IdealTriangulation3.mem_edges_iff, mem_boundaryFourSimplex_complex_iff,
    Finset.mem_powersetCard_univ]
  constructor
  · exact fun ⟨_, hc⟩ ↦ hc
  · intro hc
    refine ⟨⟨Finset.card_pos.mp (by omega), ?_⟩, hc⟩
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ e, fun heq ↦ ?_⟩
    rw [heq] at hc
    exact absurd hc (by decide)

/-- The faces of `boundaryFourSimplex` are all $3$-element subsets of `Fin 5`. -/
theorem boundaryFourSimplex_faces :
    boundaryFourSimplex.faces = (Finset.univ : Finset (Fin 5)).powersetCard 3 := by
  ext f
  simp only [IdealTriangulation3.mem_faces_iff, mem_boundaryFourSimplex_complex_iff,
    Finset.mem_powersetCard_univ]
  constructor
  · exact fun ⟨_, hc⟩ ↦ hc
  · intro hc
    refine ⟨⟨Finset.card_pos.mp (by omega), ?_⟩, hc⟩
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ f, fun heq ↦ ?_⟩
    rw [heq] at hc
    exact absurd hc (by decide)

/-- The tetrahedra of `boundaryFourSimplex` are all $4$-element subsets of `Fin 5`. -/
theorem boundaryFourSimplex_tetrahedra :
    boundaryFourSimplex.tetrahedra = (Finset.univ : Finset (Fin 5)).powersetCard 4 := by
  ext σ
  simp only [IdealTriangulation3.mem_tetrahedra_iff, mem_boundaryFourSimplex_complex_iff,
    Finset.mem_powersetCard_univ]
  constructor
  · exact fun ⟨_, hc⟩ ↦ hc
  · intro hc
    refine ⟨⟨Finset.card_pos.mp (by omega), ?_⟩, hc⟩
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ σ, fun heq ↦ ?_⟩
    rw [heq] at hc
    exact absurd hc (by decide)

/-- `boundaryFourSimplex` has exactly `5` tetrahedra. -/
@[simp]
theorem boundaryFourSimplex_card_tetrahedra :
    boundaryFourSimplex.tetrahedra.card = 5 := by
  rw [boundaryFourSimplex_tetrahedra]
  decide

/-- `boundaryFourSimplex` has exactly `10` edges. -/
@[simp]
theorem boundaryFourSimplex_card_edges :
    boundaryFourSimplex.edges.card = 10 := by
  rw [boundaryFourSimplex_edges]
  decide

/-- Every edge `e ∈ boundaryFourSimplex.edges` is incident to exactly `3` tetrahedra. -/
theorem boundaryFourSimplex_card_incidentTetrahedra_of_edge {e : Finset (Fin 5)}
    (he : e ∈ boundaryFourSimplex.edges) :
    (boundaryFourSimplex.incidentTetrahedra e).card = 3 := by
  rw [boundaryFourSimplex_edges] at he
  have heq : boundaryFourSimplex.incidentTetrahedra e =
      ((Finset.univ : Finset (Fin 5)).powersetCard 4).filter (e ⊆ ·) := by
    ext σ
    simp [IdealTriangulation3.mem_incidentTetrahedra_iff, boundaryFourSimplex_tetrahedra]
  rw [heq]
  clear heq
  revert e he
  decide

/-- Every vertex `i : Fin 5` of `boundaryFourSimplex` has neighbors `Finset.univ.erase i`. -/
theorem boundaryFourSimplex_neighbors (i : Fin 5) :
    boundaryFourSimplex.neighbors i = (Finset.univ : Finset (Fin 5)).erase i := by
  ext j
  rw [IdealTriangulation3.mem_neighbors_iff, boundaryFourSimplex_edges,
    Finset.mem_powersetCard_univ, Finset.mem_erase]
  simp only [Finset.mem_univ, and_true]
  constructor
  · intro hc hji
    subst hji
    simp at hc
  · intro hji
    exact Finset.card_pair hji.symm

/-- Every vertex link of `boundaryFourSimplex` is a $2$-sphere of Euler characteristic `2`. -/
@[simp]
theorem boundaryFourSimplex_linkEulerChar (i : Fin 5) :
    boundaryFourSimplex.linkEulerChar i = 2 := by
  have hnb : (boundaryFourSimplex.neighbors i).card = 4 := by
    rw [boundaryFourSimplex_neighbors]
    revert i; decide
  have htet_dec : ∀ j : Fin 5,
      (((Finset.univ : Finset (Fin 5)).powersetCard 4).filter ({j} ⊆ ·)).card = 4 := by
    decide
  have htet : (boundaryFourSimplex.incidentTetrahedra {i}).card = 4 := by
    have heq : boundaryFourSimplex.incidentTetrahedra {i} =
        ((Finset.univ : Finset (Fin 5)).powersetCard 4).filter ({i} ⊆ ·) := by
      ext σ
      simp [IdealTriangulation3.mem_incidentTetrahedra_iff, boundaryFourSimplex_tetrahedra]
    rw [heq]
    exact htet_dec i
  have h23 := boundaryFourSimplex.two_mul_card_neighbors_eq_int i
  rw [hnb, htet] at h23
  omega

end BoundaryFourSimplexWitness

end Papers.arxiv_2309_02457
