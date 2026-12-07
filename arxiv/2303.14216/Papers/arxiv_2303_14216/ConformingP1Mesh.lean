/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu, "Two
   Finite Element Approaches for the Porous Medium Equation That Are Positivity Preserving and
   Energy Stable", arXiv:2303.14216v1, https://arxiv.org/abs/2303.14216v1, DOI:
   https://doi.org/10.1007/s10915-024-02642-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2303_14216.SimplexEdgeWeights
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Convex.Measure
import Mathlib.Geometry.Euclidean.Volume.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Conforming Simplicial Meshes, Hat Basis, $P_1$ Space, and Discrete Operators

Conforming $d$-dimensional simplicial triangulations, nodal hat basis functions, the
$H^1$-conforming $P_1$ finite element space, and the continuous/lumped mass and stiffness operators
from Arjun Vijaywargiya and Guosheng Fu, *Two Finite Element Approaches for the Porous Medium
Equation that are Positivity Preserving and Energy Stable* (`arXiv:2303.14216v1`,
`main.tex`):
1. `SimplicialMesh`: conforming simplicial triangulation with finite element cover,
   disjoint element interiors, and face-intersection conformity, together with Lebesgue measure and
   element-wise Bochner integral decompositions.
2. Mesh vertices, edges, vertex patches (`vertexPatch`, `vertexPatchVolume`), assembled edge
   weights (`totalEdgeWeight`), the Delaunay circumsphere predicate `IsDelaunay`, and the
   conforming overlap identity `barycentricAffine_overlap_eq`.
3. Global nodal hat basis `hatBasis`, conforming $P_1$ finite element space `p1Space`, nodal
   isomorphism `p1NodalEquiv`, constant-one function `oneP1`, and exact interior element gradient
   `gradient_eq_localGrad_of_mem_p1Space`.
4. Exact mass (`mass`), stiffness (`stiffness`), vertex-quadrature lumped mass (`lumpedMass`),
   edge harmonic average (`harmonicAvg`, `edgeHarmonicAvg`), edge difference product
   (`edgeDiffProd`), and edge-based stiffness (`edgeStiffness`) with constant-coefficient
   equivalence `edgeStiffness_const_eq_stiffness`.

## Main declarations

- `SimplicialMesh`, `SimplicialMesh.compact_closure`,
  `SimplicialMesh.isClosed_closure`,
  `SimplicialMesh.volume_closure_lt_top`,
  `volume_frontier_closedSimplex`,
  `interior_ae_eq_closedSimplex`,
  `SimplicialMesh.aeDisjoint_closedSimplex`,
  `SimplicialMesh.volume_inter_closedSimplex_eq_zero`,
  `SimplicialMesh.setIntegral_closure_eq_sum_elems`,
  `SimplicialMesh.setIntegral_closure_eq_sum_elems_of_continuousOn`,
  `SimplicialMesh.volume_closure_eq_sum`,
  `SimplicialMesh.volume_closure_pos`.
- `SimplicialMesh.vertices`, `SimplicialMesh.edges`,
  `SimplicialMesh.vertexPatchElems`, `SimplicialMesh.vertexPatch`,
  `SimplicialMesh.vertexPatchVolume`,
  `SimplicialMesh.totalEdgeWeight`, `SimplicialMesh.IsDelaunay`,
  `SimplicialMesh.ofSimplex`,
  `SimplicialMesh.isDelaunay_ofSimplex`,
  `SimplicialMesh.barycentricAffine_overlap_eq`.
- `SimplicialMesh.hatBasis`, `SimplicialMesh.p1Space`,
  `SimplicialMesh.p1NodalEquiv`, `SimplicialMesh.oneP1`,
  `SimplicialMesh.gradient_eq_localGrad_of_mem_p1Space`,
  `SimplicialMesh.gradient_oneP1_eq_zero`.
- `SimplicialMesh.mass`, `SimplicialMesh.stiffness`,
  `SimplicialMesh.lumpedMass`, `harmonicAvg`,
  `edgeHarmonicAvg`, `edgeDiffProd`,
  `SimplicialMesh.edgeStiffness`,
  `SimplicialMesh.edgeStiffness_eq_sum_edges`,
  `SimplicialMesh.edgeStiffness_const_eq_stiffness`,
  `SimplicialMesh.edgeStiffness_self_nonneg_of_nonneg_weights`.

## Source correspondence

- `main.tex`, Section 2.1 (lines 190–297):
  conforming mesh $\Omega_h$, vertex/edge sets $\mathcal{V}_h, \mathcal{E}_h$, conforming $P_1$
  space $V_h$ (4), nodal basis $\{\phi_i\}$, mass/stiffness operators
  $\mathcal{M}, \mathcal{A}$, vertex quadrature lumped mass $\mathcal{M}_h$ (8),
  and edge-based stiffness $\mathcal{A}_h$ (9).
-/

public section

namespace Papers.arxiv_2303_14216

open Filter MeasureTheory Topology
open scoped Gradient RealInnerProductSpace

section MeshStructure

/-- A conforming simplicial triangulation $\Omega_h$ of a domain $\Omega \subseteq \mathbb{R}^d$,
whose finitely many $d$-simplices cover $\overline{\Omega}$, have pairwise disjoint interiors,
and intersect along the convex hull of their shared vertices. -/
@[ext]
structure SimplicialMesh {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) where
  /-- The finite collection of $d$-simplices forming the mesh. -/
  elems : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
  /-- The mesh has at least one simplex. -/
  elems_nonempty : elems.Nonempty
  /-- The union of the closed simplices equals `closure Ω`. -/
  cover : (⋃ K ∈ elems, K.closedSimplex) = closure Ω
  /-- Distinct mesh elements have disjoint topological interiors. -/
  disjoint_interiors : ∀ K₁ ∈ elems, ∀ K₂ ∈ elems, K₁ ≠ K₂ →
    Disjoint (interior K₁.closedSimplex) (interior K₂.closedSimplex)
  /-- Any two mesh elements intersect in the convex hull of their shared vertices. -/
  inter_eq_convexHull : ∀ K₁ ∈ elems, ∀ K₂ ∈ elems,
    K₁.closedSimplex ∩ K₂.closedSimplex =
      convexHull ℝ (Set.range K₁.points ∩ Set.range K₂.points)

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- The frontier of any closed simplex has Lebesgue measure zero. -/
theorem volume_frontier_closedSimplex (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    volume (frontier K.closedSimplex) = 0 :=
  K.convex_closedSimplex.addHaar_frontier volume

/-- A closed simplex is almost everywhere equal to its topological interior. -/
theorem interior_ae_eq_closedSimplex (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    interior K.closedSimplex =ᵐ[volume] K.closedSimplex :=
  interior_ae_eq_of_null_frontier (volume_frontier_closedSimplex K)

namespace SimplicialMesh

/-- The closure of the meshed domain `Ω` is compact. -/
theorem compact_closure (mesh : SimplicialMesh Ω) : IsCompact (closure Ω) := by
  rw [← mesh.cover]
  exact mesh.elems.isCompact_biUnion fun K _ ↦ K.isCompact_closedSimplex

/-- The closure of the meshed domain `Ω` is closed. -/
theorem isClosed_closure (mesh : SimplicialMesh Ω) : IsClosed (closure Ω) :=
  mesh.compact_closure.isClosed

/-- The closure of the meshed domain `Ω` has finite Lebesgue measure. -/
theorem volume_closure_lt_top (mesh : SimplicialMesh Ω) : volume (closure Ω) < ⊤ :=
  mesh.compact_closure.measure_lt_top

/-- Distinct mesh elements are almost everywhere disjoint under Lebesgue measure. -/
theorem aeDisjoint_closedSimplex (mesh : SimplicialMesh Ω)
    {K₁ K₂ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    (hK₁ : K₁ ∈ mesh.elems) (hK₂ : K₂ ∈ mesh.elems) (hne : K₁ ≠ K₂) :
    AEDisjoint volume K₁.closedSimplex K₂.closedSimplex :=
  (mesh.disjoint_interiors K₁ hK₁ K₂ hK₂ hne).aedisjoint.congr
    (interior_ae_eq_closedSimplex K₁).symm (interior_ae_eq_closedSimplex K₂).symm

/-- The intersection of two distinct mesh elements has Lebesgue measure zero. -/
theorem volume_inter_closedSimplex_eq_zero (mesh : SimplicialMesh Ω)
    {K₁ K₂ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    (hK₁ : K₁ ∈ mesh.elems) (hK₂ : K₂ ∈ mesh.elems) (hne : K₁ ≠ K₂) :
    volume (K₁.closedSimplex ∩ K₂.closedSimplex) = 0 :=
  mesh.aeDisjoint_closedSimplex hK₁ hK₂ hne

/-- A Bochner integral over `closure Ω` decomposes as the sum of integrals over the mesh
elements. -/
theorem setIntegral_closure_eq_sum_elems {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (mesh : SimplicialMesh Ω) {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : IntegrableOn f (closure Ω)) :
    ∫ x in closure Ω, f x = ∑ K ∈ mesh.elems, ∫ x in K.closedSimplex, f x := by
  have hdisj :
      (mesh.elems : Set (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)).Pairwise fun K₁ K₂ ↦
      volume (K₁.closedSimplex ∩ K₂.closedSimplex) = 0 :=
    fun K₁ hK₁ K₂ hK₂ hne ↦ mesh.aeDisjoint_closedSimplex hK₁ hK₂ hne
  have hmeas : ∀ K ∈ mesh.elems, NullMeasurableSet K.closedSimplex volume :=
    fun K _ ↦ K.measurableSet_closedSimplex.nullMeasurableSet
  rw [← mesh.cover] at hf ⊢
  exact TauCeti.MeasureTheory.integral_biUnion_finset₀ mesh.elems hdisj hmeas hf

/-- A Bochner integral of a function continuous on `closure Ω` decomposes as the sum of integrals
over the mesh elements. -/
theorem setIntegral_closure_eq_sum_elems_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (mesh : SimplicialMesh Ω) {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : ContinuousOn f (closure Ω)) :
    ∫ x in closure Ω, f x = ∑ K ∈ mesh.elems, ∫ x in K.closedSimplex, f x :=
  mesh.setIntegral_closure_eq_sum_elems (hf.integrableOn_compact mesh.compact_closure)

/-- The Lebesgue real volume of `closure Ω` equals the sum of element simplex volumes. -/
theorem volume_closure_eq_sum (mesh : SimplicialMesh Ω) :
    volume.real (closure Ω) = ∑ K ∈ mesh.elems, K.volume := by
  rw [← mesh.cover, measureReal_biUnion_finset₀
    (fun K₁ hK₁ K₂ hK₂ hne ↦ mesh.aeDisjoint_closedSimplex hK₁ hK₂ hne)
    (fun K _ ↦ K.measurableSet_closedSimplex.nullMeasurableSet)
    (fun K _ ↦ K.isCompact_closedSimplex.measure_lt_top.ne)]
  exact Finset.sum_congr rfl fun K _ ↦ volume_real_closedSimplex K

/-- The Lebesgue real volume of `closure Ω` is strictly positive. -/
theorem volume_closure_pos (mesh : SimplicialMesh Ω) : 0 < volume.real (closure Ω) := by
  rw [mesh.volume_closure_eq_sum]
  obtain ⟨K, hK⟩ := mesh.elems_nonempty
  exact lt_of_lt_of_le K.volume_pos (Finset.single_le_sum (fun K' _ ↦ K'.volume_pos.le) hK)

end SimplicialMesh

end MeshStructure

section MeshCombinatorics

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

namespace SimplicialMesh

/-- Every point of `K.closedSimplex` for `K ∈ mesh.elems` lies in `closure Ω`. -/
theorem closedSimplex_subset_closure (mesh : SimplicialMesh Ω)
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hK : K ∈ mesh.elems) :
    K.closedSimplex ⊆ closure Ω := by
  rw [← mesh.cover]
  exact Set.subset_biUnion_of_mem hK

/-- The finite set of all mesh vertices $\mathcal{V}_h$. -/
noncomputable def vertices (mesh : SimplicialMesh Ω) : Finset (EuclideanSpace ℝ (Fin d)) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
  mesh.elems.biUnion fun K ↦ Finset.univ.image K.points

/-- Definitional unfolding of `SimplicialMesh.vertices`. -/
theorem vertices_def (mesh : SimplicialMesh Ω) :
    mesh.vertices =
      let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
      mesh.elems.biUnion fun K ↦ Finset.univ.image K.points := by rfl

/-- Membership characterization for `SimplicialMesh.vertices`. -/
@[grind =]
theorem mem_vertices_iff (mesh : SimplicialMesh Ω) (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ mesh.vertices ↔ ∃ K ∈ mesh.elems, ∃ i : Fin (d + 1), K.points i = v := by
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
  simp [mesh.vertices_def]

/-- Every mesh vertex belongs to `closure Ω`. -/
theorem mem_closure_of_mem_vertices (mesh : SimplicialMesh Ω)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ mesh.vertices) : v ∈ closure Ω := by
  obtain ⟨K, hK, i, rfl⟩ := (mesh.mem_vertices_iff v).mp hv
  exact mesh.closedSimplex_subset_closure hK (K.point_mem_closedSimplex i)

/-- Every conforming simplicial mesh has at least one vertex. -/
theorem vertices_nonempty (mesh : SimplicialMesh Ω) : mesh.vertices.Nonempty := by
  obtain ⟨K, hK⟩ := mesh.elems_nonempty
  exact ⟨K.points 0, (mesh.mem_vertices_iff _).mpr ⟨K, hK, 0, rfl⟩⟩

/-- The finite set of all mesh edges $\mathcal{E}_h$ as unordered vertex pairs. -/
noncomputable def edges (mesh : SimplicialMesh Ω) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin d))) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
  mesh.elems.biUnion fun K ↦
    ((Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter fun p ↦ p.1 < p.2).image
      fun p ↦ s(K.points p.1, K.points p.2)

/-- Definitional unfolding of `SimplicialMesh.edges`. -/
theorem edges_def (mesh : SimplicialMesh Ω) :
    mesh.edges =
      let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
      mesh.elems.biUnion fun K ↦
        ((Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter fun p ↦ p.1 < p.2).image
          fun p ↦ s(K.points p.1, K.points p.2) := by rfl

/-- Membership characterization for `SimplicialMesh.edges`. -/
@[grind =]
theorem mem_edges_iff (mesh : SimplicialMesh Ω) (e : Sym2 (EuclideanSpace ℝ (Fin d))) :
    e ∈ mesh.edges ↔
      ∃ K ∈ mesh.elems, ∃ i j : Fin (d + 1), i < j ∧ s(K.points i, K.points j) = e := by
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
  rw [edges_def, Finset.mem_biUnion]
  refine ⟨?_, ?_⟩
  · rintro ⟨K, hK, he⟩
    rw [Finset.mem_image] at he
    rcases he with ⟨⟨i, j⟩, hij, rfl⟩
    rw [Finset.mem_filter] at hij
    exact ⟨K, hK, i, j, hij.2, rfl⟩
  · rintro ⟨K, hK, i, j, hij, rfl⟩
    exact ⟨K, hK, Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩⟩

/-- Every endpoint of a mesh edge is a mesh vertex. -/
theorem endpoints_mem_vertices_of_mem_edges (mesh : SimplicialMesh Ω)
    {e : Sym2 (EuclideanSpace ℝ (Fin d))} (he : e ∈ mesh.edges)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ e) : v ∈ mesh.vertices := by
  obtain ⟨K, hK, i, j, -, rfl⟩ := (mesh.mem_edges_iff e).mp he
  rw [Sym2.mem_iff] at hv
  rcases hv with rfl | rfl
  · exact (mesh.mem_vertices_iff _).mpr ⟨K, hK, i, rfl⟩
  · exact (mesh.mem_vertices_iff _).mpr ⟨K, hK, j, rfl⟩

/-- The endpoints of any mesh edge are distinct. -/
theorem ne_of_mk_mem_edges (mesh : SimplicialMesh Ω)
    {u v : EuclideanSpace ℝ (Fin d)} (huv : s(u, v) ∈ mesh.edges) : u ≠ v := by
  obtain ⟨K, -, i, j, hij, heq⟩ := (mesh.mem_edges_iff s(u, v)).mp huv
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact K.independent.injective.ne hij.ne
  · exact K.independent.injective.ne hij.ne'

/-- In dimension `d ≥ 1`, every conforming simplicial mesh has at least one edge. -/
theorem edges_nonempty [NeZero d] (mesh : SimplicialMesh Ω) : mesh.edges.Nonempty := by
  obtain ⟨K, hK⟩ := mesh.elems_nonempty
  let j : Fin (d + 1) := ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩
  refine ⟨s(K.points 0, K.points j), (mesh.mem_edges_iff _).mpr ⟨K, hK, 0, j, ?_, rfl⟩⟩
  exact Fin.mk_lt_mk.mpr zero_lt_one

/-- The finite set of mesh elements having `v` as a vertex. -/
noncomputable def vertexPatchElems (mesh : SimplicialMesh Ω) (v : EuclideanSpace ℝ (Fin d)) :
    Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :=
  mesh.elems.filter fun K ↦ v ∈ Set.range K.points

/-- Definitional unfolding of `SimplicialMesh.vertexPatchElems`. -/
theorem vertexPatchElems_def (mesh : SimplicialMesh Ω) (v : EuclideanSpace ℝ (Fin d)) :
    mesh.vertexPatchElems v = mesh.elems.filter fun K ↦ v ∈ Set.range K.points := by rfl

/-- Membership characterization for `SimplicialMesh.vertexPatchElems`. -/
@[simp, grind =]
theorem mem_vertexPatchElems_iff (mesh : SimplicialMesh Ω) (v : EuclideanSpace ℝ (Fin d))
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    K ∈ mesh.vertexPatchElems v ↔ K ∈ mesh.elems ∧ v ∈ Set.range K.points := by
  simp [mesh.vertexPatchElems_def]

/-- Every element in `mesh.vertexPatchElems v` belongs to `mesh.elems`. -/
theorem vertexPatchElems_subset (mesh : SimplicialMesh Ω) (v : EuclideanSpace ℝ (Fin d)) :
    mesh.vertexPatchElems v ⊆ mesh.elems := by
  rw [mesh.vertexPatchElems_def]
  exact Finset.filter_subset _ _

/-- The vertex patch element set at `v` is nonempty if and only if `v ∈ mesh.vertices`. -/
theorem vertexPatchElems_nonempty_iff (mesh : SimplicialMesh Ω) (v : EuclideanSpace ℝ (Fin d)) :
    (mesh.vertexPatchElems v).Nonempty ↔ v ∈ mesh.vertices := by
  rw [Finset.Nonempty, mesh.mem_vertices_iff]
  simp only [mem_vertexPatchElems_iff, Set.mem_range]

/-- For a mesh vertex `v ∈ mesh.vertices` and element `K ∈ mesh.elems`, `v` is a vertex of `K` if
and only if `v ∈ K.closedSimplex`. -/
theorem mem_range_points_iff_mem_closedSimplex_of_mem_vertices (mesh : SimplicialMesh Ω)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ mesh.vertices)
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hK : K ∈ mesh.elems) :
    v ∈ Set.range K.points ↔ v ∈ K.closedSimplex := by
  refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ K.point_mem_closedSimplex j, fun hvK ↦ ?_⟩
  obtain ⟨K', hK', i, rfl⟩ := (mesh.mem_vertices_iff v).mp hv
  have hinter : K'.points i ∈ K'.closedSimplex ∩ K.closedSimplex :=
    ⟨K'.point_mem_closedSimplex i, hvK⟩
  rw [mesh.inter_eq_convexHull K' hK' K hK] at hinter
  let T : Finset (Fin (d + 1)) := Finset.univ.filter fun j ↦ K'.points j ∈ Set.range K.points
  have hset : Set.range K'.points ∩ Set.range K.points =
      K'.points '' (T : Set (Fin (d + 1))) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and, T]
    exact ⟨fun ⟨⟨j, hj⟩, hy⟩ ↦ ⟨j, hj ▸ hy, hj⟩, fun ⟨j, hj, hjy⟩ ↦ ⟨⟨j, hjy⟩, hjy ▸ hj⟩⟩
  rw [hset, ← K'.faceSet_def T] at hinter
  simpa [T] using (K'.point_mem_faceSet_iff).mp hinter

/-- For `v ∈ mesh.vertices`, `mesh.vertexPatchElems v` agrees with filtering `mesh.elems` by
`v ∈ K.closedSimplex`. -/
theorem vertexPatchElems_eq_filter_mem_closedSimplex (mesh : SimplicialMesh Ω)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ mesh.vertices)
    [DecidablePred fun K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d ↦ v ∈ K.closedSimplex] :
    mesh.vertexPatchElems v = mesh.elems.filter fun K ↦ v ∈ K.closedSimplex := by
  ext K
  simp only [mem_vertexPatchElems_iff, Finset.mem_filter]
  exact and_congr_right fun hK ↦ mesh.mem_range_points_iff_mem_closedSimplex_of_mem_vertices hv hK

/-- The vertex patch $S_v = \bigcup_{K \ni v} \bar{K}$ of a point `v`. -/
def vertexPatch (mesh : SimplicialMesh Ω) (v : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ K ∈ mesh.vertexPatchElems v, K.closedSimplex

/-- Definitional unfolding of `SimplicialMesh.vertexPatch`. -/
theorem vertexPatch_def (mesh : SimplicialMesh Ω) (v : EuclideanSpace ℝ (Fin d)) :
    mesh.vertexPatch v = ⋃ K ∈ mesh.vertexPatchElems v, K.closedSimplex := by rfl

/-- Membership characterization for `SimplicialMesh.vertexPatch`. -/
theorem mem_vertexPatch_iff (mesh : SimplicialMesh Ω) (v x : EuclideanSpace ℝ (Fin d)) :
    x ∈ mesh.vertexPatch v ↔ ∃ K ∈ mesh.vertexPatchElems v, x ∈ K.closedSimplex := by
  simp [mesh.vertexPatch_def]

/-- The volume $|S_v|$ of the vertex patch of `v`. -/
noncomputable def vertexPatchVolume (mesh : SimplicialMesh Ω) (v : EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  volume.real (mesh.vertexPatch v)

/-- Definitional unfolding of `SimplicialMesh.vertexPatchVolume`. -/
theorem vertexPatchVolume_def (mesh : SimplicialMesh Ω) (v : EuclideanSpace ℝ (Fin d)) :
    mesh.vertexPatchVolume v = volume.real (mesh.vertexPatch v) := by rfl

/-- The vertex patch volume equals the sum of the volumes of the elements incident to `v`. -/
theorem vertexPatchVolume_eq_sum (mesh : SimplicialMesh Ω) (v : EuclideanSpace ℝ (Fin d)) :
    mesh.vertexPatchVolume v = ∑ K ∈ mesh.vertexPatchElems v, K.volume := by
  rw [vertexPatchVolume_def, vertexPatch_def, measureReal_biUnion_finset₀
    (fun K₁ hK₁ K₂ hK₂ hne ↦ mesh.aeDisjoint_closedSimplex
      (mesh.vertexPatchElems_subset v hK₁) (mesh.vertexPatchElems_subset v hK₂) hne)
    (fun K _ ↦ K.measurableSet_closedSimplex.nullMeasurableSet)
    (fun K _ ↦ K.isCompact_closedSimplex.measure_lt_top.ne)]
  exact Finset.sum_congr rfl fun K _ ↦ volume_real_closedSimplex K

/-- The vertex patch volume at any mesh vertex `v ∈ mesh.vertices` is strictly positive. -/
theorem vertexPatchVolume_pos (mesh : SimplicialMesh Ω)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ mesh.vertices) :
    0 < mesh.vertexPatchVolume v := by
  rw [mesh.vertexPatchVolume_eq_sum]
  obtain ⟨K, hK⟩ := (mesh.vertexPatchElems_nonempty_iff v).mpr hv
  exact lt_of_lt_of_le K.volume_pos (Finset.single_le_sum (fun K' _ ↦ K'.volume_pos.le) hK)

/-- Assembled global Xu–Zikatan edge weight $\omega_E = \sum_{K \in \Omega_h} \omega_E^K$. -/
noncomputable def totalEdgeWeight [NeZero d] (mesh : SimplicialMesh Ω)
    (e : Sym2 (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ K ∈ mesh.elems, localEdgeWeight K e

/-- Definitional unfolding of `SimplicialMesh.totalEdgeWeight`. -/
theorem totalEdgeWeight_def [NeZero d] (mesh : SimplicialMesh Ω)
    (e : Sym2 (EuclideanSpace ℝ (Fin d))) :
    mesh.totalEdgeWeight e = ∑ K ∈ mesh.elems, localEdgeWeight K e := by rfl

/-- Only elements having `e` as an edge contribute to `mesh.totalEdgeWeight e`. -/
theorem totalEdgeWeight_eq_sum_filter [NeZero d] (mesh : SimplicialMesh Ω)
    (e : Sym2 (EuclideanSpace ℝ (Fin d))) :
    mesh.totalEdgeWeight e =
      ∑ K ∈ mesh.elems.filter
        (fun K ↦ ∃ i j : Fin (d + 1), i < j ∧ s(K.points i, K.points j) = e),
        localEdgeWeight K e := by
  rw [totalEdgeWeight_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  split_ifs with h
  · rfl
  · refine localEdgeWeight_eq_zero_of_not_edge K fun i j hij heq ↦ h ?_
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, heq⟩
    · exact ⟨j, i, hgt, Sym2.eq_swap.trans heq⟩

/-- If `e` is not an edge of `mesh`, then `mesh.totalEdgeWeight e = 0`. -/
theorem totalEdgeWeight_eq_zero_of_notMem_edges [NeZero d] (mesh : SimplicialMesh Ω)
    {e : Sym2 (EuclideanSpace ℝ (Fin d))} (he : e ∉ mesh.edges) :
    mesh.totalEdgeWeight e = 0 := by
  rw [mesh.totalEdgeWeight_eq_sum_filter]
  refine Finset.sum_eq_zero fun K hK ↦ ?_
  obtain ⟨hKe, i, j, hij, heq⟩ := Finset.mem_filter.mp hK
  exact absurd ((mesh.mem_edges_iff e).mpr ⟨K, hKe, i, j, hij, heq⟩) he

/-- A conforming simplicial mesh is Delaunay if the open circumsphere of every element contains no
mesh vertex. -/
def IsDelaunay (mesh : SimplicialMesh Ω) : Prop :=
  ∀ K ∈ mesh.elems, ∀ v ∈ mesh.vertices, K.circumradius ≤ dist K.circumcenter v

/-- Definitional unfolding of `SimplicialMesh.IsDelaunay`. -/
theorem isDelaunay_def (mesh : SimplicialMesh Ω) :
    mesh.IsDelaunay =
      ∀ K ∈ mesh.elems, ∀ v ∈ mesh.vertices, K.circumradius ≤ dist K.circumcenter v := by rfl

/-- Characterization of `SimplicialMesh.IsDelaunay`. -/
@[grind =]
theorem isDelaunay_iff (mesh : SimplicialMesh Ω) :
    mesh.IsDelaunay ↔
      ∀ K ∈ mesh.elems, ∀ v ∈ mesh.vertices, K.circumradius ≤ dist K.circumcenter v := by rfl

/-- Any $d$-simplex `K` (`d ≥ 1`) forms a single-element conforming Delaunay mesh on
`interior K.closedSimplex`. -/
def ofSimplex [NeZero d] (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    SimplicialMesh (interior K.closedSimplex) where
  elems := {K}
  elems_nonempty := Finset.singleton_nonempty K
  cover := by
    rw [Finset.set_biUnion_singleton,
      Convex.closure_interior_eq_closure_of_nonempty_interior K.convex_closedSimplex
        (interior_closedSimplex_nonempty K),
      K.isClosed_closedSimplex.closure_eq]
  disjoint_interiors := fun K₁ h₁ K₂ h₂ hne ↦ by
    simp only [Finset.mem_singleton] at h₁ h₂
    exact absurd (h₁.trans h₂.symm) hne
  inter_eq_convexHull := fun K₁ h₁ K₂ h₂ ↦ by
    simp only [Finset.mem_singleton] at h₁ h₂
    rw [h₁, h₂, Set.inter_self, Set.inter_self, Affine.Simplex.closedSimplex_def]

/-- Definitional unfolding of the element set of `SimplicialMesh.ofSimplex`. -/
theorem ofSimplex_def [NeZero d] (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (ofSimplex K).elems = {K} := by rfl

/-- The element set of `SimplicialMesh.ofSimplex K` is `{K}`. -/
@[simp]
theorem elems_ofSimplex [NeZero d] (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (ofSimplex K).elems = {K} := by rfl

/-- Every single-simplex mesh is Delaunay. -/
theorem isDelaunay_ofSimplex [NeZero d] (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (ofSimplex K).IsDelaunay := by
  intro K' hK' v hv
  simp only [ofSimplex, Finset.mem_singleton] at hK'
  obtain ⟨K'', hK'', i, rfl⟩ := ((ofSimplex K).mem_vertices_iff v).mp hv
  simp only [ofSimplex, Finset.mem_singleton] at hK''
  rw [hK', hK'', K.dist_circumcenter_eq_circumradius' i]

private lemma barycentricAffine_eq_zero_of_mem_faceSet_of_notMem [NeZero d]
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {T : Finset (Fin (d + 1))} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K.faceSet T)
    {i : Fin (d + 1)} (hi : i ∉ T) :
    K.barycentricAffine i x = 0 := by
  have hsub : K.faceSet T ⊆ {y | K.barycentricAffine i y = 0} := by
    refine convexHull_min ?_ ((convex_singleton (0 : ℝ)).affine_preimage (K.barycentricAffine i))
    rintro _ ⟨j, hj, rfl⟩
    by_cases hji : j = i
    · exact absurd (hji ▸ hj) hi
    · simp [K.barycentricAffine_points i j, hji]
  exact hsub hx

/-- **Conforming overlap identity:** on the intersection `K₁.closedSimplex ∩ K₂.closedSimplex` of
two mesh elements, the local barycentric hat expressions associated with any point `v` coincide. -/
theorem barycentricAffine_overlap_eq [NeZero d] (mesh : SimplicialMesh Ω)
    {K₁ K₂ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    (hK₁ : K₁ ∈ mesh.elems) (hK₂ : K₂ ∈ mesh.elems)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K₁.closedSimplex ∩ K₂.closedSimplex)
    (v : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin (d + 1), if K₁.points i = v then K₁.barycentricAffine i x else 0) =
      ∑ j : Fin (d + 1), if K₂.points j = v then K₂.barycentricAffine j x else 0 := by
  have hinter : x ∈ convexHull ℝ (Set.range K₁.points ∩ Set.range K₂.points) := by
    rwa [← mesh.inter_eq_convexHull K₁ hK₁ K₂ hK₂]
  let T₁ : Finset (Fin (d + 1)) := Finset.univ.filter fun i ↦ K₁.points i ∈ Set.range K₂.points
  let T₂ : Finset (Fin (d + 1)) := Finset.univ.filter fun j ↦ K₂.points j ∈ Set.range K₁.points
  have hT₁_img : K₁.points '' (T₁ : Set (Fin (d + 1))) =
      Set.range K₁.points ∩ Set.range K₂.points := by
    ext y
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_inter_iff, Set.mem_range, T₁]
    exact ⟨fun ⟨i, hi, hiy⟩ ↦ ⟨⟨i, hiy⟩, hiy ▸ hi⟩, fun ⟨⟨i, hiy⟩, hy⟩ ↦ ⟨i, hiy ▸ hy, hiy⟩⟩
  have hT₂_img : K₂.points '' (T₂ : Set (Fin (d + 1))) =
      Set.range K₁.points ∩ Set.range K₂.points := by
    ext y
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_inter_iff, Set.mem_range, T₂]
    exact ⟨fun ⟨j, hj, hjy⟩ ↦ ⟨hjy ▸ hj, ⟨j, hjy⟩⟩, fun ⟨hy, ⟨j, hjy⟩⟩ ↦ ⟨j, hjy ▸ hy, hjy⟩⟩
  have hvan₁ : ∀ i ∉ T₁, K₁.barycentricAffine i x = 0 := fun i hi ↦
    barycentricAffine_eq_zero_of_mem_faceSet_of_notMem K₁
      (by rw [K₁.faceSet_def, hT₁_img]; exact hinter) hi
  have hvan₂ : ∀ j ∉ T₂, K₂.barycentricAffine j x = 0 := fun j hj ↦
    barycentricAffine_eq_zero_of_mem_faceSet_of_notMem K₂
      (by rw [K₂.faceSet_def, hT₂_img]; exact hinter) hj
  let α₁ (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
    ∑ i : Fin (d + 1), if K₁.points i = w then K₁.barycentricAffine i x else 0
  let α₂ (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
    ∑ j : Fin (d + 1), if K₂.points j = w then K₂.barycentricAffine j x else 0
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
  let VS : Finset (EuclideanSpace ℝ (Fin d)) := T₁.image K₁.points
  have hVS_eq : VS = T₂.image K₂.points := by
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_image, hT₁_img, hT₂_img]
  have hα₁_pt : ∀ i : Fin (d + 1), α₁ (K₁.points i) = K₁.barycentricAffine i x := fun i ↦ by
    simp only [α₁]
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [K₁.independent.injective.ne hki]) (by simp)]
    simp
  have hα₂_pt : ∀ j : Fin (d + 1), α₂ (K₂.points j) = K₂.barycentricAffine j x := fun j ↦ by
    simp only [α₂]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [K₂.independent.injective.ne hkj]) (by simp)]
    simp
  have hsum₁ : ∑ w ∈ VS, α₁ w = 1 := by
    rw [Finset.sum_image (fun a _ b _ h ↦ K₁.independent.injective h)]
    simp_rw [hα₁_pt]
    rw [← K₁.sum_barycentricAffine x]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hvan₁ i hi
  have hsum₂ : ∑ w ∈ VS, α₂ w = 1 := by
    rw [hVS_eq, Finset.sum_image (fun a _ b _ h ↦ K₂.independent.injective h)]
    simp_rw [hα₂_pt]
    rw [← K₂.sum_barycentricAffine x]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hvan₂ j hj
  have hcomb₁ : ∑ w ∈ VS, α₁ w • w = x := by
    rw [Finset.sum_image (fun a _ b _ h ↦ K₁.independent.injective h)]
    simp_rw [hα₁_pt]
    conv_rhs => rw [← eq_sum_barycentricAffine_smul K₁ x]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by simp [hvan₁ i hi]
  have hcomb₂ : ∑ w ∈ VS, α₂ w • w = x := by
    rw [hVS_eq, Finset.sum_image (fun a _ b _ h ↦ K₂.independent.injective h)]
    simp_rw [hα₂_pt]
    conv_rhs => rw [← eq_sum_barycentricAffine_smul K₂ x]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by simp [hvan₂ j hj]
  by_cases hv : v ∈ VS
  · have haff : AffineIndependent ℝ (fun w : VS ↦ (w : EuclideanSpace ℝ (Fin d))) := by
      have hsub : (VS : Set (EuclideanSpace ℝ (Fin d))) ⊆ Set.range K₁.points := fun y hy ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy; exact ⟨i, rfl⟩
      exact K₁.independent.range.comp_embedding (Set.embeddingOfSubset _ _ hsub)
    have hsum₁' : ∑ w : VS, α₁ w.1 = 1 := by rw [Finset.sum_coe_sort VS α₁]; exact hsum₁
    have hsum₂' : ∑ w : VS, α₂ w.1 = 1 := by rw [Finset.sum_coe_sort VS α₂]; exact hsum₂
    have hcomb_eq : Finset.univ.affineCombination ℝ (fun w : VS ↦ (w : EuclideanSpace ℝ (Fin d)))
          (fun w : VS ↦ α₁ w.1) =
        Finset.univ.affineCombination ℝ (fun w : VS ↦ (w : EuclideanSpace ℝ (Fin d)))
          (fun w : VS ↦ α₂ w.1) := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum₁',
        Finset.affineCombination_eq_linear_combination _ _ _ hsum₂',
        Finset.sum_coe_sort VS (fun w ↦ α₁ w • w), Finset.sum_coe_sort VS (fun w ↦ α₂ w • w)]
      exact hcomb₁.trans hcomb₂.symm
    exact congr_fun ((affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ
      (fun w : VS ↦ (w : EuclideanSpace ℝ (Fin d)))).mp haff _ _ hsum₁' hsum₂' hcomb_eq) ⟨v, hv⟩
  · have h1 : α₁ v = 0 := Finset.sum_eq_zero fun i _ ↦ by
      split_ifs with h
      · exact hvan₁ i fun hiT ↦ hv (h ▸ Finset.mem_image_of_mem _ hiT)
      · rfl
    have h2 : α₂ v = 0 := Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with h
      · refine hvan₂ j fun hjT ↦ hv ?_
        rw [hVS_eq]; exact h ▸ Finset.mem_image_of_mem _ hjT
      · rfl
    exact h1.trans h2.symm

end SimplicialMesh

end MeshCombinatorics

section P1SpaceAndHatBasis

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

namespace SimplicialMesh

private lemma continuousOn_biUnion_finset_of_isClosed {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {s : Finset ι} {f : ι → Set X} {g : X → Y}
    (hcl : ∀ i ∈ s, IsClosed (f i)) (hcont : ∀ i ∈ s, ContinuousOn g (f i)) :
    ContinuousOn g (⋃ i ∈ s, f i) ∧ IsClosed (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_empty, isClosed_empty]
  | insert a t _ ih =>
    rw [Finset.set_biUnion_insert]
    simp only [Finset.mem_insert, forall_eq_or_imp] at hcl hcont
    obtain ⟨ht_cont, ht_cl⟩ := ih hcl.2 hcont.2
    exact ⟨hcont.1.union_of_isClosed ht_cont hcl.1 ht_cl, hcl.1.union ht_cl⟩

/-- The global nodal hat basis function $\phi_v$ associated with point `v` on `mesh`. -/
noncomputable def hatBasis [NeZero d] (mesh : SimplicialMesh Ω)
    (v x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  @dite ℝ (x ∈ closure Ω) (Classical.propDecidable _)
    (fun hx ↦
      let K := Classical.choose (Set.mem_iUnion₂.mp (mesh.cover.symm ▸ hx))
      ∑ i : Fin (d + 1), if K.points i = v then K.barycentricAffine i x else 0)
    (fun _ ↦ 0)

/-- Definitional unfolding of `SimplicialMesh.hatBasis`. -/
theorem hatBasis_def [NeZero d] (mesh : SimplicialMesh Ω)
    (v x : EuclideanSpace ℝ (Fin d)) :
    mesh.hatBasis v x =
      @dite ℝ (x ∈ closure Ω) (Classical.propDecidable _)
        (fun hx ↦
          let K := Classical.choose (Set.mem_iUnion₂.mp (mesh.cover.symm ▸ hx))
          ∑ i : Fin (d + 1), if K.points i = v then K.barycentricAffine i x else 0)
        (fun _ ↦ 0) := by rfl

/-- On any element `K ∈ mesh.elems` containing `x`, `mesh.hatBasis v x` equals the local
barycentric sum on `K`. -/
theorem hatBasis_eq_of_mem_closedSimplex [NeZero d] (mesh : SimplicialMesh Ω)
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hK : K ∈ mesh.elems)
    {x : EuclideanSpace ℝ (Fin d)} (hxK : x ∈ K.closedSimplex)
    (v : EuclideanSpace ℝ (Fin d)) :
    mesh.hatBasis v x =
      ∑ i : Fin (d + 1), if K.points i = v then K.barycentricAffine i x else 0 := by
  have hx : x ∈ closure Ω := mesh.closedSimplex_subset_closure hK hxK
  rw [hatBasis_def]
  split_ifs
  exact (Classical.choose_spec (Set.mem_iUnion₂.mp (mesh.cover.symm ▸ hx))).elim
    fun hK₀ hxK₀ ↦ mesh.barycentricAffine_overlap_eq hK₀ hK ⟨hxK₀, hxK⟩ v

/-- Outside `closure Ω`, `mesh.hatBasis v x` vanishes. -/
theorem hatBasis_eq_zero_of_notMem_closure [NeZero d] (mesh : SimplicialMesh Ω)
    (v : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ closure Ω) :
    mesh.hatBasis v x = 0 := by
  rw [mesh.hatBasis_def]
  split_ifs
  rfl

/-- At any mesh vertex `u ∈ mesh.vertices`, `mesh.hatBasis v u` satisfies the Kronecker delta
property `if u = v then 1 else 0`. -/
@[simp, grind =]
theorem hatBasis_apply_vertex [NeZero d] (mesh : SimplicialMesh Ω)
    (v : EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ mesh.vertices) :
    mesh.hatBasis v u = if u = v then 1 else 0 := by
  obtain ⟨K, hK, i, rfl⟩ := (mesh.mem_vertices_iff u).mp hu
  rw [mesh.hatBasis_eq_of_mem_closedSimplex hK (K.point_mem_closedSimplex i) v,
    Finset.sum_eq_single i]
  · simp [K.barycentricAffine_points]
  · intro j _ hji; simp [K.barycentricAffine_points, hji.symm]
  · simp

/-- Every nodal hat basis function is everywhere nonnegative. -/
theorem hatBasis_nonneg [NeZero d] (mesh : SimplicialMesh Ω)
    (v x : EuclideanSpace ℝ (Fin d)) : 0 ≤ mesh.hatBasis v x := by
  by_cases hx : x ∈ closure Ω
  · obtain ⟨K, hK, hxK⟩ := Set.mem_iUnion₂.mp (mesh.cover.symm ▸ hx)
    rw [mesh.hatBasis_eq_of_mem_closedSimplex hK hxK v]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    split_ifs
    · exact (mem_closedSimplex_iff_barycentricAffine_nonneg K x).mp hxK i
    · exact le_rfl
  · rw [mesh.hatBasis_eq_zero_of_notMem_closure v hx]

/-- On `closure Ω`, the nodal hat basis functions form a partition of unity. -/
theorem sum_hatBasis_eq_one [NeZero d] (mesh : SimplicialMesh Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    ∑ v ∈ mesh.vertices, mesh.hatBasis v x = 1 := by
  obtain ⟨K, hK, hxK⟩ := Set.mem_iUnion₂.mp (mesh.cover.symm ▸ hx)
  simp_rw [mesh.hatBasis_eq_of_mem_closedSimplex hK hxK]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin (d + 1),
      (∑ v ∈ mesh.vertices, if K.points i = v then K.barycentricAffine i x else 0) =
        K.barycentricAffine i x := fun i ↦ by
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact absurd ((mesh.mem_vertices_iff _).mpr ⟨K, hK, i, rfl⟩) h
  simp_rw [hinner]
  exact K.sum_barycentricAffine x

/-- Each nodal hat basis function is continuous on `closure Ω`. -/
theorem continuousOn_hatBasis [NeZero d] (mesh : SimplicialMesh Ω)
    (v : EuclideanSpace ℝ (Fin d)) : ContinuousOn (mesh.hatBasis v) (closure Ω) := by
  rw [← mesh.cover]
  refine (continuousOn_biUnion_finset_of_isClosed (fun K _ ↦ K.isClosed_closedSimplex)
    fun K hK ↦ ?_).1
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin (d + 1), if K.points i = v then K.barycentricAffine i x else 0 := by
    refine continuous_finsetSum _ fun i _ ↦ ?_
    split_ifs
    · simp_rw [K.barycentricAffine_apply]
      exact continuous_const.inner (continuous_id.sub continuous_const)
    · exact continuous_const
  exact hcont.continuousOn.congr fun x hx ↦ mesh.hatBasis_eq_of_mem_closedSimplex hK hx v

/-- The $H^1$-conforming piecewise linear ($P_1$) finite element space `V_h` on `mesh`,
consisting of functions continuous on `closure Ω`, vanishing outside `closure Ω`, and affine on
each closed simplex `K.closedSimplex`. -/
def p1Space (mesh : SimplicialMesh Ω) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier :=
    {w | ContinuousOn w (closure Ω) ∧ (∀ x ∉ closure Ω, w x = 0) ∧
      ∀ K ∈ mesh.elems, ∃ a : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, Set.EqOn w a K.closedSimplex}
  zero_mem' := ⟨continuousOn_const, fun _ _ ↦ rfl,
    fun _ _ ↦ ⟨AffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) (0 : ℝ), fun _ _ ↦ rfl⟩⟩
  add_mem' := by
    rintro w₁ w₂ ⟨hc₁, hz₁, ha₁⟩ ⟨hc₂, hz₂, ha₂⟩
    refine ⟨hc₁.add hc₂, fun x hx ↦ by simp [hz₁ x hx, hz₂ x hx], fun K hK ↦ ?_⟩
    obtain ⟨a₁, h₁⟩ := ha₁ K hK; obtain ⟨a₂, h₂⟩ := ha₂ K hK
    refine ⟨⟨fun x ↦ a₁ x + a₂ x, a₁.linear + a₂.linear, fun p u ↦ by
      rw [AffineMap.map_vadd, AffineMap.map_vadd]
      simp only [vadd_eq_add, LinearMap.add_apply]; ring⟩,
      fun x hx ↦ by simp [h₁ hx, h₂ hx]⟩
  smul_mem' := by
    rintro c w ⟨hc, hz, ha⟩
    refine ⟨hc.const_smul c, fun x hx ↦ by simp [hz x hx], fun K hK ↦ ?_⟩
    obtain ⟨a₁, h₁⟩ := ha K hK
    refine ⟨⟨fun x ↦ c * a₁ x, c • a₁.linear, fun p u ↦ by
      rw [AffineMap.map_vadd]
      simp only [vadd_eq_add, LinearMap.smul_apply, smul_eq_mul]; ring⟩,
      fun x hx ↦ by simp [h₁ hx]⟩

/-- Membership characterization for `SimplicialMesh.p1Space`. -/
@[grind =]
theorem mem_p1Space_iff (mesh : SimplicialMesh Ω) (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    w ∈ mesh.p1Space ↔ ContinuousOn w (closure Ω) ∧ (∀ x ∉ closure Ω, w x = 0) ∧
      ∀ K ∈ mesh.elems, ∃ a : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, Set.EqOn w a K.closedSimplex :=
  by rfl

/-- Every function in `mesh.p1Space` is continuous on `closure Ω`. -/
theorem continuousOn_of_mem_p1Space (mesh : SimplicialMesh Ω)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : w ∈ mesh.p1Space) : ContinuousOn w (closure Ω) :=
  ((mesh.mem_p1Space_iff w).mp hw).1

/-- Every function in `mesh.p1Space` vanishes outside `closure Ω`. -/
theorem eq_zero_of_notMem_closure_of_mem_p1Space (mesh : SimplicialMesh Ω)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : w ∈ mesh.p1Space)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ closure Ω) : w x = 0 :=
  ((mesh.mem_p1Space_iff w).mp hw).2.1 x hx

/-- Every nodal hat basis function belongs to `mesh.p1Space`. -/
theorem hatBasis_mem_p1Space [NeZero d] (mesh : SimplicialMesh Ω)
    (v : EuclideanSpace ℝ (Fin d)) : mesh.hatBasis v ∈ mesh.p1Space := by
  refine (mesh.mem_p1Space_iff _).mpr ⟨mesh.continuousOn_hatBasis v,
    fun _ hx ↦ mesh.hatBasis_eq_zero_of_notMem_closure v hx, fun K hK ↦ ?_⟩
  let a : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ i : Fin (d + 1), if K.points i = v then K.barycentricAffine i x else 0
      linear := ∑ i : Fin (d + 1), if K.points i = v then (K.barycentricAffine i).linear else 0
      map_vadd' := fun p u ↦ by
        simp only [LinearMap.sum_apply, vadd_eq_add]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs
        · simpa [vadd_eq_add] using (K.barycentricAffine i).map_vadd p u
        · simp }
  exact ⟨a, fun x hx ↦ mesh.hatBasis_eq_of_mem_closedSimplex hK hx v⟩

/-- On each closed element `K.closedSimplex`, any `w ∈ mesh.p1Space` expands in the local
barycentric coordinates of `K`. -/
theorem eq_sum_barycentricAffine_of_mem_p1Space [NeZero d] (mesh : SimplicialMesh Ω)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : w ∈ mesh.p1Space)
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hK : K ∈ mesh.elems)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K.closedSimplex) :
    w x = ∑ i : Fin (d + 1), w (K.points i) * K.barycentricAffine i x := by
  obtain ⟨a, ha⟩ := ((mesh.mem_p1Space_iff w).mp hw).2.2 K hK
  have hx_eq : x = Finset.univ.affineCombination ℝ K.points (fun i ↦ K.barycentricAffine i x) := by
    rw [K.affineCombination_univ_eq_sum_smul (K.sum_barycentricAffine x),
      eq_sum_barycentricAffine_smul K x]
  rw [ha hx]
  conv_lhs => rw [hx_eq]
  rw [Finset.map_affineCombination _ _ _ (K.sum_barycentricAffine x) a,
    Finset.affineCombination_eq_linear_combination _ _ _ (K.sum_barycentricAffine x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Function.comp_apply, ← ha (K.point_mem_closedSimplex i), smul_eq_mul, mul_comm]

/-- Global nodal expansion of `w ∈ mesh.p1Space`:
`w = ∑ v ∈ mesh.vertices, w v • mesh.hatBasis v`. -/
theorem eq_sum_hatBasis_of_mem_p1Space [NeZero d] (mesh : SimplicialMesh Ω)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : w ∈ mesh.p1Space) :
    w = ∑ v ∈ mesh.vertices, w v • mesh.hatBasis v := by
  ext x
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ closure Ω
  · obtain ⟨K, hK, hxK⟩ := Set.mem_iUnion₂.mp (mesh.cover.symm ▸ hx)
    rw [mesh.eq_sum_barycentricAffine_of_mem_p1Space hw hK hxK]
    simp_rw [mesh.hatBasis_eq_of_mem_closedSimplex hK hxK, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpt : K.points i ∈ mesh.vertices := (mesh.mem_vertices_iff _).mpr ⟨K, hK, i, rfl⟩
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, hpt, ↓reduceIte]
  · rw [mesh.eq_zero_of_notMem_closure_of_mem_p1Space hw hx]
    refine (Finset.sum_eq_zero fun v _ ↦ ?_).symm
    rw [mesh.hatBasis_eq_zero_of_notMem_closure v hx, mul_zero]

/-- The $P_1$ finite element space equals the linear span of the nodal hat basis. -/
theorem p1Space_eq_span_hatBasis [NeZero d] (mesh : SimplicialMesh Ω) :
    mesh.p1Space = Submodule.span ℝ (Set.range fun v : mesh.vertices ↦ mesh.hatBasis v.1) := by
  refine le_antisymm ?_ ?_
  · intro w hw
    rw [mesh.eq_sum_hatBasis_of_mem_p1Space hw,
      ← Finset.sum_coe_sort mesh.vertices fun v ↦ w v • mesh.hatBasis v]
    exact Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨v, rfl⟩; exact mesh.hatBasis_mem_p1Space v.1

/-- The canonical linear isomorphism between `mesh.p1Space` and nodal coefficient vectors
`mesh.vertices → ℝ`. -/
noncomputable def p1NodalEquiv [NeZero d] (mesh : SimplicialMesh Ω) :
    mesh.p1Space ≃ₗ[ℝ] (mesh.vertices → ℝ) where
  toFun w v := (w : EuclideanSpace ℝ (Fin d) → ℝ) v.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨∑ v : mesh.vertices, c v • mesh.hatBasis v.1,
    Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ (mesh.hatBasis_mem_p1Space v.1)⟩
  left_inv w := by
    ext x
    dsimp only
    rw [Finset.sum_coe_sort mesh.vertices
      fun v ↦ (w : EuclideanSpace ℝ (Fin d) → ℝ) v • mesh.hatBasis v,
      ← mesh.eq_sum_hatBasis_of_mem_p1Space w.2]
  right_inv c := by
    ext u
    dsimp only
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mesh.hatBasis_apply_vertex _ u.2]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu
      simp [hvu.symm]
    · intro hu; exact absurd (Finset.mem_univ u) hu

/-- Evaluation of `mesh.p1NodalEquiv` at a mesh vertex. -/
@[simp, grind =]
theorem p1NodalEquiv_apply [NeZero d] (mesh : SimplicialMesh Ω)
    (w : mesh.p1Space) (v : mesh.vertices) :
    mesh.p1NodalEquiv w v = (w : EuclideanSpace ℝ (Fin d) → ℝ) v.1 := by rfl

/-- Evaluation of `mesh.p1NodalEquiv.symm` as a linear combination of nodal hat basis functions. -/
theorem p1NodalEquiv_symm_apply [NeZero d] (mesh : SimplicialMesh Ω) (c : mesh.vertices → ℝ) :
    (mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ) =
      ∑ v : mesh.vertices, c v • mesh.hatBasis v.1 := by rfl

/-- Evaluating `mesh.p1NodalEquiv.symm c` at a mesh vertex `v` recovers `c v`. -/
@[simp, grind =]
theorem p1NodalEquiv_symm_apply_vertex [NeZero d] (mesh : SimplicialMesh Ω)
    (c : mesh.vertices → ℝ) (v : mesh.vertices) :
    (mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ) v.1 = c v := by
  change mesh.p1NodalEquiv (mesh.p1NodalEquiv.symm c) v = c v
  rw [LinearEquiv.apply_symm_apply]

/-- The constant-one function on `closure Ω`, extended by zero outside `closure Ω`. -/
noncomputable def oneP1 (_mesh : SimplicialMesh Ω) : EuclideanSpace ℝ (Fin d) → ℝ :=
  Set.indicator (closure Ω) (fun _ ↦ 1)

/-- Definitional unfolding of `SimplicialMesh.oneP1`. -/
theorem oneP1_def (mesh : SimplicialMesh Ω) :
    mesh.oneP1 = Set.indicator (closure Ω) (fun _ ↦ 1) := by rfl

/-- On `closure Ω`, `mesh.oneP1` evaluates to `1`. -/
@[simp, grind =]
theorem oneP1_apply_of_mem (mesh : SimplicialMesh Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) : mesh.oneP1 x = 1 := by
  rw [mesh.oneP1_def]; exact Set.indicator_of_mem hx _

/-- Outside `closure Ω`, `mesh.oneP1` evaluates to `0`. -/
@[simp, grind =]
theorem oneP1_apply_of_notMem (mesh : SimplicialMesh Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ closure Ω) : mesh.oneP1 x = 0 := by
  rw [mesh.oneP1_def]; exact Set.indicator_of_notMem hx _

/-- The indicator function `mesh.oneP1` belongs to `mesh.p1Space`. -/
theorem oneP1_mem_p1Space (mesh : SimplicialMesh Ω) : mesh.oneP1 ∈ mesh.p1Space := by
  refine (mesh.mem_p1Space_iff _).mpr ⟨continuousOn_const.congr fun _ hx ↦
    mesh.oneP1_apply_of_mem hx, fun _ hx ↦ mesh.oneP1_apply_of_notMem hx, fun K hK ↦ ?_⟩
  exact ⟨AffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) (1 : ℝ), fun x hx ↦
    mesh.oneP1_apply_of_mem (mesh.closedSimplex_subset_closure hK hx)⟩

/-- `mesh.oneP1` equals the sum of all nodal hat basis functions. -/
theorem oneP1_eq_sum_hatBasis [NeZero d] (mesh : SimplicialMesh Ω) :
    mesh.oneP1 = ∑ v ∈ mesh.vertices, mesh.hatBasis v := by
  conv_lhs => rw [mesh.eq_sum_hatBasis_of_mem_p1Space mesh.oneP1_mem_p1Space]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [mesh.oneP1_apply_of_mem (mesh.mem_closure_of_mem_vertices hv), one_smul]

/-- On the interior of each mesh element `K ∈ mesh.elems`, the gradient `∇ w x` of any
`w ∈ mesh.p1Space` equals the constant element gradient `localGrad K w`. -/
theorem gradient_eq_localGrad_of_mem_p1Space [NeZero d] (mesh : SimplicialMesh Ω)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : w ∈ mesh.p1Space)
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hK : K ∈ mesh.elems)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior K.closedSimplex) :
    ∇ w x = localGrad K w := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ ∑ i : Fin (d + 1), w (K.points i) • K.barycentricAffine i y
  have hg_fd : HasFDerivAt g
      (∑ i : Fin (d + 1), w (K.points i) • innerSL ℝ (K.barycentricGrad i)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (K.hasFDerivAt_barycentricAffine i x).const_smul (w (K.points i))
  have hev : w =ᶠ[𝓝 x] g := Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hx)
    fun y hy ↦ by simpa [g, smul_eq_mul] using mesh.eq_sum_barycentricAffine_of_mem_p1Space hw hK hy
  have hw_fd := hg_fd.congr_of_eventuallyEq hev
  refine (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective ?_
  rw [toDual_gradient, hw_fd.fderiv, localGrad_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]; rfl

/-- On the interior of each mesh element `K ∈ mesh.elems`, `∇ mesh.oneP1 x = 0`. -/
theorem gradient_oneP1_eq_zero [NeZero d] (mesh : SimplicialMesh Ω)
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hK : K ∈ mesh.elems)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior K.closedSimplex) :
    ∇ mesh.oneP1 x = 0 := by
  rw [mesh.gradient_eq_localGrad_of_mem_p1Space mesh.oneP1_mem_p1Space hK hx, localGrad_def]
  have hpt : ∀ i : Fin (d + 1), mesh.oneP1 (K.points i) = 1 := fun i ↦
    mesh.oneP1_apply_of_mem (mesh.closedSimplex_subset_closure hK (K.point_mem_closedSimplex i))
  simp_rw [hpt]; simp only [one_smul, K.sum_barycentricGrad]

end SimplicialMesh

end P1SpaceAndHatBasis

section DiscreteOperators

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Edge harmonic average
$\tilde{\gamma}_E = \left(\int_0^1 \gamma((1 - t) a + t b)^{-1}\,dt\right)^{-1}$ along the
segment connecting `a` and `b`. -/
noncomputable def harmonicAvg (γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (a b : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ t in (0 : ℝ)..1, (γ (AffineMap.lineMap a b t))⁻¹)⁻¹

/-- Definitional unfolding of `harmonicAvg`. -/
theorem harmonicAvg_def (γ : EuclideanSpace ℝ (Fin d) → ℝ) (a b : EuclideanSpace ℝ (Fin d)) :
    harmonicAvg γ a b = (∫ t in (0 : ℝ)..1, (γ (AffineMap.lineMap a b t))⁻¹)⁻¹ := by rfl

/-- The segment harmonic average is symmetric in its endpoints. -/
theorem harmonicAvg_comm (γ : EuclideanSpace ℝ (Fin d) → ℝ) (a b : EuclideanSpace ℝ (Fin d)) :
    harmonicAvg γ a b = harmonicAvg γ b a := by
  rw [harmonicAvg_def, harmonicAvg_def]
  congr 1
  have h := intervalIntegral.integral_comp_sub_left
    (fun t ↦ (γ (AffineMap.lineMap a b t))⁻¹) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  rw [sub_self, sub_zero] at h
  simp_rw [AffineMap.lineMap_apply_one_sub] at h
  exact h.symm

/-- The harmonic average of a constant function equals that constant. -/
@[simp]
theorem harmonicAvg_const (c : ℝ) (a b : EuclideanSpace ℝ (Fin d)) :
    harmonicAvg (fun _ ↦ c) a b = c := by
  rw [harmonicAvg_def, intervalIntegral.integral_const, sub_zero, one_smul, inv_inv]

private lemma continuousOn_inv_lineMap_of_pos {γ : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b : EuclideanSpace ℝ (Fin d)} (hcont : ContinuousOn γ (segment ℝ a b))
    (hpos : ∀ x ∈ segment ℝ a b, 0 < γ x) :
    ContinuousOn (fun t : ℝ ↦ (γ (AffineMap.lineMap a b t))⁻¹) (Set.Icc 0 1) := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap a b t ∈ segment ℝ a b := fun t ht ↦
    segment_eq_image_lineMap ℝ a b ▸ ⟨t, ht, rfl⟩
  exact (hcont.comp (AffineMap.lineMap_continuous (R := ℝ) (p := a) (q := b)).continuousOn
    hseg).inv₀ fun t ht ↦ (hpos _ (hseg t ht)).ne'

private lemma integral_inv_lineMap_pos {γ : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b : EuclideanSpace ℝ (Fin d)} (hcont : ContinuousOn γ (segment ℝ a b))
    (hpos : ∀ x ∈ segment ℝ a b, 0 < γ x) :
    0 < ∫ t in (0 : ℝ)..1, (γ (AffineMap.lineMap a b t))⁻¹ :=
  intervalIntegral.integral_pos zero_lt_one (continuousOn_inv_lineMap_of_pos hcont hpos)
    (fun t ht ↦ (inv_pos.mpr
      (hpos _ (segment_eq_image_lineMap ℝ a b ▸ ⟨t, Set.Ioc_subset_Icc_self ht, rfl⟩))).le)
    ⟨0, ⟨le_rfl, zero_le_one⟩,
      inv_pos.mpr (hpos _ (segment_eq_image_lineMap ℝ a b ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩))⟩

/-- If `γ` is continuous and strictly positive on `segment ℝ a b`, then `0 < harmonicAvg γ a b`. -/
theorem harmonicAvg_pos {γ : EuclideanSpace ℝ (Fin d) → ℝ} {a b : EuclideanSpace ℝ (Fin d)}
    (hcont : ContinuousOn γ (segment ℝ a b)) (hpos : ∀ x ∈ segment ℝ a b, 0 < γ x) :
    0 < harmonicAvg γ a b := by
  rw [harmonicAvg_def]; exact inv_pos.mpr (integral_inv_lineMap_pos hcont hpos)

/-- Lower bound for `harmonicAvg`: if `0 < m ≤ γ` and `γ` is continuous on `segment ℝ a b`, then
`m ≤ harmonicAvg γ a b`. -/
theorem le_harmonicAvg {γ : EuclideanSpace ℝ (Fin d) → ℝ} {a b : EuclideanSpace ℝ (Fin d)} {m : ℝ}
    (hm : 0 < m) (hcont : ContinuousOn γ (segment ℝ a b))
    (hle : ∀ x ∈ segment ℝ a b, m ≤ γ x) : m ≤ harmonicAvg γ a b := by
  have hpos : ∀ x ∈ segment ℝ a b, 0 < γ x := fun x hx ↦ lt_of_lt_of_le hm (hle x hx)
  have hmono : (∫ t in (0 : ℝ)..1, (γ (AffineMap.lineMap a b t))⁻¹) ≤ m⁻¹ := by
    calc (∫ t in (0 : ℝ)..1, (γ (AffineMap.lineMap a b t))⁻¹)
        ≤ ∫ _t in (0 : ℝ)..1, m⁻¹ := intervalIntegral.integral_mono_on zero_le_one
          ((continuousOn_inv_lineMap_of_pos hcont hpos).intervalIntegrable_of_Icc zero_le_one)
          intervalIntegrable_const fun t ht ↦
            inv_anti₀ hm (hle _ (segment_eq_image_lineMap ℝ a b ▸ ⟨t, ht, rfl⟩))
      _ = m⁻¹ := by simp
  rw [harmonicAvg_def]; exact le_inv_of_le_inv₀ (integral_inv_lineMap_pos hcont hpos) hmono

/-- Upper bound for `harmonicAvg`: if `0 < γ ≤ M` and `γ` is continuous on `segment ℝ a b`, then
`harmonicAvg γ a b ≤ M`. -/
theorem harmonicAvg_le {γ : EuclideanSpace ℝ (Fin d) → ℝ} {a b : EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hcont : ContinuousOn γ (segment ℝ a b)) (hpos : ∀ x ∈ segment ℝ a b, 0 < γ x)
    (hle : ∀ x ∈ segment ℝ a b, γ x ≤ M) : harmonicAvg γ a b ≤ M := by
  have hM : 0 < M :=
    lt_of_lt_of_le (hpos a (left_mem_segment ℝ a b)) (hle a (left_mem_segment ℝ a b))
  have hmono : M⁻¹ ≤ ∫ t in (0 : ℝ)..1, (γ (AffineMap.lineMap a b t))⁻¹ := by
    calc M⁻¹ = ∫ _t in (0 : ℝ)..1, M⁻¹ := by simp
      _ ≤ ∫ t in (0 : ℝ)..1, (γ (AffineMap.lineMap a b t))⁻¹ :=
          intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
            ((continuousOn_inv_lineMap_of_pos hcont hpos).intervalIntegrable_of_Icc zero_le_one)
            fun t ht ↦ inv_anti₀ (hpos _ (segment_eq_image_lineMap ℝ a b ▸ ⟨t, ht, rfl⟩))
              (hle _ (segment_eq_image_lineMap ℝ a b ▸ ⟨t, ht, rfl⟩))
  rw [harmonicAvg_def]; exact inv_le_of_inv_le₀ hM hmono

/-- Edge harmonic average $\tilde{\gamma}_E$ lifted to unordered edges `Sym2`. -/
noncomputable def edgeHarmonicAvg (γ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Sym2 (EuclideanSpace ℝ (Fin d)) → ℝ :=
  Sym2.lift ⟨harmonicAvg γ, harmonicAvg_comm γ⟩

/-- Definitional unfolding of `edgeHarmonicAvg`. -/
theorem edgeHarmonicAvg_def (γ : EuclideanSpace ℝ (Fin d) → ℝ) :
    edgeHarmonicAvg γ = Sym2.lift ⟨harmonicAvg γ, harmonicAvg_comm γ⟩ := by rfl

/-- Evaluation of `edgeHarmonicAvg` on an edge `s(a, b)`. -/
@[simp, grind =]
theorem edgeHarmonicAvg_mk (γ : EuclideanSpace ℝ (Fin d) → ℝ) (a b : EuclideanSpace ℝ (Fin d)) :
    edgeHarmonicAvg γ s(a, b) = harmonicAvg γ a b := by rfl

/-- Edge difference product $\delta_E(\alpha)\delta_E(\beta) =
(\alpha(a) - \alpha(b))(\beta(a) - \beta(b))$ lifted to unordered edges `Sym2`. -/
def edgeDiffProd (α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    Sym2 (EuclideanSpace ℝ (Fin d)) → ℝ :=
  Sym2.lift ⟨fun a b ↦ (α a - α b) * (β a - β b), fun _ _ ↦ by ring⟩

/-- Definitional unfolding of `edgeDiffProd`. -/
theorem edgeDiffProd_def (α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    edgeDiffProd α β = Sym2.lift ⟨fun a b ↦ (α a - α b) * (β a - β b), fun _ _ ↦ by ring⟩ := by rfl

/-- Evaluation of `edgeDiffProd` on an edge `s(a, b)`. -/
@[simp, grind =]
theorem edgeDiffProd_mk (α β : EuclideanSpace ℝ (Fin d) → ℝ) (a b : EuclideanSpace ℝ (Fin d)) :
    edgeDiffProd α β s(a, b) = (α a - α b) * (β a - β b) := by rfl

/-- `edgeDiffProd` is symmetric in `α` and `β`. -/
theorem edgeDiffProd_comm (α β : EuclideanSpace ℝ (Fin d) → ℝ)
    (e : Sym2 (EuclideanSpace ℝ (Fin d))) : edgeDiffProd α β e = edgeDiffProd β α e := by
  induction e using Sym2.ind with | _ a b => simp [mul_comm]

/-- `edgeDiffProd α α e` is everywhere nonnegative. -/
theorem edgeDiffProd_self_nonneg (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (e : Sym2 (EuclideanSpace ℝ (Fin d))) : 0 ≤ edgeDiffProd α α e := by
  induction e using Sym2.ind with | _ a b => simp [mul_self_nonneg]

/-- `edgeDiffProd` is additive in its first argument. -/
theorem edgeDiffProd_add_left (α₁ α₂ β : EuclideanSpace ℝ (Fin d) → ℝ)
    (e : Sym2 (EuclideanSpace ℝ (Fin d))) :
    edgeDiffProd (α₁ + α₂) β e = edgeDiffProd α₁ β e + edgeDiffProd α₂ β e := by
  induction e using Sym2.ind with | _ a b => simp; ring

/-- `edgeDiffProd` is additive in its second argument. -/
theorem edgeDiffProd_add_right (α β₁ β₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (e : Sym2 (EuclideanSpace ℝ (Fin d))) :
    edgeDiffProd α (β₁ + β₂) e = edgeDiffProd α β₁ e + edgeDiffProd α β₂ e := by
  induction e using Sym2.ind with | _ a b => simp; ring

/-- `edgeDiffProd` is homogeneous in its first argument. -/
theorem edgeDiffProd_smul_left (c : ℝ) (α β : EuclideanSpace ℝ (Fin d) → ℝ)
    (e : Sym2 (EuclideanSpace ℝ (Fin d))) :
    edgeDiffProd (c • α) β e = c * edgeDiffProd α β e := by
  induction e using Sym2.ind with | _ a b => simp; ring

/-- `edgeDiffProd` is homogeneous in its second argument. -/
theorem edgeDiffProd_smul_right (c : ℝ) (α β : EuclideanSpace ℝ (Fin d) → ℝ)
    (e : Sym2 (EuclideanSpace ℝ (Fin d))) :
    edgeDiffProd α (c • β) e = c * edgeDiffProd α β e := by
  induction e using Sym2.ind with | _ a b => simp; ring

namespace SimplicialMesh

/-- Exact $L^2$ mass pairing
$\mathcal{M}(\alpha, \beta) = \int_{\overline{\Omega}} \alpha\beta\,dx$. -/
noncomputable def mass (_mesh : SimplicialMesh Ω)
    (α β : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in closure Ω, α x * β x

/-- Definitional unfolding of `SimplicialMesh.mass`. -/
theorem mass_def (mesh : SimplicialMesh Ω) (α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.mass α β = ∫ x in closure Ω, α x * β x := by rfl

/-- `mesh.mass` is symmetric. -/
theorem mass_comm (mesh : SimplicialMesh Ω) (α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.mass α β = mesh.mass β α := by simp_rw [mesh.mass_def, mul_comm]

/-- `mesh.mass` is nonnegative on the diagonal. -/
theorem mass_self_nonneg (mesh : SimplicialMesh Ω) (α : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ mesh.mass α α := by
  rw [mesh.mass_def]
  exact setIntegral_nonneg _root_.isClosed_closure.measurableSet fun _ _ ↦ mul_self_nonneg _

/-- `mesh.mass` is additive in its first argument under integrability. -/
theorem mass_add_left (mesh : SimplicialMesh Ω) {α₁ α₂ β : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IntegrableOn (fun x ↦ α₁ x * β x) (closure Ω))
    (h₂ : IntegrableOn (fun x ↦ α₂ x * β x) (closure Ω)) :
    mesh.mass (α₁ + α₂) β = mesh.mass α₁ β + mesh.mass α₂ β := by
  rw [mesh.mass_def, mesh.mass_def, mesh.mass_def, ← integral_add h₁ h₂]
  exact setIntegral_congr_fun _root_.isClosed_closure.measurableSet fun _ _ ↦ by simp [add_mul]

/-- `mesh.mass` is additive in its second argument under integrability. -/
theorem mass_add_right (mesh : SimplicialMesh Ω) {α β₁ β₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IntegrableOn (fun x ↦ α x * β₁ x) (closure Ω))
    (h₂ : IntegrableOn (fun x ↦ α x * β₂ x) (closure Ω)) :
    mesh.mass α (β₁ + β₂) = mesh.mass α β₁ + mesh.mass α β₂ := by
  rw [mesh.mass_comm, mesh.mass_add_left (by simpa [mul_comm] using h₁)
    (by simpa [mul_comm] using h₂), mesh.mass_comm, mesh.mass_comm β₂]

/-- `mesh.mass` is homogeneous in its first argument. -/
theorem mass_smul_left (mesh : SimplicialMesh Ω) (c : ℝ) (α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.mass (c • α) β = c * mesh.mass α β := by
  rw [mesh.mass_def, mesh.mass_def, ← smul_eq_mul, ← integral_smul]
  exact setIntegral_congr_fun _root_.isClosed_closure.measurableSet
    fun _ _ ↦ by simp [smul_eq_mul, mul_assoc]

/-- `mesh.mass` is homogeneous in its second argument. -/
theorem mass_smul_right (mesh : SimplicialMesh Ω) (c : ℝ) (α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.mass α (c • β) = c * mesh.mass α β := by
  rw [mesh.mass_comm, mesh.mass_smul_left, mesh.mass_comm]

/-- Element-wise decomposition of `mesh.mass` under integrability. -/
theorem mass_eq_sum_elems (mesh : SimplicialMesh Ω) {α β : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IntegrableOn (fun x ↦ α x * β x) (closure Ω)) :
    mesh.mass α β = ∑ K ∈ mesh.elems, ∫ x in K.closedSimplex, α x * β x :=
  mesh.setIntegral_closure_eq_sum_elems h

/-- Exact stiffness pairing $\mathcal{A}(\gamma; \alpha, \beta) =
\int_{\overline{\Omega}} \gamma \langle \nabla \alpha, \nabla \beta \rangle\,dx$. -/
noncomputable def stiffness (_mesh : SimplicialMesh Ω)
    (γ α β : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in closure Ω, γ x * ⟪∇ α x, ∇ β x⟫

/-- Definitional unfolding of `SimplicialMesh.stiffness`. -/
theorem stiffness_def (mesh : SimplicialMesh Ω) (γ α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.stiffness γ α β = ∫ x in closure Ω, γ x * ⟪∇ α x, ∇ β x⟫ := by rfl

/-- `mesh.stiffness` is symmetric in `α` and `β`. -/
theorem stiffness_comm (mesh : SimplicialMesh Ω) (γ α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.stiffness γ α β = mesh.stiffness γ β α := by simp_rw [mesh.stiffness_def, real_inner_comm]

/-- `mesh.stiffness` is nonnegative on the diagonal when `γ ≥ 0` on `closure Ω`. -/
theorem stiffness_self_nonneg (mesh : SimplicialMesh Ω) {γ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hγ : ∀ x ∈ closure Ω, 0 ≤ γ x) (α : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ mesh.stiffness γ α α := by
  rw [mesh.stiffness_def]
  exact setIntegral_nonneg _root_.isClosed_closure.measurableSet
    fun x hx ↦ mul_nonneg (hγ x hx) real_inner_self_nonneg

/-- `mesh.stiffness` is homogeneous in `α`. -/
theorem stiffness_smul_left (mesh : SimplicialMesh Ω) (c : ℝ)
    (γ α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.stiffness γ (c • α) β = c * mesh.stiffness γ α β := by
  rw [mesh.stiffness_def, mesh.stiffness_def, ← smul_eq_mul, ← integral_smul]
  refine setIntegral_congr_fun _root_.isClosed_closure.measurableSet fun x _ ↦ ?_
  have hgrad : ∇ (c • α) x = c • ∇ α x := TauCeti.gradient_const_smul c
  have hinner : ⟪c • ∇ α x, ∇ β x⟫ = c * ⟪∇ α x, ∇ β x⟫ := by
    rw [real_inner_smul_left]
  rw [hgrad, hinner]
  simp only [smul_eq_mul]
  ring

/-- `mesh.stiffness` is homogeneous in `β`. -/
theorem stiffness_smul_right (mesh : SimplicialMesh Ω) (c : ℝ)
    (γ α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.stiffness γ α (c • β) = c * mesh.stiffness γ α β := by
  rw [mesh.stiffness_comm, mesh.stiffness_smul_left, mesh.stiffness_comm]

/-- `mesh.stiffness` vanishes when the first argument is `mesh.oneP1`. -/
theorem stiffness_oneP1_left (mesh : SimplicialMesh Ω) (γ β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.stiffness γ mesh.oneP1 β = 0 := by
  rw [stiffness_def]
  by_cases hd : d = 0
  · subst hd
    refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
    rw [Subsingleton.elim (∇ mesh.oneP1 x) 0, inner_zero_left, mul_zero]
  · have hnz : NeZero d := ⟨hd⟩
    have hae : ∀ᵐ x ∂volume,
        ∀ K ∈ mesh.elems, x ∈ K.closedSimplex → x ∈ interior K.closedSimplex :=
      (ae_ball_iff mesh.elems.countable_toSet).mpr fun K _ ↦ by
        filter_upwards [interior_ae_eq_closedSimplex K] with x hx hxK; rwa [hx]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hae] with x hx hxcl
    obtain ⟨K, hK, hxK⟩ := Set.mem_iUnion₂.mp (mesh.cover.symm ▸ hxcl)
    rw [mesh.gradient_oneP1_eq_zero hK (hx K hK hxK), inner_zero_left, mul_zero]

/-- `mesh.stiffness` vanishes when the second argument is `mesh.oneP1`. -/
theorem stiffness_oneP1_right (mesh : SimplicialMesh Ω) (γ α : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.stiffness γ α mesh.oneP1 = 0 := by
  rw [mesh.stiffness_comm, mesh.stiffness_oneP1_left]

/-- Element-wise decomposition of `mesh.stiffness` on `mesh.p1Space`: `mesh.stiffness γ α β`
equals `∑ K ∈ mesh.elems, (∫ x in K.closedSimplex, γ x) * ⟪localGrad K α, localGrad K β⟫`. -/
theorem stiffness_eq_sum_elems [NeZero d] (mesh : SimplicialMesh Ω)
    {γ α β : EuclideanSpace ℝ (Fin d) → ℝ} (hγ : IntegrableOn γ (closure Ω))
    (hα : α ∈ mesh.p1Space) (hβ : β ∈ mesh.p1Space) :
    mesh.stiffness γ α β =
      ∑ K ∈ mesh.elems, (∫ x in K.closedSimplex, γ x) * ⟪localGrad K α, localGrad K β⟫ := by
  have hcongr : ∀ K ∈ mesh.elems,
      (fun x ↦ γ x * ⟪∇ α x, ∇ β x⟫) =ᵐ[volume.restrict K.closedSimplex]
        fun x ↦ γ x * ⟪localGrad K α, localGrad K β⟫ := fun K hK ↦ by
    rw [Filter.EventuallyEq, ae_restrict_iff' K.measurableSet_closedSimplex]
    filter_upwards [interior_ae_eq_closedSimplex K] with x hx hxK
    rw [mesh.gradient_eq_localGrad_of_mem_p1Space hα hK (hx.mpr hxK),
      mesh.gradient_eq_localGrad_of_mem_p1Space hβ hK (hx.mpr hxK)]
  have hint_cl : IntegrableOn (fun x ↦ γ x * ⟪∇ α x, ∇ β x⟫) (closure Ω) := by
    rw [← mesh.cover]
    exact integrableOn_finset_iUnion.mpr fun K hK ↦
      ((hγ.mono_set (mesh.closedSimplex_subset_closure hK)).mul_const _).congr (hcongr K hK).symm
  rw [stiffness_def, mesh.setIntegral_closure_eq_sum_elems hint_cl]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  rw [integral_congr_ae (hcongr K hK), integral_mul_const]

/-- `mesh.stiffness` is additive in `α` on `mesh.p1Space` under integrability of `γ`. -/
theorem stiffness_add_left [NeZero d] (mesh : SimplicialMesh Ω)
    {γ α₁ α₂ β : EuclideanSpace ℝ (Fin d) → ℝ} (hγ : IntegrableOn γ (closure Ω))
    (hα₁ : α₁ ∈ mesh.p1Space) (hα₂ : α₂ ∈ mesh.p1Space) (hβ : β ∈ mesh.p1Space) :
    mesh.stiffness γ (α₁ + α₂) β = mesh.stiffness γ α₁ β + mesh.stiffness γ α₂ β := by
  rw [mesh.stiffness_eq_sum_elems hγ (mesh.p1Space.add_mem hα₁ hα₂) hβ,
    mesh.stiffness_eq_sum_elems hγ hα₁ hβ, mesh.stiffness_eq_sum_elems hγ hα₂ hβ,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  have hloc : localGrad K (α₁ + α₂) = localGrad K α₁ + localGrad K α₂ := by
    simp only [localGrad_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  rw [hloc, inner_add_left, mul_add]

/-- `mesh.stiffness` is additive in `β` on `mesh.p1Space` under integrability of `γ`. -/
theorem stiffness_add_right [NeZero d] (mesh : SimplicialMesh Ω)
    {γ α β₁ β₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hγ : IntegrableOn γ (closure Ω))
    (hα : α ∈ mesh.p1Space) (hβ₁ : β₁ ∈ mesh.p1Space) (hβ₂ : β₂ ∈ mesh.p1Space) :
    mesh.stiffness γ α (β₁ + β₂) = mesh.stiffness γ α β₁ + mesh.stiffness γ α β₂ := by
  rw [mesh.stiffness_comm, mesh.stiffness_add_left hγ hβ₁ hβ₂ hα,
    mesh.stiffness_comm, mesh.stiffness_comm γ β₂ α]

/-- Mass-lumped vertex quadrature operator
$\mathcal{M}_h(\alpha, \beta) =
\sum_{K \in \Omega_h} \sum_{v \in \mathcal{V}_K} \frac{|K|}{d + 1} \alpha(v)\beta(v)$. -/
noncomputable def lumpedMass (mesh : SimplicialMesh Ω)
    (α β : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ K ∈ mesh.elems, ∑ i : Fin (d + 1),
    (K.volume / ((d : ℝ) + 1)) * (α (K.points i) * β (K.points i))

/-- Definitional unfolding of `SimplicialMesh.lumpedMass`. -/
theorem lumpedMass_def (mesh : SimplicialMesh Ω) (α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.lumpedMass α β = ∑ K ∈ mesh.elems, ∑ i : Fin (d + 1),
      (K.volume / ((d : ℝ) + 1)) * (α (K.points i) * β (K.points i)) := by rfl

/-- `mesh.lumpedMass` is symmetric. -/
theorem lumpedMass_comm (mesh : SimplicialMesh Ω) (α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.lumpedMass α β = mesh.lumpedMass β α := by simp_rw [mesh.lumpedMass_def, mul_comm (α _)]

/-- `mesh.lumpedMass` is nonnegative on the diagonal. -/
theorem lumpedMass_self_nonneg (mesh : SimplicialMesh Ω) (α : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ mesh.lumpedMass α α := by
  rw [mesh.lumpedMass_def]
  exact Finset.sum_nonneg fun K _ ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (div_nonneg K.volume_pos.le (by positivity)) (mul_self_nonneg _)

/-- `mesh.lumpedMass` is additive in its first argument. -/
theorem lumpedMass_add_left (mesh : SimplicialMesh Ω) (α₁ α₂ β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.lumpedMass (α₁ + α₂) β = mesh.lumpedMass α₁ β + mesh.lumpedMass α₂ β := by
  simp only [mesh.lumpedMass_def, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

/-- `mesh.lumpedMass` is additive in its second argument. -/
theorem lumpedMass_add_right (mesh : SimplicialMesh Ω) (α β₁ β₂ : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.lumpedMass α (β₁ + β₂) = mesh.lumpedMass α β₁ + mesh.lumpedMass α β₂ := by
  simp only [mesh.lumpedMass_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- `mesh.lumpedMass` is homogeneous in its first argument. -/
theorem lumpedMass_smul_left (mesh : SimplicialMesh Ω) (c : ℝ)
    (α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.lumpedMass (c • α) β = c * mesh.lumpedMass α β := by
  simp only [mesh.lumpedMass_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- `mesh.lumpedMass` is homogeneous in its second argument. -/
theorem lumpedMass_smul_right (mesh : SimplicialMesh Ω) (c : ℝ)
    (α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.lumpedMass α (c • β) = c * mesh.lumpedMass α β := by
  rw [mesh.lumpedMass_comm, mesh.lumpedMass_smul_left, mesh.lumpedMass_comm]

/-- Vertex-patch form of the lumped mass operator:
$\mathcal{M}_h(\alpha, \beta) =
\sum_{v \in \mathcal{V}_h} \frac{|S_v|}{d + 1} \alpha(v)\beta(v)$. -/
theorem lumpedMass_eq_sum_vertexPatch (mesh : SimplicialMesh Ω)
    (α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.lumpedMass α β =
      ∑ v ∈ mesh.vertices, (mesh.vertexPatchVolume v / ((d : ℝ) + 1)) * (α v * β v) := by
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
  simp_rw [mesh.vertexPatchVolume_eq_sum, Finset.sum_div, Finset.sum_mul, vertexPatchElems_def,
    Finset.sum_filter]
  rw [Finset.sum_comm, lumpedMass_def]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  have hsub : Finset.univ.image K.points ⊆ mesh.vertices := fun v hv ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    exact (mesh.mem_vertices_iff _).mpr ⟨K, hK, i, rfl⟩
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ K.volume / ((d : ℝ) + 1) * (α v * β v)
  have hzero : ∀ v ∈ mesh.vertices, v ∉ Finset.univ.image K.points →
      (if v ∈ Set.range K.points then g v else 0) = 0 := fun v _ hv ↦ by
    have hnr : v ∉ Set.range K.points := fun ⟨i, hi⟩ ↦
      hv (hi ▸ Finset.mem_image_of_mem K.points (Finset.mem_univ i))
    simp [hnr]
  have hsum_eq : ∑ i : Fin (d + 1), g (K.points i) =
      ∑ v ∈ mesh.vertices, if v ∈ Set.range K.points then g v else 0 := by
    rw [← Finset.sum_image (f := g) fun i _ j _ h ↦ K.independent.injective h,
      ← Finset.sum_subset hsub hzero]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv; simp
  refine hsum_eq.trans (Finset.sum_congr rfl fun v _ ↦ ?_)
  split_ifs <;> rfl

/-- Edge-based stiffness bilinear operator $\mathcal{A}_h(\gamma; \alpha, \beta)$ summing
$\omega_E^K \tilde{\gamma}_E \delta_E(\alpha)\delta_E(\beta)$ over elements and local edges. -/
noncomputable def edgeStiffness [NeZero d] (mesh : SimplicialMesh Ω)
    (γ α β : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ K ∈ mesh.elems, ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
    if i < j then
      localEdgeWeight K s(K.points i, K.points j) *
        edgeHarmonicAvg γ s(K.points i, K.points j) *
        edgeDiffProd α β s(K.points i, K.points j)
    else 0

/-- Definitional unfolding of `SimplicialMesh.edgeStiffness`. -/
theorem edgeStiffness_def [NeZero d] (mesh : SimplicialMesh Ω)
    (γ α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.edgeStiffness γ α β = ∑ K ∈ mesh.elems, ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      if i < j then
        localEdgeWeight K s(K.points i, K.points j) *
          edgeHarmonicAvg γ s(K.points i, K.points j) *
          edgeDiffProd α β s(K.points i, K.points j)
      else 0 := by rfl

/-- `mesh.edgeStiffness` is symmetric in `α` and `β`. -/
theorem edgeStiffness_comm [NeZero d] (mesh : SimplicialMesh Ω)
    (γ α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.edgeStiffness γ α β = mesh.edgeStiffness γ β α := by
  simp_rw [mesh.edgeStiffness_def, edgeDiffProd_comm α β]

/-- `mesh.edgeStiffness` is additive in `α`. -/
theorem edgeStiffness_add_left [NeZero d] (mesh : SimplicialMesh Ω)
    (γ α₁ α₂ β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.edgeStiffness γ (α₁ + α₂) β =
      mesh.edgeStiffness γ α₁ β + mesh.edgeStiffness γ α₂ β := by
  simp only [mesh.edgeStiffness_def, edgeDiffProd_add_left]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- `mesh.edgeStiffness` is additive in `β`. -/
theorem edgeStiffness_add_right [NeZero d] (mesh : SimplicialMesh Ω)
    (γ α β₁ β₂ : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.edgeStiffness γ α (β₁ + β₂) =
      mesh.edgeStiffness γ α β₁ + mesh.edgeStiffness γ α β₂ := by
  rw [mesh.edgeStiffness_comm, mesh.edgeStiffness_add_left, mesh.edgeStiffness_comm,
    mesh.edgeStiffness_comm γ β₂ α]

/-- `mesh.edgeStiffness` is homogeneous in `α`. -/
theorem edgeStiffness_smul_left [NeZero d] (mesh : SimplicialMesh Ω) (c : ℝ)
    (γ α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.edgeStiffness γ (c • α) β = c * mesh.edgeStiffness γ α β := by
  simp only [mesh.edgeStiffness_def, edgeDiffProd_smul_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- `mesh.edgeStiffness` is homogeneous in `β`. -/
theorem edgeStiffness_smul_right [NeZero d] (mesh : SimplicialMesh Ω) (c : ℝ)
    (γ α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.edgeStiffness γ α (c • β) = c * mesh.edgeStiffness γ α β := by
  rw [mesh.edgeStiffness_comm, mesh.edgeStiffness_smul_left, mesh.edgeStiffness_comm]

/-- `mesh.edgeStiffness` vanishes when the first argument is `mesh.oneP1`. -/
theorem edgeStiffness_oneP1_left [NeZero d] (mesh : SimplicialMesh Ω)
    (γ β : EuclideanSpace ℝ (Fin d) → ℝ) : mesh.edgeStiffness γ mesh.oneP1 β = 0 := by
  rw [edgeStiffness_def]
  refine Finset.sum_eq_zero fun K hK ↦ Finset.sum_eq_zero fun i _ ↦
    Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with hij
  · have hi : mesh.oneP1 (K.points i) = 1 :=
      mesh.oneP1_apply_of_mem (mesh.closedSimplex_subset_closure hK (K.point_mem_closedSimplex i))
    have hj : mesh.oneP1 (K.points j) = 1 :=
      mesh.oneP1_apply_of_mem (mesh.closedSimplex_subset_closure hK (K.point_mem_closedSimplex j))
    simp [hi, hj]
  · rfl

/-- `mesh.edgeStiffness` vanishes when the second argument is `mesh.oneP1`. -/
theorem edgeStiffness_oneP1_right [NeZero d] (mesh : SimplicialMesh Ω)
    (γ α : EuclideanSpace ℝ (Fin d) → ℝ) : mesh.edgeStiffness γ α mesh.oneP1 = 0 := by
  rw [mesh.edgeStiffness_comm, mesh.edgeStiffness_oneP1_left]

/-- Edge-sum identity for `mesh.edgeStiffness`:
$\mathcal{A}_h(\gamma; \alpha, \beta) =
\sum_{E \in \mathcal{E}_h} \omega_E \tilde{\gamma}_E \delta_E(\alpha)\delta_E(\beta)$. -/
theorem edgeStiffness_eq_sum_edges [NeZero d] (mesh : SimplicialMesh Ω)
    (γ α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.edgeStiffness γ α β =
      ∑ e ∈ mesh.edges,
        mesh.totalEdgeWeight e * edgeHarmonicAvg γ e * edgeDiffProd α β e := by
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
  simp_rw [totalEdgeWeight_def, Finset.sum_mul]
  rw [Finset.sum_comm, edgeStiffness_def]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  let P : Finset (Fin (d + 1) × Fin (d + 1)) :=
    (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter fun p ↦ p.1 < p.2
  let f : Sym2 (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun e ↦ localEdgeWeight K e * edgeHarmonicAvg γ e * edgeDiffProd α β e
  have hsub : P.image (fun p ↦ s(K.points p.1, K.points p.2)) ⊆ mesh.edges := fun e he ↦ by
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp he
    exact (mesh.mem_edges_iff _).mpr ⟨K, hK, i, j, (Finset.mem_filter.mp hij).2, rfl⟩
  have hzero : ∀ e ∈ mesh.edges,
      e ∉ P.image (fun p ↦ s(K.points p.1, K.points p.2)) → f e = 0 := fun e _ he ↦ by
    have hnot : ∀ i j : Fin (d + 1), i ≠ j → s(K.points i, K.points j) ≠ e := fun i j hij heq ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact he (Finset.mem_image.mpr
          ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, heq⟩)
      · exact he (Finset.mem_image.mpr
          ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Sym2.eq_swap.trans heq⟩)
    simp [f, localEdgeWeight_eq_zero_of_not_edge K hnot]
  have hinj :
      Set.InjOn (fun p : Fin (d + 1) × Fin (d + 1) ↦ s(K.points p.1, K.points p.2)) P := by
    rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := edge_pair_unique h₂.2 h₁.2 heq; rfl
  rw [← Fintype.sum_prod_type
    (f := fun p : Fin (d + 1) × Fin (d + 1) ↦
      if p.1 < p.2 then f s(K.points p.1, K.points p.2) else 0),
    ← Finset.sum_filter (p := fun p : Fin (d + 1) × Fin (d + 1) ↦ p.1 < p.2)]
  change ∑ p ∈ P, f s(K.points p.1, K.points p.2) = ∑ e ∈ mesh.edges, f e
  rw [← Finset.sum_image hinj, Finset.sum_subset hsub hzero]

/-- For a constant diffusion coefficient `c`, `mesh.edgeStiffness` coincides with `mesh.stiffness`
on `mesh.p1Space`. -/
theorem edgeStiffness_const_eq_stiffness [NeZero d] (mesh : SimplicialMesh Ω) (c : ℝ)
    {α β : EuclideanSpace ℝ (Fin d) → ℝ} (hα : α ∈ mesh.p1Space) (hβ : β ∈ mesh.p1Space) :
    mesh.edgeStiffness (fun _ ↦ c) α β = mesh.stiffness (fun _ ↦ c) α β := by
  have hγ : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) (closure Ω) :=
    integrableOn_const (hs := mesh.volume_closure_lt_top.ne)
  rw [mesh.stiffness_eq_sum_elems hγ hα hβ, mesh.edgeStiffness_def]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  have hlhs : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      if i < j then
        localEdgeWeight K s(K.points i, K.points j) *
          edgeHarmonicAvg (fun _ ↦ c) s(K.points i, K.points j) *
          edgeDiffProd α β s(K.points i, K.points j)
      else 0) = c * (K.volume * ⟪localGrad K α, localGrad K β⟫) := by
    rw [volume_mul_inner_localGrad_eq_sum_pairs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · rw [localEdgeWeight_pair K hij.ne, edgeHarmonicAvg_mk, harmonicAvg_const, edgeDiffProd_mk]
      ring
    · rw [mul_zero]
  have hrhs : (∫ _x in K.closedSimplex, c) * ⟪localGrad K α, localGrad K β⟫ =
      c * (K.volume * ⟪localGrad K α, localGrad K β⟫) := by
    rw [setIntegral_const, smul_eq_mul, volume_real_closedSimplex]; ring
  rw [hlhs, hrhs]

/-- If all assembled edge weights and edge harmonic averages are nonnegative on `mesh.edges`, then
the diagonal edge stiffness `mesh.edgeStiffness γ α α` is nonnegative. -/
theorem edgeStiffness_self_nonneg_of_nonneg_weights [NeZero d] (mesh : SimplicialMesh Ω)
    {γ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e)
    (hγ : ∀ e ∈ mesh.edges, 0 ≤ edgeHarmonicAvg γ e)
    (α : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ mesh.edgeStiffness γ α α := by
  rw [mesh.edgeStiffness_eq_sum_edges]
  exact Finset.sum_nonneg fun e he ↦
    mul_nonneg (mul_nonneg (hw e he) (hγ e he)) (edgeDiffProd_self_nonneg α e)

end SimplicialMesh

end DiscreteOperators

end Papers.arxiv_2303_14216
