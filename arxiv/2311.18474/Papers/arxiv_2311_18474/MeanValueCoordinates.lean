module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin,
Shing-Tung Yau, "A Robust Hessian-based Trust Region Algorithm for Spherical Conformal
Parameterizations", arXiv:2311.18474 (v1), https://arxiv.org/abs/2311.18474. Original paper
copyright (c) 2023 Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin, Shing-Tung Yau, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Geometry.Complex.RiemannSphere
public import PaperLib.Geometry.DiscreteConformal.Surface
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Triangle

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Corner Angles, Discrete Gauss Curvature, and Mean Value Coordinates

This module formalizes the discrete angle/curvature distortion metrics and Floater mean value
coordinate (MVC) postprocessing pipeline on closed connected triangulated surfaces
`DiscreteConformal.TriangulatedSurface`:

1. **Corner angles, discrete Gauss curvature, and distortion metrics**: `cornerInnerAngle`,
   `surfaceCornerAngle`, positivity and $\pi$ angle sum on affinely independent faces,
   `vertexGaussCurvature` with genus-$0$ discrete Gauss--Bonnet ($\sum_i \kappa(v_i) = 4\pi$),
   `vertexAvgAngleDistortion`, and `vertexAvgBeltramiNorm`.
2. **Floater mean value coordinate Laplacian**: `mvcWeight`, `mvcLaplacian`, two-triangle
   tangent formula, strict positivity on affinely independent faces, zero row sums
   ($L_{\mathrm{MV}} \mathbf{1} = 0$), barycentric/convex-combination characterization, and an
   explicit non-degenerate tetrahedron witness `asymmetricTetrahedronEmbed` proving
   $L_{\mathrm{MV}}$ is not symmetric.
3. **Grounded linear system and spherical lift**: `mvcSubmatrixII`, `mvcSubmatrixIO`, discrete
   maximum principle on `T.graph`, invertibility of `[L_{MV}]_{II}` when `Finset.univ \ I` is
   nonempty, unique solvability of `[L_{MV}]_{II} h_I = -[L_{MV}]_{IO} h_O`, convex-hull maximum
   principle for `mvcHarmonicExtension`, and spherical lifting via `Complex.stereographicInv` /
   `Complex.stereographicProj`.

## Main declarations

* `cornerInnerAngle`, `surfaceCornerAngle`, `incidentCornerAngle`
* `vertexGaussCurvature`, `sum_vertexGaussCurvature_eq_two_pi_eulerChar`,
  `sum_vertexGaussCurvature_genus_zero`
* `vertexAvgAngleDistortion`, `forall_vertexAvgAngleDistortion_eq_zero_iff`,
  `vertexAvgBeltramiNorm`
* `mvcWeight`, `mvcLaplacian`, `mvcWeight_pos`, `mvcLaplacian_mulVec_one`,
  `mvcLaplacian_smul_eq_zero_iff_convexCombination`
* `asymmetricTetrahedronEmbed`, `mvcLaplacian_asymmetricTetrahedronEmbed_not_isSymm`
* `mvcSubmatrixII`, `mvcSubmatrixIO`, `isUnit_mvcSubmatrixII`,
  `mvcLinearSystem_existsUnique_complex`, `mvcHarmonicExtension`,
  `mvcHarmonicExtension_mem_convexHull`, `norm_toLp_stereographicInv`,
  `stereographicProj_toLp_stereographicInv`, `toLp_stereographicInv_stereographicProj`,
  `mvcHarmonicLift_on_sphere`

## Source correspondence

Corresponds to `manuscript_article.tex` (`arXiv:2311.18474v1`):
* Section 5.1 (lines 1078--1091): discrete Gauss curvature $\kappa(v_i)$, average angle distortion
  $\epsilon_\alpha(v_i)$, and average Beltrami norm $\overline{|\mu|}(v_i)$ (`vertexGaussCurvature`,
  `vertexAvgAngleDistortion`, `vertexAvgBeltramiNorm`).
* Section 5.4 (`\label{def:LMVC}`, `\label{alg:MVC}`, lines 1348--1388) and Figure 1(a)
  (`\label{subfig:OppositeAngle}`, line 226): `mvcWeight`, `mvcLaplacian`, positivity and
  non-symmetry (`mvcWeight_pos`, `mvcLaplacian_asymmetricTetrahedronEmbed_not_isSymm`), grounded
  linear system `[L_{MV}]_{II} h_I = -[L_{MV}]_{IO} h_O` (`mvcSubmatrixII`, `mvcSubmatrixIO`,
  `isUnit_mvcSubmatrixII`, `mvcLinearSystem_existsUnique_complex`), and stereographic
  projection/lift in Steps 4--6 of `\label{alg:MVC}` (`norm_toLp_stereographicInv`,
  `toLp_stereographicInv_stereographicProj`, `mvcHarmonicLift_on_sphere`).
  Note on notation: the prose after `\label{def:LMVC}` (line 1361) writes "opposite to vertex
  $v_i$", while Figure 1(a) (line 226) and the non-symmetry property (line 1387) make clear that
  $\alpha_{jk}$ and $\alpha_{k'j}$ are the inner angles at vertex $v_i$ opposite edges
  $[v_j, v_k]$ and $[v_{k'}, v_j]$ in $T_{ijk}$ and $T_{k'ji}$.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_18474

open scoped RealInnerProductSpace Matrix

/-! ### Corner Inner Angles and Surface Face-Corner Assignment -/

section CornerAngles

variable {V : Type*}

/-- The Euclidean inner corner angle at vertex $i$ between edges $[v_i, v_j]$ and $[v_i, v_k]$ in
$\mathbb{R}^3$. -/
noncomputable def cornerInnerAngle (v : V → EuclideanSpace ℝ (Fin 3)) (i j k : V) : ℝ :=
  InnerProductGeometry.angle (v j - v i) (v k - v i)

lemma cornerInnerAngle_def (v : V → EuclideanSpace ℝ (Fin 3)) (i j k : V) :
    cornerInnerAngle v i j k = InnerProductGeometry.angle (v j - v i) (v k - v i) := rfl

/-- `cornerInnerAngle` is symmetric in the two neighbor vertices `j` and `k`. -/
lemma cornerInnerAngle_comm (v : V → EuclideanSpace ℝ (Fin 3)) (i j k : V) :
    cornerInnerAngle v i j k = cornerInnerAngle v i k j :=
  InnerProductGeometry.angle_comm _ _

/-- `cornerInnerAngle v i j k` equals `EuclideanGeometry.angle (v j) (v i) (v k)`. -/
lemma cornerInnerAngle_eq_euclideanAngle (v : V → EuclideanSpace ℝ (Fin 3)) (i j k : V) :
    cornerInnerAngle v i j k = EuclideanGeometry.angle (v j) (v i) (v k) := rfl

/-- Every Euclidean corner inner angle lies in $[0, \pi]$. -/
lemma cornerInnerAngle_nonneg (v : V → EuclideanSpace ℝ (Fin 3)) (i j k : V) :
    0 ≤ cornerInnerAngle v i j k := InnerProductGeometry.angle_nonneg _ _

/-- Every Euclidean corner inner angle is at most $\pi$. -/
lemma cornerInnerAngle_le_pi (v : V → EuclideanSpace ℝ (Fin 3)) (i j k : V) :
    cornerInnerAngle v i j k ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _

private lemma not_collinear_perm_left {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a b c : P} (h : AffineIndependent ℝ ![a, b, c]) : ¬ Collinear ℝ ({b, a, c} : Set P) := by
  have hnc := affineIndependent_iff_not_collinear_set.mp h
  simpa [Set.insert_comm] using hnc

/-- If `v i`, `v j`, `v k` are affinely independent, the corner angle at `v i` is strictly
positive. -/
lemma cornerInnerAngle_pos_of_affineIndependent {v : V → EuclideanSpace ℝ (Fin 3)} {i j k : V}
    (h : AffineIndependent ℝ ![v i, v j, v k]) : 0 < cornerInnerAngle v i j k := by
  rw [cornerInnerAngle_eq_euclideanAngle]
  exact EuclideanGeometry.angle_pos_of_not_collinear (not_collinear_perm_left h)

/-- If `v i`, `v j`, `v k` are affinely independent, the corner angle at `v i` is strictly less
than $\pi$. -/
lemma cornerInnerAngle_lt_pi_of_affineIndependent {v : V → EuclideanSpace ℝ (Fin 3)} {i j k : V}
    (h : AffineIndependent ℝ ![v i, v j, v k]) : cornerInnerAngle v i j k < Real.pi := by
  rw [cornerInnerAngle_eq_euclideanAngle]
  exact EuclideanGeometry.angle_lt_pi_of_not_collinear (not_collinear_perm_left h)

/-- The three Euclidean corner inner angles of a triangle with `v j ≠ v i` sum to $\pi$. -/
theorem cornerInnerAngle_add_eq_pi_of_ne {v : V → EuclideanSpace ℝ (Fin 3)} {i j k : V}
    (hij : v j ≠ v i) :
    cornerInnerAngle v i j k + cornerInnerAngle v j k i + cornerInnerAngle v k i j = Real.pi := by
  simp only [cornerInnerAngle_eq_euclideanAngle]
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (v k) hij
  rw [EuclideanGeometry.angle_comm (v i) (v j) (v k),
    EuclideanGeometry.angle_comm (v j) (v k) (v i),
    EuclideanGeometry.angle_comm (v k) (v i) (v j)] at hsum
  linarith

/-- The three Euclidean corner inner angles of an affinely independent triangle sum to $\pi$. -/
theorem cornerInnerAngle_add_eq_pi_of_affineIndependent {v : V → EuclideanSpace ℝ (Fin 3)}
    {i j k : V} (h : AffineIndependent ℝ ![v i, v j, v k]) :
    cornerInnerAngle v i j k + cornerInnerAngle v j k i + cornerInnerAngle v k i j = Real.pi :=
  cornerInnerAngle_add_eq_pi_of_ne (h.injective.ne (by decide : (1 : Fin 3) ≠ 0))

variable [Fintype V] [DecidableEq V]

/-- Canonical face-corner inner angle assignment on a triangulated surface with Euclidean vertex
positions `v : V → EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def surfaceCornerAngle (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (F : Finset V) (hF : F ∈ T.faces) (i : V)
    (hi : i ∈ F) : ℝ :=
  DiscreteConformal.cornerAngle (cornerInnerAngle v) F (T.face_card F hF) i hi

lemma surfaceCornerAngle_def (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (F : Finset V) (hF : F ∈ T.faces) (i : V)
    (hi : i ∈ F) :
    surfaceCornerAngle T v F hF i hi =
      DiscreteConformal.cornerAngle (cornerInnerAngle v) F (T.face_card F hF) i hi := rfl

/-- On an unordered triple face `{i, j, k}`, `surfaceCornerAngle` at `i` evaluates to
`cornerInnerAngle v i j k`. -/
lemma surfaceCornerAngle_triple (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {F : Finset V} (hF : F ∈ T.faces)
    {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hFeq : F = {i, j, k}) (hi : i ∈ F) :
    surfaceCornerAngle T v F hF i hi = cornerInnerAngle v i j k := by
  subst hFeq
  exact DiscreteConformal.cornerAngle_triple (cornerInnerAngle_comm v) hij hik hjk
    (T.face_card {i, j, k} hF) hi

private lemma exists_other_two_of_mem_face (T : DiscreteConformal.TriangulatedSurface V)
    {F : Finset V} (hF : F ∈ T.faces) {i : V} (hi : i ∈ F) :
    ∃ j k : V, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ F = {i, j, k} := by
  obtain ⟨j, k, hjk, herase⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_erase_of_mem hi, T.face_card F hF])
  have hj_er : j ∈ F.erase i := herase ▸ Finset.mem_insert_self j {k}
  have hk_er : k ∈ F.erase i :=
    herase ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
  refine ⟨j, k, (Finset.ne_of_mem_erase hj_er).symm, (Finset.ne_of_mem_erase hk_er).symm, hjk, ?_⟩
  rw [← Finset.insert_erase hi, herase]

/-- Whenever every face of `T` has affinely independent vertices under `v`, every face corner
angle is strictly positive. -/
theorem surfaceCornerAngle_pos (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3))
    (haff : ∀ a b c : V, ({a, b, c} : Finset V) ∈ T.faces → AffineIndependent ℝ ![v a, v b, v c])
    {F : Finset V} (hF : F ∈ T.faces) {i : V} (hi : i ∈ F) :
    0 < surfaceCornerAngle T v F hF i hi := by
  obtain ⟨j, k, hij, hik, hjk, hFeq⟩ := exists_other_two_of_mem_face T hF hi
  rw [surfaceCornerAngle_triple T v hF hij hik hjk hFeq hi]
  exact cornerInnerAngle_pos_of_affineIndependent (haff i j k (hFeq ▸ hF))

/-- Whenever every face of `T` has affinely independent vertices under `v`, every face corner
angle is strictly less than $\pi$. -/
theorem surfaceCornerAngle_lt_pi (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3))
    (haff : ∀ a b c : V, ({a, b, c} : Finset V) ∈ T.faces → AffineIndependent ℝ ![v a, v b, v c])
    {F : Finset V} (hF : F ∈ T.faces) {i : V} (hi : i ∈ F) :
    surfaceCornerAngle T v F hF i hi < Real.pi := by
  obtain ⟨j, k, hij, hik, hjk, hFeq⟩ := exists_other_two_of_mem_face T hF hi
  rw [surfaceCornerAngle_triple T v hF hij hik hjk hFeq hi]
  exact cornerInnerAngle_lt_pi_of_affineIndependent (haff i j k (hFeq ▸ hF))

/-- Whenever every face of `T` has affinely independent vertices under `v`, the three corner
angles of each face sum to $\pi$. -/
theorem sum_surfaceCornerAngle_eq_pi (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3))
    (haff : ∀ a b c : V, ({a, b, c} : Finset V) ∈ T.faces → AffineIndependent ℝ ![v a, v b, v c])
    {F : Finset V} (hF : F ∈ T.faces) :
    ∑ i ∈ F.attach, surfaceCornerAngle T v F hF i.1 i.2 = Real.pi := by
  obtain ⟨a, b, c, hab, hac, hbc, hFeq⟩ := Finset.card_eq_three.mp (T.face_card F hF)
  let g : V → ℝ := fun x ↦ if hx : x ∈ F then surfaceCornerAngle T v F hF x hx else 0
  have hsum : ∑ i ∈ F.attach, surfaceCornerAngle T v F hF i.1 i.2 = ∑ x ∈ F, g x := by
    rw [← Finset.sum_attach F g]
    exact Finset.sum_congr rfl fun x _ ↦ (dite_eq_left x.2).symm
  have haF : a ∈ F := hFeq ▸ by simp
  have hbF : b ∈ F := hFeq ▸ by simp
  have hcF : c ∈ F := hFeq ▸ by simp
  have ha_eq := surfaceCornerAngle_triple T v hF hab hac hbc hFeq haF
  have hb_eq := surfaceCornerAngle_triple T v hF hbc hab.symm hac.symm
    (by rw [hFeq]; ext x; simp; tauto) hbF
  have hc_eq := surfaceCornerAngle_triple T v hF hac.symm hbc.symm hab
    (by rw [hFeq]; ext x; simp; tauto) hcF
  rw [hsum, hFeq, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  simp only [g, dite_eq_left haF, dite_eq_left hbF, dite_eq_left hcF, ha_eq, hb_eq, hc_eq]
  rw [← add_assoc]
  exact cornerInnerAngle_add_eq_pi_of_affineIndependent (haff a b c (hFeq ▸ hF))

end CornerAngles

/-! ### Discrete Gauss Curvature, Degree Bounds, and Distortion Metrics -/

section GaussCurvatureAndDistortion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The corner inner angle at vertex `i` inside face `F` when `F ∈ T.facesAt i`, and `0`
otherwise. -/
noncomputable def incidentCornerAngle (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (i : V) (F : Finset V) : ℝ :=
  if h : F ∈ T.facesAt i then
    let h' := (T.mem_facesAt_iff i F).mp h
    surfaceCornerAngle T v F h'.1 i h'.2
  else 0

lemma incidentCornerAngle_def (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (i : V) (F : Finset V) :
    incidentCornerAngle T v i F =
      if h : F ∈ T.facesAt i then
        let h' := (T.mem_facesAt_iff i F).mp h
        surfaceCornerAngle T v F h'.1 i h'.2
      else 0 := rfl

@[simp, grind =]
lemma incidentCornerAngle_of_mem (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {i : V} {F : Finset V} (hF : F ∈ T.faces) (hi : i ∈ F) :
    incidentCornerAngle T v i F = surfaceCornerAngle T v F hF i hi := by
  rw [incidentCornerAngle_def, dite_eq_left ((T.mem_facesAt_iff i F).mpr ⟨hF, hi⟩)]

@[simp, grind =]
lemma incidentCornerAngle_of_notMem (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {i : V} {F : Finset V} (h : F ∉ T.facesAt i) :
    incidentCornerAngle T v i F = 0 := by
  rw [incidentCornerAngle_def, dite_eq_right h]

/-- On an incident triple face `{i, j, k} ∈ T.faces`, `incidentCornerAngle` at `i` evaluates to
`cornerInnerAngle v i j k`. -/
lemma incidentCornerAngle_triple (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {F : Finset V} (hF : F ∈ T.faces)
    {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hFeq : F = {i, j, k}) :
    incidentCornerAngle T v i F = cornerInnerAngle v i j k := by
  have hi : i ∈ F := hFeq ▸ by simp
  rw [incidentCornerAngle_of_mem T v hF hi]
  exact surfaceCornerAngle_triple T v hF hij hik hjk hFeq hi

/-- The vertex cone angle of `surfaceCornerAngle T v` equals the sum of `incidentCornerAngle`
over all faces incident to `i`. -/
theorem coneAngle_surfaceCornerAngle_eq_sum_facesAt (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (i : V) :
    T.coneAngle (surfaceCornerAngle T v) i =
      ∑ F ∈ T.facesAt i, incidentCornerAngle T v i F := by
  rw [T.coneAngle_def, T.facesAt_def, Finset.sum_filter,
    ← Finset.sum_attach T.faces (fun F ↦ if i ∈ F then incidentCornerAngle T v i F else 0)]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  by_cases hi : i ∈ F.1
  · rw [dite_eq_left hi, ite_eq_left hi, incidentCornerAngle_of_mem T v F.2 hi]
  · rw [dite_eq_right hi, ite_eq_right hi]

/-- Discrete Gauss curvature at vertex $i$, given by
$\kappa(v_i) = 2\pi - \sum_{F \ni i} \alpha_F(v_i)$. -/
noncomputable def vertexGaussCurvature (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (i : V) : ℝ :=
  T.combinatorialCurvature (surfaceCornerAngle T v) i

lemma vertexGaussCurvature_def (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (i : V) :
    vertexGaussCurvature T v i = T.combinatorialCurvature (surfaceCornerAngle T v) i := rfl

/-- Explicit incident-face-sum formula for discrete Gauss curvature $\kappa(v_i)$. -/
theorem vertexGaussCurvature_eq_two_pi_sub_sum (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (i : V) :
    vertexGaussCurvature T v i =
      2 * Real.pi - ∑ F ∈ T.facesAt i, incidentCornerAngle T v i F := by
  rw [vertexGaussCurvature_def, T.combinatorialCurvature_def,
    coneAngle_surfaceCornerAngle_eq_sum_facesAt]

/-- Discrete Gauss--Bonnet theorem for Euclidean vertex embeddings: when every face of `T` has
affinely independent vertices, total discrete Gauss curvature equals $2\pi \chi(M)$. -/
theorem sum_vertexGaussCurvature_eq_two_pi_eulerChar (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3))
    (haff : ∀ a b c : V, ({a, b, c} : Finset V) ∈ T.faces → AffineIndependent ℝ ![v a, v b, v c]) :
    ∑ i : V, vertexGaussCurvature T v i = 2 * Real.pi * (T.eulerChar : ℝ) := by
  simp only [vertexGaussCurvature_def]
  exact T.sum_combinatorialCurvature_eq_two_pi_eulerChar (surfaceCornerAngle T v)
    (fun _ hf ↦ sum_surfaceCornerAngle_eq_pi T v haff hf)

/-- Genus-$0$ discrete Gauss--Bonnet theorem: for any closed triangulated surface with
$\chi(M) = 2$ and affinely independent faces, total discrete Gauss curvature equals $4\pi$. -/
theorem sum_vertexGaussCurvature_genus_zero (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (heuler : T.eulerChar = 2)
    (haff : ∀ a b c : V, ({a, b, c} : Finset V) ∈ T.faces → AffineIndependent ℝ ![v a, v b, v c]) :
    ∑ i : V, vertexGaussCurvature T v i = 4 * Real.pi := by
  rw [sum_vertexGaussCurvature_eq_two_pi_eulerChar T v haff, heuler]
  push_cast
  ring

/-- Every vertex of a closed triangulated surface has degree at least $2$ in the 1-skeleton. -/
theorem triangulatedSurface_two_le_degree (T : DiscreteConformal.TriangulatedSurface V) (i : V) :
    2 ≤ T.graph.degree i := by
  obtain ⟨F, hF, hi⟩ := T.vertex_in_face i
  obtain ⟨j, k, hij, hik, hjk, hFeq⟩ := exists_other_two_of_mem_face T hF hi
  have hsub : ({j, k} : Finset V) ⊆ T.graph.neighborFinset i := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset, T.graph_adj_iff]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact T.edge_mem_of_face F hF i hi x (hFeq ▸ by simp) hij
    · rw [Finset.mem_singleton] at hx
      exact hx ▸ T.edge_mem_of_face F hF i hi k (hFeq ▸ by simp) hik
  calc
    2 = ({j, k} : Finset V).card := (Finset.card_pair hjk).symm
    _ ≤ (T.graph.neighborFinset i).card := Finset.card_le_card hsub
    _ = T.graph.degree i := rfl

/-- Every vertex of a closed triangulated surface has strictly positive degree in the 1-skeleton. -/
theorem triangulatedSurface_degree_pos (T : DiscreteConformal.TriangulatedSurface V) (i : V) :
    0 < T.graph.degree i :=
  lt_of_lt_of_le (by norm_num) (triangulatedSurface_two_le_degree T i)

/-- Vertex-averaged absolute angle distortion at vertex $i$ between vertex positions `v` and `f`:
$\epsilon_\alpha(v_i) = \frac{1}{|\mathcal{N}(i)|} \sum_{F \in \mathrm{facesAt}(i)}
|\alpha_F(v_i) - \alpha_F(f_i)|$. -/
noncomputable def vertexAvgAngleDistortion (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) (i : V) : ℝ :=
  (1 / (T.graph.degree i : ℝ)) *
    ∑ F ∈ T.facesAt i, |incidentCornerAngle T v i F - incidentCornerAngle T f i F|

lemma vertexAvgAngleDistortion_def (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) (i : V) :
    vertexAvgAngleDistortion T v f i =
      (1 / (T.graph.degree i : ℝ)) *
        ∑ F ∈ T.facesAt i, |incidentCornerAngle T v i F - incidentCornerAngle T f i F| := rfl

/-- Vertex-averaged angle distortion is always non-negative. -/
theorem vertexAvgAngleDistortion_nonneg (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) (i : V) :
    0 ≤ vertexAvgAngleDistortion T v f i := by
  rw [vertexAvgAngleDistortion_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Vertex-averaged angle distortion vanishes at vertex `i` if and only if all corner angles at
`i` agree under `f` and `v`. -/
theorem vertexAvgAngleDistortion_eq_zero_iff (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) (i : V) :
    vertexAvgAngleDistortion T v f i = 0 ↔
      ∀ F ∈ T.facesAt i, incidentCornerAngle T f i F = incidentCornerAngle T v i F := by
  have hdeg : (0 : ℝ) < (T.graph.degree i : ℝ) :=
    Nat.cast_pos.mpr (triangulatedSurface_degree_pos T i)
  have hinv : (1 / (T.graph.degree i : ℝ)) ≠ 0 := by positivity
  rw [vertexAvgAngleDistortion_def, mul_eq_zero, or_iff_right hinv,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  refine forall₂_congr fun F _ ↦ ?_
  rw [abs_eq_zero, sub_eq_zero, eq_comm]

/-- Vertex-averaged angle distortion vanishes at every vertex if and only if all face corner
angles coincide (`surfaceCornerAngle T f = surfaceCornerAngle T v`). -/
theorem forall_vertexAvgAngleDistortion_eq_zero_iff (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) :
    (∀ i : V, vertexAvgAngleDistortion T v f i = 0) ↔
      surfaceCornerAngle T f = surfaceCornerAngle T v := by
  simp_rw [vertexAvgAngleDistortion_eq_zero_iff]
  refine ⟨fun h ↦ funext fun F ↦ funext fun hF ↦ funext fun i ↦ funext fun hi ↦ ?_,
    fun h i F hmem ↦ ?_⟩
  · simpa [incidentCornerAngle_of_mem T f hF hi, incidentCornerAngle_of_mem T v hF hi] using
      h i F ((T.mem_facesAt_iff i F).mpr ⟨hF, hi⟩)
  · rcases (T.mem_facesAt_iff i F).mp hmem with ⟨hF, hi⟩
    rw [incidentCornerAngle_of_mem T f hF hi, incidentCornerAngle_of_mem T v hF hi, h]

/-- Vertex-averaged Beltrami distortion at vertex $i$:
$\overline{|\mu|}(v_i) = \frac{1}{|\mathcal{N}(i)|} \sum_{F \in \mathrm{facesAt}(i)} \|\mu(F)\|$.
-/
noncomputable def vertexAvgBeltramiNorm (T : DiscreteConformal.TriangulatedSurface V)
    (μ : Finset V → ℂ) (i : V) : ℝ :=
  (1 / (T.graph.degree i : ℝ)) * ∑ F ∈ T.facesAt i, ‖μ F‖

lemma vertexAvgBeltramiNorm_def (T : DiscreteConformal.TriangulatedSurface V)
    (μ : Finset V → ℂ) (i : V) :
    vertexAvgBeltramiNorm T μ i =
      (1 / (T.graph.degree i : ℝ)) * ∑ F ∈ T.facesAt i, ‖μ F‖ := rfl

/-- Vertex-averaged Beltrami distortion is always non-negative. -/
theorem vertexAvgBeltramiNorm_nonneg (T : DiscreteConformal.TriangulatedSurface V)
    (μ : Finset V → ℂ) (i : V) : 0 ≤ vertexAvgBeltramiNorm T μ i := by
  rw [vertexAvgBeltramiNorm_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Vertex-averaged Beltrami distortion vanishes at vertex `i` if and only if $\mu$ vanishes on
every triangular face incident to `i`. -/
theorem vertexAvgBeltramiNorm_eq_zero_iff (T : DiscreteConformal.TriangulatedSurface V)
    (μ : Finset V → ℂ) (i : V) :
    vertexAvgBeltramiNorm T μ i = 0 ↔ ∀ F ∈ T.facesAt i, μ F = 0 := by
  have hdeg : (0 : ℝ) < (T.graph.degree i : ℝ) :=
    Nat.cast_pos.mpr (triangulatedSurface_degree_pos T i)
  have hinv : (1 / (T.graph.degree i : ℝ)) ≠ 0 := by positivity
  rw [vertexAvgBeltramiNorm_def, mul_eq_zero, or_iff_right hinv,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)]
  simp_rw [norm_eq_zero]

end GaussCurvatureAndDistortion

/-! ### Floater's Mean Value Coordinate Weights and Laplacian -/

section MVCLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Directed Floater mean value coordinate edge weight
$w_{\mathrm{MV},ij} = \frac{\tan(\alpha_{jk}/2) + \tan(\alpha_{k'j}/2)}{\|v_i - v_j\|}$
when $[v_i, v_j] \in \mathcal{E}(M)$, and `0` otherwise. Here $\alpha_{jk}$ and $\alpha_{k'j}$
are the angles at $v_i$ adjacent to edge $[v_i, v_j]$ in the two incident triangles. -/
noncomputable def mvcWeight (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (i j : V) : ℝ :=
  if s(i, j) ∈ T.edges then
    (∑ k ∈ T.oppositeVerts i j,
      Real.tan (InnerProductGeometry.angle (v j - v i) (v k - v i) / 2)) / ‖v i - v j‖
  else 0

lemma mvcWeight_def (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (i j : V) :
    mvcWeight T v i j =
      if s(i, j) ∈ T.edges then
        (∑ k ∈ T.oppositeVerts i j,
          Real.tan (InnerProductGeometry.angle (v j - v i) (v k - v i) / 2)) / ‖v i - v j‖
      else 0 := rfl

lemma mvcWeight_of_mem_edges (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {i j : V} (he : s(i, j) ∈ T.edges) :
    mvcWeight T v i j =
      (∑ k ∈ T.oppositeVerts i j, Real.tan (cornerInnerAngle v i j k / 2)) / ‖v i - v j‖ := by
  rw [mvcWeight_def, ite_eq_left he]; rfl

@[simp]
lemma mvcWeight_of_notMem_edges (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {i j : V} (he : s(i, j) ∉ T.edges) :
    mvcWeight T v i j = 0 := by
  rw [mvcWeight_def, ite_eq_right he]

lemma mvcWeight_self (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (i : V) : mvcWeight T v i i = 0 :=
  mvcWeight_of_notMem_edges T v (T.not_diag_mem_edges i)

/-- Explicit two-triangle tangent formula for `mvcWeight` when `T.oppositeVerts i j = {k, k'}`
with `k ≠ k'`. -/
theorem mvcWeight_eq_of_oppositeVerts_eq (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {i j k k' : V} (he : s(i, j) ∈ T.edges)
    (hne : k ≠ k') (hopp : T.oppositeVerts i j = {k, k'}) :
    mvcWeight T v i j =
      (Real.tan (cornerInnerAngle v i j k / 2) +
        Real.tan (cornerInnerAngle v i j k' / 2)) / ‖v i - v j‖ := by
  rw [mvcWeight_of_mem_edges T v he, hopp, Finset.sum_pair hne]

/-- Every edge `s(i, j) ∈ T.edges` is shared by two triangular faces `{i, j, k}` and
`{i, j, k'}` with `k ≠ k'`, giving the two-term tangent sum formula for `mvcWeight`. -/
theorem exists_mvcWeight_two_triangles (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {i j : V} (he : s(i, j) ∈ T.edges) :
    ∃ k k' : V, k ≠ k' ∧
      ({i, j, k} : Finset V) ∈ T.faces ∧ ({i, j, k'} : Finset V) ∈ T.faces ∧
      T.oppositeVerts i j = {k, k'} ∧
      mvcWeight T v i j =
        (Real.tan (cornerInnerAngle v i j k / 2) +
          Real.tan (cornerInnerAngle v i j k' / 2)) / ‖v i - v j‖ := by
  obtain ⟨k, k', hkk', hki, hkj, hk'i, hk'j, hfk, hfk', huniq⟩ := T.exists_opposite_vertices he
  have hopp : T.oppositeVerts i j = {k, k'} := by
    ext x
    simp only [T.oppositeVerts_def, Finset.mem_biUnion, T.mem_incidentFaces_iff, Finset.mem_erase,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨F, ⟨hF, hsub⟩, hxj, hxi, hxF⟩
      rcases huniq F hF (hsub i (Sym2.mem_mk_left i j)) (hsub j (Sym2.mem_mk_right i j)) with
        rfl | rfl <;>
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
          rcases hxF with rfl | rfl | rfl <;>
            (first | exact absurd rfl hxi | exact absurd rfl hxj |
              exact Or.inl rfl | exact Or.inr rfl)
    · rintro (rfl | rfl)
      · exact ⟨{i, j, x}, ⟨hfk, fun u hu ↦ by
          rcases Sym2.mem_iff.mp hu with rfl | rfl <;> simp⟩, hkj, hki, by simp⟩
      · exact ⟨{i, j, x}, ⟨hfk', fun u hu ↦ by
          rcases Sym2.mem_iff.mp hu with rfl | rfl <;> simp⟩, hk'j, hk'i, by simp⟩
  exact ⟨k, k', hkk', hfk, hfk', hopp, mvcWeight_eq_of_oppositeVerts_eq T v he hkk' hopp⟩

/-- Whenever every face `{a, b, c} ∈ T.faces` has affinely independent vertices under `v`, every
directed MVC edge weight `mvcWeight T v i j` on an edge `s(i, j) ∈ T.edges` is strictly
positive. -/
theorem mvcWeight_pos (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3))
    (haff : ∀ a b c : V, ({a, b, c} : Finset V) ∈ T.faces → AffineIndependent ℝ ![v a, v b, v c])
    {i j : V} (he : s(i, j) ∈ T.edges) :
    0 < mvcWeight T v i j := by
  obtain ⟨k, k', _, hfk, hfk', _, hformula⟩ := exists_mvcWeight_two_triangles T v he
  have haff1 : AffineIndependent ℝ ![v i, v j, v k] := haff i j k hfk
  have haff2 : AffineIndependent ℝ ![v i, v j, v k'] := haff i j k' hfk'
  have hdist : 0 < ‖v i - v j‖ :=
    norm_sub_pos_iff.mpr (haff1.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  have ht1 : 0 < Real.tan (cornerInnerAngle v i j k / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two
      (div_pos (cornerInnerAngle_pos_of_affineIndependent haff1) zero_lt_two)
      (div_lt_div_of_pos_right (cornerInnerAngle_lt_pi_of_affineIndependent haff1) zero_lt_two)
  have ht2 : 0 < Real.tan (cornerInnerAngle v i j k' / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two
      (div_pos (cornerInnerAngle_pos_of_affineIndependent haff2) zero_lt_two)
      (div_lt_div_of_pos_right (cornerInnerAngle_lt_pi_of_affineIndependent haff2) zero_lt_two)
  rw [hformula]
  exact div_pos (add_pos ht1 ht2) hdist

/-- Floater's mean value coordinate Laplacian matrix $L_{\mathrm{MV}}$ on a triangulated surface
`T` with Euclidean vertex positions `v`: off-diagonal entries are `-mvcWeight T v i j` (which is
`0` for non-edges) and diagonal entries are `∑ k ∈ T.graph.neighborFinset i, mvcWeight T v i k`.
-/
noncomputable def mvcLaplacian (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then ∑ k ∈ T.graph.neighborFinset i, mvcWeight T v i k
    else -mvcWeight T v i j

lemma mvcLaplacian_def (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (i j : V) :
    mvcLaplacian T v i j =
      if i = j then ∑ k ∈ T.graph.neighborFinset i, mvcWeight T v i k
      else -mvcWeight T v i j := rfl

@[simp, grind =]
lemma mvcLaplacian_diag (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (i : V) :
    mvcLaplacian T v i i = ∑ k ∈ T.graph.neighborFinset i, mvcWeight T v i k := by
  rw [mvcLaplacian_def, ite_eq_left rfl]

lemma mvcLaplacian_offDiag (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {i j : V} (hij : i ≠ j) :
    mvcLaplacian T v i j = -mvcWeight T v i j := by
  rw [mvcLaplacian_def, ite_eq_right hij]

lemma mvcLaplacian_of_notMem_edges (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {i j : V} (hij : i ≠ j) (he : s(i, j) ∉ T.edges) :
    mvcLaplacian T v i j = 0 := by
  rw [mvcLaplacian_offDiag T v hij, mvcWeight_of_notMem_edges T v he, neg_zero]

lemma mvcLaplacian_of_mem_edges (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {i j : V} (he : s(i, j) ∈ T.edges) :
    mvcLaplacian T v i j = -mvcWeight T v i j :=
  mvcLaplacian_offDiag T v (T.ne_of_mem_edges he)

private lemma notMem_edges_of_notMem_neighborFinset (T : DiscreteConformal.TriangulatedSurface V)
    {i j : V} (hjn : j ∉ T.graph.neighborFinset i) : s(i, j) ∉ T.edges := by
  rw [← T.graph_adj_iff i j]
  exact fun hadj ↦ hjn ((SimpleGraph.mem_neighborFinset T.graph i j).mpr hadj)

private lemma mem_erase_of_mem_neighborFinset (T : DiscreteConformal.TriangulatedSurface V)
    {i j : V} (hj : j ∈ T.graph.neighborFinset i) : j ∈ Finset.univ.erase i :=
  Finset.mem_erase.mpr
    ⟨((SimpleGraph.mem_neighborFinset T.graph i j).mp hj).ne.symm, Finset.mem_univ j⟩

/-- Edge-difference expansion of `mvcLaplacian T v *ᵥ w`:
$(L_{\mathrm{MV}} w)_i = \sum_{j \in \mathcal{N}(i)} w_{\mathrm{MV}, ij} (w_i - w_j)$. -/
theorem mvcLaplacian_mulVec_apply (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (w : V → ℝ) (i : V) :
    (mvcLaplacian T v *ᵥ w) i =
      ∑ j ∈ T.graph.neighborFinset i, mvcWeight T v i j * (w i - w j) := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag : mvcLaplacian T v i i * w i =
      ∑ j ∈ T.graph.neighborFinset i, mvcWeight T v i j * w i := by
    rw [mvcLaplacian_diag, Finset.sum_mul]
  have hoff : ∑ j ∈ Finset.univ.erase i, mvcLaplacian T v i j * w j =
      ∑ j ∈ T.graph.neighborFinset i, -(mvcWeight T v i j * w j) := by
    trans ∑ j ∈ Finset.univ.erase i, -(mvcWeight T v i j * w j)
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [mvcLaplacian_offDiag T v (Finset.mem_erase.mp hj).1.symm, neg_mul]
    · refine (Finset.sum_subset (fun _ hj ↦ mem_erase_of_mem_neighborFinset T hj)
        fun j _ hjn ↦ ?_).symm
      rw [mvcWeight_of_notMem_edges T v (notMem_edges_of_notMem_neighborFinset T hjn),
        zero_mul, neg_zero]
  rw [hdiag, hoff, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Every row of `mvcLaplacian T v` sums to zero: `mvcLaplacian T v *ᵥ 1 = 0`. -/
@[simp]
theorem mvcLaplacian_mulVec_one (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) : mvcLaplacian T v *ᵥ 1 = 0 := by
  ext i; simp [mvcLaplacian_mulVec_apply]

/-- Constant vectors lie in the right kernel of `mvcLaplacian T v`. -/
theorem mvcLaplacian_mulVec_const (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (c : ℝ) : mvcLaplacian T v *ᵥ (fun _ ↦ c) = 0 := by
  ext i; simp [mvcLaplacian_mulVec_apply]

/-- The full MVC Laplacian matrix is singular (`det = 0`), since `1 ≠ 0` lies in its kernel. -/
theorem mvcLaplacian_det_eq_zero (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) : (mvcLaplacian T v).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  obtain ⟨v₀⟩ := T.nonempty
  exact ⟨1, fun h ↦ one_ne_zero (congrFun h v₀), mvcLaplacian_mulVec_one T v⟩

/-- In any real module `E`, `(L_{MV} h)_i = 0` holds if and only if the weighted sum of neighbor
values equals `(∑_{j ∈ N(i)} w_{MV,ij}) • h_i`. -/
theorem mvcLaplacian_smul_eq_zero_iff_barycentric (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : V → E) (i : V) :
    (∑ j : V, mvcLaplacian T v i j • h j = 0) ↔
      (∑ j ∈ T.graph.neighborFinset i, mvcWeight T v i j) • h i =
        ∑ j ∈ T.graph.neighborFinset i, mvcWeight T v i j • h j := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), mvcLaplacian_diag]
  have hoff : ∑ j ∈ Finset.univ.erase i, mvcLaplacian T v i j • h j =
      -(∑ j ∈ T.graph.neighborFinset i, mvcWeight T v i j • h j) := by
    rw [← Finset.sum_neg_distrib]
    trans ∑ j ∈ Finset.univ.erase i, -(mvcWeight T v i j • h j)
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [mvcLaplacian_offDiag T v (Finset.mem_erase.mp hj).1.symm, neg_smul]
    · refine (Finset.sum_subset (fun _ hj ↦ mem_erase_of_mem_neighborFinset T hj)
        fun j _ hjn ↦ ?_).symm
      rw [mvcWeight_of_notMem_edges T v (notMem_edges_of_notMem_neighborFinset T hjn),
        zero_smul, neg_zero]
  rw [hoff, add_neg_eq_zero]

/-- Under positive MVC edge weights, every diagonal entry of `mvcLaplacian T v` is strictly
positive. -/
theorem mvcLaplacian_diag_pos (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3))
    (hpos : ∀ i j : V, s(i, j) ∈ T.edges → 0 < mvcWeight T v i j) (i : V) :
    0 < mvcLaplacian T v i i := by
  rw [mvcLaplacian_diag]
  have hne : (T.graph.neighborFinset i).Nonempty := by
    rw [← Finset.card_pos]
    exact triangulatedSurface_degree_pos T i
  exact Finset.sum_pos (fun j hj ↦ hpos i j
    ((T.graph_adj_iff i j).mp ((SimpleGraph.mem_neighborFinset T.graph i j).mp hj))) hne

/-- Under positive MVC edge weights, `(L_{MV} h)_i = 0` expresses `h i` as a strict convex
combination of its neighbor values `h j` ($j \in \mathcal{N}(i)$). -/
theorem mvcLaplacian_smul_eq_zero_iff_convexCombination
    (T : DiscreteConformal.TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    (hpos : ∀ i j : V, s(i, j) ∈ T.edges → 0 < mvcWeight T v i j)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (h : V → E) (i : V) :
    (∑ j : V, mvcLaplacian T v i j • h j = 0) ↔
      h i = ∑ j ∈ T.graph.neighborFinset i,
        (mvcWeight T v i j / mvcLaplacian T v i i) • h j := by
  have hd : 0 < mvcLaplacian T v i i := mvcLaplacian_diag_pos T v hpos i
  rw [mvcLaplacian_smul_eq_zero_iff_barycentric, ← mvcLaplacian_diag]
  constructor
  · intro heq
    calc
      h i = (mvcLaplacian T v i i)⁻¹ • (mvcLaplacian T v i i • h i) := by
            rw [smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
      _ = (mvcLaplacian T v i i)⁻¹ • ∑ j ∈ T.graph.neighborFinset i, mvcWeight T v i j • h j := by
            rw [heq]
      _ = ∑ j ∈ T.graph.neighborFinset i, (mvcWeight T v i j / mvcLaplacian T v i i) • h j := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [smul_smul, div_eq_inv_mul]
  · intro heq
    conv_lhs => rw [heq]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, mul_div_cancel₀ _ hd.ne']

/-- The normalized MVC weights around vertex `i` sum to `1` under positive weights. -/
theorem sum_mvcWeight_div_diag (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3))
    (hpos : ∀ i j : V, s(i, j) ∈ T.edges → 0 < mvcWeight T v i j) (i : V) :
    ∑ j ∈ T.graph.neighborFinset i, mvcWeight T v i j / mvcLaplacian T v i i = 1 := by
  have hd : mvcLaplacian T v i i ≠ 0 := (mvcLaplacian_diag_pos T v hpos i).ne'
  rw [← Finset.sum_div, ← mvcLaplacian_diag, div_self hd]

end MVCLaplacian

/-! ### Explicit Asymmetry Witness on the Tetrahedron -/

section AsymmetryWitness

/-- Non-degenerate asymmetric tetrahedron vertex embedding in $\mathbb{R}^3$ with vertices
$(0,0,0), (1,0,0), (0,1,0), (0,0,2)$. -/
noncomputable def asymmetricTetrahedronEmbed : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0],
    WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 2]]

lemma asymmetricTetrahedronEmbed_def :
    asymmetricTetrahedronEmbed =
      ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0],
        WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 2]] := rfl

/-- The four vertices of `asymmetricTetrahedronEmbed` are affinely independent in $\mathbb{R}^3$.
-/
theorem affineIndependent_asymmetricTetrahedronEmbed :
    AffineIndependent ℝ asymmetricTetrahedronEmbed := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset {x : Fin 4 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
    ext ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
  change ∑ x ∈ (Finset.univ : Finset {x : Fin 4 // x ≠ 0}),
    g x • (asymmetricTetrahedronEmbed x -ᵥ asymmetricTetrahedronEmbed 0) = 0 at hg
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hg
  have hc0 : g ⟨1, by decide⟩ = 0 := by
    have h := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hg
    simpa [asymmetricTetrahedronEmbed_def, vsub_eq_sub] using h
  have hc1 : g ⟨2, by decide⟩ = 0 := by
    have h := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) hg
    simpa [asymmetricTetrahedronEmbed_def, vsub_eq_sub] using h
  have hc2 : 2 * g ⟨3, by decide⟩ = 0 := by
    have h := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) hg
    simpa [asymmetricTetrahedronEmbed_def, vsub_eq_sub, mul_comm] using h
  rcases i with ⟨x, hx⟩
  fin_cases x
  · exact (hx rfl).elim
  · exact hc0
  · exact hc1
  · change g ⟨3, by decide⟩ = 0; linarith

/-- Every face of `DiscreteConformal.tetrahedronSurface` under `asymmetricTetrahedronEmbed` is
affinely independent. -/
theorem asymmetricTetrahedronEmbed_faces_affineIndependent :
    ∀ a b c : Fin 4, ({a, b, c} : Finset (Fin 4)) ∈ DiscreteConformal.tetrahedronSurface.faces →
      AffineIndependent ℝ
        ![asymmetricTetrahedronEmbed a, asymmetricTetrahedronEmbed b,
          asymmetricTetrahedronEmbed c] := by
  intro a b c hface
  have hcard := DiscreteConformal.tetrahedronSurface.face_card {a, b, c} hface
  have hle : ∀ x y : Fin 4, ({x, y} : Finset (Fin 4)).card < 3 :=
    fun x y ↦ Nat.lt_succ_of_le (Finset.card_le_two (a := x) (b := y))
  have hne : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;> subst h
    · have : ({a, a, c} : Finset (Fin 4)) = {a, c} := by ext x; simp
      rw [this] at hcard; exact (hle a c).ne hcard
    · have : ({a, b, a} : Finset (Fin 4)) = {a, b} := by ext x; simp; tauto
      rw [this] at hcard; exact (hle a b).ne hcard
    · have : ({a, b, b} : Finset (Fin 4)) = {a, b} := by ext x; simp
      rw [this] at hcard; exact (hle a b).ne hcard
  let f : Fin 3 ↪ Fin 4 :=
    { toFun := ![a, b, c]
      inj' := fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all }
  have hcomp :
      ![asymmetricTetrahedronEmbed a, asymmetricTetrahedronEmbed b,
          asymmetricTetrahedronEmbed c] = asymmetricTetrahedronEmbed ∘ f := by
    ext k; fin_cases k <;> rfl
  rw [hcomp]
  exact affineIndependent_asymmetricTetrahedronEmbed.comp_embedding f

private lemma oppositeVerts_tetrahedron_zero_one :
    DiscreteConformal.tetrahedronSurface.oppositeVerts 0 1 = {2, 3} := by
  rw [DiscreteConformal.TriangulatedSurface.oppositeVerts_def]
  ext x
  simp only [Finset.mem_biUnion, DiscreteConformal.TriangulatedSurface.mem_incidentFaces_iff,
    Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  have hfaces : DiscreteConformal.tetrahedronSurface.faces =
      {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := rfl
  rw [hfaces]
  fin_cases x <;> decide

private lemma norm_sub_asymmetricTetrahedron_zero_one :
    ‖asymmetricTetrahedronEmbed 0 - asymmetricTetrahedronEmbed 1‖ = 1 := by
  have hsq : ‖asymmetricTetrahedronEmbed 0 - asymmetricTetrahedronEmbed 1‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [asymmetricTetrahedronEmbed_def]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma tan_half_angle_lt_one_of_inner_pos {x y : EuclideanSpace ℝ (Fin 3)}
    (hxy : 0 < ⟪x, y⟫) : Real.tan (InnerProductGeometry.angle x y / 2) < 1 := by
  have hlt : InnerProductGeometry.angle x y < Real.pi / 2 := by
    by_contra hge
    push Not at hge
    linarith [InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mpr hge]
  have hmono := Real.strictMonoOn_tan
    ⟨by linarith [Real.pi_pos, InnerProductGeometry.angle_nonneg x y],
      by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (show InnerProductGeometry.angle x y / 2 < Real.pi / 4 by linarith)
  simpa [Real.tan_pi_div_four] using hmono

/-- Asymmetry of Floater's MVC Laplacian: on `DiscreteConformal.tetrahedronSurface` with
`asymmetricTetrahedronEmbed`, `[L_{MV}]_{0, 1} = -2` whereas `[L_{MV}]_{1, 0} > -2`, so
`L_{MV}` is not symmetric. -/
theorem mvcLaplacian_asymmetricTetrahedronEmbed_not_isSymm :
    ¬ (mvcLaplacian DiscreteConformal.tetrahedronSurface asymmetricTetrahedronEmbed).IsSymm := by
  set T := DiscreteConformal.tetrahedronSurface
  set v := asymmetricTetrahedronEmbed
  have hw01 : mvcWeight T v 0 1 = 2 := by
    rw [mvcWeight_eq_of_oppositeVerts_eq T v (by decide) (by decide)
      oppositeVerts_tetrahedron_zero_one, norm_sub_asymmetricTetrahedron_zero_one, div_one]
    have ha12 : cornerInnerAngle v 0 1 2 = Real.pi / 2 := by
      rw [cornerInnerAngle_def, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [v, asymmetricTetrahedronEmbed_def]
    have ha13 : cornerInnerAngle v 0 1 3 = Real.pi / 2 := by
      rw [cornerInnerAngle_def, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [v, asymmetricTetrahedronEmbed_def]
    rw [ha12, ha13]
    norm_num [show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]
  have hw10 : mvcWeight T v 1 0 < 2 := by
    have hopp10 : T.oppositeVerts 1 0 = {2, 3} := by
      rw [T.oppositeVerts_symm]; exact oppositeVerts_tetrahedron_zero_one
    rw [mvcWeight_eq_of_oppositeVerts_eq T v (by decide) (by decide) hopp10,
      show ‖v 1 - v 0‖ = 1 by rw [norm_sub_rev]; exact norm_sub_asymmetricTetrahedron_zero_one,
      div_one]
    have hin2 : 0 < ⟪v 0 - v 1, v 2 - v 1⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [v, asymmetricTetrahedronEmbed_def]
    have hin3 : 0 < ⟪v 0 - v 1, v 3 - v 1⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [v, asymmetricTetrahedronEmbed_def]
    have ht2 := tan_half_angle_lt_one_of_inner_pos hin2
    have ht3 := tan_half_angle_lt_one_of_inner_pos hin3
    change Real.tan (InnerProductGeometry.angle (v 0 - v 1) (v 2 - v 1) / 2) +
      Real.tan (InnerProductGeometry.angle (v 0 - v 1) (v 3 - v 1) / 2) < 2
    linarith
  intro hsymm
  have h01 := congrFun (congrFun hsymm 0) 1
  rw [Matrix.transpose_apply, mvcLaplacian_offDiag T v (by decide),
    mvcLaplacian_offDiag T v (by decide)] at h01
  linarith

end AsymmetryWitness

/-! ### Grounded Linear System, Maximum Principle, and Stereographic Lift -/

section GroundedLinearSystem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The interior-interior principal block `[L_{MV}]_{II}` obtained by restricting `mvcLaplacian T v`
to vertices in `I`. -/
noncomputable def mvcSubmatrixII (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (I : Finset V) :
    Matrix {i : V // i ∈ I} {j : V // j ∈ I} ℝ :=
  (mvcLaplacian T v).submatrix Subtype.val Subtype.val

lemma mvcSubmatrixII_def (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (I : Finset V) :
    mvcSubmatrixII T v I = (mvcLaplacian T v).submatrix Subtype.val Subtype.val := rfl

@[simp, grind =]
lemma mvcSubmatrixII_apply (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (I : Finset V) (i j : {x : V // x ∈ I}) :
    mvcSubmatrixII T v I i j = mvcLaplacian T v i.1 j.1 := rfl

/-- The interior-boundary coupling block `[L_{MV}]_{IO}` obtained by restricting rows to `I` and
columns to the complement `O = Finset.univ \ I`. -/
noncomputable def mvcSubmatrixIO (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (I : Finset V) :
    Matrix {i : V // i ∈ I} {j : V // j ∈ Finset.univ \ I} ℝ :=
  (mvcLaplacian T v).submatrix Subtype.val Subtype.val

lemma mvcSubmatrixIO_def (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (I : Finset V) :
    mvcSubmatrixIO T v I = (mvcLaplacian T v).submatrix Subtype.val Subtype.val := rfl

@[simp, grind =]
lemma mvcSubmatrixIO_apply (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (I : Finset V)
    (i : {x : V // x ∈ I}) (j : {x : V // x ∈ Finset.univ \ I}) :
    mvcSubmatrixIO T v I i j = mvcLaplacian T v i.1 j.1 := rfl

omit [Fintype V] [DecidableEq V] in
private lemma exists_adj_across_cut {G : SimpleGraph V} (S : Finset V)
    {u v : V} (hu : u ∈ S) (hv : v ∉ S) (p : G.Walk u v) :
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b _ hadj _ ih =>
    by_cases hb : b ∈ S
    · exact ih hb hv
    · exact ⟨a, hu, b, hb, hadj⟩

/-- Discrete maximum principle for `mvcLaplacian T v`: if all edge weights are strictly positive,
`O = Finset.univ \ I` is nonempty, and `(L_{MV} w)_i ≤ 0` for every `i ∈ I`, then `w` attains its
global maximum on `O`. -/
theorem mvcLaplacian_max_le_boundary_sup (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3))
    (hpos : ∀ i j : V, s(i, j) ∈ T.edges → 0 < mvcWeight T v i j)
    {I : Finset V} (hO : (Finset.univ \ I).Nonempty)
    {w : V → ℝ} (hsub : ∀ i ∈ I, (mvcLaplacian T v *ᵥ w) i ≤ 0) (i : V) :
    w i ≤ (Finset.univ \ I).sup' hO w := by
  let B := (Finset.univ \ I).sup' hO w
  let M := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr T.nonempty) w
  suffices hMB : M ≤ B from le_trans (Finset.le_sup' w (Finset.mem_univ i)) hMB
  by_contra hlt
  push Not at hlt
  let S : Finset V := Finset.univ.filter (fun x ↦ w x = M)
  obtain ⟨u, _, huM⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr T.nonempty) w
  obtain ⟨o, hoO⟩ := hO
  have hoS : o ∉ S := fun hmem ↦ by
    have : w o = M := (Finset.mem_filter.mp hmem).2
    linarith [Finset.le_sup' w hoO]
  obtain ⟨p⟩ := T.connected u o
  obtain ⟨a, haS, b, hbS, hadj⟩ := exists_adj_across_cut S
    (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huM.symm⟩) hoS p
  have haM : w a = M := (Finset.mem_filter.mp haS).2
  have haI : a ∈ I := by
    by_contra ha_notI
    linarith [Finset.le_sup' w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha_notI⟩)]
  have hb_lt : w b < M := lt_of_le_of_ne (Finset.le_sup' w (Finset.mem_univ b))
    (fun heq ↦ hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ b, heq⟩))
  have hmul : 0 < (mvcLaplacian T v *ᵥ w) a := by
    rw [mvcLaplacian_mulVec_apply]
    refine Finset.sum_pos' (fun k hk ↦ ?_)
      ⟨b, (SimpleGraph.mem_neighborFinset T.graph a b).mpr hadj, ?_⟩
    · have hwk := hpos a k
        ((T.graph_adj_iff a k).mp ((SimpleGraph.mem_neighborFinset T.graph a k).mp hk))
      exact mul_nonneg hwk.le (sub_nonneg.mpr (haM.symm ▸ Finset.le_sup' w (Finset.mem_univ k)))
    · exact mul_pos (hpos a b ((T.graph_adj_iff a b).mp hadj)) (sub_pos.mpr (haM.symm ▸ hb_lt))
  linarith [hsub a haI]

/-- Discrete minimum principle for `mvcLaplacian T v`: if all edge weights are strictly positive,
`O = Finset.univ \ I` is nonempty, and `0 ≤ (L_{MV} w)_i` for every `i ∈ I`, then `w` attains its
global minimum on `O`. -/
theorem mvcLaplacian_boundary_inf_le_min (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3))
    (hpos : ∀ i j : V, s(i, j) ∈ T.edges → 0 < mvcWeight T v i j)
    {I : Finset V} (hO : (Finset.univ \ I).Nonempty)
    {w : V → ℝ} (hsup : ∀ i ∈ I, 0 ≤ (mvcLaplacian T v *ᵥ w) i) (i : V) :
    (Finset.univ \ I).inf' hO w ≤ w i := by
  have hmax := mvcLaplacian_max_le_boundary_sup T v hpos hO (w := -w) (fun j hj ↦ by
    rw [Matrix.mulVec_neg, Pi.neg_apply]; linarith [hsup j hj]) i
  have hinf_eq : (Finset.univ \ I).inf' hO w = -((Finset.univ \ I).sup' hO (-w)) := by
    apply le_antisymm
    · rw [le_neg, Finset.sup'_le_iff]; exact fun j hj ↦ neg_le_neg (Finset.inf'_le w hj)
    · rw [Finset.le_inf'_iff]; exact fun j hj ↦ neg_le.mp (Finset.le_sup' (-w) hj)
  have hmax' : -w i ≤ (Finset.univ \ I).sup' hO (-w) := hmax
  rw [hinf_eq]; linarith

/-- Trivial kernel of the grounded submatrix `[L_{MV}]_{II}`: under positive MVC weights and
nonempty boundary `Finset.univ \ I`, `mvcSubmatrixII T v I *ᵥ u = 0` implies `u = 0`. -/
theorem mvcSubmatrixII_mulVec_eq_zero_imp (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3))
    (hpos : ∀ i j : V, s(i, j) ∈ T.edges → 0 < mvcWeight T v i j)
    {I : Finset V} (hO : (Finset.univ \ I).Nonempty)
    {u : {i : V // i ∈ I} → ℝ} (hu : mvcSubmatrixII T v I *ᵥ u = 0) : u = 0 := by
  let w : V → ℝ := fun x ↦ if hx : x ∈ I then u ⟨x, hx⟩ else 0
  have hzero : ∀ i ∈ I, (mvcLaplacian T v *ᵥ w) i = 0 := by
    intro i hi
    have h1 : (mvcLaplacian T v *ᵥ w) i = (mvcSubmatrixII T v I *ᵥ u) ⟨i, hi⟩ := by
      simp only [Matrix.mulVec, dotProduct, mvcSubmatrixII_apply]
      rw [← Finset.sum_subset (Finset.subset_univ I) (fun x _ hxI ↦ by simp [w, dite_eq_right hxI]),
        ← Finset.sum_coe_sort I (fun x ↦ mvcLaplacian T v i x * w x)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [w, dite_eq_left j.2]
    exact h1.trans (by simpa using congrFun hu ⟨i, hi⟩)
  have hmax := mvcLaplacian_max_le_boundary_sup T v hpos hO (fun i hi ↦ (hzero i hi).le)
  have hmin := mvcLaplacian_boundary_inf_le_min T v hpos hO (fun i hi ↦ (hzero i hi).ge)
  have hwO : ∀ j ∈ Finset.univ \ I, w j = 0 :=
    fun j hj ↦ dite_eq_right (Finset.mem_sdiff.mp hj).2
  have hsup0 : (Finset.univ \ I).sup' hO w = 0 := le_antisymm
    (Finset.sup'_le hO w fun j hj ↦ (hwO j hj).le)
    (let ⟨j, hj⟩ := hO; hwO j hj ▸ Finset.le_sup' w hj)
  have hinf0 : (Finset.univ \ I).inf' hO w = 0 := le_antisymm
    (let ⟨j, hj⟩ := hO; hwO j hj ▸ Finset.inf'_le w hj)
    (Finset.le_inf' hO w fun j hj ↦ (hwO j hj).ge)
  ext ⟨i, hi⟩
  have hwi : w i = 0 := le_antisymm (hsup0 ▸ hmax i) (hinf0 ▸ hmin i)
  simpa [w, dite_eq_left hi] using hwi

/-- Non-singularity of `[L_{MV}]_{II}`: its determinant is nonzero when MVC weights are positive
and `Finset.univ \ I` is nonempty. -/
theorem mvcSubmatrixII_det_ne_zero (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3))
    (hpos : ∀ i j : V, s(i, j) ∈ T.edges → 0 < mvcWeight T v i j)
    {I : Finset V} (hO : (Finset.univ \ I).Nonempty) :
    (mvcSubmatrixII T v I).det ≠ 0 := by
  intro hdet
  obtain ⟨u, hune, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hune (mvcSubmatrixII_mulVec_eq_zero_imp T v hpos hO hu)

/-- The determinant of `[L_{MV}]_{II}` is a unit in $\mathbb{R}$. -/
theorem isUnit_mvcSubmatrixII_det (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3))
    (hpos : ∀ i j : V, s(i, j) ∈ T.edges → 0 < mvcWeight T v i j)
    {I : Finset V} (hO : (Finset.univ \ I).Nonempty) :
    IsUnit (mvcSubmatrixII T v I).det :=
  (mvcSubmatrixII_det_ne_zero T v hpos hO).isUnit

/-- Invertibility of the grounded MVC submatrix `[L_{MV}]_{II}` as a matrix. -/
theorem isUnit_mvcSubmatrixII (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3))
    (hpos : ∀ i j : V, s(i, j) ∈ T.edges → 0 < mvcWeight T v i j)
    {I : Finset V} (hO : (Finset.univ \ I).Nonempty) :
    IsUnit (mvcSubmatrixII T v I) :=
  (Matrix.isUnit_iff_isUnit_det (mvcSubmatrixII T v I)).mpr
    (isUnit_mvcSubmatrixII_det T v hpos hO)

private lemma matrix_mul_smul_id {α E : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup E] [Module ℝ E] {B C : Matrix α α ℝ} (hBC : B * C = 1) (x : α → E) :
    (fun i ↦ ∑ j : α, B i j • ∑ k : α, C j k • x k) = x := by
  ext i
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hid : ∀ k : α, (∑ j : α, (B i j * C j k) • x k) = (if i = k then x k else 0) := fun k ↦ by
    rw [← Finset.sum_smul, ← Matrix.mul_apply, hBC, Matrix.one_apply]
    split_ifs <;> simp
  simp_rw [hid, Finset.sum_ite_eq]
  simp

/-- Unique solvability of the grounded MVC linear system `[L_{MV}]_{II} u_I = -[L_{MV}]_{IO} u_O`
for real boundary data. -/
theorem mvcLinearSystem_existsUnique_real (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3))
    (hpos : ∀ i j : V, s(i, j) ∈ T.edges → 0 < mvcWeight T v i j)
    {I : Finset V} (hO : (Finset.univ \ I).Nonempty)
    (u_O : {j : V // j ∈ Finset.univ \ I} → ℝ) :
    ∃! u_I : {i : V // i ∈ I} → ℝ,
      mvcSubmatrixII T v I *ᵥ u_I = -(mvcSubmatrixIO T v I *ᵥ u_O) := by
  have hdet := isUnit_mvcSubmatrixII_det T v hpos hO
  refine ⟨(mvcSubmatrixII T v I)⁻¹ *ᵥ (-(mvcSubmatrixIO T v I *ᵥ u_O)), ?_, fun u hu ↦ ?_⟩
  · dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · rw [← Matrix.one_mulVec u, ← Matrix.nonsing_inv_mul _ hdet, ← Matrix.mulVec_mulVec, hu]

/-- Unique solvability of the grounded MVC linear system `[L_{MV}]_{II} h_I = -[L_{MV}]_{IO} h_O`
for boundary data valued in any real module `E` (such as $\mathbb{C}$ or $\mathbb{R}^2$). -/
theorem mvcLinearSystem_existsUnique_module (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3))
    (hpos : ∀ i j : V, s(i, j) ∈ T.edges → 0 < mvcWeight T v i j)
    {I : Finset V} (hO : (Finset.univ \ I).Nonempty)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h_O : {j : V // j ∈ Finset.univ \ I} → E) :
    ∃! h_I : {i : V // i ∈ I} → E,
      ∀ i : {i : V // i ∈ I},
        ∑ j : {j : V // j ∈ I}, mvcSubmatrixII T v I i j • h_I j =
          -(∑ j : {j : V // j ∈ Finset.univ \ I}, mvcSubmatrixIO T v I i j • h_O j) := by
  have hdet := isUnit_mvcSubmatrixII_det T v hpos hO
  let rhs : {i : V // i ∈ I} → E :=
    fun i ↦ -(∑ j : {j : V // j ∈ Finset.univ \ I}, mvcSubmatrixIO T v I i j • h_O j)
  refine ⟨fun i ↦ ∑ k : {k : V // k ∈ I}, (mvcSubmatrixII T v I)⁻¹ i k • rhs k, ?_, ?_⟩
  · exact fun i ↦ congrFun (matrix_mul_smul_id (Matrix.mul_nonsing_inv _ hdet) rhs) i
  · intro h_I hh
    calc
      h_I = fun i ↦ ∑ k : {k : V // k ∈ I}, (mvcSubmatrixII T v I)⁻¹ i k •
            ∑ j : {j : V // j ∈ I}, mvcSubmatrixII T v I k j • h_I j :=
          (matrix_mul_smul_id (Matrix.nonsing_inv_mul _ hdet) h_I).symm
      _ = fun i ↦ ∑ k : {k : V // k ∈ I}, (mvcSubmatrixII T v I)⁻¹ i k • rhs k := by
          simp_rw [hh]; rfl

/-- Unique solvability of the grounded complex MVC linear system
`[L_{MV}]_{II} h_I = -[L_{MV}]_{IO} h_O` for boundary data `h_O : {j // j ∈ O} → ℂ`. -/
theorem mvcLinearSystem_existsUnique_complex (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3))
    (hpos : ∀ i j : V, s(i, j) ∈ T.edges → 0 < mvcWeight T v i j)
    {I : Finset V} (hO : (Finset.univ \ I).Nonempty)
    (h_O : {j : V // j ∈ Finset.univ \ I} → ℂ) :
    ∃! h_I : {i : V // i ∈ I} → ℂ,
      (mvcSubmatrixII T v I).map Complex.ofRealHom *ᵥ h_I =
        -((mvcSubmatrixIO T v I).map Complex.ofRealHom *ᵥ h_O) := by
  have hiff : ∀ h_I : {i : V // i ∈ I} → ℂ,
      ((mvcSubmatrixII T v I).map Complex.ofRealHom *ᵥ h_I =
          -((mvcSubmatrixIO T v I).map Complex.ofRealHom *ᵥ h_O)) ↔
        (∀ i : {i : V // i ∈ I},
          ∑ j : {j : V // j ∈ I}, mvcSubmatrixII T v I i j • h_I j =
            -(∑ j : {j : V // j ∈ Finset.univ \ I}, mvcSubmatrixIO T v I i j • h_O j)) := by
    intro h_I
    rw [funext_iff]
    exact forall_congr' fun i ↦ by simp [Matrix.mulVec, dotProduct, Complex.real_smul]
  obtain ⟨h_I, hh, huniq⟩ := mvcLinearSystem_existsUnique_module T v hpos hO h_O
  exact ⟨h_I, (hiff h_I).mpr hh, fun g hg ↦ huniq g ((hiff g).mp hg)⟩

/-- End-to-end unique solvability of `[L_{MV}]_{II} h_I = -[L_{MV}]_{IO} h_O` when every face of
`T` has affinely independent vertices under `v` and `Finset.univ \ I` is nonempty. -/
theorem mvcLinearSystem_existsUnique_of_affineIndependent
    (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3))
    (haff : ∀ a b c : V, ({a, b, c} : Finset V) ∈ T.faces → AffineIndependent ℝ ![v a, v b, v c])
    {I : Finset V} (hO : (Finset.univ \ I).Nonempty)
    (h_O : {j : V // j ∈ Finset.univ \ I} → ℂ) :
    ∃! h_I : {i : V // i ∈ I} → ℂ,
      (mvcSubmatrixII T v I).map Complex.ofRealHom *ᵥ h_I =
        -((mvcSubmatrixIO T v I).map Complex.ofRealHom *ᵥ h_O) :=
  mvcLinearSystem_existsUnique_complex T v (fun _ _ he ↦ mvcWeight_pos T v haff he) hO h_O

/-- The harmonic extension of boundary data `h_O : {j // j ∈ Finset.univ \ I} → E` to all
vertices `V` obtained by solving `[L_{MV}]_{II} h_I = -[L_{MV}]_{IO} h_O` via `(mvcSubmatrixII)⁻¹`.
-/
noncomputable def mvcHarmonicExtension (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (I : Finset V) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h_O : {j : V // j ∈ Finset.univ \ I} → E) (i : V) : E :=
  if hi : i ∈ I then
    ∑ k : {k : V // k ∈ I}, (mvcSubmatrixII T v I)⁻¹ ⟨i, hi⟩ k •
      (-(∑ j : {j : V // j ∈ Finset.univ \ I}, mvcSubmatrixIO T v I k j • h_O j))
  else
    h_O ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩

lemma mvcHarmonicExtension_def (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (I : Finset V) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h_O : {j : V // j ∈ Finset.univ \ I} → E) (i : V) :
    mvcHarmonicExtension T v I h_O i =
      if hi : i ∈ I then
        ∑ k : {k : V // k ∈ I}, (mvcSubmatrixII T v I)⁻¹ ⟨i, hi⟩ k •
          (-(∑ j : {j : V // j ∈ Finset.univ \ I}, mvcSubmatrixIO T v I k j • h_O j))
      else
        h_O ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩ := rfl

@[simp]
lemma mvcHarmonicExtension_of_notMem (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (I : Finset V) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h_O : {j : V // j ∈ Finset.univ \ I} → E) {i : V} (hi : i ∉ I) :
    mvcHarmonicExtension T v I h_O i =
      h_O ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩ := by
  rw [mvcHarmonicExtension_def, dite_eq_right hi]

/-- The harmonic extension `mvcHarmonicExtension` satisfies `(L_{MV} h)_i = 0` at every interior
vertex `i ∈ I`. -/
theorem mvcHarmonicExtension_laplacian_eq_zero (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3))
    (hpos : ∀ i j : V, s(i, j) ∈ T.edges → 0 < mvcWeight T v i j)
    {I : Finset V} (hO : (Finset.univ \ I).Nonempty)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h_O : {j : V // j ∈ Finset.univ \ I} → E) {i : V} (hi : i ∈ I) :
    ∑ j : V, mvcLaplacian T v i j • mvcHarmonicExtension T v I h_O j = 0 := by
  have hsplit : (∑ j : V, mvcLaplacian T v i j • mvcHarmonicExtension T v I h_O j) =
      (∑ j ∈ I, mvcLaplacian T v i j • mvcHarmonicExtension T v I h_O j) +
        (∑ j ∈ Finset.univ \ I, mvcLaplacian T v i j • mvcHarmonicExtension T v I h_O j) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ I), add_comm]
  have hII : (∑ j ∈ I, mvcLaplacian T v i j • mvcHarmonicExtension T v I h_O j) =
      ∑ j : {j : V // j ∈ I},
        mvcSubmatrixII T v I ⟨i, hi⟩ j • mvcHarmonicExtension T v I h_O j.1 := by
    rw [← Finset.sum_coe_sort I (fun j ↦ mvcLaplacian T v i j • mvcHarmonicExtension T v I h_O j)]
    rfl
  have hIO : (∑ j ∈ Finset.univ \ I, mvcLaplacian T v i j • mvcHarmonicExtension T v I h_O j) =
      ∑ j : {j : V // j ∈ Finset.univ \ I}, mvcSubmatrixIO T v I ⟨i, hi⟩ j • h_O j := by
    rw [← Finset.sum_coe_sort (Finset.univ \ I)
      (fun j ↦ mvcLaplacian T v i j • mvcHarmonicExtension T v I h_O j)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [mvcHarmonicExtension_of_notMem T v I h_O (Finset.mem_sdiff.mp j.2).2]; rfl
  let rhs : {k : V // k ∈ I} → E :=
    fun k ↦ -(∑ j : {j : V // j ∈ Finset.univ \ I}, mvcSubmatrixIO T v I k j • h_O j)
  have hsol : (∑ j : {j : V // j ∈ I},
      mvcSubmatrixII T v I ⟨i, hi⟩ j • mvcHarmonicExtension T v I h_O j.1) = rhs ⟨i, hi⟩ := by
    have hsub : ∀ j : {j : V // j ∈ I}, mvcHarmonicExtension T v I h_O j.1 =
        ∑ k : {k : V // k ∈ I}, (mvcSubmatrixII T v I)⁻¹ j k • rhs k :=
      fun j ↦ dite_eq_left j.2
    simp_rw [hsub]
    exact congrFun (matrix_mul_smul_id
      (Matrix.mul_nonsing_inv _ (isUnit_mvcSubmatrixII_det T v hpos hO)) rhs) ⟨i, hi⟩
  rw [hsplit, hII, hIO, hsol]
  simp [rhs]

/-- Convex-hull maximum principle for `mvcHarmonicExtension`: under positive MVC weights and
nonempty boundary `O = Finset.univ \ I`, every vertex value `mvcHarmonicExtension T v I h_O i`
lies inside the convex hull of the boundary values `Set.range h_O`. -/
theorem mvcHarmonicExtension_mem_convexHull (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3))
    (hpos : ∀ i j : V, s(i, j) ∈ T.edges → 0 < mvcWeight T v i j)
    {I : Finset V} (hO : (Finset.univ \ I).Nonempty)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h_O : {j : V // j ∈ Finset.univ \ I} → E) (i : V) :
    mvcHarmonicExtension T v I h_O i ∈ convexHull ℝ (Set.range h_O) := by
  let h : V → E := mvcHarmonicExtension T v I h_O
  by_contra hnot
  obtain ⟨f, u, hK_lt, hhi_gt⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (Set.range h_O)) ((Set.finite_range h_O).isClosed_convexHull ℝ) hnot
  let w : V → ℝ := fun j ↦ f (h j)
  have hw_zero : ∀ k ∈ I, (mvcLaplacian T v *ᵥ w) k ≤ 0 := fun k hk ↦ by
    have hlin : (mvcLaplacian T v *ᵥ w) k = f (∑ j : V, mvcLaplacian T v k j • h j) := by
      rw [Matrix.mulVec, dotProduct, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
    rw [hlin, mvcHarmonicExtension_laplacian_eq_zero T v hpos hO h_O hk, map_zero]
  obtain ⟨j₀, hj₀O, hj₀_sup⟩ := Finset.exists_mem_eq_sup' hO w
  have hj₀_mem : h j₀ ∈ convexHull ℝ (Set.range h_O) := by
    rw [show h j₀ = h_O ⟨j₀, hj₀O⟩ from
      mvcHarmonicExtension_of_notMem T v I h_O (Finset.mem_sdiff.mp hj₀O).2]
    exact subset_convexHull ℝ (Set.range h_O) ⟨⟨j₀, hj₀O⟩, rfl⟩
  linarith [hK_lt (h j₀) hj₀_mem,
    hj₀_sup ▸ mvcLaplacian_max_le_boundary_sup T v hpos hO hw_zero i, hhi_gt]

/-- Norm maximum principle: every vertex value of `mvcHarmonicExtension` has norm bounded by the
maximum norm of the boundary values `h_O`. -/
theorem mvcHarmonicExtension_norm_le_sup (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3))
    (hpos : ∀ i j : V, s(i, j) ∈ T.edges → 0 < mvcWeight T v i j)
    {I : Finset V} (hO : (Finset.univ \ I).Nonempty)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h_O : {j : V // j ∈ Finset.univ \ I} → E) (i : V) :
    ‖mvcHarmonicExtension T v I h_O i‖ ≤
      Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr ⟨⟨hO.choose, hO.choose_spec⟩⟩)
        (fun j ↦ ‖h_O j‖) := by
  let hne : (Finset.univ : Finset {j : V // j ∈ Finset.univ \ I}).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨hO.choose, hO.choose_spec⟩⟩
  let R : ℝ := Finset.univ.sup' hne (fun j ↦ ‖h_O j‖)
  have hsub : Set.range h_O ⊆ Metric.closedBall (0 : E) R := by
    rintro _ ⟨j, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Finset.le_sup' (fun j ↦ ‖h_O j‖) (Finset.mem_univ j)
  have hball := convexHull_min hsub (convex_closedBall (0 : E) R)
    (mvcHarmonicExtension_mem_convexHull T v hpos hO h_O i)
  simpa only [Metric.mem_closedBall, dist_zero_right] using hball

/-- Inverse stereographic projection lifts every $z \in \mathbb{C}$ to a point of unit Euclidean
norm in $\mathbb{R}^3$. -/
theorem norm_toLp_stereographicInv (z : ℂ) :
    ‖WithLp.toLp 2 (Complex.stereographicInv z)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (Complex.stereographicInv z)‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change Complex.stereographicInv z 0 ^ 2 + Complex.stereographicInv z 1 ^ 2 +
      Complex.stereographicInv z 2 ^ 2 = 1 ^ 2
    rw [Complex.stereographicInv_norm_sq z, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Inverse stereographic projection never hits the north pole $(0, 0, 1) \in \mathbb{R}^3$. -/
theorem toLp_stereographicInv_ne_northPole (z : ℂ) :
    WithLp.toLp 2 (Complex.stereographicInv z) ≠ WithLp.toLp 2 ![0, 0, 1] := by
  intro h
  exact Complex.stereographicInv_two_ne_one z (congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h)

/-- Stereographic projection is a left inverse to `WithLp.toLp 2 ∘ Complex.stereographicInv`
on $\mathbb{C}$. -/
theorem stereographicProj_toLp_stereographicInv (z : ℂ) :
    Complex.stereographicProj (WithLp.toLp 2 (Complex.stereographicInv z)).ofLp = z :=
  Complex.stereographicProj_stereographicInv z

/-- Inverse stereographic projection recovers every unit vector in $\mathbb{R}^3$ away from the
north pole $(0, 0, 1)$ from its stereographic projection. -/
theorem toLp_stereographicInv_stereographicProj {y : EuclideanSpace ℝ (Fin 3)}
    (hy : ‖y‖ = 1) (hy_np : y ≠ WithLp.toLp 2 ![0, 0, 1]) :
    WithLp.toLp 2 (Complex.stereographicInv (Complex.stereographicProj y.ofLp)) = y := by
  have hsq : y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 + y.ofLp 2 ^ 2 = 1 := by
    have hnorm : ‖y‖ ^ 2 = 1 := by rw [hy, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hnorm
    exact hnorm
  have hy2 : y.ofLp 2 ≠ 1 := by
    intro h2
    apply hy_np
    have h01 : y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 = 0 := by
      have h2sq : y.ofLp 2 ^ 2 = 1 := by rw [h2, one_pow]
      linarith
    have h0 : y.ofLp 0 = 0 := by nlinarith [sq_nonneg (y.ofLp 0), sq_nonneg (y.ofLp 1)]
    have h1 : y.ofLp 1 = 0 := by nlinarith [sq_nonneg (y.ofLp 0), sq_nonneg (y.ofLp 1)]
    ext k; fin_cases k <;> simp [h0, h1, h2]
  ext k
  exact congrFun (Complex.stereographicInv_stereographicProj hsq hy2) k

/-- Combined spherical MVC lift theorem: given a triangulated surface `T` with affinely
independent faces under `v`, a nonempty boundary subset `O = Finset.univ \ I`, and complex
boundary data `h_O`, the unique interior solution to `[L_{MV}]_{II} h_I = -[L_{MV}]_{IO} h_O`
yields a vertex configuration `f i = WithLp.toLp 2 (Complex.stereographicInv (h i))` on the unit
sphere $\mathbb{S}^2$ whose stereographic projections lie in the convex hull of `Set.range h_O`
and recover `h_O` on `O`. -/
theorem mvcHarmonicLift_on_sphere (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3))
    (haff : ∀ a b c : V, ({a, b, c} : Finset V) ∈ T.faces → AffineIndependent ℝ ![v a, v b, v c])
    {I : Finset V} (hO : (Finset.univ \ I).Nonempty)
    (h_O : {j : V // j ∈ Finset.univ \ I} → ℂ) :
    let h := mvcHarmonicExtension T v I h_O
    let f : V → EuclideanSpace ℝ (Fin 3) := fun i ↦ WithLp.toLp 2 (Complex.stereographicInv (h i))
    (∀ i : V, ‖f i‖ = 1) ∧
    (∀ i : V, f i ≠ WithLp.toLp 2 ![0, 0, 1]) ∧
    (∀ i ∈ I, (∑ j : V, mvcLaplacian T v i j • Complex.stereographicProj (f j).ofLp) = 0) ∧
    (∀ j : {j : V // j ∈ Finset.univ \ I}, Complex.stereographicProj (f j.1).ofLp = h_O j) ∧
    (∀ i : V, Complex.stereographicProj (f i).ofLp ∈ convexHull ℝ (Set.range h_O)) := by
  have hpos : ∀ i j : V, s(i, j) ∈ T.edges → 0 < mvcWeight T v i j :=
    fun _ _ he ↦ mvcWeight_pos T v haff he
  refine ⟨fun i ↦ norm_toLp_stereographicInv _, fun i ↦ toLp_stereographicInv_ne_northPole _,
    fun i hi ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · simp only [Complex.stereographicProj_stereographicInv]
    exact mvcHarmonicExtension_laplacian_eq_zero T v hpos hO h_O hi
  · simpa only [Complex.stereographicProj_stereographicInv] using
      mvcHarmonicExtension_of_notMem T v I h_O (Finset.mem_sdiff.mp j.2).2
  · simpa only [Complex.stereographicProj_stereographicInv] using
      mvcHarmonicExtension_mem_convexHull T v hpos hO h_O i

end GroundedLinearSystem

end Papers.arxiv_2311_18474
