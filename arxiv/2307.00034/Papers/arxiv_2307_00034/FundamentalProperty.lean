module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios N. Zachos, "A fundamental
   property of the Fermat-Torricelli point for tetrahedra in the three dimensional Euclidean
   Space", arXiv:2307.00034 (arXiv:2307.00034v1), https://arxiv.org/abs/2307.00034. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2307_00034.FermatPoint
public import Mathlib.Geometry.Euclidean.Angle.Bisector
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Fundamental Orthogonality Property of Bisecting Lines and the Six-Ray Angle Formula

This module formalizes the six apex angles $\alpha_{i0j}$ and six angle-bisecting lines through the
Fermat--Torricelli point $A_0$ of a Case (I) tetrahedron in $\mathbb{R}^3$, together with the
repaired sign-resolved spatial ray formula and its counterexample on the regular tetrahedron:

1. **Apex angles and opposite-edge cosine identities**: `apexAngle`, inner-product formula
   `cos_apexAngle_eq_inner_unitDir`, strict bounds $0 < \alpha_{i0j} < \pi$, equality of opposite
   apex angles ($\alpha_{01} = \alpha_{23}$, $\alpha_{12} = \alpha_{03}$,
   $\alpha_{02} = \alpha_{13}$), and
   $1 + \cos \alpha_{01} + \cos \alpha_{02} + \cos \alpha_{03} = 0$.
2. **Angle bisectors, bisection geometry, sight-line equidistance, and mutual orthogonality**:
   `bisectorVec`, `bisectorLine`, `unitBisectorFrame`, positive-ray angle bisection into
   $\alpha_{i0j}/2$, equidistance of every point on `bisectorLine s i j` to the two sight lines
   `line[ℝ, A₀, Aᵢ]` and `line[ℝ, A₀, Aⱼ]` (via `Metric.infDist`, `Submodule.starProjection`, and
   `Affine.Simplex.orthogonalProjectionSpan`), opposite-edge bisector collinearity, mutual
   perpendicularity `fundamental_property_bisecting_lines`, and evaluation on
   `EuclideanGeometry.regularTetrahedron`.
3. **Repaired spatial ray cosine formula and regular-tetrahedron counterexample**: `angle304Factor`,
   `angle304AuxB`, `angle304PlusRHS`, `angle304MinusRHS`, `planeNormal`, `angle304Radicand_nonneg`,
   sign-resolved branches `cos_angle304_eq_plus_of_sameSide` and
   `cos_angle304_eq_minus_of_oppositeSide`, `cos_apexAngle_23_eq_angle304MinusRHS`, and
   `regularTetrahedron_counterexample_angle304_plus`.

## Main declarations

* `Papers.arxiv_2307_00034.apexAngle`, `Papers.arxiv_2307_00034.cos_apexAngle_eq_inner_unitDir`,
  `Papers.arxiv_2307_00034.lemma_sum_cosines`
* `Papers.arxiv_2307_00034.bisectorVec`, `Papers.arxiv_2307_00034.bisectorLine`,
  `Papers.arxiv_2307_00034.unitBisectorFrame`
* `Papers.arxiv_2307_00034.angle_left_bisectorRay_eq_right`,
  `Papers.arxiv_2307_00034.angle_left_bisectorRay_eq_half`,
  `Papers.arxiv_2307_00034.infDist_bisectorLine_sightLine_eq`,
  `Papers.arxiv_2307_00034.dist_starProjection_bisectorLine_eq`,
  `Papers.arxiv_2307_00034.affineIndependent_sightSegment`,
  `Papers.arxiv_2307_00034.dist_orthogonalProjectionSpan_bisectorLine_eq`
* `Papers.arxiv_2307_00034.bisectorLine_01_eq_23`,
  `Papers.arxiv_2307_00034.bisectorLine_12_eq_03`,
  `Papers.arxiv_2307_00034.bisectorLine_02_eq_13`,
  `Papers.arxiv_2307_00034.orthonormal_unitBisectorFrame`,
  `Papers.arxiv_2307_00034.fundamental_property_bisecting_lines`
* `Papers.arxiv_2307_00034.bisectorVec_regularTetrahedron_01`,
  `Papers.arxiv_2307_00034.bisectorVec_regularTetrahedron_12`,
  `Papers.arxiv_2307_00034.bisectorVec_regularTetrahedron_02`,
  `Papers.arxiv_2307_00034.bisectorLine_regularTetrahedron_eq_axes`
* `Papers.arxiv_2307_00034.angle304Factor`, `Papers.arxiv_2307_00034.angle304AuxB`,
  `Papers.arxiv_2307_00034.angle304PlusRHS`, `Papers.arxiv_2307_00034.angle304MinusRHS`,
  `Papers.arxiv_2307_00034.planeNormal`, `Papers.arxiv_2307_00034.angle304Radicand_nonneg`,
  `Papers.arxiv_2307_00034.cos_angle304_eq_plus_of_sameSide`,
  `Papers.arxiv_2307_00034.cos_angle304_eq_minus_of_oppositeSide`,
  `Papers.arxiv_2307_00034.cos_angle304_eq_plus_or_minus`,
  `Papers.arxiv_2307_00034.cos_apexAngle_23_eq_angle304MinusRHS`,
  `Papers.arxiv_2307_00034.regularTetrahedron_counterexample_angle304_plus`

## Source correspondence

* `main.tex` (`arXiv:2307.00034v1`), Section 2:
  - `\label{innerproducti0j}`: `apexAngle`, `cos_apexAngle_eq_inner_unitDir`.
  - Lemma `\label{sumcosines}` (`\label{coseq1}`--`\label{coseq4}`): `cos_apexAngle_01_eq_23`,
    `cos_apexAngle_12_eq_03`, `cos_apexAngle_02_eq_13`, `one_add_cos_apexAngle_eq_zero`,
    `apexAngle_01_eq_23`, `apexAngle_12_eq_03`, `apexAngle_02_eq_13`, `lemma_sum_cosines`.
  - `\label{anglebisectori0j}`, Theorem `\label{fundproperty}`:
    `bisectorVec`, `bisectorLine`, `angle_left_bisectorRay_eq_right`,
    `infDist_bisectorLine_sightLine_eq`, `bisectorLine_01_eq_23`, `bisectorLine_12_eq_03`,
    `bisectorLine_02_eq_13`, `orthonormal_unitBisectorFrame`,
    `fundamental_property_bisecting_lines`.
* `main.tex` (`arXiv:2307.00034v1`), Section 3:
  - Lemma `\label{angle304}`:
    `angle304Factor`, `angle304AuxB`, `angle304PlusRHS`, `angle304MinusRHS`,
    `angle304Radicand_nonneg`, `cos_angle304_eq_plus_of_sameSide`,
    `cos_angle304_eq_minus_of_oppositeSide`, `cos_angle304_eq_plus_or_minus`,
    `cos_apexAngle_23_eq_angle304MinusRHS`, `regularTetrahedron_counterexample_angle304_plus`.

## Formalization Notes

* In `main.tex` (`arXiv:2307.00034v1`), Section 3, eq.
  `\label{calcalpha3042}` of Lemma `\label{angle304}` prints only the `+b` sign (`angle304PlusRHS`).
  Geometrically, `+b` holds when $A_3 - A_0$ and $A_4 - A_0$ lie on the same side of the plane
  spanned by $A_0, A_1, A_2$ (`cos_angle304_eq_plus_of_sameSide`), whereas opposite-side
  configurations require `-b` (`angle304MinusRHS`, `cos_angle304_eq_minus_of_oppositeSide`). At
  every interior Fermat--Torricelli point $A_0$ of a Case (I) tetrahedron, balancing forces
  $A_3 - A_0$ and $A_4 - A_0$ onto strictly opposite sides (`cos_apexAngle_23_eq_angle304MinusRHS`).
  On `EuclideanGeometry.regularTetrahedron`, `angle304PlusRHS` evaluates to `1` while
  $\cos \alpha_{203} = -1/3$ (`regularTetrahedron_counterexample_angle304_plus`).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Affine EuclideanGeometry Matrix RealInnerProductSpace

namespace Papers.arxiv_2307_00034

/-! ### 1. Apex Angles and Opposite-Edge Cosine Identities -/

/-- The apex angle $\angle A_i A_0 A_j$ formed at `fermatPoint s` by vertices `i` and `j`. -/
noncomputable def apexAngle (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (i j : Fin 4) : ℝ :=
  ∠ (s.points i) (fermatPoint s) (s.points j)

/-- Definitional unfolding of `apexAngle`. -/
theorem apexAngle_def (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i j : Fin 4) :
    apexAngle s i j = ∠ (s.points i) (fermatPoint s) (s.points j) := rfl

/-- `apexAngle s i j` is symmetric in `i` and `j`. -/
theorem apexAngle_comm (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i j : Fin 4) :
    apexAngle s i j = apexAngle s j i :=
  EuclideanGeometry.angle_comm _ _ _

/-- Every apex angle is nonnegative. -/
theorem apexAngle_nonneg (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i j : Fin 4) :
    0 ≤ apexAngle s i j :=
  EuclideanGeometry.angle_nonneg _ _ _

/-- Every apex angle is at most `π`. -/
theorem apexAngle_le_pi (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i j : Fin 4) :
    apexAngle s i j ≤ Real.pi :=
  EuclideanGeometry.angle_le_pi _ _ _

/-- In the Fermat--Torricelli case, the self-angle `apexAngle s i i` vanishes. -/
theorem apexAngle_self {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) (i : Fin 4) :
    apexAngle s i i = 0 :=
  EuclideanGeometry.angle_self_of_ne
    (fermatPoint_ne_vertex_of_isFermatTorricelliCase hs i).symm

/-- In the Fermat--Torricelli case, `cos (apexAngle s i j)` equals the inner product of the unit
direction vectors from `fermatPoint s` to `s.points i` and `s.points j`. -/
theorem cos_apexAngle_eq_inner_unitDir {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) (i j : Fin 4) :
    Real.cos (apexAngle s i j) =
      ⟪unitDir (fermatPoint s) (s.points i), unitDir (fermatPoint s) (s.points j)⟫ := by
  have hne := fermatPoint_ne_vertex_of_isFermatTorricelliCase hs
  rw [apexAngle_def, inner_unitDir_eq_cos_angle (hne i) (hne j)]

/-- In the Fermat--Torricelli case, `apexAngle s i j` is strictly positive for `i ≠ j`. -/
theorem apexAngle_pos {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) {i j : Fin 4} (hij : i ≠ j) :
    0 < apexAngle s i j :=
  angle_fermatPoint_pos hs hij

/-- In the Fermat--Torricelli case, `apexAngle s i j` is strictly less than `π` for `i ≠ j`. -/
theorem apexAngle_lt_pi {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) {i j : Fin 4} (hij : i ≠ j) :
    apexAngle s i j < Real.pi :=
  angle_fermatPoint_lt_pi hs hij

/-- In the Fermat--Torricelli case, `Real.sin (apexAngle s i j)` is strictly positive for
`i ≠ j`. -/
theorem sin_apexAngle_pos {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) {i j : Fin 4} (hij : i ≠ j) :
    0 < Real.sin (apexAngle s i j) :=
  Real.sin_pos_of_pos_of_lt_pi (apexAngle_pos hs hij) (apexAngle_lt_pi hs hij)

private lemma norm_sq_add_unitDir_fermatPoint {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) (i j : Fin 4) :
    ‖unitDir (fermatPoint s) (s.points i) + unitDir (fermatPoint s) (s.points j)‖ ^ 2 =
      2 * (1 + Real.cos (apexAngle s i j)) := by
  have hne := fermatPoint_ne_vertex_of_isFermatTorricelliCase hs
  have hni : ‖unitDir (fermatPoint s) (s.points i)‖ = 1 := norm_unitDir (hne i)
  have hnj : ‖unitDir (fermatPoint s) (s.points j)‖ = 1 := norm_unitDir (hne j)
  have hcos : ⟪unitDir (fermatPoint s) (s.points i), unitDir (fermatPoint s) (s.points j)⟫ =
      Real.cos (apexAngle s i j) :=
    (cos_apexAngle_eq_inner_unitDir hs i j).symm
  have hcomm : ⟪unitDir (fermatPoint s) (s.points j), unitDir (fermatPoint s) (s.points i)⟫ =
      Real.cos (apexAngle s i j) := by
    rw [real_inner_comm]; exact hcos
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hni, hnj, hcos, hcomm]
  ring

private lemma sum_four_unitDir_expanded {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) :
    unitDir (fermatPoint s) (s.points 0) + unitDir (fermatPoint s) (s.points 1) +
      unitDir (fermatPoint s) (s.points 2) + unitDir (fermatPoint s) (s.points 3) = 0 := by
  have hbal := sum_unitDir_fermatPoint_eq_zero hs
  rw [Fin.sum_univ_four] at hbal
  simpa [add_assoc] using hbal

private lemma cos_apexAngle_eq_of_unitDir_add_eq_neg
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) {i j k l : Fin 4}
    (hpart : unitDir (fermatPoint s) (s.points i) + unitDir (fermatPoint s) (s.points j) =
      -(unitDir (fermatPoint s) (s.points k) + unitDir (fermatPoint s) (s.points l))) :
    Real.cos (apexAngle s i j) = Real.cos (apexAngle s k l) := by
  have hsq :
      ‖unitDir (fermatPoint s) (s.points i) + unitDir (fermatPoint s) (s.points j)‖ ^ 2 =
        ‖unitDir (fermatPoint s) (s.points k) + unitDir (fermatPoint s) (s.points l)‖ ^ 2 := by
    rw [hpart, norm_neg]
  rw [norm_sq_add_unitDir_fermatPoint hs i j, norm_sq_add_unitDir_fermatPoint hs k l] at hsq
  linarith

/-- Opposite-edge apex cosines for `(0, 1)` and `(2, 3)` are equal. -/
theorem cos_apexAngle_01_eq_23 {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) :
    Real.cos (apexAngle s 0 1) = Real.cos (apexAngle s 2 3) := by
  refine cos_apexAngle_eq_of_unitDir_add_eq_neg hs (eq_neg_of_add_eq_zero_left ?_)
  have hsum := sum_four_unitDir_expanded hs; abel_nf at hsum ⊢; exact hsum

/-- Opposite-edge apex cosines for `(1, 2)` and `(0, 3)` are equal. -/
theorem cos_apexAngle_12_eq_03 {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) :
    Real.cos (apexAngle s 1 2) = Real.cos (apexAngle s 0 3) := by
  refine cos_apexAngle_eq_of_unitDir_add_eq_neg hs (eq_neg_of_add_eq_zero_left ?_)
  have hsum := sum_four_unitDir_expanded hs; abel_nf at hsum ⊢; exact hsum

/-- Opposite-edge apex cosines for `(0, 2)` and `(1, 3)` are equal. -/
theorem cos_apexAngle_02_eq_13 {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) :
    Real.cos (apexAngle s 0 2) = Real.cos (apexAngle s 1 3) := by
  refine cos_apexAngle_eq_of_unitDir_add_eq_neg hs (eq_neg_of_add_eq_zero_left ?_)
  have hsum := sum_four_unitDir_expanded hs; abel_nf at hsum ⊢; exact hsum

/-- Sum-of-cosines identity $1 + \cos \alpha_{01} + \cos \alpha_{02} + \cos \alpha_{03} = 0$. -/
theorem one_add_cos_apexAngle_eq_zero {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) :
    1 + Real.cos (apexAngle s 0 1) + Real.cos (apexAngle s 0 2) +
      Real.cos (apexAngle s 0 3) = 0 := by
  have hne := fermatPoint_ne_vertex_of_isFermatTorricelliCase hs
  let u0 := unitDir (fermatPoint s) (s.points 0)
  let u1 := unitDir (fermatPoint s) (s.points 1)
  let u2 := unitDir (fermatPoint s) (s.points 2)
  let u3 := unitDir (fermatPoint s) (s.points 3)
  have hu3_eq : u3 = -(u0 + u1 + u2) := eq_neg_of_add_eq_zero_right (sum_four_unitDir_expanded hs)
  have hsq : ‖u3‖ ^ 2 = ‖u0 + u1 + u2‖ ^ 2 := by rw [hu3_eq, norm_neg]
  have hn0 : ‖u0‖ = 1 := norm_unitDir (hne 0)
  have hn1 : ‖u1‖ = 1 := norm_unitDir (hne 1)
  have hn2 : ‖u2‖ = 1 := norm_unitDir (hne 2)
  have hn3 : ‖u3‖ = 1 := norm_unitDir (hne 3)
  have h01 : ⟪u0, u1⟫ = Real.cos (apexAngle s 0 1) := (cos_apexAngle_eq_inner_unitDir hs 0 1).symm
  have h02 : ⟪u0, u2⟫ = Real.cos (apexAngle s 0 2) := (cos_apexAngle_eq_inner_unitDir hs 0 2).symm
  have h12 : ⟪u1, u2⟫ = Real.cos (apexAngle s 1 2) := (cos_apexAngle_eq_inner_unitDir hs 1 2).symm
  have h10 : ⟪u1, u0⟫ = ⟪u0, u1⟫ := real_inner_comm _ _
  have h20 : ⟪u2, u0⟫ = ⟪u0, u2⟫ := real_inner_comm _ _
  have h21 : ⟪u2, u1⟫ = ⟪u1, u2⟫ := real_inner_comm _ _
  rw [hn3, ← real_inner_self_eq_norm_sq] at hsq
  simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, hn0, hn1, hn2] at hsq
  have h12_03 := cos_apexAngle_12_eq_03 hs
  linarith

/-- Opposite-edge apex angles `apexAngle s 0 1` and `apexAngle s 2 3` are equal. -/
theorem apexAngle_01_eq_23 {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) :
    apexAngle s 0 1 = apexAngle s 2 3 :=
  Real.injOn_cos ⟨apexAngle_nonneg s 0 1, apexAngle_le_pi s 0 1⟩
    ⟨apexAngle_nonneg s 2 3, apexAngle_le_pi s 2 3⟩ (cos_apexAngle_01_eq_23 hs)

/-- Opposite-edge apex angles `apexAngle s 1 2` and `apexAngle s 0 3` are equal. -/
theorem apexAngle_12_eq_03 {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) :
    apexAngle s 1 2 = apexAngle s 0 3 :=
  Real.injOn_cos ⟨apexAngle_nonneg s 1 2, apexAngle_le_pi s 1 2⟩
    ⟨apexAngle_nonneg s 0 3, apexAngle_le_pi s 0 3⟩ (cos_apexAngle_12_eq_03 hs)

/-- Opposite-edge apex angles `apexAngle s 0 2` and `apexAngle s 1 3` are equal. -/
theorem apexAngle_02_eq_13 {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) :
    apexAngle s 0 2 = apexAngle s 1 3 :=
  Real.injOn_cos ⟨apexAngle_nonneg s 0 2, apexAngle_le_pi s 0 2⟩
    ⟨apexAngle_nonneg s 1 3, apexAngle_le_pi s 1 3⟩ (cos_apexAngle_02_eq_13 hs)

/-- Complete packaging of the four apex-angle cosine identities and opposite-edge angle
equalities in the Fermat--Torricelli case. -/
theorem lemma_sum_cosines {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) :
    Real.cos (apexAngle s 0 1) = Real.cos (apexAngle s 2 3) ∧
      Real.cos (apexAngle s 1 2) = Real.cos (apexAngle s 0 3) ∧
      Real.cos (apexAngle s 0 2) = Real.cos (apexAngle s 1 3) ∧
      1 + Real.cos (apexAngle s 0 1) + Real.cos (apexAngle s 0 2) +
        Real.cos (apexAngle s 0 3) = 0 ∧
      apexAngle s 0 1 = apexAngle s 2 3 ∧
      apexAngle s 1 2 = apexAngle s 0 3 ∧
      apexAngle s 0 2 = apexAngle s 1 3 :=
  ⟨cos_apexAngle_01_eq_23 hs, cos_apexAngle_12_eq_03 hs, cos_apexAngle_02_eq_13 hs,
    one_add_cos_apexAngle_eq_zero hs, apexAngle_01_eq_23 hs, apexAngle_12_eq_03 hs,
    apexAngle_02_eq_13 hs⟩

/-! ### 2. Angle Bisectors, Bisection Geometry, Sight-Line Equidistance, and Orthogonality -/

/-- The angle-bisector direction vector $\vec{\delta}_{i0j} = \vec{u}(A_0, A_i) + \vec{u}(A_0, A_j)$
at `fermatPoint s`. -/
noncomputable def bisectorVec (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (i j : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  unitDir (fermatPoint s) (s.points i) + unitDir (fermatPoint s) (s.points j)

/-- Definitional unfolding of `bisectorVec`. -/
theorem bisectorVec_def (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i j : Fin 4) :
    bisectorVec s i j =
      unitDir (fermatPoint s) (s.points i) + unitDir (fermatPoint s) (s.points j) := rfl

/-- `bisectorVec s i j` is symmetric in `i` and `j`. -/
theorem bisectorVec_comm (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i j : Fin 4) :
    bisectorVec s i j = bisectorVec s j i := by
  rw [bisectorVec_def, bisectorVec_def, add_comm]

/-- In Case (I), `bisectorVec s i j` is nonzero for `i ≠ j`. -/
theorem bisectorVec_ne_zero {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) {i j : Fin 4} (hij : i ≠ j) :
    bisectorVec s i j ≠ 0 := by
  rw [bisectorVec_def]; exact add_unitDir_fermatPoint_ne_zero hs hij

/-- In Case (I), $\|\vec{\delta}_{i0j}\|^2 = 2(1 + \cos \alpha_{i0j})$. -/
theorem norm_sq_bisectorVec {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) (i j : Fin 4) :
    ‖bisectorVec s i j‖ ^ 2 = 2 * (1 + Real.cos (apexAngle s i j)) := by
  rw [bisectorVec_def]; exact norm_sq_add_unitDir_fermatPoint hs i j

/-- In Case (I), `‖bisectorVec s i j‖ > 0` for `i ≠ j`. -/
theorem norm_bisectorVec_pos {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) {i j : Fin 4} (hij : i ≠ j) :
    0 < ‖bisectorVec s i j‖ :=
  norm_pos_iff.mpr (bisectorVec_ne_zero hs hij)

/-- The bisecting line through `fermatPoint s` in the direction of `bisectorVec s i j`. -/
noncomputable def bisectorLine (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (i j : Fin 4) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
  line[ℝ, fermatPoint s, fermatPoint s +ᵥ bisectorVec s i j]

/-- Definitional unfolding of `bisectorLine`. -/
theorem bisectorLine_def (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i j : Fin 4) :
    bisectorLine s i j = line[ℝ, fermatPoint s, fermatPoint s +ᵥ bisectorVec s i j] := rfl

/-- `bisectorLine s i j` is symmetric in `i` and `j`. -/
theorem bisectorLine_comm (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i j : Fin 4) :
    bisectorLine s i j = bisectorLine s j i := by
  rw [bisectorLine_def, bisectorLine_def, bisectorVec_comm]

/-- `fermatPoint s` lies on `bisectorLine s i j`. -/
@[simp]
theorem fermatPoint_mem_bisectorLine (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (i j : Fin 4) :
    fermatPoint s ∈ bisectorLine s i j := by
  rw [bisectorLine_def]; exact left_mem_affineSpan_pair ℝ _ _

/-- The direction subspace of `bisectorLine s i j` is `Submodule.span ℝ {bisectorVec s i j}`. -/
theorem direction_bisectorLine (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (i j : Fin 4) :
    (bisectorLine s i j).direction = Submodule.span ℝ {bisectorVec s i j} := by
  rw [bisectorLine_def, direction_affineSpan, vectorSpan_pair_rev, vsub_eq_sub, vadd_eq_add,
    add_sub_cancel_left]

/-- In Case (I), for `i ≠ j`, the direction of `bisectorLine s i j` has dimension `1`. -/
theorem finrank_direction_bisectorLine {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) {i j : Fin 4} (hij : i ≠ j) :
    Module.finrank ℝ (bisectorLine s i j).direction = 1 := by
  rw [direction_bisectorLine, finrank_span_singleton (bisectorVec_ne_zero hs hij)]

/-- Membership in `bisectorLine s i j` is equivalent to `p = fermatPoint s + t • bisectorVec s i j`
for some `t : ℝ`. -/
theorem mem_bisectorLine_iff (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i j : Fin 4)
    (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ bisectorLine s i j ↔ ∃ t : ℝ, p = fermatPoint s + t • bisectorVec s i j := by
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (fermatPoint_mem_bisectorLine s i j) p,
    direction_bisectorLine, Submodule.mem_span_singleton, vsub_eq_sub]
  constructor
  · rintro ⟨t, ht⟩; exact ⟨t, by rw [ht, add_sub_cancel]⟩
  · rintro ⟨t, rfl⟩; exact ⟨t, by simp⟩

/-- Every point `fermatPoint s + t • bisectorVec s i j` lies on `bisectorLine s i j`. -/
theorem add_smul_bisectorVec_mem_bisectorLine
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i j : Fin 4) (t : ℝ) :
    fermatPoint s + t • bisectorVec s i j ∈ bisectorLine s i j :=
  (mem_bisectorLine_iff s i j _).mpr ⟨t, rfl⟩

private lemma one_add_cos_apexAngle_pos {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) {i j : Fin 4} (hij : i ≠ j) :
    0 < 1 + Real.cos (apexAngle s i j) := by
  have hsq : 0 < ‖bisectorVec s i j‖ ^ 2 := sq_pos_of_pos (norm_bisectorVec_pos hs hij)
  rw [norm_sq_bisectorVec hs i j] at hsq; linarith

private lemma cos_bisectorRay_eq_sqrt {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) {i j : Fin 4} (hij : i ≠ j) {t : ℝ} (ht : 0 < t) :
    Real.cos (∠ (s.points i) (fermatPoint s) (fermatPoint s + t • bisectorVec s i j)) =
        Real.sqrt ((1 + Real.cos (apexAngle s i j)) / 2) ∧
      Real.cos (∠ (fermatPoint s + t • bisectorVec s i j) (fermatPoint s) (s.points j)) =
        Real.sqrt ((1 + Real.cos (apexAngle s i j)) / 2) := by
  have hne := fermatPoint_ne_vertex_of_isFermatTorricelliCase hs
  have hv_ne : bisectorVec s i j ≠ 0 := bisectorVec_ne_zero hs hij
  have hp_ne : fermatPoint s ≠ fermatPoint s + t • bisectorVec s i j := by
    intro h
    have h0 : t • bisectorVec s i j = 0 := by
      calc t • bisectorVec s i j = (fermatPoint s + t • bisectorVec s i j) - fermatPoint s := by
            abel
        _ = 0 := by rw [← h, sub_self]
    exact (smul_eq_zero.mp h0).elim ht.ne' hv_ne
  have hup : unitDir (fermatPoint s) (fermatPoint s + t • bisectorVec s i j) =
      ‖bisectorVec s i j‖⁻¹ • bisectorVec s i j := by
    rw [unitDir_def, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, mul_inv_rev,
      smul_smul, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
  have h1c_pos : 0 < 1 + Real.cos (apexAngle s i j) := one_add_cos_apexAngle_pos hs hij
  have hval : ‖bisectorVec s i j‖⁻¹ * (1 + Real.cos (apexAngle s i j)) =
      Real.sqrt ((1 + Real.cos (apexAngle s i j)) / 2) := by
    have hprod_pos : 0 < ‖bisectorVec s i j‖⁻¹ * (1 + Real.cos (apexAngle s i j)) :=
      mul_pos (inv_pos.mpr (norm_bisectorVec_pos hs hij)) h1c_pos
    refine (sq_eq_sq₀ hprod_pos.le (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, inv_pow, norm_sq_bisectorVec hs i j, Real.sq_sqrt (by positivity)]
    have h2 : 2 * (1 + Real.cos (apexAngle s i j)) ≠ 0 := by positivity
    field_simp [h2]
  refine ⟨?_, ?_⟩
  · rw [← inner_unitDir_eq_cos_angle (hne i) hp_ne, hup, real_inner_smul_right,
      bisectorVec_def, inner_add_right, real_inner_self_eq_norm_sq, norm_unitDir (hne i),
      one_pow, ← cos_apexAngle_eq_inner_unitDir hs i j, ← bisectorVec_def, hval]
  · rw [← inner_unitDir_eq_cos_angle hp_ne (hne j), hup, real_inner_smul_left,
      bisectorVec_def, inner_add_left, real_inner_self_eq_norm_sq, norm_unitDir (hne j),
      one_pow, ← cos_apexAngle_eq_inner_unitDir hs i j, add_comm (Real.cos (apexAngle s i j)) 1,
      ← bisectorVec_def, hval]

/-- On the positive ray `fermatPoint s + t • bisectorVec s i j` (`t > 0`), the cosines of the two
sub-angles equal `Real.sqrt ((1 + Real.cos (apexAngle s i j)) / 2)`. -/
theorem cos_angle_bisectorRay_eq_sqrt {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) {i j : Fin 4} (hij : i ≠ j) {t : ℝ} (ht : 0 < t) :
    Real.cos (∠ (s.points i) (fermatPoint s) (fermatPoint s + t • bisectorVec s i j)) =
        Real.sqrt ((1 + Real.cos (apexAngle s i j)) / 2) ∧
      Real.cos (∠ (fermatPoint s + t • bisectorVec s i j) (fermatPoint s) (s.points j)) =
        Real.sqrt ((1 + Real.cos (apexAngle s i j)) / 2) :=
  cos_bisectorRay_eq_sqrt hs hij ht

/-- In Case (I), any point on the positive ray of `bisectorLine s i j` makes equal angles with the
rays to `s.points i` and `s.points j`. -/
theorem angle_left_bisectorRay_eq_right {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) {i j : Fin 4} (hij : i ≠ j) {t : ℝ} (ht : 0 < t) :
    ∠ (s.points i) (fermatPoint s) (fermatPoint s + t • bisectorVec s i j) =
      ∠ (fermatPoint s + t • bisectorVec s i j) (fermatPoint s) (s.points j) := by
  obtain ⟨hl, hr⟩ := cos_bisectorRay_eq_sqrt hs hij ht
  exact Real.injOn_cos
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    (hl.trans hr.symm)

private lemma cos_half_apexAngle {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (i j : Fin 4) :
    Real.cos (apexAngle s i j / 2) = Real.sqrt ((1 + Real.cos (apexAngle s i j)) / 2) := by
  have hhalf : Real.cos (apexAngle s i j) = 2 * Real.cos (apexAngle s i j / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (apexAngle s i j / 2)
    rwa [show 2 * (apexAngle s i j / 2) = apexAngle s i j by ring] at h
  have hnonneg : 0 ≤ Real.cos (apexAngle s i j / 2) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [apexAngle_nonneg s i j, Real.pi_pos],
       by linarith [apexAngle_le_pi s i j, Real.pi_pos]⟩
  have hsq : Real.cos (apexAngle s i j / 2) ^ 2 = (1 + Real.cos (apexAngle s i j)) / 2 := by
    linarith
  rw [← hsq, Real.sqrt_sq hnonneg]

/-- Any point on the positive ray of `bisectorLine s i j` forms angle `apexAngle s i j / 2` with
the ray to `s.points i`. -/
theorem angle_left_bisectorRay_eq_half {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) {i j : Fin 4} (hij : i ≠ j) {t : ℝ} (ht : 0 < t) :
    ∠ (s.points i) (fermatPoint s) (fermatPoint s + t • bisectorVec s i j) =
      apexAngle s i j / 2 := by
  obtain ⟨hl, _⟩ := cos_bisectorRay_eq_sqrt hs hij ht
  refine Real.injOn_cos
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨by linarith [apexAngle_nonneg s i j], by linarith [apexAngle_le_pi s i j, Real.pi_pos]⟩ ?_
  rw [hl, cos_half_apexAngle]

/-- Any point on the positive ray of `bisectorLine s i j` forms angle `apexAngle s i j / 2` with
the ray to `s.points j`. -/
theorem angle_right_bisectorRay_eq_half {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) {i j : Fin 4} (hij : i ≠ j) {t : ℝ} (ht : 0 < t) :
    ∠ (fermatPoint s + t • bisectorVec s i j) (fermatPoint s) (s.points j) =
      apexAngle s i j / 2 :=
  (angle_left_bisectorRay_eq_right hs hij ht).symm.trans
    (angle_left_bisectorRay_eq_half hs hij ht)

private lemma direction_sightLine_eq_span_unitDir
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s)
    (k : Fin 4) :
    (line[ℝ, fermatPoint s, s.points k]).direction =
      Submodule.span ℝ {unitDir (fermatPoint s) (s.points k)} := by
  have hd_pos : 0 < dist (fermatPoint s) (s.points k) :=
    dist_pos.mpr (fermatPoint_ne_vertex_of_isFermatTorricelliCase hs k)
  rw [direction_affineSpan, vectorSpan_pair_rev, vsub_eq_sub,
    ← dist_smul_unitDir (fermatPoint s) (s.points k),
    Submodule.span_singleton_smul_eq hd_pos.ne'.isUnit]

private lemma infDist_sightLine_eq_dist_starProjection
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (k : Fin 4)
    (p : EuclideanSpace ℝ (Fin 3)) :
    Metric.infDist p (line[ℝ, fermatPoint s, s.points k] : Set (EuclideanSpace ℝ (Fin 3))) =
      dist p ((line[ℝ, fermatPoint s, s.points k]).direction.starProjection
        (p -ᵥ fermatPoint s) +ᵥ fermatPoint s) := by
  have hmem : fermatPoint s ∈ line[ℝ, fermatPoint s, s.points k] :=
    left_mem_affineSpan_pair ℝ _ _
  have hne_sub : Nonempty (line[ℝ, fermatPoint s, s.points k]) := ⟨⟨fermatPoint s, hmem⟩⟩
  rw [← EuclideanGeometry.dist_orthogonalProjection_eq_infDist
    (s := line[ℝ, fermatPoint s, s.points k]) p]
  congr 1
  rw [EuclideanGeometry.orthogonalProjection_apply_mem _ hmem,
    Submodule.coe_orthogonalProjectionOnto_apply]

private lemma dist_starProjection_sightLine_bisectorRay
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s)
    {i j : Fin 4} (hij : i ≠ j) (t : ℝ) :
    dist (fermatPoint s + t • bisectorVec s i j)
        ((line[ℝ, fermatPoint s, s.points i]).direction.starProjection
          ((fermatPoint s + t • bisectorVec s i j) -ᵥ fermatPoint s) +ᵥ fermatPoint s) =
      |t| * Real.sin (apexAngle s i j) := by
  have hne := fermatPoint_ne_vertex_of_isFermatTorricelliCase hs
  let ui := unitDir (fermatPoint s) (s.points i)
  let uj := unitDir (fermatPoint s) (s.points j)
  have hui : ‖ui‖ = 1 := norm_unitDir (hne i)
  have huj : ‖uj‖ = 1 := norm_unitDir (hne j)
  let c := Real.cos (apexAngle s i j)
  have hinner : ⟪ui, uj⟫ = c := (cos_apexAngle_eq_inner_unitDir hs i j).symm
  have hdir : (line[ℝ, fermatPoint s, s.points i]).direction = Submodule.span ℝ {ui} :=
    direction_sightLine_eq_span_unitDir hs i
  have hproj :
      (line[ℝ, fermatPoint s, s.points i]).direction.starProjection
          ((fermatPoint s + t • bisectorVec s i j) -ᵥ fermatPoint s) =
        (t * (1 + c)) • ui := by
    refine Submodule.eq_starProjection_of_mem_orthogonal
      (K := (line[ℝ, fermatPoint s, s.points i]).direction) ?_ ?_
    · rw [hdir]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [hdir, Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub,
        add_sub_cancel_left, bisectorVec_def]
      change ⟪ui, t • (ui + uj) - (t * (1 + c)) • ui⟫ = 0
      simp only [inner_sub_right, real_inner_smul_right, inner_add_right,
        real_inner_self_eq_norm_sq, hui, one_pow, hinner]
      ring
  have hdiff :
      (fermatPoint s + t • bisectorVec s i j) -
          ((line[ℝ, fermatPoint s, s.points i]).direction.starProjection
            ((fermatPoint s + t • bisectorVec s i j) -ᵥ fermatPoint s) +ᵥ fermatPoint s) =
        t • (uj - c • ui) := by
    rw [hproj, vadd_eq_add, bisectorVec_def]
    ext m
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hperp_sq : ‖uj - c • ui‖ ^ 2 = Real.sin (apexAngle s i j) ^ 2 := by
    have hji : ⟪uj, ui⟫ = c := by rw [real_inner_comm]; exact hinner
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp_rw [real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hui, huj, hinner, hji]
    have htrig := Real.sin_sq_add_cos_sq (apexAngle s i j)
    change Real.sin (apexAngle s i j) ^ 2 + c ^ 2 = 1 at htrig
    linarith
  have hperp : ‖uj - c • ui‖ = Real.sin (apexAngle s i j) :=
    (sq_eq_sq₀ (norm_nonneg _) (sin_apexAngle_pos hs hij).le).mp hperp_sq
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, hperp]

/-- Every point `p` on `bisectorLine s i j` is equidistant from the two edge-sight lines
`line[ℝ, fermatPoint s, s.points i]` and `line[ℝ, fermatPoint s, s.points j]` as measured by
`Submodule.starProjection`. -/
theorem dist_starProjection_bisectorLine_eq
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s)
    {i j : Fin 4} (hij : i ≠ j) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ bisectorLine s i j) :
    dist p ((line[ℝ, fermatPoint s, s.points i]).direction.starProjection
        (p -ᵥ fermatPoint s) +ᵥ fermatPoint s) =
      dist p ((line[ℝ, fermatPoint s, s.points j]).direction.starProjection
        (p -ᵥ fermatPoint s) +ᵥ fermatPoint s) := by
  obtain ⟨t, rfl⟩ := (mem_bisectorLine_iff s i j p).mp hp
  have hi := dist_starProjection_sightLine_bisectorRay hs hij t
  have hj :
      dist (fermatPoint s + t • bisectorVec s i j)
          ((line[ℝ, fermatPoint s, s.points j]).direction.starProjection
            ((fermatPoint s + t • bisectorVec s i j) -ᵥ fermatPoint s) +ᵥ fermatPoint s) =
        |t| * Real.sin (apexAngle s j i) := by
    rw [bisectorVec_comm s i j]
    exact dist_starProjection_sightLine_bisectorRay hs hij.symm t
  rw [hi, hj, apexAngle_comm s i j]

/-- Every point `p` on `bisectorLine s i j` is equidistant from the two edge-sight lines
`line[ℝ, fermatPoint s, s.points i]` and `line[ℝ, fermatPoint s, s.points j]`. -/
theorem infDist_bisectorLine_sightLine_eq
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s)
    {i j : Fin 4} (hij : i ≠ j) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ bisectorLine s i j) :
    Metric.infDist p (line[ℝ, fermatPoint s, s.points i] : Set (EuclideanSpace ℝ (Fin 3))) =
      Metric.infDist p (line[ℝ, fermatPoint s, s.points j] : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [infDist_sightLine_eq_dist_starProjection, infDist_sightLine_eq_dist_starProjection]
  exact dist_starProjection_bisectorLine_eq hs hij hp

/-- In Case (I), `[fermatPoint s, s.points k]` is affinely independent as a `1`-simplex. -/
theorem affineIndependent_sightSegment
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s)
    (k : Fin 4) :
    AffineIndependent ℝ ![fermatPoint s, s.points k] := by
  have hne : fermatPoint s ≠ s.points k := fermatPoint_ne_vertex_of_isFermatTorricelliCase hs k
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg a
  have huniv : (Finset.univ : Finset {x : Fin 2 // x ≠ 0}) = {⟨1, by decide⟩} := by decide
  have hsum : g ⟨1, by decide⟩ • (s.points k -ᵥ fermatPoint s) = 0 := by simpa [huniv] using hg
  have hg1 : g ⟨1, by decide⟩ = 0 :=
    (smul_eq_zero.mp hsum).resolve_right (vsub_ne_zero.mpr hne.symm)
  rcases a with ⟨x, hx⟩
  fin_cases x
  · exact (hx rfl).elim
  · exact hg1

/-- Every point `p` on `bisectorLine s i j` has equal distance to `orthogonalProjectionSpan` onto
the two edge-sight segments `[A₀, Aᵢ]` and `[A₀, Aⱼ]`. -/
theorem dist_orthogonalProjectionSpan_bisectorLine_eq
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s)
    {i j : Fin 4} (hij : i ≠ j) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ bisectorLine s i j) :
    let si : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨![fermatPoint s, s.points i], affineIndependent_sightSegment hs i⟩
    let sj : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨![fermatPoint s, s.points j], affineIndependent_sightSegment hs j⟩
    dist p (si.orthogonalProjectionSpan p) = dist p (sj.orthogonalProjectionSpan p) := by
  intro si sj
  have hspan (k : Fin 4) (sk : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 1)
      (hsk : sk.points = ![fermatPoint s, s.points k]) :
      affineSpan ℝ (Set.range sk.points) = line[ℝ, fermatPoint s, s.points k] := by
    have hrange : Set.range sk.points = {fermatPoint s, s.points k} := by
      rw [hsk]; ext x; constructor
      · rintro ⟨a, rfl⟩; fin_cases a <;> simp
      · rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
    rw [hrange]
  rw [Affine.Simplex.orthogonalProjectionSpan,
    EuclideanGeometry.dist_orthogonalProjection_eq_infDist, hspan i si rfl,
    Affine.Simplex.orthogonalProjectionSpan,
    EuclideanGeometry.dist_orthogonalProjection_eq_infDist, hspan j sj rfl]
  exact infDist_bisectorLine_sightLine_eq hs hij hp

private lemma bisectorVec_opposite_eq_neg {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    {i j k l : Fin 4}
    (hpart : unitDir (fermatPoint s) (s.points i) + unitDir (fermatPoint s) (s.points j) +
      (unitDir (fermatPoint s) (s.points k) + unitDir (fermatPoint s) (s.points l)) = 0) :
    bisectorVec s k l = -bisectorVec s i j := by
  rw [bisectorVec_def, bisectorVec_def]; exact eq_neg_of_add_eq_zero_right hpart

/-- In Case (I), `bisectorVec s 2 3 = -bisectorVec s 0 1`. -/
theorem bisectorVec_23_eq_neg_01 {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) :
    bisectorVec s 2 3 = -bisectorVec s 0 1 := by
  refine bisectorVec_opposite_eq_neg ?_
  have h := sum_four_unitDir_expanded hs; abel_nf at h ⊢; exact h

/-- In Case (I), `bisectorVec s 0 3 = -bisectorVec s 1 2`. -/
theorem bisectorVec_03_eq_neg_12 {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) :
    bisectorVec s 0 3 = -bisectorVec s 1 2 := by
  refine bisectorVec_opposite_eq_neg ?_
  have h := sum_four_unitDir_expanded hs; abel_nf at h ⊢; exact h

/-- In Case (I), `bisectorVec s 1 3 = -bisectorVec s 0 2`. -/
theorem bisectorVec_13_eq_neg_02 {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) :
    bisectorVec s 1 3 = -bisectorVec s 0 2 := by
  refine bisectorVec_opposite_eq_neg ?_
  have h := sum_four_unitDir_expanded hs; abel_nf at h ⊢; exact h

private lemma inner_unit_neg_eq_neg_one {v w : EuclideanSpace ℝ (Fin 3)}
    (hv : v ≠ 0) (hw : w = -v) :
    ⟪‖v‖⁻¹ • v, ‖w‖⁻¹ • w⟫ = -1 := by
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [hw, norm_neg, smul_neg, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp [hnv]

/-- Normalized bisectors for `(0, 1)` and `(2, 3)` have inner product `-1`. -/
theorem inner_unit_bisectorVec_01_23_eq_neg_one
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s) :
    ⟪‖bisectorVec s 0 1‖⁻¹ • bisectorVec s 0 1,
        ‖bisectorVec s 2 3‖⁻¹ • bisectorVec s 2 3⟫ = -1 :=
  inner_unit_neg_eq_neg_one (bisectorVec_ne_zero hs (by decide)) (bisectorVec_23_eq_neg_01 hs)

/-- Normalized bisectors for `(1, 2)` and `(0, 3)` have inner product `-1`. -/
theorem inner_unit_bisectorVec_12_03_eq_neg_one
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s) :
    ⟪‖bisectorVec s 1 2‖⁻¹ • bisectorVec s 1 2,
        ‖bisectorVec s 0 3‖⁻¹ • bisectorVec s 0 3⟫ = -1 :=
  inner_unit_neg_eq_neg_one (bisectorVec_ne_zero hs (by decide)) (bisectorVec_03_eq_neg_12 hs)

/-- Normalized bisectors for `(0, 2)` and `(1, 3)` have inner product `-1`. -/
theorem inner_unit_bisectorVec_02_13_eq_neg_one
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s) :
    ⟪‖bisectorVec s 0 2‖⁻¹ • bisectorVec s 0 2,
        ‖bisectorVec s 1 3‖⁻¹ • bisectorVec s 1 3⟫ = -1 :=
  inner_unit_neg_eq_neg_one (bisectorVec_ne_zero hs (by decide)) (bisectorVec_13_eq_neg_02 hs)

private lemma bisectorLine_eq_of_neg {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    {i j k l : Fin 4} (hneg : bisectorVec s k l = -bisectorVec s i j) :
    bisectorLine s i j = bisectorLine s k l := by
  rw [AffineSubspace.eq_iff_direction_eq_of_mem
    (fermatPoint_mem_bisectorLine s i j) (fermatPoint_mem_bisectorLine s k l),
    direction_bisectorLine, direction_bisectorLine, hneg,
    show -bisectorVec s i j = (-1 : ℝ) • bisectorVec s i j by simp,
    Submodule.span_singleton_smul_eq (by norm_num : (-1 : ℝ) ≠ 0).isUnit]

/-- Bisecting lines for opposite edges `(0, 1)` and `(2, 3)` coincide. -/
theorem bisectorLine_01_eq_23 {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) :
    bisectorLine s 0 1 = bisectorLine s 2 3 :=
  bisectorLine_eq_of_neg (bisectorVec_23_eq_neg_01 hs)

/-- Bisecting lines for opposite edges `(1, 2)` and `(0, 3)` coincide. -/
theorem bisectorLine_12_eq_03 {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) :
    bisectorLine s 1 2 = bisectorLine s 0 3 :=
  bisectorLine_eq_of_neg (bisectorVec_03_eq_neg_12 hs)

/-- Bisecting lines for opposite edges `(0, 2)` and `(1, 3)` coincide. -/
theorem bisectorLine_02_eq_13 {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) :
    bisectorLine s 0 2 = bisectorLine s 1 3 :=
  bisectorLine_eq_of_neg (bisectorVec_13_eq_neg_02 hs)

private lemma inner_bisectorVec_shared_eq {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) (a b c : Fin 4) :
    ⟪bisectorVec s a b, bisectorVec s a c⟫ =
      1 + Real.cos (apexAngle s a b) + Real.cos (apexAngle s a c) + Real.cos (apexAngle s b c) := by
  have hne := fermatPoint_ne_vertex_of_isFermatTorricelliCase hs
  have hna : ‖unitDir (fermatPoint s) (s.points a)‖ = 1 := norm_unitDir (hne a)
  rw [bisectorVec_def, bisectorVec_def, inner_add_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, hna, one_pow,
    ← cos_apexAngle_eq_inner_unitDir hs a c,
    ← cos_apexAngle_eq_inner_unitDir hs b a,
    ← cos_apexAngle_eq_inner_unitDir hs b c, apexAngle_comm s b a]
  ring

/-- `bisectorVec s 0 1` and `bisectorVec s 1 2` are orthogonal. -/
theorem inner_bisectorVec_01_12_eq_zero {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) :
    ⟪bisectorVec s 0 1, bisectorVec s 1 2⟫ = 0 := by
  rw [bisectorVec_comm s 0 1, inner_bisectorVec_shared_eq hs 1 0 2, apexAngle_comm s 1 0,
    apexAngle_comm s 1 2, apexAngle_comm s 2 1, cos_apexAngle_12_eq_03 hs]
  linarith [one_add_cos_apexAngle_eq_zero hs]

/-- `bisectorVec s 0 1` and `bisectorVec s 0 2` are orthogonal. -/
theorem inner_bisectorVec_01_02_eq_zero {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) :
    ⟪bisectorVec s 0 1, bisectorVec s 0 2⟫ = 0 := by
  rw [inner_bisectorVec_shared_eq hs 0 1 2, cos_apexAngle_12_eq_03 hs]
  exact one_add_cos_apexAngle_eq_zero hs

/-- `bisectorVec s 1 2` and `bisectorVec s 0 2` are orthogonal. -/
theorem inner_bisectorVec_12_02_eq_zero {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) :
    ⟪bisectorVec s 1 2, bisectorVec s 0 2⟫ = 0 := by
  rw [bisectorVec_comm s 1 2, bisectorVec_comm s 0 2, inner_bisectorVec_shared_eq hs 2 1 0,
    apexAngle_comm s 2 1, apexAngle_comm s 2 0, apexAngle_comm s 1 0, cos_apexAngle_12_eq_03 hs]
  linarith [one_add_cos_apexAngle_eq_zero hs]

/-- The triple of normalized bisectors for `(0, 1)`, `(1, 2)`, and `(0, 2)` at `fermatPoint s`. -/
noncomputable def unitBisectorFrame (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![‖bisectorVec s 0 1‖⁻¹ • bisectorVec s 0 1,
    ‖bisectorVec s 1 2‖⁻¹ • bisectorVec s 1 2,
    ‖bisectorVec s 0 2‖⁻¹ • bisectorVec s 0 2]

/-- Definitional unfolding of `unitBisectorFrame`. -/
theorem unitBisectorFrame_def (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    unitBisectorFrame s =
      ![‖bisectorVec s 0 1‖⁻¹ • bisectorVec s 0 1,
        ‖bisectorVec s 1 2‖⁻¹ • bisectorVec s 1 2,
        ‖bisectorVec s 0 2‖⁻¹ • bisectorVec s 0 2] := rfl

/-- In Case (I), `unitBisectorFrame s` is an orthonormal frame in `ℝ³`. -/
theorem orthonormal_unitBisectorFrame {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hs : IsFermatTorricelliCase s) :
    Orthonormal ℝ (unitBisectorFrame s) := by
  rw [orthonormal_iff_ite, unitBisectorFrame_def]
  have hunit (i j : Fin 4) (hij : i ≠ j) :
      ‖‖bisectorVec s i j‖⁻¹ • bisectorVec s i j‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_bisectorVec_pos hs hij).ne']
  have horth (u v : EuclideanSpace ℝ (Fin 3)) (huv : ⟪u, v⟫ = 0) :
      ⟪‖u‖⁻¹ • u, ‖v‖⁻¹ • v⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, huv, mul_zero, mul_zero]
  have h01 := inner_bisectorVec_01_12_eq_zero hs
  have h02 := inner_bisectorVec_01_02_eq_zero hs
  have h12 := inner_bisectorVec_12_02_eq_zero hs
  intro a b
  fin_cases a <;> fin_cases b <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq]
  · rw [real_inner_self_eq_norm_sq, hunit 0 1 (by decide), one_pow]
  · exact horth _ _ h01
  · exact horth _ _ h02
  · rw [real_inner_comm]; exact horth _ _ h01
  · rw [real_inner_self_eq_norm_sq, hunit 1 2 (by decide), one_pow]
  · exact horth _ _ h12
  · rw [real_inner_comm]; exact horth _ _ h02
  · rw [real_inner_comm]; exact horth _ _ h12
  · rw [real_inner_self_eq_norm_sq, hunit 0 2 (by decide), one_pow]

private lemma isOrtho_bisectorLine_of_inner_eq_zero
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    {a b c d : Fin 4} (h : ⟪bisectorVec s a b, bisectorVec s c d⟫ = 0) :
    (bisectorLine s a b).direction ⟂ (bisectorLine s c d).direction := by
  rw [direction_bisectorLine, direction_bisectorLine, Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [real_inner_smul_left, real_inner_smul_right, h, mul_zero, mul_zero]

private lemma inter_bisectorLine_eq_singleton_fermatPoint
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} {a b c d : Fin 4}
    (horth : (bisectorLine s a b).direction ⟂ (bisectorLine s c d).direction) :
    ((bisectorLine s a b : Set (EuclideanSpace ℝ (Fin 3))) ∩
        (bisectorLine s c d : Set (EuclideanSpace ℝ (Fin 3)))) =
      {fermatPoint s} := by
  ext p; constructor
  · rintro ⟨hp1, hp2⟩
    have hv1 : p -ᵥ fermatPoint s ∈ (bisectorLine s a b).direction :=
      AffineSubspace.vsub_mem_direction hp1 (fermatPoint_mem_bisectorLine s a b)
    have hv2 : p -ᵥ fermatPoint s ∈ (bisectorLine s c d).direction :=
      AffineSubspace.vsub_mem_direction hp2 (fermatPoint_mem_bisectorLine s c d)
    have hv0 : p -ᵥ fermatPoint s = 0 :=
      (Submodule.disjoint_def.mp horth.disjoint) (p -ᵥ fermatPoint s) hv1 hv2
    exact Set.mem_singleton_iff.mpr (vsub_eq_zero_iff_eq.mp hv0)
  · rintro rfl
    exact ⟨fermatPoint_mem_bisectorLine s a b, fermatPoint_mem_bisectorLine s c d⟩

/-- **Fundamental property of the bisecting lines at the Fermat--Torricelli point**: in Case (I),
the six bisecting lines pair off into three coinciding lines, each of dimension `1` through
`fermatPoint s`, mutually orthogonal and meeting pairwise strictly at `{fermatPoint s}`. -/
theorem fundamental_property_bisecting_lines
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s) :
    (bisectorLine s 0 1 = bisectorLine s 2 3 ∧
      bisectorLine s 1 2 = bisectorLine s 0 3 ∧
      bisectorLine s 0 2 = bisectorLine s 1 3) ∧
    (Module.finrank ℝ (bisectorLine s 0 1).direction = 1 ∧
      Module.finrank ℝ (bisectorLine s 1 2).direction = 1 ∧
      Module.finrank ℝ (bisectorLine s 0 2).direction = 1 ∧
      fermatPoint s ∈ bisectorLine s 0 1 ∧
      fermatPoint s ∈ bisectorLine s 1 2 ∧
      fermatPoint s ∈ bisectorLine s 0 2) ∧
    ((bisectorLine s 0 1).direction ⟂ (bisectorLine s 1 2).direction ∧
      (bisectorLine s 0 1).direction ⟂ (bisectorLine s 0 2).direction ∧
      (bisectorLine s 1 2).direction ⟂ (bisectorLine s 0 2).direction) ∧
    ((bisectorLine s 0 1 : Set (EuclideanSpace ℝ (Fin 3))) ∩
        (bisectorLine s 1 2 : Set (EuclideanSpace ℝ (Fin 3))) = {fermatPoint s} ∧
      (bisectorLine s 0 1 : Set (EuclideanSpace ℝ (Fin 3))) ∩
        (bisectorLine s 0 2 : Set (EuclideanSpace ℝ (Fin 3))) = {fermatPoint s} ∧
      (bisectorLine s 1 2 : Set (EuclideanSpace ℝ (Fin 3))) ∩
        (bisectorLine s 0 2 : Set (EuclideanSpace ℝ (Fin 3))) = {fermatPoint s}) := by
  have ho01_12 : (bisectorLine s 0 1).direction ⟂ (bisectorLine s 1 2).direction :=
    isOrtho_bisectorLine_of_inner_eq_zero (inner_bisectorVec_01_12_eq_zero hs)
  have ho01_02 : (bisectorLine s 0 1).direction ⟂ (bisectorLine s 0 2).direction :=
    isOrtho_bisectorLine_of_inner_eq_zero (inner_bisectorVec_01_02_eq_zero hs)
  have ho12_02 : (bisectorLine s 1 2).direction ⟂ (bisectorLine s 0 2).direction :=
    isOrtho_bisectorLine_of_inner_eq_zero (inner_bisectorVec_12_02_eq_zero hs)
  refine ⟨⟨bisectorLine_01_eq_23 hs, bisectorLine_12_eq_03 hs, bisectorLine_02_eq_13 hs⟩,
    ⟨finrank_direction_bisectorLine hs (by decide),
      finrank_direction_bisectorLine hs (by decide),
      finrank_direction_bisectorLine hs (by decide),
      fermatPoint_mem_bisectorLine s 0 1,
      fermatPoint_mem_bisectorLine s 1 2,
      fermatPoint_mem_bisectorLine s 0 2⟩,
    ⟨ho01_12, ho01_02, ho12_02⟩,
    ⟨inter_bisectorLine_eq_singleton_fermatPoint ho01_12,
      inter_bisectorLine_eq_singleton_fermatPoint ho01_02,
      inter_bisectorLine_eq_singleton_fermatPoint ho12_02⟩⟩

/-! ### 3. Concrete Evaluation on the Regular Tetrahedron -/

private lemma norm_regTet_point (i : Fin 4) :
    ‖EuclideanGeometry.regularTetrahedron.points i‖ = Real.sqrt 3 := by
  have hsq : ‖EuclideanGeometry.regularTetrahedron.points i‖ ^ 2 = Real.sqrt 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
    fin_cases i <;> simp <;> norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma unitDir_regTet (i : Fin 4) :
    unitDir (fermatPoint EuclideanGeometry.regularTetrahedron)
        (EuclideanGeometry.regularTetrahedron.points i) =
      (Real.sqrt 3)⁻¹ • EuclideanGeometry.regularTetrahedron.points i := by
  rw [fermatPoint_regularTetrahedron, unitDir_def, sub_zero, norm_regTet_point i]

/-- On `EuclideanGeometry.regularTetrahedron`, `bisectorVec` for `(0, 1)` equals
`(2 / √3) • e₀`. -/
theorem bisectorVec_regularTetrahedron_01 :
    bisectorVec EuclideanGeometry.regularTetrahedron 0 1 =
      (2 / Real.sqrt 3) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  rw [bisectorVec_def, unitDir_regTet 0, unitDir_regTet 1, ← smul_add]
  ext c; fin_cases c <;> simp [div_eq_inv_mul]; ring

/-- On `EuclideanGeometry.regularTetrahedron`, `bisectorVec` for `(1, 2)` equals
`(-2 / √3) • e₂`. -/
theorem bisectorVec_regularTetrahedron_12 :
    bisectorVec EuclideanGeometry.regularTetrahedron 1 2 =
      (-(2 / Real.sqrt 3)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  rw [bisectorVec_def, unitDir_regTet 1, unitDir_regTet 2, ← smul_add]
  ext c; fin_cases c <;> simp [div_eq_inv_mul]; ring

/-- On `EuclideanGeometry.regularTetrahedron`, `bisectorVec` for `(0, 2)` equals
`(2 / √3) • e₁`. -/
theorem bisectorVec_regularTetrahedron_02 :
    bisectorVec EuclideanGeometry.regularTetrahedron 0 2 =
      (2 / Real.sqrt 3) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  rw [bisectorVec_def, unitDir_regTet 0, unitDir_regTet 2, ← smul_add]
  ext c; fin_cases c <;> simp [div_eq_inv_mul]; ring

/-- On `EuclideanGeometry.regularTetrahedron`, `unitBisectorFrame` equals `(e₀, -e₂, e₁)`. -/
theorem unitBisectorFrame_regularTetrahedron :
    unitBisectorFrame EuclideanGeometry.regularTetrahedron 0 =
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∧
      unitBisectorFrame EuclideanGeometry.regularTetrahedron 1 =
        -EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∧
      unitBisectorFrame EuclideanGeometry.regularTetrahedron 2 =
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  have hc_pos : 0 < 2 / Real.sqrt 3 := by positivity
  have hnorm_single (k : Fin 3) : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  have hpos_unit (k : Fin 3) :
      ‖(2 / Real.sqrt 3) • EuclideanSpace.single k (1 : ℝ)‖⁻¹ •
          ((2 / Real.sqrt 3) • EuclideanSpace.single k (1 : ℝ)) =
        EuclideanSpace.single k (1 : ℝ) := by
    rw [norm_smul, hnorm_single k, mul_one, Real.norm_of_nonneg hc_pos.le, smul_smul,
      inv_mul_cancel₀ hc_pos.ne', one_smul]
  have hneg_unit (k : Fin 3) :
      ‖(-(2 / Real.sqrt 3)) • EuclideanSpace.single k (1 : ℝ)‖⁻¹ •
          ((-(2 / Real.sqrt 3)) • EuclideanSpace.single k (1 : ℝ)) =
        -EuclideanSpace.single k (1 : ℝ) := by
    rw [norm_smul, hnorm_single k, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hc_pos,
      smul_smul, mul_neg, inv_mul_cancel₀ hc_pos.ne', neg_smul, one_smul]
  rw [unitBisectorFrame_def]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Matrix.cons_val_zero, bisectorVec_regularTetrahedron_01] using hpos_unit 0
  · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, bisectorVec_regularTetrahedron_12]
      using hneg_unit 2
  · simpa only [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      bisectorVec_regularTetrahedron_02] using hpos_unit 1

/-- On `EuclideanGeometry.regularTetrahedron`, the three bisecting lines coincide with the three
coordinate axes in `ℝ³`. -/
theorem bisectorLine_regularTetrahedron_eq_axes :
    bisectorLine EuclideanGeometry.regularTetrahedron 0 1 =
        line[ℝ, (0 : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 0 1] ∧
      bisectorLine EuclideanGeometry.regularTetrahedron 0 2 =
        line[ℝ, (0 : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 1 1] ∧
      bisectorLine EuclideanGeometry.regularTetrahedron 1 2 =
        line[ℝ, (0 : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 2 1] := by
  have hline (i j : Fin 4) (k : Fin 3) (c : ℝ) (hc : c ≠ 0)
      (hv : bisectorVec EuclideanGeometry.regularTetrahedron i j =
        c • EuclideanSpace.single k (1 : ℝ)) :
      bisectorLine EuclideanGeometry.regularTetrahedron i j =
        line[ℝ, (0 : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single k 1] := by
    have h0_left : (0 : EuclideanSpace ℝ (Fin 3)) ∈
        bisectorLine EuclideanGeometry.regularTetrahedron i j := by
      rw [← fermatPoint_regularTetrahedron]
      exact fermatPoint_mem_bisectorLine EuclideanGeometry.regularTetrahedron i j
    have h0_right : (0 : EuclideanSpace ℝ (Fin 3)) ∈
        line[ℝ, (0 : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single k 1] :=
      left_mem_affineSpan_pair ℝ _ _
    rw [AffineSubspace.eq_iff_direction_eq_of_mem h0_left h0_right, direction_bisectorLine, hv,
      direction_affineSpan, vectorSpan_pair_rev, vsub_eq_sub, sub_zero,
      Submodule.span_singleton_smul_eq hc.isUnit]
  have hc_pos : (2 / Real.sqrt 3 : ℝ) ≠ 0 := by positivity
  exact ⟨hline 0 1 0 (2 / Real.sqrt 3) hc_pos bisectorVec_regularTetrahedron_01,
    hline 0 2 1 (2 / Real.sqrt 3) hc_pos bisectorVec_regularTetrahedron_02,
    hline 1 2 2 (-(2 / Real.sqrt 3)) (neg_ne_zero.mpr hc_pos) bisectorVec_regularTetrahedron_12⟩

/-! ### 4. Six-Ray Spatial Cosine Formula and Regular-Tetrahedron Counterexample -/

/-- The Gram-determinant factor
$1 + \cos(2\alpha_{12}) + \cos(2\alpha_{1i}) + \cos(2\alpha_{2i}) -
4 \cos\alpha_{12}\cos\alpha_{1i}\cos\alpha_{2i}$. -/
noncomputable def angle304Factor (α₁₂ α₁ᵢ α₂ᵢ : ℝ) : ℝ :=
  1 + Real.cos (2 * α₁₂) + Real.cos (2 * α₁ᵢ) + Real.cos (2 * α₂ᵢ) -
    4 * Real.cos α₁₂ * Real.cos α₁ᵢ * Real.cos α₂ᵢ

/-- Definitional unfolding of `angle304Factor`. -/
theorem angle304Factor_def (α₁₂ α₁ᵢ α₂ᵢ : ℝ) :
    angle304Factor α₁₂ α₁ᵢ α₂ᵢ =
      1 + Real.cos (2 * α₁₂) + Real.cos (2 * α₁ᵢ) + Real.cos (2 * α₂ᵢ) -
        4 * Real.cos α₁₂ * Real.cos α₁ᵢ * Real.cos α₂ᵢ := rfl

/-- The positive square root $b \ge 0$ in the spatial four-ray cosine formula. -/
noncomputable def angle304AuxB (p₀ : EuclideanSpace ℝ (Fin 3))
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt
    (angle304Factor (∠ (p 0) p₀ (p 1)) (∠ (p 0) p₀ (p 2)) (∠ (p 1) p₀ (p 2)) *
      angle304Factor (∠ (p 0) p₀ (p 1)) (∠ (p 0) p₀ (p 3)) (∠ (p 1) p₀ (p 3)))

/-- Definitional unfolding of `angle304AuxB`. -/
theorem angle304AuxB_def (p₀ : EuclideanSpace ℝ (Fin 3))
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    angle304AuxB p₀ p =
      Real.sqrt
        (angle304Factor (∠ (p 0) p₀ (p 1)) (∠ (p 0) p₀ (p 2)) (∠ (p 1) p₀ (p 2)) *
          angle304Factor (∠ (p 0) p₀ (p 1)) (∠ (p 0) p₀ (p 3)) (∠ (p 1) p₀ (p 3))) := rfl

/-- The `+b` branch of the spatial four-ray cosine formula for
$\cos \angle (p\,2)\, p_0\, (p\,3)$. -/
noncomputable def angle304PlusRHS (p₀ : EuclideanSpace ℝ (Fin 3))
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 4) *
      (4 * Real.cos (∠ (p 0) p₀ (p 2)) *
          (Real.cos (∠ (p 0) p₀ (p 3)) -
            Real.cos (∠ (p 0) p₀ (p 1)) * Real.cos (∠ (p 1) p₀ (p 3))) +
        2 * (angle304AuxB p₀ p +
          2 * Real.cos (∠ (p 1) p₀ (p 2)) *
            (-Real.cos (∠ (p 0) p₀ (p 1)) * Real.cos (∠ (p 0) p₀ (p 3)) +
              Real.cos (∠ (p 1) p₀ (p 3))))) *
    ((Real.sin (∠ (p 0) p₀ (p 1)))⁻¹) ^ 2

/-- Definitional unfolding of `angle304PlusRHS`. -/
theorem angle304PlusRHS_def (p₀ : EuclideanSpace ℝ (Fin 3))
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    angle304PlusRHS p₀ p =
      (1 / 4) *
          (4 * Real.cos (∠ (p 0) p₀ (p 2)) *
              (Real.cos (∠ (p 0) p₀ (p 3)) -
                Real.cos (∠ (p 0) p₀ (p 1)) * Real.cos (∠ (p 1) p₀ (p 3))) +
            2 * (angle304AuxB p₀ p +
              2 * Real.cos (∠ (p 1) p₀ (p 2)) *
                (-Real.cos (∠ (p 0) p₀ (p 1)) * Real.cos (∠ (p 0) p₀ (p 3)) +
                  Real.cos (∠ (p 1) p₀ (p 3))))) *
        ((Real.sin (∠ (p 0) p₀ (p 1)))⁻¹) ^ 2 := rfl

/-- The `-b` branch of the spatial four-ray cosine formula for
$\cos \angle (p\,2)\, p_0\, (p\,3)$. -/
noncomputable def angle304MinusRHS (p₀ : EuclideanSpace ℝ (Fin 3))
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 4) *
      (4 * Real.cos (∠ (p 0) p₀ (p 2)) *
          (Real.cos (∠ (p 0) p₀ (p 3)) -
            Real.cos (∠ (p 0) p₀ (p 1)) * Real.cos (∠ (p 1) p₀ (p 3))) +
        2 * (-angle304AuxB p₀ p +
          2 * Real.cos (∠ (p 1) p₀ (p 2)) *
            (-Real.cos (∠ (p 0) p₀ (p 1)) * Real.cos (∠ (p 0) p₀ (p 3)) +
              Real.cos (∠ (p 1) p₀ (p 3))))) *
    ((Real.sin (∠ (p 0) p₀ (p 1)))⁻¹) ^ 2

/-- Definitional unfolding of `angle304MinusRHS`. -/
theorem angle304MinusRHS_def (p₀ : EuclideanSpace ℝ (Fin 3))
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    angle304MinusRHS p₀ p =
      (1 / 4) *
          (4 * Real.cos (∠ (p 0) p₀ (p 2)) *
              (Real.cos (∠ (p 0) p₀ (p 3)) -
                Real.cos (∠ (p 0) p₀ (p 1)) * Real.cos (∠ (p 1) p₀ (p 3))) +
            2 * (-angle304AuxB p₀ p +
              2 * Real.cos (∠ (p 1) p₀ (p 2)) *
                (-Real.cos (∠ (p 0) p₀ (p 1)) * Real.cos (∠ (p 0) p₀ (p 3)) +
                  Real.cos (∠ (p 1) p₀ (p 3))))) *
        ((Real.sin (∠ (p 0) p₀ (p 1)))⁻¹) ^ 2 := rfl

/-- Normal vector `(q - p₀) × (r - p₀)` to the plane spanned by `p₀`, `q`, `r` in `ℝ³`. -/
noncomputable def planeNormal (p₀ q r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((q - p₀).ofLp ⨯₃ (r - p₀).ofLp)

/-- Definitional unfolding of `planeNormal`. -/
theorem planeNormal_def (p₀ q r : EuclideanSpace ℝ (Fin 3)) :
    planeNormal p₀ q r = WithLp.toLp 2 ((q - p₀).ofLp ⨯₃ (r - p₀).ofLp) := rfl

/-- `planeNormal p₀ q r` is orthogonal to `q - p₀`. -/
@[simp]
theorem inner_planeNormal_left (p₀ q r : EuclideanSpace ℝ (Fin 3)) :
    ⟪q - p₀, planeNormal p₀ q r⟫ = 0 := by
  rw [planeNormal_def, EuclideanSpace.inner_eq_star_dotProduct]
  change ((q - p₀).ofLp ⨯₃ (r - p₀).ofLp) ⬝ᵥ (q - p₀).ofLp = 0
  rw [dotProduct_comm, dot_self_cross]

/-- `planeNormal p₀ q r` is orthogonal to `r - p₀`. -/
@[simp]
theorem inner_planeNormal_right (p₀ q r : EuclideanSpace ℝ (Fin 3)) :
    ⟪r - p₀, planeNormal p₀ q r⟫ = 0 := by
  rw [planeNormal_def, EuclideanSpace.inner_eq_star_dotProduct]
  change ((q - p₀).ofLp ⨯₃ (r - p₀).ofLp) ⬝ᵥ (r - p₀).ofLp = 0
  rw [dotProduct_comm, dot_cross_self]

/-- When `{p₀, q, r}` is not collinear, `planeNormal p₀ q r` is nonzero. -/
theorem planeNormal_ne_zero_of_not_collinear {p₀ q r : EuclideanSpace ℝ (Fin 3)}
    (hnc : ¬ Collinear ℝ ({p₀, q, r} : Set (EuclideanSpace ℝ (Fin 3)))) :
    planeNormal p₀ q r ≠ 0 := by
  have hnc' : ¬ Collinear ℝ ({q, p₀, r} : Set (EuclideanSpace ℝ (Fin 3))) := by
    rwa [Set.insert_comm] at hnc
  have hq : q ≠ p₀ := fun h ↦ hnc' (by subst h; simpa using collinear_pair ℝ q r)
  have hr : r ≠ p₀ := fun h ↦ hnc' (by subst h; simpa using collinear_pair ℝ q r)
  have hsin : Real.sin (∠ q p₀ r) ≠ 0 := EuclideanGeometry.sin_ne_zero_of_not_collinear hnc'
  have hnorm_sq :
      ‖planeNormal p₀ q r‖ ^ 2 = (‖q - p₀‖ * ‖r - p₀‖ * Real.sin (∠ q p₀ r)) ^ 2 := by
    rw [planeNormal_def, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    change ((q - p₀).ofLp ⨯₃ (r - p₀).ofLp) ⬝ᵥ ((q - p₀).ofLp ⨯₃ (r - p₀).ofLp) = _
    rw [cross_dot_cross]
    have hqq : (q - p₀).ofLp ⬝ᵥ (q - p₀).ofLp = ‖q - p₀‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; rfl
    have hrr : (r - p₀).ofLp ⬝ᵥ (r - p₀).ofLp = ‖r - p₀‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; rfl
    have hqr : (q - p₀).ofLp ⬝ᵥ (r - p₀).ofLp = ‖q - p₀‖ * ‖r - p₀‖ * Real.cos (∠ q p₀ r) := by
      have hinner : ⟪q - p₀, r - p₀⟫ = ‖q - p₀‖ * ‖r - p₀‖ * Real.cos (∠ q p₀ r) := by
        rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
          ← InnerProductGeometry.cos_angle_mul_norm_mul_norm]
        ring
      rw [← hinner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
    have hrq : (r - p₀).ofLp ⬝ᵥ (q - p₀).ofLp = ‖q - p₀‖ * ‖r - p₀‖ * Real.cos (∠ q p₀ r) := by
      rw [dotProduct_comm, hqr]
    rw [hqq, hrr, hqr, hrq]
    linear_combination (‖q - p₀‖ ^ 2 * ‖r - p₀‖ ^ 2) * (Real.sin_sq_add_cos_sq (∠ q p₀ r)).symm
  have hpos : 0 < ‖planeNormal p₀ q r‖ ^ 2 := by
    rw [hnorm_sq]
    exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq)) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hr))) hsin)
  exact norm_ne_zero_iff.mp (sq_pos_iff.mp hpos)

private lemma angle304Factor_eq_poly (α₁₂ α₁ᵢ α₂ᵢ : ℝ) :
    angle304Factor α₁₂ α₁ᵢ α₂ᵢ =
      -2 * (1 - Real.cos α₁₂ ^ 2 - Real.cos α₁ᵢ ^ 2 - Real.cos α₂ᵢ ^ 2 +
        2 * Real.cos α₁₂ * Real.cos α₁ᵢ * Real.cos α₂ᵢ) := by
  rw [angle304Factor_def, Real.cos_two_mul α₁₂, Real.cos_two_mul α₁ᵢ, Real.cos_two_mul α₂ᵢ]
  ring

private lemma triple_product_sq_eq (u v w : Fin 3 → ℝ) :
    (w ⬝ᵥ u ⨯₃ v) ^ 2 =
      (u ⬝ᵥ u) * (v ⬝ᵥ v) * (w ⬝ᵥ w) + 2 * (u ⬝ᵥ v) * (u ⬝ᵥ w) * (v ⬝ᵥ w) -
        (u ⬝ᵥ u) * (v ⬝ᵥ w) ^ 2 - (v ⬝ᵥ v) * (u ⬝ᵥ w) ^ 2 - (w ⬝ᵥ w) * (u ⬝ᵥ v) ^ 2 := by
  simp_rw [cross_apply, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]
  ring

private lemma unitDir_dot_self {p₀ q : EuclideanSpace ℝ (Fin 3)} (hq : q ≠ p₀) :
    (unitDir p₀ q).ofLp ⬝ᵥ (unitDir p₀ q).ofLp = 1 := by
  have h1 : ⟪unitDir p₀ q, unitDir p₀ q⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_unitDir hq.symm, one_pow]
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
  simpa using h1

private lemma unitDir_dot_eq_cos {p₀ q r : EuclideanSpace ℝ (Fin 3)} (hq : q ≠ p₀) (hr : r ≠ p₀) :
    (unitDir p₀ q).ofLp ⬝ᵥ (unitDir p₀ r).ofLp = Real.cos (∠ q p₀ r) := by
  have h := inner_unitDir_eq_cos_angle hq.symm hr.symm
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  simpa using h

private lemma angle304Factor_eq_neg_two_mul_sq {p₀ : EuclideanSpace ℝ (Fin 3)}
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hp0 : p 0 ≠ p₀) (hp1 : p 1 ≠ p₀)
    {k : Fin 4} (hpk : p k ≠ p₀) :
    angle304Factor (∠ (p 0) p₀ (p 1)) (∠ (p 0) p₀ (p k)) (∠ (p 1) p₀ (p k)) =
      -2 * ((unitDir p₀ (p k)).ofLp ⬝ᵥ
        ((unitDir p₀ (p 0)).ofLp ⨯₃ (unitDir p₀ (p 1)).ofLp)) ^ 2 := by
  rw [angle304Factor_eq_poly, triple_product_sq_eq,
    unitDir_dot_self hp0, unitDir_dot_self hp1, unitDir_dot_self hpk,
    unitDir_dot_eq_cos hp0 hp1, unitDir_dot_eq_cos hp0 hpk, unitDir_dot_eq_cos hp1 hpk]
  ring

/-- The radicand inside `angle304AuxB` is nonnegative whenever all four rays are nondegenerate. -/
theorem angle304Radicand_nonneg (p₀ : EuclideanSpace ℝ (Fin 3))
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hp0 : p 0 ≠ p₀) (hp1 : p 1 ≠ p₀) (hp2 : p 2 ≠ p₀) (hp3 : p 3 ≠ p₀) :
    0 ≤ angle304Factor (∠ (p 0) p₀ (p 1)) (∠ (p 0) p₀ (p 2)) (∠ (p 1) p₀ (p 2)) *
      angle304Factor (∠ (p 0) p₀ (p 1)) (∠ (p 0) p₀ (p 3)) (∠ (p 1) p₀ (p 3)) := by
  rw [angle304Factor_eq_neg_two_mul_sq hp0 hp1 hp2, angle304Factor_eq_neg_two_mul_sq hp0 hp1 hp3]
  rw [show (-2 * ((unitDir p₀ (p 2)).ofLp ⬝ᵥ
        ((unitDir p₀ (p 0)).ofLp ⨯₃ (unitDir p₀ (p 1)).ofLp)) ^ 2) *
      (-2 * ((unitDir p₀ (p 3)).ofLp ⬝ᵥ
        ((unitDir p₀ (p 0)).ofLp ⨯₃ (unitDir p₀ (p 1)).ofLp)) ^ 2) =
      4 * (((unitDir p₀ (p 2)).ofLp ⬝ᵥ
        ((unitDir p₀ (p 0)).ofLp ⨯₃ (unitDir p₀ (p 1)).ofLp)) ^ 2 *
        ((unitDir p₀ (p 3)).ofLp ⬝ᵥ
        ((unitDir p₀ (p 0)).ofLp ⨯₃ (unitDir p₀ (p 1)).ofLp)) ^ 2) by ring]
  positivity

private lemma auxB_eq_two_abs_triple {p₀ : EuclideanSpace ℝ (Fin 3)}
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hp0 : p 0 ≠ p₀) (hp1 : p 1 ≠ p₀) (hp2 : p 2 ≠ p₀) (hp3 : p 3 ≠ p₀) :
    let d₂ := (unitDir p₀ (p 2)).ofLp ⬝ᵥ ((unitDir p₀ (p 0)).ofLp ⨯₃ (unitDir p₀ (p 1)).ofLp)
    let d₃ := (unitDir p₀ (p 3)).ofLp ⬝ᵥ ((unitDir p₀ (p 0)).ofLp ⨯₃ (unitDir p₀ (p 1)).ofLp)
    angle304AuxB p₀ p = 2 * |d₂ * d₃| := by
  intro d₂ d₃
  rw [angle304AuxB_def, angle304Factor_eq_neg_two_mul_sq hp0 hp1 hp2,
    angle304Factor_eq_neg_two_mul_sq hp0 hp1 hp3]
  have hprod : (-2 * d₂ ^ 2) * (-2 * d₃ ^ 2) = (2 * (d₂ * d₃)) ^ 2 := by ring
  rw [hprod, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by positivity)]

private lemma sin_sq_mul_cos_23_eq {p₀ : EuclideanSpace ℝ (Fin 3)}
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hp0 : p 0 ≠ p₀) (hp1 : p 1 ≠ p₀) (hp2 : p 2 ≠ p₀) (hp3 : p 3 ≠ p₀) :
    let u₀ := (unitDir p₀ (p 0)).ofLp
    let u₁ := (unitDir p₀ (p 1)).ofLp
    let u₂ := (unitDir p₀ (p 2)).ofLp
    let u₃ := (unitDir p₀ (p 3)).ofLp
    Real.sin (∠ (p 0) p₀ (p 1)) ^ 2 * Real.cos (∠ (p 2) p₀ (p 3)) =
      Real.cos (∠ (p 0) p₀ (p 2)) *
          (Real.cos (∠ (p 0) p₀ (p 3)) -
            Real.cos (∠ (p 0) p₀ (p 1)) * Real.cos (∠ (p 1) p₀ (p 3))) +
        Real.cos (∠ (p 1) p₀ (p 2)) *
          (-Real.cos (∠ (p 0) p₀ (p 1)) * Real.cos (∠ (p 0) p₀ (p 3)) +
            Real.cos (∠ (p 1) p₀ (p 3))) +
        (u₂ ⬝ᵥ (u₀ ⨯₃ u₁)) * (u₃ ⬝ᵥ (u₀ ⨯₃ u₁)) := by
  intro u₀ u₁ u₂ u₃
  let n := u₀ ⨯₃ u₁
  have hnn : n ⬝ᵥ n = Real.sin (∠ (p 0) p₀ (p 1)) ^ 2 := by
    dsimp only [n]
    rw [cross_dot_cross, unitDir_dot_self hp0, unitDir_dot_self hp1, dotProduct_comm u₁ u₀,
      unitDir_dot_eq_cos hp0 hp1]
    linarith [Real.sin_sq_add_cos_sq (∠ (p 0) p₀ (p 1))]
  have hlhs : (n ⨯₃ u₂) ⬝ᵥ (n ⨯₃ u₃) =
      Real.sin (∠ (p 0) p₀ (p 1)) ^ 2 * Real.cos (∠ (p 2) p₀ (p 3)) -
        (u₂ ⬝ᵥ n) * (u₃ ⬝ᵥ n) := by
    rw [cross_dot_cross, hnn, unitDir_dot_eq_cos hp2 hp3, dotProduct_comm n u₃]
    ring
  have hexp (u : Fin 3 → ℝ) : n ⨯₃ u = (u₀ ⬝ᵥ u) • u₁ - (u₁ ⬝ᵥ u) • u₀ :=
    cross_cross_eq_smul_sub_smul u₀ u₁ u
  have hrhs : (n ⨯₃ u₂) ⬝ᵥ (n ⨯₃ u₃) =
      Real.cos (∠ (p 0) p₀ (p 2)) *
          (Real.cos (∠ (p 0) p₀ (p 3)) -
            Real.cos (∠ (p 0) p₀ (p 1)) * Real.cos (∠ (p 1) p₀ (p 3))) +
        Real.cos (∠ (p 1) p₀ (p 2)) *
          (-Real.cos (∠ (p 0) p₀ (p 1)) * Real.cos (∠ (p 0) p₀ (p 3)) +
            Real.cos (∠ (p 1) p₀ (p 3))) := by
    rw [hexp u₂, hexp u₃, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
      unitDir_dot_self hp0, unitDir_dot_self hp1, dotProduct_comm u₁ u₀,
      unitDir_dot_eq_cos hp0 hp1, unitDir_dot_eq_cos hp0 hp2, unitDir_dot_eq_cos hp0 hp3,
      unitDir_dot_eq_cos hp1 hp2, unitDir_dot_eq_cos hp1 hp3]
    ring
  linarith

private lemma extract_non_collinear_triple {p₀ q r : EuclideanSpace ℝ (Fin 3)}
    (hnc : ¬ Collinear ℝ ({p₀, q, r} : Set (EuclideanSpace ℝ (Fin 3)))) :
    q ≠ p₀ ∧ r ≠ p₀ ∧ Real.sin (∠ q p₀ r) ≠ 0 := by
  have hnc' : ¬ Collinear ℝ ({q, p₀, r} : Set (EuclideanSpace ℝ (Fin 3))) := by
    rwa [Set.insert_comm] at hnc
  exact ⟨fun h ↦ hnc' (by subst h; simpa using collinear_pair ℝ q r),
    fun h ↦ hnc' (by subst h; simpa using collinear_pair ℝ q r),
    EuclideanGeometry.sin_ne_zero_of_not_collinear hnc'⟩

private lemma inner_planeNormal_eq_scaled_dot (p₀ : EuclideanSpace ℝ (Fin 3))
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (k : Fin 4) :
    ⟪p k - p₀, planeNormal p₀ (p 0) (p 1)⟫ =
      ‖p 0 - p₀‖ * ‖p 1 - p₀‖ * ‖p k - p₀‖ *
        ((unitDir p₀ (p k)).ofLp ⬝ᵥ ((unitDir p₀ (p 0)).ofLp ⨯₃ (unitDir p₀ (p 1)).ofLp)) := by
  have hvec (q : EuclideanSpace ℝ (Fin 3)) : q - p₀ = ‖q - p₀‖ • unitDir p₀ q := by
    rw [← dist_eq_norm, dist_comm, dist_smul_unitDir]
  have hn_scale : planeNormal p₀ (p 0) (p 1) =
      (‖p 0 - p₀‖ * ‖p 1 - p₀‖) •
        WithLp.toLp 2 ((unitDir p₀ (p 0)).ofLp ⨯₃ (unitDir p₀ (p 1)).ofLp) := by
    rw [planeNormal_def]
    conv_lhs => rw [hvec (p 0), hvec (p 1)]
    ext c; fin_cases c <;> simp [cross_apply] <;> ring
  conv_lhs => rw [hvec (p k), hn_scale]
  rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
  change ‖p k - p₀‖ * ((‖p 0 - p₀‖ * ‖p 1 - p₀‖) *
    (((unitDir p₀ (p 0)).ofLp ⨯₃ (unitDir p₀ (p 1)).ofLp) ⬝ᵥ (unitDir p₀ (p k)).ofLp)) = _
  rw [dotProduct_comm]
  ring

private lemma inner_planeNormal_mul_eq (p₀ : EuclideanSpace ℝ (Fin 3))
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    ⟪p 2 - p₀, planeNormal p₀ (p 0) (p 1)⟫ * ⟪p 3 - p₀, planeNormal p₀ (p 0) (p 1)⟫ =
      (‖p 0 - p₀‖ ^ 2 * ‖p 1 - p₀‖ ^ 2 * ‖p 2 - p₀‖ * ‖p 3 - p₀‖) *
        (((unitDir p₀ (p 2)).ofLp ⬝ᵥ ((unitDir p₀ (p 0)).ofLp ⨯₃ (unitDir p₀ (p 1)).ofLp)) *
          ((unitDir p₀ (p 3)).ofLp ⬝ᵥ ((unitDir p₀ (p 0)).ofLp ⨯₃ (unitDir p₀ (p 1)).ofLp))) := by
  rw [inner_planeNormal_eq_scaled_dot p₀ p 2, inner_planeNormal_eq_scaled_dot p₀ p 3]
  ring

private lemma scale_factor_pos_of_ne {p₀ : EuclideanSpace ℝ (Fin 3)}
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hp0 : p 0 ≠ p₀) (hp1 : p 1 ≠ p₀) (hp2 : p 2 ≠ p₀) (hp3 : p 3 ≠ p₀) :
    0 < ‖p 0 - p₀‖ ^ 2 * ‖p 1 - p₀‖ ^ 2 * ‖p 2 - p₀‖ * ‖p 3 - p₀‖ := by
  have hn0 : 0 < ‖p 0 - p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp0)
  have hn1 : 0 < ‖p 1 - p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp1)
  have hn2 : 0 < ‖p 2 - p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp2)
  have hn3 : 0 < ‖p 3 - p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp3)
  positivity

private lemma cos_angle304_branch_aux {p₀ : EuclideanSpace ℝ (Fin 3)}
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hnc : ¬ Collinear ℝ ({p₀, p 0, p 1} : Set (EuclideanSpace ℝ (Fin 3))))
    (hp2 : p 2 ≠ p₀) (hp3 : p 3 ≠ p₀) (sgn : ℝ)
    (hsgn : sgn * angle304AuxB p₀ p =
      2 * (((unitDir p₀ (p 2)).ofLp ⬝ᵥ
          ((unitDir p₀ (p 0)).ofLp ⨯₃ (unitDir p₀ (p 1)).ofLp)) *
        ((unitDir p₀ (p 3)).ofLp ⬝ᵥ
          ((unitDir p₀ (p 0)).ofLp ⨯₃ (unitDir p₀ (p 1)).ofLp)))) :
    Real.cos (∠ (p 2) p₀ (p 3)) =
      (1 / 4) * (4 * Real.cos (∠ (p 0) p₀ (p 2)) *
          (Real.cos (∠ (p 0) p₀ (p 3)) -
            Real.cos (∠ (p 0) p₀ (p 1)) * Real.cos (∠ (p 1) p₀ (p 3))) +
        2 * (sgn * angle304AuxB p₀ p +
          2 * Real.cos (∠ (p 1) p₀ (p 2)) *
            (-Real.cos (∠ (p 0) p₀ (p 1)) * Real.cos (∠ (p 0) p₀ (p 3)) +
              Real.cos (∠ (p 1) p₀ (p 3))))) *
        ((Real.sin (∠ (p 0) p₀ (p 1)))⁻¹) ^ 2 := by
  obtain ⟨hp0, hp1, hsin⟩ := extract_non_collinear_triple hnc
  have hmain := sin_sq_mul_cos_23_eq hp0 hp1 hp2 hp3
  dsimp only at hmain
  have hnum :
      (1 / 4) * (4 * Real.cos (∠ (p 0) p₀ (p 2)) *
          (Real.cos (∠ (p 0) p₀ (p 3)) -
            Real.cos (∠ (p 0) p₀ (p 1)) * Real.cos (∠ (p 1) p₀ (p 3))) +
        2 * (sgn * angle304AuxB p₀ p +
          2 * Real.cos (∠ (p 1) p₀ (p 2)) *
            (-Real.cos (∠ (p 0) p₀ (p 1)) * Real.cos (∠ (p 0) p₀ (p 3)) +
              Real.cos (∠ (p 1) p₀ (p 3))))) =
        Real.sin (∠ (p 0) p₀ (p 1)) ^ 2 * Real.cos (∠ (p 2) p₀ (p 3)) := by
    rw [hsgn]; linarith
  rw [hnum, inv_pow]
  field_simp [hsin]

/-- **Sharp same-side spatial four-ray cosine formula**: when `p 2 - p₀` and `p 3 - p₀` lie on
the same side of (or on) the plane spanned by `p₀`, `p 0`, `p 1`, `Real.cos (∠ (p 2) p₀ (p 3))`
equals `angle304PlusRHS p₀ p`. -/
theorem cos_angle304_eq_plus_of_sameSide {p₀ : EuclideanSpace ℝ (Fin 3)}
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hnc : ¬ Collinear ℝ ({p₀, p 0, p 1} : Set (EuclideanSpace ℝ (Fin 3))))
    (hp2 : p 2 ≠ p₀) (hp3 : p 3 ≠ p₀)
    (hsame : 0 ≤ ⟪p 2 - p₀, planeNormal p₀ (p 0) (p 1)⟫ *
      ⟪p 3 - p₀, planeNormal p₀ (p 0) (p 1)⟫) :
    Real.cos (∠ (p 2) p₀ (p 3)) = angle304PlusRHS p₀ p := by
  obtain ⟨hp0, hp1, _⟩ := extract_non_collinear_triple hnc
  rw [inner_planeNormal_mul_eq] at hsame
  have hd := nonneg_of_mul_nonneg_right hsame (scale_factor_pos_of_ne hp0 hp1 hp2 hp3)
  have hb := auxB_eq_two_abs_triple hp0 hp1 hp2 hp3
  dsimp only at hb
  rw [abs_of_nonneg hd] at hb
  rw [angle304PlusRHS_def]
  have hbr := cos_angle304_branch_aux hnc hp2 hp3 1 (by rw [one_mul, hb])
  simpa only [one_mul] using hbr

/-- **Sharp opposite-side spatial four-ray cosine formula**: when `p 2 - p₀` and `p 3 - p₀` lie on
opposite sides of (or on) the plane spanned by `p₀`, `p 0`, `p 1`, `Real.cos (∠ (p 2) p₀ (p 3))`
equals `angle304MinusRHS p₀ p`. -/
theorem cos_angle304_eq_minus_of_oppositeSide {p₀ : EuclideanSpace ℝ (Fin 3)}
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hnc : ¬ Collinear ℝ ({p₀, p 0, p 1} : Set (EuclideanSpace ℝ (Fin 3))))
    (hp2 : p 2 ≠ p₀) (hp3 : p 3 ≠ p₀)
    (hopp : ⟪p 2 - p₀, planeNormal p₀ (p 0) (p 1)⟫ *
      ⟪p 3 - p₀, planeNormal p₀ (p 0) (p 1)⟫ ≤ 0) :
    Real.cos (∠ (p 2) p₀ (p 3)) = angle304MinusRHS p₀ p := by
  obtain ⟨hp0, hp1, _⟩ := extract_non_collinear_triple hnc
  rw [inner_planeNormal_mul_eq] at hopp
  have hd := nonpos_of_mul_nonpos_right hopp (scale_factor_pos_of_ne hp0 hp1 hp2 hp3)
  have hb := auxB_eq_two_abs_triple hp0 hp1 hp2 hp3
  dsimp only at hb
  rw [abs_of_nonpos hd] at hb
  rw [angle304MinusRHS_def]
  have hbr := cos_angle304_branch_aux hnc hp2 hp3 (-1) (by rw [hb]; ring)
  simpa only [neg_one_mul] using hbr

/-- Disjunctive spatial four-ray cosine formula: when `{p₀, p 0, p 1}` is not collinear,
`Real.cos (∠ (p 2) p₀ (p 3))` equals `angle304PlusRHS p₀ p` or `angle304MinusRHS p₀ p`. -/
theorem cos_angle304_eq_plus_or_minus {p₀ : EuclideanSpace ℝ (Fin 3)}
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hnc : ¬ Collinear ℝ ({p₀, p 0, p 1} : Set (EuclideanSpace ℝ (Fin 3))))
    (hp2 : p 2 ≠ p₀) (hp3 : p 3 ≠ p₀) :
    Real.cos (∠ (p 2) p₀ (p 3)) = angle304PlusRHS p₀ p ∨
      Real.cos (∠ (p 2) p₀ (p 3)) = angle304MinusRHS p₀ p := by
  rcases le_total 0
    (⟪p 2 - p₀, planeNormal p₀ (p 0) (p 1)⟫ * ⟪p 3 - p₀, planeNormal p₀ (p 0) (p 1)⟫) with
    hsame | hopp
  · exact Or.inl (cos_angle304_eq_plus_of_sameSide hnc hp2 hp3 hsame)
  · exact Or.inr (cos_angle304_eq_minus_of_oppositeSide hnc hp2 hp3 hopp)

/-- In Case (I), `Real.cos (apexAngle s 2 3)` always equals
`angle304MinusRHS (fermatPoint s) s.points`. -/
theorem cos_apexAngle_23_eq_angle304MinusRHS
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s) :
    Real.cos (apexAngle s 2 3) = angle304MinusRHS (fermatPoint s) s.points := by
  have hne := fermatPoint_ne_vertex_of_isFermatTorricelliCase hs
  have hnc : ¬ Collinear ℝ ({fermatPoint s, s.points 0, s.points 1} :
      Set (EuclideanSpace ℝ (Fin 3))) :=
    not_collinear_fermatPoint_pair hs (by decide : (0 : Fin 4) ≠ 1)
  refine cos_angle304_eq_minus_of_oppositeSide hnc (hne 2).symm (hne 3).symm ?_
  set n := planeNormal (fermatPoint s) (s.points 0) (s.points 1)
  have hu0_orth : ⟪unitDir (fermatPoint s) (s.points 0), n⟫ = 0 := by
    rw [unitDir_def, real_inner_smul_left, inner_planeNormal_left, mul_zero]
  have hu1_orth : ⟪unitDir (fermatPoint s) (s.points 1), n⟫ = 0 := by
    rw [unitDir_def, real_inner_smul_left, inner_planeNormal_right, mul_zero]
  have hbal_inner : ⟪∑ i : Fin 4, unitDir (fermatPoint s) (s.points i), n⟫ = 0 := by
    rw [sum_unitDir_fermatPoint_eq_zero hs, inner_zero_left]
  rw [Fin.sum_univ_four, inner_add_left, inner_add_left, inner_add_left,
    hu0_orth, hu1_orth, zero_add, zero_add] at hbal_inner
  have hu3_eq : ⟪unitDir (fermatPoint s) (s.points 3), n⟫ =
      -⟪unitDir (fermatPoint s) (s.points 2), n⟫ := eq_neg_of_add_eq_zero_right hbal_inner
  have hs2 : s.points 2 - fermatPoint s =
      dist (fermatPoint s) (s.points 2) • unitDir (fermatPoint s) (s.points 2) :=
    (dist_smul_unitDir (fermatPoint s) (s.points 2)).symm
  have hs3 : s.points 3 - fermatPoint s =
      dist (fermatPoint s) (s.points 3) • unitDir (fermatPoint s) (s.points 3) :=
    (dist_smul_unitDir (fermatPoint s) (s.points 3)).symm
  rw [hs2, hs3, real_inner_smul_left, real_inner_smul_left, hu3_eq,
    show dist (fermatPoint s) (s.points 2) * ⟪unitDir (fermatPoint s) (s.points 2), n⟫ *
        (dist (fermatPoint s) (s.points 3) * -⟪unitDir (fermatPoint s) (s.points 2), n⟫) =
      -(dist (fermatPoint s) (s.points 2) * dist (fermatPoint s) (s.points 3) *
        ⟪unitDir (fermatPoint s) (s.points 2), n⟫ ^ 2) by ring]
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg dist_nonneg dist_nonneg) (sq_nonneg _))

private lemma cos_apexAngle_regTet {i j : Fin 4} (hij : i ≠ j) :
    Real.cos (apexAngle EuclideanGeometry.regularTetrahedron i j) = -1 / 3 := by
  rw [cos_apexAngle_eq_inner_unitDir isFermatTorricelliCase_regularTetrahedron i j,
    unitDir_regTet i, unitDir_regTet j, real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have h3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (3 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hdot :
      (∑ c : Fin 3,
        EuclideanGeometry.regularTetrahedron.points j c *
          star (EuclideanGeometry.regularTetrahedron.points i c)) = -1 := by
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | simp [EuclideanGeometry.regularTetrahedron_points]
  change (Real.sqrt 3)⁻¹ * ((Real.sqrt 3)⁻¹ *
    ∑ c : Fin 3, EuclideanGeometry.regularTetrahedron.points j c *
      star (EuclideanGeometry.regularTetrahedron.points i c)) = -1 / 3
  rw [hdot, ← mul_assoc, h3]
  norm_num

/-- **Counterexample to the `+b` branch on `EuclideanGeometry.regularTetrahedron`**: Case (I)
holds, `sin α₀₁ ≠ 0`, the radicand equals `1024 / 729 > 0`, `cos α₂₃ = -1 / 3`, and
`angle304PlusRHS` evaluates to `1 ≠ -1 / 3`. -/
theorem regularTetrahedron_counterexample_angle304_plus :
    let s := EuclideanGeometry.regularTetrahedron
    IsFermatTorricelliCase s ∧
      Real.sin (apexAngle s 0 1) ≠ 0 ∧
      angle304Factor (apexAngle s 0 1) (apexAngle s 0 2) (apexAngle s 1 2) *
          angle304Factor (apexAngle s 0 1) (apexAngle s 0 3) (apexAngle s 1 3) =
        1024 / 729 ∧
      0 < angle304Factor (apexAngle s 0 1) (apexAngle s 0 2) (apexAngle s 1 2) *
          angle304Factor (apexAngle s 0 1) (apexAngle s 0 3) (apexAngle s 1 3) ∧
      Real.cos (apexAngle s 2 3) = -1 / 3 ∧
      angle304PlusRHS (fermatPoint s) s.points = 1 ∧
      Real.cos (apexAngle s 2 3) ≠ angle304PlusRHS (fermatPoint s) s.points := by
  intro s
  have hs : IsFermatTorricelliCase s := isFermatTorricelliCase_regularTetrahedron
  have hsin_ne : Real.sin (apexAngle s 0 1) ≠ 0 := (sin_apexAngle_pos hs (by decide)).ne'
  have hc01 : Real.cos (apexAngle s 0 1) = -1 / 3 := cos_apexAngle_regTet (by decide)
  have hc02 : Real.cos (apexAngle s 0 2) = -1 / 3 := cos_apexAngle_regTet (by decide)
  have hc03 : Real.cos (apexAngle s 0 3) = -1 / 3 := cos_apexAngle_regTet (by decide)
  have hc12 : Real.cos (apexAngle s 1 2) = -1 / 3 := cos_apexAngle_regTet (by decide)
  have hc13 : Real.cos (apexAngle s 1 3) = -1 / 3 := cos_apexAngle_regTet (by decide)
  have hc23 : Real.cos (apexAngle s 2 3) = -1 / 3 := cos_apexAngle_regTet (by decide)
  have hf2 : angle304Factor (apexAngle s 0 1) (apexAngle s 0 2) (apexAngle s 1 2) = -32 / 27 := by
    rw [angle304Factor_eq_poly, hc01, hc02, hc12]; norm_num
  have hf3 : angle304Factor (apexAngle s 0 1) (apexAngle s 0 3) (apexAngle s 1 3) = -32 / 27 := by
    rw [angle304Factor_eq_poly, hc01, hc03, hc13]; norm_num
  have hrad :
      angle304Factor (apexAngle s 0 1) (apexAngle s 0 2) (apexAngle s 1 2) *
          angle304Factor (apexAngle s 0 1) (apexAngle s 0 3) (apexAngle s 1 3) =
        1024 / 729 := by
    rw [hf2, hf3]; norm_num
  have hrad_pos :
      0 < angle304Factor (apexAngle s 0 1) (apexAngle s 0 2) (apexAngle s 1 2) *
          angle304Factor (apexAngle s 0 1) (apexAngle s 0 3) (apexAngle s 1 3) := by
    rw [hrad]; norm_num
  have hauxB : angle304AuxB (fermatPoint s) s.points = 32 / 27 := by
    rw [angle304AuxB_def]
    change Real.sqrt
      (angle304Factor (apexAngle s 0 1) (apexAngle s 0 2) (apexAngle s 1 2) *
        angle304Factor (apexAngle s 0 1) (apexAngle s 0 3) (apexAngle s 1 3)) = 32 / 27
    rw [hrad, show (1024 / 729 : ℝ) = (32 / 27) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsin_sq : Real.sin (apexAngle s 0 1) ^ 2 = 8 / 9 := by
    have htrig := Real.sin_sq_add_cos_sq (apexAngle s 0 1)
    rw [hc01] at htrig; linarith
  have hrhs_plus : angle304PlusRHS (fermatPoint s) s.points = 1 := by
    rw [angle304PlusRHS_def, hauxB]
    change (1 / 4) *
        (4 * Real.cos (apexAngle s 0 2) *
            (Real.cos (apexAngle s 0 3) -
              Real.cos (apexAngle s 0 1) * Real.cos (apexAngle s 1 3)) +
          2 * (32 / 27 +
            2 * Real.cos (apexAngle s 1 2) *
              (-Real.cos (apexAngle s 0 1) * Real.cos (apexAngle s 0 3) +
                Real.cos (apexAngle s 1 3)))) *
      ((Real.sin (apexAngle s 0 1))⁻¹) ^ 2 = 1
    rw [hc01, hc02, hc03, hc12, hc13, inv_pow, hsin_sq]
    norm_num
  have hne_plus : Real.cos (apexAngle s 2 3) ≠ angle304PlusRHS (fermatPoint s) s.points := by
    rw [hc23, hrhs_plus]; norm_num
  exact ⟨hs, hsin_ne, hrad, hrad_pos, hc23, hrhs_plus, hne_plus⟩

end Papers.arxiv_2307_00034

end
