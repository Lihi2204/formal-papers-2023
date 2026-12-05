module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudharshan K, Shantanu Nene, "Concyclic
   Centroids and the Anti-Fuhrmann Triangle", arXiv:2312.02024 (v1),
   https://arxiv.org/abs/2312.02024v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02024.CoordCharts

/-!
# Concyclic Centroids Theorem

Formalization of Section 3 (`Concyclic Centroids`) of `arXiv:2312.02024v1` (*Concyclic Centroids
and the Anti-Fuhrmann Triangle* by Sudharshan K and Shantanu Nene):

* Orthogonality of the centroid displacement vectors $G G_A \perp A P$, $G G_B \perp B P$, and
  $G G_C \perp C P$ (`centroid_sub_perp_vertex_point_A`, `centroid_sub_perp_vertex_point_B`,
  `centroid_sub_perp_vertex_point_C`).
* Parallelism / homothety of the pairwise centroid chords $G_A G_B = \frac{2}{3} D_1 E$ with the
  diagonal midlines of $A H_B B H_A$ (`centroid_sub_vsub_eq_smul_midpoint_vsub` and cyclic
  analogues).
* Incidence of the center of any rectangular hyperbola through $B, P_0, C$ on the nine-point
  circle of $B P_0 C$ (`poncelet_mem_ninePointCircle_sub`).
* **Theorem 3.1**: Concyclicity of the four centroids
  $G, G_A, G_B, G_C$ of $A B C$, $A H_B H_C$, $B H_C H_A$, and $C H_A H_B$
  (`concyclic_centroids`).

## Main declarations
* `Papers.arxiv_2312_02024.centroid_sub_perp_vertex_point_A`
* `Papers.arxiv_2312_02024.centroid_sub_perp_vertex_point_B`
* `Papers.arxiv_2312_02024.centroid_sub_perp_vertex_point_C`
* `Papers.arxiv_2312_02024.centroid_sub_vsub_eq_smul_midpoint_vsub`
* `Papers.arxiv_2312_02024.centroid_sub_vsub_eq_smul_midpoint_vsub_AC`
* `Papers.arxiv_2312_02024.centroid_sub_vsub_eq_smul_midpoint_vsub_BC`
* `Papers.arxiv_2312_02024.poncelet_mem_ninePointCircle_sub`
* `Papers.arxiv_2312_02024.concyclic_centroids`

## Source correspondence
* `main.tex` (`arXiv:2312.02024v1`):
  - Section 3 (`Concyclic Centroids`, lines 196–215):
    - Line 202: `centroid_sub_perp_vertex_point_A`, `centroid_sub_perp_vertex_point_B`,
      `centroid_sub_perp_vertex_point_C`.
    - Line 204: `centroid_sub_vsub_eq_smul_midpoint_vsub`,
      `centroid_sub_vsub_eq_smul_midpoint_vsub_AC`, `centroid_sub_vsub_eq_smul_midpoint_vsub_BC`.
    - Line 206: `poncelet_mem_ninePointCircle_sub`.
    - Theorem 3.1 (`\label{thm:concyclic}`, lines 196–199): `concyclic_centroids`.

## Formalization Notes
None.
-/

public section

open Affine EuclideanGeometry
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2312_02024

section OrthogonalityAndMidlines

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private theorem triangle_centroid_vsub (T : Affine.Triangle ℝ P) (p₀ : P) :
    T.centroid -ᵥ p₀ =
      (1 / 3 : ℝ) • ((T.points 0 -ᵥ p₀) + (T.points 1 -ᵥ p₀) + (T.points 2 -ᵥ p₀)) := by
  rw [Affine.Simplex.centroid, Finset.centroid_def,
    Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ (by simp)) p₀,
    vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
  simp only [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin]
  norm_num

private theorem inner_orthocenter_vsub_zero (T : Affine.Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ⟪T.orthocenter -ᵥ T.points i, T.points j -ᵥ T.points k⟫ = 0 := by
  have hc : ({j, k}ᶜ : Finset (Fin 3)) = {i} := by
    ext x
    fin_cases x <;> simp <;> grind
  have hmem := T.orthocenter_mem_altitude (i₁ := i)
  rw [T.altitude_eq_mongePlane (i₂ := j) (i₃ := k) hij hik hjk,
    Affine.Simplex.mongePlane_def, AffineSubspace.mem_inf_iff, hc,
    Finset.centroid_singleton, ← AffineSubspace.vsub_right_mem_direction_iff_mem
      (AffineSubspace.self_mem_mk' _ _), AffineSubspace.direction_mk',
    Submodule.mem_orthogonal'] at hmem
  have h0 := hmem.1 (T.points j -ᵥ T.points k) (Submodule.mem_span_singleton_self _)
  exact h0

/-- **Section 3 (line 202)**: $G G_A \perp A P$, where $G$ is the centroid of $\triangle A B C$ and
$G_A$ is the centroid of $\triangle_A = A H_B H_C$. -/
theorem centroid_sub_perp_vertex_point_A (T : Affine.Triangle ℝ P) {P₀ : P}
    (hCPA : AffineIndependent ℝ ![T.points 2, P₀, T.points 0])
    (hPAB : AffineIndependent ℝ ![P₀, T.points 0, T.points 1])
    (hA : AffineIndependent ℝ
      ![T.points 0, subOrthocenterB hCPA, subOrthocenterC hPAB]) :
    ⟪(orthocenterTriangleA hA).centroid -ᵥ T.centroid, P₀ -ᵥ T.points 0⟫ = 0 := by
  have h1 : ⟪subOrthocenterB hCPA -ᵥ T.points 2, P₀ -ᵥ T.points 0⟫ = 0 := by
    rw [subOrthocenterB_def]
    have h0 := inner_orthocenter_vsub_zero (mkTriangle hCPA) (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide)
    simpa only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two] using h0
  have h2 : ⟪subOrthocenterC hPAB -ᵥ T.points 1, P₀ -ᵥ T.points 0⟫ = 0 := by
    rw [subOrthocenterC_def]
    have h0 := inner_orthocenter_vsub_zero (mkTriangle hPAB) (i := 2) (j := 0) (k := 1)
      (by decide) (by decide) (by decide)
    simpa only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two] using h0
  have hvec : (orthocenterTriangleA hA).centroid -ᵥ T.centroid =
      (1 / 3 : ℝ) • ((subOrthocenterB hCPA -ᵥ T.points 2) +
        (subOrthocenterC hPAB -ᵥ T.points 1)) := by
    rw [← vsub_sub_vsub_cancel_right _ _ (T.points 0),
      triangle_centroid_vsub (orthocenterTriangleA hA) (T.points 0),
      triangle_centroid_vsub T (T.points 0)]
    simp only [orthocenterTriangleA_def, mkTriangle_points_zero, mkTriangle_points_one,
      mkTriangle_points_two, vsub_self, zero_add]
    rw [← vsub_sub_vsub_cancel_right (subOrthocenterB hCPA) (T.points 2) (T.points 0),
      ← vsub_sub_vsub_cancel_right (subOrthocenterC hPAB) (T.points 1) (T.points 0)]
    module
  rw [hvec, real_inner_smul_left, inner_add_left, h1, h2, add_zero, mul_zero]

/-- **Section 3 (line 202)**: $G G_B \perp B P$, where $G$ is the centroid of $\triangle A B C$ and
$G_B$ is the centroid of $\triangle_B = B H_C H_A$. -/
theorem centroid_sub_perp_vertex_point_B (T : Affine.Triangle ℝ P) {P₀ : P}
    (hPAB : AffineIndependent ℝ ![P₀, T.points 0, T.points 1])
    (hBPC : AffineIndependent ℝ ![T.points 1, P₀, T.points 2])
    (hB : AffineIndependent ℝ
      ![T.points 1, subOrthocenterC hPAB, subOrthocenterA hBPC]) :
    ⟪(orthocenterTriangleB hB).centroid -ᵥ T.centroid, P₀ -ᵥ T.points 1⟫ = 0 := by
  have h1 : ⟪subOrthocenterC hPAB -ᵥ T.points 0, P₀ -ᵥ T.points 1⟫ = 0 := by
    rw [subOrthocenterC_def]
    have h0 := inner_orthocenter_vsub_zero (mkTriangle hPAB) (i := 1) (j := 0) (k := 2)
      (by decide) (by decide) (by decide)
    simpa only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two] using h0
  have h2 : ⟪subOrthocenterA hBPC -ᵥ T.points 2, P₀ -ᵥ T.points 1⟫ = 0 := by
    rw [subOrthocenterA_def]
    have h0 := inner_orthocenter_vsub_zero (mkTriangle hBPC) (i := 2) (j := 1) (k := 0)
      (by decide) (by decide) (by decide)
    simpa only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two] using h0
  have hvec : (orthocenterTriangleB hB).centroid -ᵥ T.centroid =
      (1 / 3 : ℝ) • ((subOrthocenterC hPAB -ᵥ T.points 0) +
        (subOrthocenterA hBPC -ᵥ T.points 2)) := by
    rw [← vsub_sub_vsub_cancel_right _ _ (T.points 1),
      triangle_centroid_vsub (orthocenterTriangleB hB) (T.points 1),
      triangle_centroid_vsub T (T.points 1)]
    simp only [orthocenterTriangleB_def, mkTriangle_points_zero, mkTriangle_points_one,
      mkTriangle_points_two, vsub_self, zero_add]
    rw [← vsub_sub_vsub_cancel_right (subOrthocenterC hPAB) (T.points 0) (T.points 1),
      ← vsub_sub_vsub_cancel_right (subOrthocenterA hBPC) (T.points 2) (T.points 1)]
    module
  rw [hvec, real_inner_smul_left, inner_add_left, h1, h2, add_zero, mul_zero]

/-- **Section 3 (line 202)**: $G G_C \perp C P$, where $G$ is the centroid of $\triangle A B C$ and
$G_C$ is the centroid of $\triangle_C = C H_A H_B$. -/
theorem centroid_sub_perp_vertex_point_C (T : Affine.Triangle ℝ P) {P₀ : P}
    (hBPC : AffineIndependent ℝ ![T.points 1, P₀, T.points 2])
    (hCPA : AffineIndependent ℝ ![T.points 2, P₀, T.points 0])
    (hC : AffineIndependent ℝ
      ![T.points 2, subOrthocenterA hBPC, subOrthocenterB hCPA]) :
    ⟪(orthocenterTriangleC hC).centroid -ᵥ T.centroid, P₀ -ᵥ T.points 2⟫ = 0 := by
  have h1 : ⟪subOrthocenterA hBPC -ᵥ T.points 1, P₀ -ᵥ T.points 2⟫ = 0 := by
    rw [subOrthocenterA_def]
    have h0 := inner_orthocenter_vsub_zero (mkTriangle hBPC) (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide)
    simpa only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two] using h0
  have h2 : ⟪subOrthocenterB hCPA -ᵥ T.points 0, P₀ -ᵥ T.points 2⟫ = 0 := by
    rw [subOrthocenterB_def]
    have h0 := inner_orthocenter_vsub_zero (mkTriangle hCPA) (i := 2) (j := 1) (k := 0)
      (by decide) (by decide) (by decide)
    simpa only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two] using h0
  have hvec : (orthocenterTriangleC hC).centroid -ᵥ T.centroid =
      (1 / 3 : ℝ) • ((subOrthocenterA hBPC -ᵥ T.points 1) +
        (subOrthocenterB hCPA -ᵥ T.points 0)) := by
    rw [← vsub_sub_vsub_cancel_right _ _ (T.points 2),
      triangle_centroid_vsub (orthocenterTriangleC hC) (T.points 2),
      triangle_centroid_vsub T (T.points 2)]
    simp only [orthocenterTriangleC_def, mkTriangle_points_zero, mkTriangle_points_one,
      mkTriangle_points_two, vsub_self, zero_add]
    rw [← vsub_sub_vsub_cancel_right (subOrthocenterA hBPC) (T.points 1) (T.points 2),
      ← vsub_sub_vsub_cancel_right (subOrthocenterB hCPA) (T.points 0) (T.points 2)]
    module
  rw [hvec, real_inner_smul_left, inner_add_left, h1, h2, add_zero, mul_zero]

/-- **Section 3 (line 204)**: $G_B -ᵥ G_A = \frac{2}{3} (E -ᵥ D_1)$, where $D_1$ and $E$ are the
midpoints of $A H_B$ and $B H_A$, showing $G_A G_B \parallel D_1 E$. -/
theorem centroid_sub_vsub_eq_smul_midpoint_vsub (T : Affine.Triangle ℝ P) {P₀ : P}
    (hBPC : AffineIndependent ℝ ![T.points 1, P₀, T.points 2])
    (hCPA : AffineIndependent ℝ ![T.points 2, P₀, T.points 0])
    (hPAB : AffineIndependent ℝ ![P₀, T.points 0, T.points 1])
    (hA : AffineIndependent ℝ
      ![T.points 0, subOrthocenterB hCPA, subOrthocenterC hPAB])
    (hB : AffineIndependent ℝ
      ![T.points 1, subOrthocenterC hPAB, subOrthocenterA hBPC]) :
    (orthocenterTriangleB hB).centroid -ᵥ (orthocenterTriangleA hA).centroid =
      (2 / 3 : ℝ) •
        (midpoint ℝ (T.points 1) (subOrthocenterA hBPC) -ᵥ
          midpoint ℝ (T.points 0) (subOrthocenterB hCPA)) := by
  rw [← vsub_sub_vsub_cancel_right _ _ (T.points 0),
    triangle_centroid_vsub (orthocenterTriangleB hB) (T.points 0),
    triangle_centroid_vsub (orthocenterTriangleA hA) (T.points 0),
    midpoint_vsub_midpoint, midpoint_eq_smul_add]
  simp only [orthocenterTriangleA_def, orthocenterTriangleB_def, mkTriangle_points_zero,
    mkTriangle_points_one, mkTriangle_points_two, vsub_self, zero_add]
  rw [← vsub_sub_vsub_cancel_right (subOrthocenterA hBPC) (subOrthocenterB hCPA) (T.points 0)]
  simp only [smul_add, smul_smul, invOf_eq_inv]
  rw [show (2 / 3 : ℝ) = 2 * (1 / 3) by norm_num, mul_smul]
  module

/-- **Section 3 (line 204)**: $G_C -ᵥ G_A = \frac{2}{3} (F -ᵥ D_2)$, where $D_2$ and $F$ are the
midpoints of $A H_C$ and $C H_A$, showing $G_A G_C \parallel D_2 F$. -/
theorem centroid_sub_vsub_eq_smul_midpoint_vsub_AC (T : Affine.Triangle ℝ P) {P₀ : P}
    (hBPC : AffineIndependent ℝ ![T.points 1, P₀, T.points 2])
    (hCPA : AffineIndependent ℝ ![T.points 2, P₀, T.points 0])
    (hPAB : AffineIndependent ℝ ![P₀, T.points 0, T.points 1])
    (hA : AffineIndependent ℝ
      ![T.points 0, subOrthocenterB hCPA, subOrthocenterC hPAB])
    (hC : AffineIndependent ℝ
      ![T.points 2, subOrthocenterA hBPC, subOrthocenterB hCPA]) :
    (orthocenterTriangleC hC).centroid -ᵥ (orthocenterTriangleA hA).centroid =
      (2 / 3 : ℝ) •
        (midpoint ℝ (T.points 2) (subOrthocenterA hBPC) -ᵥ
          midpoint ℝ (T.points 0) (subOrthocenterC hPAB)) := by
  rw [← vsub_sub_vsub_cancel_right _ _ (T.points 0),
    triangle_centroid_vsub (orthocenterTriangleC hC) (T.points 0),
    triangle_centroid_vsub (orthocenterTriangleA hA) (T.points 0),
    midpoint_vsub_midpoint, midpoint_eq_smul_add]
  simp only [orthocenterTriangleA_def, orthocenterTriangleC_def, mkTriangle_points_zero,
    mkTriangle_points_one, mkTriangle_points_two, vsub_self, zero_add]
  rw [← vsub_sub_vsub_cancel_right (subOrthocenterA hBPC) (subOrthocenterC hPAB) (T.points 0)]
  simp only [smul_add, smul_smul, invOf_eq_inv]
  rw [show (2 / 3 : ℝ) = 2 * (1 / 3) by norm_num, mul_smul]
  module

/-- **Section 3 (line 204)**: Cyclic analogue $G_C -ᵥ G_B = \frac{2}{3} (\mathrm{mid}(C, H_B) -ᵥ
\mathrm{mid}(B, H_C))$. -/
theorem centroid_sub_vsub_eq_smul_midpoint_vsub_BC (T : Affine.Triangle ℝ P) {P₀ : P}
    (hBPC : AffineIndependent ℝ ![T.points 1, P₀, T.points 2])
    (hCPA : AffineIndependent ℝ ![T.points 2, P₀, T.points 0])
    (hPAB : AffineIndependent ℝ ![P₀, T.points 0, T.points 1])
    (hB : AffineIndependent ℝ
      ![T.points 1, subOrthocenterC hPAB, subOrthocenterA hBPC])
    (hC : AffineIndependent ℝ
      ![T.points 2, subOrthocenterA hBPC, subOrthocenterB hCPA]) :
    (orthocenterTriangleC hC).centroid -ᵥ (orthocenterTriangleB hB).centroid =
      (2 / 3 : ℝ) •
        (midpoint ℝ (T.points 2) (subOrthocenterB hCPA) -ᵥ
          midpoint ℝ (T.points 1) (subOrthocenterC hPAB)) := by
  rw [← vsub_sub_vsub_cancel_right _ _ (T.points 0),
    triangle_centroid_vsub (orthocenterTriangleC hC) (T.points 0),
    triangle_centroid_vsub (orthocenterTriangleB hB) (T.points 0),
    midpoint_vsub_midpoint, midpoint_eq_smul_add]
  simp only [orthocenterTriangleB_def, orthocenterTriangleC_def, mkTriangle_points_zero,
    mkTriangle_points_one, mkTriangle_points_two]
  rw [← vsub_sub_vsub_cancel_right (T.points 2) (T.points 1) (T.points 0),
    ← vsub_sub_vsub_cancel_right (subOrthocenterB hCPA) (subOrthocenterC hPAB) (T.points 0)]
  simp only [smul_add, smul_sub, smul_smul, invOf_eq_inv]
  rw [show (2 / 3 : ℝ) = 2 * (1 / 3) by norm_num, mul_smul]
  module

end OrthogonalityAndMidlines

section NinePointIncidence

private theorem isOnConic_affineToProj_expand (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : IsRectangularHyperbola M) (X : EuclideanSpace ℝ (Fin 2)) :
    IsOnConic M (affineToProj X) ↔
      M 0 0 * (X 0 ^ 2 - X 1 ^ 2) + 2 * M 0 1 * X 0 * X 1 +
        2 * M 0 2 * X 0 + 2 * M 1 2 * X 1 + M 2 2 = 0 := by
  rw [isRectangularHyperbola_def] at hM
  rcases hM with ⟨hsymm, htrace, _⟩
  have h10 : M 1 0 = M 0 1 := hsymm.apply 0 1
  have h20 : M 2 0 = M 0 2 := hsymm.apply 0 2
  have h21 : M 2 1 = M 1 2 := hsymm.apply 1 2
  have h11 : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_right htrace
  rw [isOnConic_iff, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, affineToProj_zero,
    affineToProj_one, affineToProj_two, h10, h20, h21, h11]
  constructor <;> intro h <;> linarith

private theorem poncelet_mem_ninePointCircle_eucl
    (T' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : IsRectangularHyperbola M)
    (h0 : IsOnConic M (affineToProj (T'.points 0)))
    (h1 : IsOnConic M (affineToProj (T'.points 1)))
    (h2 : IsOnConic M (affineToProj (T'.points 2))) :
    rectHyperbolaCenter M ∈ T'.ninePointCircle := by
  have hm_mem : T'.faceOppositeCentroid 1 ∈ T'.ninePointCircle :=
    T'.faceOppositeCentroid_mem_ninePointCircle 1
  have hm_eq : T'.faceOppositeCentroid 1 = midpoint ℝ (T'.points 0) (T'.points 2) := by
    rw [Affine.Simplex.faceOppositeCentroid, Affine.Simplex.centroid, Finset.centroid_def,
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
        (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ (by simp)) (T'.points 0),
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_two, midpoint_eq_smul_add]
    let emb := ({1}ᶜ : Finset (Fin 3)).orderEmbOfFin (by decide : ({1}ᶜ : Finset (Fin 3)).card = 2)
    have hm0 : emb 0 ∈ ({1}ᶜ : Finset (Fin 3)) := Finset.orderEmbOfFin_mem _ _ _
    have hm1 : emb 1 ∈ ({1}ᶜ : Finset (Fin 3)) := Finset.orderEmbOfFin_mem _ _ _
    have hlt : emb 0 < emb 1 := emb.strictMono (by decide)
    have he0 : emb 0 = 0 := by
      have hne : emb 0 ≠ 1 := by simpa using hm0
      omega
    have he1 : emb 1 = 2 := by
      have hne : emb 1 ≠ 1 := by simpa using hm1
      omega
    have h0' : (T'.faceOpposite 1).points 0 = T'.points 0 := congrArg T'.points he0
    have h1' : (T'.faceOpposite 1).points 1 = T'.points 2 := congrArg T'.points he1
    simp only [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin, vadd_eq_add,
      h0', h1']
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv,
      vsub_eq_sub]
    ring
  rw [mem_sphere, ← mem_sphere.mp hm_mem, hm_eq,
    ← sq_eq_sq₀ dist_nonneg dist_nonneg, ninePointCircle_center_eq_midpoint,
    circumcenter_eq_coord, orthocenter_eq_coord, rectHyperbolaCenter_def]
  set x₁ := T'.points 0 0
  set y₁ := T'.points 0 1
  set x₂ := T'.points 1 0
  set y₂ := T'.points 1 1
  set x₃ := T'.points 2 0
  set y₃ := T'.points 2 1
  set a := M 0 0
  set b := M 0 1
  set d := M 0 2
  set f := M 1 2
  set g := M 2 2
  have hp : ![T'.points 0, T'.points 1, T'.points 2] = T'.points := by
    ext i
    fin_cases i <;> rfl
  have hind : AffineIndependent ℝ ![T'.points 0, T'.points 1, T'.points 2] :=
    hp.symm ▸ T'.independent
  set Δ := (x₂ - x₁) * (y₃ - y₁) - (y₂ - y₁) * (x₃ - x₁)
  have hΔ : Δ ≠ 0 := (affineIndependent_eucl_iff (T'.points 0) (T'.points 1) (T'.points 2)).mp hind
  have hab : a ^ 2 + b ^ 2 ≠ 0 := by
    change M 0 0 ^ 2 + M 0 1 ^ 2 ≠ 0
    intro h0
    rcases ((isRectangularHyperbola_def M).mp hM).2.2 with ha | hb
    · exact ha (by nlinarith [sq_nonneg (M 0 0), sq_nonneg (M 0 1)])
    · exact hb (by nlinarith [sq_nonneg (M 0 0), sq_nonneg (M 0 1)])
  have eq₁ : a * (x₁ ^ 2 - y₁ ^ 2) + 2 * b * x₁ * y₁ + 2 * d * x₁ + 2 * f * y₁ + g = 0 :=
    (isOnConic_affineToProj_expand M hM (T'.points 0)).mp h0
  have eq₂ : a * (x₂ ^ 2 - y₂ ^ 2) + 2 * b * x₂ * y₂ + 2 * d * x₂ + 2 * f * y₂ + g = 0 :=
    (isOnConic_affineToProj_expand M hM (T'.points 1)).mp h1
  have eq₃ : a * (x₃ ^ 2 - y₃ ^ 2) + 2 * b * x₃ * y₃ + 2 * d * x₃ + 2 * f * y₃ + g = 0 :=
    (isOnConic_affineToProj_expand M hM (T'.points 2)).mp h2
  set r₂ := -(a * ((x₂ ^ 2 - y₂ ^ 2) - (x₁ ^ 2 - y₁ ^ 2)) + 2 * b * (x₂ * y₂ - x₁ * y₁))
  set r₃ := -(a * ((x₃ ^ 2 - y₃ ^ 2) - (x₁ ^ 2 - y₁ ^ 2)) + 2 * b * (x₃ * y₃ - x₁ * y₁))
  have lin₂ : 2 * (x₂ - x₁) * d + 2 * (y₂ - y₁) * f = r₂ := by dsimp [r₂]; linarith
  have lin₃ : 2 * (x₃ - x₁) * d + 2 * (y₃ - y₁) * f = r₃ := by dsimp [r₃]; linarith
  have hd : d = (r₂ * (y₃ - y₁) - r₃ * (y₂ - y₁)) / (2 * Δ) := by
    have hmul : 2 * Δ * d = r₂ * (y₃ - y₁) - r₃ * (y₂ - y₁) := by
      calc 2 * Δ * d
          = (2 * (x₂ - x₁) * d + 2 * (y₂ - y₁) * f) * (y₃ - y₁) -
              (2 * (x₃ - x₁) * d + 2 * (y₃ - y₁) * f) * (y₂ - y₁) := by dsimp [Δ]; ring
        _ = r₂ * (y₃ - y₁) - r₃ * (y₂ - y₁) := by rw [lin₂, lin₃]
    field_simp [hΔ]
    linarith
  have hf : f = ((x₂ - x₁) * r₃ - (x₃ - x₁) * r₂) / (2 * Δ) := by
    have hmul : 2 * Δ * f = (x₂ - x₁) * r₃ - (x₃ - x₁) * r₂ := by
      calc 2 * Δ * f
          = (x₂ - x₁) * (2 * (x₃ - x₁) * d + 2 * (y₃ - y₁) * f) -
              (x₃ - x₁) * (2 * (x₂ - x₁) * d + 2 * (y₂ - y₁) * f) := by dsimp [Δ]; ring
        _ = (x₂ - x₁) * r₃ - (x₃ - x₁) * r₂ := by rw [lin₂, lin₃]
    field_simp [hΔ]
    linarith
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
    Real.dist_eq, sq_abs, Real.dist_eq, sq_abs, Real.dist_eq, sq_abs, Real.dist_eq, sq_abs]
  simp only [midpoint_eq_smul_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change (-(a * d + b * f) / (a ^ 2 + b ^ 2) -
      2⁻¹ * (((x₂ ^ 2 + y₂ ^ 2 - (x₁ ^ 2 + y₁ ^ 2)) * (y₃ - y₁) -
        (x₃ ^ 2 + y₃ ^ 2 - (x₁ ^ 2 + y₁ ^ 2)) * (y₂ - y₁)) / (2 * Δ) +
        (((x₂ * x₃ + y₂ * y₃ - (x₃ * x₁ + y₃ * y₁)) * (y₃ - y₁) -
          (x₂ * x₃ + y₂ * y₃ - (x₁ * x₂ + y₁ * y₂)) * (y₂ - y₁)) / Δ))) ^ 2 +
    (-(b * d - a * f) / (a ^ 2 + b ^ 2) -
      2⁻¹ * (((x₂ - x₁) * (x₃ ^ 2 + y₃ ^ 2 - (x₁ ^ 2 + y₁ ^ 2)) -
        (x₃ - x₁) * (x₂ ^ 2 + y₂ ^ 2 - (x₁ ^ 2 + y₁ ^ 2))) / (2 * Δ) +
        (((x₂ - x₁) * (x₂ * x₃ + y₂ * y₃ - (x₁ * x₂ + y₁ * y₂)) -
          (x₃ - x₁) * (x₂ * x₃ + y₂ * y₃ - (x₃ * x₁ + y₃ * y₁))) / Δ))) ^ 2 =
    (2⁻¹ * (x₁ + x₃) -
      2⁻¹ * (((x₂ ^ 2 + y₂ ^ 2 - (x₁ ^ 2 + y₁ ^ 2)) * (y₃ - y₁) -
        (x₃ ^ 2 + y₃ ^ 2 - (x₁ ^ 2 + y₁ ^ 2)) * (y₂ - y₁)) / (2 * Δ) +
        (((x₂ * x₃ + y₂ * y₃ - (x₃ * x₁ + y₃ * y₁)) * (y₃ - y₁) -
          (x₂ * x₃ + y₂ * y₃ - (x₁ * x₂ + y₁ * y₂)) * (y₂ - y₁)) / Δ))) ^ 2 +
    (2⁻¹ * (y₁ + y₃) -
      2⁻¹ * (((x₂ - x₁) * (x₃ ^ 2 + y₃ ^ 2 - (x₁ ^ 2 + y₁ ^ 2)) -
        (x₃ - x₁) * (x₂ ^ 2 + y₂ ^ 2 - (x₁ ^ 2 + y₁ ^ 2))) / (2 * Δ) +
        (((x₂ - x₁) * (x₂ * x₃ + y₂ * y₃ - (x₁ * x₂ + y₁ * y₂)) -
          (x₃ - x₁) * (x₂ * x₃ + y₂ * y₃ - (x₃ * x₁ + y₃ * y₁))) / Δ))) ^ 2
  rw [hd, hf]
  field_simp [hΔ, hab]
  dsimp [r₂, r₃, Δ]
  ring

/-- **Section 3 (line 206)**: The center of any rectangular hyperbola $M$ passing through
$B, P_0, C$ lies on the nine-point circle of $\triangle B P_0 C$. -/
theorem poncelet_mem_ninePointCircle_sub {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (T : Affine.Triangle ℝ P) {P₀ : P}
    (hBPC : AffineIndependent ℝ ![T.points 1, P₀, T.points 2])
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : IsRectangularHyperbola M)
    (hB_mem : T.points 1 ∈ ConicOn e M)
    (hC_mem : T.points 2 ∈ ConicOn e M)
    (hP_mem : P₀ ∈ ConicOn e M) :
    conicCenter e M ∈ (mkTriangle hBPC).ninePointCircle := by
  let T₁ := mkTriangle hBPC
  let T₁' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨e ∘ T₁.points, T₁.independent.map' e.toAffineMap e.injective⟩
  have h9 : T₁'.ninePointCircle =
      { center := e T₁.ninePointCircle.center, radius := T₁.ninePointCircle.radius } :=
    Affine.Simplex.ninePointCircle_map T₁ e.toAffineIsometry
  have hmem' : rectHyperbolaCenter M ∈ T₁'.ninePointCircle := by
    refine poncelet_mem_ninePointCircle_eucl T₁' M hM ?_ ?_ ?_
    · change IsOnConic M (affineToProj (e (T₁.points 0)))
      simp only [T₁, mkTriangle_points_zero]
      exact (mem_conicOn_iff e M (T.points 1)).mp hB_mem
    · change IsOnConic M (affineToProj (e (T₁.points 1)))
      simp only [T₁, mkTriangle_points_one]
      exact (mem_conicOn_iff e M P₀).mp hP_mem
    · change IsOnConic M (affineToProj (e (T₁.points 2)))
      simp only [T₁, mkTriangle_points_two]
      exact (mem_conicOn_iff e M (T.points 2)).mp hC_mem
  rw [mem_sphere, conicCenter_def, ← e.dist_map, e.apply_symm_apply]
  have hmem'' := mem_sphere.mp hmem'
  rw [h9] at hmem''
  exact hmem''

end NinePointIncidence

section ConcyclicCentroidsTheorem

private theorem concyclic_smul_iff {c : ℝ} (hc : c ≠ 0)
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    Concyclic ((fun x : EuclideanSpace ℝ (Fin 2) ↦ c • x) '' s) ↔ Concyclic s := by
  have hdist : ∀ x y : EuclideanSpace ℝ (Fin 2), dist (c • x) (c • y) = |c| * dist x y := by
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
  constructor
  · intro h
    rcases h.1 with ⟨c₀, r, hcs⟩
    refine ⟨⟨c⁻¹ • c₀, |c|⁻¹ * r, fun p hp ↦ ?_⟩, coplanar_eucl s⟩
    have hm : dist (c • p) c₀ = r := hcs (c • p) ⟨p, hp, rfl⟩
    have h1 : dist (c • (c⁻¹ • c₀)) (c • p) = |c| * dist (c⁻¹ • c₀) p := hdist (c⁻¹ • c₀) p
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul, dist_comm, hm] at h1
    rw [dist_comm]
    have habs : |c| ≠ 0 := abs_ne_zero.mpr hc
    field_simp [habs] at h1 ⊢
    linarith
  · intro h
    rcases h.1 with ⟨c₀, r, hcs⟩
    refine ⟨⟨c • c₀, |c| * r, ?_⟩, coplanar_eucl _⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [hdist, hcs p hp]

private theorem orthocenter_unitBase_BPC (c x₃ y₃ u v : ℝ)
    (hBPC : AffineIndependent ℝ
      ![(!₂[c, 0] : EuclideanSpace ℝ (Fin 2)), !₂[u, v], !₂[x₃, y₃]]) :
    let DA := (x₃ - c) * v - y₃ * (u - c)
    let pA := (x₃ - c) * (u - c) + y₃ * v
    (mkTriangle hBPC).orthocenter =
      !₂[c + pA * (v - y₃) / DA, pA * (x₃ - u) / DA] := by
  intro DA pA
  rw [orthocenter_eq_coord]
  simp only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]
  have hΔ : ((u - c) * (y₃ - 0) - (v - 0) * (x₃ - c)) ≠ 0 :=
    (affineIndependent_eucl_iff !₂[c, 0] !₂[u, v] !₂[x₃, y₃]).mp hBPC
  have hDA : DA ≠ 0 := by
    intro h0
    apply hΔ
    dsimp [DA] at h0
    linarith
  have hden : (u - c) * (y₃ - 0) - (v - 0) * (x₃ - c) = -DA := by
    dsimp [DA]; ring
  ext i
  fin_cases i
  · change (((u * x₃ + v * y₃) - (x₃ * c + y₃ * 0)) * (y₃ - 0) -
        ((u * x₃ + v * y₃) - (c * u + 0 * v)) * (v - 0)) /
        ((u - c) * (y₃ - 0) - (v - 0) * (x₃ - c)) =
      c + pA * (v - y₃) / DA
    rw [hden]
    field_simp [hDA]
    dsimp [pA, DA]
    ring
  · change ((u - c) * ((u * x₃ + v * y₃) - (c * u + 0 * v)) -
        (x₃ - c) * ((u * x₃ + v * y₃) - (x₃ * c + y₃ * 0))) /
        ((u - c) * (y₃ - 0) - (v - 0) * (x₃ - c)) =
      pA * (x₃ - u) / DA
    rw [hden]
    field_simp [hDA]
    dsimp [pA, DA]
    ring

private theorem orthocenter_unitBase_CPA (x₃ y₃ u v : ℝ)
    (hCPA : AffineIndependent ℝ
      ![(!₂[x₃, y₃] : EuclideanSpace ℝ (Fin 2)), !₂[u, v], !₂[0, 0]]) :
    let DB := x₃ * v - y₃ * u
    let pB := x₃ * u + y₃ * v
    (mkTriangle hCPA).orthocenter =
      !₂[pB * (v - y₃) / DB, pB * (x₃ - u) / DB] := by
  intro DB pB
  rw [orthocenter_eq_coord]
  simp only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]
  have hΔ : ((u - x₃) * (0 - y₃) - (v - y₃) * (0 - x₃)) ≠ 0 :=
    (affineIndependent_eucl_iff !₂[x₃, y₃] !₂[u, v] !₂[0, 0]).mp hCPA
  have hDB : DB ≠ 0 := by
    intro h0
    apply hΔ
    dsimp [DB] at h0
    linarith
  have hden : (u - x₃) * (0 - y₃) - (v - y₃) * (0 - x₃) = DB := by
    dsimp [DB]; ring
  ext i
  fin_cases i
  · change (((u * 0 + v * 0) - (0 * x₃ + 0 * y₃)) * (0 - y₃) -
        ((u * 0 + v * 0) - (x₃ * u + y₃ * v)) * (v - y₃)) /
        ((u - x₃) * (0 - y₃) - (v - y₃) * (0 - x₃)) =
      pB * (v - y₃) / DB
    rw [hden]
    field_simp [hDB]
    dsimp [pB, DB]
    ring
  · change ((u - x₃) * ((u * 0 + v * 0) - (x₃ * u + y₃ * v)) -
        (0 - x₃) * ((u * 0 + v * 0) - (0 * x₃ + 0 * y₃))) /
        ((u - x₃) * (0 - y₃) - (v - y₃) * (0 - x₃)) =
      pB * (x₃ - u) / DB
    rw [hden]
    field_simp [hDB]
    dsimp [pB, DB]
    ring

private theorem orthocenter_unitBase_PAB (c u v : ℝ)
    (hPAB : AffineIndependent ℝ
      ![(!₂[u, v] : EuclideanSpace ℝ (Fin 2)), !₂[0, 0], !₂[c, 0]]) :
    (mkTriangle hPAB).orthocenter = !₂[u, u * (c - u) / v] := by
  rw [orthocenter_eq_coord]
  simp only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]
  have hΔ : ((0 - u) * (0 - v) - (0 - v) * (c - u)) ≠ 0 :=
    (affineIndependent_eucl_iff !₂[u, v] !₂[0, 0] !₂[c, 0]).mp hPAB
  have hv : v ≠ 0 := by
    intro hv0
    apply hΔ
    rw [hv0]
    ring
  have hcv : c * v ≠ 0 := by
    intro h0
    apply hΔ
    linear_combination h0
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hcv
  have hden : (0 - u) * (0 - v) - (0 - v) * (c - u) = c * v := by ring
  ext i
  fin_cases i
  · change (((0 * c + 0 * 0) - (c * u + 0 * v)) * (0 - v) -
        ((0 * c + 0 * 0) - (u * 0 + v * 0)) * (0 - v)) /
        ((0 - u) * (0 - v) - (0 - v) * (c - u)) = u
    rw [hden]
    field_simp [hc0, hv]
    ring
  · change ((0 - u) * ((0 * c + 0 * 0) - (u * 0 + v * 0)) -
        (c - u) * ((0 * c + 0 * 0) - (c * u + 0 * v))) /
        ((0 - u) * (0 - v) - (0 - v) * (c - u)) = u * (c - u) / v
    rw [hden]
    field_simp [hc0, hv]
    ring

private theorem dist_origin_circumcenter_sq_iff (A₁ B₁ C₁ : EuclideanSpace ℝ (Fin 2))
    (hG : AffineIndependent ℝ ![A₁, B₁, C₁]) :
    dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) (mkTriangle hG).circumcenter ^ 2 =
      dist A₁ (mkTriangle hG).circumcenter ^ 2 ↔
    (A₁ 0 * B₁ 1 - A₁ 1 * B₁ 0) * (C₁ 0 ^ 2 + C₁ 1 ^ 2) +
      (B₁ 0 * C₁ 1 - B₁ 1 * C₁ 0) * (A₁ 0 ^ 2 + A₁ 1 ^ 2) +
      (C₁ 0 * A₁ 1 - C₁ 1 * A₁ 0) * (B₁ 0 ^ 2 + B₁ 1 ^ 2) = 0 := by
  set TG := mkTriangle hG
  have hTG0 : TG.points 0 = A₁ := by simp only [TG, mkTriangle_points_zero]
  have hTG1 : TG.points 1 = B₁ := by simp only [TG, mkTriangle_points_one]
  have hTG2 : TG.points 2 = C₁ := by simp only [TG, mkTriangle_points_two]
  set xA := A₁ 0; set yA := A₁ 1
  set xB := B₁ 0; set yB := B₁ 1
  set xC := C₁ 0; set yC := C₁ 1
  set ΔG := (xB - xA) * (yC - yA) - (yB - yA) * (xC - xA)
  have hΔG : ΔG ≠ 0 := (affineIndependent_eucl_iff A₁ B₁ C₁).mp hG
  change dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) TG.circumcenter ^ 2 =
    dist A₁ TG.circumcenter ^ 2 ↔ _
  rw [circumcenter_eq_coord TG, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two, Real.dist_eq, sq_abs, Real.dist_eq, sq_abs,
    Real.dist_eq, sq_abs, Real.dist_eq, sq_abs]
  simp only [hTG0, hTG1, hTG2]
  change (0 - (((xB ^ 2 + yB ^ 2 - (xA ^ 2 + yA ^ 2)) * (yC - yA) -
      (xC ^ 2 + yC ^ 2 - (xA ^ 2 + yA ^ 2)) * (yB - yA)) / (2 * ΔG))) ^ 2 +
    (0 - (((xB - xA) * (xC ^ 2 + yC ^ 2 - (xA ^ 2 + yA ^ 2)) -
      (xC - xA) * (xB ^ 2 + yB ^ 2 - (xA ^ 2 + yA ^ 2))) / (2 * ΔG))) ^ 2 =
    (xA - (((xB ^ 2 + yB ^ 2 - (xA ^ 2 + yA ^ 2)) * (yC - yA) -
      (xC ^ 2 + yC ^ 2 - (xA ^ 2 + yA ^ 2)) * (yB - yA)) / (2 * ΔG))) ^ 2 +
    (yA - (((xB - xA) * (xC ^ 2 + yC ^ 2 - (xA ^ 2 + yA ^ 2)) -
      (xC - xA) * (xB ^ 2 + yB ^ 2 - (xA ^ 2 + yA ^ 2))) / (2 * ΔG))) ^ 2 ↔
    (xA * yB - yA * xB) * (xC ^ 2 + yC ^ 2) + (xB * yC - yB * xC) * (xA ^ 2 + yA ^ 2) +
      (xC * yA - yC * xA) * (xB ^ 2 + yB ^ 2) = 0
  have hid :
      ((0 - (((xB ^ 2 + yB ^ 2 - (xA ^ 2 + yA ^ 2)) * (yC - yA) -
        (xC ^ 2 + yC ^ 2 - (xA ^ 2 + yA ^ 2)) * (yB - yA)) / (2 * ΔG))) ^ 2 +
      (0 - (((xB - xA) * (xC ^ 2 + yC ^ 2 - (xA ^ 2 + yA ^ 2)) -
        (xC - xA) * (xB ^ 2 + yB ^ 2 - (xA ^ 2 + yA ^ 2))) / (2 * ΔG))) ^ 2) -
      ((xA - (((xB ^ 2 + yB ^ 2 - (xA ^ 2 + yA ^ 2)) * (yC - yA) -
        (xC ^ 2 + yC ^ 2 - (xA ^ 2 + yA ^ 2)) * (yB - yA)) / (2 * ΔG))) ^ 2 +
      (yA - (((xB - xA) * (xC ^ 2 + yC ^ 2 - (xA ^ 2 + yA ^ 2)) -
        (xC - xA) * (xB ^ 2 + yB ^ 2 - (xA ^ 2 + yA ^ 2))) / (2 * ΔG))) ^ 2) =
      -((xA * yB - yA * xB) * (xC ^ 2 + yC ^ 2) + (xB * yC - yB * xC) * (xA ^ 2 + yA ^ 2) +
        (xC * yA - yC * xA) * (xB ^ 2 + yB ^ 2)) / ΔG := by
    field_simp [hΔG]
    dsimp [ΔG]
    ring
  rw [← sub_eq_zero, hid, div_eq_zero_iff, neg_eq_zero]
  simp [hΔG]

private theorem ptolemy_centroid_poly_core (c x₃ y₃ u v da db ax ay bx by_ k : ℝ)
    (hda : da = (x₃ - c) * v - y₃ * (u - c))
    (hdb : db = x₃ * v - y₃ * u)
    (hax : ax = v * (x₃ * u + y₃ * v) * (v - y₃) + db * v * (u - c - x₃))
    (hay : ay = v * (x₃ * u + y₃ * v) * (x₃ - u) + db * u * (c - u) - db * v * y₃)
    (hbx : bx = v * ((x₃ - c) * (u - c) + y₃ * v) * (v - y₃) + da * v * (u + c - x₃))
    (hby : by_ = v * ((x₃ - c) * (u - c) + y₃ * v) * (x₃ - u) + da * u * (c - u) - da * v * y₃)
    (hk : k = db * ((x₃ - c) * (u - c) + y₃ * v) + da * (x₃ * u + y₃ * v)) :
    (ax * by_ - ay * bx) * v * k * ((v - y₃) ^ 2 + (x₃ - u) ^ 2) +
      da * (bx * (x₃ - u) - by_ * (v - y₃)) * (ax ^ 2 + ay ^ 2) +
      db * ((v - y₃) * ay - (x₃ - u) * ax) * (bx ^ 2 + by_ ^ 2) = 0 := by
  set dx := x₃ - u
  set dy := v - y₃
  set W := u * (u - c) + v * y₃
  have hda' : da = dx * v + (u - c) * dy := by rw [hda]; dsimp [dx, dy]; ring
  have hdb' : db = dx * v + u * dy := by rw [hdb]; dsimp [dx, dy]; ring
  have hax' : ax = v * (W + u * (dx + c)) * dy - v * db * (dx + c) := by
    rw [hax]; dsimp [W, dx, dy]; ring
  have hay' : ay = v * (W + u * (dx + c)) * dx - db * W := by
    rw [hay]; dsimp [W, dx]; ring
  have hbx' : bx = v * (W + (u - c) * (dx - c)) * dy - v * da * (dx - c) := by
    rw [hbx]; dsimp [W, dx, dy]; ring
  have hby' : by_ = v * (W + (u - c) * (dx - c)) * dx - da * W := by
    rw [hby]; dsimp [W, dx]; ring
  have hk' : k = db * (W + (u - c) * (dx - c)) + da * (W + u * (dx + c)) := by
    rw [hk]; dsimp [W, dx]; ring
  change (ax * by_ - ay * bx) * v * k * (dy ^ 2 + dx ^ 2) +
    da * (bx * dx - by_ * dy) * (ax ^ 2 + ay ^ 2) +
    db * (dy * ay - dx * ax) * (bx ^ 2 + by_ ^ 2) = 0
  have hlhs1 : ax * by_ - ay * bx =
      c * v * dy ^ 2 * W ^ 2 - 2 * c * v ^ 2 * dx ^ 2 * dy * W + c * v ^ 3 * dx ^ 4
      - c ^ 3 * v ^ 3 * dx ^ 2 := by
    rw [hax', hay', hbx', hby', hda', hdb']; ring
  have hvkd2 : v * k * (dy ^ 2 + dx ^ 2) =
      2 * v ^ 2 * dx * dy ^ 2 * W + 2 * v ^ 2 * dx ^ 3 * W + 2 * u * v * dy ^ 3 * W
      + 2 * u * v * dx ^ 2 * dy * W + 2 * u * v ^ 2 * dx ^ 2 * dy ^ 2 + 2 * u * v ^ 2 * dx ^ 4
      + 2 * u ^ 2 * v * dx * dy ^ 3 + 2 * u ^ 2 * v * dx ^ 3 * dy - c * v * dy ^ 3 * W
      - c * v * dx ^ 2 * dy * W - c * v ^ 2 * dx ^ 2 * dy ^ 2 - c * v ^ 2 * dx ^ 4
      - 2 * c * u * v * dx * dy ^ 3 - 2 * c * u * v * dx ^ 3 * dy
      + c ^ 2 * v ^ 2 * dx * dy ^ 2 + c ^ 2 * v ^ 2 * dx ^ 3 := by
    rw [hk', hda', hdb']; ring
  have hlhs2 : bx * dx - by_ * dy = da * (W * dy - v * (dx - c) * dx) := by
    rw [hbx', hby']; ring
  have hlhs3 : dy * ay - dx * ax = db * (v * (dx + c) * dx - W * dy) := by
    rw [hay', hax']; ring
  have hsA : ax ^ 2 + ay ^ 2 =
      v ^ 2 * dy ^ 2 * W ^ 2 - 2 * v ^ 3 * dx ^ 2 * dy * W + v ^ 4 * dx ^ 4
      + u ^ 2 * dy ^ 2 * W ^ 2 - 2 * u ^ 2 * v * dx ^ 2 * dy * W + u ^ 2 * v ^ 2 * dx ^ 4
      - 2 * c * v ^ 3 * dx * dy * W + 2 * c * v ^ 4 * dx ^ 3 - 2 * c * u ^ 2 * v * dx * dy * W
      + 2 * c * u ^ 2 * v ^ 2 * dx ^ 3 + c ^ 2 * v ^ 4 * dx ^ 2
      + c ^ 2 * u ^ 2 * v ^ 2 * dx ^ 2 := by
    rw [hax', hay', hdb']; ring
  have hsB : bx ^ 2 + by_ ^ 2 =
      v ^ 2 * dy ^ 2 * W ^ 2 - 2 * v ^ 3 * dx ^ 2 * dy * W + v ^ 4 * dx ^ 4
      + u ^ 2 * dy ^ 2 * W ^ 2 - 2 * u ^ 2 * v * dx ^ 2 * dy * W + u ^ 2 * v ^ 2 * dx ^ 4
      + 2 * c * v ^ 3 * dx * dy * W - 2 * c * v ^ 4 * dx ^ 3 - 2 * c * u * dy ^ 2 * W ^ 2
      + 4 * c * u * v * dx ^ 2 * dy * W - 2 * c * u * v ^ 2 * dx ^ 4
      + 2 * c * u ^ 2 * v * dx * dy * W - 2 * c * u ^ 2 * v ^ 2 * dx ^ 3
      + c ^ 2 * dy ^ 2 * W ^ 2 - 2 * c ^ 2 * v * dx ^ 2 * dy * W + c ^ 2 * v ^ 2 * dx ^ 4
      + c ^ 2 * v ^ 4 * dx ^ 2 - 4 * c ^ 2 * u * v * dx * dy * W
      + 4 * c ^ 2 * u * v ^ 2 * dx ^ 3 + c ^ 2 * u ^ 2 * v ^ 2 * dx ^ 2
      + 2 * c ^ 3 * v * dx * dy * W - 2 * c ^ 3 * v ^ 2 * dx ^ 3
      - 2 * c ^ 3 * u * v ^ 2 * dx ^ 2 + c ^ 4 * v ^ 2 * dx ^ 2 := by
    rw [hbx', hby', hda']; ring
  have hterm1 : (ax * by_ - ay * bx) * v * k * (dy ^ 2 + dx ^ 2) =
      (ax * by_ - ay * bx) * (v * k * (dy ^ 2 + dx ^ 2)) := by ring
  rw [hterm1, hlhs1, hvkd2, hlhs2, hlhs3, hsA, hsB, hda', hdb']
  dsimp [W, dy]
  ring

private theorem ptolemy_centroid_factor (da db v ax ay bx by_ k dx dy : ℝ) :
    (da * ax * (db * by_) - da * ay * (db * bx)) * ((v * (k * dy)) ^ 2 + (v * (k * dx)) ^ 2) +
      (db * bx * (v * (k * dx)) - db * by_ * (v * (k * dy))) * ((da * ax) ^ 2 + (da * ay) ^ 2) +
      (v * (k * dy) * (da * ay) - v * (k * dx) * (da * ax)) * ((db * bx) ^ 2 + (db * by_) ^ 2) =
    da * db * v * k *
      ((ax * by_ - ay * bx) * v * k * (dy ^ 2 + dx ^ 2) +
        da * (bx * dx - by_ * dy) * (ax ^ 2 + ay ^ 2) +
        db * (dy * ay - dx * ax) * (bx ^ 2 + by_ ^ 2)) := by
  ring

private theorem ptolemy_centroid_poly (c x₃ y₃ u v : ℝ) :
    let DA := (x₃ - c) * v - y₃ * (u - c)
    let DB := x₃ * v - y₃ * u
    let pA := (x₃ - c) * (u - c) + y₃ * v
    let pB := x₃ * u + y₃ * v
    let ax := v * pB * (v - y₃) + DB * v * (u - c - x₃)
    let ay := v * pB * (x₃ - u) + DB * u * (c - u) - DB * v * y₃
    let bx := v * pA * (v - y₃) + DA * v * (u + c - x₃)
    let by_ := v * pA * (x₃ - u) + DA * u * (c - u) - DA * v * y₃
    let K := DB * pA + DA * pB
    (ax * by_ - ay * bx) * v * K * ((v - y₃) ^ 2 + (x₃ - u) ^ 2) +
      DA * (bx * (x₃ - u) - by_ * (v - y₃)) * (ax ^ 2 + ay ^ 2) +
      DB * ((v - y₃) * ay - (x₃ - u) * ax) * (bx ^ 2 + by_ ^ 2) = 0 :=
  ptolemy_centroid_poly_core c x₃ y₃ u v _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl

private theorem concyclic_centroids_unitBase (c x₃ y₃ u v : ℝ)
    (hc : 0 < c) (hy₃ : y₃ ≠ 0)
    (hBPC : AffineIndependent ℝ
      ![(!₂[c, 0] : EuclideanSpace ℝ (Fin 2)), !₂[u, v], !₂[x₃, y₃]])
    (hCPA : AffineIndependent ℝ
      ![(!₂[x₃, y₃] : EuclideanSpace ℝ (Fin 2)), !₂[u, v], !₂[0, 0]])
    (hPAB : AffineIndependent ℝ
      ![(!₂[u, v] : EuclideanSpace ℝ (Fin 2)), !₂[0, 0], !₂[c, 0]]) :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[c, 0]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[x₃, y₃]
    let HA := (mkTriangle hBPC).orthocenter
    let HB := (mkTriangle hCPA).orthocenter
    let HC := (mkTriangle hPAB).orthocenter
    let G := (1 / 3 : ℝ) • (A + B + C)
    let GA := (1 / 3 : ℝ) • (A + HB + HC)
    let GB := (1 / 3 : ℝ) • (B + HC + HA)
    let GC := (1 / 3 : ℝ) • (C + HA + HB)
    Concyclic ({G, GA, GB, GC} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro A B C HA HB HC G GA GB GC
  set DA := (x₃ - c) * v - y₃ * (u - c)
  set DB := x₃ * v - y₃ * u
  set pA := (x₃ - c) * (u - c) + y₃ * v
  set pB := x₃ * u + y₃ * v
  have hDA : DA ≠ 0 := by
    have hΔ := (affineIndependent_eucl_iff B !₂[u, v] C).mp hBPC
    change ((u - c) * (y₃ - 0) - (v - 0) * (x₃ - c)) ≠ 0 at hΔ
    intro h0
    apply hΔ
    dsimp [DA] at h0
    linarith
  have hDB : DB ≠ 0 := by
    have hΔ := (affineIndependent_eucl_iff C !₂[u, v] A).mp hCPA
    change ((u - x₃) * (0 - y₃) - (v - y₃) * (0 - x₃)) ≠ 0 at hΔ
    intro h0
    apply hΔ
    dsimp [DB] at h0
    linarith
  have hv : v ≠ 0 := by
    have hΔ := (affineIndependent_eucl_iff !₂[u, v] A B).mp hPAB
    change ((0 - u) * (0 - v) - (0 - v) * (c - u)) ≠ 0 at hΔ
    intro hv0
    apply hΔ
    rw [hv0]
    ring
  have hHA_eq : HA = !₂[c + pA * (v - y₃) / DA, pA * (x₃ - u) / DA] :=
    orthocenter_unitBase_BPC c x₃ y₃ u v hBPC
  have hHB_eq : HB = !₂[pB * (v - y₃) / DB, pB * (x₃ - u) / DB] :=
    orthocenter_unitBase_CPA x₃ y₃ u v hCPA
  have hHC_eq : HC = !₂[u, u * (c - u) / v] :=
    orthocenter_unitBase_PAB c u v hPAB
  set D := 3 * DA * DB * v
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hDA) hDB) hv
  set ax := v * pB * (v - y₃) + DB * v * (u - c - x₃)
  set ay := v * pB * (x₃ - u) + DB * u * (c - u) - DB * v * y₃
  set bx := v * pA * (v - y₃) + DA * v * (u + c - x₃)
  set by_ := v * pA * (x₃ - u) + DA * u * (c - u) - DA * v * y₃
  set K := DB * pA + DA * pB
  set cx := K * (v - y₃)
  set cy := K * (x₃ - u)
  set GAs : EuclideanSpace ℝ (Fin 2) := !₂[DA * ax, DA * ay]
  set GBs : EuclideanSpace ℝ (Fin 2) := !₂[DB * bx, DB * by_]
  set GCs : EuclideanSpace ℝ (Fin 2) := !₂[v * cx, v * cy]
  have hGs : D • (G - G) = !₂[0, 0] := by
    ext i
    fin_cases i <;> simp
  have hGAs : D • (GA - G) = GAs := by
    ext i
    fin_cases i
    · change D * ((1 / 3 : ℝ) * (0 + HB 0 + HC 0) - (1 / 3 : ℝ) * (0 + c + x₃)) = DA * ax
      rw [hHB_eq, hHC_eq]
      change D * ((1 / 3 : ℝ) * (0 + pB * (v - y₃) / DB + u) -
        (1 / 3 : ℝ) * (0 + c + x₃)) = DA * ax
      dsimp [D, ax]; field_simp [hDB]; ring
    · change D * ((1 / 3 : ℝ) * (0 + HB 1 + HC 1) - (1 / 3 : ℝ) * (0 + 0 + y₃)) = DA * ay
      rw [hHB_eq, hHC_eq]
      change D * ((1 / 3 : ℝ) * (0 + pB * (x₃ - u) / DB + u * (c - u) / v) -
        (1 / 3 : ℝ) * (0 + 0 + y₃)) = DA * ay
      dsimp [D, ay]; field_simp [hDB, hv]; ring
  have hGBs : D • (GB - G) = GBs := by
    ext i
    fin_cases i
    · change D * ((1 / 3 : ℝ) * (c + HC 0 + HA 0) - (1 / 3 : ℝ) * (0 + c + x₃)) = DB * bx
      rw [hHC_eq, hHA_eq]
      change D * ((1 / 3 : ℝ) * (c + u + (c + pA * (v - y₃) / DA)) -
        (1 / 3 : ℝ) * (0 + c + x₃)) = DB * bx
      dsimp [D, bx]; field_simp [hDA]; ring
    · change D * ((1 / 3 : ℝ) * (0 + HC 1 + HA 1) - (1 / 3 : ℝ) * (0 + 0 + y₃)) = DB * by_
      rw [hHC_eq, hHA_eq]
      change D * ((1 / 3 : ℝ) * (0 + u * (c - u) / v + pA * (x₃ - u) / DA) -
        (1 / 3 : ℝ) * (0 + 0 + y₃)) = DB * by_
      dsimp [D, by_]; field_simp [hDA, hv]; ring
  have hGCs : D • (GC - G) = GCs := by
    ext i
    fin_cases i
    · change D * ((1 / 3 : ℝ) * (x₃ + HA 0 + HB 0) - (1 / 3 : ℝ) * (0 + c + x₃)) = v * cx
      rw [hHA_eq, hHB_eq]
      change D * ((1 / 3 : ℝ) * (x₃ + (c + pA * (v - y₃) / DA) + pB * (v - y₃) / DB) -
        (1 / 3 : ℝ) * (0 + c + x₃)) = v * cx
      dsimp [D, cx, K]; field_simp [hDA, hDB]; ring
    · change D * ((1 / 3 : ℝ) * (y₃ + HA 1 + HB 1) - (1 / 3 : ℝ) * (0 + 0 + y₃)) = v * cy
      rw [hHA_eq, hHB_eq]
      change D * ((1 / 3 : ℝ) * (y₃ + pA * (x₃ - u) / DA + pB * (x₃ - u) / DB) -
        (1 / 3 : ℝ) * (0 + 0 + y₃)) = v * cy
      dsimp [D, cy, K]; field_simp [hDA, hDB]; ring
  let tr : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x - G
  let trInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x + G
  have htr_iso : Isometry tr := Isometry.of_dist_eq fun x y ↦ dist_sub_right x y G
  have htrInv_iso : Isometry trInv := Isometry.of_dist_eq fun x y ↦ dist_add_right x y G
  have htr_iff : Concyclic (tr '' {G, GA, GB, GC}) ↔ Concyclic {G, GA, GB, GC} := by
    refine ⟨fun h ↦ ⟨?_, coplanar_eucl _⟩, fun h ↦ ⟨htr_iso.cospherical h.1, coplanar_eucl _⟩⟩
    have hinv : trInv '' (tr '' {G, GA, GB, GC}) = {G, GA, GB, GC} := by
      ext x
      simp only [tr, trInv, sub_add_cancel, Set.mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact hp
      · intro hx; exact ⟨x, hx, rfl⟩
    rw [← hinv]
    exact htrInv_iso.cospherical h.1
  have htr_img : tr '' {G, GA, GB, GC} = {G - G, GA - G, GB - G, GC - G} := by
    ext x
    simp only [tr, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl | rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨G, Or.inl rfl, rfl⟩
      · exact ⟨GA, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨GB, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨GC, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
  have himg : ((fun x : EuclideanSpace ℝ (Fin 2) ↦ D • x) '' {G - G, GA - G, GB - G, GC - G}) =
      {!₂[0, 0], GAs, GBs, GCs} := by
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl | rfl | rfl | rfl, rfl⟩
      · exact Or.inl hGs
      · exact Or.inr (Or.inl hGAs)
      · exact Or.inr (Or.inr (Or.inl hGBs))
      · exact Or.inr (Or.inr (Or.inr hGCs))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨G - G, Or.inl rfl, hGs⟩
      · exact ⟨GA - G, Or.inr (Or.inl rfl), hGAs⟩
      · exact ⟨GB - G, Or.inr (Or.inr (Or.inl rfl)), hGBs⟩
      · exact ⟨GC - G, Or.inr (Or.inr (Or.inr rfl)), hGCs⟩
  rw [← htr_iff, htr_img, ← concyclic_smul_iff hD, himg]
  set P₁ := y₃ * (u ^ 2 - v ^ 2) - c * y₃ * u - (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * v
  set P₂ := 2 * y₃ * v * (u - x₃)
  have hdet_id : (DB * bx - DA * ax) * (v * cy - DA * ay) -
      (DB * by_ - DA * ay) * (v * cx - DA * ax) =
      c * DA * DB * v * (P₁ ^ 2 + P₂ ^ 2) := by
    dsimp [ax, ay, bx, by_, cx, cy, K, pA, pB, DA, DB, P₁, P₂]
    ring
  by_cases hG : AffineIndependent ℝ ![GAs, GBs, GCs]
  · set TG := mkTriangle hG
    have hTG0 : TG.points 0 = GAs := by simp only [TG, mkTriangle_points_zero]
    have hTG1 : TG.points 1 = GBs := by simp only [TG, mkTriangle_points_one]
    have hTG2 : TG.points 2 = GCs := by simp only [TG, mkTriangle_points_two]
    set OG := TG.circumcenter
    have hptolemy :
        (GAs 0 * GBs 1 - GAs 1 * GBs 0) * (GCs 0 ^ 2 + GCs 1 ^ 2) +
          (GBs 0 * GCs 1 - GBs 1 * GCs 0) * (GAs 0 ^ 2 + GAs 1 ^ 2) +
          (GCs 0 * GAs 1 - GCs 1 * GAs 0) * (GBs 0 ^ 2 + GBs 1 ^ 2) = 0 := by
      change (DA * ax * (DB * by_) - DA * ay * (DB * bx)) * ((v * cx) ^ 2 + (v * cy) ^ 2) +
        (DB * bx * (v * cy) - DB * by_ * (v * cx)) * ((DA * ax) ^ 2 + (DA * ay) ^ 2) +
        (v * cx * (DA * ay) - v * cy * (DA * ax)) * ((DB * bx) ^ 2 + (DB * by_) ^ 2) = 0
      rw [ptolemy_centroid_factor DA DB v ax ay bx by_ K (x₃ - u) (v - y₃),
        ptolemy_centroid_poly c x₃ y₃ u v, mul_zero]
    have hdist_sq : dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) OG ^ 2 = dist GAs OG ^ 2 :=
      (dist_origin_circumcenter_sq_iff GAs GBs GCs hG).mpr hptolemy
    have hr0 : dist GAs OG = TG.circumradius := by
      rw [← hTG0]
      exact TG.dist_circumcenter_eq_circumradius 0
    have hr1 : dist GBs OG = TG.circumradius := by
      rw [← hTG1]
      exact TG.dist_circumcenter_eq_circumradius 1
    have hr2 : dist GCs OG = TG.circumradius := by
      rw [← hTG2]
      exact TG.dist_circumcenter_eq_circumradius 2
    have hdist0 : dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) OG = TG.circumradius := by
      rw [← hr0, ← sq_eq_sq₀ dist_nonneg dist_nonneg]
      exact hdist_sq
    refine ⟨⟨OG, TG.circumradius, ?_⟩, coplanar_eucl _⟩
    rintro p (rfl | rfl | rfl | hp)
    · exact hdist0
    · exact hr0
    · exact hr1
    · rw [Set.mem_singleton_iff.mp hp]
      exact hr2
  · have hdet0 : (DB * bx - DA * ax) * (v * cy - DA * ay) -
        (DB * by_ - DA * ay) * (v * cx - DA * ax) = 0 := by
      by_contra hne
      apply hG
      rw [affineIndependent_eucl_iff]
      exact hne
    rw [hdet_id] at hdet0
    have hpre : c * DA * DB * v ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hc.ne' hDA) hDB) hv
    have hsos : P₁ ^ 2 + P₂ ^ 2 = 0 := (mul_eq_zero.mp hdet0).resolve_left hpre
    have hP₁ : P₁ = 0 := by nlinarith [sq_nonneg P₁, sq_nonneg P₂]
    have hP₂ : P₂ = 0 := by nlinarith [sq_nonneg P₁, sq_nonneg P₂]
    have hu : u = x₃ := by
      have hprod : 2 * y₃ * v * (u - x₃) = 0 := hP₂
      have h2yv : 2 * y₃ * v ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hy₃) hv
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left h2yv)
    have hvy : y₃ ≠ v := by
      intro hvy
      apply hDB
      dsimp [DB]
      rw [hu, hvy]
      ring
    have horth_cond : y₃ * v + x₃ ^ 2 - c * x₃ = 0 := by
      have hfac : (y₃ - v) * (y₃ * v + x₃ ^ 2 - c * x₃) = 0 := by
        calc (y₃ - v) * (y₃ * v + x₃ ^ 2 - c * x₃)
            = P₁ := by dsimp [P₁]; rw [hu]; ring
          _ = 0 := hP₁
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hvy)
    have hHA_A : HA = A := by
      rw [hHA_eq]
      ext i
      fin_cases i
      · change c + pA * (v - y₃) / DA = 0
        field_simp [hDA]
        dsimp [pA, DA]
        rw [hu]
        linear_combination (v - y₃) * horth_cond
      · change pA * (x₃ - u) / DA = 0
        rw [hu, sub_self, mul_zero, zero_div]
    have hHB_B : HB = B := by
      rw [hHB_eq]
      ext i
      fin_cases i
      · change pB * (v - y₃) / DB = c
        field_simp [hDB]
        dsimp [pB, DB]
        rw [hu]
        linear_combination (v - y₃) * horth_cond
      · change pB * (x₃ - u) / DB = 0
        rw [hu, sub_self, mul_zero, zero_div]
    have hHC_C : HC = C := by
      rw [hHC_eq]
      ext i
      fin_cases i
      · change u = x₃
        exact hu
      · change u * (c - u) / v = y₃
        field_simp [hv]
        rw [hu]
        linear_combination -horth_cond
    have hGA_G : GA = G := by dsimp [GA, G]; rw [hHB_B, hHC_C]
    have hGB_G : GB = G := by dsimp [GB, G]; rw [hHC_C, hHA_A]; congr 1; abel
    have hGC_G : GC = G := by dsimp [GC, G]; rw [hHA_A, hHB_B]; congr 1; abel
    have h0_eq : (0 : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] := by
      ext i; fin_cases i <;> rfl
    have hGA_eq : GAs = !₂[0, 0] := by rw [← hGAs, hGA_G, sub_self, smul_zero, h0_eq]
    have hGB_eq : GBs = !₂[0, 0] := by rw [← hGBs, hGB_G, sub_self, smul_zero, h0_eq]
    have hGC_eq : GCs = !₂[0, 0] := by rw [← hGCs, hGC_G, sub_self, smul_zero, h0_eq]
    have hset : ({!₂[0, 0], GAs, GBs, GCs} : Set (EuclideanSpace ℝ (Fin 2))) = {!₂[0, 0]} := by
      rw [hGA_eq, hGB_eq, hGC_eq]
      ext p
      simp
    rw [hset]
    exact concyclic_singleton !₂[0, 0]

/-- **Theorem 3.1 (`\label{thm:concyclic}`, Concyclic Centroids)**: For a triangle $T = A B C$ and a
point $P_0$ not on the sidelines of $T$, let $H_A, H_B, H_C$ be the orthocenters of $B P_0 C$,
$C P_0 A$, $P_0 A B$, and let $G, G_A, G_B, G_C$ be the centroids of $A B C$, $A H_B H_C$,
$B H_C H_A$, $C H_A H_B$. Then $G, G_A, G_B, G_C$ are concyclic. -/
theorem concyclic_centroids {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    (T : Affine.Triangle ℝ P) (P₀ : P)
    (hBPC : AffineIndependent ℝ ![T.points 1, P₀, T.points 2])
    (hCPA : AffineIndependent ℝ ![T.points 2, P₀, T.points 0])
    (hPAB : AffineIndependent ℝ ![P₀, T.points 0, T.points 1])
    (hA : AffineIndependent ℝ
      ![T.points 0, subOrthocenterB hCPA, subOrthocenterC hPAB])
    (hB : AffineIndependent ℝ
      ![T.points 1, subOrthocenterC hPAB, subOrthocenterA hBPC])
    (hC : AffineIndependent ℝ
      ![T.points 2, subOrthocenterA hBPC, subOrthocenterB hCPA]) :
    Concyclic
      ({T.centroid, (orthocenterTriangleA hA).centroid,
        (orthocenterTriangleB hB).centroid, (orthocenterTriangleC hC).centroid} : Set P) := by
  have hAB : T.points 0 ≠ T.points 1 := T.independent.injective.ne (by decide)
  obtain ⟨e, he0, he1⟩ := exists_unitBase_chart hAB
  set c := dist (T.points 0) (T.points 1)
  have hc : 0 < c := dist_pos.mpr hAB
  set x₃ := e (T.points 2) 0
  set y₃ := e (T.points 2) 1
  set u := e P₀ 0
  set v := e P₀ 1
  have he2 : e (T.points 2) = !₂[x₃, y₃] := by
    ext i
    fin_cases i <;> rfl
  have heP : e P₀ = !₂[u, v] := by
    ext i
    fin_cases i <;> rfl
  have hy₃ : y₃ ≠ 0 := by
    have hT' : AffineIndependent ℝ ![e (T.points 0), e (T.points 1), e (T.points 2)] := by
      have hp : ![e (T.points 0), e (T.points 1), e (T.points 2)] = e ∘ T.points := by
        ext i
        fin_cases i <;> rfl
      rw [hp]
      exact T.independent.map' e.toAffineMap e.injective
    rw [he0, he1, he2, affineIndependent_eucl_iff] at hT'
    intro hy0
    apply hT'
    change (c - 0) * (y₃ - 0) - (0 - 0) * (x₃ - 0) = 0
    rw [hy0]
    ring
  have hBPC' : AffineIndependent ℝ
      ![(!₂[c, 0] : EuclideanSpace ℝ (Fin 2)), !₂[u, v], !₂[x₃, y₃]] := by
    rw [← he1, ← heP, ← he2]
    have hp : ![e (T.points 1), e P₀, e (T.points 2)] = e ∘ ![T.points 1, P₀, T.points 2] := by
      ext i
      fin_cases i <;> rfl
    rw [hp]
    exact hBPC.map' e.toAffineMap e.injective
  have hCPA' : AffineIndependent ℝ
      ![(!₂[x₃, y₃] : EuclideanSpace ℝ (Fin 2)), !₂[u, v], !₂[0, 0]] := by
    rw [← he2, ← heP, ← he0]
    have hp : ![e (T.points 2), e P₀, e (T.points 0)] = e ∘ ![T.points 2, P₀, T.points 0] := by
      ext i
      fin_cases i <;> rfl
    rw [hp]
    exact hCPA.map' e.toAffineMap e.injective
  have hPAB' : AffineIndependent ℝ
      ![(!₂[u, v] : EuclideanSpace ℝ (Fin 2)), !₂[0, 0], !₂[c, 0]] := by
    rw [← heP, ← he0, ← he1]
    have hp : ![e P₀, e (T.points 0), e (T.points 1)] = e ∘ ![P₀, T.points 0, T.points 1] := by
      ext i
      fin_cases i <;> rfl
    rw [hp]
    exact hPAB.map' e.toAffineMap e.injective
  have hHA_map : e (subOrthocenterA hBPC) = (mkTriangle hBPC').orthocenter := by
    rw [subOrthocenterA_def]
    change e.toAffineIsometry (mkTriangle hBPC).orthocenter = _
    rw [← orthocenter_map (mkTriangle hBPC) e.toAffineIsometry]
    congr 1
    apply Affine.Simplex.ext
    intro i
    fin_cases i
    · change (e.toAffineIsometry ∘ (mkTriangle hBPC).points) 0 = (mkTriangle hBPC').points 0
      simp only [Function.comp_apply, mkTriangle_points_zero]; exact he1
    · change (e.toAffineIsometry ∘ (mkTriangle hBPC).points) 1 = (mkTriangle hBPC').points 1
      simp only [Function.comp_apply, mkTriangle_points_one]; exact heP
    · change (e.toAffineIsometry ∘ (mkTriangle hBPC).points) 2 = (mkTriangle hBPC').points 2
      simp only [Function.comp_apply, mkTriangle_points_two]; exact he2
  have hHB_map : e (subOrthocenterB hCPA) = (mkTriangle hCPA').orthocenter := by
    rw [subOrthocenterB_def]
    change e.toAffineIsometry (mkTriangle hCPA).orthocenter = _
    rw [← orthocenter_map (mkTriangle hCPA) e.toAffineIsometry]
    congr 1
    apply Affine.Simplex.ext
    intro i
    fin_cases i
    · change (e.toAffineIsometry ∘ (mkTriangle hCPA).points) 0 = (mkTriangle hCPA').points 0
      simp only [Function.comp_apply, mkTriangle_points_zero]; exact he2
    · change (e.toAffineIsometry ∘ (mkTriangle hCPA).points) 1 = (mkTriangle hCPA').points 1
      simp only [Function.comp_apply, mkTriangle_points_one]; exact heP
    · change (e.toAffineIsometry ∘ (mkTriangle hCPA).points) 2 = (mkTriangle hCPA').points 2
      simp only [Function.comp_apply, mkTriangle_points_two]; exact he0
  have hHC_map : e (subOrthocenterC hPAB) = (mkTriangle hPAB').orthocenter := by
    rw [subOrthocenterC_def]
    change e.toAffineIsometry (mkTriangle hPAB).orthocenter = _
    rw [← orthocenter_map (mkTriangle hPAB) e.toAffineIsometry]
    congr 1
    apply Affine.Simplex.ext
    intro i
    fin_cases i
    · change (e.toAffineIsometry ∘ (mkTriangle hPAB).points) 0 = (mkTriangle hPAB').points 0
      simp only [Function.comp_apply, mkTriangle_points_zero]; exact heP
    · change (e.toAffineIsometry ∘ (mkTriangle hPAB).points) 1 = (mkTriangle hPAB').points 1
      simp only [Function.comp_apply, mkTriangle_points_one]; exact he0
    · change (e.toAffineIsometry ∘ (mkTriangle hPAB).points) 2 = (mkTriangle hPAB').points 2
      simp only [Function.comp_apply, mkTriangle_points_two]; exact he1
  have hG_map : e T.centroid =
      (1 / 3 : ℝ) • ((!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) + !₂[c, 0] + !₂[x₃, y₃]) := by
    have hc_eq : e T.centroid =
        (⟨e ∘ T.points, T.independent.map' e.toAffineMap e.injective⟩ :
          Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))).centroid :=
      (Affine.Simplex.centroid_map T e.toAffineMap e.injective).symm
    rw [hc_eq, centroid_eq_coord]
    change (1 / 3 : ℝ) • (e (T.points 0) + e (T.points 1) + e (T.points 2)) = _
    rw [he0, he1, he2]
  have hGA_map : e (orthocenterTriangleA hA).centroid =
      (1 / 3 : ℝ) • ((!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) +
        (mkTriangle hCPA').orthocenter + (mkTriangle hPAB').orthocenter) := by
    have hc_eq : e (orthocenterTriangleA hA).centroid =
        (⟨e ∘ (orthocenterTriangleA hA).points,
          (orthocenterTriangleA hA).independent.map' e.toAffineMap e.injective⟩ :
          Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))).centroid :=
      (Affine.Simplex.centroid_map (orthocenterTriangleA hA) e.toAffineMap e.injective).symm
    rw [hc_eq, centroid_eq_coord]
    simp only [orthocenterTriangleA_def, Function.comp_apply, mkTriangle_points_zero,
      mkTriangle_points_one, mkTriangle_points_two]
    rw [he0, hHB_map, hHC_map]
  have hGB_map : e (orthocenterTriangleB hB).centroid =
      (1 / 3 : ℝ) • ((!₂[c, 0] : EuclideanSpace ℝ (Fin 2)) +
        (mkTriangle hPAB').orthocenter + (mkTriangle hBPC').orthocenter) := by
    have hc_eq : e (orthocenterTriangleB hB).centroid =
        (⟨e ∘ (orthocenterTriangleB hB).points,
          (orthocenterTriangleB hB).independent.map' e.toAffineMap e.injective⟩ :
          Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))).centroid :=
      (Affine.Simplex.centroid_map (orthocenterTriangleB hB) e.toAffineMap e.injective).symm
    rw [hc_eq, centroid_eq_coord]
    simp only [orthocenterTriangleB_def, Function.comp_apply, mkTriangle_points_zero,
      mkTriangle_points_one, mkTriangle_points_two]
    rw [he1, hHC_map, hHA_map]
  have hGC_map : e (orthocenterTriangleC hC).centroid =
      (1 / 3 : ℝ) • ((!₂[x₃, y₃] : EuclideanSpace ℝ (Fin 2)) +
        (mkTriangle hBPC').orthocenter + (mkTriangle hCPA').orthocenter) := by
    have hc_eq : e (orthocenterTriangleC hC).centroid =
        (⟨e ∘ (orthocenterTriangleC hC).points,
          (orthocenterTriangleC hC).independent.map' e.toAffineMap e.injective⟩ :
          Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))).centroid :=
      (Affine.Simplex.centroid_map (orthocenterTriangleC hC) e.toAffineMap e.injective).symm
    rw [hc_eq, centroid_eq_coord]
    simp only [orthocenterTriangleC_def, Function.comp_apply, mkTriangle_points_zero,
      mkTriangle_points_one, mkTriangle_points_two]
    rw [he2, hHA_map, hHB_map]
  rw [← concyclic_map_iff e]
  simp only [Set.image_insert_eq, Set.image_singleton, hG_map, hGA_map, hGB_map, hGC_map]
  exact concyclic_centroids_unitBase c x₃ y₃ u v hc hy₃ hBPC' hCPA' hPAB'

end ConcyclicCentroidsTheorem

end Papers.arxiv_2312_02024
