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
public import Papers.arxiv_2303_14216.ConformingP1Mesh

import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.Triangle

/-!
# 2D Triangle Edge Geometry, Outward Normals, and Delaunay Edge Weight Nonnegativity

Planar edge combinatorics, outward facet unit normals, canonical edge orientations, exact 2D
cotangent edge-weight formulas, and unconditional Delaunay edge-weight nonnegativity on 2D
conforming simplicial meshes (`SimplicialMesh`) for Arjun Vijaywargiya and
Guosheng Fu, *Two Finite Element Approaches for the Porous Medium Equation that are Positivity
Preserving and Energy Stable* (`arXiv:2303.14216v1`, `main.tex`).

## Main declarations

- **Triangle edge geometry & outward normals**: `oppEdge`,
  `elemEdges`, `edgeLength`, `edgeMidpoint`,
  `outwardNormal`, `sum_edgeLength_smul_outwardNormal`,
  `sum_edgeLength_mul_inner_edgeMidpoint_outwardNormal`.
- **2D mesh edge classification & canonical orientation**:
  `SimplicialMesh.edgeElems`, `SimplicialMesh.interiorEdges`,
  `SimplicialMesh.boundaryEdges`,
  `SimplicialMesh.edgeOutwardNormal`,
  `SimplicialMesh.card_edgeElems_le_two`,
  `SimplicialMesh.edges_eq_interiorEdges_union_boundaryEdges`,
  `SimplicialMesh.edgeOutwardNormal_eq_neg_of_interiorEdge`,
  `SimplicialMesh.opposite_sides_of_interiorEdge`,
  `SimplicialMesh.edgeOrientElem`, `SimplicialMesh.unitEdgeNormal`,
  `SimplicialMesh.edgeRelSign`.
- **2D edge weights & Delaunay nonnegativity**:
  `localEdgeWeight_pair_eq_inner_div`, `localEdgeWeight_oppEdge`,
  `SimplicialMesh.totalEdgeWeight_eq_sum_edgeElems`,
  `SimplicialMesh.totalEdgeWeight_nonneg_of_mem_interiorEdges`,
  `SimplicialMesh.totalEdgeWeight_nonneg_of_isDelaunay_of_nonobtuse_boundary`.

## Source correspondence

- `main.tex`, Section 2.1 (lines 268–297) and
  Section 3 (lines 494–578, (33)): 2D edge set decomposition into interior and
  boundary edges, triangle outward normals $\mathbf{n}_K$, local weights
  $\omega_E^K = \frac{1}{2}\cot\theta_E^K$, and assembled interior edge-weight nonnegativity
  $\omega_E \ge 0$ under the Delaunay circumsphere condition `SimplicialMesh.IsDelaunay`.
-/

public section

namespace Papers.arxiv_2303_14216

open Filter MeasureTheory Topology
open scoped RealInnerProductSpace

section PlanarVectorHelpers

private def rotR2 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-v 1, v 0]

private lemma inner_r2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_r2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_r2]; ring

private lemma norm_rotR2 (v : EuclideanSpace ℝ (Fin 2)) : ‖rotR2 v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_r2, norm_sq_r2]
  simp [rotR2]; ring

private lemma r2_rot_decomp {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (w : EuclideanSpace ℝ (Fin 2)) :
    w = ⟪w, u⟫ • u + ⟪w, rotR2 u⟫ • rotR2 u := by
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    rw [norm_sq_r2, one_pow] at h; exact h
  have hwu : ⟪w, u⟫ = w 0 * u 0 + w 1 * u 1 := inner_r2 w u
  have hwru : ⟪w, rotR2 u⟫ = -(w 0 * u 1) + w 1 * u 0 := by
    rw [inner_r2]; simp [rotR2]
  ext i; fin_cases i
  · change w 0 = ⟪w, u⟫ * u 0 + ⟪w, rotR2 u⟫ * (-u 1)
    rw [hwu, hwru]; linear_combination -w 0 * hu_sq
  · change w 1 = ⟪w, u⟫ * u 1 + ⟪w, rotR2 u⟫ * u 0
    rw [hwu, hwru]; linear_combination -w 1 * hu_sq

private lemma r2_unit_orth_eq_or_neg_rot {u n : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hperp : ⟪n, u⟫ = 0) :
    n = rotR2 u ∨ n = -rotR2 u := by
  have hdec := r2_rot_decomp hu n
  rw [hperp, zero_smul, zero_add] at hdec
  have hsq : ⟪n, rotR2 u⟫ ^ 2 = 1 := by
    have h := congrArg norm hdec
    rw [hn, norm_smul, norm_rotR2, hu, mul_one, Real.norm_eq_abs] at h
    have h' := congrArg (· ^ 2) h.symm
    simpa [sq_abs] using h'
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · left; simpa [h1] using hdec
  · right; simpa [h1] using hdec

private lemma r2_orth_eq_or_neg {v n₁ n₂ : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) (h1 : ⟪n₁, v⟫ = 0) (h2 : ⟪n₂, v⟫ = 0) :
    n₂ = n₁ ∨ n₂ = -n₁ := by
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have ho1 : ⟪n₁, u⟫ = 0 := by rw [real_inner_smul_right, h1, mul_zero]
  have ho2 : ⟪n₂, u⟫ = 0 := by rw [real_inner_smul_right, h2, mul_zero]
  rcases r2_unit_orth_eq_or_neg_rot hu hn₁ ho1 with rfl | rfl <;>
    rcases r2_unit_orth_eq_or_neg_rot hu hn₂ ho2 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr (neg_neg _).symm
  · exact Or.inl rfl

private lemma r2_orth_decomp {e₁ e₂ : EuclideanSpace ℝ (Fin 2)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hperp : ⟪e₂, e₁⟫ = 0)
    (w : EuclideanSpace ℝ (Fin 2)) :
    w = ⟪w, e₁⟫ • e₁ + ⟪w, e₂⟫ • e₂ := by
  rcases r2_unit_orth_eq_or_neg_rot he₁ he₂ hperp with rfl | rfl
  · exact r2_rot_decomp he₁ w
  · convert r2_rot_decomp he₁ w using 2
    simp [inner_neg_right]

private lemma r2_orth_inner {e₁ e₂ : EuclideanSpace ℝ (Fin 2)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hperp : ⟪e₂, e₁⟫ = 0)
    (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪x₁ • e₁ + y₁ • e₂, x₂ • e₁ + y₂ • e₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  have h1 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have h2 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  have h12 : ⟪e₁, e₂⟫ = 0 := by rw [real_inner_comm, hperp]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h1, h2, h12, hperp]
  ring

end PlanarVectorHelpers

section TriangleEdgeGeometry

/-- The edge of a 2D triangle `K` opposite vertex index `i : Fin 3`. -/
def oppEdge (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    Sym2 (EuclideanSpace ℝ (Fin 2)) :=
  s(K.points (i + 1), K.points (i + 2))

/-- Definitional unfolding of `oppEdge`. -/
theorem oppEdge_def (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    oppEdge K i = s(K.points (i + 1), K.points (i + 2)) := by rfl

private lemma fin3_add_one_ne_self (i : Fin 3) : i + 1 ≠ i := by fin_cases i <;> decide
private lemma fin3_add_two_ne_self (i : Fin 3) : i + 2 ≠ i := by fin_cases i <;> decide
private lemma fin3_add_one_ne_add_two (i : Fin 3) : i + 1 ≠ i + 2 := by fin_cases i <;> decide

/-- `oppEdge K` is injective on `Fin 3`. -/
theorem oppEdge_injective (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Function.Injective (oppEdge K) := by
  intro i j hij
  rw [oppEdge_def, oppEdge_def, Sym2.eq_iff] at hij
  rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h := K.independent.injective h1
    fin_cases i <;> fin_cases j <;> simp_all
  · have h := K.independent.injective h1
    have h' := K.independent.injective h2
    fin_cases i <;> fin_cases j <;> simp_all

/-- The finite set of three edges of a 2D triangle `K`. -/
noncomputable def elemEdges (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
  Finset.univ.image (oppEdge K)

/-- Definitional unfolding of `elemEdges`. -/
theorem elemEdges_def (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    elemEdges K = let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
      Finset.univ.image (oppEdge K) := by rfl

/-- Membership in `elemEdges K` via opposite vertex index `i : Fin 3`. -/
@[grind =]
theorem mem_elemEdges_iff (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    e ∈ elemEdges K ↔ ∃ i : Fin 3, oppEdge K i = e := by
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
  simp [elemEdges_def]

/-- `oppEdge K i` always belongs to `elemEdges K`. -/
theorem oppEdge_mem_elemEdges (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    oppEdge K i ∈ elemEdges K :=
  (mem_elemEdges_iff K _).mpr ⟨i, rfl⟩

/-- Every triangle has exactly three edges. -/
theorem elemEdges_card (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (elemEdges K).card = 3 := by
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
  rw [elemEdges_def, Finset.card_image_of_injective _ (oppEdge_injective K), Finset.card_fin]

/-- Characterization of `elemEdges K` by ordered vertex pairs `i < j`. -/
theorem mem_elemEdges_iff_exists_lt (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    e ∈ elemEdges K ↔ ∃ i j : Fin 3, i < j ∧ s(K.points i, K.points j) = e := by
  rw [mem_elemEdges_iff]
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases k
    · exact ⟨1, 2, by decide, rfl⟩
    · exact ⟨0, 2, by decide, by rw [oppEdge_def]; exact Sym2.eq_swap⟩
    · exact ⟨0, 1, by decide, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
    · exact ⟨2, rfl⟩
    · exact ⟨1, by rw [oppEdge_def]; exact Sym2.eq_swap⟩
    · exact ⟨0, rfl⟩

/-- Euclidean length `|E| = dist a b` of an unordered edge `e = s(a, b)`. -/
noncomputable def edgeLength (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Sym2.lift ⟨dist, fun _ _ ↦ dist_comm _ _⟩ e

/-- Definitional unfolding of `edgeLength`. -/
theorem edgeLength_def (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    edgeLength e = Sym2.lift ⟨dist, fun _ _ ↦ dist_comm _ _⟩ e := by rfl

/-- Evaluation of `edgeLength` on `s(a, b)`. -/
@[simp, grind =]
theorem edgeLength_mk (a b : EuclideanSpace ℝ (Fin 2)) :
    edgeLength s(a, b) = dist a b := by rfl

/-- The length of `oppEdge K i` equals the 1-simplex volume of `K.faceOpposite i`. -/
theorem edgeLength_oppEdge_eq_faceOpposite_volume
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    edgeLength (oppEdge K i) = (K.faceOpposite i).volume := by
  rw [oppEdge_def, edgeLength_mk, Affine.Simplex.volume_eq_dist,
    Affine.Simplex.faceOpposite_point_eq_point_succAbove,
    Affine.Simplex.faceOpposite_point_eq_point_succAbove]
  fin_cases i <;> simp [Fin.succAbove, dist_comm]

/-- Every edge of a nondegenerate triangle has strictly positive length. -/
theorem edgeLength_pos_of_mem_elemEdges
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ elemEdges K) :
    0 < edgeLength e := by
  obtain ⟨i, rfl⟩ := (mem_elemEdges_iff K e).mp he
  rw [edgeLength_oppEdge_eq_faceOpposite_volume]
  exact (K.faceOpposite i).volume_pos

/-- Euclidean midpoint `(a + b) / 2` of an unordered edge `e = s(a, b)`. -/
noncomputable def edgeMidpoint (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) :=
  Sym2.lift ⟨fun a b ↦ (1 / 2 : ℝ) • (a + b), fun a b ↦ by dsimp only; rw [add_comm]⟩ e

/-- Definitional unfolding of `edgeMidpoint`. -/
theorem edgeMidpoint_def (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    edgeMidpoint e = Sym2.lift
      ⟨fun a b ↦ (1 / 2 : ℝ) • (a + b), fun a b ↦ by dsimp only; rw [add_comm]⟩ e := by rfl

/-- Evaluation of `edgeMidpoint` on `s(a, b)`. -/
@[simp, grind =]
theorem edgeMidpoint_mk (a b : EuclideanSpace ℝ (Fin 2)) :
    edgeMidpoint s(a, b) = (1 / 2 : ℝ) • (a + b) := by rfl

/-- The barycentric coordinates of `edgeMidpoint (oppEdge K i)` in `K`. -/
@[simp]
theorem barycentricAffine_edgeMidpoint (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j : Fin 3) :
    K.barycentricAffine j (edgeMidpoint (oppEdge K i)) =
      if j = i then 0 else (1 / 2 : ℝ) := by
  rw [oppEdge_def, edgeMidpoint_mk]
  have hw : ∑ k : Fin 2, (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) k = 1 := by
    simp [Fin.sum_univ_two]; norm_num
  have hmid : (1 / 2 : ℝ) • (K.points (i + 1) + K.points (i + 2)) =
      Finset.univ.affineCombination ℝ
        (![K.points (i + 1), K.points (i + 2)]) ![(1 / 2 : ℝ), 1 / 2] := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_two]
    simp [smul_add]
  rw [hmid, Finset.map_affineCombination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply,
    Affine.Simplex.barycentricAffine_points, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp

/-- `edgeMidpoint (oppEdge K i)` lies in the affine span of the opposite facet `K.faceOpposite i`.
-/
theorem edgeMidpoint_mem_affineSpan_faceOpposite
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    edgeMidpoint (oppEdge K i) ∈ affineSpan ℝ (Set.range (K.faceOpposite i).points) := by
  have h1 : K.points (i + 1) ∈ affineSpan ℝ (Set.range (K.faceOpposite i).points) := by
    refine subset_affineSpan ℝ _ ?_
    rw [Affine.Simplex.range_faceOpposite_points]
    exact ⟨i + 1, fin3_add_one_ne_self i, rfl⟩
  have h2 : K.points (i + 2) ∈ affineSpan ℝ (Set.range (K.faceOpposite i).points) := by
    refine subset_affineSpan ℝ _ ?_
    rw [Affine.Simplex.range_faceOpposite_points]
    exact ⟨i + 2, fin3_add_two_ne_self i, rfl⟩
  have hpt : edgeMidpoint (oppEdge K i) =
      (1 / 2 : ℝ) • (K.points (i + 1) -ᵥ K.points (i + 2)) +ᵥ K.points (i + 2) := by
    rw [oppEdge_def, edgeMidpoint_mk, vsub_eq_sub, vadd_eq_add]
    module
  rw [hpt]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction h1 h2)) h2

/-- Outward unit normal to the facet of triangle `K` opposite vertex `i : Fin 3`, given by
`-‖∇λ_i‖⁻¹ • ∇λ_i`. -/
noncomputable def outwardNormal (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    EuclideanSpace ℝ (Fin 2) :=
  -(‖K.barycentricGrad i‖⁻¹) • K.barycentricGrad i

/-- Definitional unfolding of `outwardNormal`. -/
theorem outwardNormal_def (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    outwardNormal K i = -(‖K.barycentricGrad i‖⁻¹) • K.barycentricGrad i := by rfl

/-- Every outward facet normal has unit Euclidean norm. -/
@[simp]
theorem norm_outwardNormal (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    ‖outwardNormal K i‖ = 1 := by
  rw [outwardNormal_def, neg_smul, norm_neg, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (K.barycentricGrad_ne_zero i))]

/-- `K.barycentricGrad i` expressed in terms of `outwardNormal K i`. -/
theorem barycentricGrad_eq_neg_norm_smul_outwardNormal
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    K.barycentricGrad i = -‖K.barycentricGrad i‖ • outwardNormal K i := by
  have hne : ‖K.barycentricGrad i‖ ≠ 0 := norm_ne_zero_iff.mpr (K.barycentricGrad_ne_zero i)
  rw [outwardNormal_def, neg_smul, neg_smul, smul_neg, neg_neg, smul_smul,
    mul_inv_cancel₀ hne, one_smul]

/-- `outwardNormal K i` is orthogonal to the opposite edge vector
`K.points (i + 2) - K.points (i + 1)`. -/
@[simp]
theorem inner_outwardNormal_edgeVec_eq_zero
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    ⟪outwardNormal K i, K.points (i + 2) - K.points (i + 1)⟫ = 0 := by
  rw [outwardNormal_def, real_inner_smul_left, ← vsub_eq_sub,
    K.inner_barycentricGrad_vsub_points i (i + 2) (i + 1)]
  simp [fin3_add_two_ne_self i, fin3_add_one_ne_self i]

/-- `outwardNormal K i` is orthogonal to `x - y` for any points `x, y` on the opposite facet. -/
theorem inner_outwardNormal_sub_eq_zero_of_mem_faceOpposite
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ affineSpan ℝ (Set.range (K.faceOpposite i).points))
    (hy : y ∈ affineSpan ℝ (Set.range (K.faceOpposite i).points)) :
    ⟪outwardNormal K i, x - y⟫ = 0 := by
  have hdir : x - y ∈ (affineSpan ℝ (Set.range (K.faceOpposite i).points)).direction :=
    AffineSubspace.vsub_mem_direction hx hy
  have horth : K.barycentricGrad i ∈
      (affineSpan ℝ (Set.range (K.faceOpposite i).points)).directionᗮ := by
    rw [K.barycentricGrad_def]
    exact Submodule.smul_mem _ _
      (EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal _ _)
  rw [outwardNormal_def, real_inner_smul_left, Submodule.inner_left_of_mem_orthogonal hdir horth,
    mul_zero]

/-- For `x` on the opposite facet `i` and `y` arbitrary,
`⟪outwardNormal K i, y - x⟫ = -‖K.barycentricGrad i‖⁻¹ * K.barycentricAffine i y`. -/
theorem inner_outwardNormal_sub_eq_of_mem_faceOpposite
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ affineSpan ℝ (Set.range (K.faceOpposite i).points))
    (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪outwardNormal K i, y - x⟫ = -(‖K.barycentricGrad i‖⁻¹ * K.barycentricAffine i y) := by
  have h0 : ⟪K.barycentricGrad i, x - K.altitudeFoot i⟫ = 0 := by
    have hdir : x - K.altitudeFoot i ∈
        (affineSpan ℝ (Set.range (K.faceOpposite i).points)).direction :=
      AffineSubspace.vsub_mem_direction hx (K.altitudeFoot_mem_affineSpan_faceOpposite i)
    have horth : K.barycentricGrad i ∈
        (affineSpan ℝ (Set.range (K.faceOpposite i).points)).directionᗮ := by
      rw [K.barycentricGrad_def]
      exact Submodule.smul_mem _ _
        (EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal _ _)
    exact Submodule.inner_left_of_mem_orthogonal hdir horth
  rw [outwardNormal_def, real_inner_smul_left,
    show y - x = (y - K.altitudeFoot i) - (x - K.altitudeFoot i) by abel,
    inner_sub_right, h0, sub_zero, K.barycentricAffine_apply, vsub_eq_sub]
  ring

/-- The opposite vertex `K.points i` lies strictly on the negative side of `outwardNormal K i`
from `edgeMidpoint (oppEdge K i)`. -/
theorem inner_outwardNormal_oppPoint_sub_edgeMidpoint_lt_zero
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    ⟪outwardNormal K i, K.points i - edgeMidpoint (oppEdge K i)⟫ < 0 := by
  rw [inner_outwardNormal_sub_eq_of_mem_faceOpposite K i
    (edgeMidpoint_mem_affineSpan_faceOpposite K i) (K.points i),
    K.barycentricAffine_points i i]
  simp only [↓reduceIte, mul_one, neg_lt_zero, inv_pos]
  exact norm_pos_iff.mpr (K.barycentricGrad_ne_zero i)

/-- Perturbing `edgeMidpoint (oppEdge K i)` slightly inward along `-outwardNormal K i` lands in
`interior K.closedSimplex`. -/
theorem exists_sub_smul_outwardNormal_mem_interior
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      edgeMidpoint (oppEdge K i) - t • outwardNormal K i ∈ interior K.closedSimplex := by
  let B : ℝ := ‖K.barycentricGrad (i + 1)‖ + ‖K.barycentricGrad (i + 2)‖ + 1
  have hB : 0 < B := by positivity
  refine ⟨(2 * B)⁻¹, inv_pos.mpr (by positivity), fun t ⟨ht0, htd⟩ ↦ ?_⟩
  rw [mem_interior_closedSimplex_iff_barycentricAffine_pos]
  have hb (j : Fin 3) :
      K.barycentricAffine j (edgeMidpoint (oppEdge K i) - t • outwardNormal K i) =
        K.barycentricAffine j (edgeMidpoint (oppEdge K i)) -
          t * ⟪K.barycentricGrad j, outwardNormal K i⟫ := by
    rw [K.barycentricAffine_apply, K.barycentricAffine_apply, vsub_eq_sub, vsub_eq_sub,
      show edgeMidpoint (oppEdge K i) - t • outwardNormal K i - K.altitudeFoot j =
        (edgeMidpoint (oppEdge K i) - K.altitudeFoot j) - t • outwardNormal K i by abel,
      inner_sub_right, real_inner_smul_right]
  intro j
  rw [hb j, barycentricAffine_edgeMidpoint]
  by_cases hji : j = i
  · subst hji
    have hinner : ⟪K.barycentricGrad j, outwardNormal K j⟫ = -‖K.barycentricGrad j‖ := by
      rw [outwardNormal_def, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hne : ‖K.barycentricGrad j‖ ≠ 0 := norm_ne_zero_iff.mpr (K.barycentricGrad_ne_zero j)
      field_simp
    simp only [↓reduceIte, hinner]
    nlinarith [norm_pos_iff.mpr (K.barycentricGrad_ne_zero j)]
  · have hbound : |⟪K.barycentricGrad j, outwardNormal K i⟫| ≤ ‖K.barycentricGrad j‖ := by
      calc |⟪K.barycentricGrad j, outwardNormal K i⟫|
          ≤ ‖K.barycentricGrad j‖ * ‖outwardNormal K i‖ := abs_real_inner_le_norm _ _
        _ = ‖K.barycentricGrad j‖ := by rw [norm_outwardNormal, mul_one]
    have hj_le : ‖K.barycentricGrad j‖ < B := by
      have hcases : j = i + 1 ∨ j = i + 2 := by
        fin_cases i <;> fin_cases j <;> simp_all
      rcases hcases with rfl | rfl <;> dsimp only [B] <;>
        linarith [norm_nonneg (K.barycentricGrad (i + 1)),
          norm_nonneg (K.barycentricGrad (i + 2))]
    have hmul : t * ⟪K.barycentricGrad j, outwardNormal K i⟫ ≤ t * ‖K.barycentricGrad j‖ :=
      mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hbound) ht0.le
    have htB : t * B < 1 / 2 := by
      rw [← lt_div_iff₀ hB]
      simpa [mul_comm, div_eq_mul_inv] using htd
    have htb : t * ‖K.barycentricGrad j‖ < 1 / 2 := by
      nlinarith [ht0, hj_le]
    simp only [hji, ↓reduceIte]
    linarith

/-- Minkowski boundary closure identity on a triangle: `∑ i, |E_i| • n_i = 0`. -/
theorem sum_edgeLength_smul_outwardNormal (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∑ i : Fin 3, edgeLength (oppEdge K i) • outwardNormal K i = 0 := by
  have hterm : ∀ i : Fin 3,
      edgeLength (oppEdge K i) • outwardNormal K i = -(2 * K.volume) • K.barycentricGrad i := by
    intro i
    rw [edgeLength_oppEdge_eq_faceOpposite_volume, outwardNormal_def, smul_smul,
      K.norm_barycentricGrad_eq_faceOpposite_volume_div i]
    have hfv : (K.faceOpposite i).volume ≠ 0 := (K.faceOpposite i).volume_pos.ne'
    have hkv : K.volume ≠ 0 := K.volume_pos.ne'
    congr 1; push_cast; field_simp
  simp_rw [hterm, ← Finset.smul_sum, K.sum_barycentricGrad, smul_zero]

/-- Divergence theorem identity on a triangle:
`∑ i, |E_i| * ⟪edgeMidpoint (oppEdge K i), outwardNormal K i⟫ = 2 * K.volume`. -/
theorem sum_edgeLength_mul_inner_edgeMidpoint_outwardNormal
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∑ i : Fin 3, edgeLength (oppEdge K i) *
      ⟪edgeMidpoint (oppEdge K i), outwardNormal K i⟫ = 2 * K.volume := by
  have hsplit : ∀ i : Fin 3,
      edgeLength (oppEdge K i) * ⟪edgeMidpoint (oppEdge K i), outwardNormal K i⟫ =
        ⟪K.centroid, edgeLength (oppEdge K i) • outwardNormal K i⟫ +
          edgeLength (oppEdge K i) *
            ⟪edgeMidpoint (oppEdge K i) - K.centroid, outwardNormal K i⟫ := fun i ↦ by
    rw [real_inner_smul_right, inner_sub_left]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← inner_sum, sum_edgeLength_smul_outwardNormal,
    inner_zero_right, zero_add]
  have hcen : ∀ i : Fin 3, K.barycentricAffine i K.centroid = 1 / 3 := fun i ↦ by
    have hw := Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ
      (Finset.univ_nonempty (α := Fin 3))
    rw [Affine.Simplex.centroid, Finset.univ.centroid_def (k := ℝ),
      Finset.map_affineCombination _ _ _ hw,
      Finset.affineCombination_eq_linear_combination _ _ _ hw]
    simp only [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin,
      Function.comp_apply, Affine.Simplex.barycentricAffine_points, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  have hterm : ∀ i : Fin 3,
      edgeLength (oppEdge K i) *
        ⟪edgeMidpoint (oppEdge K i) - K.centroid, outwardNormal K i⟫ = (2 / 3 : ℝ) * K.volume := by
    intro i
    rw [real_inner_comm,
      show edgeMidpoint (oppEdge K i) - K.centroid = -(K.centroid - edgeMidpoint (oppEdge K i))
        by abel,
      inner_neg_right, inner_outwardNormal_sub_eq_of_mem_faceOpposite K i
        (edgeMidpoint_mem_affineSpan_faceOpposite K i) K.centroid,
      hcen i, neg_neg, edgeLength_oppEdge_eq_faceOpposite_volume,
      K.norm_barycentricGrad_eq_faceOpposite_volume_div i]
    have hfv : (K.faceOpposite i).volume ≠ 0 := (K.faceOpposite i).volume_pos.ne'
    have hkv : K.volume ≠ 0 := K.volume_pos.ne'
    push_cast; field_simp
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

end TriangleEdgeGeometry

namespace SimplicialMesh

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- The finite set of mesh elements having `e` as an edge. -/
noncomputable def edgeElems (mesh : SimplicialMesh Ω)
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :=
  mesh.elems.filter fun K ↦ e ∈ elemEdges K

/-- Definitional unfolding of `SimplicialMesh.edgeElems`. -/
theorem edgeElems_def (mesh : SimplicialMesh Ω) (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    mesh.edgeElems e = mesh.elems.filter fun K ↦ e ∈ elemEdges K := by rfl

/-- Membership characterization for `SimplicialMesh.edgeElems`. -/
@[simp, grind =]
theorem mem_edgeElems_iff (mesh : SimplicialMesh Ω) (e : Sym2 (EuclideanSpace ℝ (Fin 2)))
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    K ∈ mesh.edgeElems e ↔ K ∈ mesh.elems ∧ e ∈ elemEdges K := by
  simp [mesh.edgeElems_def]

/-- `mesh.edgeElems e` is a subset of `mesh.elems`. -/
theorem edgeElems_subset (mesh : SimplicialMesh Ω) (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    mesh.edgeElems e ⊆ mesh.elems := by
  rw [mesh.edgeElems_def]; exact Finset.filter_subset _ _

/-- `mesh.edgeElems e` is nonempty if and only if `e ∈ mesh.edges`. -/
theorem edgeElems_nonempty_iff (mesh : SimplicialMesh Ω)
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    (mesh.edgeElems e).Nonempty ↔ e ∈ mesh.edges := by
  rw [Finset.Nonempty, mesh.mem_edges_iff]
  simp only [mem_edgeElems_iff, mem_elemEdges_iff_exists_lt]

/-- `elemEdges K` is a subset of `mesh.edges` for every `K ∈ mesh.elems`. -/
theorem elemEdges_subset_edges (mesh : SimplicialMesh Ω)
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hK : K ∈ mesh.elems) :
    elemEdges K ⊆ mesh.edges := fun e he ↦
  (mesh.edgeElems_nonempty_iff e).mp ⟨K, (mesh.mem_edgeElems_iff e K).mpr ⟨hK, he⟩⟩

/-- Interior edges of `mesh` (edges shared by two mesh elements). -/
noncomputable def interiorEdges (mesh : SimplicialMesh Ω) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
  mesh.edges.filter fun e ↦ (mesh.edgeElems e).card = 2

/-- Definitional unfolding of `SimplicialMesh.interiorEdges`. -/
theorem interiorEdges_def (mesh : SimplicialMesh Ω) :
    mesh.interiorEdges = mesh.edges.filter fun e ↦ (mesh.edgeElems e).card = 2 := by rfl

/-- Membership characterization for `SimplicialMesh.interiorEdges`. -/
@[simp, grind =]
theorem mem_interiorEdges_iff (mesh : SimplicialMesh Ω)
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    e ∈ mesh.interiorEdges ↔ e ∈ mesh.edges ∧ (mesh.edgeElems e).card = 2 := by
  simp [mesh.interiorEdges_def]

/-- Boundary edges of `mesh` (edges incident to a single mesh element). -/
noncomputable def boundaryEdges (mesh : SimplicialMesh Ω) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
  mesh.edges.filter fun e ↦ (mesh.edgeElems e).card = 1

/-- Definitional unfolding of `SimplicialMesh.boundaryEdges`. -/
theorem boundaryEdges_def (mesh : SimplicialMesh Ω) :
    mesh.boundaryEdges = mesh.edges.filter fun e ↦ (mesh.edgeElems e).card = 1 := by rfl

/-- Membership characterization for `SimplicialMesh.boundaryEdges`. -/
@[simp, grind =]
theorem mem_boundaryEdges_iff (mesh : SimplicialMesh Ω)
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    e ∈ mesh.boundaryEdges ↔ e ∈ mesh.edges ∧ (mesh.edgeElems e).card = 1 := by
  simp [mesh.boundaryEdges_def]

/-- `mesh.interiorEdges` is a subset of `mesh.edges`. -/
theorem interiorEdges_subset (mesh : SimplicialMesh Ω) : mesh.interiorEdges ⊆ mesh.edges := by
  rw [mesh.interiorEdges_def]; exact Finset.filter_subset _ _

/-- `mesh.boundaryEdges` is a subset of `mesh.edges`. -/
theorem boundaryEdges_subset (mesh : SimplicialMesh Ω) : mesh.boundaryEdges ⊆ mesh.edges := by
  rw [mesh.boundaryEdges_def]; exact Finset.filter_subset _ _

/-- `mesh.interiorEdges` and `mesh.boundaryEdges` are disjoint. -/
theorem disjoint_interiorEdges_boundaryEdges (mesh : SimplicialMesh Ω) :
    Disjoint mesh.interiorEdges mesh.boundaryEdges := by
  rw [Finset.disjoint_left]
  intro e hi hb
  rw [mesh.mem_interiorEdges_iff] at hi
  rw [mesh.mem_boundaryEdges_iff] at hb
  omega

/-- Outward unit normal of triangle `K` along edge `e` (or `0` when `e ∉ elemEdges K`). -/
noncomputable def edgeOutwardNormal (_mesh : SimplicialMesh Ω)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : EuclideanSpace ℝ (Fin 2) :=
  let _ := Classical.decEq (Sym2 (EuclideanSpace ℝ (Fin 2)))
  ∑ i : Fin 3, if oppEdge K i = e then outwardNormal K i else 0

/-- Definitional unfolding of `SimplicialMesh.edgeOutwardNormal`. -/
theorem edgeOutwardNormal_def (mesh : SimplicialMesh Ω)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    mesh.edgeOutwardNormal K e =
      let _ := Classical.decEq (Sym2 (EuclideanSpace ℝ (Fin 2)))
      ∑ i : Fin 3, if oppEdge K i = e then outwardNormal K i else 0 := by
  exact (rfl : mesh.edgeOutwardNormal K e = _)

/-- On `oppEdge K i`, `mesh.edgeOutwardNormal K` evaluates to `outwardNormal K i`. -/
@[simp, grind =]
theorem edgeOutwardNormal_oppEdge (mesh : SimplicialMesh Ω)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    mesh.edgeOutwardNormal K (oppEdge K i) = outwardNormal K i := by
  let _ := Classical.decEq (Sym2 (EuclideanSpace ℝ (Fin 2)))
  rw [mesh.edgeOutwardNormal_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [oppEdge_injective K |>.ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Outside `elemEdges K`, `mesh.edgeOutwardNormal K e` vanishes. -/
theorem edgeOutwardNormal_eq_zero_of_notMem (mesh : SimplicialMesh Ω)
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∉ elemEdges K) :
    mesh.edgeOutwardNormal K e = 0 := by
  let _ := Classical.decEq (Sym2 (EuclideanSpace ℝ (Fin 2)))
  rw [edgeOutwardNormal_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : oppEdge K i ≠ e := fun h ↦ he ((mem_elemEdges_iff K e).mpr ⟨i, h⟩)
  simp [hne]

/-- For every `e ∈ elemEdges K`, `‖mesh.edgeOutwardNormal K e‖ = 1`. -/
theorem norm_edgeOutwardNormal_of_mem (mesh : SimplicialMesh Ω)
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ elemEdges K) :
    ‖mesh.edgeOutwardNormal K e‖ = 1 := by
  obtain ⟨i, rfl⟩ := (mem_elemEdges_iff K e).mp he
  rw [edgeOutwardNormal_oppEdge, norm_outwardNormal]

/-- `mesh.edgeOutwardNormal K s(a, b)` is orthogonal to `b - a`. -/
theorem inner_edgeOutwardNormal_sub_eq_zero (mesh : SimplicialMesh Ω)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {a b : EuclideanSpace ℝ (Fin 2)} (he : s(a, b) ∈ elemEdges K) :
    ⟪mesh.edgeOutwardNormal K s(a, b), b - a⟫ = 0 := by
  obtain ⟨i, hi⟩ := (mem_elemEdges_iff K s(a, b)).mp he
  rw [← hi, edgeOutwardNormal_oppEdge]
  have hsub := Sym2.eq_iff.mp hi
  rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]; exact inner_outwardNormal_edgeVec_eq_zero K i
  · rw [← h1, ← h2, show K.points (i + 1) - K.points (i + 2) =
      -(K.points (i + 2) - K.points (i + 1)) by abel, inner_neg_right,
      inner_outwardNormal_edgeVec_eq_zero, neg_zero]

/-- Two distinct mesh elements sharing an edge `e` have opposite outward unit normals on `e`. -/
theorem edgeOutwardNormal_eq_neg_of_interiorEdge (mesh : SimplicialMesh Ω)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))}
    {K₁ K₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hK₁ : K₁ ∈ mesh.edgeElems e) (hK₂ : K₂ ∈ mesh.edgeElems e) (hne : K₁ ≠ K₂) :
    mesh.edgeOutwardNormal K₂ e = -mesh.edgeOutwardNormal K₁ e := by
  obtain ⟨hK₁m, he₁⟩ := (mesh.mem_edgeElems_iff e K₁).mp hK₁
  obtain ⟨hK₂m, he₂⟩ := (mesh.mem_edgeElems_iff e K₂).mp hK₂
  obtain ⟨i₁, rfl⟩ := (mem_elemEdges_iff K₁ e).mp he₁
  obtain ⟨i₂, hi₂⟩ := (mem_elemEdges_iff K₂ (oppEdge K₁ i₁)).mp he₂
  let a := K₁.points (i₁ + 1)
  let b := K₁.points (i₁ + 2)
  have hab : b - a ≠ 0 :=
    sub_ne_zero.mpr (K₁.independent.injective.ne (fin3_add_one_ne_add_two i₁).symm)
  have hn₁ : ‖mesh.edgeOutwardNormal K₁ (oppEdge K₁ i₁)‖ = 1 :=
    mesh.norm_edgeOutwardNormal_of_mem he₁
  have hn₂ : ‖mesh.edgeOutwardNormal K₂ (oppEdge K₁ i₁)‖ = 1 :=
    mesh.norm_edgeOutwardNormal_of_mem he₂
  have ho₁ : ⟪mesh.edgeOutwardNormal K₁ (oppEdge K₁ i₁), b - a⟫ = 0 :=
    mesh.inner_edgeOutwardNormal_sub_eq_zero K₁ he₁
  have ho₂ : ⟪mesh.edgeOutwardNormal K₂ (oppEdge K₁ i₁), b - a⟫ = 0 :=
    mesh.inner_edgeOutwardNormal_sub_eq_zero K₂ he₂
  rcases r2_orth_eq_or_neg hab hn₁ hn₂ ho₁ ho₂ with hsame | hopp
  · exfalso
    obtain ⟨δ₁, hδ₁, hp₁⟩ := exists_sub_smul_outwardNormal_mem_interior K₁ i₁
    obtain ⟨δ₂, hδ₂, hp₂⟩ := exists_sub_smul_outwardNormal_mem_interior K₂ i₂
    let t := min δ₁ δ₂ / 2
    have hm : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
    have ht0 : 0 < t := by positivity
    have ht₁ : t < δ₁ := by dsimp only [t]; linarith [min_le_left δ₁ δ₂]
    have ht₂ : t < δ₂ := by dsimp only [t]; linarith [min_le_right δ₁ δ₂]
    have hx₁ := hp₁ t ⟨ht0, ht₁⟩
    have hx₂ := hp₂ t ⟨ht0, ht₂⟩
    rw [hi₂] at hx₂
    rw [← edgeOutwardNormal_oppEdge mesh K₂ i₂, hi₂, hsame,
      edgeOutwardNormal_oppEdge mesh K₁ i₁] at hx₂
    exact (mesh.disjoint_interiors K₁ hK₁m K₂ hK₂m hne).notMem_of_mem_left hx₁ hx₂
  · exact hopp

/-- Every edge of a 2D conforming simplicial mesh belongs to at most two triangles. -/
theorem card_edgeElems_le_two (mesh : SimplicialMesh Ω)
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : (mesh.edgeElems e).card ≤ 2 := by
  classical
  by_contra hgt
  have h1 : 1 < (mesh.edgeElems e).card := by omega
  obtain ⟨K₁, hK₁, K₂, hK₂, h12⟩ := Finset.one_lt_card.mp h1
  have hsub : 0 < (((mesh.edgeElems e).erase K₁).erase K₂).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hK₂⟩),
      Finset.card_erase_of_mem hK₁]
    omega
  obtain ⟨K₃, hK₃⟩ := Finset.card_pos.mp hsub
  have hK₃e := Finset.erase_subset _ _ (Finset.erase_subset _ _ hK₃)
  have h13 : K₁ ≠ K₃ := (Finset.mem_erase.mp (Finset.erase_subset _ _ hK₃)).1.symm
  have h23 : K₂ ≠ K₃ := (Finset.mem_erase.mp hK₃).1.symm
  have hn12 := mesh.edgeOutwardNormal_eq_neg_of_interiorEdge hK₁ hK₂ h12
  have hn13 := mesh.edgeOutwardNormal_eq_neg_of_interiorEdge hK₁ hK₃e h13
  have hn23 := mesh.edgeOutwardNormal_eq_neg_of_interiorEdge hK₂ hK₃e h23
  have hzero : mesh.edgeOutwardNormal K₁ e = 0 := by
    have heq : -mesh.edgeOutwardNormal K₁ e = mesh.edgeOutwardNormal K₁ e := by
      rw [← hn13, hn23, hn12, neg_neg]
    have h2 : (2 : ℝ) • mesh.edgeOutwardNormal K₁ e = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr heq.symm
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hnorm : ‖mesh.edgeOutwardNormal K₁ e‖ = 1 :=
    mesh.norm_edgeOutwardNormal_of_mem ((mesh.mem_edgeElems_iff e K₁).mp hK₁).2
  rw [hzero, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Every edge of `mesh` is either an interior edge (`card = 2`) or a boundary edge (`card = 1`).
-/
theorem edges_eq_interiorEdges_union_boundaryEdges (mesh : SimplicialMesh Ω) :
    mesh.edges = mesh.interiorEdges ∪ mesh.boundaryEdges := by
  ext e
  simp only [Finset.mem_union, mem_interiorEdges_iff, mem_boundaryEdges_iff]
  constructor
  · intro he
    have hpos : 1 ≤ (mesh.edgeElems e).card :=
      Finset.card_pos.mpr ((mesh.edgeElems_nonempty_iff e).mpr he)
    have hle : (mesh.edgeElems e).card ≤ 2 := mesh.card_edgeElems_le_two e
    have hcases : (mesh.edgeElems e).card = 2 ∨ (mesh.edgeElems e).card = 1 := by omega
    rcases hcases with h | h
    · exact Or.inl ⟨he, h⟩
    · exact Or.inr ⟨he, h⟩
  · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he

/-- For two distinct triangles `K₁ ≠ K₂` sharing an edge `e`, their opposite vertices lie strictly
on opposite sides of the line through `e`. -/
theorem opposite_sides_of_interiorEdge (mesh : SimplicialMesh Ω)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))}
    {K₁ K₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hK₁ : K₁ ∈ mesh.edgeElems e) (hK₂ : K₂ ∈ mesh.edgeElems e) (hne : K₁ ≠ K₂)
    {i₁ i₂ : Fin 3} (hi₁ : oppEdge K₁ i₁ = e) (hi₂ : oppEdge K₂ i₂ = e) :
    ⟪mesh.edgeOutwardNormal K₁ e, K₁.points i₁ - edgeMidpoint e⟫ < 0 ∧
      0 < ⟪mesh.edgeOutwardNormal K₁ e, K₂.points i₂ - edgeMidpoint e⟫ := by
  have h1 : ⟪mesh.edgeOutwardNormal K₁ e, K₁.points i₁ - edgeMidpoint e⟫ < 0 := by
    rw [← hi₁, edgeOutwardNormal_oppEdge]
    exact inner_outwardNormal_oppPoint_sub_edgeMidpoint_lt_zero K₁ i₁
  have h2 : ⟪mesh.edgeOutwardNormal K₂ e, K₂.points i₂ - edgeMidpoint e⟫ < 0 := by
    rw [← hi₂, edgeOutwardNormal_oppEdge]
    exact inner_outwardNormal_oppPoint_sub_edgeMidpoint_lt_zero K₂ i₂
  rw [mesh.edgeOutwardNormal_eq_neg_of_interiorEdge hK₁ hK₂ hne, inner_neg_left,
    neg_lt_zero] at h2
  exact ⟨h1, h2⟩

/-- Canonical orienting element for an edge `e`. -/
noncomputable def edgeOrientElem (mesh : SimplicialMesh Ω)
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  by
    classical
    exact if h : (mesh.edgeElems e).Nonempty then h.choose else mesh.elems_nonempty.choose

/-- Definitional unfolding of `SimplicialMesh.edgeOrientElem`. -/
theorem edgeOrientElem_def (mesh : SimplicialMesh Ω)
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    mesh.edgeOrientElem e =
      by
        classical
        exact if h : (mesh.edgeElems e).Nonempty then h.choose else mesh.elems_nonempty.choose :=
  by rfl

/-- For every `e ∈ mesh.edges`, `mesh.edgeOrientElem e` belongs to `mesh.edgeElems e`. -/
theorem edgeOrientElem_mem_edgeElems (mesh : SimplicialMesh Ω)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ mesh.edges) :
    mesh.edgeOrientElem e ∈ mesh.edgeElems e := by
  classical
  have hne : (mesh.edgeElems e).Nonempty := (mesh.edgeElems_nonempty_iff e).mpr he
  rw [edgeOrientElem_def]
  simp only [hne, ↓reduceDIte]
  exact hne.choose_spec

/-- Canonical unit normal vector $\mathbf{n}_E$ associated to an edge `e` (pointing outward from
`mesh.edgeOrientElem e`, or `0` when `e ∉ mesh.edges`). -/
noncomputable def unitEdgeNormal (mesh : SimplicialMesh Ω)
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : EuclideanSpace ℝ (Fin 2) :=
  let _ := Classical.decPred (· ∈ mesh.edges)
  if e ∈ mesh.edges then mesh.edgeOutwardNormal (mesh.edgeOrientElem e) e else 0

/-- Definitional unfolding of `SimplicialMesh.unitEdgeNormal`. -/
theorem unitEdgeNormal_def (mesh : SimplicialMesh Ω)
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    mesh.unitEdgeNormal e =
      let _ := Classical.decPred (· ∈ mesh.edges)
      if e ∈ mesh.edges then mesh.edgeOutwardNormal (mesh.edgeOrientElem e) e else 0 := by rfl

/-- For every `e ∈ mesh.edges`, `‖mesh.unitEdgeNormal e‖ = 1`. -/
theorem norm_unitEdgeNormal (mesh : SimplicialMesh Ω)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ mesh.edges) :
    ‖mesh.unitEdgeNormal e‖ = 1 := by
  classical
  rw [unitEdgeNormal_def]
  simp only [he, ↓reduceIte]
  exact mesh.norm_edgeOutwardNormal_of_mem
    ((mesh.mem_edgeElems_iff e _).mp (mesh.edgeOrientElem_mem_edgeElems he)).2

/-- Relative orientation sign `∈ {1, -1}` of element `K`'s outward normal vs
`mesh.unitEdgeNormal e`. -/
noncomputable def edgeRelSign (mesh : SimplicialMesh Ω)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  let _ := Classical.decEq (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
  if K = mesh.edgeOrientElem e then 1 else -1

/-- Definitional unfolding of `SimplicialMesh.edgeRelSign`. -/
theorem edgeRelSign_def (mesh : SimplicialMesh Ω)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    mesh.edgeRelSign K e =
      let _ := Classical.decEq (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
      if K = mesh.edgeOrientElem e then 1 else -1 := by rfl

/-- `mesh.edgeRelSign K e` always belongs to `{1, -1}`. -/
theorem edgeRelSign_eq_one_or_neg_one (mesh : SimplicialMesh Ω)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    mesh.edgeRelSign K e = 1 ∨ mesh.edgeRelSign K e = -1 := by
  classical
  rw [mesh.edgeRelSign_def]; split_ifs <;> simp

/-- `(mesh.edgeRelSign K e) ^ 2 = 1`. -/
@[simp]
theorem edgeRelSign_sq (mesh : SimplicialMesh Ω)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    mesh.edgeRelSign K e ^ 2 = 1 := by
  rcases mesh.edgeRelSign_eq_one_or_neg_one K e with h | h <;> simp [h]

/-- On `mesh.edgeOrientElem e`, `edgeRelSign` is `1`. -/
@[simp]
theorem edgeRelSign_edgeOrientElem (mesh : SimplicialMesh Ω)
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    mesh.edgeRelSign (mesh.edgeOrientElem e) e = 1 := by
  classical
  simp [mesh.edgeRelSign_def]

/-- For every `K ∈ mesh.edgeElems e`,
`mesh.edgeOutwardNormal K e = mesh.edgeRelSign K e • mesh.unitEdgeNormal e`. -/
theorem edgeOutwardNormal_eq_edgeRelSign_smul_unitEdgeNormal (mesh : SimplicialMesh Ω)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))}
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hK : K ∈ mesh.edgeElems e) :
    mesh.edgeOutwardNormal K e = mesh.edgeRelSign K e • mesh.unitEdgeNormal e := by
  classical
  have he : e ∈ mesh.edges := (mesh.edgeElems_nonempty_iff e).mp ⟨K, hK⟩
  have hKo := mesh.edgeOrientElem_mem_edgeElems he
  rw [unitEdgeNormal_def, edgeRelSign_def]
  simp only [he, ↓reduceIte]
  split_ifs with h
  · rw [h, one_smul]
  · rw [neg_one_smul]
    exact mesh.edgeOutwardNormal_eq_neg_of_interiorEdge hKo hK (Ne.symm h)

/-- Two distinct triangles in `mesh.edgeElems e` have opposite `edgeRelSign`. -/
theorem edgeRelSign_eq_neg_of_ne (mesh : SimplicialMesh Ω)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))}
    {K₁ K₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hK₁ : K₁ ∈ mesh.edgeElems e) (hK₂ : K₂ ∈ mesh.edgeElems e) (hne : K₁ ≠ K₂) :
    mesh.edgeRelSign K₂ e = -mesh.edgeRelSign K₁ e := by
  classical
  have he : e ∈ mesh.edges := (mesh.edgeElems_nonempty_iff e).mp ⟨K₁, hK₁⟩
  have hKo := mesh.edgeOrientElem_mem_edgeElems he
  by_cases h1 : K₁ = mesh.edgeOrientElem e
  · have h2 : K₂ ≠ mesh.edgeOrientElem e := fun h ↦ hne (h1.trans h.symm)
    simp [edgeRelSign_def, h1, h2]
  · have h2 : K₂ = mesh.edgeOrientElem e := by
      by_contra h2'
      have hcard : 3 ≤ (mesh.edgeElems e).card := by
        have hsub : {K₁, K₂, mesh.edgeOrientElem e} ⊆ mesh.edgeElems e := by
          intro K hK
          simp only [Finset.mem_insert, Finset.mem_singleton] at hK
          rcases hK with rfl | rfl | rfl <;> assumption
        have h3 : ({K₁, K₂, mesh.edgeOrientElem e} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [h2']
          · simp [hne, h1]
        exact h3 ▸ Finset.card_le_card hsub
      linarith [mesh.card_edgeElems_le_two e]
    simp [edgeRelSign_def, h1, h2]

end SimplicialMesh

section DelaunayEdgeWeights

/-- Exact 2D edge-weight formula: for distinct vertices `i, j, k : Fin 3` of a triangle `K`,
`localEdgeWeight K s(K.points i, K.points j) =
⟪K.points i - K.points k, K.points j - K.points k⟫ / (4 * K.volume)`. -/
theorem localEdgeWeight_pair_eq_inner_div
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    localEdgeWeight K s(K.points i, K.points j) =
      ⟪K.points i - K.points k, K.points j - K.points k⟫ / (4 * K.volume) := by
  rw [localEdgeWeight_pair K hij,
    show -K.volume * ⟪K.barycentricGrad i, K.barycentricGrad j⟫ =
      -(K.volume * ⟪K.barycentricGrad i, K.barycentricGrad j⟫) by ring,
    K.triangle_volume_mul_inner_barycentricGrad hij hik hjk]
  have hsin_pos :
      0 < Real.sin (EuclideanGeometry.angle (K.points i) (K.points k) (K.points j)) := by
    rw [← K.triangle_dihedralAngle_eq_angle hij hik hjk]
    exact K.sin_dihedralAngle_pos (by decide : 2 ≤ 2) hij
  have hvol : K.volume =
      2⁻¹ * dist (K.points i) (K.points k) * dist (K.points k) (K.points j) *
        Real.sin (EuclideanGeometry.angle (K.points i) (K.points k) (K.points j)) :=
    Affine.Triangle.volume_eq_mul_sin K hik hij hjk.symm
  have hd1 : dist (K.points i) (K.points k) ≠ 0 :=
    dist_ne_zero.mpr (K.independent.injective.ne hik)
  have hd2 : dist (K.points k) (K.points j) ≠ 0 :=
    dist_ne_zero.mpr (K.independent.injective.ne hjk.symm)
  have hcos :
      Real.cos (EuclideanGeometry.angle (K.points i) (K.points k) (K.points j)) =
        ⟪K.points i - K.points k, K.points j - K.points k⟫ /
          (dist (K.points i) (K.points k) * dist (K.points k) (K.points j)) := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub,
      ← dist_eq_norm, ← dist_eq_norm, dist_comm (K.points k)]
  rw [Real.cot_eq_cos_div_sin, hcos, hvol]
  have hsin_ne :
      Real.sin (EuclideanGeometry.angle (K.points i) (K.points k) (K.points j)) ≠ 0 :=
    hsin_pos.ne'
  field_simp
  ring

/-- `localEdgeWeight K (oppEdge K k)` in terms of vertex differences from `K.points k`. -/
theorem localEdgeWeight_oppEdge (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : Fin 3) :
    localEdgeWeight K (oppEdge K k) =
      ⟪K.points (k + 1) - K.points k, K.points (k + 2) - K.points k⟫ / (4 * K.volume) :=
  localEdgeWeight_pair_eq_inner_div K
    (fin3_add_one_ne_add_two k) (fin3_add_one_ne_self k) (fin3_add_two_ne_self k)

private lemma localEdgeWeight_mk_of_oppEdge (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {k : Fin 3} {a b : EuclideanSpace ℝ (Fin 2)} (hab : oppEdge K k = s(a, b)) :
    localEdgeWeight K s(a, b) = ⟪a - K.points k, b - K.points k⟫ / (4 * K.volume) := by
  rw [← hab, localEdgeWeight_oppEdge]
  rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, real_inner_comm]

namespace SimplicialMesh

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- `mesh.totalEdgeWeight e` equals the sum of `localEdgeWeight K e` over
`K ∈ mesh.edgeElems e`. -/
theorem totalEdgeWeight_eq_sum_edgeElems (mesh : SimplicialMesh Ω)
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    mesh.totalEdgeWeight e = ∑ K ∈ mesh.edgeElems e, localEdgeWeight K e := by
  rw [mesh.totalEdgeWeight_eq_sum_filter]
  congr 1; ext K
  simp only [Finset.mem_filter, mem_edgeElems_iff, mem_elemEdges_iff_exists_lt]

/-- **2D Delaunay Interior Edge Weight Theorem:** for every interior edge `e` of a 2D Delaunay
triangulation `mesh`, the assembled edge weight `mesh.totalEdgeWeight e` is nonnegative. -/
theorem totalEdgeWeight_nonneg_of_mem_interiorEdges (mesh : SimplicialMesh Ω)
    (hDel : mesh.IsDelaunay) {e : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (he : e ∈ mesh.interiorEdges) :
    0 ≤ mesh.totalEdgeWeight e := by
  classical
  rw [mem_interiorEdges_iff] at he
  obtain ⟨he_edges, hcard⟩ := he
  obtain ⟨K₁, K₂, h12, hpair⟩ := Finset.card_eq_two.mp hcard
  have heq : mesh.edgeElems e = {K₁, K₂} := hpair
  have hK₁m : K₁ ∈ mesh.edgeElems e := by rw [heq]; simp
  have hK₂m : K₂ ∈ mesh.edgeElems e := by rw [heq]; simp
  have htot : mesh.totalEdgeWeight e = localEdgeWeight K₁ e + localEdgeWeight K₂ e := by
    rw [mesh.totalEdgeWeight_eq_sum_edgeElems, heq, Finset.sum_pair h12]
  induction e using Sym2.ind with | _ a b =>
  obtain ⟨i₁, hi₁⟩ := (mem_elemEdges_iff K₁ s(a, b)).mp
    ((mesh.mem_edgeElems_iff s(a, b) K₁).mp hK₁m).2
  obtain ⟨i₂, hi₂⟩ := (mem_elemEdges_iff K₂ s(a, b)).mp
    ((mesh.mem_edgeElems_iff s(a, b) K₂).mp hK₂m).2
  let c₁ := K₁.points i₁
  let c₂ := K₂.points i₂
  let L := edgeLength s(a, b)
  let m := edgeMidpoint s(a, b)
  have hL : 0 < L := edgeLength_pos_of_mem_elemEdges
    ((mesh.mem_edgeElems_iff s(a, b) K₁).mp hK₁m).2
  let e₁ : EuclideanSpace ℝ (Fin 2) := L⁻¹ • (b - a)
  let e₂ : EuclideanSpace ℝ (Fin 2) := mesh.edgeOutwardNormal K₂ s(a, b)
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), ← dist_eq_norm, dist_comm,
      ← edgeLength_mk, inv_mul_cancel₀ hL.ne']
  have he₂ : ‖e₂‖ = 1 :=
    mesh.norm_edgeOutwardNormal_of_mem ((mesh.mem_edgeElems_iff s(a, b) K₂).mp hK₂m).2
  have hperp : ⟪e₂, e₁⟫ = 0 := by
    rw [real_inner_smul_right,
      mesh.inner_edgeOutwardNormal_sub_eq_zero K₂
        ((mesh.mem_edgeElems_iff s(a, b) K₂).mp hK₂m).2, mul_zero]
  have he₁_in : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have he₂_in : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  have he₁₂_in : ⟪e₁, e₂⟫ = 0 := by rw [real_inner_comm, hperp]
  let xCoord (p : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪p - m, e₁⟫
  let yCoord (p : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪p - m, e₂⟫
  have hdecomp (p : EuclideanSpace ℝ (Fin 2)) :
      p - m = xCoord p • e₁ + yCoord p • e₂ := r2_orth_decomp he₁ he₂ hperp (p - m)
  have hdist_sq (p q : EuclideanSpace ℝ (Fin 2)) :
      dist p q ^ 2 = (xCoord p - xCoord q) ^ 2 + (yCoord p - yCoord q) ^ 2 := by
    have hpq : p - q = (xCoord p - xCoord q) • e₁ + (yCoord p - yCoord q) • e₂ := by
      rw [show p - q = (p - m) - (q - m) by abel, hdecomp p, hdecomp q]
      module
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, hpq, r2_orth_inner he₁ he₂ hperp]
    ring
  have ha_sub : a - m = -(L / 2) • e₁ := by
    dsimp only [m, e₁]; rw [edgeMidpoint_mk]
    rw [smul_smul]
    have hLne : L ≠ 0 := hL.ne'
    rw [show -(L / 2) * L⁻¹ = -(1 / 2 : ℝ) by field_simp]
    module
  have hb_sub : b - m = (L / 2) • e₁ := by
    dsimp only [m, e₁]; rw [edgeMidpoint_mk]
    rw [smul_smul]
    have hLne : L ≠ 0 := hL.ne'
    rw [show (L / 2) * L⁻¹ = (1 / 2 : ℝ) by field_simp]
    module
  have hxa : xCoord a = -(L / 2) := by
    dsimp only [xCoord]; rw [ha_sub, real_inner_smul_left, he₁_in]; ring
  have hya : yCoord a = 0 := by
    dsimp only [yCoord]; rw [ha_sub, real_inner_smul_left, he₁₂_in, mul_zero]
  have hxb : xCoord b = L / 2 := by
    dsimp only [xCoord]; rw [hb_sub, real_inner_smul_left, he₁_in]; ring
  have hyb : yCoord b = 0 := by
    dsimp only [yCoord]; rw [hb_sub, real_inner_smul_left, he₁₂_in, mul_zero]
  have hinner_ab (p : EuclideanSpace ℝ (Fin 2)) :
      ⟪a - p, b - p⟫ = xCoord p ^ 2 + yCoord p ^ 2 - (L / 2) ^ 2 := by
    have hap : a - p = (-(L / 2) - xCoord p) • e₁ + (-yCoord p) • e₂ := by
      rw [show a - p = (a - m) - (p - m) by abel, ha_sub, hdecomp p]; module
    have hbp : b - p = (L / 2 - xCoord p) • e₁ + (-yCoord p) • e₂ := by
      rw [show b - p = (b - m) - (p - m) by abel, hb_sub, hdecomp p]; module
    rw [hap, hbp, r2_orth_inner he₁ he₂ hperp]
    ring
  have hy₁_pos : 0 < yCoord c₁ := by
    have hneg : ⟪mesh.edgeOutwardNormal K₁ s(a, b), c₁ - m⟫ < 0 := by
      dsimp only [c₁, m]
      rw [← hi₁, edgeOutwardNormal_oppEdge]
      exact inner_outwardNormal_oppPoint_sub_edgeMidpoint_lt_zero K₁ i₁
    dsimp only [yCoord, e₂]
    rw [mesh.edgeOutwardNormal_eq_neg_of_interiorEdge hK₁m hK₂m h12, inner_neg_right,
      real_inner_comm]
    linarith
  have hy₂_neg : yCoord c₂ < 0 := by
    dsimp only [yCoord, e₂, c₂, m]
    rw [← hi₂, edgeOutwardNormal_oppEdge, real_inner_comm]
    exact inner_outwardNormal_oppPoint_sub_edgeMidpoint_lt_zero K₂ i₂
  have hy₁_eq : yCoord c₁ = (2 * K₁.volume) / L := by
    have he2 : e₂ = -(outwardNormal K₁ i₁) := by
      dsimp only [e₂]
      rw [mesh.edgeOutwardNormal_eq_neg_of_interiorEdge hK₁m hK₂m h12, ← hi₁,
        edgeOutwardNormal_oppEdge]
    have hinv : ⟪outwardNormal K₁ i₁, c₁ - m⟫ = -(‖K₁.barycentricGrad i₁‖⁻¹) := by
      have hm_mem : m ∈ affineSpan ℝ (Set.range (K₁.faceOpposite i₁).points) := by
        dsimp only [m]; rw [← hi₁]; exact edgeMidpoint_mem_affineSpan_faceOpposite K₁ i₁
      rw [inner_outwardNormal_sub_eq_of_mem_faceOpposite K₁ i₁ hm_mem c₁,
        K₁.barycentricAffine_points i₁ i₁]
      simp
    have hnorm_g : ‖K₁.barycentricGrad i₁‖ = L / (2 * K₁.volume) := by
      rw [K₁.norm_barycentricGrad_eq_faceOpposite_volume_div i₁,
        ← edgeLength_oppEdge_eq_faceOpposite_volume K₁ i₁, hi₁]
      simp [L]
    dsimp only [yCoord]
    rw [real_inner_comm, he2, inner_neg_left, hinv, neg_neg, hnorm_g, inv_div]
  have hy₂_eq : yCoord c₂ = -(2 * K₂.volume) / L := by
    have he2 : e₂ = outwardNormal K₂ i₂ := by
      dsimp only [e₂]; rw [← hi₂, edgeOutwardNormal_oppEdge]
    have hinv : ⟪outwardNormal K₂ i₂, c₂ - m⟫ = -(‖K₂.barycentricGrad i₂‖⁻¹) := by
      have hm_mem : m ∈ affineSpan ℝ (Set.range (K₂.faceOpposite i₂).points) := by
        dsimp only [m]; rw [← hi₂]; exact edgeMidpoint_mem_affineSpan_faceOpposite K₂ i₂
      rw [inner_outwardNormal_sub_eq_of_mem_faceOpposite K₂ i₂ hm_mem c₂,
        K₂.barycentricAffine_points i₂ i₂]
      simp
    have hnorm_g : ‖K₂.barycentricGrad i₂‖ = L / (2 * K₂.volume) := by
      rw [K₂.norm_barycentricGrad_eq_faceOpposite_volume_div i₂,
        ← edgeLength_oppEdge_eq_faceOpposite_volume K₂ i₂, hi₂]
      simp [L]
    dsimp only [yCoord]
    rw [real_inner_comm, he2, hinv, hnorm_g, inv_div, neg_div]
  have ha_mem_K₁ : a ∈ Set.range K₁.points := by
    have hmem : a ∈ s(a, b) := Sym2.mem_mk_left a b
    rw [← hi₁, oppEdge_def] at hmem
    rcases Sym2.mem_iff.mp hmem with h | h <;> rw [h] <;> exact Set.mem_range_self _
  have hb_mem_K₁ : b ∈ Set.range K₁.points := by
    have hmem : b ∈ s(a, b) := Sym2.mem_mk_right a b
    rw [← hi₁, oppEdge_def] at hmem
    rcases Sym2.mem_iff.mp hmem with h | h <;> rw [h] <;> exact Set.mem_range_self _
  obtain ⟨ia, hia⟩ := ha_mem_K₁
  obtain ⟨ib, hib⟩ := hb_mem_K₁
  let o := K₁.circumcenter
  have hda : dist o a = K₁.circumradius := by
    rw [← hia]; exact K₁.dist_circumcenter_eq_circumradius' ia
  have hdb : dist o b = K₁.circumradius := by
    rw [← hib]; exact K₁.dist_circumcenter_eq_circumradius' ib
  have hdc₁ : dist o c₁ = K₁.circumradius := K₁.dist_circumcenter_eq_circumradius' i₁
  have hxo : xCoord o = 0 := by
    have hda_sq := hdist_sq o a
    have hdb_sq := hdist_sq o b
    rw [hda, hxa, hya] at hda_sq
    rw [hdb, hxb, hyb] at hdb_sq
    have hLne : L ≠ 0 := hL.ne'
    have h2L : 2 * L * xCoord o = 0 := by linarith
    exact (mul_eq_zero.mp h2L).resolve_left (mul_ne_zero two_ne_zero hLne)
  have hr_sq : K₁.circumradius ^ 2 = (L / 2) ^ 2 + yCoord o ^ 2 := by
    have hdb_sq := hdist_sq o b
    rw [hdb, hxo, hxb, hyb] at hdb_sq
    linarith
  have hoy₁ : 2 * yCoord c₁ * yCoord o = ⟪a - c₁, b - c₁⟫ := by
    have hdc_sq := hdist_sq o c₁
    have hab₁ := hinner_ab c₁
    rw [hdc₁, hr_sq, hxo] at hdc_sq
    linarith
  have hw₁ : localEdgeWeight K₁ s(a, b) = yCoord o / L := by
    rw [localEdgeWeight_mk_of_oppEdge K₁ hi₁, ← hoy₁]
    have h4K : 4 * K₁.volume = 2 * L * yCoord c₁ := by
      rw [hy₁_eq]; field_simp [hL.ne']; ring
    rw [h4K]
    field_simp [hL.ne', hy₁_pos.ne']
  have hc₂_vert : c₂ ∈ mesh.vertices :=
    (mesh.mem_vertices_iff c₂).mpr
      ⟨K₂, ((mesh.mem_edgeElems_iff s(a, b) K₂).mp hK₂m).1, i₂, rfl⟩
  have hDel_c₂ : K₁.circumradius ≤ dist o c₂ :=
    (mesh.isDelaunay_iff.mp hDel) K₁ ((mesh.mem_edgeElems_iff s(a, b) K₁).mp hK₁m).1 c₂ hc₂_vert
  have hdiff_nonneg : 0 ≤ dist o c₂ ^ 2 - K₁.circumradius ^ 2 :=
    sub_nonneg.mpr (sq_le_sq' (by linarith [K₁.circumradius_nonneg]) hDel_c₂)
  have hidentity :
      (dist o c₂ ^ 2 - K₁.circumradius ^ 2) / (2 * L * (-yCoord c₂)) =
        localEdgeWeight K₁ s(a, b) + localEdgeWeight K₂ s(a, b) := by
    have hdc₂_sq : dist o c₂ ^ 2 - K₁.circumradius ^ 2 =
        ⟪a - c₂, b - c₂⟫ - 2 * yCoord c₂ * yCoord o := by
      have h := hdist_sq o c₂
      have hab₂ := hinner_ab c₂
      rw [hxo] at h
      linarith
    have h4K₂ : 4 * K₂.volume = 2 * L * (-yCoord c₂) := by
      rw [hy₂_eq]; field_simp [hL.ne']; ring
    rw [hdc₂_sq, localEdgeWeight_mk_of_oppEdge K₂ hi₂, h4K₂, hw₁]
    have hy₂_ne : yCoord c₂ ≠ 0 := hy₂_neg.ne
    have hLne : L ≠ 0 := hL.ne'
    field_simp
    ring
  rw [htot, ← hidentity]
  exact div_nonneg hdiff_nonneg
    (mul_nonneg (mul_nonneg zero_le_two hL.le) (neg_pos.mpr hy₂_neg).le)

/-- **Boundary Corollary:** if `mesh.IsDelaunay` and every boundary edge triangle has
nonnegative `localEdgeWeight K e`, then `0 ≤ mesh.totalEdgeWeight e` on all edges
`e ∈ mesh.edges`. -/
theorem totalEdgeWeight_nonneg_of_isDelaunay_of_nonobtuse_boundary (mesh : SimplicialMesh Ω)
    (hDel : mesh.IsDelaunay)
    (hb : ∀ e ∈ mesh.boundaryEdges, ∀ K ∈ mesh.edgeElems e, 0 ≤ localEdgeWeight K e)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ mesh.edges) :
    0 ≤ mesh.totalEdgeWeight e := by
  rw [mesh.edges_eq_interiorEdges_union_boundaryEdges, Finset.mem_union] at he
  rcases he with hi | hbe
  · exact mesh.totalEdgeWeight_nonneg_of_mem_interiorEdges hDel hi
  · rw [mesh.totalEdgeWeight_eq_sum_edgeElems]
    exact Finset.sum_nonneg fun K hK ↦ hb e hbe K hK

end SimplicialMesh

end DelaunayEdgeWeights

end Papers.arxiv_2303_14216
