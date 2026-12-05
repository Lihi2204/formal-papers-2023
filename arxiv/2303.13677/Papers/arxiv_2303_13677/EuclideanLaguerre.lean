module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Dami Lee, Wonjoo Lee,
   Seong-Deog Yang, "Spinor representation in isotropic 3-space via Laguerre geometry",
   arXiv:2303.13677, https://arxiv.org/abs/2303.13677, DOI:
   https://doi.org/10.1007/s00025-023-02031-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import TauCeti.LinearAlgebra.BilinearForm.Isometry

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Laguerre Geometry of Euclidean 3-Space in Minkowski 4-Space

This module formalizes the Laguerre geometric description of Euclidean 3-space inside
4-dimensional Minkowski spacetime `L^4 = (Fin 4 → ℝ)` equipped with `PseudoEuclidean.minkowskiInner`
and `PseudoEuclidean.minkowskiBilin`.

## Main declarations

- **Minkowski decomposition & `E^3`**: `pointSphereComplexE`, `euclideanSpaceSubmodule`,
  `orthoProjE`, `eq_orthoProjE_add`, `orthoProjE_decomposition_unique`, `euclideanVec`,
  `coordChartE`.
- **Oriented spheres and planes**: `affineLightCone`, `orientedSphereE`,
  `mem_orientedSphereE_center_radius_iff`, `orientedSphereE_opposite`,
  `orientedSphereE_eq_singleton_of_mem`, `isotropicHyperplane`, `IsNormalizedEucPlaneDir`,
  `orientedPlaneE`, `oppositeEucPlaneDir`, `orientedPlaneE_opposite`.
- **Contact elements and normals**: `eq_smul_of_minkowskiInner_null_orthogonal`,
  `isotropicHyperplane_inter_affineLightCone_eq`, `IsAffineNullLine`, `AffineNullLine`,
  `basePointE`, `lightlikeGaussVecE`, `unitNormalOfLineE`, `normalLineE`,
  `normalLineE_inter_unitSphereE`, `recoverLightlikeGaussE`.
- **Surfaces, Legendre maps, and curvature spheres**: `ContactLiftE`, `IsFrontalE`, `IsFrontE`,
  `IsDifferentiableContactMapE`, `IsLegendreContactE`, `IsLegendreImmersionE`,
  `isLegendreContactE_contactLiftE_iff_isFrontalE`,
  `isLegendreImmersionE_contactLiftE_iff_isFrontE`, `minkowskiInner_fderiv_section_eq`,
  `minkowskiInner_fderiv_section_eq_zero_iff`.
- **Origin-fixing isometries**: `O31`, `originIsometriesE` and preservation of `E^3`,
  `orientedSphereE`, `orientedPlaneE`, and `IsAffineNullLine`.
- **Non-vacuity witnesses**: concrete sphere/plane/isometry witnesses and the unit sphere front
  witness `unitSphereParam`.

## Source correspondence

- `spinorI3.tex` (`\label{subsect:twoone}`, `arXiv:2303.13677`):
  - Decomposition `\mathbb{L}^4 = \langle\mathfrak{p}\rangle^\perp \oplus
    \langle\mathfrak{p}\rangle`: `pointSphereComplexE`, `euclideanSpaceSubmodule`, `orthoProjE`,
    `coordChartE`.
  - Oriented spheres: `affineLightCone`, `orientedSphereE`,
    `mem_orientedSphereE_center_radius_iff`, `orientedSphereE_opposite`.
  - Oriented planes:
    `isotropicHyperplane`, `IsNormalizedEucPlaneDir`, `orientedPlaneE`,
    `orientedPlaneE_opposite`.
  - Contact elements and normals:
    `eq_smul_of_minkowskiInner_null_orthogonal`, `isotropicHyperplane_inter_affineLightCone_eq`,
    `AffineNullLine`, `basePointE`, `lightlikeGaussVecE`, `normalLineE`, `unitNormalOfLineE`.
  - Surfaces and Legendre immersions: `ContactLiftE`, `IsFrontalE`,
    `IsFrontE`, `IsLegendreContactE`, `IsLegendreImmersionE`,
    `isLegendreContactE_contactLiftE_iff_isFrontalE`,
    `isLegendreImmersionE_contactLiftE_iff_isFrontE`, `minkowskiInner_fderiv_section_eq`.
  - Origin-fixing isometries in `O(3,1)`: `O31`, `originIsometriesE`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2303_13677

public section

open PseudoEuclidean

/-! ### 1. Point Sphere Complex, Euclidean 3-Space, and Orthoprojection -/

section EuclideanAmbient

/-- Normalized timelike point sphere complex `p_E = (1, 0, 0, 0)^t` in Minkowski 4-space. -/
def pointSphereComplexE : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- Definitional unfolding of `pointSphereComplexE`. -/
lemma pointSphereComplexE_def : pointSphereComplexE = ![1, 0, 0, 0] := by rfl

@[simp] lemma pointSphereComplexE_zero : pointSphereComplexE 0 = 1 := by rfl
@[simp] lemma pointSphereComplexE_one : pointSphereComplexE 1 = 0 := by rfl
@[simp] lemma pointSphereComplexE_two : pointSphereComplexE 2 = 0 := by rfl
@[simp] lemma pointSphereComplexE_three : pointSphereComplexE 3 = 0 := by rfl

/-- The point sphere complex `pointSphereComplexE` is unit timelike: `⟨p_E, p_E⟩ = -1`. -/
theorem minkowskiInner_pointSphereComplexE_self :
    minkowskiInner pointSphereComplexE pointSphereComplexE = -1 := by
  rw [minkowskiInner_apply]; norm_num

/-- `pointSphereComplexE` is a timelike vector for `minkowskiBilin`. -/
theorem isTimelikeVec_pointSphereComplexE :
    TauCeti.Manifold.IsTimelikeVec minkowskiBilin pointSphereComplexE := by
  rw [isTimelikeVec_minkowskiBilin_iff, minkowskiInner_pointSphereComplexE_self]; norm_num

lemma minkowskiInner_pointSphereComplexE_left (x : Fin 4 → ℝ) :
    minkowskiInner pointSphereComplexE x = -x 0 := by rw [minkowskiInner_apply]; simp

lemma minkowskiInner_pointSphereComplexE_right (x : Fin 4 → ℝ) :
    minkowskiInner x pointSphereComplexE = -x 0 := by
  rw [minkowskiInner_comm, minkowskiInner_pointSphereComplexE_left]

/-- Euclidean 3-space `E^3 = ⟨p_E⟩^⊥` inside Minkowski 4-space. -/
def euclideanSpaceSubmodule : Submodule ℝ (Fin 4 → ℝ) where
  carrier := {x | minkowskiInner x pointSphereComplexE = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, minkowskiInner_pointSphereComplexE_right, Pi.add_apply] at hx hy ⊢
    linarith
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, minkowskiInner_pointSphereComplexE_right, Pi.smul_apply,
      smul_eq_mul] at hx ⊢
    have hx0 : x 0 = 0 := by linarith
    simp [hx0]

/-- Membership in `euclideanSpaceSubmodule` characterized via orthogonality to `p_E`. -/
lemma mem_euclideanSpaceSubmodule_iff (x : Fin 4 → ℝ) :
    x ∈ euclideanSpaceSubmodule ↔ minkowskiInner x pointSphereComplexE = 0 := by rfl

@[simp] lemma mem_euclideanSpaceSubmodule_iff_coord (x : Fin 4 → ℝ) :
    x ∈ euclideanSpaceSubmodule ↔ x 0 = 0 := by
  rw [mem_euclideanSpaceSubmodule_iff, minkowskiInner_pointSphereComplexE_right, neg_eq_zero]

/-- On `euclideanSpaceSubmodule`, `minkowskiInner` equals the Euclidean dot product. -/
theorem minkowskiInner_eq_sum_of_mem_euclideanSpace {x y : Fin 4 → ℝ}
    (hx : x ∈ euclideanSpaceSubmodule) (hy : y ∈ euclideanSpaceSubmodule) :
    minkowskiInner x y = x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  rw [mem_euclideanSpaceSubmodule_iff_coord] at hx hy
  rw [minkowskiInner_apply, hx, hy]; ring

/-- The Minkowski inner product is positive semidefinite on `euclideanSpaceSubmodule`. -/
theorem minkowskiInner_self_nonneg_of_mem_euclideanSpace {x : Fin 4 → ℝ}
    (hx : x ∈ euclideanSpaceSubmodule) : 0 ≤ minkowskiInner x x := by
  rw [minkowskiInner_eq_sum_of_mem_euclideanSpace hx hx]
  nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

/-- A null vector in `euclideanSpaceSubmodule` must be zero. -/
theorem eq_zero_of_mem_euclideanSpace_of_minkowskiInner_self_eq_zero {x : Fin 4 → ℝ}
    (hx : x ∈ euclideanSpaceSubmodule) (h0 : minkowskiInner x x = 0) : x = 0 := by
  rw [minkowskiInner_eq_sum_of_mem_euclideanSpace hx hx] at h0
  ext i; fin_cases i
  · exact (mem_euclideanSpaceSubmodule_iff_coord x).mp hx
  all_goals dsimp; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

/-- Positive definiteness of `minkowskiInner` on `euclideanSpaceSubmodule`. -/
theorem minkowskiInner_self_eq_zero_iff_of_mem_euclideanSpace {x : Fin 4 → ℝ}
    (hx : x ∈ euclideanSpaceSubmodule) : minkowskiInner x x = 0 ↔ x = 0 :=
  ⟨eq_zero_of_mem_euclideanSpace_of_minkowskiInner_self_eq_zero hx, fun h ↦ by simp [h]⟩

/-- Orthoprojection `π_E : L^4 → L^4` onto `euclideanSpaceSubmodule` along `p_E`. -/
def orthoProjE : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := x + (minkowskiInner x pointSphereComplexE) • pointSphereComplexE
  map_add' x y := by ext i; simp; ring
  map_smul' c x := by ext i; simp; ring

lemma orthoProjE_def (x : Fin 4 → ℝ) :
    orthoProjE x = x + (minkowskiInner x pointSphereComplexE) • pointSphereComplexE := by rfl

lemma orthoProjE_apply (x : Fin 4 → ℝ) :
    orthoProjE x = x + (minkowskiInner x pointSphereComplexE) • pointSphereComplexE := by rfl

/-- Coordinate representation `orthoProjE x = ![0, x 1, x 2, x 3]`. -/
lemma orthoProjE_coord (x : Fin 4 → ℝ) : orthoProjE x = ![0, x 1, x 2, x 3] := by
  ext i; fin_cases i <;> simp [orthoProjE_apply]

@[simp] lemma orthoProjE_zero_coord (x : Fin 4 → ℝ) : orthoProjE x 0 = 0 := by
  rw [orthoProjE_coord]; rfl
@[simp] lemma orthoProjE_one_coord (x : Fin 4 → ℝ) : orthoProjE x 1 = x 1 := by
  rw [orthoProjE_coord]; rfl
@[simp] lemma orthoProjE_two_coord (x : Fin 4 → ℝ) : orthoProjE x 2 = x 2 := by
  rw [orthoProjE_coord]; rfl
@[simp] lemma orthoProjE_three_coord (x : Fin 4 → ℝ) : orthoProjE x 3 = x 3 := by
  rw [orthoProjE_coord]; rfl

/-- `orthoProjE` takes values in `euclideanSpaceSubmodule`. -/
theorem orthoProjE_mem (x : Fin 4 → ℝ) : orthoProjE x ∈ euclideanSpaceSubmodule := by
  rw [mem_euclideanSpaceSubmodule_iff_coord, orthoProjE_zero_coord]

/-- Direct-sum decomposition `x = π_E(x) + (-⟨x, p_E⟩) p_E`. -/
theorem eq_orthoProjE_add (x : Fin 4 → ℝ) :
    x = orthoProjE x + (-minkowskiInner x pointSphereComplexE) • pointSphereComplexE := by
  rw [orthoProjE_apply, neg_smul, add_assoc, add_neg_cancel, add_zero]

/-- A vector is fixed by `orthoProjE` if and only if it belongs to `euclideanSpaceSubmodule`. -/
@[simp] theorem orthoProjE_eq_self_iff (x : Fin 4 → ℝ) :
    orthoProjE x = x ↔ x ∈ euclideanSpaceSubmodule := by
  constructor
  · intro h; rw [← h]; exact orthoProjE_mem x
  · intro hx; rw [orthoProjE_apply, (mem_euclideanSpaceSubmodule_iff x).mp hx, zero_smul, add_zero]

@[simp] theorem orthoProjE_pointSphereComplexE : orthoProjE pointSphereComplexE = 0 := by
  rw [orthoProjE_apply, minkowskiInner_pointSphereComplexE_self, neg_one_smul, add_neg_cancel]

@[simp] theorem orthoProjE_idem (x : Fin 4 → ℝ) : orthoProjE (orthoProjE x) = orthoProjE x :=
  (orthoProjE_eq_self_iff (orthoProjE x)).mpr (orthoProjE_mem x)

/-- Uniqueness of the direct-sum decomposition `x = x_E + α p_E` with `x_E ∈ E^3`. -/
theorem orthoProjE_decomposition_unique {x xE : Fin 4 → ℝ} {α : ℝ}
    (hxE : xE ∈ euclideanSpaceSubmodule) (hx : x = xE + α • pointSphereComplexE) :
    xE = orthoProjE x ∧ α = -minkowskiInner x pointSphereComplexE := by
  have h1 : orthoProjE x = xE := by
    rw [hx, map_add, map_smul, (orthoProjE_eq_self_iff xE).mpr hxE,
      orthoProjE_pointSphereComplexE, smul_zero, add_zero]
  refine ⟨h1.symm, ?_⟩
  have h0 := congrFun hx 0
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (mem_euclideanSpaceSubmodule_iff_coord xE).mp hxE,
    pointSphereComplexE_zero, zero_add, mul_one] at h0
  rw [minkowskiInner_pointSphereComplexE_right, neg_neg, h0]

/-- Linear embedding `(Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)` sending `(x₁, x₂, x₃)` to `(0, x₁, x₂, x₃)`. -/
def euclideanVec : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := ![0, v 0, v 1, v 2]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

lemma euclideanVec_def (v : Fin 3 → ℝ) : euclideanVec v = ![0, v 0, v 1, v 2] := by rfl

@[simp] lemma euclideanVec_zero (v : Fin 3 → ℝ) : euclideanVec v 0 = 0 := by rfl
@[simp] lemma euclideanVec_one (v : Fin 3 → ℝ) : euclideanVec v 1 = v 0 := by rfl
@[simp] lemma euclideanVec_two (v : Fin 3 → ℝ) : euclideanVec v 2 = v 1 := by rfl
@[simp] lemma euclideanVec_three (v : Fin 3 → ℝ) : euclideanVec v 3 = v 2 := by rfl

theorem euclideanVec_mem (v : Fin 3 → ℝ) : euclideanVec v ∈ euclideanSpaceSubmodule := by
  rw [mem_euclideanSpaceSubmodule_iff_coord, euclideanVec_zero]

/-- `euclideanVec` pulls back `minkowskiInner` to the standard Euclidean dot product on `ℝ^3`. -/
theorem minkowskiInner_euclideanVec (u v : Fin 3 → ℝ) :
    minkowskiInner (euclideanVec u) (euclideanVec v) = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [minkowskiInner_eq_sum_of_mem_euclideanSpace (euclideanVec_mem u) (euclideanVec_mem v)]; simp

/-- Coordinate chart `(Fin 3 → ℝ) ≃ₗ[ℝ] euclideanSpaceSubmodule`. -/
def coordChartE : (Fin 3 → ℝ) ≃ₗ[ℝ] euclideanSpaceSubmodule where
  toFun v := ⟨euclideanVec v, euclideanVec_mem v⟩
  invFun x := ![x.1 1, x.1 2, x.1 3]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv x := by
    ext i; fin_cases i
    · exact ((mem_euclideanSpaceSubmodule_iff_coord x.1).mp x.2).symm
    · rfl
    · rfl
    · rfl
  map_add' u v := by ext i; simp
  map_smul' c v := by ext i; simp

@[simp] lemma coordChartE_apply (v : Fin 3 → ℝ) :
    (coordChartE v : Fin 4 → ℝ) = euclideanVec v := by rfl

@[simp] lemma coordChartE_symm_apply (x : euclideanSpaceSubmodule) :
    coordChartE.symm x = ![x.1 1, x.1 2, x.1 3] := by rfl

end EuclideanAmbient

/-! ### 2. Oriented Spheres and Oriented Planes in `E^3` -/

section SpheresAndPlanes

/-- The affine light cone `L_s = {x ∈ L^4 : ⟨x - s, x - s⟩ = 0}` centered at `s`. -/
def affineLightCone (s : Fin 4 → ℝ) : Set (Fin 4 → ℝ) :=
  {x | minkowskiInner (x - s) (x - s) = 0}

lemma affineLightCone_def (s : Fin 4 → ℝ) :
    affineLightCone s = {x | minkowskiInner (x - s) (x - s) = 0} := by rfl

@[simp] lemma mem_affineLightCone_iff (s x : Fin 4 → ℝ) :
    x ∈ affineLightCone s ↔ minkowskiInner (x - s) (x - s) = 0 := by rfl

/-- Bridge identifying `affineLightCone s` with `PseudoEuclidean.pseudoHypersphere s 0`. -/
theorem affineLightCone_eq_pseudoHypersphere (s : Fin 4 → ℝ) :
    affineLightCone s = pseudoHypersphere s 0 := by
  ext x; simp [mem_pseudoHypersphere_iff]

/-- Oriented sphere in `E^3` represented by `s ∈ L^4`: `L_s ∩ E^3`. -/
def orientedSphereE (s : Fin 4 → ℝ) : Set (Fin 4 → ℝ) :=
  affineLightCone s ∩ (euclideanSpaceSubmodule : Set (Fin 4 → ℝ))

lemma orientedSphereE_def (s : Fin 4 → ℝ) :
    orientedSphereE s = affineLightCone s ∩ (euclideanSpaceSubmodule : Set (Fin 4 → ℝ)) := by rfl

@[simp] lemma mem_orientedSphereE_iff (s x : Fin 4 → ℝ) :
    x ∈ orientedSphereE s ↔
      minkowskiInner (x - s) (x - s) = 0 ∧ x ∈ euclideanSpaceSubmodule := by rfl

/-- Coordinate equation for an oriented sphere `orientedSphereE s`. -/
theorem mem_orientedSphereE_iff_coords (s x : Fin 4 → ℝ) :
    x ∈ orientedSphereE s ↔
      x 0 = 0 ∧ (x 1 - s 1) ^ 2 + (x 2 - s 2) ^ 2 + (x 3 - s 3) ^ 2 = s 0 ^ 2 := by
  rw [mem_orientedSphereE_iff, mem_euclideanSpaceSubmodule_iff_coord, minkowskiInner_apply]
  constructor
  · rintro ⟨hcone, hx0⟩
    simp only [Pi.sub_apply, hx0, zero_sub] at hcone
    exact ⟨hx0, by linear_combination hcone⟩
  · rintro ⟨hx0, heq⟩
    refine ⟨?_, hx0⟩
    simp only [Pi.sub_apply, hx0, zero_sub]; linear_combination heq

/-- Center-radius characterization: for `s = c + r • p_E` with `c ∈ E^3`,
`x ∈ orientedSphereE s` iff `x ∈ E^3` and `‖x - c‖^2 = r^2`. -/
theorem mem_orientedSphereE_center_radius_iff {c : Fin 4 → ℝ}
    (hc : c ∈ euclideanSpaceSubmodule) (r : ℝ) (x : Fin 4 → ℝ) :
    x ∈ orientedSphereE (c + r • pointSphereComplexE) ↔
      x ∈ euclideanSpaceSubmodule ∧
        (x 1 - c 1) ^ 2 + (x 2 - c 2) ^ 2 + (x 3 - c 3) ^ 2 = r ^ 2 := by
  have hc0 : c 0 = 0 := (mem_euclideanSpaceSubmodule_iff_coord c).mp hc
  rw [mem_orientedSphereE_iff_coords, mem_euclideanSpaceSubmodule_iff_coord]; simp [hc0]

/-- Opposite sphere orientations `c + r • p_E` and `c - r • p_E` yield the same Euclidean sphere. -/
theorem orientedSphereE_opposite {c : Fin 4 → ℝ} (hc : c ∈ euclideanSpaceSubmodule) (r : ℝ) :
    orientedSphereE (c + r • pointSphereComplexE) =
      orientedSphereE (c - r • pointSphereComplexE) := by
  ext x
  rw [sub_eq_add_neg, ← neg_smul, mem_orientedSphereE_center_radius_iff hc r,
    mem_orientedSphereE_center_radius_iff hc (-r), neg_sq]

/-- Points in `E^3` correspond to zero-radius spheres (`s ∈ E^3`). -/
theorem orientedSphereE_eq_singleton_of_mem {s : Fin 4 → ℝ}
    (hs : s ∈ euclideanSpaceSubmodule) : orientedSphereE s = {s} := by
  ext x; rw [mem_orientedSphereE_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨h0, hx⟩ ↦ sub_eq_zero.mp
    (eq_zero_of_mem_euclideanSpace_of_minkowskiInner_self_eq_zero
      (euclideanSpaceSubmodule.sub_mem hx hs) h0), by rintro rfl; exact ⟨by simp, hs⟩⟩

/-- Affine isotropic hyperplane `I_{g, q} = {x ∈ L^4 : ⟨x, g⟩ = q}`. -/
def isotropicHyperplane (g : Fin 4 → ℝ) (q : ℝ) : Set (Fin 4 → ℝ) :=
  {x | minkowskiInner x g = q}

lemma isotropicHyperplane_def (g : Fin 4 → ℝ) (q : ℝ) :
    isotropicHyperplane g q = {x | minkowskiInner x g = q} := by rfl

@[simp] lemma mem_isotropicHyperplane_iff (g : Fin 4 → ℝ) (q : ℝ) (x : Fin 4 → ℝ) :
    x ∈ isotropicHyperplane g q ↔ minkowskiInner x g = q := by rfl

/-- Normalization predicate for Euclidean plane directions: `g` is null and `⟨g, p_E⟩ = -1`. -/
def IsNormalizedEucPlaneDir (g : Fin 4 → ℝ) : Prop :=
  minkowskiInner g g = 0 ∧ minkowskiInner g pointSphereComplexE = -1

lemma isNormalizedEucPlaneDir_def (g : Fin 4 → ℝ) :
    IsNormalizedEucPlaneDir g ↔
      minkowskiInner g g = 0 ∧ minkowskiInner g pointSphereComplexE = -1 := by rfl

/-- Coordinate characterization of `IsNormalizedEucPlaneDir`. -/
theorem isNormalizedEucPlaneDir_iff_coords (g : Fin 4 → ℝ) :
    IsNormalizedEucPlaneDir g ↔ g 0 = 1 ∧ g 1 ^ 2 + g 2 ^ 2 + g 3 ^ 2 = 1 := by
  rw [isNormalizedEucPlaneDir_def, minkowskiInner_apply, minkowskiInner_pointSphereComplexE_right]
  constructor
  · rintro ⟨hnull, hnorm⟩
    have hg0 : g 0 = 1 := by linarith
    rw [hg0] at hnull; exact ⟨hg0, by linarith⟩
  · rintro ⟨hg0, hsq⟩
    rw [hg0]; exact ⟨by linarith, by linarith⟩

/-- Any normalized Euclidean plane direction vector is nonzero. -/
theorem ne_zero_of_isNormalizedEucPlaneDir {g : Fin 4 → ℝ} (hg : IsNormalizedEucPlaneDir g) :
    g ≠ 0 := by
  intro h0
  have hg0 : g 0 = 1 := ((isNormalizedEucPlaneDir_iff_coords g).mp hg).1
  rw [h0, Pi.zero_apply] at hg0; norm_num at hg0

/-- Any unit vector `ν ∈ E^3` produces a normalized plane direction `ν + p_E`. -/
theorem isNormalizedEucPlaneDir_add_pointSphereComplexE {ν : Fin 4 → ℝ}
    (hν_mem : ν ∈ euclideanSpaceSubmodule) (hν_unit : minkowskiInner ν ν = 1) :
    IsNormalizedEucPlaneDir (ν + pointSphereComplexE) := by
  have hν0 : ν 0 = 0 := (mem_euclideanSpaceSubmodule_iff_coord ν).mp hν_mem
  rw [isNormalizedEucPlaneDir_iff_coords]
  rw [minkowskiInner_eq_sum_of_mem_euclideanSpace hν_mem hν_mem] at hν_unit
  simp only [Pi.add_apply, pointSphereComplexE_zero, pointSphereComplexE_one,
    pointSphereComplexE_two, pointSphereComplexE_three, hν0, zero_add, add_zero]
  exact ⟨trivial, by linear_combination hν_unit⟩

/-- Any normalized direction `g` decomposes as `g = π_E(g) + p_E` with `⟨π_E(g), π_E(g)⟩ = 1`. -/
theorem eq_orthoProjE_add_of_isNormalizedEucPlaneDir {g : Fin 4 → ℝ}
    (hg : IsNormalizedEucPlaneDir g) :
    g = orthoProjE g + pointSphereComplexE ∧
      minkowskiInner (orthoProjE g) (orthoProjE g) = 1 := by
  obtain ⟨_, hsq⟩ := (isNormalizedEucPlaneDir_iff_coords g).mp hg
  have heq := eq_orthoProjE_add g
  rw [hg.2, neg_neg, one_smul] at heq
  refine ⟨heq, ?_⟩
  rw [minkowskiInner_eq_sum_of_mem_euclideanSpace (orthoProjE_mem g) (orthoProjE_mem g)]
  simp only [orthoProjE_one_coord, orthoProjE_two_coord, orthoProjE_three_coord]
  linear_combination hsq

/-- Oriented plane in `E^3` corresponding to `I_{g, q}`: `I_{g, q} ∩ E^3`. -/
def orientedPlaneE (g : Fin 4 → ℝ) (q : ℝ) : Set (Fin 4 → ℝ) :=
  isotropicHyperplane g q ∩ (euclideanSpaceSubmodule : Set (Fin 4 → ℝ))

lemma orientedPlaneE_def (g : Fin 4 → ℝ) (q : ℝ) :
    orientedPlaneE g q = isotropicHyperplane g q ∩ (euclideanSpaceSubmodule : Set (Fin 4 → ℝ)) := by
  rfl

@[simp] lemma mem_orientedPlaneE_iff (g : Fin 4 → ℝ) (q : ℝ) (x : Fin 4 → ℝ) :
    x ∈ orientedPlaneE g q ↔ minkowskiInner x g = q ∧ x ∈ euclideanSpaceSubmodule := by rfl

/-- Coordinate equation `x_1 g_1 + x_2 g_2 + x_3 g_3 = q` for `orientedPlaneE g q`. -/
theorem mem_orientedPlaneE_iff_coords (g : Fin 4 → ℝ) (q : ℝ) (x : Fin 4 → ℝ) :
    x ∈ orientedPlaneE g q ↔ x 0 = 0 ∧ x 1 * g 1 + x 2 * g 2 + x 3 * g 3 = q := by
  rw [mem_orientedPlaneE_iff, mem_euclideanSpaceSubmodule_iff_coord, minkowskiInner_apply]
  constructor
  · rintro ⟨hinner, hx0⟩; rw [hx0] at hinner; exact ⟨hx0, by linarith⟩
  · rintro ⟨hx0, heq⟩; exact ⟨by rw [hx0]; linarith, hx0⟩

/-- Reversed plane direction `g̃ = g - 2 • π_E(g) = (g_0, -g_1, -g_2, -g_3)^t`. -/
def oppositeEucPlaneDir (g : Fin 4 → ℝ) : Fin 4 → ℝ := g - 2 • orthoProjE g

lemma oppositeEucPlaneDir_def (g : Fin 4 → ℝ) :
    oppositeEucPlaneDir g = g - 2 • orthoProjE g := by rfl

@[simp] lemma oppositeEucPlaneDir_zero (g : Fin 4 → ℝ) :
    oppositeEucPlaneDir g 0 = g 0 := by simp [oppositeEucPlaneDir_def]
@[simp] lemma oppositeEucPlaneDir_one (g : Fin 4 → ℝ) :
    oppositeEucPlaneDir g 1 = -g 1 := by simp [oppositeEucPlaneDir_def]; ring
@[simp] lemma oppositeEucPlaneDir_two (g : Fin 4 → ℝ) :
    oppositeEucPlaneDir g 2 = -g 2 := by simp [oppositeEucPlaneDir_def]; ring
@[simp] lemma oppositeEucPlaneDir_three (g : Fin 4 → ℝ) :
    oppositeEucPlaneDir g 3 = -g 3 := by simp [oppositeEucPlaneDir_def]; ring

lemma oppositeEucPlaneDir_coord (g : Fin 4 → ℝ) :
    oppositeEucPlaneDir g = ![g 0, -g 1, -g 2, -g 3] := by
  ext i; fin_cases i <;> simp

/-- Reversing the spatial direction preserves `IsNormalizedEucPlaneDir`. -/
theorem isNormalizedEucPlaneDir_opposite {g : Fin 4 → ℝ} (hg : IsNormalizedEucPlaneDir g) :
    IsNormalizedEucPlaneDir (oppositeEucPlaneDir g) := by
  rw [isNormalizedEucPlaneDir_iff_coords] at hg ⊢
  simp [hg.1, hg.2]

/-- `I_{g, q}` and `I_{g̃, -q}` are distinct isotropic hyperplanes in `L^4` for normalized `g`. -/
theorem isotropicHyperplane_opposite_ne {g : Fin 4 → ℝ} (hg : IsNormalizedEucPlaneDir g)
    (q : ℝ) : isotropicHyperplane g q ≠ isotropicHyperplane (oppositeEucPlaneDir g) (-q) := by
  obtain ⟨hg0, hsq⟩ := (isNormalizedEucPlaneDir_iff_coords g).mp hg
  let x : Fin 4 → ℝ := fun i ↦ match i with
    | 0 => 1 | 1 => (q + 1) * g 1 | 2 => (q + 1) * g 2 | 3 => (q + 1) * g 3
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = (q + 1) * g 1 := rfl
  have hx2 : x 2 = (q + 1) * g 2 := rfl
  have hx3 : x 3 = (q + 1) * g 3 := rfl
  have hx_mem : x ∈ isotropicHyperplane g q := by
    rw [mem_isotropicHyperplane_iff, minkowskiInner_apply, hx0, hx1, hx2, hx3, hg0]
    linear_combination (q + 1) * hsq
  have hx_not_mem : x ∉ isotropicHyperplane (oppositeEucPlaneDir g) (-q) := by
    rw [mem_isotropicHyperplane_iff, minkowskiInner_apply]
    simp only [oppositeEucPlaneDir_zero, oppositeEucPlaneDir_one, oppositeEucPlaneDir_two,
      oppositeEucPlaneDir_three, hg0, hx0, hx1, hx2, hx3]
    intro h
    have hval : -1 - (q + 1) * (g 1 ^ 2 + g 2 ^ 2 + g 3 ^ 2) = -q := by linear_combination h
    rw [hsq] at hval; linarith
  intro heq; exact hx_not_mem (heq ▸ hx_mem)

/-- `I_{g, q}` and `I_{g̃, -q}` intersect `E^3` in the same plane with opposite orientations. -/
theorem orientedPlaneE_opposite (g : Fin 4 → ℝ) (q : ℝ) :
    orientedPlaneE (oppositeEucPlaneDir g) (-q) = orientedPlaneE g q := by
  ext x
  rw [mem_orientedPlaneE_iff_coords, mem_orientedPlaneE_iff_coords]
  simp only [oppositeEucPlaneDir_one, oppositeEucPlaneDir_two, oppositeEucPlaneDir_three]
  constructor <;> rintro ⟨hx0, heq⟩ <;> exact ⟨hx0, by linarith⟩

end SpheresAndPlanes

/-! ### 3. Contact Elements, Oriented Contact, and Normals -/

section ContactElements

/-- **Null-orthogonality proportionality lemma**: two orthogonal null vectors in `L^4` with `v ≠ 0`
are scalar multiples (`∃! a : ℝ, u = a • v`). -/
theorem existsUnique_smul_of_minkowskiInner_null_orthogonal {u v : Fin 4 → ℝ}
    (hu : minkowskiInner u u = 0) (hv : minkowskiInner v v = 0) (huv : minkowskiInner u v = 0)
    (hv_ne : v ≠ 0) : ∃! a : ℝ, u = a • v := by
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv_ne
    (eq_zero_of_mem_euclideanSpace_of_minkowskiInner_self_eq_zero
      ((mem_euclideanSpaceSubmodule_iff_coord v).mpr h0) hv)
  refine ⟨u 0 / v 0, ?_, ?_⟩
  · let w : Fin 4 → ℝ := u - (u 0 / v 0) • v
    have hw_mem : w ∈ euclideanSpaceSubmodule := by
      rw [mem_euclideanSpaceSubmodule_iff_coord]; simp [w, div_mul_cancel₀ _ hv0]
    have hw_null : minkowskiInner w w = 0 := by
      simp only [w, minkowskiInner_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [minkowskiInner_apply] at hu hv huv
      linear_combination hu - 2 * (u 0 / v 0) * huv + (u 0 / v 0) ^ 2 * hv
    exact sub_eq_zero.mp
      (eq_zero_of_mem_euclideanSpace_of_minkowskiInner_self_eq_zero hw_mem hw_null)
  · intro b hb
    have h0 := congrFun hb 0
    simp only [Pi.smul_apply, smul_eq_mul] at h0
    exact (eq_div_iff hv0).mpr h0.symm

/-- Existential form of null-orthogonality proportionality. -/
theorem eq_smul_of_minkowskiInner_null_orthogonal {u v : Fin 4 → ℝ}
    (hu : minkowskiInner u u = 0) (hv : minkowskiInner v v = 0) (huv : minkowskiInner u v = 0)
    (hv_ne : v ≠ 0) : ∃ a : ℝ, u = a • v :=
  (existsUnique_smul_of_minkowskiInner_null_orthogonal hu hv huv hv_ne).exists

/-- Oriented contact characterization: when `s ∈ I_{g, q}` with `g` nonzero null, the intersection
`I_{g, q} ∩ L_s` is the affine null line `{s + a g : a ∈ ℝ}`. -/
theorem isotropicHyperplane_inter_affineLightCone_eq {s g : Fin 4 → ℝ} {q : ℝ}
    (hg_null : minkowskiInner g g = 0) (hg_ne : g ≠ 0) (hs : s ∈ isotropicHyperplane g q) :
    isotropicHyperplane g q ∩ affineLightCone s = {x | ∃ a : ℝ, x = s + a • g} := by
  ext x; constructor
  · rintro ⟨hxI, hxL⟩
    rw [mem_isotropicHyperplane_iff] at hs hxI; rw [mem_affineLightCone_iff] at hxL
    have h_orth : minkowskiInner (x - s) g = 0 := by
      simp only [minkowskiInner_apply, Pi.sub_apply] at hxI hs ⊢; linear_combination hxI - hs
    obtain ⟨a, ha⟩ := eq_smul_of_minkowskiInner_null_orthogonal hxL hg_null h_orth hg_ne
    exact ⟨a, eq_add_of_sub_eq' ha⟩
  · rintro ⟨a, rfl⟩
    rw [Set.mem_inter_iff, mem_isotropicHyperplane_iff, mem_affineLightCone_iff]
    rw [mem_isotropicHyperplane_iff] at hs; rw [minkowskiInner_apply] at hs hg_null
    constructor <;> rw [minkowskiInner_apply]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hs + a * hg_null
    · simp only [add_sub_cancel_left, Pi.smul_apply, smul_eq_mul]
      linear_combination a ^ 2 * hg_null

/-- Predicate characterizing affine null lines (elements of `Z`) in `L^4`. -/
def IsAffineNullLine (L : AffineSubspace ℝ (Fin 4 → ℝ)) : Prop :=
  ∃ p v : Fin 4 → ℝ, v ≠ 0 ∧ minkowskiInner v v = 0 ∧
    L = AffineSubspace.mk' p (Submodule.span ℝ {v})

lemma isAffineNullLine_def (L : AffineSubspace ℝ (Fin 4 → ℝ)) :
    IsAffineNullLine L ↔ ∃ p v : Fin 4 → ℝ, v ≠ 0 ∧ minkowskiInner v v = 0 ∧
      L = AffineSubspace.mk' p (Submodule.span ℝ {v}) := by rfl

/-- The space `Z` of contact elements (affine null lines in `L^4`). -/
abbrev AffineNullLine : Type := {L : AffineSubspace ℝ (Fin 4 → ℝ) // IsAffineNullLine L}

/-- Constructor for `AffineNullLine` from base point `p` and nonzero null direction `v`. -/
def AffineNullLine.mk' (p v : Fin 4 → ℝ) (hv : v ≠ 0) (hnull : minkowskiInner v v = 0) :
    AffineNullLine :=
  ⟨AffineSubspace.mk' p (Submodule.span ℝ {v}), ⟨p, v, hv, hnull, rfl⟩⟩

lemma AffineNullLine.coe_mk' (p v : Fin 4 → ℝ) (hv : v ≠ 0) (hnull : minkowskiInner v v = 0) :
    (AffineNullLine.mk' p v hv hnull).1 = AffineSubspace.mk' p (Submodule.span ℝ {v}) := by rfl

@[simp] lemma AffineNullLine.mem_mk' (x p v : Fin 4 → ℝ) (hv : v ≠ 0)
    (hnull : minkowskiInner v v = 0) :
    x ∈ (AffineNullLine.mk' p v hv hnull).1 ↔ ∃ t : ℝ, x = p + t • v := by
  rw [AffineNullLine.coe_mk', AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, eq_add_of_sub_eq' ht.symm⟩, fun ⟨t, ht⟩ ↦ ⟨t, by simp [ht]⟩⟩

/-- Every contact intersection `I_{g, q} ∩ L_s` equals the carrier of `AffineNullLine.mk' s g`. -/
theorem isotropicHyperplane_inter_affineLightCone_eq_affineNullLine {s g : Fin 4 → ℝ} {q : ℝ}
    (hg_null : minkowskiInner g g = 0) (hg_ne : g ≠ 0) (hs : s ∈ isotropicHyperplane g q) :
    isotropicHyperplane g q ∩ affineLightCone s =
      ((AffineNullLine.mk' s g hg_ne hg_null).1 : Set (Fin 4 → ℝ)) := by
  rw [isotropicHyperplane_inter_affineLightCone_eq hg_null hg_ne hs]
  ext x; exact (AffineNullLine.mem_mk' x s g hg_ne hg_null).symm

/-- Unique intersection of an affine line with `E^3` when its direction is not orthogonal to
`p_E`. -/
theorem existsUnique_inter_euclideanSpace_of_nonOrthogonal (p v : Fin 4 → ℝ)
    (hv_p : minkowskiInner v pointSphereComplexE ≠ 0) :
    ∃! x : Fin 4 → ℝ,
      x ∈ AffineSubspace.mk' p (Submodule.span ℝ {v}) ∧ x ∈ euclideanSpaceSubmodule := by
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv_p
    (by rw [minkowskiInner_pointSphereComplexE_right, h0, neg_zero])
  refine ⟨p + (-p 0 / v 0) • v, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
      exact ⟨-p 0 / v 0, by simp⟩
    · rw [mem_euclideanSpaceSubmodule_iff_coord]; simp [div_mul_cancel₀ _ hv0]
  · rintro x ⟨hxL, hxE⟩
    rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton] at hxL
    obtain ⟨t, ht⟩ := hxL
    rw [mem_euclideanSpaceSubmodule_iff_coord] at hxE
    have hx_eq : x = p + t • v := eq_add_of_sub_eq' ht.symm
    have h0 := congrFun hx_eq 0
    rw [hxE, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    have ht_eq : t = -p 0 / v 0 := (eq_div_iff hv0).mpr (by linarith)
    rw [hx_eq, ht_eq]

/-- Every affine null line in `L^4` intersects `E^3` in a unique point. -/
theorem existsUnique_inter_euclideanSpace (L : AffineNullLine) :
    ∃! x : Fin 4 → ℝ, x ∈ L.1 ∧ x ∈ euclideanSpaceSubmodule := by
  rcases L.2 with ⟨p, v, hv_ne, hv_null, hL⟩
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv_ne
    (eq_zero_of_mem_euclideanSpace_of_minkowskiInner_self_eq_zero
      ((mem_euclideanSpaceSubmodule_iff_coord v).mpr h0) hv_null)
  have hv_p : minkowskiInner v pointSphereComplexE ≠ 0 := by
    rw [minkowskiInner_pointSphereComplexE_right, neg_ne_zero]; exact hv0
  simpa [hL] using existsUnique_inter_euclideanSpace_of_nonOrthogonal p v hv_p

/-- The unique Euclidean base point `x = L ∩ E^3` of a contact element `L ∈ Z`. -/
noncomputable def basePointE (L : AffineNullLine) : Fin 4 → ℝ :=
  Classical.choose (existsUnique_inter_euclideanSpace L).exists

lemma basePointE_mem_line (L : AffineNullLine) : basePointE L ∈ L.1 :=
  (Classical.choose_spec (existsUnique_inter_euclideanSpace L).exists).1

lemma basePointE_mem_euclideanSpace (L : AffineNullLine) :
    basePointE L ∈ euclideanSpaceSubmodule :=
  (Classical.choose_spec (existsUnique_inter_euclideanSpace L).exists).2

/-- Uniqueness of `basePointE`: any point in `L ∩ E^3` equals `basePointE L`. -/
theorem basePointE_eq_of_mem {L : AffineNullLine} {x : Fin 4 → ℝ}
    (hxL : x ∈ L.1) (hxE : x ∈ euclideanSpaceSubmodule) : x = basePointE L :=
  (existsUnique_inter_euclideanSpace L).unique ⟨hxL, hxE⟩
    ⟨basePointE_mem_line L, basePointE_mem_euclideanSpace L⟩

/-- Every sphere `s'` on the contact line `L = I_{g,q} ∩ L_s` is in oriented contact with
`orientedPlaneE g q` at `basePointE L`. -/
theorem orientedContact_spherePencil_at_basePointE {s g s' : Fin 4 → ℝ} {q : ℝ}
    (hg_null : minkowskiInner g g = 0) (hg_ne : g ≠ 0) (hs : s ∈ isotropicHyperplane g q)
    (hs' : s' ∈ (AffineNullLine.mk' s g hg_ne hg_null).1) :
    s' ∈ isotropicHyperplane g q ∧
      basePointE (AffineNullLine.mk' s g hg_ne hg_null) ∈
        orientedSphereE s' ∩ orientedPlaneE g q := by
  let L := AffineNullLine.mk' s g hg_ne hg_null
  have hs'_eq := isotropicHyperplane_inter_affineLightCone_eq_affineNullLine hg_null hg_ne hs
  have hs'_in : s' ∈ isotropicHyperplane g q ∩ affineLightCone s := by rw [hs'_eq]; exact hs'
  have hxL : basePointE L ∈ L.1 := basePointE_mem_line L
  have hxE : basePointE L ∈ euclideanSpaceSubmodule := basePointE_mem_euclideanSpace L
  have hx_in : basePointE L ∈ isotropicHyperplane g q ∩ affineLightCone s := by
    rw [hs'_eq]; exact hxL
  obtain ⟨t1, ht1⟩ := (AffineNullLine.mem_mk' (basePointE L) s g hg_ne hg_null).mp hxL
  obtain ⟨t2, ht2⟩ := (AffineNullLine.mem_mk' s' s g hg_ne hg_null).mp hs'
  refine ⟨hs'_in.1, ⟨?_, hxE⟩, hx_in.1, hxE⟩
  rw [mem_affineLightCone_iff, ht1, ht2]
  rw [minkowskiInner_apply] at hg_null ⊢
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (t1 - t2) ^ 2 * hg_null

/-- Every affine null line `L` has a unique direction generator `g` with `⟨g, p_E⟩ = -1`. -/
theorem existsUnique_normalizedDir_of_affineNullLine (L : AffineNullLine) :
    ∃! g : Fin 4 → ℝ, g ∈ L.1.direction ∧ IsNormalizedEucPlaneDir g := by
  rcases L.2 with ⟨p, v, hv_ne, hv_null, hL⟩
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv_ne
    (eq_zero_of_mem_euclideanSpace_of_minkowskiInner_self_eq_zero
      ((mem_euclideanSpaceSubmodule_iff_coord v).mpr h0) hv_null)
  refine ⟨(v 0)⁻¹ • v, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [hL, AffineSubspace.direction_mk', Submodule.mem_span_singleton]; exact ⟨(v 0)⁻¹, rfl⟩
    · rw [isNormalizedEucPlaneDir_def]
      refine ⟨?_, ?_⟩
      · rw [minkowskiInner_apply] at hv_null ⊢
        simp only [Pi.smul_apply, smul_eq_mul]; linear_combination (v 0)⁻¹ ^ 2 * hv_null
      · rw [minkowskiInner_pointSphereComplexE_right, Pi.smul_apply, smul_eq_mul,
          inv_mul_cancel₀ hv0]
  · rintro g ⟨hg_dir, hg_norm⟩
    rw [hL, AffineSubspace.direction_mk', Submodule.mem_span_singleton] at hg_dir
    obtain ⟨t, rfl⟩ := hg_dir
    have hg0 : (t • v) 0 = 1 := ((isNormalizedEucPlaneDir_iff_coords _).mp hg_norm).1
    rw [Pi.smul_apply, smul_eq_mul] at hg0
    rw [eq_inv_of_mul_eq_one_left hg0]

/-- The unique normalized null generator `g` of `L.direction` satisfying `⟨g, p_E⟩ = -1`. -/
noncomputable def lightlikeGaussVecE (L : AffineNullLine) : Fin 4 → ℝ :=
  Classical.choose (existsUnique_normalizedDir_of_affineNullLine L).exists

lemma lightlikeGaussVecE_mem_direction (L : AffineNullLine) :
    lightlikeGaussVecE L ∈ L.1.direction :=
  (Classical.choose_spec (existsUnique_normalizedDir_of_affineNullLine L).exists).1

lemma isNormalizedEucPlaneDir_lightlikeGaussVecE (L : AffineNullLine) :
    IsNormalizedEucPlaneDir (lightlikeGaussVecE L) :=
  (Classical.choose_spec (existsUnique_normalizedDir_of_affineNullLine L).exists).2

/-- Uniqueness of `lightlikeGaussVecE`. -/
theorem lightlikeGaussVecE_eq_of_mem {L : AffineNullLine} {g : Fin 4 → ℝ}
    (hg_dir : g ∈ L.1.direction) (hg_norm : IsNormalizedEucPlaneDir g) :
    g = lightlikeGaussVecE L :=
  (existsUnique_normalizedDir_of_affineNullLine L).unique ⟨hg_dir, hg_norm⟩
    ⟨lightlikeGaussVecE_mem_direction L, isNormalizedEucPlaneDir_lightlikeGaussVecE L⟩

/-- Canonical presentation `L = x + ℝ g` of an affine null line. -/
theorem affineNullLine_eq_mk'_basePointE_lightlikeGaussVecE (L : AffineNullLine) :
    L.1 = AffineSubspace.mk' (basePointE L) (Submodule.span ℝ {lightlikeGaussVecE L}) := by
  have hg_ne : lightlikeGaussVecE L ≠ 0 :=
    ne_zero_of_isNormalizedEucPlaneDir (isNormalizedEucPlaneDir_lightlikeGaussVecE L)
  have hdir_le : Submodule.span ℝ {lightlikeGaussVecE L} ≤ L.1.direction :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (lightlikeGaussVecE_mem_direction L))
  rcases L.2 with ⟨p, v, _, _, hL⟩
  have hdir_ge : L.1.direction ≤ Submodule.span ℝ {lightlikeGaussVecE L} := by
    rw [hL, AffineSubspace.direction_mk', Submodule.span_le, Set.singleton_subset_iff]
    have hg_mem : lightlikeGaussVecE L ∈ Submodule.span ℝ {v} := by
      have := lightlikeGaussVecE_mem_direction L; rwa [hL, AffineSubspace.direction_mk'] at this
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hg_mem
    have hc0 : c ≠ 0 := fun h0 ↦ hg_ne (by rw [h0, zero_smul] at hc; exact hc.symm)
    exact Submodule.mem_span_singleton.mpr ⟨c⁻¹, by
      rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
  rw [← le_antisymm hdir_ge hdir_le, AffineSubspace.mk'_eq (basePointE_mem_line L)]

/-- The Euclidean unit normal `ν = π_E(g)` associated to a contact element `L`. -/
noncomputable def unitNormalOfLineE (L : AffineNullLine) : Fin 4 → ℝ :=
  orthoProjE (lightlikeGaussVecE L)

theorem unitNormalOfLineE_mem_euclideanSpace (L : AffineNullLine) :
    unitNormalOfLineE L ∈ euclideanSpaceSubmodule := orthoProjE_mem _

theorem minkowskiInner_unitNormalOfLineE_self (L : AffineNullLine) :
    minkowskiInner (unitNormalOfLineE L) (unitNormalOfLineE L) = 1 :=
  (eq_orthoProjE_add_of_isNormalizedEucPlaneDir (isNormalizedEucPlaneDir_lightlikeGaussVecE L)).2

theorem lightlikeGaussVecE_eq_unitNormalOfLineE_add (L : AffineNullLine) :
    lightlikeGaussVecE L = unitNormalOfLineE L + pointSphereComplexE :=
  (eq_orthoProjE_add_of_isNormalizedEucPlaneDir (isNormalizedEucPlaneDir_lightlikeGaussVecE L)).1

/-- Recovering the lightlike Gauss vector `g = ν + p_E` from a unit normal `ν ∈ E^3`. -/
def recoverLightlikeGaussE (ν : Fin 4 → ℝ) : Fin 4 → ℝ := ν + pointSphereComplexE

lemma recoverLightlikeGaussE_def (ν : Fin 4 → ℝ) :
    recoverLightlikeGaussE ν = ν + pointSphereComplexE := by rfl

theorem orthoProjE_recoverLightlikeGaussE {ν : Fin 4 → ℝ} (hν : ν ∈ euclideanSpaceSubmodule) :
    orthoProjE (recoverLightlikeGaussE ν) = ν := by
  rw [recoverLightlikeGaussE_def, map_add, orthoProjE_pointSphereComplexE, add_zero,
    (orthoProjE_eq_self_iff ν).mpr hν]

theorem isNormalizedEucPlaneDir_recoverLightlikeGaussE {ν : Fin 4 → ℝ}
    (hν_mem : ν ∈ euclideanSpaceSubmodule) (hν_unit : minkowskiInner ν ν = 1) :
    IsNormalizedEucPlaneDir (recoverLightlikeGaussE ν) :=
  isNormalizedEucPlaneDir_add_pointSphereComplexE hν_mem hν_unit

/-- The Euclidean normal line `N = π_E(L)` obtained by orthoprojection. -/
def normalLineE (L : AffineSubspace ℝ (Fin 4 → ℝ)) : AffineSubspace ℝ (Fin 4 → ℝ) :=
  L.map orthoProjE.toAffineMap

lemma normalLineE_def (L : AffineSubspace ℝ (Fin 4 → ℝ)) :
    normalLineE L = L.map orthoProjE.toAffineMap := by rfl

/-- Sphere centers `π_E(s')` of spheres `s' ∈ L` lie on the normal line `N = π_E(L)`. -/
theorem orthoProjE_mem_normalLineE {L : AffineSubspace ℝ (Fin 4 → ℝ)} {s' : Fin 4 → ℝ}
    (hs' : s' ∈ L) : orthoProjE s' ∈ normalLineE L :=
  AffineSubspace.mem_map.mpr ⟨s', hs', rfl⟩

/-- Explicit description `N = x + ℝ ν` of `normalLineE L.1`. -/
theorem normalLineE_eq (L : AffineNullLine) :
    normalLineE L.1 =
      AffineSubspace.mk' (basePointE L) (Submodule.span ℝ {unitNormalOfLineE L}) := by
  rw [normalLineE_def, affineNullLine_eq_mk'_basePointE_lightlikeGaussVecE L]
  ext y
  rw [AffineSubspace.mem_map, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  simp only [LinearMap.coe_toAffineMap, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨z, ⟨t, hzt⟩, rfl⟩
    have hz : z = basePointE L + t • lightlikeGaussVecE L := eq_add_of_sub_eq' hzt.symm
    rw [hz, map_add, map_smul, (orthoProjE_eq_self_iff _).mpr (basePointE_mem_euclideanSpace L)]
    exact ⟨t, by simp [unitNormalOfLineE]⟩
  · rintro ⟨t, ht⟩
    refine ⟨basePointE L + t • lightlikeGaussVecE L, ⟨t, by simp⟩, ?_⟩
    rw [map_add, map_smul, (orthoProjE_eq_self_iff _).mpr (basePointE_mem_euclideanSpace L),
      eq_add_of_sub_eq' ht.symm]; rfl

/-- `N` is orthogonal in `E^3` to the oriented plane `orientedPlaneE (lightlikeGaussVecE L) q`. -/
theorem normalLineE_orthogonal_orientedPlaneE (L : AffineNullLine) (q : ℝ) {x y v : Fin 4 → ℝ}
    (hx : x ∈ orientedPlaneE (lightlikeGaussVecE L) q)
    (hy : y ∈ orientedPlaneE (lightlikeGaussVecE L) q)
    (hv : v ∈ (normalLineE L.1).direction) :
    minkowskiInner (y - x) v = 0 := by
  rw [normalLineE_eq L, AffineSubspace.direction_mk', Submodule.mem_span_singleton] at hv
  obtain ⟨t, rfl⟩ := hv
  rw [mem_orientedPlaneE_iff] at hx hy
  have hgx := hx.1; have hgy := hy.1
  have hx0 : x 0 = 0 := (mem_euclideanSpaceSubmodule_iff_coord x).mp hx.2
  have hy0 : y 0 = 0 := (mem_euclideanSpaceSubmodule_iff_coord y).mp hy.2
  rw [unitNormalOfLineE, minkowskiInner_apply]
  rw [minkowskiInner_apply] at hgx hgy
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, orthoProjE_zero_coord,
    orthoProjE_one_coord, orthoProjE_two_coord, orthoProjE_three_coord, hx0, hy0, neg_zero,
    zero_mul, zero_add] at hgx hgy ⊢
  linear_combination t * (hgy - hgx)

/-- The normal line `N = π_E(L)` intersects the unit sphere centered at `x = basePointE L`
in `{x + ν, x - ν}`. -/
theorem normalLineE_inter_unitSphereE (L : AffineNullLine) :
    (normalLineE L.1 : Set (Fin 4 → ℝ)) ∩
        orientedSphereE (basePointE L + pointSphereComplexE) =
      {basePointE L + unitNormalOfLineE L, basePointE L - unitNormalOfLineE L} := by
  have hxE := basePointE_mem_euclideanSpace L
  have hνE := unitNormalOfLineE_mem_euclideanSpace L
  have hν1 := minkowskiInner_unitNormalOfLineE_self L
  rw [minkowskiInner_eq_sum_of_mem_euclideanSpace hνE hνE] at hν1
  rw [normalLineE_eq L, show basePointE L + pointSphereComplexE =
    basePointE L + (1 : ℝ) • pointSphereComplexE by simp]
  ext y
  rw [Set.mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_span_singleton, mem_orientedSphereE_center_radius_iff hxE 1]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨t, ht⟩, _, hdist⟩
    have hy : y = basePointE L + t • unitNormalOfLineE L := eq_add_of_sub_eq' ht.symm
    rw [hy] at hdist
    have ht_sq : t ^ 2 = 1 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left] at hdist
      linear_combination hdist - t ^ 2 * hν1
    rcases sq_eq_one_iff.mp ht_sq with rfl | rfl
    · left; rw [hy, one_smul]
    · right; rw [hy, neg_one_smul, sub_eq_add_neg]
  · rintro (rfl | rfl)
    · refine ⟨⟨1, by simp⟩, euclideanSpaceSubmodule.add_mem hxE hνE, ?_⟩
      simp only [Pi.add_apply, add_sub_cancel_left, one_pow]; linear_combination hν1
    · refine ⟨⟨-1, by simp [sub_eq_add_neg]⟩, euclideanSpaceSubmodule.sub_mem hxE hνE, ?_⟩
      simp only [Pi.sub_apply, sub_sub_cancel_left, even_two.neg_pow, one_pow]
      linear_combination hν1

end ContactElements

/-! ### 4. Surfaces, Legendre Maps, Immersions, and Curvature Spheres -/

section SurfacesAndLegendre

/-- Contact lift `L(p) = x(p) + ⟨ν(p) + p_E⟩` of a surface `x` with unit normal `ν`. -/
def ContactLiftE (x ν : ℂ → Fin 4 → ℝ) (p : ℂ) : AffineSubspace ℝ (Fin 4 → ℝ) :=
  AffineSubspace.mk' (x p) (Submodule.span ℝ {ν p + pointSphereComplexE})

lemma ContactLiftE_def (x ν : ℂ → Fin 4 → ℝ) (p : ℂ) :
    ContactLiftE x ν p =
      AffineSubspace.mk' (x p) (Submodule.span ℝ {ν p + pointSphereComplexE}) := by rfl

/-- `ContactLiftE x ν p` is an affine null line whenever `ν p ∈ E^3` is unit length. -/
theorem isAffineNullLine_contactLiftE {x ν : ℂ → Fin 4 → ℝ} {p : ℂ}
    (hν_mem : ν p ∈ euclideanSpaceSubmodule) (hν_unit : minkowskiInner (ν p) (ν p) = 1) :
    IsAffineNullLine (ContactLiftE x ν p) := by
  have hgn := isNormalizedEucPlaneDir_add_pointSphereComplexE hν_mem hν_unit
  exact ⟨x p, ν p + pointSphereComplexE, ne_zero_of_isNormalizedEucPlaneDir hgn, hgn.1, rfl⟩

/-- `x : U → E^3` together with `ν : U → S^2 ⊂ E^3` is a Euclidean frontal on open `U ⊆ ℂ`
if `x, ν` are differentiable on `U` and `⟨dx, ν⟩ = 0`. -/
def IsFrontalE (x ν : ℂ → Fin 4 → ℝ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ DifferentiableOn ℝ x U ∧ DifferentiableOn ℝ ν U ∧
  (∀ p ∈ U, x p ∈ euclideanSpaceSubmodule) ∧ (∀ p ∈ U, ν p ∈ euclideanSpaceSubmodule) ∧
  (∀ p ∈ U, minkowskiInner (ν p) (ν p) = 1) ∧
  (∀ p ∈ U, ∀ X : ℂ, minkowskiInner (fderiv ℝ x p X) (ν p) = 0)

lemma isFrontalE_def (x ν : ℂ → Fin 4 → ℝ) (U : Set ℂ) :
    IsFrontalE x ν U ↔
      IsOpen U ∧ DifferentiableOn ℝ x U ∧ DifferentiableOn ℝ ν U ∧
      (∀ p ∈ U, x p ∈ euclideanSpaceSubmodule) ∧ (∀ p ∈ U, ν p ∈ euclideanSpaceSubmodule) ∧
      (∀ p ∈ U, minkowskiInner (ν p) (ν p) = 1) ∧
      (∀ p ∈ U, ∀ X : ℂ, minkowskiInner (fderiv ℝ x p X) (ν p) = 0) := by rfl

/-- `(x, ν)` is a front on open `U ⊆ ℂ` if it is a frontal and `(x, ν)` is an immersion. -/
def IsFrontE (x ν : ℂ → Fin 4 → ℝ) (U : Set ℂ) : Prop :=
  IsFrontalE x ν U ∧ ∀ p ∈ U, ∀ X : ℂ, fderiv ℝ x p X = 0 → fderiv ℝ ν p X = 0 → X = 0

lemma isFrontE_def (x ν : ℂ → Fin 4 → ℝ) (U : Set ℂ) :
    IsFrontE x ν U ↔
      IsFrontalE x ν U ∧
      ∀ p ∈ U, ∀ X : ℂ, fderiv ℝ x p X = 0 → fderiv ℝ ν p X = 0 → X = 0 := by rfl

/-- Equivalent formulation of `IsFrontE` via injectivity of `d(x, ν)_p`. -/
theorem isFrontE_iff_injective_fderiv_prod {x ν : ℂ → Fin 4 → ℝ} {U : Set ℂ} :
    IsFrontE x ν U ↔
      IsFrontalE x ν U ∧ ∀ p ∈ U, Function.Injective (fderiv ℝ (fun q ↦ (x q, ν q)) p) := by
  constructor
  · rintro ⟨hf, himm⟩
    refine ⟨hf, fun p hp X Y hXY ↦ ?_⟩
    have hx := hf.2.1.differentiableAt (hf.1.mem_nhds hp)
    have hν := hf.2.2.1.differentiableAt (hf.1.mem_nhds hp)
    have hfd : fderiv ℝ (fun q ↦ (x q, ν q)) p = (fderiv ℝ x p).prod (fderiv ℝ ν p) :=
      (hx.hasFDerivAt.prodMk hν.hasFDerivAt).fderiv
    have hsub := sub_eq_zero.mpr hXY
    rw [← map_sub, hfd, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hsub
    exact sub_eq_zero.mp (himm p hp (X - Y) hsub.1 hsub.2)
  · rintro ⟨hf, hinj⟩
    refine ⟨hf, fun p hp X hX1 hX2 ↦ ?_⟩
    have hx := hf.2.1.differentiableAt (hf.1.mem_nhds hp)
    have hν := hf.2.2.1.differentiableAt (hf.1.mem_nhds hp)
    have hfd : fderiv ℝ (fun q ↦ (x q, ν q)) p = (fderiv ℝ x p).prod (fderiv ℝ ν p) :=
      (hx.hasFDerivAt.prodMk hν.hasFDerivAt).fderiv
    apply hinj p hp
    rw [hfd, ContinuousLinearMap.prod_apply, hX1, hX2, map_zero]; rfl

/-- Differentiability regularity for a contact map `L : U → Z`. -/
def IsDifferentiableContactMapE (L : ℂ → AffineSubspace ℝ (Fin 4 → ℝ)) (U : Set ℂ) : Prop :=
  IsOpen U ∧ (∀ p ∈ U, IsAffineNullLine (L p)) ∧
  ∃ x g : ℂ → Fin 4 → ℝ, DifferentiableOn ℝ x U ∧ DifferentiableOn ℝ g U ∧
    (∀ p ∈ U, x p ∈ L p ∧ x p ∈ euclideanSpaceSubmodule) ∧
    (∀ p ∈ U, g p ∈ (L p).direction ∧ IsNormalizedEucPlaneDir (g p))

/-- Laguerre Legendre map (frontal) condition: `L : U → Z` is a differentiable contact map
satisfying `⟨dℓ, g⟩ = 0` for all differentiable sections `ℓ ∈ Γ L` and `g ∈ Γ G`. -/
def IsLegendreContactE (L : ℂ → AffineSubspace ℝ (Fin 4 → ℝ)) (U : Set ℂ) : Prop :=
  IsDifferentiableContactMapE L U ∧
  ∀ ℓ g : ℂ → Fin 4 → ℝ,
    DifferentiableOn ℝ ℓ U → (∀ p ∈ U, ℓ p ∈ L p) →
    DifferentiableOn ℝ g U → (∀ p ∈ U, g p ∈ (L p).direction ∧ g p ≠ 0) →
    ∀ p ∈ U, ∀ X : ℂ, minkowskiInner (fderiv ℝ ℓ p X) (g p) = 0

/-- Laguerre Legendre immersion (front) condition: `L` is Legendre and
`(∀ ℓ ∈ Γ L, ⟨dℓ(X), dℓ(X)⟩ = 0) → X = 0`. -/
def IsLegendreImmersionE (L : ℂ → AffineSubspace ℝ (Fin 4 → ℝ)) (U : Set ℂ) : Prop :=
  IsLegendreContactE L U ∧
  ∀ p ∈ U, ∀ X : ℂ,
    (∀ ℓ : ℂ → Fin 4 → ℝ, DifferentiableOn ℝ ℓ U → (∀ q ∈ U, ℓ q ∈ L q) →
      minkowskiInner (fderiv ℝ ℓ p X) (fderiv ℝ ℓ p X) = 0) →
    X = 0

private lemma hasFDerivAt_minkowskiInner {u v : ℂ → Fin 4 → ℝ} {u' v' : ℂ →L[ℝ] (Fin 4 → ℝ)}
    {p : ℂ} (hu : HasFDerivAt u u' p) (hv : HasFDerivAt v v' p) :
    ∃ D : ℂ →L[ℝ] ℝ,
      HasFDerivAt (fun q ↦ minkowskiInner (u q) (v q)) D p ∧
        ∀ X : ℂ, D X = minkowskiInner (u' X) (v p) + minkowskiInner (u p) (v' X) := by
  let proj : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ)
  have hcomp : ∀ i : Fin 4,
      HasFDerivAt (fun q ↦ u q i * v q i)
        (u p i • ((proj i).comp v') + v p i • ((proj i).comp u')) p := fun i ↦
    (hasFDerivAt_pi'.mp hu i).mul (hasFDerivAt_pi'.mp hv i)
  let D : ℂ →L[ℝ] ℝ :=
    -(u p 0 • ((proj 0).comp v') + v p 0 • ((proj 0).comp u')) +
      (u p 1 • ((proj 1).comp v') + v p 1 • ((proj 1).comp u')) +
      (u p 2 • ((proj 2).comp v') + v p 2 • ((proj 2).comp u')) +
      (u p 3 • ((proj 3).comp v') + v p 3 • ((proj 3).comp u'))
  refine ⟨D, ?_, fun X ↦ ?_⟩
  · have hsum : (fun q ↦ minkowskiInner (u q) (v q)) =
        (fun q ↦ -(u q 0 * v q 0) + u q 1 * v q 1 + u q 2 * v q 2 + u q 3 * v q 3) := by
      funext q; rw [minkowskiInner_apply]; ring
    rw [hsum]; exact ((((hcomp 0).neg).add (hcomp 1)).add (hcomp 2)).add (hcomp 3)
  · simp only [D, proj, add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, minkowskiInner_apply]
    ring

private lemma fderiv_mem_euclideanSpace_of_mem_on_open {f : ℂ → Fin 4 → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℝ f U) (hfE : ∀ q ∈ U, f q ∈ euclideanSpaceSubmodule)
    {p : ℂ} (hp : p ∈ U) (X : ℂ) : fderiv ℝ f p X ∈ euclideanSpaceSubmodule := by
  have hdf := hf.differentiableAt (hU.mem_nhds hp)
  have h0 : (fun q ↦ f q 0) =ᶠ[nhds p] (fun _ ↦ (0 : ℝ)) :=
    Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq ↦
      (mem_euclideanSpaceSubmodule_iff_coord (f q)).mp (hfE q hq)
  have hd0 := hasFDerivAt_pi'.mp hdf.hasFDerivAt 0
  have hd_zero := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p).congr_of_eventuallyEq h0
  rw [mem_euclideanSpaceSubmodule_iff_coord]
  exact congrArg (fun φ : ℂ →L[ℝ] ℝ ↦ φ X) (hd0.unique hd_zero)

private lemma minkowskiInner_fderiv_unit_self {ν : ℂ → Fin 4 → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hν : DifferentiableOn ℝ ν U)
    (hν_unit : ∀ q ∈ U, minkowskiInner (ν q) (ν q) = 1) {p : ℂ} (hp : p ∈ U) (X : ℂ) :
    minkowskiInner (fderiv ℝ ν p X) (ν p) = 0 := by
  have hdν := hν.differentiableAt (hU.mem_nhds hp)
  obtain ⟨D, hD, hD_apply⟩ := hasFDerivAt_minkowskiInner hdν.hasFDerivAt hdν.hasFDerivAt
  have hconst : (fun q ↦ minkowskiInner (ν q) (ν q)) =ᶠ[nhds p] (fun _ ↦ (1 : ℝ)) :=
    Filter.eventually_of_mem (hU.mem_nhds hp) hν_unit
  have hD0 := hD.unique ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p).congr_of_eventuallyEq hconst)
  have hX := hD_apply X
  rw [hD0, zero_apply, minkowskiInner_comm (ν p)] at hX; linarith

private lemma fderiv_section_eq {x ν : ℂ → Fin 4 → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hx : DifferentiableOn ℝ x U) (hν : DifferentiableOn ℝ ν U) {α : ℂ → ℝ}
    (hα : DifferentiableOn ℝ α U) {p : ℂ} (hp : p ∈ U) (X : ℂ) :
    fderiv ℝ (fun q ↦ x q + α q • (ν q + pointSphereComplexE)) p X =
      fderiv ℝ x p X + fderiv ℝ α p X • (ν p + pointSphereComplexE) +
        α p • fderiv ℝ ν p X := by
  have hdx := (hx.differentiableAt (hU.mem_nhds hp)).hasFDerivAt
  have hdν := (hν.differentiableAt (hU.mem_nhds hp)).hasFDerivAt
  have hdα := (hα.differentiableAt (hU.mem_nhds hp)).hasFDerivAt
  have hfx := congrArg (fun φ : ℂ →L[ℝ] (Fin 4 → ℝ) ↦ φ X)
    (hdx.add (hdα.smul (hdν.add_const pointSphereComplexE))).fderiv
  change (fderiv ℝ (fun q ↦ x q + α q • (ν q + pointSphereComplexE)) p) X = _ at hfx
  rw [hfx]; simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  ext i; simp; ring

private lemma section_eq_add_coord_zero {x ν ℓ : ℂ → Fin 4 → ℝ} {U : Set ℂ}
    (hx_mem : ∀ q ∈ U, x q ∈ euclideanSpaceSubmodule)
    (hν_mem : ∀ q ∈ U, ν q ∈ euclideanSpaceSubmodule)
    (hℓ : ∀ q ∈ U, ℓ q ∈ ContactLiftE x ν q) {q : ℂ} (hq : q ∈ U) :
    ℓ q = x q + ℓ q 0 • (ν q + pointSphereComplexE) := by
  have hmem := hℓ q hq
  rw [ContactLiftE_def, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton] at hmem
  obtain ⟨t, ht⟩ := hmem
  have hℓ_eq : ℓ q = x q + t • (ν q + pointSphereComplexE) := eq_add_of_sub_eq' ht.symm
  have hx0 : x q 0 = 0 := (mem_euclideanSpaceSubmodule_iff_coord (x q)).mp (hx_mem q hq)
  have hν0 : ν q 0 = 0 := (mem_euclideanSpaceSubmodule_iff_coord (ν q)).mp (hν_mem q hq)
  have h0 := congrFun hℓ_eq 0
  rw [Pi.add_apply, hx0, zero_add, Pi.smul_apply, smul_eq_mul, Pi.add_apply, hν0,
    pointSphereComplexE_zero, zero_add, mul_one] at h0
  rwa [h0]

private lemma minkowskiInner_section_vec_sq {dx dν ν : Fin 4 → ℝ} {a c : ℝ}
    (hdx0 : dx 0 = 0) (hdν0 : dν 0 = 0) (hν0 : ν 0 = 0)
    (hdx_ν : minkowskiInner dx ν = 0) (hdν_ν : minkowskiInner dν ν = 0)
    (hν_sq : minkowskiInner ν ν = 1) :
    minkowskiInner (dx + c • (ν + pointSphereComplexE) + a • dν)
        (dx + c • (ν + pointSphereComplexE) + a • dν) =
      minkowskiInner (dx + a • dν) (dx + a • dν) := by
  simp_rw [minkowskiInner_apply] at hdx_ν hdν_ν hν_sq ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pointSphereComplexE_zero,
    pointSphereComplexE_one, pointSphereComplexE_two, pointSphereComplexE_three,
    hdx0, hdν0, hν0, zero_add, add_zero, mul_zero, neg_zero, mul_one] at hdx_ν hdν_ν hν_sq ⊢
  linear_combination 2 * c * (hdx_ν + a * hdν_ν) + c ^ 2 * hν_sq

private lemma minkowskiInner_section_vec_dir {dx dν ν : Fin 4 → ℝ} {a c t : ℝ}
    (hdx0 : dx 0 = 0) (hdν0 : dν 0 = 0) (hν0 : ν 0 = 0)
    (hdx_ν : minkowskiInner dx ν = 0) (hdν_ν : minkowskiInner dν ν = 0)
    (hν_sq : minkowskiInner ν ν = 1) :
    minkowskiInner (dx + c • (ν + pointSphereComplexE) + a • dν)
      (t • (ν + pointSphereComplexE)) = 0 := by
  simp_rw [minkowskiInner_apply] at hdx_ν hdν_ν hν_sq ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pointSphereComplexE_zero,
    pointSphereComplexE_one, pointSphereComplexE_two, pointSphereComplexE_three,
    hdx0, hdν0, hν0, zero_add, add_zero, mul_zero, neg_zero, mul_one] at hdx_ν hdν_ν hν_sq ⊢
  linear_combination t * hdx_ν + t * a * hdν_ν + t * c * hν_sq

/-- Every section `ℓ = x + α • (ν + p_E)` defines an oriented sphere passing through `x p`. -/
theorem basePoint_mem_orientedSphereE_section {x ν : ℂ → Fin 4 → ℝ} {U : Set ℂ}
    (hx_mem : ∀ p ∈ U, x p ∈ euclideanSpaceSubmodule)
    (hν_mem : ∀ p ∈ U, ν p ∈ euclideanSpaceSubmodule)
    (hν_unit : ∀ p ∈ U, minkowskiInner (ν p) (ν p) = 1)
    (α : ℂ → ℝ) {p : ℂ} (hp : p ∈ U) :
    x p ∈ orientedSphereE (x p + α p • (ν p + pointSphereComplexE)) := by
  refine ⟨?_, hx_mem p hp⟩
  rw [mem_affineLightCone_iff, minkowskiInner_apply]
  have hnull := (isNormalizedEucPlaneDir_add_pointSphereComplexE (hν_mem p hp) (hν_unit p hp)).1
  rw [minkowskiInner_apply] at hnull
  simp only [sub_add_cancel_left, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (α p) ^ 2 * hnull

/-- Fundamental quadratic identity for derivatives of sphere-congruence sections
`ℓ = x + α (ν + p_E)`: `⟨dℓ(X), dℓ(X)⟩ = ⟨dx(X) + α dν(X), dx(X) + α dν(X)⟩`. -/
theorem minkowskiInner_fderiv_section_eq {x ν : ℂ → Fin 4 → ℝ} {U : Set ℂ}
    (hf : IsFrontalE x ν U) {α : ℂ → ℝ} (hα : DifferentiableOn ℝ α U)
    {p : ℂ} (hp : p ∈ U) (X : ℂ) :
    minkowskiInner (fderiv ℝ (fun q ↦ x q + α q • (ν q + pointSphereComplexE)) p X)
        (fderiv ℝ (fun q ↦ x q + α q • (ν q + pointSphereComplexE)) p X) =
      minkowskiInner (fderiv ℝ x p X + α p • fderiv ℝ ν p X)
        (fderiv ℝ x p X + α p • fderiv ℝ ν p X) := by
  rw [fderiv_section_eq hf.1 hf.2.1 hf.2.2.1 hα hp X]
  exact minkowskiInner_section_vec_sq
    ((mem_euclideanSpaceSubmodule_iff_coord _).mp
      (fderiv_mem_euclideanSpace_of_mem_on_open hf.1 hf.2.1 hf.2.2.2.1 hp X))
    ((mem_euclideanSpaceSubmodule_iff_coord _).mp
      (fderiv_mem_euclideanSpace_of_mem_on_open hf.1 hf.2.2.1 hf.2.2.2.2.1 hp X))
    ((mem_euclideanSpaceSubmodule_iff_coord _).mp (hf.2.2.2.2.1 p hp))
    (hf.2.2.2.2.2.2 p hp X)
    (minkowskiInner_fderiv_unit_self hf.1 hf.2.2.1 hf.2.2.2.2.2.1 hp X)
    (hf.2.2.2.2.2.1 p hp)

/-- Expanded form of `minkowskiInner_fderiv_section_eq`. -/
theorem minkowskiInner_fderiv_section_expand {x ν : ℂ → Fin 4 → ℝ} {U : Set ℂ}
    (hf : IsFrontalE x ν U) {α : ℂ → ℝ} (hα : DifferentiableOn ℝ α U)
    {p : ℂ} (hp : p ∈ U) (X : ℂ) :
    minkowskiInner (fderiv ℝ (fun q ↦ x q + α q • (ν q + pointSphereComplexE)) p X)
        (fderiv ℝ (fun q ↦ x q + α q • (ν q + pointSphereComplexE)) p X) =
      minkowskiInner (fderiv ℝ x p X) (fderiv ℝ x p X) +
        2 * α p * minkowskiInner (fderiv ℝ x p X) (fderiv ℝ ν p X) +
        α p ^ 2 * minkowskiInner (fderiv ℝ ν p X) (fderiv ℝ ν p X) := by
  rw [minkowskiInner_fderiv_section_eq hf hα hp X]
  simp only [minkowskiInner_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Curvature sphere characterization: `|dℓ(X)|^2 = 0` iff `dx_p(X) + α(p) dν_p(X) = 0`. -/
theorem minkowskiInner_fderiv_section_eq_zero_iff {x ν : ℂ → Fin 4 → ℝ} {U : Set ℂ}
    (hf : IsFrontalE x ν U) {α : ℂ → ℝ} (hα : DifferentiableOn ℝ α U)
    {p : ℂ} (hp : p ∈ U) (X : ℂ) :
    minkowskiInner (fderiv ℝ (fun q ↦ x q + α q • (ν q + pointSphereComplexE)) p X)
        (fderiv ℝ (fun q ↦ x q + α q • (ν q + pointSphereComplexE)) p X) = 0 ↔
      fderiv ℝ x p X + α p • fderiv ℝ ν p X = 0 := by
  rw [minkowskiInner_fderiv_section_eq hf hα hp X]
  exact minkowskiInner_self_eq_zero_iff_of_mem_euclideanSpace
    (euclideanSpaceSubmodule.add_mem
      (fderiv_mem_euclideanSpace_of_mem_on_open hf.1 hf.2.1 hf.2.2.2.1 hp X)
      (euclideanSpaceSubmodule.smul_mem (α p)
        (fderiv_mem_euclideanSpace_of_mem_on_open hf.1 hf.2.2.1 hf.2.2.2.2.1 hp X)))

/-- Characterization of Euclidean frontals via the Laguerre contact condition. -/
theorem isLegendreContactE_contactLiftE_iff_isFrontalE {x ν : ℂ → Fin 4 → ℝ} {U : Set ℂ}
    (hx_mem : ∀ p ∈ U, x p ∈ euclideanSpaceSubmodule)
    (hν_mem : ∀ p ∈ U, ν p ∈ euclideanSpaceSubmodule)
    (hν_unit : ∀ p ∈ U, minkowskiInner (ν p) (ν p) = 1) :
    IsLegendreContactE (ContactLiftE x ν) U ↔ IsFrontalE x ν U := by
  constructor
  · rintro ⟨⟨hU, hL_null, x', g', hx'_diff, hg'_diff, hx'_mem, hg'_mem⟩, hcontact⟩
    have hx_eq : Set.EqOn x x' U := fun p hp ↦ by
      let Lp : AffineNullLine := ⟨ContactLiftE x ν p, hL_null p hp⟩
      have hx1 : x p ∈ Lp.1 := by
        change x p ∈ ContactLiftE x ν p
        rw [ContactLiftE_def]; exact AffineSubspace.self_mem_mk' _ _
      have h1 := basePointE_eq_of_mem (L := Lp) hx1 (hx_mem p hp)
      have h2 := basePointE_eq_of_mem (L := Lp) (hx'_mem p hp).1 (hx'_mem p hp).2
      exact h1.trans h2.symm
    have hg_eq : Set.EqOn (fun p ↦ ν p + pointSphereComplexE) g' U := fun p hp ↦ by
      let Lp : AffineNullLine := ⟨ContactLiftE x ν p, hL_null p hp⟩
      have hdir1 : ν p + pointSphereComplexE ∈ Lp.1.direction := by
        change _ ∈ (ContactLiftE x ν p).direction
        rw [ContactLiftE_def, AffineSubspace.direction_mk']; exact Submodule.subset_span rfl
      have hdir2 : g' p ∈ Lp.1.direction := (hg'_mem p hp).1
      have h1 := lightlikeGaussVecE_eq_of_mem (L := Lp) hdir1
        (isNormalizedEucPlaneDir_add_pointSphereComplexE (hν_mem p hp) (hν_unit p hp))
      have h2 := lightlikeGaussVecE_eq_of_mem (L := Lp) hdir2 (hg'_mem p hp).2
      exact h1.trans h2.symm
    have hx_diff : DifferentiableOn ℝ x U := hx'_diff.congr hx_eq
    have hν_diff : DifferentiableOn ℝ ν U :=
      (hg'_diff.sub (differentiableOn_const pointSphereComplexE)).congr fun p hp ↦
        eq_sub_of_add_eq (hg_eq hp)
    refine ⟨hU, hx_diff, hν_diff, hx_mem, hν_mem, hν_unit, fun p hp X ↦ ?_⟩
    have hdx_in := hcontact x (fun p ↦ ν p + pointSphereComplexE) hx_diff
      (fun _ _ ↦ by rw [ContactLiftE_def]; exact AffineSubspace.self_mem_mk' _ _)
      (hν_diff.add (differentiableOn_const pointSphereComplexE))
      (fun q hq ↦ by
        rw [ContactLiftE_def, AffineSubspace.direction_mk']
        exact ⟨Submodule.subset_span rfl, ne_zero_of_isNormalizedEucPlaneDir
          (isNormalizedEucPlaneDir_add_pointSphereComplexE (hν_mem q hq) (hν_unit q hq))⟩)
      p hp X
    have hdx0 : fderiv ℝ x p X 0 = 0 := (mem_euclideanSpaceSubmodule_iff_coord _).mp
      (fderiv_mem_euclideanSpace_of_mem_on_open hU hx_diff hx_mem hp X)
    rw [minkowskiInner_apply] at hdx_in ⊢
    simp only [Pi.add_apply, hdx0, neg_zero, zero_mul, zero_add, pointSphereComplexE_one,
      pointSphereComplexE_two, pointSphereComplexE_three, add_zero] at hdx_in ⊢
    exact hdx_in
  · intro hf
    have hU := hf.1; have hx_diff := hf.2.1; have hν_diff := hf.2.2.1
    refine ⟨⟨hU, fun p hp ↦ isAffineNullLine_contactLiftE (hν_mem p hp) (hν_unit p hp),
      x, fun p ↦ ν p + pointSphereComplexE, hx_diff,
      hν_diff.add (differentiableOn_const pointSphereComplexE),
      fun p hp ↦ ⟨AffineSubspace.self_mem_mk' _ _, hx_mem p hp⟩,
      fun p hp ↦ ⟨by rw [ContactLiftE_def, AffineSubspace.direction_mk']; exact
        Submodule.subset_span rfl,
        isNormalizedEucPlaneDir_add_pointSphereComplexE (hν_mem p hp) (hν_unit p hp)⟩⟩, ?_⟩
    intro ℓ g hℓ_diff hℓ_mem _ hg_mem p hp X
    have hα_diff : DifferentiableOn ℝ (fun q ↦ ℓ q 0) U := fun q hq ↦
      differentiableWithinAt_pi.mp (hℓ_diff q hq) 0
    have hℓ_ev : ℓ =ᶠ[nhds p] (fun q ↦ x q + ℓ q 0 • (ν q + pointSphereComplexE)) :=
      Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq ↦
        section_eq_add_coord_zero hx_mem hν_mem hℓ_mem hq
    have hgp : g p ∈ (ContactLiftE x ν p).direction := (hg_mem p hp).1
    rw [ContactLiftE_def, AffineSubspace.direction_mk', Submodule.mem_span_singleton] at hgp
    obtain ⟨t, ht⟩ := hgp
    rw [hℓ_ev.fderiv_eq, fderiv_section_eq hU hx_diff hν_diff hα_diff hp X, ← ht]
    exact minkowskiInner_section_vec_dir
      ((mem_euclideanSpaceSubmodule_iff_coord _).mp
        (fderiv_mem_euclideanSpace_of_mem_on_open hU hx_diff hx_mem hp X))
      ((mem_euclideanSpaceSubmodule_iff_coord _).mp
        (fderiv_mem_euclideanSpace_of_mem_on_open hU hν_diff hν_mem hp X))
      ((mem_euclideanSpaceSubmodule_iff_coord _).mp (hν_mem p hp))
      (hf.2.2.2.2.2.2 p hp X)
      (minkowskiInner_fderiv_unit_self hU hν_diff hν_unit hp X)
      (hν_unit p hp)

/-- Characterization of Euclidean fronts via the Laguerre Legendre immersion condition. -/
theorem isLegendreImmersionE_contactLiftE_iff_isFrontE {x ν : ℂ → Fin 4 → ℝ} {U : Set ℂ}
    (hx_mem : ∀ p ∈ U, x p ∈ euclideanSpaceSubmodule)
    (hν_mem : ∀ p ∈ U, ν p ∈ euclideanSpaceSubmodule)
    (hν_unit : ∀ p ∈ U, minkowskiInner (ν p) (ν p) = 1) :
    IsLegendreImmersionE (ContactLiftE x ν) U ↔ IsFrontE x ν U := by
  constructor
  · rintro ⟨hleg, himm⟩
    have hf := (isLegendreContactE_contactLiftE_iff_isFrontalE hx_mem hν_mem hν_unit).mp hleg
    refine ⟨hf, fun p hp X hdx hdv ↦ himm p hp X fun ℓ hℓ_diff hℓ_mem ↦ ?_⟩
    have hα_diff : DifferentiableOn ℝ (fun q ↦ ℓ q 0) U := fun q hq ↦
      differentiableWithinAt_pi.mp (hℓ_diff q hq) 0
    have hℓ_ev : ℓ =ᶠ[nhds p] (fun q ↦ x q + ℓ q 0 • (ν q + pointSphereComplexE)) :=
      Filter.eventually_of_mem (hf.1.mem_nhds hp) fun q hq ↦
        section_eq_add_coord_zero hx_mem hν_mem hℓ_mem hq
    rw [hℓ_ev.fderiv_eq, minkowskiInner_fderiv_section_eq hf hα_diff hp X, hdx, hdv, smul_zero,
      add_zero, minkowskiInner_apply]; simp
  · rintro ⟨hf, himm⟩
    refine ⟨(isLegendreContactE_contactLiftE_iff_isFrontalE hx_mem hν_mem hν_unit).mpr hf,
      fun p hp X hnull ↦ ?_⟩
    have hdx_zero : fderiv ℝ x p X = 0 :=
      eq_zero_of_mem_euclideanSpace_of_minkowskiInner_self_eq_zero
        (fderiv_mem_euclideanSpace_of_mem_on_open hf.1 hf.2.1 hx_mem hp X)
        (hnull x hf.2.1 (fun _ _ ↦ AffineSubspace.self_mem_mk' _ _))
    have h1_diff : DifferentiableOn ℝ (fun q ↦ x q + (1 : ℝ) • (ν q + pointSphereComplexE)) U :=
      hf.2.1.add ((differentiableOn_const (1 : ℝ)).smul
        (hf.2.2.1.add (differentiableOn_const pointSphereComplexE)))
    have h1_mem : ∀ q ∈ U, x q + (1 : ℝ) • (ν q + pointSphereComplexE) ∈ ContactLiftE x ν q :=
      fun q _ ↦ by
        rw [ContactLiftE_def, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left, one_smul]
        exact Submodule.subset_span rfl
    have h1_null := hnull _ h1_diff h1_mem
    rw [minkowskiInner_fderiv_section_eq hf (differentiableOn_const (1 : ℝ)) hp X, hdx_zero,
      zero_add, one_smul] at h1_null
    have hdν_zero : fderiv ℝ ν p X = 0 :=
      eq_zero_of_mem_euclideanSpace_of_minkowskiInner_self_eq_zero
        (fderiv_mem_euclideanSpace_of_mem_on_open hf.1 hf.2.2.1 hν_mem hp X) h1_null
    exact himm p hp X hdx_zero hdν_zero

/-- Intrinsic recovery equivalence for an arbitrary map `L : ℂ → AffineNullLine`. -/
theorem isLegendreContactE_iff_isFrontalE_recovered (L : ℂ → AffineNullLine) (U : Set ℂ) :
    IsLegendreContactE (fun p ↦ (L p).1) U ↔
      IsFrontalE (fun p ↦ basePointE (L p)) (fun p ↦ unitNormalOfLineE (L p)) U := by
  have hL_eq : (fun p ↦ (L p).1) =
      ContactLiftE (fun p ↦ basePointE (L p)) (fun p ↦ unitNormalOfLineE (L p)) := by
    funext p
    rw [affineNullLine_eq_mk'_basePointE_lightlikeGaussVecE (L p),
      lightlikeGaussVecE_eq_unitNormalOfLineE_add (L p), ContactLiftE_def]
  rw [hL_eq]
  exact isLegendreContactE_contactLiftE_iff_isFrontalE
    (fun p _ ↦ basePointE_mem_euclideanSpace (L p))
    (fun p _ ↦ unitNormalOfLineE_mem_euclideanSpace (L p))
    (fun p _ ↦ minkowskiInner_unitNormalOfLineE_self (L p))

/-- Intrinsic front equivalence for an arbitrary map `L : ℂ → AffineNullLine`. -/
theorem isLegendreImmersionE_iff_isFrontE_recovered (L : ℂ → AffineNullLine) (U : Set ℂ) :
    IsLegendreImmersionE (fun p ↦ (L p).1) U ↔
      IsFrontE (fun p ↦ basePointE (L p)) (fun p ↦ unitNormalOfLineE (L p)) U := by
  have hL_eq : (fun p ↦ (L p).1) =
      ContactLiftE (fun p ↦ basePointE (L p)) (fun p ↦ unitNormalOfLineE (L p)) := by
    funext p
    rw [affineNullLine_eq_mk'_basePointE_lightlikeGaussVecE (L p),
      lightlikeGaussVecE_eq_unitNormalOfLineE_add (L p), ContactLiftE_def]
  rw [hL_eq]
  exact isLegendreImmersionE_contactLiftE_iff_isFrontE
    (fun p _ ↦ basePointE_mem_euclideanSpace (L p))
    (fun p _ ↦ unitNormalOfLineE_mem_euclideanSpace (L p))
    (fun p _ ↦ minkowskiInner_unitNormalOfLineE_self (L p))

end SurfacesAndLegendre

/-! ### 5. Origin-Fixing Isometries of `E^3` in `O(3, 1)` -/

section OriginIsometries

/-- The Lorentz orthogonal group `O(3, 1)` of `L^4`. -/
abbrev O31 : Type := PseudoEuclidean.minkowskiBilin.isometryGroup

/-- Subgroup of `O(3, 1)` consisting of linear Lorentz isometries fixing `p_E`. -/
def originIsometriesE : Subgroup O31 where
  carrier := {A : O31 | (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) pointSphereComplexE =
    pointSphereComplexE}
  one_mem' := rfl
  mul_mem' {A B} hA hB := by
    change (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ))
      ((B : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) pointSphereComplexE) = pointSphereComplexE
    rw [hB, hA]
  inv_mem' {A} hA := by
    change (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)).symm pointSphereComplexE = pointSphereComplexE
    exact (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)).symm_apply_eq.mpr hA.symm

@[simp] lemma mem_originIsometriesE_iff (A : O31) :
    A ∈ originIsometriesE ↔
      (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) pointSphereComplexE = pointSphereComplexE := by rfl

/-- Any `A ∈ O(3, 1)` preserves `minkowskiInner`. -/
theorem isometryGroup_preserve_minkowskiInner (A : O31) (x y : Fin 4 → ℝ) :
    minkowskiInner ((A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) x)
      ((A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) y) = minkowskiInner x y :=
  (LinearMap.BilinForm.mem_isometryGroup_iff.mp A.2) x y

/-- Origin-fixing isometries preserve `euclideanSpaceSubmodule` (`E^3`). -/
theorem originIsometriesE_mem_euclideanSpace_iff {A : O31} (hA : A ∈ originIsometriesE)
    (x : Fin 4 → ℝ) :
    (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) x ∈ euclideanSpaceSubmodule ↔
      x ∈ euclideanSpaceSubmodule := by
  have hfix := (mem_originIsometriesE_iff A).mp hA
  rw [mem_euclideanSpaceSubmodule_iff, mem_euclideanSpaceSubmodule_iff]
  calc minkowskiInner ((A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) x) pointSphereComplexE = 0
      ↔ minkowskiInner ((A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) x)
          ((A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) pointSphereComplexE) = 0 := by rw [hfix]
    _ ↔ minkowskiInner x pointSphereComplexE = 0 := by
      rw [isometryGroup_preserve_minkowskiInner]

/-- Origin-fixing isometries commute with `orthoProjE`. -/
theorem originIsometriesE_comm_orthoProjE {A : O31} (hA : A ∈ originIsometriesE) (x : Fin 4 → ℝ) :
    (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) (orthoProjE x) =
      orthoProjE ((A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) x) := by
  have hfix := (mem_originIsometriesE_iff A).mp hA
  rw [orthoProjE_apply, orthoProjE_apply, map_add, map_smul, hfix]
  conv_rhs => rw [← hfix]
  rw [isometryGroup_preserve_minkowskiInner, hfix]

/-- Origin-fixing isometries map `orientedSphereE s` to `orientedSphereE (A s)`. -/
theorem originIsometriesE_map_orientedSphereE {A : O31} (hA : A ∈ originIsometriesE)
    (s : Fin 4 → ℝ) :
    (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) '' orientedSphereE s =
      orientedSphereE ((A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) s) := by
  let f : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) := A
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_orientedSphereE_iff] at hx ⊢
    refine ⟨?_, (originIsometriesE_mem_euclideanSpace_iff hA x).mpr hx.2⟩
    rw [← map_sub, isometryGroup_preserve_minkowskiInner]; exact hx.1
  · intro hy
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    rw [mem_orientedSphereE_iff] at hy ⊢
    refine ⟨?_, (originIsometriesE_mem_euclideanSpace_iff hA (f.symm y)).mp
      (by simpa [f] using hy.2)⟩
    have hdiff := isometryGroup_preserve_minkowskiInner A (f.symm y - s) (f.symm y - s)
    rw [← hdiff, map_sub, f.apply_symm_apply]; exact hy.1

/-- Origin-fixing isometries preserve normalized Euclidean plane directions. -/
theorem originIsometriesE_preserve_isNormalizedEucPlaneDir {A : O31} (hA : A ∈ originIsometriesE)
    (g : Fin 4 → ℝ) :
    IsNormalizedEucPlaneDir ((A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) g) ↔
      IsNormalizedEucPlaneDir g := by
  have hfix := (mem_originIsometriesE_iff A).mp hA
  rw [isNormalizedEucPlaneDir_def, isNormalizedEucPlaneDir_def]
  conv_lhs => rw [← hfix]
  rw [isometryGroup_preserve_minkowskiInner, isometryGroup_preserve_minkowskiInner]

/-- Origin-fixing isometries map `orientedPlaneE g q` to `orientedPlaneE (A g) q`. -/
theorem originIsometriesE_map_orientedPlaneE {A : O31} (hA : A ∈ originIsometriesE)
    (g : Fin 4 → ℝ) (q : ℝ) :
    (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) '' orientedPlaneE g q =
      orientedPlaneE ((A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) g) q := by
  let f : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) := A
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_orientedPlaneE_iff] at hx ⊢
    exact ⟨by rw [isometryGroup_preserve_minkowskiInner]; exact hx.1,
      (originIsometriesE_mem_euclideanSpace_iff hA x).mpr hx.2⟩
  · intro hy
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    rw [mem_orientedPlaneE_iff] at hy ⊢
    refine ⟨?_, (originIsometriesE_mem_euclideanSpace_iff hA (f.symm y)).mp
      (by simpa [f] using hy.2)⟩
    have hin := isometryGroup_preserve_minkowskiInner A (f.symm y) g
    rw [← hin, f.apply_symm_apply]; exact hy.1

/-- `O(3, 1)` isometries preserve `IsAffineNullLine`. -/
theorem isometryGroup_map_isAffineNullLine (A : O31) {L : AffineSubspace ℝ (Fin 4 → ℝ)}
    (hL : IsAffineNullLine L) :
    IsAffineNullLine (L.map (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)).toLinearMap.toAffineMap) := by
  rcases hL with ⟨p, v, hv_ne, hv_null, rfl⟩
  let f : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) := A
  refine ⟨f p, f v, fun h0 ↦ hv_ne (f.injective (by simpa using h0)),
    (isometryGroup_preserve_minkowskiInner A v v).trans hv_null, ?_⟩
  ext y
  simp only [AffineSubspace.mem_map, LinearMap.coe_toAffineMap, AffineSubspace.mem_mk',
    vsub_eq_sub, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨z, ⟨t, hzt⟩, rfl⟩
    exact ⟨t, by change t • f v = f z - f p; rw [← map_sub, ← hzt, map_smul]⟩
  · rintro ⟨t, hyt⟩
    exact ⟨p + t • v, ⟨t, by simp⟩,
      by change f (p + t • v) = y; rw [eq_add_of_sub_eq' hyt.symm, map_add, map_smul]⟩

end OriginIsometries

/-! ### 6. Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete oriented-contact witness: unit sphere at origin, tangent plane at `(0, 1, 0, 0)`,
and non-identity origin-fixing isometry in `O(3, 1)`. -/
theorem exists_euclideanLaguerre_contact_and_isometry_witness :
    ∃ (s g x : Fin 4 → ℝ) (q : ℝ) (A : O31),
      s ∉ euclideanSpaceSubmodule ∧ IsNormalizedEucPlaneDir g ∧
      s ∈ isotropicHyperplane g q ∧ x ∈ orientedSphereE s ∩ orientedPlaneE g q ∧
      A ∈ originIsometriesE ∧ A ≠ 1 := by
  let f : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun v ↦ ![v 0, -v 1, v 2, v 3]
      invFun := fun v ↦ ![v 0, -v 1, v 2, v 3]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
  have hf_iso : f ∈ minkowskiBilin.isometryGroup := by
    rw [LinearMap.BilinForm.mem_isometryGroup_iff]
    intro u v
    rw [minkowskiBilin_def, signedBilinForm_apply, signedBilinForm_apply, Fin.sum_univ_four,
      Fin.sum_univ_four]
    simp only [minkowski13Sign_zero, minkowski13Sign_one, minkowski13Sign_two,
      minkowski13Sign_three]
    have hf0 (w : Fin 4 → ℝ) : f w 0 = w 0 := rfl
    have hf1 (w : Fin 4 → ℝ) : f w 1 = -w 1 := rfl
    have hf2 (w : Fin 4 → ℝ) : f w 2 = w 2 := rfl
    have hf3 (w : Fin 4 → ℝ) : f w 3 = w 3 := rfl
    simp only [hf0, hf1, hf2, hf3]; ring
  let g0 : Fin 4 → ℝ := ![1, -1, 0, 0]
  let x0 : Fin 4 → ℝ := ![0, 1, 0, 0]
  have hg00 : g0 0 = 1 := rfl; have hg01 : g0 1 = -1 := rfl
  have hg02 : g0 2 = 0 := rfl; have hg03 : g0 3 = 0 := rfl
  have hx00 : x0 0 = 0 := rfl; have hx01 : x0 1 = 1 := rfl
  have hx02 : x0 2 = 0 := rfl; have hx03 : x0 3 = 0 := rfl
  refine ⟨pointSphereComplexE, g0, x0, -1, ⟨f, hf_iso⟩, by simp, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [isNormalizedEucPlaneDir_iff_coords, hg00, hg01, hg02, hg03]; norm_num
  · rw [mem_isotropicHyperplane_iff, minkowskiInner_apply, hg00, hg01, hg02, hg03]; simp
  · rw [mem_orientedSphereE_iff_coords, hx00, hx01, hx02, hx03]; norm_num
  · rw [mem_orientedPlaneE_iff_coords, hx00, hx01, hx02, hx03, hg01, hg02, hg03]; norm_num
  · rw [mem_originIsometriesE_iff]; ext i; fin_cases i <;> simp [f]
  · intro h1
    have hval := congrArg (fun B : O31 ↦
      (B : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) ![0, 1, 0, 0] 1) h1
    simp [f] at hval; norm_num at hval

/-- Standard spherical parametrization `(u, v) ↦ (0, cos u cos v, sin u cos v, sin v)` of the
unit sphere in `E^3` (`z = u + i v`). -/
noncomputable def unitSphereParam (z : ℂ) : Fin 4 → ℝ :=
  ![0, Real.cos z.re * Real.cos z.im, Real.sin z.re * Real.cos z.im, Real.sin z.im]

@[simp] lemma unitSphereParam_zero (z : ℂ) : unitSphereParam z 0 = 0 := by rfl
@[simp] lemma unitSphereParam_one (z : ℂ) :
    unitSphereParam z 1 = Real.cos z.re * Real.cos z.im := by rfl
@[simp] lemma unitSphereParam_two (z : ℂ) :
    unitSphereParam z 2 = Real.sin z.re * Real.cos z.im := by rfl
@[simp] lemma unitSphereParam_three (z : ℂ) : unitSphereParam z 3 = Real.sin z.im := by rfl

/-- Non-vacuity witness: `unitSphereParam` on the open strip `(-π/2, π/2)` is a genuine
non-degenerate `IsFrontE`, induces an `IsLegendreImmersionE`, and every tangent vector is a
principal direction for the constant curvature sphere of radius `-1`. -/
theorem unitSphereParam_isFrontE_and_legendreImmersion :
    let U : Set ℂ := {z : ℂ | -(Real.pi / 2) < z.im ∧ z.im < Real.pi / 2}
    IsFrontE unitSphereParam unitSphereParam U ∧
      IsLegendreImmersionE (ContactLiftE unitSphereParam unitSphereParam) U ∧
      ∀ p ∈ U, ∀ X : ℂ,
        minkowskiInner
          (fderiv ℝ (fun q ↦ unitSphereParam q + (-1 : ℝ) •
            (unitSphereParam q + pointSphereComplexE)) p X)
          (fderiv ℝ (fun q ↦ unitSphereParam q + (-1 : ℝ) •
            (unitSphereParam q + pointSphereComplexE)) p X) = 0 := by
  intro U
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hderiv : ∀ p : ℂ, ∃ D : ℂ →L[ℝ] (Fin 4 → ℝ),
      HasFDerivAt unitSphereParam D p ∧ ∀ X : ℂ,
        (D X) 1 = (-Real.sin p.re * X.re) * Real.cos p.im +
          Real.cos p.re * (-Real.sin p.im * X.im) ∧
        (D X) 2 = (Real.cos p.re * X.re) * Real.cos p.im +
          Real.sin p.re * (-Real.sin p.im * X.im) ∧
        (D X) 3 = Real.cos p.im * X.im := fun p ↦ by
    have hc1 := (Real.hasDerivAt_cos p.re).comp_hasFDerivAt p Complex.reCLM.hasFDerivAt
    have hs1 := (Real.hasDerivAt_sin p.re).comp_hasFDerivAt p Complex.reCLM.hasFDerivAt
    have hc2 := (Real.hasDerivAt_cos p.im).comp_hasFDerivAt p Complex.imCLM.hasFDerivAt
    have hs2 := (Real.hasDerivAt_sin p.im).comp_hasFDerivAt p Complex.imCLM.hasFDerivAt
    let D1 := Real.cos p.re • (-Real.sin p.im • Complex.imCLM) +
      Real.cos p.im • (-Real.sin p.re • Complex.reCLM)
    let D2 := Real.sin p.re • (-Real.sin p.im • Complex.imCLM) +
      Real.cos p.im • (Real.cos p.re • Complex.reCLM)
    let D3 := Real.cos p.im • Complex.imCLM
    have h1 : (![0, D1, D2, D3] : Fin 4 → (ℂ →L[ℝ] ℝ)) 1 = D1 := rfl
    have h2 : (![0, D1, D2, D3] : Fin 4 → (ℂ →L[ℝ] ℝ)) 2 = D2 := rfl
    have h3 : (![0, D1, D2, D3] : Fin 4 → (ℂ →L[ℝ] ℝ)) 3 = D3 := rfl
    refine ⟨ContinuousLinearMap.pi ![0, D1, D2, D3], ?_, fun X ↦ ?_⟩
    · rw [hasFDerivAt_pi]
      intro i; fin_cases i
      · exact hasFDerivAt_const (0 : ℝ) p
      · exact hc1.mul hc2
      · exact hs1.mul hc2
      · exact hs2
    · simp only [ContinuousLinearMap.pi_apply, h1, h2, h3, D1, D2, D3, add_apply, smul_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
      exact ⟨by ring, by ring, trivial⟩
  have hdiff : DifferentiableOn ℝ unitSphereParam U := fun p _ ↦
    let ⟨_, hD, _⟩ := hderiv p; hD.differentiableAt.differentiableWithinAt
  have hmem : ∀ p ∈ U, unitSphereParam p ∈ euclideanSpaceSubmodule := fun _ _ ↦ by
    rw [mem_euclideanSpaceSubmodule_iff_coord]; simp
  have hunit : ∀ p ∈ U, minkowskiInner (unitSphereParam p) (unitSphereParam p) = 1 :=
    fun p _ ↦ by
      rw [minkowskiInner_apply]
      simp only [unitSphereParam_zero, unitSphereParam_one, unitSphereParam_two,
        unitSphereParam_three]
      linear_combination (Real.cos p.im) ^ 2 * Real.cos_sq_add_sin_sq p.re +
        Real.cos_sq_add_sin_sq p.im
  have hfrontal : IsFrontalE unitSphereParam unitSphereParam U :=
    ⟨hU_open, hdiff, hdiff, hmem, hmem, hunit, fun p hp X ↦
      minkowskiInner_fderiv_unit_self hU_open hdiff hunit hp X⟩
  have hfront : IsFrontE unitSphereParam unitSphereParam U := by
    refine ⟨hfrontal, fun p hp X hdx _ ↦ ?_⟩
    obtain ⟨D, hD, hD_apply⟩ := hderiv p
    rw [hD.fderiv] at hdx
    obtain ⟨h1, h2, h3⟩ := hD_apply X
    rw [hdx, Pi.zero_apply] at h1 h2 h3
    have hcos_pos : 0 < Real.cos p.im := Real.cos_pos_of_mem_Ioo hp
    have him0 : X.im = 0 := (mul_eq_zero.mp h3.symm).resolve_left hcos_pos.ne'
    simp only [him0, mul_zero, add_zero] at h1 h2
    have hsum : (X.re * Real.cos p.im) ^ 2 =
        (Real.cos p.re * X.re * Real.cos p.im) ^ 2 +
          (-Real.sin p.re * X.re * Real.cos p.im) ^ 2 := by
      linear_combination -(X.re * Real.cos p.im) ^ 2 * Real.cos_sq_add_sin_sq p.re
    rw [← h1, ← h2] at hsum; norm_num at hsum
    exact Complex.ext (hsum.resolve_right hcos_pos.ne') him0
  refine ⟨hfront,
    (isLegendreImmersionE_contactLiftE_iff_isFrontE hmem hmem hunit).mpr hfront, fun p hp X ↦ ?_⟩
  rw [minkowskiInner_fderiv_section_eq hfrontal (differentiableOn_const (-1 : ℝ)) hp X]; simp

end Witnesses

end

end Papers.arxiv_2303_13677
