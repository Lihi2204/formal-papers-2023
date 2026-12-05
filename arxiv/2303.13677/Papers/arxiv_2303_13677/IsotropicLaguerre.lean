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
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Papers.arxiv_2303_13677.EuclideanLaguerre
public import TauCeti.LinearAlgebra.BilinearForm.Isometry

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Laguerre Geometry of Isotropic 3-Space in Minkowski 4-Space

This module formalizes the Laguerre geometric description of isotropic 3-space `I^3` inside
4-dimensional Minkowski spacetime `L^4 = (Fin 4 → ℝ)` equipped with `PseudoEuclidean.minkowskiInner`
and `PseudoEuclidean.minkowskiBilin`.

## Main declarations

- **Minkowski decomposition & `I^3`**: `pointSphereComplexI`, `complementaryNullI`,
  `isotropicSpaceSubmodule`, `projI`, `eq_projI_add`, `projI_decomposition_unique`,
  `isotropicVec`, `coordChartI`, `isotropicMetric`.
- **Isotropic spheres & cylinder limit**: `orientedSphereI`, `mem_orientedSphereI_iff_coords`,
  `mem_orientedSphereI_center_radius_iff`, `lightConeParamI`, `orientedSphereI_eq_image`,
  `mem_unitIsotropicSphere_origin_iff`, `mem_orientedSphereI_zero_radius_iff`, `cylinderI`,
  `tendsto_orientedSphereI_cylinder_limit`.
- **Isotropic planes**: `orientedPlaneI`, `mem_orientedPlaneI_iff_coords`,
  `IsNormalizedIsoPlaneDir`, `isNormalizedIsoPlaneDir_iff_coords`,
  `mem_orientedPlaneI_norm_iff_coords`, `orientedPlaneI_of_null_mem_isotropicSpace`,
  `mem_orientedPlaneI_vertical_iff`.
- **Contact elements, normals & Legendre maps**: `IsNonDegenerateContactI`, `basePointI`,
  `lightlikeGaussVecI`, `unitNormalOfLineI`, `recoverLightlikeGaussI`, `normalLineI`,
  `normalLineI_inter_unitSphereI`, `unitNormalOfSpacelikePlane`, `ContactLiftI`,
  `IsDifferentiableContactMapI`, `IsLegendreContactI`, `IsSpacelikeImmersionI`,
  `minkowskiInner_fderiv_eq_zero_of_isLegendreContactI`.
- **Origin-fixing isometries in `SO(3, 1)`**: `SO31`, `originIsometriesI`, `nullShearIso`,
  `exists_originIsometriesI_map_orientedPlaneI_eq`.

## Source correspondence

- `spinorI3.tex` (`\label{subsect:twotwo}`, `arXiv:2303.13677`):
  - Decomposition `\mathbb{L}^4 = \mathbb{I}^3 \oplus \langle \tilde{\mathfrak{p}} \rangle`:
    `pointSphereComplexI`, `complementaryNullI`, `isotropicSpaceSubmodule`, `projI`, `coordChartI`,
    `isotropicMetric`.
  - Oriented spheres: `orientedSphereI`,
    `mem_orientedSphereI_center_radius_iff`, `lightConeParamI`, `cylinderI`,
    `tendsto_orientedSphereI_cylinder_limit`.
  - Oriented planes: `orientedPlaneI`,
    `IsNormalizedIsoPlaneDir`, `mem_orientedPlaneI_norm_iff_coords`.
  - Contact elements and normals:
    `IsNonDegenerateContactI`, `basePointI`, `lightlikeGaussVecI`, `normalLineI`,
    `unitNormalOfLineI`, `unitNormalOfSpacelikePlane`.
  - Surfaces and lightlike Gauss map: `ContactLiftI`,
    `IsLegendreContactI`, `IsSpacelikeImmersionI`,
    `minkowskiInner_fderiv_eq_zero_of_isLegendreContactI`.
  - Origin-fixing isometries: `SO31`, `originIsometriesI`,
    `exists_originIsometriesI_map_orientedPlaneI_eq`.
-/

namespace Papers.arxiv_2303_13677

public section

open PseudoEuclidean

/-! ### 1. Null Point Sphere Complex, Isotropic 3-Space, and Projection `π_I` -/

section IsotropicAmbient

/-- Normalized null point sphere complex `p = (1, 0, 0, 1)^t` for isotropic 3-space `I^3`. -/
def pointSphereComplexI : Fin 4 → ℝ := ![1, 0, 0, 1]

lemma pointSphereComplexI_def : pointSphereComplexI = ![1, 0, 0, 1] := by rfl

@[simp] lemma pointSphereComplexI_zero : pointSphereComplexI 0 = 1 := by rfl
@[simp] lemma pointSphereComplexI_one : pointSphereComplexI 1 = 0 := by rfl
@[simp] lemma pointSphereComplexI_two : pointSphereComplexI 2 = 0 := by rfl
@[simp] lemma pointSphereComplexI_three : pointSphereComplexI 3 = 1 := by rfl

/-- Complementary null vector `p̃ = (-1/2, 0, 0, 1/2)^t` with `⟨p, p̃⟩ = 1`. -/
noncomputable def complementaryNullI : Fin 4 → ℝ := ![-(1 / 2 : ℝ), 0, 0, 1 / 2]

lemma complementaryNullI_def :
    complementaryNullI = ![-(1 / 2 : ℝ), 0, 0, 1 / 2] := by rfl

@[simp] lemma complementaryNullI_zero : complementaryNullI 0 = -(1 / 2 : ℝ) := by rfl
@[simp] lemma complementaryNullI_one : complementaryNullI 1 = 0 := by rfl
@[simp] lemma complementaryNullI_two : complementaryNullI 2 = 0 := by rfl
@[simp] lemma complementaryNullI_three : complementaryNullI 3 = 1 / 2 := by rfl

/-- `pointSphereComplexI` is null: `⟨p, p⟩ = 0`. -/
theorem minkowskiInner_pointSphereComplexI_self :
    minkowskiInner pointSphereComplexI pointSphereComplexI = 0 := by
  rw [minkowskiInner_apply]; norm_num

/-- `complementaryNullI` is null: `⟨p̃, p̃⟩ = 0`. -/
theorem minkowskiInner_complementaryNullI_self :
    minkowskiInner complementaryNullI complementaryNullI = 0 := by
  rw [minkowskiInner_apply]; norm_num

/-- Pairing between `p` and `p̃`: `⟨p, p̃⟩ = 1`. -/
theorem minkowskiInner_pointSphereComplexI_complementaryNullI :
    minkowskiInner pointSphereComplexI complementaryNullI = 1 := by
  rw [minkowskiInner_apply]; norm_num

/-- Symmetric pairing between `p̃` and `p`: `⟨p̃, p⟩ = 1`. -/
theorem minkowskiInner_complementaryNullI_pointSphereComplexI :
    minkowskiInner complementaryNullI pointSphereComplexI = 1 := by
  rw [minkowskiInner_comm, minkowskiInner_pointSphereComplexI_complementaryNullI]

lemma minkowskiInner_pointSphereComplexI_left (x : Fin 4 → ℝ) :
    minkowskiInner pointSphereComplexI x = x 3 - x 0 := by
  rw [minkowskiInner_apply]; simp; ring

lemma minkowskiInner_pointSphereComplexI_right (x : Fin 4 → ℝ) :
    minkowskiInner x pointSphereComplexI = x 3 - x 0 := by
  rw [minkowskiInner_comm, minkowskiInner_pointSphereComplexI_left]

lemma minkowskiInner_complementaryNullI_left (x : Fin 4 → ℝ) :
    minkowskiInner complementaryNullI x = (x 0 + x 3) / 2 := by
  rw [minkowskiInner_apply]; simp; ring

lemma minkowskiInner_complementaryNullI_right (x : Fin 4 → ℝ) :
    minkowskiInner x complementaryNullI = (x 0 + x 3) / 2 := by
  rw [minkowskiInner_comm, minkowskiInner_complementaryNullI_left]

/-- Isotropic 3-space `I^3 = ⟨p⟩^⊥` inside Minkowski 4-space. -/
def isotropicSpaceSubmodule : Submodule ℝ (Fin 4 → ℝ) where
  carrier := {x | minkowskiInner x pointSphereComplexI = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, minkowskiInner_pointSphereComplexI_right, Pi.add_apply] at hx hy ⊢
    linarith
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, minkowskiInner_pointSphereComplexI_right, Pi.smul_apply,
      smul_eq_mul] at hx ⊢
    have h0 : x 3 = x 0 := by linarith
    simp [h0]

lemma mem_isotropicSpaceSubmodule_iff (x : Fin 4 → ℝ) :
    x ∈ isotropicSpaceSubmodule ↔ minkowskiInner x pointSphereComplexI = 0 := by rfl

@[simp] lemma mem_isotropicSpaceSubmodule_iff_coord (x : Fin 4 → ℝ) :
    x ∈ isotropicSpaceSubmodule ↔ x 0 = x 3 := by
  rw [mem_isotropicSpaceSubmodule_iff, minkowskiInner_pointSphereComplexI_right]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem pointSphereComplexI_mem_isotropicSpace :
    pointSphereComplexI ∈ isotropicSpaceSubmodule := by
  rw [mem_isotropicSpaceSubmodule_iff, minkowskiInner_pointSphereComplexI_self]

theorem complementaryNullI_notMem_isotropicSpace :
    complementaryNullI ∉ isotropicSpaceSubmodule := by
  rw [mem_isotropicSpaceSubmodule_iff, minkowskiInner_complementaryNullI_pointSphereComplexI]
  norm_num

/-- On `I^3`, pairing with `p̃` extracts the vertical `l`-coordinate `x 0`. -/
theorem minkowskiInner_complementaryNullI_of_mem_isotropicSpace {x : Fin 4 → ℝ}
    (hx : x ∈ isotropicSpaceSubmodule) :
    minkowskiInner x complementaryNullI = x 0 := by
  rw [minkowskiInner_complementaryNullI_right, (mem_isotropicSpaceSubmodule_iff_coord x).mp hx]
  ring

/-- Projection `π_I : L^4 → L^4` onto `I^3` along `p̃`: `π_I(x) = x - ⟨x, p⟩ p̃`. -/
noncomputable def projI : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := x - (minkowskiInner x pointSphereComplexI) • complementaryNullI
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

lemma projI_apply (x : Fin 4 → ℝ) :
    projI x = x - (minkowskiInner x pointSphereComplexI) • complementaryNullI := by rfl

/-- Coordinate form `π_I(x) = ![(x 0 + x 3)/2, x 1, x 2, (x 0 + x 3)/2]`. -/
lemma projI_coord (x : Fin 4 → ℝ) :
    projI x = ![(x 0 + x 3) / 2, x 1, x 2, (x 0 + x 3) / 2] := by
  ext i; fin_cases i <;> simp [projI_apply] <;> ring

@[simp] lemma projI_zero_coord (x : Fin 4 → ℝ) :
    projI x 0 = (x 0 + x 3) / 2 := by simp [projI_coord]
@[simp] lemma projI_one_coord (x : Fin 4 → ℝ) : projI x 1 = x 1 := by simp [projI_coord]
@[simp] lemma projI_two_coord (x : Fin 4 → ℝ) : projI x 2 = x 2 := by simp [projI_coord]
@[simp] lemma projI_three_coord (x : Fin 4 → ℝ) :
    projI x 3 = (x 0 + x 3) / 2 := by simp [projI_coord]

theorem projI_mem (x : Fin 4 → ℝ) : projI x ∈ isotropicSpaceSubmodule := by
  rw [mem_isotropicSpaceSubmodule_iff_coord, projI_zero_coord, projI_three_coord]

/-- Direct-sum decomposition `x = π_I(x) + ⟨x, p⟩ p̃`. -/
theorem eq_projI_add (x : Fin 4 → ℝ) :
    x = projI x + (minkowskiInner x pointSphereComplexI) • complementaryNullI := by
  rw [projI_apply, sub_add_cancel]

@[simp] theorem projI_eq_self_iff (x : Fin 4 → ℝ) :
    projI x = x ↔ x ∈ isotropicSpaceSubmodule := by
  constructor
  · intro h; rw [← h]; exact projI_mem x
  · intro hx; rw [projI_apply, (mem_isotropicSpaceSubmodule_iff x).mp hx, zero_smul, sub_zero]

@[simp] theorem projI_complementaryNullI : projI complementaryNullI = 0 := by
  rw [projI_apply, minkowskiInner_complementaryNullI_pointSphereComplexI, one_smul, sub_self]

@[simp] theorem projI_idem (x : Fin 4 → ℝ) : projI (projI x) = projI x :=
  (projI_eq_self_iff (projI x)).mpr (projI_mem x)

/-- Uniqueness of the direct-sum decomposition `x = x_I + α p̃` with `x_I ∈ I^3`. -/
theorem projI_decomposition_unique {x xI : Fin 4 → ℝ} {α : ℝ}
    (hxI : xI ∈ isotropicSpaceSubmodule) (hx : x = xI + α • complementaryNullI) :
    xI = projI x ∧ α = minkowskiInner x pointSphereComplexI := by
  have h1 : projI x = xI := by
    rw [hx, map_add, map_smul, (projI_eq_self_iff xI).mpr hxI, projI_complementaryNullI,
      smul_zero, add_zero]
  refine ⟨h1.symm, ?_⟩
  have h0 := congrFun hx 0
  have h3 := congrFun hx 3
  have hxI03 := (mem_isotropicSpaceSubmodule_iff_coord xI).mp hxI
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, complementaryNullI_zero,
    complementaryNullI_three] at h0 h3
  rw [minkowskiInner_pointSphereComplexI_right]; linarith

/-- Linear embedding `(Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)` sending `(l, x, y)` to `(l, x, y, l)^t`. -/
def isotropicVec : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := ![v 0, v 1, v 2, v 0]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

lemma isotropicVec_def (v : Fin 3 → ℝ) : isotropicVec v = ![v 0, v 1, v 2, v 0] := by rfl

@[simp] lemma isotropicVec_zero (v : Fin 3 → ℝ) : isotropicVec v 0 = v 0 := by rfl
@[simp] lemma isotropicVec_one (v : Fin 3 → ℝ) : isotropicVec v 1 = v 1 := by rfl
@[simp] lemma isotropicVec_two (v : Fin 3 → ℝ) : isotropicVec v 2 = v 2 := by rfl
@[simp] lemma isotropicVec_three (v : Fin 3 → ℝ) : isotropicVec v 3 = v 0 := by rfl

theorem isotropicVec_mem (v : Fin 3 → ℝ) :
    isotropicVec v ∈ isotropicSpaceSubmodule := by
  rw [mem_isotropicSpaceSubmodule_iff_coord, isotropicVec_zero, isotropicVec_three]

/-- Coordinate chart `ψ : (Fin 3 → ℝ) ≃ₗ[ℝ] isotropicSpaceSubmodule`. -/
def coordChartI : (Fin 3 → ℝ) ≃ₗ[ℝ] isotropicSpaceSubmodule where
  toFun v := ⟨isotropicVec v, isotropicVec_mem v⟩
  invFun x := ![x.1 0, x.1 1, x.1 2]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv x := by
    ext i; fin_cases i <;> try rfl
    exact (mem_isotropicSpaceSubmodule_iff_coord x.1).mp x.2
  map_add' u v := by ext i; simp
  map_smul' c v := by ext i; simp

@[simp] lemma coordChartI_apply (v : Fin 3 → ℝ) :
    (coordChartI v : Fin 4 → ℝ) = isotropicVec v := by rfl

@[simp] lemma coordChartI_symm_apply (x : isotropicSpaceSubmodule) :
    coordChartI.symm x = ![x.1 0, x.1 1, x.1 2] := by rfl

/-- Induced degenerate metric `g_{I^3} = dx^2 + dy^2` on `L^4` restricted to `I^3`. -/
def isotropicMetric (u v : Fin 4 → ℝ) : ℝ := u 1 * v 1 + u 2 * v 2

lemma isotropicMetric_def (u v : Fin 4 → ℝ) :
    isotropicMetric u v = u 1 * v 1 + u 2 * v 2 := by rfl

lemma isotropicMetric_comm (u v : Fin 4 → ℝ) :
    isotropicMetric u v = isotropicMetric v u := by
  rw [isotropicMetric_def, isotropicMetric_def]; ring

/-- On `I^3`, the ambient Minkowski inner product reduces to `isotropicMetric`. -/
theorem minkowskiInner_eq_isotropicMetric_of_mem_isotropicSpace {u v : Fin 4 → ℝ}
    (hu : u ∈ isotropicSpaceSubmodule) (hv : v ∈ isotropicSpaceSubmodule) :
    minkowskiInner u v = isotropicMetric u v := by
  rw [mem_isotropicSpaceSubmodule_iff_coord] at hu hv
  rw [minkowskiInner_apply, isotropicMetric_def, hu, hv]; ring

theorem minkowskiInner_self_nonneg_of_mem_isotropicSpace {u : Fin 4 → ℝ}
    (hu : u ∈ isotropicSpaceSubmodule) : 0 ≤ minkowskiInner u u := by
  rw [minkowskiInner_eq_isotropicMetric_of_mem_isotropicSpace hu hu, isotropicMetric_def]
  nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]

/-- In coordinate chart `ψ`, the induced metric is `u_1 v_1 + u_2 v_2 = dx^2 + dy^2`. -/
theorem minkowskiInner_isotropicVec (u v : Fin 3 → ℝ) :
    minkowskiInner (isotropicVec u) (isotropicVec v) = u 1 * v 1 + u 2 * v 2 := by
  rw [minkowskiInner_eq_isotropicMetric_of_mem_isotropicSpace (isotropicVec_mem u)
    (isotropicVec_mem v), isotropicMetric_def]
  simp

/-- Null vectors in `I^3` are exactly vertical multiples of `p = (1, 0, 0, 1)^t`. -/
theorem eq_smul_pointSphereComplexI_of_mem_isotropicSpace_of_null {u : Fin 4 → ℝ}
    (hu : u ∈ isotropicSpaceSubmodule) (hnull : minkowskiInner u u = 0) :
    u = u 0 • pointSphereComplexI := by
  rw [minkowskiInner_eq_isotropicMetric_of_mem_isotropicSpace hu hu, isotropicMetric_def] at hnull
  have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
  have hu2 : u 2 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
  have hu3 : u 3 = u 0 := ((mem_isotropicSpaceSubmodule_iff_coord u).mp hu).symm
  ext i; fin_cases i <;> simp [hu1, hu2, hu3]

end IsotropicAmbient

/-! ### 2. Oriented Spheres in Isotropic 3-Space and the Cylinder Limit -/

section IsotropicSpheres

/-- Oriented sphere in `I^3` represented by `s ∈ L^4`: `L_s ∩ I^3`. -/
def orientedSphereI (s : Fin 4 → ℝ) : Set (Fin 4 → ℝ) :=
  affineLightCone s ∩ (isotropicSpaceSubmodule : Set (Fin 4 → ℝ))

lemma orientedSphereI_def (s : Fin 4 → ℝ) :
    orientedSphereI s = affineLightCone s ∩ (isotropicSpaceSubmodule : Set (Fin 4 → ℝ)) := by rfl

@[simp] lemma mem_orientedSphereI_iff (s x : Fin 4 → ℝ) :
    x ∈ orientedSphereI s ↔
      minkowskiInner (x - s) (x - s) = 0 ∧ x ∈ isotropicSpaceSubmodule := by
  rw [orientedSphereI_def, Set.mem_inter_iff, mem_affineLightCone_iff, SetLike.mem_coe]

/-- Difference-factorization equation for `x ∈ orientedSphereI s`. -/
theorem mem_orientedSphereI_iff_coords (s x : Fin 4 → ℝ) :
    x ∈ orientedSphereI s ↔
      x 0 = x 3 ∧
        (x 1 - s 1) ^ 2 + (x 2 - s 2) ^ 2 =
          ((x 0 - s 0) + (x 3 - s 3)) * ((x 0 - s 0) - (x 3 - s 3)) := by
  rw [mem_orientedSphereI_iff, mem_isotropicSpaceSubmodule_iff_coord, minkowskiInner_apply]
  constructor
  · rintro ⟨hcone, hx03⟩
    exact ⟨hx03, by simp only [Pi.sub_apply] at hcone; linear_combination hcone⟩
  · rintro ⟨hx03, heq⟩
    exact ⟨by simp only [Pi.sub_apply]; linear_combination heq, hx03⟩

/-- Center-radius equation `(x_1 - c_1)^2 + (x_2 - c_2)^2 = 2 r (l - c_0)` for an oriented
isotropic sphere represented by `s = c + r • p̃` with `c ∈ I^3`. -/
theorem mem_orientedSphereI_center_radius_iff {c : Fin 4 → ℝ}
    (hc : c ∈ isotropicSpaceSubmodule) (r : ℝ) (x : Fin 4 → ℝ) :
    x ∈ orientedSphereI (c + r • complementaryNullI) ↔
      x ∈ isotropicSpaceSubmodule ∧
        (x 1 - c 1) ^ 2 + (x 2 - c 2) ^ 2 = 2 * r * (x 0 - c 0) := by
  have hc03 : c 0 = c 3 := (mem_isotropicSpaceSubmodule_iff_coord c).mp hc
  rw [mem_orientedSphereI_iff_coords, mem_isotropicSpaceSubmodule_iff_coord]
  constructor
  · rintro ⟨hx03, heq⟩
    refine ⟨hx03, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, complementaryNullI_zero,
      complementaryNullI_one, complementaryNullI_two, complementaryNullI_three] at heq
    rw [← hx03, ← hc03] at heq
    linear_combination heq
  · rintro ⟨hx03, heq⟩
    refine ⟨hx03, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, complementaryNullI_zero,
      complementaryNullI_one, complementaryNullI_two, complementaryNullI_three]
    rw [← hx03, ← hc03]
    linear_combination heq

/-- Every `s ∈ L^4` yields an oriented isotropic sphere of center `c = π_I(s)` and signed radius
`r = ⟨s, p⟩`. -/
theorem mem_orientedSphereI_projI_iff (s x : Fin 4 → ℝ) :
    x ∈ orientedSphereI s ↔
      x ∈ isotropicSpaceSubmodule ∧
        (x 1 - projI s 1) ^ 2 + (x 2 - projI s 2) ^ 2 =
          2 * minkowskiInner s pointSphereComplexI * (x 0 - projI s 0) := by
  have hs := eq_projI_add s
  conv_lhs => rw [hs]
  exact mem_orientedSphereI_center_radius_iff (projI_mem s)
    (minkowskiInner s pointSphereComplexI) x

/-- `(α, β, θ)` parametrization of the affine lightcone `L_s` centered at `s`. -/
noncomputable def lightConeParamI (s : Fin 4 → ℝ) (α β θ : ℝ) : Fin 4 → ℝ :=
  ![ (α + β) / 2 + s 0,
     Real.sqrt (α * β) * Real.cos θ + s 1,
     Real.sqrt (α * β) * Real.sin θ + s 2,
     (α - β) / 2 + s 3 ]

lemma lightConeParamI_def (s : Fin 4 → ℝ) (α β θ : ℝ) :
    lightConeParamI s α β θ =
      ![ (α + β) / 2 + s 0,
         Real.sqrt (α * β) * Real.cos θ + s 1,
         Real.sqrt (α * β) * Real.sin θ + s 2,
         (α - β) / 2 + s 3 ] := by rfl

theorem lightConeParamI_mem_affineLightCone {s : Fin 4 → ℝ} {α β θ : ℝ} (hαβ : 0 ≤ α * β) :
    lightConeParamI s α β θ ∈ affineLightCone s := by
  have h0 : lightConeParamI s α β θ 0 - s 0 = (α + β) / 2 := by simp [lightConeParamI_def]
  have h1 : lightConeParamI s α β θ 1 - s 1 = Real.sqrt (α * β) * Real.cos θ := by
    simp [lightConeParamI_def]
  have h2 : lightConeParamI s α β θ 2 - s 2 = Real.sqrt (α * β) * Real.sin θ := by
    simp [lightConeParamI_def]
  have h3 : lightConeParamI s α β θ 3 - s 3 = (α - β) / 2 := by simp [lightConeParamI_def]
  rw [mem_affineLightCone_iff, minkowskiInner_apply]
  simp only [Pi.sub_apply, h0, h1, h2, h3]
  have hsq : Real.sqrt (α * β) ^ 2 = α * β := Real.sq_sqrt hαβ
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  linear_combination Real.sqrt (α * β) ^ 2 * hcs + hsq

theorem lightConeParamI_mem_isotropicSpace_iff {c : Fin 4 → ℝ}
    (hc : c ∈ isotropicSpaceSubmodule) (r α β θ : ℝ) :
    lightConeParamI (c + r • complementaryNullI) α β θ ∈ isotropicSpaceSubmodule ↔ β = r := by
  have hc03 : c 0 = c 3 := (mem_isotropicSpaceSubmodule_iff_coord c).mp hc
  have h0 : lightConeParamI (c + r • complementaryNullI) α β θ 0 =
      (α + β) / 2 + (c 0 + r * -(1 / 2)) := by simp [lightConeParamI_def]
  have h3 : lightConeParamI (c + r • complementaryNullI) α β θ 3 =
      (α - β) / 2 + (c 3 + r * (1 / 2)) := by simp [lightConeParamI_def]
  rw [mem_isotropicSpaceSubmodule_iff_coord, h0, h3]
  constructor <;> intro h <;> linarith

/-- Explicit parametrization of `orientedSphereI (c + r • p̃)` via `lightConeParamI`. -/
theorem lightConeParamI_mem_orientedSphereI {c : Fin 4 → ℝ}
    (hc : c ∈ isotropicSpaceSubmodule) {r α θ : ℝ} (hαr : 0 ≤ α * r) :
    lightConeParamI (c + r • complementaryNullI) α r θ ∈
      orientedSphereI (c + r • complementaryNullI) :=
  ⟨lightConeParamI_mem_affineLightCone hαr,
    (lightConeParamI_mem_isotropicSpace_iff hc r α r θ).mpr rfl⟩

/-- Unit isotropic sphere centered at the origin: `x_1^2 + x_2^2 = 2 l`. -/
theorem mem_unitIsotropicSphere_origin_iff (x : Fin 4 → ℝ) :
    x ∈ orientedSphereI complementaryNullI ↔
      x ∈ isotropicSpaceSubmodule ∧ x 1 ^ 2 + x 2 ^ 2 = 2 * x 0 := by
  have h := mem_orientedSphereI_center_radius_iff (isotropicSpaceSubmodule.zero_mem) 1 x
  simpa using h

/-- Zero-radius spheres (`r = 0`, `s = c ∈ I^3`) are vertical lines in `I^3`. -/
theorem mem_orientedSphereI_zero_radius_iff {c : Fin 4 → ℝ} (hc : c ∈ isotropicSpaceSubmodule)
    (x : Fin 4 → ℝ) :
    x ∈ orientedSphereI c ↔ x ∈ isotropicSpaceSubmodule ∧ x 1 = c 1 ∧ x 2 = c 2 := by
  have h := mem_orientedSphereI_center_radius_iff hc 0 x
  simp only [zero_smul, add_zero, mul_zero, zero_mul] at h
  rw [h]
  refine and_congr_right fun _ ↦ ⟨fun hsq ↦ ?_, fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
  exact ⟨sub_eq_zero.mp (by nlinarith [sq_nonneg (x 1 - c 1), sq_nonneg (x 2 - c 2)]),
    sub_eq_zero.mp (by nlinarith [sq_nonneg (x 1 - c 1), sq_nonneg (x 2 - c 2)])⟩

/-- Circular cylinder (lightlike sphere) `(x_1 - c_1)^2 + (x_2 - c_2)^2 = R` in `I^3`. -/
def cylinderI (c₁ c₂ R : ℝ) : Set (Fin 4 → ℝ) :=
  {x ∈ (isotropicSpaceSubmodule : Set (Fin 4 → ℝ)) | (x 1 - c₁) ^ 2 + (x 2 - c₂) ^ 2 = R}

lemma cylinderI_def (c₁ c₂ R : ℝ) :
    cylinderI c₁ c₂ R =
      {x ∈ (isotropicSpaceSubmodule : Set (Fin 4 → ℝ)) | (x 1 - c₁) ^ 2 + (x 2 - c₂) ^ 2 = R} := by
  rfl

@[simp] lemma mem_cylinderI_iff (c₁ c₂ R : ℝ) (x : Fin 4 → ℝ) :
    x ∈ cylinderI c₁ c₂ R ↔
      x ∈ isotropicSpaceSubmodule ∧ (x 1 - c₁) ^ 2 + (x 2 - c₂) ^ 2 = R := by rfl

/-- Cylinder limit of parabolic spheres: as `r(t) → 0` and `-2 * r(t) * c₀(t) → R`, the sphere RHS
`2 * r(t) * (l - c₀(t))` converges to `R`, yielding `(x₁ - c₁)^2 + (x₂ - c₂)^2 = R`.
Note when `c₀(t) → -∞` and `r(t) > 0`, `r(t) * c₀(t) → -R/2`, so `-2 * r(t) * c₀(t) → R ≥ 0`. -/
theorem tendsto_orientedSphereI_cylinder_limit {ι : Type*} {F : Filter ι}
    {r c₀ : ι → ℝ} {R l : ℝ}
    (hr : Filter.Tendsto r F (nhds 0))
    (hprod : Filter.Tendsto (fun t ↦ -2 * r t * c₀ t) F (nhds R)) :
    Filter.Tendsto (fun t ↦ 2 * r t * (l - c₀ t)) F (nhds R) := by
  have h1 : Filter.Tendsto (fun t ↦ 2 * r t * l) F (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hr).mul tendsto_const_nhds
  have heq : (fun t ↦ 2 * r t * (l - c₀ t)) = (fun t ↦ 2 * r t * l + -2 * r t * c₀ t) := by
    ext t; ring
  rw [heq]
  simpa using h1.add hprod

/-- Tangent vectors along a vertical line / cylinder `(l, c₁, c₂, l)` are scalar multiples of `p`
and therefore null (degenerate induced metric). -/
theorem minkowskiInner_vertical_null (c : ℝ) :
    minkowskiInner (c • pointSphereComplexI) (c • pointSphereComplexI) = 0 := by
  rw [minkowskiInner_apply]; simp

/-- Non-vertical vectors in `I^3` (with nonzero horizontal component) are strictly spacelike. -/
theorem isotropicMetric_pos_of_horizontal_ne {v : Fin 4 → ℝ} (hv : v ∈ isotropicSpaceSubmodule)
    (hhor : v 1 ≠ 0 ∨ v 2 ≠ 0) : 0 < minkowskiInner v v := by
  rw [minkowskiInner_eq_isotropicMetric_of_mem_isotropicSpace hv hv, isotropicMetric_def]
  rcases hhor with h1 | h2
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h1) (mul_self_nonneg (v 2))
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg (v 1)) (mul_self_pos.mpr h2)

end IsotropicSpheres

/-! ### 3. Oriented Planes in Isotropic 3-Space -/

section IsotropicPlanes

/-- Oriented plane in `I^3` corresponding to `I_{g, q}`: `I_{g, q} ∩ I^3`. -/
def orientedPlaneI (g : Fin 4 → ℝ) (q : ℝ) : Set (Fin 4 → ℝ) :=
  isotropicHyperplane g q ∩ (isotropicSpaceSubmodule : Set (Fin 4 → ℝ))

lemma orientedPlaneI_def (g : Fin 4 → ℝ) (q : ℝ) :
    orientedPlaneI g q =
      isotropicHyperplane g q ∩ (isotropicSpaceSubmodule : Set (Fin 4 → ℝ)) := by rfl

@[simp] lemma mem_orientedPlaneI_iff (g : Fin 4 → ℝ) (q : ℝ) (x : Fin 4 → ℝ) :
    x ∈ orientedPlaneI g q ↔ minkowskiInner x g = q ∧ x ∈ isotropicSpaceSubmodule := by
  rw [orientedPlaneI_def, Set.mem_inter_iff, mem_isotropicHyperplane_iff, SetLike.mem_coe]

/-- Coordinate equation `l (g_3 - g_0) + x_1 g_1 + x_2 g_2 = q` for `orientedPlaneI g q`. -/
theorem mem_orientedPlaneI_iff_coords (g : Fin 4 → ℝ) (q : ℝ) (x : Fin 4 → ℝ) :
    x ∈ orientedPlaneI g q ↔
      x 0 = x 3 ∧ x 0 * (g 3 - g 0) + x 1 * g 1 + x 2 * g 2 = q := by
  rw [mem_orientedPlaneI_iff, mem_isotropicSpaceSubmodule_iff_coord, minkowskiInner_apply]
  constructor
  · rintro ⟨hinner, hx03⟩
    refine ⟨hx03, ?_⟩
    rw [← hx03] at hinner
    linear_combination hinner
  · rintro ⟨hx03, heq⟩
    refine ⟨?_, hx03⟩
    rw [← hx03]
    linear_combination heq

/-- Normalization for spacelike plane directions: `g` is null and `⟨g, p⟩ = 1`. -/
def IsNormalizedIsoPlaneDir (g : Fin 4 → ℝ) : Prop :=
  minkowskiInner g g = 0 ∧ minkowskiInner g pointSphereComplexI = 1

lemma isNormalizedIsoPlaneDir_def (g : Fin 4 → ℝ) :
    IsNormalizedIsoPlaneDir g ↔
      minkowskiInner g g = 0 ∧ minkowskiInner g pointSphereComplexI = 1 := by rfl

/-- Coordinate characterization of `IsNormalizedIsoPlaneDir`. -/
theorem isNormalizedIsoPlaneDir_iff_coords (g : Fin 4 → ℝ) :
    IsNormalizedIsoPlaneDir g ↔
      g 3 = g 0 + 1 ∧ g 0 = -(1 + g 1 ^ 2 + g 2 ^ 2) / 2 := by
  rw [isNormalizedIsoPlaneDir_def, minkowskiInner_apply, minkowskiInner_pointSphereComplexI_right]
  constructor
  · rintro ⟨hnull, hnorm⟩
    have hg3 : g 3 = g 0 + 1 := by linarith
    rw [hg3] at hnull
    exact ⟨hg3, by linarith⟩
  · rintro ⟨hg3, hg0⟩
    rw [hg3]
    exact ⟨by linarith, by linarith⟩

theorem ne_zero_of_isNormalizedIsoPlaneDir {g : Fin 4 → ℝ} (hg : IsNormalizedIsoPlaneDir g) :
    g ≠ 0 := by
  intro h0
  have hnorm : minkowskiInner g pointSphereComplexI = 1 := hg.2
  rw [h0, minkowskiInner_pointSphereComplexI_right] at hnorm
  simp at hnorm

theorem not_mem_isotropicSpace_of_isNormalizedIsoPlaneDir {g : Fin 4 → ℝ}
    (hg : IsNormalizedIsoPlaneDir g) : g ∉ isotropicSpaceSubmodule := by
  rw [mem_isotropicSpaceSubmodule_iff, hg.2]
  norm_num

/-- Normalized plane equation `l + x_1 g_1 + x_2 g_2 = q` when `⟨g, p⟩ = 1`. -/
theorem mem_orientedPlaneI_norm_iff_coords {g : Fin 4 → ℝ}
    (hg : minkowskiInner g pointSphereComplexI = 1) (q : ℝ) (x : Fin 4 → ℝ) :
    x ∈ orientedPlaneI g q ↔ x 0 = x 3 ∧ x 0 + x 1 * g 1 + x 2 * g 2 = q := by
  rw [mem_orientedPlaneI_iff_coords]
  rw [minkowskiInner_pointSphereComplexI_right] at hg
  simp [hg]

/-- Canonical normalized null direction from horizontal slopes `(g₁, g₂)`. -/
noncomputable def normalizedIsoPlaneDirOfSlopes (g₁ g₂ : ℝ) : Fin 4 → ℝ :=
  ![-(1 + g₁ ^ 2 + g₂ ^ 2) / 2, g₁, g₂, (1 - g₁ ^ 2 - g₂ ^ 2) / 2]

lemma normalizedIsoPlaneDirOfSlopes_def (g₁ g₂ : ℝ) :
    normalizedIsoPlaneDirOfSlopes g₁ g₂ =
      ![-(1 + g₁ ^ 2 + g₂ ^ 2) / 2, g₁, g₂, (1 - g₁ ^ 2 - g₂ ^ 2) / 2] := by rfl

@[simp] lemma normalizedIsoPlaneDirOfSlopes_zero (g₁ g₂ : ℝ) :
    normalizedIsoPlaneDirOfSlopes g₁ g₂ 0 = -(1 + g₁ ^ 2 + g₂ ^ 2) / 2 := by rfl
@[simp] lemma normalizedIsoPlaneDirOfSlopes_one (g₁ g₂ : ℝ) :
    normalizedIsoPlaneDirOfSlopes g₁ g₂ 1 = g₁ := by rfl
@[simp] lemma normalizedIsoPlaneDirOfSlopes_two (g₁ g₂ : ℝ) :
    normalizedIsoPlaneDirOfSlopes g₁ g₂ 2 = g₂ := by rfl
@[simp] lemma normalizedIsoPlaneDirOfSlopes_three (g₁ g₂ : ℝ) :
    normalizedIsoPlaneDirOfSlopes g₁ g₂ 3 = (1 - g₁ ^ 2 - g₂ ^ 2) / 2 := by rfl

theorem isNormalizedIsoPlaneDir_ofSlopes (g₁ g₂ : ℝ) :
    IsNormalizedIsoPlaneDir (normalizedIsoPlaneDirOfSlopes g₁ g₂) := by
  rw [isNormalizedIsoPlaneDir_iff_coords]; simp; ring

theorem eq_normalizedIsoPlaneDirOfSlopes {g : Fin 4 → ℝ} (hg : IsNormalizedIsoPlaneDir g) :
    g = normalizedIsoPlaneDirOfSlopes (g 1) (g 2) := by
  obtain ⟨hg3, hg0⟩ := (isNormalizedIsoPlaneDir_iff_coords g).mp hg
  ext i; fin_cases i <;> dsimp <;> try rfl
  · exact hg0
  · rw [normalizedIsoPlaneDirOfSlopes_three]; linarith

/-- Any lightlike `g ∈ I^3` is a scalar multiple of `p`, so `I_{g, q} ∩ I^3` is either `I^3`
(when `q = 0`) or empty (when `q ≠ 0`). Thus genuine vertical (lightlike) planes in `I^3` arise
from spacelike `g ∈ I^3 \ ℝ p`. -/
theorem orientedPlaneI_of_null_mem_isotropicSpace {g : Fin 4 → ℝ}
    (hg_mem : g ∈ isotropicSpaceSubmodule) (hg_null : minkowskiInner g g = 0) (q : ℝ) :
    orientedPlaneI g q = if q = 0 then (isotropicSpaceSubmodule : Set (Fin 4 → ℝ)) else ∅ := by
  have hg_smul := eq_smul_pointSphereComplexI_of_mem_isotropicSpace_of_null hg_mem hg_null
  ext x
  by_cases hq : q = 0
  · subst hq; simp only [↓reduceIte, mem_orientedPlaneI_iff, SetLike.mem_coe, and_iff_right_iff_imp]
    intro hx
    rw [hg_smul, minkowskiInner_apply]
    have hx03 := (mem_isotropicSpaceSubmodule_iff_coord x).mp hx
    simp only [Pi.smul_apply, smul_eq_mul, pointSphereComplexI_zero, pointSphereComplexI_one,
      pointSphereComplexI_two, pointSphereComplexI_three]
    rw [hx03]; ring
  · simp only [hq, ↓reduceIte, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hxq, hx⟩
    rw [mem_isotropicHyperplane_iff, hg_smul, minkowskiInner_apply] at hxq
    have hx03 := (mem_isotropicSpaceSubmodule_iff_coord x).mp hx
    simp only [Pi.smul_apply, smul_eq_mul, pointSphereComplexI_zero, pointSphereComplexI_one,
      pointSphereComplexI_two, pointSphereComplexI_three] at hxq
    rw [hx03] at hxq
    apply hq
    linear_combination -hxq

/-- Vertical (lightlike) planes `x_1 g_1 + x_2 g_2 = q` in `I^3` arise from spacelike
`g ∈ I^3` (`g 0 = g 3`, `g 1 ^ 2 + g 2 ^ 2 > 0`). -/
theorem mem_orientedPlaneI_vertical_iff {g : Fin 4 → ℝ} (hg : g ∈ isotropicSpaceSubmodule)
    (q : ℝ) (x : Fin 4 → ℝ) :
    x ∈ orientedPlaneI g q ↔ x ∈ isotropicSpaceSubmodule ∧ x 1 * g 1 + x 2 * g 2 = q := by
  rw [mem_orientedPlaneI_iff_coords, mem_isotropicSpaceSubmodule_iff_coord]
  have hg03 := (mem_isotropicSpaceSubmodule_iff_coord g).mp hg
  simp [hg03]

end IsotropicPlanes

/-! ### 4. Contact Elements, Normals, and Legendre Maps in `I^3` -/

section ContactElementsI

/-- Non-degeneracy condition for a contact element `L` in `I^3`:
`L ∩ I^3 ≠ ∅` and `L ⊈ I^3`. -/
def IsNonDegenerateContactI (L : AffineSubspace ℝ (Fin 4 → ℝ)) : Prop :=
  (∃ x ∈ L, x ∈ isotropicSpaceSubmodule) ∧ ¬ ((L : Set (Fin 4 → ℝ)) ⊆ isotropicSpaceSubmodule)

lemma isNonDegenerateContactI_def (L : AffineSubspace ℝ (Fin 4 → ℝ)) :
    IsNonDegenerateContactI L ↔
      (∃ x ∈ L, x ∈ isotropicSpaceSubmodule) ∧
        ¬ ((L : Set (Fin 4 → ℝ)) ⊆ isotropicSpaceSubmodule) := by rfl

/-- Unique intersection of an affine line `p + ℝ v` with `I^3` when `⟨v, p⟩ ≠ 0`. -/
theorem existsUnique_inter_isotropicSpace_of_nonOrthogonal (p v : Fin 4 → ℝ)
    (hv_p : minkowskiInner v pointSphereComplexI ≠ 0) :
    ∃! x : Fin 4 → ℝ,
      x ∈ AffineSubspace.mk' p (Submodule.span ℝ {v}) ∧ x ∈ isotropicSpaceSubmodule := by
  have hdv : v 3 - v 0 ≠ 0 := by rwa [← minkowskiInner_pointSphereComplexI_right v]
  let t0 : ℝ := (p 0 - p 3) / (v 3 - v 0)
  refine ⟨p + t0 • v, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]; exact ⟨t0, by simp⟩
    · rw [mem_isotropicSpaceSubmodule_iff_coord]
      simp only [t0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hdv]; ring
  · rintro x ⟨hxL, hxI⟩
    rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton] at hxL
    obtain ⟨t, ht⟩ := hxL
    have hx_eq : x = p + t • v := eq_add_of_sub_eq' ht.symm
    have hx03 := (mem_isotropicSpaceSubmodule_iff_coord x).mp hxI
    rw [hx_eq] at hx03
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx03
    have ht_eq : t = t0 := (eq_div_iff hdv).mpr (by linarith)
    rw [hx_eq, ht_eq]

/-- An affine null line satisfies `IsNonDegenerateContactI` iff its direction is not contained in
`I^3` (equivalently, its null generator is not proportional to `p`). -/
theorem isNonDegenerateContactI_iff_not_direction_le (L : AffineNullLine) :
    IsNonDegenerateContactI L.1 ↔ ¬ (L.1.direction ≤ isotropicSpaceSubmodule) := by
  obtain ⟨p, v, hv_ne, hv_null, hL⟩ := (isAffineNullLine_def L.1).mp L.2
  constructor
  · rintro ⟨⟨x, hxL, hxI⟩, hnsub⟩ hle
    apply hnsub
    intro y hyL
    have hyx : y - x ∈ L.1.direction := AffineSubspace.vsub_mem_direction hyL hxL
    have hmem := hle hyx
    have hsum := isotropicSpaceSubmodule.add_mem hmem hxI
    simpa [sub_add_cancel] using hsum
  · intro hnot
    have hv_not : v ∉ isotropicSpaceSubmodule := fun hvI ↦ hnot <| by
      rw [hL, AffineSubspace.direction_mk', Submodule.span_le, Set.singleton_subset_iff]
      exact hvI
    have hv_p : minkowskiInner v pointSphereComplexI ≠ 0 :=
      fun h0 ↦ hv_not ((mem_isotropicSpaceSubmodule_iff v).mpr h0)
    obtain ⟨x, ⟨hxL, hxI⟩, _⟩ := existsUnique_inter_isotropicSpace_of_nonOrthogonal p v
      hv_p
    refine ⟨⟨x, ?_, hxI⟩, fun hsub ↦ ?_⟩
    · rwa [hL]
    · have hp1_mem : p + v ∈ (L.1 : Set (Fin 4 → ℝ)) := by
        rw [hL, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
        exact Submodule.subset_span rfl
      have hp0_mem : p ∈ (L.1 : Set (Fin 4 → ℝ)) := by
        rw [hL, SetLike.mem_coe]; exact AffineSubspace.self_mem_mk' _ _
      exact hv_not (by simpa using isotropicSpaceSubmodule.sub_mem (hsub hp1_mem) (hsub hp0_mem))

/-- Every non-degenerate affine null line intersects `I^3` in a unique point. -/
theorem existsUnique_inter_isotropicSpace_of_isNonDegenerateContactI {L : AffineNullLine}
    (hL : IsNonDegenerateContactI L.1) :
    ∃! x : Fin 4 → ℝ, x ∈ L.1 ∧ x ∈ isotropicSpaceSubmodule := by
  have hnot := (isNonDegenerateContactI_iff_not_direction_le L).mp hL
  obtain ⟨p, v, _, _, hLeq⟩ := (isAffineNullLine_def L.1).mp L.2
  have hv_p : minkowskiInner v pointSphereComplexI ≠ 0 := by
    intro h0
    apply hnot
    rw [hLeq, AffineSubspace.direction_mk', Submodule.span_le, Set.singleton_subset_iff]
    exact (mem_isotropicSpaceSubmodule_iff v).mpr h0
  simpa [hLeq] using existsUnique_inter_isotropicSpace_of_nonOrthogonal p v hv_p

/-- The unique base point `x = L ∩ I^3` of a non-degenerate contact element `L`. -/
noncomputable def basePointI (L : AffineNullLine) (hL : IsNonDegenerateContactI L.1) :
    Fin 4 → ℝ :=
  Classical.choose (existsUnique_inter_isotropicSpace_of_isNonDegenerateContactI hL).exists

lemma basePointI_mem_line (L : AffineNullLine) (hL : IsNonDegenerateContactI L.1) :
    basePointI L hL ∈ L.1 :=
  (Classical.choose_spec (existsUnique_inter_isotropicSpace_of_isNonDegenerateContactI hL).exists).1

lemma basePointI_mem_isotropicSpace (L : AffineNullLine) (hL : IsNonDegenerateContactI L.1) :
    basePointI L hL ∈ isotropicSpaceSubmodule :=
  (Classical.choose_spec (existsUnique_inter_isotropicSpace_of_isNonDegenerateContactI hL).exists).2

theorem basePointI_eq_of_mem {L : AffineNullLine} (hL : IsNonDegenerateContactI L.1)
    {x : Fin 4 → ℝ} (hxL : x ∈ L.1) (hxI : x ∈ isotropicSpaceSubmodule) :
    x = basePointI L hL :=
  (existsUnique_inter_isotropicSpace_of_isNonDegenerateContactI hL).unique ⟨hxL, hxI⟩
    ⟨basePointI_mem_line L hL, basePointI_mem_isotropicSpace L hL⟩

/-- Every non-degenerate affine null line has a unique direction generator `g` satisfying
`IsNormalizedIsoPlaneDir g` (`⟨g, g⟩ = 0` and `⟨g, p⟩ = 1`). -/
theorem existsUnique_normalizedDirI_of_affineNullLine {L : AffineNullLine}
    (hL : IsNonDegenerateContactI L.1) :
    ∃! g : Fin 4 → ℝ, g ∈ L.1.direction ∧ IsNormalizedIsoPlaneDir g := by
  have hnot := (isNonDegenerateContactI_iff_not_direction_le L).mp hL
  obtain ⟨p, v, _, hv_null, hLeq⟩ := (isAffineNullLine_def L.1).mp L.2
  have hvp : minkowskiInner v pointSphereComplexI ≠ 0 := by
    intro h0
    apply hnot
    rw [hLeq, AffineSubspace.direction_mk', Submodule.span_le, Set.singleton_subset_iff]
    exact (mem_isotropicSpaceSubmodule_iff v).mpr h0
  let c : ℝ := minkowskiInner v pointSphereComplexI
  have hc0 : c ≠ 0 := hvp
  refine ⟨c⁻¹ • v, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [hLeq, AffineSubspace.direction_mk', Submodule.mem_span_singleton]; exact ⟨c⁻¹, rfl⟩
    · rw [isNormalizedIsoPlaneDir_def]
      refine ⟨?_, ?_⟩
      · rw [minkowskiInner_apply] at hv_null ⊢
        simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c⁻¹ ^ 2 * hv_null
      · rw [minkowskiInner_pointSphereComplexI_right, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        have hcv : v 3 - v 0 = c := (minkowskiInner_pointSphereComplexI_right v).symm
        rw [← mul_sub, hcv, inv_mul_cancel₀ hc0]
  · rintro g ⟨hg_dir, hg_norm⟩
    rw [hLeq, AffineSubspace.direction_mk', Submodule.mem_span_singleton] at hg_dir
    obtain ⟨t, rfl⟩ := hg_dir
    have hgn := hg_norm.2
    rw [minkowskiInner_pointSphereComplexI_right, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul] at hgn
    have ht : t * (v 3 - v 0) = 1 := by linear_combination hgn
    have hcv : v 3 - v 0 = c := (minkowskiInner_pointSphereComplexI_right v).symm
    rw [hcv] at ht
    rw [eq_inv_of_mul_eq_one_left ht]

/-- The unique normalized lightlike Gauss generator `g` of `L` satisfying `⟨g, p⟩ = 1`. -/
noncomputable def lightlikeGaussVecI (L : AffineNullLine) (hL : IsNonDegenerateContactI L.1) :
    Fin 4 → ℝ :=
  Classical.choose (existsUnique_normalizedDirI_of_affineNullLine hL).exists

lemma lightlikeGaussVecI_mem_direction (L : AffineNullLine) (hL : IsNonDegenerateContactI L.1) :
    lightlikeGaussVecI L hL ∈ L.1.direction :=
  (Classical.choose_spec (existsUnique_normalizedDirI_of_affineNullLine hL).exists).1

lemma isNormalizedIsoPlaneDir_lightlikeGaussVecI (L : AffineNullLine)
    (hL : IsNonDegenerateContactI L.1) :
    IsNormalizedIsoPlaneDir (lightlikeGaussVecI L hL) :=
  (Classical.choose_spec (existsUnique_normalizedDirI_of_affineNullLine hL).exists).2

theorem lightlikeGaussVecI_eq_of_mem {L : AffineNullLine} (hL : IsNonDegenerateContactI L.1)
    {g : Fin 4 → ℝ} (hg_dir : g ∈ L.1.direction) (hg_norm : IsNormalizedIsoPlaneDir g) :
    g = lightlikeGaussVecI L hL :=
  (existsUnique_normalizedDirI_of_affineNullLine hL).unique ⟨hg_dir, hg_norm⟩
    ⟨lightlikeGaussVecI_mem_direction L hL, isNormalizedIsoPlaneDir_lightlikeGaussVecI L hL⟩

theorem affineNullLine_eq_mk'_basePointI_lightlikeGaussVecI (L : AffineNullLine)
    (hL : IsNonDegenerateContactI L.1) :
    L.1 = AffineSubspace.mk' (basePointI L hL)
      (Submodule.span ℝ {lightlikeGaussVecI L hL}) := by
  have hg_ne := ne_zero_of_isNormalizedIsoPlaneDir (isNormalizedIsoPlaneDir_lightlikeGaussVecI L hL)
  have hdir_le : Submodule.span ℝ {lightlikeGaussVecI L hL} ≤ L.1.direction :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (lightlikeGaussVecI_mem_direction L hL))
  obtain ⟨p, v, _, _, hLeq⟩ := (isAffineNullLine_def L.1).mp L.2
  have hdir_ge : L.1.direction ≤ Submodule.span ℝ {lightlikeGaussVecI L hL} := by
    rw [hLeq, AffineSubspace.direction_mk', Submodule.span_le, Set.singleton_subset_iff]
    have hg_mem : lightlikeGaussVecI L hL ∈ Submodule.span ℝ {v} := by
      have := lightlikeGaussVecI_mem_direction L hL
      rwa [hLeq, AffineSubspace.direction_mk'] at this
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hg_mem
    have hc0 : c ≠ 0 := fun h0 ↦ hg_ne (by rw [h0, zero_smul] at hc; exact hc.symm)
    exact Submodule.mem_span_singleton.mpr ⟨c⁻¹, by
      rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
  rw [← le_antisymm hdir_ge hdir_le, AffineSubspace.mk'_eq (basePointI_mem_line L hL)]

/-- For normalized `g`, `g_I = π_I(g) = g - p̃ = (-(g₁²+g₂²)/2, g₁, g₂, -(g₁²+g₂²)/2)^t`. -/
theorem projI_eq_sub_complementaryNullI_of_isNormalizedIsoPlaneDir {g : Fin 4 → ℝ}
    (hg : IsNormalizedIsoPlaneDir g) :
    projI g = g - complementaryNullI ∧
      projI g = ![-(g 1 ^ 2 + g 2 ^ 2) / 2, g 1, g 2, -(g 1 ^ 2 + g 2 ^ 2) / 2] := by
  have hg_coords := (isNormalizedIsoPlaneDir_iff_coords g).mp hg
  refine ⟨?_, ?_⟩
  · rw [projI_apply, hg.2, one_smul]
  · ext i; fin_cases i <;> simp <;> linarith

/-- The isotropic unit normal `ν = -g_I = -π_I(g)` of a non-degenerate contact line `L`. -/
noncomputable def unitNormalOfLineI (L : AffineNullLine) (hL : IsNonDegenerateContactI L.1) :
    Fin 4 → ℝ :=
  -projI (lightlikeGaussVecI L hL)

theorem unitNormalOfLineI_mem_isotropicSpace (L : AffineNullLine)
    (hL : IsNonDegenerateContactI L.1) :
    unitNormalOfLineI L hL ∈ isotropicSpaceSubmodule :=
  isotropicSpaceSubmodule.neg_mem (projI_mem _)

theorem unitNormalOfLineI_coord (L : AffineNullLine) (hL : IsNonDegenerateContactI L.1) :
    let g := lightlikeGaussVecI L hL
    unitNormalOfLineI L hL = ![(g 1 ^ 2 + g 2 ^ 2) / 2, -g 1, -g 2, (g 1 ^ 2 + g 2 ^ 2) / 2] := by
  intro g
  have hp := (projI_eq_sub_complementaryNullI_of_isNormalizedIsoPlaneDir
    (isNormalizedIsoPlaneDir_lightlikeGaussVecI L hL)).2
  rw [unitNormalOfLineI, hp]
  ext i; fin_cases i <;> simp <;> ring

/-- `-g_I` lies on the unit isotropic sphere centered at the origin. -/
theorem unitNormalOfLineI_mem_unitSphereI_origin (L : AffineNullLine)
    (hL : IsNonDegenerateContactI L.1) :
    unitNormalOfLineI L hL ∈ orientedSphereI complementaryNullI := by
  rw [mem_unitIsotropicSphere_origin_iff]
  refine ⟨unitNormalOfLineI_mem_isotropicSpace L hL, ?_⟩
  rw [unitNormalOfLineI_coord L hL]
  simp; ring

/-- Recovering `g = -ν + p̃` from the isotropic unit normal `ν = -g_I`. -/
noncomputable def recoverLightlikeGaussI (ν : Fin 4 → ℝ) : Fin 4 → ℝ := -ν + complementaryNullI

lemma recoverLightlikeGaussI_def (ν : Fin 4 → ℝ) :
    recoverLightlikeGaussI ν = -ν + complementaryNullI := by rfl

theorem lightlikeGaussVecI_eq_recoverLightlikeGaussI (L : AffineNullLine)
    (hL : IsNonDegenerateContactI L.1) :
    lightlikeGaussVecI L hL = recoverLightlikeGaussI (unitNormalOfLineI L hL) := by
  rw [recoverLightlikeGaussI_def, unitNormalOfLineI, neg_neg,
    (projI_eq_sub_complementaryNullI_of_isNormalizedIsoPlaneDir
      (isNormalizedIsoPlaneDir_lightlikeGaussVecI L hL)).1, sub_add_cancel]

/-- The isotropic normal line `N = π_I(L)`. -/
noncomputable def normalLineI (L : AffineSubspace ℝ (Fin 4 → ℝ)) : AffineSubspace ℝ (Fin 4 → ℝ) :=
  L.map projI.toAffineMap

lemma normalLineI_def (L : AffineSubspace ℝ (Fin 4 → ℝ)) :
    normalLineI L = L.map projI.toAffineMap := by rfl

/-- Explicit description `N = x + ℝ g_I` of `normalLineI L.1`. -/
theorem normalLineI_eq (L : AffineNullLine) (hL : IsNonDegenerateContactI L.1) :
    normalLineI L.1 =
      AffineSubspace.mk' (basePointI L hL)
        (Submodule.span ℝ {projI (lightlikeGaussVecI L hL)}) := by
  rw [normalLineI_def, affineNullLine_eq_mk'_basePointI_lightlikeGaussVecI L hL]
  ext y
  rw [AffineSubspace.mem_map, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  simp only [LinearMap.coe_toAffineMap, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨z, ⟨t, hzt⟩, rfl⟩
    have hz := eq_add_of_sub_eq' hzt.symm
    rw [hz, map_add, map_smul, (projI_eq_self_iff _).mpr (basePointI_mem_isotropicSpace L hL)]
    exact ⟨t, by simp⟩
  · rintro ⟨t, ht⟩
    refine ⟨basePointI L hL + t • lightlikeGaussVecI L hL, ⟨t, by simp⟩, ?_⟩
    rw [map_add, map_smul, (projI_eq_self_iff _).mpr (basePointI_mem_isotropicSpace L hL),
      eq_add_of_sub_eq' ht.symm]

/-- The normal line `N = π_I(L)` intersects the unit isotropic sphere centered at `x` in
`{x, x + ν}` (`a = 0` is the center/vertex `x` itself, and `a = -1` is `x - g_I = x + ν`). -/
theorem normalLineI_inter_unitSphereI (L : AffineNullLine) (hL : IsNonDegenerateContactI L.1) :
    (normalLineI L.1 : Set (Fin 4 → ℝ)) ∩
        orientedSphereI (basePointI L hL + complementaryNullI) =
      {basePointI L hL, basePointI L hL + unitNormalOfLineI L hL} := by
  have hxI := basePointI_mem_isotropicSpace L hL
  have hg := isNormalizedIsoPlaneDir_lightlikeGaussVecI L hL
  have hgI := (projI_eq_sub_complementaryNullI_of_isNormalizedIsoPlaneDir hg).2
  set g := lightlikeGaussVecI L hL
  set x := basePointI L hL
  have hgI0 : projI g 0 = -(g 1 ^ 2 + g 2 ^ 2) / 2 := by rw [hgI]; rfl
  have hgI1 : projI g 1 = g 1 := by rw [hgI]; rfl
  have hgI2 : projI g 2 = g 2 := by rw [hgI]; rfl
  rw [normalLineI_eq L hL, show x + complementaryNullI = x + (1 : ℝ) • complementaryNullI by simp]
  ext y
  rw [Set.mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_span_singleton, mem_orientedSphereI_center_radius_iff hxI 1]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, _, hsph⟩
    have hy : y = x + a • projI g := eq_add_of_sub_eq' ha.symm
    rw [hy] at hsph
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left,
      hgI0, hgI1, hgI2] at hsph
    have hfac : a * (a + 1) * (g 1 ^ 2 + g 2 ^ 2) = 0 := by linear_combination hsph
    rcases mul_eq_zero.mp hfac with ha01 | hhor0
    · rcases mul_eq_zero.mp ha01 with rfl | ha1
      · left; simp [hy]
      · right; have ha_eq : a = -1 := by linarith
        rw [hy, ha_eq, neg_one_smul, unitNormalOfLineI]
    · have hg1 : g 1 = 0 := by nlinarith [sq_nonneg (g 1), sq_nonneg (g 2)]
      have hg2 : g 2 = 0 := by nlinarith [sq_nonneg (g 1), sq_nonneg (g 2)]
      have hgi0 : projI g = 0 := by rw [hgI, hg1, hg2]; ext i; fin_cases i <;> simp
      left; simp [hy, hgi0]
  · rintro (rfl | rfl)
    · refine ⟨⟨0, ?_⟩, hxI, ?_⟩
      · simp [x]
      · simp
    · refine ⟨⟨-1, ?_⟩, isotropicSpaceSubmodule.add_mem hxI
        (unitNormalOfLineI_mem_isotropicSpace L hL), ?_⟩
      · change (-1 : ℝ) • projI g = x + unitNormalOfLineI L hL - x
        rw [unitNormalOfLineI, add_sub_cancel_left, neg_one_smul]
      · rw [unitNormalOfLineI_coord L hL]; simp; ring

/-- Unit normal `ν = ((β^2 + γ^2)/(2 α^2), -β/α, -γ/α)` to a spacelike plane
`α l + β x + γ y = q` (`α ≠ 0`). -/
theorem unitNormalOfSpacelikePlane {α β γ q : ℝ} (hα : α ≠ 0) :
    let g := normalizedIsoPlaneDirOfSlopes (β / α) (γ / α)
    IsNormalizedIsoPlaneDir g ∧
      (∀ x : Fin 4 → ℝ,
        x ∈ orientedPlaneI g (q / α) ↔
          x ∈ isotropicSpaceSubmodule ∧ α * x 0 + β * x 1 + γ * x 2 = q) ∧
      -projI g = isotropicVec ![(β ^ 2 + γ ^ 2) / (2 * α ^ 2), -β / α, -γ / α] := by
  intro g
  have hg := isNormalizedIsoPlaneDir_ofSlopes (β / α) (γ / α)
  refine ⟨hg, fun x ↦ ?_, ?_⟩
  · rw [mem_orientedPlaneI_norm_iff_coords hg.2 (q / α) x, normalizedIsoPlaneDirOfSlopes_one,
      normalizedIsoPlaneDirOfSlopes_two, ← mem_isotropicSpaceSubmodule_iff_coord]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · intro h
      have hm := congrArg (· * α) h
      field_simp [hα] at hm
      linarith
    · intro h
      have heq : x 0 + x 1 * (β / α) + x 2 * (γ / α) =
          (α * x 0 + β * x 1 + γ * x 2) / α := by field_simp [hα]
      rw [heq, h]
  · rw [(projI_eq_sub_complementaryNullI_of_isNormalizedIsoPlaneDir hg).2]
    ext i; fin_cases i <;> simp [neg_div] <;> field_simp [hα] <;> ring

end ContactElementsI

/-! ### 5. Surfaces, Legendre Maps, and Lightlike Gauss Map in `I^3` -/

section SurfacesI

/-- Contact lift `L(p) = x(p) + ⟨g(p)⟩` of an isotropic surface `x` with normalized lightlike Gauss
map `g`. -/
def ContactLiftI (x g : ℂ → Fin 4 → ℝ) (p : ℂ) : AffineSubspace ℝ (Fin 4 → ℝ) :=
  AffineSubspace.mk' (x p) (Submodule.span ℝ {g p})

lemma ContactLiftI_def (x g : ℂ → Fin 4 → ℝ) (p : ℂ) :
    ContactLiftI x g p = AffineSubspace.mk' (x p) (Submodule.span ℝ {g p}) := by rfl

theorem isAffineNullLine_contactLiftI {x g : ℂ → Fin 4 → ℝ} {p : ℂ}
    (hg : IsNormalizedIsoPlaneDir (g p)) : IsAffineNullLine (ContactLiftI x g p) :=
  (isAffineNullLine_def _).mpr
    ⟨x p, g p, ne_zero_of_isNormalizedIsoPlaneDir hg, hg.1, rfl⟩

theorem isNonDegenerateContactI_contactLiftI {x g : ℂ → Fin 4 → ℝ} {p : ℂ}
    (hx : x p ∈ isotropicSpaceSubmodule) (hg : IsNormalizedIsoPlaneDir (g p)) :
    IsNonDegenerateContactI (ContactLiftI x g p) := by
  refine ⟨⟨x p, AffineSubspace.self_mem_mk' _ _, hx⟩, fun hsub ↦ ?_⟩
  have hxg_mem : x p + g p ∈ (ContactLiftI x g p : Set (Fin 4 → ℝ)) := by
    rw [ContactLiftI_def, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
    exact Submodule.subset_span rfl
  have hgI : g p ∈ isotropicSpaceSubmodule := by
    simpa using isotropicSpaceSubmodule.sub_mem (hsub hxg_mem) hx
  exact not_mem_isotropicSpace_of_isNormalizedIsoPlaneDir hg hgI

/-- Regularity predicate for a differentiable non-degenerate contact map `L : U → Z` in `I^3`. -/
def IsDifferentiableContactMapI (L : ℂ → AffineSubspace ℝ (Fin 4 → ℝ)) (U : Set ℂ) : Prop :=
  IsOpen U ∧ (∀ p ∈ U, IsAffineNullLine (L p)) ∧ (∀ p ∈ U, IsNonDegenerateContactI (L p)) ∧
  ∃ x g : ℂ → Fin 4 → ℝ, DifferentiableOn ℝ x U ∧ DifferentiableOn ℝ g U ∧
    (∀ p ∈ U, x p ∈ L p ∧ x p ∈ isotropicSpaceSubmodule) ∧
    (∀ p ∈ U, g p ∈ (L p).direction ∧ IsNormalizedIsoPlaneDir (g p))

lemma isDifferentiableContactMapI_def (L : ℂ → AffineSubspace ℝ (Fin 4 → ℝ)) (U : Set ℂ) :
    IsDifferentiableContactMapI L U ↔ IsOpen U ∧ (∀ p ∈ U, IsAffineNullLine (L p)) ∧
      (∀ p ∈ U, IsNonDegenerateContactI (L p)) ∧
      ∃ x g : ℂ → Fin 4 → ℝ, DifferentiableOn ℝ x U ∧ DifferentiableOn ℝ g U ∧
        (∀ p ∈ U, x p ∈ L p ∧ x p ∈ isotropicSpaceSubmodule) ∧
        (∀ p ∈ U, g p ∈ (L p).direction ∧ IsNormalizedIsoPlaneDir (g p)) := by rfl

/-- Laguerre Legendre contact condition in `I^3`: `L` is differentiable non-degenerate and
`⟨dℓ, g⟩ = 0` for all differentiable sections `ℓ ∈ Γ L` and `g ∈ Γ G`. -/
def IsLegendreContactI (L : ℂ → AffineSubspace ℝ (Fin 4 → ℝ)) (U : Set ℂ) : Prop :=
  IsDifferentiableContactMapI L U ∧
  ∀ ℓ g : ℂ → Fin 4 → ℝ,
    DifferentiableOn ℝ ℓ U → (∀ p ∈ U, ℓ p ∈ L p) →
    DifferentiableOn ℝ g U → (∀ p ∈ U, g p ∈ (L p).direction ∧ g p ≠ 0) →
    ∀ p ∈ U, ∀ X : ℂ, minkowskiInner (fderiv ℝ ℓ p X) (g p) = 0

lemma isLegendreContactI_def (L : ℂ → AffineSubspace ℝ (Fin 4 → ℝ)) (U : Set ℂ) :
    IsLegendreContactI L U ↔ IsDifferentiableContactMapI L U ∧
      ∀ ℓ g : ℂ → Fin 4 → ℝ, DifferentiableOn ℝ ℓ U → (∀ p ∈ U, ℓ p ∈ L p) →
        DifferentiableOn ℝ g U → (∀ p ∈ U, g p ∈ (L p).direction ∧ g p ≠ 0) →
        ∀ p ∈ U, ∀ X : ℂ, minkowskiInner (fderiv ℝ ℓ p X) (g p) = 0 := by rfl

/-- Spacelike immersion `x : U → I^3` on open `U ⊆ ℂ`: differentiable with positive-definite
induced isotropic metric everywhere on `U`. -/
def IsSpacelikeImmersionI (x : ℂ → Fin 4 → ℝ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ DifferentiableOn ℝ x U ∧ (∀ p ∈ U, x p ∈ isotropicSpaceSubmodule) ∧
  ∀ p ∈ U, ∀ X : ℂ, isotropicMetric (fderiv ℝ x p X) (fderiv ℝ x p X) = 0 → X = 0

/-- Coordinate Jacobian characterization of `IsSpacelikeImmersionI`:
`x_u^1 x_v^2 - x_v^1 x_u^2 ≠ 0` everywhere on `U`. -/
theorem isSpacelikeImmersionI_iff_det_ne_zero {x : ℂ → Fin 4 → ℝ} {U : Set ℂ} :
    IsSpacelikeImmersionI x U ↔
      IsOpen U ∧ DifferentiableOn ℝ x U ∧ (∀ p ∈ U, x p ∈ isotropicSpaceSubmodule) ∧
      ∀ p ∈ U,
        fderiv ℝ x p 1 1 * fderiv ℝ x p Complex.I 2 -
          fderiv ℝ x p Complex.I 1 * fderiv ℝ x p 1 2 ≠ 0 := by
  refine and_congr_right fun hU ↦ and_congr_right fun hdiff ↦ and_congr_right fun hxI ↦ ?_
  refine forall₂_congr fun p hp ↦ ?_
  set xu := fderiv ℝ x p 1
  set xv := fderiv ℝ x p Complex.I
  have hlin : ∀ X : ℂ, fderiv ℝ x p X = X.re • xu + X.im • xv := fun X ↦ by
    have hX : X = X.re • (1 : ℂ) + X.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hX, map_add, map_smul, map_smul]
  constructor
  · intro himm hdet
    by_cases hxu : xu 1 = 0 ∧ xu 2 = 0
    · have h0 : isotropicMetric (fderiv ℝ x p 1) (fderiv ℝ x p 1) = 0 := by
        rw [isotropicMetric_def]; simp [xu, hxu.1, hxu.2]
      exact one_ne_zero (himm 1 h0)
    · by_cases hxu1 : xu 1 = 0
      · have hxu2 : xu 2 ≠ 0 := fun h2 ↦ hxu ⟨hxu1, h2⟩
        have hxv1 : xv 1 = 0 := by
          have : -(xv 1 * xu 2) = 0 := by simpa [hxu1] using hdet
          exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_right hxu2
        let X : ℂ := Complex.mk (-xv 2) (xu 2)
        have hX0 : X ≠ 0 := fun h0 ↦ hxu2 (by simpa [X] using congrArg Complex.im h0)
        have him : isotropicMetric (fderiv ℝ x p X) (fderiv ℝ x p X) = 0 := by
          rw [hlin X, isotropicMetric_def]
          simp only [X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxu1, hxv1, mul_zero, add_zero]
          ring
        exact hX0 (himm X him)
      · let X : ℂ := Complex.mk (-xv 1) (xu 1)
        have hX0 : X ≠ 0 := fun h0 ↦ hxu1 (by simpa [X] using congrArg Complex.im h0)
        have him : isotropicMetric (fderiv ℝ x p X) (fderiv ℝ x p X) = 0 := by
          rw [hlin X, isotropicMetric_def]
          simp only [X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : (-xv 1 * xu 1 + xu 1 * xv 1) = 0 := by ring
          have h2 : (-xv 1 * xu 2 + xu 1 * xv 2) = 0 := by linear_combination hdet
          rw [h1, h2]; ring
        exact hX0 (himm X him)
  · intro hdet X hmet
    rw [hlin X, isotropicMetric_def] at hmet
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmet
    have ha : X.re * xu 1 + X.im * xv 1 = 0 := by
      nlinarith [sq_nonneg (X.re * xu 1 + X.im * xv 1),
        sq_nonneg (X.re * xu 2 + X.im * xv 2)]
    have hb : X.re * xu 2 + X.im * xv 2 = 0 := by
      nlinarith [sq_nonneg (X.re * xu 1 + X.im * xv 1),
        sq_nonneg (X.re * xu 2 + X.im * xv 2)]
    have hre : (xu 1 * xv 2 - xv 1 * xu 2) * X.re = 0 := by
      linear_combination xv 2 * ha - xv 1 * hb
    have him : (xu 1 * xv 2 - xv 1 * xu 2) * X.im = 0 := by
      linear_combination -xu 2 * ha + xu 1 * hb
    exact Complex.ext ((mul_eq_zero.mp hre).resolve_left hdet)
      ((mul_eq_zero.mp him).resolve_left hdet)

/-- Canonical lightlike Gauss map `g` reconstructed from a spacelike immersion `x : U → I^3`. -/
noncomputable def lightlikeGaussOfImmersion (x : ℂ → Fin 4 → ℝ) (p : ℂ) : Fin 4 → ℝ :=
  let xu := fderiv ℝ x p 1
  let xv := fderiv ℝ x p Complex.I
  let det := xu 1 * xv 2 - xv 1 * xu 2
  normalizedIsoPlaneDirOfSlopes
    ((xu 0 * xv 2 - xv 0 * xu 2) / (-det))
    ((xv 0 * xu 1 - xu 0 * xv 1) / (-det))

lemma lightlikeGaussOfImmersion_def (x : ℂ → Fin 4 → ℝ) (p : ℂ) :
    lightlikeGaussOfImmersion x p =
      normalizedIsoPlaneDirOfSlopes
        ((fderiv ℝ x p 1 0 * fderiv ℝ x p Complex.I 2 - fderiv ℝ x p Complex.I 0 *
            fderiv ℝ x p 1 2) /
          (-(fderiv ℝ x p 1 1 * fderiv ℝ x p Complex.I 2 - fderiv ℝ x p Complex.I 1 *
              fderiv ℝ x p 1 2)))
        ((fderiv ℝ x p Complex.I 0 * fderiv ℝ x p 1 1 - fderiv ℝ x p 1 0 *
            fderiv ℝ x p Complex.I 1) /
          (-(fderiv ℝ x p 1 1 * fderiv ℝ x p Complex.I 2 - fderiv ℝ x p Complex.I 1 *
              fderiv ℝ x p 1 2))) := by rfl

theorem isNormalizedIsoPlaneDir_lightlikeGaussOfImmersion (x : ℂ → Fin 4 → ℝ) (p : ℂ) :
    IsNormalizedIsoPlaneDir (lightlikeGaussOfImmersion x p) :=
  isNormalizedIsoPlaneDir_ofSlopes _ _

private lemma fderiv_mem_isotropicSpace_of_isSpacelike {x : ℂ → Fin 4 → ℝ} {U : Set ℂ}
    (hx : IsSpacelikeImmersionI x U) {p : ℂ} (hp : p ∈ U) (Y : ℂ) :
    fderiv ℝ x p Y ∈ isotropicSpaceSubmodule := by
  have hdf := hx.2.1.differentiableAt (hx.1.mem_nhds hp)
  have h0 : (fun q ↦ x q 0 - x q 3) =ᶠ[nhds p] (fun _ ↦ (0 : ℝ)) :=
    Filter.eventually_of_mem (hx.1.mem_nhds hp) fun q hq ↦
      sub_eq_zero.mpr ((mem_isotropicSpaceSubmodule_iff_coord (x q)).mp (hx.2.2.1 q hq))
  have hd0 := ((hasFDerivAt_pi'.mp hdf.hasFDerivAt 0).sub
    (hasFDerivAt_pi'.mp hdf.hasFDerivAt 3)).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p).congr_of_eventuallyEq h0)
  rw [mem_isotropicSpaceSubmodule_iff_coord]
  have hY := congrArg (fun φ : ℂ →L[ℝ] ℝ ↦ φ Y) hd0
  simp only [sub_apply, zero_apply] at hY
  exact sub_eq_zero.mp hY

/-- The reconstructed lightlike Gauss map `g` of a spacelike immersion `x` satisfies `⟨dx, g⟩ = 0`
and is uniquely characterized by `IsNormalizedIsoPlaneDir (g p)` and `∀ X, ⟨dx_p(X), g p⟩ = 0`. -/
theorem minkowskiInner_fderiv_lightlikeGaussOfImmersion {x : ℂ → Fin 4 → ℝ} {U : Set ℂ}
    (hx : IsSpacelikeImmersionI x U) {p : ℂ} (hp : p ∈ U) :
    ∀ X : ℂ, minkowskiInner (fderiv ℝ x p X) (lightlikeGaussOfImmersion x p) = 0 := by
  have hdet := ((isSpacelikeImmersionI_iff_det_ne_zero.mp hx).2.2.2 p hp)
  have h10 := (mem_isotropicSpaceSubmodule_iff_coord _).mp
    (fderiv_mem_isotropicSpace_of_isSpacelike hx hp 1)
  have hI0 := (mem_isotropicSpaceSubmodule_iff_coord _).mp
    (fderiv_mem_isotropicSpace_of_isSpacelike hx hp Complex.I)
  set xu := fderiv ℝ x p 1
  set xv := fderiv ℝ x p Complex.I
  set g := lightlikeGaussOfImmersion x p
  have hden : -(xu 1 * xv 2 - xv 1 * xu 2) ≠ 0 := neg_ne_zero.mpr hdet
  have hg_norm := isNormalizedIsoPlaneDir_lightlikeGaussOfImmersion x p
  have h3 : g 3 - g 0 = 1 := by
    have := hg_norm.2; rwa [minkowskiInner_pointSphereComplexI_right] at this
  have hg1 : g 1 = (xu 0 * xv 2 - xv 0 * xu 2) / -(xu 1 * xv 2 - xv 1 * xu 2) := rfl
  have hg2 : g 2 = (xv 0 * xu 1 - xu 0 * xv 1) / -(xu 1 * xv 2 - xv 1 * xu 2) := rfl
  have hgu : minkowskiInner xu g = 0 ∧ minkowskiInner xv g = 0 := by
    have step : ∀ (w : Fin 4 → ℝ), w 0 = w 3 →
        (w 0 + w 1 * g 1 + w 2 * g 2) * -(xu 1 * xv 2 - xv 1 * xu 2) = 0 →
        minkowskiInner w g = 0 := fun w hw0 hmul ↦ by
      rw [minkowskiInner_apply]
      have hid : -w 0 * g 0 + w 1 * g 1 + w 2 * g 2 + w 3 * g 3 =
          w 0 * (g 3 - g 0) + w 1 * g 1 + w 2 * g 2 := by rw [hw0]; ring
      rw [hid, h3, mul_one]
      exact (mul_eq_zero.mp hmul).resolve_right hden
    refine ⟨step xu h10 ?_, step xv hI0 ?_⟩ <;>
      · rw [hg1, hg2]; simp only [add_mul, mul_assoc, div_mul_cancel₀ _ hden]; ring
  obtain ⟨hgu1, hgu2⟩ := hgu
  intro X
  have hX : X = X.re • (1 : ℂ) + X.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [hX, map_add, map_smul, map_smul]
  rw [minkowskiInner_apply] at hgu1 hgu2 ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination X.re * hgu1 + X.im * hgu2

/-- Uniqueness of the lightlike Gauss vector for a spacelike immersion. -/
theorem eq_lightlikeGaussOfImmersion {x : ℂ → Fin 4 → ℝ} {U : Set ℂ}
    (hx : IsSpacelikeImmersionI x U) {p : ℂ} (hp : p ∈ U) {g0 : Fin 4 → ℝ}
    (hg0_norm : IsNormalizedIsoPlaneDir g0)
    (hg0_orth : ∀ X : ℂ, minkowskiInner (fderiv ℝ x p X) g0 = 0) :
    g0 = lightlikeGaussOfImmersion x p := by
  have hdet := ((isSpacelikeImmersionI_iff_det_ne_zero.mp hx).2.2.2 p hp)
  have horth1 := minkowskiInner_fderiv_lightlikeGaussOfImmersion hx hp 1
  have horthI := minkowskiInner_fderiv_lightlikeGaussOfImmersion hx hp Complex.I
  have h01 := hg0_orth 1
  have h0I := hg0_orth Complex.I
  have h10 := (mem_isotropicSpaceSubmodule_iff_coord _).mp
    (fderiv_mem_isotropicSpace_of_isSpacelike hx hp 1)
  have hI0 := (mem_isotropicSpaceSubmodule_iff_coord _).mp
    (fderiv_mem_isotropicSpace_of_isSpacelike hx hp Complex.I)
  set xu := fderiv ℝ x p 1
  set xv := fderiv ℝ x p Complex.I
  set g := lightlikeGaussOfImmersion x p
  have hg_norm := isNormalizedIsoPlaneDir_lightlikeGaussOfImmersion x p
  have hdiff1 : xu 1 * (g0 1 - g 1) + xu 2 * (g0 2 - g 2) = 0 := by
    rw [minkowskiInner_apply] at h01 horth1
    have hg03 := (isNormalizedIsoPlaneDir_iff_coords g0).mp hg0_norm
    have hg3 := (isNormalizedIsoPlaneDir_iff_coords g).mp hg_norm
    linear_combination h01 - horth1 + (g0 0 - g 0) * h10 - xu 3 * (hg03.1 - hg3.1)
  have hdiff2 : xv 1 * (g0 1 - g 1) + xv 2 * (g0 2 - g 2) = 0 := by
    rw [minkowskiInner_apply] at h0I horthI
    have hg03 := (isNormalizedIsoPlaneDir_iff_coords g0).mp hg0_norm
    have hg3 := (isNormalizedIsoPlaneDir_iff_coords g).mp hg_norm
    linear_combination h0I - horthI + (g0 0 - g 0) * hI0 - xv 3 * (hg03.1 - hg3.1)
  have h1 : g0 1 = g 1 := by
    have hmul : (xu 1 * xv 2 - xv 1 * xu 2) * (g0 1 - g 1) = 0 := by
      linear_combination xv 2 * hdiff1 - xu 2 * hdiff2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hdet)
  have h2 : g0 2 = g 2 := by
    have hmul : (xu 1 * xv 2 - xv 1 * xu 2) * (g0 2 - g 2) = 0 := by
      linear_combination -xv 1 * hdiff1 + xu 1 * hdiff2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hdet)
  have hg_eq : g = normalizedIsoPlaneDirOfSlopes (g 1) (g 2) :=
    eq_normalizedIsoPlaneDirOfSlopes hg_norm
  rw [eq_normalizedIsoPlaneDirOfSlopes hg0_norm, hg_eq, h1, h2]

/-- **Lemma `lemm:lightlikeGauss`**: if `x` is the surface recovered from a Legendre contact map
`L : U → Z` in `I^3` (or `ContactLiftI x g` is Legendre), then `⟨dx, g⟩ = 0` everywhere on `U`. -/
theorem minkowskiInner_fderiv_eq_zero_of_isLegendreContactI
    {x g : ℂ → Fin 4 → ℝ} {U : Set ℂ}
    (hleg : IsLegendreContactI (ContactLiftI x g) U)
    (hx_diff : DifferentiableOn ℝ x U)
    (hg_diff : DifferentiableOn ℝ g U)
    (hg_norm : ∀ p ∈ U, IsNormalizedIsoPlaneDir (g p)) :
    ∀ p ∈ U, ∀ X : ℂ, minkowskiInner (fderiv ℝ x p X) (g p) = 0 := by
  intro p hp X
  exact hleg.2 x g hx_diff (fun q _ ↦ AffineSubspace.self_mem_mk' _ _) hg_diff
    (fun q hq ↦ ⟨by rw [ContactLiftI_def, AffineSubspace.direction_mk']; exact
      Submodule.subset_span rfl, ne_zero_of_isNormalizedIsoPlaneDir (hg_norm q hq)⟩) p hp X

private lemma hasFDerivAt_minkowskiInnerI {u v : ℂ → Fin 4 → ℝ} {u' v' : ℂ →L[ℝ] (Fin 4 → ℝ)}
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
  · simp only [D, proj, FunLike.coe_add, FunLike.coe_neg, FunLike.coe_smul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, minkowskiInner_apply]
    ring

/-- Equivalence characterizing when `ContactLiftI x g` is a Legendre contact map in `I^3`. -/
theorem isLegendreContactI_contactLiftI_iff {x g : ℂ → Fin 4 → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hx_diff : DifferentiableOn ℝ x U) (hg_diff : DifferentiableOn ℝ g U)
    (hx_mem : ∀ p ∈ U, x p ∈ isotropicSpaceSubmodule)
    (hg_norm : ∀ p ∈ U, IsNormalizedIsoPlaneDir (g p)) :
    IsLegendreContactI (ContactLiftI x g) U ↔
      ∀ p ∈ U, ∀ X : ℂ, minkowskiInner (fderiv ℝ x p X) (g p) = 0 := by
  constructor
  · intro hleg
    exact minkowskiInner_fderiv_eq_zero_of_isLegendreContactI hleg hx_diff hg_diff hg_norm
  · intro horth
    refine ⟨⟨hU, fun p hp ↦ isAffineNullLine_contactLiftI (hg_norm p hp),
      fun p hp ↦ isNonDegenerateContactI_contactLiftI (hx_mem p hp) (hg_norm p hp),
      x, g, hx_diff, hg_diff, fun p hp ↦ ⟨AffineSubspace.self_mem_mk' _ _, hx_mem p hp⟩,
      fun p hp ↦ ⟨by rw [ContactLiftI_def, AffineSubspace.direction_mk']; exact
        Submodule.subset_span rfl, hg_norm p hp⟩⟩, ?_⟩
    intro ℓ g' hℓ_diff hℓ_mem _ hg'_mem p hp X
    have hα_ev : ∀ q ∈ U, ∃ α : ℝ, ℓ q = x q + α • g q := fun q hq ↦ by
      have hm := hℓ_mem q hq
      rw [ContactLiftI_def, AffineSubspace.mem_mk', vsub_eq_sub,
        Submodule.mem_span_singleton] at hm
      obtain ⟨α, hα⟩ := hm
      exact ⟨α, eq_add_of_sub_eq' hα.symm⟩
    let αfun : ℂ → ℝ := fun q ↦ minkowskiInner (ℓ q - x q) pointSphereComplexI
    have hℓ_eq : ∀ q ∈ U, ℓ q = x q + αfun q • g q := fun q hq ↦ by
      obtain ⟨α, hα⟩ := hα_ev q hq
      have hα_val : αfun q = α := by
        simp only [αfun, hα, add_sub_cancel_left]
        rw [minkowskiInner_pointSphereComplexI_right, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul]
        have h30 : g q 3 - g q 0 = 1 := by
          have := (hg_norm q hq).2; rwa [minkowskiInner_pointSphereComplexI_right] at this
        linear_combination α * h30
      rwa [hα_val]
    have hα_diff : DifferentiableAt ℝ αfun p := by
      have hdℓ := (hℓ_diff.differentiableAt (hU.mem_nhds hp)).hasFDerivAt
      have hdx := (hx_diff.differentiableAt (hU.mem_nhds hp)).hasFDerivAt
      have hsub := hdℓ.sub hdx
      have h3 := hasFDerivAt_pi'.mp hsub 3
      have h0 := hasFDerivAt_pi'.mp hsub 0
      have hdiff_sub := (h3.sub h0).differentiableAt
      have heq_fn : αfun = fun q ↦ (ℓ q 3 - x q 3) - (ℓ q 0 - x q 0) := by
        ext q; simp only [αfun, minkowskiInner_pointSphereComplexI_right, Pi.sub_apply]
      rw [heq_fn]; exact hdiff_sub
    have hℓ_ev : ℓ =ᶠ[nhds p] (fun q ↦ x q + αfun q • g q) :=
      Filter.eventually_of_mem (hU.mem_nhds hp) hℓ_eq
    have hdx := (hx_diff.differentiableAt (hU.mem_nhds hp)).hasFDerivAt
    have hdg := (hg_diff.differentiableAt (hU.mem_nhds hp)).hasFDerivAt
    have hdℓ_deriv : HasFDerivAt (fun q ↦ x q + αfun q • g q)
        (fderiv ℝ x p + (αfun p • fderiv ℝ g p + (fderiv ℝ αfun p).smulRight (g p))) p :=
      hdx.add (hα_diff.hasFDerivAt.smul hdg)
    have hdg_orth : minkowskiInner (fderiv ℝ g p X) (g p) = 0 := by
      obtain ⟨D, hD, hD_apply⟩ := hasFDerivAt_minkowskiInnerI hdg hdg
      have hconst : (fun q ↦ minkowskiInner (g q) (g q)) =ᶠ[nhds p] (fun _ ↦ (0 : ℝ)) :=
        Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq ↦ (hg_norm q hq).1
      have hD0 := hD.unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p).congr_of_eventuallyEq hconst)
      have hX := hD_apply X
      rw [hD0, zero_apply, minkowskiInner_comm (g p)] at hX
      linarith
    have hgp : g' p ∈ (ContactLiftI x g p).direction := (hg'_mem p hp).1
    rw [ContactLiftI_def, AffineSubspace.direction_mk', Submodule.mem_span_singleton] at hgp
    obtain ⟨t, ht⟩ := hgp
    rw [hℓ_ev.fderiv_eq, hdℓ_deriv.fderiv, ← ht]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply]
    have hgnull := (hg_norm p hp).1
    have hdxo := horth p hp X
    rw [minkowskiInner_apply] at hgnull hdxo hdg_orth ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination t * hdxo + t * (fderiv ℝ αfun p X) * hgnull + t * αfun p * hdg_orth

end SurfacesI

/-! ### 6. Origin-Fixing Isometries of `I^3` in `SO(3, 1)` (`lemm:spPlanes`) -/

section OriginIsometriesI

/-- The proper Lorentz orthogonal group `SO(3, 1)` of `L^4`. -/
abbrev SO31 : Type := PseudoEuclidean.minkowskiBilin.specialIsometryGroup

/-- Subgroup of `SO(3, 1)` consisting of proper Lorentz isometries fixing `p`. -/
def originIsometriesI : Subgroup SO31 where
  carrier := {A : SO31 | (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) pointSphereComplexI =
    pointSphereComplexI}
  one_mem' := rfl
  mul_mem' {A B} hA hB := by
    change (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ))
      ((B : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) pointSphereComplexI) = pointSphereComplexI
    rw [hB, hA]
  inv_mem' {A} hA := by
    change (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)).symm pointSphereComplexI = pointSphereComplexI
    exact (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)).symm_apply_eq.mpr hA.symm

@[simp] lemma mem_originIsometriesI_iff (A : SO31) :
    A ∈ originIsometriesI ↔
      (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) pointSphereComplexI = pointSphereComplexI := by rfl

theorem specialIsometryGroup_preserve_minkowskiInner (A : SO31) (x y : Fin 4 → ℝ) :
    minkowskiInner ((A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) x)
      ((A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) y) = minkowskiInner x y :=
  (LinearMap.BilinForm.mem_isometryGroup_iff.mp
    ((LinearMap.BilinForm.mem_specialIsometryGroup_iff.mp A.2).1)) x y

theorem originIsometriesI_mem_isotropicSpace_iff {A : SO31} (hA : A ∈ originIsometriesI)
    (x : Fin 4 → ℝ) :
    (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) x ∈ isotropicSpaceSubmodule ↔
      x ∈ isotropicSpaceSubmodule := by
  have hfix := (mem_originIsometriesI_iff A).mp hA
  rw [mem_isotropicSpaceSubmodule_iff, mem_isotropicSpaceSubmodule_iff]
  conv_lhs => rw [← hfix]
  rw [specialIsometryGroup_preserve_minkowskiInner]

theorem originIsometriesI_preserve_isNormalizedIsoPlaneDir {A : SO31} (hA : A ∈ originIsometriesI)
    (g : Fin 4 → ℝ) :
    IsNormalizedIsoPlaneDir ((A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) g) ↔
      IsNormalizedIsoPlaneDir g := by
  have hfix := (mem_originIsometriesI_iff A).mp hA
  rw [isNormalizedIsoPlaneDir_def, isNormalizedIsoPlaneDir_def]
  conv_lhs => rw [← hfix]
  rw [specialIsometryGroup_preserve_minkowskiInner, specialIsometryGroup_preserve_minkowskiInner]

theorem originIsometriesI_map_orientedPlaneI {A : SO31} (hA : A ∈ originIsometriesI)
    (g : Fin 4 → ℝ) (q : ℝ) :
    (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) '' orientedPlaneI g q =
      orientedPlaneI ((A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) g) q := by
  let f : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) := A
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_orientedPlaneI_iff] at hx ⊢
    exact ⟨by rw [specialIsometryGroup_preserve_minkowskiInner]; exact hx.1,
      (originIsometriesI_mem_isotropicSpace_iff hA x).mpr hx.2⟩
  · intro hy
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    rw [mem_orientedPlaneI_iff] at hy ⊢
    refine ⟨?_, (originIsometriesI_mem_isotropicSpace_iff hA (f.symm y)).mp
      (by simpa [f] using hy.2)⟩
    have hin := specialIsometryGroup_preserve_minkowskiInner A (f.symm y) g
    rw [← hin, f.apply_symm_apply]; exact hy.1

private noncomputable def nullShearLinearEquiv (c₁ c₂ : ℝ) : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := ![x 0 + c₁ * x 1 + c₂ * x 2 + (c₁ ^ 2 + c₂ ^ 2) / 2 * (x 0 - x 3),
    x 1 + c₁ * (x 0 - x 3), x 2 + c₂ * (x 0 - x 3),
    x 3 + c₁ * x 1 + c₂ * x 2 + (c₁ ^ 2 + c₂ ^ 2) / 2 * (x 0 - x 3)]
  invFun y := ![y 0 - c₁ * y 1 - c₂ * y 2 + (c₁ ^ 2 + c₂ ^ 2) / 2 * (y 0 - y 3),
    y 1 - c₁ * (y 0 - y 3), y 2 - c₂ * (y 0 - y 3),
    y 3 - c₁ * y 1 - c₂ * y 2 + (c₁ ^ 2 + c₂ ^ 2) / 2 * (y 0 - y 3)]
  left_inv x := by ext i; fin_cases i <;> simp <;> ring
  right_inv y := by ext i; fin_cases i <;> simp <;> ring
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

/-- Explicit null-shear origin-fixing isometry in `SO(3, 1)` sending `p̃` to the normalized plane
direction with slopes `(-c₁, -c₂)`. -/
noncomputable def nullShearIso (c₁ c₂ : ℝ) : SO31 := by
  refine ⟨nullShearLinearEquiv c₁ c₂, ?_⟩
  rw [LinearMap.BilinForm.mem_specialIsometryGroup_iff,
    LinearMap.BilinForm.mem_isometryGroup_iff]
  refine ⟨fun u v ↦ ?_, ?_⟩
  · rw [minkowskiBilin_def, signedBilinForm_apply, signedBilinForm_apply, Fin.sum_univ_four,
      Fin.sum_univ_four]
    simp only [minkowski13Sign_zero, minkowski13Sign_one, minkowski13Sign_two,
      minkowski13Sign_three]
    dsimp [nullShearLinearEquiv]
    ring
  · ext
    rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 4))]
    have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))
        (nullShearLinearEquiv c₁ c₂ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
        Matrix.of ![![1 + (c₁ ^ 2 + c₂ ^ 2) / 2, c₁, c₂, -(c₁ ^ 2 + c₂ ^ 2) / 2],
                    ![c₁, 1, 0, -c₁],
                    ![c₂, 0, 1, -c₂],
                    ![(c₁ ^ 2 + c₂ ^ 2) / 2, c₁, c₂, 1 - (c₁ ^ 2 + c₂ ^ 2) / 2]] := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      fin_cases i <;> fin_cases j <;>
        simp [nullShearLinearEquiv, Pi.basisFun_apply] <;> ring
    rw [hmat, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove,
      Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    norm_num
    ring

theorem nullShearIso_mem_originIsometriesI (c₁ c₂ : ℝ) :
    nullShearIso c₁ c₂ ∈ originIsometriesI := by
  rw [mem_originIsometriesI_iff]
  ext i; fin_cases i <;> simp [nullShearIso, nullShearLinearEquiv]

theorem nullShearIso_apply_complementaryNullI (c₁ c₂ : ℝ) :
    (nullShearIso c₁ c₂ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) complementaryNullI =
      normalizedIsoPlaneDirOfSlopes (-c₁) (-c₂) := by
  ext i; fin_cases i <;> simp [nullShearIso, nullShearLinearEquiv] <;> ring

/-- **Lemma `lemm:spPlanes`**: Up to origin-fixing isometries in `SO(3, 1)`, there is only one
spacelike plane through the origin in `I^3`. -/
theorem exists_originIsometriesI_map_orientedPlaneI_eq {g₁ g₂ : Fin 4 → ℝ}
    (hg₁ : IsNormalizedIsoPlaneDir g₁) (hg₂ : IsNormalizedIsoPlaneDir g₂) :
    ∃ A ∈ originIsometriesI,
      (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) '' orientedPlaneI g₁ 0 = orientedPlaneI g₂ 0 := by
  let A₁ := nullShearIso (-g₁ 1) (-g₁ 2)
  let A₂ := nullShearIso (-g₂ 1) (-g₂ 2)
  have hA₁ : A₁ ∈ originIsometriesI := nullShearIso_mem_originIsometriesI _ _
  have hA₂ : A₂ ∈ originIsometriesI := nullShearIso_mem_originIsometriesI _ _
  have hmap₁ : (A₁ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) complementaryNullI = g₁ := by
    rw [nullShearIso_apply_complementaryNullI, neg_neg, neg_neg]
    exact (eq_normalizedIsoPlaneDirOfSlopes hg₁).symm
  have hmap₂ : (A₂ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) complementaryNullI = g₂ := by
    rw [nullShearIso_apply_complementaryNullI, neg_neg, neg_neg]
    exact (eq_normalizedIsoPlaneDirOfSlopes hg₂).symm
  refine ⟨A₂ * A₁⁻¹, originIsometriesI.mul_mem hA₂ (originIsometriesI.inv_mem hA₁), ?_⟩
  rw [originIsometriesI_map_orientedPlaneI (originIsometriesI.mul_mem hA₂
    (originIsometriesI.inv_mem hA₁))]
  congr 1
  change (A₂ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ))
    ((A₁ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)).symm g₁) = g₂
  have hsymm : (A₁ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)).symm g₁ = complementaryNullI :=
    (LinearEquiv.symm_apply_eq _).mpr hmap₁.symm
  rw [hsymm, hmap₂]

end OriginIsometriesI

/-! ### 7. Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete witness of an oriented isotropic sphere, tangent spacelike plane at `(0, 1, 0, 0)`,
and non-identity origin-fixing isometry in `SO(3, 1)`. -/
theorem exists_isotropicLaguerre_contact_and_isometry_witness :
    ∃ (s g x : Fin 4 → ℝ) (q : ℝ) (A : SO31),
      s ∉ isotropicSpaceSubmodule ∧ IsNormalizedIsoPlaneDir g ∧
      s ∈ isotropicHyperplane g q ∧ x ∈ orientedSphereI s ∩ orientedPlaneI g q ∧
      A ∈ originIsometriesI ∧ A ≠ 1 := by
  let g0 : Fin 4 → ℝ := normalizedIsoPlaneDirOfSlopes (-1) 0
  let x0 : Fin 4 → ℝ := isotropicVec ![1 / 2, 1, 0]
  let A0 : SO31 := nullShearIso 1 0
  refine ⟨complementaryNullI, g0, x0, -(1 / 2 : ℝ), A0, complementaryNullI_notMem_isotropicSpace,
    isNormalizedIsoPlaneDir_ofSlopes _ _, ?_, ⟨?_, ?_⟩, nullShearIso_mem_originIsometriesI 1 0, ?_⟩
  · rw [mem_isotropicHyperplane_iff, minkowskiInner_apply]
    simp [g0]
  · rw [mem_unitIsotropicSphere_origin_iff]
    refine ⟨isotropicVec_mem _, ?_⟩; simp [x0]
  · rw [mem_orientedPlaneI_norm_iff_coords (isNormalizedIsoPlaneDir_ofSlopes (-1) 0).2]
    refine ⟨(mem_isotropicSpaceSubmodule_iff_coord x0).mp (isotropicVec_mem _), ?_⟩
    simp [x0]; norm_num
  · intro h1
    have hval := congrArg (fun B : SO31 ↦
      (B : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) complementaryNullI 1) h1
    rw [nullShearIso_apply_complementaryNullI] at hval
    simp [normalizedIsoPlaneDirOfSlopes_one] at hval

end Witnesses

end

end Papers.arxiv_2303_13677
