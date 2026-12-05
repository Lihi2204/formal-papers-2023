module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Hauch, Claudia Redenbach,
   "Mathematical morphology on directional data", arXiv:2311.10639 (v1),
   https://arxiv.org/abs/2311.10639v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.GreatSubsphere
public import PaperLib.Geometry.Sphere.Slerp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Frame

import PaperLib.Geometry.Convex.OrthogonalGroup
import PaperLib.Geometry.Sphere.ColatitudeChart
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Directional Data, Spherical Coordinates, Fisher Median, and Angular Projection Depth

Formalization of Sections 2.1 and 2.4–2.6 of Konstantin Hauch and Claudia Redenbach,
*Mathematical morphology on directional data*, `arXiv:2311.10639v1`, under standard Lean axioms:

* **Unit sphere, $\mathrm{SO}(d)$ action, cross product, and great circles**: `UnitSphere d`,
  `soAct`, `soLinearIsometryEquiv`, `soSphereAct`, `cross3`, `greatCircle3D`, `greatCircleSpan`,
  and `Metric.IsGreatSubsphere 1 1` characterizations.
* **Spherical coordinates on $\mathcal{S}^2$ and North-Pole alignment**: `sphericalCoordVec`,
  `sphericalCoord` in `(φ, θ)` order (longitude first, colatitude second), `northPole3`,
  `colatitude`, `longitude`, round-trip recovery, and `alignToNorthPole`.
* **Fisher spherical median, modal class $\mathcal{F}_\mu$, and von Mises–Fisher witness**:
  `fisherExpectedAngle`, `IsUniqueFisherMedian`, `sphereSurfaceMeasure`, `IsModalSphericalDist`,
  and `vonMisesFisherMeasure μ κ` (`0 < κ`).
* **Minimizing geodesics, statistical depth, and angular projection depth**:
  `IsUnitSphereMinGeodesic` (`Metric.slerp` uniqueness for `x ≠ -μ`, antipodal non-uniqueness for
  `2 ≤ d`), `IsSphericalStatisticalDepth`, `angularProjDepth`, `distAngularProjDepth`,
  `empiricalFisherObj`, `IsEmpiricalFisherMedian`, and `empiricalAngularProjDepth`.

## Main declarations

* `Papers.arxiv_2311_10639.UnitSphere`, `soAct`, `soLinearIsometryEquiv`, `soSphereAct`,
  `cross3`, `greatCircle3D`, `greatCircleSpan`
* `Papers.arxiv_2311_10639.sphericalCoordVec`, `sphericalCoord`, `northPole3`, `colatitude`,
  `longitude`, `alignToNorthPole`
* `Papers.arxiv_2311_10639.fisherExpectedAngle`, `IsUniqueFisherMedian`,
  `sphereSurfaceMeasure`, `IsModalSphericalDist`, `vonMisesFisherMeasure`
* `Papers.arxiv_2311_10639.IsUnitSphereMinGeodesic`, `IsSphericalStatisticalDepth`,
  `angularProjDepth`, `distAngularProjDepth`, `isSphericalStatisticalDepth_distAngularProjDepth`,
  `empiricalFisherObj`, `IsEmpiricalFisherMedian`, `empiricalAngularProjDepth`

## Source correspondence

* Section 2.1 (`templateArxiv.tex`, lines 196–221): `UnitSphere`, `soAct`, `soSphereAct`, `cross3`,
  `greatCircle3D`, `greatCircleSpan`, `greatCircle3D_eq_greatCircleSpan`,
  `isGreatSubsphere_greatCircle3D`.
* Section 2.4 (`templateArxiv.tex`, lines 393–410, `eq:spherical coordinates`) & Section 3 (609):
  `sphericalCoordVec`, `sphericalCoord`, `northPole3`, `colatitude`, `longitude`,
  `sphericalCoord_longitude_colatitude`, `colatitude_sphericalCoord`, `longitude_sphericalCoord`,
  `alignToNorthPole`, `soSphereAct_alignToNorthPole`.
* Section 2.5 (`templateArxiv.tex`, lines 444–473, `def:depth_sphere`): `fisherExpectedAngle`,
  `IsUniqueFisherMedian`, `sphereSurfaceMeasure`, `IsModalSphericalDist`, `vonMisesFisherMeasure`,
  `isModalSphericalDist_vonMisesFisherMeasure`, `IsUnitSphereMinGeodesic`,
  `IsSphericalStatisticalDepth`.
* Section 2.6 (`templateArxiv.tex`, lines 478–505, `eq:D_proj`,
  `eq:empirical Fisher spherical median`): `angularProjDepth`, `distAngularProjDepth`,
  `isSphericalStatisticalDepth_distAngularProjDepth`, `empiricalFisherObj`,
  `IsEmpiricalFisherMedian`, `exists_isEmpiricalFisherMedian`, `empiricalAngularProjDepth`.

## Formalization Notes

* In `arXiv:2311.10639v1`, Definition 2.1 (`def:depth_sphere`, Property 3, line 462) writes
  "for the unique geodesic $c : [0, 1] \to \mathcal{S}^{d-1}$ with $c(0) = \mu$, $c(1) = x$",
  whereas line 470 reads "along any geodesic starting at $\mu$". On $\mathcal{S}^{d-1}$ for
  $d \ge 2$, the minimizing geodesic is unique when $x \ne -\mu$
  (`isUnitSphereMinGeodesic_unique`), while at $x = -\mu$ there are distinct minimizing geodesics
  (`exists_ne_isUnitSphereMinGeodesic_antipode`). Property 3 is modeled universally over
  minimizing geodesic segments `c` from `μ` to `x`.
-/

public section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2311_10639

/-! ### 1. Unit Sphere, $\mathrm{SO}(d)$ Action, Cross Product, and Great Circles -/

/-- The $(d - 1)$-dimensional unit sphere $\mathcal{S}^{d-1} = \{x \in \mathbb{R}^d : \|x\|_2 = 1\}$
in `EuclideanSpace ℝ (Fin d)`. -/
abbrev UnitSphere (d : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-- For `1 ≤ d`, the unit sphere `UnitSphere d` is nonempty. -/
theorem nonempty_unitSphere {d : ℕ} (hd : 1 ≤ d) : Nonempty (UnitSphere d) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  exact ⟨⟨EuclideanSpace.basisFun (Fin d) ℝ i₀,
    mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i₀)⟩⟩

private theorem coe_unitSphere_ne_zero {d : ℕ} (x : UnitSphere d) :
    (x : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
  intro h
  have hn : ‖(x : EuclideanSpace ℝ (Fin d))‖ = 1 := norm_eq_of_mem_sphere x
  rw [h, norm_zero] at hn; exact zero_ne_one hn

private theorem inner_euclidean_eq_dotProduct {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Intrinsic spherical distance on `UnitSphere d` equals `Real.arccos` of the Euclidean inner
product. -/
theorem sphericalDist_unitSphere_eq_arccos_inner {d : ℕ} (x y : UnitSphere d) :
    sphericalDist 1 x y =
      Real.arccos ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫ := by
  rw [sphericalDist_one, InnerProductGeometry.angle,
    norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one, div_one]

/-- Standard linear action of `A ∈ SO(d)` on `EuclideanSpace ℝ (Fin d)` by matrix-vector
multiplication. -/
@[expose] def soAct {d : ℕ} (A : specialOrthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((A : Matrix (Fin d) (Fin d) ℝ) *ᵥ x.ofLp)

/-- Definitional unfolding of `soAct`. -/
theorem soAct_def {d : ℕ} (A : specialOrthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    soAct A x = WithLp.toLp 2 ((A : Matrix (Fin d) (Fin d) ℝ) *ᵥ x.ofLp) := rfl

/-- The identity matrix in $\mathrm{SO}(d)$ acts trivially on `EuclideanSpace ℝ (Fin d)`. -/
@[simp] theorem soAct_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    soAct (1 : specialOrthogonalGroup (Fin d) ℝ) x = x := by simp [soAct]

/-- Compatibility of `soAct` with group multiplication in $\mathrm{SO}(d)$. -/
theorem soAct_mul {d : ℕ} (A B : specialOrthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    soAct (A * B) x = soAct A (soAct B x) := by simp [soAct, Matrix.mulVec_mulVec]

/-- Left-inverse cancellation for `soAct`. -/
@[simp] theorem soAct_inv_soAct {d : ℕ} (A : specialOrthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    soAct A⁻¹ (soAct A x) = x := by rw [← soAct_mul, inv_mul_cancel, soAct_one]

/-- Right-inverse cancellation for `soAct`. -/
@[simp] theorem soAct_soAct_inv {d : ℕ} (A : specialOrthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    soAct A (soAct A⁻¹ x) = x := by rw [← soAct_mul, mul_inv_cancel, soAct_one]

/-- Rotations in $\mathrm{SO}(d)$ preserve the real inner product on `EuclideanSpace ℝ (Fin d)`. -/
@[simp] theorem inner_soAct {d : ℕ} (A : specialOrthogonalGroup (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ⟪soAct A x, soAct A y⟫ = ⟪x, y⟫ := by
  let _ : StarRing ℝ := starRingOfComm
  have horth : (A : Matrix (Fin d) (Fin d) ℝ)ᵀ * (A : Matrix (Fin d) (Fin d) ℝ) = 1 := A.2.1.1
  rw [inner_euclidean_eq_dotProduct, inner_euclidean_eq_dotProduct, soAct, soAct]
  change ((A : Matrix (Fin d) (Fin d) ℝ) *ᵥ x.ofLp) ⬝ᵥ
      ((A : Matrix (Fin d) (Fin d) ℝ) *ᵥ y.ofLp) = x.ofLp ⬝ᵥ y.ofLp
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, horth, Matrix.vecMul_one]

/-- Rotations in $\mathrm{SO}(d)$ preserve the Euclidean norm. -/
@[simp] theorem norm_soAct {d : ℕ} (A : specialOrthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖soAct A x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_soAct]

/-- Bundled linear isometric equivalence of `EuclideanSpace ℝ (Fin d)` induced by `A ∈ SO(d)`. -/
@[expose] def soLinearIsometryEquiv {d : ℕ} (A : specialOrthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := soAct A
  map_add' x y := by ext i; simp [soAct, Matrix.mulVec_add]
  map_smul' c x := by ext i; simp [soAct, Matrix.mulVec_smul]
  invFun := soAct A⁻¹
  left_inv := soAct_inv_soAct A
  right_inv := soAct_soAct_inv A
  norm_map' := norm_soAct A

/-- Coercing `soLinearIsometryEquiv A` to a function recovers `soAct A`. -/
@[simp] theorem coe_soLinearIsometryEquiv {d : ℕ} (A : specialOrthogonalGroup (Fin d) ℝ) :
    (soLinearIsometryEquiv A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      soAct A := rfl

/-- The action `soAct A` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop] theorem continuous_soAct {d : ℕ} (A : specialOrthogonalGroup (Fin d) ℝ) :
    Continuous (soAct A) := (soLinearIsometryEquiv A).continuous

/-- Induced action of `A ∈ SO(d)` on the unit sphere `UnitSphere d`. -/
@[expose] def soSphereAct {d : ℕ} (A : specialOrthogonalGroup (Fin d) ℝ)
    (x : UnitSphere d) : UnitSphere d :=
  ⟨soAct A x, by rw [mem_sphere_zero_iff_norm, norm_soAct]; exact norm_eq_of_mem_sphere x⟩

/-- Definitional unfolding of `soSphereAct`. -/
theorem soSphereAct_def {d : ℕ} (A : specialOrthogonalGroup (Fin d) ℝ) (x : UnitSphere d) :
    soSphereAct A x = ⟨soAct A x,
      by rw [mem_sphere_zero_iff_norm, norm_soAct]; exact norm_eq_of_mem_sphere x⟩ := rfl

/-- Ambient coercion of `soSphereAct A x` equals `soAct A x`. -/
@[simp] theorem coe_soSphereAct {d : ℕ} (A : specialOrthogonalGroup (Fin d) ℝ) (x : UnitSphere d) :
    (soSphereAct A x : EuclideanSpace ℝ (Fin d)) = soAct A x := rfl

private theorem soSphereAct_eq_toHomeomorphSphere {d : ℕ}
    (A : specialOrthogonalGroup (Fin d) ℝ) :
    soSphereAct A = Convex.toHomeomorphSphere (soLinearIsometryEquiv A) := rfl

/-- The identity matrix in $\mathrm{SO}(d)$ acts as the identity on `UnitSphere d`. -/
@[simp] theorem soSphereAct_one {d : ℕ} (x : UnitSphere d) :
    soSphereAct (1 : specialOrthogonalGroup (Fin d) ℝ) x = x := by ext; simp

/-- Group-action compatibility of `soSphereAct` with multiplication in $\mathrm{SO}(d)$. -/
theorem soSphereAct_mul {d : ℕ} (A B : specialOrthogonalGroup (Fin d) ℝ) (x : UnitSphere d) :
    soSphereAct (A * B) x = soSphereAct A (soSphereAct B x) := Subtype.ext (soAct_mul A B x)

/-- `soSphereAct` commutes with the antipodal involution on `UnitSphere d`. -/
@[simp] theorem soSphereAct_neg {d : ℕ} (A : specialOrthogonalGroup (Fin d) ℝ) (x : UnitSphere d) :
    soSphereAct A (-x) = -soSphereAct A x :=
  Subtype.ext ((soLinearIsometryEquiv A).map_neg (x : EuclideanSpace ℝ (Fin d)))

/-- Left-inverse cancellation for `soSphereAct`. -/
@[simp] theorem soSphereAct_inv_soSphereAct {d : ℕ} (A : specialOrthogonalGroup (Fin d) ℝ)
    (x : UnitSphere d) : soSphereAct A⁻¹ (soSphereAct A x) = x := by
  rw [← soSphereAct_mul, inv_mul_cancel, soSphereAct_one]

/-- Right-inverse cancellation for `soSphereAct`. -/
@[simp] theorem soSphereAct_soSphereAct_inv {d : ℕ} (A : specialOrthogonalGroup (Fin d) ℝ)
    (x : UnitSphere d) : soSphereAct A (soSphereAct A⁻¹ x) = x := by
  rw [← soSphereAct_mul, mul_inv_cancel, soSphereAct_one]

/-- Continuity of `soSphereAct A` on `UnitSphere d`. -/
@[fun_prop] theorem continuous_soSphereAct {d : ℕ} (A : specialOrthogonalGroup (Fin d) ℝ) :
    Continuous (soSphereAct A) := (Convex.toHomeomorphSphere (soLinearIsometryEquiv A)).continuous

/-- Borel measurability of `soSphereAct A` on `UnitSphere d`. -/
@[fun_prop] theorem measurable_soSphereAct {d : ℕ} (A : specialOrthogonalGroup (Fin d) ℝ) :
    Measurable (soSphereAct A) := (continuous_soSphereAct A).measurable

/-- Intrinsic spherical distance on `UnitSphere d` is invariant under `soSphereAct A`. -/
theorem sphericalDist_soSphereAct {d : ℕ} (A : specialOrthogonalGroup (Fin d) ℝ)
    (x y : UnitSphere d) :
    sphericalDist 1 (soSphereAct A x) (soSphereAct A y) = sphericalDist 1 x y := by
  rw [sphericalDist_unitSphere_eq_arccos_inner, sphericalDist_unitSphere_eq_arccos_inner,
    coe_soSphereAct, coe_soSphereAct, inner_soAct]

/-- Three-dimensional Euclidean cross product on `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def cross3 (x y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (x.ofLp ⨯₃ y.ofLp)

/-- Definitional unfolding of `cross3`. -/
theorem cross3_def (x y : EuclideanSpace ℝ (Fin 3)) :
    cross3 x y = WithLp.toLp 2 (x.ofLp ⨯₃ y.ofLp) := rfl

/-- Anticommutativity of `cross3`: `cross3 x y = -cross3 y x`. -/
theorem cross3_anticomm (x y : EuclideanSpace ℝ (Fin 3)) : cross3 x y = -cross3 y x := by
  apply PiLp.ext; intro i
  change (x.ofLp ⨯₃ y.ofLp) i = (-(y.ofLp ⨯₃ x.ofLp)) i; rw [cross_anticomm]

/-- `cross3 x y` is orthogonal to its first factor `x`. -/
@[simp] theorem inner_cross3_left (x y : EuclideanSpace ℝ (Fin 3)) : ⟪cross3 x y, x⟫ = 0 := by
  rw [inner_euclidean_eq_dotProduct, cross3, dotProduct_comm]; exact dot_self_cross x.ofLp y.ofLp

/-- `cross3 x y` is orthogonal to its second factor `y`. -/
@[simp] theorem inner_cross3_right (x y : EuclideanSpace ℝ (Fin 3)) : ⟪cross3 x y, y⟫ = 0 := by
  rw [inner_euclidean_eq_dotProduct, cross3, dotProduct_comm]; exact dot_cross_self x.ofLp y.ofLp

/-- Lagrange's identity `‖cross3 x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2`. -/
theorem norm_cross3_sq (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq x,
    ← real_inner_self_eq_norm_sq y, inner_euclidean_eq_dotProduct, inner_euclidean_eq_dotProduct,
    inner_euclidean_eq_dotProduct, inner_euclidean_eq_dotProduct, cross3]
  change (x.ofLp ⨯₃ y.ofLp) ⬝ᵥ (x.ofLp ⨯₃ y.ofLp) =
    (x.ofLp ⬝ᵥ x.ofLp) * (y.ofLp ⬝ᵥ y.ofLp) - (x.ofLp ⬝ᵥ y.ofLp) ^ 2
  rw [cross_dot_cross, dotProduct_comm y.ofLp x.ofLp, sq]

/-- Two points `x, y : UnitSphere 3` have vanishing cross product iff `x = y ∨ x = -y`. -/
theorem cross3_eq_zero_iff (x y : UnitSphere 3) :
    cross3 (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) = 0 ↔
      x = y ∨ x = -y := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_cross3_sq, norm_eq_of_mem_sphere x,
    norm_eq_of_mem_sphere y, one_pow, mul_one, sub_eq_zero, eq_comm, sq_eq_one_iff,
    inner_unitSphere_eq_one_iff, inner_unitSphere_eq_neg_one_iff]

/-- The 3D great-circle locus $\mathcal{GC}_{\mu, x} = \{y \in \mathcal{S}^2 :
\langle x \times \mu, y \rangle = 0\}$ determined by `μ, x : UnitSphere 3`. -/
@[expose] def greatCircle3D (μ x : UnitSphere 3) : Set (UnitSphere 3) :=
  {y : UnitSphere 3 |
    ⟪cross3 (x : EuclideanSpace ℝ (Fin 3)) (μ : EuclideanSpace ℝ (Fin 3)),
      (y : EuclideanSpace ℝ (Fin 3))⟫ = 0}

/-- Definitional unfolding of `greatCircle3D`. -/
theorem greatCircle3D_def (μ x : UnitSphere 3) :
    greatCircle3D μ x =
      {y : UnitSphere 3 |
        ⟪cross3 (x : EuclideanSpace ℝ (Fin 3)) (μ : EuclideanSpace ℝ (Fin 3)),
          (y : EuclideanSpace ℝ (Fin 3))⟫ = 0} := rfl

/-- The centre `μ` belongs to `greatCircle3D μ x`. -/
@[simp] theorem mem_greatCircle3D_left (μ x : UnitSphere 3) : μ ∈ greatCircle3D μ x :=
  inner_cross3_right _ _

/-- The point `x` belongs to `greatCircle3D μ x`. -/
@[simp] theorem mem_greatCircle3D_right (μ x : UnitSphere 3) : x ∈ greatCircle3D μ x :=
  inner_cross3_left _ _

/-- Dimension-general great-circle section of `UnitSphere d` cut out by `span ℝ {μ, x}`. -/
@[expose] def greatCircleSpan {d : ℕ} (μ x : UnitSphere d) : Set (UnitSphere d) :=
  {y : UnitSphere d |
    (y : EuclideanSpace ℝ (Fin d)) ∈
      Submodule.span ℝ {(μ : EuclideanSpace ℝ (Fin d)), (x : EuclideanSpace ℝ (Fin d))}}

/-- Definitional unfolding of `greatCircleSpan`. -/
theorem greatCircleSpan_def {d : ℕ} (μ x : UnitSphere d) :
    greatCircleSpan μ x = {y : UnitSphere d | (y : EuclideanSpace ℝ (Fin d)) ∈
      Submodule.span ℝ {(μ : EuclideanSpace ℝ (Fin d)), (x : EuclideanSpace ℝ (Fin d))}} := rfl

/-- `μ` belongs to `greatCircleSpan μ x`. -/
@[simp] theorem mem_greatCircleSpan_left {d : ℕ} (μ x : UnitSphere d) :
    μ ∈ greatCircleSpan μ x := Submodule.subset_span (by simp)

/-- `x` belongs to `greatCircleSpan μ x`. -/
@[simp] theorem mem_greatCircleSpan_right {d : ℕ} (μ x : UnitSphere d) :
    x ∈ greatCircleSpan μ x := Submodule.subset_span (by simp)

private theorem finrank_span_pair_unitSphere {d : ℕ} {μ x : UnitSphere d}
    (hne : x ≠ μ) (hneg : x ≠ -μ) :
    Module.finrank ℝ
      (Submodule.span ℝ {(μ : EuclideanSpace ℝ (Fin d)), (x : EuclideanSpace ℝ (Fin d))}) = 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hli : LinearIndependent ℝ ![(μ : E), (x : E)] := by
    rw [LinearIndependent.pair_iff]; intro s t hst
    have hu : s + t * ⟪(μ : E), (x : E)⟫ = 0 := by
      have h1 := congrArg (fun z : E ↦ ⟪z, (μ : E)⟫) hst
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere μ, one_pow, mul_one, real_inner_comm (μ : E) (x : E),
        inner_zero_left] at h1
      exact h1
    have hv : s * ⟪(μ : E), (x : E)⟫ + t = 0 := by
      have h2 := congrArg (fun z : E ↦ ⟪z, (x : E)⟫) hst
      simpa [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere x] using h2
    have hneq : 1 - ⟪(μ : E), (x : E)⟫ ^ 2 ≠ 0 := by
      rw [sub_ne_zero, ne_comm, sq_ne_one_iff]
      exact ⟨mt (inner_unitSphere_eq_one_iff μ x).mp hne.symm,
        mt (inner_unitSphere_eq_neg_one_iff μ x).mp fun h ↦ hneg (by rw [h, neg_neg])⟩
    have ht : t = 0 := ((mul_eq_zero.mp (by
      linear_combination hv - ⟪(μ : E), (x : E)⟫ * hu)).resolve_right hneq)
    rw [ht, zero_mul, add_zero] at hu; exact ⟨hu, ht⟩
  have hrange : Set.range ![(μ : E), (x : E)] = {(μ : E), (x : E)} := by ext v; simp [or_comm]
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- Whenever `x ≠ μ` and `x ≠ -μ`, `greatCircleSpan μ x` is a 1-dimensional great subsphere on
`UnitSphere d`. -/
theorem isGreatSubsphere_greatCircleSpan {d : ℕ} {μ x : UnitSphere d}
    (hne : x ≠ μ) (hneg : x ≠ -μ) : IsGreatSubsphere 1 1 (greatCircleSpan μ x) :=
  isGreatSubsphere_of_finrank_eq 1 (finrank_span_pair_unitSphere hne hneg)

/-- When `x ≠ μ` and `x ≠ -μ` on `UnitSphere 3`, `greatCircle3D μ x` coincides with
`greatCircleSpan μ x`. -/
theorem greatCircle3D_eq_greatCircleSpan {μ x : UnitSphere 3} (hne : x ≠ μ) (hneg : x ≠ -μ) :
    greatCircle3D μ x =
      {y : UnitSphere 3 |
        (y : EuclideanSpace ℝ (Fin 3)) ∈
          Submodule.span ℝ {(μ : EuclideanSpace ℝ (Fin 3)), (x : EuclideanSpace ℝ (Fin 3))}} := by
  let n : EuclideanSpace ℝ (Fin 3) :=
    cross3 (x : EuclideanSpace ℝ (Fin 3)) (μ : EuclideanSpace ℝ (Fin 3))
  have hn : n ≠ 0 := fun h0 ↦ ((cross3_eq_zero_iff x μ).mp h0).elim hne hneg
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Submodule.span ℝ {(μ : EuclideanSpace ℝ (Fin 3)), (x : EuclideanSpace ℝ (Fin 3))}
  have hW_le : W ≤ (ℝ ∙ n)ᗮ := by
    rw [Submodule.span_le]; rintro v (rfl | rfl) <;>
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    · exact inner_cross3_right _ _
    · exact inner_cross3_left _ _
  have hfin_orth : Module.finrank ℝ (ℝ ∙ n)ᗮ = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ n)
    rw [finrank_span_singleton hn, finrank_euclideanSpace, Fintype.card_fin] at hsum; omega
  have hW_eq : W = (ℝ ∙ n)ᗮ := Submodule.eq_of_le_of_finrank_eq hW_le
    ((finrank_span_pair_unitSphere hne hneg).trans hfin_orth.symm)
  ext y; change ⟪n, (y : EuclideanSpace ℝ (Fin 3))⟫ = 0 ↔ (y : EuclideanSpace ℝ (Fin 3)) ∈ W
  rw [hW_eq, Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- When `x ≠ μ` and `x ≠ -μ` on `UnitSphere 3`, `greatCircle3D μ x` is a 1-dimensional great
subsphere (`Metric.IsGreatSubsphere 1 1`). -/
theorem isGreatSubsphere_greatCircle3D {μ x : UnitSphere 3} (hne : x ≠ μ) (hneg : x ≠ -μ) :
    IsGreatSubsphere 1 1 (greatCircle3D μ x) := by
  rw [greatCircle3D_eq_greatCircleSpan hne hneg]; exact isGreatSubsphere_greatCircleSpan hne hneg

/-! ### 2. Spherical Coordinates on $\mathcal{S}^2$ and North-Pole Alignment -/

/-- Ambient spherical coordinate vector `(sin θ cos φ, sin θ sin φ, cos θ)` in
`EuclideanSpace ℝ (Fin 3)`, taking longitude `φ` first and colatitude `θ` second. -/
@[expose] noncomputable def sphericalCoordVec (φ θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- Definitional unfolding of `sphericalCoordVec`. -/
theorem sphericalCoordVec_def (φ θ : ℝ) :
    sphericalCoordVec φ θ =
      WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := rfl

private theorem ofLp_sphericalCoordVec_eq_colatUnitRadial (φ θ : ℝ) :
    (sphericalCoordVec φ θ).ofLp = Geometry.Sphere.colatUnitRadial θ φ := rfl

/-- Every spherical coordinate vector `sphericalCoordVec φ θ` has unit Euclidean norm. -/
@[simp] theorem norm_sphericalCoordVec (φ θ : ℝ) : ‖sphericalCoordVec φ θ‖ = 1 := by
  have hsq : ‖sphericalCoordVec φ θ‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_euclidean_eq_dotProduct,
      ofLp_sphericalCoordVec_eq_colatUnitRadial, Geometry.Sphere.colatUnitRadial_dot_self, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Spherical coordinate map `(φ, θ) ↦ (sin θ cos φ, sin θ sin φ, cos θ)` into `UnitSphere 3`. -/
@[expose] noncomputable def sphericalCoord (φ θ : ℝ) : UnitSphere 3 :=
  ⟨sphericalCoordVec φ θ, mem_sphere_zero_iff_norm.mpr (norm_sphericalCoordVec φ θ)⟩

/-- Definitional unfolding of `sphericalCoord`. -/
theorem sphericalCoord_def (φ θ : ℝ) :
    sphericalCoord φ θ =
      ⟨sphericalCoordVec φ θ, mem_sphere_zero_iff_norm.mpr (norm_sphericalCoordVec φ θ)⟩ := rfl

/-- Ambient coercion of `sphericalCoord φ θ` is `sphericalCoordVec φ θ`. -/
@[simp] theorem coe_sphericalCoord (φ θ : ℝ) :
    (sphericalCoord φ θ : EuclideanSpace ℝ (Fin 3)) = sphericalCoordVec φ θ := rfl

/-- The North Pole `(0, 0, 1)` on `UnitSphere 3`, given by `sphericalCoord 0 0`. -/
@[expose] noncomputable def northPole3 : UnitSphere 3 := sphericalCoord 0 0

/-- Definitional unfolding of `northPole3`. -/
theorem northPole3_def : northPole3 = sphericalCoord 0 0 := rfl

/-- Ambient coordinates of `northPole3` equal `(0, 0, 1)`. -/
theorem coe_northPole3 : (northPole3 : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![0, 0, 1] := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [northPole3, sphericalCoord, sphericalCoordVec]

/-- Inner product of `x : UnitSphere 3` with `northPole3` extracts the third coordinate. -/
@[simp] theorem inner_northPole3 (x : UnitSphere 3) :
    ⟪(x : EuclideanSpace ℝ (Fin 3)), (northPole3 : EuclideanSpace ℝ (Fin 3))⟫ =
      (x : EuclideanSpace ℝ (Fin 3)).ofLp 2 := by
  rw [coe_northPole3, inner_euclidean_eq_dotProduct, vec3_dotProduct]; simp

/-- Inner product of `northPole3` on the left with `x : UnitSphere 3` extracts the third
coordinate. -/
@[simp] theorem inner_northPole3_left (x : UnitSphere 3) :
    ⟪(northPole3 : EuclideanSpace ℝ (Fin 3)), (x : EuclideanSpace ℝ (Fin 3))⟫ =
      (x : EuclideanSpace ℝ (Fin 3)).ofLp 2 := by rw [real_inner_comm, inner_northPole3]

private theorem coord_sq_sum_unitSphere3 (x : UnitSphere 3) :
    (x : EuclideanSpace ℝ (Fin 3)).ofLp 0 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 3)).ofLp 1 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 3)).ofLp 2 ^ 2 = 1 := by
  have h1 : ⟪(x : EuclideanSpace ℝ (Fin 3)), (x : EuclideanSpace ℝ (Fin 3))⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
  rw [inner_euclidean_eq_dotProduct, vec3_dotProduct] at h1
  linarith [sq ((x : EuclideanSpace ℝ (Fin 3)).ofLp 0),
    sq ((x : EuclideanSpace ℝ (Fin 3)).ofLp 1), sq ((x : EuclideanSpace ℝ (Fin 3)).ofLp 2)]

/-- Colatitude `θ = arccos x₃ ∈ [0, π]` of a point `x : UnitSphere 3`. -/
@[expose] noncomputable def colatitude (x : UnitSphere 3) : ℝ :=
  Real.arccos ((x : EuclideanSpace ℝ (Fin 3)).ofLp 2)

/-- Definitional unfolding of `colatitude`. -/
theorem colatitude_def (x : UnitSphere 3) :
    colatitude x = Real.arccos ((x : EuclideanSpace ℝ (Fin 3)).ofLp 2) := rfl

/-- For every `x : UnitSphere 3`, `colatitude x` lies in `[0, π]`. -/
theorem colatitude_mem_Icc (x : UnitSphere 3) : colatitude x ∈ Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- `cos (colatitude x)` recovers the third Cartesian coordinate of `x : UnitSphere 3`. -/
@[simp] theorem cos_colatitude (x : UnitSphere 3) :
    Real.cos (colatitude x) = (x : EuclideanSpace ℝ (Fin 3)).ofLp 2 := by
  have hmem : (x : EuclideanSpace ℝ (Fin 3)).ofLp 2 ∈ Icc (-1 : ℝ) 1 := by
    rw [← inner_northPole3]; exact inner_unitSphere_mem_Icc x northPole3
  exact Real.cos_arccos hmem.1 hmem.2

/-- `sin (colatitude x)` equals the equatorial radius `√(x₀² + x₁²)`. -/
theorem sin_colatitude (x : UnitSphere 3) :
    Real.sin (colatitude x) =
      Real.sqrt ((x : EuclideanSpace ℝ (Fin 3)).ofLp 0 ^ 2 +
        (x : EuclideanSpace ℝ (Fin 3)).ofLp 1 ^ 2) := by
  rw [colatitude, Real.sin_arccos]; congr 1; linarith [coord_sq_sum_unitSphere3 x]

/-- Colatitude equals the intrinsic spherical distance from `northPole3` to `x`. -/
theorem colatitude_eq_sphericalDist (x : UnitSphere 3) :
    colatitude x = sphericalDist 1 northPole3 x := by
  rw [sphericalDist_unitSphere_eq_arccos_inner, inner_northPole3_left, colatitude]

/-- Longitude `φ ∈ [0, 2π)` of a point `x : UnitSphere 3`, via the `[0, 2π)` branch of
`Complex.arg ⟨x₀, x₁⟩`. -/
@[expose] noncomputable def longitude (x : UnitSphere 3) : ℝ :=
  let z : ℂ := ⟨(x : EuclideanSpace ℝ (Fin 3)).ofLp 0, (x : EuclideanSpace ℝ (Fin 3)).ofLp 1⟩
  if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi

/-- Definitional unfolding of `longitude`. -/
theorem longitude_def (x : UnitSphere 3) :
    longitude x =
      let z : ℂ := ⟨(x : EuclideanSpace ℝ (Fin 3)).ofLp 0, (x : EuclideanSpace ℝ (Fin 3)).ofLp 1⟩
      if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi := rfl

/-- For every `x : UnitSphere 3`, `longitude x` lies in `[0, 2π)`. -/
theorem longitude_mem_Ico (x : UnitSphere 3) : longitude x ∈ Ico 0 (2 * Real.pi) := by
  let z : ℂ := ⟨(x : EuclideanSpace ℝ (Fin 3)).ofLp 0, (x : EuclideanSpace ℝ (Fin 3)).ofLp 1⟩
  change (if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi) ∈ Ico 0 (2 * Real.pi)
  split_ifs with h
  · exact ⟨h, by linarith [Complex.arg_le_pi z, Real.pi_pos]⟩
  · exact ⟨by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos], by linarith⟩

/-- Reconstructing `sphericalCoord (longitude x) (colatitude x)` recovers `x` on `UnitSphere 3`. -/
@[simp] theorem sphericalCoord_longitude_colatitude (x : UnitSphere 3) :
    sphericalCoord (longitude x) (colatitude x) = x := by
  let z : ℂ := ⟨(x : EuclideanSpace ℝ (Fin 3)).ofLp 0, (x : EuclideanSpace ℝ (Fin 3)).ofLp 1⟩
  have hnorm_z : Real.sin (colatitude x) = ‖z‖ := by
    rw [sin_colatitude, Complex.norm_def, Complex.normSq_mk]; ring_nf
  have hcos_lon : Real.cos (longitude x) = Real.cos z.arg := by
    change Real.cos (if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi) = Real.cos z.arg
    split_ifs <;> simp [Real.cos_add_two_pi]
  have hsin_lon : Real.sin (longitude x) = Real.sin z.arg := by
    change Real.sin (if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi) = Real.sin z.arg
    split_ifs <;> simp [Real.sin_add_two_pi]
  apply Subtype.ext; apply PiLp.ext; intro i; fin_cases i
  · change Real.sin (colatitude x) * Real.cos (longitude x) = z.re
    rw [hnorm_z, hcos_lon, Complex.norm_mul_cos_arg]
  · change Real.sin (colatitude x) * Real.sin (longitude x) = z.im
    rw [hnorm_z, hsin_lon, Complex.norm_mul_sin_arg]
  · change Real.cos (colatitude x) = (x : EuclideanSpace ℝ (Fin 3)).ofLp 2; exact cos_colatitude x

/-- Two points on `UnitSphere 3` with the same colatitude and longitude are equal. -/
theorem eq_of_colatitude_eq_of_longitude_eq {x y : UnitSphere 3}
    (hθ : colatitude x = colatitude y) (hφ : longitude x = longitude y) : x = y := by
  rw [← sphericalCoord_longitude_colatitude x, ← sphericalCoord_longitude_colatitude y, hθ, hφ]

/-- For `θ ∈ [0, π]` and any `φ : ℝ`, `colatitude (sphericalCoord φ θ) = θ`. -/
theorem colatitude_sphericalCoord_of_mem_Icc (φ : ℝ) {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    colatitude (sphericalCoord φ θ) = θ := Real.arccos_cos hθ.1 hθ.2

/-- For `θ ∈ (0, π)` and any `φ : ℝ`, `colatitude (sphericalCoord φ θ) = θ`. -/
theorem colatitude_sphericalCoord (φ : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    colatitude (sphericalCoord φ θ) = θ :=
  colatitude_sphericalCoord_of_mem_Icc φ ⟨hθ.1.le, hθ.2.le⟩

/-- Away from the poles (`θ ∈ (0, π)`), `longitude (sphericalCoord φ θ) = φ` for `φ ∈ [0, 2π)`. -/
theorem longitude_sphericalCoord {φ θ : ℝ} (hφ : φ ∈ Ico 0 (2 * Real.pi))
    (hθ : θ ∈ Ioo 0 Real.pi) : longitude (sphericalCoord φ θ) = φ := by
  have hr : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  let z : ℂ := ⟨Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ⟩
  change (if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi) = φ
  rcases le_or_gt φ Real.pi with hle | hgt
  · have hz_eq : z = (Real.sin θ : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I) := by
      apply Complex.ext <;> simp [z, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hz_eq, Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [Real.pi_pos, hφ.1], hle⟩,
      ite_eq_left hφ.1]
  · set ψ := φ - 2 * Real.pi
    have hψ_mem : ψ ∈ Ioc (-Real.pi) Real.pi := ⟨by linarith, by linarith [hφ.2, Real.pi_pos]⟩
    have hψ_neg : ψ < 0 := by linarith [hφ.2]
    have hφ_eq : φ = ψ + 2 * Real.pi := by ring
    have hz_eq : z = (Real.sin θ : ℂ) * (Complex.cos ψ + Complex.sin ψ * Complex.I) := by
      apply Complex.ext <;> simp [z, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hφ_eq,
        Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [hz_eq, Complex.arg_mul_cos_add_sin_mul_I hr hψ_mem, ite_eq_right hψ_neg.not_ge]; ring

private def southToNorthSO3 : specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame ![-1, 0, 0] ![0, 1, 0],
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff.mpr ⟨by simp, by simp, by simp⟩⟩

private theorem alignTangent_unit_inner (μ : UnitSphere 3) (hne : μ ≠ northPole3)
    (hneg : μ ≠ -northPole3) :
    let w := cross3 (northPole3 : EuclideanSpace ℝ (Fin 3)) (μ : EuclideanSpace ℝ (Fin 3))
    let u := ‖w‖⁻¹ • w
    ‖u‖ = 1 ∧ ⟪(μ : EuclideanSpace ℝ (Fin 3)), u⟫ = 0 := by
  dsimp only
  have hw_ne : cross3 (northPole3 : EuclideanSpace ℝ (Fin 3))
      (μ : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro hw0; rcases (cross3_eq_zero_iff northPole3 μ).mp hw0 with h | h
    · exact hne h.symm
    · exact hneg (by rw [h, neg_neg])
  refine ⟨by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)], ?_⟩
  rw [real_inner_smul_right, real_inner_comm, inner_cross3_right, mul_zero]

private theorem alignFrame_mem_SO3 (μ : UnitSphere 3) (hne : μ ≠ northPole3)
    (hneg : μ ≠ -northPole3) :
    let w := cross3 (northPole3 : EuclideanSpace ℝ (Fin 3)) (μ : EuclideanSpace ℝ (Fin 3))
    let u := ‖w‖⁻¹ • w
    let v := cross3 (μ : EuclideanSpace ℝ (Fin 3)) u
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame u.ofLp v.ofLp ∈
      specialOrthogonalGroup (Fin 3) ℝ := by
  dsimp only
  set w := cross3 (northPole3 : EuclideanSpace ℝ (Fin 3)) (μ : EuclideanSpace ℝ (Fin 3))
  set u := ‖w‖⁻¹ • w; set v := cross3 (μ : EuclideanSpace ℝ (Fin 3)) u
  obtain ⟨hu_norm, hμu⟩ := alignTangent_unit_inner μ hne hneg
  have hv_norm : ‖v‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [norm_cross3_sq, norm_eq_of_mem_sphere μ, hu_norm, hμu]; ring)
  have huv : ⟪u, v⟫ = 0 := by rw [real_inner_comm]; exact inner_cross3_right _ _
  rw [TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [← inner_euclidean_eq_dotProduct, real_inner_self_eq_norm_sq, hu_norm, one_pow]
  · rw [← inner_euclidean_eq_dotProduct, real_inner_self_eq_norm_sq, hv_norm, one_pow]
  · rwa [← inner_euclidean_eq_dotProduct]

/-- Canonical rotation in $\mathrm{SO}(3)$ mapping `μ : UnitSphere 3` to
`northPole3 = (0, 0, 1)`. -/
noncomputable def alignToNorthPole (μ : UnitSphere 3) : specialOrthogonalGroup (Fin 3) ℝ :=
  @dite _ (μ = northPole3) (Classical.propDecidable _) (fun _ ↦ 1) fun hne ↦
    @dite _ (μ = -northPole3) (Classical.propDecidable _) (fun _ ↦ southToNorthSO3) fun hneg ↦
      let w := cross3 (northPole3 : EuclideanSpace ℝ (Fin 3)) (μ : EuclideanSpace ℝ (Fin 3))
      let u := ‖w‖⁻¹ • w; let v := cross3 (μ : EuclideanSpace ℝ (Fin 3)) u
      (⟨TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame u.ofLp v.ofLp,
        alignFrame_mem_SO3 μ hne hneg⟩ : specialOrthogonalGroup (Fin 3) ℝ)⁻¹

/-- Rotating `μ : UnitSphere 3` by `alignToNorthPole μ` yields `northPole3`. -/
@[simp] theorem soSphereAct_alignToNorthPole (μ : UnitSphere 3) :
    soSphereAct (alignToNorthPole μ) μ = northPole3 := by
  have hsingle : (![0, 0, 1] : Fin 3 → ℝ) = Pi.single 2 1 := by ext i; fin_cases i <;> simp
  have hnp : (northPole3 : EuclideanSpace ℝ (Fin 3)).ofLp = ![0, 0, 1] := by rw [coe_northPole3]
  by_cases hne : μ = northPole3
  · subst hne; rw [show alignToNorthPole northPole3 = 1 from dite_eq_left rfl, soSphereAct_one]
  · by_cases hneg : μ = -northPole3
    · subst hneg
      have hm : (southToNorthSO3 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 0, 1] = -![0, 0, 1] := by
        rw [hsingle, mulVec_single_one]
        change (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame ![-1, 0, 0] ![0, 1, 0]).col 2 = _
        rw [TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_two, ← hsingle]
        ext i; fin_cases i <;> simp [cross_apply]
      rw [show alignToNorthPole (-northPole3) = southToNorthSO3 from by
        rw [alignToNorthPole, dite_eq_right hne, dite_eq_left rfl], soSphereAct_neg]
      apply Subtype.ext; apply PiLp.ext; intro i
      change -(((southToNorthSO3 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        (northPole3 : EuclideanSpace ℝ (Fin 3)).ofLp) i) =
        (northPole3 : EuclideanSpace ℝ (Fin 3)).ofLp i
      rw [hnp, hm, Pi.neg_apply, neg_neg]
    · let w := cross3 (northPole3 : EuclideanSpace ℝ (Fin 3)) (μ : EuclideanSpace ℝ (Fin 3))
      let u := ‖w‖⁻¹ • w; let v := cross3 (μ : EuclideanSpace ℝ (Fin 3)) u
      obtain ⟨hu_norm, hμu⟩ := alignTangent_unit_inner μ hne hneg
      have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
        rw [← inner_euclidean_eq_dotProduct, real_inner_self_eq_norm_sq, hu_norm, one_pow]
      have hμu_dot : (μ : EuclideanSpace ℝ (Fin 3)).ofLp ⬝ᵥ u.ofLp = 0 := by
        rwa [← inner_euclidean_eq_dotProduct]
      have hmul : TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame u.ofLp v.ofLp *ᵥ ![0, 0, 1] =
          (μ : EuclideanSpace ℝ (Fin 3)).ofLp := by
        rw [hsingle, mulVec_single_one, TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_two]
        change u.ofLp ⨯₃ ((μ : EuclideanSpace ℝ (Fin 3)).ofLp ⨯₃ u.ofLp) = _
        rw [cross_cross_eq_smul_sub_smul', hu_dot, hμu_dot, one_smul, zero_smul, sub_zero]
      set F : specialOrthogonalGroup (Fin 3) ℝ := (alignToNorthPole μ)⁻¹
      have hF_val : (F : Matrix (Fin 3) (Fin 3) ℝ) =
          TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame u.ofLp v.ofLp := by
        have ha : alignToNorthPole μ =
            (⟨TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame u.ofLp v.ofLp,
              alignFrame_mem_SO3 μ hne hneg⟩ : specialOrthogonalGroup (Fin 3) ℝ)⁻¹ := by
          rw [alignToNorthPole, dite_eq_right hne, dite_eq_right hneg]
        simp [F, ha]
      have hF_act : soSphereAct F northPole3 = μ := by
        apply Subtype.ext; apply PiLp.ext; intro i
        change ((F : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          (northPole3 : EuclideanSpace ℝ (Fin 3)).ofLp) i = (μ : EuclideanSpace ℝ (Fin 3)).ofLp i
        rw [hF_val, hnp, hmul]
      rw [show alignToNorthPole μ = F⁻¹ by simp [F], ← hF_act, soSphereAct_inv_soSphereAct]

/-- Inverse alignment `(alignToNorthPole μ)⁻¹` maps `northPole3` back to `μ`. -/
@[simp] theorem soSphereAct_alignToNorthPole_inv (μ : UnitSphere 3) :
    soSphereAct (alignToNorthPole μ)⁻¹ northPole3 = μ := by
  rw [← soSphereAct_alignToNorthPole μ, soSphereAct_inv_soSphereAct]

/-! ### 3. Fisher Spherical Median, Modal Class $\mathcal{F}_\mu$, and von Mises–Fisher Witness -/

/-- Expected geodesic angle $\int_{\mathcal{S}^{d-1}} \arccos \langle x, \gamma \rangle \, dP(x)$
defining the Fisher spherical median objective. -/
@[expose] noncomputable def fisherExpectedAngle {d : ℕ} (P : Measure (UnitSphere d))
    (γ : UnitSphere d) : ℝ :=
  ∫ x, Real.arccos ⟪(x : EuclideanSpace ℝ (Fin d)), (γ : EuclideanSpace ℝ (Fin d))⟫ ∂P

/-- Definitional unfolding of `fisherExpectedAngle`. -/
theorem fisherExpectedAngle_def {d : ℕ} (P : Measure (UnitSphere d)) (γ : UnitSphere d) :
    fisherExpectedAngle P γ =
      ∫ x, Real.arccos ⟪(x : EuclideanSpace ℝ (Fin d)), (γ : EuclideanSpace ℝ (Fin d))⟫ ∂P := rfl

private theorem continuous_arccos_inner_left {d : ℕ} (γ : UnitSphere d) :
    Continuous (fun x : UnitSphere d ↦
      Real.arccos ⟪(x : EuclideanSpace ℝ (Fin d)), (γ : EuclideanSpace ℝ (Fin d))⟫) :=
  Real.continuous_arccos.comp (continuous_subtype_val.inner continuous_const)

private theorem continuous_arccos_inner_right {d : ℕ} (x : UnitSphere d) :
    Continuous (fun γ : UnitSphere d ↦
      Real.arccos ⟪(x : EuclideanSpace ℝ (Fin d)), (γ : EuclideanSpace ℝ (Fin d))⟫) :=
  Real.continuous_arccos.comp (continuous_const.inner continuous_subtype_val)

/-- For any finite Borel measure `P` on `UnitSphere d`, `x ↦ arccos ⟪x, γ⟫` is `P`-integrable. -/
theorem integrable_arccos_inner {d : ℕ} (P : Measure (UnitSphere d)) [IsFiniteMeasure P]
    (γ : UnitSphere d) :
    Integrable (fun x : UnitSphere d ↦
      Real.arccos ⟪(x : EuclideanSpace ℝ (Fin d)), (γ : EuclideanSpace ℝ (Fin d))⟫) P := by
  refine Integrable.of_bound (continuous_arccos_inner_left γ).aestronglyMeasurable Real.pi
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.arccos_nonneg _)]; exact Real.arccos_le_pi _

/-- For any finite Borel measure `P` on `UnitSphere d`, `fisherExpectedAngle P` is continuous. -/
theorem continuous_fisherExpectedAngle {d : ℕ} (P : Measure (UnitSphere d)) [IsFiniteMeasure P] :
    Continuous (fisherExpectedAngle P) := by
  refine continuous_of_dominated (bound := fun _ : UnitSphere d ↦ Real.pi)
    (fun γ ↦ (continuous_arccos_inner_left γ).aestronglyMeasurable)
    (fun γ ↦ Eventually.of_forall fun x ↦ ?_) (integrable_const Real.pi)
    (Eventually.of_forall fun x ↦ continuous_arccos_inner_right x)
  rw [Real.norm_of_nonneg (Real.arccos_nonneg _)]; exact Real.arccos_le_pi _

/-- For `1 ≤ d` and any finite Borel measure `P` on `UnitSphere d`, `fisherExpectedAngle P`
attains a global minimum on `UnitSphere d`. -/
theorem exists_isMinOn_fisherExpectedAngle {d : ℕ} (hd : 1 ≤ d)
    (P : Measure (UnitSphere d)) [IsFiniteMeasure P] :
    ∃ μ : UnitSphere d, IsMinOn (fisherExpectedAngle P) univ μ := by
  have hne : (univ : Set (UnitSphere d)).Nonempty :=
    let ⟨x₀⟩ := nonempty_unitSphere hd; ⟨x₀, mem_univ x₀⟩
  obtain ⟨μ, -, hμ⟩ :=
    isCompact_univ.exists_isMinOn hne (continuous_fisherExpectedAngle P).continuousOn
  exact ⟨μ, hμ⟩

/-- $\mathrm{SO}(d)$-equivariance of `fisherExpectedAngle`. -/
@[simp] theorem fisherExpectedAngle_map_soSphereAct {d : ℕ} (P : Measure (UnitSphere d))
    (A : specialOrthogonalGroup (Fin d) ℝ) (γ : UnitSphere d) :
    fisherExpectedAngle (Measure.map (soSphereAct A) P) (soSphereAct A γ) =
      fisherExpectedAngle P γ := by
  rw [fisherExpectedAngle, fisherExpectedAngle, soSphereAct_eq_toHomeomorphSphere A,
    (Convex.toHomeomorphSphere (soLinearIsometryEquiv A)).measurableEmbedding.integral_map]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change Real.arccos ⟪soAct A x, soAct A γ⟫ = Real.arccos ⟪(x : EuclideanSpace ℝ (Fin d)), γ⟫
  rw [inner_soAct]

/-- Predicate asserting that `μ : UnitSphere d` is the unique strict global minimizer of
`fisherExpectedAngle P`. -/
@[expose] def IsUniqueFisherMedian {d : ℕ} (P : Measure (UnitSphere d)) (μ : UnitSphere d) : Prop :=
  ∀ γ : UnitSphere d, γ ≠ μ → fisherExpectedAngle P μ < fisherExpectedAngle P γ

/-- Definitional unfolding of `IsUniqueFisherMedian`. -/
theorem isUniqueFisherMedian_def {d : ℕ} (P : Measure (UnitSphere d)) (μ : UnitSphere d) :
    IsUniqueFisherMedian P μ ↔
      ∀ γ : UnitSphere d, γ ≠ μ → fisherExpectedAngle P μ < fisherExpectedAngle P γ := Iff.rfl

/-- A unique Fisher median minimizes `fisherExpectedAngle P` on `Set.univ`. -/
theorem IsUniqueFisherMedian.isMinOn {d : ℕ} {P : Measure (UnitSphere d)} {μ : UnitSphere d}
    (h : IsUniqueFisherMedian P μ) : IsMinOn (fisherExpectedAngle P) univ μ := fun γ _ ↦ by
  rcases eq_or_ne γ μ with rfl | hne <;> [exact le_rfl; exact (h γ hne).le]

/-- Uniqueness of the Fisher spherical median. -/
theorem IsUniqueFisherMedian.eq {d : ℕ} {P : Measure (UnitSphere d)} {μ₁ μ₂ : UnitSphere d}
    (h₁ : IsUniqueFisherMedian P μ₁) (h₂ : IsUniqueFisherMedian P μ₂) : μ₁ = μ₂ := by
  by_contra hne; exact lt_asymm (h₁ μ₂ (Ne.symm hne)) (h₂ μ₁ hne)

/-- Pushforward equivariance of `IsUniqueFisherMedian` under `soSphereAct A`. -/
theorem IsUniqueFisherMedian.map_soSphereAct {d : ℕ} {P : Measure (UnitSphere d)}
    {μ : UnitSphere d} (h : IsUniqueFisherMedian P μ) (A : specialOrthogonalGroup (Fin d) ℝ) :
    IsUniqueFisherMedian (Measure.map (soSphereAct A) P) (soSphereAct A μ) := by
  intro γ hγ
  have hlt := h (soSphereAct A⁻¹ γ) (fun heq ↦ hγ (by rw [← heq, soSphereAct_soSphereAct_inv]))
  rwa [← fisherExpectedAngle_map_soSphereAct P A μ,
    ← fisherExpectedAngle_map_soSphereAct P A (soSphereAct A⁻¹ γ),
    soSphereAct_soSphereAct_inv] at hlt

/-- Equivalence form of $\mathrm{SO}(d)$-equivariance for `IsUniqueFisherMedian`. -/
@[simp] theorem isUniqueFisherMedian_map_soSphereAct_iff {d : ℕ} (P : Measure (UnitSphere d))
    (A : specialOrthogonalGroup (Fin d) ℝ) (μ : UnitSphere d) :
    IsUniqueFisherMedian (Measure.map (soSphereAct A) P) (soSphereAct A μ) ↔
      IsUniqueFisherMedian P μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_soSphereAct A⟩; have hinv := h.map_soSphereAct A⁻¹
  rwa [Measure.map_map (measurable_soSphereAct A⁻¹) (measurable_soSphereAct A),
    show soSphereAct A⁻¹ ∘ soSphereAct A = id from funext (soSphereAct_inv_soSphereAct A),
    Measure.map_id, soSphereAct_inv_soSphereAct] at hinv

/-- Canonical spherical surface measure on `UnitSphere d`, induced from Lebesgue `volume`. -/
@[expose] noncomputable def sphereSurfaceMeasure (d : ℕ) : Measure (UnitSphere d) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere

/-- Definitional unfolding of `sphereSurfaceMeasure`. -/
theorem sphereSurfaceMeasure_def (d : ℕ) :
    sphereSurfaceMeasure d = (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := rfl

/-- The canonical spherical surface measure on `UnitSphere d` is finite. -/
instance instIsFiniteMeasureSphereSurfaceMeasure (d : ℕ) :
    IsFiniteMeasure (sphereSurfaceMeasure d) := by rw [sphereSurfaceMeasure_def]; infer_instance

/-- The canonical spherical surface measure on `UnitSphere d` is positive on nonempty opens. -/
instance instIsOpenPosMeasureSphereSurfaceMeasure (d : ℕ) :
    (sphereSurfaceMeasure d).IsOpenPosMeasure := by rw [sphereSurfaceMeasure_def]; infer_instance

/-- For `1 ≤ d`, `sphereSurfaceMeasure d` is nonzero. -/
theorem sphereSurfaceMeasure_ne_zero {d : ℕ} (hd : 1 ≤ d) : sphereSurfaceMeasure d ≠ 0 := by
  let ⟨x₀⟩ := nonempty_unitSphere hd
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨⟨x₀, 0, coe_unitSphere_ne_zero x₀⟩⟩
  rw [sphereSurfaceMeasure_def]; exact Measure.toSphere_ne_zero volume

private theorem sphereSurfaceMeasure_map_toHomeomorphSphere {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Measure.map (Convex.toHomeomorphSphere g) (sphereSurfaceMeasure d) = sphereSurfaceMeasure d :=
  Convex.toSphere_volume_isGroupInvariantMeasure ⊤ g trivial

/-- Rotation invariance of `sphereSurfaceMeasure d` under `soSphereAct A`. -/
@[simp] theorem sphereSurfaceMeasure_map_soSphereAct {d : ℕ}
    (A : specialOrthogonalGroup (Fin d) ℝ) :
    Measure.map (soSphereAct A) (sphereSurfaceMeasure d) = sphereSurfaceMeasure d :=
  sphereSurfaceMeasure_map_toHomeomorphSphere (soLinearIsometryEquiv A)

/-- Class $\mathcal{F}_\mu$ of spherical probability distributions on `UnitSphere d` admitting a
bounded measurable surface density with unique global mode `μ` coinciding with its unique Fisher
spherical median `μ`. -/
@[expose] def IsModalSphericalDist {d : ℕ} (P : Measure (UnitSphere d)) (μ : UnitSphere d) : Prop :=
  IsProbabilityMeasure P ∧ IsUniqueFisherMedian P μ ∧
    ∃ f : UnitSphere d → ℝ, Measurable f ∧ (∃ B : ℝ, ∀ x, 0 ≤ f x ∧ f x ≤ B) ∧
      (∀ x, x ≠ μ → f x < f μ) ∧
      P = (sphereSurfaceMeasure d).withDensity (fun x ↦ ENNReal.ofReal (f x))

/-- Definitional unfolding of `IsModalSphericalDist`. -/
theorem isModalSphericalDist_def {d : ℕ} (P : Measure (UnitSphere d)) (μ : UnitSphere d) :
    IsModalSphericalDist P μ ↔
      IsProbabilityMeasure P ∧ IsUniqueFisherMedian P μ ∧
        ∃ f : UnitSphere d → ℝ, Measurable f ∧ (∃ B : ℝ, ∀ x, 0 ≤ f x ∧ f x ≤ B) ∧
          (∀ x, x ≠ μ → f x < f μ) ∧
          P = (sphereSurfaceMeasure d).withDensity (fun x ↦ ENNReal.ofReal (f x)) := Iff.rfl

/-- Uniqueness of the modal/median parameter `μ` for `IsModalSphericalDist P μ`. -/
theorem IsModalSphericalDist.unique {d : ℕ} {P : Measure (UnitSphere d)}
    {μ₁ μ₂ : UnitSphere d} (h₁ : IsModalSphericalDist P μ₁) (h₂ : IsModalSphericalDist P μ₂) :
    μ₁ = μ₂ := h₁.2.1.eq h₂.2.1

/-- Pushforward equivariance of `IsModalSphericalDist` under rotations `A ∈ SO(d)`. -/
theorem IsModalSphericalDist.map_soSphereAct {d : ℕ} {P : Measure (UnitSphere d)}
    {μ : UnitSphere d} (hP : IsModalSphericalDist P μ) (A : specialOrthogonalGroup (Fin d) ℝ) :
    IsModalSphericalDist (Measure.map (soSphereAct A) P) (soSphereAct A μ) := by
  rcases hP with ⟨_, hmed, f, hf_meas, ⟨B, hB⟩, hmode, hP_eq⟩
  have hprob_map : IsProbabilityMeasure (Measure.map (soSphereAct A) P) :=
    ⟨by rw [Measure.map_apply (measurable_soSphereAct A) MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  refine ⟨hprob_map, hmed.map_soSphereAct A, fun y ↦ f (soSphereAct A⁻¹ y),
    hf_meas.comp (measurable_soSphereAct A⁻¹), ⟨B, fun y ↦ hB (soSphereAct A⁻¹ y)⟩, ?_, ?_⟩
  · intro y hy
    simpa [soSphereAct_inv_soSphereAct] using
      hmode (soSphereAct A⁻¹ y) (fun heq ↦ hy (by rw [← heq, soSphereAct_soSphereAct_inv]))
  · rw [hP_eq]; ext s hs
    let g : UnitSphere d → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (f (soSphereAct A⁻¹ y))
    have hg_meas : Measurable g := (hf_meas.comp (measurable_soSphereAct A⁻¹)).ennreal_ofReal
    have hs_pre : MeasurableSet (soSphereAct A ⁻¹' s) := hs.preimage (measurable_soSphereAct A)
    rw [Measure.map_apply (measurable_soSphereAct A) hs, withDensity_apply _ hs_pre,
      withDensity_apply _ hs, ← lintegral_indicator hs, ← sphereSurfaceMeasure_map_soSphereAct A,
      lintegral_map (hg_meas.indicator hs) (measurable_soSphereAct A),
      sphereSurfaceMeasure_map_soSphereAct A, ← lintegral_indicator hs_pre]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : soSphereAct A x ∈ s
    · have hx' : x ∈ soSphereAct A ⁻¹' s := hx; simp [hx, hx', g, soSphereAct_inv_soSphereAct]
    · have hx' : x ∉ soSphereAct A ⁻¹' s := hx; simp [hx, hx']

/-- Normalizing partition constant
$Z_d(\kappa) = \int_{\mathcal{S}^{d-1}} \exp(\kappa \langle x, \mu \rangle) \, d\sigma(x)$
for the von Mises–Fisher distribution on `UnitSphere d`. -/
@[expose] noncomputable def vmfNormConst {d : ℕ} (μ : UnitSphere d) (κ : ℝ) : ℝ :=
  ∫ x, Real.exp (κ * ⟪(x : EuclideanSpace ℝ (Fin d)), (μ : EuclideanSpace ℝ (Fin d))⟫)
    ∂(sphereSurfaceMeasure d)

/-- Normalized von Mises–Fisher surface density
$f_{\mu, \kappa}(x) = Z_d(\kappa)^{-1} \exp(\kappa \langle x, \mu \rangle)$ on `UnitSphere d`. -/
@[expose] noncomputable def vmfDensity {d : ℕ} (μ : UnitSphere d) (κ : ℝ) (x : UnitSphere d) : ℝ :=
  (vmfNormConst μ κ)⁻¹ *
    Real.exp (κ * ⟪(x : EuclideanSpace ℝ (Fin d)), (μ : EuclideanSpace ℝ (Fin d))⟫)

/-- Normalized von Mises–Fisher probability measure on `UnitSphere d`. -/
@[expose] noncomputable def vonMisesFisherMeasure {d : ℕ} (μ : UnitSphere d) (κ : ℝ) :
    Measure (UnitSphere d) :=
  (sphereSurfaceMeasure d).withDensity (fun x ↦ ENNReal.ofReal (vmfDensity μ κ x))

/-- Definitional unfolding of `vonMisesFisherMeasure`. -/
theorem vonMisesFisherMeasure_def {d : ℕ} (μ : UnitSphere d) (κ : ℝ) :
    vonMisesFisherMeasure μ κ =
      (sphereSurfaceMeasure d).withDensity (fun x ↦ ENNReal.ofReal (vmfDensity μ κ x)) := rfl

private theorem continuous_vmfUnnorm {d : ℕ} (μ : UnitSphere d) (κ : ℝ) :
    Continuous (fun x : UnitSphere d ↦
      Real.exp (κ * ⟪(x : EuclideanSpace ℝ (Fin d)), (μ : EuclideanSpace ℝ (Fin d))⟫)) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_subtype_val.inner continuous_const))

private theorem abs_mul_inner_le_abs {d : ℕ} (μ x : UnitSphere d) (κ : ℝ) :
    |κ * ⟪(x : EuclideanSpace ℝ (Fin d)), (μ : EuclideanSpace ℝ (Fin d))⟫| ≤ |κ| := by
  rw [abs_mul]; calc |κ| * |⟪(x : EuclideanSpace ℝ (Fin d)), (μ : EuclideanSpace ℝ (Fin d))⟫|
    _ ≤ |κ| * 1 := by gcongr; rw [abs_le]; exact inner_unitSphere_mem_Icc x μ
    _ = |κ| := mul_one _

private theorem integrable_vmfUnnorm {d : ℕ} (μ : UnitSphere d) (κ : ℝ) :
    Integrable (fun x : UnitSphere d ↦
      Real.exp (κ * ⟪(x : EuclideanSpace ℝ (Fin d)), (μ : EuclideanSpace ℝ (Fin d))⟫))
      (sphereSurfaceMeasure d) := by
  refine Integrable.of_bound (continuous_vmfUnnorm μ κ).aestronglyMeasurable (Real.exp |κ|)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact (le_abs_self _).trans (abs_mul_inner_le_abs μ x κ)

/-- For any `μ : UnitSphere d` and `κ : ℝ`, `0 < vmfNormConst μ κ`. -/
theorem vmfNormConst_pos {d : ℕ} (μ : UnitSphere d) (κ : ℝ) : 0 < vmfNormConst μ κ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨(μ : EuclideanSpace ℝ (Fin d)), 0, coe_unitSphere_ne_zero μ⟩⟩
  have hne : sphereSurfaceMeasure d ≠ 0 := by
    rw [sphereSurfaceMeasure_def]; exact Measure.toSphere_ne_zero volume
  have huniv_pos : 0 < (sphereSurfaceMeasure d).real univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.mp hne) (measure_ne_top _ _)
  have hint_le : ∫ _ : UnitSphere d, Real.exp (-|κ|) ∂(sphereSurfaceMeasure d) ≤
      vmfNormConst μ κ :=
    integral_mono (integrable_const _) (integrable_vmfUnnorm μ κ) fun x ↦
      Real.exp_le_exp.mpr (neg_le_of_abs_le (abs_mul_inner_le_abs μ x κ))
  rw [integral_const, smul_eq_mul] at hint_le
  exact (mul_pos huniv_pos (Real.exp_pos _)).trans_le hint_le

private theorem continuous_vmfDensity {d : ℕ} (μ : UnitSphere d) (κ : ℝ) :
    Continuous (vmfDensity μ κ) := continuous_const.mul (continuous_vmfUnnorm μ κ)

private theorem vmfDensity_nonneg {d : ℕ} (μ : UnitSphere d) (κ : ℝ) (x : UnitSphere d) :
    0 ≤ vmfDensity μ κ x :=
  mul_nonneg (inv_nonneg.mpr (vmfNormConst_pos μ κ).le) (Real.exp_pos _).le

/-- `vonMisesFisherMeasure μ κ` is a probability measure for every `μ : UnitSphere d` and `κ : ℝ`.
-/
theorem isProbabilityMeasure_vonMisesFisherMeasure {d : ℕ} (μ : UnitSphere d) (κ : ℝ) :
    IsProbabilityMeasure (vonMisesFisherMeasure μ κ) where
  measure_univ := by
    rw [vonMisesFisherMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : Integrable (vmfDensity μ κ) (sphereSurfaceMeasure d) :=
      (integrable_vmfUnnorm μ κ).const_mul (vmfNormConst μ κ)⁻¹
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (vmfDensity_nonneg μ κ))]
    have hval : ∫ x, vmfDensity μ κ x ∂(sphereSurfaceMeasure d) = 1 := by
      simp only [vmfDensity, integral_const_mul]
      exact inv_mul_cancel₀ (vmfNormConst_pos μ κ).ne'
    rw [hval, ENNReal.ofReal_one]

private theorem integral_vonMisesFisherMeasure {d : ℕ} (μ : UnitSphere d) (κ : ℝ)
    (g : UnitSphere d → ℝ) :
    ∫ x, g x ∂(vonMisesFisherMeasure μ κ) =
      ∫ x, vmfDensity μ κ x * g x ∂(sphereSurfaceMeasure d) := by
  rw [vonMisesFisherMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (continuous_vmfDensity μ κ).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change (ENNReal.ofReal (vmfDensity μ κ x)).toReal • g x = vmfDensity μ κ x * g x
  rw [ENNReal.toReal_ofReal (vmfDensity_nonneg μ κ x), smul_eq_mul]

/-- For positive concentration `0 < κ`, `μ` is the unique Fisher spherical median of
`vonMisesFisherMeasure μ κ`. -/
theorem isUniqueFisherMedian_vonMisesFisherMeasure {d : ℕ} (μ : UnitSphere d) {κ : ℝ}
    (hκ : 0 < κ) : IsUniqueFisherMedian (vonMisesFisherMeasure μ κ) μ := by
  intro γ hγ; let E := EuclideanSpace ℝ (Fin d)
  let R : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ ((μ : E) - (γ : E)))ᗮ
  have hRμ : R (μ : E) = (γ : E) :=
    Submodule.reflection_sub (by rw [norm_eq_of_mem_sphere μ, norm_eq_of_mem_sphere γ])
  have hRγ : R (γ : E) = (μ : E) := by rw [← hRμ, Submodule.reflection_reflection]
  let τ : UnitSphere d ≃ₜ UnitSphere d := Convex.toHomeomorphSphere R
  have hτ_μ : ∀ x : UnitSphere d, ⟪(τ x : E), (μ : E)⟫ = ⟪(x : E), (γ : E)⟫ := fun x ↦ by
    change ⟪R (x : E), (μ : E)⟫ = _; rw [← hRγ, R.inner_map_map]
  have hτ_γ : ∀ x : UnitSphere d, ⟪(τ x : E), (γ : E)⟫ = ⟪(x : E), (μ : E)⟫ := fun x ↦ by
    change ⟪R (x : E), (γ : E)⟫ = _; rw [← hRμ, R.inner_map_map]
  let σ := sphereSurfaceMeasure d
  have : CompactSpace (UnitSphere d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let diffFun : UnitSphere d → ℝ := fun x ↦
    vmfDensity μ κ x * (Real.arccos ⟪(x : E), (γ : E)⟫ - Real.arccos ⟪(x : E), (μ : E)⟫)
  have hdiff_cont : Continuous diffFun :=
    (continuous_vmfDensity μ κ).mul
      ((continuous_arccos_inner_left γ).sub (continuous_arccos_inner_left μ))
  have hint_fn : ∀ γ' : UnitSphere d, Integrable
      (fun x : UnitSphere d ↦ vmfDensity μ κ x * Real.arccos ⟪(x : E), (γ' : E)⟫) σ :=
    fun γ' ↦ ((continuous_vmfDensity μ κ).mul
      (continuous_arccos_inner_left γ')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hΔ : fisherExpectedAngle (vonMisesFisherMeasure μ κ) γ -
      fisherExpectedAngle (vonMisesFisherMeasure μ κ) μ = ∫ x, diffFun x ∂σ := by
    rw [fisherExpectedAngle, fisherExpectedAngle, integral_vonMisesFisherMeasure,
      integral_vonMisesFisherMeasure, ← integral_sub (hint_fn γ) (hint_fn μ)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [diffFun, mul_sub])
  let pairFun : UnitSphere d → ℝ := fun x ↦
    (vmfDensity μ κ x - vmfDensity μ κ (τ x)) *
      (Real.arccos ⟪(x : E), (γ : E)⟫ - Real.arccos ⟪(x : E), (μ : E)⟫)
  have hpair_eq : pairFun = fun x ↦ diffFun x + diffFun (τ x) := by
    ext x; simp only [pairFun, diffFun, hτ_γ x, hτ_μ x]; ring
  have hpair_cont : Continuous pairFun := by
    rw [hpair_eq]; exact hdiff_cont.add (hdiff_cont.comp τ.continuous)
  have hpair_int : Integrable pairFun σ :=
    hpair_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htwo_Δ : 2 * (fisherExpectedAngle (vonMisesFisherMeasure μ κ) γ -
      fisherExpectedAngle (vonMisesFisherMeasure μ κ) μ) = ∫ x, pairFun x ∂σ := by
    have hΔ_refl : ∫ x, diffFun (τ x) ∂σ = ∫ x, diffFun x ∂σ := by
      rw [← τ.measurableEmbedding.integral_map, sphereSurfaceMeasure_map_toHomeomorphSphere R]
    have hcomp_int : Integrable (fun x ↦ diffFun (τ x)) σ :=
      (hdiff_cont.comp τ.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hΔ, hpair_eq, integral_add (hdiff_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hcomp_int, hΔ_refl]; ring
  have hZinv : 0 < (vmfNormConst μ κ)⁻¹ := inv_pos.mpr (vmfNormConst_pos μ κ)
  have hpair_pos_of_lt : ∀ x : UnitSphere d, ⟪(x : E), (γ : E)⟫ < ⟪(x : E), (μ : E)⟫ →
      0 < pairFun x := fun x hlt ↦ by
    have hτ_dens : vmfDensity μ κ (τ x) =
        (vmfNormConst μ κ)⁻¹ * Real.exp (κ * ⟪(x : E), (γ : E)⟫) := by simp [vmfDensity, hτ_μ x]
    change 0 < (vmfDensity μ κ x - vmfDensity μ κ (τ x)) *
        (Real.arccos ⟪(x : E), (γ : E)⟫ - Real.arccos ⟪(x : E), (μ : E)⟫)
    rw [hτ_dens]; simp only [vmfDensity, ← mul_sub]
    exact mul_pos (mul_pos hZinv (sub_pos.mpr (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_pos_left hlt hκ)))) (sub_pos.mpr (Real.strictAntiOn_arccos
        (inner_unitSphere_mem_Icc x γ) (inner_unitSphere_mem_Icc x μ) hlt))
  have hpair_nonneg : ∀ x : UnitSphere d, 0 ≤ pairFun x := fun x ↦ by
    rcases lt_trichotomy ⟪(x : E), (γ : E)⟫ ⟪(x : E), (μ : E)⟫ with hlt | heq | hgt
    · exact (hpair_pos_of_lt x hlt).le
    · simp [pairFun, vmfDensity, hτ_μ x, heq]
    · have hsymm : pairFun (τ x) = pairFun x := by
        have hττ : τ (τ x) = x := Subtype.ext (Submodule.reflection_reflection _ (x : E))
        simp only [pairFun, hττ, hτ_γ x, hτ_μ x]; ring
      rw [← hsymm]; exact (hpair_pos_of_lt (τ x) (by rwa [hτ_γ x, hτ_μ x])).le
  have hpair_pos_μ : 0 < pairFun μ := by
    refine hpair_pos_of_lt μ ?_
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere μ, one_pow]
    exact (inner_unitSphere_mem_Icc μ γ).2.lt_of_ne
      (mt (inner_unitSphere_eq_one_iff μ γ).mp hγ.symm)
  let U : Set (UnitSphere d) := {x | pairFun μ / 2 < pairFun x}
  have hU_open : IsOpen U := isOpen_lt continuous_const hpair_cont
  have hσU_pos : 0 < σ.real U := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hU_open.measure_pos σ ⟨μ, half_lt_self hpair_pos_μ⟩).ne'
      (measure_ne_top σ U)
  have hint_pos : 0 < ∫ x, pairFun x ∂σ := by
    calc 0 < σ.real U * (pairFun μ / 2) := mul_pos hσU_pos (half_pos hpair_pos_μ)
      _ = ∫ _ in U, (pairFun μ / 2) ∂σ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in U, pairFun x ∂σ :=
        setIntegral_mono_on (integrable_const _) hpair_int.integrableOn hU_open.measurableSet
          fun _ hx ↦ le_of_lt hx
      _ ≤ ∫ x, pairFun x ∂σ := setIntegral_le_integral hpair_int (Eventually.of_forall hpair_nonneg)
  linarith

/-- Intended-domain inhabitation of $\mathcal{F}_\mu$: for any `μ : UnitSphere d` and `0 < κ`,
`vonMisesFisherMeasure μ κ` belongs to `IsModalSphericalDist · μ`. -/
theorem isModalSphericalDist_vonMisesFisherMeasure {d : ℕ} (μ : UnitSphere d) {κ : ℝ}
    (hκ : 0 < κ) : IsModalSphericalDist (vonMisesFisherMeasure μ κ) μ := by
  refine ⟨isProbabilityMeasure_vonMisesFisherMeasure μ κ,
    isUniqueFisherMedian_vonMisesFisherMeasure μ hκ,
    vmfDensity μ κ, (continuous_vmfDensity μ κ).measurable,
    ⟨(vmfNormConst μ κ)⁻¹ * Real.exp κ, fun x ↦ ⟨vmfDensity_nonneg μ κ x, ?_⟩⟩, ?_, rfl⟩
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (inv_nonneg.mpr (vmfNormConst_pos μ κ).le)
    exact mul_le_of_le_one_right hκ.le (inner_unitSphere_mem_Icc x μ).2
  · intro x hx
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ?_ hκ))
      (inv_pos.mpr (vmfNormConst_pos μ κ))
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere μ, one_pow]
    exact (inner_unitSphere_mem_Icc x μ).2.lt_of_ne (mt (inner_unitSphere_eq_one_iff x μ).mp hx)

/-! ### 4. Minimizing Geodesics and Spherical Statistical Depth -/

/-- A curve `c : ℝ → UnitSphere d` is a constant-speed minimizing geodesic segment from `μ` to `x`
on `[0, 1]`. -/
@[expose] def IsUnitSphereMinGeodesic {d : ℕ} (μ x : UnitSphere d) (c : ℝ → UnitSphere d) : Prop :=
  c 0 = μ ∧ c 1 = x ∧ ∀ α ∈ Icc (0 : ℝ) 1,
    sphericalDist 1 μ (c α) = α * sphericalDist 1 μ x ∧
      sphericalDist 1 (c α) x = (1 - α) * sphericalDist 1 μ x

/-- Definitional unfolding of `IsUnitSphereMinGeodesic`. -/
theorem isUnitSphereMinGeodesic_def {d : ℕ} (μ x : UnitSphere d) (c : ℝ → UnitSphere d) :
    IsUnitSphereMinGeodesic μ x c ↔ c 0 = μ ∧ c 1 = x ∧ ∀ α ∈ Icc (0 : ℝ) 1,
      sphericalDist 1 μ (c α) = α * sphericalDist 1 μ x ∧
        sphericalDist 1 (c α) x = (1 - α) * sphericalDist 1 μ x := Iff.rfl

/-- Whenever `x ≠ -μ`, `Metric.slerp μ x` is a minimizing geodesic segment from `μ` to `x`. -/
theorem isUnitSphereMinGeodesic_slerp {d : ℕ} {μ x : UnitSphere d} (hx : x ≠ -μ) :
    IsUnitSphereMinGeodesic μ x (slerp μ x) := by
  have hμx : μ ≠ -x := fun h ↦ hx (by rw [h, neg_neg])
  refine ⟨slerp_zero μ x, slerp_one hμx, fun α hα ↦ ?_⟩
  have hθ := arccos_inner_mem_Ico_of_ne_neg hμx
  constructor
  · rw [sphericalDist_unitSphere_eq_arccos_inner, sphericalDist_unitSphere_eq_arccos_inner,
      real_inner_comm (slerp μ x α : EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin d)),
      inner_slerp_left hμx α]
    exact Real.arccos_cos (mul_nonneg hα.1 hθ.1) ((mul_le_of_le_one_left hθ.1 hα.2).trans hθ.2.le)
  · rw [sphericalDist_unitSphere_eq_arccos_inner, sphericalDist_unitSphere_eq_arccos_inner,
      inner_slerp_right hμx α]
    exact Real.arccos_cos (mul_nonneg (sub_nonneg.mpr hα.2) hθ.1)
      ((mul_le_of_le_one_left hθ.1 (sub_le_self 1 hα.1)).trans hθ.2.le)

/-- For `x ≠ -μ`, any minimizing geodesic segment `c` from `μ` to `x` agrees with
`Metric.slerp μ x` on `[0, 1]`. -/
theorem IsUnitSphereMinGeodesic.eq_slerp {d : ℕ} {μ x : UnitSphere d}
    (hx : x ≠ -μ) {c : ℝ → UnitSphere d} (hc : IsUnitSphereMinGeodesic μ x c)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) : c α = slerp μ x α := by
  let E := EuclideanSpace ℝ (Fin d)
  have hμx : μ ≠ -x := fun h ↦ hx (by rw [h, neg_neg])
  rcases eq_or_ne x μ with rfl | hne
  · have hdist : sphericalDist 1 x (c α) = 0 := by
      rw [(hc.2.2 α hα).1, sphericalDist_self zero_le_one, mul_zero]
    rw [((sphericalDist_eq_zero_iff zero_lt_one x (c α)).mp hdist).symm, slerp_self]
  · obtain ⟨h1, h2⟩ := hc.2.2 α hα
    have hsum : InnerProductGeometry.angle (μ : E) (x : E) =
        InnerProductGeometry.angle (μ : E) (c α : E) +
          InnerProductGeometry.angle (c α : E) (x : E) := by
      simp only [← sphericalDist_one]; linarith
    have hθ_lt : InnerProductGeometry.angle (μ : E) (x : E) < Real.pi := by
      rw [← sphericalDist_one, sphericalDist_unitSphere_eq_arccos_inner]
      exact (arccos_inner_mem_Ico_of_ne_neg hμx).2
    have hspan : (c α : E) ∈ Submodule.span ℝ≥0 {(μ : E), (x : E)} :=
      ((InnerProductGeometry.angle_eq_angle_add_angle_iff (coe_unitSphere_ne_zero (c α))).mp
        hsum).resolve_left hθ_lt.ne
    obtain ⟨k₀, k₁, hk⟩ := Submodule.mem_span_pair.mp hspan
    have hk_real : (k₀ : ℝ) • (μ : E) + (k₁ : ℝ) • (x : E) = (c α : E) := by
      simpa [NNReal.smul_def] using hk
    set θ := Real.arccos ⟪(μ : E), (x : E)⟫
    have hslerp : (slerp μ x α : E) =
        slerpCoeff₀ θ α • (μ : E) + slerpCoeff₁ θ α • (x : E) := coe_slerp_of_ne_neg hμx α
    have hcos_c_μ : ⟪(c α : E), (μ : E)⟫ = ⟪(slerp μ x α : E), (μ : E)⟫ := by
      have hc_arccos : Real.arccos ⟪(c α : E), (μ : E)⟫ = α * θ := by
        rw [real_inner_comm (μ : E) (c α : E), ← sphericalDist_unitSphere_eq_arccos_inner, h1,
          sphericalDist_unitSphere_eq_arccos_inner]
      have hmem := inner_unitSphere_mem_Icc (c α) μ
      rw [← Real.cos_arccos hmem.1 hmem.2, hc_arccos, inner_slerp_left hμx α]
    have hcos_c_x : ⟪(c α : E), (x : E)⟫ = ⟪(slerp μ x α : E), (x : E)⟫ := by
      have hc_arccos : Real.arccos ⟪(c α : E), (x : E)⟫ = (1 - α) * θ := by
        rw [← sphericalDist_unitSphere_eq_arccos_inner, h2,
          sphericalDist_unitSphere_eq_arccos_inner]
      have hmem := inner_unitSphere_mem_Icc (c α) x
      rw [← Real.cos_arccos hmem.1 hmem.2, hc_arccos, inner_slerp_right hμx α]
    rw [← hk_real, hslerp, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere μ, one_pow, mul_one, mul_one,
      real_inner_comm (μ : E) (x : E)] at hcos_c_μ
    rw [← hk_real, hslerp, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow, mul_one, mul_one] at hcos_c_x
    have h1_sub_sq : 1 - ⟪(μ : E), (x : E)⟫ ^ 2 ≠ 0 := by
      rw [sub_ne_zero, ne_comm, sq_ne_one_iff]
      exact ⟨mt (inner_unitSphere_eq_one_iff μ x).mp hne.symm,
        mt (inner_unitSphere_eq_neg_one_iff μ x).mp hμx⟩
    have hk1 : (k₁ : ℝ) = slerpCoeff₁ θ α :=
      sub_eq_zero.mp ((mul_eq_zero.mp (by
        linear_combination hcos_c_x - ⟪(μ : E), (x : E)⟫ * hcos_c_μ)).resolve_right h1_sub_sq)
    have hk0 : (k₀ : ℝ) = slerpCoeff₀ θ α := by
      have hlin : (k₀ : ℝ) - slerpCoeff₀ θ α =
          (slerpCoeff₁ θ α - (k₁ : ℝ)) * ⟪(μ : E), (x : E)⟫ := by linarith
      rw [hk1, sub_self, zero_mul, sub_eq_zero] at hlin; exact hlin
    exact Subtype.ext (by rw [← hk_real, hslerp, hk0, hk1])

/-- Uniqueness on `[0, 1]` of minimizing geodesic segments for `x ≠ -μ`. -/
theorem isUnitSphereMinGeodesic_unique {d : ℕ} {μ x : UnitSphere d} (hx : x ≠ -μ)
    {c₁ c₂ : ℝ → UnitSphere d} (hc₁ : IsUnitSphereMinGeodesic μ x c₁)
    (hc₂ : IsUnitSphereMinGeodesic μ x c₂) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    c₁ α = c₂ α := (hc₁.eq_slerp hx hα).trans (hc₂.eq_slerp hx hα).symm

private noncomputable def antipodalArc {d : ℕ} (μ : UnitSphere d)
    {u : EuclideanSpace ℝ (Fin d)} (hu_norm : ‖u‖ = 1)
    (hμu : ⟪(μ : EuclideanSpace ℝ (Fin d)), u⟫ = 0) (α : ℝ) : UnitSphere d :=
  ⟨Real.cos (Real.pi * α) • (μ : EuclideanSpace ℝ (Fin d)) + Real.sin (Real.pi * α) • u, by
    rw [mem_sphere_zero_iff_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        norm_eq_of_mem_sphere μ, hu_norm, mul_one, mul_one, sq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right, hμu]
      linarith [Real.sin_sq_add_cos_sq (Real.pi * α)])⟩

private theorem isUnitSphereMinGeodesic_antipodalArc {d : ℕ} (μ : UnitSphere d)
    {u : EuclideanSpace ℝ (Fin d)} (hu_norm : ‖u‖ = 1)
    (hμu : ⟪(μ : EuclideanSpace ℝ (Fin d)), u⟫ = 0) :
    IsUnitSphereMinGeodesic μ (-μ) (antipodalArc μ hu_norm hμu) := by
  have hdist_pi : sphericalDist 1 μ (-μ) = Real.pi := by
    rw [sphericalDist_unitSphere_eq_arccos_inner, coe_neg_sphere, inner_neg_right,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere μ, one_pow, Real.arccos_neg_one]
  refine ⟨Subtype.ext (by simp [antipodalArc]), Subtype.ext (by simp [antipodalArc]), fun α hα ↦ ?_⟩
  rw [hdist_pi]; constructor
  · rw [sphericalDist_unitSphere_eq_arccos_inner]
    change Real.arccos ⟪(μ : EuclideanSpace ℝ (Fin d)),
        Real.cos (Real.pi * α) • (μ : EuclideanSpace ℝ (Fin d)) +
          Real.sin (Real.pi * α) • u⟫ = α * Real.pi
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere μ, one_pow, mul_one, hμu, mul_zero,
      add_zero, Real.arccos_cos (mul_nonneg Real.pi_pos.le hα.1)
        (mul_le_of_le_one_right Real.pi_pos.le hα.2), mul_comm]
  · have hinner : ⟪(antipodalArc μ hu_norm hμu α : EuclideanSpace ℝ (Fin d)),
        ((-μ : UnitSphere d) : EuclideanSpace ℝ (Fin d))⟫ = Real.cos ((1 - α) * Real.pi) := by
      change ⟪Real.cos (Real.pi * α) • (μ : EuclideanSpace ℝ (Fin d)) +
          Real.sin (Real.pi * α) • u, -(μ : EuclideanSpace ℝ (Fin d))⟫ = _
      rw [inner_neg_right, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere μ, one_pow, mul_one,
        real_inner_comm (μ : EuclideanSpace ℝ (Fin d)) u, hμu, mul_zero, add_zero,
        show (1 - α) * Real.pi = Real.pi - Real.pi * α by ring, Real.cos_pi_sub]
    rw [sphericalDist_unitSphere_eq_arccos_inner, hinner]
    exact Real.arccos_cos (mul_nonneg (sub_nonneg.mpr hα.2) Real.pi_pos.le)
      (mul_le_of_le_one_left Real.pi_pos.le (sub_le_self 1 hα.1))

/-- Antipodal geodesic non-uniqueness: for `2 ≤ d` and any `μ : UnitSphere d`, there exist two
minimizing geodesic segments from `μ` to `-μ` disagreeing at `α = 1 / 2`. -/
theorem exists_ne_isUnitSphereMinGeodesic_antipode {d : ℕ} (hd : 2 ≤ d) (μ : UnitSphere d) :
    ∃ c₁ c₂ : ℝ → UnitSphere d, IsUnitSphereMinGeodesic μ (-μ) c₁ ∧
      IsUnitSphereMinGeodesic μ (-μ) c₂ ∧ c₁ (1 / 2) ≠ c₂ (1 / 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hfin : 0 < Module.finrank ℝ (ℝ ∙ (μ : E))ᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (μ : E))
    rw [finrank_span_singleton (coe_unitSphere_ne_zero μ), finrank_euclideanSpace,
      Fintype.card_fin] at hsum; omega
  have hne_bot : (ℝ ∙ (μ : E))ᗮ ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hfin; exact lt_irrefl 0 hfin
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let u : E := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  have hμu : ⟪(μ : E), u⟫ = 0 := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw_mem
    simp [u, real_inner_smul_right, hw_mem]
  have hnu_norm : ‖-u‖ = 1 := by rw [norm_neg, hu_norm]
  have hμnu : ⟪(μ : E), -u⟫ = 0 := by rw [inner_neg_right, hμu, neg_zero]
  refine ⟨antipodalArc μ hu_norm hμu, antipodalArc μ hnu_norm hμnu,
    isUnitSphereMinGeodesic_antipodalArc μ hu_norm hμu,
    isUnitSphereMinGeodesic_antipodalArc μ hnu_norm hμnu, fun heq ↦ ?_⟩
  have hval := congrArg Subtype.val heq
  simp only [antipodalArc, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
    Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add] at hval
  have h2u : (2 : ℝ) • u = 0 := by
    have hsub : u - (-u) = 0 := sub_eq_zero.mpr hval
    rwa [sub_neg_eq_add, ← two_smul ℝ u] at hsub
  have hu0 : u = 0 := (smul_eq_zero.mp h2u).resolve_left two_ne_zero
  rw [hu0, norm_zero] at hu_norm; exact zero_ne_one hu_norm

/-- Statistical depth function on `UnitSphere d`: bounded, non-negative functional
`D : Measure (UnitSphere d) → UnitSphere d → ℝ` on modal spherical distributions `P ∈ ℱ_μ`
satisfying (1) $\mathrm{SO}(d)$-invariance, (2) maximality at `μ`, (3) monotonicity along
minimizing geodesic segments from `μ` to `x`, and (4) vanishing at `-μ`. -/
@[expose] def IsSphericalStatisticalDepth {d : ℕ}
    (D : Measure (UnitSphere d) → UnitSphere d → ℝ) : Prop :=
  (∃ M : ℝ, ∀ P μ, IsModalSphericalDist P μ → ∀ x, 0 ≤ D P x ∧ D P x ≤ M) ∧
    (∀ P μ, IsModalSphericalDist P μ →
      ∀ (A : specialOrthogonalGroup (Fin d) ℝ) (x : UnitSphere d),
        D (Measure.map (soSphereAct A) P) (soSphereAct A x) = D P x) ∧
    (∀ P μ, IsModalSphericalDist P μ → D P μ = sSup (range (D P))) ∧
    (∀ P μ, IsModalSphericalDist P μ →
      ∀ x c, IsUnitSphereMinGeodesic μ x c → ∀ α ∈ Icc (0 : ℝ) 1, D P x ≤ D P (c α)) ∧
    (∀ P μ, IsModalSphericalDist P μ → D P (-μ) = 0)

/-- Definitional unfolding of `IsSphericalStatisticalDepth`. -/
theorem isSphericalStatisticalDepth_def {d : ℕ} (D : Measure (UnitSphere d) → UnitSphere d → ℝ) :
    IsSphericalStatisticalDepth D ↔
      (∃ M : ℝ, ∀ P μ, IsModalSphericalDist P μ → ∀ x, 0 ≤ D P x ∧ D P x ≤ M) ∧
        (∀ P μ, IsModalSphericalDist P μ →
          ∀ (A : specialOrthogonalGroup (Fin d) ℝ) (x : UnitSphere d),
            D (Measure.map (soSphereAct A) P) (soSphereAct A x) = D P x) ∧
        (∀ P μ, IsModalSphericalDist P μ → D P μ = sSup (range (D P))) ∧
        (∀ P μ, IsModalSphericalDist P μ →
          ∀ x c, IsUnitSphereMinGeodesic μ x c → ∀ α ∈ Icc (0 : ℝ) 1, D P x ≤ D P (c α)) ∧
        (∀ P μ, IsModalSphericalDist P μ → D P (-μ) = 0) := Iff.rfl

/-! ### 5. Angular Projection Depth and Empirical Fisher Spherical Median -/

/-- Parameterized angular projection depth
$D_\mu^{\mathrm{proj}}(x) = (1 + \langle x, \mu \rangle) / 2$ on `UnitSphere d`. -/
@[expose] noncomputable def angularProjDepth {d : ℕ} (μ x : UnitSphere d) : ℝ :=
  (1 + ⟪(x : EuclideanSpace ℝ (Fin d)), (μ : EuclideanSpace ℝ (Fin d))⟫) / 2

/-- Definitional unfolding of `angularProjDepth`. -/
theorem angularProjDepth_def {d : ℕ} (μ x : UnitSphere d) :
    angularProjDepth μ x =
      (1 + ⟪(x : EuclideanSpace ℝ (Fin d)), (μ : EuclideanSpace ℝ (Fin d))⟫) / 2 := rfl

/-- `angularProjDepth μ x` is non-negative. -/
theorem angularProjDepth_nonneg {d : ℕ} (μ x : UnitSphere d) : 0 ≤ angularProjDepth μ x := by
  rw [angularProjDepth]; linarith [(inner_unitSphere_mem_Icc x μ).1]

/-- `angularProjDepth μ x` is bounded above by `1`. -/
theorem angularProjDepth_le_one {d : ℕ} (μ x : UnitSphere d) : angularProjDepth μ x ≤ 1 := by
  rw [angularProjDepth]; linarith [(inner_unitSphere_mem_Icc x μ).2]

/-- `angularProjDepth μ x` takes values in `[0, 1]`. -/
theorem angularProjDepth_mem_Icc {d : ℕ} (μ x : UnitSphere d) : angularProjDepth μ x ∈ Icc 0 1 :=
  ⟨angularProjDepth_nonneg μ x, angularProjDepth_le_one μ x⟩

/-- Symmetry of `angularProjDepth` in its two arguments. -/
theorem angularProjDepth_symm {d : ℕ} (μ x : UnitSphere d) :
    angularProjDepth μ x = angularProjDepth x μ := by simp [angularProjDepth, real_inner_comm]

/-- At the centre `x = μ`, `angularProjDepth μ μ = 1`. -/
@[simp] theorem angularProjDepth_self {d : ℕ} (μ : UnitSphere d) : angularProjDepth μ μ = 1 := by
  rw [angularProjDepth, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere μ]; norm_num

/-- At the antipode `x = -μ`, `angularProjDepth μ (-μ) = 0`. -/
@[simp] theorem angularProjDepth_neg_self {d : ℕ} (μ : UnitSphere d) :
    angularProjDepth μ (-μ) = 0 := by
  rw [angularProjDepth, coe_neg_sphere, inner_neg_left, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere μ]; norm_num

/-- Antipodal reflection formula `angularProjDepth μ (-x) = 1 - angularProjDepth μ x`. -/
theorem angularProjDepth_neg_right {d : ℕ} (μ x : UnitSphere d) :
    angularProjDepth μ (-x) = 1 - angularProjDepth μ x := by
  rw [angularProjDepth, angularProjDepth, coe_neg_sphere, inner_neg_left]; ring

/-- `angularProjDepth μ x = 1` if and only if `x = μ`. -/
theorem angularProjDepth_eq_one_iff {d : ℕ} (μ x : UnitSphere d) :
    angularProjDepth μ x = 1 ↔ x = μ := by
  rw [angularProjDepth, show (1 + ⟪(x : EuclideanSpace ℝ (Fin d)),
      (μ : EuclideanSpace ℝ (Fin d))⟫) / 2 = 1 ↔ ⟪(x : EuclideanSpace ℝ (Fin d)),
      (μ : EuclideanSpace ℝ (Fin d))⟫ = 1 by constructor <;> intro h <;> linarith,
    inner_unitSphere_eq_one_iff]

/-- `angularProjDepth μ x = 0` if and only if `x = -μ`. -/
theorem angularProjDepth_eq_zero_iff {d : ℕ} (μ x : UnitSphere d) :
    angularProjDepth μ x = 0 ↔ x = -μ := by
  rw [angularProjDepth, show (1 + ⟪(x : EuclideanSpace ℝ (Fin d)),
      (μ : EuclideanSpace ℝ (Fin d))⟫) / 2 = 0 ↔ ⟪(x : EuclideanSpace ℝ (Fin d)),
      (μ : EuclideanSpace ℝ (Fin d))⟫ = -1 by constructor <;> intro h <;> linarith,
    inner_unitSphere_eq_neg_one_iff]

/-- Simultaneous rotation invariance of `angularProjDepth` under `soSphereAct A`. -/
@[simp] theorem angularProjDepth_soSphereAct {d : ℕ} (A : specialOrthogonalGroup (Fin d) ℝ)
    (μ x : UnitSphere d) :
    angularProjDepth (soSphereAct A μ) (soSphereAct A x) = angularProjDepth μ x := by
  simp [angularProjDepth]

/-- Trigonometric representation of `angularProjDepth` in terms of `sphericalDist 1 μ x`. -/
theorem angularProjDepth_eq_cos_sphericalDist {d : ℕ} (μ x : UnitSphere d) :
    angularProjDepth μ x = (1 + Real.cos (sphericalDist 1 μ x)) / 2 := by
  rw [sphericalDist_unitSphere_eq_arccos_inner, real_inner_comm]
  have hmem := inner_unitSphere_mem_Icc x μ; rw [Real.cos_arccos hmem.1 hmem.2, angularProjDepth]

/-- Higher angular projection depth corresponds to smaller geodesic distance from `μ`. -/
theorem angularProjDepth_le_iff_sphericalDist_le {d : ℕ} (μ x y : UnitSphere d) :
    angularProjDepth μ x ≤ angularProjDepth μ y ↔ sphericalDist 1 μ y ≤ sphericalDist 1 μ x := by
  rw [angularProjDepth_eq_cos_sphericalDist, angularProjDepth_eq_cos_sphericalDist]
  have hx : sphericalDist 1 μ x ∈ Icc 0 Real.pi :=
    ⟨sphericalDist_nonneg zero_le_one μ x, by simpa using sphericalDist_le_mul_pi zero_le_one μ x⟩
  have hy : sphericalDist 1 μ y ∈ Icc 0 Real.pi :=
    ⟨sphericalDist_nonneg zero_le_one μ y, by simpa using sphericalDist_le_mul_pi zero_le_one μ y⟩
  have hlin : (1 + Real.cos (sphericalDist 1 μ x)) / 2 ≤
      (1 + Real.cos (sphericalDist 1 μ y)) / 2 ↔
      Real.cos (sphericalDist 1 μ x) ≤ Real.cos (sphericalDist 1 μ y) := by
    constructor <;> intro h <;> linarith
  rw [hlin, Real.strictAntiOn_cos.le_iff_ge hx hy]

/-- Strict angular projection depth comparison corresponds to smaller geodesic distance from `μ`. -/
theorem angularProjDepth_lt_iff_sphericalDist_lt {d : ℕ} (μ x y : UnitSphere d) :
    angularProjDepth μ x < angularProjDepth μ y ↔ sphericalDist 1 μ y < sphericalDist 1 μ x :=
  lt_iff_lt_of_le_iff_le (angularProjDepth_le_iff_sphericalDist_le μ y x)

/-- Monotonicity of `angularProjDepth μ` along any minimizing geodesic segment `c` from `μ` to
`x`. -/
theorem angularProjDepth_geodesic_mono {d : ℕ} {μ x : UnitSphere d} {c : ℝ → UnitSphere d}
    (hc : IsUnitSphereMinGeodesic μ x c) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    angularProjDepth μ x ≤ angularProjDepth μ (c α) := by
  rw [angularProjDepth_le_iff_sphericalDist_le, (hc.2.2 α hα).1]
  exact mul_le_of_le_one_left (sphericalDist_nonneg zero_le_one μ x) hα.2

/-- Relative to `northPole3`, `angularProjDepth` equals `(1 + x₃) / 2`. -/
theorem angularProjDepth_northPole3 (x : UnitSphere 3) :
    angularProjDepth northPole3 x = (1 + (x : EuclideanSpace ℝ (Fin 3)).ofLp 2) / 2 := by
  rw [angularProjDepth, inner_northPole3]

/-- Two points on `UnitSphere 3` with equal `angularProjDepth μ` and equal aligned longitude
`longitude (soSphereAct (alignToNorthPole μ) ·)` are identical. -/
theorem eq_of_angularProjDepth_eq_of_longitude_alignToNorthPole_eq {μ x y : UnitSphere 3}
    (hd : angularProjDepth μ x = angularProjDepth μ y)
    (hl : longitude (soSphereAct (alignToNorthPole μ) x) =
      longitude (soSphereAct (alignToNorthPole μ) y)) : x = y := by
  let A := alignToNorthPole μ
  have hd' : angularProjDepth northPole3 (soSphereAct A x) =
      angularProjDepth northPole3 (soSphereAct A y) := by
    rw [← soSphereAct_alignToNorthPole μ, angularProjDepth_soSphereAct,
      angularProjDepth_soSphereAct]; exact hd
  rw [angularProjDepth_northPole3, angularProjDepth_northPole3] at hd'
  have hrot := eq_of_colatitude_eq_of_longitude_eq (congrArg Real.arccos (by linarith)) hl
  rw [← soSphereAct_inv_soSphereAct A x, ← soSphereAct_inv_soSphereAct A y, hrot]

/-- Distribution-indexed angular projection depth $D_P^{\mathrm{proj}}(x)$, evaluating
`angularProjDepth μ x` at the unique Fisher spherical median `μ` of `P` when one exists and `0`
otherwise. -/
@[expose] noncomputable def distAngularProjDepth {d : ℕ} (P : Measure (UnitSphere d))
    (x : UnitSphere d) : ℝ :=
  @dite _ (∃ μ : UnitSphere d, IsUniqueFisherMedian P μ) (Classical.propDecidable _)
    (fun h ↦ angularProjDepth (Classical.choose h) x) (fun _ ↦ 0)

/-- Definitional unfolding of `distAngularProjDepth`. -/
theorem distAngularProjDepth_def {d : ℕ} (P : Measure (UnitSphere d)) (x : UnitSphere d) :
    distAngularProjDepth P x =
      @dite _ (∃ μ : UnitSphere d, IsUniqueFisherMedian P μ) (Classical.propDecidable _)
        (fun h ↦ angularProjDepth (Classical.choose h) x) (fun _ ↦ 0) := rfl

/-- When `P` has unique Fisher median `μ`, `distAngularProjDepth P x = angularProjDepth μ x`. -/
theorem distAngularProjDepth_of_isUniqueFisherMedian {d : ℕ} {P : Measure (UnitSphere d)}
    {μ : UnitSphere d} (hμ : IsUniqueFisherMedian P μ) (x : UnitSphere d) :
    distAngularProjDepth P x = angularProjDepth μ x := by
  have hex : ∃ m : UnitSphere d, IsUniqueFisherMedian P m := ⟨μ, hμ⟩
  rw [distAngularProjDepth_def, dite_eq_left hex, (Classical.choose_spec hex).eq hμ]

/-- For `P ∈ ℱ_μ`, `distAngularProjDepth P x = angularProjDepth μ x`. -/
theorem distAngularProjDepth_of_isModalSphericalDist {d : ℕ} {P : Measure (UnitSphere d)}
    {μ : UnitSphere d} (hP : IsModalSphericalDist P μ) (x : UnitSphere d) :
    distAngularProjDepth P x = angularProjDepth μ x :=
  distAngularProjDepth_of_isUniqueFisherMedian hP.2.1 x

/-- `distAngularProjDepth` satisfies all properties of `IsSphericalStatisticalDepth`. -/
theorem isSphericalStatisticalDepth_distAngularProjDepth {d : ℕ} :
    IsSphericalStatisticalDepth (distAngularProjDepth (d := d)) := by
  refine ⟨⟨1, fun P μ hP x ↦ ?_⟩, fun P μ hP A x ↦ ?_, fun P μ hP ↦ ?_,
    fun P μ hP x c hc α hα ↦ ?_, fun P μ hP ↦ ?_⟩
  · rw [distAngularProjDepth_of_isModalSphericalDist hP]
    exact ⟨angularProjDepth_nonneg μ x, angularProjDepth_le_one μ x⟩
  · rw [distAngularProjDepth_of_isModalSphericalDist (hP.map_soSphereAct A),
      distAngularProjDepth_of_isModalSphericalDist hP, angularProjDepth_soSphereAct]
  · rw [funext (distAngularProjDepth_of_isModalSphericalDist hP), angularProjDepth_self]
    exact (IsGreatest.csSup_eq (⟨⟨μ, angularProjDepth_self μ⟩, by
      rintro _ ⟨x, rfl⟩; exact angularProjDepth_le_one μ x⟩ :
      IsGreatest (range (angularProjDepth μ)) 1)).symm
  · simp_rw [distAngularProjDepth_of_isModalSphericalDist hP]
    exact angularProjDepth_geodesic_mono hc hα
  · rw [distAngularProjDepth_of_isModalSphericalDist hP, angularProjDepth_neg_self]

/-- Empirical Fisher spherical median objective
$\sum_{k=1}^n \arccos \langle X_k, \gamma \rangle$ for `X : Fin n → UnitSphere d`. -/
@[expose] noncomputable def empiricalFisherObj {d n : ℕ} (X : Fin n → UnitSphere d)
    (γ : UnitSphere d) : ℝ :=
  ∑ k : Fin n, Real.arccos ⟪(X k : EuclideanSpace ℝ (Fin d)), (γ : EuclideanSpace ℝ (Fin d))⟫

/-- Definitional unfolding of `empiricalFisherObj`. -/
theorem empiricalFisherObj_def {d n : ℕ} (X : Fin n → UnitSphere d) (γ : UnitSphere d) :
    empiricalFisherObj X γ = ∑ k : Fin n,
      Real.arccos ⟪(X k : EuclideanSpace ℝ (Fin d)), (γ : EuclideanSpace ℝ (Fin d))⟫ := rfl

/-- Continuity of `empiricalFisherObj X` on `UnitSphere d`. -/
theorem continuous_empiricalFisherObj {d n : ℕ} (X : Fin n → UnitSphere d) :
    Continuous (empiricalFisherObj X) := by
  classical
  change Continuous (fun γ : UnitSphere d ↦ ∑ k ∈ Finset.univ,
    Real.arccos ⟪(X k : EuclideanSpace ℝ (Fin d)), (γ : EuclideanSpace ℝ (Fin d))⟫)
  refine Finset.induction_on Finset.univ continuous_const fun k s hk hs ↦ ?_
  simp only [Finset.sum_insert hk]; exact (continuous_arccos_inner_right (X k)).add hs

/-- Non-negativity of `empiricalFisherObj X`. -/
theorem empiricalFisherObj_nonneg {d n : ℕ} (X : Fin n → UnitSphere d) (γ : UnitSphere d) :
    0 ≤ empiricalFisherObj X γ := Finset.sum_nonneg fun _ _ ↦ Real.arccos_nonneg _

/-- $\mathrm{SO}(d)$-invariance of `empiricalFisherObj` under simultaneous rotation. -/
@[simp] theorem empiricalFisherObj_soSphereAct {d n : ℕ} (A : specialOrthogonalGroup (Fin d) ℝ)
    (X : Fin n → UnitSphere d) (γ : UnitSphere d) :
    empiricalFisherObj (fun k ↦ soSphereAct A (X k)) (soSphereAct A γ) =
      empiricalFisherObj X γ := by simp [empiricalFisherObj]

/-- `μHat` is an empirical Fisher spherical median of `X : Fin n → UnitSphere d`. -/
@[expose] def IsEmpiricalFisherMedian {d n : ℕ} (X : Fin n → UnitSphere d)
    (μHat : UnitSphere d) : Prop := IsMinOn (empiricalFisherObj X) univ μHat

/-- Definitional unfolding of `IsEmpiricalFisherMedian`. -/
theorem isEmpiricalFisherMedian_def {d n : ℕ} (X : Fin n → UnitSphere d) (μHat : UnitSphere d) :
    IsEmpiricalFisherMedian X μHat ↔ IsMinOn (empiricalFisherObj X) univ μHat := Iff.rfl

/-- For `1 ≤ d` and any finite sample `X : Fin n → UnitSphere d`, an empirical Fisher spherical
median exists. -/
theorem exists_isEmpiricalFisherMedian {d n : ℕ} (hd : 1 ≤ d) (X : Fin n → UnitSphere d) :
    ∃ μHat : UnitSphere d, IsEmpiricalFisherMedian X μHat := by
  have hne : (univ : Set (UnitSphere d)).Nonempty :=
    let ⟨x₀⟩ := nonempty_unitSphere hd; ⟨x₀, mem_univ x₀⟩
  obtain ⟨μHat, -, hμHat⟩ :=
    isCompact_univ.exists_isMinOn hne (continuous_empiricalFisherObj X).continuousOn
  exact ⟨μHat, hμHat⟩

/-- $\mathrm{SO}(d)$-equivariance of empirical Fisher spherical medians. -/
theorem IsEmpiricalFisherMedian.map_soSphereAct {d n : ℕ} {X : Fin n → UnitSphere d}
    {μHat : UnitSphere d} (h : IsEmpiricalFisherMedian X μHat)
    (A : specialOrthogonalGroup (Fin d) ℝ) :
    IsEmpiricalFisherMedian (fun k ↦ soSphereAct A (X k)) (soSphereAct A μHat) := by
  intro γ _
  calc empiricalFisherObj (fun k ↦ soSphereAct A (X k)) (soSphereAct A μHat)
    _ = empiricalFisherObj X μHat := empiricalFisherObj_soSphereAct A X μHat
    _ ≤ empiricalFisherObj X (soSphereAct A⁻¹ γ) := h (mem_univ (soSphereAct A⁻¹ γ))
    _ = empiricalFisherObj (fun k ↦ soSphereAct A (X k)) (soSphereAct A (soSphereAct A⁻¹ γ)) :=
      (empiricalFisherObj_soSphereAct A X (soSphereAct A⁻¹ γ)).symm
    _ = empiricalFisherObj (fun k ↦ soSphereAct A (X k)) γ := by rw [soSphereAct_soSphereAct_inv]

/-- Equivalence form of $\mathrm{SO}(d)$-equivariance for `IsEmpiricalFisherMedian`. -/
@[simp] theorem isEmpiricalFisherMedian_soSphereAct_iff {d n : ℕ}
    (A : specialOrthogonalGroup (Fin d) ℝ) (X : Fin n → UnitSphere d) (μHat : UnitSphere d) :
    IsEmpiricalFisherMedian (fun k ↦ soSphereAct A (X k)) (soSphereAct A μHat) ↔
      IsEmpiricalFisherMedian X μHat := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_soSphereAct A⟩
  simpa [soSphereAct_inv_soSphereAct] using h.map_soSphereAct A⁻¹

/-- Empirical angular projection depth
$D^{\mathrm{proj}}(x) = (1 + \langle x, \hat{\mu} \rangle) / 2$ at an empirical Fisher median
`μHat`. -/
@[expose] noncomputable def empiricalAngularProjDepth {d : ℕ} (μHat x : UnitSphere d) : ℝ :=
  angularProjDepth μHat x

/-- Definitional unfolding of `empiricalAngularProjDepth`. -/
theorem empiricalAngularProjDepth_def {d : ℕ} (μHat x : UnitSphere d) :
    empiricalAngularProjDepth μHat x = angularProjDepth μHat x := rfl

/-- Evaluation of `empiricalAngularProjDepth` in terms of `angularProjDepth`. -/
@[simp] theorem empiricalAngularProjDepth_apply {d : ℕ} (μHat x : UnitSphere d) :
    empiricalAngularProjDepth μHat x = angularProjDepth μHat x := rfl

end Papers.arxiv_2311_10639
end
