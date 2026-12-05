module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yagub N. Aliyev, "Geometric Properties of
   Planar and Spherical Interception Curves", arXiv:2305.07873 (v1),
   https://arxiv.org/abs/2305.07873, DOI: https://doi.org/10.3390/axioms12070704. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PaperLib.Analysis.SpecialFunctions.Gudermannian
public import PaperLib.Geometry.Hyperbolic.TriangleExistence
public import PaperLib.Geometry.Sphere.VoronoiComparison

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Spherical Interception Curve and Gudermannian Parametrization

Formalization of Section 3 (arc-length ODE `(6)`, Gudermannian solution `(7)`, Theorem 4, and
Theorem 5) of Yagub N. Aliyev,
*Geometric Properties of Planar and Spherical Interception Curves* (`arXiv:2305.07873v1`).

## Main definitions

* `Papers.«arxiv-2305.07873».spacePt` — canonical point constructor in `EuclideanSpace ℝ (Fin 3)`.
* `Papers.«arxiv-2305.07873».sphericalDist` — geodesic arc distance `\widehat{XY} = ∠XOY` on `S^2`.
* `Papers.«arxiv-2305.07873».sphericalPt` — spherical coordinates `P(θ, φ)` on `S^2`.
* `Papers.«arxiv-2305.07873».equatorPt` — equator point `Q(θ)` on `S^2`.
* `Papers.«arxiv-2305.07873».sphericalTangentT` — the equator intersection `T(θ)` of the tangent
  great circle at `P(θ, Real.gudermannian θ)`.
* `mem_unitSphere_iff` — norm characterization of unit-sphere membership.

## Main results

* `Papers.«arxiv-2305.07873».sphericalDist_eq_metric_sphericalDist` — canonical bridge between
  `sphericalDist` and `Metric.sphericalDist`.
* `Papers.«arxiv-2305.07873».spherical_arcLength_imp_ODE` — differentiating the spherical
  arc-length equation `(6)` yields the ODE `√(sin^2 φ + (φ')^2) = 1`.
* `Papers.«arxiv-2305.07873».gudermannian_paper_formulas` — Section 3 equations `(7)` for
  `Real.gudermannian` (`gd(0) = 0`, `2 arctan(e^θ) - π / 2`, and `arctan(sinh θ)`).
* `Papers.«arxiv-2305.07873».gudermannian_satisfies_arcLength` — `Real.gudermannian θ` solves `(6)`
  and `√(sin^2 φ + (φ')^2) = 1` with `φ(0) = 0` (with `gudermannian_pos` for `θ > 0`).
* `Papers.«arxiv-2305.07873».eq_gudermannian_of_spherical_ODE` — uniqueness of `Real.gudermannian`
  among forward-moving `C^1` solutions of `(6)` with `φ(0) = 0`.
* `Papers.«arxiv-2305.07873».theorem4_dist_PQ_tendsto` — Theorem 4: `lim_{θ → ∞} |PQ| = 0`.
* `Papers.«arxiv-2305.07873».theorem5_part1`, `theorem5_part2`, `theorem5_part3`,
  `theorem5_part4` — Theorem 5 on `\widehat{PT} + \widehat{TQ} = π / 2`, monotonicity/limits
  to `π / 4`, `∠QPT = \widehat{BP}`, and `∠BPT = \widehat{PQ} + π / 2` using
  `InnerProductGeometry.sphericalAngle`.
-/

open Filter Topology Set MeasureTheory

public section

namespace Papers.arxiv_2305_07873

/-! ### 3D Euclidean & Spherical Geometry Helpers -/

/-- Canonical point `(x, y, z)` in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def spacePt (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

lemma spacePt_def (x y z : ℝ) : spacePt x y z = WithLp.toLp 2 ![x, y, z] := rfl

/-- The North Pole `B(0, 0, 1)` on the unit sphere `S^2`. -/
@[expose] noncomputable def northPoleB : EuclideanSpace ℝ (Fin 3) :=
  spacePt 0 0 1

lemma northPoleB_def : northPoleB = spacePt 0 0 1 := rfl

/-- The initial equator point `A(1, 0, 0)` on the unit sphere `S^2`. -/
@[expose] noncomputable def equatorA : EuclideanSpace ℝ (Fin 3) :=
  spacePt 1 0 0

lemma equatorA_def : equatorA = spacePt 1 0 0 := rfl

/-- Geodesic spherical distance `\widehat{XY} = ∠XOY` between points on the unit sphere. -/
@[expose] noncomputable def sphericalDist (X Y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  InnerProductGeometry.angle X Y

lemma sphericalDist_def (X Y : EuclideanSpace ℝ (Fin 3)) :
    sphericalDist X Y = InnerProductGeometry.angle X Y :=
  rfl

/-- Bridge between `sphericalDist` on ambient unit vectors and `PaperLib`'s canonical
`Metric.sphericalDist` on `Metric.sphere 0 1`. -/
theorem sphericalDist_eq_metric_sphericalDist
    (X Y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphericalDist X.1 Y.1 = Metric.sphericalDist X Y := by
  rw [Metric.sphericalDist_eq_angle, sphericalDist_def]

@[simp]
theorem spacePt_apply_zero (x y z : ℝ) : spacePt x y z 0 = x := rfl

@[simp]
theorem spacePt_apply_one (x y z : ℝ) : spacePt x y z 1 = y := rfl

@[simp]
theorem spacePt_apply_two (x y z : ℝ) : spacePt x y z 2 = z := rfl

theorem inner_spacePt (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (spacePt x₁ y₁ z₁) (spacePt x₂ y₂ z₂) = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  simp [spacePt, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem norm_spacePt_sq (x y z : ℝ) :
    ‖spacePt x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_spacePt]
  ring

theorem norm_spacePt_eq_one_iff (x y z : ℝ) :
    ‖spacePt x y z‖ = 1 ↔ x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
  constructor
  · intro h
    rw [← norm_spacePt_sq, h, one_pow]
  · intro h
    have hsq : ‖spacePt x y z‖ ^ 2 = 1 ^ 2 := by rw [norm_spacePt_sq, h, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

theorem mem_unitSphere_iff {X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ ‖X‖ = 1 := by
  rw [Metric.mem_sphere, dist_zero_right]

theorem dist_spacePt (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    dist (spacePt x₁ y₁ z₁) (spacePt x₂ y₂ z₂) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2) := by
  rw [dist_eq_norm]
  have hsub : spacePt x₁ y₁ z₁ - spacePt x₂ y₂ z₂ = spacePt (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
    ext i
    fin_cases i <;> rfl
  rw [hsub]
  have hsq : ‖spacePt (x₁ - x₂) (y₁ - y₂) (z₁ - z₂)‖ ^ 2 =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2) ^ 2 := by
    rw [norm_spacePt_sq, Real.sq_sqrt (by positivity)]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq

theorem cos_sphericalDist_of_unit {X Y : EuclideanSpace ℝ (Fin 3)}
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) :
    Real.cos (sphericalDist X Y) = inner ℝ X Y := by
  unfold sphericalDist
  rw [InnerProductGeometry.cos_angle, hX, hY, mul_one, div_one]

theorem sphericalDist_eq_of_cos_eq {X Y : EuclideanSpace ℝ (Fin 3)}
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi)
    (hcos : inner ℝ X Y = Real.cos θ) :
    sphericalDist X Y = θ := by
  apply Real.injOn_cos
  · exact ⟨InnerProductGeometry.angle_nonneg X Y, InnerProductGeometry.angle_le_pi X Y⟩
  · exact ⟨hθ0, hθpi⟩
  · rw [cos_sphericalDist_of_unit hX hY, hcos]

private theorem norm_tangentProj_of_unit {P X : EuclideanSpace ℝ (Fin 3)}
    (hP : ‖P‖ = 1) (hX : ‖X‖ = 1) :
    ‖X - inner ℝ P X • P‖ = Real.sin (sphericalDist P X) := by
  have hsq : ‖X - inner ℝ P X • P‖ ^ 2 = Real.sin (sphericalDist P X) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    have hPP : inner ℝ P P = 1 := by rw [real_inner_self_eq_norm_sq, hP, one_pow]
    have hXX : inner ℝ X X = 1 := by rw [real_inner_self_eq_norm_sq, hX, one_pow]
    have hXP : inner ℝ X P = inner ℝ P X := real_inner_comm P X
    rw [hPP, hXX, hXP]
    simp only [starRingEnd_apply, star_trivial]
    have hcos : inner ℝ P X = Real.cos (sphericalDist P X) :=
      (cos_sphericalDist_of_unit hP hX).symm
    rw [hcos]
    linarith [Real.sin_sq_add_cos_sq (sphericalDist P X)]
  have hsin : 0 ≤ Real.sin (sphericalDist P X) :=
    Real.sin_nonneg_of_mem_Icc
      ⟨InnerProductGeometry.angle_nonneg P X, InnerProductGeometry.angle_le_pi P X⟩
  exact (sq_eq_sq₀ (norm_nonneg _) hsin).mp hsq

private theorem cos_sphericalAngle_mul_sin {P X Y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    :
    Real.cos (InnerProductGeometry.sphericalAngle X P Y) *
      (Real.sin (sphericalDist P.1 X.1) * Real.sin (sphericalDist P.1 Y.1)) =
      inner ℝ X.1 Y.1 - inner ℝ P.1 X.1 * inner ℝ P.1 Y.1 := by
  have hP : ‖P.1‖ = 1 := mem_unitSphere_iff.mp P.2
  have hX : ‖X.1‖ = 1 := mem_unitSphere_iff.mp X.2
  have hY : ‖Y.1‖ = 1 := mem_unitSphere_iff.mp Y.2
  have hinner :
      inner ℝ (X.1 - inner ℝ P.1 X.1 • P.1) (Y.1 - inner ℝ P.1 Y.1 • P.1) =
        inner ℝ X.1 Y.1 - inner ℝ P.1 X.1 * inner ℝ P.1 Y.1 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    have hPP : inner ℝ P.1 P.1 = 1 := by rw [real_inner_self_eq_norm_sq, hP, one_pow]
    have hXP : inner ℝ X.1 P.1 = inner ℝ P.1 X.1 := real_inner_comm P.1 X.1
    rw [hPP, hXP]
    simp only [starRingEnd_apply, star_trivial]
    ring
  rw [InnerProductGeometry.sphericalAngle_def, InnerProductGeometry.cos_angle,
    norm_tangentProj_of_unit hP hX, norm_tangentProj_of_unit hP hY, hinner]
  by_cases hden : Real.sin (sphericalDist P.1 X.1) * Real.sin (sphericalDist P.1 Y.1) = 0
  · rw [hden, mul_zero]
    rcases mul_eq_zero.mp hden with h1 | h2
    · have hnorm0 : ‖X.1 - inner ℝ P.1 X.1 • P.1‖ = 0 := by
        rw [norm_tangentProj_of_unit hP hX, h1]
      have hvec0 : X.1 - inner ℝ P.1 X.1 • P.1 = 0 := norm_eq_zero.mp hnorm0
      rw [← hinner, hvec0, inner_zero_left]
    · have hnorm0 : ‖Y.1 - inner ℝ P.1 Y.1 • P.1‖ = 0 := by
        rw [norm_tangentProj_of_unit hP hY, h2]
      have hvec0 : Y.1 - inner ℝ P.1 Y.1 • P.1 = 0 := norm_eq_zero.mp hnorm0
      rw [← hinner, hvec0, inner_zero_right]
  · exact div_mul_cancel₀ _ hden

theorem cos_sphericalAngle_of_unit {P X Y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    Real.cos (InnerProductGeometry.sphericalAngle X P Y) =
      (inner ℝ X.1 Y.1 - inner ℝ P.1 X.1 * inner ℝ P.1 Y.1) /
        (Real.sin (sphericalDist P.1 X.1) * Real.sin (sphericalDist P.1 Y.1)) := by
  have hP : ‖P.1‖ = 1 := mem_unitSphere_iff.mp P.2
  have hX : ‖X.1‖ = 1 := mem_unitSphere_iff.mp X.2
  have hY : ‖Y.1‖ = 1 := mem_unitSphere_iff.mp Y.2
  rw [InnerProductGeometry.sphericalAngle_def, InnerProductGeometry.cos_angle,
    norm_tangentProj_of_unit hP hX, norm_tangentProj_of_unit hP hY]
  congr 1
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  have hPP : inner ℝ P.1 P.1 = 1 := by rw [real_inner_self_eq_norm_sq, hP, one_pow]
  have hXP : inner ℝ X.1 P.1 = inner ℝ P.1 X.1 := real_inner_comm P.1 X.1
  rw [hPP, hXP]
  simp only [starRingEnd_apply, star_trivial]
  ring

theorem sphericalAngle_eq_of_cos_eq {P X Y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hPX : 0 < Real.sin (sphericalDist P.1 X.1)) (hPY : 0 < Real.sin (sphericalDist P.1 Y.1))
    {α : ℝ} (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi)
    (hcos : (inner ℝ X.1 Y.1 - inner ℝ P.1 X.1 * inner ℝ P.1 Y.1) /
      (Real.sin (sphericalDist P.1 X.1) * Real.sin (sphericalDist P.1 Y.1)) = Real.cos α) :
    InnerProductGeometry.sphericalAngle X P Y = α := by
  apply Real.injOn_cos
  · rw [InnerProductGeometry.sphericalAngle_def]
    exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  · exact ⟨hα0, hαpi⟩
  · have hden : Real.sin (sphericalDist P.1 X.1) * Real.sin (sphericalDist P.1 Y.1) ≠ 0 :=
      (mul_pos hPX hPY).ne'
    apply mul_right_cancel₀ hden
    rw [cos_sphericalAngle_mul_sin, ← hcos, div_mul_cancel₀ _ hden]

/-! ### Spherical Coordinates, Arc-Length ODE `(6)`, and Gudermannian `(7)` -/

/-- Point `P(θ, φ) = (cos θ sin φ, sin θ sin φ, cos φ)` on the unit sphere `S^2`. -/
@[expose] noncomputable def sphericalPt (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePt (Real.cos θ * Real.sin φ) (Real.sin θ * Real.sin φ) (Real.cos φ)

lemma sphericalPt_def (θ φ : ℝ) :
    sphericalPt θ φ =
      spacePt (Real.cos θ * Real.sin φ) (Real.sin θ * Real.sin φ) (Real.cos φ) := rfl

/-- Point `Q(θ) = (cos θ, sin θ, 0)` on the equator `z = 0, x^2 + y^2 = 1`. -/
@[expose] noncomputable def equatorPt (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePt (Real.cos θ) (Real.sin θ) 0

lemma equatorPt_def (θ : ℝ) : equatorPt θ = spacePt (Real.cos θ) (Real.sin θ) 0 := rfl

theorem norm_sphericalPt (θ φ : ℝ) : ‖sphericalPt θ φ‖ = 1 := by
  rw [sphericalPt, norm_spacePt_eq_one_iff]
  have h1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have h2 : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  linear_combination Real.sin φ ^ 2 * h1 + h2

theorem sphericalPt_mem_sphere (θ φ : ℝ) :
    sphericalPt θ φ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  mem_unitSphere_iff.mpr (norm_sphericalPt θ φ)

theorem norm_equatorPt (θ : ℝ) : ‖equatorPt θ‖ = 1 := by
  rw [equatorPt, norm_spacePt_eq_one_iff]
  linear_combination Real.sin_sq_add_cos_sq θ

theorem equatorPt_mem_sphere (θ : ℝ) :
    equatorPt θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  mem_unitSphere_iff.mpr (norm_equatorPt θ)

theorem norm_northPoleB : ‖northPoleB‖ = 1 := by
  rw [northPoleB, norm_spacePt_eq_one_iff]
  norm_num

theorem northPoleB_mem_sphere :
    northPoleB ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  mem_unitSphere_iff.mpr norm_northPoleB

theorem norm_equatorA : ‖equatorA‖ = 1 := by
  rw [equatorA, norm_spacePt_eq_one_iff]
  norm_num

theorem equatorA_mem_sphere :
    equatorA ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  mem_unitSphere_iff.mpr norm_equatorA

theorem sphericalDist_northPoleB_sphericalPt (θ : ℝ) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφpi : φ ≤ Real.pi) :
    sphericalDist northPoleB (sphericalPt θ φ) = φ := by
  refine sphericalDist_eq_of_cos_eq norm_northPoleB (norm_sphericalPt θ φ) hφ0 hφpi ?_
  unfold northPoleB sphericalPt
  rw [inner_spacePt]
  ring

theorem sphericalDist_sphericalPt_equatorPt (θ : ℝ) {φ : ℝ}
    (hφ0 : -(Real.pi / 2) ≤ φ) (hφ1 : φ ≤ Real.pi / 2) :
    sphericalDist (sphericalPt θ φ) (equatorPt θ) = Real.pi / 2 - φ := by
  refine sphericalDist_eq_of_cos_eq (norm_sphericalPt θ φ) (norm_equatorPt θ)
    (by linarith) (by linarith) ?_
  unfold sphericalPt equatorPt
  rw [inner_spacePt, Real.cos_pi_div_two_sub]
  linear_combination Real.sin φ * Real.sin_sq_add_cos_sq θ

/-- Velocity vector of `t ↦ sphericalPt t (φ t)` in spherical coordinates `(θ, φ(θ))`. -/
theorem hasDerivAt_sphericalPt_comp {φ : ℝ → ℝ} {θ dφ : ℝ} (hφ : HasDerivAt φ dφ θ) :
    HasDerivAt (fun t : ℝ ↦ sphericalPt t (φ t))
      (spacePt
        (-Real.sin θ * Real.sin (φ θ) + dφ * Real.cos θ * Real.cos (φ θ))
        (Real.cos θ * Real.sin (φ θ) + dφ * Real.sin θ * Real.cos (φ θ))
        (-dφ * Real.sin (φ θ))) θ := by
  have hx : HasDerivAt (fun t : ℝ ↦ Real.cos t * Real.sin (φ t))
      (-Real.sin θ * Real.sin (φ θ) + dφ * Real.cos θ * Real.cos (φ θ)) θ := by
    convert (Real.hasDerivAt_cos θ).mul (hφ.sin) using 1
    ring
  have hy : HasDerivAt (fun t : ℝ ↦ Real.sin t * Real.sin (φ t))
      (Real.cos θ * Real.sin (φ θ) + dφ * Real.sin θ * Real.cos (φ θ)) θ := by
    convert (Real.hasDerivAt_sin θ).mul (hφ.sin) using 1
    ring
  have hz : HasDerivAt (fun t : ℝ ↦ Real.cos (φ t)) (-dφ * Real.sin (φ θ)) θ := by
    convert hφ.cos using 1
    ring
  let e0 := (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 0)
  let e1 := (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 1)
  let e2 := (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 2)
  have hpi : HasDerivAt
      (fun t : ℝ ↦
        e0 (Real.cos t * Real.sin (φ t)) + e1 (Real.sin t * Real.sin (φ t)) +
          e2 (Real.cos (φ t)))
      (e0 (-Real.sin θ * Real.sin (φ θ) + dφ * Real.cos θ * Real.cos (φ θ)) +
        e1 (Real.cos θ * Real.sin (φ θ) + dφ * Real.sin θ * Real.cos (φ θ)) +
        e2 (-dφ * Real.sin (φ θ))) θ :=
    ((e0.hasFDerivAt.comp_hasDerivAt θ hx).add
      (e1.hasFDerivAt.comp_hasDerivAt θ hy)).add
      (e2.hasFDerivAt.comp_hasDerivAt θ hz)
  have hfn :
      (fun t : ℝ ↦
        e0 (Real.cos t * Real.sin (φ t)) + e1 (Real.sin t * Real.sin (φ t)) +
          e2 (Real.cos (φ t))) =
      fun t : ℝ ↦ ![Real.cos t * Real.sin (φ t), Real.sin t * Real.sin (φ t), Real.cos (φ t)] := by
    ext t i
    fin_cases i <;> simp [e0, e1, e2]
  have hval :
      e0 (-Real.sin θ * Real.sin (φ θ) + dφ * Real.cos θ * Real.cos (φ θ)) +
        e1 (Real.cos θ * Real.sin (φ θ) + dφ * Real.sin θ * Real.cos (φ θ)) +
        e2 (-dφ * Real.sin (φ θ)) =
      ![-Real.sin θ * Real.sin (φ θ) + dφ * Real.cos θ * Real.cos (φ θ),
        Real.cos θ * Real.sin (φ θ) + dφ * Real.sin θ * Real.cos (φ θ),
        -dφ * Real.sin (φ θ)] := by
    ext i
    fin_cases i <;> simp [e0, e1, e2]
  rw [hfn, hval] at hpi
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
    θ hpi

/-- Speed formula `‖(d/dθ) P(θ, φ(θ))‖ = √(sin^2 φ + (φ')^2)` from `(6)`. -/
theorem norm_deriv_sphericalPt_comp {φ : ℝ → ℝ} {θ dφ : ℝ} (hφ : HasDerivAt φ dφ θ) :
    ‖deriv (fun t : ℝ ↦ sphericalPt t (φ t)) θ‖ =
      Real.sqrt (Real.sin (φ θ) ^ 2 + dφ ^ 2) := by
  rw [(hasDerivAt_sphericalPt_comp hφ).deriv]
  have hsq : ‖spacePt
      (-Real.sin θ * Real.sin (φ θ) + dφ * Real.cos θ * Real.cos (φ θ))
      (Real.cos θ * Real.sin (φ θ) + dφ * Real.sin θ * Real.cos (φ θ))
      (-dφ * Real.sin (φ θ))‖ ^ 2 =
      Real.sqrt (Real.sin (φ θ) ^ 2 + dφ ^ 2) ^ 2 := by
    rw [norm_spacePt_sq, Real.sq_sqrt (by positivity)]
    have h1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have h2 : Real.sin (φ θ) ^ 2 + Real.cos (φ θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq (φ θ)
    linear_combination (Real.sin (φ θ) ^ 2 + dφ ^ 2 * Real.cos (φ θ) ^ 2) * h1 + dφ ^ 2 * h2
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq

/-- Differentiating the spherical arc-length equation `(6)` yields the differential equation
`√(sin^2 φ + (φ')^2) = 1` on the nonempty open interval `(0, a)`. -/
theorem spherical_arcLength_imp_ODE {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {a : ℝ} (ha : 0 < a)
    (harc : ∀ θ ∈ Ico (0 : ℝ) a,
      ∫ t in (0 : ℝ)..θ, ‖deriv (fun s : ℝ ↦ sphericalPt s (φ s)) t‖ = θ) :
    (Ioo (0 : ℝ) a).Nonempty ∧
      ∀ θ ∈ Ioo (0 : ℝ) a, Real.sqrt (Real.sin (φ θ) ^ 2 + deriv φ θ ^ 2) = 1 := by
  have hφ'_cont : Continuous (deriv φ) := by
    have hcd : ContDiff ℝ 0 (fun t : ℝ ↦ fderiv ℝ φ t 1) :=
      (hφ.contDiff_fderiv_apply (by decide : (0 : WithTop ℕ∞) + 1 ≤ 1)).comp
        (contDiff_id.prodMk contDiff_const)
    simpa only [fderiv_eq_smul_deriv, smul_eq_mul, one_mul] using hcd.continuous
  let g : ℝ → ℝ := fun t ↦ ‖deriv (fun s : ℝ ↦ sphericalPt s (φ s)) t‖
  have hg_eq : g = fun t ↦ Real.sqrt (Real.sin (φ t) ^ 2 + deriv φ t ^ 2) := by
    ext t
    exact norm_deriv_sphericalPt_comp (hφ.differentiable one_ne_zero t).hasDerivAt
  have hg_cont : Continuous g := by
    rw [hg_eq]
    exact (((Real.continuous_sin.comp hφ.continuous).pow 2).add (hφ'_cont.pow 2)).sqrt
  refine ⟨nonempty_Ioo.mpr ha, fun θ hθ ↦ ?_⟩
  have hint_deriv : HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, g t) (g θ) θ :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 θ)
      (hg_cont.stronglyMeasurableAtFilter volume (nhds θ)) hg_cont.continuousAt
  have hev : (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, g t) =ᶠ[nhds θ] id := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with s hs
    exact harc s ⟨hs.1.le, hs.2⟩
  have hid_deriv : HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, g t) 1 θ :=
    (hasDerivAt_id θ).congr_of_eventuallyEq hev
  rw [← norm_deriv_sphericalPt_comp (hφ.differentiable one_ne_zero θ).hasDerivAt]
  exact hint_deriv.unique hid_deriv

theorem gudermannian_pos {θ : ℝ} (hθ : 0 < θ) : 0 < Real.gudermannian θ :=
  Real.gudermannian_zero ▸ Real.strictMono_gudermannian hθ

/-- `φ(θ) = Real.gudermannian θ` satisfies the ODE `√(sin^2 φ + (φ')^2) = 1` and arc-length
condition `(6)`: `∫_0^θ ‖(d/dt) P(t, φ(t))‖ dt = θ` for all `θ ≥ 0`. -/
theorem gudermannian_satisfies_arcLength (θ : ℝ) :
    Real.sqrt (Real.sin (Real.gudermannian θ) ^ 2 + deriv Real.gudermannian θ ^ 2) = 1 ∧
      ∫ t in (0 : ℝ)..θ, ‖deriv (fun s : ℝ ↦ sphericalPt s (Real.gudermannian s)) t‖ = θ := by
  have hd : ∀ t : ℝ, HasDerivAt Real.gudermannian (Real.cos (Real.gudermannian t)) t := fun t ↦
    Real.cos_gudermannian t ▸ Real.hasDerivAt_gudermannian t
  have hspeed : ∀ t : ℝ, ‖deriv (fun s : ℝ ↦ sphericalPt s (Real.gudermannian s)) t‖ = 1 := by
    intro t
    rw [norm_deriv_sphericalPt_comp (hd t), Real.sin_sq_add_cos_sq, Real.sqrt_one]
  refine ⟨?_, ?_⟩
  · rw [(hd θ).deriv, Real.sin_sq_add_cos_sq, Real.sqrt_one]
  · simp [hspeed]

/-- Uniqueness of the forward-moving `C^1` solution to the spherical interception ODE `(6)`:
any `C^1` function `φ : ℝ → ℝ` with `φ 0 = 0`, `0 < deriv φ t`, and
`√(sin^2 (φ t) + (φ' t)^2) = 1` for all `t : ℝ` equals `Real.gudermannian`. -/
theorem eq_gudermannian_of_spherical_ODE {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (h0 : φ 0 = 0)
    (hpos : ∀ t : ℝ, 0 < deriv φ t)
    (hode : ∀ t : ℝ, Real.sqrt (Real.sin (φ t) ^ 2 + deriv φ t ^ 2) = 1) :
    φ = Real.gudermannian := by
  have hcos_sq : ∀ t : ℝ, Real.cos (φ t) ^ 2 = deriv φ t ^ 2 := by
    intro t
    have hsq : Real.sin (φ t) ^ 2 + deriv φ t ^ 2 = 1 := by
      have h := congrArg (· ^ 2) (hode t)
      rwa [Real.sq_sqrt (by positivity), one_pow] at h
    linarith [Real.sin_sq_add_cos_sq (φ t)]
  have hcos_ne : ∀ t : ℝ, Real.cos (φ t) ≠ 0 := by
    intro t hc
    have hsq := hcos_sq t
    rw [hc, zero_pow two_ne_zero] at hsq
    linarith [sq_pos_of_pos (hpos t)]
  have hcos_pos : ∀ t : ℝ, 0 < Real.cos (φ t) := by
    intro t
    by_contra hle
    push Not at hle
    have hlt : Real.cos (φ t) < 0 := lt_of_le_of_ne hle (hcos_ne t)
    have hc0 : Real.cos (φ 0) = 1 := by rw [h0, Real.cos_zero]
    have hcont : Continuous (fun s : ℝ ↦ Real.cos (φ s)) :=
      Real.continuous_cos.comp hφ.continuous
    rcases le_total 0 t with ht | ht
    · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' ht hcont.continuousOn
        ⟨hlt.le, by linarith⟩
      exact hcos_ne c hc
    · obtain ⟨c, _, hc⟩ := intermediate_value_Icc ht hcont.continuousOn
        ⟨hlt.le, by linarith⟩
      exact hcos_ne c hc
  have hderiv_eq : ∀ t : ℝ, deriv φ t = Real.cos (φ t) := fun t ↦
    (sq_eq_sq₀ (hpos t).le (hcos_pos t).le).mp (hcos_sq t).symm
  have hφ_mem : ∀ t : ℝ, φ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro t
    refine ⟨?_, ?_⟩
    · by_contra hle
      push Not at hle
      have hmem : -(Real.pi / 2) ∈ Icc (φ t) (φ 0) := ⟨hle, by rw [h0]; linarith [Real.pi_pos]⟩
      rcases le_total 0 t with ht | ht
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' ht hφ.continuous.continuousOn hmem
        exact hcos_ne c (by rw [hc, Real.cos_neg, Real.cos_pi_div_two])
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc ht hφ.continuous.continuousOn hmem
        exact hcos_ne c (by rw [hc, Real.cos_neg, Real.cos_pi_div_two])
    · by_contra hge
      push Not at hge
      have hmem : Real.pi / 2 ∈ Icc (φ 0) (φ t) := ⟨by rw [h0]; linarith [Real.pi_pos], hge⟩
      rcases le_total 0 t with ht | ht
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc ht hφ.continuous.continuousOn hmem
        exact hcos_ne c (by rw [hc, Real.cos_pi_div_two])
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' ht hφ.continuous.continuousOn hmem
        exact hcos_ne c (by rw [hc, Real.cos_pi_div_two])
  let g : ℝ → ℝ := fun t ↦ Real.invGudermannian (φ t) - t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have hφ_d : HasDerivAt φ (Real.cos (φ t)) t := by
      rw [← hderiv_eq t]
      exact (hφ.differentiable one_ne_zero t).hasDerivAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ Real.invGudermannian (φ s))
        ((Real.cos (φ t))⁻¹ * Real.cos (φ t)) t :=
      (Real.hasDerivAt_invGudermannian (hφ_mem t)).comp t hφ_d
    rw [inv_mul_cancel₀ (hcos_ne t)] at hcomp
    have hsub := hcomp.sub (hasDerivAt_id t)
    rwa [sub_self] at hsub
  have hg_const : ∀ t : ℝ, g t = g 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  ext t
  have hgt : Real.invGudermannian (φ t) = t := by
    have h := hg_const t
    dsimp only [g] at h
    rw [h0, Real.invGudermannian_zero, sub_zero] at h
    linarith
  calc φ t = Real.gudermannian (Real.invGudermannian (φ t)) :=
      (Real.gudermannian_invGudermannian (hφ_mem t)).symm
    _ = Real.gudermannian t := by rw [hgt]

/-- Section 3 equations `(7)`: the Gudermannian function satisfies `gd(0) = 0`,
`gd(θ) = 2 arctan(exp θ) - π / 2`, and `gd(θ) = arctan(sinh θ)`. -/
theorem gudermannian_paper_formulas (θ : ℝ) :
    Real.gudermannian 0 = 0 ∧
      Real.gudermannian θ = 2 * Real.arctan (Real.exp θ) - Real.pi / 2 ∧
      Real.gudermannian θ = Real.arctan (Real.sinh θ) :=
  ⟨Real.gudermannian_zero, Real.gudermannian_eq_two_arctan_exp_sub θ, Real.gudermannian_def θ⟩

/-! ### Theorem 4: Asymptotic Convergence `lim_{θ → ∞} |PQ| = 0` -/

/-- **Theorem 4**: Along the spherical interception curve `P(θ, φ(θ))`, as `θ → +∞`, both the
Euclidean distance `|PQ|` and spherical distance `\widehat{PQ}` converge to `0`. -/
theorem theorem4_dist_PQ_tendsto :
    Tendsto
      (fun θ : ℝ ↦ dist (sphericalPt θ (Real.gudermannian θ)) (equatorPt θ))
      atTop (nhds 0) ∧
    Tendsto
      (fun θ : ℝ ↦ sphericalDist (sphericalPt θ (Real.gudermannian θ)) (equatorPt θ))
      atTop (nhds 0) := by
  have hgd_lim : Tendsto Real.gudermannian atTop (nhds (Real.pi / 2)) :=
    Real.tendsto_gudermannian_atTop.mono_right nhdsWithin_le_nhds
  have hconst : Tendsto (fun _ : ℝ ↦ Real.pi / 2) atTop (nhds (Real.pi / 2)) := tendsto_const_nhds
  have h0 : Tendsto (fun θ : ℝ ↦ Real.pi / 2 - Real.gudermannian θ) atTop (nhds 0) := by
    simpa using hconst.sub hgd_lim
  have h_sph : Tendsto
      (fun θ : ℝ ↦ sphericalDist (sphericalPt θ (Real.gudermannian θ)) (equatorPt θ))
      atTop (nhds 0) := by
    have heq :
        (fun θ : ℝ ↦ sphericalDist (sphericalPt θ (Real.gudermannian θ)) (equatorPt θ)) =
          fun θ : ℝ ↦ Real.pi / 2 - Real.gudermannian θ := by
      ext θ
      exact sphericalDist_sphericalPt_equatorPt θ
        (Real.neg_pi_div_two_lt_gudermannian θ).le (Real.gudermannian_lt_pi_div_two θ).le
    rw [heq]
    exact h0
  refine ⟨?_, h_sph⟩
  have heq_euc : (fun θ : ℝ ↦ dist (sphericalPt θ (Real.gudermannian θ)) (equatorPt θ)) =
      fun θ : ℝ ↦ 2 * Real.sin ((Real.pi / 2 - Real.gudermannian θ) / 2) := by
    ext θ
    unfold sphericalPt equatorPt
    rw [dist_spacePt]
    have h1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have h2 : Real.sin (Real.gudermannian θ) ^ 2 + Real.cos (Real.gudermannian θ) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (Real.gudermannian θ)
    have hcos_sub :
        Real.cos (Real.pi / 2 - Real.gudermannian θ) = Real.sin (Real.gudermannian θ) :=
      Real.cos_pi_div_two_sub _
    have hhalf : 2 * (1 - Real.sin (Real.gudermannian θ)) =
        (2 * Real.sin ((Real.pi / 2 - Real.gudermannian θ) / 2)) ^ 2 := by
      have h2a :
          2 * ((Real.pi / 2 - Real.gudermannian θ) / 2) = Real.pi / 2 - Real.gudermannian θ := by
        ring
      have h3 : Real.sin ((Real.pi / 2 - Real.gudermannian θ) / 2) ^ 2 +
          Real.cos ((Real.pi / 2 - Real.gudermannian θ) / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
      calc 2 * (1 - Real.sin (Real.gudermannian θ))
          = 2 * (1 - Real.cos (2 * ((Real.pi / 2 - Real.gudermannian θ) / 2))) := by
              rw [← hcos_sub, h2a]
        _ = 2 * (1 - (2 * Real.cos ((Real.pi / 2 - Real.gudermannian θ) / 2) ^ 2 - 1)) := by
              rw [Real.cos_two_mul]
        _ = (2 * Real.sin ((Real.pi / 2 - Real.gudermannian θ) / 2)) ^ 2 := by
              linarith [h3]
    have hrad : (Real.cos θ * Real.sin (Real.gudermannian θ) - Real.cos θ) ^ 2 +
        (Real.sin θ * Real.sin (Real.gudermannian θ) - Real.sin θ) ^ 2 +
        (Real.cos (Real.gudermannian θ) - 0) ^ 2 =
        2 * (1 - Real.sin (Real.gudermannian θ)) := by
      linear_combination (Real.sin (Real.gudermannian θ) - 1) ^ 2 * h1 + h2
    have hsin_nonneg : 0 ≤ 2 * Real.sin ((Real.pi / 2 - Real.gudermannian θ) / 2) := by
      have h0' : 0 ≤ (Real.pi / 2 - Real.gudermannian θ) / 2 := by
        linarith [Real.gudermannian_lt_pi_div_two θ]
      have hpi : (Real.pi / 2 - Real.gudermannian θ) / 2 ≤ Real.pi := by
        linarith [Real.neg_pi_div_two_lt_gudermannian θ, Real.pi_pos]
      have hs := Real.sin_nonneg_of_mem_Icc ⟨h0', hpi⟩
      positivity
    rw [hrad, hhalf, Real.sqrt_sq hsin_nonneg]
  rw [heq_euc]
  have hlim : Tendsto (fun θ : ℝ ↦ (Real.pi / 2 - Real.gudermannian θ) / 2) atTop (nhds 0) := by
    simpa using h0.div_const 2
  simpa using ((Real.continuous_sin.tendsto 0).comp hlim).const_mul 2

/-! ### Theorem 5: Tangent Great Circle Properties on `S^2` -/

/-- The point `T(θ) = (cos Θ, sin Θ, 0)` with `Θ = θ + arctan(tanh θ)` where the great circle
tangent to the interception curve at `P(θ, φ(θ))` intersects the equator `z = 0`. -/
@[expose] noncomputable def sphericalTangentT (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  equatorPt (θ + Real.arctan (Real.tanh θ))

lemma sphericalTangentT_def (θ : ℝ) :
    sphericalTangentT θ = equatorPt (θ + Real.arctan (Real.tanh θ)) := rfl

theorem sphericalTangentT_mem_sphere (θ : ℝ) :
    sphericalTangentT θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  equatorPt_mem_sphere _

private lemma gudermannian_tangent_props {θ : ℝ} (hθ : 0 < θ) :
    0 < Real.gudermannian θ ∧
    Real.gudermannian θ < Real.pi / 2 ∧
    0 < Real.sin (Real.gudermannian θ) ∧
    0 < Real.cos (Real.gudermannian θ) ∧
    Real.sin (Real.gudermannian θ) = Real.tanh θ ∧
    0 < Real.arctan (Real.tanh θ) ∧
    Real.arctan (Real.tanh θ) < Real.pi / 2 ∧
    0 < Real.cos (Real.arctan (Real.tanh θ)) ∧
    Real.sin (Real.arctan (Real.tanh θ)) =
      Real.sin (Real.gudermannian θ) * Real.cos (Real.arctan (Real.tanh θ)) := by
  have hφ_pos : 0 < Real.gudermannian θ := gudermannian_pos hθ
  have hφ_lt : Real.gudermannian θ < Real.pi / 2 := Real.gudermannian_lt_pi_div_two θ
  have hsinφ_pos : 0 < Real.sin (Real.gudermannian θ) :=
    Real.sin_pos_of_mem_Ioo ⟨hφ_pos, by linarith [Real.pi_pos]⟩
  have hcosφ_pos : 0 < Real.cos (Real.gudermannian θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ_lt⟩
  have hsin_gd : Real.sin (Real.gudermannian θ) = Real.tanh θ := Real.sin_gudermannian θ
  have hα_pos : 0 < Real.arctan (Real.tanh θ) :=
    Real.arctan_pos.mpr (by rw [← hsin_gd]; exact hsinφ_pos)
  have hα_lt : Real.arctan (Real.tanh θ) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two (Real.tanh θ)
  have hcosα_pos : 0 < Real.cos (Real.arctan (Real.tanh θ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt⟩
  have htanα : Real.tan (Real.arctan (Real.tanh θ)) = Real.sin (Real.gudermannian θ) := by
    rw [Real.tan_arctan, hsin_gd]
  have hsinα : Real.sin (Real.arctan (Real.tanh θ)) =
      Real.sin (Real.gudermannian θ) * Real.cos (Real.arctan (Real.tanh θ)) := by
    rw [Real.tan_eq_sin_div_cos, div_eq_iff hcosα_pos.ne'] at htanα
    exact htanα
  exact ⟨hφ_pos, hφ_lt, hsinφ_pos, hcosφ_pos, hsin_gd, hα_pos, hα_lt, hcosα_pos, hsinα⟩

/-- `T(θ)` is the unique point on the equator (`T ∈ S^2`, `T_z = 0`) lying on the great circle
tangent to the interception curve at `P(θ, φ(θ))` in the forward tangent direction (`b > 0`). -/
theorem sphericalTangentT_on_tangent_great_circle {θ : ℝ} (hθ : 0 < θ) :
    sphericalTangentT θ 2 = 0 ∧
      (∃ a b : ℝ, 0 < b ∧
        sphericalTangentT θ =
          a • sphericalPt θ (Real.gudermannian θ) +
            b • deriv (fun s : ℝ ↦ sphericalPt s (Real.gudermannian s)) θ) ∧
      (∀ T ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        T 2 = 0 →
        (∃ a b : ℝ, 0 < b ∧
          T = a • sphericalPt θ (Real.gudermannian θ) +
            b • deriv (fun s : ℝ ↦ sphericalPt s (Real.gudermannian s)) θ) →
        T = sphericalTangentT θ) := by
  obtain ⟨_, _, _, hcosφ_pos, _, _, _, hcosα_pos, hsinα⟩ := gudermannian_tangent_props hθ
  set φ := Real.gudermannian θ
  set α := Real.arctan (Real.tanh θ)
  have hd : HasDerivAt Real.gudermannian (Real.cos φ) θ :=
    Real.cos_gudermannian θ ▸ Real.hasDerivAt_gudermannian θ
  have hderiv : deriv (fun s : ℝ ↦ sphericalPt s (Real.gudermannian s)) θ =
      spacePt
        (-Real.sin θ * Real.sin φ + Real.cos φ * Real.cos θ * Real.cos φ)
        (Real.cos θ * Real.sin φ + Real.cos φ * Real.sin θ * Real.cos φ)
        (-Real.cos φ * Real.sin φ) :=
    (hasDerivAt_sphericalPt_comp hd).deriv
  have hex : sphericalTangentT θ =
      (Real.cos α * Real.sin φ) • sphericalPt θ φ +
        Real.cos α • deriv (fun s : ℝ ↦ sphericalPt s (Real.gudermannian s)) θ := by
    rw [hderiv]
    unfold sphericalTangentT equatorPt sphericalPt
    ext i
    fin_cases i
    · dsimp [spacePt, φ, α]
      rw [Real.cos_add, hsinα]
      dsimp only [φ]
      have htrig : Real.sin (Real.gudermannian θ) ^ 2 + Real.cos (Real.gudermannian θ) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq _
      linear_combination -Real.cos θ * Real.cos (Real.arctan (Real.tanh θ)) * htrig
    · dsimp [spacePt, φ, α]
      rw [Real.sin_add, hsinα]
      dsimp only [φ]
      have htrig : Real.sin (Real.gudermannian θ) ^ 2 + Real.cos (Real.gudermannian θ) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq _
      linear_combination -Real.sin θ * Real.cos (Real.arctan (Real.tanh θ)) * htrig
    · dsimp [spacePt]
      ring
  refine ⟨rfl, ⟨Real.cos α * Real.sin φ, Real.cos α, hcosα_pos, hex⟩, ?_⟩
  intro T hT_sph hTz ⟨a, b, hb, hT⟩
  have ha : a = b * Real.sin φ := by
    have h2 : T 2 = a * sphericalPt θ φ 2 +
        b * deriv (fun s : ℝ ↦ sphericalPt s (Real.gudermannian s)) θ 2 := by
      rw [hT]
      rfl
    rw [hTz, hderiv] at h2
    simp only [sphericalPt, spacePt_apply_two] at h2
    have hfac : Real.cos φ * (a - b * Real.sin φ) = 0 := by linarith
    have hsub : a - b * Real.sin φ = 0 := (mul_eq_zero.mp hfac).resolve_left hcosφ_pos.ne'
    linarith
  set w := Real.sin φ • sphericalPt θ φ +
    deriv (fun s : ℝ ↦ sphericalPt s (Real.gudermannian s)) θ
  have hTw : T = b • w := by
    rw [hT, ha, smul_add, ← smul_assoc, smul_eq_mul]
  have hSw : sphericalTangentT θ = Real.cos α • w := by
    rw [hex, smul_add, ← smul_assoc, smul_eq_mul]
  have hratio : T = (b / Real.cos α) • sphericalTangentT θ := by
    rw [hTw, hSw, smul_smul, div_mul_cancel₀ _ hcosα_pos.ne']
  have hnorm_T : ‖T‖ = 1 := mem_unitSphere_iff.mp hT_sph
  have hnorm_S : ‖sphericalTangentT θ‖ = 1 := norm_equatorPt _
  have hpos_r : 0 < b / Real.cos α := div_pos hb hcosα_pos
  have hr1 : b / Real.cos α = 1 := by
    have h1 : ‖T‖ = ‖(b / Real.cos α) • sphericalTangentT θ‖ := congrArg norm hratio
    rw [hnorm_T, norm_smul, Real.norm_of_nonneg hpos_r.le, hnorm_S, mul_one] at h1
    exact h1.symm
  rw [hratio, hr1, one_smul]

/-- Explicit arc formulas `\widehat{TQ} = arctan(tanh θ)` and
`\widehat{PT} = π / 2 - arctan(tanh θ)` for `θ > 0`. -/
theorem theorem5_arc_formulas {θ : ℝ} (hθ : 0 < θ) :
    sphericalDist (sphericalTangentT θ) (equatorPt θ) = Real.arctan (Real.tanh θ) ∧
      sphericalDist (sphericalPt θ (Real.gudermannian θ)) (sphericalTangentT θ) =
        Real.pi / 2 - Real.arctan (Real.tanh θ) := by
  obtain ⟨_, _, _, _, hsin_gd, hα_pos, hα_lt, _, _⟩ := gudermannian_tangent_props hθ
  set φ := Real.gudermannian θ
  set α := Real.arctan (Real.tanh θ)
  have hTQ : sphericalDist (sphericalTangentT θ) (equatorPt θ) = α := by
    unfold sphericalTangentT
    refine sphericalDist_eq_of_cos_eq (norm_equatorPt _) (norm_equatorPt _)
      hα_pos.le (by linarith [Real.pi_pos]) ?_
    unfold equatorPt
    rw [inner_spacePt, Real.cos_add, Real.sin_add]
    have h1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    linear_combination Real.cos α * h1
  refine ⟨hTQ, ?_⟩
  unfold sphericalTangentT
  refine sphericalDist_eq_of_cos_eq (norm_sphericalPt _ _) (norm_equatorPt _)
    (by linarith) (by linarith [Real.pi_pos]) ?_
  unfold equatorPt sphericalPt
  rw [inner_spacePt, Real.cos_add, Real.sin_add, Real.cos_pi_div_two_sub]
  have h1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hcosα_eq : Real.cos (Real.arctan (Real.tanh θ)) = (Real.sqrt (1 + Real.sin φ ^ 2))⁻¹ := by
    rw [Real.cos_arctan, hsin_gd, one_div]
  have hsinα_eq : Real.sin (Real.arctan (Real.tanh θ)) =
      Real.sin φ * (Real.sqrt (1 + Real.sin φ ^ 2))⁻¹ := by
    rw [Real.sin_arctan, hsin_gd, div_eq_mul_inv]
  have hne : Real.sqrt (1 + Real.sin φ ^ 2) ≠ 0 := by positivity
  rw [hcosα_eq, hsinα_eq]
  field_simp [hne]
  linear_combination Real.sin φ * h1

/-- **Theorem 5 (part 1)**: `\widehat{PT} + \widehat{TQ} = π / 2` independent of `θ > 0`. -/
theorem theorem5_part1 {θ : ℝ} (hθ : 0 < θ) :
    sphericalDist (sphericalPt θ (Real.gudermannian θ)) (sphericalTangentT θ) +
      sphericalDist (sphericalTangentT θ) (equatorPt θ) = Real.pi / 2 := by
  obtain ⟨hTQ, hPT⟩ := theorem5_arc_formulas hθ
  linarith

/-- **Theorem 5 (part 2)**: As `θ > 0` increases, `\widehat{TQ}` strictly increases,
`\widehat{PT}` strictly decreases, and both converge to `π / 4` as `θ → +∞`. -/
theorem theorem5_part2 :
    StrictMonoOn
        (fun θ : ℝ ↦ sphericalDist (sphericalTangentT θ) (equatorPt θ)) (Ioi 0) ∧
      StrictAntiOn
        (fun θ : ℝ ↦ sphericalDist (sphericalPt θ (Real.gudermannian θ)) (sphericalTangentT θ))
        (Ioi 0) ∧
      Tendsto (fun θ : ℝ ↦ sphericalDist (sphericalTangentT θ) (equatorPt θ))
        atTop (nhds (Real.pi / 4)) ∧
      Tendsto
        (fun θ : ℝ ↦ sphericalDist (sphericalPt θ (Real.gudermannian θ)) (sphericalTangentT θ))
        atTop (nhds (Real.pi / 4)) := by
  have hmono_TQ : StrictMonoOn
      (fun θ : ℝ ↦ sphericalDist (sphericalTangentT θ) (equatorPt θ)) (Ioi 0) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hlt
    dsimp only
    rw [(theorem5_arc_formulas hθ₁).1, (theorem5_arc_formulas hθ₂).1,
      ← Real.sin_gudermannian θ₁, ← Real.sin_gudermannian θ₂]
    refine Real.arctan_strictMono
      (Real.sin_lt_sin_of_lt_of_le_pi_div_two ?_ ?_ (Real.strictMono_gudermannian hlt))
    · linarith [Real.neg_pi_div_two_lt_gudermannian θ₁]
    · exact (Real.gudermannian_lt_pi_div_two θ₂).le
  have hanti_PT : StrictAntiOn
      (fun θ : ℝ ↦ sphericalDist (sphericalPt θ (Real.gudermannian θ)) (sphericalTangentT θ))
      (Ioi 0) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hlt
    dsimp only
    rw [(theorem5_arc_formulas hθ₁).2, (theorem5_arc_formulas hθ₂).2]
    have h1 := hmono_TQ hθ₁ hθ₂ hlt
    dsimp only at h1
    rw [(theorem5_arc_formulas hθ₁).1, (theorem5_arc_formulas hθ₂).1] at h1
    linarith
  have hgd_lim : Tendsto Real.gudermannian atTop (nhds (Real.pi / 2)) :=
    Real.tendsto_gudermannian_atTop.mono_right nhdsWithin_le_nhds
  have hlim_tanh : Tendsto Real.tanh atTop (nhds 1) := by
    have heq : Real.tanh = fun θ : ℝ ↦ Real.sin (Real.gudermannian θ) := by
      ext θ
      exact (Real.sin_gudermannian θ).symm
    rw [heq]
    have hcomp := (Real.continuous_sin.tendsto (Real.pi / 2)).comp hgd_lim
    rw [Real.sin_pi_div_two] at hcomp
    exact hcomp
  have hlim_TQ : Tendsto
      (fun θ : ℝ ↦ sphericalDist (sphericalTangentT θ) (equatorPt θ))
      atTop (nhds (Real.pi / 4)) := by
    have hlim_act : Tendsto (fun θ : ℝ ↦ Real.arctan (Real.tanh θ)) atTop (nhds (Real.pi / 4)) := by
      have hcomp := (Real.continuous_arctan.tendsto 1).comp hlim_tanh
      rw [Real.arctan_one] at hcomp
      exact hcomp
    refine hlim_act.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
    exact (theorem5_arc_formulas hθ).1.symm
  have hlim_PT : Tendsto
      (fun θ : ℝ ↦ sphericalDist (sphericalPt θ (Real.gudermannian θ)) (sphericalTangentT θ))
      atTop (nhds (Real.pi / 4)) := by
    have hconst : Tendsto (fun _ : ℝ ↦ Real.pi / 2) atTop (nhds (Real.pi / 2)) := tendsto_const_nhds
    have hsub : Tendsto
        (fun θ : ℝ ↦ Real.pi / 2 - sphericalDist (sphericalTangentT θ) (equatorPt θ))
        atTop (nhds (Real.pi / 4)) := by
      have h := hconst.sub hlim_TQ
      convert h using 1
      ring_nf
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
    have hsum := theorem5_part1 hθ
    linarith
  exact ⟨hmono_TQ, hanti_PT, hlim_TQ, hlim_PT⟩

/-- **Theorem 5 (parts 3 & 4)**: For `θ > 0`, spherical angle `∠QPT = \widehat{BP}` and
`∠BPT = \widehat{PQ} + π / 2`. -/
theorem theorem5_part3_and_part4 {θ : ℝ} (hθ : 0 < θ) :
    InnerProductGeometry.sphericalAngle
        ⟨equatorPt θ, equatorPt_mem_sphere θ⟩
        ⟨sphericalPt θ (Real.gudermannian θ), sphericalPt_mem_sphere θ (Real.gudermannian θ)⟩
        ⟨sphericalTangentT θ, sphericalTangentT_mem_sphere θ⟩ =
      sphericalDist northPoleB (sphericalPt θ (Real.gudermannian θ)) ∧
    InnerProductGeometry.sphericalAngle
        ⟨northPoleB, northPoleB_mem_sphere⟩
        ⟨sphericalPt θ (Real.gudermannian θ), sphericalPt_mem_sphere θ (Real.gudermannian θ)⟩
        ⟨sphericalTangentT θ, sphericalTangentT_mem_sphere θ⟩ =
      sphericalDist (sphericalPt θ (Real.gudermannian θ)) (equatorPt θ) + Real.pi / 2 := by
  obtain ⟨hφ_pos, hφ_lt, hsinφ_pos, hcosφ_pos, _, _, _, hcosα_pos, hsinα⟩ :=
    gudermannian_tangent_props hθ
  set P := sphericalPt θ (Real.gudermannian θ)
  set Q := equatorPt θ
  set T := sphericalTangentT θ
  set φ := Real.gudermannian θ
  set α := Real.arctan (Real.tanh θ)
  obtain ⟨hTQ, hPT⟩ := theorem5_arc_formulas hθ
  have hBP : sphericalDist northPoleB P = φ :=
    sphericalDist_northPoleB_sphericalPt θ hφ_pos.le (by linarith [Real.pi_pos])
  have hPB : sphericalDist P northPoleB = φ := by
    have hcomm : sphericalDist P northPoleB = sphericalDist northPoleB P := by
      unfold sphericalDist
      exact InnerProductGeometry.angle_comm P northPoleB
    rw [hcomm, hBP]
  have hPQ : sphericalDist P Q = Real.pi / 2 - φ :=
    sphericalDist_sphericalPt_equatorPt θ (by linarith [Real.pi_pos]) hφ_lt.le
  have hsin_PQ : Real.sin (sphericalDist P Q) = Real.cos φ := by
    rw [hPQ, Real.sin_pi_div_two_sub]
  have hsin_BP : Real.sin (sphericalDist P northPoleB) = Real.sin φ := by
    rw [hPB]
  have hsin_PT : Real.sin (sphericalDist P T) = Real.cos α := by
    rw [hPT, Real.sin_pi_div_two_sub]
  have hPQ_in : inner ℝ P Q = Real.sin φ := by
    simp only [P, Q]
    rw [← cos_sphericalDist_of_unit (norm_sphericalPt _ _) (norm_equatorPt _),
      hPQ, Real.cos_pi_div_two_sub]
  have hPB_in : inner ℝ P northPoleB = Real.cos φ := by
    simp only [P]
    rw [real_inner_comm, ← cos_sphericalDist_of_unit norm_northPoleB (norm_sphericalPt _ _), hBP]
  have hT_norm : ‖T‖ = 1 := norm_equatorPt _
  have hPT_in : inner ℝ P T = Real.sin α := by
    simp only [P]
    rw [← cos_sphericalDist_of_unit (norm_sphericalPt _ _) hT_norm,
      hPT, Real.cos_pi_div_two_sub]
  have hQT_in : inner ℝ Q T = Real.cos α := by
    simp only [Q]
    rw [real_inner_comm,
      ← cos_sphericalDist_of_unit hT_norm (norm_equatorPt _), hTQ]
  have hBT_in : inner ℝ northPoleB T = 0 := by
    unfold northPoleB T sphericalTangentT equatorPt
    rw [inner_spacePt]
    ring
  refine ⟨?_, ?_⟩
  · rw [hBP]
    refine sphericalAngle_eq_of_cos_eq
      (P := ⟨P, sphericalPt_mem_sphere θ φ⟩)
      (X := ⟨Q, equatorPt_mem_sphere θ⟩)
      (Y := ⟨T, sphericalTangentT_mem_sphere θ⟩)
      (by rw [hsin_PQ]; exact hcosφ_pos) (by rw [hsin_PT]; exact hcosα_pos)
      hφ_pos.le (by linarith [Real.pi_pos]) ?_
    dsimp only [P, Q, T, φ, α] at hsin_PQ hsin_PT hQT_in hPQ_in hPT_in hsinα hcosφ_pos hcosα_pos ⊢
    rw [hQT_in, hPQ_in, hPT_in, hsin_PQ, hsin_PT, hsinα]
    field_simp [hcosφ_pos.ne', hcosα_pos.ne']
    have htrig : Real.sin (Real.gudermannian θ) ^ 2 + Real.cos (Real.gudermannian θ) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    linear_combination -htrig
  · rw [hPQ]
    have hang_eq : Real.pi / 2 - φ + Real.pi / 2 = Real.pi - φ := by ring
    rw [hang_eq]
    refine sphericalAngle_eq_of_cos_eq
      (P := ⟨P, sphericalPt_mem_sphere θ φ⟩)
      (X := ⟨northPoleB, northPoleB_mem_sphere⟩)
      (Y := ⟨T, sphericalTangentT_mem_sphere θ⟩)
      (by rw [hsin_BP]; exact hsinφ_pos) (by rw [hsin_PT]; exact hcosα_pos)
      (by linarith [Real.pi_pos]) (by linarith) ?_
    dsimp only [P, T, φ, α] at hsin_BP hsin_PT hBT_in hPB_in hPT_in hsinα hsinφ_pos hcosα_pos ⊢
    rw [hBT_in, hPB_in, hPT_in, hsin_BP, hsin_PT, hsinα, Real.cos_pi_sub]
    field_simp [hsinφ_pos.ne', hcosα_pos.ne']
    ring

theorem theorem5_part3 {θ : ℝ} (hθ : 0 < θ) :
    InnerProductGeometry.sphericalAngle
        ⟨equatorPt θ, equatorPt_mem_sphere θ⟩
        ⟨sphericalPt θ (Real.gudermannian θ), sphericalPt_mem_sphere θ (Real.gudermannian θ)⟩
        ⟨sphericalTangentT θ, sphericalTangentT_mem_sphere θ⟩ =
      sphericalDist northPoleB (sphericalPt θ (Real.gudermannian θ)) :=
  (theorem5_part3_and_part4 hθ).1

theorem theorem5_part4 {θ : ℝ} (hθ : 0 < θ) :
    InnerProductGeometry.sphericalAngle
        ⟨northPoleB, northPoleB_mem_sphere⟩
        ⟨sphericalPt θ (Real.gudermannian θ), sphericalPt_mem_sphere θ (Real.gudermannian θ)⟩
        ⟨sphericalTangentT θ, sphericalTangentT_mem_sphere θ⟩ =
      sphericalDist (sphericalPt θ (Real.gudermannian θ)) (equatorPt θ) + Real.pi / 2 :=
  (theorem5_part3_and_part4 hθ).2

end Papers.arxiv_2305_07873
