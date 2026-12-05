module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Chern, Sadashige Ishida, "Area
   formula for spherical polygons via prequantization", arXiv:2303.14555,
   https://arxiv.org/abs/2303.14555, DOI: https://doi.org/10.1137/23m1565255. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14555.Cardioid
public import Papers.arxiv_2303_14555.HopfAreaFormula
public import Papers.arxiv_2303_14555.SphericalPolygon

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Complex.Circle
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Parametrization
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Curve Discretization, Total Torsion of Space Curves and Space Polygons, and Knot Examples

This file formalizes uniform vertex discretization of closed spherical curves into oriented
spherical polygons, the enclosed signed area modulo `4π` of smooth periodic curves on `S²`, the
total torsion `2π - Area(γ') ∈ ℝ / (4π ℤ)` of smooth regular closed space curves and space
polygons via their unit velocity Gauss maps, the regularity of the figure-eight and trefoil
knot parametrizations, and the Hopf fibration total-torsion bridge formulas of Albert Chern and
Sadashige Ishida, *Area formula for spherical polygons via prequantization* (`arXiv:2303.14555`).
All proofs rely exclusively on standard Lean axioms.

## Main declarations

- **Uniform spherical-curve discretization and equatorial benchmark**:
  `discretizeSphericalCurve`, `discretizeSphericalCurve_vertex`, `equatorCurve`,
  `periodic_equatorCurve`, `contMDiff_equatorCurve`, `equatorCurve_ne_neg_next_four`,
  `equatorSquarePolygon`, `equatorSquarePolygon_vertex`, `signedArea_equatorSquarePolygon`.
- **Smooth spherical-curve signed area and space-curve total torsion**:
  `IsCurveSpanningSurface`, `isCurveSpanningSurface_iff`, `smoothCurveSignedArea`,
  `smoothCurveSignedArea_eq_pathIntegral_hopfOneForm`,
  `smoothCurveSignedArea_eq_pathIntegral_hopfOneForm_of_forall`,
  `smoothCurveSignedArea_eq_integralTopForm`,
  `integralTopForm_curveSpanningSurface_eq_mod_four_pi`, `smoothCurveSignedArea_polygonLoop`,
  `smoothCurveSignedArea_equatorCurve`, `IsRegularClosedSpaceCurve`,
  `isRegularClosedSpaceCurve_iff`, `unitVelocityMap`, `periodic_unitVelocityMap`,
  `contMDiff_unitVelocityMap`, `totalTorsionCurve`, `totalTorsionCurve_def`,
  `planarCircleSpaceCurve`, `isRegularClosedSpaceCurve_planarCircleSpaceCurve`,
  `totalTorsionCurve_planarCircleSpaceCurve`.
- **Space polygons and polygonal total torsion**:
  `SpacePolygon`, `SpacePolygon.edgeTangent`, `SpacePolygon.tangentPolygon`,
  `SpacePolygon.totalTorsion`, `discretizeSpaceCurve`, `planarSquareSpacePolygon`,
  `tangentPolygon_planarSquareSpacePolygon`, `signedArea_tangentPolygon_planarSquareSpacePolygon`,
  `totalTorsion_planarSquareSpacePolygon`.
- **Figure-eight and trefoil knot space curves**:
  `figureEightSpaceCurve`, `deriv_figureEightSpaceCurve`,
  `isRegularClosedSpaceCurve_figureEightSpaceCurve`, `figureEightTotalTorsion`,
  `trefoilSpaceCurve`, `deriv_trefoilSpaceCurve`, `isRegularClosedSpaceCurve_trefoilSpaceCurve`,
  `trefoilTotalTorsion`.
- **Hopf fibration bridge for polygonal total torsion**:
  `SpacePolygon.totalTorsion_eq_two_pi_sub_sum_dihedral`,
  `SpacePolygon.totalTorsion_eq_two_pi_sub_sum_doubleArgModFourPi`,
  `SpacePolygon.totalTorsion_eq_two_pi_sub_two_mul_arg_horizontalLift`,
  `totalTorsion_discretizeSpaceCurve_eq_two_pi_sub_sum_dihedral`.

## Source correspondence

- Uniform division of closed spherical curves into spherical polygons (`main.tex:1022–1024`,
  `arXiv:2303.14555`): `discretizeSphericalCurve`, `equatorCurve`, `equatorSquarePolygon`.
- Total torsion `Torsion(γ) = 2π - Area(γ')` of space curves (`\label{sec:TotalTorsion}`,
  `main.tex:1103–1105`, `arXiv:2303.14555`): `IsRegularClosedSpaceCurve`, `unitVelocityMap`,
  `IsCurveSpanningSurface`, `smoothCurveSignedArea`,
  `smoothCurveSignedArea_eq_pathIntegral_hopfOneForm`, `smoothCurveSignedArea_eq_integralTopForm`,
  `totalTorsionCurve`, `planarCircleSpaceCurve`, `totalTorsionCurve_planarCircleSpaceCurve`.
- Space polygons, normalized edge-tangent polygons, and polygonal total torsion
  (`\label{sec:TotalTorsion}`, `main.tex:1106–1110`, `arXiv:2303.14555`): `SpacePolygon`,
  `SpacePolygon.edgeTangent`, `SpacePolygon.tangentPolygon`, `SpacePolygon.totalTorsion`,
  `discretizeSpaceCurve`, `planarSquareSpacePolygon`, `totalTorsion_planarSquareSpacePolygon`.
- Figure-eight and trefoil knot space curves (`\label{sec:TotalTorsion}`, `main.tex:1111–1120`,
  `arXiv:2303.14555`): `figureEightSpaceCurve`, `isRegularClosedSpaceCurve_figureEightSpaceCurve`,
  `figureEightTotalTorsion`, `trefoilSpaceCurve`, `isRegularClosedSpaceCurve_trefoilSpaceCurve`,
  `trefoilTotalTorsion`.
- Polygonal total torsion via the Hopf area formula and horizontal lift
  (`\label{th:area_formula}`,
  `main.tex:667–680, 702–718, 1105–1110`, `arXiv:2303.14555`):
  `SpacePolygon.totalTorsion_eq_two_pi_sub_sum_dihedral`,
  `SpacePolygon.totalTorsion_eq_two_pi_sub_sum_doubleArgModFourPi`,
  `SpacePolygon.totalTorsion_eq_two_pi_sub_two_mul_arg_horizontalLift`,
  `totalTorsion_discretizeSpaceCurve_eq_two_pi_sub_sum_dihedral`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_14555

open Metric Quaternion Set TauCeti MeasureTheory
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

attribute [local instance] finrank_real_complex_fact'
  Quaternion.fact_finrank_real_eq_three_add_one

private local instance instFactFinrankEuclideanThree :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 2

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "S³" => Metric.sphere (0 : ℍ[ℝ]) 1

/-! ### 1. Uniform discretization of closed spherical curves and equatorial benchmark -/

section Discretization

private lemma contDiff_toLp3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω}
    {f₀ f₁ f₂ : E → ℝ} (h₀ : ContDiff ℝ k f₀) (h₁ : ContDiff ℝ k f₁) (h₂ : ContDiff ℝ k f₂) :
    ContDiff ℝ k (fun x ↦ WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x]) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi' fun i ↦ ?_)
  fin_cases i
  · simpa using h₀
  · simpa using h₁
  · simpa using h₂

private lemma hasDerivAt_toLp3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![f₀ s, f₁ s, f₂ s]) (WithLp.toLp 2 ![d₀, d₁, d₂]) t := by
  have hpi : HasDerivAt (fun s : ℝ ↦ (![f₀ s, f₁ s, f₂ s] : Fin 3 → ℝ)) ![d₀, d₁, d₂] t := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · simpa using h₀
    · simpa using h₁
    · simpa using h₂
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    hpi

/-- Uniform `n`-vertex discretization of a spherical curve `γ : ℝ → S²` at the angles
`uniformGridAngle n i = 2π i / n` (`arXiv:2303.14555`, Section 4), given that consecutive sampled
vertices are non-antipodal. -/
def discretizeSphericalCurve {n : ℕ} (γ : ℝ → S²)
    (h : ∀ i : Fin n, γ (uniformGridAngle n i) ≠ -γ (uniformGridAngle n (finRotate n i))) :
    SphericalPolygon n where
  vertex i := γ (uniformGridAngle n i)
  ne_neg_next := h

@[simp]
theorem discretizeSphericalCurve_vertex {n : ℕ} (γ : ℝ → S²)
    (h : ∀ i : Fin n, γ (uniformGridAngle n i) ≠ -γ (uniformGridAngle n (finRotate n i)))
    (i : Fin n) :
    (discretizeSphericalCurve γ h).vertex i = γ (uniformGridAngle n i) := by rfl

/-- Counterclockwise equatorial circle `t ↦ (cos t, sin t, 0)` on `S²` (`arXiv:2303.14555`,
Section 4). -/
def equatorCurve (t : ℝ) : S² :=
  ⟨WithLp.toLp 2 ![Real.cos t, Real.sin t, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Real.norm_eq_abs, sq_abs]
    rw [Real.cos_sq_add_sin_sq, show (1 : ℝ) + 0 ^ 2 = 1 by norm_num, Real.sqrt_one]⟩

theorem coe_equatorCurve (t : ℝ) :
    (equatorCurve t).1 = WithLp.toLp 2 ![Real.cos t, Real.sin t, 0] := by rfl

/-- `equatorCurve` is `2π`-periodic. -/
theorem periodic_equatorCurve : Function.Periodic equatorCurve (2 * Real.pi) := fun t ↦ by
  apply Subtype.ext
  simp [coe_equatorCurve, Real.cos_periodic t, Real.sin_periodic t]

/-- `equatorCurve` is `C^k`-smooth for every smoothness order `k : ℕ∞ω`. -/
theorem contMDiff_equatorCurve {k : ℕ∞ω} : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) k equatorCurve :=
  (contDiff_toLp3 Real.contDiff_cos Real.contDiff_sin contDiff_const).contMDiff.codRestrict_sphere _

private lemma equatorCurve_grid_four :
    (fun i : Fin 4 ↦ equatorCurve (uniformGridAngle 4 i)) =
      ![sphereI, sphereJ, -sphereI, -sphereJ] := by
  funext i
  fin_cases i
  · change equatorCurve (uniformGridAngle 4 0) = sphereI
    apply Subtype.ext; ext j; fin_cases j <;>
      simp [coe_equatorCurve, uniformGridAngle_apply, coe_sphereI]
  · change equatorCurve (uniformGridAngle 4 1) = sphereJ
    rw [show uniformGridAngle 4 1 = Real.pi / 2 by rw [uniformGridAngle_apply]; norm_num; ring]
    apply Subtype.ext; ext j; fin_cases j <;> simp [coe_equatorCurve, coe_sphereJ]
  · change equatorCurve (uniformGridAngle 4 2) = -sphereI
    rw [show uniformGridAngle 4 2 = Real.pi by rw [uniformGridAngle_apply]; norm_num; ring]
    apply Subtype.ext; ext j; fin_cases j <;> simp [coe_equatorCurve, coe_sphereI]
  · change equatorCurve (uniformGridAngle 4 3) = -sphereJ
    rw [show uniformGridAngle 4 3 = Real.pi / 2 + Real.pi by
      rw [uniformGridAngle_apply]; norm_num; ring]
    apply Subtype.ext; ext j; fin_cases j
    · simp [coe_equatorCurve, coe_sphereJ, Real.cos_add_pi]
    · simp [coe_equatorCurve, coe_sphereJ, Real.sin_add_pi]
    · simp [coe_equatorCurve, coe_sphereJ]

/-- Consecutive `4`-point uniform samples of `equatorCurve` are non-antipodal. -/
theorem equatorCurve_ne_neg_next_four :
    ∀ i : Fin 4,
      equatorCurve (uniformGridAngle 4 i) ≠ -equatorCurve (uniformGridAngle 4 (finRotate 4 i)) := by
  have hgrid := congrFun equatorCurve_grid_four
  intro i h
  rw [hgrid i, hgrid (finRotate 4 i)] at h
  fin_cases i
  · have := congrArg (fun p : S² ↦ WithLp.ofLp p.1 0) h
    simp [coe_sphereI, coe_sphereJ] at this
  · have := congrArg (fun p : S² ↦ WithLp.ofLp p.1 0) h
    simp [coe_sphereI, coe_sphereJ] at this
  · have := congrArg (fun p : S² ↦ WithLp.ofLp p.1 0) h
    simp [coe_sphereI, coe_sphereJ] at this
  · have := congrArg (fun p : S² ↦ WithLp.ofLp p.1 0) h
    simp [coe_sphereI, coe_sphereJ] at this

/-- Four-vertex equatorial `SphericalPolygon 4` obtained by uniform discretization of
`equatorCurve` (`arXiv:2303.14555`, Section 4). -/
def equatorSquarePolygon : SphericalPolygon 4 :=
  discretizeSphericalCurve equatorCurve equatorCurve_ne_neg_next_four

/-- The `4`-vertex uniform discretization of `equatorCurve` has vertices
`![sphereI, sphereJ, -sphereI, -sphereJ]`. -/
theorem equatorSquarePolygon_vertex :
    equatorSquarePolygon.vertex = ![sphereI, sphereJ, -sphereI, -sphereJ] :=
  equatorCurve_grid_four

private def equatorHorizLift (φ : ℝ) : S³ :=
  ⟨⟨Real.cos (φ / 2), 0, 0, Real.sin (φ / 2)⟩, by
    rw [mem_sphere_zero_iff_norm, norm_eq_sqrt_real_inner, Quaternion.inner_self,
      Quaternion.normSq_def']
    change Real.sqrt (Real.cos (φ / 2) ^ 2 + 0 ^ 2 + 0 ^ 2 + Real.sin (φ / 2) ^ 2) = 1
    rw [show Real.cos (φ / 2) ^ 2 + 0 ^ 2 + 0 ^ 2 + Real.sin (φ / 2) ^ 2 =
        Real.cos (φ / 2) ^ 2 + Real.sin (φ / 2) ^ 2 by ring,
      Real.cos_sq_add_sin_sq, Real.sqrt_one]⟩

private lemma contMDiff_equatorHorizLift {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) k equatorHorizLift := by
  let F : ℝ → ℍ[ℝ] := fun φ ↦
    Real.cos (φ / 2) • (1 : ℍ[ℝ]) + Real.sin (φ / 2) • (⟨0, 0, 0, 1⟩ : ℍ[ℝ])
  have hhalf : ContDiff ℝ k (fun φ : ℝ ↦ φ / 2) := contDiff_id.div_const 2
  have hF : ContDiff ℝ k F :=
    ((Real.contDiff_cos.comp hhalf).smul contDiff_const).add
      ((Real.contDiff_sin.comp hhalf).smul contDiff_const)
  have hF_eq (φ : ℝ) : F φ = (equatorHorizLift φ).1 := by
    dsimp [F, equatorHorizLift]; ext <;> simp
  have hmem (φ : ℝ) : F φ ∈ S³ := by rw [hF_eq]; exact (equatorHorizLift φ).2
  have hcod : equatorHorizLift = Set.codRestrict F S³ hmem :=
    funext fun φ ↦ Subtype.ext (hF_eq φ).symm
  rw [hcod]
  exact ContMDiff.codRestrict_sphere (n := 3) hF.contMDiff hmem

private lemma hopfMap_equatorHorizLift (φ : ℝ) :
    hopfMap (equatorHorizLift φ) = equatorCurve φ := by
  apply Subtype.ext; apply vecToImQuat.injective
  rw [vecToImQuat_hopfMap, coe_equatorCurve]
  have hcos : Real.cos (φ / 2) * Real.cos (φ / 2) - Real.sin (φ / 2) * Real.sin (φ / 2) =
      Real.cos φ := by
    have h2 := Real.cos_two_mul (φ / 2)
    have hs := Real.sin_sq_add_cos_sq (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at h2
    linarith
  have hsin : 2 * Real.cos (φ / 2) * Real.sin (φ / 2) = Real.sin φ := by
    have h2 := Real.sin_two_mul (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at h2
    linarith
  dsimp [equatorHorizLift]
  ext
  · simp
  · simp [vecToImQuat_apply]; linarith
  · simp [vecToImQuat_apply]; linarith
  · simp [vecToImQuat_apply]

private lemma pathIntegral_hopfOneForm_equatorHorizLift (a b : ℝ) :
    TauCeti.pathIntegral hopfOneForm.1 equatorHorizLift a b = 0 := by
  rw [TauCeti.pathIntegral_def]
  have hzero (φ : ℝ) :
      hopfOneForm.1 (equatorHorizLift φ)
        (fun _ ↦ Manifold.curveVelocity (𝓡 3) equatorHorizLift φ) = 0 := by
    have hd₁ : HasDerivAt (Subtype.val ∘ equatorHorizLift)
        (mvfderiv (𝓡 3) Subtype.val (equatorHorizLift φ)
          (Manifold.curveVelocity (𝓡 3) equatorHorizLift φ)) φ :=
      Manifold.hasDerivAt_comp_curve
        ((contMDiff_coe_sphere (E := ℍ[ℝ]) (n := 3) (m := 1)).mdifferentiableAt one_ne_zero)
        (Manifold.hasMFDerivAt_curveVelocity
          ((contMDiff_equatorHorizLift (k := 1)).mdifferentiableAt one_ne_zero))
    have hfun : Subtype.val ∘ equatorHorizLift = fun s : ℝ ↦
        Real.cos (s / 2) • (1 : ℍ[ℝ]) + Real.sin (s / 2) • (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) := by
      funext s; dsimp [equatorHorizLift]; ext <;> simp
    have hhalf : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) φ := by
      simpa using (hasDerivAt_id φ).div_const 2
    have hd₂ : HasDerivAt (Subtype.val ∘ equatorHorizLift)
        ((-Real.sin (φ / 2) * (1 / 2)) • (1 : ℍ[ℝ]) +
          (Real.cos (φ / 2) * (1 / 2)) • (⟨0, 0, 0, 1⟩ : ℍ[ℝ])) φ := by
      rw [hfun]
      exact (hhalf.cos.smul_const (1 : ℍ[ℝ])).add (hhalf.sin.smul_const (⟨0, 0, 0, 1⟩ : ℍ[ℝ]))
    rw [hopfOneForm_apply, hd₁.unique hd₂]
    dsimp [equatorHorizLift]
    simp
  simp [hzero]

private def equatorLift (φ : ℝ) : S³ :=
  hopfCircleAction.smul (Circle.exp (φ / 2)) (equatorHorizLift φ)

private lemma contMDiff_equatorLift {k : ℕ∞ω} (hk : k ≤ ∞ := by simp) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) k equatorLift :=
  isSmoothPrincipalCircleBundle_hopfMap.contMDiff_smul_comp
    ((contMDiff_circleExp (m := k)).comp (contDiff_id.div_const 2).contMDiff)
    contMDiff_equatorHorizLift hk

private lemma hopfMap_equatorLift (φ : ℝ) : hopfMap (equatorLift φ) = equatorCurve φ := by
  dsimp [equatorLift]
  rw [hopfMap_smul, hopfMap_equatorHorizLift]

private lemma periodic_equatorLift : Function.Periodic equatorLift (2 * Real.pi) := fun φ ↦ by
  apply Subtype.ext
  dsimp only [equatorLift]
  rw [coe_hopfCircleAction_smul_exp, coe_hopfCircleAction_smul_exp]
  have harg : (φ + 2 * Real.pi) / 2 = φ / 2 + Real.pi := by ring
  dsimp only [equatorHorizLift]
  rw [harg, Real.cos_add_pi, Real.sin_add_pi]
  ext <;> simp

private lemma pathIntegral_hopfOneForm_equatorLift (a b : ℝ) :
    TauCeti.pathIntegral hopfOneForm.1 equatorLift a b = b - a := by
  let u : ℝ → Circle := fun φ ↦ Circle.exp ((1 / 2 : ℝ) * φ + 0)
  have hu : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 u :=
    (contMDiff_circleExp (m := 1)).comp
      ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
  have heq : equatorLift = fun φ ↦ hopfCircleAction.smul (u φ) (equatorHorizLift φ) :=
    funext fun φ ↦ by dsimp [equatorLift, u]; congr 2; ring
  rw [heq, pathIntegral_hopfOneForm_smul hu (contMDiff_equatorHorizLift (k := 1)) a b,
    pathIntegral_hopfOneForm_equatorHorizLift, zero_add]
  have hint_u : TauCeti.pathIntegral TauCeti.circleAngularForm u a b =
      ((1 / 2 : ℝ) * b + 0) - ((1 / 2 : ℝ) * a + 0) := by
    dsimp [u]
    rw [TauCeti.pathIntegral_comp_mul_add
      (TauCeti.isSmoothForm_circleAngularForm.of_le zero_le)
      (contMDiff_circleExp (m := 1)) (1 / 2) 0 a b,
      TauCeti.pathIntegral_circleAngularForm_circleExp]
  rw [hint_u]
  ring

private lemma greatCircleArc_equatorSquarePolygon (i : Fin 4) (t : ℝ) :
    greatCircleArc (equatorSquarePolygon.vertex i)
        (equatorSquarePolygon.vertex (finRotate 4 i)) t =
      equatorCurve (Real.pi / 2 * ((i : ℝ) + t)) := by
  have hne : equatorSquarePolygon.vertex i ≠
      equatorSquarePolygon.vertex (finRotate 4 i) := by
    rw [equatorSquarePolygon_vertex]
    fin_cases i <;> intro h <;>
      have := congrArg (fun p : S² ↦ WithLp.ofLp p.1 0) h <;>
      simp [coe_sphereI, coe_sphereJ] at this
  apply Subtype.ext
  rw [coe_greatCircleArc_eq_slerp hne (equatorSquarePolygon.ne_neg_next i) t, coe_equatorCurve]
  have horth : ⟪(equatorSquarePolygon.vertex i).1,
      (equatorSquarePolygon.vertex (finRotate 4 i)).1⟫_ℝ = 0 := by
    rw [equatorSquarePolygon_vertex]
    fin_cases i <;>
      simp [PiLp.inner_apply, Fin.sum_univ_three, coe_sphereI, coe_sphereJ]
  rw [horth, Real.arccos_zero, Real.sin_pi_div_two, div_one, zero_smul, sub_zero,
    equatorSquarePolygon_vertex]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl
  · rw [show Real.pi / 2 * (((0 : Fin 4) : ℝ) + t) = t * (Real.pi / 2) by norm_num; ring]
    ext j; fin_cases j <;> simp [coe_sphereI, coe_sphereJ]
  · rw [show Real.pi / 2 * (((1 : Fin 4) : ℝ) + t) =
        t * (Real.pi / 2) + Real.pi / 2 by norm_num; ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    ext j; fin_cases j <;> simp [coe_sphereI, coe_sphereJ]
  · rw [show Real.pi / 2 * (((2 : Fin 4) : ℝ) + t) =
        t * (Real.pi / 2) + Real.pi by norm_num; ring,
      Real.cos_add_pi, Real.sin_add_pi]
    ext j; fin_cases j <;> simp [coe_sphereI, coe_sphereJ]
  · rw [show Real.pi / 2 * (((3 : Fin 4) : ℝ) + t) =
        t * (Real.pi / 2) + Real.pi / 2 + Real.pi by norm_num; ring,
      Real.cos_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi, Real.sin_add_pi_div_two]
    ext j; fin_cases j <;> simp [coe_sphereI, coe_sphereJ]

/-- The `4`-vertex equatorial polygon `equatorSquarePolygon` encloses signed area `2π` modulo `4π`
(`arXiv:2303.14555`, Section 4). -/
theorem signedArea_equatorSquarePolygon :
    equatorSquarePolygon.signedArea = ((2 * Real.pi : ℝ) : AddCircle (4 * Real.pi)) := by
  let seg : Fin 4 → ℝ → S³ := fun i u ↦
    equatorLift (Real.pi / 2 * ((i : ℝ) + smoothStep u))
  let v : Fin 4 → S³ := fun i ↦ equatorLift (Real.pi / 2 * (i : ℝ))
  have hseg (i : Fin 4) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (seg i) :=
    (contMDiff_equatorLift le_rfl).comp
      ((contDiff_const.mul (contDiff_const.add (contDiff_smoothStep le_rfl))).contMDiff)
  have hv0 (i : Fin 4) (u : ℝ) (hu : u ≤ 1 / 4) : seg i u = v i := by
    dsimp [seg, v]; rw [smoothStep_of_le hu, add_zero]
  have hv1 (i : Fin 4) (u : ℝ) (hu : 3 / 4 ≤ u) : seg i u = v (finRotate 4 i) := by
    dsimp [seg, v]; rw [smoothStep_of_ge hu]
    fin_cases i
    · norm_num
    · norm_num
    · norm_num
    · simpa [show Real.pi / 2 * ((3 : ℝ) + 1) = 0 + 2 * Real.pi by ring] using
        periodic_equatorLift 0
  let Ctilde : ℝ → S³ := periodicSmoothChain seg
  have hC_diff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 Ctilde :=
    (contMDiff_periodicSmoothChain hseg hv0 hv1).of_le (by simp)
  have hC_closed : Ctilde (2 * Real.pi) = Ctilde 0 := by
    simpa using periodic_periodicSmoothChain seg 0
  have hC_lift (θ : ℝ) : hopfMap (Ctilde θ) = equatorSquarePolygon.polygonLoop θ := by
    dsimp only [Ctilde]
    rw [SphericalPolygon.polygonLoop_def, periodicSmoothChain_def, periodicSmoothChain_def]
    dsimp [seg]
    rw [hopfMap_equatorLift, polygonEdgeSeg_def, greatCircleArc_equatorSquarePolygon]
  rw [equatorSquarePolygon.signedArea_eq_pathIntegral_hopfOneForm hC_diff hC_closed hC_lift,
    pathIntegral_periodicSmoothChain_two_pi hseg hv0 hv1 hopfOneForm]
  have hseg_int (i : Fin 4) : TauCeti.pathIntegral hopfOneForm.1 (seg i) 0 1 = Real.pi / 2 := by
    let g : ℝ → ℝ := fun u ↦ Real.pi / 2 * ((i : ℝ) + smoothStep u)
    have hg : ContDiff ℝ ∞ g :=
      contDiff_const.mul (contDiff_const.add (contDiff_smoothStep le_rfl))
    have hcomp : TauCeti.pathIntegral hopfOneForm.1 (equatorLift ∘ g) 0 1 =
        TauCeti.pathIntegral hopfOneForm.1 equatorLift (g 0) (g 1) :=
      TauCeti.pathIntegral_comp (hopfOneForm.isSmoothForm.of_le zero_le)
        (contMDiff_equatorLift (k := 1))
        (fun x _ ↦ (hg.differentiable (by simp) x).hasDerivAt)
        (hg.continuous_deriv (by simp)).continuousOn
    change TauCeti.pathIntegral hopfOneForm.1 (equatorLift ∘ g) 0 1 = Real.pi / 2
    rw [hcomp, pathIntegral_hopfOneForm_equatorLift]
    dsimp [g]; rw [smoothStep_zero, smoothStep_one]; ring
  simp only [hseg_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf

end Discretization

/-! ### 2. Smooth spherical-curve signed area and space-curve total torsion -/

section SmoothCurveAreaAndTorsion

/-- A `C²` map `S : Metric.closedBall (0 : ℂ) 1 → S²` is a **spanning surface** for a spherical
curve `c : ℝ → S²` if its boundary trace along `unitDiskBoundaryLoop` equals `c`
(`arXiv:2303.14555`, Section 2.1 and Section 4.2). -/
def IsCurveSpanningSurface (c : ℝ → S²) (S : Metric.closedBall (0 : ℂ) 1 → S²) : Prop :=
  ContMDiff (𝓡∂ 2) (𝓡 2) 2 S ∧ ∀ θ : ℝ, S (unitDiskBoundaryLoop θ) = c θ

@[grind =]
theorem isCurveSpanningSurface_iff (c : ℝ → S²) (S : Metric.closedBall (0 : ℂ) 1 → S²) :
    IsCurveSpanningSurface c S ↔
      ContMDiff (𝓡∂ 2) (𝓡 2) 2 S ∧ ∀ θ : ℝ, S (unitDiskBoundaryLoop θ) = c θ :=
  Iff.rfl

private def twoPiClamp (x : ℝ) : ℝ :=
  2 * Real.pi * Real.sin (Real.pi / 2 * x) ^ 2

private lemma twoPiClamp_zero : twoPiClamp 0 = 0 := by simp [twoPiClamp]

private lemma twoPiClamp_one : twoPiClamp 1 = 2 * Real.pi := by simp [twoPiClamp]

private lemma twoPiClamp_mem_Icc (x : ℝ) : twoPiClamp x ∈ Set.Icc 0 (2 * Real.pi) :=
  ⟨mul_nonneg Real.two_pi_pos.le (sq_nonneg _),
    mul_le_of_le_one_right Real.two_pi_pos.le (Real.sin_sq_le_one _)⟩

private lemma contDiff_twoPiClamp {k : ℕ∞ω} : ContDiff ℝ k twoPiClamp :=
  contDiff_const.mul ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2)

private lemma pathIntegral_comp_twoPiClamp {γ : ℝ → S³} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ) :
    TauCeti.pathIntegral hopfOneForm.1 (γ ∘ twoPiClamp) 0 1 =
      TauCeti.pathIntegral hopfOneForm.1 γ 0 (2 * Real.pi) := by
  have hg : ContDiff ℝ ∞ twoPiClamp := contDiff_twoPiClamp
  rw [TauCeti.pathIntegral_comp (hopfOneForm.isSmoothForm.of_le zero_le) hγ
      (fun x _ ↦ (hg.differentiable (by simp) x).hasDerivAt)
      (hg.continuous_deriv (by simp)).continuousOn,
    twoPiClamp_zero, twoPiClamp_one]

private lemma ne_neg_of_dist_lt_one {p p' : S²} (h : dist p p' < 1) : p ≠ -p' := by
  intro heq
  have hd : dist p p' = 2 := by
    rw [Subtype.dist_eq, dist_eq_norm, heq, coe_neg_sphere,
      show -p'.1 - p'.1 = (-2 : ℝ) • p'.1 by module,
      norm_smul, norm_neg, Real.norm_of_nonneg zero_le_two,
      mem_sphere_zero_iff_norm.mp p'.2, mul_one]
  linarith

private lemma pathIntegral_hopfOneForm_closed_lifts_eq_mod_four_pi {c : ℝ → S²}
    {Ctilde₁ Ctilde₂ : ℝ → S³}
    (hC₁ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 Ctilde₁) (hC₁_closed : Ctilde₁ (2 * Real.pi) = Ctilde₁ 0)
    (hC₁_lift : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), hopfMap (Ctilde₁ θ) = c θ)
    (hC₂ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 Ctilde₂) (hC₂_closed : Ctilde₂ (2 * Real.pi) = Ctilde₂ 0)
    (hC₂_lift : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), hopfMap (Ctilde₂ θ) = c θ) :
    ((TauCeti.pathIntegral hopfOneForm.1 Ctilde₁ 0 (2 * Real.pi) : ℝ) :
        AddCircle (4 * Real.pi)) =
      ((TauCeti.pathIntegral hopfOneForm.1 Ctilde₂ 0 (2 * Real.pi) : ℝ) :
        AddCircle (4 * Real.pi)) := by
  let γ₁ : ℝ → S³ := Ctilde₁ ∘ twoPiClamp
  let γ₂ : ℝ → S³ := Ctilde₂ ∘ twoPiClamp
  have hτ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 twoPiClamp := contDiff_twoPiClamp.contMDiff
  have hγ₁ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ₁ := hC₁.comp hτ
  have hγ₂ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ₂ := hC₂.comp hτ
  have hπ (x : ℝ) : hopfMap (γ₁ x) = hopfMap (γ₂ x) := by
    dsimp [γ₁, γ₂]
    rw [hC₁_lift _ (twoPiClamp_mem_Icc x), hC₂_lift _ (twoPiClamp_mem_Icc x)]
  let u : ℝ → Circle := fun x ↦ fiberRatio (γ₁ x) (γ₂ x) (hπ x)
  have hu : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 u := contMDiff_fiberRatio_comp hγ₁ hγ₂ hπ
  have hu_per : u 1 = u 0 := by
    apply Subtype.ext
    rw [coe_fiberRatio, coe_fiberRatio]
    have h1 : γ₁ 1 = γ₁ 0 := by dsimp [γ₁]; rw [twoPiClamp_one, twoPiClamp_zero, hC₁_closed]
    have h2 : γ₂ 1 = γ₂ 0 := by dsimp [γ₂]; rw [twoPiClamp_one, twoPiClamp_zero, hC₂_closed]
    simp only [h1, h2]
  have hγ₂_eq : γ₂ = fun x ↦ hopfCircleAction.smul (u x) (γ₁ x) :=
    funext fun x ↦ (hopfCircleAction_smul_fiberRatio (hπ x)).symm
  have hgauge := pathIntegral_hopfOneForm_smul hu hγ₁ 0 1
  rw [← hγ₂_eq] at hgauge
  obtain ⟨k, hk⟩ := exists_int_pathIntegral_circleAngularForm_of_eq hu hu_per
  rw [← pathIntegral_comp_twoPiClamp hC₁, ← pathIntegral_comp_twoPiClamp hC₂,
    ← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-k, ?_⟩
  rw [zsmul_eq_mul]
  change ((-k : ℤ) : ℝ) * (4 * Real.pi) =
    TauCeti.pathIntegral hopfOneForm.1 γ₁ 0 1 - TauCeti.pathIntegral hopfOneForm.1 γ₂ 0 1
  push_cast
  linarith

private lemma exists_closed_hopfLift_Icc {c : ℝ → S²}
    (hc_diff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 c) (hc_closed : c (2 * Real.pi) = c 0) :
    ∃ Ctilde : ℝ → S³, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 Ctilde ∧
      Ctilde (2 * Real.pi) = Ctilde 0 ∧
      ∀ θ ∈ Set.Icc 0 (2 * Real.pi), hopfMap (Ctilde θ) = c θ := by
  let R : ℝ := 2 * Real.pi + 2
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let β : ℝ → ℝ := fun θ ↦
    Real.smoothTransition (θ + 2) * (1 - Real.smoothTransition (θ - (2 * Real.pi + 1)))
  let τ : ℝ → ℝ := fun θ ↦ β θ * θ
  have hτ_diff : ContDiff ℝ 1 τ := by
    have hst : ContDiff ℝ 1 Real.smoothTransition :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)
    exact ((hst.comp (contDiff_id.add contDiff_const)).mul
      (contDiff_const.sub (hst.comp (contDiff_id.sub contDiff_const)))).mul contDiff_id
  have hτ_id : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), τ θ = θ := fun θ hθ ↦ by
    dsimp [τ, β]
    rw [Real.smoothTransition.one_of_one_le (by linarith [hθ.1]),
      Real.smoothTransition.zero_of_nonpos (by linarith [hθ.2])]
    ring
  have hτ_abs : ∀ θ : ℝ, |τ θ| ≤ R := fun θ ↦ by
    by_cases hlo : θ < -2
    · have h0 : Real.smoothTransition (θ + 2) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      dsimp [τ, β]; rw [h0]; simp [hR_pos.le]
    · by_cases hhi : R < θ
      · have h1 : Real.smoothTransition (θ - (2 * Real.pi + 1)) = 1 :=
          Real.smoothTransition.one_of_one_le (by dsimp [R] at hhi; linarith)
        dsimp [τ, β]; rw [h1]; simp [hR_pos.le]
      · have hβ0 : 0 ≤ β θ := mul_nonneg (Real.smoothTransition.nonneg _)
          (sub_nonneg.mpr (Real.smoothTransition.le_one _))
        have hβ1 : β θ ≤ 1 := by
          calc β θ
              ≤ 1 * (1 - Real.smoothTransition (θ - (2 * Real.pi + 1))) :=
                mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
                  (sub_nonneg.mpr (Real.smoothTransition.le_one _))
            _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left
                (sub_le_self 1 (Real.smoothTransition.nonneg _)) zero_le_one
            _ = 1 := mul_one 1
        have habs : |θ| ≤ R := abs_le.mpr ⟨by dsimp [R]; linarith [Real.pi_pos], le_of_not_gt hhi⟩
        calc |τ θ| = β θ * |θ| := by dsimp [τ]; rw [abs_mul, abs_of_nonneg hβ0]
          _ ≤ 1 * R := mul_le_mul hβ1 habs (abs_nonneg _) zero_le_one
          _ = R := one_mul R
  let K : Set ℝ := Set.Icc (-R) R
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc_diff.continuous.continuousOn) 1 zero_lt_one
  let N : ℕ := ⌊R / δ⌋₊ + 1
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hR_div : R / (N : ℝ) < δ := by
    have h1 : R / δ < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one (R / δ)
    exact (div_lt_iff₀ hN_real).mpr ((div_lt_iff₀ hδ_pos).mp h1 |>.trans_eq (mul_comm _ _))
  have hmem_K {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ : ℝ) : r * τ θ ∈ K := by
    refine abs_le.mp ?_
    rw [abs_mul, abs_of_nonneg hr0]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hr1) (hτ_abs θ)
  have hstep_ne (m : ℕ) (hm : m < N) (θ : ℝ) :
      c ((m : ℝ) / (N : ℝ) * τ θ) ≠ -c (((m + 1 : ℕ) : ℝ) / (N : ℝ) * τ θ) := by
    apply ne_neg_of_dist_lt_one
    apply hδ _ (hmem_K (by positivity) ((div_le_one hN_real).mpr (Nat.cast_le.mpr hm.le)) θ)
      _ (hmem_K (by positivity) ((div_le_one hN_real).mpr (Nat.cast_le.mpr hm)) θ)
    rw [Real.dist_eq]
    push_cast
    rw [show (m : ℝ) / (N : ℝ) * τ θ - ((m : ℝ) + 1) / (N : ℝ) * τ θ = -(τ θ / (N : ℝ)) by ring,
      abs_neg, abs_div, abs_of_pos hN_real]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (hτ_abs θ) hN_real.le) hR_div
  have h_ind : ∀ (k : ℕ) (hk : k ≤ N),
      ∃ L : ℝ → S³, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 L ∧
        ∀ θ : ℝ, hopfMap (L θ) = c ((k : ℝ) / (N : ℝ) * τ θ) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ ↦ choiceOfLift (c 0), contMDiff_const, fun θ ↦ ?_⟩
      simp [hopfMap_choiceOfLift]
    | succ k ih =>
      intro hk
      obtain ⟨L₀, hL₀_diff, hL₀_lift⟩ := ih (Nat.le_of_succ_le hk)
      let p₀ : ℝ → S² := fun θ ↦ c ((k : ℝ) / (N : ℝ) * τ θ)
      let p₁ : ℝ → S² := fun θ ↦ c (((k + 1 : ℕ) : ℝ) / (N : ℝ) * τ θ)
      have hp₀ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 p₀ :=
        hc_diff.comp ((contDiff_const.mul hτ_diff).contMDiff)
      have hp₁ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 p₁ :=
        hc_diff.comp ((contDiff_const.mul hτ_diff).contMDiff)
      refine ⟨fun θ ↦ dihedralSphere (p₀ θ) (p₁ θ) (hstep_ne k hk θ) * L₀ θ,
        (contMDiff_mul_sphereQuat (k := 1)).comp
          ((contMDiff_dihedralSphere hp₀ hp₁ (hstep_ne k hk)).prodMk hL₀_diff),
        fun θ ↦ hopfMap_dihedralSphere_mul (hstep_ne k hk θ) (hL₀_lift θ)⟩
  obtain ⟨L, hL_diff, hL_lift⟩ := h_ind N le_rfl
  have hL_τ (θ : ℝ) : hopfMap (L θ) = c (τ θ) := by
    simpa [div_self hN_real.ne'] using hL_lift θ
  have hπ : hopfMap (L (2 * Real.pi)) = hopfMap (L 0) := by
    rw [hL_τ, hL_τ, hτ_id (2 * Real.pi) ⟨Real.two_pi_pos.le, le_rfl⟩,
      hτ_id 0 ⟨le_rfl, Real.two_pi_pos.le⟩, hc_closed]
  let u₀ : Circle := fiberRatio (L (2 * Real.pi)) (L 0) hπ
  let α₀ : ℝ := Complex.arg (u₀ : ℂ)
  let w : ℝ → Circle := fun θ ↦ Circle.exp (α₀ * (θ / (2 * Real.pi)))
  have hw : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 w :=
    (contMDiff_circleExp (m := 1)).comp (contDiff_const.mul (contDiff_id.div_const _)).contMDiff
  refine ⟨fun θ ↦ hopfCircleAction.smul (w θ) (L θ),
    isSmoothPrincipalCircleBundle_hopfMap.contMDiff_smul_comp hw hL_diff, ?_, ?_⟩
  · dsimp [w]
    rw [div_self Real.two_pi_pos.ne', mul_one, zero_div, mul_zero, Circle.exp_zero]
    have h1 : hopfCircleAction.smul (1 : Circle) (L 0) = L 0 := hopfCircleAction.one_smul (L 0)
    rw [h1]
    have hexp : Circle.exp α₀ = u₀ := Circle.exp_arg u₀
    rw [hexp]
    exact hopfCircleAction_smul_fiberRatio hπ
  · intro θ hθ
    rw [hopfMap_smul, hL_τ, hτ_id θ hθ]

/-- The **signed area** `Area(c) ∈ ℝ / (4π ℤ)` (`AddCircle (4 * Real.pi)`) enclosed by a `2π`-
periodic `C¹` curve `c : ℝ → S²` (`arXiv:2303.14555`, Section 2.1 and Section 4.2), defined via
the `hopfOneForm` holonomy integral along a closed `C¹` Hopf lift of `c` and equal modulo `4π`
to `∬_{D²} S^* σ` for every `C²` spanning disk `S` of `c`. -/
def smoothCurveSignedArea (c : ℝ → S²) (hc_diff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 c)
    (hc_per : Function.Periodic c (2 * Real.pi)) : AddCircle (4 * Real.pi) :=
  ((TauCeti.pathIntegral hopfOneForm.1
    (exists_closed_hopfLift_Icc hc_diff (by simpa using hc_per 0)).choose
      0 (2 * Real.pi) : ℝ) : AddCircle (4 * Real.pi))

/-- For any closed `C¹` lift `Ctilde : ℝ → S³` of `c` on `[0, 2π]`, `smoothCurveSignedArea`
equals `∮_0^{2π} Ctilde^* α mod 4π`. -/
theorem smoothCurveSignedArea_eq_pathIntegral_hopfOneForm (c : ℝ → S²)
    (hc_diff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 c) (hc_per : Function.Periodic c (2 * Real.pi))
    {Ctilde : ℝ → S³} (hC : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 Ctilde)
    (hC_closed : Ctilde (2 * Real.pi) = Ctilde 0)
    (hC_lift : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), hopfMap (Ctilde θ) = c θ) :
    smoothCurveSignedArea c hc_diff hc_per =
      ((TauCeti.pathIntegral hopfOneForm.1 Ctilde 0 (2 * Real.pi) : ℝ) :
        AddCircle (4 * Real.pi)) := by
  have hspec := (exists_closed_hopfLift_Icc hc_diff (by simpa using hc_per 0)).choose_spec
  exact pathIntegral_hopfOneForm_closed_lifts_eq_mod_four_pi hspec.1 hspec.2.1 hspec.2.2
    hC hC_closed hC_lift

/-- Global-lift specialization of `smoothCurveSignedArea_eq_pathIntegral_hopfOneForm` when
`hopfMap (Ctilde θ) = c θ` holds for all `θ : ℝ`. -/
theorem smoothCurveSignedArea_eq_pathIntegral_hopfOneForm_of_forall (c : ℝ → S²)
    (hc_diff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 c) (hc_per : Function.Periodic c (2 * Real.pi))
    {Ctilde : ℝ → S³} (hC : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 Ctilde)
    (hC_closed : Ctilde (2 * Real.pi) = Ctilde 0)
    (hC_lift : ∀ θ : ℝ, hopfMap (Ctilde θ) = c θ) :
    smoothCurveSignedArea c hc_diff hc_per =
      ((TauCeti.pathIntegral hopfOneForm.1 Ctilde 0 (2 * Real.pi) : ℝ) :
        AddCircle (4 * Real.pi)) :=
  smoothCurveSignedArea_eq_pathIntegral_hopfOneForm c hc_diff hc_per hC hC_closed
    (fun θ _ ↦ hC_lift θ)

/-- For every `C²` spanning disk `S : D² → S²` of `c`, `smoothCurveSignedArea` agrees with the
oriented surface integral `∬_{D²} S^* σ mod 4π` (`arXiv:2303.14555`, Equation (2.1)). -/
theorem smoothCurveSignedArea_eq_integralTopForm (c : ℝ → S²)
    (hc_diff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 c) (hc_per : Function.Periodic c (2 * Real.pi))
    {S : Metric.closedBall (0 : ℂ) 1 → S²} (hS : IsCurveSpanningSurface c S) :
    smoothCurveSignedArea c hc_diff hc_per =
      (TauCeti.integralTopForm unitDiskOrientation
        (TauCeti.mpullback (𝓡∂ 2) (𝓡 2) S TauCeti.sphereAreaForm.1) :
          AddCircle (4 * Real.pi)) := by
  obtain ⟨Stilde, hStilde, hlift⟩ := exists_contMDiff_hopfLift_unitDisk hS.1
  let Ctilde : ℝ → S³ := Stilde ∘ unitDiskBoundaryLoop
  have hC_diff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 Ctilde :=
    (hStilde.comp contMDiff_unitDiskBoundaryLoop).of_le one_le_two
  have hC_closed : Ctilde (2 * Real.pi) = Ctilde 0 := by
    dsimp [Ctilde]; rw [unitDiskBoundaryLoop_two_pi]
  have hC_lift (θ : ℝ) : hopfMap (Ctilde θ) = c θ := by
    dsimp [Ctilde]; rw [hlift, hS.2 θ]
  rw [smoothCurveSignedArea_eq_pathIntegral_hopfOneForm_of_forall c hc_diff hc_per hC_diff
      hC_closed hC_lift,
    isPrequantumBundle_hopf.lifted_greens_theorem hStilde hlift]

/-- Any two `C²` spanning disks `S₁, S₂ : D² → S²` of the same spherical curve `c : ℝ → S²`
have equal signed area modulo `4π` (`arXiv:2303.14555`, Section 2.1). -/
theorem integralTopForm_curveSpanningSurface_eq_mod_four_pi {c : ℝ → S²}
    {S₁ S₂ : Metric.closedBall (0 : ℂ) 1 → S²}
    (hS₁ : IsCurveSpanningSurface c S₁) (hS₂ : IsCurveSpanningSurface c S₂) :
    (TauCeti.integralTopForm unitDiskOrientation
        (TauCeti.mpullback (𝓡∂ 2) (𝓡 2) S₁ TauCeti.sphereAreaForm.1) :
          AddCircle (4 * Real.pi)) =
      (TauCeti.integralTopForm unitDiskOrientation
        (TauCeti.mpullback (𝓡∂ 2) (𝓡 2) S₂ TauCeti.sphereAreaForm.1) :
          AddCircle (4 * Real.pi)) := by
  have hc_eq : c = S₁ ∘ unitDiskBoundaryLoop := funext fun θ ↦ (hS₁.2 θ).symm
  have hc_diff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 c := by
    rw [hc_eq]; exact (hS₁.1.comp contMDiff_unitDiskBoundaryLoop).of_le one_le_two
  have hc_per : Function.Periodic c (2 * Real.pi) := fun θ ↦ by
    rw [← hS₁.2, ← hS₁.2, periodic_unitDiskBoundaryLoop θ]
  exact (smoothCurveSignedArea_eq_integralTopForm c hc_diff hc_per hS₁).symm.trans
    (smoothCurveSignedArea_eq_integralTopForm c hc_diff hc_per hS₂)

/-- On the smooth boundary loop `Γ.polygonLoop` of an oriented spherical polygon `Γ`,
`smoothCurveSignedArea` coincides with `Γ.signedArea`. -/
@[simp]
theorem smoothCurveSignedArea_polygonLoop {n : ℕ} [NeZero n] (Γ : SphericalPolygon n) :
    smoothCurveSignedArea Γ.polygonLoop (Γ.contMDiff_polygonLoop.of_le (by simp))
      Γ.periodic_polygonLoop = Γ.signedArea := by
  obtain ⟨S, hS⟩ := Γ.exists_isSpanningSurface
  have hSc : IsCurveSpanningSurface Γ.polygonLoop S :=
    (Γ.isSpanningSurface_iff S).mp hS
  rw [smoothCurveSignedArea_eq_integralTopForm _ _ _ hSc, Γ.signedArea_eq hS]

/-- The equatorial circle `equatorCurve` encloses signed area `2π` modulo `4π`. -/
theorem smoothCurveSignedArea_equatorCurve :
    smoothCurveSignedArea equatorCurve (contMDiff_equatorCurve (k := 1))
      periodic_equatorCurve = ((2 * Real.pi : ℝ) : AddCircle (4 * Real.pi)) := by
  rw [smoothCurveSignedArea_eq_pathIntegral_hopfOneForm_of_forall _ _ _
      (contMDiff_equatorLift (k := 1)) (by simpa using periodic_equatorLift 0)
      hopfMap_equatorLift,
    pathIntegral_hopfOneForm_equatorLift, sub_zero]

/-- A smooth (`C^∞`), `2π`-periodic closed curve `γ : ℝ → EuclideanSpace ℝ (Fin 3)` with
nowhere-vanishing velocity (`arXiv:2303.14555`, Section 4.2). -/
def IsRegularClosedSpaceCurve (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContDiff ℝ ∞ γ ∧ Function.Periodic γ (2 * Real.pi) ∧ ∀ t : ℝ, deriv γ t ≠ 0

@[grind =]
theorem isRegularClosedSpaceCurve_iff (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsRegularClosedSpaceCurve γ ↔
      ContDiff ℝ ∞ γ ∧ Function.Periodic γ (2 * Real.pi) ∧ ∀ t : ℝ, deriv γ t ≠ 0 :=
  Iff.rfl

/-- Unit velocity Gauss map `γ'(t) = ∂_t γ(t) / ‖∂_t γ(t)‖ ∈ S²` of a smooth regular closed space
curve (`arXiv:2303.14555`, Section 4.2). -/
def unitVelocityMap (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (h : IsRegularClosedSpaceCurve γ)
    (t : ℝ) : S² :=
  ⟨‖deriv γ t‖⁻¹ • deriv γ t, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h.2.2 t))]⟩

theorem coe_unitVelocityMap (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (h : IsRegularClosedSpaceCurve γ) (t : ℝ) :
    (unitVelocityMap γ h t).1 = ‖deriv γ t‖⁻¹ • deriv γ t := by rfl

/-- The unit velocity map `unitVelocityMap γ h` of a regular `2π`-periodic space curve is
`2π`-periodic. -/
theorem periodic_unitVelocityMap (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (h : IsRegularClosedSpaceCurve γ) :
    Function.Periodic (unitVelocityMap γ h) (2 * Real.pi) := fun t ↦ by
  apply Subtype.ext
  have hshift : (fun s ↦ γ (s + 2 * Real.pi)) = γ := funext h.2.1
  have hd : deriv γ (t + 2 * Real.pi) = deriv γ t := by
    have hda := ((h.1.differentiable (by simp) (t + 2 * Real.pi)).hasDerivAt.comp_add_const
      t (2 * Real.pi))
    rw [hshift] at hda
    exact hda.deriv.symm
  simp [coe_unitVelocityMap, hd]

/-- The unit velocity map `unitVelocityMap γ h : ℝ → S²` of a `C^∞` regular closed space curve is
`C^∞`-smooth. -/
theorem contMDiff_unitVelocityMap (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (h : IsRegularClosedSpaceCurve γ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (unitVelocityMap γ h) := by
  have hd : ContDiff ℝ ∞ (deriv γ) := h.1.iterate_deriv 1
  have hne : ∀ t : ℝ, deriv γ t ≠ 0 := h.2.2
  have hamb : ContDiff ℝ ∞ (fun t ↦ (unitVelocityMap γ h t).1) :=
    ((hd.norm ℝ hne).inv fun t ↦ norm_ne_zero_iff.mpr (hne t)).smul hd
  exact hamb.contMDiff.codRestrict_sphere _

/-- **Total torsion** `Torsion(γ) = 2π - Area(γ') ∈ ℝ / (4π ℤ)` of a smooth regular closed space
curve `γ : ℝ → ℝ³` (`\label{sec:TotalTorsion}`, `main.tex:1105`, `arXiv:2303.14555`). -/
def totalTorsionCurve (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (h : IsRegularClosedSpaceCurve γ) : AddCircle (4 * Real.pi) :=
  ((2 * Real.pi : ℝ) : AddCircle (4 * Real.pi)) -
    smoothCurveSignedArea (unitVelocityMap γ h)
      ((contMDiff_unitVelocityMap γ h).of_le (by simp))
      (periodic_unitVelocityMap γ h)

/-- Unfolding identity for `totalTorsionCurve`. -/
theorem totalTorsionCurve_def (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (h : IsRegularClosedSpaceCurve γ) :
    totalTorsionCurve γ h =
      ((2 * Real.pi : ℝ) : AddCircle (4 * Real.pi)) -
        smoothCurveSignedArea (unitVelocityMap γ h)
          ((contMDiff_unitVelocityMap γ h).of_le (by simp))
          (periodic_unitVelocityMap γ h) := by rfl

/-- Standard planar unit circle `t ↦ (sin t, -cos t, 0)` in `ℝ³` whose unit velocity map is
`equatorCurve`. -/
def planarCircleSpaceCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin t, -Real.cos t, 0]

/-- `planarCircleSpaceCurve` is a smooth regular `2π`-periodic closed space curve. -/
theorem isRegularClosedSpaceCurve_planarCircleSpaceCurve :
    IsRegularClosedSpaceCurve planarCircleSpaceCurve := by
  refine ⟨contDiff_toLp3 Real.contDiff_sin Real.contDiff_cos.neg contDiff_const,
    fun t ↦ by simp [planarCircleSpaceCurve, Real.sin_periodic t, Real.cos_periodic t],
    fun t h0 ↦ ?_⟩
  have hd : HasDerivAt planarCircleSpaceCurve (WithLp.toLp 2 ![Real.cos t, Real.sin t, 0]) t :=
    hasDerivAt_toLp3 (Real.hasDerivAt_sin t)
      ((Real.hasDerivAt_cos t).neg.congr_deriv (by ring)) (hasDerivAt_const t 0)
  rw [hd.deriv] at h0
  have h00 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ WithLp.ofLp u 0) h0
  have h01 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ WithLp.ofLp u 1) h0
  have hc : Real.cos t = 0 := by simpa using h00
  have hs : Real.sin t = 0 := by simpa using h01
  have hsq := Real.cos_sq_add_sin_sq t
  rw [hc, hs] at hsq
  norm_num at hsq

/-- A planar circle in `ℝ³` has vanishing total torsion modulo `4π` (`arXiv:2303.14555`,
Section 4.2). -/
theorem totalTorsionCurve_planarCircleSpaceCurve :
    totalTorsionCurve planarCircleSpaceCurve
      isRegularClosedSpaceCurve_planarCircleSpaceCurve = 0 := by
  have huv : unitVelocityMap planarCircleSpaceCurve
      isRegularClosedSpaceCurve_planarCircleSpaceCurve = equatorCurve := by
    funext t
    have hd : HasDerivAt planarCircleSpaceCurve (equatorCurve t).1 t :=
      hasDerivAt_toLp3 (Real.hasDerivAt_sin t)
        ((Real.hasDerivAt_cos t).neg.congr_deriv (by ring)) (hasDerivAt_const t 0)
    apply Subtype.ext
    rw [coe_unitVelocityMap, hd.deriv, mem_sphere_zero_iff_norm.mp (equatorCurve t).2,
      inv_one, one_smul]
  rw [totalTorsionCurve_def,
    smoothCurveSignedArea_eq_pathIntegral_hopfOneForm_of_forall _ _ _
      (contMDiff_equatorLift (k := 1)) (by simpa using periodic_equatorLift 0)
      (fun θ ↦ by rw [huv]; exact hopfMap_equatorLift θ),
    pathIntegral_hopfOneForm_equatorLift, sub_zero, sub_self]

end SmoothCurveAreaAndTorsion

/-! ### 3. Space polygons and polygonal total torsion -/

section SpacePolygons

/-- An oriented closed **space polygon** in `EuclideanSpace ℝ (Fin 3)` with `n` vertices, nonzero
edges, and non-antipodal consecutive normalized edge vectors so that its discrete Gauss map forms
an oriented `SphericalPolygon n` (`\label{sec:TotalTorsion}`, `main.tex:1106–1110`,
`arXiv:2303.14555`). -/
@[ext]
structure SpacePolygon (n : ℕ) where
  /-- Cyclic sequence of vertices in `ℝ³`. -/
  vertex : Fin n → EuclideanSpace ℝ (Fin 3)
  /-- Every edge has distinct endpoints (`γ(t_{i+1}) ≠ γ(t_i)`). -/
  edge_ne_zero : ∀ i : Fin n, vertex (finRotate n i) ≠ vertex i
  /-- Consecutive normalized edge vectors are non-antipodal (no `180°` hairpin fold). -/
  edgeTangent_ne_neg_next : ∀ i : Fin n,
    ‖vertex (finRotate n i) - vertex i‖⁻¹ • (vertex (finRotate n i) - vertex i) ≠
      -(‖vertex (finRotate n (finRotate n i)) - vertex (finRotate n i)‖⁻¹ •
        (vertex (finRotate n (finRotate n i)) - vertex (finRotate n i)))

/-- Normalized `i`-th edge vector `(p_{i+1} - p_i) / ‖p_{i+1} - p_i‖ ∈ S²` of a `SpacePolygon`
(`main.tex:1108`, `arXiv:2303.14555`). -/
def SpacePolygon.edgeTangent {n : ℕ} (P : SpacePolygon n) (i : Fin n) : S² :=
  ⟨‖P.vertex (finRotate n i) - P.vertex i‖⁻¹ • (P.vertex (finRotate n i) - P.vertex i), by
    rw [mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (P.edge_ne_zero i)))]⟩

theorem SpacePolygon.coe_edgeTangent {n : ℕ} (P : SpacePolygon n) (i : Fin n) :
    (P.edgeTangent i).1 =
      ‖P.vertex (finRotate n i) - P.vertex i‖⁻¹ • (P.vertex (finRotate n i) - P.vertex i) := by
  rfl

/-- Discrete unit-velocity `SphericalPolygon n` traced by the normalized edge vectors of a
`SpacePolygon` (`main.tex:1108–1110`, `arXiv:2303.14555`). -/
def SpacePolygon.tangentPolygon {n : ℕ} (P : SpacePolygon n) : SphericalPolygon n where
  vertex := P.edgeTangent
  ne_neg_next i h := P.edgeTangent_ne_neg_next i (congrArg Subtype.val h)

@[simp]
theorem SpacePolygon.tangentPolygon_vertex {n : ℕ} (P : SpacePolygon n) (i : Fin n) :
    P.tangentPolygon.vertex i = P.edgeTangent i := by rfl

/-- **Total torsion** `2π - Area(P') ∈ ℝ / (4π ℤ)` of a space polygon `P`
(`\label{sec:TotalTorsion}`, `main.tex:1105–1110`, `arXiv:2303.14555`). -/
def SpacePolygon.totalTorsion {n : ℕ} [NeZero n] (P : SpacePolygon n) :
    AddCircle (4 * Real.pi) :=
  ((2 * Real.pi : ℝ) : AddCircle (4 * Real.pi)) - P.tangentPolygon.signedArea

/-- Unfolding identity for `SpacePolygon.totalTorsion`. -/
theorem SpacePolygon.totalTorsion_def {n : ℕ} [NeZero n] (P : SpacePolygon n) :
    P.totalTorsion =
      ((2 * Real.pi : ℝ) : AddCircle (4 * Real.pi)) - P.tangentPolygon.signedArea := by rfl

/-- Uniform `n`-vertex discretization `{γ(2π i / n)}_{i = 0}^{n - 1}` of a closed space curve
`γ : ℝ → EuclideanSpace ℝ (Fin 3)` into a `SpacePolygon n` (`main.tex:1106`, `arXiv:2303.14555`).
-/
def discretizeSpaceCurve {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (hedge : ∀ i : Fin n, γ (uniformGridAngle n (finRotate n i)) ≠ γ (uniformGridAngle n i))
    (hfold : ∀ i : Fin n,
      ‖γ (uniformGridAngle n (finRotate n i)) - γ (uniformGridAngle n i)‖⁻¹ •
          (γ (uniformGridAngle n (finRotate n i)) - γ (uniformGridAngle n i)) ≠
        -(‖γ (uniformGridAngle n (finRotate n (finRotate n i))) -
              γ (uniformGridAngle n (finRotate n i))‖⁻¹ •
            (γ (uniformGridAngle n (finRotate n (finRotate n i))) -
              γ (uniformGridAngle n (finRotate n i))))) :
    SpacePolygon n where
  vertex i := γ (uniformGridAngle n i)
  edge_ne_zero := hedge
  edgeTangent_ne_neg_next := hfold

@[simp]
theorem discretizeSpaceCurve_vertex {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (hedge : ∀ i : Fin n, γ (uniformGridAngle n (finRotate n i)) ≠ γ (uniformGridAngle n i))
    (hfold : ∀ i : Fin n,
      ‖γ (uniformGridAngle n (finRotate n i)) - γ (uniformGridAngle n i)‖⁻¹ •
          (γ (uniformGridAngle n (finRotate n i)) - γ (uniformGridAngle n i)) ≠
        -(‖γ (uniformGridAngle n (finRotate n (finRotate n i))) -
              γ (uniformGridAngle n (finRotate n i))‖⁻¹ •
            (γ (uniformGridAngle n (finRotate n (finRotate n i))) -
              γ (uniformGridAngle n (finRotate n i)))))
    (i : Fin n) :
    (discretizeSpaceCurve γ hedge hfold).vertex i = γ (uniformGridAngle n i) := by rfl

private def planarSquareVerts : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0],
    WithLp.toLp 2 ![1, 1, 0], WithLp.toLp 2 ![0, 1, 0]]

private lemma planarSquareVerts_diff_eq (i : Fin 4) :
    planarSquareVerts (finRotate 4 i) - planarSquareVerts i =
      (![sphereI, sphereJ, -sphereI, -sphereJ] i : S²).1 := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [planarSquareVerts, coe_sphereI, coe_sphereJ]

private lemma planarSquareVerts_norm_smul (i : Fin 4) :
    ‖planarSquareVerts (finRotate 4 i) - planarSquareVerts i‖⁻¹ •
        (planarSquareVerts (finRotate 4 i) - planarSquareVerts i) =
      (![sphereI, sphereJ, -sphereI, -sphereJ] i : S²).1 := by
  rw [planarSquareVerts_diff_eq i,
    mem_sphere_zero_iff_norm.mp (![sphereI, sphereJ, -sphereI, -sphereJ] i : S²).2,
    inv_one, one_smul]

/-- Counterclockwise unit planar square `(0, 0, 0), (1, 0, 0), (1, 1, 0), (0, 1, 0)` in `ℝ³` as
a `SpacePolygon 4` (`arXiv:2303.14555`, Section 4.2). -/
def planarSquareSpacePolygon : SpacePolygon 4 where
  vertex := planarSquareVerts
  edge_ne_zero i h := by
    have h0 : planarSquareVerts (finRotate 4 i) - planarSquareVerts i = 0 := sub_eq_zero.mpr h
    rw [planarSquareVerts_diff_eq i] at h0
    exact ne_zero_of_mem_unit_sphere _ h0
  edgeTangent_ne_neg_next i h := by
    rw [planarSquareVerts_norm_smul i, planarSquareVerts_norm_smul (finRotate 4 i)] at h
    fin_cases i <;>
      have := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ WithLp.ofLp u 0) h <;>
      simp [coe_sphereI, coe_sphereJ] at this

/-- The discrete unit-velocity polygon of `planarSquareSpacePolygon` coincides with
`equatorSquarePolygon`. -/
theorem tangentPolygon_planarSquareSpacePolygon :
    planarSquareSpacePolygon.tangentPolygon = equatorSquarePolygon := by
  ext1; ext i : 1; apply Subtype.ext
  rw [SpacePolygon.tangentPolygon_vertex, SpacePolygon.coe_edgeTangent,
    equatorSquarePolygon_vertex]
  exact planarSquareVerts_norm_smul i

/-- The vertices of `planarSquareSpacePolygon.tangentPolygon` are
`![sphereI, sphereJ, -sphereI, -sphereJ]`. -/
theorem planarSquareSpacePolygon_tangentPolygon_vertex :
    planarSquareSpacePolygon.tangentPolygon.vertex = ![sphereI, sphereJ, -sphereI, -sphereJ] := by
  rw [tangentPolygon_planarSquareSpacePolygon, equatorSquarePolygon_vertex]

/-- The tangent spherical polygon of `planarSquareSpacePolygon` encloses signed area `2π` modulo
`4π`. -/
theorem signedArea_tangentPolygon_planarSquareSpacePolygon :
    planarSquareSpacePolygon.tangentPolygon.signedArea =
      ((2 * Real.pi : ℝ) : AddCircle (4 * Real.pi)) := by
  rw [tangentPolygon_planarSquareSpacePolygon, signedArea_equatorSquarePolygon]

/-- The planar square `planarSquareSpacePolygon` has vanishing total torsion modulo `4π`. -/
theorem totalTorsion_planarSquareSpacePolygon :
    planarSquareSpacePolygon.totalTorsion = 0 := by
  rw [SpacePolygon.totalTorsion_def, signedArea_tangentPolygon_planarSquareSpacePolygon, sub_self]

end SpacePolygons

/-! ### 4. Figure-eight and trefoil knot space curves -/

section KnotCurves

/-- Parametric **figure-eight knot** `t ↦ ((2 + cos(2t)) cos(3t), (2 + cos(2t)) sin(3t), sin(4t))`
in `EuclideanSpace ℝ (Fin 3)` (`\label{sec:TotalTorsion}`, `main.tex:1111–1114`,
`arXiv:2303.14555`). -/
def figureEightSpaceCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(2 + Real.cos (2 * t)) * Real.cos (3 * t),
      (2 + Real.cos (2 * t)) * Real.sin (3 * t),
      Real.sin (4 * t)]

theorem figureEightSpaceCurve_apply (t : ℝ) :
    figureEightSpaceCurve t = WithLp.toLp 2
      ![(2 + Real.cos (2 * t)) * Real.cos (3 * t),
        (2 + Real.cos (2 * t)) * Real.sin (3 * t),
        Real.sin (4 * t)] := by rfl

private lemma hasDerivAt_figureEightSpaceCurve (t : ℝ) :
    HasDerivAt figureEightSpaceCurve
      (WithLp.toLp 2
        ![-2 * Real.sin (2 * t) * Real.cos (3 * t) -
            3 * (2 + Real.cos (2 * t)) * Real.sin (3 * t),
          -2 * Real.sin (2 * t) * Real.sin (3 * t) +
            3 * (2 + Real.cos (2 * t)) * Real.cos (3 * t),
          4 * Real.cos (4 * t)]) t := by
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  have h3 : HasDerivAt (fun s : ℝ ↦ 3 * s) 3 t := by simpa using (hasDerivAt_id t).const_mul 3
  have h4 : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 t := by simpa using (hasDerivAt_id t).const_mul 4
  have hr : HasDerivAt (fun s : ℝ ↦ 2 + Real.cos (2 * s)) (-2 * Real.sin (2 * t)) t :=
    ((hasDerivAt_const t 2).add h2.cos).congr_deriv (by ring)
  exact hasDerivAt_toLp3
    ((hr.mul h3.cos).congr_deriv (by ring))
    ((hr.mul h3.sin).congr_deriv (by ring))
    (h4.sin.congr_deriv (by ring))

/-- Explicit velocity formula for `figureEightSpaceCurve`. -/
theorem deriv_figureEightSpaceCurve (t : ℝ) :
    deriv figureEightSpaceCurve t = WithLp.toLp 2
      ![-2 * Real.sin (2 * t) * Real.cos (3 * t) -
          3 * (2 + Real.cos (2 * t)) * Real.sin (3 * t),
        -2 * Real.sin (2 * t) * Real.sin (3 * t) +
          3 * (2 + Real.cos (2 * t)) * Real.cos (3 * t),
        4 * Real.cos (4 * t)] :=
  (hasDerivAt_figureEightSpaceCurve t).deriv

/-- `figureEightSpaceCurve` is a smooth (`C^∞`), `2π`-periodic, everywhere regular closed space
curve (`arXiv:2303.14555`, Section 4.2). -/
theorem isRegularClosedSpaceCurve_figureEightSpaceCurve :
    IsRegularClosedSpaceCurve figureEightSpaceCurve := by
  have hr : ContDiff ℝ ∞ (fun t : ℝ ↦ 2 + Real.cos (2 * t)) :=
    contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  refine ⟨contDiff_toLp3
      (hr.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
      (hr.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)),
    fun t ↦ ?_, fun t h0 ↦ ?_⟩
  · have hc2 : Real.cos (2 * (t + 2 * Real.pi)) = Real.cos (2 * t) := by
      simpa [show 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℕ) * (2 * Real.pi) by push_cast; ring]
        using Real.cos_periodic.nat_mul 2 (2 * t)
    have hc3 : Real.cos (3 * (t + 2 * Real.pi)) = Real.cos (3 * t) := by
      simpa [show 3 * (t + 2 * Real.pi) = 3 * t + (3 : ℕ) * (2 * Real.pi) by push_cast; ring]
        using Real.cos_periodic.nat_mul 3 (3 * t)
    have hs3 : Real.sin (3 * (t + 2 * Real.pi)) = Real.sin (3 * t) := by
      simpa [show 3 * (t + 2 * Real.pi) = 3 * t + (3 : ℕ) * (2 * Real.pi) by push_cast; ring]
        using Real.sin_periodic.nat_mul 3 (3 * t)
    have hs4 : Real.sin (4 * (t + 2 * Real.pi)) = Real.sin (4 * t) := by
      simpa [show 4 * (t + 2 * Real.pi) = 4 * t + (4 : ℕ) * (2 * Real.pi) by push_cast; ring]
        using Real.sin_periodic.nat_mul 4 (4 * t)
    simp [figureEightSpaceCurve_apply, hc2, hc3, hs3, hs4]
  · rw [deriv_figureEightSpaceCurve] at h0
    have hx := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ WithLp.ofLp u 0) h0
    have hy := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ WithLp.ofLp u 1) h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_zero,
      Pi.zero_apply] at hx hy
    have hxy : (-2 * Real.sin (2 * t) * Real.cos (3 * t) -
          3 * (2 + Real.cos (2 * t)) * Real.sin (3 * t)) ^ 2 +
        (-2 * Real.sin (2 * t) * Real.sin (3 * t) +
          3 * (2 + Real.cos (2 * t)) * Real.cos (3 * t)) ^ 2 =
        4 * Real.sin (2 * t) ^ 2 + 9 * (2 + Real.cos (2 * t)) ^ 2 := by
      linear_combination
        (4 * Real.sin (2 * t) ^ 2 + 9 * (2 + Real.cos (2 * t)) ^ 2) *
          Real.cos_sq_add_sin_sq (3 * t)
    rw [hx, hy] at hxy
    have hc_ge : 1 ≤ 2 + Real.cos (2 * t) := by linarith [Real.neg_one_le_cos (2 * t)]
    nlinarith [sq_nonneg (Real.sin (2 * t))]

/-- Total torsion modulo `4π` of `figureEightSpaceCurve` (`main.tex:1111–1120`,
`arXiv:2303.14555`). -/
def figureEightTotalTorsion : AddCircle (4 * Real.pi) :=
  totalTorsionCurve figureEightSpaceCurve isRegularClosedSpaceCurve_figureEightSpaceCurve

theorem figureEightTotalTorsion_def :
    figureEightTotalTorsion =
      totalTorsionCurve figureEightSpaceCurve isRegularClosedSpaceCurve_figureEightSpaceCurve := by
  rfl

/-- Parametric **trefoil knot** `t ↦ (sin t + 2 sin(2t), cos t - 2 cos(2t), -sin(3t))` in
`EuclideanSpace ℝ (Fin 3)` (`\label{sec:TotalTorsion}`, `main.tex:1115–1118`,
`arXiv:2303.14555`). -/
def trefoilSpaceCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![Real.sin t + 2 * Real.sin (2 * t),
      Real.cos t - 2 * Real.cos (2 * t),
      -Real.sin (3 * t)]

theorem trefoilSpaceCurve_apply (t : ℝ) :
    trefoilSpaceCurve t = WithLp.toLp 2
      ![Real.sin t + 2 * Real.sin (2 * t),
        Real.cos t - 2 * Real.cos (2 * t),
        -Real.sin (3 * t)] := by rfl

private lemma hasDerivAt_trefoilSpaceCurve (t : ℝ) :
    HasDerivAt trefoilSpaceCurve
      (WithLp.toLp 2
        ![Real.cos t + 4 * Real.cos (2 * t),
          -Real.sin t + 4 * Real.sin (2 * t),
          -3 * Real.cos (3 * t)]) t := by
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  have h3 : HasDerivAt (fun s : ℝ ↦ 3 * s) 3 t := by simpa using (hasDerivAt_id t).const_mul 3
  exact hasDerivAt_toLp3
    (((Real.hasDerivAt_sin t).add (h2.sin.const_mul 2)).congr_deriv (by ring))
    (((Real.hasDerivAt_cos t).sub (h2.cos.const_mul 2)).congr_deriv (by ring))
    (h3.sin.neg.congr_deriv (by ring))

/-- Explicit velocity formula for `trefoilSpaceCurve`. -/
theorem deriv_trefoilSpaceCurve (t : ℝ) :
    deriv trefoilSpaceCurve t = WithLp.toLp 2
      ![Real.cos t + 4 * Real.cos (2 * t),
        -Real.sin t + 4 * Real.sin (2 * t),
        -3 * Real.cos (3 * t)] :=
  (hasDerivAt_trefoilSpaceCurve t).deriv

/-- `trefoilSpaceCurve` is a smooth (`C^∞`), `2π`-periodic, everywhere regular closed space curve
(`arXiv:2303.14555`, Section 4.2). -/
theorem isRegularClosedSpaceCurve_trefoilSpaceCurve :
    IsRegularClosedSpaceCurve trefoilSpaceCurve := by
  refine ⟨contDiff_toLp3
      (Real.contDiff_sin.add
        (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))
      (Real.contDiff_cos.sub
        (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))))
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).neg,
    fun t ↦ ?_, fun t h0 ↦ ?_⟩
  · have hs2 : Real.sin (2 * (t + 2 * Real.pi)) = Real.sin (2 * t) := by
      simpa [show 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℕ) * (2 * Real.pi) by push_cast; ring]
        using Real.sin_periodic.nat_mul 2 (2 * t)
    have hc2 : Real.cos (2 * (t + 2 * Real.pi)) = Real.cos (2 * t) := by
      simpa [show 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℕ) * (2 * Real.pi) by push_cast; ring]
        using Real.cos_periodic.nat_mul 2 (2 * t)
    have hs3 : Real.sin (3 * (t + 2 * Real.pi)) = Real.sin (3 * t) := by
      simpa [show 3 * (t + 2 * Real.pi) = 3 * t + (3 : ℕ) * (2 * Real.pi) by push_cast; ring]
        using Real.sin_periodic.nat_mul 3 (3 * t)
    simp [trefoilSpaceCurve_apply, Real.sin_periodic t, Real.cos_periodic t, hs2, hc2, hs3]
  · rw [deriv_trefoilSpaceCurve] at h0
    have hx := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ WithLp.ofLp u 0) h0
    have hy := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ WithLp.ofLp u 1) h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_zero,
      Pi.zero_apply] at hx hy
    have hcos3 : Real.cos (3 * t) =
        Real.cos t * Real.cos (2 * t) - Real.sin t * Real.sin (2 * t) := by
      rw [show 3 * t = t + 2 * t by ring, Real.cos_add]
    have hxy : (Real.cos t + 4 * Real.cos (2 * t)) ^ 2 +
        (-Real.sin t + 4 * Real.sin (2 * t)) ^ 2 = 17 + 8 * Real.cos (3 * t) := by
      rw [hcos3]
      linear_combination Real.cos_sq_add_sin_sq t + 16 * Real.cos_sq_add_sin_sq (2 * t)
    rw [hx, hy] at hxy
    linarith [Real.neg_one_le_cos (3 * t)]

/-- Total torsion modulo `4π` of `trefoilSpaceCurve` (`main.tex:1115–1120`, `arXiv:2303.14555`).
-/
def trefoilTotalTorsion : AddCircle (4 * Real.pi) :=
  totalTorsionCurve trefoilSpaceCurve isRegularClosedSpaceCurve_trefoilSpaceCurve

theorem trefoilTotalTorsion_def :
    trefoilTotalTorsion =
      totalTorsionCurve trefoilSpaceCurve isRegularClosedSpaceCurve_trefoilSpaceCurve := by rfl

end KnotCurves

/-! ### 5. Hopf area formula bridge for polygonal total torsion -/

section HopfBridge

/-- **Hopf area formula for polygonal total torsion** (`\label{th:area_formula}`,
`main.tex:667–680, 1105–1110`,
`arXiv:2303.14555`): for any space polygon `P` with `n` vertices and any lifts `q : Fin n → S³`
of its normalized edge vectors `P.edgeTangent i`,
`P.totalTorsion = 2π - 2 ∑ᵢ arg(q_{i+1}̄ Dihedral(eᵢ, e_{i+1}) qᵢ) mod 4π`. -/
theorem SpacePolygon.totalTorsion_eq_two_pi_sub_sum_dihedral {n : ℕ} [NeZero n]
    (P : SpacePolygon n) (q : Fin n → S³) (hq : ∀ i : Fin n, hopfMap (q i) = P.edgeTangent i) :
    P.totalTorsion =
      ((2 * Real.pi - 2 * ∑ i : Fin n, Complex.arg (fiberRatio
          (dihedralSphere (P.edgeTangent i) (P.edgeTangent (finRotate n i))
            ((congr (congrArg Ne (P.tangentPolygon_vertex i))
                (congrArg Neg.neg (P.tangentPolygon_vertex (finRotate n i)))).mp
              (P.tangentPolygon.ne_neg_next i)) * q i)
          (q (finRotate n i))
          ((hopfMap_dihedralSphere_mul
            ((congr (congrArg Ne (P.tangentPolygon_vertex i))
                (congrArg Neg.neg (P.tangentPolygon_vertex (finRotate n i)))).mp
              (P.tangentPolygon.ne_neg_next i)) (hq i)).trans
            (hq (finRotate n i)).symm) : ℂ) : ℝ) : AddCircle (4 * Real.pi)) := by
  have hq' : ∀ i : Fin n, hopfMap (q i) = P.tangentPolygon.vertex i :=
    fun i ↦ (hq i).trans (P.tangentPolygon_vertex i).symm
  rw [P.totalTorsion_def, P.tangentPolygon.signedArea_eq_sum_two_mul_arg_dihedral q hq',
    ← QuotientAddGroup.mk_sub]
  congr 3

/-- Branch-cut-free formulation of `SpacePolygon.totalTorsion_eq_two_pi_sub_sum_dihedral` in
`AddCircle (4 * Real.pi)` via `doubleArgModFourPi` (`\label{eq:FinalAreaFormula}`,
`main.tex:667–680, 1105–1110`, `arXiv:2303.14555`). -/
theorem SpacePolygon.totalTorsion_eq_two_pi_sub_sum_doubleArgModFourPi {n : ℕ} [NeZero n]
    (P : SpacePolygon n) (q : Fin n → S³) (hq : ∀ i : Fin n, hopfMap (q i) = P.edgeTangent i) :
    P.totalTorsion =
      ((2 * Real.pi : ℝ) : AddCircle (4 * Real.pi)) -
        ∑ i : Fin n, doubleArgModFourPi (fiberRatio
          (dihedralSphere (P.edgeTangent i) (P.edgeTangent (finRotate n i))
            ((congr (congrArg Ne (P.tangentPolygon_vertex i))
                (congrArg Neg.neg (P.tangentPolygon_vertex (finRotate n i)))).mp
              (P.tangentPolygon.ne_neg_next i)) * q i)
          (q (finRotate n i))
          ((hopfMap_dihedralSphere_mul
            ((congr (congrArg Ne (P.tangentPolygon_vertex i))
                (congrArg Neg.neg (P.tangentPolygon_vertex (finRotate n i)))).mp
              (P.tangentPolygon.ne_neg_next i)) (hq i)).trans
            (hq (finRotate n i)).symm)) := by
  have hq' : ∀ i : Fin n, hopfMap (q i) = P.tangentPolygon.vertex i :=
    fun i ↦ (hq i).trans (P.tangentPolygon_vertex i).symm
  rw [P.totalTorsion_def, P.tangentPolygon.signedArea_eq_sum_doubleArgModFourPi q hq']
  congr 1

/-- **Horizontal-lift formula for polygonal total torsion**
(`\label{cor:horizontal_lift_area_formula}`,
`main.tex:702–718, 1105–1110`, `arXiv:2303.14555`): for any initial lift
`q₀ ∈ π⁻¹(P.edgeTangent 0)`, discrete horizontal transport around `P.tangentPolygon` concentrates
the total torsion into `2π - 2 arg(q₀̄ q_n) mod 4π`. -/
theorem SpacePolygon.totalTorsion_eq_two_pi_sub_two_mul_arg_horizontalLift {n : ℕ} [NeZero n]
    (P : SpacePolygon n) {q₀ : S³} (hq₀ : hopfMap q₀ = P.edgeTangent 0)
    (hf : hopfMap (P.tangentPolygon.horizontalLiftStep q₀ n) = hopfMap q₀ :=
      ((P.tangentPolygon.hopfMap_horizontalLiftStep_len
        (hq₀.trans (P.tangentPolygon_vertex 0).symm)).trans
          (P.tangentPolygon_vertex 0)).trans hq₀.symm) :
    P.totalTorsion =
      ((2 * Real.pi - 2 * Complex.arg
          (fiberRatio (P.tangentPolygon.horizontalLiftStep q₀ n) q₀ hf : ℂ) : ℝ) :
        AddCircle (4 * Real.pi)) := by
  have hq₀' : hopfMap q₀ = P.tangentPolygon.vertex 0 := hq₀.trans (P.tangentPolygon_vertex 0).symm
  rw [P.totalTorsion_def, P.tangentPolygon.signedArea_eq_two_mul_arg_horizontalLift hq₀' hf,
    ← QuotientAddGroup.mk_sub]

/-- Specialization of `SpacePolygon.totalTorsion_eq_two_pi_sub_sum_dihedral` to the uniform
`n`-vertex discretization `discretizeSpaceCurve γ hedge hfold` of a closed space curve `γ`
(`main.tex:1105–1110`, `arXiv:2303.14555`). -/
theorem totalTorsion_discretizeSpaceCurve_eq_two_pi_sub_sum_dihedral {n : ℕ} [NeZero n]
    (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (hedge : ∀ i : Fin n, γ (uniformGridAngle n (finRotate n i)) ≠ γ (uniformGridAngle n i))
    (hfold : ∀ i : Fin n,
      ‖γ (uniformGridAngle n (finRotate n i)) - γ (uniformGridAngle n i)‖⁻¹ •
          (γ (uniformGridAngle n (finRotate n i)) - γ (uniformGridAngle n i)) ≠
        -(‖γ (uniformGridAngle n (finRotate n (finRotate n i))) -
              γ (uniformGridAngle n (finRotate n i))‖⁻¹ •
            (γ (uniformGridAngle n (finRotate n (finRotate n i))) -
              γ (uniformGridAngle n (finRotate n i)))))
    (q : Fin n → S³)
    (hq : ∀ i : Fin n, hopfMap (q i) = (discretizeSpaceCurve γ hedge hfold).edgeTangent i) :
    (discretizeSpaceCurve γ hedge hfold).totalTorsion =
      ((2 * Real.pi - 2 * ∑ i : Fin n, Complex.arg (fiberRatio
          (dihedralSphere
            ((discretizeSpaceCurve γ hedge hfold).edgeTangent i)
            ((discretizeSpaceCurve γ hedge hfold).edgeTangent (finRotate n i))
            ((congr (congrArg Ne ((discretizeSpaceCurve γ hedge hfold).tangentPolygon_vertex i))
                (congrArg Neg.neg
                  ((discretizeSpaceCurve γ hedge hfold).tangentPolygon_vertex
                    (finRotate n i)))).mp
              ((discretizeSpaceCurve γ hedge hfold).tangentPolygon.ne_neg_next i)) * q i)
          (q (finRotate n i))
          ((hopfMap_dihedralSphere_mul
            ((congr (congrArg Ne ((discretizeSpaceCurve γ hedge hfold).tangentPolygon_vertex i))
                (congrArg Neg.neg
                  ((discretizeSpaceCurve γ hedge hfold).tangentPolygon_vertex
                    (finRotate n i)))).mp
              ((discretizeSpaceCurve γ hedge hfold).tangentPolygon.ne_neg_next i))
            (hq i)).trans (hq (finRotate n i)).symm) : ℂ) : ℝ) : AddCircle (4 * Real.pi)) :=
  (discretizeSpaceCurve γ hedge hfold).totalTorsion_eq_two_pi_sub_sum_dihedral q hq

end HopfBridge

end Papers.arxiv_2303_14555
