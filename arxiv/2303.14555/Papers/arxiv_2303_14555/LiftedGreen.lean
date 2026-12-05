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

public import Mathlib.LinearAlgebra.Complex.Orientation
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.Geometry.Manifold.Boundary.Integration
public import TauCeti.Geometry.Manifold.Orientation.ClosedBall
public import Papers.arxiv_2303_14555.PrequantumBundle

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Green.Comparison.Area.Image
import TauCeti.Analysis.Green.Comparison.Boundary.Orientation
import TauCeti.Analysis.Green.Comparison.ExteriorDerivative
import TauCeti.Analysis.Green.Comparison.Regularity
import TauCeti.Geometry.Manifold.DeRham.Circle
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Parametrization
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Stokes
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Boundary
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Outward
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Topology.Circle.Arc

/-!
# Lifted Green's Theorem and Planar Prequantization Benchmark

This file formalizes the lifted Green's theorem (`\label{prop:liftedGreenTheorem}`, Section 2.1) and
the planar polygonal area formula (`\label{eq:planerAreaFormula}`, Section 1) of Albert Chern and
Sadashige Ishida, *Area formula for spherical polygons via prequantization* (`arXiv:2303.14555`), on
the oriented closed complex unit disk `Metric.closedBall (0 : ℂ) 1`.

## Main declarations

- `unitDiskOrientation`, `unitDiskBoundaryCircle`, `unitDiskBoundaryLoop`,
  `integralTopForm_boundaryOrientation_unitDisk`: unit-disk orientation and `0..2π` boundary bridge.
- `lifted_greens_theorem_boundary`, `lifted_greens_theorem`,
  `IsPrequantumBundle.lifted_greens_theorem_boundary`, `IsPrequantumBundle.lifted_greens_theorem`,
  `IsPrequantumBundle.pathIntegral_lift_eq_pathIntegral_lift`: lifted Green's theorem (`∬_S β =
  ∮_{∂Stilde} α`) and lift independence.
- `TrivialCircleBundle`, `TrivialCircleBundle.circleAction`,
  `isSmoothPrincipalCircleBundle_trivialCircleBundle`, `circleAngularOneForm`, `complexXDy`,
  `complexAreaForm`, `planarPrequantumOneForm`, `isPrequantumBundle_planar`,
  `pathIntegral_planarPrequantumOneForm_unitDisk`, `pathIntegral_complexXDy_segment`,
  `sum_pathIntegral_complexXDy_segment`, `sum_pathIntegral_complexXDy_unitSquare`.

## Source correspondence

- Planar polygonal area formula (`\label{eq:planerAreaFormula}`, `main.tex:133–142`):
  `pathIntegral_complexXDy_segment`, `sum_pathIntegral_complexXDy_segment`,
  `sum_pathIntegral_complexXDy_unitSquare`.
- Lifted Green's theorem (`\label{prop:liftedGreenTheorem}`, `main.tex:368–391`):
  `IsPrequantumBundle.lifted_greens_theorem_boundary`, `IsPrequantumBundle.lifted_greens_theorem`,
  `IsPrequantumBundle.pathIntegral_lift_eq_pathIntegral_lift`, `lifted_greens_theorem_boundary`,
  `lifted_greens_theorem`.

## Formalization Notes

- In `arXiv:2303.14555`, Equation `(1.3)` (`\label{eq:planerAreaFormula}`, `main.tex:133–142`)
  writes the planar polygonal area sum as `∑_i (1/2)(x_{i+1} y_i - x_i y_{i+1})`. Under the
  standard positive orientation `dx ∧ dy = d(x dy)` on `ℝ² ≅ ℂ`, Green's theorem along a
  counterclockwise polygon gives `∮ x dy = ∑_i (x_i y_{i+1} - x_{i+1} y_i) / 2`
  (`sum_pathIntegral_complexXDy_segment`); on the counterclockwise unit square `(0, 1, 1 + i, i)`,
  `sum_pathIntegral_complexXDy_unitSquare` verifies `+1` vs `-1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_14555

open TauCeti Set Metric MeasureTheory TopologicalSpace
open scoped Manifold ContDiff

/-! ### 1. Unit disk orientation, boundary circle parametrization & lifted Green's theorem -/

section UnitDiskAndLiftedGreen

attribute [local instance] Complex.finrank_real_complex_fact finrank_real_complex_fact'

/-- Standard orientation on `Metric.closedBall (0 : ℂ) 1` pulled back from `Complex.orientation`. -/
def unitDiskOrientation : Manifold.Orientation (𝓡∂ 2) (Metric.closedBall (0 : ℂ) 1) (Fin 2) :=
  Manifold.Orientation.closedBall Complex.orientation

theorem unitDiskOrientation_def :
    unitDiskOrientation = Manifold.Orientation.closedBall Complex.orientation := (rfl)

@[simp] theorem map_orientationAt_unitDiskOrientation (z : Metric.closedBall (0 : ℂ) 1) :
    _root_.Orientation.map (Fin 2) (subtypeValClosedBallTangentEquiv (n := 2) z).toLinearEquiv
      (unitDiskOrientation.orientationAt z) = Complex.orientation :=
  Manifold.Orientation.map_orientationAt_closedBall Complex.orientation z

/-- The canonical inclusion of `Circle` into `Metric.closedBall (0 : ℂ) 1`. -/
def unitDiskBoundaryCircle (z : Circle) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨(z : ℂ), Metric.sphere_subset_closedBall z.2⟩

theorem unitDiskBoundaryCircle_def (z : Circle) :
    unitDiskBoundaryCircle z = ⟨(z : ℂ), Metric.sphere_subset_closedBall z.2⟩ := (rfl)
@[simp] theorem coe_unitDiskBoundaryCircle (z : Circle) :
    (unitDiskBoundaryCircle z : ℂ) = z := (rfl)

/-- The canonical boundary circle embedding `Circle → Metric.closedBall (0 : ℂ) 1` is smooth. -/
theorem contMDiff_unitDiskBoundaryCircle {k : ℕ∞ω} :
    ContMDiff (𝓡 1) (𝓡∂ 2) k unitDiskBoundaryCircle :=
  (contMDiff_iff_comp_subtypeVal_closedBall (n := 2)).mpr contMDiff_coe_sphere

/-- The counterclockwise angular parametrization `θ ↦ exp(i θ)` of `∂(closedBall (0 : ℂ) 1)`. -/
def unitDiskBoundaryLoop (θ : ℝ) : Metric.closedBall (0 : ℂ) 1 :=
  unitDiskBoundaryCircle (Circle.exp θ)

theorem unitDiskBoundaryLoop_def (θ : ℝ) :
    unitDiskBoundaryLoop θ = unitDiskBoundaryCircle (Circle.exp θ) := (rfl)
@[simp] theorem coe_unitDiskBoundaryLoop (θ : ℝ) :
    (unitDiskBoundaryLoop θ : ℂ) = Circle.exp θ := (rfl)

/-- The angular boundary loop `ℝ → Metric.closedBall (0 : ℂ) 1` is smooth. -/
theorem contMDiff_unitDiskBoundaryLoop {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) k unitDiskBoundaryLoop :=
  contMDiff_unitDiskBoundaryCircle.comp contMDiff_circleExp

/-- The angular boundary loop `unitDiskBoundaryLoop` has period `2π`. -/
theorem periodic_unitDiskBoundaryLoop : Function.Periodic unitDiskBoundaryLoop (2 * Real.pi) :=
  fun θ ↦ congrArg unitDiskBoundaryCircle (Circle.periodic_exp θ)

@[simp] theorem unitDiskBoundaryLoop_two_pi :
    unitDiskBoundaryLoop (2 * Real.pi) = unitDiskBoundaryLoop 0 := by
  simpa only [zero_add] using periodic_unitDiskBoundaryLoop 0

section BoundaryParametrizationBridge

local notation "D" => Metric.closedBall (0 : ℂ) 1
local notation "∂D" => ModelWithCorners.boundary (I := (𝓡∂ (1 + 1))) (Metric.closedBall (0 : ℂ) 1)
local notation "E₁" => EuclideanSpace ℝ (Fin 1)

local instance instIsManifoldBoundaryOmega : IsManifold (𝓡 1) ω ∂D :=
  isManifold_boundary (n := 1) D
local instance instIsManifoldBoundaryOne : IsManifold (𝓡 1) 1 ∂D :=
  isManifold_boundary (n := 1) D

private abbrev unitDiskBoundaryIntrinsicLoop (θ : ℝ) : ∂D :=
  sphereDiffeomorphBoundaryClosedBall (E := ℂ) (n := 1) (Circle.exp θ)
private theorem subtypeVal_unitDiskBoundaryIntrinsicLoop (θ : ℝ) :
    (unitDiskBoundaryIntrinsicLoop θ : D) = unitDiskBoundaryLoop θ :=
  Subtype.ext (sphereDiffeomorphBoundaryClosedBall_apply_coe (n := 1) (Circle.exp θ))
private theorem contMDiff_unitDiskBoundaryIntrinsicLoop :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ unitDiskBoundaryIntrinsicLoop :=
  ((sphereDiffeomorphBoundaryClosedBall (E := ℂ) (n := 1)).contMDiff.of_le le_top).comp
    contMDiff_circleExp

private theorem hasDerivAt_coe_unitDiskBoundaryIntrinsicLoop (θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((unitDiskBoundaryIntrinsicLoop s : D) : ℂ))
      (Complex.I * ((unitDiskBoundaryIntrinsicLoop θ : D) : ℂ)) θ := by
  have hd : HasDerivAt (fun s : ℝ ↦ Complex.exp (s * Complex.I))
      (Complex.exp (θ * Complex.I) * Complex.I) θ := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).cexp
  have hfun : (fun s : ℝ ↦ ((unitDiskBoundaryIntrinsicLoop s : D) : ℂ)) =
      fun s : ℝ ↦ Complex.exp (s * Complex.I) := funext fun s ↦ by
    rw [subtypeVal_unitDiskBoundaryIntrinsicLoop, coe_unitDiskBoundaryLoop, Circle.coe_exp]
  rwa [hfun, subtypeVal_unitDiskBoundaryIntrinsicLoop, coe_unitDiskBoundaryLoop, Circle.coe_exp,
    mul_comm]

private theorem mfderiv_coe_unitDiskBoundaryIntrinsicLoop_curveVelocity (θ : ℝ) :
    NormedSpace.fromTangentSpace ((unitDiskBoundaryIntrinsicLoop θ : D) : ℂ)
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun x : ∂D ↦ ((x : D) : ℂ)) (unitDiskBoundaryIntrinsicLoop θ)
        (Manifold.curveVelocity (𝓡 1) unitDiskBoundaryIntrinsicLoop θ)) =
      Complex.I * ((unitDiskBoundaryIntrinsicLoop θ : D) : ℂ) := by
  have hA : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun x : ∂D ↦ ((x : D) : ℂ))
      (unitDiskBoundaryIntrinsicLoop θ) :=
    ((contMDiff_subtypeVal_closedBall (n := 2) (k := 1)).comp
      (isSmoothEmbedding_subtypeVal_boundary (n := 1) D).contMDiff).mdifferentiableAt
      one_ne_zero
  have hq := (contMDiff_unitDiskBoundaryIntrinsicLoop.of_le (by simp)).mdifferentiableAt
    one_ne_zero (x := θ)
  have hv := Manifold.curveVelocityWithin_map (s := Set.univ) hA uniqueDiffWithinAt_univ
    hq.mdifferentiableWithinAt
  simp only [Manifold.curveVelocityWithin_univ, Manifold.curveVelocity_eq_deriv] at hv
  change mfderiv (𝓡 1) 𝓘(ℝ, ℂ) _ _
    (Manifold.curveVelocity (𝓡 1) unitDiskBoundaryIntrinsicLoop θ) = _
  rw [← hv, Function.comp_def, (hasDerivAt_coe_unitDiskBoundaryIntrinsicLoop θ).deriv]

private theorem curveVelocity_unitDiskBoundaryIntrinsicLoop_ne_zero (θ : ℝ) :
    Manifold.curveVelocity (𝓡 1) unitDiskBoundaryIntrinsicLoop θ ≠ 0 := fun h0 ↦ by
  have hm := mfderiv_coe_unitDiskBoundaryIntrinsicLoop_curveVelocity θ
  rw [h0, map_zero, map_zero, subtypeVal_unitDiskBoundaryIntrinsicLoop,
    coe_unitDiskBoundaryLoop] at hm
  exact mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero (Circle.exp θ)) hm.symm

private def unitDiskBoundaryParamDeriv (z : E₁) : E₁ →L[ℝ] E₁ :=
  ((1 : ℝ →L[ℝ] ℝ).smulRight
    (Manifold.curveVelocity (𝓡 1) unitDiskBoundaryIntrinsicLoop (z 0))).comp
    (EuclideanSpace.proj 0)
private theorem injective_unitDiskBoundaryParamDeriv (z : E₁) :
    Function.Injective (unitDiskBoundaryParamDeriv z) :=
  (injective_iff_map_eq_zero _).mpr fun w hw ↦ by
    have hw' : w 0 • Manifold.curveVelocity (𝓡 1) unitDiskBoundaryIntrinsicLoop (z 0) = 0 := hw
    ext i; rw [Subsingleton.elim i 0]
    exact (smul_eq_zero.mp hw').resolve_right
      (curveVelocity_unitDiskBoundaryIntrinsicLoop_ne_zero _)
private def unitDiskBoundaryParamEquiv (z : E₁) :
    E₁ ≃L[ℝ] TangentSpace (𝓡 1) (unitDiskBoundaryIntrinsicLoop (z 0)) :=
  (LinearEquiv.ofInjectiveEndo (unitDiskBoundaryParamDeriv z).toLinearMap
    (injective_unitDiskBoundaryParamDeriv z)).toContinuousLinearEquiv
private theorem unitDiskBoundaryParamEquiv_basis (z : E₁) :
    unitDiskBoundaryParamEquiv z ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis 0) =
      Manifold.curveVelocity (𝓡 1) unitDiskBoundaryIntrinsicLoop (z 0) := by
  change (((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis 0 : E₁) 0) •
    Manifold.curveVelocity (𝓡 1) unitDiskBoundaryIntrinsicLoop (z 0) = _; simp

private theorem hasMFDerivAt_unitDiskBoundaryParam (z : E₁) :
    HasMFDerivAt (𝓡 1) (𝓡 1) (fun w : E₁ ↦ unitDiskBoundaryIntrinsicLoop (w 0)) z
      ((unitDiskBoundaryParamEquiv z).toContinuousLinearMap.comp
        (NormedSpace.fromTangentSpace z).toContinuousLinearMap) := by
  have hq := (contMDiff_unitDiskBoundaryIntrinsicLoop.of_le (by simp)).mdifferentiableAt
    one_ne_zero (x := z 0)
  rw [show (unitDiskBoundaryParamEquiv z).toContinuousLinearMap.comp
      (NormedSpace.fromTangentSpace z).toContinuousLinearMap = unitDiskBoundaryParamDeriv z from
    ContinuousLinearMap.ext fun _ ↦ rfl]
  exact HasMFDerivAt.comp (g := unitDiskBoundaryIntrinsicLoop)
    (f := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) z
    (Manifold.hasMFDerivAt_curveVelocity hq)
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasMFDerivAt

private theorem map_unitDiskBoundaryParamEquiv_orientation (z : E₁) :
    _root_.Orientation.map (Fin 1) (unitDiskBoundaryParamEquiv z).toLinearEquiv
        (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation =
      (boundaryOrientation unitDiskOrientation).orientationAt
        (unitDiskBoundaryIntrinsicLoop (z 0)) := by
  let x := unitDiskBoundaryIntrinsicLoop (z 0)
  let F := subtypeValClosedBallTangentEquiv (n := 2) (x : D)
  let v : ℂ := Complex.I * ((x : D) : ℂ)
  have hout : IsOutwardPointing (x : D) (F.symm (-Complex.I * v)) := by
    rw [show -Complex.I * v = ((x : D) : ℂ) by
      dsimp only [v]; rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]]
    exact isOutwardPointing_closedBall_radial (x : D) x.property
  have hchain : F (mfderiv (𝓡 1) (𝓡∂ (1 + 1)) (Subtype.val : ∂D → D) x
      (unitDiskBoundaryParamEquiv z ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis 0))) = v := by
    let u₀ := Manifold.curveVelocity (𝓡 1) unitDiskBoundaryIntrinsicLoop (z 0)
    rw [unitDiskBoundaryParamEquiv_basis]
    have hcomp := DFunLike.congr_fun (mfderiv_comp x
      ((contMDiff_subtypeVal_closedBall (n := 2) (k := 1)).mdifferentiableAt one_ne_zero)
      ((isSmoothEmbedding_subtypeVal_boundary (n := 1) D).contMDiff.mdifferentiableAt
        one_ne_zero)) u₀
    have hF := DFunLike.congr_fun
      (subtypeValClosedBallTangentEquiv_toContinuousLinearMap (n := 2) (x : D))
      (mfderiv (𝓡 1) (𝓡∂ 2) Subtype.val x u₀)
    exact hF.trans <| (congrArg (NormedSpace.fromTangentSpace _) hcomp.symm).trans
      (mfderiv_coe_unitDiskBoundaryIntrinsicLoop_curveVelocity (z 0))
  exact Green.map_orientation_eq_boundaryOrientation_of_outwardFirst unitDiskOrientation x F
    (map_orientationAt_unitDiskOrientation (x : D)) (unitDiskBoundaryParamEquiv z) v hchain hout

private theorem image_unitDiskBoundaryParam :
    (fun z : E₁ ↦ unitDiskBoundaryIntrinsicLoop (z 0)) ''
        ((EuclideanSpace.proj 0) ⁻¹' Set.Ioo (0 : ℝ) (2 * Real.pi)) =
      {unitDiskBoundaryIntrinsicLoop 0}ᶜ := by
  let e : Circle ≃ ∂D := (sphereDiffeomorphBoundaryClosedBall (E := ℂ) (n := 1)).toEquiv
  have hsurj : Function.Surjective (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := fun t ↦
    ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ t), rfl⟩
  have harc : Circle.exp '' Set.Ioo (0 : ℝ) (2 * Real.pi) = {Circle.exp 0}ᶜ := by
    simpa only [Set.Icc_self, Set.image_singleton, zero_add] using
      (compl_circleExp_image_Icc 0 0).symm
  rw [show (fun z : E₁ ↦ unitDiskBoundaryIntrinsicLoop (z 0)) =
      e ∘ Circle.exp ∘ EuclideanSpace.proj 0 from rfl,
    Set.image_comp, Set.image_comp, Set.image_preimage_eq _ hsurj, harc]
  exact (e.image_compl _).trans (congrArg compl Set.image_singleton)

private theorem injOn_unitDiskBoundaryParam :
    Set.InjOn (fun z : E₁ ↦ unitDiskBoundaryIntrinsicLoop (z 0))
      ((EuclideanSpace.proj 0) ⁻¹' Set.Ioo (0 : ℝ) (2 * Real.pi)) := fun x hx y hy hxy ↦ by
  have h := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by linarith)
    (Set.Ioo_subset_Ico_self hx) (Set.Ioo_subset_Ico_self hy)
    ((sphereDiffeomorphBoundaryClosedBall (E := ℂ) (n := 1)).injective hxy)
  ext i; rw [Subsingleton.elim i 0]; exact h

end BoundaryParametrizationBridge

/-- Integrating the boundary restriction of a continuous `1`-form `φ` on
`Metric.closedBall (0 : ℂ) 1` against the outward-first boundary orientation equals
`pathIntegral φ unitDiskBoundaryLoop 0 (2 * Real.pi)`. -/
theorem integralTopForm_boundaryOrientation_unitDisk_of_isSmoothForm_zero
    {φ : RoughForm (𝓡∂ 2) (Metric.closedBall (0 : ℂ) 1) ℝ 1} (hφ : IsSmoothForm (𝓡∂ 2) 0 φ) :
    integralTopForm (boundaryOrientation unitDiskOrientation) (boundaryRestriction φ) =
      pathIntegral φ unitDiskBoundaryLoop 0 (2 * Real.pi) := by
  let _ : IsManifold (𝓡 1) 1 ((𝓡∂ (1 + 1)).boundary (Metric.closedBall (0 : ℂ) 1)) :=
    isManifold_boundary (n := 1) (Metric.closedBall (0 : ℂ) 1)
  have _ : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have _ : CompactSpace ((𝓡∂ (1 + 1)).boundary (Metric.closedBall (0 : ℂ) 1)) :=
    isCompact_iff_compactSpace.mp
      ((𝓡∂ (1 + 1)).isClosed_boundary (M := Metric.closedBall (0 : ℂ) 1) one_ne_zero).isCompact
  have hsub := (isSmoothEmbedding_subtypeVal_boundary (n := 1) (Metric.closedBall (0 : ℂ) 1)
    (k := 1)).contMDiff
  have hbφ : IsSmoothForm (𝓡 1) 0 (boundaryRestriction φ) := by
    rw [boundaryRestriction_eq_mpullback]; exact hφ.mpullback (by simpa using hsub)
  have hi : IntegrableTopForm (boundaryRestriction φ) := hbφ.integrableTopForm
    (isCompact_univ.of_isClosed_subset (_root_.isClosed_tsupport _) (Set.subset_univ _))
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  obtain ⟨l, hl⟩ := (boundaryOrientation unitDiskOrientation).exists_lift
  have hD : MeasurableSet ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹'
      Set.Ioo (0 : ℝ) (2 * Real.pi)) :=
    measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable
  have hparam := integralTopForm_eq_oriented_parametrization l
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis (boundaryRestriction φ) hi hD
    (Set.countable_singleton _).isNullSet image_unitDiskBoundaryParam injOn_unitDiskBoundaryParam
    unitDiskBoundaryParamEquiv (fun z _ ↦ hasMFDerivAt_unitDiskBoundaryParam z)
    (fun z _ ↦ by
      rw [← Manifold.Orientation.orientationAt_mk, hl]
      exact map_unitDiskBoundaryParamEquiv_orientation z)
  rw [OrthonormalBasis.addHaar_eq_volume] at hparam
  let g : ℝ → ℝ := fun θ ↦
    φ (unitDiskBoundaryLoop θ) (fun _ ↦ Manifold.curveVelocity (𝓡∂ 2) unitDiskBoundaryLoop θ)
  have hval (z : EuclideanSpace ℝ (Fin 1)) :
      boundaryRestriction φ (unitDiskBoundaryIntrinsicLoop (z 0))
        (fun i ↦ unitDiskBoundaryParamEquiv z ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis i)) =
        g (z 0) := by
    rw [show (fun i : Fin 1 ↦ unitDiskBoundaryParamEquiv z
          ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis i)) =
          fun _ ↦ Manifold.curveVelocity (𝓡 1) unitDiskBoundaryIntrinsicLoop (z 0) from
        funext fun i ↦ by rw [Subsingleton.elim i 0, unitDiskBoundaryParamEquiv_basis],
      boundaryRestriction_apply]
    have hq := (contMDiff_unitDiskBoundaryIntrinsicLoop.of_le (by simp)).mdifferentiableAt
      one_ne_zero (x := z 0)
    have hv := Manifold.curveVelocityWithin_map (s := Set.univ) (J := 𝓡∂ 2)
      (hsub.mdifferentiableAt one_ne_zero) uniqueDiffWithinAt_univ
      hq.mdifferentiableWithinAt
    simp only [Manifold.curveVelocityWithin_univ] at hv
    rw [show ((Subtype.val : ((𝓡∂ (1 + 1)).boundary (Metric.closedBall (0 : ℂ) 1)) →
          Metric.closedBall (0 : ℂ) 1) ∘ unitDiskBoundaryIntrinsicLoop) = unitDiskBoundaryLoop from
        funext subtypeVal_unitDiskBoundaryIntrinsicLoop] at hv
    have key (p q : Metric.closedBall (0 : ℂ) 1) (hpq : p = q) (v : EuclideanSpace ℝ (Fin 2)) :
        φ p (fun _ ↦ v) = φ q (fun _ ↦ v) := by subst hpq; rfl
    exact (key _ _ (subtypeVal_unitDiskBoundaryIntrinsicLoop (z 0)) _).trans
      (congrArg (φ (unitDiskBoundaryLoop (z 0))) (funext fun _ ↦ hv.symm))
  rw [← hl, hparam.2, MeasureTheory.setIntegral_congr_fun hD fun z _ ↦ hval z]
  have hproj :=
    (TauCeti.volume_preserving_euclideanSpace_proj (ι := Fin 1) 0).setIntegral_preimage_emb
      (TauCeti.measurableEmbedding_euclideanSpace_proj (ι := Fin 1) 0) g
      (Set.Ioo (0 : ℝ) (2 * Real.pi))
  change (∫ z in (EuclideanSpace.proj 0) ⁻¹' Set.Ioo (0 : ℝ) (2 * Real.pi),
    g (EuclideanSpace.proj 0 z)) = _
  rw [hproj, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le, pathIntegral_def]

/-- For any `C¹` `1`-form `φ` on `Metric.closedBall (0 : ℂ) 1`, the oriented integral of
`boundaryRestriction φ` over `∂D²` equals `pathIntegral φ unitDiskBoundaryLoop 0 (2 * Real.pi)`. -/
theorem integralTopForm_boundaryOrientation_unitDisk
    {φ : RoughForm (𝓡∂ 2) (Metric.closedBall (0 : ℂ) 1) ℝ 1} (hφ : IsSmoothForm (𝓡∂ 2) 1 φ) :
    integralTopForm (boundaryOrientation unitDiskOrientation) (boundaryRestriction φ) =
      pathIntegral φ unitDiskBoundaryLoop 0 (2 * Real.pi) :=
  integralTopForm_boundaryOrientation_unitDisk_of_isSmoothForm_zero (hφ.of_le zero_le_one)

section LiftedGreensTheorem

variable {EQ HQ Q EB HB B : Type*}
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ] [TopologicalSpace Q]
  [ChartedSpace HQ Q] [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B] {IQ : ModelWithCorners ℝ EQ HQ}
  {IB : ModelWithCorners ℝ EB HB} [IsManifold IQ ∞ Q] [IsManifold IB ∞ B]

/-- **Lifted Green's theorem, intrinsic boundary form** (general liftable-map generality):
for any smooth map `π : Q → B`, smooth `1`-form `α` on `Q`, smooth `2`-form `β` on `B` satisfying
`dα = π^* β`, surface `S : D² → B`, and `C²` lift `Stilde : D² → Q` with `π ∘ Stilde = S`, the disk
integral of `S^* β` equals the oriented boundary integral of `(Stilde^* α)|_{∂D²}`. -/
theorem lifted_greens_theorem_boundary
    {π : Q → B} (hπ : ContMDiff IQ IB ∞ π) (α : SmoothForm IQ Q ℝ 1) (β : SmoothTwoForm IB B)
    (hdα : TauCeti.mextDeriv α.1 = TauCeti.mpullback IQ IB π β.1)
    {S : Metric.closedBall (0 : ℂ) 1 → B} {Stilde : Metric.closedBall (0 : ℂ) 1 → Q}
    (hStilde : ContMDiff (𝓡∂ 2) IQ 2 Stilde) (hlift : ∀ z, π (Stilde z) = S z) :
    integralTopForm unitDiskOrientation (TauCeti.mpullback (𝓡∂ 2) IB S β.1) =
      integralTopForm (boundaryOrientation unitDiskOrientation)
        (boundaryRestriction (TauCeti.mpullback (𝓡∂ 2) IQ Stilde α.1)) := by
  have hp : TauCeti.mpullback (𝓡∂ 2) IB S β.1 =
      TauCeti.mextDeriv (TauCeti.mpullback (𝓡∂ 2) IQ Stilde α.1) := by
    rw [show S = π ∘ Stilde from funext fun z ↦ (hlift z).symm,
      TauCeti.mpullback_comp (hStilde.mdifferentiable (by norm_num))
        (hπ.mdifferentiable (by simp)) β.1, ← hdα]
    exact TauCeti.mpullback_mextDeriv hStilde
      ((isSmoothBundleForm_def 1 α.1).mpr (α.contMDiff.of_le (by simp)))
  have hφ : IsSmoothForm (𝓡∂ 2) 1 (TauCeti.mpullback (𝓡∂ 2) IQ Stilde α.1) :=
    (α.isSmoothForm.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).mpullback hStilde
  have _ : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  rw [hp, integralTopForm_mextDeriv unitDiskOrientation hφ
    (isCompact_univ.of_isClosed_subset (_root_.isClosed_tsupport _) (Set.subset_univ _))]

/-- **Lifted Green's theorem, circle `pathIntegral` form** (general liftable-map generality):
for any smooth map `π : Q → B`, smooth `1`-form `α` on `Q`, smooth `2`-form `β` on `B` satisfying
`dα = π^* β`, surface `S : D² → B`, and `C²` lift `Stilde : D² → Q` with `π ∘ Stilde = S`, the disk
integral of `S^* β` equals `pathIntegral α.1 (Stilde ∘ unitDiskBoundaryLoop) 0 (2 * Real.pi)`. -/
theorem lifted_greens_theorem
    {π : Q → B} (hπ : ContMDiff IQ IB ∞ π) (α : SmoothForm IQ Q ℝ 1) (β : SmoothTwoForm IB B)
    (hdα : TauCeti.mextDeriv α.1 = TauCeti.mpullback IQ IB π β.1)
    {S : Metric.closedBall (0 : ℂ) 1 → B} {Stilde : Metric.closedBall (0 : ℂ) 1 → Q}
    (hStilde : ContMDiff (𝓡∂ 2) IQ 2 Stilde) (hlift : ∀ z, π (Stilde z) = S z) :
    integralTopForm unitDiskOrientation (TauCeti.mpullback (𝓡∂ 2) IB S β.1) =
      pathIntegral α.1 (Stilde ∘ unitDiskBoundaryLoop) 0 (2 * Real.pi) := by
  have hφ : IsSmoothForm (𝓡∂ 2) 1 (TauCeti.mpullback (𝓡∂ 2) IQ Stilde α.1) :=
    (α.isSmoothForm.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).mpullback hStilde
  rw [lifted_greens_theorem_boundary hπ α β hdα hStilde hlift,
    integralTopForm_boundaryOrientation_unitDisk hφ,
    pathIntegral_mpullback α.1
      (fun t _ ↦ (hStilde.mdifferentiable (by norm_num)) (unitDiskBoundaryLoop t))
      (fun t _ ↦ (contMDiff_unitDiskBoundaryLoop (k := 1)).mdifferentiable one_ne_zero t)]

namespace IsPrequantumBundle

variable {act : MulAction Circle Q} {π : Q → B}
  {α : SmoothForm IQ Q ℝ 1} {β : SmoothTwoForm IB B}

/-- **Lifted Green's theorem, intrinsic boundary form**: for a prequantum bundle
`π : (Q, α) → (B, β)`, surface `S : D² → B`, and `C²` lift `Stilde : D² → Q` with `π ∘ Stilde = S`,
the disk integral of `S^* β` equals the oriented boundary integral of `(Stilde^* α)|_{∂D²}`. -/
theorem lifted_greens_theorem_boundary (h : IsPrequantumBundle IQ IB act π α β)
    {S : Metric.closedBall (0 : ℂ) 1 → B} {Stilde : Metric.closedBall (0 : ℂ) 1 → Q}
    (hStilde : ContMDiff (𝓡∂ 2) IQ 2 Stilde) (hlift : ∀ z, π (Stilde z) = S z) :
    integralTopForm unitDiskOrientation (TauCeti.mpullback (𝓡∂ 2) IB S β.1) =
      integralTopForm (boundaryOrientation unitDiskOrientation)
        (boundaryRestriction (TauCeti.mpullback (𝓡∂ 2) IQ Stilde α.1)) :=
  Papers.arxiv_2303_14555.lifted_greens_theorem_boundary h.principal.contMDiff_proj α β
    (h.mextDeriv_eq_mpullback.trans (SmoothForm.coe_mpullback _ _ _)) hStilde hlift

/-- **Lifted Green's theorem, circle `pathIntegral` form**: for a prequantum bundle
`π : (Q, α) → (B, β)`, surface `S : D² → B`, and `C²` lift `Stilde : D² → Q` with `π ∘ Stilde = S`,
we have `∬_S β = ∮_{∂Stilde} α`. -/
theorem lifted_greens_theorem (h : IsPrequantumBundle IQ IB act π α β)
    {S : Metric.closedBall (0 : ℂ) 1 → B} {Stilde : Metric.closedBall (0 : ℂ) 1 → Q}
    (hStilde : ContMDiff (𝓡∂ 2) IQ 2 Stilde) (hlift : ∀ z, π (Stilde z) = S z) :
    integralTopForm unitDiskOrientation (TauCeti.mpullback (𝓡∂ 2) IB S β.1) =
      pathIntegral α.1 (Stilde ∘ unitDiskBoundaryLoop) 0 (2 * Real.pi) :=
  Papers.arxiv_2303_14555.lifted_greens_theorem h.principal.contMDiff_proj α β
    (h.mextDeriv_eq_mpullback.trans (SmoothForm.coe_mpullback _ _ _)) hStilde hlift

/-- Lift independence of `∮_{∂Stilde} α` across any two `C²` lifts of the same surface `S`. -/
theorem pathIntegral_lift_eq_pathIntegral_lift (h : IsPrequantumBundle IQ IB act π α β)
    {S : Metric.closedBall (0 : ℂ) 1 → B} {Stilde₁ Stilde₂ : Metric.closedBall (0 : ℂ) 1 → Q}
    (hStilde₁ : ContMDiff (𝓡∂ 2) IQ 2 Stilde₁) (hlift₁ : ∀ z, π (Stilde₁ z) = S z)
    (hStilde₂ : ContMDiff (𝓡∂ 2) IQ 2 Stilde₂) (hlift₂ : ∀ z, π (Stilde₂ z) = S z) :
    pathIntegral α.1 (Stilde₁ ∘ unitDiskBoundaryLoop) 0 (2 * Real.pi) =
      pathIntegral α.1 (Stilde₂ ∘ unitDiskBoundaryLoop) 0 (2 * Real.pi) :=
  (h.lifted_greens_theorem hStilde₁ hlift₁).symm.trans (h.lifted_greens_theorem hStilde₂ hlift₂)

end IsPrequantumBundle
end LiftedGreensTheorem
end UnitDiskAndLiftedGreen

/-! ### 2. Trivial circle bundles, planar prequantum benchmark & polygonal shoelace formula -/

section PlanarBenchmark

attribute [local instance] Complex.finrank_real_complex_fact finrank_real_complex_fact'

/-- The trivial principal circle bundle `B × Circle` over `B`, equipped with left `Circle`-action
purely on the `Circle` factor (`u • (x, w) = (x, u * w)`). -/
@[expose] def TrivialCircleBundle (B : Type*) : Type _ := B × Circle

namespace TrivialCircleBundle

variable {EB HB B : Type*}

/-- Product topology on `TrivialCircleBundle B`. -/
instance instTopologicalSpace [TopologicalSpace B] : TopologicalSpace (TrivialCircleBundle B) :=
  inferInstanceAs (TopologicalSpace (B × Circle))
/-- Product charted-space structure on `TrivialCircleBundle B`. -/
instance instChartedSpace [TopologicalSpace HB] [TopologicalSpace B] [ChartedSpace HB B] :
    ChartedSpace (ModelProd HB (EuclideanSpace ℝ (Fin 1))) (TrivialCircleBundle B) :=
  inferInstanceAs (ChartedSpace (ModelProd HB (EuclideanSpace ℝ (Fin 1))) (B × Circle))
/-- Product `C^n` manifold structure on `TrivialCircleBundle B`. -/
instance instIsManifold [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
    {n : ℕ∞ω} [IsManifold IB n B] : IsManifold (IB.prod (𝓡 1)) n (TrivialCircleBundle B) :=
  inferInstanceAs (IsManifold (IB.prod (𝓡 1)) n (B × Circle))

/-- The fiberwise `Circle`-action `u ↦ (x, w) ↦ (x, u * w)` on `TrivialCircleBundle B`. -/
@[instance_reducible]
def circleAction (B : Type*) : MulAction Circle (TrivialCircleBundle B) where
  smul u p := (Prod.fst p, u * Prod.snd p)
  one_smul p := Prod.ext rfl (one_mul (Prod.snd p))
  mul_smul u v p := Prod.ext rfl (mul_assoc u v (Prod.snd p))

/-- Fiberwise `MulAction Circle` instance on `TrivialCircleBundle B`. -/
instance instMulActionCircle : MulAction Circle (TrivialCircleBundle B) := circleAction B

/-- Construct a point `(x, w)` of `TrivialCircleBundle B`. -/
@[expose] def mk (x : B) (w : Circle) : TrivialCircleBundle B := (x, w)
/-- Base projection `TrivialCircleBundle B → B`. -/
@[expose] def proj (p : TrivialCircleBundle B) : B := Prod.fst p
/-- Fiber projection `TrivialCircleBundle B → Circle`. -/
@[expose] def fiber (p : TrivialCircleBundle B) : Circle := Prod.snd p

@[ext] theorem ext {p q : TrivialCircleBundle B} (h₁ : p.proj = q.proj) (h₂ : p.fiber = q.fiber) :
    p = q := Prod.ext h₁ h₂
@[simp] theorem proj_mk (x : B) (w : Circle) : (mk x w).proj = x := (rfl)
@[simp] theorem fiber_mk (x : B) (w : Circle) : (mk x w).fiber = w := (rfl)
@[simp] theorem mk_proj_fiber (p : TrivialCircleBundle B) : mk p.proj p.fiber = p := (rfl)
@[simp] theorem smul_mk (u : Circle) (x : B) (w : Circle) : u • mk x w = mk x (u * w) := (rfl)
@[simp] theorem proj_smul (u : Circle) (p : TrivialCircleBundle B) : (u • p).proj = p.proj := (rfl)
@[simp] theorem fiber_smul (u : Circle) (p : TrivialCircleBundle B) :
    (u • p).fiber = u * p.fiber := (rfl)
theorem circleAction_smul_eq (u : Circle) (p : TrivialCircleBundle B) :
    (circleAction B).smul u p = u • p := (rfl)

section Smooth

variable [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]

/-- Smoothness of the base projection `TrivialCircleBundle.proj`. -/
theorem contMDiff_proj {k : ℕ∞ω} : ContMDiff (IB.prod (𝓡 1)) IB k (proj (B := B)) := contMDiff_fst
/-- Smoothness of the fiber projection `TrivialCircleBundle.fiber`. -/
theorem contMDiff_fiber {k : ℕ∞ω} : ContMDiff (IB.prod (𝓡 1)) (𝓡 1) k (fiber (B := B)) :=
  contMDiff_snd
/-- Smoothness of `x ↦ TrivialCircleBundle.mk (f x) (g x)` from smooth components `f` and `g`. -/
theorem contMDiff_mk {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    {k : ℕ∞ω} {f : X → B} {g : X → Circle} (hf : ContMDiff IX IB k f)
    (hg : ContMDiff IX (𝓡 1) k g) : ContMDiff IX (IB.prod (𝓡 1)) k (fun x ↦ mk (f x) (g x)) :=
  hf.prodMk hg

end Smooth
end TrivialCircleBundle

/-- Over every smooth manifold `(IB, B)`, `TrivialCircleBundle B → B` equipped with
`TrivialCircleBundle.circleAction B` is a smooth principal circle bundle. -/
theorem isSmoothPrincipalCircleBundle_trivialCircleBundle
    {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] :
    IsSmoothPrincipalCircleBundle (IB.prod (𝓡 1)) IB (TrivialCircleBundle.circleAction B)
      (TrivialCircleBundle.proj (B := B)) where
  contMDiff_proj := TrivialCircleBundle.contMDiff_proj
  contMDiff_smul := TrivialCircleBundle.contMDiff_mk
    (TrivialCircleBundle.contMDiff_proj.comp contMDiff_snd)
    (contMDiff_fst.mul (TrivialCircleBundle.contMDiff_fiber.comp contMDiff_snd))
  proj_smul := TrivialCircleBundle.proj_smul
  fiber_iff p q := ⟨fun hpq ↦ ⟨q.fiber * p.fiber⁻¹, TrivialCircleBundle.ext
      (by rw [TrivialCircleBundle.circleAction_smul_eq, TrivialCircleBundle.proj_smul]; exact hpq)
      (by rw [TrivialCircleBundle.circleAction_smul_eq, TrivialCircleBundle.fiber_smul,
        inv_mul_cancel_right])⟩,
    fun ⟨u, hu⟩ ↦ hu ▸ (TrivialCircleBundle.proj_smul u p).symm⟩
  smul_eq_self u p hp := mul_right_cancel <|
    (TrivialCircleBundle.fiber_smul u p ▸ congrArg TrivialCircleBundle.fiber hp).trans
      (one_mul p.fiber).symm
  exists_local_section x :=
    ⟨Set.univ, isOpen_univ, Set.mem_univ x, fun y ↦ TrivialCircleBundle.mk y 1,
      (TrivialCircleBundle.contMDiff_mk contMDiff_id contMDiff_const).contMDiffOn, fun _ _ ↦ rfl⟩
  exists_divMap U _ s hs hπs := ⟨fun q ↦ q.fiber * (s q.proj).fiber⁻¹,
    TrivialCircleBundle.contMDiff_fiber.contMDiffOn.mul
      (TrivialCircleBundle.contMDiff_fiber.comp_contMDiffOn
        (hs.comp TrivialCircleBundle.contMDiff_proj.contMDiffOn fun _ hq ↦ hq)).inv,
    fun q hq ↦ TrivialCircleBundle.ext
      (by rw [TrivialCircleBundle.circleAction_smul_eq, TrivialCircleBundle.proj_smul]
          exact hπs q.proj hq)
      (by rw [TrivialCircleBundle.circleAction_smul_eq, TrivialCircleBundle.fiber_smul,
          inv_mul_cancel_right])⟩

/-- The smooth angular `1`-form `dθ` on `Circle`, realized as a bundled `SmoothForm`. -/
def circleAngularOneForm : SmoothForm (𝓡 1) Circle ℝ 1 := circleAngularClosedForm
private theorem coe_circleAngularOneForm : circleAngularOneForm.1 = circleAngularForm :=
  coe_circleAngularClosedForm

/-- The smooth `1`-form `x dy` on `ℂ` (viewed as `(𝓘(ℝ, ℂ), ℂ)`). -/
def complexXDy : SmoothForm 𝓘(ℝ, ℂ) ℂ ℝ 1 :=
  ⟨Green.manifoldOneForm (fun _ ↦ 0) Complex.reCLM,
    (ContDiff.isSmoothForm_manifoldOneForm contDiff_const
      Complex.reCLM.contDiff).mem_smoothBundleForms⟩
private theorem coe_complexXDy : complexXDy.1 = Green.manifoldOneForm (fun _ ↦ 0) Complex.reCLM :=
  (rfl)

/-- The standard smooth area `2`-form `dx ∧ dy` on `ℂ`. -/
def complexAreaForm : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ := SmoothForm.const Complex.orientation.volumeFormL
private theorem coe_complexAreaForm : complexAreaForm.1 = Green.manifoldAreaForm := by
  ext z v; rw [complexAreaForm, SmoothForm.const_apply, Green.manifoldAreaForm_apply]

@[simp] theorem complexXDy_apply (z : ℂ) (v : Fin 1 → TangentSpace 𝓘(ℝ, ℂ) z) :
    complexXDy.1 z v = z.re * (NormedSpace.fromTangentSpace z (v 0)).im := by
  rw [coe_complexXDy, Green.manifoldOneForm_apply, Green.oneForm_apply, zero_mul, zero_add]; rfl

/-- The standard area `2`-form `dx ∧ dy` on `ℂ` is closed. -/
theorem isClosed_complexAreaForm : complexAreaForm.IsClosed :=
  SmoothForm.isClosed_of_finrank_le Complex.finrank_real_complex.le complexAreaForm

@[simp] theorem mextDeriv_complexXDy : TauCeti.mextDeriv complexXDy.1 = complexAreaForm.1 := by
  ext z v
  have hd := (differentiableAt_const (c := (0 : ℝ))).mextDeriv_manifoldOneForm_eq_smul_area
    (Complex.reCLM.differentiableAt (x := z))
  have hcurl : Green.curl (fun _ : ℂ ↦ (0 : ℝ)) Complex.reCLM z = 1 := by
    change fderiv ℝ Complex.reCLM z (1 : ℂ) - fderiv ℝ (fun _ : ℂ ↦ (0 : ℝ)) z Complex.I = 1
    rw [Complex.reCLM.fderiv, fderiv_const_apply]; simp
  rw [coe_complexXDy, hd, hcurl, one_smul, coe_complexAreaForm]

private theorem mpullback_mul_circleAngularOneForm (u : Circle) :
    SmoothForm.mpullback (fun w : Circle ↦ u * w)
      (contMDiff_const.mul contMDiff_id) circleAngularOneForm = circleAngularOneForm := by
  apply Subtype.ext; ext w v
  rw [SmoothForm.mpullback_apply, coe_circleAngularOneForm, circleAngularForm_def,
    TauCeti.mpullback_apply, TauCeti.mpullback_apply]
  have hmul_w : MDifferentiableAt (𝓡 1) (𝓡 1) (fun z : Circle ↦ u * z) w :=
    ((contMDiff_const (c := u).mul contMDiff_id).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ∞)).mdifferentiableAt one_ne_zero
  have hcoe (z : Circle) : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun y : Circle ↦ (y : ℂ)) z :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  have hcomp := mfderiv_comp w (hcoe (u * w)) hmul_w
  have hcomp₂ := mfderiv_comp w
    (ContinuousLinearMap.mul ℝ ℂ (u : ℂ)).differentiableAt.mdifferentiableAt (hcoe w)
  rw [show ((fun z : Circle ↦ (z : ℂ)) ∘ fun z : Circle ↦ u * z) =
      (ContinuousLinearMap.mul ℝ ℂ (u : ℂ)) ∘ fun z : Circle ↦ (z : ℂ) from
    funext (Circle.coe_mul u)] at hcomp
  let ξ : ℂ := NormedSpace.fromTangentSpace (𝕜 := ℝ) (w : ℂ)
    (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) w (v 0))
  have hd : NormedSpace.fromTangentSpace (𝕜 := ℝ) ((u * w : Circle) : ℂ)
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (u * w)
        (mfderiv (𝓡 1) (𝓡 1) (fun z : Circle ↦ u * z) w (v 0))) = (u : ℂ) * ξ := by
    have h1 := DFunLike.congr_fun (hcomp.symm.trans hcomp₂) (v 0)
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h1
    refine (congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((u * w : Circle) : ℂ)) h1).trans ?_
    have hmul : ((u * w : Circle) : ℂ) = (u : ℂ) * (w : ℂ) := Circle.coe_mul u w
    cases hmul; exact ContinuousLinearEquiv.apply_symm_apply _ _
  change planeAngularForm ((u * w : Circle) : ℂ) _ = planeAngularForm (w : ℂ) _
  rw [show (fun i : Fin 1 ↦ (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (u * w)
        (mfderiv (𝓡 1) (𝓡 1) (fun z : Circle ↦ u * z) w (v i)) : ℂ)) = fun _ ↦ (u : ℂ) * ξ from
      funext fun i ↦ Subsingleton.elim i 0 ▸ hd,
    show (fun i : Fin 1 ↦ (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) w (v i) : ℂ)) =
        fun _ ↦ ξ from funext fun i ↦ Subsingleton.elim i 0 ▸ rfl,
    Circle.coe_mul, planeAngularForm_apply, planeAngularForm_apply]
  have hu : (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := by
    simpa only [Complex.normSq_apply] using Circle.normSq_coe u
  simp only [Complex.mul_re, Complex.mul_im]
  linear_combination ((w : ℂ).re * ξ.im - (w : ℂ).im * ξ.re) * hu

/-- The benchmark prequantum `1`-form `α = pr₂^*(dθ) + pr₁^*(x dy)` on `TrivialCircleBundle ℂ`. -/
def planarPrequantumOneForm : SmoothForm (𝓘(ℝ, ℂ).prod (𝓡 1)) (TrivialCircleBundle ℂ) ℝ 1 :=
  SmoothForm.mpullback TrivialCircleBundle.fiber TrivialCircleBundle.contMDiff_fiber
      circleAngularOneForm +
    SmoothForm.mpullback TrivialCircleBundle.proj TrivialCircleBundle.contMDiff_proj complexXDy

theorem planarPrequantumOneForm_def :
    planarPrequantumOneForm =
      SmoothForm.mpullback TrivialCircleBundle.fiber TrivialCircleBundle.contMDiff_fiber
          circleAngularOneForm +
        SmoothForm.mpullback TrivialCircleBundle.proj TrivialCircleBundle.contMDiff_proj
          complexXDy := (rfl)

/-- `planarPrequantumOneForm` is (`c = 1`) a `Circle`-connection `1`-form on
`TrivialCircleBundle ℂ` under `TrivialCircleBundle.circleAction ℂ`. -/
theorem isCircleConnectionOneForm_planarPrequantumOneForm :
    IsCircleConnectionOneForm (𝓘(ℝ, ℂ).prod (𝓡 1))
      (isSmoothPrincipalCircleBundle_trivialCircleBundle (B := ℂ) 𝓘(ℝ, ℂ)).contMDiff_smul
      planarPrequantumOneForm where
  mpullback_smul u := by
    rw [planarPrequantumOneForm_def, map_add, SmoothForm.mpullback_mpullback,
      SmoothForm.mpullback_mpullback]
    have h₁ := SmoothForm.mpullback_mpullback
      (I := 𝓘(ℝ, ℂ).prod (𝓡 1)) (I' := 𝓡 1) (I'' := 𝓡 1)
      (M := TrivialCircleBundle ℂ) (M' := Circle) (M'' := Circle)
      (TrivialCircleBundle.fiber (B := ℂ)) (fun w : Circle ↦ u * w)
      TrivialCircleBundle.contMDiff_fiber (contMDiff_const.mul contMDiff_id) circleAngularOneForm
    rw [mpullback_mul_circleAngularOneForm u] at h₁
    exact congrArg (· + _) h₁.symm
  apply_circleFundamentalField q := by
    let act := TrivialCircleBundle.circleAction ℂ
    let I := (𝓘(ℝ, ℂ).prod (𝓡 1))
    change planarPrequantumOneForm.1 q ![circleFundamentalField I act q] = 1
    rw [planarPrequantumOneForm_def, SmoothForm.add_toRoughForm, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, SmoothForm.mpullback_apply, SmoothForm.mpullback_apply]
    have horb := ((contMDiff_circleExp_smul
      (isSmoothPrincipalCircleBundle_trivialCircleBundle (B := ℂ) 𝓘(ℝ, ℂ)).contMDiff_smul q).of_le
      (by simp)).mdifferentiableAt one_ne_zero (x := 0)
    have hq0 : act.smul (Circle.exp 0) q = q := by rw [Circle.exp_zero]; exact act.one_smul q
    have hcast_proj {p₁ p₂ : TrivialCircleBundle ℂ} (hp : p₁ = p₂) (v : TangentSpace I p₁)
        (w : TangentSpace I p₂) (hvw : (v : ℂ × EuclideanSpace ℝ (Fin 1)) = w) :
        (mfderiv I 𝓘(ℝ, ℂ) TrivialCircleBundle.proj p₁ v : ℂ) =
          mfderiv I 𝓘(ℝ, ℂ) TrivialCircleBundle.proj p₂ w := by subst hp; subst hvw; rfl
    have hcast_fib {p₁ p₂ : TrivialCircleBundle ℂ} (hp : p₁ = p₂) (v : TangentSpace I p₁)
        (w : TangentSpace I p₂) (hvw : (v : ℂ × EuclideanSpace ℝ (Fin 1)) = w) :
        (mfderiv I (𝓡 1) TrivialCircleBundle.fiber p₁ v : EuclideanSpace ℝ (Fin 1)) =
          mfderiv I (𝓡 1) TrivialCircleBundle.fiber p₂ w := by subst hp; subst hvw; rfl
    have hproj : mfderiv I 𝓘(ℝ, ℂ) TrivialCircleBundle.proj q (circleFundamentalField I act q) =
        0 := by
      have hv := Manifold.curveVelocityWithin_map (s := Set.univ)
        ((TrivialCircleBundle.contMDiff_proj (IB := 𝓘(ℝ, ℂ)) (k := 1)).mdifferentiableAt
          one_ne_zero) uniqueDiffWithinAt_univ horb.mdifferentiableWithinAt
      rw [Manifold.curveVelocityWithin_univ, Manifold.curveVelocityWithin_univ,
        show TrivialCircleBundle.proj ∘ (fun θ : ℝ ↦ act.smul (Circle.exp θ) q) =
          fun _ ↦ q.proj from funext fun θ ↦ TrivialCircleBundle.proj_smul (Circle.exp θ) q,
        Manifold.curveVelocity_const] at hv
      exact (hcast_proj hq0.symm _ _ (circleFundamentalField_def I act q)).trans hv.symm
    have hfib : circleAngularOneForm.1 q.fiber
        (fun i : Fin 1 ↦ mfderiv I (𝓡 1) TrivialCircleBundle.fiber q
          (![circleFundamentalField I act q] i)) = 1 := by
      obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective q.fiber
      have hv := Manifold.curveVelocityWithin_map (s := Set.univ)
        ((TrivialCircleBundle.contMDiff_fiber (IB := 𝓘(ℝ, ℂ)) (k := 1)).mdifferentiableAt
          one_ne_zero) uniqueDiffWithinAt_univ horb.mdifferentiableWithinAt
      rw [Manifold.curveVelocityWithin_univ, Manifold.curveVelocityWithin_univ,
        show TrivialCircleBundle.fiber ∘ (fun θ : ℝ ↦ act.smul (Circle.exp θ) q) =
          fun θ ↦ Circle.exp θ * q.fiber from
          funext fun θ ↦ TrivialCircleBundle.fiber_smul (Circle.exp θ) q] at hv
      have hvel : Manifold.curveVelocity (𝓡 1) (fun θ : ℝ ↦ Circle.exp θ * q.fiber) 0 =
          Manifold.curveVelocity (𝓡 1) Circle.exp θ₀ := by
        rw [show (fun θ : ℝ ↦ Circle.exp θ * q.fiber) = Circle.exp ∘ fun θ ↦ θ + θ₀ from
          funext fun θ ↦ by rw [← hθ₀, Function.comp_apply, Circle.exp_add]]
        have hc := Manifold.curveVelocity_comp ((hasDerivAt_id' (0 : ℝ)).add_const θ₀)
          ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero (x := 0 + θ₀))
        rw [one_smul] at hc
        generalize h0t : (0 : ℝ) + θ₀ = t' at hc; rw [zero_add] at h0t; subst h0t; exact hc
      have harg : (fun i : Fin 1 ↦ mfderiv I (𝓡 1) TrivialCircleBundle.fiber q
          (![circleFundamentalField I act q] i)) =
          fun _ ↦ Manifold.curveVelocity (𝓡 1) Circle.exp θ₀ := funext fun i ↦ by
        rw [Subsingleton.elim i 0, Matrix.cons_val_zero, ← hvel]
        exact (hcast_fib hq0.symm _ _ (circleFundamentalField_def I act q)).trans hv.symm
      rw [coe_circleAngularOneForm, harg]
      have key (w₁ w₂ : Circle) (hw : w₁ = w₂) (v : EuclideanSpace ℝ (Fin 1)) :
          circleAngularForm w₁ (fun _ ↦ v) = circleAngularForm w₂ (fun _ ↦ v) := by subst hw; rfl
      exact (key _ _ hθ₀.symm _).trans (circleAngularForm_apply_curveVelocity_circleExp θ₀)
    have hzero : complexXDy.1 q.proj
        (fun i : Fin 1 ↦ mfderiv I 𝓘(ℝ, ℂ) TrivialCircleBundle.proj q
          (![circleFundamentalField I act q] i)) = 0 := by
      rw [show (fun i : Fin 1 ↦ mfderiv I 𝓘(ℝ, ℂ) TrivialCircleBundle.proj q
            (![circleFundamentalField I act q] i)) = 0 from
          funext fun i ↦ by rw [Subsingleton.elim i 0, Matrix.cons_val_zero, hproj]; rfl,
        (complexXDy.1 q.proj).map_zero]
    rw [hfib, hzero, add_zero]

/-- **Non-vacuous prequantum bundle witness**: `TrivialCircleBundle ℂ → ℂ` with explicit action
`TrivialCircleBundle.circleAction ℂ`, `planarPrequantumOneForm`, and `complexAreaForm` satisfies
`IsPrequantumBundle`. -/
theorem isPrequantumBundle_planar :
    IsPrequantumBundle (𝓘(ℝ, ℂ).prod (𝓡 1)) 𝓘(ℝ, ℂ) (TrivialCircleBundle.circleAction ℂ)
      TrivialCircleBundle.proj planarPrequantumOneForm complexAreaForm where
  isClosed_base := isClosed_complexAreaForm
  principal := isSmoothPrincipalCircleBundle_trivialCircleBundle 𝓘(ℝ, ℂ)
  exists_connection_smul := ⟨1, by simpa only [one_smul] using
    isCircleConnectionOneForm_planarPrequantumOneForm⟩
  mextDeriv_eq_mpullback := by
    rw [← mextDerivₗ_apply (𝓘(ℝ, ℂ).prod (𝓡 1)) 1 planarPrequantumOneForm]
    have hdθ : mextDerivₗ (𝓡 1) 1 circleAngularOneForm = 0 :=
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp
        (SmoothForm.isClosed_of_finrank_le (by simp) circleAngularOneForm)
    have hdxdy : mextDerivₗ 𝓘(ℝ, ℂ) 1 complexXDy = complexAreaForm :=
      Subtype.ext (by rw [mextDerivₗ_apply]; exact mextDeriv_complexXDy)
    exact congrArg Subtype.val (by
      rw [planarPrequantumOneForm_def, map_add, SmoothForm.mextDerivₗ_mpullback,
        SmoothForm.mextDerivₗ_mpullback, hdθ, map_zero, zero_add, hdxdy])

/-- Smooth non-constant lift `z ↦ ((z : ℂ), exp(i Re z))` of `D² ↪ ℂ` to `TrivialCircleBundle ℂ`. -/
def planarUnitDiskLift (z : Metric.closedBall (0 : ℂ) 1) : TrivialCircleBundle ℂ :=
  TrivialCircleBundle.mk (z : ℂ) (Circle.exp (z : ℂ).re)
@[simp] theorem proj_planarUnitDiskLift (z : Metric.closedBall (0 : ℂ) 1) :
    (planarUnitDiskLift z).proj = (z : ℂ) := (rfl)
@[simp] theorem fiber_planarUnitDiskLift (z : Metric.closedBall (0 : ℂ) 1) :
    (planarUnitDiskLift z).fiber = Circle.exp (z : ℂ).re := (rfl)

/-- Smoothness of the benchmark lift `planarUnitDiskLift`. -/
theorem contMDiff_planarUnitDiskLift {k : ℕ∞ω} :
    ContMDiff (𝓡∂ 2) (𝓘(ℝ, ℂ).prod (𝓡 1)) k planarUnitDiskLift :=
  TrivialCircleBundle.contMDiff_mk (contMDiff_subtypeVal_closedBall (n := 2))
    (contMDiff_circleExp.comp
      (Complex.reCLM.contDiff.contMDiff.comp (contMDiff_subtypeVal_closedBall (n := 2))))

/-- On the oriented unit disk `Metric.closedBall (0 : ℂ) 1`, `dx ∧ dy` integrates to `+π`. -/
theorem integralTopForm_unitDisk_complexAreaForm :
    integralTopForm unitDiskOrientation
      (TauCeti.mpullback (𝓡∂ 2) 𝓘(ℝ, ℂ) Subtype.val complexAreaForm.1) = Real.pi := by
  have _ : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  obtain ⟨l, hl⟩ := unitDiskOrientation.exists_lift
  have hw : complexAreaForm.1 = fun z : ℂ ↦ (1 : ℝ) • Green.manifoldAreaForm z := by
    rw [coe_complexAreaForm]; funext z; rw [one_smul]
  have hi : IntegrableTopForm (TauCeti.mpullback (𝓡∂ 2) 𝓘(ℝ, ℂ) Subtype.val
      (fun z : ℂ ↦ (1 : ℝ) • Green.manifoldAreaForm z)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.integrableTopForm_mpullback_areaForm
      (contMDiff_subtypeVal_closedBall (n := 2) (k := 1)) continuous_const
  have himg := Green.integralTopForm_mpullback_area_eq_integral_image l
    ((contMDiff_subtypeVal_closedBall (n := 2) (k := 1)).mdifferentiable one_ne_zero)
    Subtype.val_injective (fun x ↦ subtypeValClosedBallTangentEquiv (n := 2) x)
    (fun x ↦ subtypeValClosedBallTangentEquiv_toContinuousLinearMap (n := 2) x)
    (fun x ↦ by rw [hl]; exact map_orientationAt_unitDiskOrientation x) (fun _ ↦ (1 : ℝ)) hi
  rw [hw, ← hl, himg.2, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    Complex.volume_closedBall]
  simp

/-- Applying `IsPrequantumBundle.lifted_greens_theorem` to `isPrequantumBundle_planar` and
`planarUnitDiskLift` yields `+π` around `unitDiskBoundaryLoop`. -/
theorem pathIntegral_planarPrequantumOneForm_unitDisk :
    pathIntegral planarPrequantumOneForm.1 (planarUnitDiskLift ∘ unitDiskBoundaryLoop)
      0 (2 * Real.pi) = Real.pi := by
  rw [← isPrequantumBundle_planar.lifted_greens_theorem
    (contMDiff_planarUnitDiskLift (k := 2)) proj_planarUnitDiskLift]
  exact integralTopForm_unitDisk_complexAreaForm

/-- Along the straight-line segment `s ↦ (1 - s) • z₀ + s • z₁` (`s ∈ [0, 1]`) in `ℂ`, the
`1`-form `complexXDy = x dy` integrates to `(z₀.re + z₁.re) * (z₁.im - z₀.im) / 2`. -/
theorem pathIntegral_complexXDy_segment (z₀ z₁ : ℂ) :
    pathIntegral complexXDy.1 (fun s : ℝ ↦ (1 - s) • z₀ + s • z₁) 0 1 =
      (z₀.re + z₁.re) * (z₁.im - z₀.im) / 2 := by
  let γ : ℝ → ℂ := fun s ↦ (1 - s) • z₀ + s • z₁
  have hderiv (s : ℝ) : HasDerivAt γ (z₁ - z₀) s := by
    have h₀ : HasDerivAt (fun t : ℝ ↦ (1 - t) • z₀) ((0 - 1 : ℝ) • z₀) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).smul_const z₀
    have h₁ : HasDerivAt (fun t : ℝ ↦ t • z₁) ((1 : ℝ) • z₁) s :=
      (hasDerivAt_id' s).smul_const z₁
    simpa only [zero_sub, neg_one_smul, one_smul, neg_add_eq_sub] using h₀.fun_add h₁
  have hcongr (s : ℝ) : (complexXDy.1 (γ s) (fun _ ↦ Manifold.curveVelocity 𝓘(ℝ, ℂ) γ s) : ℝ) =
      ((1 - s) * z₀.re + s * z₁.re) * (z₁.im - z₀.im) := by
    rw [complexXDy_apply, NormedSpace.fromTangentSpace_apply, Manifold.curveVelocity_eq_deriv,
      (hderiv s).deriv]; simp [γ]
  rw [pathIntegral_def, intervalIntegral.integral_congr fun s _ ↦ hcongr s]
  let F : ℝ → ℝ := fun s ↦ ((s - s ^ 2 / 2) * z₀.re + s ^ 2 / 2 * z₁.re) * (z₁.im - z₀.im)
  have hF (s : ℝ) : HasDerivAt F (((1 - s) * z₀.re + s * z₁.re) * (z₁.im - z₀.im)) s := by
    have hs2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s := by
      convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
    exact (((hasDerivAt_id s).sub hs2 |>.mul_const z₀.re).add
      (hs2.mul_const z₁.re)).mul_const (z₁.im - z₀.im)
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ ((1 - s) * z₀.re + s * z₁.re) * (z₁.im - z₀.im)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s) hint]
  dsimp only [F]; ring

/-- **Planar polygonal shoelace line-integral identity**: summing `pathIntegral complexXDy.1`
around the straight-line edges `z i → z (finRotate n i)` of an `n`-gon `z : Fin n → ℂ` yields
`∑ i : Fin n, ((z i).re * (z (finRotate n i)).im - (z (finRotate n i)).re * (z i).im) / 2`. -/
theorem sum_pathIntegral_complexXDy_segment {n : ℕ} (z : Fin n → ℂ) :
    (∑ i : Fin n, pathIntegral complexXDy.1
        (fun s : ℝ ↦ (1 - s) • z i + s • z (finRotate n i)) 0 1) =
      ∑ i : Fin n,
        ((z i).re * (z (finRotate n i)).im - (z (finRotate n i)).re * (z i).im) / 2 := by
  have hterm (i : Fin n) :
      pathIntegral complexXDy.1 (fun s : ℝ ↦ (1 - s) • z i + s • z (finRotate n i)) 0 1 =
        ((z i).re * (z (finRotate n i)).im - (z (finRotate n i)).re * (z i).im) / 2 +
          ((z (finRotate n i)).re * (z (finRotate n i)).im / 2 - (z i).re * (z i).im / 2) := by
    rw [pathIntegral_complexXDy_segment]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp (finRotate n) (fun j : Fin n ↦ (z j).re * (z j).im / 2), sub_self, add_zero]

/-- On the counterclockwise unit square `(0, 1, 1 + i, i)` in `ℂ`, the cyclic `complexXDy` edge-sum
equals `+1`, whereas the sign-flipped sum `∑_i (x_{i+1} y_i - x_i y_{i+1}) / 2` equals `-1`. -/
theorem sum_pathIntegral_complexXDy_unitSquare :
    let z : Fin 4 → ℂ := ![0, 1, 1 + Complex.I, Complex.I]
    (∑ i : Fin 4, pathIntegral complexXDy.1
        (fun s : ℝ ↦ (1 - s) • z i + s • z (finRotate 4 i)) 0 1) = 1 ∧
      (∑ i : Fin 4,
        ((z (finRotate 4 i)).re * (z i).im - (z i).re * (z (finRotate 4 i)).im) / 2) = -1 := by
  intro z
  rw [sum_pathIntegral_complexXDy_segment]
  have h0 : finRotate 4 0 = 1 := rfl
  have h1 : finRotate 4 1 = 2 := rfl
  have h2 : finRotate 4 2 = 3 := rfl
  have h3 : finRotate 4 3 = 0 := rfl
  constructor <;>
    · simp only [Fin.sum_univ_four, h0, h1, h2, h3, z, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
        Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
      norm_num

end PlanarBenchmark

end Papers.arxiv_2303_14555
