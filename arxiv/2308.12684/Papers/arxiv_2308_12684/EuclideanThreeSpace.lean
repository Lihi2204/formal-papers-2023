module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Raffaelli, "Total torsion of
   three-dimensional lines of curvature", arXiv:2308.12684, https://arxiv.org/abs/2308.12684,
   DOI: https://doi.org/10.1007/s10711-023-00833-8. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import Papers.arxiv_2308_12684.ThreeDimCurves
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.CrossProduct
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.ModelSpace

/-!
# Euclidean Three-Space Bridge and Theorem 1.2 (Qin–Li)

This module bridges the intrinsic Riemannian moving-frame apparatus of
`arXiv:2308.12684` to classical extrinsic Frenet–Serret geometry in Euclidean three-space
$\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`), and proves Theorem 1.2 (`\label{surfaceTHM}`, Qin–Li
2002) with a genuine globally oriented surface (`OrientedHypersurface`) in the converse:

1. **Flat model-space covariant derivative and extrinsic–intrinsic Frenet bridge**:
   - `tangentSpaceCastModel_curveVelocity_model_space`,
     `tangentSpaceCastModel_alongCurve_model_space`: on any finite-dimensional real inner product
     space $F$, velocity and the Levi–Civita covariant derivative along a curve $\gamma$ reduce
     under `tangentSpaceCastModel` to ordinary differentiation `deriv`.
   - `isUnitSpeedCurve_euclidean3`, `hasNonvanishingCurvature_euclidean3`,
     `ambientCurvature_eq_frenetCurvature`, `frenetPrincipalNormal_eq_principalNormal`,
     `negBinormalSection`, `isFrenetCurveWith_negBinormalSection`,
     `isThreeDimensionalCurveWith_negBinormalSection`, `frenetCurveTorsion_negBinormalSection`,
     `isPeriodicAlong_negBinormalSection`: exact sign-matched identification of the intrinsic
     Riemannian curvature, principal normal, and first torsion with
     `InnerProductGeometry.frenetCurvature`, `InnerProductGeometry.principalNormal`, and
     `InnerProductGeometry.frenetTorsion` via the negative binormal witness $-B$.
2. **Theorem 1.2 (`\label{surfaceTHM}`, Qin–Li 2002)**:
   - `totalFrenetTorsion_eq_two_mul_int_mul_pi_of_lineOfCurvature_euclidean3`,
     `totalFrenetTorsion_eq_two_mul_int_mul_pi_of_orientedSurface_euclidean3`: a closed unit-speed
     line of curvature with nonvanishing curvature on an oriented surface in $\mathbb{R}^3$ has
     total Frenet torsion in $2\pi\mathbb{Z}$.
   - `totalFrenetTorsion_eq_zero_of_convex_orientedSurface_euclidean3`: if the oriented surface is
     convex, the total Frenet torsion vanishes.
   - `exists_oriented_surface_lineOfCurvature_euclidean3`: conversely, if the total Frenet torsion
     lies in $2\pi\mathbb{Z}$, there exists an orientable open neighborhood $\Omega$ in the trivial
     mapping torus `SmoothMappingTorus id` and a genuine globally oriented surface
     `OrientedHypersurface (tubeModel 1) Ω 𝓘(ℝ, ℝ³) ℝ³` (whose global smooth unit normal is built
     from the normalized $\mathbb{R}^3$ cross product of the pushed-forward tube coordinate frame)
     in which $\gamma$ appears as a closed line of curvature.

## Main declarations

* `tangentSpaceCastModel_curveVelocity_model_space`,
  `tangentSpaceCastModel_alongCurve_model_space`: velocity and Levi–Civita `alongCurve` on a real
  inner product space equal ordinary `deriv`.
* `negBinormalSection`, `ambientCurvature_eq_frenetCurvature`,
  `frenetPrincipalNormal_eq_principalNormal`, `isFrenetCurveWith_negBinormalSection`,
  `isThreeDimensionalCurveWith_negBinormalSection`, `frenetCurveTorsion_negBinormalSection`,
  `isPeriodicAlong_negBinormalSection`: extrinsic–intrinsic Frenet–Serret bridge on $\mathbb{R}^3$.
* `totalFrenetTorsion_eq_two_mul_int_mul_pi_of_lineOfCurvature_euclidean3`,
  `totalFrenetTorsion_eq_two_mul_int_mul_pi_of_orientedSurface_euclidean3`,
  `totalFrenetTorsion_eq_zero_of_convex_orientedSurface_euclidean3`,
  `exists_oriented_surface_lineOfCurvature_euclidean3`: Theorem 1.2.

## Source correspondence

* `\label{surfaceTHM}` (`arXiv:2308.12684`, Section 1, Theorem 1.2):
  `totalFrenetTorsion_eq_two_mul_int_mul_pi_of_lineOfCurvature_euclidean3`,
  `totalFrenetTorsion_eq_two_mul_int_mul_pi_of_orientedSurface_euclidean3`,
  `totalFrenetTorsion_eq_zero_of_convex_orientedSurface_euclidean3`,
  `exists_oriented_surface_lineOfCurvature_euclidean3`.
-/

public section

open Bundle CovariantDerivative Filter Function Metric Module Set TauCeti TauCeti.Manifold WithLp
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2308_12684

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

/-! ### 1. Model-space Levi–Civita derivative and extrinsic–intrinsic Frenet bridge -/

section ModelSpaceAlongCurve

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- On a real inner product space `F`, `tangentSpaceCastModel` preserves inner products. -/
private lemma inner_tangentSpaceCastModel_model {x : F} (u v : TangentSpace 𝓘(ℝ, F) x) :
    ⟪u, v⟫_ℝ = ⟪tangentSpaceCastModel 𝓘(ℝ, F) x u, tangentSpaceCastModel 𝓘(ℝ, F) x v⟫_ℝ :=
  TauCeti.Manifold.inner_tangentSpace_vectorSpace u v

/-- On a real inner product space `F`, `tangentSpaceCastModel` preserves norms. -/
private lemma norm_tangentSpaceCastModel_model {x : F} (u : TangentSpace 𝓘(ℝ, F) x) :
    ‖u‖ = ‖tangentSpaceCastModel 𝓘(ℝ, F) x u‖ :=
  norm_tangentSpace_vectorSpace

/-- Smoothness of a tangent-bundle map `x ↦ ⟨f x, g x⟩` into the tangent bundle of a model
normed space `F`. -/
private lemma contMDiff_mk_model_space
    {ES HS S : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES]
    [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS}
    [TopologicalSpace S] [ChartedSpace HS S]
    {f g : S → F} (hf : ContMDiff IS 𝓘(ℝ, F) ∞ f) (hg : ContMDiff IS 𝓘(ℝ, F) ∞ g) :
    ContMDiff IS 𝓘(ℝ, F).tangent ∞
      (fun x ↦ TotalSpace.mk' F (f x) ((tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (g x))) := by
  have hfun : (fun x ↦ TotalSpace.mk' F (f x)
      ((tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (g x))) =
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).symm ∘ fun x ↦ (f x, g x) := by
    funext x
    rfl
  rw [hfun]
  exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, F))).comp (hf.prodMk_space hg)

/-- On a real inner product space `F`, the velocity `curveVelocity 𝓘(ℝ, F) γ t` reads as the
ordinary derivative `deriv γ t` under `tangentSpaceCastModel`. -/
theorem tangentSpaceCastModel_curveVelocity_model_space (γ : ℝ → F) (t : ℝ) :
    tangentSpaceCastModel 𝓘(ℝ, F) (γ t) (curveVelocity 𝓘(ℝ, F) γ t) = deriv γ t := by
  rw [curveVelocity_eq_deriv]
  rfl

/-- On a finite-dimensional real inner product space `F` with its flat Euclidean metric, the
Levi–Civita covariant derivative along any curve `γ` reduces under `tangentSpaceCastModel` to
ordinary differentiation `deriv`. -/
theorem tangentSpaceCastModel_alongCurve_model_space [FiniteDimensional ℝ F]
    (γ : ℝ → F) (V : ∀ t : ℝ, TangentSpace 𝓘(ℝ, F) (γ t)) (t : ℝ) :
    tangentSpaceCastModel 𝓘(ℝ, F) (γ t)
        (alongCurve (leviCivitaConnection 𝓘(ℝ, F) F) γ V t) =
      deriv (fun s ↦ tangentSpaceCastModel 𝓘(ℝ, F) (γ s) (V s)) t := by
  rw [alongCurve_apply, alongCurveInChartWithin_apply,
    TauCeti.Manifold.christoffelMap_leviCivita_model_space (γ t)]
  simp only [zero_apply, add_zero, derivWithin_univ]
  have hsymm : tangentSpaceCastModel 𝓘(ℝ, F) (γ t)
      ((trivializationAt F (TangentSpace 𝓘(ℝ, F)) (γ t)).symmL ℝ (γ t)
        (deriv (sectionCoord ℝ (F := F) γ V (γ t)) t)) =
      deriv (sectionCoord ℝ (F := F) γ V (γ t)) t := by
    rw [TangentBundle.symmL_model_space]
    rfl
  rw [hsymm]
  congr 1
  funext s
  rw [sectionCoord_apply]
  rw [TangentBundle.continuousLinearMapAt_model_space]
  rfl

end ModelSpaceAlongCurve

section FrenetBridge

/-- Smoothness of the `ℝ³` cross product of two smooth maps `M → ℝ³`. -/
private lemma contDiffAt_cross3 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : G → ℝ³} {x : G} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y ↦ toLp 2 (ofLp (f y) ⨯₃ ofLp (g y))) x := by
  let toPi := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
  have hfi (i : Fin 3) : ContDiffAt ℝ ∞ (fun y ↦ (f y).ofLp i) x :=
    (contDiffAt_pi.mp (toPi.contDiff.contDiffAt.comp x hf)) i
  have hgi (i : Fin 3) : ContDiffAt ℝ ∞ (fun y ↦ (g y).ofLp i) x :=
    (contDiffAt_pi.mp (toPi.contDiff.contDiffAt.comp x hg)) i
  have hpi : ContDiffAt ℝ ∞ (fun y ↦ ofLp (f y) ⨯₃ ofLp (g y)) x := by
    rw [contDiffAt_pi]
    intro i
    fin_cases i
    · simpa [cross_apply] using ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
    · simpa [cross_apply] using ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
    · simpa [cross_apply] using ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))
  exact toPi.symm.contDiff.contDiffAt.comp x hpi

/-- Smoothness of normalizing a smooth nonvanishing `ℝ³`-valued map. -/
private lemma contDiffAt_normalize3 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {w : G → ℝ³} {x : G} (hw : ContDiffAt ℝ ∞ w x) (hw0 : w x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y ↦ ‖w y‖⁻¹ • w y) x := by
  have hnorm_sq : ContDiffAt ℝ ∞ (fun y ↦ ⟪w y, w y⟫_ℝ) x := hw.inner ℝ hw
  have hpos : ⟪w x, w x⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hw0)
  have hnorm : ContDiffAt ℝ ∞ (fun y ↦ ‖w y‖) x := by
    have heq : (fun y ↦ ‖w y‖) = fun y ↦ Real.sqrt ⟪w y, w y⟫_ℝ := funext fun y ↦ by
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [heq]
    exact hnorm_sq.sqrt hpos
  exact (hnorm.inv (norm_ne_zero_iff.mpr hw0)).smul hw

private lemma deriv_ne_zero_of_unitSpeed {γ : ℝ → ℝ³} (hspeed : ∀ t, ‖deriv γ t‖ = 1) (t : ℝ) :
    deriv γ t ≠ 0 := fun h0 ↦ by
  have h1 := hspeed t
  rw [h0, norm_zero] at h1
  norm_num at h1

private lemma curveNormalAccel_eq_deriv_deriv {γ : ℝ → ℝ³} (hγ : ContDiff ℝ ∞ γ)
    (hspeed : ∀ t, ‖deriv γ t‖ = 1) (t : ℝ) :
    InnerProductGeometry.curveNormalAccel γ t = deriv (deriv γ) t :=
  InnerProductGeometry.curveNormalAccel_of_unitSpeed (hγ.of_le (by simp)).contDiffAt
    (Filter.Eventually.of_forall hspeed)

/-- Every smooth unit-speed curve in `ℝ³` satisfies `IsUnitSpeedCurve I3 γ`. -/
theorem isUnitSpeedCurve_euclidean3 {γ : ℝ → ℝ³} (hγ : ContDiff ℝ ∞ γ)
    (hspeed : ∀ t, ‖deriv γ t‖ = 1) :
    IsUnitSpeedCurve I3 γ :=
  (isUnitSpeedCurve_def γ).mpr ⟨hγ.contMDiff, fun t ↦ by
    rw [norm_tangentSpaceCastModel_model, tangentSpaceCastModel_curveVelocity_model_space,
      hspeed t]⟩

/-- For a smooth unit-speed curve in `ℝ³`, the intrinsic ambient curvature coincides with
`InnerProductGeometry.frenetCurvature`. -/
theorem ambientCurvature_eq_frenetCurvature {γ : ℝ → ℝ³} (hγ : ContDiff ℝ ∞ γ)
    (hspeed : ∀ t, ‖deriv γ t‖ = 1) (t : ℝ) :
    ambientCurvature I3 γ t = InnerProductGeometry.frenetCurvature γ t := by
  rw [ambientCurvature_def, norm_tangentSpaceCastModel_model,
    tangentSpaceCastModel_alongCurve_model_space]
  have hvel : (fun s ↦ tangentSpaceCastModel I3 (γ s) (curveVelocity I3 γ s)) = deriv γ :=
    funext fun s ↦ tangentSpaceCastModel_curveVelocity_model_space γ s
  rw [hvel, InnerProductGeometry.frenetCurvature_of_unitSpeed (hγ.of_le (by simp)).contDiffAt
    (Filter.Eventually.of_forall hspeed)]

/-- Every smooth unit-speed curve in `ℝ³` with `γ''(t) ≠ 0` satisfies
`HasNonvanishingCurvature I3 γ`. -/
theorem hasNonvanishingCurvature_euclidean3 {γ : ℝ → ℝ³} (hγ : ContDiff ℝ ∞ γ)
    (hspeed : ∀ t, ‖deriv γ t‖ = 1) (hacc : ∀ t, deriv (deriv γ) t ≠ 0) :
    HasNonvanishingCurvature I3 γ :=
  (hasNonvanishingCurvature_def γ).mpr
    ⟨isUnitSpeedCurve_euclidean3 hγ hspeed, fun t ↦ by
      rw [ambientCurvature_eq_frenetCurvature hγ hspeed t,
        InnerProductGeometry.frenetCurvature_of_unitSpeed (hγ.of_le (by simp)).contDiffAt
          (Filter.Eventually.of_forall hspeed)]
      exact norm_ne_zero_iff.mpr (hacc t)⟩

/-- Under `tangentSpaceCastModel`, the intrinsic principal normal `frenetPrincipalNormal I3 γ t`
equals the extrinsic `InnerProductGeometry.principalNormal γ t`. -/
theorem frenetPrincipalNormal_eq_principalNormal {γ : ℝ → ℝ³} (hγ : ContDiff ℝ ∞ γ)
    (hspeed : ∀ t, ‖deriv γ t‖ = 1) (t : ℝ) :
    tangentSpaceCastModel I3 (γ t) (frenetPrincipalNormal I3 γ t) =
      InnerProductGeometry.principalNormal γ t := by
  have hvel : (fun s ↦ tangentSpaceCastModel I3 (γ s) (curveVelocity I3 γ s)) = deriv γ :=
    funext fun s ↦ tangentSpaceCastModel_curveVelocity_model_space γ s
  rw [frenetPrincipalNormal_def, map_smul, tangentSpaceCastModel_alongCurve_model_space, hvel,
    ambientCurvature_eq_frenetCurvature hγ hspeed t,
    InnerProductGeometry.frenetCurvature_of_unitSpeed (hγ.of_le (by simp)).contDiffAt
      (Filter.Eventually.of_forall hspeed),
    InnerProductGeometry.principalNormal_def, curveNormalAccel_eq_deriv_deriv hγ hspeed t]

/-- The intrinsic Frenet torsion witness section $-B_\gamma$ along a curve $\gamma$ in
$\mathbb{R}^3$. Using $-B_\gamma$ matches the sign convention $T_g(P) = -\pi_{\mathcal{H}}(D_t P)$
of `DarbouxCurvatures` with the extrinsic Frenet equation $P' = -\kappa T + \tau B$. -/
def negBinormalSection (γ : ℝ → ℝ³) (t : ℝ) : TangentSpace I3 (γ t) :=
  (tangentSpaceCastModel I3 (γ t)).symm (-InnerProductGeometry.curveBinormal γ t)

theorem negBinormalSection_def (γ : ℝ → ℝ³) (t : ℝ) :
    negBinormalSection γ t =
      (tangentSpaceCastModel I3 (γ t)).symm (-InnerProductGeometry.curveBinormal γ t) := by
  rfl

@[simp]
theorem tangentSpaceCastModel_negBinormalSection (γ : ℝ → ℝ³) (t : ℝ) :
    tangentSpaceCastModel I3 (γ t) (negBinormalSection γ t) =
      -InnerProductGeometry.curveBinormal γ t := by
  simp [negBinormalSection_def]

/-- Smoothness of `negBinormalSection γ` along a smooth unit-speed curve with `γ'' ≠ 0`. -/
private lemma isSmoothSectionAlong_negBinormalSection {γ : ℝ → ℝ³} (hγ : ContDiff ℝ ∞ γ)
    (hspeed : ∀ t, ‖deriv γ t‖ = 1) (hacc : ∀ t, deriv (deriv γ) t ≠ 0) :
    IsSmoothSectionAlong I3 γ (negBinormalSection γ) := by
  have hd1 : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.mp hγ).2
  have hd2 : ContDiff ℝ ∞ (deriv (deriv γ)) := (contDiff_infty_iff_deriv.mp hd1).2
  have hB : ContDiff ℝ ∞ (InnerProductGeometry.curveBinormal γ) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    have hreg := deriv_ne_zero_of_unitSpeed hspeed t
    have hna : InnerProductGeometry.curveNormalAccel γ t ≠ 0 := by
      rw [curveNormalAccel_eq_deriv_deriv hγ hspeed t]; exact hacc t
    have hw0 : toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv γ) t)) ≠ 0 :=
      (InnerProductGeometry.curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hna
    have hnorm := contDiffAt_normalize3
      (contDiffAt_cross3 (hd1.contDiffAt (x := t)) (hd2.contDiffAt (x := t))) hw0
    exact hnorm.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦
        InnerProductGeometry.curveBinormal_eq_crossProduct_deriv γ s)
  rw [isSmoothSectionAlong_def]
  exact contMDiff_mk_model_space hγ.contMDiff hB.neg.contMDiff

/-- Computing the intrinsic torsion vector $T_g(P) = \tau_\gamma (-B_\gamma)$ in $\mathbb{R}^3$. -/
private lemma torsionVec_eq_frenetTorsion_smul_negBinormal {γ : ℝ → ℝ³} (hγ : ContDiff ℝ ∞ γ)
    (hspeed : ∀ t, ‖deriv γ t‖ = 1) (hacc : ∀ t, deriv (deriv γ) t ≠ 0) (t : ℝ) :
    geodesicTorsionVec I3 γ (frenetPrincipalNormal I3 γ) t =
      InnerProductGeometry.frenetTorsion γ t • negBinormalSection γ t := by
  have hnc := hasNonvanishingCurvature_euclidean3 hγ hspeed hacc
  have hreg := deriv_ne_zero_of_unitSpeed hspeed t
  have hna : InnerProductGeometry.curveNormalAccel γ t ≠ 0 := by
    rw [curveNormalAccel_eq_deriv_deriv hγ hspeed t]; exact hacc t
  have hfs := (InnerProductGeometry.frenet_serret_equations
    (hγ.of_le (by simp)).contDiffAt hreg hna).2.1
  rw [hspeed t, one_mul, one_mul] at hfs
  have hT_eq : InnerProductGeometry.curveTangent γ t = deriv γ t := by
    rw [InnerProductGeometry.curveTangent_def, hspeed t, inv_one, one_smul]
  have hDP : tangentSpaceCastModel I3 (γ t)
      (alongCurve (leviCivitaConnection I3 ℝ³) γ (frenetPrincipalNormal I3 γ) t) =
      -(InnerProductGeometry.frenetCurvature γ t) • deriv γ t +
        InnerProductGeometry.frenetTorsion γ t • InnerProductGeometry.curveBinormal γ t := by
    rw [tangentSpaceCastModel_alongCurve_model_space]
    have hfun : (fun s ↦ tangentSpaceCastModel I3 (γ s) (frenetPrincipalNormal I3 γ s)) =
        InnerProductGeometry.principalNormal γ :=
      funext fun s ↦ frenetPrincipalNormal_eq_principalNormal hγ hspeed s
    rw [hfun, hfs, hT_eq]
  apply (tangentSpaceCastModel I3 (γ t)).injective
  rw [geodesicTorsionVec_def,
    tangentialProj_horDistribution hnc.isUnitSpeedCurve hnc.isUnitNormalAlong_frenetPrincipalNormal,
    map_neg, map_sub, map_sub, map_smul, map_smul, map_smul,
    tangentSpaceCastModel_negBinormalSection, tangentSpaceCastModel_curveVelocity_model_space,
    frenetPrincipalNormal_eq_principalNormal hγ hspeed t,
    inner_tangentSpaceCastModel_model, inner_tangentSpaceCastModel_model,
    tangentSpaceCastModel_curveVelocity_model_space,
    frenetPrincipalNormal_eq_principalNormal hγ hspeed t, hDP]
  have hBT : ⟪InnerProductGeometry.curveBinormal γ t, deriv γ t⟫_ℝ = 0 := by
    rw [← hT_eq]; exact InnerProductGeometry.inner_curveBinormal_curveTangent γ t
  have hBN : ⟪InnerProductGeometry.curveBinormal γ t,
      InnerProductGeometry.principalNormal γ t⟫_ℝ = 0 :=
    InnerProductGeometry.inner_curveBinormal_principalNormal γ t
  have hTN : ⟪deriv γ t, InnerProductGeometry.principalNormal γ t⟫_ℝ = 0 := by
    rw [← hT_eq]; exact InnerProductGeometry.inner_curveTangent_principalNormal γ t
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hspeed t, one_pow,
    mul_one, hBT, mul_zero, add_zero, hTN, mul_zero, hBN, mul_zero, add_zero, zero_smul, sub_zero,
    neg_smul, smul_neg]
  abel

/-- Every smooth unit-speed curve in `ℝ³` with `γ'' ≠ 0` is a Frenet curve with torsion witness
`negBinormalSection γ`. -/
theorem isFrenetCurveWith_negBinormalSection {γ : ℝ → ℝ³} (hγ : ContDiff ℝ ∞ γ)
    (hspeed : ∀ t, ‖deriv γ t‖ = 1) (hacc : ∀ t, deriv (deriv γ) t ≠ 0) :
    IsFrenetCurveWith I3 γ (negBinormalSection γ) := by
  refine (isFrenetCurveWith_def γ (negBinormalSection γ)).mpr
    ⟨hasNonvanishingCurvature_euclidean3 hγ hspeed hacc, ?_⟩
  refine (isTorsionDefiningWith_def γ _ (negBinormalSection γ)).mpr
    ⟨isSmoothSectionAlong_negBinormalSection hγ hspeed hacc, fun t ↦ ?_, fun t ↦ ?_, fun t ↦
      ⟨InnerProductGeometry.frenetTorsion γ t,
        torsionVec_eq_frenetTorsion_smul_negBinormal hγ hspeed hacc t⟩⟩
  · have hreg := deriv_ne_zero_of_unitSpeed hspeed t
    have hna : InnerProductGeometry.curveNormalAccel γ t ≠ 0 := by
      rw [curveNormalAccel_eq_deriv_deriv hγ hspeed t]; exact hacc t
    rw [norm_tangentSpaceCastModel_model, tangentSpaceCastModel_negBinormalSection, norm_neg,
      InnerProductGeometry.norm_curveBinormal hreg hna]
  · rw [mem_horDistribution_iff, inner_tangentSpaceCastModel_model,
      inner_tangentSpaceCastModel_model, tangentSpaceCastModel_curveVelocity_model_space,
      frenetPrincipalNormal_eq_principalNormal hγ hspeed t,
      tangentSpaceCastModel_negBinormalSection, inner_neg_right, inner_neg_right]
    have hT_eq : InnerProductGeometry.curveTangent γ t = deriv γ t := by
      rw [InnerProductGeometry.curveTangent_def, hspeed t, inv_one, one_smul]
    rw [← hT_eq, InnerProductGeometry.inner_curveTangent_curveBinormal,
      InnerProductGeometry.inner_principalNormal_curveBinormal, neg_zero]
    exact ⟨rfl, rfl⟩

/-- Every smooth unit-speed curve in `ℝ³` with `γ'' ≠ 0` is a three-dimensional curve with witness
`negBinormalSection γ`. -/
theorem isThreeDimensionalCurveWith_negBinormalSection {γ : ℝ → ℝ³} (hγ : ContDiff ℝ ∞ γ)
    (hspeed : ∀ t, ‖deriv γ t‖ = 1) (hacc : ∀ t, deriv (deriv γ) t ≠ 0) :
    IsThreeDimensionalCurveWith I3 γ (negBinormalSection γ) :=
  isThreeDimensionalCurveWith_of_finrank_eq_three finrank_euclideanSpace_fin
    (isFrenetCurveWith_negBinormalSection hγ hspeed hacc)

/-- The intrinsic first torsion with witness `negBinormalSection γ` coincides identically with
`InnerProductGeometry.frenetTorsion γ`. -/
theorem frenetCurveTorsion_negBinormalSection {γ : ℝ → ℝ³} (hγ : ContDiff ℝ ∞ γ)
    (hspeed : ∀ t, ‖deriv γ t‖ = 1) (hacc : ∀ t, deriv (deriv γ) t ≠ 0) (t : ℝ) :
    frenetCurveTorsion I3 γ (negBinormalSection γ) t = InnerProductGeometry.frenetTorsion γ t := by
  have hW := (isFrenetCurveWith_negBinormalSection hγ hspeed hacc).isTorsionDefiningWith
  rw [isTorsionDefiningWith_def] at hW
  rw [frenetCurveTorsion_def, geodesicTorsion_def,
    torsionVec_eq_frenetTorsion_smul_negBinormal hγ hspeed hacc t, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hW.2.1 t, one_pow, mul_one]

/-- If `γ : ℝ → ℝ³` is `ℓ`-periodic, then `negBinormalSection γ` is `ℓ`-periodic along `γ`. -/
theorem isPeriodicAlong_negBinormalSection {γ : ℝ → ℝ³} {ℓ : ℝ} (hγp : Function.Periodic γ ℓ) :
    IsPeriodicAlong I3 γ ℓ (negBinormalSection γ) := by
  have hd : Function.Periodic (deriv γ) ℓ := fun t ↦ by
    have hcomp : deriv γ (t + ℓ) = deriv (fun s ↦ γ (s + ℓ)) t := (deriv_comp_add_const γ ℓ t).symm
    rw [hcomp, show (fun s ↦ γ (s + ℓ)) = γ from funext hγp]
  have hd2 : Function.Periodic (deriv (deriv γ)) ℓ := fun t ↦ by
    have hcomp : deriv (deriv γ) (t + ℓ) = deriv (fun s ↦ deriv γ (s + ℓ)) t :=
      (deriv_comp_add_const (deriv γ) ℓ t).symm
    rw [hcomp, show (fun s ↦ deriv γ (s + ℓ)) = deriv γ from funext hd]
  have hB : Function.Periodic (InnerProductGeometry.curveBinormal γ) ℓ := fun t ↦ by
    rw [InnerProductGeometry.curveBinormal_eq_crossProduct_deriv,
      InnerProductGeometry.curveBinormal_eq_crossProduct_deriv, hd t, hd2 t]
  rw [isPeriodicAlong_iff_tangentSpaceCast]
  refine ⟨hγp, fun t ↦ ?_⟩
  apply (tangentSpaceCastModel I3 (γ t)).injective
  have hsub : ∀ (p q : ℝ³) (hpq : p = q) (u : TangentSpace I3 p) (w : TangentSpace I3 q),
      HEq u w → tangentSpaceCastModel I3 p u = tangentSpaceCastModel I3 q w := by
    rintro p q rfl u w hu; cases eq_of_heq hu; rfl
  rw [hsub _ _ (hγp t).symm _ _ (TauCeti.heq_tangentSpaceCast (hγp t) _),
    tangentSpaceCastModel_negBinormalSection, tangentSpaceCastModel_negBinormalSection, hB t]

end FrenetBridge

/-! ### 2. Theorem 1.2 (`\label{surfaceTHM}`, Qin–Li 2002) -/

section TheoremSurface

/-- **Theorem 1.2 (`\label{surfaceTHM}`, forward)**: if a smooth unit-speed closed curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ with $\gamma'' \neq 0$ is a line of curvature of an
immersed surface $\sigma$ with $\ell$-periodic normal, then its total Frenet torsion is an integer
multiple of $2\pi$. -/
theorem totalFrenetTorsion_eq_two_mul_int_mul_pi_of_lineOfCurvature_euclidean3
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    {γ : ℝ → ℝ³} {ℓ : ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hspeed : ∀ t, ‖deriv γ t‖ = 1)
    (hγp : Function.Periodic γ ℓ) (hacc : ∀ t, deriv (deriv γ) t ≠ 0)
    (σ : ImmersedHypersurfaceAlong IS S I3 ℝ³ γ)
    (hNp : IsPeriodicAlong I3 γ ℓ σ.unitNormalAlong)
    (hloc : IsLineOfCurvature σ) :
    ∃ n : ℤ, ∫ t in (0 : ℝ)..ℓ, InnerProductGeometry.frenetTorsion γ t =
      2 * (n : ℝ) * Real.pi := by
  obtain ⟨n, hn⟩ := totalTorsion_eq_two_mul_int_mul_pi_dim_three finrank_euclideanSpace_fin hγp
    (isFrenetCurveWith_negBinormalSection hγ hspeed hacc)
    (isPeriodicAlong_negBinormalSection hγp) σ hNp hloc
  refine ⟨n, ?_⟩
  rw [← hn]
  exact intervalIntegral.integral_congr fun t _ ↦
    (frenetCurveTorsion_negBinormalSection hγ hspeed hacc t).symm

/-- **Theorem 1.2 (`\label{surfaceTHM}`, forward for a globally oriented surface)**: if
$\gamma = \sigma \circ \gamma_S$ is a closed unit-speed line of curvature with nonvanishing
curvature on an `OrientedHypersurface` $\sigma : S \to \mathbb{R}^3$, then its total Frenet
torsion is an integer multiple of $2\pi$. -/
theorem totalFrenetTorsion_eq_two_mul_int_mul_pi_of_orientedSurface_euclidean3
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    (σ : OrientedHypersurface IS S I3 ℝ³)
    {γ_S : ℝ → S} {ℓ : ℝ}
    (hγ_S : ContMDiff 𝓘(ℝ, ℝ) IS ∞ γ_S) (hγ_Sp : Function.Periodic γ_S ℓ)
    (hspeed : ∀ t, ‖deriv (σ.toFun ∘ γ_S) t‖ = 1)
    (hacc : ∀ t, deriv (deriv (σ.toFun ∘ γ_S)) t ≠ 0)
    (hloc : IsLineOfCurvature (σ.alongCurve γ_S hγ_S)) :
    ∃ n : ℤ, ∫ t in (0 : ℝ)..ℓ, InnerProductGeometry.frenetTorsion (σ.toFun ∘ γ_S) t =
      2 * (n : ℝ) * Real.pi := by
  have hγ : ContDiff ℝ ∞ (σ.toFun ∘ γ_S) :=
    contMDiff_iff_contDiff.mp (σ.contMDiff_toFun.comp hγ_S)
  have hγp : Function.Periodic (σ.toFun ∘ γ_S) ℓ := fun t ↦ congrArg σ.toFun (hγ_Sp t)
  have hNp : IsPeriodicAlong I3 (σ.toFun ∘ γ_S) ℓ (σ.alongCurve γ_S hγ_S).unitNormalAlong := by
    rw [isPeriodicAlong_def]
    intro t
    dsimp only
    rw [σ.alongCurve_unitNormalAlong γ_S hγ_S (t + ℓ), σ.alongCurve_unitNormalAlong γ_S hγ_S t]
    change TotalSpace.mk' ℝ³ (σ.toFun (γ_S (t + ℓ))) (σ.unitNormal (γ_S (t + ℓ))) =
      TotalSpace.mk' ℝ³ (σ.toFun (γ_S t)) (σ.unitNormal (γ_S t))
    rw [hγ_Sp t]
  exact totalFrenetTorsion_eq_two_mul_int_mul_pi_of_lineOfCurvature_euclidean3
    hγ hspeed hγp hacc (σ.alongCurve γ_S hγ_S) hNp hloc

/-- **Theorem 1.2 + convexity corollary in $\mathbb{R}^3$**: if $\gamma = \sigma \circ \gamma_S$ is
a closed unit-speed line of curvature with nonvanishing curvature on a convex oriented surface
$\sigma : S \to \mathbb{R}^3$, then its total Frenet torsion vanishes. -/
theorem totalFrenetTorsion_eq_zero_of_convex_orientedSurface_euclidean3
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS} [IS.Boundaryless]
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S] [T2Space S]
    [RiemannianBundle (fun x : S ↦ TangentSpace IS x)]
    [IsContMDiffRiemannianBundle IS ∞ FS (fun x : S ↦ TangentSpace IS x)]
    (σ : OrientedHypersurface IS S I3 ℝ³) (hconv : IsConvexHypersurface σ)
    {γ_S : ℝ → S} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ_S : ContMDiff 𝓘(ℝ, ℝ) IS ∞ γ_S) (hγ_Sp : Function.Periodic γ_S ℓ)
    (hspeed : ∀ t, ‖deriv (σ.toFun ∘ γ_S) t‖ = 1)
    (hacc : ∀ t, deriv (deriv (σ.toFun ∘ γ_S)) t ≠ 0)
    (hloc : IsLineOfCurvature (σ.alongCurve γ_S hγ_S)) :
    ∫ t in (0 : ℝ)..ℓ, InnerProductGeometry.frenetTorsion (σ.toFun ∘ γ_S) t = 0 := by
  have hγ : ContDiff ℝ ∞ (σ.toFun ∘ γ_S) :=
    contMDiff_iff_contDiff.mp (σ.contMDiff_toFun.comp hγ_S)
  have hγp : Function.Periodic (σ.toFun ∘ γ_S) ℓ := fun t ↦ congrArg σ.toFun (hγ_Sp t)
  have hzero := totalTorsion_eq_zero_of_convex_dim_three finrank_euclideanSpace_fin σ hconv hℓ
    hγ_S hγ_Sp (isFrenetCurveWith_negBinormalSection hγ hspeed hacc)
    (isPeriodicAlong_negBinormalSection hγp) hloc
  calc ∫ t in (0 : ℝ)..ℓ, InnerProductGeometry.frenetTorsion (σ.toFun ∘ γ_S) t
      = ∫ t in (0 : ℝ)..ℓ,
          frenetCurveTorsion I3 (σ.toFun ∘ γ_S) (negBinormalSection (σ.toFun ∘ γ_S)) t :=
        intervalIntegral.integral_congr fun t _ ↦
          (frenetCurveTorsion_negBinormalSection hγ hspeed hacc t).symm
    _ = 0 := hzero

/-- Transporting the closed-tube existence result along `k₁ = k₂`. -/
private lemma cast_tube_closed_exists {k₁ k₂ : ℕ} (hk : k₁ = k₂) {γ : ℝ → ℝ³} {ℓ : ℝ}
    (h :
      let φ₁ : EuclideanSpace ℝ (Fin k₁) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k₁)),
          𝓘(ℝ, EuclideanSpace ℝ (Fin k₁))⟯ EuclideanSpace ℝ (Fin k₁) :=
        (LinearIsometryEquiv.refl ℝ
          (EuclideanSpace ℝ (Fin k₁))).toContinuousLinearEquiv.toDiffeomorph
      ∃ (Ω : TopologicalSpace.Opens (SmoothMappingTorus φ₁)),
        Orientable (tubeModel k₁) Ω ∧
        ∃ σ : ImmersedHypersurfaceAlong (tubeModel k₁) Ω I3 ℝ³ γ,
          Function.Periodic σ.curveIn ℓ ∧ IsLineOfCurvature σ) :
    let φ₂ : EuclideanSpace ℝ (Fin k₂) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k₂)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin k₂))⟯ EuclideanSpace ℝ (Fin k₂) :=
      (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin k₂))).toContinuousLinearEquiv.toDiffeomorph
    ∃ (Ω : TopologicalSpace.Opens (SmoothMappingTorus φ₂)),
      Orientable (tubeModel k₂) Ω ∧
      ∃ σ : ImmersedHypersurfaceAlong (tubeModel k₂) Ω I3 ℝ³ γ,
        Function.Periodic σ.curveIn ℓ ∧ IsLineOfCurvature σ := by
  subst hk
  exact h

/-- A unit vector in `ℝ³` orthogonal to two linearly independent vectors `a, b` equals `±n`
where `n = (a ×₃ b) / ‖a ×₃ b‖`. -/
private lemma unit_eq_inner_smul_cross_norm {a b u : ℝ³}
    (hli : LinearIndependent ℝ ![a, b]) (hu1 : ‖u‖ = 1)
    (hua : ⟪u, a⟫_ℝ = 0) (hub : ⟪u, b⟫_ℝ = 0) :
    let w := toLp 2 (ofLp a ⨯₃ ofLp b)
    let n := ‖w‖⁻¹ • w
    (⟪u, n⟫_ℝ = 1 ∨ ⟪u, n⟫_ℝ = -1) ∧ u = ⟪u, n⟫_ℝ • n := by
  intro w n
  have ha0 : a ≠ 0 := by
    intro ha
    have := hli.ne_zero (0 : Fin 2)
    exact this ha
  have hw0 : w ≠ 0 := by
    intro hw
    have hcross : ofLp a ⨯₃ ofLp b = 0 := congrArg ofLp hw
    have hli_of : LinearIndependent ℝ ![ofLp a, ofLp b] := by
      have hcomp : (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ∘ ![a, b] =
          ![ofLp a, ofLp b] := by ext i j; fin_cases i <;> rfl
      rw [← hcomp]
      exact hli.map' _ (LinearEquiv.ker _)
    exact (crossProduct_ne_zero_iff_linearIndependent.mpr hli_of) hcross
  have hn1 : ‖n‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  let e₁ : ℝ³ := ‖a‖⁻¹ • a
  have he₁1 : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha0)]
  have hna : ⟪n, a⟫_ℝ = 0 := by
    rw [real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
    simp [w]
  have hnb : ⟪n, b⟫_ℝ = 0 := by
    rw [real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
    simp [w]
  have he₁n : ⟪e₁, n⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_comm, hna, mul_zero]
  let e₂ : ℝ³ := toLp 2 (ofLp n ⨯₃ ofLp e₁)
  have hcross_on := TauCeti.cross_orthonormal hn1 he₁1 (by rw [real_inner_comm]; exact he₁n)
  have he₂1 : ‖e₂‖ = 1 := hcross_on.1
  have hne₂ : ⟪n, e₂⟫_ℝ = 0 := hcross_on.2.1
  have he₁e₂ : ⟪e₁, e₂⟫_ℝ = 0 := hcross_on.2.2.1
  have he₁u : ⟪e₁, u⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_comm, hua, mul_zero]
  have he₂_in_span : ∃ α β : ℝ, e₂ = α • a + β • b := by
    have hb_eq := (hcross_on.2.2.2 b).mp hnb
    have hcoeff : ⟪e₂, b⟫_ℝ ≠ 0 := by
      intro hc
      rw [hc, zero_smul, add_zero] at hb_eq
      have hdep : (⟪e₁, b⟫_ℝ * ‖a‖⁻¹) • a + (-1 : ℝ) • b = 0 := by
        have h1 : b = (⟪e₁, b⟫_ℝ * ‖a‖⁻¹) • a := by simpa [e₁, smul_smul] using hb_eq
        calc (⟪e₁, b⟫_ℝ * ‖a‖⁻¹) • a + (-1 : ℝ) • b
            = b + -b := by rw [← h1, neg_one_smul]
          _ = 0 := add_neg_cancel b
      have hzero := linearIndependent_iff'.mp hli Finset.univ ![⟪e₁, b⟫_ℝ * ‖a‖⁻¹, -1]
        (by simpa [Fin.sum_univ_two] using hdep) 1 (Finset.mem_univ 1)
      norm_num at hzero
    have he₂_eq : e₂ = (⟪e₂, b⟫_ℝ)⁻¹ • (b - ⟪e₁, b⟫_ℝ • e₁) := by
      have h1 : ⟪e₂, b⟫_ℝ • e₂ = b - ⟪e₁, b⟫_ℝ • e₁ := by
        have hb' : ⟪e₁, b⟫_ℝ • e₁ + ⟪e₂, b⟫_ℝ • e₂ = b := hb_eq.symm
        calc ⟪e₂, b⟫_ℝ • e₂
            = (⟪e₁, b⟫_ℝ • e₁ + ⟪e₂, b⟫_ℝ • e₂) - ⟪e₁, b⟫_ℝ • e₁ := by abel
          _ = b - ⟪e₁, b⟫_ℝ • e₁ := by rw [hb']
      rw [← h1, smul_smul, inv_mul_cancel₀ hcoeff, one_smul]
    refine ⟨-((⟪e₂, b⟫_ℝ)⁻¹ * ⟪e₁, b⟫_ℝ * ‖a‖⁻¹), (⟪e₂, b⟫_ℝ)⁻¹, ?_⟩
    calc e₂ = (⟪e₂, b⟫_ℝ)⁻¹ • (b - ⟪e₁, b⟫_ℝ • e₁) := he₂_eq
      _ = -((⟪e₂, b⟫_ℝ)⁻¹ * ⟪e₁, b⟫_ℝ * ‖a‖⁻¹) • a + (⟪e₂, b⟫_ℝ)⁻¹ • b := by
          simp only [e₁, smul_sub, smul_smul, neg_smul]
          module
  obtain ⟨α, β, he₂_ab⟩ := he₂_in_span
  have he₂u : ⟪e₂, u⟫_ℝ = 0 := by
    rw [he₂_ab, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm u a,
      real_inner_comm u b, hua, hub, mul_zero, mul_zero, add_zero]
  have hne₁ : ⟪n, e₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact he₁n
  have hon : Orthonormal ℝ ![n, e₁, e₂] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hn1, he₁1, he₂1, he₁n, hne₁, hne₂, he₁e₂, real_inner_comm]
  let B : OrthonormalBasis (Fin 3) ℝ ℝ³ :=
    (basisOfOrthonormalOfCardEqFinrank hon (by simp)).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hon)
  have hu_repr : u = ⟪n, u⟫_ℝ • n := by
    have hr := B.sum_repr' u
    rw [Fin.sum_univ_three] at hr
    have hB0 : B 0 = n := by simp [B, coe_basisOfOrthonormalOfCardEqFinrank]
    have hB1 : B 1 = e₁ := by simp [B, coe_basisOfOrthonormalOfCardEqFinrank]
    have hB2 : B 2 = e₂ := by simp [B, coe_basisOfOrthonormalOfCardEqFinrank]
    rw [hB0, hB1, hB2, he₁u, he₂u, zero_smul, zero_smul, add_zero, add_zero] at hr
    exact hr.symm
  rw [real_inner_comm] at hu_repr
  have hsq : ⟪u, n⟫_ℝ ^ 2 = 1 := by
    have h1 := congrArg (fun v : ℝ³ ↦ ‖v‖ ^ 2) hu_repr
    rw [hu1, norm_smul, Real.norm_eq_abs, hn1, mul_one, sq_abs, one_pow] at h1
    exact h1.symm
  exact ⟨sq_eq_one_iff.mp hsq, hu_repr⟩

/-- Continuous functions `ℝ → ℝ` taking values in `{1, -1}` are constant. -/
private lemma eq_const_of_continuous_val_pm_one {f : ℝ → ℝ} (hf : Continuous f)
    (hpm : ∀ t, f t = 1 ∨ f t = -1) (t : ℝ) : f t = f 0 := by
  by_contra hne
  have h0 : (0 : ℝ) ∈ Set.uIcc (f 0) (f t) := by
    rcases hpm 0 with h0 | h0 <;> rcases hpm t with ht | ht <;> simp_all
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hf.continuousOn h0
  rcases hpm s with h1 | h1 <;> linarith

/-- Transfer `IsLineOfCurvature` across propositional equality of the ambient curve and matching
unit normals. -/
private lemma isLineOfCurvature_of_eq
    {FS HS S : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    {γ₁ γ₂ : ℝ → ℝ³} (hγ : γ₁ = γ₂)
    {σ₁ : ImmersedHypersurfaceAlong IS S I3 ℝ³ γ₁}
    {σ₂ : ImmersedHypersurfaceAlong IS S I3 ℝ³ γ₂}
    (hN : ∀ t, tangentSpaceCastModel I3 (γ₁ t) (σ₁.unitNormalAlong t) =
      tangentSpaceCastModel I3 (γ₂ t) (σ₂.unitNormalAlong t))
    (hloc : IsLineOfCurvature σ₁) : IsLineOfCurvature σ₂ := by
  subst hγ
  have hNeq : σ₁.unitNormalAlong = σ₂.unitNormalAlong :=
    funext fun t ↦ (tangentSpaceCastModel I3 (γ₁ t)).injective (hN t)
  simpa only [isLineOfCurvature_def, shapeOpCurveVelocity_def, hNeq] using hloc

private lemma contMDiffAt_tubeModel1_iff_contDiffAt {f : TubeCoord 1 → ℝ³} {r : TubeCoord 1} :
    ContMDiffAt (tubeModel 1) I3 ∞ f r ↔ ContDiffAt ℝ ∞ f r := by
  have hrng : Set.range (tubeModel 1) = Set.univ := ModelWithCorners.range_eq_univ (tubeModel 1)
  have h1 : (⇑(extChartAt (tubeModel 1) r).symm : TubeCoord 1 → TubeCoord 1) = id := by
    funext ⟨a, b⟩
    rfl
  have h2 : extChartAt (tubeModel 1) r r = r := rfl
  have h3 : (extChartAt I3 (f r) : ℝ³ → ℝ³) = id := by
    funext p
    simp
  rw [contMDiffAt_iff]
  simp only [h1, h2, h3, hrng, Function.comp_id, Function.id_comp, contDiffWithinAt_univ]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.continuousAt, h⟩⟩

private lemma mfderiv_tubeModel1_eq_fderiv {f : TubeCoord 1 → ℝ³} {r : TubeCoord 1}
    (hf : DifferentiableAt ℝ f r) (v : TangentSpace (tubeModel 1) r) :
    tangentSpaceCastModel I3 (f r) (mfderiv (tubeModel 1) I3 f r v) =
      fderiv ℝ f r (tangentSpaceCastModel (tubeModel 1) r v) := by
  have hhas : HasMFDerivAt (tubeModel 1) I3 f r (fderiv ℝ f r) := by
    refine ⟨hf.continuousAt, ?_⟩
    have hwritten : writtenInExtChartAt (tubeModel 1) I3 r f = f := by
      funext ⟨a, b⟩
      rfl
    have hpt : extChartAt (tubeModel 1) r r = r := rfl
    have hrng : Set.range (tubeModel 1) = Set.univ := ModelWithCorners.range_eq_univ (tubeModel 1)
    rw [hwritten, hpt, hrng]
    exact hf.hasFDerivAt.hasFDerivWithinAt
  rw [hhas.mfderiv]
  rfl

private lemma exists_smooth_unitNormal_of_tube1_immersion
    {γ : ℝ → ℝ³}
    {φ : EuclideanSpace ℝ (Fin 1) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 1))⟯ EuclideanSpace ℝ (Fin 1)}
    (hφ_id : ∀ u, φ u = u)
    {Ω : TopologicalSpace.Opens (SmoothMappingTorus φ)}
    (σ₀ : ImmersedHypersurfaceAlong (tubeModel 1) Ω I3 ℝ³ γ) :
    ∃ n_base : Ω → ℝ³,
      ContMDiff (tubeModel 1) I3 ∞ n_base ∧
      (∀ x : Ω, ‖n_base x‖ = 1) ∧
      (∀ (x : Ω) (w : TangentSpace (tubeModel 1) x),
        ⟪n_base x, tangentSpaceCastModel I3 (σ₀.toFun x)
          (mfderiv (tubeModel 1) I3 σ₀.toFun x w)⟫_ℝ = 0) ∧
      (∀ (x : Ω) (u : ℝ³), ‖u‖ = 1 →
        (∀ w : TangentSpace (tubeModel 1) x,
          ⟪u, tangentSpaceCastModel I3 (σ₀.toFun x)
            (mfderiv (tubeModel 1) I3 σ₀.toFun x w)⟫_ℝ = 0) →
        (⟪u, n_base x⟫_ℝ = 1 ∨ ⟪u, n_base x⟫_ℝ = -1) ∧ u = ⟪u, n_base x⟫_ℝ • n_base x) := by
  classical
  let q : TubeCoord 1 → SmoothMappingTorus φ := Function.uncurry (SmoothMappingTorus.mk φ)
  have hφ_zpow (k : ℤ) (u : EuclideanSpace ℝ (Fin 1)) : (φ ^ k) u = u := by
    induction k using Int.induction_on with
    | zero => rfl
    | succ a ih =>
      rw [add_comm, zpow_add, zpow_one, Diffeomorph.mul_apply, ih, hφ_id]
    | pred a ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Diffeomorph.mul_apply, ih]
      exact φ.injective (by
        change φ (φ.symm u) = φ u
        rw [φ.apply_symm_apply, hφ_id])
  have hq_shift (k : ℤ) (r : TubeCoord 1) : q (r + ((k : ℝ), 0)) = q r := by
    change SmoothMappingTorus.mk φ (r.1 + k) (r.2 + 0) = SmoothMappingTorus.mk φ r.1 r.2
    rw [add_zero, SmoothMappingTorus.mk_add_intCast, hφ_zpow]
  let U : TopologicalSpace.Opens (TubeCoord 1) :=
    ⟨q ⁻¹' (Ω : Set (SmoothMappingTorus φ)),
      Ω.isOpen.preimage (SmoothMappingTorus.continuous_uncurry_mk φ)⟩
  let qU : U → Ω := fun s ↦ ⟨q s.1, s.2⟩
  have hqU_sm : ContMDiff (tubeModel 1) (tubeModel 1) ∞ qU :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff Ω qU).mp
      ((SmoothMappingTorus.contMDiff_uncurry_mk (n := ∞) φ).comp contMDiff_subtype_val)
  let σ_lift : TubeCoord 1 → ℝ³ := fun r ↦ if h : q r ∈ Ω then σ₀.toFun ⟨q r, h⟩ else 0
  have hσ_lift_eq (s : U) : σ_lift s.1 = σ₀.toFun (qU s) := by
    dsimp only [σ_lift, qU]
    split_ifs with h
    · rfl
    · exact absurd s.2 h
  have hσ_lift_shift (k : ℤ) (r : TubeCoord 1) : σ_lift (r + ((k : ℝ), 0)) = σ_lift r := by
    simp only [σ_lift, hq_shift]
  have hσ_lift_cd (r : TubeCoord 1) (hr : q r ∈ Ω) : ContDiffAt ℝ ∞ σ_lift r := by
    have hsub := isLocalDiffeomorph_subtype_val (I := tubeModel 1) (n := ∞) (U := U) ⟨r, hr⟩
    have hcomp : ContMDiffAt (tubeModel 1) I3 ∞ (σ_lift ∘ (Subtype.val : U → TubeCoord 1))
        ⟨r, hr⟩ := by
      have heq : σ_lift ∘ (Subtype.val : U → TubeCoord 1) = σ₀.toFun ∘ qU :=
        funext hσ_lift_eq
      rw [heq]
      exact (σ₀.contMDiff_toFun.comp hqU_sm).contMDiffAt
    exact contMDiffAt_tubeModel1_iff_contDiffAt.mp ((hsub.contMDiffAt_comp_iff le_rfl).mp hcomp)
  have hfderiv_shift (k : ℤ) (r : TubeCoord 1) :
      fderiv ℝ σ_lift (r + ((k : ℝ), 0)) = fderiv ℝ σ_lift r := by
    have hcomp : (fun s ↦ σ_lift (s + ((k : ℝ), 0))) = σ_lift := funext (hσ_lift_shift k)
    rw [← fderiv_comp_add_right ((k : ℝ), 0), hcomp]
  have hqU_bij (s : U) : Function.Bijective (mfderiv (tubeModel 1) (tubeModel 1) qU s) := by
    have hld_subΩ := isLocalDiffeomorph_subtype_val (I := tubeModel 1) (n := ∞) (U := Ω) (qU s)
    have hld_subU := isLocalDiffeomorph_subtype_val (I := tubeModel 1) (n := ∞) (U := U) s
    have hld_q := SmoothMappingTorus.isLocalDiffeomorph_uncurry_mk (n := ∞) φ s.1
    obtain ⟨eΩ, heΩ⟩ := hld_subΩ.isInvertible_mfderiv (by simp)
    obtain ⟨eU, heU⟩ := hld_subU.isInvertible_mfderiv (by simp)
    obtain ⟨eq_, heq_⟩ := hld_q.isInvertible_mfderiv (by simp)
    have h1 := mfderiv_comp s (hld_subΩ.contMDiffAt.mdifferentiableAt (by simp))
      (hqU_sm.mdifferentiable (by simp) s)
    have h2 := mfderiv_comp s (hld_q.contMDiffAt.mdifferentiableAt (by simp))
      (hld_subU.contMDiffAt.mdifferentiableAt (by simp))
    have hcomp_eq : (Subtype.val : Ω → SmoothMappingTorus φ) ∘ qU =
        q ∘ (Subtype.val : U → TubeCoord 1) := rfl
    rw [hcomp_eq, h2] at h1
    have hfun : (eΩ : _ → _) ∘ (mfderiv (tubeModel 1) (tubeModel 1) qU s) =
        (eq_ : _ → _) ∘ (eU : _ → _) := by
      ext v
      have hv := congrArg (fun L ↦ L v) h1
      change (mfderiv (tubeModel 1) (tubeModel 1) q s.1)
          ((mfderiv (tubeModel 1) (tubeModel 1) (Subtype.val : U → TubeCoord 1) s) v) =
        (mfderiv (tubeModel 1) (tubeModel 1) (Subtype.val : Ω → SmoothMappingTorus φ) (qU s))
          ((mfderiv (tubeModel 1) (tubeModel 1) qU s) v) at hv
      change eΩ.toContinuousLinearMap ((mfderiv (tubeModel 1) (tubeModel 1) qU s) v) =
        eq_.toContinuousLinearMap (eU.toContinuousLinearMap v)
      rw [heΩ, heU, heq_]
      exact hv.symm
    have hbi : Function.Bijective ((eΩ : _ → _) ∘ mfderiv (tubeModel 1) (tubeModel 1) qU s) := by
      rw [hfun]; exact eq_.bijective.comp eU.bijective
    exact (Function.Bijective.of_comp_iff' eΩ.bijective _).mp hbi
  have hrange_eq (s : U) :
      (∀ v : TubeCoord 1, ∃ w : TangentSpace (tubeModel 1) (qU s),
        fderiv ℝ σ_lift s.1 v =
          tangentSpaceCastModel I3 (σ₀.toFun (qU s)) (mfderiv (tubeModel 1) I3 σ₀.toFun (qU s) w)) ∧
      (∀ w : TangentSpace (tubeModel 1) (qU s), ∃ v : TubeCoord 1,
        tangentSpaceCastModel I3 (σ₀.toFun (qU s)) (mfderiv (tubeModel 1) I3 σ₀.toFun (qU s) w) =
          fderiv ℝ σ_lift s.1 v) ∧
      Function.Injective (fderiv ℝ σ_lift s.1) := by
    have hld_subU := isLocalDiffeomorph_subtype_val (I := tubeModel 1) (n := ∞) (U := U) s
    obtain ⟨eU, heU⟩ := hld_subU.isInvertible_mfderiv (by simp)
    have h1 := mfderiv_comp s (σ₀.contMDiff_toFun.mdifferentiable (by simp) (qU s))
      (hqU_sm.mdifferentiable (by simp) s)
    have h2 := mfderiv_comp s
      ((contMDiffAt_tubeModel1_iff_contDiffAt.mpr (hσ_lift_cd s.1 s.2)).mdifferentiableAt (by simp))
      (hld_subU.contMDiffAt.mdifferentiableAt (by simp))
    have hcomp_eq : σ₀.toFun ∘ qU = σ_lift ∘ (Subtype.val : U → TubeCoord 1) :=
      funext fun z ↦ (hσ_lift_eq z).symm
    rw [hcomp_eq, h2] at h1
    have hlink (z : TangentSpace (tubeModel 1) s) :
        tangentSpaceCastModel I3 (σ₀.toFun (qU s))
          (mfderiv (tubeModel 1) I3 σ₀.toFun (qU s)
            (mfderiv (tubeModel 1) (tubeModel 1) qU s z)) =
          fderiv ℝ σ_lift s.1 (tangentSpaceCastModel (tubeModel 1) s.1 (eU z)) := by
      have hv := congrArg (fun L ↦ L z) h1
      have hv' : mfderiv (tubeModel 1) I3 σ₀.toFun (qU s)
          (mfderiv (tubeModel 1) (tubeModel 1) qU s z) =
          tangentSpaceCast I3 (σ_lift s.1) (σ₀.toFun (qU s))
            (mfderiv (tubeModel 1) I3 σ_lift s.1 (eU z)) := by
        have hsub : ∀ (p q : ℝ³) (hpq : p = q) (u : TangentSpace I3 p) (w : TangentSpace I3 q),
            HEq u w → w = tangentSpaceCast I3 p q u := by
          rintro p q rfl u w hu; cases eq_of_heq hu
          exact (eq_of_heq (TauCeti.heq_tangentSpaceCast rfl u)).symm
        have hheq : HEq (mfderiv (tubeModel 1) I3 σ_lift s.1 (eU z))
            (mfderiv (tubeModel 1) I3 σ₀.toFun (qU s)
              (mfderiv (tubeModel 1) (tubeModel 1) qU s z)) := by
          change HEq (mfderiv (tubeModel 1) I3 σ_lift s.1 (eU.toContinuousLinearMap z)) _
          rw [heU]
          exact heq_of_eq hv
        exact hsub _ _ (hσ_lift_eq s) _ _ hheq
      rw [hv']
      have hcast_mod : ∀ (p q : ℝ³) (hpq : p = q) (u : TangentSpace I3 p),
          tangentSpaceCastModel I3 q (tangentSpaceCast I3 p q u) =
            tangentSpaceCastModel I3 p u := by
        rintro p q rfl u
        exact congrArg (tangentSpaceCastModel I3 p) (eq_of_heq (TauCeti.heq_tangentSpaceCast rfl u))
      rw [hcast_mod _ _ (hσ_lift_eq s)]
      exact mfderiv_tubeModel1_eq_fderiv ((hσ_lift_cd s.1 s.2).differentiableAt (by simp)) (eU z)
    refine ⟨fun v ↦ ?_, fun w ↦ ?_, fun v₁ v₂ hv ↦ ?_⟩
    · let z := eU.symm ((tangentSpaceCastModel (tubeModel 1) s.1).symm v)
      refine ⟨mfderiv (tubeModel 1) (tubeModel 1) qU s z, ?_⟩
      simpa [z] using (hlink z).symm
    · obtain ⟨z, hz⟩ := (hqU_bij s).2 w
      refine ⟨tangentSpaceCastModel (tubeModel 1) s.1 (eU z), ?_⟩
      rw [← hz]; exact hlink z
    · let z₁ := eU.symm ((tangentSpaceCastModel (tubeModel 1) s.1).symm v₁)
      let z₂ := eU.symm ((tangentSpaceCastModel (tubeModel 1) s.1).symm v₂)
      have hz : tangentSpaceCastModel I3 (σ₀.toFun (qU s))
          (mfderiv (tubeModel 1) I3 σ₀.toFun (qU s) (mfderiv (tubeModel 1) (tubeModel 1) qU s z₁)) =
          tangentSpaceCastModel I3 (σ₀.toFun (qU s))
            (mfderiv (tubeModel 1) I3 σ₀.toFun (qU s)
              (mfderiv (tubeModel 1) (tubeModel 1) qU s z₂)) := by
        rw [hlink z₁, hlink z₂]; simpa [z₁, z₂] using hv
      have hz_eq : z₁ = z₂ :=
        (hqU_bij s).1 (σ₀.injective_mfderiv (qU s) ((tangentSpaceCastModel I3 _).injective hz))
      have hev := congrArg (fun z ↦ tangentSpaceCastModel (tubeModel 1) s.1 (eU z)) hz_eq
      simpa [z₁, z₂] using hev
  let e₀ : TubeCoord 1 := (1, 0)
  let e₁ : TubeCoord 1 := (0, EuclideanSpace.single 0 1)
  have he_li : LinearIndependent ℝ ![e₀, e₁] := by
    rw [linearIndependent_fin2]
    refine ⟨fun h ↦ by simpa [e₁] using congrArg (fun p : TubeCoord 1 ↦ p.2 0) h, fun c hc ↦ ?_⟩
    have := congrArg Prod.fst hc
    simp [e₀, e₁] at this
  have hcoord_span (v : TubeCoord 1) : v = v.1 • e₀ + (v.2 0) • e₁ := by
    ext
    · simp [e₀, e₁]
    · rename_i i; fin_cases i; simp [e₀, e₁]
  let v₀ : TubeCoord 1 → ℝ³ := fun r ↦ fderiv ℝ σ_lift r e₀
  let v₁ : TubeCoord 1 → ℝ³ := fun r ↦ fderiv ℝ σ_lift r e₁
  let w_cross : TubeCoord 1 → ℝ³ := fun r ↦ toLp 2 (ofLp (v₀ r) ⨯₃ ofLp (v₁ r))
  let n_lift : TubeCoord 1 → ℝ³ := fun r ↦ ‖w_cross r‖⁻¹ • w_cross r
  have hv_li (r : TubeCoord 1) (hr : q r ∈ Ω) : LinearIndependent ℝ ![v₀ r, v₁ r] := by
    have hcomp : (fderiv ℝ σ_lift r).toLinearMap ∘ ![e₀, e₁] = ![v₀ r, v₁ r] := by
      ext i j; fin_cases i <;> rfl
    rw [← hcomp]
    exact he_li.map' _ (LinearMap.ker_eq_bot.mpr (hrange_eq ⟨r, hr⟩).2.2)
  have hw_ne (r : TubeCoord 1) (hr : q r ∈ Ω) : w_cross r ≠ 0 := by
    intro hw
    have hli_of : LinearIndependent ℝ ![ofLp (v₀ r), ofLp (v₁ r)] := by
      have hcomp : (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ∘ ![v₀ r, v₁ r] =
          ![ofLp (v₀ r), ofLp (v₁ r)] := by ext i j; fin_cases i <;> rfl
      rw [← hcomp]
      exact (hv_li r hr).map' _ (LinearEquiv.ker _)
    exact (crossProduct_ne_zero_iff_linearIndependent.mpr hli_of) (congrArg ofLp hw)
  have hn_lift_eq {r₁ r₂ : TubeCoord 1} (hq : q r₁ = q r₂) : n_lift r₁ = n_lift r₂ := by
    change SmoothMappingTorus.mk φ r₁.1 r₁.2 = SmoothMappingTorus.mk φ r₂.1 r₂.2 at hq
    obtain ⟨k, hk1, hk2⟩ := (SmoothMappingTorus.mk_eq_mk_iff φ).mp hq
    rw [hφ_zpow] at hk2
    have hr : r₁ = r₂ + ((k : ℝ), 0) := Prod.ext hk1 (by simpa using hk2)
    rw [hr]
    simp only [n_lift, w_cross, v₀, v₁, hfderiv_shift]
  have hn_lift_cd (r : TubeCoord 1) (hr : q r ∈ Ω) : ContDiffAt ℝ ∞ n_lift r := by
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ σ_lift) r :=
      (hσ_lift_cd r hr).fderiv_right (m := ∞) (by simp)
    have hv0 : ContDiffAt ℝ ∞ v₀ r :=
      (ContinuousLinearMap.apply ℝ ℝ³ e₀).contDiff.contDiffAt.comp r hfd
    have hv1 : ContDiffAt ℝ ∞ v₁ r :=
      (ContinuousLinearMap.apply ℝ ℝ³ e₁).contDiff.contDiffAt.comp r hfd
    exact contDiffAt_normalize3 (contDiffAt_cross3 hv0 hv1) (hw_ne r hr)
  let n_ext : SmoothMappingTorus φ → ℝ³ :=
    fun p ↦ n_lift (Classical.choose (SmoothMappingTorus.uncurry_mk_surjective φ p))
  have hn_ext_eq (r : TubeCoord 1) : n_ext (q r) = n_lift r :=
    hn_lift_eq (Classical.choose_spec (SmoothMappingTorus.uncurry_mk_surjective φ (q r)))
  let n_base : Ω → ℝ³ := fun x ↦ n_ext x.1
  have hn_base_eq (r : TubeCoord 1) (hr : q r ∈ Ω) : n_base ⟨q r, hr⟩ = n_lift r :=
    hn_ext_eq r
  have hn_base_sm : ContMDiff (tubeModel 1) I3 ∞ n_base := by
    intro x
    obtain ⟨r, hr_eq⟩ := SmoothMappingTorus.uncurry_mk_surjective φ x.1
    have hr : q r ∈ Ω := by
      change Function.uncurry (SmoothMappingTorus.mk φ) r ∈ (Ω : Set _)
      rw [hr_eq]; exact x.2
    have hld_q := SmoothMappingTorus.isLocalDiffeomorph_uncurry_mk (n := ∞) φ r
    have hsm_comp : ContMDiffAt (tubeModel 1) I3 ∞ (n_ext ∘ q) r := by
      have heq : n_ext ∘ q = n_lift := funext hn_ext_eq
      rw [heq]
      exact contMDiffAt_tubeModel1_iff_contDiffAt.mpr (hn_lift_cd r hr)
    have hsm_ext : ContMDiffAt (tubeModel 1) I3 ∞ n_ext x.1 := by
      rw [← hr_eq]
      exact (hld_q.contMDiffAt_comp_iff le_rfl).mp hsm_comp
    exact hsm_ext.comp x contMDiff_subtype_val.contMDiffAt
  have hn_base_norm (x : Ω) : ‖n_base x‖ = 1 := by
    obtain ⟨r, hr_eq⟩ := SmoothMappingTorus.uncurry_mk_surjective φ x.1
    have hr : q r ∈ Ω := by
      change Function.uncurry (SmoothMappingTorus.mk φ) r ∈ (Ω : Set _)
      rw [hr_eq]; exact x.2
    have hx_eq : x = ⟨q r, hr⟩ := Subtype.ext hr_eq.symm
    rw [hx_eq, hn_base_eq r hr]
    simp only [n_lift, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw_ne r hr))]
  have hn_base_orth (x : Ω) (w : TangentSpace (tubeModel 1) x) :
      ⟪n_base x, tangentSpaceCastModel I3 (σ₀.toFun x) (mfderiv (tubeModel 1) I3 σ₀.toFun x w)⟫_ℝ =
        0 := by
    obtain ⟨r, hr_eq⟩ := SmoothMappingTorus.uncurry_mk_surjective φ x.1
    have hr : q r ∈ Ω := by
      change Function.uncurry (SmoothMappingTorus.mk φ) r ∈ (Ω : Set _)
      rw [hr_eq]; exact x.2
    have hx_eq : qU ⟨r, hr⟩ = x := Subtype.ext hr_eq
    subst hx_eq
    obtain ⟨v, hv⟩ := (hrange_eq ⟨r, hr⟩).2.1 w
    rw [hv, hn_base_eq r hr, hcoord_span v, map_add, map_smul, map_smul, inner_add_right,
      real_inner_smul_right, real_inner_smul_right]
    have h0 : ⟪n_lift r, v₀ r⟫_ℝ = 0 := by
      rw [real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
      simp [w_cross]
    have h1 : ⟪n_lift r, v₁ r⟫_ℝ = 0 := by
      rw [real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
      simp [w_cross]
    change _ * ⟪n_lift r, v₀ r⟫_ℝ + _ * ⟪n_lift r, v₁ r⟫_ℝ = 0
    rw [h0, h1, mul_zero, mul_zero, add_zero]
  refine ⟨n_base, hn_base_sm, hn_base_norm, hn_base_orth, fun x u hu1 hu_orth ↦ ?_⟩
  obtain ⟨r, hr_eq⟩ := SmoothMappingTorus.uncurry_mk_surjective φ x.1
  have hr : q r ∈ Ω := by
    change Function.uncurry (SmoothMappingTorus.mk φ) r ∈ (Ω : Set _)
    rw [hr_eq]; exact x.2
  have hx_eq : qU ⟨r, hr⟩ = x := Subtype.ext hr_eq
  subst hx_eq
  have hu_fd (v : TubeCoord 1) : ⟪u, fderiv ℝ σ_lift r v⟫_ℝ = 0 := by
    obtain ⟨w, hw⟩ := (hrange_eq ⟨r, hr⟩).1 v
    rw [hw]
    exact hu_orth w
  simpa only [qU, hn_base_eq r hr, n_lift, w_cross] using
    unit_eq_inner_smul_cross_norm (hv_li r hr) hu1 (hu_fd e₀) (hu_fd e₁)

private lemma exists_orientedHypersurface_of_tube1_immersion
    {γ : ℝ → ℝ³}
    {φ : EuclideanSpace ℝ (Fin 1) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 1))⟯ EuclideanSpace ℝ (Fin 1)}
    (hφ_id : ∀ u, φ u = u)
    {Ω : TopologicalSpace.Opens (SmoothMappingTorus φ)}
    (σ₀ : ImmersedHypersurfaceAlong (tubeModel 1) Ω I3 ℝ³ γ)
    (hloc : IsLineOfCurvature σ₀) :
    ∃ σ : OrientedHypersurface (tubeModel 1) Ω I3 ℝ³,
      σ.toFun = σ₀.toFun ∧
      IsLineOfCurvature (σ.alongCurve σ₀.curveIn σ₀.contMDiff_curveIn) := by
  obtain ⟨n_base, hn_base_sm, hn_base_norm, hn_base_orth, hn_unique⟩ :=
    exists_smooth_unitNormal_of_tube1_immersion hφ_id σ₀
  let u_along : ℝ → ℝ³ := fun t ↦ tangentSpaceCastModel I3 (γ t) (σ₀.unitNormalAlong t)
  let sgn_fun : ℝ → ℝ := fun t ↦ ⟪u_along t, n_base (σ₀.curveIn t)⟫_ℝ
  have hcast_mod : ∀ (p q : ℝ³) (hpq : p = q) (z : TangentSpace I3 p),
      tangentSpaceCastModel I3 q (tangentSpaceCast I3 p q z) =
        tangentSpaceCastModel I3 p z := by
    rintro p q rfl z
    exact congrArg (tangentSpaceCastModel I3 p) (eq_of_heq (TauCeti.heq_tangentSpaceCast rfl z))
  have hpm_and_eq (t : ℝ) : (sgn_fun t = 1 ∨ sgn_fun t = -1) ∧
      u_along t = sgn_fun t • n_base (σ₀.curveIn t) := by
    have hu1 : ‖u_along t‖ = 1 := by
      rw [← norm_tangentSpaceCastModel_model, σ₀.norm_unitNormalAlong t]
    have hu_orth (w : TangentSpace (tubeModel 1) (σ₀.curveIn t)) :
        ⟪u_along t, tangentSpaceCastModel I3 (σ₀.toFun (σ₀.curveIn t))
          (mfderiv (tubeModel 1) I3 σ₀.toFun (σ₀.curveIn t) w)⟫_ℝ = 0 := by
      have hinner := σ₀.inner_unitNormalAlong_mfderiv t w
      rw [inner_tangentSpaceCastModel_model] at hinner
      have hpt : σ₀.toFun (σ₀.curveIn t) = γ t := congrFun σ₀.comp_curveIn t
      rw [hcast_mod _ _ hpt] at hinner
      exact hinner
    exact hn_unique (σ₀.curveIn t) (u_along t) hu1 hu_orth
  have hu_cont : Continuous u_along := by
    have hsm : ContMDiff 𝓘(ℝ, ℝ) ((I3).prod I3) ∞
        ((tangentBundleModelSpaceHomeomorph I3) ∘
          fun t ↦ TotalSpace.mk' ℝ³ (γ t) (σ₀.unitNormalAlong t)) :=
      (contMDiff_tangentBundleModelSpaceHomeomorph (I := I3)).comp
        σ₀.smooth_unitNormalAlong.contMDiff
    exact (continuous_snd.comp hsm.continuous)
  have hsgn_cont : Continuous sgn_fun :=
    hu_cont.inner (hn_base_sm.comp σ₀.contMDiff_curveIn).continuous
  let ε : ℝ := sgn_fun 0
  have hε_pm : ε = 1 ∨ ε = -1 := (hpm_and_eq 0).1
  have hε_abs : |ε| = 1 := by rcases hε_pm with h | h <;> simp [h]
  have hsgn_const (t : ℝ) : sgn_fun t = ε :=
    eq_const_of_continuous_val_pm_one hsgn_cont (fun s ↦ (hpm_and_eq s).1) t
  have hε_n_sm : ContMDiff (tubeModel 1) I3 ∞ (fun x ↦ ε • n_base x) :=
    ((ε • ContinuousLinearMap.id ℝ ℝ³).contDiff.contMDiff).comp hn_base_sm
  let σ : OrientedHypersurface (tubeModel 1) Ω I3 ℝ³ :=
    { toFun := σ₀.toFun
      contMDiff_toFun := σ₀.contMDiff_toFun
      injective_mfderiv := σ₀.injective_mfderiv
      finrank_add_one := σ₀.finrank_add_one
      unitNormal := fun x ↦ (tangentSpaceCastModel I3 (σ₀.toFun x)).symm (ε • n_base x)
      contMDiff_unitNormal := contMDiff_mk_model_space σ₀.contMDiff_toFun hε_n_sm
      norm_unitNormal := fun x ↦ by
        rw [norm_tangentSpaceCastModel_model, ContinuousLinearEquiv.apply_symm_apply, norm_smul,
          Real.norm_eq_abs, hε_abs, hn_base_norm x, one_mul]
      inner_unitNormal_mfderiv := fun x w ↦ by
        rw [inner_tangentSpaceCastModel_model, ContinuousLinearEquiv.apply_symm_apply,
          real_inner_smul_left, hn_base_orth x w, mul_zero] }
  refine ⟨σ, rfl, ?_⟩
  refine isLineOfCurvature_of_eq σ₀.comp_curveIn.symm (fun t ↦ ?_) hloc
  rw [σ.alongCurve_unitNormalAlong]
  change u_along t = tangentSpaceCastModel I3 (σ.toFun (σ₀.curveIn t))
    (σ.unitNormal (σ₀.curveIn t))
  rw [(hpm_and_eq t).2, hsgn_const t]
  simp [σ]

/-- **Theorem 1.2 (`\label{surfaceTHM}`, converse — globally oriented surface)**: if a smooth
unit-speed closed ($\ell$-periodic, $\ell > 0$) curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ with
$\gamma'' \neq 0$ satisfies $\int_0^\ell \tau_\gamma(t)\,dt = 2n\pi$ for some $n \in \mathbb{Z}$,
then there exist an orientable open surface
$\Omega \subseteq \mathrm{SmoothMappingTorus}(\mathrm{id})$ and a genuine globally oriented
surface `OrientedHypersurface (tubeModel 1) Ω I3 ℝ³` containing $\gamma$ as a closed line of
curvature. -/
theorem exists_oriented_surface_lineOfCurvature_euclidean3
    {γ : ℝ → ℝ³} {ℓ : ℝ} (hℓ : 0 < ℓ) (hγ : ContDiff ℝ ∞ γ)
    (hspeed : ∀ t, ‖deriv γ t‖ = 1) (hγp : Function.Periodic γ ℓ)
    (hacc : ∀ t, deriv (deriv γ) t ≠ 0)
    (htotal : ∃ n : ℤ, ∫ t in (0 : ℝ)..ℓ, InnerProductGeometry.frenetTorsion γ t =
      2 * (n : ℝ) * Real.pi) :
    let φ : EuclideanSpace ℝ (Fin 1) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 1))⟯ EuclideanSpace ℝ (Fin 1) :=
      (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1))).toContinuousLinearEquiv.toDiffeomorph
    ∃ (Ω : TopologicalSpace.Opens (SmoothMappingTorus φ)),
      Orientable (tubeModel 1) Ω ∧
      ∃ (σ : OrientedHypersurface (tubeModel 1) Ω I3 ℝ³)
        (γ_S : ℝ → Ω) (hγ_S : ContMDiff 𝓘(ℝ, ℝ) (tubeModel 1) ∞ γ_S),
        σ.toFun ∘ γ_S = γ ∧ Function.Periodic γ_S ℓ ∧
        IsLineOfCurvature (σ.alongCurve γ_S hγ_S) := by
  intro φ
  have htotal_int : ∃ n : ℤ,
      ∫ t in (0 : ℝ)..ℓ, frenetCurveTorsion I3 γ (negBinormalSection γ) t =
        2 * (n : ℝ) * Real.pi := by
    obtain ⟨n, hn⟩ := htotal
    refine ⟨n, ?_⟩
    rw [← hn]
    exact intervalIntegral.integral_congr fun t _ ↦
      frenetCurveTorsion_negBinormalSection hγ hspeed hacc t
  have hraw := exists_orientable_surface_lineOfCurvature_dim_three finrank_euclideanSpace_fin
    hℓ hγp (isFrenetCurveWith_negBinormalSection hγ hspeed hacc)
    (isPeriodicAlong_negBinormalSection hγp) htotal_int
  have hk : Module.finrank ℝ ℝ³ - 2 = 1 := by rw [finrank_euclideanSpace_fin]
  obtain ⟨Ω, hΩ_or, σ₀, hper, hloc⟩ := cast_tube_closed_exists hk hraw
  obtain ⟨σ, hto, hloc'⟩ :=
    exists_orientedHypersurface_of_tube1_immersion (fun _ ↦ rfl) σ₀ hloc
  exact ⟨Ω, hΩ_or, σ, σ₀.curveIn, σ₀.contMDiff_curveIn, by rw [hto]; exact σ₀.comp_curveIn, hper,
    hloc'⟩

end TheoremSurface

end Papers.arxiv_2308_12684
