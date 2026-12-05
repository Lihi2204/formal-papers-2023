module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Pan-Collantes, José A.
   Álvarez-García, "Surfaces associated with first-order ODEs", arXiv:2312.04489,
   https://arxiv.org/abs/2312.04489. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04489.AssociatedMetric

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration

/-!
# Geodesics and Pregeodesics of the Associated Surface

This module formalizes the geodesic and pregeodesic theory of the surface `S = AssocSurface φ hφ`
associated with a first-order planar ODE `du/dx = φ(x, u)` on an open subset `U ⊆ ℝ²` (Section 3,
lines 467–617 of `arXiv:2312.04489`), under standard Lean axioms.

## Main declarations

* `assocGraphCurve`, `inner_curveVelocity_assocGraphCurve_assocVecA`,
  `inner_curveVelocity_assocGraphCurve_assocVecU`,
  `inner_acceleration_assocGraphCurve_assocVecA`,
  `inner_acceleration_assocGraphCurve_assocVecU`, `isGeodesicCurveOn_assocGraphCurve_iff_system`:
  lifted graph curves `γ_f(t) = (t, f t)` on `AssocSurface φ hφ`, their velocity components in the
  orthonormal frame `{A, ∂_u}`, their covariant acceleration components, and the geodesic ODE
  system.
* `graphCurve_isGeodesic_of_isODESolution`, `isGeodesicCurveOn_graphCurve_assoc_iff_deriv_eq`,
  `isGeodesicCurveOn_graphCurve_assoc_iff`, `isGeodesicCurveOn_graphCurve_assoc_iff_of_ne_zero`:
  **Proposition 3.3** (`propGeod`), proving that solutions of `du/dx = φ` lift to geodesics of `S`
  unconditionally, and establishing the converse under `φ_u ≠ 0`.
* `eq_odeVecField_of_isGeodesicVecField_dxForm_eq_one`,
  `geodesicVecField_dxForm_eq_one_ne_odeVecField_when_phi_zero`: **Remark 3.4** uniqueness of `A`
  among geodesic vector fields `V` satisfying `dx(V) = 1` when `φ_u ≠ 0`, together with a genuine
  counterexample on `S` when `φ = 0`.
* `sinODE_geodesic_not_isODESolution`: **Remark 3.5**, showing that for `du/dx = sin x` the graph
  of `f(t) = t - cos t` is a geodesic of `S` that is not a solution of the ODE.
* `isPregeodesicCurveOn_graphCurve_assoc_iff`, `pregeodesicODE_of_isODESolution`:
  **Proposition 3.6** (`pregeodesics`, `eqPregeod`), characterizing pregeodesic graph curves `γ_f`
  by the second-order ODE `f'' = A(φ) - φ_u (f' - φ)³`.
* `one_le_norm_curveVelocity_graphCurve_assoc`, `curveVelocity_graphCurve_assoc_ne_zero`,
  `exists_geodesic_reparam_of_pregeodesicODE`,
  `exists_local_pregeodesic_graphCurve_of_isGeodesicCurveOn`: **Remark 3.7**, proving both the
  unit-speed geodesic arc-length reparametrization of solutions of `eqPregeod` and the local graph
  reparametrization of any geodesic `γ(t) = (a(t), b(t))` with `a'(t₀) ≠ 0`.

## Source correspondence

* Section 3 (`arXiv:2312.04489v4`): Proposition 3.3 (`propGeod`, `tangent`,
  `covDerivPart`, `systGeod`, `eq1`), Remark 3.4, and supplementary pregeodesic/reparametrization
  results.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold Set TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2312_04489

/-! ### Velocity, Covariant Acceleration, and Geodesic System of Graph Curves -/

section GraphCurveKinematics

/-- The graph curve `γ_f(t) = (t, f t)` lifted to the associated surface `AssocSurface φ hφ`,
using a fallback point `p₀ : U` outside the domain. -/
def assocGraphCurve (U : Opens Plane) (p₀ : U) (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (f : ℝ → ℝ) : ℝ → AssocSurface φ hφ :=
  liftCurve (assocMetric φ hφ) (graphCurve U p₀ f)

theorem assocGraphCurve_def (U : Opens Plane) (p₀ : U) (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (f : ℝ → ℝ) :
    assocGraphCurve U p₀ φ hφ f = liftCurve (assocMetric φ hφ) (graphCurve U p₀ f) := by
  rw [assocGraphCurve]

theorem assocGraphCurve_apply (U : Opens Plane) (p₀ : U) (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (f : ℝ → ℝ) (t : ℝ) :
    assocGraphCurve U p₀ φ hφ f t =
      TauCeti.WithMetric.toWithMetric (assocMetric φ hφ) (graphCurve U p₀ f t) := by
  rw [assocGraphCurve_def, liftCurve_apply]

private lemma contDiffOn_deriv_of_isOpen {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hf : ContDiffOn ℝ ∞ f I) : ContDiffOn ℝ ∞ (deriv f) I :=
  (hf.derivWithin hI.uniqueDiffOn (m := ∞) (by simp)).congr fun _ ht ↦
    (derivWithin_of_isOpen hI ht).symm

private lemma contMDiffOn_assocGraphCurve {U : Opens Plane} (p₀ : U) (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {f : ℝ → ℝ} {I : Set ℝ}
    (hf : ContDiffOn ℝ ∞ f I) (hfU : ∀ t ∈ I, mkPlane t (f t) ∈ U) :
    ContMDiffOn 𝓘(ℝ, ℝ) I2 ∞ (assocGraphCurve U p₀ φ hφ f) I := by
  rw [assocGraphCurve_def]
  exact contMDiffOn_liftCurve (assocMetric φ hφ) (contMDiffOn_graphCurve hf hfU)

private lemma assocGraphCurve_ofWithMetric {U : Opens Plane} (p₀ : U) (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {f : ℝ → ℝ} {t : ℝ} (htU : mkPlane t (f t) ∈ U) :
    (assocGraphCurve U p₀ φ hφ f t).ofWithMetric = ⟨mkPlane t (f t), htU⟩ := by
  rw [assocGraphCurve_apply, TauCeti.WithMetric.ofWithMetric_toWithMetric, graphCurve_of_mem htU]

private lemma tangentSpaceCastModel_curveVelocity_graphCurve {U : Opens Plane} (p₀ : U)
    {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f I)
    (hfU : ∀ t ∈ I, mkPlane t (f t) ∈ U) {t : ℝ} (ht : t ∈ I) :
    tangentSpaceCastModel I2 (graphCurve U p₀ f t)
        (TauCeti.Manifold.curveVelocity I2 (graphCurve U p₀ f) t) =
      basisX + deriv f t • basisU := by
  have ht_nhds : I ∈ 𝓝 t := hI.mem_nhds ht
  have hfd : HasDerivAt f (deriv f t) t :=
    ((hf.contDiffAt ht_nhds).differentiableAt (by simp)).hasDerivAt
  have hmk : HasDerivAt (fun r ↦ mkPlane r (f r)) (basisX + deriv f t • basisU) t := by
    refine (((hasFDerivAt_mkPlane t (f t)).comp t
      ((hasDerivAt_id t).hasFDerivAt.prodMk hfd.hasFDerivAt)).hasDerivAt).congr_deriv ?_
    ext i; fin_cases i <;> simp [basisX_def, basisU_def]
  have hval : (Subtype.val ∘ graphCurve U p₀ f) =ᶠ[𝓝 t] fun r ↦ mkPlane r (f r) := by
    filter_upwards [ht_nhds] with r hr; simp [graphCurve_of_mem (hfU r hr)]
  have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) I2 (Subtype.val ∘ graphCurve U p₀ f) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (basisX + deriv f t • basisU)) :=
    hmk.hasFDerivAt.hasMFDerivAt.congr_of_eventuallyEq hval
  have hmd_graph : MDifferentiableAt 𝓘(ℝ, ℝ) I2 (graphCurve U p₀ f) t :=
    ((contMDiffOn_graphCurve hf hfU).contMDiffAt ht_nhds).mdifferentiableAt (by simp)
  have hcomp_eq := mfderiv_comp t
    ((contMDiff_subtype_val (I := I2) (U := U)).mdifferentiableAt one_ne_zero) hmd_graph
  have hvel := DFunLike.congr_fun (hcomp.mfderiv.symm.trans hcomp_eq) (1 : ℝ)
  change (1 : ℝ) • (basisX + deriv f t • basisU) =
      mfderiv I2 I2 (Subtype.val : U → Plane) (graphCurve U p₀ f t)
        (mfderiv 𝓘(ℝ, ℝ) I2 (graphCurve U p₀ f) t (1 : ℝ)) at hvel
  rw [one_smul, TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    ← TauCeti.Manifold.curveVelocity_apply] at hvel
  exact hvel.symm

/-- Velocity of `graphCurve U p₀ f` in `{∂_x, ∂_u}` on an open set `I`:
`γ_f'(t) = ∂_x + f'(t) ∂_u`. -/
theorem curveVelocity_graphCurve_eq {U : Opens Plane} (p₀ : U) {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f I) (hfU : ∀ t ∈ I, mkPlane t (f t) ∈ U)
    {t : ℝ} (ht : t ∈ I) :
    TauCeti.Manifold.curveVelocity I2 (graphCurve U p₀ f) t =
      partialXField U (graphCurve U p₀ f t) +
        deriv f t • partialUField U (graphCurve U p₀ f t) := by
  apply (tangentSpaceCastModel I2 (graphCurve U p₀ f t)).injective
  rw [tangentSpaceCastModel_curveVelocity_graphCurve p₀ hI hf hfU ht, map_add, map_smul,
    partialXField_apply, partialUField_apply]

/-- First component of `γ_f'(t)` in the orthonormal frame `{A, ∂_u}` (`tangent`, line 512):
`⟨γ_f'(t), A(γ_f(t))⟩ = 1`. -/
theorem inner_curveVelocity_assocGraphCurve_assocVecA {U : Opens Plane} (p₀ : U)
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f I) (hfU : ∀ t ∈ I, mkPlane t (f t) ∈ U)
    {t : ℝ} (ht : t ∈ I) :
    ⟪TauCeti.Manifold.curveVelocity I2 (assocGraphCurve U p₀ φ hφ f) t,
      assocVecA φ hφ (assocGraphCurve U p₀ φ hφ f t)⟫_ℝ = 1 := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I2 (graphCurve U p₀ f) t :=
    ((contMDiffOn_graphCurve hf hfU).contMDiffAt (hI.mem_nhds ht)).mdifferentiableAt (by simp)
  rw [assocGraphCurve_def, assocVecA_def, TauCeti.WithMetric.inner_def,
    mfderiv_ofWithMetric_liftVecField, curveVelocity_liftCurve (assocMetric φ hφ) hmd,
    liftCurve_apply, TauCeti.WithMetric.ofWithMetric_toWithMetric,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply, TauCeti.WithMetric.mfderiv_toWithMetric_apply,
    assocMetric_inner_odeVecField_right,
    tangentSpaceCastModel_curveVelocity_graphCurve p₀ hI hf hfU ht]
  simp

/-- Second component of `γ_f'(t)` in the orthonormal frame `{A, ∂_u}` (`tangent`, line 514):
`⟨γ_f'(t), ∂_u(γ_f(t))⟩ = f'(t) - φ(t, f t)`. -/
theorem inner_curveVelocity_assocGraphCurve_assocVecU {U : Opens Plane} (p₀ : U)
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f I) (hfU : ∀ t ∈ I, mkPlane t (f t) ∈ U)
    {t : ℝ} (ht : t ∈ I) :
    ⟪TauCeti.Manifold.curveVelocity I2 (assocGraphCurve U p₀ φ hφ f) t,
      assocVecU φ hφ (assocGraphCurve U p₀ φ hφ f t)⟫_ℝ =
        deriv f t - φ ⟨mkPlane t (f t), hfU t ht⟩ := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I2 (graphCurve U p₀ f) t :=
    ((contMDiffOn_graphCurve hf hfU).contMDiffAt (hI.mem_nhds ht)).mdifferentiableAt (by simp)
  rw [assocGraphCurve_def, assocVecU_def, TauCeti.WithMetric.inner_def,
    mfderiv_ofWithMetric_liftVecField, curveVelocity_liftCurve (assocMetric φ hφ) hmd,
    liftCurve_apply, TauCeti.WithMetric.ofWithMetric_toWithMetric,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply, TauCeti.WithMetric.mfderiv_toWithMetric_apply,
    assocMetric_inner_partialUField_right, odeForm_apply,
    tangentSpaceCastModel_curveVelocity_graphCurve p₀ hI hf hfU ht]
  simp only [coordX_add, coordX_smul, coordX_basisX, coordX_basisU, coordU_add, coordU_smul,
    coordU_basisX, coordU_basisU, graphCurve_of_mem (hfU t ht)]
  ring

/-- Expansion of `γ_f'(t)` in `{A, ∂_u}` (`tangent`, equation (13)):
`γ_f'(t) = A(γ_f(t)) + (f'(t) - φ(t, f t)) ∂_u(γ_f(t))`. -/
theorem curveVelocity_assocGraphCurve_eq {U : Opens Plane} (p₀ : U)
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f I) (hfU : ∀ t ∈ I, mkPlane t (f t) ∈ U)
    {t : ℝ} (ht : t ∈ I) :
    TauCeti.Manifold.curveVelocity I2 (assocGraphCurve U p₀ φ hφ f) t =
      assocVecA φ hφ (assocGraphCurve U p₀ φ hφ f t) +
        (deriv f t - φ ⟨mkPlane t (f t), hfU t ht⟩) •
          assocVecU φ hφ (assocGraphCurve U p₀ φ hφ f t) := by
  have hr := frame_repr (isGlobalOrthonormalFrame_assoc φ hφ) (assocGraphCurve U p₀ φ hφ f t)
    (TauCeti.Manifold.curveVelocity I2 (assocGraphCurve U p₀ φ hφ f) t)
  rwa [inner_curveVelocity_assocGraphCurve_assocVecA p₀ φ hφ hI hf hfU ht,
    inner_curveVelocity_assocGraphCurve_assocVecU p₀ φ hφ hI hf hfU ht, one_smul] at hr

private lemma hasDerivAt_comp_graphCurve {U : Opens Plane} (p₀ : U)
    {ψ : U → ℝ} (hψ : ContMDiff I2 𝓘(ℝ) ∞ ψ) {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f I) (hfU : ∀ t ∈ I, mkPlane t (f t) ∈ U)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun r ↦ ψ (graphCurve U p₀ f r))
      (dirDeriv (partialXField U) ψ ⟨mkPlane t (f t), hfU t ht⟩ +
        deriv f t * dirDeriv (partialUField U) ψ ⟨mkPlane t (f t), hfU t ht⟩) t := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I2 (graphCurve U p₀ f) t :=
    ((contMDiffOn_graphCurve hf hfU).contMDiffAt (hI.mem_nhds ht)).mdifferentiableAt (by simp)
  refine (TauCeti.Manifold.hasDerivAt_comp_curve
    (hψ.mdifferentiable (by simp) (graphCurve U p₀ f t))
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd)).congr_deriv ?_
  rw [curveVelocity_graphCurve_eq p₀ hI hf hfU ht, map_add, map_smul, smul_eq_mul,
    ← dirDeriv_def, ← dirDeriv_def, graphCurve_of_mem (hfU t ht)]

private lemma contMDiffOn_curveVelocity_assocGraphCurve {U : Opens Plane} (p₀ : U)
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f I) (hfU : ∀ t ∈ I, mkPlane t (f t) ∈ U) :
    let γ := assocGraphCurve U p₀ φ hφ f
    ContMDiffOn 𝓘(ℝ, ℝ) I2.tangent ∞
      (fun t ↦ TotalSpace.mk' Plane (γ t) (TauCeti.Manifold.curveVelocity I2 γ t)) I := by
  refine ((contMDiffOn_assocGraphCurve p₀ φ hφ hf hfU).contMDiffOn_curveVelocityLiftWithin
    (m := ∞) (by simp) hI.uniqueMDiffOn).congr fun t ht ↦ ?_
  rw [TauCeti.Manifold.curveVelocityLiftWithin_apply,
    TauCeti.Manifold.curveVelocityWithin_of_mem_nhds (hI.mem_nhds ht)]

/-- First component of `∇_{γ_f'} γ_f'` in `{A, ∂_u}` (`covDerivPart`, line 520):
`⟨∇_{γ_f'(t)} γ_f'(t), A(γ_f(t))⟩ = -φ_u(t, f t) (f'(t) - φ(t, f t))²`. -/
theorem inner_acceleration_assocGraphCurve_assocVecA {U : Opens Plane} (p₀ : U)
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f I) (hfU : ∀ t ∈ I, mkPlane t (f t) ∈ U)
    {t : ℝ} (ht : t ∈ I) :
    let γ := assocGraphCurve U p₀ φ hφ f
    ⟪CovariantDerivative.acceleration
        (CovariantDerivative.leviCivitaConnection I2 (AssocSurface φ hφ)) γ t,
      assocVecA φ hφ (γ t)⟫_ℝ =
        -dirDeriv (partialUField U) φ ⟨mkPlane t (f t), hfU t ht⟩ *
          (deriv f t - φ ⟨mkPlane t (f t), hfU t ht⟩) ^ 2 := by
  intro γ
  have hc1 := (alongCurve_components (isGlobalOrthonormalFrame_assoc φ hφ) hI
    (contMDiffOn_assocGraphCurve p₀ φ hφ hf hfU)
    (contMDiffOn_curveVelocity_assocGraphCurve p₀ φ hφ hI hf hfU) ht).1
  dsimp only at hc1
  have hy₁_ev : (fun r ↦ ⟪TauCeti.Manifold.curveVelocity I2 γ r, assocVecA φ hφ (γ r)⟫_ℝ) =ᶠ[𝓝 t]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [hI.mem_nhds ht] with r hr
    exact inner_curveVelocity_assocGraphCurve_assocVecA p₀ φ hφ hI hf hfU hr
  rw [CovariantDerivative.acceleration_def, hc1, hy₁_ev.deriv_eq, deriv_const, T12_1_assoc,
    T12_2_assoc, assocGraphCurve_ofWithMetric p₀ φ hφ (hfU t ht),
    inner_curveVelocity_assocGraphCurve_assocVecA p₀ φ hφ hI hf hfU ht,
    inner_curveVelocity_assocGraphCurve_assocVecU p₀ φ hφ hI hf hfU ht]
  ring

/-- Second component of `∇_{γ_f'} γ_f'` in `{A, ∂_u}` (`covDerivPart`, line 521):
`⟨∇_{γ_f'(t)} γ_f'(t), ∂_u(γ_f(t))⟩ = f''(t) - A(φ)(t, f t) = f''(t) - φ_x - φ φ_u`. -/
theorem inner_acceleration_assocGraphCurve_assocVecU {U : Opens Plane} (p₀ : U)
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f I) (hfU : ∀ t ∈ I, mkPlane t (f t) ∈ U)
    {t : ℝ} (ht : t ∈ I) :
    let γ := assocGraphCurve U p₀ φ hφ f
    ⟪CovariantDerivative.acceleration
        (CovariantDerivative.leviCivitaConnection I2 (AssocSurface φ hφ)) γ t,
      assocVecU φ hφ (γ t)⟫_ℝ =
        deriv (deriv f) t - dirDeriv (odeVecField φ) φ ⟨mkPlane t (f t), hfU t ht⟩ := by
  intro γ
  have hc2 := (alongCurve_components (isGlobalOrthonormalFrame_assoc φ hφ) hI
    (contMDiffOn_assocGraphCurve p₀ φ hφ hf hfU)
    (contMDiffOn_curveVelocity_assocGraphCurve p₀ φ hφ hI hf hfU) ht).2
  dsimp only at hc2
  have hy₂_ev : (fun r ↦ ⟪TauCeti.Manifold.curveVelocity I2 γ r, assocVecU φ hφ (γ r)⟫_ℝ) =ᶠ[𝓝 t]
      fun r ↦ deriv f r - φ (graphCurve U p₀ f r) := by
    filter_upwards [hI.mem_nhds ht] with r hr
    rw [inner_curveVelocity_assocGraphCurve_assocVecU p₀ φ hφ hI hf hfU hr,
      graphCurve_of_mem (hfU r hr)]
  have hdf' : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
    (((contDiffOn_deriv_of_isOpen hI hf).contDiffAt (hI.mem_nhds ht)).differentiableAt
      (by simp)).hasDerivAt
  have hy₂_d : deriv (fun r ↦ ⟪TauCeti.Manifold.curveVelocity I2 γ r, assocVecU φ hφ (γ r)⟫_ℝ) t =
      deriv (deriv f) t -
        (dirDeriv (partialXField U) φ ⟨mkPlane t (f t), hfU t ht⟩ +
          deriv f t * dirDeriv (partialUField U) φ ⟨mkPlane t (f t), hfU t ht⟩) := by
    rw [hy₂_ev.deriv_eq]
    exact (hdf'.sub (hasDerivAt_comp_graphCurve p₀ hφ hI hf hfU ht)).deriv
  rw [CovariantDerivative.acceleration_def, hc2, hy₂_d, T12_1_assoc, T12_2_assoc,
    assocGraphCurve_ofWithMetric p₀ φ hφ (hfU t ht),
    inner_curveVelocity_assocGraphCurve_assocVecA p₀ φ hφ hI hf hfU ht,
    inner_curveVelocity_assocGraphCurve_assocVecU p₀ φ hφ hI hf hfU ht, dirDeriv_odeVecField]
  ring

/-- Geodesic ODE system characterization for `γ_f` (`systGeod`, lines 541–546): on an open set
`I`, `γ_f` is a geodesic of `AssocSurface φ hφ` if and only if
`φ_u (f'(t) - φ)² = 0` and `f''(t) - φ φ_u - φ_x = 0` for all `t ∈ I`. -/
theorem isGeodesicCurveOn_assocGraphCurve_iff_system {U : Opens Plane} (p₀ : U)
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f I) (hfU : ∀ t ∈ I, mkPlane t (f t) ∈ U) :
    TauCeti.Manifold.IsGeodesicCurveOn I2 (assocGraphCurve U p₀ φ hφ f) I ↔
      ∀ t (ht : t ∈ I),
        dirDeriv (partialUField U) φ ⟨mkPlane t (f t), hfU t ht⟩ *
          (deriv f t - φ ⟨mkPlane t (f t), hfU t ht⟩) ^ 2 = 0 ∧
        deriv (deriv f) t - φ ⟨mkPlane t (f t), hfU t ht⟩ *
          dirDeriv (partialUField U) φ ⟨mkPlane t (f t), hfU t ht⟩ -
          dirDeriv (partialXField U) φ ⟨mkPlane t (f t), hfU t ht⟩ = 0 := by
  let γ := assocGraphCurve U p₀ φ hφ f
  rw [isGeodesicCurveOn_iff_isPregeodesicCurveOn_zero hI]
  constructor
  · rintro ⟨_, hacc⟩ t ht
    have ha1 := inner_acceleration_assocGraphCurve_assocVecA p₀ φ hφ hI hf hfU ht
    have ha2 := inner_acceleration_assocGraphCurve_assocVecU p₀ φ hφ hI hf hfU ht
    dsimp only at ha1 ha2
    rw [hacc t ht, inner_zero_left] at ha1 ha2
    rw [dirDeriv_odeVecField] at ha2
    exact ⟨by linarith, by linarith⟩
  · refine fun hsys ↦ ⟨contMDiffOn_assocGraphCurve p₀ φ hφ hf hfU, fun t ht ↦ ?_⟩
    obtain ⟨hs1, hs2⟩ := hsys t ht
    have ha1 := inner_acceleration_assocGraphCurve_assocVecA p₀ φ hφ hI hf hfU ht
    have ha2 := inner_acceleration_assocGraphCurve_assocVecU p₀ φ hφ hI hf hfU ht
    dsimp only at ha1 ha2
    rw [dirDeriv_odeVecField] at ha2
    have hz1 : ⟪CovariantDerivative.acceleration
        (CovariantDerivative.leviCivitaConnection I2 (AssocSurface φ hφ)) γ t,
        assocVecA φ hφ (γ t)⟫_ℝ = 0 := by linarith
    have hz2 : ⟪CovariantDerivative.acceleration
        (CovariantDerivative.leviCivitaConnection I2 (AssocSurface φ hφ)) γ t,
        assocVecU φ hφ (γ t)⟫_ℝ = 0 := by linarith
    rw [frame_repr (isGlobalOrthonormalFrame_assoc φ hφ) (γ t) (CovariantDerivative.acceleration
      (CovariantDerivative.leviCivitaConnection I2 (AssocSurface φ hφ)) γ t),
      hz1, hz2, zero_smul, zero_smul, add_zero]

end GraphCurveKinematics

/-! ### Proposition 3.3, Remark 3.4, and Remark 3.5: Geodesics vs. ODE Solutions -/

section GeodesicsAndODESolutions

private lemma deriv_deriv_eq_of_deriv_eq {U : Opens Plane} (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f I) (hfU : ∀ t ∈ I, mkPlane t (f t) ∈ U)
    (hode : ∀ t (ht : t ∈ I), deriv f t = φ ⟨mkPlane t (f t), hfU t ht⟩)
    {t : ℝ} (ht : t ∈ I) :
    deriv (deriv f) t =
      dirDeriv (partialXField U) φ ⟨mkPlane t (f t), hfU t ht⟩ +
        φ ⟨mkPlane t (f t), hfU t ht⟩ *
          dirDeriv (partialUField U) φ ⟨mkPlane t (f t), hfU t ht⟩ := by
  let p₀ : U := ⟨mkPlane t (f t), hfU t ht⟩
  have hderiv_ev : deriv f =ᶠ[𝓝 t] fun r ↦ φ (graphCurve U p₀ f r) := by
    filter_upwards [hI.mem_nhds ht] with r hr
    rw [hode r hr, graphCurve_of_mem (hfU r hr)]
  rw [hderiv_ev.deriv_eq, (hasDerivAt_comp_graphCurve p₀ hφ hI hf hfU ht).deriv, hode t ht]

/-- Forward direction of **Proposition 3.3** (`propGeod`, lines 525–538), unconditional on `φ_u`:
every solution `f` of `du/dx = φ(x, u)` on `I` yields a geodesic graph curve `γ_f` on the
associated surface `AssocSurface φ hφ`. -/
theorem graphCurve_isGeodesic_of_isODESolution {U : Opens Plane} (p₀ : U)
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {f : ℝ → ℝ} {I : Set ℝ}
    (hsol : IsODESolution φ f I) :
    TauCeti.Manifold.IsGeodesicCurveOn I2
      (liftCurve (assocMetric φ hφ) (graphCurve U p₀ f)) I := by
  rw [← assocGraphCurve_def,
    isGeodesicCurveOn_assocGraphCurve_iff_system p₀ φ hφ hsol.isOpen hsol.contDiffOn hsol.mapsTo]
  intro t ht
  have hf' : deriv f t = φ ⟨mkPlane t (f t), hsol.mapsTo t ht⟩ :=
    hsol.deriv_eq t ht (hsol.mapsTo t ht)
  have hf'' := deriv_deriv_eq_of_deriv_eq φ hφ hsol.isOpen hsol.contDiffOn hsol.mapsTo
    (fun r hr ↦ hsol.deriv_eq r hr (hsol.mapsTo r hr)) ht
  exact ⟨by rw [hf', sub_self]; ring, by linarith⟩

/-- Pointwise ODE equivalence of **Proposition 3.3** (`propGeod`, lines 468–554) on any open
parameter set `I`: when `φ_u(t, f t) ≠ 0` along `(t, f t)`, `γ_f` is a geodesic of
`AssocSurface φ hφ` on `I` if and only if `f'(t) = φ(t, f t)` for all `t ∈ I`. -/
theorem isGeodesicCurveOn_graphCurve_assoc_iff_deriv_eq {U : Opens Plane} (p₀ : U)
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f I) (hfU : ∀ t ∈ I, mkPlane t (f t) ∈ U)
    (hφu : ∀ t (ht : t ∈ I), dirDeriv (partialUField U) φ ⟨mkPlane t (f t), hfU t ht⟩ ≠ 0) :
    TauCeti.Manifold.IsGeodesicCurveOn I2
        (liftCurve (assocMetric φ hφ) (graphCurve U p₀ f)) I ↔
      ∀ t (ht : t ∈ I), deriv f t = φ ⟨mkPlane t (f t), hfU t ht⟩ := by
  rw [← assocGraphCurve_def, isGeodesicCurveOn_assocGraphCurve_iff_system p₀ φ hφ hI hf hfU]
  constructor
  · intro hsys t ht
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hsys t ht).1).resolve_left
      (hφu t ht)))
  · intro hode t ht
    have hf'' := deriv_deriv_eq_of_deriv_eq φ hφ hI hf hfU hode ht
    exact ⟨by rw [hode t ht, sub_self]; ring, by linarith⟩

/-- **Proposition 3.3** (`propGeod`, lines 468–554): on an open interval `I`, for a smooth
function `f` mapping into `U` along which `φ_u ≠ 0`, the lifted graph curve `γ_f` is a geodesic of
`AssocSurface φ hφ` on `I` if and only if `f` is a solution of `du/dx = φ(x, u)` on `I`. -/
theorem isGeodesicCurveOn_graphCurve_assoc_iff {U : Opens Plane} (p₀ : U)
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hI_ord : I.OrdConnected) (hf : ContDiffOn ℝ ∞ f I)
    (hfU : ∀ t ∈ I, mkPlane t (f t) ∈ U)
    (hφu : ∀ t (ht : t ∈ I), dirDeriv (partialUField U) φ ⟨mkPlane t (f t), hfU t ht⟩ ≠ 0) :
    TauCeti.Manifold.IsGeodesicCurveOn I2
        (liftCurve (assocMetric φ hφ) (graphCurve U p₀ f)) I ↔
      IsODESolution φ f I := by
  rw [isGeodesicCurveOn_graphCurve_assoc_iff_deriv_eq p₀ φ hφ hI hf hfU hφu]
  refine ⟨fun hode ↦ ⟨hI, hI_ord, hf, hfU, fun t ht _ ↦ hode t ht⟩,
    fun hsol t ht ↦ hsol.deriv_eq t ht (hfU t ht)⟩

/-- Global `φ_u ≠ 0` specialization of **Proposition 3.3** (`propGeod`). -/
theorem isGeodesicCurveOn_graphCurve_assoc_iff_of_ne_zero {U : Opens Plane} (p₀ : U)
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (hφu : ∀ p : U, dirDeriv (partialUField U) φ p ≠ 0)
    {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hI_ord : I.OrdConnected)
    (hf : ContDiffOn ℝ ∞ f I) (hfU : ∀ t ∈ I, mkPlane t (f t) ∈ U) :
    TauCeti.Manifold.IsGeodesicCurveOn I2
        (liftCurve (assocMetric φ hφ) (graphCurve U p₀ f)) I ↔
      IsODESolution φ f I :=
  isGeodesicCurveOn_graphCurve_assoc_iff p₀ φ hφ hI hI_ord hf hfU fun _ _ ↦ hφu _

/-- **Remark 3.4** (uniqueness under `φ_u ≠ 0`, lines 555–559): if `φ_u ≠ 0` everywhere on `U`,
then `A = odeVecField φ` is the unique vector field `V` on `U` whose lift to `AssocSurface φ hφ` is
a geodesic vector field and satisfies `dx(V) = 1`. -/
theorem eq_odeVecField_of_isGeodesicVecField_dxForm_eq_one {U : Opens Plane}
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (hφu : ∀ p : U, dirDeriv (partialUField U) φ p ≠ 0)
    {V : Π p : U, TangentSpace I2 p}
    (hV_geod : IsGeodesicVecField (AssocSurface φ hφ) (liftVecField (assocMetric φ hφ) V))
    (hV_dx : ∀ p : U, (dxForm U).1 p ![V p] = 1) :
    V = odeVecField φ := by
  let g := assocMetric φ hφ
  let V_S := liftVecField g V
  let hF := isGlobalOrthonormalFrame_assoc φ hφ
  have hx₁_fun : (fun q : AssocSurface φ hφ ↦ ⟪V_S q, assocVecA φ hφ q⟫_ℝ) = fun _ ↦ (1 : ℝ) := by
    funext q
    rw [show V_S q = liftVecField g V q from rfl, assocVecA_def, inner_liftVecField,
      assocMetric_inner_odeVecField_right, ← dxForm_apply, hV_dx]
  funext p
  let q : AssocSurface φ hφ := TauCeti.WithMetric.toWithMetric g p
  have hc1 := (covDerivVec_components hF hV_geod.smooth hV_geod.smooth q).1
  dsimp only at hc1
  have hcov0 : covDerivVec V_S V_S q = 0 := by
    rw [covDerivVec_apply]; exact hV_geod.covDeriv_self_eq_zero q
  have hq_of : q.ofWithMetric = p := TauCeti.WithMetric.ofWithMetric_toWithMetric g p
  rw [hcov0, inner_zero_left, hx₁_fun, mvfderiv_const (c := (1 : ℝ)), zero_apply,
    T12_1_assoc, T12_2_assoc, hq_of] at hc1
  have hx₂_zero : ⟪V_S q, assocVecU φ hφ q⟫_ℝ = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith :
      dirDeriv (partialUField U) φ p * ⟪V_S q, assocVecU φ hφ q⟫_ℝ ^ 2 = 0)).resolve_left (hφu p))
  have hVS_eq : V_S q = assocVecA φ hφ q := by
    have hr := frame_repr hF q (V_S q)
    rwa [congrFun hx₁_fun q, hx₂_zero, one_smul, zero_smul, add_zero] at hr
  have hpush := congrArg
    (mfderiv I2 I2 (TauCeti.WithMetric.ofWithMetric : AssocSurface φ hφ → U) q) hVS_eq
  rwa [show V_S q = liftVecField g V q from rfl, assocVecA_def,
    mfderiv_ofWithMetric_liftVecField, mfderiv_ofWithMetric_liftVecField, hq_of] at hpush

/-- Counterexample for **Remark 3.4** when `φ_u = 0`: on `U = ⊤` (`ℝ²`) with `φ = 0`, the vector
field `V = ∂_x + ∂_u` lifts to a geodesic vector field on `AssocSurface` satisfying both
`dx(V) = 1` and `g(∂_x, V) = 1`, yet `V ≠ A = ∂_x`. -/
theorem geodesicVecField_dxForm_eq_one_ne_odeVecField_when_phi_zero :
    let U : Opens Plane := ⊤
    let φ₀ : U → ℝ := fun _ ↦ 0
    let V : Π p : U, TangentSpace I2 p := fun p ↦ partialXField U p + partialUField U p
    IsGeodesicVecField (AssocSurface φ₀ contMDiff_const)
      (liftVecField (assocMetric φ₀ contMDiff_const) V) ∧
    (∀ p : U, (dxForm U).1 p ![V p] = 1) ∧
    (∀ p : U, (assocMetric φ₀ contMDiff_const).inner p (partialXField U p) (V p) = 1) ∧
    V ≠ odeVecField φ₀ := by
  intro U φ₀ V
  let g := assocMetric φ₀ contMDiff_const
  let hF := isGlobalOrthonormalFrame_assoc φ₀ contMDiff_const
  let V_S := liftVecField g V
  have hVS_sm : ContMDiff I2 I2.tangent ∞
      (fun q : AssocSurface φ₀ contMDiff_const ↦
        (V_S q : TangentBundle I2 (AssocSurface φ₀ contMDiff_const))) :=
    contMDiff_liftVecField g ((contMDiff_partialXField U).add_section (contMDiff_partialUField U))
  have hx₁ : (fun q : AssocSurface φ₀ contMDiff_const ↦ ⟪V_S q, assocVecA φ₀ contMDiff_const q⟫_ℝ) =
      fun _ ↦ (1 : ℝ) := funext fun q ↦ by
    rw [show V_S q = liftVecField g V q from rfl, assocVecA_def, inner_liftVecField,
      assocMetric_inner_odeVecField_right]; simp [V]
  have hx₂ : (fun q : AssocSurface φ₀ contMDiff_const ↦ ⟪V_S q, assocVecU φ₀ contMDiff_const q⟫_ℝ) =
      fun _ ↦ (1 : ℝ) := funext fun q ↦ by
    rw [show V_S q = liftVecField g V q from rfl, assocVecU_def, inner_liftVecField,
      assocMetric_inner_partialUField_right, odeForm_apply]; simp [V, φ₀]
  have hgeod : IsGeodesicVecField (AssocSurface φ₀ contMDiff_const) V_S := by
    refine ⟨hVS_sm, fun q ↦ ?_⟩
    obtain ⟨hc1, hc2⟩ := covDerivVec_components hF hVS_sm hVS_sm q
    dsimp only at hc1 hc2
    have hT2 : dirDeriv (partialUField U) φ₀ q.ofWithMetric = 0 :=
      dirDeriv_const (partialUField U) (0 : ℝ) q.ofWithMetric
    rw [hx₁, mvfderiv_const (c := (1 : ℝ)), zero_apply, T12_1_assoc, T12_2_assoc, hT2,
      congrFun hx₁ q, congrFun hx₂ q] at hc1
    rw [hx₂, mvfderiv_const (c := (1 : ℝ)), zero_apply, T12_1_assoc, T12_2_assoc, hT2,
      congrFun hx₁ q, congrFun hx₂ q] at hc2
    have hz1 : ⟪covDerivVec V_S V_S q, assocVecA φ₀ contMDiff_const q⟫_ℝ = 0 := by linarith
    have hz2 : ⟪covDerivVec V_S V_S q, assocVecU φ₀ contMDiff_const q⟫_ℝ = 0 := by linarith
    have h0 : covDerivVec V_S V_S q = 0 := by
      rw [frame_repr hF q (covDerivVec V_S V_S q), hz1, hz2, zero_smul, zero_smul, add_zero]
    rwa [covDerivVec_apply] at h0
  refine ⟨hgeod, fun p ↦ by simp [V], fun p ↦ by rw [assocMetric_inner]; simp [V, φ₀], ?_⟩
  intro heq
  let p₀ : U := ⟨0, trivial⟩
  have hp := congrArg (fun W : Π p : U, TangentSpace I2 p ↦
    coordU (tangentSpaceCastModel I2 p₀ (W p₀))) heq
  simp [V, φ₀, odeVecField_def] at hp

/-- **Remark 3.5** (lines 561–567): for the degenerate ODE `du/dx = sin x` (`φ_u = 0`) on `ℝ²`,
the smooth function `f(t) = t - cos t` defines a geodesic `γ_f` on `AssocSurface`, yet `f` is not
a solution of `du/dx = sin x`. -/
theorem sinODE_geodesic_not_isODESolution :
    let U : Opens Plane := ⊤
    let p₀ : U := ⟨0, trivial⟩
    let φ : U → ℝ := fun p ↦ Real.sin (coordX p.1)
    have hφ : ContMDiff I2 𝓘(ℝ) ∞ φ :=
      Real.contDiff_sin.contMDiff.comp (contMDiff_coordX U)
    let f : ℝ → ℝ := fun t ↦ t - Real.cos t
    TauCeti.Manifold.IsGeodesicCurveOn I2
      (liftCurve (assocMetric φ hφ) (graphCurve U p₀ f)) univ ∧
    ¬ IsODESolution φ f univ := by
  intro U p₀ φ hφ f
  have hf_sm : ContDiffOn ℝ ∞ f univ := (contDiff_id.sub Real.contDiff_cos).contDiffOn
  have hfU : ∀ t ∈ (univ : Set ℝ), mkPlane t (f t) ∈ U := fun _ _ ↦ trivial
  have hdf_eq : deriv f = fun t ↦ 1 + Real.sin t := funext fun t ↦
    (((hasDerivAt_id' t).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)).deriv
  have hd2f (t : ℝ) : deriv (deriv f) t = Real.cos t := by
    rw [hdf_eq]; exact ((Real.hasDerivAt_sin t).const_add (1 : ℝ)).deriv
  let L₀ : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hφ_fderiv (q : Plane) :
      HasFDerivAt (fun z : Plane ↦ Real.sin (coordX z)) (Real.cos (coordX q) • L₀) q := by
    refine ((Real.hasDerivAt_sin (coordX q)).hasFDerivAt.comp q L₀.hasFDerivAt).congr_fderiv ?_
    ext v; simp [ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm]
  have hφ_u (p : U) : dirDeriv (partialUField U) φ p = 0 := by
    have hd := dirDeriv_comp_val (U := U) basisU (f := fun z : Plane ↦ Real.sin (coordX z))
      (p := p) (hφ_fderiv p.1).differentiableAt
    change dirDeriv (partialUField U) φ p = _ at hd
    rw [hd, (hφ_fderiv p.1).fderiv]; simp [L₀]
  have hφ_x (p : U) : dirDeriv (partialXField U) φ p = Real.cos (coordX p.1) := by
    have hd := dirDeriv_comp_val (U := U) basisX (f := fun z : Plane ↦ Real.sin (coordX z))
      (p := p) (hφ_fderiv p.1).differentiableAt
    change dirDeriv (partialXField U) φ p = _ at hd
    rw [hd, (hφ_fderiv p.1).fderiv]; simp [L₀]
  refine ⟨?_, ?_⟩
  · rw [← assocGraphCurve_def,
      isGeodesicCurveOn_assocGraphCurve_iff_system p₀ φ hφ isOpen_univ hf_sm hfU]
    intro t _
    rw [hφ_u, hφ_x, hd2f, coordX_mkPlane]
    exact ⟨by ring, by ring⟩
  · intro hsol
    have h0 := hsol.deriv_eq 0 (mem_univ 0) trivial
    rw [hdf_eq] at h0; dsimp only [φ] at h0
    rw [coordX_mkPlane, Real.sin_zero, add_zero] at h0
    exact one_ne_zero h0

end GeodesicsAndODESolutions

/-! ### Proposition 3.6 and Remark 3.7: Pregeodesic ODE and Reparametrizations -/

section PregeodesicsAndReparametrization

/-- Every solution `f` of the first-order ODE `du/dx = φ(x, u)` satisfies the second-order
pregeodesic ODE `f'' = A(φ) - φ_u (f' - φ)³` (`eqPregeod`, lines 582–586). -/
theorem pregeodesicODE_of_isODESolution {U : Opens Plane} (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {f : ℝ → ℝ} {I : Set ℝ} (hsol : IsODESolution φ f I)
    {t : ℝ} (ht : t ∈ I) :
    let pt : U := ⟨mkPlane t (f t), hsol.mapsTo t ht⟩
    deriv (deriv f) t =
      dirDeriv (odeVecField φ) φ pt -
        dirDeriv (partialUField U) φ pt * (deriv f t - φ pt) ^ 3 := by
  intro pt
  have hf' : deriv f t = φ pt := hsol.deriv_eq t ht (hsol.mapsTo t ht)
  have hf'' := deriv_deriv_eq_of_deriv_eq φ hφ hsol.isOpen hsol.contDiffOn hsol.mapsTo
    (fun r hr ↦ hsol.deriv_eq r hr (hsol.mapsTo r hr)) ht
  rw [hf'', hf', sub_self, dirDeriv_odeVecField]
  ring

/-- **Proposition 3.6** (`pregeodesics`, `eqPregeod`, lines 570–607): for an open set `I` and a
smooth function `f : ℝ → ℝ` on `I` with `(t, f t) ∈ U` on `I`, the lifted graph curve `γ_f` is a
pregeodesic of `AssocSurface φ hφ` on `I` if and only if `f` satisfies the second-order ODE
`f''(t) = A(φ)(t, f t) - φ_u(t, f t) (f'(t) - φ(t, f t))³` for all `t ∈ I`. -/
theorem isPregeodesicCurveOn_graphCurve_assoc_iff {U : Opens Plane} (p₀ : U)
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f I) (hfU : ∀ t ∈ I, mkPlane t (f t) ∈ U) :
    IsPregeodesicCurveOn (AssocSurface φ hφ)
        (liftCurve (assocMetric φ hφ) (graphCurve U p₀ f)) I ↔
      ∀ t (ht : t ∈ I),
        deriv (deriv f) t =
          dirDeriv (odeVecField φ) φ ⟨mkPlane t (f t), hfU t ht⟩ -
            dirDeriv (partialUField U) φ ⟨mkPlane t (f t), hfU t ht⟩ *
              (deriv f t - φ ⟨mkPlane t (f t), hfU t ht⟩) ^ 3 := by
  rw [← assocGraphCurve_def]
  let γ := assocGraphCurve U p₀ φ hφ f
  let hF := isGlobalOrthonormalFrame_assoc φ hφ
  constructor
  · rintro ⟨_, _, σ, _, hσ⟩ t ht
    have ha1 := inner_acceleration_assocGraphCurve_assocVecA p₀ φ hφ hI hf hfU ht
    have ha2 := inner_acceleration_assocGraphCurve_assocVecU p₀ φ hφ hI hf hfU ht
    dsimp only at ha1 ha2
    rw [hσ t ht, real_inner_smul_left,
      inner_curveVelocity_assocGraphCurve_assocVecA p₀ φ hφ hI hf hfU ht, mul_one] at ha1
    rw [hσ t ht, real_inner_smul_left,
      inner_curveVelocity_assocGraphCurve_assocVecU p₀ φ hφ hI hf hfU ht, ha1] at ha2
    linarith
  · intro hode
    let σ : ℝ → ℝ := fun t ↦
      -dirDeriv (partialUField U) φ (graphCurve U p₀ f t) *
        (deriv f t - φ (graphCurve U p₀ f t)) ^ 2
    have hγ₀_sm : ContMDiffOn 𝓘(ℝ, ℝ) I2 ∞ (graphCurve U p₀ f) I :=
      contMDiffOn_graphCurve hf hfU
    have hφu_sm : ContDiffOn ℝ ∞
        (fun t ↦ dirDeriv (partialUField U) φ (graphCurve U p₀ f t)) I :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiff_dirDeriv (contMDiff_partialUField U) (by simpa using hφ)).comp_contMDiffOn
          hγ₀_sm)
    have hφ_sm : ContDiffOn ℝ ∞ (fun t ↦ φ (graphCurve U p₀ f t)) I :=
      contMDiffOn_iff_contDiffOn.mp (hφ.comp_contMDiffOn hγ₀_sm)
    have hσ_sm : ContDiffOn ℝ ∞ σ I :=
      hφu_sm.neg.mul (((contDiffOn_deriv_of_isOpen hI hf).sub hφ_sm).pow 2)
    refine ⟨hI, contMDiffOn_assocGraphCurve p₀ φ hφ hf hfU, σ, hσ_sm, fun t ht ↦ ?_⟩
    have hσ_t : σ t =
        -dirDeriv (partialUField U) φ ⟨mkPlane t (f t), hfU t ht⟩ *
          (deriv f t - φ ⟨mkPlane t (f t), hfU t ht⟩) ^ 2 := by
      dsimp only [σ]; rw [graphCurve_of_mem (hfU t ht)]
    have ha1 := inner_acceleration_assocGraphCurve_assocVecA p₀ φ hφ hI hf hfU ht
    have ha2 := inner_acceleration_assocGraphCurve_assocVecU p₀ φ hφ hI hf hfU ht
    dsimp only at ha1 ha2
    have h1 : ⟪CovariantDerivative.acceleration
        (CovariantDerivative.leviCivitaConnection I2 (AssocSurface φ hφ)) γ t,
        assocVecA φ hφ (γ t)⟫_ℝ =
        ⟪σ t • TauCeti.Manifold.curveVelocity I2 γ t, assocVecA φ hφ (γ t)⟫_ℝ := by
      rw [ha1, real_inner_smul_left,
        inner_curveVelocity_assocGraphCurve_assocVecA p₀ φ hφ hI hf hfU ht, hσ_t, mul_one]
    have h2 : ⟪CovariantDerivative.acceleration
        (CovariantDerivative.leviCivitaConnection I2 (AssocSurface φ hφ)) γ t,
        assocVecU φ hφ (γ t)⟫_ℝ =
        ⟪σ t • TauCeti.Manifold.curveVelocity I2 γ t, assocVecU φ hφ (γ t)⟫_ℝ := by
      rw [ha2, hode t ht, real_inner_smul_left,
        inner_curveVelocity_assocGraphCurve_assocVecU p₀ φ hφ hI hf hfU ht, hσ_t]; ring
    rw [frame_repr hF (γ t) (CovariantDerivative.acceleration
      (CovariantDerivative.leviCivitaConnection I2 (AssocSurface φ hφ)) γ t),
      frame_repr hF (γ t) (σ t • TauCeti.Manifold.curveVelocity I2 γ t), h1, h2]

/-- Every smooth graph curve `γ_f` on `AssocSurface φ hφ` has speed `‖γ_f'(t)‖ ≥ 1`. -/
theorem one_le_norm_curveVelocity_graphCurve_assoc {U : Opens Plane} (p₀ : U)
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f I) (hfU : ∀ t ∈ I, mkPlane t (f t) ∈ U)
    {t : ℝ} (ht : t ∈ I) :
    1 ≤ ‖TauCeti.Manifold.curveVelocity I2
      (liftCurve (assocMetric φ hφ) (graphCurve U p₀ f)) t‖ := by
  rw [← assocGraphCurve_def]
  have hcs := real_inner_le_norm
    (TauCeti.Manifold.curveVelocity I2 (assocGraphCurve U p₀ φ hφ f) t)
    (assocVecA φ hφ (assocGraphCurve U p₀ φ hφ f t))
  rwa [inner_curveVelocity_assocGraphCurve_assocVecA p₀ φ hφ hI hf hfU ht,
    norm_assocVecA, mul_one] at hcs

/-- Every smooth graph curve `γ_f` on `AssocSurface φ hφ` is regular (`γ_f'(t) ≠ 0`). -/
theorem curveVelocity_graphCurve_assoc_ne_zero {U : Opens Plane} (p₀ : U)
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f I) (hfU : ∀ t ∈ I, mkPlane t (f t) ∈ U)
    {t : ℝ} (ht : t ∈ I) :
    TauCeti.Manifold.curveVelocity I2
      (liftCurve (assocMetric φ hφ) (graphCurve U p₀ f)) t ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one
    (one_le_norm_curveVelocity_graphCurve_assoc p₀ φ hφ hI hf hfU ht))

/-- **Remark 3.7** (part 1, arc-length geodesic reparametrization of solutions of `eqPregeod`,
lines 614–616): if `f` satisfies the second-order pregeodesic ODE `eqPregeod` on an open set `I`
containing `[a, b]` (`a < b`), then `γ_f` admits a strictly increasing arc-length reparametrization
`ψ` making `γ_f ∘ ψ` a unit-speed geodesic on `(0, L)`. -/
theorem exists_geodesic_reparam_of_pregeodesicODE {U : Opens Plane} (p₀ : U)
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f I) (hfU : ∀ t ∈ I, mkPlane t (f t) ∈ U)
    (hode : ∀ t (ht : t ∈ I),
      deriv (deriv f) t =
        dirDeriv (odeVecField φ) φ ⟨mkPlane t (f t), hfU t ht⟩ -
          dirDeriv (partialUField U) φ ⟨mkPlane t (f t), hfU t ht⟩ *
            (deriv f t - φ ⟨mkPlane t (f t), hfU t ht⟩) ^ 3)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ I) :
    let γ_f := liftCurve (assocMetric φ hφ) (graphCurve U p₀ f)
    let L : ℝ := ∫ r in a..b, ‖TauCeti.Manifold.curveVelocity I2 γ_f r‖
    ∃ ψ : ℝ → ℝ,
      0 < L ∧ StrictMono ψ ∧
      (∀ t ∈ Icc a b, ψ (∫ r in a..t, ‖TauCeti.Manifold.curveVelocity I2 γ_f r‖) = t) ∧
      (∀ s ∈ Icc 0 L, ψ s ∈ Icc a b) ∧ (γ_f ∘ ψ) 0 = γ_f a ∧ (γ_f ∘ ψ) L = γ_f b ∧
      TauCeti.Manifold.IsGeodesicCurveOn I2 (γ_f ∘ ψ) (Ioo 0 L) ∧
      ∀ s ∈ Ioo 0 L, ‖TauCeti.Manifold.curveVelocity I2 (γ_f ∘ ψ) s‖ = 1 :=
  exists_geodesic_reparametrization_of_isPregeodesicCurveOn
    ((isPregeodesicCurveOn_graphCurve_assoc_iff p₀ φ hφ hI hf hfU).mpr hode) hab hsub fun _ ht ↦
      curveVelocity_graphCurve_assoc_ne_zero p₀ φ hφ hI hf hfU (hsub ht)

private lemma acceleration_congr_of_eventuallyEq {S : Type*} [TopologicalSpace S]
    [ChartedSpace Plane S] [IsManifold I2 ∞ S]
    [RiemannianBundle (fun x : S ↦ TangentSpace I2 x)]
    [IsContMDiffRiemannianBundle I2 ∞ Plane (fun x : S ↦ TangentSpace I2 x)]
    {γ₁ γ₂ : ℝ → S} {t : ℝ} (h : γ₁ =ᶠ[𝓝 t] γ₂) :
    CovariantDerivative.acceleration (CovariantDerivative.leviCivitaConnection I2 S) γ₁ t =
      CovariantDerivative.acceleration (CovariantDerivative.leviCivitaConnection I2 S) γ₂ t := by
  let cov := CovariantDerivative.leviCivitaConnection I2 S
  have hpt : γ₁ t = γ₂ t := h.self_of_nhds
  have hsc : (TauCeti.Manifold.sectionCoord ℝ γ₁
        (TauCeti.Manifold.curveVelocity I2 γ₁) (γ₁ t) : ℝ → Plane) =ᶠ[𝓝 t]
      TauCeti.Manifold.sectionCoord ℝ γ₂
        (TauCeti.Manifold.curveVelocity I2 γ₂) (γ₂ t) := by
    filter_upwards [h, h.eventuallyEq_nhds] with r hr hnhds
    rw [TauCeti.Manifold.sectionCoord_apply, TauCeti.Manifold.sectionCoord_apply, hpt]
    have hclm : ∀ (q₁ q₂ : S) (_ : q₁ = q₂) (v₁ : TangentSpace I2 q₁)
        (v₂ : TangentSpace I2 q₂), (v₁ : Plane) = (v₂ : Plane) →
        (trivializationAt Plane (TangentSpace I2) (γ₂ t)).continuousLinearMapAt ℝ q₁ v₁ =
        (trivializationAt Plane (TangentSpace I2) (γ₂ t)).continuousLinearMapAt ℝ q₂ v₂ := by
      rintro q₁ _ rfl _ _ hv'; congr 1
    exact hclm (γ₁ r) (γ₂ r) hr _ _ hnhds.curveVelocity_eq
  have hext : (extChartAt I2 (γ₁ t) ∘ γ₁) =ᶠ[𝓝 t] (extChartAt I2 (γ₂ t) ∘ γ₂) := by
    filter_upwards [h] with r hr; simp [hpt, hr]
  have hchart : CovariantDerivative.alongCurveInChartWithin cov γ₁
        (TauCeti.Manifold.curveVelocity I2 γ₁) univ (γ₁ t) t =
      CovariantDerivative.alongCurveInChartWithin cov γ₂
        (TauCeti.Manifold.curveVelocity I2 γ₂) univ (γ₂ t) t := by
    rw [CovariantDerivative.alongCurveInChartWithin_apply,
      CovariantDerivative.alongCurveInChartWithin_apply,
      derivWithin_univ, derivWithin_univ, derivWithin_univ, derivWithin_univ,
      hsc.deriv_eq, hext.deriv_eq, hsc.self_of_nhds]; simp only [hpt]
  rw [CovariantDerivative.acceleration_def, CovariantDerivative.acceleration_def,
    CovariantDerivative.alongCurve_apply, CovariantDerivative.alongCurve_apply, hchart]
  have hsymm : ∀ (q₁ q₂ : S) (_ : q₁ = q₂) (w : Plane),
      ((trivializationAt Plane (TangentSpace I2) q₁).symmL ℝ q₁ w : Plane) =
      ((trivializationAt Plane (TangentSpace I2) q₂).symmL ℝ q₂ w : Plane) := by
    rintro _ _ rfl _; rfl
  exact hsymm (γ₁ t) (γ₂ t) hpt _

/-- **Remark 3.7** (part 2, local graph reparametrization of a geodesic `γ(t) = (a(t), b(t))` with
`a'(t₀) ≠ 0`, lines 614–616): if `γ : ℝ → AssocSurface φ hφ` is a geodesic on an open set `J`,
`t₀ ∈ J`, and `a'(t₀) ≠ 0` where `a(t) = coordX(γ(t))`, then there exist open neighborhoods
`J' ⊆ J` of `t₀` and `I_x` of `a(t₀)` and a smooth function `f : ℝ → ℝ` on `I_x` with
`(x, f x) ∈ U` on `I_x` such that `γ_f` is a pregeodesic on `I_x` sharing the same image
`γ '' J' = γ_f '' I_x`. -/
theorem exists_local_pregeodesic_graphCurve_of_isGeodesicCurveOn {U : Opens Plane} (p₀ : U)
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {γ : ℝ → AssocSurface φ hφ} {J : Set ℝ}
    (hJ : IsOpen J) (hγ : TauCeti.Manifold.IsGeodesicCurveOn I2 γ J)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (ha' : deriv (fun t ↦ coordX (γ t).ofWithMetric.1) t₀ ≠ 0) :
    ∃ (J' I_x : Set ℝ) (f : ℝ → ℝ),
      IsOpen J' ∧ J' ⊆ J ∧ t₀ ∈ J' ∧
      IsOpen I_x ∧ coordX (γ t₀).ofWithMetric.1 ∈ I_x ∧
      ContDiffOn ℝ ∞ f I_x ∧
      (∀ x ∈ I_x, mkPlane x (f x) ∈ U) ∧
      IsPregeodesicCurveOn (AssocSurface φ hφ)
        (liftCurve (assocMetric φ hφ) (graphCurve U p₀ f)) I_x ∧
      γ '' J' = (liftCurve (assocMetric φ hφ) (graphCurve U p₀ f)) '' I_x := by
  have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) I2 ∞ γ J := hγ.contMDiffOn_infty
  have hγU_sm : ContMDiffOn 𝓘(ℝ, ℝ) I2 ∞ (fun t ↦ (γ t).ofWithMetric) J :=
    TauCeti.WithMetric.contMDiff_ofWithMetric.comp_contMDiffOn hγ_sm
  let a : ℝ → ℝ := fun t ↦ coordX (γ t).ofWithMetric.1
  let b : ℝ → ℝ := fun t ↦ coordU (γ t).ofWithMetric.1
  have ha_sm : ContDiffOn ℝ ∞ a J :=
    contMDiffOn_iff_contDiffOn.mp ((contMDiff_coordX U).comp_contMDiffOn hγU_sm)
  have hb_sm : ContDiffOn ℝ ∞ b J :=
    contMDiffOn_iff_contDiffOn.mp ((contMDiff_coordU U).comp_contMDiffOn hγU_sm)
  have ha_cd0 : ContDiffAt ℝ ∞ a t₀ := ha_sm.contDiffAt (hJ.mem_nhds ht₀)
  have ha_hd0 : HasDerivAt a (deriv a t₀) t₀ := (ha_cd0.differentiableAt (by simp)).hasDerivAt
  let e := ha_cd0.toOpenPartialHomeomorph a (ha_hd0.hasFDerivAt_equiv ha') (by simp)
  have he_coe : (e : ℝ → ℝ) = a := ha_cd0.toOpenPartialHomeomorph_coe _ (by simp)
  let J' : Set ℝ := e.source ∩ interior {t ∈ J | deriv a t ≠ 0}
  have hJ'_open : IsOpen J' := e.open_source.inter isOpen_interior
  have hJ'_sub : J' ⊆ J := fun _ ht ↦ (interior_subset ht.2).1
  have hJ'_ne : ∀ t ∈ J', deriv a t ≠ 0 := fun _ ht ↦ (interior_subset ht.2).2
  have ht₀_J' : t₀ ∈ J' := ⟨ha_cd0.mem_toOpenPartialHomeomorph_source _ (by simp),
    mem_interior_iff_mem_nhds.mpr (Filter.inter_mem (hJ.mem_nhds ht₀)
      (((contDiffOn_deriv_of_isOpen hJ ha_sm).contDiffAt
        (hJ.mem_nhds ht₀)).continuousAt.eventually_ne ha'))⟩
  let I_x : Set ℝ := e '' J'
  have hIx_open : IsOpen I_x := e.isOpen_image_of_subset_source hJ'_open inter_subset_left
  have hx₀_Ix : a t₀ ∈ I_x := ⟨t₀, ht₀_J', he_coe ▸ rfl⟩
  have hIx_target : I_x ⊆ e.target := e.image_source_eq_target ▸ image_mono inter_subset_left
  let ψ : ℝ → ℝ := e.symm
  have hψ_maps : MapsTo ψ I_x J' := by
    rintro _ ⟨t, ht, rfl⟩; dsimp only [ψ]; rwa [e.left_inv ht.1]
  have hψ_right : ∀ x ∈ I_x, a (ψ x) = x := fun x hx ↦ he_coe ▸ e.right_inv (hIx_target hx)
  have hψ_left : ∀ t ∈ J', ψ (a t) = t := fun t ht ↦ he_coe ▸ e.left_inv ht.1
  have hψ_sm : ContDiffOn ℝ ∞ ψ I_x := fun x hx ↦ by
    have htJ' : ψ x ∈ J' := hψ_maps hx
    have ha_cd_t : ContDiffAt ℝ ∞ e (ψ x) :=
      he_coe.symm ▸ ha_sm.contDiffAt (hJ.mem_nhds (hJ'_sub htJ'))
    have ha_hd_t : HasDerivAt e (deriv a (ψ x)) (ψ x) :=
      he_coe.symm ▸ ((ha_sm.contDiffAt (hJ.mem_nhds (hJ'_sub htJ'))).differentiableAt
        (by simp)).hasDerivAt
    exact (e.contDiffAt_symm (hIx_target hx)
      (ha_hd_t.hasFDerivAt_equiv (hJ'_ne (ψ x) htJ')) ha_cd_t).contDiffWithinAt
  have hψ_deriv_ne : ∀ x ∈ I_x, deriv ψ x ≠ 0 := fun x hx ↦ by
    have htJ' : ψ x ∈ J' := hψ_maps hx
    have hcomp_ev : (a ∘ ψ) =ᶠ[𝓝 x] id := by
      filter_upwards [hIx_open.mem_nhds hx] with y hy; exact hψ_right y hy
    have hd_chain : HasDerivAt (a ∘ ψ) (deriv a (ψ x) * deriv ψ x) x :=
      (((ha_sm.contDiffAt (hJ.mem_nhds (hJ'_sub htJ'))).differentiableAt (by simp)).hasDerivAt).comp
        x (((hψ_sm.contDiffAt (hIx_open.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt)
    exact right_ne_zero_of_mul_eq_one
      (hd_chain.unique ((hasDerivAt_id x).congr_of_eventuallyEq hcomp_ev))
  let f : ℝ → ℝ := b ∘ ψ
  have hf_sm : ContDiffOn ℝ ∞ f I_x := hb_sm.comp hψ_sm fun _ hx ↦ hJ'_sub (hψ_maps hx)
  have hfU : ∀ x ∈ I_x, mkPlane x (f x) ∈ U := fun x hx ↦ by
    have hmk : mkPlane x (f x) = (γ (ψ x)).ofWithMetric.1 := by
      dsimp only [f, b, Function.comp_apply]
      conv_lhs => arg 1; rw [← hψ_right x hx]
      exact mkPlane_coord _
    exact hmk ▸ (γ (ψ x)).ofWithMetric.2
  let γ_f := liftCurve (assocMetric φ hφ) (graphCurve U p₀ f)
  have hγf_eq : ∀ x ∈ I_x, γ_f x = γ (ψ x) := fun x hx ↦ by
    dsimp only [γ_f]; rw [liftCurve_apply, graphCurve_of_mem (hfU x hx)]
    have hsub : (⟨mkPlane x (f x), hfU x hx⟩ : U) = (γ (ψ x)).ofWithMetric := by
      apply Subtype.ext; dsimp only [f, b, Function.comp_apply]
      conv_lhs => arg 1; rw [← hψ_right x hx]
      exact mkPlane_coord _
    rw [hsub, TauCeti.WithMetric.toWithMetric_ofWithMetric]
  have himg : γ '' J' = γ_f '' I_x := Set.ext fun y ↦
    ⟨fun ⟨t, ht, hy⟩ ↦ ⟨a t, ⟨t, ht, he_coe ▸ rfl⟩,
      by rw [hγf_eq (a t) ⟨t, ht, he_coe ▸ rfl⟩, hψ_left t ht, hy]⟩,
     fun ⟨x, hx, hy⟩ ↦ ⟨ψ x, hψ_maps hx, (hγf_eq x hx).symm.trans hy⟩⟩
  refine ⟨J', I_x, f, hJ'_open, hJ'_sub, ht₀_J', hIx_open, hx₀_Ix, hf_sm, hfU, ?_, himg⟩
  let σ : ℝ → ℝ := fun x ↦ deriv (deriv ψ) x / deriv ψ x
  have hdψ_sm : ContDiffOn ℝ ∞ (deriv ψ) I_x := contDiffOn_deriv_of_isOpen hIx_open hψ_sm
  refine ⟨hIx_open, contMDiffOn_liftCurve (assocMetric φ hφ) (contMDiffOn_graphCurve hf_sm hfU),
    σ, (contDiffOn_deriv_of_isOpen hIx_open hdψ_sm).div hdψ_sm hψ_deriv_ne, fun x hx ↦ ?_⟩
  have hmaps_J : MapsTo ψ I_x J := fun _ hy ↦ hJ'_sub (hψ_maps hy)
  have hev : γ_f =ᶠ[𝓝 x] γ ∘ ψ := by
    filter_upwards [hIx_open.mem_nhds hx] with y hy; exact hγf_eq y hy
  have hacc_eq := acceleration_congr_of_eventuallyEq hev
  have hvel_eq : TauCeti.Manifold.curveVelocity I2 γ_f x =
      TauCeti.Manifold.curveVelocity I2 (γ ∘ ψ) x := hev.curveVelocity_eq
  have hdψ'_at : DifferentiableWithinAt ℝ (derivWithin ψ I_x) I_x x :=
    (hdψ_sm.differentiableOn (by simp) x hx).congr
      (fun _ hy ↦ derivWithin_of_isOpen hIx_open hy) (derivWithin_of_isOpen hIx_open hx)
  have hacc_comp := CovariantDerivative.accelerationWithin_comp
    (CovariantDerivative.leviCivitaConnection I2 (AssocSurface φ hφ)) γ
    hIx_open.uniqueDiffOn hx (hψ_sm.differentiableOn (by simp)) hdψ'_at hmaps_J
    (hγ_sm.mdifferentiableOn (by simp))
    (TauCeti.Manifold.differentiableWithinAt_sectionCoord_curveVelocityWithin γ
      hJ.uniqueDiffOn (hγ_sm.of_le (by norm_num)) (hmaps_J hx)
      (FiberBundle.mem_baseSet_trivializationAt Plane (TangentSpace I2) (γ (ψ x))))
  rw [CovariantDerivative.accelerationWithin_of_mem_nhds _ _ (hIx_open.mem_nhds hx),
    CovariantDerivative.accelerationWithin_of_mem_nhds _ _ (hJ.mem_nhds (hmaps_J hx)),
    TauCeti.Manifold.curveVelocityWithin_of_mem_nhds (hJ.mem_nhds (hmaps_J hx)),
    ((TauCeti.Manifold.isGeodesicCurveOn_iff_of_isOpen hJ).mp hγ).2 (ψ x) (hmaps_J hx),
    smul_zero, add_zero] at hacc_comp
  have hd2_eq : derivWithin (derivWithin ψ I_x) I_x x = deriv (deriv ψ) x := by
    have heq' : derivWithin ψ I_x =ᶠ[𝓝 x] deriv ψ := by
      filter_upwards [hIx_open.mem_nhds hx] with y hy; exact derivWithin_of_isOpen hIx_open hy
    rw [derivWithin_of_isOpen hIx_open hx, heq'.deriv_eq]
  have hvel_comp := TauCeti.Manifold.curveVelocity_comp
    (((hψ_sm.contDiffAt (hIx_open.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt)
    ((hγ_sm.contMDiffAt (hJ.mem_nhds (hmaps_J hx))).mdifferentiableAt (by simp))
  have hacc_comp' : CovariantDerivative.acceleration
        (CovariantDerivative.leviCivitaConnection I2 (AssocSurface φ hφ)) (γ ∘ ψ) x =
      σ x • TauCeti.Manifold.curveVelocity I2 (γ ∘ ψ) x := by
    rw [hacc_comp, hd2_eq, hvel_comp, smul_smul]; dsimp only [σ]
    rw [div_mul_cancel₀ _ (hψ_deriv_ne x hx)]
  change (_ : Plane) = (_ : Plane)
  change (_ : Plane) = (_ : Plane) at hacc_eq hacc_comp' hvel_eq
  rw [hacc_eq, hacc_comp']
  exact congrArg (σ x • ·) hvel_eq.symm

end PregeodesicsAndReparametrization

end Papers.arxiv_2312_04489

end
