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

public import Papers.arxiv_2312_04489.SurfaceDeformation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Relative Jacobi Fields and Integration on Deformed Surfaces (Theorem 4.8)

This module formalizes Theorem 4.8 (`th:Jacobi`) of `04_resubmissionMJM.tex` (`arXiv:2312.04489v4`,
§4) under standard Lean axioms, including the characterization of trivial tangential affine Jacobi
fields `J = (ax + b)A` and the connectedness clarification `IsPreconnected (U : Set Plane)` when
`δ = 0`.

## Main declarations and source correspondence (`arXiv:2312.04489v4`, §4)

* **Jacobi components and PDE (`eq:JacDelta`)**: `jacobiCompSigma`, `jacobiCompDelta`,
  `contMDiff_jacobiCompSigma`, `contMDiff_jacobiCompDelta`,
  `eq_liftScalar_smul_deformedVecA_add_deformedVecE2`, `isRelativeJacobiField_deformed_iff_pde`,
  `opT_opS_jacobiCompDelta_eq_zero`.
* **Integration in the normal case (`δ ≠ 0`)**:
  `exp_mul_opS_jacobiCompDelta_isIntegratingFactor`,
  `exists_nhds_quadrature_of_opS_jacobiCompDelta_ne_zero`,
  `isSymmetrizingFactor_and_quadrature_of_opS_jacobiCompDelta_eq_zero`,
  `integration_of_isRelativeJacobiField_deformed_of_delta_ne_zero`.
* **Tangential case (`δ = 0`), trivial affine fields, and Theorem 4.8 (`th:Jacobi`)**:
  `dirDeriv_jacobiCompSigma_isFirstIntegral`, `IsTangentialAffineJacobiField`,
  `coordX_smul_deformedVecA_counterexample`,
  `exists_nonconstant_firstIntegral_of_tangential_jacobi`,
  `integration_of_isRelativeJacobiField_deformed`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold Set TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2312_04489

/-! ### Open-Inclusion Directional Derivative Helpers -/

private theorem dirDeriv_odeVecField_openInclusion {V U : Opens Plane} (hVU : V ≤ U)
    (φ : U → ℝ) {f : U → ℝ} {q : V}
    (hf : MDifferentiableAt I2 𝓘(ℝ) f (openInclusion hVU q)) :
    dirDeriv (odeVecField (φ ∘ openInclusion hVU)) (f ∘ openInclusion hVU) q =
      dirDeriv (odeVecField φ) f (openInclusion hVU q) :=
  dirDeriv_comp_openInclusion hVU hf (odeVecField (φ ∘ openInclusion hVU)) (odeVecField φ)
    (by simp)

private theorem dirDeriv_partialUField_openInclusion {V U : Opens Plane} (hVU : V ≤ U)
    {f : U → ℝ} {q : V} (hf : MDifferentiableAt I2 𝓘(ℝ) f (openInclusion hVU q)) :
    dirDeriv (partialUField V) (f ∘ openInclusion hVU) q =
      dirDeriv (partialUField U) f (openInclusion hVU q) :=
  dirDeriv_comp_openInclusion hVU hf (partialUField V) (partialUField U) (by simp)

private theorem deformedDelta_comp_openInclusion {V U : Opens Plane} (hVU : V ≤ U)
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    (q : V) :
    deformedDelta (φ ∘ openInclusion hVU) (ε ∘ openInclusion hVU) q =
      deformedDelta φ ε (openInclusion hVU q) := by
  rw [deformedDelta_apply, deformedDelta_apply,
    dirDeriv_odeVecField_openInclusion hVU φ (hε.mdifferentiable (by simp) _),
    dirDeriv_partialUField_openInclusion hVU (hφ.mdifferentiable (by simp) _)]

private theorem opS_comp_openInclusion {V U : Opens Plane} (hVU : V ≤ U)
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {ε h : U → ℝ} (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    (hh : ContMDiff I2 𝓘(ℝ) ∞ h) (q : V) :
    opS (φ ∘ openInclusion hVU) (ε ∘ openInclusion hVU) (h ∘ openInclusion hVU) q =
      opS φ ε h (openInclusion hVU q) := by
  rw [opS_apply, opS_apply,
    dirDeriv_odeVecField_openInclusion hVU φ (hh.mdifferentiable (by simp) _),
    deformedDelta_comp_openInclusion hVU φ hφ ε hε q]
  rfl

/-! ### Frame Components and Second-Order Jacobi PDE (`eq:JacDelta`) -/

section DeformedJacobiComponents

variable {U : Opens Plane}

/-- Tangential component `σ = g_ε(J, A)` of a vector field `J` on `S_ε`, viewed on `U`. -/
def jacobiCompSigma (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    (J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p) (p : U) : ℝ :=
  ⟪J (TauCeti.WithMetric.toWithMetric (deformedMetric φ hφ ε hε) p),
    deformedVecA φ hφ ε hε
      (TauCeti.WithMetric.toWithMetric (deformedMetric φ hφ ε hε) p)⟫_ℝ

theorem jacobiCompSigma_def (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    (J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p) (p : U) :
    jacobiCompSigma φ hφ ε hε J p =
      ⟪J (TauCeti.WithMetric.toWithMetric (deformedMetric φ hφ ε hε) p),
        deformedVecA φ hφ ε hε
          (TauCeti.WithMetric.toWithMetric (deformedMetric φ hφ ε hε) p)⟫_ℝ := by
  rw [jacobiCompSigma]

@[simp]
theorem jacobiCompSigma_apply (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    (J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p) (p : U) :
    jacobiCompSigma φ hφ ε hε J p =
      ⟪J (TauCeti.WithMetric.toWithMetric (deformedMetric φ hφ ε hε) p),
        deformedVecA φ hφ ε hε
          (TauCeti.WithMetric.toWithMetric (deformedMetric φ hφ ε hε) p)⟫_ℝ := by
  rw [jacobiCompSigma_def]

/-- Normal component `δ = g_ε(J, e^{-ε} ∂_u)` of a vector field `J` on `S_ε`, viewed on `U`. -/
def jacobiCompDelta (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    (J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p) (p : U) : ℝ :=
  ⟪J (TauCeti.WithMetric.toWithMetric (deformedMetric φ hφ ε hε) p),
    deformedVecE2 φ hφ ε hε
      (TauCeti.WithMetric.toWithMetric (deformedMetric φ hφ ε hε) p)⟫_ℝ

theorem jacobiCompDelta_def (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    (J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p) (p : U) :
    jacobiCompDelta φ hφ ε hε J p =
      ⟪J (TauCeti.WithMetric.toWithMetric (deformedMetric φ hφ ε hε) p),
        deformedVecE2 φ hφ ε hε
          (TauCeti.WithMetric.toWithMetric (deformedMetric φ hφ ε hε) p)⟫_ℝ := by
  rw [jacobiCompDelta]

@[simp]
theorem jacobiCompDelta_apply (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    (J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p) (p : U) :
    jacobiCompDelta φ hφ ε hε J p =
      ⟪J (TauCeti.WithMetric.toWithMetric (deformedMetric φ hφ ε hε) p),
        deformedVecE2 φ hφ ε hε
          (TauCeti.WithMetric.toWithMetric (deformedMetric φ hφ ε hε) p)⟫_ℝ := by
  rw [jacobiCompDelta_def]

theorem contMDiff_jacobiCompSigma (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    {J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p}
    (hJ : ContMDiff I2 I2.tangent ∞
      (fun p : DeformedSurface φ hφ ε hε ↦
        (J p : TangentBundle I2 (DeformedSurface φ hφ ε hε)))) :
    ContMDiff I2 𝓘(ℝ) ∞ (jacobiCompSigma φ hφ ε hε J) := by
  let hF := isGlobalOrthonormalFrame_deformed φ hφ ε hε
  rw [funext (jacobiCompSigma_def φ hφ ε hε J)]
  exact (hJ.inner_bundle hF.smooth_fst).comp TauCeti.WithMetric.contMDiff_toWithMetric

theorem contMDiff_jacobiCompDelta (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    {J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p}
    (hJ : ContMDiff I2 I2.tangent ∞
      (fun p : DeformedSurface φ hφ ε hε ↦
        (J p : TangentBundle I2 (DeformedSurface φ hφ ε hε)))) :
    ContMDiff I2 𝓘(ℝ) ∞ (jacobiCompDelta φ hφ ε hε J) := by
  let hF := isGlobalOrthonormalFrame_deformed φ hφ ε hε
  rw [funext (jacobiCompDelta_def φ hφ ε hε J)]
  exact (hJ.inner_bundle hF.smooth_snd).comp TauCeti.WithMetric.contMDiff_toWithMetric

/-- Orthonormal frame decomposition `J = σ A + δ e^{-ε} ∂_u` on `S_ε`. -/
theorem eq_liftScalar_smul_deformedVecA_add_deformedVecE2 (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    (J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p) (p : DeformedSurface φ hφ ε hε) :
    let g := deformedMetric φ hφ ε hε
    J p = liftScalar g (jacobiCompSigma φ hφ ε hε J) p • deformedVecA φ hφ ε hε p +
      liftScalar g (jacobiCompDelta φ hφ ε hε J) p • deformedVecE2 φ hφ ε hε p := by
  intro g
  have hrep := frame_repr (isGlobalOrthonormalFrame_deformed φ hφ ε hε) p (J p)
  have hp : TauCeti.WithMetric.toWithMetric g p.ofWithMetric = p :=
    TauCeti.WithMetric.toWithMetric_ofWithMetric g p
  simpa only [liftScalar_apply, jacobiCompSigma_apply, jacobiCompDelta_apply, hp] using hrep

/-- Characterization of relative Jacobi fields on `S_ε`: a smooth vector field
`J = σ A + δ e^{-ε} ∂_u` is a Jacobi field relative to `A` if and only if
`A²(σ) = 0` and `A²(δ) + K_ε δ = 0` (`eq:JacDelta`) everywhere on `U`. -/
theorem isRelativeJacobiField_deformed_iff_pde (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    {J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p}
    (hJ : ContMDiff I2 I2.tangent ∞
      (fun p : DeformedSurface φ hφ ε hε ↦
        (J p : TangentBundle I2 (DeformedSurface φ hφ ε hε)))) :
    IsRelativeJacobiField (DeformedSurface φ hφ ε hε) (deformedVecA φ hφ ε hε) J ↔
      ∀ p : U,
        dirDeriv (odeVecField φ) (dirDeriv (odeVecField φ) (jacobiCompSigma φ hφ ε hε J)) p = 0 ∧
          dirDeriv (odeVecField φ) (dirDeriv (odeVecField φ) (jacobiCompDelta φ hφ ε hε J)) p +
            gaussianCurvature (DeformedSurface φ hφ ε hε)
              (TauCeti.WithMetric.toWithMetric (deformedMetric φ hφ ε hε) p) *
              jacobiCompDelta φ hφ ε hε J p = 0 := by
  let σ := jacobiCompSigma φ hφ ε hε J
  let δ := jacobiCompDelta φ hφ ε hε J
  let g := deformedMetric φ hφ ε hε
  let S := DeformedSurface φ hφ ε hε
  let hF := isGlobalOrthonormalFrame_deformed φ hφ ε hε
  have hσ := contMDiff_jacobiCompSigma φ hφ ε hε hJ
  have hδ := contMDiff_jacobiCompDelta φ hφ ε hε hJ
  have hAσ := contMDiff_dirDeriv (contMDiff_odeVecField hφ) (by simpa using hσ)
  have hAδ := contMDiff_dirDeriv (contMDiff_odeVecField hφ) (by simpa using hδ)
  have hJ_eq : J = fun q : S ↦
      liftScalar g σ q • deformedVecA φ hφ ε hε q +
        liftScalar g δ q • deformedVecE2 φ hφ ε hε q :=
    funext (eq_liftScalar_smul_deformedVecA_add_deformedVecE2 φ hφ ε hε J)
  have hcov1 : (fun q : S ↦ CovariantDerivative.leviCivitaConnection I2 S J q
      (deformedVecA φ hφ ε hε q)) =
      fun q : S ↦ liftScalar g (dirDeriv (odeVecField φ) σ) q • deformedVecA φ hφ ε hε q +
        liftScalar g (dirDeriv (odeVecField φ) δ) q • deformedVecE2 φ hφ ε hε q := by
    funext q; rw [hJ_eq]; exact covDerivVec_deformedVecA_linearComb φ hφ ε hε hσ hδ q
  have hcov2 (q : S) : CovariantDerivative.leviCivitaConnection I2 S
      (fun r : S ↦ CovariantDerivative.leviCivitaConnection I2 S J r
        (deformedVecA φ hφ ε hε r)) q (deformedVecA φ hφ ε hε q) +
      gaussianCurvature S q • (J q - ⟪J q, deformedVecA φ hφ ε hε q⟫_ℝ •
        deformedVecA φ hφ ε hε q) =
      dirDeriv (odeVecField φ) (dirDeriv (odeVecField φ) σ) q.ofWithMetric •
          deformedVecA φ hφ ε hε q +
        (dirDeriv (odeVecField φ) (dirDeriv (odeVecField φ) δ) q.ofWithMetric +
          gaussianCurvature S q * δ q.ofWithMetric) • deformedVecE2 φ hφ ε hε q := by
    rw [hcov1, ← covDerivVec_apply, covDerivVec_deformedVecA_linearComb φ hφ ε hε hAσ hAδ q]
    have hnorm : J q - ⟪J q, deformedVecA φ hφ ε hε q⟫_ℝ • deformedVecA φ hφ ε hε q =
        δ q.ofWithMetric • deformedVecE2 φ hφ ε hε q := by
      have h1 : ⟪J q, deformedVecA φ hφ ε hε q⟫_ℝ = σ q.ofWithMetric := by
        have hq : TauCeti.WithMetric.toWithMetric g q.ofWithMetric = q :=
          TauCeti.WithMetric.toWithMetric_ofWithMetric g q
        dsimp only [σ]; rw [jacobiCompSigma_apply, hq]
      rw [h1]; conv_lhs => arg 1; rw [hJ_eq]
      simp only [liftScalar_apply]; module
    rw [hnorm, smul_smul]; module
  rw [isRelativeJacobiField_iff (odeVecField_isGeodesicVecField_deformed φ hφ ε hε)
    (norm_deformedVecA φ hφ ε hε) hJ]
  constructor
  · intro hjac p
    let q : S := TauCeti.WithMetric.toWithMetric g p
    have hq := hjac q
    rw [hcov2 q, TauCeti.WithMetric.ofWithMetric_toWithMetric] at hq
    have hq1 := congrArg (fun v : TangentSpace I2 q ↦ ⟪v, deformedVecA φ hφ ε hε q⟫_ℝ) hq
    have hq2 := congrArg (fun v : TangentSpace I2 q ↦ ⟪v, deformedVecE2 φ hφ ε hε q⟫_ℝ) hq
    have h11 : ⟪deformedVecA φ hφ ε hε q, deformedVecA φ hφ ε hε q⟫_ℝ = 1 :=
      inner_self_eq_one_of_norm_eq_one (norm_deformedVecA φ hφ ε hε q)
    have h22 : ⟪deformedVecE2 φ hφ ε hε q, deformedVecE2 φ hφ ε hε q⟫_ℝ = 1 :=
      inner_self_eq_one_of_norm_eq_one (norm_deformedVecE2 φ hφ ε hε q)
    have h12 : ⟪deformedVecA φ hφ ε hε q, deformedVecE2 φ hφ ε hε q⟫_ℝ = 0 :=
      (hF.orthonormal q).2 (by decide : (0 : Fin 2) ≠ 1)
    have h21 : ⟪deformedVecE2 φ hφ ε hε q, deformedVecA φ hφ ε hε q⟫_ℝ = 0 :=
      (hF.orthonormal q).2 (by decide : (1 : Fin 2) ≠ 0)
    simp only [inner_add_left, real_inner_smul_left, h11, h22, h12, h21, inner_zero_left,
      mul_one, mul_zero, add_zero, zero_add] at hq1 hq2
    exact ⟨hq1, hq2⟩
  · intro hpde q
    obtain ⟨hc1, hc2⟩ := hpde q.ofWithMetric
    rw [TauCeti.WithMetric.toWithMetric_ofWithMetric] at hc2
    rw [hcov2 q, hc1, hc2, zero_smul, zero_smul, add_zero]

/-- For every relative Jacobi field `J` on `S_ε`, `(𝔗_ε ∘ 𝔖_ε)(δ) = 0` on `U`. -/
theorem opT_opS_jacobiCompDelta_eq_zero (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    {J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p}
    (hJ : IsRelativeJacobiField (DeformedSurface φ hφ ε hε) (deformedVecA φ hφ ε hε) J)
    (p : U) :
    opT φ ε (opS φ ε (jacobiCompDelta φ hφ ε hε J)) p = 0 := by
  have hδ := contMDiff_jacobiCompDelta φ hφ ε hε hJ.smooth_field
  have hpde := ((isRelativeJacobiField_deformed_iff_pde φ hφ ε hε hJ.smooth_field).1 hJ p).2
  rw [opT_comp_opS φ hφ hε hδ (TauCeti.WithMetric.toWithMetric (deformedMetric φ hφ ε hε) p),
    TauCeti.WithMetric.ofWithMetric_toWithMetric]
  exact hpde

/-- For every relative Jacobi field `J` on `S_ε`, `e^ε 𝔖_ε(δ)` is an integrating factor of `ω`. -/
theorem exp_mul_opS_jacobiCompDelta_isIntegratingFactor (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    {J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p}
    (hJ : IsRelativeJacobiField (DeformedSurface φ hφ ε hε) (deformedVecA φ hφ ε hε) J) :
    IsIntegratingFactor φ hφ
      (fun p : U ↦ Real.exp (ε p) * opS φ ε (jacobiCompDelta φ hφ ε hε J) p) :=
  (opT_eq_zero_iff_exp_mul_isIntegratingFactor φ hφ hε
    (contMDiff_opS hφ hε (contMDiff_jacobiCompDelta φ hφ ε hε hJ.smooth_field))).1
    (opT_opS_jacobiCompDelta_eq_zero φ hφ ε hε hJ)

/-- When `𝔖_ε(δ)(p₀) ≠ 0`, `μ = e^ε 𝔖_ε(δ)` gives local quadrature around `p₀` (Theorem 4.8,
normal subcase 1b). -/
theorem exists_nhds_quadrature_of_opS_jacobiCompDelta_ne_zero (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    {J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p}
    (hJ : IsRelativeJacobiField (DeformedSurface φ hφ ε hε) (deformedVecA φ hφ ε hε) J)
    {p₀ : U} (hS0 : opS φ ε (jacobiCompDelta φ hφ ε hε J) p₀ ≠ 0) :
    LocalQuadratureAt φ hφ
      (fun p : U ↦ Real.exp (ε p) * opS φ ε (jacobiCompDelta φ hφ ε hε J) p) p₀ :=
  localQuadratureAt_of_isIntegratingFactor φ hφ
    (exp_mul_opS_jacobiCompDelta_isIntegratingFactor φ hφ ε hε hJ)
    (mul_ne_zero (Real.exp_ne_zero _) hS0)

private def nonzeroSubOpen {U : Opens Plane} {f : U → ℝ} (hf : ContMDiff I2 𝓘(ℝ) ∞ f) :
    Opens Plane where
  carrier := {x : Plane | ∃ hx : x ∈ U, f ⟨x, hx⟩ ≠ 0}
  is_open' := by
    rw [isOpen_iff_mem_nhds]; rintro x ⟨hx, hne⟩
    have hev : {p : U | f p ≠ 0} ∈ 𝓝 (⟨x, hx⟩ : U) :=
      hf.continuous.continuousAt.eventually_ne hne
    rw [nhds_subtype_eq_comap_nhdsWithin, Filter.mem_comap] at hev
    rcases hev with ⟨t, ht, hsub⟩
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at ht
    rcases ht with ⟨s, hs, hs_sub⟩
    refine Filter.mem_of_superset (Filter.inter_mem hs (U.isOpen.mem_nhds hx)) ?_
    rintro y ⟨hys, hyU⟩
    exact ⟨hyU, hsub (hs_sub ⟨hys, hyU⟩)⟩

private theorem nonzeroSubOpen_le {U : Opens Plane} {f : U → ℝ} (hf : ContMDiff I2 𝓘(ℝ) ∞ f) :
    nonzeroSubOpen hf ≤ U := fun _ h ↦ h.1

private theorem nonzeroSubOpen_ne_zero {U : Opens Plane} {f : U → ℝ}
    (hf : ContMDiff I2 𝓘(ℝ) ∞ f) (r : nonzeroSubOpen hf) :
    (f ∘ openInclusion (nonzeroSubOpen_le hf)) r ≠ 0 := by
  rcases r.2 with ⟨hrU, hne⟩
  rw [Function.comp_apply, show openInclusion (nonzeroSubOpen_le hf) r = ⟨r.1, hrU⟩ from
    Subtype.ext (coe_openInclusion _ r)]
  exact hne

private theorem localQuadratureAt_nonzeroSubOpen_of_opS_eq_zero (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    {δ : U → ℝ} (hδ_sm : ContMDiff I2 𝓘(ℝ) ∞ δ)
    (hSV : ∀ r : nonzeroSubOpen hδ_sm,
      opS (φ ∘ openInclusion (nonzeroSubOpen_le hδ_sm))
        (ε ∘ openInclusion (nonzeroSubOpen_le hδ_sm))
        (δ ∘ openInclusion (nonzeroSubOpen_le hδ_sm)) r = 0)
    (q₀ : nonzeroSubOpen hδ_sm) :
    let hVU := nonzeroSubOpen_le hδ_sm
    LocalQuadratureAt (φ ∘ openInclusion hVU) (hφ.comp (contMDiff_openInclusion hVU))
      (fun r : nonzeroSubOpen hδ_sm ↦
        Real.exp (ε (openInclusion hVU r)) / δ (openInclusion hVU r)) q₀ := by
  let hVU := nonzeroSubOpen_le hδ_sm
  have hincl := contMDiff_openInclusion hVU
  have hφ_V : ContMDiff I2 𝓘(ℝ) ∞ (φ ∘ openInclusion hVU) := hφ.comp hincl
  have hε_V : ContMDiff I2 𝓘(ℝ) ∞ (ε ∘ openInclusion hVU) := hε.comp hincl
  have hδ_V : ContMDiff I2 𝓘(ℝ) ∞ (δ ∘ openInclusion hVU) := hδ_sm.comp hincl
  have hδ_V0 := nonzeroSubOpen_ne_zero hδ_sm
  have hμ_int := (opS_eq_zero_iff_exp_div_isIntegratingFactor
    (φ ∘ openInclusion hVU) hφ_V hε_V hδ_V hδ_V0).1 hSV
  have hμ0 : Real.exp ((ε ∘ openInclusion hVU) q₀) / (δ ∘ openInclusion hVU) q₀ ≠ 0 :=
    div_ne_zero (Real.exp_ne_zero _) (hδ_V0 q₀)
  exact localQuadratureAt_of_isIntegratingFactor _ hφ_V hμ_int hμ0

/-- When `𝔖_ε(δ) = 0` on `U` and `δ(p₀) ≠ 0`, `e^{-ε} δ` is a global symmetrizing factor for `∂_u`
on `U` and `e^ε / δ` integrates the ODE by quadratures on `{p ∈ U | δ p ≠ 0}` around `p₀`
(Theorem 4.8, normal subcase 1a). -/
theorem isSymmetrizingFactor_and_quadrature_of_opS_jacobiCompDelta_eq_zero (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    {J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p}
    (hJ : IsRelativeJacobiField (DeformedSurface φ hφ ε hε) (deformedVecA φ hφ ε hε) J)
    (hS0 : ∀ p : U, opS φ ε (jacobiCompDelta φ hφ ε hε J) p = 0)
    {p₀ : U} (hδ0 : jacobiCompDelta φ hφ ε hε J p₀ ≠ 0) :
    let δ := jacobiCompDelta φ hφ ε hε J
    IsSymmetrizingFactor φ (partialUField U) (fun p : U ↦ Real.exp (-ε p) * δ p) ∧
      ∃ (V : Opens Plane) (hVU : V ≤ U) (q₀ : V), q₀.1 = p₀.1 ∧
        LocalQuadratureAt (φ ∘ openInclusion hVU)
          (hφ.comp (contMDiff_openInclusion hVU))
          (fun r : V ↦ Real.exp (ε (openInclusion hVU r)) / δ (openInclusion hVU r)) q₀ := by
  intro δ
  have hδ_sm := contMDiff_jacobiCompDelta φ hφ ε hε hJ.smooth_field
  refine ⟨(opS_eq_zero_iff_exp_neg_mul_isSymmetrizingFactor φ hφ hε hδ_sm).1 hS0, ?_⟩
  let q₀ : nonzeroSubOpen hδ_sm := ⟨p₀.1, ⟨p₀.2, hδ0⟩⟩
  have hSV : ∀ r : nonzeroSubOpen hδ_sm, opS (φ ∘ openInclusion (nonzeroSubOpen_le hδ_sm))
      (ε ∘ openInclusion (nonzeroSubOpen_le hδ_sm))
      (δ ∘ openInclusion (nonzeroSubOpen_le hδ_sm)) r = 0 := fun r ↦ by
    rw [opS_comp_openInclusion (nonzeroSubOpen_le hδ_sm) φ hφ hε hδ_sm r]; exact hS0 _
  exact ⟨nonzeroSubOpen hδ_sm, nonzeroSubOpen_le hδ_sm, q₀, rfl,
    localQuadratureAt_nonzeroSubOpen_of_opS_eq_zero φ hφ ε hε hδ_sm hSV q₀⟩

/-- Normal-case integration (**Theorem 4.8**, Case 1): whenever the normal component
`δ = g_ε(J, e^{-ε} ∂_u)` of a relative Jacobi field `J` on `S_ε` does not vanish at some `p₀ : U`,
the ODE integrates by quadratures on a nonempty open subset `V ≤ U` (requiring no connectedness of
`U`). -/
theorem integration_of_isRelativeJacobiField_deformed_of_delta_ne_zero (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    {J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p}
    (hJ : IsRelativeJacobiField (DeformedSurface φ hφ ε hε) (deformedVecA φ hφ ε hε) J)
    {p₀ : U} (hp₀ : jacobiCompDelta φ hφ ε hε J p₀ ≠ 0) :
    ∃ (V : Opens Plane) (hVU : V ≤ U) (q₀ : V) (μ : V → ℝ),
      LocalQuadratureAt (φ ∘ openInclusion hVU) (hφ.comp (contMDiff_openInclusion hVU)) μ q₀ := by
  let δ := jacobiCompDelta φ hφ ε hε J
  have hδ_sm := contMDiff_jacobiCompDelta φ hφ ε hε hJ.smooth_field
  let V : Opens Plane := nonzeroSubOpen hδ_sm
  let hVU : V ≤ U := nonzeroSubOpen_le hδ_sm
  by_cases hS_zero : ∀ q : V,
      opS (φ ∘ openInclusion hVU) (ε ∘ openInclusion hVU) (δ ∘ openInclusion hVU) q = 0
  · let q₀ : V := ⟨p₀.1, ⟨p₀.2, hp₀⟩⟩
    exact ⟨V, hVU, q₀, _,
      localQuadratureAt_nonzeroSubOpen_of_opS_eq_zero φ hφ ε hε hδ_sm hS_zero q₀⟩
  · push Not at hS_zero
    obtain ⟨q₁, hq₁⟩ := hS_zero
    rw [opS_comp_openInclusion hVU φ hφ hε hδ_sm q₁] at hq₁
    have hquad := exists_nhds_quadrature_of_opS_jacobiCompDelta_ne_zero φ hφ ε hε hJ hq₁
    refine ⟨U, le_rfl, openInclusion hVU q₁, fun p : U ↦ Real.exp (ε p) * opS φ ε δ p, ?_⟩
    have hincl_id : openInclusion (le_rfl : U ≤ U) = id := funext fun r ↦ by
      apply Subtype.ext; rw [coe_openInclusion]; rfl
    simpa only [hincl_id, Function.comp_id] using hquad

/-- In the tangential case `δ = 0`, `A(σ)` is a smooth first integral of `A` (Theorem 4.8,
Case 2). -/
theorem dirDeriv_jacobiCompSigma_isFirstIntegral (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    {J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p}
    (hJ : IsRelativeJacobiField (DeformedSurface φ hφ ε hε) (deformedVecA φ hφ ε hε) J) :
    IsFirstIntegral (odeVecField φ)
      (dirDeriv (odeVecField φ) (jacobiCompSigma φ hφ ε hε J)) := by
  have hAσ : ContMDiff I2 𝓘(ℝ) ∞ (dirDeriv (odeVecField φ) (jacobiCompSigma φ hφ ε hε J)) :=
    contMDiff_dirDeriv (contMDiff_odeVecField hφ)
      (by simpa using contMDiff_jacobiCompSigma φ hφ ε hε hJ.smooth_field)
  exact ⟨hAσ, fun p ↦ ((isRelativeJacobiField_deformed_iff_pde φ hφ ε hε hJ.smooth_field).1 hJ p).1⟩

end DeformedJacobiComponents

/-! ### Tangential Case (`δ = 0`), Errata Counterexample, and Theorem 4.8 -/

section TangentialCaseAndTheorem48

variable {U : Opens Plane}

/-- A vector field `J` on `S_ε` is **tangential affine** if `J = (c₁ + c₂ x) A` for constants
`c₁, c₂ : ℝ`. These are the trivial Jacobi fields relative to `A` defined in
`04_resubmissionMJM.tex`
(Section 4, before Theorem 4.8), satisfying the relative Jacobi equation for every ODE `du/dx = φ`.
-/
def IsTangentialAffineJacobiField (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    (J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p) : Prop :=
  ∃ c₁ c₂ : ℝ, J = fun p ↦ (c₁ + c₂ * coordX p.ofWithMetric.1) • deformedVecA φ hφ ε hε p

theorem isTangentialAffineJacobiField_iff (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    (J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p) :
    IsTangentialAffineJacobiField φ hφ ε hε J ↔
      ∃ c₁ c₂ : ℝ, J = fun p ↦ (c₁ + c₂ * coordX p.ofWithMetric.1) • deformedVecA φ hφ ε hε p :=
  Iff.rfl

/-- Every trivial relative Jacobi field `c A` is tangential affine. -/
theorem IsTrivialRelativeJacobiField.isTangentialAffineJacobiField (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    {J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p}
    (hJ : IsTrivialRelativeJacobiField (DeformedSurface φ hφ ε hε) (deformedVecA φ hφ ε hε) J) :
    IsTangentialAffineJacobiField φ hφ ε hε J := by
  rw [isTrivialRelativeJacobiField_iff] at hJ
  obtain ⟨c, rfl⟩ := hJ
  exact ⟨c, 0, funext fun p ↦ by simp⟩

/-- Every tangential affine vector field `J = (c₁ + c₂ x) A` is a Jacobi field relative to `A` on
`S_ε` for every smooth `φ` and `ε`. -/
theorem IsTangentialAffineJacobiField.isRelativeJacobiField (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    {J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p}
    (hJ : IsTangentialAffineJacobiField φ hφ ε hε J) :
    IsRelativeJacobiField (DeformedSurface φ hφ ε hε) (deformedVecA φ hφ ε hε) J := by
  obtain ⟨c₁, c₂, rfl⟩ := hJ
  let hF := isGlobalOrthonormalFrame_deformed φ hφ ε hε
  let s : U → ℝ := fun q ↦ c₁ + c₂ * coordX q.1
  have hs_sm : ContMDiff I2 𝓘(ℝ) ∞ s :=
    contMDiff_const.add (contMDiff_const.mul (contMDiff_coordX U))
  have hJ_sm : ContMDiff I2 I2.tangent ∞
      (fun p : DeformedSurface φ hφ ε hε ↦
        (((c₁ + c₂ * coordX p.ofWithMetric.1) • deformedVecA φ hφ ε hε p : TangentSpace I2 p) :
          TangentBundle I2 (DeformedSurface φ hφ ε hε))) :=
    (contMDiff_liftScalar (deformedMetric φ hφ ε hε) hs_sm).smul_section hF.smooth_fst
  rw [isRelativeJacobiField_deformed_iff_pde φ hφ ε hε hJ_sm]
  have hσ_eq : jacobiCompSigma φ hφ ε hε
      (fun p ↦ (c₁ + c₂ * coordX p.ofWithMetric.1) • deformedVecA φ hφ ε hε p) = s := by
    funext q
    have h11 : ⟪deformedVecA φ hφ ε hε (TauCeti.WithMetric.toWithMetric _ q),
        deformedVecA φ hφ ε hε (TauCeti.WithMetric.toWithMetric _ q)⟫_ℝ = 1 :=
      inner_self_eq_one_of_norm_eq_one (norm_deformedVecA φ hφ ε hε _)
    simp only [jacobiCompSigma_apply, real_inner_smul_left, h11, mul_one]; rfl
  have hδ_eq : jacobiCompDelta φ hφ ε hε
      (fun p ↦ (c₁ + c₂ * coordX p.ofWithMetric.1) • deformedVecA φ hφ ε hε p) =
      fun _ ↦ (0 : ℝ) := by
    funext q
    have h12 : ⟪deformedVecA φ hφ ε hε (TauCeti.WithMetric.toWithMetric _ q),
        deformedVecE2 φ hφ ε hε (TauCeti.WithMetric.toWithMetric _ q)⟫_ℝ = 0 :=
      (hF.orthonormal _).2 (by decide : (0 : Fin 2) ≠ 1)
    simp only [jacobiCompDelta_apply, real_inner_smul_left, h12, mul_zero]
  have hAs : dirDeriv (odeVecField φ) s = fun _ ↦ c₂ := by
    have hc1_sm : ContMDiff I2 𝓘(ℝ) ∞ (fun _ : U ↦ c₁) := contMDiff_const
    have hc2_sm : ContMDiff I2 𝓘(ℝ) ∞ (fun _ : U ↦ c₂) := contMDiff_const
    have hmul_sm : ContMDiff I2 𝓘(ℝ) ∞ (fun r : U ↦ c₂ • coordX r.1) :=
      hc2_sm.smul (contMDiff_coordX U)
    funext q
    change dirDeriv (odeVecField φ) ((fun _ : U ↦ c₁) + fun r : U ↦ c₂ • coordX r.1) q = c₂
    rw [dirDeriv_add (odeVecField φ) (hc1_sm.mdifferentiable (by simp) q)
      (hmul_sm.mdifferentiable (by simp) q), dirDeriv_const, zero_add,
      dirDeriv_const_smul (odeVecField φ) c₂ ((contMDiff_coordX U).mdifferentiable (by simp) q),
      dirDeriv_coordX, coordX_odeVecField, smul_eq_mul, mul_one]
  intro p
  rw [hσ_eq, hδ_eq, hAs, dirDeriv_const,
    show dirDeriv (odeVecField φ) (fun _ : U ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) from
      funext (dirDeriv_const (odeVecField φ) (0 : ℝ)),
    dirDeriv_const, mul_zero, add_zero]
  exact ⟨rfl, rfl⟩

/-- Witness showing that on `U = ⊤` (`ℝ²`), for every smooth `φ, ε : ⊤ → ℝ`, the tangential affine
field `J = x A` satisfies the relative Jacobi equation on `S_ε` with `δ = 0`, `A(σ) = 1`, and
`σ - 1·x = 0` identically zero, while not being a constant multiple `c A` (illustrating why
`04_resubmissionMJM.tex` defines all `J = (ax + b)A` as trivial Jacobi fields relative to `A`). -/
theorem coordX_smul_deformedVecA_counterexample (φ : (⊤ : Opens Plane) → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (ε : (⊤ : Opens Plane) → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) :
    let J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p :=
      fun p ↦ coordX p.ofWithMetric.1 • deformedVecA φ hφ ε hε p
    IsRelativeJacobiField (DeformedSurface φ hφ ε hε) (deformedVecA φ hφ ε hε) J ∧
      ¬ IsTrivialRelativeJacobiField (DeformedSurface φ hφ ε hε) (deformedVecA φ hφ ε hε) J ∧
      (∀ p : (⊤ : Opens Plane), jacobiCompDelta φ hφ ε hε J p = 0) ∧
      (∀ p : (⊤ : Opens Plane),
        dirDeriv (odeVecField φ) (jacobiCompSigma φ hφ ε hε J) p = 1) ∧
      (∀ p : (⊤ : Opens Plane), jacobiCompSigma φ hφ ε hε J p - 1 * coordX p.1 = 0) := by
  intro J
  have haff : IsTangentialAffineJacobiField φ hφ ε hε J :=
    ⟨0, 1, funext fun p ↦ by simp [J]⟩
  have hrel := haff.isRelativeJacobiField φ hφ ε hε
  have hσ_eq (p : (⊤ : Opens Plane)) : jacobiCompSigma φ hφ ε hε J p = coordX p.1 := by
    have h11 : ⟪deformedVecA φ hφ ε hε (TauCeti.WithMetric.toWithMetric _ p),
        deformedVecA φ hφ ε hε (TauCeti.WithMetric.toWithMetric _ p)⟫_ℝ = 1 :=
      inner_self_eq_one_of_norm_eq_one (norm_deformedVecA φ hφ ε hε _)
    simp only [jacobiCompSigma_apply, J, real_inner_smul_left, h11, mul_one]
  have hδ_eq (p : (⊤ : Opens Plane)) : jacobiCompDelta φ hφ ε hε J p = 0 := by
    have h12 : ⟪deformedVecA φ hφ ε hε (TauCeti.WithMetric.toWithMetric _ p),
        deformedVecE2 φ hφ ε hε (TauCeti.WithMetric.toWithMetric _ p)⟫_ℝ = 0 :=
      ((isGlobalOrthonormalFrame_deformed φ hφ ε hε).orthonormal _).2 (by decide : (0 : Fin 2) ≠ 1)
    simp only [jacobiCompDelta_apply, J, real_inner_smul_left, h12, mul_zero]
  have hnot_triv : ¬ IsTrivialRelativeJacobiField (DeformedSurface φ hφ ε hε)
      (deformedVecA φ hφ ε hε) J := by
    rw [isTrivialRelativeJacobiField_iff]; rintro ⟨c, hc⟩
    let p0 : (⊤ : Opens Plane) := ⟨mkPlane 0 0, trivial⟩
    let p1 : (⊤ : Opens Plane) := ⟨mkPlane 1 0, trivial⟩
    have h0 := congrArg (fun f : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p ↦
      ⟪f (TauCeti.WithMetric.toWithMetric _ p0),
        deformedVecA φ hφ ε hε (TauCeti.WithMetric.toWithMetric _ p0)⟫_ℝ) hc
    have h1 := congrArg (fun f : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p ↦
      ⟪f (TauCeti.WithMetric.toWithMetric _ p1),
        deformedVecA φ hφ ε hε (TauCeti.WithMetric.toWithMetric _ p1)⟫_ℝ) hc
    have hn0 : ⟪deformedVecA φ hφ ε hε (TauCeti.WithMetric.toWithMetric _ p0),
        deformedVecA φ hφ ε hε (TauCeti.WithMetric.toWithMetric _ p0)⟫_ℝ = 1 :=
      inner_self_eq_one_of_norm_eq_one (norm_deformedVecA φ hφ ε hε _)
    have hn1 : ⟪deformedVecA φ hφ ε hε (TauCeti.WithMetric.toWithMetric _ p1),
        deformedVecA φ hφ ε hε (TauCeti.WithMetric.toWithMetric _ p1)⟫_ℝ = 1 :=
      inner_self_eq_one_of_norm_eq_one (norm_deformedVecA φ hφ ε hε _)
    simp only [J, real_inner_smul_left, hn0, hn1, mul_one, p0, p1, coordX_mkPlane] at h0 h1
    linarith
  refine ⟨hrel, hnot_triv, hδ_eq, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [funext hσ_eq, dirDeriv_coordX, coordX_odeVecField]
  · rw [hσ_eq]; ring

private theorem isConst_of_mvfderiv_eq_zero {U : Opens Plane} (hU : IsPreconnected (U : Set Plane))
    {F : U → ℝ} (hF : ContMDiff I2 𝓘(ℝ) ∞ F)
    (hd : ∀ (p : U) (v : TangentSpace I2 p), mvfderiv I2 F p v = 0) :
    ∃ c : ℝ, ∀ p : U, F p = c := by
  by_cases hne : (U : Set Plane).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let p₀ : U := ⟨x₀, hx₀⟩
    refine ⟨F p₀, fun p ↦ ?_⟩
    let S : Set U := {q : U | F q = F p₀}
    have hS_closed : IsClosed S := isClosed_singleton.preimage hF.continuous
    have hS_open : IsOpen S := by
      rw [isOpen_iff_mem_nhds]; intro q hq
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (U.isOpen.mem_nhds q.2)
      classical
      let g : Plane → ℝ := fun x ↦ if hx : x ∈ U then F ⟨x, hx⟩ else 0
      have hg_deriv : ∀ x ∈ Metric.ball q.1 r,
          HasFDerivWithinAt g (0 : Plane →L[ℝ] ℝ) (Metric.ball q.1 r) x := by
        intro x hx
        have hxU : x ∈ U := hball hx
        let σ : Plane → U := fun y ↦ if hy : y ∈ U then ⟨y, hy⟩ else ⟨x, hxU⟩
        have hev : g =ᶠ[𝓝 x] F ∘ σ := by
          filter_upwards [U.isOpen.mem_nhds hxU] with y hy
          have hyU : y ∈ U := hy
          simp only [g, σ, Function.comp_apply, dite_eq_left hyU]
        have hF_fd : HasMFDerivAt I2 𝓘(ℝ) F (σ x) (0 : TangentSpace I2 (σ x) →L[ℝ] ℝ) := by
          have hm := ((hF (σ x)).mdifferentiableAt (by simp)).hasMFDerivAt
          have hmf0 : mfderiv I2 𝓘(ℝ) F (σ x) = 0 := by ext v; exact hd (σ x) v
          rwa [hmf0] at hm
        have hσ_sub : (Subtype.val ∘ σ) =ᶠ[𝓝 x] id := by
          filter_upwards [U.isOpen.mem_nhds hxU] with y hy
          have hyU : y ∈ U := hy
          simp only [Function.comp_apply, σ, dite_eq_left hyU, id_eq]
        have hσ_sm : ContMDiffAt 𝓘(ℝ, Plane) I2 ∞ σ x := by
          rw [← TauCeti.ContMDiffAt.subtypeVal_comp_iff U]
          exact contMDiffAt_id.congr_of_eventuallyEq hσ_sub
        have hσ_md := hσ_sm.mdifferentiableAt (by simp)
        have hcomp_m := (HasMFDerivAt.comp x hF_fd hσ_md.hasMFDerivAt).congr_mfderiv
          (by ext v; rfl)
        exact (hcomp_m.hasFDerivAt.congr_of_eventuallyEq hev).hasFDerivWithinAt
      have hconst (z : Plane) (hz : z ∈ Metric.ball q.1 r) : g z = g q.1 :=
        (convex_ball q.1 r).is_const_of_fderivWithin_eq_zero
          (fun x hx ↦ (hg_deriv x hx).differentiableWithinAt)
          (fun x hx ↦ (hg_deriv x hx).fderivWithin ((Metric.isOpen_ball.uniqueDiffOn) x hx))
          hz (Metric.mem_ball_self hr)
      have hsub_nhds : S ∈ 𝓝 q := by
        rw [nhds_subtype_eq_comap_nhdsWithin, Filter.mem_comap]
        refine ⟨Metric.ball q.1 r ∩ U, mem_nhdsWithin_of_mem_nhds
          (Filter.inter_mem (Metric.ball_mem_nhds q.1 hr) (U.isOpen.mem_nhds q.2)), ?_⟩
        rintro z ⟨hz_ball, hzU⟩
        change F ⟨z, hzU⟩ = F p₀
        have heq := hconst z hz_ball
        have hgz : g z = F ⟨z, hzU⟩ := dite_eq_left hzU
        have hgq : g q.1 = F q := dite_eq_left q.2
        rw [← hgz, heq, hgq]; exact hq
      exact hsub_nhds
    have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
    have hclopen : IsClopen S := ⟨hS_closed, hS_open⟩
    have hneS : S.Nonempty := ⟨p₀, rfl⟩
    have huniv : S = Set.univ := hclopen.eq_univ hneS
    have hp : p ∈ S := by rw [huniv]; trivial
    exact hp
  · refine ⟨0, fun p ↦ False.elim (hne ⟨p.1, p.2⟩)⟩

private theorem localQuadratureAt_of_nonconstant_firstIntegral {U : Opens Plane}
    (hU : IsPreconnected (U : Set Plane)) (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {F : U → ℝ} (hF : IsFirstIntegral (odeVecField φ) F) (hF_nc : ¬ ∃ c : ℝ, ∀ p : U, F p = c) :
    ∃ p₀ : U, LocalQuadratureAt φ hφ (dirDeriv (partialUField U) F) p₀ := by
  let μ : U → ℝ := dirDeriv (partialUField U) F
  have hμ_sm : ContMDiff I2 𝓘(ℝ) ∞ μ := contMDiff_dirDeriv (contMDiff_partialUField U) hF.1
  have hμ_int : IsIntegratingFactor φ hφ μ := by
    refine (isFirstIntegral_and_isIntegratingFactor_of_mextDeriv_eq φ hφ hF.1 hμ_sm
      fun p ↦ ?_).2
    ext v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, TauCeti.mextDeriv_ofFunction, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      odeForm_apply]
    have hsum := tangent_eq_coord_sum U p (v 0)
    have hAF := hF.2 p
    rw [dirDeriv_odeVecField] at hAF
    have hFx : dirDeriv (partialXField U) F p = -φ p * μ p := by dsimp only [μ]; linarith
    change mvfderiv I2 F p (v 0) = μ p * (-φ p * coordX (tangentSpaceCastModel I2 p (v 0)) +
      coordU (tangentSpaceCastModel I2 p (v 0)))
    conv_lhs => rw [hsum]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← dirDeriv_def, ← dirDeriv_def,
      hFx]
    dsimp only [μ]; ring
  have hex : ∃ p₀ : U, μ p₀ ≠ 0 := by
    by_contra hzero; push Not at hzero
    apply hF_nc
    refine isConst_of_mvfderiv_eq_zero hU hF.1 fun p v ↦ ?_
    conv_lhs => rw [tangent_eq_coord_sum U p v]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← dirDeriv_def, ← dirDeriv_def]
    have hAF := hF.2 p
    rw [dirDeriv_odeVecField] at hAF
    have hFu : dirDeriv (partialUField U) F p = 0 := hzero p
    rw [hFu, mul_zero, add_zero] at hAF
    rw [hAF, hFu, mul_zero, mul_zero, add_zero]
  obtain ⟨p₀, hp₀⟩ := hex
  exact ⟨p₀, localQuadratureAt_of_isIntegratingFactor φ hφ hμ_int hp₀⟩

/-- On an open set `U ⊆ ℝ²`, any non-tangential-affine relative Jacobi field on `S_ε` with
`δ = 0` produces a non-constant smooth first integral `F` of `A` on `U` (`F = A(σ)` if `A(σ)` is
non-constant, or `F = σ - k x` if `A(σ) = k`). -/
theorem exists_nonconstant_firstIntegral_of_tangential_jacobi {U : Opens Plane}
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    {J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p}
    (hJ : IsRelativeJacobiField (DeformedSurface φ hφ ε hε) (deformedVecA φ hφ ε hε) J)
    (hδ0 : ∀ p : U, jacobiCompDelta φ hφ ε hε J p = 0)
    (hJ_not : ¬ IsTangentialAffineJacobiField φ hφ ε hε J) :
    ∃ F : U → ℝ, IsFirstIntegral (odeVecField φ) F ∧ ¬ ∃ c : ℝ, ∀ p : U, F p = c := by
  let σ := jacobiCompSigma φ hφ ε hε J
  let Aσ := dirDeriv (odeVecField φ) σ
  have hσ_sm := contMDiff_jacobiCompSigma φ hφ ε hε hJ.smooth_field
  have hAσ_fi := dirDeriv_jacobiCompSigma_isFirstIntegral φ hφ ε hε hJ
  by_cases hAσ_const : ∃ k : ℝ, ∀ p : U, Aσ p = k
  · obtain ⟨k, hk⟩ := hAσ_const
    let F : U → ℝ := fun p ↦ jacobiCompSigma φ hφ ε hε J p - k * coordX p.1
    have hF_sm : ContMDiff I2 𝓘(ℝ) ∞ F :=
      hσ_sm.sub (contMDiff_const.mul (contMDiff_coordX U))
    have hk_sm : ContMDiff I2 𝓘(ℝ) ∞ (fun _ : U ↦ k) := contMDiff_const
    have hmul_sm : ContMDiff I2 𝓘(ℝ) ∞ (fun q : U ↦ k • coordX q.1) :=
      hk_sm.smul (contMDiff_coordX U)
    have hAF : ∀ p : U, dirDeriv (odeVecField φ) F p = 0 := fun p ↦ by
      change dirDeriv (odeVecField φ)
        (jacobiCompSigma φ hφ ε hε J - fun q : U ↦ k • coordX q.1) p = 0
      rw [dirDeriv_sub (odeVecField φ) (hσ_sm.mdifferentiable (by simp) p)
        (hmul_sm.mdifferentiable (by simp) p),
        dirDeriv_const_smul (odeVecField φ) k ((contMDiff_coordX U).mdifferentiable (by simp) p),
        dirDeriv_coordX, coordX_odeVecField, smul_eq_mul, mul_one]
      exact sub_eq_zero.mpr (hk p)
    have hF_nc : ¬ ∃ c : ℝ, ∀ p : U, F p = c := by
      rintro ⟨c₁, hc₁⟩
      apply hJ_not
      refine ⟨c₁, k, funext fun q ↦ ?_⟩
      have hJ_rep := eq_liftScalar_smul_deformedVecA_add_deformedVecE2 φ hφ ε hε J q
      rw [hJ_rep, liftScalar_apply, liftScalar_apply, hδ0 q.ofWithMetric, zero_smul, add_zero]
      have hσq : jacobiCompSigma φ hφ ε hε J q.ofWithMetric = c₁ + k * coordX q.ofWithMetric.1 := by
        have hq := hc₁ q.ofWithMetric
        dsimp only [F] at hq; linarith
      rw [hσq]
    exact ⟨F, ⟨hF_sm, hAF⟩, hF_nc⟩
  · exact ⟨Aσ, hAσ_fi, hAσ_const⟩

/-- **Theorem 4.8** (`th:Jacobi`): on a connected open subset `U ⊆ ℝ²` (`IsPreconnected`), any
non-trivial relative Jacobi field `J` on a deformed surface `S_ε` (i.e. `J ≠ (c₁ + c₂ x) A`) leads
to the integration by quadratures of `du/dx = φ(x, u)` on a nonempty open subset `V ≤ U` (yielding
a smooth integrating factor `μ : V → ℝ` with `μ(p₀) ≠ 0` and local primitive `F` on `W ∈ 𝓝 p₀`
satisfying `dF = μ ω`, `A(F) = 0`, `∂_u F = μ ≠ 0`). -/
theorem integration_of_isRelativeJacobiField_deformed {U : Opens Plane}
    (hU : IsPreconnected (U : Set Plane)) (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    {J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p}
    (hJ : IsRelativeJacobiField (DeformedSurface φ hφ ε hε) (deformedVecA φ hφ ε hε) J)
    (hJ_not : ¬ IsTangentialAffineJacobiField φ hφ ε hε J) :
    ∃ (V : Opens Plane) (hVU : V ≤ U) (p₀ : V) (μ : V → ℝ),
      LocalQuadratureAt (φ ∘ openInclusion hVU) (hφ.comp (contMDiff_openInclusion hVU)) μ p₀ := by
  let δ := jacobiCompDelta φ hφ ε hε J
  by_cases hδ_zero : ∀ p : U, δ p = 0
  · obtain ⟨F, hF, hF_nc⟩ :=
      exists_nonconstant_firstIntegral_of_tangential_jacobi φ hφ ε hε hJ hδ_zero hJ_not
    obtain ⟨p₀, hquad⟩ := localQuadratureAt_of_nonconstant_firstIntegral hU φ hφ hF hF_nc
    refine ⟨U, le_rfl, p₀, dirDeriv (partialUField U) F, ?_⟩
    have hincl : openInclusion (le_rfl : U ≤ U) = id := funext fun r ↦ by
      apply Subtype.ext; rw [coe_openInclusion]; rfl
    simpa only [hincl, Function.comp_id] using hquad
  · push Not at hδ_zero
    obtain ⟨p₀, hp₀⟩ := hδ_zero
    exact integration_of_isRelativeJacobiField_deformed_of_delta_ne_zero φ hφ ε hε hJ hp₀

end TangentialCaseAndTheorem48

end Papers.arxiv_2312_04489

end
