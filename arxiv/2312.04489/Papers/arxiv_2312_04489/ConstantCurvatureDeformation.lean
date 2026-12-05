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

public import Papers.arxiv_2312_04489.DeformedJacobiIntegration

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

/-!
# Constant-Curvature Deformations, Worked Examples, and Volume Preservation

This module completes the formalization of Section 4 (`arXiv:2312.04489`, lines 1138–1328) under
standard Lean axioms: integration by quadratures from deformations to constant curvature (Theorem
4.9 and Corollary 4.12), the explicit constant-positive-curvature (`K_ε = 1`) and
constant-negative-curvature (`K_ε = -1`) ODE examples (Examples 4.10 and 4.11), and the
zero-curvature integrating-factor deformation `ε = ln μ` together with volume-form invariance under
the flow of `A` (Remarks 4.13 and 4.14).

## Main declarations and source correspondence (`arXiv:2312.04489`, §4)

* **Theorem 4.9 (`th:curv`) & Corollary 4.12 (`cor:constant`)**: `constCurvDelta`,
  `contDiff_constCurvDelta`, `deriv_deriv_constCurvDelta_add_mul_eq_zero`,
  `isRelativeJacobiField_constCurvDelta`,
  `exists_quadrature_of_constant_gaussianCurvature_deformed`,
  `gaussianCurvature_deformed_zero`, `exists_quadrature_of_constant_gaussianCurvature_assoc`.
* **Example 4.10 (`ex:defpos`, `odeEx3`)**: `exPosDomain`, `exPos_base_mem`, `exPosPhi`,
  `contMDiff_exPosPhi`, `exPosEps`, `contMDiff_exPosEps`, `gaussianCurvature_assoc_exPosPhi`,
  `deformedDelta_exPos`, `gaussianCurvature_deformed_exPos`, `opS_sin_exPos`,
  `opT_opS_sin_exPos`, `exPos_integratingFactor`.
* **Example 4.11 (`odeEx4`)**: `exNegDomain`, `exNeg_base_mem`, `exNegPhi`,
  `contMDiff_exNegPhi`, `exNegEps`, `contMDiff_exNegEps`, `gaussianCurvature_assoc_exNegPhi`,
  `deformedDelta_exNeg`, `gaussianCurvature_deformed_exNeg`, `opS_sinh_exNeg`,
  `opT_opS_sinh_exNeg`, `exNeg_integratingFactor`.
* **Remark 4.13 (`IFdef0`) & Remark 4.14 (`rem:final`)**:
  `deformedDelta_log_of_isIntegratingFactor`,
  `gaussianCurvature_deformed_log_of_isIntegratingFactor`,
  `exists_posSubOpen_zeroCurvature_of_isIntegratingFactor`, `deformedVolumeForm`,
  `deformedVolumeForm_eq_exp_mul_stdAreaForm`, `deformedAreaForm_log_eq_mu_smul_stdAreaForm`,
  `mlieDerivForm_deformedAreaForm_log_eq_zero`,
  `mlieDerivForm_deformedVecA_deformedVolumeForm_log_eq_zero`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold Set TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2312_04489

/-! ### Coordinate `HasDerivAt` Chain-Rule Helpers -/

private theorem dirDeriv_hasDerivAt_coordX {U : Opens Plane} (V : Π p : U, TangentSpace I2 p)
    {f : ℝ → ℝ} {f' : ℝ} {p : U} (hd : HasDerivAt f f' (coordX p.1)) :
    dirDeriv V (fun q : U ↦ f (coordX q.1)) p =
      f' * coordX (tangentSpaceCastModel I2 p (V p)) := by
  rw [dirDeriv_comp_coordX V hd.differentiableAt, hd.deriv]

private theorem dirDeriv_hasDerivAt_coordU {U : Opens Plane} (V : Π p : U, TangentSpace I2 p)
    {f : ℝ → ℝ} {f' : ℝ} {p : U} (hd : HasDerivAt f f' (coordU p.1)) :
    dirDeriv V (fun q : U ↦ f (coordU q.1)) p =
      f' * coordU (tangentSpaceCastModel I2 p (V p)) := by
  rw [dirDeriv_comp_coordU V hd.differentiableAt, hd.deriv]

/-! ### Constant-Curvature Integration: Theorem 4.9 (`th:curv`) and Corollary 4.12 -/

section ConstantCurvatureTheorem

/-- Classical general solution `δ(x)` of `δ'' + k δ = 0` (`eq:deltaKcte`) parametrized by
`k, a, b : ℝ`. -/
def constCurvDelta (k a b x : ℝ) : ℝ :=
  if 0 < k then a * Real.cos (√k * x) + b * Real.sin (√k * x)
  else if k = 0 then a + b * x
  else a * Real.cosh (√(-k) * x) + b * Real.sinh (√(-k) * x)

theorem constCurvDelta_def (k a b x : ℝ) :
    constCurvDelta k a b x =
      if 0 < k then a * Real.cos (√k * x) + b * Real.sin (√k * x)
      else if k = 0 then a + b * x
      else a * Real.cosh (√(-k) * x) + b * Real.sinh (√(-k) * x) := by
  rw [constCurvDelta]

theorem contDiff_constCurvDelta (k a b : ℝ) : ContDiff ℝ ∞ (constCurvDelta k a b) := by
  by_cases hk : 0 < k
  · have heq : constCurvDelta k a b =
        fun x ↦ a * Real.cos (√k * x) + b * Real.sin (√k * x) := funext fun x ↦ by
      rw [constCurvDelta_def, ite_eq_left hk]
    rw [heq]
    exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  · by_cases hk0 : k = 0
    · have heq : constCurvDelta k a b = fun x ↦ a + b * x := funext fun x ↦ by
        rw [constCurvDelta_def, ite_eq_right hk, ite_eq_left hk0]
      rw [heq]; exact contDiff_const.add (contDiff_const.mul contDiff_id)
    · have heq : constCurvDelta k a b =
          fun x ↦ a * Real.cosh (√(-k) * x) + b * Real.sinh (√(-k) * x) := funext fun x ↦ by
        rw [constCurvDelta_def, ite_eq_right hk, ite_eq_right hk0]
      rw [heq]
      exact (contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))).add
        (contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)))

private theorem constCurvDelta_second_hasDerivAt (k a b x : ℝ) :
    HasDerivAt (deriv (constCurvDelta k a b)) (-k * constCurvDelta k a b x) x := by
  by_cases hk : 0 < k
  · have heq : constCurvDelta k a b =
        fun t ↦ a * Real.cos (√k * t) + b * Real.sin (√k * t) := funext fun t ↦ by
      rw [constCurvDelta_def, ite_eq_left hk]
    let d1 : ℝ → ℝ := fun t ↦ -a * √k * Real.sin (√k * t) + b * √k * Real.cos (√k * t)
    have hd1 : ∀ t, HasDerivAt (constCurvDelta k a b) (d1 t) t := fun t ↦ by
      rw [heq]
      have harg : HasDerivAt (fun r : ℝ ↦ √k * r) (√k) t := by
        simpa using (hasDerivAt_id t).const_mul (√k)
      have hc := (Real.hasDerivAt_cos (√k * t)).comp t harg
      have hs := (Real.hasDerivAt_sin (√k * t)).comp t harg
      exact ((hc.const_mul a).add (hs.const_mul b)).congr_deriv (by dsimp only [d1]; ring)
    have hderiv_eq : deriv (constCurvDelta k a b) = d1 := funext fun t ↦ (hd1 t).deriv
    rw [hderiv_eq]
    have harg : HasDerivAt (fun r : ℝ ↦ √k * r) (√k) x := by
      simpa using (hasDerivAt_id x).const_mul (√k)
    have hs := (Real.hasDerivAt_sin (√k * x)).comp x harg
    have hc := (Real.hasDerivAt_cos (√k * x)).comp x harg
    refine ((hs.const_mul (-a * √k)).add (hc.const_mul (b * √k))).congr_deriv ?_
    rw [constCurvDelta_def, ite_eq_left hk]
    have hsq : √k ^ 2 = k := Real.sq_sqrt hk.le
    calc
      -a * √k * (Real.cos (√k * x) * √k) + b * √k * (-Real.sin (√k * x) * √k)
        = -(√k ^ 2) * (a * Real.cos (√k * x) + b * Real.sin (√k * x)) := by ring
      _ = -k * (a * Real.cos (√k * x) + b * Real.sin (√k * x)) := by rw [hsq]
  · by_cases hk0 : k = 0
    · have heq : constCurvDelta k a b = fun t ↦ a + b * t := funext fun t ↦ by
        rw [constCurvDelta_def, ite_eq_right hk, ite_eq_left hk0]
      have hderiv_eq : deriv (constCurvDelta k a b) = fun _ ↦ b := funext fun t ↦ by
        rw [heq]
        exact (((hasDerivAt_id t).const_mul b).const_add a).congr_deriv (by ring) |>.deriv
      rw [hderiv_eq, hk0, neg_zero, zero_mul]
      exact hasDerivAt_const x b
    · have hkn : k < 0 := lt_of_le_of_ne (not_lt.mp hk) hk0
      have heq : constCurvDelta k a b =
          fun t ↦ a * Real.cosh (√(-k) * t) + b * Real.sinh (√(-k) * t) := funext fun t ↦ by
        rw [constCurvDelta_def, ite_eq_right hk, ite_eq_right hk0]
      let d1 : ℝ → ℝ := fun t ↦ a * √(-k) * Real.sinh (√(-k) * t) +
        b * √(-k) * Real.cosh (√(-k) * t)
      have hd1 : ∀ t, HasDerivAt (constCurvDelta k a b) (d1 t) t := fun t ↦ by
        rw [heq]
        have harg : HasDerivAt (fun r : ℝ ↦ √(-k) * r) (√(-k)) t := by
          simpa using (hasDerivAt_id t).const_mul (√(-k))
        have hc := (Real.hasDerivAt_cosh (√(-k) * t)).comp t harg
        have hs := (Real.hasDerivAt_sinh (√(-k) * t)).comp t harg
        exact ((hc.const_mul a).add (hs.const_mul b)).congr_deriv (by dsimp only [d1]; ring)
      have hderiv_eq : deriv (constCurvDelta k a b) = d1 := funext fun t ↦ (hd1 t).deriv
      rw [hderiv_eq]
      have harg : HasDerivAt (fun r : ℝ ↦ √(-k) * r) (√(-k)) x := by
        simpa using (hasDerivAt_id x).const_mul (√(-k))
      have hs := (Real.hasDerivAt_sinh (√(-k) * x)).comp x harg
      have hc := (Real.hasDerivAt_cosh (√(-k) * x)).comp x harg
      refine ((hs.const_mul (a * √(-k))).add (hc.const_mul (b * √(-k)))).congr_deriv ?_
      rw [constCurvDelta_def, ite_eq_right hk, ite_eq_right hk0]
      have hsq : √(-k) ^ 2 = -k := Real.sq_sqrt (neg_nonneg.mpr hkn.le)
      calc
        a * √(-k) * (Real.cosh (√(-k) * x) * √(-k)) +
            b * √(-k) * (Real.sinh (√(-k) * x) * √(-k))
          = √(-k) ^ 2 * (a * Real.cosh (√(-k) * x) + b * Real.sinh (√(-k) * x)) := by ring
        _ = -k * (a * Real.cosh (√(-k) * x) + b * Real.sinh (√(-k) * x)) := by rw [hsq]

/-- Every `constCurvDelta k a b` satisfies the second-order ODE `δ'' + k δ = 0` (`eqDeltaKcte`). -/
theorem deriv_deriv_constCurvDelta_add_mul_eq_zero (k a b x : ℝ) :
    deriv (deriv (constCurvDelta k a b)) x + k * constCurvDelta k a b x = 0 := by
  rw [(constCurvDelta_second_hasDerivAt k a b x).deriv]; ring

/-- On a deformed surface `S_ε` of constant Gaussian curvature `k`, `J = δ(x) e^{-ε} ∂_u` is a
Jacobi field relative to `A` whenever `δ = constCurvDelta k a b`. -/
theorem isRelativeJacobiField_constCurvDelta {U : Opens Plane} (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) (k a b : ℝ)
    (hK : ∀ p : DeformedSurface φ hφ ε hε, gaussianCurvature (DeformedSurface φ hφ ε hε) p = k) :
    let δ : U → ℝ := fun p ↦ constCurvDelta k a b (coordX p.1)
    let J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p :=
      fun p ↦ liftScalar (deformedMetric φ hφ ε hε) δ p • deformedVecE2 φ hφ ε hε p
    IsRelativeJacobiField (DeformedSurface φ hφ ε hε) (deformedVecA φ hφ ε hε) J := by
  intro δ J
  let hF := isGlobalOrthonormalFrame_deformed φ hφ ε hε
  have hδ_sm : ContMDiff I2 𝓘(ℝ) ∞ δ :=
    (contDiff_constCurvDelta k a b).contMDiff.comp (contMDiff_coordX U)
  have hJ_sm : ContMDiff I2 I2.tangent ∞
      (fun p : DeformedSurface φ hφ ε hε ↦ (J p : TangentBundle I2 (DeformedSurface φ hφ ε hε))) :=
    (contMDiff_liftScalar (deformedMetric φ hφ ε hε) hδ_sm).smul_section hF.smooth_snd
  have hσ_eq : jacobiCompSigma φ hφ ε hε J = fun _ ↦ (0 : ℝ) := funext fun p ↦ by
    have h21 : ⟪deformedVecE2 φ hφ ε hε (TauCeti.WithMetric.toWithMetric _ p),
        deformedVecA φ hφ ε hε (TauCeti.WithMetric.toWithMetric _ p)⟫_ℝ = 0 :=
      (hF.orthonormal _).2 (by decide : (1 : Fin 2) ≠ 0)
    simp only [jacobiCompSigma_apply, J, real_inner_smul_left, h21, mul_zero]
  have hδ_eq : jacobiCompDelta φ hφ ε hε J = δ := funext fun p ↦ by
    have h22 : ⟪deformedVecE2 φ hφ ε hε (TauCeti.WithMetric.toWithMetric _ p),
        deformedVecE2 φ hφ ε hε (TauCeti.WithMetric.toWithMetric _ p)⟫_ℝ = 1 :=
      inner_self_eq_one_of_norm_eq_one (norm_deformedVecE2 φ hφ ε hε _)
    simp only [jacobiCompDelta_apply, J, liftScalar_apply, real_inner_smul_left, h22, mul_one]
  have hAδ : dirDeriv (odeVecField φ) δ = fun q : U ↦ deriv (constCurvDelta k a b) (coordX q.1) :=
    funext fun q ↦ by
      rw [show δ = fun r : U ↦ constCurvDelta k a b (coordX r.1) from rfl,
        dirDeriv_comp_coordX (odeVecField φ) ((contDiff_constCurvDelta k a b).differentiable
          (by simp) (coordX q.1)), coordX_odeVecField, mul_one]
  have hA2δ : dirDeriv (odeVecField φ) (dirDeriv (odeVecField φ) δ) =
      fun q : U ↦ deriv (deriv (constCurvDelta k a b)) (coordX q.1) := funext fun q ↦ by
    rw [hAδ, dirDeriv_comp_coordX (odeVecField φ)
      (constCurvDelta_second_hasDerivAt k a b (coordX q.1)).differentiableAt,
      coordX_odeVecField, mul_one]
  rw [isRelativeJacobiField_deformed_iff_pde φ hφ ε hε hJ_sm]
  intro p
  rw [hσ_eq, hδ_eq, hA2δ,
    show dirDeriv (odeVecField φ) (fun _ : U ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) from
      funext (dirDeriv_const (odeVecField φ) (0 : ℝ)),
    dirDeriv_const, hK _]
  exact ⟨rfl, deriv_deriv_constCurvDelta_add_mul_eq_zero k a b (coordX p.1)⟩

/-- **Theorem 4.9** (`th:curv`): if `ε ∈ C^∞(U)` deforms `S_0` to a surface `S_ε` of constant
Gaussian curvature `k : ℝ`, then `du/dx = φ(x, u)` integrates by quadratures on a nonempty open
subset `V ≤ U`. -/
theorem exists_quadrature_of_constant_gaussianCurvature_deformed {U : Opens Plane}
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    (k : ℝ) (hK : ∀ p : DeformedSurface φ hφ ε hε,
      gaussianCurvature (DeformedSurface φ hφ ε hε) p = k) (p₀ : U) :
    ∃ (V : Opens Plane) (hVU : V ≤ U) (q₀ : V) (μ : V → ℝ),
      LocalQuadratureAt (φ ∘ openInclusion hVU) (hφ.comp (contMDiff_openInclusion hVU)) μ q₀ := by
  let x₀ : ℝ := coordX p₀.1
  let a : ℝ := if 0 < k then Real.cos (√k * x₀) else 1
  let b : ℝ := if 0 < k then Real.sin (√k * x₀) else 0
  let δ : U → ℝ := fun p ↦ constCurvDelta k a b (coordX p.1)
  let J : Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p :=
    fun p ↦ liftScalar (deformedMetric φ hφ ε hε) δ p • deformedVecE2 φ hφ ε hε p
  have hJ := isRelativeJacobiField_constCurvDelta φ hφ ε hε k a b hK
  have hδp₀ : jacobiCompDelta φ hφ ε hε J p₀ ≠ 0 := by
    have h22 : ⟪deformedVecE2 φ hφ ε hε (TauCeti.WithMetric.toWithMetric _ p₀),
        deformedVecE2 φ hφ ε hε (TauCeti.WithMetric.toWithMetric _ p₀)⟫_ℝ = 1 :=
      inner_self_eq_one_of_norm_eq_one (norm_deformedVecE2 φ hφ ε hε _)
    rw [jacobiCompDelta_apply]
    simp only [J, liftScalar_apply, real_inner_smul_left, h22, mul_one]
    change constCurvDelta k a b x₀ ≠ 0
    by_cases hk : 0 < k
    · rw [constCurvDelta_def, ite_eq_left hk]
      simp only [a, b, ite_eq_left hk]
      have h1 : Real.cos (√k * x₀) * Real.cos (√k * x₀) +
          Real.sin (√k * x₀) * Real.sin (√k * x₀) = 1 := by
        rw [← sq, ← sq]; exact Real.cos_sq_add_sin_sq _
      rw [h1]; exact one_ne_zero
    · by_cases hk0 : k = 0
      · rw [constCurvDelta_def, ite_eq_right hk, ite_eq_left hk0]
        simp only [a, b, ite_eq_right hk, zero_mul, add_zero]
        exact one_ne_zero
      · rw [constCurvDelta_def, ite_eq_right hk, ite_eq_right hk0]
        simp only [a, b, ite_eq_right hk, one_mul, zero_mul, add_zero]
        exact (Real.cosh_pos _).ne'
  exact integration_of_isRelativeJacobiField_deformed_of_delta_ne_zero φ hφ ε hε hJ hδp₀

/-- At `ε = 0`, the Gaussian curvature of `S_0` coincides pointwise with that of `AssocSurface`. -/
theorem gaussianCurvature_deformed_zero {U : Opens Plane} (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (p : U) :
    gaussianCurvature (DeformedSurface φ hφ (fun _ ↦ 0) contMDiff_const)
        (TauCeti.WithMetric.toWithMetric (deformedMetric φ hφ (fun _ ↦ 0) contMDiff_const) p) =
      gaussianCurvature (AssocSurface φ hφ)
        (TauCeti.WithMetric.toWithMetric (assocMetric φ hφ) p) := by
  have hd0 : ∀ q : U, deformedDelta φ (fun _ ↦ 0) q = dirDeriv (partialUField U) φ q :=
    fun q ↦ by rw [deformedDelta_apply, dirDeriv_const, zero_add]
  rw [gaussianCurvature_deformed, gaussianCurvature_assoc_eq_neg_dirDeriv_add_sq, funext hd0]

/-- **Corollary 4.12** (`cor:constant`): if the associated surface `S` itself has constant Gaussian
curvature `k : ℝ`, then `du/dx = φ(x, u)` integrates by quadratures on a nonempty open subset
`V ≤ U`. -/
theorem exists_quadrature_of_constant_gaussianCurvature_assoc {U : Opens Plane}
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (k : ℝ)
    (hK : ∀ p : AssocSurface φ hφ, gaussianCurvature (AssocSurface φ hφ) p = k) (p₀ : U) :
    ∃ (V : Opens Plane) (hVU : V ≤ U) (q₀ : V) (μ : V → ℝ),
      LocalQuadratureAt (φ ∘ openInclusion hVU) (hφ.comp (contMDiff_openInclusion hVU)) μ q₀ :=
  exists_quadrature_of_constant_gaussianCurvature_deformed φ hφ (fun _ ↦ 0) contMDiff_const k
    (fun p ↦ by
      rw [← TauCeti.WithMetric.toWithMetric_ofWithMetric
        (deformedMetric φ hφ (fun _ ↦ 0) contMDiff_const) p,
        gaussianCurvature_deformed_zero]
      exact hK _)
    p₀

end ConstantCurvatureTheorem

/-! ### Example 4.10 (`ex:defpos`): Positive-Curvature Deformation (`K_ε = 1`) for `du/dx = u²` -/

section ExamplePositiveCurvature

/-- Open domain `U = {(x, u) ∈ ℝ² : u ≠ 0 ∧ 0 < sin(1/u)}` for Example 4.10. -/
def exPosDomain : Opens Plane where
  carrier := {p : Plane | coordU p ≠ 0 ∧ 0 < Real.sin (1 / coordU p)}
  is_open' := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨hu0, hsin⟩
    have hcontU : Continuous (coordU : Plane → ℝ) :=
      (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).continuous
    have hcontS : ContinuousAt (fun q : Plane ↦ Real.sin (1 / coordU q)) p :=
      Real.continuous_sin.continuousAt.comp ((continuousAt_const).div hcontU.continuousAt hu0)
    exact Filter.inter_mem ((isOpen_ne.preimage hcontU).mem_nhds hu0)
      (hcontS.eventually (Ioi_mem_nhds hsin))

theorem exPosDomain_def :
    (exPosDomain : Set Plane) = {p : Plane | coordU p ≠ 0 ∧ 0 < Real.sin (1 / coordU p)} := by
  rw [exPosDomain]; rfl

@[simp]
theorem mem_exPosDomain (p : Plane) :
    p ∈ exPosDomain ↔ coordU p ≠ 0 ∧ 0 < Real.sin (1 / coordU p) := by
  rw [← SetLike.mem_coe, exPosDomain_def]; rfl

/-- Base point `(0, 1)` lies in `exPosDomain`, witnessing that `exPosDomain` is nonempty. -/
theorem exPos_base_mem : mkPlane 0 1 ∈ exPosDomain := by
  rw [mem_exPosDomain, coordU_mkPlane, one_div_one]
  exact ⟨one_ne_zero, Real.sin_pos_of_pos_of_le_one zero_lt_one le_rfl⟩

/-- Right-hand side `φ(x, u) = u²` of `odeEx3` on `exPosDomain`. -/
def exPosPhi (p : exPosDomain) : ℝ := coordU p.1 ^ 2

theorem exPosPhi_def (p : exPosDomain) : exPosPhi p = coordU p.1 ^ 2 := by rw [exPosPhi]

@[simp]
theorem exPosPhi_apply (p : exPosDomain) : exPosPhi p = coordU p.1 ^ 2 := by rw [exPosPhi_def]

theorem contMDiff_exPosPhi : ContMDiff I2 𝓘(ℝ) ∞ exPosPhi := by
  rw [funext exPosPhi_def]; exact (contMDiff_coordU exPosDomain).pow 2

/-- Deformation parameter `ε(x, u) = ln(sin(1/u) / u²)` in Example 4.10. -/
def exPosEps (p : exPosDomain) : ℝ := Real.log (Real.sin (1 / coordU p.1) / coordU p.1 ^ 2)

theorem exPosEps_def (p : exPosDomain) :
    exPosEps p = Real.log (Real.sin (1 / coordU p.1) / coordU p.1 ^ 2) := by
  rw [exPosEps]

@[simp]
theorem exPosEps_apply (p : exPosDomain) :
    exPosEps p = Real.log (Real.sin (1 / coordU p.1) / coordU p.1 ^ 2) := by
  rw [exPosEps_def]

theorem contMDiff_exPosEps : ContMDiff I2 𝓘(ℝ) ∞ exPosEps := fun p ↦ by
  have hu0 : coordU p.1 ≠ 0 := ((mem_exPosDomain p.1).mp p.2).1
  have hsin : 0 < Real.sin (1 / coordU p.1) := ((mem_exPosDomain p.1).mp p.2).2
  have harg_sm : ContMDiff I2 𝓘(ℝ) ∞
      (fun q : exPosDomain ↦ Real.sin (1 / coordU q.1) / coordU q.1 ^ 2) := fun q ↦ by
    have hq0 : coordU q.1 ≠ 0 := ((mem_exPosDomain q.1).mp q.2).1
    have hinv_sm : ContMDiffAt I2 𝓘(ℝ) ∞ (fun r : exPosDomain ↦ 1 / coordU r.1) q :=
      contMDiffAt_const.div₀ ((contMDiff_coordU exPosDomain) q) hq0
    exact (Real.contDiff_sin.contMDiff.contMDiffAt.comp q hinv_sm).div₀
      (((contMDiff_coordU exPosDomain) q).pow 2) (pow_ne_zero 2 hq0)
  have harg_ne : Real.sin (1 / coordU p.1) / coordU p.1 ^ 2 ≠ 0 :=
    (div_pos hsin (sq_pos_of_ne_zero hu0)).ne'
  rw [funext exPosEps_def]
  exact (Real.contDiffAt_log.mpr harg_ne).contMDiffAt.comp p (harg_sm p)

/-- Associated Gaussian curvature `K_0 = -6 u²` of `du/dx = u²` in Example 4.10. -/
theorem gaussianCurvature_assoc_exPosPhi (p : AssocSurface exPosPhi contMDiff_exPosPhi) :
    gaussianCurvature (AssocSurface exPosPhi contMDiff_exPosPhi) p =
      -6 * coordU p.ofWithMetric.1 ^ 2 := by
  have hφu : dirDeriv (partialUField exPosDomain) exPosPhi = fun q : exPosDomain ↦ 2 * coordU q.1 :=
    funext fun q ↦ by
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * coordU q.1) (coordU q.1) := by
        simpa using hasDerivAt_pow 2 (coordU q.1)
      rw [show exPosPhi = fun r : exPosDomain ↦ (fun u : ℝ ↦ u ^ 2) (coordU r.1) from
          funext exPosPhi_def,
        dirDeriv_hasDerivAt_coordU (partialUField exPosDomain) hsq,
        partialUField_apply, coordU_basisU, mul_one]
  have hAφu (q : exPosDomain) :
      dirDeriv (odeVecField exPosPhi) (dirDeriv (partialUField exPosDomain) exPosPhi) q =
        2 * coordU q.1 ^ 2 := by
    have hd2 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 (coordU q.1) := by
      simpa using (hasDerivAt_id (coordU q.1)).const_mul 2
    rw [hφu, show (fun r : exPosDomain ↦ 2 * coordU r.1) =
        fun r : exPosDomain ↦ (fun u : ℝ ↦ 2 * u) (coordU r.1) from rfl,
      dirDeriv_hasDerivAt_coordU (odeVecField exPosPhi) hd2, coordU_odeVecField, exPosPhi_apply]
  rw [gaussianCurvature_assoc_eq_neg_dirDeriv_add_sq, hAφu, hφu]; dsimp only; ring

/-- `Δ_ε = -cot(1/u)` for Example 4.10. -/
theorem deformedDelta_exPos (p : exPosDomain) :
    deformedDelta exPosPhi exPosEps p = -Real.cos (1 / coordU p.1) / Real.sin (1 / coordU p.1) := by
  have hu0 : coordU p.1 ≠ 0 := ((mem_exPosDomain p.1).mp p.2).1
  have hsin : 0 < Real.sin (1 / coordU p.1) := ((mem_exPosDomain p.1).mp p.2).2
  have hinv_d : HasDerivAt (fun u : ℝ ↦ 1 / u) (-1 / coordU p.1 ^ 2) (coordU p.1) :=
    ((hasDerivAt_const (coordU p.1) (1 : ℝ)).div (hasDerivAt_id (coordU p.1)) hu0).congr_deriv
      (by simp only [id_eq]; ring)
  have hsin_d : HasDerivAt (fun u : ℝ ↦ Real.sin (1 / u))
      (Real.cos (1 / coordU p.1) * (-1 / coordU p.1 ^ 2)) (coordU p.1) := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (1 / coordU p.1)).comp _ hinv_d
  have hpow_d : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * coordU p.1) (coordU p.1) := by
    simpa using hasDerivAt_pow 2 (coordU p.1)
  have hquo_d : HasDerivAt (fun u : ℝ ↦ Real.sin (1 / u) / u ^ 2)
      ((-Real.cos (1 / coordU p.1) - 2 * coordU p.1 * Real.sin (1 / coordU p.1)) /
        coordU p.1 ^ 4) (coordU p.1) :=
    (hsin_d.div hpow_d (pow_ne_zero 2 hu0)).congr_deriv (by field_simp [hu0])
  have hlog_d : HasDerivAt (fun u : ℝ ↦ Real.log (Real.sin (1 / u) / u ^ 2))
      ((-Real.cos (1 / coordU p.1) - 2 * coordU p.1 * Real.sin (1 / coordU p.1)) /
        (coordU p.1 ^ 2 * Real.sin (1 / coordU p.1))) (coordU p.1) := by
    have hpos : Real.sin (1 / coordU p.1) / coordU p.1 ^ 2 ≠ 0 :=
      (div_pos hsin (sq_pos_of_ne_zero hu0)).ne'
    exact (hquo_d.log hpos).congr_deriv (by field_simp [hu0, hsin.ne'])
  have hAε : dirDeriv (odeVecField exPosPhi) exPosEps p =
      -Real.cos (1 / coordU p.1) / Real.sin (1 / coordU p.1) - 2 * coordU p.1 := by
    rw [show exPosEps = fun q : exPosDomain ↦
        (fun u : ℝ ↦ Real.log (Real.sin (1 / u) / u ^ 2)) (coordU q.1) from funext exPosEps_def,
      dirDeriv_hasDerivAt_coordU (odeVecField exPosPhi) hlog_d, coordU_odeVecField, exPosPhi_apply]
    field_simp [hu0, hsin.ne']
  have hφu : dirDeriv (partialUField exPosDomain) exPosPhi p = 2 * coordU p.1 := by
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * coordU p.1) (coordU p.1) := by
      simpa using hasDerivAt_pow 2 (coordU p.1)
    rw [show exPosPhi = fun q : exPosDomain ↦ (fun u : ℝ ↦ u ^ 2) (coordU q.1) from
        funext exPosPhi_def,
      dirDeriv_hasDerivAt_coordU (partialUField exPosDomain) hsq,
      partialUField_apply, coordU_basisU, mul_one]
  rw [deformedDelta_apply, hAε, hφu]; ring

/-- Deformed Gaussian curvature `K_ε = 1` everywhere on `exPosDomain` (Example 4.10). -/
theorem gaussianCurvature_deformed_exPos
    (p : DeformedSurface exPosPhi contMDiff_exPosPhi exPosEps contMDiff_exPosEps) :
    gaussianCurvature (DeformedSurface exPosPhi contMDiff_exPosPhi exPosEps contMDiff_exPosEps) p =
      1 := by
  have hu0 : coordU p.ofWithMetric.1 ≠ 0 :=
    ((mem_exPosDomain p.ofWithMetric.1).mp p.ofWithMetric.2).1
  have hsin : 0 < Real.sin (1 / coordU p.ofWithMetric.1) :=
    ((mem_exPosDomain p.ofWithMetric.1).mp p.ofWithMetric.2).2
  have hsin_ne : Real.sin (1 / coordU p.ofWithMetric.1) ≠ 0 := hsin.ne'
  have hinv_d :
      HasDerivAt (fun u : ℝ ↦ 1 / u) (-1 / coordU p.ofWithMetric.1 ^ 2) (coordU p.ofWithMetric.1) :=
    ((hasDerivAt_const (coordU p.ofWithMetric.1) (1 : ℝ)).div
      (hasDerivAt_id (coordU p.ofWithMetric.1)) hu0).congr_deriv (by simp only [id_eq]; ring)
  have hcos_d : HasDerivAt (fun u : ℝ ↦ -Real.cos (1 / u))
      (Real.sin (1 / coordU p.ofWithMetric.1) * (-1 / coordU p.ofWithMetric.1 ^ 2))
      (coordU p.ofWithMetric.1) := by
    simpa only [Function.comp_def, Pi.neg_apply] using
      ((Real.hasDerivAt_cos (1 / coordU p.ofWithMetric.1)).neg.comp _ hinv_d).congr_deriv (by ring)
  have hsin_d : HasDerivAt (fun u : ℝ ↦ Real.sin (1 / u))
      (Real.cos (1 / coordU p.ofWithMetric.1) * (-1 / coordU p.ofWithMetric.1 ^ 2))
      (coordU p.ofWithMetric.1) := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_sin (1 / coordU p.ofWithMetric.1)).comp _ hinv_d
  have hcot_d : HasDerivAt (fun u : ℝ ↦ -Real.cos (1 / u) / Real.sin (1 / u))
      (-(Real.sin (1 / coordU p.ofWithMetric.1) ^ 2 + Real.cos (1 / coordU p.ofWithMetric.1) ^ 2) /
        (coordU p.ofWithMetric.1 ^ 2 * Real.sin (1 / coordU p.ofWithMetric.1) ^ 2))
      (coordU p.ofWithMetric.1) :=
    (hcos_d.div hsin_d hsin_ne).congr_deriv (by field_simp [hu0, hsin_ne]; ring)
  have hAΔ : dirDeriv (odeVecField exPosPhi) (deformedDelta exPosPhi exPosEps) p.ofWithMetric =
      -(Real.sin (1 / coordU p.ofWithMetric.1) ^ 2 + Real.cos (1 / coordU p.ofWithMetric.1) ^ 2) /
        Real.sin (1 / coordU p.ofWithMetric.1) ^ 2 := by
    rw [funext deformedDelta_exPos,
      dirDeriv_hasDerivAt_coordU (odeVecField exPosPhi) hcot_d, coordU_odeVecField, exPosPhi_apply]
    field_simp [hu0, hsin_ne]
  have hid : Real.sin (1 / coordU p.ofWithMetric.1) ^ 2 +
      Real.cos (1 / coordU p.ofWithMetric.1) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  rw [gaussianCurvature_deformed, hAΔ, deformedDelta_exPos, hid]
  field_simp [hsin_ne]
  linarith [hid]

/-- Auxiliary evaluation `𝔖_ε(sin x) = cos x + cot(1/u) sin x` in Example 4.10. -/
theorem opS_sin_exPos (p : exPosDomain) :
    opS exPosPhi exPosEps (fun q ↦ Real.sin (coordX q.1)) p =
      Real.cos (coordX p.1) +
        (Real.cos (1 / coordU p.1) / Real.sin (1 / coordU p.1)) * Real.sin (coordX p.1) := by
  rw [opS_apply, deformedDelta_exPos,
    dirDeriv_hasDerivAt_coordX (odeVecField exPosPhi) (Real.hasDerivAt_sin (coordX p.1)),
    coordX_odeVecField, mul_one]
  ring

/-- `𝔗_ε(𝔖_ε(sin x)) = 0` on `exPosDomain` (Example 4.10). -/
theorem opT_opS_sin_exPos (p : exPosDomain) :
    opT exPosPhi exPosEps (opS exPosPhi exPosEps (fun q ↦ Real.sin (coordX q.1))) p = 0 := by
  let S := DeformedSurface exPosPhi contMDiff_exPosPhi exPosEps contMDiff_exPosEps
  let q : S := TauCeti.WithMetric.toWithMetric _ p
  have hsin_sm : ContMDiff I2 𝓘(ℝ) ∞ (fun r : exPosDomain ↦ Real.sin (coordX r.1)) :=
    Real.contDiff_sin.contMDiff.comp (contMDiff_coordX exPosDomain)
  have hT := opT_comp_opS exPosPhi contMDiff_exPosPhi contMDiff_exPosEps hsin_sm q
  rw [TauCeti.WithMetric.ofWithMetric_toWithMetric, gaussianCurvature_deformed_exPos] at hT
  have hAsin : dirDeriv (odeVecField exPosPhi) (fun r : exPosDomain ↦ Real.sin (coordX r.1)) =
      fun r : exPosDomain ↦ Real.cos (coordX r.1) := funext fun r ↦ by
    rw [dirDeriv_hasDerivAt_coordX (odeVecField exPosPhi) (Real.hasDerivAt_sin (coordX r.1)),
      coordX_odeVecField, mul_one]
  have hA2sin : dirDeriv (odeVecField exPosPhi)
      (dirDeriv (odeVecField exPosPhi) (fun r : exPosDomain ↦ Real.sin (coordX r.1))) p =
      -Real.sin (coordX p.1) := by
    rw [hAsin, dirDeriv_hasDerivAt_coordX (odeVecField exPosPhi) (Real.hasDerivAt_cos (coordX p.1)),
      coordX_odeVecField, mul_one]
  rw [hT, hA2sin, one_mul]; ring

/-- Closed-form integrating factor `μ(x, u) = sin(x + 1/u) / u²` of `du/dx = u²` obtained in
Example 4.10, yielding local quadrature around `(0, 1)`. -/
theorem exPos_integratingFactor :
    (∀ p : exPosDomain,
      Real.exp (exPosEps p) * opS exPosPhi exPosEps (fun q ↦ Real.sin (coordX q.1)) p =
        Real.sin (coordX p.1 + 1 / coordU p.1) / coordU p.1 ^ 2) ∧
    IsIntegratingFactor exPosPhi contMDiff_exPosPhi
      (fun p ↦ Real.sin (coordX p.1 + 1 / coordU p.1) / coordU p.1 ^ 2) ∧
    LocalQuadratureAt exPosPhi contMDiff_exPosPhi
      (fun p ↦ Real.sin (coordX p.1 + 1 / coordU p.1) / coordU p.1 ^ 2)
      ⟨mkPlane 0 1, exPos_base_mem⟩ := by
  let μ : exPosDomain → ℝ := fun p ↦ Real.sin (coordX p.1 + 1 / coordU p.1) / coordU p.1 ^ 2
  have hfactor : (fun p : exPosDomain ↦
      Real.exp (exPosEps p) * opS exPosPhi exPosEps (fun q ↦ Real.sin (coordX q.1)) p) = μ := by
    funext p
    have hu0 : coordU p.1 ≠ 0 := ((mem_exPosDomain p.1).mp p.2).1
    have hsin : 0 < Real.sin (1 / coordU p.1) := ((mem_exPosDomain p.1).mp p.2).2
    have hpos : 0 < Real.sin (1 / coordU p.1) / coordU p.1 ^ 2 :=
      div_pos hsin (sq_pos_of_ne_zero hu0)
    rw [exPosEps_apply, Real.exp_log hpos, opS_sin_exPos]
    dsimp only [μ]; rw [Real.sin_add]; field_simp [hsin.ne', hu0]; ring
  have hsin_sm : ContMDiff I2 𝓘(ℝ) ∞ (fun q : exPosDomain ↦ Real.sin (coordX q.1)) :=
    Real.contDiff_sin.contMDiff.comp (contMDiff_coordX exPosDomain)
  have hS_sm := contMDiff_opS contMDiff_exPosPhi contMDiff_exPosEps hsin_sm
  have hμ_int : IsIntegratingFactor exPosPhi contMDiff_exPosPhi μ := by
    rw [← hfactor]
    exact (opT_eq_zero_iff_exp_mul_isIntegratingFactor exPosPhi contMDiff_exPosPhi
      contMDiff_exPosEps hS_sm).1 opT_opS_sin_exPos
  have hμ0 : μ ⟨mkPlane 0 1, exPos_base_mem⟩ ≠ 0 := by
    dsimp only [μ]; rw [coordX_mkPlane, coordU_mkPlane, zero_add, one_div_one, one_pow, div_one]
    exact (Real.sin_pos_of_pos_of_le_one zero_lt_one le_rfl).ne'
  exact ⟨fun p ↦ congrFun hfactor p, hμ_int,
    localQuadratureAt_of_isIntegratingFactor exPosPhi contMDiff_exPosPhi hμ_int hμ0⟩

end ExamplePositiveCurvature

/-! ### Example 4.11 (`odeEx4`): Negative-Curvature Deformation (`K_ε = -1`) -/

section ExampleNegativeCurvature

/-- Half-plane domain `U = {(x, u) ∈ ℝ² : 0 < x}` where `ln x` is smooth in Example 4.11. -/
def exNegDomain : Opens Plane :=
  ⟨{p : Plane | 0 < coordX p},
    isOpen_lt continuous_const (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).continuous⟩

theorem exNegDomain_def : (exNegDomain : Set Plane) = {p : Plane | 0 < coordX p} := by
  rw [exNegDomain]; rfl

@[simp]
theorem mem_exNegDomain (p : Plane) : p ∈ exNegDomain ↔ 0 < coordX p := by
  rw [← SetLike.mem_coe, exNegDomain_def]; rfl

/-- Base point `(1, 0)` lies in `exNegDomain`. -/
theorem exNeg_base_mem : mkPlane 1 0 ∈ exNegDomain := by
  rw [mem_exNegDomain, coordX_mkPlane]; exact zero_lt_one

/-- Right-hand side `φ(x, u) = (1 - 3 x u) / x²` of `odeEx4` on `exNegDomain`. -/
def exNegPhi (p : exNegDomain) : ℝ := (1 - 3 * coordX p.1 * coordU p.1) / coordX p.1 ^ 2

theorem exNegPhi_def (p : exNegDomain) :
    exNegPhi p = (1 - 3 * coordX p.1 * coordU p.1) / coordX p.1 ^ 2 := by rw [exNegPhi]

@[simp]
theorem exNegPhi_apply (p : exNegDomain) :
    exNegPhi p = (1 - 3 * coordX p.1 * coordU p.1) / coordX p.1 ^ 2 := by rw [exNegPhi_def]

theorem contMDiff_exNegPhi : ContMDiff I2 𝓘(ℝ) ∞ exNegPhi := fun p ↦ by
  have hx0 : coordX p.1 ≠ 0 := ((mem_exNegDomain p.1).mp p.2).ne'
  rw [funext exNegPhi_def]
  exact ((contMDiffAt_const.sub ((contMDiffAt_const.mul ((contMDiff_coordX exNegDomain) p)).mul
    ((contMDiff_coordU exNegDomain) p))).div₀ (((contMDiff_coordX exNegDomain) p).pow 2)
    (pow_ne_zero 2 hx0))

/-- Deformation parameter `ε(x, u) = x + 3 ln x` in Example 4.11. -/
def exNegEps (p : exNegDomain) : ℝ := coordX p.1 + 3 * Real.log (coordX p.1)

theorem exNegEps_def (p : exNegDomain) :
    exNegEps p = coordX p.1 + 3 * Real.log (coordX p.1) := by rw [exNegEps]

@[simp]
theorem exNegEps_apply (p : exNegDomain) :
    exNegEps p = coordX p.1 + 3 * Real.log (coordX p.1) := by rw [exNegEps_def]

theorem contMDiff_exNegEps : ContMDiff I2 𝓘(ℝ) ∞ exNegEps := fun p ↦ by
  have hx0 : coordX p.1 ≠ 0 := ((mem_exNegDomain p.1).mp p.2).ne'
  rw [funext exNegEps_def]
  exact ((contMDiff_coordX exNegDomain) p).add (contMDiffAt_const.mul
    ((Real.contDiffAt_log.mpr hx0).contMDiffAt.comp p ((contMDiff_coordX exNegDomain) p)))

private theorem dirDeriv_partialUField_exNegPhi (p : exNegDomain) :
    dirDeriv (partialUField exNegDomain) exNegPhi p = -3 / coordX p.1 := by
  have hx0 : coordX p.1 ≠ 0 := ((mem_exNegDomain p.1).mp p.2).ne'
  have hc1_sm : ContMDiff I2 𝓘(ℝ) ∞ (fun _ : exNegDomain ↦ (1 : ℝ)) := contMDiff_const
  have hden_sm : ContMDiff I2 𝓘(ℝ) ∞ (fun q : exNegDomain ↦ 1 / coordX q.1 ^ 2) := fun q ↦
    contMDiffAt_const.div₀ (((contMDiff_coordX exNegDomain) q).pow 2)
      (pow_ne_zero 2 ((mem_exNegDomain q.1).mp q.2).ne')
  have hc3_sm : ContMDiff I2 𝓘(ℝ) ∞ (fun q : exNegDomain ↦ 3 * coordX q.1) :=
    contMDiff_const.mul (contMDiff_coordX exNegDomain)
  have hnum_sm : ContMDiff I2 𝓘(ℝ) ∞
      (fun q : exNegDomain ↦ 1 - 3 * coordX q.1 * coordU q.1) :=
    hc1_sm.sub (hc3_sm.mul (contMDiff_coordU exNegDomain))
  have hφ_eq : exNegPhi =
      fun q : exNegDomain ↦ (1 - 3 * coordX q.1 * coordU q.1) * (1 / coordX q.1 ^ 2) :=
    funext fun q ↦ by rw [exNegPhi_def]; ring
  have hU_den : dirDeriv (partialUField exNegDomain)
      (fun q : exNegDomain ↦ 1 / coordX q.1 ^ 2) p = 0 := by
    have hd := (hasDerivAt_pow 2 (coordX p.1)).inv (pow_ne_zero 2 hx0)
    simp only [one_div]
    rw [show (fun q : exNegDomain ↦ (coordX q.1 ^ 2)⁻¹) =
        fun q : exNegDomain ↦ ((fun x : ℝ ↦ x ^ 2)⁻¹) (coordX q.1) from rfl,
      dirDeriv_hasDerivAt_coordX (partialUField exNegDomain) hd, partialUField_apply,
      coordX_basisU, mul_zero]
  have hU_c3x : dirDeriv (partialUField exNegDomain)
      (fun q : exNegDomain ↦ 3 * coordX q.1) p = 0 := by
    have hd : HasDerivAt (fun x : ℝ ↦ 3 * x) 3 (coordX p.1) := by
      simpa using (hasDerivAt_id (coordX p.1)).const_mul 3
    rw [dirDeriv_hasDerivAt_coordX (partialUField exNegDomain) hd, partialUField_apply,
      coordX_basisU, mul_zero]
  have hU_num : dirDeriv (partialUField exNegDomain)
      (fun q : exNegDomain ↦ 1 - 3 * coordX q.1 * coordU q.1) p = -3 * coordX p.1 := by
    change dirDeriv (partialUField exNegDomain)
      ((fun _ : exNegDomain ↦ (1 : ℝ)) -
        (fun q ↦ 3 * coordX q.1) * fun q ↦ coordU q.1) p = _
    rw [dirDeriv_sub (partialUField exNegDomain) (hc1_sm.mdifferentiable (by simp) p)
        ((hc3_sm.mul (contMDiff_coordU exNegDomain)).mdifferentiable (by simp) p),
      dirDeriv_const, dirDeriv_mul (partialUField exNegDomain)
        (hc3_sm.mdifferentiable (by simp) p)
        ((contMDiff_coordU exNegDomain).mdifferentiable (by simp) p),
      hU_c3x, dirDeriv_partialUField_coordU]
    ring
  conv_lhs => arg 2; rw [hφ_eq]
  change dirDeriv (partialUField exNegDomain)
    ((fun q : exNegDomain ↦ 1 - 3 * coordX q.1 * coordU q.1) *
      fun q : exNegDomain ↦ 1 / coordX q.1 ^ 2) p = _
  rw [dirDeriv_mul (partialUField exNegDomain) (hnum_sm.mdifferentiable (by simp) p)
      (hden_sm.mdifferentiable (by simp) p), hU_den, hU_num]
  field_simp [hx0]; ring

/-- Associated Gaussian curvature `K_0 = -12 / x²` in Example 4.11. -/
theorem gaussianCurvature_assoc_exNegPhi (p : AssocSurface exNegPhi contMDiff_exNegPhi) :
    gaussianCurvature (AssocSurface exNegPhi contMDiff_exNegPhi) p =
      -12 / coordX p.ofWithMetric.1 ^ 2 := by
  have hx0 : coordX p.ofWithMetric.1 ≠ 0 :=
    ((mem_exNegDomain p.ofWithMetric.1).mp p.ofWithMetric.2).ne'
  have hd : HasDerivAt (fun x : ℝ ↦ -3 / x) (3 / coordX p.ofWithMetric.1 ^ 2)
      (coordX p.ofWithMetric.1) :=
    ((hasDerivAt_const (coordX p.ofWithMetric.1) (-3 : ℝ)).div
      (hasDerivAt_id (coordX p.ofWithMetric.1)) hx0).congr_deriv
      (by simp only [id_eq]; field_simp [hx0]; ring)
  have hAφu : dirDeriv (odeVecField exNegPhi) (dirDeriv (partialUField exNegDomain) exNegPhi)
      p.ofWithMetric = 3 / coordX p.ofWithMetric.1 ^ 2 := by
    rw [funext dirDeriv_partialUField_exNegPhi,
      dirDeriv_hasDerivAt_coordX (odeVecField exNegPhi) hd, coordX_odeVecField, mul_one]
  rw [gaussianCurvature_assoc_eq_neg_dirDeriv_add_sq, hAφu, dirDeriv_partialUField_exNegPhi]
  field_simp [hx0]; ring

/-- `Δ_ε = 1` identically in Example 4.11. -/
theorem deformedDelta_exNeg (p : exNegDomain) : deformedDelta exNegPhi exNegEps p = 1 := by
  have hx0 : coordX p.1 ≠ 0 := ((mem_exNegDomain p.1).mp p.2).ne'
  have hd : HasDerivAt (fun x : ℝ ↦ x + 3 * Real.log x) (1 + 3 / coordX p.1) (coordX p.1) :=
    ((hasDerivAt_id (coordX p.1)).add
      ((Real.hasDerivAt_log hx0).const_mul 3)).congr_deriv (by ring)
  have hAε : dirDeriv (odeVecField exNegPhi) exNegEps p = 1 + 3 / coordX p.1 := by
    rw [show exNegEps = fun q : exNegDomain ↦
        (fun x : ℝ ↦ x + 3 * Real.log x) (coordX q.1) from funext exNegEps_def,
      dirDeriv_hasDerivAt_coordX (odeVecField exNegPhi) hd, coordX_odeVecField, mul_one]
  rw [deformedDelta_apply, hAε, dirDeriv_partialUField_exNegPhi]; ring

/-- Deformed Gaussian curvature `K_ε = -1` identically in Example 4.11. -/
theorem gaussianCurvature_deformed_exNeg
    (p : DeformedSurface exNegPhi contMDiff_exNegPhi exNegEps contMDiff_exNegEps) :
    gaussianCurvature (DeformedSurface exNegPhi contMDiff_exNegPhi exNegEps contMDiff_exNegEps) p =
      -1 := by
  rw [gaussianCurvature_deformed, funext deformedDelta_exNeg, dirDeriv_const]; norm_num

/-- `𝔖_ε(sinh x) = e^{-x}` in Example 4.11. -/
theorem opS_sinh_exNeg (p : exNegDomain) :
    opS exNegPhi exNegEps (fun q ↦ Real.sinh (coordX q.1)) p = Real.exp (-coordX p.1) := by
  rw [opS_apply, deformedDelta_exNeg,
    dirDeriv_hasDerivAt_coordX (odeVecField exNegPhi) (Real.hasDerivAt_sinh (coordX p.1)),
    coordX_odeVecField, mul_one, one_mul, Real.cosh_sub_sinh]

/-- `𝔗_ε(e^{-x}) = 0` on `exNegDomain` in Example 4.11. -/
theorem opT_opS_sinh_exNeg (p : exNegDomain) :
    opT exNegPhi exNegEps (fun q ↦ Real.exp (-coordX q.1)) p = 0 := by
  have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-coordX p.1)) (coordX p.1) := by
    have hc := (Real.hasDerivAt_exp (-coordX p.1)).comp (coordX p.1)
      (hasDerivAt_id (coordX p.1)).neg
    rw [Function.comp_def] at hc
    exact hc.congr_deriv (by ring)
  rw [opT_apply, deformedDelta_exNeg,
    dirDeriv_hasDerivAt_coordX (odeVecField exNegPhi) hd, coordX_odeVecField]
  ring

/-- Polynomial integrating factor `μ(x, u) = x³` of `du/dx = (1 - 3 x u) / x²` in Example 4.11,
yielding local quadrature around `(1, 0)`. -/
theorem exNeg_integratingFactor :
    (∀ p : exNegDomain,
      Real.exp (exNegEps p) * Real.exp (-coordX p.1) = coordX p.1 ^ 3) ∧
    IsIntegratingFactor exNegPhi contMDiff_exNegPhi (fun p ↦ coordX p.1 ^ 3) ∧
    LocalQuadratureAt exNegPhi contMDiff_exNegPhi (fun p ↦ coordX p.1 ^ 3)
      ⟨mkPlane 1 0, exNeg_base_mem⟩ := by
  let μ : exNegDomain → ℝ := fun p ↦ coordX p.1 ^ 3
  have hfactor : (fun p : exNegDomain ↦ Real.exp (exNegEps p) * Real.exp (-coordX p.1)) = μ := by
    funext p
    have hxpos : 0 < coordX p.1 := (mem_exNegDomain p.1).mp p.2
    rw [exNegEps_apply, ← Real.exp_add,
      show coordX p.1 + 3 * Real.log (coordX p.1) + -coordX p.1 =
        Real.log (coordX p.1) + Real.log (coordX p.1) + Real.log (coordX p.1) by ring,
      Real.exp_add, Real.exp_add, Real.exp_log hxpos]
    dsimp only [μ]; ring
  have hexp_sm : ContMDiff I2 𝓘(ℝ) ∞ (fun q : exNegDomain ↦ Real.exp (-coordX q.1)) :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_coordX exNegDomain).neg
  have hμ_int : IsIntegratingFactor exNegPhi contMDiff_exNegPhi μ := by
    rw [← hfactor]
    exact (opT_eq_zero_iff_exp_mul_isIntegratingFactor exNegPhi contMDiff_exNegPhi
      contMDiff_exNegEps hexp_sm).1 opT_opS_sinh_exNeg
  have hμ0 : μ ⟨mkPlane 1 0, exNeg_base_mem⟩ ≠ 0 := by
    dsimp only [μ]; rw [coordX_mkPlane, one_pow]; exact one_ne_zero
  exact ⟨fun p ↦ congrFun hfactor p, hμ_int,
    localQuadratureAt_of_isIntegratingFactor exNegPhi contMDiff_exNegPhi hμ_int hμ0⟩

end ExampleNegativeCurvature

/-! ### Remarks 4.13 and 4.14: Zero-Curvature Deformation `ε = ln μ` and Volume Preservation -/

section Remarks413And414

private theorem contMDiff_log_pos {U : Opens Plane} {μ : U → ℝ}
    (hμ : ContMDiff I2 𝓘(ℝ) ∞ μ) (hμ_pos : ∀ p : U, 0 < μ p) :
    ContMDiff I2 𝓘(ℝ) ∞ (fun p : U ↦ Real.log (μ p)) := fun p ↦
  (Real.contDiffAt_log.mpr (hμ_pos p).ne').contMDiffAt.comp p (hμ p)

/-- **Remark 4.13** (`IFdef0`, `Δ_ε = 0`): for a positive smooth integrating factor `μ > 0`, the
deformation `ε = ln μ` satisfies `Δ_ε = 0` everywhere on `U`. -/
theorem deformedDelta_log_of_isIntegratingFactor {U : Opens Plane} (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {μ : U → ℝ} (hμ : IsIntegratingFactor φ hφ μ)
    (hμ_pos : ∀ p : U, 0 < μ p) (p : U) :
    deformedDelta φ (fun q : U ↦ Real.log (μ q)) p = 0 := by
  have hpde := (isIntegratingFactor_iff_pde φ hφ hμ.1).1 hμ p
  have hlog : dirDeriv (odeVecField φ) (fun q : U ↦ Real.log (μ q)) p =
      dirDeriv (odeVecField φ) μ p / μ p :=
    dirDeriv_log (odeVecField φ) (hμ.1.mdifferentiable (by simp) p) (hμ_pos p).ne'
  rw [deformedDelta_apply, hlog]
  have hne : μ p ≠ 0 := (hμ_pos p).ne'
  field_simp [hne]; linarith

/-- **Remark 4.13** (`IFdef0`, `K_ε = 0`): for a positive smooth integrating factor `μ > 0`, the
deformed surface `S_{ln μ}` has zero Gaussian curvature (`K_ε = 0`) everywhere on `U`. -/
theorem gaussianCurvature_deformed_log_of_isIntegratingFactor {U : Opens Plane} (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {μ : U → ℝ} (hμ : IsIntegratingFactor φ hφ μ)
    (hμ_pos : ∀ p : U, 0 < μ p) (hε : ContMDiff I2 𝓘(ℝ) ∞ (fun q : U ↦ Real.log (μ q)))
    (p : DeformedSurface φ hφ (fun q : U ↦ Real.log (μ q)) hε) :
    gaussianCurvature (DeformedSurface φ hφ (fun q : U ↦ Real.log (μ q)) hε) p = 0 := by
  rw [gaussianCurvature_deformed,
    show deformedDelta φ (fun q : U ↦ Real.log (μ q)) = fun _ ↦ (0 : ℝ) from
      funext (deformedDelta_log_of_isIntegratingFactor φ hφ hμ hμ_pos),
    dirDeriv_const]
  norm_num

/-- **Remark 4.13** (open-restriction form): for any integrating factor `μ` on `U` with
`0 < μ p₀`, restricting to `V = {p ∈ U | 0 < μ p}` makes `ε = ln μ` smooth with `Δ_ε = 0` and
`K_ε = 0` on `V`. -/
theorem exists_posSubOpen_zeroCurvature_of_isIntegratingFactor {U : Opens Plane} (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {μ : U → ℝ} (hμ : IsIntegratingFactor φ hφ μ) {p₀ : U}
    (hp₀ : 0 < μ p₀) :
    ∃ (V : Opens Plane) (hVU : V ≤ U) (q₀ : V), q₀.1 = p₀.1 ∧
      ∀ (ε : V → ℝ), (ε = fun q : V ↦ Real.log (μ (openInclusion hVU q))) →
        ∃ hε : ContMDiff I2 𝓘(ℝ) ∞ ε,
          (∀ q : V, deformedDelta (φ ∘ openInclusion hVU) ε q = 0) ∧
          ∀ q : DeformedSurface (φ ∘ openInclusion hVU) (hφ.comp (contMDiff_openInclusion hVU))
              ε hε,
            gaussianCurvature (DeformedSurface (φ ∘ openInclusion hVU)
              (hφ.comp (contMDiff_openInclusion hVU)) ε hε) q = 0 := by
  let V : Opens Plane :=
    { carrier := {x : Plane | ∃ hx : x ∈ U, 0 < μ ⟨x, hx⟩}
      is_open' := by
        rw [isOpen_iff_mem_nhds]; rintro x ⟨hx, hpos⟩
        have hev : {p : U | 0 < μ p} ∈ 𝓝 (⟨x, hx⟩ : U) :=
          hμ.1.continuous.continuousAt (Ioi_mem_nhds hpos)
        rw [nhds_subtype_eq_comap_nhdsWithin, Filter.mem_comap] at hev
        rcases hev with ⟨t, ht, hsub⟩
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at ht
        rcases ht with ⟨s, hs, hs_sub⟩
        refine Filter.mem_of_superset (Filter.inter_mem hs (U.isOpen.mem_nhds hx)) ?_
        rintro y ⟨hys, hyU⟩; exact ⟨hyU, hsub (hs_sub ⟨hys, hyU⟩)⟩ }
  have hVU : V ≤ U := fun _ h ↦ h.1
  let q₀ : V := ⟨p₀.1, ⟨p₀.2, hp₀⟩⟩
  refine ⟨V, hVU, q₀, rfl, fun ε heps ↦ ?_⟩
  subst heps
  have hincl := contMDiff_openInclusion hVU
  have hφV : ContMDiff I2 𝓘(ℝ) ∞ (φ ∘ openInclusion hVU) := hφ.comp hincl
  have hμV_sm : ContMDiff I2 𝓘(ℝ) ∞ (μ ∘ openInclusion hVU) := hμ.1.comp hincl
  have hμV_pos : ∀ q : V, 0 < (μ ∘ openInclusion hVU) q := fun q ↦ by
    rcases q.2 with ⟨hqU, hpos⟩
    rw [Function.comp_apply, show openInclusion hVU q = ⟨q.1, hqU⟩ from
      Subtype.ext (coe_openInclusion _ q)]
    exact hpos
  have hμV_int : IsIntegratingFactor (φ ∘ openInclusion hVU) hφV (μ ∘ openInclusion hVU) := by
    rw [isIntegratingFactor_iff_pde _ hφV hμV_sm]; intro q
    have h1 := dirDeriv_comp_openInclusion hVU
      (hμ.1.mdifferentiable (by simp) (openInclusion hVU q))
      (odeVecField (φ ∘ openInclusion hVU)) (odeVecField φ) (by simp)
    have h2 := dirDeriv_comp_openInclusion hVU
      (hφ.mdifferentiable (by simp) (openInclusion hVU q))
      (partialUField V) (partialUField U) (by simp)
    rw [h1, h2]; exact (isIntegratingFactor_iff_pde φ hφ hμ.1).1 hμ _
  have hε := contMDiff_log_pos hμV_sm hμV_pos
  exact ⟨hε, deformedDelta_log_of_isIntegratingFactor _ hφV hμV_int hμV_pos,
    gaussianCurvature_deformed_log_of_isIntegratingFactor _ hφV hμV_int hμV_pos hε⟩

/-- The volume (area) `2`-form `Ω_ε = ω_ε^1 ∧ ω_ε^2` on `DeformedSurface φ hφ ε hε` (Remark 4.14).
-/
def deformedVolumeForm {U : Opens Plane} (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) :
    TauCeti.SmoothForm I2 (DeformedSurface φ hφ ε hε) ℝ 2 :=
  TauCeti.SmoothForm.wedge
    (dualCoframe1 (isGlobalOrthonormalFrame_deformed φ hφ ε hε))
    (dualCoframe2 (isGlobalOrthonormalFrame_deformed φ hφ ε hε))

theorem deformedVolumeForm_def {U : Opens Plane} (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) :
    deformedVolumeForm φ hφ ε hε =
      TauCeti.SmoothForm.wedge
        (dualCoframe1 (isGlobalOrthonormalFrame_deformed φ hφ ε hε))
        (dualCoframe2 (isGlobalOrthonormalFrame_deformed φ hφ ε hε)) := by
  rw [deformedVolumeForm]

/-- Coordinate pullback formula `Ω_ε = e^ε dx ∧ du` on `S_ε` (`rem:final`). -/
theorem deformedVolumeForm_eq_exp_mul_stdAreaForm {U : Opens Plane} (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    (p : DeformedSurface φ hφ ε hε) (v w : TangentSpace I2 p) :
    (deformedVolumeForm φ hφ ε hε).1 p ![v, w] =
      Real.exp (ε p.ofWithMetric) * (stdAreaForm U).1 p.ofWithMetric
        ![mfderiv I2 I2 (TauCeti.WithMetric.ofWithMetric : DeformedSurface φ hφ ε hε → U) p v,
          mfderiv I2 I2 (TauCeti.WithMetric.ofWithMetric : DeformedSurface φ hφ ε hε → U) p w] := by
  rw [deformedVolumeForm_def, TauCeti.SmoothForm.wedge_apply_one_one,
    dualCoframe1_deformed_apply, dualCoframe1_deformed_apply,
    dualCoframe2_deformed_apply, dualCoframe2_deformed_apply,
    dxForm_apply, dxForm_apply, odeForm_apply, odeForm_apply, stdAreaForm_apply]
  ring

/-- On `U`, the `2`-form `e^ε dx ∧ du` with `ε = ln μ` coincides with `μ Ω = μ dx ∧ du`. -/
theorem deformedAreaForm_log_eq_mu_smul_stdAreaForm {U : Opens Plane} {μ : U → ℝ}
    (hμ_pos : ∀ p : U, 0 < μ p) :
    (fun p : U ↦ Real.exp (Real.log (μ p)) • (stdAreaForm U).1 p) =
      fun p : U ↦ μ p • (stdAreaForm U).1 p := funext fun p ↦ by
  rw [Real.exp_log (hμ_pos p)]

/-- **Remark 4.14** (`rem:final`, planar variables space): for a positive integrating factor
`μ > 0` and `ε = ln μ`, the area form `Ω_ε = e^ε dx ∧ du = μ Ω` is invariant under the flow of
`A` (`L_A(e^ε Ω) = 0`). -/
theorem mlieDerivForm_deformedAreaForm_log_eq_zero {U : Opens Plane} (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {μ : U → ℝ} (hμ : IsIntegratingFactor φ hφ μ)
    (hμ_pos : ∀ p : U, 0 < μ p) :
    TauCeti.mlieDerivForm (odeVecField φ)
      (fun p : U ↦ Real.exp (Real.log (μ p)) • (stdAreaForm U).1 p) = 0 := by
  rw [deformedAreaForm_log_eq_mu_smul_stdAreaForm hμ_pos]
  exact mlieDerivForm_odeVecField_smul_stdAreaForm_eq_zero φ hφ hμ

private theorem alternating_two_eq_zero_of_frame {S : Type*} [TopologicalSpace S]
    [ChartedSpace Plane S] [IsManifold I2 ∞ S]
    [RiemannianBundle (fun x : S ↦ TangentSpace I2 x)]
    {e₁ e₂ : Π p : S, TangentSpace I2 p} (hF : IsGlobalOrthonormalFrame e₁ e₂)
    (p : S) (α : TangentSpace I2 p [⋀^Fin 2]→L[ℝ] ℝ) (h12 : α ![e₁ p, e₂ p] = 0) :
    α = 0 := by
  ext v
  let c₁ : Fin 2 → ℝ := fun i ↦ ⟪v i, e₁ p⟫_ℝ
  let c₂ : Fin 2 → ℝ := fun i ↦ ⟪v i, e₂ p⟫_ℝ
  have hv_eq : v = (fun i ↦ c₁ i • e₁ p) + (fun i ↦ c₂ i • e₂ p) := funext fun i ↦ by
    simpa [Pi.add_apply, c₁, c₂] using frame_repr hF p (v i)
  rw [hv_eq, α.map_add_univ]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
  · have hpw : s.piecewise (fun i ↦ c₁ i • e₁ p) (fun i ↦ c₂ i • e₂ p) =
        fun i ↦ c₁ i • e₁ p := funext fun i ↦ by fin_cases i <;> simp [h0, h1]
    rw [hpw, α.map_smul_univ, α.map_eq_zero_of_eq (fun _ ↦ e₁ p) rfl (by decide : (0 : Fin 2) ≠ 1),
      smul_zero]
  · have hpw : s.piecewise (fun i ↦ c₁ i • e₁ p) (fun i ↦ c₂ i • e₂ p) =
        fun i ↦ ![c₁ 0, c₂ 1] i • ![e₁ p, e₂ p] i := funext fun i ↦ by fin_cases i <;> simp [h0, h1]
    rw [hpw, α.map_smul_univ, h12, smul_zero]
  · have hpw : s.piecewise (fun i ↦ c₁ i • e₁ p) (fun i ↦ c₂ i • e₂ p) =
        fun i ↦ ![c₂ 0, c₁ 1] i • (![e₁ p, e₂ p] ∘ Equiv.swap (0 : Fin 2) 1) i :=
      funext fun i ↦ by fin_cases i <;> simp [h0, h1]
    rw [hpw, α.map_smul_univ]
    have hsw : α (![e₁ p, e₂ p] ∘ Equiv.swap (0 : Fin 2) 1) = -α ![e₁ p, e₂ p] := by
      simpa using α.map_swap ![e₁ p, e₂ p] (by decide : (0 : Fin 2) ≠ 1)
    rw [hsw, h12, neg_zero, smul_zero]
  · have hpw : s.piecewise (fun i ↦ c₁ i • e₁ p) (fun i ↦ c₂ i • e₂ p) =
        fun i ↦ c₂ i • e₂ p := funext fun i ↦ by fin_cases i <;> simp [h0, h1]
    rw [hpw, α.map_smul_univ, α.map_eq_zero_of_eq (fun _ ↦ e₂ p) rfl (by decide : (0 : Fin 2) ≠ 1),
      smul_zero]

/-- **Remark 4.14** (`rem:final`, deformed surface): on `S_{ln μ}` (`μ > 0`), the volume form
`Ω_ε = ω_ε^1 ∧ ω_ε^2` is invariant under the flow of `A` (`L_A Ω_ε = 0`). -/
theorem mlieDerivForm_deformedVecA_deformedVolumeForm_log_eq_zero {U : Opens Plane} (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {μ : U → ℝ} (hμ : IsIntegratingFactor φ hφ μ)
    (hμ_pos : ∀ p : U, 0 < μ p) (hε : ContMDiff I2 𝓘(ℝ) ∞ (fun q : U ↦ Real.log (μ q))) :
    TauCeti.mlieDerivForm (deformedVecA φ hφ (fun q : U ↦ Real.log (μ q)) hε)
      (deformedVolumeForm φ hφ (fun q : U ↦ Real.log (μ q)) hε).1 = 0 := by
  let hF := isGlobalOrthonormalFrame_deformed φ hφ (fun q : U ↦ Real.log (μ q)) hε
  have hcl : (deformedVolumeForm φ hφ (fun q : U ↦ Real.log (μ q)) hε).IsClosed :=
    TauCeti.SmoothForm.isClosed_of_finrank_le (by simp) _
  rw [TauCeti.SmoothForm.mlieDerivForm_eq_mextDeriv_interior
    (hF.smooth_fst.mdifferentiable (by simp)) hcl]
  have hinter : TauCeti.RoughForm.interior
      (deformedVecA φ hφ (fun q : U ↦ Real.log (μ q)) hε)
      (deformedVolumeForm φ hφ (fun q : U ↦ Real.log (μ q)) hε).1 = (dualCoframe2 hF).1 := by
    ext p v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, TauCeti.RoughForm.interior_apply, deformedVolumeForm_def,
      show Matrix.vecCons (deformedVecA φ hφ (fun q : U ↦ Real.log (μ q)) hε p) ![v 0] =
        ![deformedVecA φ hφ (fun q : U ↦ Real.log (μ q)) hε p, v 0]
        from by ext i; fin_cases i <;> rfl,
      TauCeti.SmoothForm.wedge_apply_one_one, dualCoframe1_apply, dualCoframe2_apply,
      dualCoframe1_apply, dualCoframe2_apply]
    have h11 : ⟪deformedVecA φ hφ (fun q : U ↦ Real.log (μ q)) hε p,
        deformedVecA φ hφ (fun q : U ↦ Real.log (μ q)) hε p⟫_ℝ = 1 :=
      inner_self_eq_one_of_norm_eq_one (norm_deformedVecA φ hφ _ hε p)
    have h12 : ⟪deformedVecA φ hφ (fun q : U ↦ Real.log (μ q)) hε p,
        deformedVecE2 φ hφ (fun q : U ↦ Real.log (μ q)) hε p⟫_ℝ = 0 :=
      (hF.orthonormal p).2 (by decide : (0 : Fin 2) ≠ 1)
    rw [h11, h12]; ring
  rw [hinter]
  funext p
  refine alternating_two_eq_zero_of_frame hF p _ ?_
  rw [← T12_2_def hF p, T12_2_deformed, deformedDelta_log_of_isIntegratingFactor φ hφ hμ hμ_pos]

end Remarks413And414

end Papers.arxiv_2312_04489

end
