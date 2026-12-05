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
public import Papers.arxiv_2312_04489.ODESymmetries

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Deformation Family and Auxiliary Differential Operators on Associated Surfaces

This module formalizes the first part of Section 4 of `arXiv:2312.04489` (`§4`, lines 885–1091)
under standard Lean axioms: the deformation family `𝒢` of smooth Riemannian metrics with unit-norm
`A` and `A ⊥ ∂_u`, the parametrization `ε ↦ g_ε`, the auxiliary operators `𝔗_ε` and `𝔖_ε`
characterizing integrating factors and symmetrizing factors, and the factorization
`𝔗_ε ∘ 𝔖_ε = A² + K_ε`, together with open-domain restriction and local quadrature helpers used
by downstream Section 4 modules.

## Main declarations and source correspondence (`arXiv:2312.04489`, §4)

* **Prop 4.1 (`deformations`) & Rem 4.2**: `IsInDeformationFamily`,
  `deformedMetric_isInDeformationFamily`, `assocMetric_isInDeformationFamily`, `deformationParam`,
  `eq_deformedMetric_of_isInDeformationFamily`, `deformedMetric_injective`,
  `isInDeformationFamily_iff_existsUnique_deformedMetric`.
* **Def 4.3 (`def:oper`), Prop 4.4 (`prop:intsymop`), & Lemma 4.7 (`lem:op`)**: `opT`, `opS`,
  `mextDeriv_exp_mul_odeForm`, `opT_eq_zero_iff_exp_mul_isIntegratingFactor`,
  `mextDeriv_exp_div_odeForm`, `opS_eq_zero_iff_exp_neg_mul_isSymmetrizingFactor`,
  `opS_eq_zero_iff_exp_div_isIntegratingFactor`, `opT_comp_opS`.
* **Open restriction and local quadrature API**: `openInclusion`, `contMDiff_openInclusion`,
  `dirDeriv_comp_openInclusion`, `LocalQuadratureAt`, `localQuadratureAt_of_isIntegratingFactor`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold Set TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

namespace Papers.arxiv_2312_04489

/-! ### Directional-Derivative Chain-Rule Helpers -/

theorem dirDeriv_scalar_comp {U : Opens Plane} (V : Π p : U, TangentSpace I2 p)
    {g : U → ℝ} {f : ℝ → ℝ} {p : U} (hg : MDifferentiableAt I2 𝓘(ℝ) g p)
    (hf : DifferentiableAt ℝ f (g p)) :
    dirDeriv V (fun q : U ↦ f (g q)) p = deriv f (g p) * dirDeriv V g p := by
  rw [dirDeriv_def, dirDeriv_def]
  have h := congrFun (congrArg DFunLike.coe (TauCeti.mvfderiv_scalar_comp hg hf)) (V p)
  rw [Function.comp_def] at h; exact h.trans (smul_eq_mul _ _)

theorem dirDeriv_comp_coordX {U : Opens Plane} (V : Π p : U, TangentSpace I2 p)
    {f : ℝ → ℝ} {p : U} (hf : DifferentiableAt ℝ f (coordX p.1)) :
    dirDeriv V (fun q : U ↦ f (coordX q.1)) p =
      deriv f (coordX p.1) * coordX (tangentSpaceCastModel I2 p (V p)) := by
  rw [dirDeriv_scalar_comp V ((contMDiff_coordX U p).mdifferentiableAt (by simp)) hf,
    dirDeriv_coordX]

theorem dirDeriv_comp_coordU {U : Opens Plane} (V : Π p : U, TangentSpace I2 p)
    {f : ℝ → ℝ} {p : U} (hf : DifferentiableAt ℝ f (coordU p.1)) :
    dirDeriv V (fun q : U ↦ f (coordU q.1)) p =
      deriv f (coordU p.1) * coordU (tangentSpaceCastModel I2 p (V p)) := by
  rw [dirDeriv_scalar_comp V ((contMDiff_coordU U p).mdifferentiableAt (by simp)) hf,
    dirDeriv_coordU]

/-! ### Deformation Family `𝒢` and Proposition 4.1 (`deformations`) -/

section DeformationFamily

variable {U : Opens Plane}

/-- Smooth Riemannian metric `g` on `U` belongs to `𝒢` if `g(A, A) = 1` and `g(A, ∂_u) = 0`. -/
def IsInDeformationFamily (φ : U → ℝ)
    (g : ContMDiffRiemannianMetric I2 ∞ Plane (fun p : U ↦ TangentSpace I2 p)) : Prop :=
  (∀ p : U, g.inner p (odeVecField φ p) (odeVecField φ p) = 1) ∧
    (∀ p : U, g.inner p (odeVecField φ p) (partialUField U p) = 0)

@[simp] theorem isInDeformationFamily_iff (φ : U → ℝ)
    (g : ContMDiffRiemannianMetric I2 ∞ Plane (fun p : U ↦ TangentSpace I2 p)) :
    IsInDeformationFamily φ g ↔
      (∀ p : U, g.inner p (odeVecField φ p) (odeVecField φ p) = 1) ∧
        (∀ p : U, g.inner p (odeVecField φ p) (partialUField U p) = 0) := by
  rw [IsInDeformationFamily]

/-- Every deformed metric `g_ε` belongs to the deformation family `𝒢`. -/
theorem deformedMetric_isInDeformationFamily (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) :
    IsInDeformationFamily φ (deformedMetric φ hφ ε hε) := by
  rw [isInDeformationFamily_iff]; refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [deformedMetric_inner_odeVecField_right, coordX_odeVecField]
  · rw [(deformedMetric φ hφ ε hε).symm, deformedMetric_inner_odeVecField_right,
      partialUField_apply, coordX_basisU]

/-- The associated metric `g = g_0` belongs to the deformation family `𝒢` (Remark 4.2). -/
theorem assocMetric_isInDeformationFamily (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) :
    IsInDeformationFamily φ (assocMetric φ hφ) := by
  rw [← deformedMetric_zero]
  exact deformedMetric_isInDeformationFamily φ hφ (fun _ ↦ 0) contMDiff_const

/-- Smooth logarithmic vertical-scale parameter `ε(p) = ln(√(g(∂_u, ∂_u)))` (Proposition 4.1). -/
def deformationParam
    (g : ContMDiffRiemannianMetric I2 ∞ Plane (fun p : U ↦ TangentSpace I2 p)) (p : U) : ℝ :=
  Real.log (√(g.inner p (partialUField U p) (partialUField U p)))

theorem deformationParam_def
    (g : ContMDiffRiemannianMetric I2 ∞ Plane (fun p : U ↦ TangentSpace I2 p)) (p : U) :
    deformationParam g p = Real.log (√(g.inner p (partialUField U p) (partialUField U p))) := by
  rw [deformationParam]

@[simp] theorem deformationParam_apply
    (g : ContMDiffRiemannianMetric I2 ∞ Plane (fun p : U ↦ TangentSpace I2 p)) (p : U) :
    deformationParam g p = Real.log (√(g.inner p (partialUField U p) (partialUField U p))) := by
  rw [deformationParam_def]

private theorem inner_partialUField_pos
    (g : ContMDiffRiemannianMetric I2 ∞ Plane (fun p : U ↦ TangentSpace I2 p)) (p : U) :
    0 < g.inner p (partialUField U p) (partialUField U p) := by
  refine g.pos p (partialUField U p) fun h0 ↦ ?_
  have h1 : coordU (tangentSpaceCastModel I2 p (partialUField U p)) = 0 := by
    rw [h0, map_zero, coordU_zero]
  rw [partialUField_apply, coordU_basisU] at h1; exact one_ne_zero h1

private theorem contMDiff_inner_partialUField
    (g : ContMDiffRiemannianMetric I2 ∞ Plane (fun p : U ↦ TangentSpace I2 p)) :
    ContMDiff I2 𝓘(ℝ) ∞ (fun p : U ↦ g.inner p (partialUField U p) (partialUField U p)) := by
  have hU_lift := contMDiff_liftVecField g (contMDiff_partialUField U)
  exact ((hU_lift.inner_bundle hU_lift).comp TauCeti.WithMetric.contMDiff_toWithMetric).congr
    fun p ↦ by simp only [Function.comp_apply, inner_liftVecField]

/-- For every smooth Riemannian metric `g` on `U`, `deformationParam g` is smooth (`C^∞`). -/
theorem contMDiff_deformationParam
    (g : ContMDiffRiemannianMetric I2 ∞ Plane (fun p : U ↦ TangentSpace I2 p)) :
    ContMDiff I2 𝓘(ℝ) ∞ (deformationParam g) := by
  have heq : deformationParam g =
      fun p : U ↦ Real.log (g.inner p (partialUField U p) (partialUField U p)) / 2 := by
    funext p; rw [deformationParam_def, Real.log_sqrt (inner_partialUField_pos g p).le]
  have hlog : ContMDiff I2 𝓘(ℝ) ∞
      (fun p : U ↦ Real.log (g.inner p (partialUField U p) (partialUField U p))) := fun p ↦
    (Real.contDiffAt_log.mpr (inner_partialUField_pos g p).ne').contMDiffAt.comp p
      (contMDiff_inner_partialUField g p)
  rw [heq]; exact hlog.div_const 2

/-- **Proposition 4.1** (`deformations`): every `g ∈ 𝒢` equals `g_{deformationParam g}`. -/
theorem eq_deformedMetric_of_isInDeformationFamily (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {g : ContMDiffRiemannianMetric I2 ∞ Plane (fun p : U ↦ TangentSpace I2 p)}
    (hg : IsInDeformationFamily φ g) :
    g = deformedMetric φ hφ (deformationParam g) (contMDiff_deformationParam g) := by
  rcases (isInDeformationFamily_iff φ g).mp hg with ⟨hAA, hAU⟩
  apply contMDiffRiemannianMetric_ext; intro p v w
  have hUA : g.inner p (partialUField U p) (odeVecField φ p) = 0 := by rw [g.symm, hAU p]
  have hexp2 : Real.exp (2 * deformationParam g p) =
      g.inner p (partialUField U p) (partialUField U p) := by
    rw [deformationParam_def, Real.log_sqrt (inner_partialUField_pos g p).le,
      mul_div_cancel₀ _ two_ne_zero, Real.exp_log (inner_partialUField_pos g p)]
  set vx := coordX (tangentSpaceCastModel I2 p v); set vu := coordU (tangentSpaceCastModel I2 p v)
  set wx := coordX (tangentSpaceCastModel I2 p w); set wu := coordU (tangentSpaceCastModel I2 p w)
  have hX : partialXField U p = odeVecField φ p - φ p • partialUField U p := by
    rw [odeVecField_def, add_sub_cancel_right]
  have hv : v = vx • odeVecField φ p + (vu - φ p * vx) • partialUField U p := by
    conv_lhs => rw [tangent_eq_coord_sum U p v]
    rw [hX]; module
  have hw : w = wx • odeVecField φ p + (wu - φ p * wx) • partialUField U p := by
    conv_lhs => rw [tangent_eq_coord_sum U p w]
    rw [hX]; module
  rw [deformedMetric_inner]; conv_lhs => rw [hv, hw]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hAA p, hAU p, hUA, ← hexp2]
  ring

/-- Injectivity of the parametrization `ε ↦ g_ε` on smooth functions. -/
theorem deformedMetric_injective (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {ε₁ ε₂ : U → ℝ}
    (hε₁ : ContMDiff I2 𝓘(ℝ) ∞ ε₁) (hε₂ : ContMDiff I2 𝓘(ℝ) ∞ ε₂)
    (heq : deformedMetric φ hφ ε₁ hε₁ = deformedMetric φ hφ ε₂ hε₂) : ε₁ = ε₂ := by
  funext p
  have hp := congrArg (fun m : ContMDiffRiemannianMetric I2 ∞ Plane
      (fun q : U ↦ TangentSpace I2 q) ↦ m.inner p (partialUField U p) (partialUField U p)) heq
  simp only [deformedMetric_inner, partialUField_apply, coordX_basisU, coordU_basisU] at hp
  linarith [Real.exp_injective (by linarith : Real.exp (2 * ε₁ p) = Real.exp (2 * ε₂ p))]

@[simp] theorem deformationParam_deformedMetric (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) :
    deformationParam (deformedMetric φ hφ ε hε) = ε :=
  deformedMetric_injective φ hφ (contMDiff_deformationParam _) hε
    (eq_deformedMetric_of_isInDeformationFamily φ hφ
      (deformedMetric_isInDeformationFamily φ hφ ε hε)).symm

/-- **Proposition 4.1** (`deformations`, bijection): `g ∈ 𝒢` iff `g = g_ε` for unique smooth `ε`. -/
theorem isInDeformationFamily_iff_existsUnique_deformedMetric (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (g : ContMDiffRiemannianMetric I2 ∞ Plane (fun p : U ↦ TangentSpace I2 p)) :
    IsInDeformationFamily φ g ↔
      ∃! ε : U → ℝ, ∃ hε : ContMDiff I2 𝓘(ℝ) ∞ ε, g = deformedMetric φ hφ ε hε :=
  ⟨fun hg ↦ ⟨deformationParam g,
    ⟨contMDiff_deformationParam g, eq_deformedMetric_of_isInDeformationFamily φ hφ hg⟩,
    by rintro ε ⟨hε, rfl⟩; exact (deformationParam_deformedMetric φ hφ ε hε).symm⟩,
   by rintro ⟨ε, ⟨hε, rfl⟩, _⟩; exact deformedMetric_isInDeformationFamily φ hφ ε hε⟩

end DeformationFamily

/-! ### Auxiliary Operators `𝔗_ε` and `𝔖_ε` (Def 4.3, Prop 4.4, Lemma 4.7) -/

section AuxiliaryOperators

variable {U : Opens Plane}

/-- **Definition 4.3** (`def:oper`): the operator `𝔗_ε(h) = A(h) + Δ_ε h` on `U`. -/
def opT (φ ε h : U → ℝ) (p : U) : ℝ := dirDeriv (odeVecField φ) h p + deformedDelta φ ε p * h p

theorem opT_def (φ ε h : U → ℝ) (p : U) :
    opT φ ε h p = dirDeriv (odeVecField φ) h p + deformedDelta φ ε p * h p := by rw [opT]

@[simp] theorem opT_apply (φ ε h : U → ℝ) (p : U) :
    opT φ ε h p = dirDeriv (odeVecField φ) h p + deformedDelta φ ε p * h p := by rw [opT_def]

/-- **Definition 4.3** (`def:oper`): the operator `𝔖_ε(h) = A(h) - Δ_ε h` on `U`. -/
def opS (φ ε h : U → ℝ) (p : U) : ℝ := dirDeriv (odeVecField φ) h p - deformedDelta φ ε p * h p

theorem opS_def (φ ε h : U → ℝ) (p : U) :
    opS φ ε h p = dirDeriv (odeVecField φ) h p - deformedDelta φ ε p * h p := by rw [opS]

@[simp] theorem opS_apply (φ ε h : U → ℝ) (p : U) :
    opS φ ε h p = dirDeriv (odeVecField φ) h p - deformedDelta φ ε p * h p := by rw [opS_def]

theorem contMDiff_opT {φ ε h : U → ℝ} (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    (hh : ContMDiff I2 𝓘(ℝ) ∞ h) : ContMDiff I2 𝓘(ℝ) ∞ (opT φ ε h) := by
  rw [funext (opT_def φ ε h)]
  exact (contMDiff_dirDeriv (contMDiff_odeVecField hφ) (by simpa using hh)).add
    ((contMDiff_deformedDelta hφ hε).mul hh)

theorem contMDiff_opS {φ ε h : U → ℝ} (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε)
    (hh : ContMDiff I2 𝓘(ℝ) ∞ h) : ContMDiff I2 𝓘(ℝ) ∞ (opS φ ε h) := by
  rw [funext (opS_def φ ε h)]
  exact (contMDiff_dirDeriv (contMDiff_odeVecField hφ) (by simpa using hh)).sub
    ((contMDiff_deformedDelta hφ hε).mul hh)

/-- Exterior-derivative identity `d(e^ε h ω)(∂_x, ∂_u) = e^ε 𝔗_ε(h)` (Proposition 4.4(a)). -/
theorem mextDeriv_exp_mul_odeForm (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {ε h : U → ℝ}
    (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) (hh : ContMDiff I2 𝓘(ℝ) ∞ h) (p : U) :
    TauCeti.mextDeriv (fun q : U ↦ (Real.exp (ε q) * h q) • (odeForm φ hφ).1 q) p
        ![partialXField U p, partialUField U p] = Real.exp (ε p) * opT φ ε h p := by
  have hexp : ContMDiff I2 𝓘(ℝ) ∞ (fun q : U ↦ Real.exp (ε q)) :=
    Real.contDiff_exp.contMDiff.comp hε
  have hμ : ContMDiff I2 𝓘(ℝ) ∞ (fun q : U ↦ Real.exp (ε q) * h q) := hexp.mul hh
  rw [mextDeriv_smul_odeForm φ hφ hμ p]
  have hd : dirDeriv (odeVecField φ) (fun q : U ↦ Real.exp (ε q) * h q) p =
      Real.exp (ε p) * dirDeriv (odeVecField φ) h p +
        (Real.exp (ε p) * dirDeriv (odeVecField φ) ε p) * h p := by
    change dirDeriv (odeVecField φ) ((fun q : U ↦ Real.exp (ε q)) * h) p = _
    rw [dirDeriv_mul (odeVecField φ) (hexp.mdifferentiable (by simp) p)
      (hh.mdifferentiable (by simp) p), dirDeriv_exp (odeVecField φ)
      (hε.mdifferentiable (by simp) p)]
  rw [hd, opT_apply, deformedDelta_apply]; ring

/-- **Proposition 4.4(a)** (`prop:intsymop`): `𝔗_ε(h) = 0` iff `e^ε h` is an integrating factor. -/
theorem opT_eq_zero_iff_exp_mul_isIntegratingFactor (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {ε h : U → ℝ} (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) (hh : ContMDiff I2 𝓘(ℝ) ∞ h) :
    (∀ p : U, opT φ ε h p = 0) ↔
      IsIntegratingFactor φ hφ (fun p : U ↦ Real.exp (ε p) * h p) := by
  have hμ : ContMDiff I2 𝓘(ℝ) ∞ (fun p : U ↦ Real.exp (ε p) * h p) :=
    (Real.contDiff_exp.contMDiff.comp hε).mul hh
  rw [isIntegratingFactor_iff_pde φ hφ hμ]; refine forall_congr' fun p ↦ ?_
  have hm := mextDeriv_smul_odeForm φ hφ hμ p
  rw [mextDeriv_exp_mul_odeForm φ hφ hε hh p] at hm; rw [← hm, mul_eq_zero]
  exact ⟨Or.inr, fun h0 ↦ h0.resolve_left (Real.exp_ne_zero _)⟩

/-- Exterior-derivative identity `d((e^ε / h) ω)(∂_x, ∂_u) = -(e^ε / h²) 𝔖_ε(h)` (Prop 4.4(b)). -/
theorem mextDeriv_exp_div_odeForm (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {ε h : U → ℝ}
    (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) (hh : ContMDiff I2 𝓘(ℝ) ∞ h) (hh0 : ∀ p : U, h p ≠ 0) (p : U) :
    TauCeti.mextDeriv (fun q : U ↦ (Real.exp (ε q) / h q) • (odeForm φ hφ).1 q) p
        ![partialXField U p, partialUField U p] = -(Real.exp (ε p) / h p ^ 2) * opS φ ε h p := by
  have hinv : ContMDiff I2 𝓘(ℝ) ∞ (fun q : U ↦ (h q)⁻¹) := fun q ↦ (hh q).inv₀ (hh0 q)
  rw [show (fun q : U ↦ (Real.exp (ε q) / h q) • (odeForm φ hφ).1 q) =
    fun q : U ↦ (Real.exp (ε q) * (h q)⁻¹) • (odeForm φ hφ).1 q from
      funext fun _ ↦ by rw [div_eq_mul_inv], mextDeriv_exp_mul_odeForm φ hφ hε hinv p]
  have hd0 := dirDeriv_mul (odeVecField φ) (hh.mdifferentiable (by simp) p)
    (hinv.mdifferentiable (by simp) p)
  change dirDeriv (odeVecField φ) (fun q : U ↦ h q * (h q)⁻¹) p = _ at hd0
  rw [show (fun q : U ↦ h q * (h q)⁻¹) = fun _ ↦ (1 : ℝ) from
    funext fun q ↦ mul_inv_cancel₀ (hh0 q), dirDeriv_const] at hd0
  have hhp := hh0 p
  have hdinv : dirDeriv (odeVecField φ) (fun q : U ↦ (h q)⁻¹) p =
      -dirDeriv (odeVecField φ) h p / h p ^ 2 := by
    apply eq_div_of_mul_eq (pow_ne_zero 2 hhp)
    have h2 : h p * (dirDeriv (odeVecField φ) h p * (h p)⁻¹) = dirDeriv (odeVecField φ) h p := by
      rw [mul_left_comm, mul_inv_cancel₀ hhp, mul_one]
    linear_combination -h p * hd0 - h2
  rw [opT_apply, opS_apply, hdinv]; field_simp [hhp]; ring

/-- **Proposition 4.4(b)** (`prop:intsymop`): `𝔖_ε(h) = 0` iff `e^{-ε} h` is a symmetrizing factor
of `∂_u` with respect to `du/dx = φ`. -/
theorem opS_eq_zero_iff_exp_neg_mul_isSymmetrizingFactor (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {ε h : U → ℝ} (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) (hh : ContMDiff I2 𝓘(ℝ) ∞ h) :
    (∀ p : U, opS φ ε h p = 0) ↔
      IsSymmetrizingFactor φ (partialUField U) (fun p : U ↦ Real.exp (-ε p) * h p) := by
  have hexp : ContMDiff I2 𝓘(ℝ) ∞ (fun p : U ↦ Real.exp (-ε p)) :=
    Real.contDiff_exp.contMDiff.comp hε.neg
  have hd (p : U) : dirDeriv (odeVecField φ) (fun q : U ↦ Real.exp (-ε q) * h q) p =
      Real.exp (-ε p) * dirDeriv (odeVecField φ) h p -
        Real.exp (-ε p) * dirDeriv (odeVecField φ) ε p * h p := by
    change dirDeriv (odeVecField φ) ((fun q : U ↦ Real.exp (-ε q)) * h) p = _
    rw [dirDeriv_mul (odeVecField φ) (hexp.mdifferentiable (by simp) p)
      (hh.mdifferentiable (by simp) p),
      dirDeriv_exp (odeVecField φ) (hε.neg.mdifferentiable (by simp) p), dirDeriv_neg]; ring
  rw [isSymmetrizingFactor_partialUField_iff φ hφ (fun p : U ↦ Real.exp (-ε p) * h p)]
  refine ⟨fun hS ↦ ⟨hexp.mul hh, fun p ↦ ?_⟩, fun ⟨_, hpde⟩ p ↦ ?_⟩
  · have hSp := hS p; rw [opS_apply, deformedDelta_apply] at hSp
    rw [hd p]; linear_combination Real.exp (-ε p) * hSp
  · have hprod : Real.exp (-ε p) * opS φ ε h p = 0 := by
      rw [opS_apply, deformedDelta_apply]; linear_combination hpde p - hd p
    exact (mul_eq_zero.mp hprod).resolve_left (Real.exp_ne_zero _)

/-- **Proposition 4.4(b)** (nowhere-zero specialization): if `h ≠ 0` on `U`, `𝔖_ε(h) = 0` iff
`e^ε / h` is an integrating factor of `ω`. -/
theorem opS_eq_zero_iff_exp_div_isIntegratingFactor (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {ε h : U → ℝ} (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) (hh : ContMDiff I2 𝓘(ℝ) ∞ h)
    (hh0 : ∀ p : U, h p ≠ 0) :
    (∀ p : U, opS φ ε h p = 0) ↔
      IsIntegratingFactor φ hφ (fun p : U ↦ Real.exp (ε p) / h p) := by
  have hδ : ContMDiff I2 𝓘(ℝ) ∞ (fun p : U ↦ Real.exp (-ε p) * h p) :=
    (Real.contDiff_exp.contMDiff.comp hε.neg).mul hh
  rw [opS_eq_zero_iff_exp_neg_mul_isSymmetrizingFactor φ hφ hε hh,
    isSymmetrizingFactor_iff_inv_isIntegratingFactor φ hφ (contMDiff_partialUField U)
      (odeForm_partialUField φ hφ) hδ (fun p ↦ mul_ne_zero (Real.exp_ne_zero _) (hh0 p)),
    show (fun p : U ↦ (Real.exp (-ε p) * h p)⁻¹) = fun p : U ↦ Real.exp (ε p) / h p from
      funext fun _ ↦ by rw [mul_inv, Real.exp_neg, inv_inv, div_eq_mul_inv]]

/-- **Lemma 4.7** (`lem:op`): `𝔗_ε(𝔖_ε(h)) = A²(h) + K_ε h` for every `h ∈ C^∞(U)` on `S_ε`. -/
theorem opT_comp_opS (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {ε h : U → ℝ}
    (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) (hh : ContMDiff I2 𝓘(ℝ) ∞ h) (p : DeformedSurface φ hφ ε hε) :
    opT φ ε (opS φ ε h) p.ofWithMetric =
      dirDeriv (odeVecField φ) (dirDeriv (odeVecField φ) h) p.ofWithMetric +
        gaussianCurvature (DeformedSurface φ hφ ε hε) p * h p.ofWithMetric := by
  set q := p.ofWithMetric
  have hAh := contMDiff_dirDeriv (contMDiff_odeVecField hφ) (by simpa using hh)
  have hΔ := contMDiff_deformedDelta hφ hε
  rw [opT_apply, show opS φ ε h = dirDeriv (odeVecField φ) h - deformedDelta φ ε * h from
      funext (opS_def φ ε h),
    dirDeriv_sub (odeVecField φ) (hAh.mdifferentiable (by simp) q)
      ((hΔ.mul hh).mdifferentiable (by simp) q),
    dirDeriv_mul (odeVecField φ) (hΔ.mdifferentiable (by simp) q) (hh.mdifferentiable (by simp) q),
    gaussianCurvature_deformed φ hφ ε hε p]
  simp only [Pi.sub_apply, Pi.mul_apply]; ring

end AuxiliaryOperators

/-! ### Open-Domain Restriction and Local Quadrature -/

section OpenRestrictionAndQuadrature

variable {U : Opens Plane}

/-- Canonical smooth inclusion `V → U` between nested open subsets `V ≤ U` of `Plane`. -/
def openInclusion {V U : Opens Plane} (hVU : V ≤ U) (q : V) : U := ⟨q.1, hVU q.2⟩

theorem openInclusion_def {V U : Opens Plane} (hVU : V ≤ U) (q : V) :
    openInclusion hVU q = ⟨q.1, hVU q.2⟩ := by rw [openInclusion]

@[simp] theorem coe_openInclusion {V U : Opens Plane} (hVU : V ≤ U) (q : V) :
    (openInclusion hVU q : Plane) = q.1 := by rw [openInclusion_def]

theorem contMDiff_openInclusion {V U : Opens Plane} (hVU : V ≤ U) :
    ContMDiff I2 I2 ∞ (openInclusion hVU) :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff U (openInclusion hVU)).1 <| by
    rw [show (Subtype.val : U → Plane) ∘ openInclusion hVU = Subtype.val from
      funext fun q ↦ coe_openInclusion hVU q]; exact contMDiff_subtype_val

theorem dirDeriv_comp_openInclusion {V U : Opens Plane} (hVU : V ≤ U) {f : U → ℝ} {q : V}
    (hf : MDifferentiableAt I2 𝓘(ℝ) f (openInclusion hVU q))
    (X_V : Π r : V, TangentSpace I2 r) (X_U : Π p : U, TangentSpace I2 p)
    (hcast : tangentSpaceCastModel I2 q (X_V q) =
      tangentSpaceCastModel I2 (openInclusion hVU q) (X_U (openInclusion hVU q))) :
    dirDeriv X_V (f ∘ openInclusion hVU) q = dirDeriv X_U f (openInclusion hVU q) := by
  have hincl_md := (contMDiff_openInclusion hVU).mdifferentiable (by simp) q
  rw [dirDeriv_def, dirDeriv_def, mvfderiv_comp_apply q hf hincl_md]; congr 1
  set w := mfderiv I2 I2 (openInclusion hVU) q (X_V q)
  let W : Π r : U, TangentSpace I2 r :=
    fun r ↦ (tangentSpaceCastModel I2 r).symm (tangentSpaceCastModel I2 (openInclusion hVU q) w)
  have hW : W (openInclusion hVU q) = w :=
    (tangentSpaceCastModel I2 (openInclusion hVU q)).symm_apply_apply w
  have hx : coordX (tangentSpaceCastModel I2 (openInclusion hVU q) w) =
      coordX (tangentSpaceCastModel I2 (openInclusion hVU q) (X_U (openInclusion hVU q))) := by
    rw [← hW, ← dirDeriv_coordX W, dirDeriv_def, hW,
      ← mvfderiv_comp_apply q ((contMDiff_coordX U _).mdifferentiableAt (by simp)) hincl_md,
      show ((fun r : U ↦ coordX r.1) ∘ openInclusion hVU) = fun r : V ↦ coordX r.1 from
        funext fun r ↦ congrArg coordX (coe_openInclusion hVU r),
      ← dirDeriv_def, dirDeriv_coordX, hcast]
  have hu : coordU (tangentSpaceCastModel I2 (openInclusion hVU q) w) =
      coordU (tangentSpaceCastModel I2 (openInclusion hVU q) (X_U (openInclusion hVU q))) := by
    rw [← hW, ← dirDeriv_coordU W, dirDeriv_def, hW,
      ← mvfderiv_comp_apply q ((contMDiff_coordU U _).mdifferentiableAt (by simp)) hincl_md,
      show ((fun r : U ↦ coordU r.1) ∘ openInclusion hVU) = fun r : V ↦ coordU r.1 from
        funext fun r ↦ congrArg coordU (coe_openInclusion hVU r),
      ← dirDeriv_def, dirDeriv_coordU, hcast]
  rw [tangent_eq_coord_sum U (openInclusion hVU q) w,
    tangent_eq_coord_sum U (openInclusion hVU q) (X_U (openInclusion hVU q)), hx, hu]

/-- Local integration by quadratures around `p₀ ∈ U` with integrating factor `μ`: `μ` is a
global smooth integrating factor of `ω` with `μ(p₀) ≠ 0`, yielding a smooth local first integral
`F` on `W ∈ 𝓝 p₀` satisfying `dF = μ ω`, `A(F) = 0`, and `∂_u F = μ ≠ 0` on `W`. -/
def LocalQuadratureAt (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (μ : U → ℝ) (p₀ : U) : Prop :=
  IsIntegratingFactor φ hφ μ ∧ μ p₀ ≠ 0 ∧
    ∃ W ∈ 𝓝 p₀, ∃ F : U → ℝ, ContMDiff I2 𝓘(ℝ) ∞ F ∧
      (∀ p ∈ W, (∀ v : TangentSpace I2 p, mvfderiv I2 F p v = μ p * (odeForm φ hφ).1 p ![v]) ∧
        dirDeriv (odeVecField φ) F p = 0) ∧
      (∀ p ∈ W, dirDeriv (partialUField U) F p = μ p ∧ μ p ≠ 0)

theorem localQuadratureAt_def (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (μ : U → ℝ) (p₀ : U) :
    LocalQuadratureAt φ hφ μ p₀ ↔
      IsIntegratingFactor φ hφ μ ∧ μ p₀ ≠ 0 ∧
        ∃ W ∈ 𝓝 p₀, ∃ F : U → ℝ, ContMDiff I2 𝓘(ℝ) ∞ F ∧
          (∀ p ∈ W,
            (∀ v : TangentSpace I2 p, mvfderiv I2 F p v = μ p * (odeForm φ hφ).1 p ![v]) ∧
              dirDeriv (odeVecField φ) F p = 0) ∧
          (∀ p ∈ W, dirDeriv (partialUField U) F p = μ p ∧ μ p ≠ 0) :=
  Iff.rfl

/-- An integrating factor `μ` nonzero at `p₀` yields `LocalQuadratureAt φ hφ μ p₀`. -/
theorem localQuadratureAt_of_isIntegratingFactor (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {μ : U → ℝ} (hμ : IsIntegratingFactor φ hφ μ) {p₀ : U} (hμ0 : μ p₀ ≠ 0) :
    LocalQuadratureAt φ hφ μ p₀ :=
  ⟨hμ, hμ0, exists_nhds_nonconstant_firstIntegral_of_isIntegratingFactor φ hφ hμ hμ0⟩

end OpenRestrictionAndQuadrature

end Papers.arxiv_2312_04489

end
