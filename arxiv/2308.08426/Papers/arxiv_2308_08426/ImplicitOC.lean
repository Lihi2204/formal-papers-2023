module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Oshin, Hassan Almubarak, Evangelos A.
   Theodorou, "Differentiable Robust Model Predictive Control", arXiv:2308.08426v2,
   https://arxiv.org/abs/2308.08426v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08426.OptimalControl

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Implicit Derivative of Parameterized Optimal Control and DOC Adjoint Theory

Implicit differentiation of parameterized optimal control, singular-Hessian counterexample, and
Differentiable Optimal Control (DOC) adjoint hypergradient theory from Section 3 and Appendices
B, D of Oshin, Almubarak, and Theodorou, *Differentiable Robust Model Predictive Control*
(`arXiv:2308.08426v2`), verified under standard Lean axioms:

1. **Implicit Derivative of Parameterized Optimal Control**: KKT Hessian `ocLagrangianHessianZZ`
   and mixed parameter derivative `ocLagrangianHessianZTheta`, joint $C^1$ smoothness of
   `ocLagrangianGradZ` (`contDiff_one_ocLagrangianGradZ`), local $C^1$ implicit solution branch
   `implicit_derivative_parameterized_oc` under invertible KKT Hessian, and smooth counterexample
   `counterexample_implicit_derivative_singular_hessian` refuting differentiability when
   `ocLagrangianHessianZZ` is singular.
2. **Differentiable Optimal Control (DOC) Adjoint Hypergradient**: mixed derivative
   `ocLagrangianHessianThetaZ`, self-adjointness `ocLagrangianHessianZZ_adjoint`, mixed-partial
   adjoint identity `ocLagrangianHessianZTheta_adjoint`, adjoint vector `docAdjointVector`, and
   exact hypergradient formulas `hasGradientAt_doc_of_implicit_derivative` and
   `differentiable_optimal_control`.

## Main declarations

- `Papers.arxiv_2308_08426.ocLagrangianHessianZZ`,
  `Papers.arxiv_2308_08426.ocLagrangianHessianZTheta`,
  `Papers.arxiv_2308_08426.contDiff_one_ocLagrangianGradZ`,
  `Papers.arxiv_2308_08426.implicit_derivative_parameterized_oc`,
  `Papers.arxiv_2308_08426.counterexample_implicit_derivative_singular_hessian`.
- `Papers.arxiv_2308_08426.ocLagrangianHessianThetaZ`,
  `Papers.arxiv_2308_08426.ocLagrangianHessianZZ_adjoint`,
  `Papers.arxiv_2308_08426.ocLagrangianHessianZTheta_adjoint`,
  `Papers.arxiv_2308_08426.docAdjointVector`,
  `Papers.arxiv_2308_08426.hasGradientAt_doc_of_implicit_derivative`,
  `Papers.arxiv_2308_08426.differentiable_optimal_control`.

## Source correspondence

In `sections/3_doc.tex` and
`supplementary/{2_implicit_derivative,4_doc}.tex`:
- , :
  `Papers.arxiv_2308_08426.ocLagrangianHessianZZ`,
  `Papers.arxiv_2308_08426.ocLagrangianHessianZTheta`,
  `Papers.arxiv_2308_08426.contDiff_one_ocLagrangianGradZ`,
  `Papers.arxiv_2308_08426.implicit_derivative_parameterized_oc`,
  `Papers.arxiv_2308_08426.counterexample_implicit_derivative_singular_hessian`.
- , , :
  `Papers.arxiv_2308_08426.ocLagrangianHessianThetaZ`,
  `Papers.arxiv_2308_08426.ocLagrangianHessianZZ_adjoint`,
  `Papers.arxiv_2308_08426.ocLagrangianHessianZTheta_adjoint`,
  `Papers.arxiv_2308_08426.docAdjointVector`,
  `Papers.arxiv_2308_08426.hasGradientAt_doc_of_implicit_derivative`,
  `Papers.arxiv_2308_08426.differentiable_optimal_control`.

## Formalization Notes

In `sections/3_doc.tex` (, `arXiv:2308.08426v2`) and
`supplementary/2_implicit_derivative.tex`:
- The statement of the implicit derivative proposition omits invertibility of the KKT Hessian
  $\mathcal{L}_{\boldsymbol{z}\boldsymbol{z}}(\boldsymbol{z}^*, \theta)$ (introduced mid-proof in
  `supplementary/2_implicit_derivative.tex`). Without invertibility, a smooth scalar optimal
  control problem can have a unique global minimizer whose KKT branch is not differentiable at the
  parameter value (`counterexample_implicit_derivative_singular_hessian`).
-/

@[expose] public section

namespace Papers.arxiv_2308_08426

open Filter Set
open scoped ContDiff Gradient InnerProductSpace NNReal Ring Topology

section PrivateSliceHelpers
variable {Z Θ W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma hasFDerivAt_fst_slice {F : Z × Θ → W} {z : Z} {θ : Θ}
    (hF : DifferentiableAt ℝ F (z, θ)) :
    HasFDerivAt (fun z' ↦ F (z', θ)) (fderiv ℝ F (z, θ) ∘L .inl ℝ Z Θ) z :=
  hF.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk (hasFDerivAt_const θ z))

private lemma hasFDerivAt_snd_slice {F : Z × Θ → W} {z : Z} {θ : Θ}
    (hF : DifferentiableAt ℝ F (z, θ)) :
    HasFDerivAt (fun θ' ↦ F (z, θ')) (fderiv ℝ F (z, θ) ∘L .inr ℝ Z Θ) θ :=
  hF.hasFDerivAt.comp θ ((hasFDerivAt_const z θ).prodMk (hasFDerivAt_id θ))
end PrivateSliceHelpers

section PrivateGradHelpers
private lemma partialGradient_fst_eq_toDual_symm {Z Θ : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {φ : Z × Θ → ℝ} {z : Z} {θ : Θ} (hφ : DifferentiableAt ℝ φ (z, θ)) :
    ∇ (fun z' ↦ φ (z', θ)) z =
      (InnerProductSpace.toDual ℝ Z).symm (fderiv ℝ φ (z, θ) ∘L .inl ℝ Z Θ) := by
  rw [gradient, (hasFDerivAt_fst_slice hφ).fderiv]

private lemma partialGradient_snd_eq_toDual_symm {Z Θ : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {φ : Z × Θ → ℝ} {z : Z} {θ : Θ} (hφ : DifferentiableAt ℝ φ (z, θ)) :
    ∇ (fun θ' ↦ φ (z, θ')) θ =
      (InnerProductSpace.toDual ℝ Θ).symm (fderiv ℝ φ (z, θ) ∘L .inr ℝ Z Θ) := by
  rw [gradient, (hasFDerivAt_snd_slice hφ).fderiv]

private lemma contDiff_one_partialGradient_fst {Z Θ : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {φ : Z × Θ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 1 (fun p : Z × Θ ↦ ∇ (fun z' ↦ φ (z', p.2)) p.1) := by
  have heq : (fun p : Z × Θ ↦ ∇ (fun z' ↦ φ (z', p.2)) p.1) = fun p ↦
      (InnerProductSpace.toDual ℝ Z).symm
        ((ContinuousLinearMap.compL ℝ Z (Z × Θ) ℝ |>.flip (.inl ℝ Z Θ)) (fderiv ℝ φ p)) :=
    funext fun ⟨z, θ⟩ ↦ partialGradient_fst_eq_toDual_symm (hφ.differentiable (by decide) (z, θ))
  rw [heq]
  exact (InnerProductSpace.toDual ℝ Z).symm.contDiff.comp
    ((ContinuousLinearMap.compL ℝ Z (Z × Θ) ℝ |>.flip (.inl ℝ Z Θ)).contDiff.comp
      (hφ.fderiv_right (m := 1) le_rfl))
end PrivateGradHelpers

/-! ### 1. Implicit Derivative and Singular-Hessian Counterexample -/

section CoreDecomp
variable {X U Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {N : ℕ}

private def ocLagrangianCore (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ)
    (f : Fin N → X → U → Θ → X) (p : OcAugmented X U N × Θ) : ℝ :=
  (∑ k : Fin N, (ℓ k (ocAugState p.1 k.castSucc) (ocAugControl p.1 k) p.2 +
    ⟪ocAugCostate p.1 k.succ,
      f k (ocAugState p.1 k.castSucc) (ocAugControl p.1 k) p.2 - ocAugState p.1 k.succ⟫_ℝ)) -
    ⟪ocAugCostate p.1 0, ocAugState p.1 0⟫_ℝ + φ (ocAugState p.1 (Fin.last N)) p.2

private lemma ocLagrangian_eq_core_add_init (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ)
    (f : Fin N → X → U → Θ → X) (ξ : Θ → X) (z : OcAugmented X U N) (θ : Θ) :
    ocLagrangian ℓ φ f ξ z θ = ocLagrangianCore ℓ φ f (z, θ) + ⟪ocAugCostateCLM 0 z, ξ θ⟫_ℝ := by
  simp only [ocLagrangian_def, ocLagrangianCore, ocAugCostateCLM_apply, inner_sub_right]; ring

private lemma contDiff_two_ocLagrangianCore [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {ℓ : Fin N → X → U → Θ → ℝ} {φ : X → Θ → ℝ} {f : Fin N → X → U → Θ → X}
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2)) :
    ContDiff ℝ 2 (ocLagrangianCore ℓ φ f) := by
  unfold ocLagrangianCore
  have hst (j : Fin (N + 1)) : ContDiff ℝ 2 (fun p : OcAugmented X U N × Θ ↦ ocAugState p.1 j) :=
    (ocAugStateCLM (X := X) (U := U) j).contDiff.comp contDiff_fst
  have hct (k : Fin N) : ContDiff ℝ 2 (fun p : OcAugmented X U N × Θ ↦ ocAugControl p.1 k) :=
    (ocAugControlCLM (X := X) (U := U) k).contDiff.comp contDiff_fst
  have hcs (j : Fin (N + 1)) : ContDiff ℝ 2 (fun p : OcAugmented X U N × Θ ↦ ocAugCostate p.1 j) :=
    (ocAugCostateCLM (X := X) (U := U) j).contDiff.comp contDiff_fst
  refine ((ContDiff.sum fun k _ ↦ ?_).sub ((hcs 0).inner ℝ (hst 0))).add
    (hφ.comp ((hst (Fin.last N)).prodMk contDiff_snd))
  have harg := ((hst k.castSucc).prodMk (hct k)).prodMk (contDiff_snd (E := OcAugmented X U N))
  exact ((hℓ k).comp harg).add ((hcs k.succ).inner ℝ (((hf k).comp harg).sub (hst k.succ)))
end CoreDecomp

section HessianZZ
variable {X U Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] {N : ℕ}

/-- Primal-dual KKT Hessian `L_{zz}(z, θ) = ∂_z (∇_z L)(z, θ)` on `OcAugmented X U N`. -/
noncomputable def ocLagrangianHessianZZ (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ)
    (f : Fin N → X → U → Θ → X) (ξ : Θ → X) (z : OcAugmented X U N) (θ : Θ) :
    OcAugmented X U N →L[ℝ] OcAugmented X U N :=
  fderiv ℝ (fun z' ↦ ∇ (fun w ↦ ocLagrangian ℓ φ f ξ w θ) z') z

theorem ocLagrangianHessianZZ_def (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ)
    (f : Fin N → X → U → Θ → X) (ξ : Θ → X) (z : OcAugmented X U N) (θ : Θ) :
    ocLagrangianHessianZZ ℓ φ f ξ z θ =
      fderiv ℝ (fun z' ↦ ∇ (fun w ↦ ocLagrangian ℓ φ f ξ w θ) z') z := rfl

private lemma hasGradientAt_init_costate (ξ : Θ → X) (z : OcAugmented X U N) (θ : Θ) :
    HasGradientAt (fun w : OcAugmented X U N ↦ ⟪ocAugCostateCLM 0 w, ξ θ⟫_ℝ)
      ((ocAugCostateCLM 0).adjoint (ξ θ)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (HasFDerivAt.inner ℝ ((ocAugCostateCLM (X := X) (U := U) 0).hasFDerivAt (x := z))
    (hasFDerivAt_const (ξ θ) z)).congr_fderiv ?_
  ext dz; simp [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
end HessianZZ

section ImplicitDerivative
variable {X U Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {N : ℕ}

/-- Mixed KKT derivative `L_{zθ}(z, θ) = ∂_θ (∇_z L)(z, θ) : Θ →L[ℝ] OcAugmented X U N`. -/
noncomputable def ocLagrangianHessianZTheta (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ)
    (f : Fin N → X → U → Θ → X) (ξ : Θ → X) (z : OcAugmented X U N) (θ : Θ) :
    Θ →L[ℝ] OcAugmented X U N :=
  fderiv ℝ (fun θ' ↦ ∇ (fun w ↦ ocLagrangian ℓ φ f ξ w θ') z) θ

theorem ocLagrangianHessianZTheta_def (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ)
    (f : Fin N → X → U → Θ → X) (ξ : Θ → X) (z : OcAugmented X U N) (θ : Θ) :
    ocLagrangianHessianZTheta ℓ φ f ξ z θ =
      fderiv ℝ (fun θ' ↦ ∇ (fun w ↦ ocLagrangian ℓ φ f ξ w θ') z) θ := rfl

section ImplicitDerivativeTheorems
variable {ℓ : Fin N → X → U → Θ → ℝ} {φ : X → Θ → ℝ} {f : Fin N → X → U → Θ → X} {ξ : Θ → X}

private lemma gradient_ocLagrangian_decomp (hcore : ContDiff ℝ 2 (ocLagrangianCore ℓ φ f))
    (z : OcAugmented X U N) (θ : Θ) : ∇ (fun w ↦ ocLagrangian ℓ φ f ξ w θ) z =
      ∇ (fun w ↦ ocLagrangianCore ℓ φ f (w, θ)) z + (ocAugCostateCLM 0).adjoint (ξ θ) := by
  have hd_core := (hasFDerivAt_fst_slice (hcore.differentiable (by decide) (z, θ))).differentiableAt
  have hd_init := hasGradientAt_init_costate (X := X) (U := U) (N := N) ξ z θ
  have heq : (fun w ↦ ocLagrangian ℓ φ f ξ w θ) =
      (fun w ↦ ocLagrangianCore ℓ φ f (w, θ)) + (fun w ↦ ⟪ocAugCostateCLM 0 w, ξ θ⟫_ℝ) :=
    funext fun w ↦ ocLagrangian_eq_core_add_init ℓ φ f ξ w θ
  rw [heq, TauCeti.gradient_add hd_core hd_init.differentiableAt, hd_init.gradient]

/-- Joint $C^1$ smoothness of `(z, θ) ↦ ∇_z L(z, θ)` and `ocLagrangianGradZ`. -/
theorem contDiff_one_ocLagrangianGradZ
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (hξ : ContDiff ℝ 1 ξ) :
    ContDiff ℝ 1 (fun p : OcAugmented X U N × Θ ↦ ∇ (fun w ↦ ocLagrangian ℓ φ f ξ w p.2) p.1) ∧
      ContDiff ℝ 1 (fun p : OcAugmented X U N × Θ ↦ ocLagrangianGradZ ℓ φ f ξ p.1 p.2) := by
  have hcore := contDiff_two_ocLagrangianCore hℓ hφ hf
  let P₀ : OcAugmented X U N →L[ℝ] X := ocAugCostateCLM 0
  have heq₁ : (fun p : OcAugmented X U N × Θ ↦ ∇ (fun w ↦ ocLagrangian ℓ φ f ξ w p.2) p.1) =
      (fun p ↦ ∇ (fun w ↦ ocLagrangianCore ℓ φ f (w, p.2)) p.1) + (fun p ↦ P₀.adjoint (ξ p.2)) :=
    funext fun ⟨z, θ⟩ ↦ gradient_ocLagrangian_decomp hcore z θ
  have hgrad : ContDiff ℝ 1
      (fun p : OcAugmented X U N × Θ ↦ ∇ (fun w ↦ ocLagrangian ℓ φ f ξ w p.2) p.1) := by
    rw [heq₁]
    exact (contDiff_one_partialGradient_fst hcore).add
      (P₀.adjoint.contDiff.comp (hξ.comp contDiff_snd))
  have heq₂ : (fun p : OcAugmented X U N × Θ ↦ ocLagrangianGradZ ℓ φ f ξ p.1 p.2) =
      fun p ↦ ∇ (fun w ↦ ocLagrangian ℓ φ f ξ w p.2) p.1 := funext fun ⟨z, θ⟩ ↦
    (gradient_ocLagrangian_eq
      (fun k ↦ (hasFDerivAt_fst_slice ((hℓ k).differentiable (by decide) (_, θ))).differentiableAt)
      (fun k ↦ (hasFDerivAt_fst_slice ((hf k).differentiable (by decide) (_, θ))).differentiableAt)
      (hasFDerivAt_fst_slice (hφ.differentiable (by decide) (_, θ))).differentiableAt).symm
  exact ⟨hgrad, heq₂ ▸ hgrad⟩

/-- Implicit derivative of parameterized optimal control under invertible KKT Hessian. -/
theorem implicit_derivative_parameterized_oc {θ₀ : Θ} {τ₀ : OcTraj X U N}
    (hsol : IsParameterizedOcSolution ℓ φ f ξ θ₀ τ₀)
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (hξ : ContDiff ℝ 1 ξ) (hinv : (ocLagrangianHessianZZ ℓ φ f ξ
      (mkOcAugmented τ₀ (optimalCostate ℓ φ f θ₀ τ₀)) θ₀).IsInvertible) :
    ∃ zStar : Θ → OcAugmented X U N,
      zStar θ₀ = mkOcAugmented τ₀ (optimalCostate ℓ φ f θ₀ τ₀) ∧ ContDiffAt ℝ 1 zStar θ₀ ∧
      ∀ᶠ θ in 𝓝 θ₀, ∇ (fun w ↦ ocLagrangian ℓ φ f ξ w θ) (zStar θ) = 0 ∧
        (ocLagrangianHessianZZ ℓ φ f ξ (zStar θ) θ).IsInvertible ∧
        HasFDerivAt zStar (-(ocLagrangianHessianZZ ℓ φ f ξ (zStar θ) θ).inverse ∘L
          ocLagrangianHessianZTheta ℓ φ f ξ (zStar θ) θ) θ :=
  implicit_function_theorem (contDiff_one_ocLagrangianGradZ hℓ hφ hf hξ).1
    (optimality_conditions_parameterized_oc hsol
      (fun k ↦ (hasFDerivAt_fst_slice ((hℓ k).differentiable (by decide) (_, θ₀))).differentiableAt)
      (fun k ↦ (hasFDerivAt_fst_slice ((hf k).differentiable (by decide) (_, θ₀))).differentiableAt)
      (hasFDerivAt_fst_slice (hφ.differentiable (by decide) (_, θ₀))).differentiableAt).2 hinv
end ImplicitDerivativeTheorems
end ImplicitDerivative

/-- Smooth scalar counterexample showing the necessity of KKT Hessian invertibility for the
implicit derivative of parameterized optimal control. -/
theorem counterexample_implicit_derivative_singular_hessian :
    let ξ : ℝ → ℝ := fun _ ↦ 0
    let f : Fin 1 → ℝ → ℝ → ℝ → ℝ := fun _ _ u _ ↦ u
    let ℓ : Fin 1 → ℝ → ℝ → ℝ → ℝ := fun _ _ u θ ↦ u ^ 4 - θ * u
    let φ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let τ₀ : OcTraj ℝ ℝ 1 := mkOcTraj (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![0])
    let z₀ : OcAugmented ℝ ℝ 1 := mkOcAugmented τ₀ (optimalCostate ℓ φ f 0 τ₀)
    (∀ k : Fin 1, ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ ↦ ℓ k p.1.1 p.1.2 p.2)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ φ p.1 p.2) ∧
      (∀ k : Fin 1, ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ ↦ f k p.1.1 p.1.2 p.2)) ∧
      ContDiff ℝ (⊤ : ℕ∞) ξ ∧ IsParameterizedOcSolution ℓ φ f ξ 0 τ₀ ∧
      ¬ (ocLagrangianHessianZZ ℓ φ f ξ z₀ 0).IsInvertible ∧
      ¬ ∃ zStar : ℝ → OcAugmented ℝ ℝ 1, DifferentiableAt ℝ zStar 0 ∧
        ∀ᶠ θ in 𝓝 (0 : ℝ), ∇ (fun w ↦ ocLagrangian ℓ φ f ξ w θ) (zStar θ) = 0 := by
  intro ξ f ℓ φ τ₀ z₀
  have hℓ (k : Fin 1) : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ ↦ ℓ k p.1.1 p.1.2 p.2) := by
    dsimp [ℓ]; fun_prop
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ φ p.1 p.2) := contDiff_const
  have hf (k : Fin 1) : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ ↦ f k p.1.1 p.1.2 p.2) := by
    dsimp [f]; fun_prop
  have hξ : ContDiff ℝ (⊤ : ℕ∞) ξ := contDiff_const
  have hτ₀ : τ₀ = 0 := ocTraj_ext (by ext j; revert j; exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    (by ext k; revert k; exact Fin.forall_fin_one.mpr rfl)
  have hsol : IsParameterizedOcSolution ℓ φ f ξ 0 τ₀ := by
    rw [hτ₀]; refine ⟨⟨rfl, Fin.forall_fin_one.mpr rfl⟩, fun τ _ ↦ ?_⟩
    simp only [ocCost_def, Fin.sum_univ_one, ℓ, φ, zero_mul, sub_zero, add_zero]
    have h0 : ocTrajControl (0 : OcTraj ℝ ℝ 1) 0 = 0 := rfl
    rw [h0, zero_pow (by decide)]; positivity
  have hno_branch : ¬ ∃ zStar : ℝ → OcAugmented ℝ ℝ 1, DifferentiableAt ℝ zStar 0 ∧
      ∀ᶠ θ in 𝓝 (0 : ℝ), ∇ (fun w ↦ ocLagrangian ℓ φ f ξ w θ) (zStar θ) = 0 := by
    rintro ⟨zStar, hzDiff, hzZero⟩
    let g : ℝ → ℝ := fun θ ↦ ocAugControlCLM (X := ℝ) (U := ℝ) 0 (zStar θ)
    have hg_diff : DifferentiableAt ℝ g 0 :=
      (ocAugControlCLM (X := ℝ) (U := ℝ) 0).differentiableAt.comp 0 hzDiff
    have hg_eq : (fun θ : ℝ ↦ 4 * (g θ) ^ 3) =ᶠ[𝓝 (0 : ℝ)] id := by
      filter_upwards [hzZero] with θ hθ; dsimp only [id_eq]
      rw [gradient_ocLagrangian_eq (ξ := ξ) (z := zStar θ) (θ := θ)
        (fun _ ↦ by dsimp [ℓ]; fun_prop) (fun _ ↦ by dsimp [f]; fun_prop)
        (differentiableAt_const 0)] at hθ
      have hlam1 : ocAugCostate (zStar θ) (Fin.last 1) = 0 := neg_eq_zero.mp <| by
        have h1 : ocAugState (ocLagrangianGradZ ℓ φ f ξ (zStar θ) θ) (Fin.last 1) = 0 := by
          rw [hθ]; rfl
        rw [ocAugState_ocLagrangianGradZ_last] at h1; simpa [φ] using h1
      have hu0 : ocAugControl (ocLagrangianGradZ ℓ φ f ξ (zStar θ) θ) 0 = 0 := by rw [hθ]; rfl
      rw [ocAugControl_ocLagrangianGradZ] at hu0
      have hdℓ : HasDerivAt (fun u : ℝ ↦ u ^ 4 - θ * u) (4 * (g θ) ^ 3 - θ) (g θ) :=
        ((hasDerivAt_pow 4 (g θ)).sub ((hasDerivAt_id' (g θ)).const_mul θ)).congr_deriv (by ring)
      change ∇ (fun u : ℝ ↦ u ^ 4 - θ * u) (g θ) +
        (fderiv ℝ (fun u : ℝ ↦ u) (g θ)).adjoint (ocAugCostate (zStar θ) (Fin.last 1)) = 0 at hu0
      rw [hdℓ.hasGradientAt'.gradient, fderiv_fun_id, ContinuousLinearMap.adjoint_id, hlam1] at hu0
      change 4 * (g θ) ^ 3 - θ + 0 = 0 at hu0; linarith
    have hg0_cube : 4 * (g 0) ^ 3 = 0 := tendsto_nhds_unique
      (((hg_diff.continuousAt.pow 3).const_mul 4).tendsto) (tendsto_id.congr' hg_eq.symm)
    have hg0 : g 0 = 0 := (pow_eq_zero_iff (n := 3) (by decide)).mp (by linarith)
    have hd1 : HasDerivAt (fun θ : ℝ ↦ 4 * (g θ) ^ 3) 0 0 :=
      ((hg_diff.hasDerivAt.pow 3).const_mul 4).congr_deriv (by simp [hg0])
    exact zero_ne_one (hd1.unique ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hg_eq))
  have hnot_inv : ¬ (ocLagrangianHessianZZ ℓ φ f ξ z₀ 0).IsInvertible := fun hinv ↦ by
    obtain ⟨zStar, _, hcd, hev⟩ := implicit_derivative_parameterized_oc hsol
      (fun k ↦ (hℓ k).of_le (by decide)) (hφ.of_le (by decide))
      (fun k ↦ (hf k).of_le (by decide)) (hξ.of_le (by decide)) hinv
    exact hno_branch ⟨zStar, hcd.differentiableAt one_ne_zero, hev.mono fun _ h ↦ h.1⟩
  exact ⟨hℓ, hφ, hf, hξ, hsol, hnot_inv, hno_branch⟩

/-! ### 2. Differentiable Optimal Control via Adjoint Linear System -/

section HessianThetaZDef
variable {X U Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {N : ℕ}

/-- Mixed KKT derivative `L_{θz}(z, θ) = ∂_z (∇_θ L)(z, θ) : OcAugmented X U N →L[ℝ] Θ`. -/
noncomputable def ocLagrangianHessianThetaZ (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ)
    (f : Fin N → X → U → Θ → X) (ξ : Θ → X) (z : OcAugmented X U N) (θ : Θ) :
    OcAugmented X U N →L[ℝ] Θ :=
  fderiv ℝ (fun z' ↦ ∇ (fun θ' ↦ ocLagrangian ℓ φ f ξ z' θ') θ) z

theorem ocLagrangianHessianThetaZ_def (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ)
    (f : Fin N → X → U → Θ → X) (ξ : Θ → X) (z : OcAugmented X U N) (θ : Θ) :
    ocLagrangianHessianThetaZ ℓ φ f ξ z θ =
      fderiv ℝ (fun z' ↦ ∇ (fun θ' ↦ ocLagrangian ℓ φ f ξ z' θ') θ) z := rfl
end HessianThetaZDef

section DifferentiableOptimalControl
variable {X U Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] {N : ℕ}

private lemma partialHessian_adjoint_of_contDiff_two {Z Θ : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {G : Z × Θ → ℝ} (hG : ContDiff ℝ 2 G) (z : Z) (θ : Θ) :
    DifferentiableAt ℝ (fun θ' ↦ ∇ (fun w ↦ G (w, θ')) z) θ ∧
      DifferentiableAt ℝ (fun z' ↦ ∇ (fun θ' ↦ G (z', θ')) θ) z ∧
      (fderiv ℝ (fun θ' ↦ ∇ (fun w ↦ G (w, θ')) z) θ).adjoint =
        fderiv ℝ (fun z' ↦ ∇ (fun θ' ↦ G (z', θ')) θ) z := by
  have hGd : Differentiable ℝ G := hG.differentiable (by decide)
  have hDGd : DifferentiableAt ℝ (fderiv ℝ G) (z, θ) :=
    (hG.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (z, θ)
  let LZ : (Z × Θ →L[ℝ] ℝ) →L[ℝ] Z :=
    (InnerProductSpace.toDual ℝ Z).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (ContinuousLinearMap.compL ℝ Z (Z × Θ) ℝ |>.flip (.inl ℝ Z Θ))
  let LΘ : (Z × Θ →L[ℝ] ℝ) →L[ℝ] Θ :=
    (InnerProductSpace.toDual ℝ Θ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (ContinuousLinearMap.compL ℝ Θ (Z × Θ) ℝ |>.flip (.inr ℝ Z Θ))
  have heqZ : (fun θ' ↦ ∇ (fun w ↦ G (w, θ')) z) = fun θ' ↦ LZ (fderiv ℝ G (z, θ')) :=
    funext fun θ' ↦ partialGradient_fst_eq_toDual_symm (hGd (z, θ'))
  have heqΘ : (fun z' ↦ ∇ (fun θ' ↦ G (z', θ')) θ) = fun z' ↦ LΘ (fderiv ℝ G (z', θ)) :=
    funext fun z' ↦ partialGradient_snd_eq_toDual_symm (hGd (z', θ))
  have hfdZ : HasFDerivAt (fun θ' ↦ ∇ (fun w ↦ G (w, θ')) z)
      (LZ ∘L fderiv ℝ (fderiv ℝ G) (z, θ) ∘L .inr ℝ Z Θ) θ := by
    rw [heqZ]; exact LZ.hasFDerivAt.comp θ (hDGd.hasFDerivAt.comp θ
      ((hasFDerivAt_const z θ).prodMk (hasFDerivAt_id θ)))
  have hfdΘ : HasFDerivAt (fun z' ↦ ∇ (fun θ' ↦ G (z', θ')) θ)
      (LΘ ∘L fderiv ℝ (fderiv ℝ G) (z, θ) ∘L .inl ℝ Z Θ) z := by
    rw [heqΘ]; exact LΘ.hasFDerivAt.comp z (hDGd.hasFDerivAt.comp z
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const θ z)))
  refine ⟨hfdZ.differentiableAt, hfdΘ.differentiableAt, ?_⟩
  rw [hfdZ.fderiv, hfdΘ.fderiv, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro dz dθ
  have hsymm := (hG.contDiffAt (x := (z, θ))).isSymmSndFDerivAt (by simp) |>.eq (dz, 0) (0, dθ)
  have h1 : ⟪(LΘ ∘L fderiv ℝ (fderiv ℝ G) (z, θ) ∘L .inl ℝ Z Θ) dz, dθ⟫_ℝ =
      fderiv ℝ (fderiv ℝ G) (z, θ) (dz, 0) (0, dθ) := by
    change ⟪(InnerProductSpace.toDual ℝ Θ).symm
      (fderiv ℝ (fderiv ℝ G) (z, θ) (dz, 0) ∘L .inr ℝ Z Θ), dθ⟫_ℝ = _
    rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]; rfl
  have h2 : ⟪dz, (LZ ∘L fderiv ℝ (fderiv ℝ G) (z, θ) ∘L .inr ℝ Z Θ) dθ⟫_ℝ =
      fderiv ℝ (fderiv ℝ G) (z, θ) (0, dθ) (dz, 0) := by
    change ⟪dz, (InnerProductSpace.toDual ℝ Z).symm
      (fderiv ℝ (fderiv ℝ G) (z, θ) (0, dθ) ∘L .inl ℝ Z Θ)⟫_ℝ = _
    rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply,
      LinearIsometryEquiv.apply_symm_apply]; rfl
  exact h1.trans (hsymm.trans h2.symm)

/-- Adjoint sensitivity vector `δz = -(L_{zz}(z, θ))⁻¹ (∇_z L_loss(z))`. -/
noncomputable def docAdjointVector (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ)
    (f : Fin N → X → U → Θ → X) (ξ : Θ → X) (L : OcAugmented X U N → ℝ)
    (z : OcAugmented X U N) (θ : Θ) : OcAugmented X U N :=
  -(ocLagrangianHessianZZ ℓ φ f ξ z θ).inverse (∇ L z)

theorem docAdjointVector_def (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ)
    (f : Fin N → X → U → Θ → X) (ξ : Θ → X) (L : OcAugmented X U N → ℝ)
    (z : OcAugmented X U N) (θ : Θ) :
    docAdjointVector ℓ φ f ξ L z θ = -(ocLagrangianHessianZZ ℓ φ f ξ z θ).inverse (∇ L z) := rfl

section DocTheorems
variable {ℓ : Fin N → X → U → Θ → ℝ} {φ : X → Θ → ℝ} {f : Fin N → X → U → Θ → X} {ξ : Θ → X}

/-- Self-adjointness of `L_{zz}(z, θ)` whenever `ℓ_k`, `φ`, `f_k` are $C^2$. -/
theorem ocLagrangianHessianZZ_adjoint [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (z : OcAugmented X U N) (θ : Θ) :
    (ocLagrangianHessianZZ ℓ φ f ξ z θ).adjoint = ocLagrangianHessianZZ ℓ φ f ξ z θ := by
  have hcore := contDiff_two_ocLagrangianCore hℓ hφ hf
  have h₁ := hcore.comp (contDiff_id.prodMk (contDiff_const (c := θ)))
  have h₂ : ContDiff ℝ 2 (fun w : OcAugmented X U N ↦ ⟪ocAugCostateCLM 0 w, ξ θ⟫_ℝ) :=
    (ocAugCostateCLM (X := X) (U := U) 0).contDiff.inner ℝ contDiff_const
  have hg : ContDiff ℝ 2 (fun w : OcAugmented X U N ↦ ocLagrangian ℓ φ f ξ w θ) := by
    have heq : (fun w : OcAugmented X U N ↦ ocLagrangian ℓ φ f ξ w θ) =
        (fun w ↦ ocLagrangianCore ℓ φ f (w, θ)) + (fun w ↦ ⟪ocAugCostateCLM 0 w, ξ θ⟫_ℝ) :=
      funext fun w ↦ ocLagrangian_eq_core_add_init ℓ φ f ξ w θ
    rw [heq]; exact h₁.add h₂
  exact LinearMap.IsSymmetric.clm_adjoint_eq <| TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Eventually.of_forall (hg.differentiable (by decide)))
    ((hg.gradient_right (m := 1) le_rfl).differentiable one_ne_zero z).hasFDerivAt

/-- Mixed-partial adjoint identity `(L_{zθ}(z, θ))† = L_{θz}(z, θ)`. -/
theorem ocLagrangianHessianZTheta_adjoint
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (hξ : ContDiff ℝ 1 ξ) (z : OcAugmented X U N) (θ : Θ) :
    (ocLagrangianHessianZTheta ℓ φ f ξ z θ).adjoint = ocLagrangianHessianThetaZ ℓ φ f ξ z θ := by
  have hcore := contDiff_two_ocLagrangianCore hℓ hφ hf
  obtain ⟨hc_zd, hc_θd, hc_adj⟩ := partialHessian_adjoint_of_contDiff_two hcore z θ
  have hξd : DifferentiableAt ℝ ξ θ := hξ.differentiable one_ne_zero θ
  let P₀ : OcAugmented X U N →L[ℝ] X := ocAugCostateCLM 0
  have hZ_decomp : (fun θ' ↦ ∇ (fun w ↦ ocLagrangian ℓ φ f ξ w θ') z) =
      (fun θ' ↦ ∇ (fun w ↦ ocLagrangianCore ℓ φ f (w, θ')) z) + (fun θ' ↦ P₀.adjoint (ξ θ')) :=
    funext fun θ' ↦ gradient_ocLagrangian_decomp hcore z θ'
  have hinit_zfd : HasFDerivAt (fun θ' ↦ P₀.adjoint (ξ θ')) (P₀.adjoint ∘L fderiv ℝ ξ θ) θ :=
    P₀.adjoint.hasFDerivAt.comp θ hξd.hasFDerivAt
  have hHZTheta : ocLagrangianHessianZTheta ℓ φ f ξ z θ =
      fderiv ℝ (fun θ' ↦ ∇ (fun w ↦ ocLagrangianCore ℓ φ f (w, θ')) z) θ +
        P₀.adjoint ∘L fderiv ℝ ξ θ := by
    rw [ocLagrangianHessianZTheta_def, hZ_decomp,
      fderiv_add hc_zd hinit_zfd.differentiableAt, hinit_zfd.fderiv]
  have hinit_θg (z' : OcAugmented X U N) :
      HasGradientAt (fun θ' ↦ ⟪P₀ z', ξ θ'⟫_ℝ) ((fderiv ℝ ξ θ).adjoint (P₀ z')) θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (HasFDerivAt.inner ℝ (hasFDerivAt_const (P₀ z') θ) hξd.hasFDerivAt).congr_fderiv ?_
    ext dθ; simp [ContinuousLinearMap.adjoint_inner_left]
  have hΘ_decomp : (fun z' ↦ ∇ (fun θ' ↦ ocLagrangian ℓ φ f ξ z' θ') θ) =
      (fun z' ↦ ∇ (fun θ' ↦ ocLagrangianCore ℓ φ f (z', θ')) θ) +
        (fun z' ↦ ((fderiv ℝ ξ θ).adjoint ∘L P₀) z') := by
    funext z'
    have heq : (fun θ' ↦ ocLagrangian ℓ φ f ξ z' θ') =
        (fun θ' ↦ ocLagrangianCore ℓ φ f (z', θ')) + (fun θ' ↦ ⟪P₀ z', ξ θ'⟫_ℝ) :=
      funext fun θ' ↦ ocLagrangian_eq_core_add_init ℓ φ f ξ z' θ'
    have hd_snd := (hasFDerivAt_snd_slice
      (hcore.differentiable (by decide) (z', θ))).differentiableAt
    rw [heq, TauCeti.gradient_add hd_snd (hinit_θg z').differentiableAt, (hinit_θg z').gradient]
    rfl
  have hHThetaZ : ocLagrangianHessianThetaZ ℓ φ f ξ z θ =
      fderiv ℝ (fun z' ↦ ∇ (fun θ' ↦ ocLagrangianCore ℓ φ f (z', θ')) θ) z +
        (fderiv ℝ ξ θ).adjoint ∘L P₀ := by
    rw [ocLagrangianHessianThetaZ_def, hΘ_decomp,
      fderiv_add hc_θd ((fderiv ℝ ξ θ).adjoint ∘L P₀).differentiableAt, ContinuousLinearMap.fderiv]
  rw [hHZTheta, hHThetaZ, map_add, hc_adj, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

/-- Pointwise Differentiable Optimal Control (DOC) gradient theorem via the adjoint KKT solve. -/
theorem hasGradientAt_doc_of_implicit_derivative
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (hξ : ContDiff ℝ 1 ξ) {zStar : Θ → OcAugmented X U N} {θ : Θ}
    (hinv : (ocLagrangianHessianZZ ℓ φ f ξ (zStar θ) θ).IsInvertible)
    (hz : HasFDerivAt zStar (-(ocLagrangianHessianZZ ℓ φ f ξ (zStar θ) θ).inverse ∘L
      ocLagrangianHessianZTheta ℓ φ f ξ (zStar θ) θ) θ)
    {L : OcAugmented X U N → ℝ} (hL : DifferentiableAt ℝ L (zStar θ)) :
    (∃! δz : OcAugmented X U N, ocLagrangianHessianZZ ℓ φ f ξ (zStar θ) θ δz = -∇ L (zStar θ)) ∧
      ocLagrangianHessianZZ ℓ φ f ξ (zStar θ) θ
        (docAdjointVector ℓ φ f ξ L (zStar θ) θ) = -∇ L (zStar θ) ∧
      HasGradientAt (fun θ' ↦ L (zStar θ'))
        (ocLagrangianHessianThetaZ ℓ φ f ξ (zStar θ) θ
          (docAdjointVector ℓ φ f ξ L (zStar θ) θ)) θ := by
  set Hzz := ocLagrangianHessianZZ ℓ φ f ξ (zStar θ) θ
  set Hzθ := ocLagrangianHessianZTheta ℓ φ f ξ (zStar θ) θ
  set Hθz := ocLagrangianHessianThetaZ ℓ φ f ξ (zStar θ) θ
  set δz₀ := docAdjointVector ℓ φ f ξ L (zStar θ) θ
  have hsol_eq : Hzz δz₀ = -∇ L (zStar θ) := by
    simp [δz₀, docAdjointVector_def, Hzz, map_neg, hinv.self_apply_inverse]
  have huniq : ∀ w : OcAugmented X U N, Hzz w = -∇ L (zStar θ) → w = δz₀ := fun w hw ↦ by
    simpa [Hzz, δz₀, docAdjointVector_def, map_neg, hinv.inverse_apply_self] using
      congrArg Hzz.inverse hw
  have hHzz_adj : Hzz.adjoint = Hzz := ocLagrangianHessianZZ_adjoint hℓ hφ hf (zStar θ) θ
  have hinv_adj : (Hzz.inverse).adjoint = Hzz.inverse := by
    symm; refine ContinuousLinearMap.inverse_eq ?_ ?_
    · rw [← hHzz_adj, ← ContinuousLinearMap.adjoint_comp, hHzz_adj, hinv.inverse_comp_self,
        ContinuousLinearMap.adjoint_id]
    · rw [← hHzz_adj, ← ContinuousLinearMap.adjoint_comp, hHzz_adj, hinv.self_comp_inverse,
        ContinuousLinearMap.adjoint_id]
  have hgrad := hasGradientAt_bilevelLoss hz hL.hasGradientAt
  have hadj_calc : (-(Hzz.inverse ∘L Hzθ)).adjoint (∇ L (zStar θ)) = Hθz δz₀ := by
    rw [map_neg, ContinuousLinearMap.adjoint_comp,
      ocLagrangianHessianZTheta_adjoint hℓ hφ hf hξ (zStar θ) θ, hinv_adj]
    simp [δz₀, docAdjointVector_def, Hzz, Hθz, map_neg]
  exact ⟨⟨δz₀, hsol_eq, huniq⟩, hsol_eq, hadj_calc ▸ hgrad⟩

/-- Differentiable Optimal Control (DOC) hypergradient theorem around a solution `τ₀`. -/
theorem differentiable_optimal_control
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {θ₀ : Θ} {τ₀ : OcTraj X U N} (hsol : IsParameterizedOcSolution ℓ φ f ξ θ₀ τ₀)
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (hξ : ContDiff ℝ 1 ξ) (hinv : (ocLagrangianHessianZZ ℓ φ f ξ
      (mkOcAugmented τ₀ (optimalCostate ℓ φ f θ₀ τ₀)) θ₀).IsInvertible) :
    ∃ zStar : Θ → OcAugmented X U N,
      zStar θ₀ = mkOcAugmented τ₀ (optimalCostate ℓ φ f θ₀ τ₀) ∧ ContDiffAt ℝ 1 zStar θ₀ ∧
      ∀ᶠ θ in 𝓝 θ₀, ∇ (fun w ↦ ocLagrangian ℓ φ f ξ w θ) (zStar θ) = 0 ∧
        (ocLagrangianHessianZZ ℓ φ f ξ (zStar θ) θ).IsInvertible ∧
        ∀ (L : OcAugmented X U N → ℝ), DifferentiableAt ℝ L (zStar θ) →
          (∃! δz : OcAugmented X U N,
            ocLagrangianHessianZZ ℓ φ f ξ (zStar θ) θ δz = -∇ L (zStar θ)) ∧
          ∀ δz : OcAugmented X U N,
            ocLagrangianHessianZZ ℓ φ f ξ (zStar θ) θ δz = -∇ L (zStar θ) →
              HasGradientAt (fun θ' ↦ L (zStar θ'))
                (ocLagrangianHessianThetaZ ℓ φ f ξ (zStar θ) θ δz) θ ∧
              ∇ (fun θ' ↦ L (zStar θ')) θ = ocLagrangianHessianThetaZ ℓ φ f ξ (zStar θ) θ δz := by
  obtain ⟨zStar, hz₀, hcd, hev⟩ := implicit_derivative_parameterized_oc hsol hℓ hφ hf hξ hinv
  refine ⟨zStar, hz₀, hcd, hev.mono fun θ ⟨hkkt, hinvθ, hzθ⟩ ↦ ⟨hkkt, hinvθ, fun L hL ↦ ?_⟩⟩
  obtain ⟨huniq, hsol0, hgrad⟩ := hasGradientAt_doc_of_implicit_derivative hℓ hφ hf hξ hinvθ hzθ hL
  exact ⟨huniq, fun δz hδz ↦ huniq.unique hδz hsol0 ▸ ⟨hgrad, hgrad.gradient⟩⟩
end DocTheorems
end DifferentiableOptimalControl

end Papers.arxiv_2308_08426
