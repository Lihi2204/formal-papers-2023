module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Oshin, Hassan Almubarak, Evangelos A.
   Theodorou, "Differentiable Robust Model Predictive Control", arXiv:2308.08426v3,
   https://arxiv.org/abs/2308.08426v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08426.ImplicitOC

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Stagewise Five-Block KKT Hessian and Parameter Derivative Operators

Stagewise dynamics Jacobians, Lagrangian second-derivative blocks, five-block action formulas for
`ocLagrangianHessianZZ` and `ocLagrangianHessianZTheta`, block adjoint symmetries, and forward-pass
stagewise hypergradient accumulation for `ocLagrangianHessianThetaZ` from Section 3 and Appendices
C, D, E of Oshin, Almubarak, and Theodorou, *Differentiable Robust Model Predictive Control*
(`arXiv:2308.08426v3`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_08426.ocDynFDerivX`, `Papers.arxiv_2308_08426.ocDynFDerivU`,
  `Papers.arxiv_2308_08426.ocDynFDerivTheta`, `Papers.arxiv_2308_08426.ocInitFDerivTheta`:
  stagewise dynamics and initial-condition Jacobians.
- `Papers.arxiv_2308_08426.ocStageGradX`, `Papers.arxiv_2308_08426.ocStageGradU`,
  `Papers.arxiv_2308_08426.ocLagBlockXX`, `Papers.arxiv_2308_08426.ocLagBlockXU`,
  `Papers.arxiv_2308_08426.ocLagBlockUX`, `Papers.arxiv_2308_08426.ocLagBlockUU`,
  `Papers.arxiv_2308_08426.ocLagBlockXTheta`, `Papers.arxiv_2308_08426.ocLagBlockUTheta`,
  `Papers.arxiv_2308_08426.ocLagBlockThetaX`, `Papers.arxiv_2308_08426.ocLagBlockThetaU`,
  `Papers.arxiv_2308_08426.ocTermBlockXX`, `Papers.arxiv_2308_08426.ocTermBlockXTheta`,
  `Papers.arxiv_2308_08426.ocTermBlockThetaX`: stagewise and terminal Lagrangian blocks.
- `Papers.arxiv_2308_08426.ocAugCostate_ocLagrangianHessianZZ_zero`,
  `Papers.arxiv_2308_08426.ocAugCostate_ocLagrangianHessianZZ_succ`,
  `Papers.arxiv_2308_08426.ocAugState_ocLagrangianHessianZZ_last`,
  `Papers.arxiv_2308_08426.ocAugState_ocLagrangianHessianZZ_castSucc`,
  `Papers.arxiv_2308_08426.ocAugControl_ocLagrangianHessianZZ`,
  `Papers.arxiv_2308_08426.ocLagBlock_adjoint`,
  `Papers.arxiv_2308_08426.ocLagrangianHessianThetaZ_eq_sum`: five-block KKT identities,
  self-adjointness / cross-block adjoint symmetries, and stagewise parameter-gradient sum.

## Source correspondence

In `supplementary/{3_pdp,4_doc,5_doc_algorithm}.tex`:
-  and forward-pass parameter gradient accumulation:
  `Papers.arxiv_2308_08426.ocAugState_ocLagrangianHessianZZ_castSucc`,
  `Papers.arxiv_2308_08426.ocAugState_ocLagrangianHessianZZ_last`,
  `Papers.arxiv_2308_08426.ocAugControl_ocLagrangianHessianZZ`,
  `Papers.arxiv_2308_08426.ocAugCostate_ocLagrangianHessianZZ_zero`,
  `Papers.arxiv_2308_08426.ocAugCostate_ocLagrangianHessianZZ_succ`,
  `Papers.arxiv_2308_08426.ocLagBlock_adjoint`,
  `Papers.arxiv_2308_08426.ocLagrangianHessianThetaZ_eq_sum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_08426

open Filter Set
open scoped ContDiff Gradient InnerProductSpace NNReal Ring Topology

section PrivateSliceGradHelpers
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
end PrivateSliceGradHelpers

section PrivatePartialGradHelpers
private lemma partialGradient_fst_eq_toDual_symm {Z Θ : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {φ : Z × Θ → ℝ} {z : Z} {θ : Θ} (hφ : DifferentiableAt ℝ φ (z, θ)) :
    ∇ (fun z' ↦ φ (z', θ)) z =
      (InnerProductSpace.toDual ℝ Z).symm (fderiv ℝ φ (z, θ) ∘L .inl ℝ Z Θ) := by
  rw [gradient, (hasFDerivAt_fst_slice hφ).fderiv]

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
end PrivatePartialGradHelpers

section StagewiseBlocks

section DynBlocks
variable {X U Θ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {N : ℕ}

/-- Stage-`k` state Jacobian `f_{x_k}` along `(z, θ)`. -/
noncomputable def ocDynFDerivX (f : Fin N → X → U → Θ → X) (z : OcAugmented X U N) (θ : Θ)
    (k : Fin N) : X →L[ℝ] X :=
  fderiv ℝ (fun x ↦ f k x (ocAugControl z k) θ) (ocAugState z k.castSucc)

theorem ocDynFDerivX_def (f : Fin N → X → U → Θ → X) (z : OcAugmented X U N) (θ : Θ) (k : Fin N) :
    ocDynFDerivX f z θ k =
      fderiv ℝ (fun x ↦ f k x (ocAugControl z k) θ) (ocAugState z k.castSucc) := rfl

/-- Stage-`k` control Jacobian `f_{u_k}` along `(z, θ)`. -/
noncomputable def ocDynFDerivU [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : Fin N → X → U → Θ → X) (z : OcAugmented X U N) (θ : Θ) (k : Fin N) : U →L[ℝ] X :=
  fderiv ℝ (fun u ↦ f k (ocAugState z k.castSucc) u θ) (ocAugControl z k)

theorem ocDynFDerivU_def [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : Fin N → X → U → Θ → X) (z : OcAugmented X U N) (θ : Θ) (k : Fin N) :
    ocDynFDerivU f z θ k =
      fderiv ℝ (fun u ↦ f k (ocAugState z k.castSucc) u θ) (ocAugControl z k) := rfl

/-- Initial condition Jacobian `ξ_θ` at `θ`. -/
noncomputable def ocInitFDerivTheta [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (ξ : Θ → X) (θ : Θ) : Θ →L[ℝ] X := fderiv ℝ ξ θ

theorem ocInitFDerivTheta_def [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (ξ : Θ → X) (θ : Θ) : ocInitFDerivTheta ξ θ = fderiv ℝ ξ θ := rfl

/-- Stage-`k` parameter Jacobian `f_{θ_k}` along `(z, θ)`. -/
noncomputable def ocDynFDerivTheta [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (f : Fin N → X → U → Θ → X) (z : OcAugmented X U N) (θ : Θ) (k : Fin N) : Θ →L[ℝ] X :=
  fderiv ℝ (fun θ' ↦ f k (ocAugState z k.castSucc) (ocAugControl z k) θ') θ

theorem ocDynFDerivTheta_def [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (f : Fin N → X → U → Θ → X) (z : OcAugmented X U N) (θ : Θ) (k : Fin N) :
    ocDynFDerivTheta f z θ k =
      fderiv ℝ (fun θ' ↦ f k (ocAugState z k.castSucc) (ocAugControl z k) θ') θ := rfl
end DynBlocks

section StateLagBlocks
variable {X U Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] {N : ℕ}

/-- Stagewise state gradient term `∇_x ℓ_k(x, u, θ) + (D_x f_k(x, u, θ))† λ_{k+1}`. -/
noncomputable def ocStageGradX (ℓ : Fin N → X → U → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (k : Fin N) (x : X) (u : U) (lamNext : X) (θ : Θ) : X :=
  ∇ (fun x' ↦ ℓ k x' u θ) x + (fderiv ℝ (fun x' ↦ f k x' u θ) x).adjoint lamNext

theorem ocStageGradX_def (ℓ : Fin N → X → U → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (k : Fin N) (x : X) (u : U) (lamNext : X) (θ : Θ) :
    ocStageGradX ℓ f k x u lamNext θ =
      ∇ (fun x' ↦ ℓ k x' u θ) x + (fderiv ℝ (fun x' ↦ f k x' u θ) x).adjoint lamNext := rfl

/-- Stage-`k` Lagrangian block `L_{xx}^{(k)}` along `(z, θ)`. -/
noncomputable def ocLagBlockXX (ℓ : Fin N → X → U → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (z : OcAugmented X U N) (θ : Θ) (k : Fin N) : X →L[ℝ] X :=
  fderiv ℝ (fun x ↦ ocStageGradX ℓ f k x (ocAugControl z k) (ocAugCostate z k.succ) θ)
    (ocAugState z k.castSucc)

theorem ocLagBlockXX_def (ℓ : Fin N → X → U → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (z : OcAugmented X U N) (θ : Θ) (k : Fin N) :
    ocLagBlockXX ℓ f z θ k =
      fderiv ℝ (fun x ↦ ocStageGradX ℓ f k x (ocAugControl z k) (ocAugCostate z k.succ) θ)
        (ocAugState z k.castSucc) := rfl

/-- Stage-`k` Lagrangian block `L_{xu}^{(k)}` along `(z, θ)`. -/
noncomputable def ocLagBlockXU [NormedAddCommGroup U] [NormedSpace ℝ U]
    (ℓ : Fin N → X → U → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (z : OcAugmented X U N) (θ : Θ) (k : Fin N) : U →L[ℝ] X :=
  fderiv ℝ (fun u ↦ ocStageGradX ℓ f k (ocAugState z k.castSucc) u (ocAugCostate z k.succ) θ)
    (ocAugControl z k)

theorem ocLagBlockXU_def [NormedAddCommGroup U] [NormedSpace ℝ U]
    (ℓ : Fin N → X → U → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (z : OcAugmented X U N) (θ : Θ) (k : Fin N) :
    ocLagBlockXU ℓ f z θ k =
      fderiv ℝ (fun u ↦ ocStageGradX ℓ f k (ocAugState z k.castSucc) u (ocAugCostate z k.succ) θ)
        (ocAugControl z k) := rfl

/-- Terminal Hessian block `φ_{xx}` along `(z, θ)`. -/
noncomputable def ocTermBlockXX (φ : X → Θ → ℝ) (z : OcAugmented X U N) (θ : Θ) : X →L[ℝ] X :=
  fderiv ℝ (fun x ↦ ∇ (fun x' ↦ φ x' θ) x) (ocAugState z (Fin.last N))

theorem ocTermBlockXX_def (φ : X → Θ → ℝ) (z : OcAugmented X U N) (θ : Θ) :
    ocTermBlockXX φ z θ = fderiv ℝ (fun x ↦ ∇ (fun x' ↦ φ x' θ) x) (ocAugState z (Fin.last N)) :=
  rfl

/-- Stage-`k` mixed parameter derivative `L_{xθ}^{(k)}` along `(z, θ)`. -/
noncomputable def ocLagBlockXTheta [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (ℓ : Fin N → X → U → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (z : OcAugmented X U N) (θ : Θ) (k : Fin N) : Θ →L[ℝ] X :=
  fderiv ℝ (fun θ' ↦ ocStageGradX ℓ f k (ocAugState z k.castSucc) (ocAugControl z k)
    (ocAugCostate z k.succ) θ') θ

theorem ocLagBlockXTheta_def [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (ℓ : Fin N → X → U → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (z : OcAugmented X U N) (θ : Θ) (k : Fin N) :
    ocLagBlockXTheta ℓ f z θ k =
      fderiv ℝ (fun θ' ↦ ocStageGradX ℓ f k (ocAugState z k.castSucc) (ocAugControl z k)
        (ocAugCostate z k.succ) θ') θ := rfl

/-- Terminal mixed parameter derivative `φ_{xθ}` along `(z, θ)`. -/
noncomputable def ocTermBlockXTheta [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (φ : X → Θ → ℝ) (z : OcAugmented X U N) (θ : Θ) : Θ →L[ℝ] X :=
  fderiv ℝ (fun θ' ↦ ∇ (fun x' ↦ φ x' θ') (ocAugState z (Fin.last N))) θ

theorem ocTermBlockXTheta_def [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (φ : X → Θ → ℝ) (z : OcAugmented X U N) (θ : Θ) :
    ocTermBlockXTheta φ z θ =
      fderiv ℝ (fun θ' ↦ ∇ (fun x' ↦ φ x' θ') (ocAugState z (Fin.last N))) θ := rfl

/-- Stage-`k` adjoint parameter block `L_{θx}^{(k)} = (L_{xθ}^{(k)})†`. -/
noncomputable def ocLagBlockThetaX [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (ℓ : Fin N → X → U → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (z : OcAugmented X U N) (θ : Θ) (k : Fin N) : X →L[ℝ] Θ :=
  (ocLagBlockXTheta ℓ f z θ k).adjoint

theorem ocLagBlockThetaX_def [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (ℓ : Fin N → X → U → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (z : OcAugmented X U N) (θ : Θ) (k : Fin N) :
    ocLagBlockThetaX ℓ f z θ k = (ocLagBlockXTheta ℓ f z θ k).adjoint := rfl

/-- Terminal adjoint parameter block `φ_{θx} = (φ_{xθ})†`. -/
noncomputable def ocTermBlockThetaX [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    [CompleteSpace Θ] (φ : X → Θ → ℝ) (z : OcAugmented X U N) (θ : Θ) : X →L[ℝ] Θ :=
  (ocTermBlockXTheta φ z θ).adjoint

theorem ocTermBlockThetaX_def [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (φ : X → Θ → ℝ) (z : OcAugmented X U N) (θ : Θ) :
    ocTermBlockThetaX φ z θ = (ocTermBlockXTheta φ z θ).adjoint := rfl
end StateLagBlocks

section ControlLagBlocks
variable {X U Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] {N : ℕ}

/-- Stagewise control gradient term `∇_u ℓ_k(x, u, θ) + (D_u f_k(x, u, θ))† λ_{k+1}`. -/
noncomputable def ocStageGradU (ℓ : Fin N → X → U → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (k : Fin N) (x : X) (u : U) (lamNext : X) (θ : Θ) : U :=
  ∇ (fun u' ↦ ℓ k x u' θ) u + (fderiv ℝ (fun u' ↦ f k x u' θ) u).adjoint lamNext

theorem ocStageGradU_def (ℓ : Fin N → X → U → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (k : Fin N) (x : X) (u : U) (lamNext : X) (θ : Θ) :
    ocStageGradU ℓ f k x u lamNext θ =
      ∇ (fun u' ↦ ℓ k x u' θ) u + (fderiv ℝ (fun u' ↦ f k x u' θ) u).adjoint lamNext := rfl

/-- Stage-`k` Lagrangian block `L_{ux}^{(k)}` along `(z, θ)`. -/
noncomputable def ocLagBlockUX (ℓ : Fin N → X → U → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (z : OcAugmented X U N) (θ : Θ) (k : Fin N) : X →L[ℝ] U :=
  fderiv ℝ (fun x ↦ ocStageGradU ℓ f k x (ocAugControl z k) (ocAugCostate z k.succ) θ)
    (ocAugState z k.castSucc)

theorem ocLagBlockUX_def (ℓ : Fin N → X → U → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (z : OcAugmented X U N) (θ : Θ) (k : Fin N) :
    ocLagBlockUX ℓ f z θ k =
      fderiv ℝ (fun x ↦ ocStageGradU ℓ f k x (ocAugControl z k) (ocAugCostate z k.succ) θ)
        (ocAugState z k.castSucc) := rfl

/-- Stage-`k` Lagrangian block `L_{uu}^{(k)}` along `(z, θ)`. -/
noncomputable def ocLagBlockUU (ℓ : Fin N → X → U → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (z : OcAugmented X U N) (θ : Θ) (k : Fin N) : U →L[ℝ] U :=
  fderiv ℝ (fun u ↦ ocStageGradU ℓ f k (ocAugState z k.castSucc) u (ocAugCostate z k.succ) θ)
    (ocAugControl z k)

theorem ocLagBlockUU_def (ℓ : Fin N → X → U → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (z : OcAugmented X U N) (θ : Θ) (k : Fin N) :
    ocLagBlockUU ℓ f z θ k =
      fderiv ℝ (fun u ↦ ocStageGradU ℓ f k (ocAugState z k.castSucc) u (ocAugCostate z k.succ) θ)
        (ocAugControl z k) := rfl

/-- Stage-`k` mixed parameter derivative `L_{uθ}^{(k)}` along `(z, θ)`. -/
noncomputable def ocLagBlockUTheta [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (ℓ : Fin N → X → U → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (z : OcAugmented X U N) (θ : Θ) (k : Fin N) : Θ →L[ℝ] U :=
  fderiv ℝ (fun θ' ↦ ocStageGradU ℓ f k (ocAugState z k.castSucc) (ocAugControl z k)
    (ocAugCostate z k.succ) θ') θ

theorem ocLagBlockUTheta_def [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (ℓ : Fin N → X → U → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (z : OcAugmented X U N) (θ : Θ) (k : Fin N) :
    ocLagBlockUTheta ℓ f z θ k =
      fderiv ℝ (fun θ' ↦ ocStageGradU ℓ f k (ocAugState z k.castSucc) (ocAugControl z k)
        (ocAugCostate z k.succ) θ') θ := rfl

/-- Stage-`k` adjoint parameter block `L_{θu}^{(k)} = (L_{uθ}^{(k)})†`. -/
noncomputable def ocLagBlockThetaU [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (ℓ : Fin N → X → U → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (z : OcAugmented X U N) (θ : Θ) (k : Fin N) : U →L[ℝ] Θ :=
  (ocLagBlockUTheta ℓ f z θ k).adjoint

theorem ocLagBlockThetaU_def [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (ℓ : Fin N → X → U → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (z : OcAugmented X U N) (θ : Θ) (k : Fin N) :
    ocLagBlockThetaU ℓ f z θ k = (ocLagBlockUTheta ℓ f z θ k).adjoint := rfl
end ControlLagBlocks

section BlockEvaluations
variable {X U Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {N : ℕ}
  {ℓ : Fin N → X → U → Θ → ℝ} {φ : X → Θ → ℝ} {f : Fin N → X → U → Θ → X} {ξ : Θ → X}

private lemma fderiv_prod_domain_apply {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] {G : A × B → C} {a da : A} {b db : B}
    (hG : DifferentiableAt ℝ G (a, b)) :
    fderiv ℝ G (a, b) (da, db) =
      fderiv ℝ (fun a' ↦ G (a', b)) a da + fderiv ℝ (fun b' ↦ G (a, b')) b db := by
  rw [(hasFDerivAt_fst_slice hG).fderiv, (hasFDerivAt_snd_slice hG).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
  exact congrArg (fderiv ℝ G (a, b)) (Prod.ext (add_zero da).symm (zero_add db).symm)

omit [CompleteSpace U] in
private lemma contDiff_one_ocStageGradX
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2)) (k : Fin N) :
    ContDiff ℝ 1 (fun p : X × (U × (X × Θ)) ↦ ocStageGradX ℓ f k p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let H : X × (U × (X × Θ)) → ℝ := fun p ↦
    ℓ k p.1 p.2.1 p.2.2.2 + ⟪p.2.2.1, f k p.1 p.2.1 p.2.2.2⟫_ℝ
  have harg : ContDiff ℝ 2 (fun p : X × (U × (X × Θ)) ↦ ((p.1, p.2.1), p.2.2.2)) :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have hH : ContDiff ℝ 2 H := ((hℓ k).comp harg).add
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).inner ℝ ((hf k).comp harg))
  have heq : (fun p : X × (U × (X × Θ)) ↦ ocStageGradX ℓ f k p.1 p.2.1 p.2.2.1 p.2.2.2) =
      fun p ↦ ∇ (fun x' ↦ H (x', p.2)) p.1 := by
    funext ⟨x, u, lam, θ⟩
    have hℓ_xu : DifferentiableAt ℝ (fun p : X × U ↦ ℓ k p.1 p.2 θ) (x, u) :=
      (hasFDerivAt_fst_slice (F := fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2)
        ((hℓ k).differentiable (by decide) ((x, u), θ))).differentiableAt
    have hf_xu : DifferentiableAt ℝ (fun p : X × U ↦ f k p.1 p.2 θ) (x, u) :=
      (hasFDerivAt_fst_slice (F := fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2)
        ((hf k).differentiable (by decide) ((x, u), θ))).differentiableAt
    have hℓx : DifferentiableAt ℝ (fun x' ↦ ℓ k x' u θ) x :=
      (hasFDerivAt_fst_slice hℓ_xu).differentiableAt
    have hfx : DifferentiableAt ℝ (fun x' ↦ f k x' u θ) x :=
      (hasFDerivAt_fst_slice hf_xu).differentiableAt
    have hinx : HasGradientAt (fun x' ↦ ⟪lam, f k x' u θ⟫_ℝ)
        ((fderiv ℝ (fun x' ↦ f k x' u θ) x).adjoint lam) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (HasFDerivAt.inner ℝ (hasFDerivAt_const lam x) hfx.hasFDerivAt).congr_fderiv ?_
      ext dx; simp [ContinuousLinearMap.adjoint_inner_left]
    dsimp only [H, ocStageGradX]
    change _ = ∇ ((fun x' ↦ ℓ k x' u θ) + (fun x' ↦ ⟪lam, f k x' u θ⟫_ℝ)) x
    rw [TauCeti.gradient_add hℓx hinx.differentiableAt, hinx.gradient]
  rw [heq]; exact contDiff_one_partialGradient_fst hH

private lemma contDiff_one_ocStageGradU
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2)) (k : Fin N) :
    ContDiff ℝ 1 (fun p : U × (X × (X × Θ)) ↦ ocStageGradU ℓ f k p.2.1 p.1 p.2.2.1 p.2.2.2) := by
  let H : U × (X × (X × Θ)) → ℝ := fun p ↦
    ℓ k p.2.1 p.1 p.2.2.2 + ⟪p.2.2.1, f k p.2.1 p.1 p.2.2.2⟫_ℝ
  have harg : ContDiff ℝ 2 (fun p : U × (X × (X × Θ)) ↦ ((p.2.1, p.1), p.2.2.2)) :=
    ((contDiff_fst.comp contDiff_snd).prodMk contDiff_fst).prodMk
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have hH : ContDiff ℝ 2 H := ((hℓ k).comp harg).add
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).inner ℝ ((hf k).comp harg))
  have heq : (fun p : U × (X × (X × Θ)) ↦ ocStageGradU ℓ f k p.2.1 p.1 p.2.2.1 p.2.2.2) =
      fun p ↦ ∇ (fun u' ↦ H (u', p.2)) p.1 := by
    funext ⟨u, x, lam, θ⟩
    have hℓ_xu : DifferentiableAt ℝ (fun p : X × U ↦ ℓ k p.1 p.2 θ) (x, u) :=
      (hasFDerivAt_fst_slice (F := fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2)
        ((hℓ k).differentiable (by decide) ((x, u), θ))).differentiableAt
    have hf_xu : DifferentiableAt ℝ (fun p : X × U ↦ f k p.1 p.2 θ) (x, u) :=
      (hasFDerivAt_fst_slice (F := fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2)
        ((hf k).differentiable (by decide) ((x, u), θ))).differentiableAt
    have hℓu : DifferentiableAt ℝ (fun u' ↦ ℓ k x u' θ) u :=
      (hasFDerivAt_snd_slice hℓ_xu).differentiableAt
    have hfu : DifferentiableAt ℝ (fun u' ↦ f k x u' θ) u :=
      (hasFDerivAt_snd_slice hf_xu).differentiableAt
    have hinu : HasGradientAt (fun u' ↦ ⟪lam, f k x u' θ⟫_ℝ)
        ((fderiv ℝ (fun u' ↦ f k x u' θ) u).adjoint lam) u := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (HasFDerivAt.inner ℝ (hasFDerivAt_const lam u) hfu.hasFDerivAt).congr_fderiv ?_
      ext du; simp [ContinuousLinearMap.adjoint_inner_left]
    dsimp only [H, ocStageGradU]
    change _ = ∇ ((fun u' ↦ ℓ k x u' θ) + (fun u' ↦ ⟪lam, f k x u' θ⟫_ℝ)) u
    rw [TauCeti.gradient_add hℓu hinu.differentiableAt, hinu.gradient]
  rw [heq]; exact contDiff_one_partialGradient_fst hH

private lemma fderiv_ocLagrangianGradZ_fst
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (z : OcAugmented X U N) (θ : Θ) :
    DifferentiableAt ℝ (fun z' ↦ ocLagrangianGradZ ℓ φ f ξ z' θ) z ∧
      ocLagrangianHessianZZ ℓ φ f ξ z θ = fderiv ℝ (fun z' ↦ ocLagrangianGradZ ℓ φ f ξ z' θ) z := by
  have heq : (fun z' ↦ ∇ (fun w ↦ ocLagrangian ℓ φ f ξ w θ) z') =
      fun z' ↦ ocLagrangianGradZ ℓ φ f ξ z' θ := funext fun z' ↦
    gradient_ocLagrangian_eq
      (fun k ↦ (hasFDerivAt_fst_slice ((hℓ k).differentiable (by decide) (_, θ))).differentiableAt)
      (fun k ↦ (hasFDerivAt_fst_slice ((hf k).differentiable (by decide) (_, θ))).differentiableAt)
      (hasFDerivAt_fst_slice (hφ.differentiable (by decide) (_, θ))).differentiableAt
  have hd : DifferentiableAt ℝ (fun z' ↦ ocLagrangianGradZ ℓ φ f ξ z' θ) z := by
    have hconst : (fun z' ↦ ocLagrangianGradZ ℓ φ f ξ z' θ) =
        fun z' ↦ ocLagrangianGradZ ℓ φ f (fun _ : Θ ↦ ξ θ) z' θ :=
      funext fun z' ↦ ocAugmented_ext
        (by ext j; exact Fin.lastCases (by simp) (fun k ↦ by simp) j)
        (by ext k; simp)
        (by ext j; exact Fin.cases (by simp) (fun k ↦ by simp) j)
    rw [hconst]
    exact (hasFDerivAt_fst_slice ((contDiff_one_ocLagrangianGradZ (ξ := fun _ : Θ ↦ ξ θ)
      hℓ hφ hf contDiff_const).2.differentiable one_ne_zero (z, θ))).differentiableAt
  exact ⟨hd, by rw [ocLagrangianHessianZZ_def, heq]⟩

private lemma fderiv_ocLagrangianGradZ_snd
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (hξ : ContDiff ℝ 1 ξ) (z : OcAugmented X U N) (θ : Θ) :
    DifferentiableAt ℝ (fun θ' ↦ ocLagrangianGradZ ℓ φ f ξ z θ') θ ∧
      ocLagrangianHessianZTheta ℓ φ f ξ z θ =
        fderiv ℝ (fun θ' ↦ ocLagrangianGradZ ℓ φ f ξ z θ') θ := by
  have heq : (fun θ' ↦ ∇ (fun w ↦ ocLagrangian ℓ φ f ξ w θ') z) =
      fun θ' ↦ ocLagrangianGradZ ℓ φ f ξ z θ' := funext fun θ' ↦
    gradient_ocLagrangian_eq
      (fun k ↦ (hasFDerivAt_fst_slice ((hℓ k).differentiable (by decide) (_, θ'))).differentiableAt)
      (fun k ↦ (hasFDerivAt_fst_slice ((hf k).differentiable (by decide) (_, θ'))).differentiableAt)
      (hasFDerivAt_fst_slice (hφ.differentiable (by decide) (_, θ'))).differentiableAt
  have hd := (hasFDerivAt_snd_slice
    ((contDiff_one_ocLagrangianGradZ hℓ hφ hf hξ).2.differentiable one_ne_zero (z, θ))
    ).differentiableAt
  exact ⟨hd, by rw [ocLagrangianHessianZTheta_def, heq]⟩

/-- Initial costate row of `L_{zz} dz`: `-(dz)_{x_0}`. -/
theorem ocAugCostate_ocLagrangianHessianZZ_zero
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (z dz : OcAugmented X U N) (θ : Θ) :
    ocAugCostate (ocLagrangianHessianZZ ℓ φ f ξ z θ dz) 0 = -ocAugState dz 0 := by
  obtain ⟨hd, hH⟩ := fderiv_ocLagrangianGradZ_fst (ξ := ξ) hℓ hφ hf z θ
  let P := ocAugCostateCLM (X := X) (U := U) (0 : Fin (N + 1))
  have h1 : HasFDerivAt (fun z' ↦ P (ocLagrangianGradZ ℓ φ f ξ z' θ))
      (P ∘L ocLagrangianHessianZZ ℓ φ f ξ z θ) z := hH ▸ P.hasFDerivAt.comp z hd.hasFDerivAt
  have heqP : (fun z' ↦ P (ocLagrangianGradZ ℓ φ f ξ z' θ)) =
      fun z' ↦ ξ θ - ocAugStateCLM (X := X) (U := U) 0 z' :=
    funext fun z' ↦ by simp [P]
  rw [heqP] at h1
  have h2 : HasFDerivAt (fun z' ↦ ξ θ - ocAugStateCLM (X := X) (U := U) 0 z')
      (-ocAugStateCLM (X := X) (U := U) 0) z :=
    ((hasFDerivAt_const (ξ θ) z).fun_sub
      ((ocAugStateCLM (X := X) (U := U) 0).hasFDerivAt (x := z))).congr_fderiv (zero_sub _)
  exact DFunLike.congr_fun (h1.unique h2) dz

/-- Stage-`k.succ` costate row of `L_{zz} dz`:
`f_{x_k} dz_{x_k} + f_{u_k} dz_{u_k} - dz_{x_{k+1}}`. -/
theorem ocAugCostate_ocLagrangianHessianZZ_succ
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (z dz : OcAugmented X U N) (θ : Θ) (k : Fin N) :
    ocAugCostate (ocLagrangianHessianZZ ℓ φ f ξ z θ dz) k.succ =
      ocDynFDerivX f z θ k (ocAugState dz k.castSucc) +
        ocDynFDerivU f z θ k (ocAugControl dz k) - ocAugState dz k.succ := by
  obtain ⟨hd, hH⟩ := fderiv_ocLagrangianGradZ_fst (ξ := ξ) hℓ hφ hf z θ
  let P := ocAugCostateCLM (X := X) (U := U) k.succ
  have h1 : HasFDerivAt (fun z' ↦ P (ocLagrangianGradZ ℓ φ f ξ z' θ))
      (P ∘L ocLagrangianHessianZZ ℓ φ f ξ z θ) z := hH ▸ P.hasFDerivAt.comp z hd.hasFDerivAt
  have hfk : DifferentiableAt ℝ (fun p : X × U ↦ f k p.1 p.2 θ)
      (ocAugState z k.castSucc, ocAugControl z k) :=
    (hasFDerivAt_fst_slice (F := fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2)
      ((hf k).differentiable (by decide) ((ocAugState z k.castSucc, ocAugControl z k), θ))
      ).differentiableAt
  have hpair := ((ocAugStateCLM (X := X) (U := U) k.castSucc).hasFDerivAt (x := z)).prodMk
    ((ocAugControlCLM (X := X) (U := U) k).hasFDerivAt (x := z))
  have h2 := (HasFDerivAt.comp (g := fun p : X × U ↦ f k p.1 p.2 θ) z hfk.hasFDerivAt
    hpair).fun_sub ((ocAugStateCLM (X := X) (U := U) k.succ).hasFDerivAt (x := z))
  have heqP : (fun z' ↦ P (ocLagrangianGradZ ℓ φ f ξ z' θ)) =
      fun z' ↦ (fun p : X × U ↦ f k p.1 p.2 θ)
        (ocAugStateCLM (X := X) (U := U) k.castSucc z',
          ocAugControlCLM (X := X) (U := U) k z') -
        ocAugStateCLM (X := X) (U := U) k.succ z' :=
    funext fun z' ↦ by simp [P]
  rw [heqP] at h1
  have heval := DFunLike.congr_fun (h1.unique h2) dz
  simpa only [P, ContinuousLinearMap.comp_apply, ocAugCostateCLM_apply, sub_apply,
    ContinuousLinearMap.prod_apply, ocAugStateCLM_apply, ocAugControlCLM_apply,
    fderiv_prod_domain_apply hfk, ocDynFDerivX_def, ocDynFDerivU_def] using heval

/-- Terminal state row of `L_{zz} dz`: `φ_{xx} dz_{x_N} - dz_{λ_N}`. -/
theorem ocAugState_ocLagrangianHessianZZ_last
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (z dz : OcAugmented X U N) (θ : Θ) :
    ocAugState (ocLagrangianHessianZZ ℓ φ f ξ z θ dz) (Fin.last N) =
      ocTermBlockXX φ z θ (ocAugState dz (Fin.last N)) - ocAugCostate dz (Fin.last N) := by
  obtain ⟨hd, hH⟩ := fderiv_ocLagrangianGradZ_fst (ξ := ξ) hℓ hφ hf z θ
  let P := ocAugStateCLM (X := X) (U := U) (Fin.last N)
  have h1 : HasFDerivAt (fun z' ↦ P (ocLagrangianGradZ ℓ φ f ξ z' θ))
      (P ∘L ocLagrangianHessianZZ ℓ φ f ξ z θ) z := hH ▸ P.hasFDerivAt.comp z hd.hasFDerivAt
  have hgφ : DifferentiableAt ℝ (fun x ↦ ∇ (fun x' ↦ φ x' θ) x) (ocAugState z (Fin.last N)) :=
    (hasFDerivAt_fst_slice ((contDiff_one_partialGradient_fst hφ).differentiable one_ne_zero
      (ocAugState z (Fin.last N), θ))).differentiableAt
  have h2 := (HasFDerivAt.comp (g := fun x ↦ ∇ (fun x' ↦ φ x' θ) x) z hgφ.hasFDerivAt
    (P.hasFDerivAt (x := z))).fun_sub
      ((ocAugCostateCLM (X := X) (U := U) (Fin.last N)).hasFDerivAt (x := z))
  have heqP : (fun z' ↦ P (ocLagrangianGradZ ℓ φ f ξ z' θ)) =
      fun z' ↦ (fun x ↦ ∇ (fun x' ↦ φ x' θ) x) (P z') -
        ocAugCostateCLM (X := X) (U := U) (Fin.last N) z' :=
    funext fun z' ↦ by simp [P]
  rw [heqP] at h1
  simpa only [P, ContinuousLinearMap.comp_apply, ocAugStateCLM_apply, sub_apply,
    ocAugCostateCLM_apply, ocTermBlockXX_def] using DFunLike.congr_fun (h1.unique h2) dz

/-- Stage-`k` state row of `L_{zz} dz`:
`L_{xx}^{(k)} dz_{x_k} + L_{xu}^{(k)} dz_{u_k} + f_{x_k}† dz_{λ_{k+1}} - dz_{λ_k}`. -/
theorem ocAugState_ocLagrangianHessianZZ_castSucc
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (z dz : OcAugmented X U N) (θ : Θ) (k : Fin N) :
    ocAugState (ocLagrangianHessianZZ ℓ φ f ξ z θ dz) k.castSucc =
      ocLagBlockXX ℓ f z θ k (ocAugState dz k.castSucc) +
        ocLagBlockXU ℓ f z θ k (ocAugControl dz k) +
        (ocDynFDerivX f z θ k).adjoint (ocAugCostate dz k.succ) -
        ocAugCostate dz k.castSucc := by
  obtain ⟨hd, hH⟩ := fderiv_ocLagrangianGradZ_fst (ξ := ξ) hℓ hφ hf z θ
  let P := ocAugStateCLM (X := X) (U := U) k.castSucc
  have h1 : HasFDerivAt (fun z' ↦ P (ocLagrangianGradZ ℓ φ f ξ z' θ))
      (P ∘L ocLagrangianHessianZZ ℓ φ f ξ z θ) z := hH ▸ P.hasFDerivAt.comp z hd.hasFDerivAt
  let G : X × (U × X) → X := fun q ↦ ocStageGradX ℓ f k q.1 q.2.1 q.2.2 θ
  have hGc1 : ContDiff ℝ 1 G := (contDiff_one_ocStageGradX hℓ hf k).comp
    (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_const (c := θ)))))
  set x₀ := ocAugState z k.castSucc
  set u₀ := ocAugControl z k
  set lam₀ := ocAugCostate z k.succ
  have hGd : DifferentiableAt ℝ G (x₀, (u₀, lam₀)) := hGc1.differentiable one_ne_zero _
  have hGd_ul : DifferentiableAt ℝ (fun p : U × X ↦ G (x₀, p)) (u₀, lam₀) :=
    (hasFDerivAt_snd_slice hGd).differentiableAt
  have hG_lam : fderiv ℝ (fun lam ↦ G (x₀, (u₀, lam))) lam₀ =
      (ocDynFDerivX f z θ k).adjoint := by
    have haff : HasFDerivAt (fun lam ↦ G (x₀, (u₀, lam))) (ocDynFDerivX f z θ k).adjoint lam₀ := by
      dsimp only [G, ocStageGradX]
      exact ((hasFDerivAt_const (∇ (fun x' ↦ ℓ k x' u₀ θ) x₀) lam₀).fun_add
        ((ocDynFDerivX f z θ k).adjoint.hasFDerivAt (x := lam₀))).congr_fderiv (zero_add _)
    exact haff.fderiv
  have htriple := (P.hasFDerivAt (x := z)).prodMk
    (((ocAugControlCLM (X := X) (U := U) k).hasFDerivAt (x := z)).prodMk
      ((ocAugCostateCLM (X := X) (U := U) k.succ).hasFDerivAt (x := z)))
  have h2 := (HasFDerivAt.comp (g := G) z hGd.hasFDerivAt htriple).fun_sub
    ((ocAugCostateCLM (X := X) (U := U) k.castSucc).hasFDerivAt (x := z))
  have heqP : (fun z' ↦ P (ocLagrangianGradZ ℓ φ f ξ z' θ)) =
      fun z' ↦ G (P z', (ocAugControlCLM (X := X) (U := U) k z',
        ocAugCostateCLM (X := X) (U := U) k.succ z')) -
        ocAugCostateCLM (X := X) (U := U) k.castSucc z' :=
    funext fun z' ↦ by simp [P, G, ocStageGradX]
  rw [heqP] at h1
  have heval := DFunLike.congr_fun (h1.unique h2) dz
  simp only [P, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.prod_apply,
    ocAugStateCLM_apply, ocAugControlCLM_apply, ocAugCostateCLM_apply] at heval
  rw [heval, fderiv_prod_domain_apply hGd, fderiv_prod_domain_apply hGd_ul, hG_lam, ← add_assoc]
  rfl

/-- Stage-`k` control row of `L_{zz} dz`:
`L_{ux}^{(k)} dz_{x_k} + L_{uu}^{(k)} dz_{u_k} + f_{u_k}† dz_{λ_{k+1}}`. -/
theorem ocAugControl_ocLagrangianHessianZZ
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (z dz : OcAugmented X U N) (θ : Θ) (k : Fin N) :
    ocAugControl (ocLagrangianHessianZZ ℓ φ f ξ z θ dz) k =
      ocLagBlockUX ℓ f z θ k (ocAugState dz k.castSucc) +
        ocLagBlockUU ℓ f z θ k (ocAugControl dz k) +
        (ocDynFDerivU f z θ k).adjoint (ocAugCostate dz k.succ) := by
  obtain ⟨hd, hH⟩ := fderiv_ocLagrangianGradZ_fst (ξ := ξ) hℓ hφ hf z θ
  let P := ocAugControlCLM (X := X) (U := U) k
  have h1 : HasFDerivAt (fun z' ↦ P (ocLagrangianGradZ ℓ φ f ξ z' θ))
      (P ∘L ocLagrangianHessianZZ ℓ φ f ξ z θ) z := hH ▸ P.hasFDerivAt.comp z hd.hasFDerivAt
  let G : U × (X × X) → U := fun q ↦ ocStageGradU ℓ f k q.2.1 q.1 q.2.2 θ
  have hGc1 : ContDiff ℝ 1 G := (contDiff_one_ocStageGradU hℓ hf k).comp
    (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_const (c := θ)))))
  set x₀ := ocAugState z k.castSucc
  set u₀ := ocAugControl z k
  set lam₀ := ocAugCostate z k.succ
  have hGd : DifferentiableAt ℝ G (u₀, (x₀, lam₀)) := hGc1.differentiable one_ne_zero _
  have hGd_xl : DifferentiableAt ℝ (fun p : X × X ↦ G (u₀, p)) (x₀, lam₀) :=
    (hasFDerivAt_snd_slice hGd).differentiableAt
  have hG_lam : fderiv ℝ (fun lam ↦ G (u₀, (x₀, lam))) lam₀ =
      (ocDynFDerivU f z θ k).adjoint := by
    have haff : HasFDerivAt (fun lam ↦ G (u₀, (x₀, lam))) (ocDynFDerivU f z θ k).adjoint lam₀ := by
      dsimp only [G, ocStageGradU]
      exact ((hasFDerivAt_const (∇ (fun u' ↦ ℓ k x₀ u' θ) u₀) lam₀).fun_add
        ((ocDynFDerivU f z θ k).adjoint.hasFDerivAt (x := lam₀))).congr_fderiv (zero_add _)
    exact haff.fderiv
  have htriple := (P.hasFDerivAt (x := z)).prodMk
    (((ocAugStateCLM (X := X) (U := U) k.castSucc).hasFDerivAt (x := z)).prodMk
      ((ocAugCostateCLM (X := X) (U := U) k.succ).hasFDerivAt (x := z)))
  have h2 := HasFDerivAt.comp (g := G) z hGd.hasFDerivAt htriple
  have heqP : (fun z' ↦ P (ocLagrangianGradZ ℓ φ f ξ z' θ)) =
      fun z' ↦ G (P z', (ocAugStateCLM (X := X) (U := U) k.castSucc z',
        ocAugCostateCLM (X := X) (U := U) k.succ z')) :=
    funext fun z' ↦ by simp [P, G, ocStageGradU]
  rw [heqP] at h1
  have heval := DFunLike.congr_fun (h1.unique h2) dz
  simp only [P, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ocAugStateCLM_apply, ocAugControlCLM_apply, ocAugCostateCLM_apply] at heval
  rw [heval, fderiv_prod_domain_apply hGd, fderiv_prod_domain_apply hGd_xl, hG_lam]
  dsimp only [G, ocLagBlockUX_def, ocLagBlockUU_def, x₀, u₀, lam₀]
  abel

/-- Initial costate row of `L_{zθ} dθ`: `ξ_θ dθ`. -/
theorem ocAugCostate_ocLagrangianHessianZTheta_zero
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (hξ : ContDiff ℝ 1 ξ) (z : OcAugmented X U N) (θ dθ : Θ) :
    ocAugCostate (ocLagrangianHessianZTheta ℓ φ f ξ z θ dθ) 0 = ocInitFDerivTheta ξ θ dθ := by
  obtain ⟨hd, hH⟩ := fderiv_ocLagrangianGradZ_snd hℓ hφ hf hξ z θ
  let P := ocAugCostateCLM (X := X) (U := U) (0 : Fin (N + 1))
  have h1 : HasFDerivAt (fun θ' ↦ P (ocLagrangianGradZ ℓ φ f ξ z θ'))
      (P ∘L ocLagrangianHessianZTheta ℓ φ f ξ z θ) θ := hH ▸ P.hasFDerivAt.comp θ hd.hasFDerivAt
  have h2 : HasFDerivAt (fun θ' ↦ P (ocLagrangianGradZ ℓ φ f ξ z θ')) (fderiv ℝ ξ θ) θ := by
    simpa [P] using (hξ.differentiable one_ne_zero θ).hasFDerivAt.sub_const (ocAugState z 0)
  exact DFunLike.congr_fun (h1.unique h2) dθ

/-- Stage-`k.succ` costate row of `L_{zθ} dθ`: `f_{θ_k} dθ`. -/
theorem ocAugCostate_ocLagrangianHessianZTheta_succ
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (hξ : ContDiff ℝ 1 ξ) (z : OcAugmented X U N) (θ dθ : Θ) (k : Fin N) :
    ocAugCostate (ocLagrangianHessianZTheta ℓ φ f ξ z θ dθ) k.succ =
      ocDynFDerivTheta f z θ k dθ := by
  obtain ⟨hd, hH⟩ := fderiv_ocLagrangianGradZ_snd hℓ hφ hf hξ z θ
  let P := ocAugCostateCLM (X := X) (U := U) k.succ
  have h1 : HasFDerivAt (fun θ' ↦ P (ocLagrangianGradZ ℓ φ f ξ z θ'))
      (P ∘L ocLagrangianHessianZTheta ℓ φ f ξ z θ) θ := hH ▸ P.hasFDerivAt.comp θ hd.hasFDerivAt
  have hfθ : DifferentiableAt ℝ (fun θ' ↦ f k (ocAugState z k.castSucc) (ocAugControl z k) θ') θ :=
    (hasFDerivAt_snd_slice (F := fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2)
      ((hf k).differentiable (by decide) ((ocAugState z k.castSucc, ocAugControl z k), θ))
      ).differentiableAt
  have h2 : HasFDerivAt (fun θ' ↦ P (ocLagrangianGradZ ℓ φ f ξ z θ'))
      (ocDynFDerivTheta f z θ k) θ := by
    simpa [P, ocDynFDerivTheta] using hfθ.hasFDerivAt.sub_const (ocAugState z k.succ)
  exact DFunLike.congr_fun (h1.unique h2) dθ

/-- Terminal state row of `L_{zθ} dθ`: `φ_{xθ} dθ`. -/
theorem ocAugState_ocLagrangianHessianZTheta_last
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (hξ : ContDiff ℝ 1 ξ) (z : OcAugmented X U N) (θ dθ : Θ) :
    ocAugState (ocLagrangianHessianZTheta ℓ φ f ξ z θ dθ) (Fin.last N) =
      ocTermBlockXTheta φ z θ dθ := by
  obtain ⟨hd, hH⟩ := fderiv_ocLagrangianGradZ_snd hℓ hφ hf hξ z θ
  let P := ocAugStateCLM (X := X) (U := U) (Fin.last N)
  have h1 : HasFDerivAt (fun θ' ↦ P (ocLagrangianGradZ ℓ φ f ξ z θ'))
      (P ∘L ocLagrangianHessianZTheta ℓ φ f ξ z θ) θ := hH ▸ P.hasFDerivAt.comp θ hd.hasFDerivAt
  have hgθ : DifferentiableAt ℝ (fun θ' ↦ ∇ (fun x' ↦ φ x' θ') (ocAugState z (Fin.last N))) θ :=
    (hasFDerivAt_snd_slice ((contDiff_one_partialGradient_fst hφ).differentiable one_ne_zero
      (ocAugState z (Fin.last N), θ))).differentiableAt
  have h2 : HasFDerivAt (fun θ' ↦ P (ocLagrangianGradZ ℓ φ f ξ z θ'))
      (ocTermBlockXTheta φ z θ) θ := by
    simpa [P, ocTermBlockXTheta] using hgθ.hasFDerivAt.sub_const (ocAugCostate z (Fin.last N))
  exact DFunLike.congr_fun (h1.unique h2) dθ

/-- Stage-`k` state row of `L_{zθ} dθ`: `L_{xθ}^{(k)} dθ`. -/
theorem ocAugState_ocLagrangianHessianZTheta_castSucc
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (hξ : ContDiff ℝ 1 ξ) (z : OcAugmented X U N) (θ dθ : Θ) (k : Fin N) :
    ocAugState (ocLagrangianHessianZTheta ℓ φ f ξ z θ dθ) k.castSucc =
      ocLagBlockXTheta ℓ f z θ k dθ := by
  obtain ⟨hd, hH⟩ := fderiv_ocLagrangianGradZ_snd hℓ hφ hf hξ z θ
  let P := ocAugStateCLM (X := X) (U := U) k.castSucc
  have h1 : HasFDerivAt (fun θ' ↦ P (ocLagrangianGradZ ℓ φ f ξ z θ'))
      (P ∘L ocLagrangianHessianZTheta ℓ φ f ξ z θ) θ := hH ▸ P.hasFDerivAt.comp θ hd.hasFDerivAt
  have hgθ : DifferentiableAt ℝ
      (fun θ' ↦ ocStageGradX ℓ f k (ocAugState z k.castSucc) (ocAugControl z k)
        (ocAugCostate z k.succ) θ') θ :=
    (hasFDerivAt_snd_slice
      (F := fun p : (X × (U × X)) × Θ ↦ ocStageGradX ℓ f k p.1.1 p.1.2.1 p.1.2.2 p.2)
      (((contDiff_one_ocStageGradX hℓ hf k).comp
        ((contDiff_fst.comp contDiff_fst).prodMk
          (((contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).prodMk
            (((contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd)))
        ).differentiable one_ne_zero
          ((ocAugState z k.castSucc, (ocAugControl z k, ocAugCostate z k.succ)), θ))
      ).differentiableAt
  have h2 : HasFDerivAt (fun θ' ↦ P (ocLagrangianGradZ ℓ φ f ξ z θ'))
      (ocLagBlockXTheta ℓ f z θ k) θ := by
    simpa [P, ocStageGradX, ocLagBlockXTheta] using
      hgθ.hasFDerivAt.sub_const (ocAugCostate z k.castSucc)
  exact DFunLike.congr_fun (h1.unique h2) dθ

/-- Stage-`k` control row of `L_{zθ} dθ`: `L_{uθ}^{(k)} dθ`. -/
theorem ocAugControl_ocLagrangianHessianZTheta
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (hξ : ContDiff ℝ 1 ξ) (z : OcAugmented X U N) (θ dθ : Θ) (k : Fin N) :
    ocAugControl (ocLagrangianHessianZTheta ℓ φ f ξ z θ dθ) k =
      ocLagBlockUTheta ℓ f z θ k dθ := by
  obtain ⟨hd, hH⟩ := fderiv_ocLagrangianGradZ_snd hℓ hφ hf hξ z θ
  let P := ocAugControlCLM (X := X) (U := U) k
  have h1 : HasFDerivAt (fun θ' ↦ P (ocLagrangianGradZ ℓ φ f ξ z θ'))
      (P ∘L ocLagrangianHessianZTheta ℓ φ f ξ z θ) θ := hH ▸ P.hasFDerivAt.comp θ hd.hasFDerivAt
  have hgθ : DifferentiableAt ℝ
      (fun θ' ↦ ocStageGradU ℓ f k (ocAugState z k.castSucc) (ocAugControl z k)
        (ocAugCostate z k.succ) θ') θ :=
    (hasFDerivAt_snd_slice
      (F := fun p : (U × (X × X)) × Θ ↦ ocStageGradU ℓ f k p.1.2.1 p.1.1 p.1.2.2 p.2)
      (((contDiff_one_ocStageGradU hℓ hf k).comp
        ((contDiff_fst.comp contDiff_fst).prodMk
          (((contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).prodMk
            (((contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd)))
        ).differentiable one_ne_zero
          ((ocAugControl z k, (ocAugState z k.castSucc, ocAugCostate z k.succ)), θ))
      ).differentiableAt
  have h2 : HasFDerivAt (fun θ' ↦ P (ocLagrangianGradZ ℓ φ f ξ z θ'))
      (ocLagBlockUTheta ℓ f z θ k) θ := by
    simpa [P, ocStageGradU, ocLagBlockUTheta] using hgθ.hasFDerivAt
  exact DFunLike.congr_fun (h1.unique h2) dθ

/-- Stagewise block symmetries of `ocLagBlockXX`, `ocLagBlockUU`, `ocTermBlockXX`, and
`ocLagBlockUX` / `ocLagBlockXU` deduced from `ocLagrangianHessianZZ_adjoint`. -/
theorem ocLagBlock_adjoint
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (z : OcAugmented X U N) (θ : Θ) :
    (ocTermBlockXX φ z θ).adjoint = ocTermBlockXX φ z θ ∧
      (∀ k : Fin N, (ocLagBlockXX ℓ f z θ k).adjoint = ocLagBlockXX ℓ f z θ k) ∧
      (∀ k : Fin N, (ocLagBlockUU ℓ f z θ k).adjoint = ocLagBlockUU ℓ f z θ k) ∧
      (∀ k : Fin N, (ocLagBlockUX ℓ f z θ k).adjoint = ocLagBlockXU ℓ f z θ k) := by
  classical
  let ξ₀ : Θ → X := fun _ ↦ 0
  have hadj := ocLagrangianHessianZZ_adjoint (ξ := ξ₀) hℓ hφ hf z θ
  have hsymm (v w : OcAugmented X U N) :
      ⟪ocLagrangianHessianZZ ℓ φ f ξ₀ z θ v, w⟫_ℝ =
        ⟪v, ocLagrangianHessianZZ ℓ φ f ξ₀ z θ w⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
  let eX (i : Fin (N + 1)) (x : X) : OcAugmented X U N :=
    mkOcAugmented (mkOcTraj (WithLp.toLp 2 fun j ↦ if j = i then x else 0) 0) 0
  let eU (k : Fin N) (u : U) : OcAugmented X U N :=
    mkOcAugmented (mkOcTraj 0 (WithLp.toLp 2 fun j ↦ if j = k then u else 0)) 0
  have hinnerX (z' : OcAugmented X U N) (i : Fin (N + 1)) (x : X) :
      ⟪z', eX i x⟫_ℝ = ⟪ocAugState z' i, x⟫_ℝ := by
    rw [ocAugmented_inner_eq]
    have h1 : (∑ j : Fin (N + 1), ⟪ocAugState z' j, ocAugState (eX i x) j⟫_ℝ) =
        ⟪ocAugState z' i, x⟫_ℝ := by
      rw [Fintype.sum_eq_single i (fun j hj ↦ by simp [eX, hj])]; simp [eX]
    have h2 : (∑ j : Fin N, ⟪ocAugControl z' j, ocAugControl (eX i x) j⟫_ℝ) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [eX]
    have h3 : (∑ j : Fin (N + 1), ⟪ocAugCostate z' j, ocAugCostate (eX i x) j⟫_ℝ) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [eX]
    rw [h1, h2, h3, add_zero, add_zero]
  have hinnerU (z' : OcAugmented X U N) (k : Fin N) (u : U) :
      ⟪z', eU k u⟫_ℝ = ⟪ocAugControl z' k, u⟫_ℝ := by
    rw [ocAugmented_inner_eq]
    have h1 : (∑ j : Fin (N + 1), ⟪ocAugState z' j, ocAugState (eU k u) j⟫_ℝ) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [eU]
    have h2 : (∑ j : Fin N, ⟪ocAugControl z' j, ocAugControl (eU k u) j⟫_ℝ) =
        ⟪ocAugControl z' k, u⟫_ℝ := by
      rw [Fintype.sum_eq_single k (fun j hj ↦ by simp [eU, hj])]; simp [eU]
    have h3 : (∑ j : Fin (N + 1), ⟪ocAugCostate z' j, ocAugCostate (eU k u) j⟫_ℝ) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [eU]
    rw [h1, h2, h3, zero_add, add_zero]
  have hinnerX' (i : Fin (N + 1)) (x : X) (z' : OcAugmented X U N) :
      ⟪eX i x, z'⟫_ℝ = ⟪x, ocAugState z' i⟫_ℝ := by
    rw [real_inner_comm, hinnerX, real_inner_comm]
  have hinnerU' (k : Fin N) (u : U) (z' : OcAugmented X U N) :
      ⟪eU k u, z'⟫_ℝ = ⟪u, ocAugControl z' k⟫_ℝ := by
    rw [real_inner_comm, hinnerU, real_inner_comm]
  refine ⟨?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro x y
    have h := hsymm (eX (Fin.last N) x) (eX (Fin.last N) y)
    rw [hinnerX, hinnerX'] at h
    simpa [eX, ocAugState_ocLagrangianHessianZZ_last hℓ hφ hf] using h
  · rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro x y
    have h := hsymm (eX k.castSucc x) (eX k.castSucc y)
    rw [hinnerX, hinnerX'] at h
    simpa [eX, ocAugState_ocLagrangianHessianZZ_castSucc hℓ hφ hf] using h
  · rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro u v
    have h := hsymm (eU k u) (eU k v)
    rw [hinnerU, hinnerU'] at h
    simpa [eU, ocAugControl_ocLagrangianHessianZZ hℓ hφ hf] using h
  · rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro u x
    have h := hsymm (eU k u) (eX k.castSucc x)
    rw [hinnerX, hinnerU'] at h
    simpa [eX, eU, ocAugState_ocLagrangianHessianZZ_castSucc hℓ hφ hf,
      ocAugControl_ocLagrangianHessianZZ hℓ hφ hf] using h
end BlockEvaluations

/-- Stagewise sum formula for `ocLagrangianHessianThetaZ ℓ φ f ξ z θ δz` used in the forward-pass
hypergradient accumulation of Differentiable Optimal Control. -/
theorem ocLagrangianHessianThetaZ_eq_sum {X U Θ : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {N : ℕ}
    {ℓ : Fin N → X → U → Θ → ℝ} {φ : X → Θ → ℝ} {f : Fin N → X → U → Θ → X} {ξ : Θ → X}
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (hξ : ContDiff ℝ 1 ξ) (z δz : OcAugmented X U N) (θ : Θ) :
    ocLagrangianHessianThetaZ ℓ φ f ξ z θ δz =
      (ocInitFDerivTheta ξ θ).adjoint (ocAugCostate δz 0) +
        (∑ k : Fin N, (ocLagBlockThetaX ℓ f z θ k (ocAugState δz k.castSucc) +
          ocLagBlockThetaU ℓ f z θ k (ocAugControl δz k) +
          (ocDynFDerivTheta f z θ k).adjoint (ocAugCostate δz k.succ))) +
        ocTermBlockThetaX φ z θ (ocAugState δz (Fin.last N)) := by
  refine ext_inner_right ℝ fun dθ ↦ ?_
  rw [← ocLagrangianHessianZTheta_adjoint hℓ hφ hf hξ z θ, ContinuousLinearMap.adjoint_inner_left,
    ocAugmented_inner_eq,
    Fin.sum_univ_castSucc (n := N)
      (f := fun i ↦ ⟪ocAugState δz i, ocAugState (ocLagrangianHessianZTheta ℓ φ f ξ z θ dθ) i⟫_ℝ),
    Fin.sum_univ_succ (n := N)
      (f := fun i ↦
        ⟪ocAugCostate δz i, ocAugCostate (ocLagrangianHessianZTheta ℓ φ f ξ z θ dθ) i⟫_ℝ)]
  simp only [ocAugState_ocLagrangianHessianZTheta_castSucc hℓ hφ hf hξ,
    ocAugState_ocLagrangianHessianZTheta_last hℓ hφ hf hξ,
    ocAugControl_ocLagrangianHessianZTheta hℓ hφ hf hξ,
    ocAugCostate_ocLagrangianHessianZTheta_zero hℓ hφ hf hξ,
    ocAugCostate_ocLagrangianHessianZTheta_succ hℓ hφ hf hξ,
    ocLagBlockThetaX_def, ocLagBlockThetaU_def, ocTermBlockThetaX_def,
    inner_add_left, sum_inner, ContinuousLinearMap.adjoint_inner_left, Finset.sum_add_distrib]
  ring

end StagewiseBlocks

end Papers.arxiv_2308_08426
