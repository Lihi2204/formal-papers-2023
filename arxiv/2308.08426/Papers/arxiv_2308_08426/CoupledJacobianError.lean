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

public import Papers.arxiv_2308_08426.JacobianError

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Coupled Optimal-Control Riccati Sensitivities and Jacobian Error Bounds

Coupled backward Riccati recursions, stagewise Hessian/parameter blocks, coupled forward
sensitivities, full-KKT invertibility via `ocCoupledQuu`, equivalence with `ocJacobianEstimate`,
full-horizon error bounds, and a smooth counterexample to stagewise causality under standard Lean
axioms.

## Main declarations

- `ocBackwardVxx`, `ocBackwardVxθ`, `ocCoupledQuu`, `ocCoupledQux`, `ocCoupledQuθ`,
  `ocCoupledQxθ`, `ocCoupledQxu`, `ocCoupledQxx`, `ocBackwardVxx_last`, `ocBackwardVxθ_last`,
  `ocBackwardVxx_castSucc`, `ocBackwardVxθ_castSucc`: coupled backward Riccati blocks.
- `ocCoupledJacState`, `ocCoupledJacControl`, `ocCoupledJacState_zero`,
  `ocCoupledJacState_succ`, `ocCoupledJacControl_eq`: coupled forward sensitivity recursion.
- `isInvertible_ocLagrangianHessianZZ_of_ocCoupledQuu`, `ocCoupledJac_eq_ocJacobianEstimate`,
  `coupled_oc_jacobian_error_bound`, `counterexample_jac_error_causal_bound`: KKT invertibility,
  Riccati-to-implicit equivalence, full-horizon bounds, and non-causality witness.

## Source correspondence

, ,  in
`sections/3_doc.tex` and `supplementary/jac_error.tex` of `arXiv:2308.08426v3`.

## Formalization Notes

`JacobianError.lean` (`jacobian_estimate_error_stagewise`) gives stagewise causal bounds for fixed
stagewise operator maps. In the full coupled optimal-control system, `ocBackwardVxx` and
`ocBackwardVxθ` propagate future perturbations backward to stage `0`
(`counterexample_jac_error_causal_bound`), so `coupled_oc_jacobian_error_bound` establishes
full-horizon Lipschitz bounds in `‖zHat - zStar‖` and the full-trajectory component sum.
-/

@[expose] public section
namespace Papers.arxiv_2308_08426
open scoped Gradient InnerProductSpace NNReal

section CoupledOcSensitivity
variable {X U Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {N : ℕ}
  (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ) (f : Fin N → X → U → Θ → X)
  (ξ : Θ → X) (z : OcAugmented X U N) (θ : Θ)

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- Coupled backward value Hessian `V_{xx}^{(j)}` from the terminal Hessian `φ_{xx}`. -/
noncomputable def ocBackwardVxx (j : Fin (N + 1)) : X →L[ℝ] X :=
  Fin.induction (ocTermBlockXX φ z θ) (fun r Vnext ↦ let k := r.rev
    let fxk := ocDynFDerivX f z θ k; let fuk := ocDynFDerivU f z θ k
    let Qxx := ocLagBlockXX ℓ f z θ k + fxk.adjoint ∘L Vnext ∘L fxk
    let Qxu := ocLagBlockXU ℓ f z θ k + fxk.adjoint ∘L Vnext ∘L fuk
    let Qux := ocLagBlockUX ℓ f z θ k + fuk.adjoint ∘L Vnext ∘L fxk
    let Quu := ocLagBlockUU ℓ f z θ k + fuk.adjoint ∘L Vnext ∘L fuk
    Qxx - Qxu ∘L Quu.inverse ∘L Qux) j.rev
omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- Coupled stage-`k` control Hessian `L_{uu}^{(k)} + f_{u_k}† V_{xx}^{(k+1)} f_{u_k}`. -/
noncomputable def ocCoupledQuu (k : Fin N) : U →L[ℝ] U := ocLagBlockUU ℓ f z θ k +
  (ocDynFDerivU f z θ k).adjoint ∘L ocBackwardVxx ℓ φ f z θ k.succ ∘L ocDynFDerivU f z θ k
omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- Coupled stage-`k` mixed Hessian `L_{ux}^{(k)} + f_{u_k}† V_{xx}^{(k+1)} f_{x_k}`. -/
noncomputable def ocCoupledQux (k : Fin N) : X →L[ℝ] U := ocLagBlockUX ℓ f z θ k +
  (ocDynFDerivU f z θ k).adjoint ∘L ocBackwardVxx ℓ φ f z θ k.succ ∘L ocDynFDerivX f z θ k
omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- Coupled stage-`k` mixed Hessian `L_{xu}^{(k)} + f_{x_k}† V_{xx}^{(k+1)} f_{u_k}`. -/
noncomputable def ocCoupledQxu (k : Fin N) : U →L[ℝ] X := ocLagBlockXU ℓ f z θ k +
  (ocDynFDerivX f z θ k).adjoint ∘L ocBackwardVxx ℓ φ f z θ k.succ ∘L ocDynFDerivU f z θ k
omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- Coupled stage-`k` state Hessian `L_{xx}^{(k)} + f_{x_k}† V_{xx}^{(k+1)} f_{x_k}`. -/
noncomputable def ocCoupledQxx (k : Fin N) : X →L[ℝ] X := ocLagBlockXX ℓ f z θ k +
  (ocDynFDerivX f z θ k).adjoint ∘L ocBackwardVxx ℓ φ f z θ k.succ ∘L ocDynFDerivX f z θ k
omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
@[simp, grind =] lemma ocBackwardVxx_last :
    ocBackwardVxx ℓ φ f z θ (Fin.last N) = ocTermBlockXX φ z θ :=
  by dsimp only [ocBackwardVxx]; rw [Fin.rev_last]; rfl
omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- Backward Riccati step for `ocBackwardVxx` at `k.castSucc`. -/
lemma ocBackwardVxx_castSucc (k : Fin N) : ocBackwardVxx ℓ φ f z θ k.castSucc =
    ocCoupledQxx ℓ φ f z θ k - ocCoupledQxu ℓ φ f z θ k ∘L
      (ocCoupledQuu ℓ φ f z θ k).inverse ∘L ocCoupledQux ℓ φ f z θ k := by
  dsimp only [ocBackwardVxx, ocCoupledQxx, ocCoupledQxu, ocCoupledQuu, ocCoupledQux]
  rw [Fin.rev_castSucc, Fin.induction_succ, Fin.rev_rev, ← Fin.rev_succ]

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
private noncomputable def ocRiccatiVxCLM : Fin (N + 1) → OcAugmented X U N →L[ℝ] X := fun j ↦
  Fin.induction (ocAugStateCLM (U := U) (Fin.last N)) (fun r prev ↦ let k := r.rev
    let vt := prev + ocBackwardVxx ℓ φ f z θ k.succ ∘L ocAugCostateCLM (U := U) k.succ
    ocAugStateCLM (U := U) k.castSucc + (ocDynFDerivX f z θ k).adjoint ∘L vt -
      ocCoupledQxu ℓ φ f z θ k ∘L (ocCoupledQuu ℓ φ f z θ k).inverse ∘L
        (ocAugControlCLM (X := X) k + (ocDynFDerivU f z θ k).adjoint ∘L vt)) j.rev
omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
private lemma ocRiccatiVxCLM_last :
    ocRiccatiVxCLM ℓ φ f z θ (Fin.last N) = ocAugStateCLM (U := U) (Fin.last N) :=
  by dsimp only [ocRiccatiVxCLM]; rw [Fin.rev_last]; rfl
omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
private lemma ocRiccatiVxCLM_castSucc (k : Fin N) : ocRiccatiVxCLM ℓ φ f z θ k.castSucc =
    let vt := ocRiccatiVxCLM ℓ φ f z θ k.succ +
      ocBackwardVxx ℓ φ f z θ k.succ ∘L ocAugCostateCLM (U := U) k.succ;
    ocAugStateCLM (U := U) k.castSucc + (ocDynFDerivX f z θ k).adjoint ∘L vt -
      ocCoupledQxu ℓ φ f z θ k ∘L (ocCoupledQuu ℓ φ f z θ k).inverse ∘L
        (ocAugControlCLM (X := X) k + (ocDynFDerivU f z θ k).adjoint ∘L vt) :=
  by dsimp only [ocRiccatiVxCLM]; rw [Fin.rev_castSucc, Fin.induction_succ, Fin.rev_rev,
    ← Fin.rev_succ]
omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
private noncomputable def ocRiccatiDuFeedCLM (k : Fin N) : OcAugmented X U N →L[ℝ] U :=
  (ocCoupledQuu ℓ φ f z θ k).inverse ∘L (ocAugControlCLM (X := X) k + (ocDynFDerivU f z θ k).adjoint
    ∘L (ocRiccatiVxCLM ℓ φ f z θ k.succ +
      ocBackwardVxx ℓ φ f z θ k.succ ∘L ocAugCostateCLM (U := U) k.succ))
omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
private noncomputable def ocRiccatiDxCLM : Fin (N + 1) → OcAugmented X U N →L[ℝ] X :=
  Fin.induction (-ocAugCostateCLM (U := U) 0) fun k prev ↦ ocDynFDerivX f z θ k ∘L prev +
    ocDynFDerivU f z θ k ∘L (ocRiccatiDuFeedCLM ℓ φ f z θ k -
      (ocCoupledQuu ℓ φ f z θ k).inverse ∘L ocCoupledQux ℓ φ f z θ k ∘L prev) -
    ocAugCostateCLM (U := U) k.succ
omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
private noncomputable def ocRiccatiDuCLM (k : Fin N) : OcAugmented X U N →L[ℝ] U :=
  ocRiccatiDuFeedCLM ℓ φ f z θ k - (ocCoupledQuu ℓ φ f z θ k).inverse ∘L
    ocCoupledQux ℓ φ f z θ k ∘L ocRiccatiDxCLM ℓ φ f z θ k.castSucc
omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
private lemma ocRiccatiDxCLM_succ (k : Fin N) (w : OcAugmented X U N) :
    ocRiccatiDxCLM ℓ φ f z θ k.succ w = ocDynFDerivX f z θ k
      (ocRiccatiDxCLM ℓ φ f z θ k.castSucc w) +
      ocDynFDerivU f z θ k (ocRiccatiDuCLM ℓ φ f z θ k w) - ocAugCostate w k.succ :=
  by dsimp only [ocRiccatiDxCLM, ocRiccatiDuCLM]; rw [Fin.induction_succ]; rfl
omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
private noncomputable def ocRiccatiDlamCLM (j : Fin (N + 1)) : OcAugmented X U N →L[ℝ] X :=
  ocBackwardVxx ℓ φ f z θ j ∘L ocRiccatiDxCLM ℓ φ f z θ j - ocRiccatiVxCLM ℓ φ f z θ j
omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
private noncomputable def ocCoupledInvCLM : OcAugmented X U N →L[ℝ] OcAugmented X U N :=
  let eS := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (N + 1) ↦ X).symm.toContinuousLinearMap
  let eC := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N ↦ U).symm.toContinuousLinearMap
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
      (eS ∘L ContinuousLinearMap.pi (ocRiccatiDxCLM ℓ φ f z θ)).prod
        (eC ∘L ContinuousLinearMap.pi (ocRiccatiDuCLM ℓ φ f z θ))).prod
    (eS ∘L ContinuousLinearMap.pi (ocRiccatiDlamCLM ℓ φ f z θ))
omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
private lemma ocAugState_ocCoupledInvCLM (w : OcAugmented X U N) (j : Fin (N + 1)) :
    ocAugState (ocCoupledInvCLM ℓ φ f z θ w) j = ocRiccatiDxCLM ℓ φ f z θ j w := by
  simp [ocCoupledInvCLM, ocAugState_def, ocTrajState_def, ocAugTraj_def]
omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
private lemma ocAugControl_ocCoupledInvCLM (w : OcAugmented X U N) (k : Fin N) :
    ocAugControl (ocCoupledInvCLM ℓ φ f z θ w) k = ocRiccatiDuCLM ℓ φ f z θ k w := by
  simp [ocCoupledInvCLM, ocAugControl_def, ocTrajControl_def, ocAugTraj_def]
omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
private lemma ocAugCostate_ocCoupledInvCLM (w : OcAugmented X U N) (j : Fin (N + 1)) :
    ocAugCostate (ocCoupledInvCLM ℓ φ f z θ w) j = ocRiccatiDlamCLM ℓ φ f z θ j w := by
  simp [ocCoupledInvCLM, ocAugCostate_def]

/-- Coupled backward mixed value sensitivity `V_{xθ}^{(j)}` from `φ_{xθ}`. -/
noncomputable def ocBackwardVxθ (j : Fin (N + 1)) : Θ →L[ℝ] X :=
  Fin.induction (ocTermBlockXTheta φ z θ) (fun r Vnext ↦ let k := r.rev
    let fxk := ocDynFDerivX f z θ k; let fuk := ocDynFDerivU f z θ k
    let Vxx := ocBackwardVxx ℓ φ f z θ k.succ
    let Qxu := ocLagBlockXU ℓ f z θ k + fxk.adjoint ∘L Vxx ∘L fuk
    let Quu := ocLagBlockUU ℓ f z θ k + fuk.adjoint ∘L Vxx ∘L fuk
    let Qxθ := ocLagBlockXTheta ℓ f z θ k + fxk.adjoint ∘L Vnext +
      fxk.adjoint ∘L Vxx ∘L ocDynFDerivTheta f z θ k
    let Quθ := ocLagBlockUTheta ℓ f z θ k + fuk.adjoint ∘L Vnext +
      fuk.adjoint ∘L Vxx ∘L ocDynFDerivTheta f z θ k
    Qxθ - Qxu ∘L Quu.inverse ∘L Quθ) j.rev
/-- Coupled stage-`k` parameter sensitivity `Q_{uθ}^{(k)}`. -/
noncomputable def ocCoupledQuθ (k : Fin N) : Θ →L[ℝ] U :=
  ocLagBlockUTheta ℓ f z θ k + (ocDynFDerivU f z θ k).adjoint ∘L ocBackwardVxθ ℓ φ f z θ k.succ +
    (ocDynFDerivU f z θ k).adjoint ∘L ocBackwardVxx ℓ φ f z θ k.succ ∘L ocDynFDerivTheta f z θ k
/-- Coupled stage-`k` state-parameter sensitivity `Q_{xθ}^{(k)}`. -/
noncomputable def ocCoupledQxθ (k : Fin N) : Θ →L[ℝ] X :=
  ocLagBlockXTheta ℓ f z θ k + (ocDynFDerivX f z θ k).adjoint ∘L ocBackwardVxθ ℓ φ f z θ k.succ +
    (ocDynFDerivX f z θ k).adjoint ∘L ocBackwardVxx ℓ φ f z θ k.succ ∘L ocDynFDerivTheta f z θ k
@[simp, grind =] lemma ocBackwardVxθ_last :
    ocBackwardVxθ ℓ φ f z θ (Fin.last N) = ocTermBlockXTheta φ z θ :=
  by dsimp only [ocBackwardVxθ]; rw [Fin.rev_last]; rfl
/-- Backward Riccati step for `ocBackwardVxθ` at `k.castSucc`. -/
lemma ocBackwardVxθ_castSucc (k : Fin N) : ocBackwardVxθ ℓ φ f z θ k.castSucc =
    ocCoupledQxθ ℓ φ f z θ k - ocCoupledQxu ℓ φ f z θ k ∘L
      (ocCoupledQuu ℓ φ f z θ k).inverse ∘L ocCoupledQuθ ℓ φ f z θ k := by
  dsimp only [ocBackwardVxθ, ocCoupledQxθ, ocCoupledQxu, ocCoupledQuu, ocCoupledQuθ]
  rw [Fin.rev_castSucc, Fin.induction_succ, Fin.rev_rev, ← Fin.rev_succ]
/-- Coupled forward state sensitivity `∂x_j` along `(z, θ)`. -/
noncomputable def ocCoupledJacState (j : Fin (N + 1)) : Θ →L[ℝ] X :=
  Fin.induction (ocInitFDerivTheta ξ θ) (fun k dx ↦
    let du := -(ocCoupledQuu ℓ φ f z θ k).inverse ∘L ocCoupledQuθ ℓ φ f z θ k -
      (ocCoupledQuu ℓ φ f z θ k).inverse ∘L ocCoupledQux ℓ φ f z θ k ∘L dx
    ocDynFDerivX f z θ k ∘L dx + ocDynFDerivU f z θ k ∘L du + ocDynFDerivTheta f z θ k) j
/-- Coupled forward control sensitivity `∂u_k` along `(z, θ)`. -/
noncomputable def ocCoupledJacControl (k : Fin N) : Θ →L[ℝ] U :=
  -(ocCoupledQuu ℓ φ f z θ k).inverse ∘L ocCoupledQuθ ℓ φ f z θ k -
    (ocCoupledQuu ℓ φ f z θ k).inverse ∘L ocCoupledQux ℓ φ f z θ k ∘L
      ocCoupledJacState ℓ φ f ξ z θ k.castSucc
@[simp, grind =] lemma ocCoupledJacState_zero :
    ocCoupledJacState ℓ φ f ξ z θ 0 = ocInitFDerivTheta ξ θ := rfl
@[simp, grind =] lemma ocCoupledJacState_succ (k : Fin N) :
    ocCoupledJacState ℓ φ f ξ z θ k.succ =
      ocDynFDerivX f z θ k ∘L ocCoupledJacState ℓ φ f ξ z θ k.castSucc +
        ocDynFDerivU f z θ k ∘L ocCoupledJacControl ℓ φ f ξ z θ k + ocDynFDerivTheta f z θ k := by
  dsimp only [ocCoupledJacState, ocCoupledJacControl]; rw [Fin.induction_succ]
/-- Definitional expansion of `ocCoupledJacControl`. -/
lemma ocCoupledJacControl_eq (k : Fin N) : ocCoupledJacControl ℓ φ f ξ z θ k =
    -(ocCoupledQuu ℓ φ f z θ k).inverse ∘L ocCoupledQuθ ℓ φ f z θ k -
      (ocCoupledQuu ℓ φ f z θ k).inverse ∘L ocCoupledQux ℓ φ f z θ k ∘L
        ocCoupledJacState ℓ φ f ξ z θ k.castSucc := rfl

private lemma ocCoupledInvCLM_spec
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (hQuu : ∀ k : Fin N, (ocCoupledQuu ℓ φ f z θ k).IsInvertible) :
    (∀ w, ocLagrangianHessianZZ ℓ φ f ξ z θ (ocCoupledInvCLM ℓ φ f z θ w) = w) ∧
    (∀ dz, ocCoupledInvCLM ℓ φ f z θ (ocLagrangianHessianZZ ℓ φ f ξ z θ dz) = dz) := by
  have hLG (w : OcAugmented X U N) :
      ocLagrangianHessianZZ ℓ φ f ξ z θ (ocCoupledInvCLM ℓ φ f z θ w) = w := by
    refine ocAugmented_ext (PiLp.ext <| Fin.lastCases
      (by rw [ocAugState_ocLagrangianHessianZZ_last hℓ hφ hf, ocAugState_ocCoupledInvCLM,
            ocAugCostate_ocCoupledInvCLM]; simp [ocRiccatiDlamCLM, ocRiccatiVxCLM_last,
            ocBackwardVxx_last])
      (fun k ↦ by rw [ocAugState_ocLagrangianHessianZZ_castSucc hℓ hφ hf,
          ocAugState_ocCoupledInvCLM, ocAugControl_ocCoupledInvCLM, ocAugCostate_ocCoupledInvCLM,
          ocAugCostate_ocCoupledInvCLM]; simp only [ocRiccatiDlamCLM, ocRiccatiVxCLM_castSucc,
          ocBackwardVxx_castSucc, ocCoupledQxx, ocCoupledQxu, ocCoupledQux, sub_apply, add_apply,
          ContinuousLinearMap.comp_apply, ocAugControlCLM_apply, ocAugCostateCLM_apply, map_add,
          map_sub, ocRiccatiDxCLM_succ, ocRiccatiDuCLM, ocRiccatiDuFeedCLM]; abel))
      (PiLp.ext fun k ↦ by
        rw [ocAugControl_ocLagrangianHessianZZ hℓ hφ hf, ocAugState_ocCoupledInvCLM,
          ocAugControl_ocCoupledInvCLM, ocAugCostate_ocCoupledInvCLM]
        set vt := ocRiccatiVxCLM ℓ φ f z θ k.succ w +
          ocBackwardVxx ℓ φ f z θ k.succ (ocAugCostate w k.succ)
        rw [show ocLagBlockUX ℓ f z θ k (ocRiccatiDxCLM ℓ φ f z θ k.castSucc w) +
            ocLagBlockUU ℓ f z θ k (ocRiccatiDuCLM ℓ φ f z θ k w) +
            (ocDynFDerivU f z θ k).adjoint (ocRiccatiDlamCLM ℓ φ f z θ k.succ w) =
            ocCoupledQux ℓ φ f z θ k (ocRiccatiDxCLM ℓ φ f z θ k.castSucc w) +
              ocCoupledQuu ℓ φ f z θ k (ocRiccatiDuCLM ℓ φ f z θ k w) -
              (ocDynFDerivU f z θ k).adjoint vt by
          simp only [ocRiccatiDlamCLM, ocCoupledQux, ocCoupledQuu, sub_apply, add_apply,
            ContinuousLinearMap.comp_apply, ocRiccatiDxCLM_succ, map_sub, map_add, vt]; abel]
        simp only [ocRiccatiDuCLM, ocRiccatiDuFeedCLM, sub_apply, map_sub,
          ContinuousLinearMap.comp_apply, add_apply, ocAugControlCLM_apply, ocAugCostateCLM_apply,
          (hQuu k).self_apply_inverse]; simp [vt])
      (PiLp.ext <| Fin.cases (by rw [ocAugCostate_ocLagrangianHessianZZ_zero hℓ hφ hf,
          ocAugState_ocCoupledInvCLM]; simp [ocRiccatiDxCLM])
        (fun k ↦ by rw [ocAugCostate_ocLagrangianHessianZZ_succ hℓ hφ hf,
          ocAugState_ocCoupledInvCLM, ocAugControl_ocCoupledInvCLM, ocAugState_ocCoupledInvCLM,
          ocRiccatiDxCLM_succ]; abel))
  have hker {dz : OcAugmented X U N} (hdz : ocLagrangianHessianZZ ℓ φ f ξ z θ dz = 0) : dz = 0 := by
    have hu_of_lam (k : Fin N) (hlam_s : ocAugCostate dz k.succ =
        ocBackwardVxx ℓ φ f z θ k.succ (ocAugState dz k.succ)) :
        ocAugState dz k.succ = ocDynFDerivX f z θ k (ocAugState dz k.castSucc) +
          ocDynFDerivU f z θ k (ocAugControl dz k) ∧ ocAugControl dz k =
          -(ocCoupledQuu ℓ φ f z θ k).inverse
            (ocCoupledQux ℓ φ f z θ k (ocAugState dz k.castSucc)) := by
      have hdyn : ocAugState dz k.succ = ocDynFDerivX f z θ k (ocAugState dz k.castSucc) +
          ocDynFDerivU f z θ k (ocAugControl dz k) := Eq.symm <| sub_eq_zero.mp <| by
        rw [← ocAugCostate_ocLagrangianHessianZZ_succ hℓ hφ hf, hdz]; simp
      have h0 := congrArg (fun w ↦ ocAugControl w k) hdz
      rw [ocAugControl_ocLagrangianHessianZZ hℓ hφ hf, ocAugControl_zero, PiLp.zero_apply,
        hlam_s, hdyn] at h0
      have hq : ocCoupledQuu ℓ φ f z θ k (ocAugControl dz k) +
          ocCoupledQux ℓ φ f z θ k (ocAugState dz k.castSucc) = 0 := by
        simpa only [ocCoupledQuu, ocCoupledQux, map_add, add_apply,
          ContinuousLinearMap.comp_apply, add_assoc, add_left_comm, add_comm] using h0
      have hi := congrArg (ocCoupledQuu ℓ φ f z θ k).inverse (eq_neg_of_add_eq_zero_left hq)
      rw [(hQuu k).inverse_apply_self, map_neg] at hi
      exact ⟨hdyn, hi⟩
    have hrev : ∀ r : Fin (N + 1), ocAugCostate dz r.rev =
        ocBackwardVxx ℓ φ f z θ r.rev (ocAugState dz r.rev) := Fin.induction
      (by have hN := congrArg (fun w ↦ ocAugState w (Fin.last N)) hdz
          rw [ocAugState_ocLagrangianHessianZZ_last hℓ hφ hf, ocAugState_zero, PiLp.zero_apply,
            sub_eq_zero] at hN
          rw [Fin.rev_zero, ← hN, ocBackwardVxx_last])
      (fun j ih ↦ by
        have ih' : ocAugCostate dz j.rev.succ =
            ocBackwardVxx ℓ φ f z θ j.rev.succ (ocAugState dz j.rev.succ) :=
          (Fin.rev_castSucc j).symm ▸ ih
        obtain ⟨hdyn, hu⟩ := hu_of_lam j.rev ih'
        have hst := congrArg (fun w ↦ ocAugState w j.rev.castSucc) hdz
        rw [ocAugState_ocLagrangianHessianZZ_castSucc hℓ hφ hf, ocAugState_zero, PiLp.zero_apply,
          ih', hdyn, hu, sub_eq_zero] at hst
        rw [Fin.rev_succ, ← hst, ocBackwardVxx_castSucc]; simp only [ocCoupledQxx, ocCoupledQxu,
          sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_add, map_neg]; abel)
    have hlam (j : Fin (N + 1)) := (Fin.rev_rev j) ▸ hrev j.rev
    have hx : ∀ j : Fin (N + 1), ocAugState dz j = 0 := Fin.induction
      (by have h0 := congrArg (fun w ↦ ocAugCostate w 0) hdz
          rw [ocAugCostate_ocLagrangianHessianZZ_zero hℓ hφ hf, ocAugCostate_zero, PiLp.zero_apply,
            neg_eq_zero] at h0
          exact h0)
      (fun k ih ↦ by obtain ⟨hdyn, hu⟩ := hu_of_lam k (hlam k.succ); simp [hdyn, hu, ih])
    exact ocAugmented_ext (PiLp.ext hx)
      (PiLp.ext fun k ↦ by rw [(hu_of_lam k (hlam k.succ)).2, hx k.castSucc]; simp)
      (PiLp.ext fun j ↦ by rw [hlam j, hx j]; simp)
  exact ⟨hLG, fun dz ↦ sub_eq_zero.mp <| hker (by rw [map_sub, hLG, sub_self])⟩

/-- When every `ocCoupledQuu ℓ φ f z θ k` is invertible (and `ℓ_k, φ, f_k` are $C^2$), the full
KKT Hessian `ocLagrangianHessianZZ ℓ φ f ξ z θ` is invertible. -/
theorem isInvertible_ocLagrangianHessianZZ_of_ocCoupledQuu
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (hQuu : ∀ k : Fin N, (ocCoupledQuu ℓ φ f z θ k).IsInvertible) :
    (ocLagrangianHessianZZ ℓ φ f ξ z θ).IsInvertible :=
  let ⟨hLG, hGL⟩ := ocCoupledInvCLM_spec ℓ φ f ξ z θ hℓ hφ hf hQuu
  ⟨ContinuousLinearEquiv.equivOfInverse _ (ocCoupledInvCLM ℓ φ f z θ) hGL hLG, rfl⟩

/-- When every `ocCoupledQuu` is invertible and `ℓ_k, φ, f_k, ξ` are $C^2$/$C^1$, the state and
control components of `ocJacobianEstimate ℓ φ f ξ z θ` agree with `ocCoupledJacState` and
`ocCoupledJacControl`. -/
theorem ocCoupledJac_eq_ocJacobianEstimate
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (hξ : ContDiff ℝ 1 ξ) (hQuu : ∀ k : Fin N, (ocCoupledQuu ℓ φ f z θ k).IsInvertible) (dθ : Θ) :
    (∀ j : Fin (N + 1), ocAugState (ocJacobianEstimate ℓ φ f ξ z θ dθ) j =
        ocCoupledJacState ℓ φ f ξ z θ j dθ) ∧
      (∀ k : Fin N, ocAugControl (ocJacobianEstimate ℓ φ f ξ z θ dθ) k =
        ocCoupledJacControl ℓ φ f ξ z θ k dθ) := by
  obtain ⟨hLG, hGL⟩ := ocCoupledInvCLM_spec ℓ φ f ξ z θ hℓ hφ hf hQuu
  let w := -ocLagrangianHessianZTheta ℓ φ f ξ z θ dθ
  have hJ : ocJacobianEstimate ℓ φ f ξ z θ dθ = ocCoupledInvCLM ℓ φ f z θ w := by
    rw [ocJacobianEstimate_def, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inverse_eq (ContinuousLinearMap.ext hLG) (ContinuousLinearMap.ext hGL),
      ← map_neg]
  have hvx_rev : ∀ r : Fin (N + 1),
      ocRiccatiVxCLM ℓ φ f z θ r.rev w = -ocBackwardVxθ ℓ φ f z θ r.rev dθ := Fin.induction
    (by rw [Fin.rev_zero, ocRiccatiVxCLM_last, ocBackwardVxθ_last, ocAugStateCLM_apply]
        simp [w, ocAugState_ocLagrangianHessianZTheta_last hℓ hφ hf hξ])
    (fun r ih ↦ by
      have ih' : ocRiccatiVxCLM ℓ φ f z θ r.rev.succ w =
          -ocBackwardVxθ ℓ φ f z θ r.rev.succ dθ := (Fin.rev_castSucc r).symm ▸ ih
      rw [Fin.rev_succ, ocRiccatiVxCLM_castSucc, ocBackwardVxθ_castSucc]
      dsimp only
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, ocAugStateCLM_apply,
        ocAugControlCLM_apply, ocAugCostateCLM_apply, ocCoupledQxθ, ocCoupledQuθ, ih']
      simp only [w, ocAugState_neg, ocAugControl_neg, ocAugCostate_neg, PiLp.neg_apply,
        ocAugState_ocLagrangianHessianZTheta_castSucc hℓ hφ hf hξ,
        ocAugControl_ocLagrangianHessianZTheta hℓ hφ hf hξ,
        ocAugCostate_ocLagrangianHessianZTheta_succ hℓ hφ hf hξ, map_neg, map_add]
      abel)
  have hdu_feed (k : Fin N) : ocRiccatiDuFeedCLM ℓ φ f z θ k w =
      -(ocCoupledQuu ℓ φ f z θ k).inverse (ocCoupledQuθ ℓ φ f z θ k dθ) := by
    have hvx : ocRiccatiVxCLM ℓ φ f z θ k.succ w = -ocBackwardVxθ ℓ φ f z θ k.succ dθ :=
      (Fin.rev_rev k.succ).symm ▸ hvx_rev k.succ.rev
    simp only [ocRiccatiDuFeedCLM, ContinuousLinearMap.comp_apply, add_apply, ocAugControlCLM_apply,
      ocAugCostateCLM_apply, hvx]
    simp only [w, ocAugControl_neg, ocAugCostate_neg, PiLp.neg_apply,
      ocAugControl_ocLagrangianHessianZTheta hℓ hφ hf hξ,
      ocAugCostate_ocLagrangianHessianZTheta_succ hℓ hφ hf hξ]
    rw [← map_neg (f := (ocCoupledQuu ℓ φ f z θ k).inverse)]; congr 1
    simp only [ocCoupledQuθ, add_apply, ContinuousLinearMap.comp_apply, map_neg, map_add]; abel
  have hdx : ∀ j : Fin (N + 1), ocRiccatiDxCLM ℓ φ f z θ j w = ocCoupledJacState ℓ φ f ξ z θ j dθ :=
    Fin.induction (by simp [ocRiccatiDxCLM, w,
        ocAugCostate_ocLagrangianHessianZTheta_zero hℓ hφ hf hξ])
      (fun k ih ↦ by
        rw [ocRiccatiDxCLM_succ, ocCoupledJacState_succ, ocCoupledJacControl_eq, ocRiccatiDuCLM]
        simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, ih, hdu_feed k, w,
          ocAugCostate_neg, PiLp.neg_apply,
          ocAugCostate_ocLagrangianHessianZTheta_succ hℓ hφ hf hξ, neg_apply]; abel)
  exact ⟨fun j ↦ by rw [hJ, ocAugState_ocCoupledInvCLM, hdx j], fun k ↦ by
    rw [hJ, ocAugControl_ocCoupledInvCLM]
    simp only [ocRiccatiDuCLM, sub_apply, ContinuousLinearMap.comp_apply, hdu_feed k,
      hdx k.castSucc]
    rfl⟩
end CoupledOcSensitivity

private lemma norm_piLp_le_sum {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    (v : PiLp 2 fun _ : ι ↦ E) : ‖v‖ ≤ ∑ i : ι, ‖v i‖ :=
  le_of_sq_le_sq ((PiLp.norm_sq_eq_of_L2 (fun _ : ι ↦ E) v) ▸ by
    rw [sq, Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ norm_nonneg (v j)) (Finset.mem_univ i)) (norm_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ norm_nonneg (v i))
private lemma norm_aug_sq {X U : Type*} [NormedAddCommGroup X] [NormedAddCommGroup U] {N : ℕ}
    (w : OcAugmented X U N) :
    ‖w‖ ^ 2 = ‖ocAugState w‖ ^ 2 + ‖ocAugControl w‖ ^ 2 + ‖ocAugCostate w‖ ^ 2 := by
  have hw : ‖w‖ ^ 2 = ‖ocAugTraj w‖ ^ 2 + ‖ocAugCostate w‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 w
  have ht : ‖ocAugTraj w‖ ^ 2 = ‖ocAugState w‖ ^ 2 + ‖ocAugControl w‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 (ocAugTraj w)
  linarith
private lemma norm_aug_comp_le {X U : Type*} [NormedAddCommGroup X] [NormedAddCommGroup U]
    {N : ℕ} (w : OcAugmented X U N) :
    (∀ j : Fin (N + 1), ‖ocAugState w j‖ ≤ ‖w‖) ∧ (∀ k : Fin N, ‖ocAugControl w k‖ ≤ ‖w‖) :=
  ⟨fun j ↦ le_of_sq_le_sq (by
      linarith [norm_aug_sq w, pow_le_pow_left₀ (norm_nonneg _)
        (PiLp.norm_apply_le (ocAugState w) j) 2, sq_nonneg ‖ocAugControl w‖,
        sq_nonneg ‖ocAugCostate w‖]) (norm_nonneg _),
   fun k ↦ le_of_sq_le_sq (by
      linarith [norm_aug_sq w, pow_le_pow_left₀ (norm_nonneg _)
        (PiLp.norm_apply_le (ocAugControl w) k) 2, sq_nonneg ‖ocAugState w‖,
        sq_nonneg ‖ocAugCostate w‖]) (norm_nonneg _)⟩

/-- Full-horizon coupled OC Jacobian error bound: under invertible `ocCoupledQuu` and `L_{zz},
L_{zθ}` Lipschitz/boundedness on `Metric.closedBall zStar ε`, stagewise state and control Jacobian
errors are bounded linearly by `‖zHat - zStar‖` and by the full-horizon component sum. -/
theorem coupled_oc_jacobian_error_bound {X U Θ : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {N : ℕ}
    {ℓ : Fin N → X → U → Θ → ℝ} {φ : X → Θ → ℝ} {f : Fin N → X → U → Θ → X} {ξ : Θ → X}
    (hℓ : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ ℓ k p.1.1 p.1.2 p.2))
    (hφ : ContDiff ℝ 2 (fun p : X × Θ ↦ φ p.1 p.2))
    (hf : ∀ k : Fin N, ContDiff ℝ 2 (fun p : (X × U) × Θ ↦ f k p.1.1 p.1.2 p.2))
    (hξ : ContDiff ℝ 1 ξ) {zStar : OcAugmented X U N} {θ : Θ} {ε α K M γ : ℝ} (hα : 0 < α)
    (hQuu : ∀ z ∈ Metric.closedBall zStar ε, ∀ k : Fin N, (ocCoupledQuu ℓ φ f z θ k).IsInvertible)
    (hZZ_norm : ∀ z ∈ Metric.closedBall zStar ε,
      ‖(ocLagrangianHessianZZ ℓ φ f ξ z θ).inverse‖ ≤ 1 / α)
    (hZZ_lip : ∀ z ∈ Metric.closedBall zStar ε,
      ‖ocLagrangianHessianZZ ℓ φ f ξ z θ - ocLagrangianHessianZZ ℓ φ f ξ zStar θ‖ ≤ K * ‖z - zStar‖)
    (hZθ_bdd : ‖ocLagrangianHessianZTheta ℓ φ f ξ zStar θ‖ ≤ γ)
    (hZθ_lip : ∀ z ∈ Metric.closedBall zStar ε,
      ‖ocLagrangianHessianZTheta ℓ φ f ξ z θ - ocLagrangianHessianZTheta ℓ φ f ξ zStar θ‖ ≤
        M * ‖z - zStar‖) {zHat : OcAugmented X U N} (hzHat : zHat ∈ Metric.closedBall zStar ε) :
    let C := M / α + K * γ / α ^ 2
    (∀ j : Fin (N + 1), ‖ocCoupledJacState ℓ φ f ξ zHat θ j -
        ocCoupledJacState ℓ φ f ξ zStar θ j‖ ≤ C * ‖zHat - zStar‖) ∧
      (∀ k : Fin N, ‖ocCoupledJacControl ℓ φ f ξ zHat θ k -
          ocCoupledJacControl ℓ φ f ξ zStar θ k‖ ≤ C * ‖zHat - zStar‖) ∧
      (∀ j : Fin (N + 1), ‖ocCoupledJacState ℓ φ f ξ zHat θ j -
          ocCoupledJacState ℓ φ f ξ zStar θ j‖ ≤ C *
        ((∑ i : Fin (N + 1), ‖ocAugState zHat i - ocAugState zStar i‖) +
          (∑ t : Fin N, ‖ocAugControl zHat t - ocAugControl zStar t‖) +
          (∑ i : Fin (N + 1), ‖ocAugCostate zHat i - ocAugCostate zStar i‖))) ∧
      (∀ k : Fin N, ‖ocCoupledJacControl ℓ φ f ξ zHat θ k -
          ocCoupledJacControl ℓ φ f ξ zStar θ k‖ ≤ C *
        ((∑ i : Fin (N + 1), ‖ocAugState zHat i - ocAugState zStar i‖) +
          (∑ t : Fin N, ‖ocAugControl zHat t - ocAugControl zStar t‖) +
          (∑ i : Fin (N + 1), ‖ocAugCostate zHat i - ocAugCostate zStar i‖))) := by
  intro C
  rcases eq_or_lt_of_le (norm_nonneg (zHat - zStar)) with h0 | hpos
  · obtain rfl : zHat = zStar := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
    exact ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hzStar : zStar ∈ Metric.closedBall zStar ε :=
    Metric.mem_closedBall_self (dist_nonneg.trans (Metric.mem_closedBall.mp hzHat))
  have hJ := norm_ocJacobianEstimate_sub_le hα
    (isInvertible_ocLagrangianHessianZZ_of_ocCoupledQuu ℓ φ f ξ zStar θ hℓ hφ hf (hQuu zStar
      hzStar))
    (isInvertible_ocLagrangianHessianZZ_of_ocCoupledQuu ℓ φ f ξ zHat θ hℓ hφ hf (hQuu zHat hzHat))
    (hZZ_norm zStar hzStar) (hZZ_norm zHat hzHat) (hZZ_lip zHat hzHat) hZθ_bdd (hZθ_lip zHat hzHat)
  have hC0 : 0 ≤ C * ‖zHat - zStar‖ := (norm_nonneg _).trans hJ
  have hJ_dθ (dθ : Θ) : ‖ocJacobianEstimate ℓ φ f ξ zHat θ dθ -
      ocJacobianEstimate ℓ φ f ξ zStar θ dθ‖ ≤ C * ‖zHat - zStar‖ * ‖dθ‖ :=
    (ContinuousLinearMap.le_opNorm _ dθ).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))
  have hx (j : Fin (N + 1)) : ‖ocCoupledJacState ℓ φ f ξ zHat θ j -
      ocCoupledJacState ℓ φ f ξ zStar θ j‖ ≤ C * ‖zHat - zStar‖ :=
    ContinuousLinearMap.opNorm_le_bound _ hC0 fun dθ ↦ by
      rw [sub_apply, ← (ocCoupledJac_eq_ocJacobianEstimate ℓ φ f ξ zHat θ hℓ hφ hf hξ
        (hQuu zHat hzHat) dθ).1 j, ← (ocCoupledJac_eq_ocJacobianEstimate ℓ φ f ξ zStar θ hℓ hφ hf
        hξ (hQuu zStar hzStar) dθ).1 j, ← ocAugStateCLM_apply (U := U),
        ← ocAugStateCLM_apply (U := U), ← map_sub, ocAugStateCLM_apply]
      exact ((norm_aug_comp_le _).1 j).trans (hJ_dθ dθ)
  have hu (k : Fin N) : ‖ocCoupledJacControl ℓ φ f ξ zHat θ k -
      ocCoupledJacControl ℓ φ f ξ zStar θ k‖ ≤ C * ‖zHat - zStar‖ :=
    ContinuousLinearMap.opNorm_le_bound _ hC0 fun dθ ↦ by
      rw [sub_apply, ← (ocCoupledJac_eq_ocJacobianEstimate ℓ φ f ξ zHat θ hℓ hφ hf hξ
        (hQuu zHat hzHat) dθ).2 k, ← (ocCoupledJac_eq_ocJacobianEstimate ℓ φ f ξ zStar θ hℓ hφ hf
        hξ (hQuu zStar hzStar) dθ).2 k, ← ocAugControlCLM_apply (X := X),
        ← ocAugControlCLM_apply (X := X), ← map_sub, ocAugControlCLM_apply]
      exact ((norm_aug_comp_le _).2 k).trans (hJ_dθ dθ)
  have hsum : ‖zHat - zStar‖ ≤ (∑ i : Fin (N + 1), ‖ocAugState zHat i - ocAugState zStar i‖) +
      (∑ t : Fin N, ‖ocAugControl zHat t - ocAugControl zStar t‖) +
      ∑ i : Fin (N + 1), ‖ocAugCostate zHat i - ocAugCostate zStar i‖ := by
    have htri : ‖zHat - zStar‖ ≤
        ‖ocAugState (zHat - zStar)‖ + ‖ocAugControl (zHat - zStar)‖ +
          ‖ocAugCostate (zHat - zStar)‖ :=
      le_of_sq_le_sq (by
        nlinarith [norm_aug_sq (zHat - zStar), norm_nonneg (ocAugState (zHat - zStar)),
          norm_nonneg (ocAugControl (zHat - zStar)), norm_nonneg (ocAugCostate (zHat - zStar))])
        (by positivity)
    have hpi := add_le_add (add_le_add (norm_piLp_le_sum (ocAugState (zHat - zStar)))
      (norm_piLp_le_sum (ocAugControl (zHat - zStar))))
      (norm_piLp_le_sum (ocAugCostate (zHat - zStar)))
    simpa [ocAugState_def, ocAugControl_def, ocTrajState_def, ocTrajControl_def, ocAugTraj_def,
      ocAugCostate_def, PiLp.sub_apply] using htri.trans hpi
  have hC := nonneg_of_mul_nonneg_left hC0 hpos
  exact ⟨hx, hu, fun j ↦ (hx j).trans (mul_le_mul_of_nonneg_left hsum hC),
    fun k ↦ (hu k).trans (mul_le_mul_of_nonneg_left hsum hC)⟩

private lemma smul_id_isInvertible (c : ℝ) (hc : c ≠ 0) :
    (c • ContinuousLinearMap.id ℝ ℝ).IsInvertible ∧
      (c • ContinuousLinearMap.id ℝ ℝ).inverse = c⁻¹ • ContinuousLinearMap.id ℝ ℝ :=
  ⟨⟨{ toFun := (c • ·), invFun := (c⁻¹ • ·), left_inv := fun _ ↦ by simp [hc],
      right_inv := fun _ ↦ by simp [hc], map_add' := fun _ _ ↦ smul_add c _ _,
      map_smul' := fun _ _ ↦ smul_comm c _ _, continuous_toFun := continuous_id.const_smul c,
      continuous_invFun := continuous_id.const_smul c⁻¹ }, rfl⟩,
    ContinuousLinearMap.inverse_eq (by ext; simp [smul_smul, hc]) (by ext; simp [smul_smul, hc])⟩

private lemma quad_oc_riccati_scalar {φ : ℝ → ℝ → ℝ} (z : OcAugmented ℝ ℝ 2)
    {a b : ℝ} (ha : 0 < 1 + a) (hTxx : ocTermBlockXX φ z 0 = a • .id ℝ ℝ)
    (hTxθ : ocTermBlockXTheta φ z 0 = b • .id ℝ ℝ) :
    let f : Fin 2 → ℝ → ℝ → ℝ → ℝ := fun _ x u _ ↦ x + u
    let ℓ : Fin 2 → ℝ → ℝ → ℝ → ℝ := fun _ _ u _ ↦ (1 / 2 : ℝ) * u ^ 2
    let q1 := 1 + a; let q0 := (1 + 2 * a) / q1
    q0 ≠ 0 → ocCoupledQuu ℓ φ f z 0 1 = q1 • .id ℝ ℝ ∧ ocCoupledQuu ℓ φ f z 0 0 = q0 • .id ℝ ℝ ∧
      ocCoupledQuθ ℓ φ f z 0 0 = (b / q1) • .id ℝ ℝ ∧
      (∀ k : Fin 2, (ocCoupledQuu ℓ φ f z 0 k).IsInvertible) := by
  intro f ℓ q1 q0 hq0
  have hadd_l (a c : ℝ) : fderiv ℝ (fun y : ℝ ↦ c + y) a = ContinuousLinearMap.id ℝ ℝ :=
    (((hasDerivAt_id' a).const_add c).hasFDerivAt.congr_fderiv (by ext; simp)).fderiv
  have hadd_r (a c : ℝ) : fderiv ℝ (fun y : ℝ ↦ y + c) a = ContinuousLinearMap.id ℝ ℝ :=
    (((hasDerivAt_id' a).add_const c).hasFDerivAt.congr_fderiv (by ext; simp)).fderiv
  have hgx (k : Fin 2) (u lam θ' : ℝ) : (fun x : ℝ ↦ ocStageGradX ℓ f k x u lam θ') = fun _ ↦ lam :=
    funext fun _ ↦ by simp [ocStageGradX_def, ℓ, f, ContinuousLinearMap.adjoint_id]
  have hgu (k : Fin 2) (x lam θ' : ℝ) : (fun u : ℝ ↦ ocStageGradU ℓ f k x u lam θ') =
      fun u ↦ u + lam := funext fun u ↦ by
    rw [ocStageGradU_def]; dsimp only [ℓ, f]
    rw [hadd_l u x, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      (((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).hasGradientAt'.gradient]
  have hc {g : ℝ → ℝ} {c x : ℝ} (hg : g = fun _ ↦ c) : fderiv ℝ g x = 0 :=
    hg ▸ (hasFDerivAt_const (𝕜 := ℝ) c x).fderiv
  have hfx : ocDynFDerivX f z 0 1 = ContinuousLinearMap.id ℝ ℝ := by
    rw [ocDynFDerivX_def]; exact hadd_r _ _
  have hfu (k : Fin 2) : ocDynFDerivU f z 0 k = ContinuousLinearMap.id ℝ ℝ := by
    rw [ocDynFDerivU_def]; exact hadd_l _ _
  have hfθ (k : Fin 2) : ocDynFDerivTheta f z 0 k = 0 := by
    rw [ocDynFDerivTheta_def]; exact hc rfl
  have hXX : ocLagBlockXX ℓ f z 0 1 = 0 := by
    rw [ocLagBlockXX_def]; exact hc (hgx 1 _ _ 0)
  have hXU : ocLagBlockXU ℓ f z 0 1 = 0 := by
    rw [ocLagBlockXU_def]; exact hc (funext fun u ↦ congrFun (hgx 1 u _ 0) _)
  have hUX : ocLagBlockUX ℓ f z 0 1 = 0 := by
    rw [ocLagBlockUX_def]; exact hc (funext fun x ↦ congrFun (hgu 1 x _ 0) _)
  have hUU (k : Fin 2) : ocLagBlockUU ℓ f z 0 k = ContinuousLinearMap.id ℝ ℝ := by
    rw [ocLagBlockUU_def, hgu]; exact hadd_r _ _
  have hXθ : ocLagBlockXTheta ℓ f z 0 1 = 0 := by
    rw [ocLagBlockXTheta_def]; exact hc (funext fun θ' ↦ congrFun (hgx 1 _ _ θ') _)
  have hUθ (k : Fin 2) : ocLagBlockUTheta ℓ f z 0 k = 0 := by
    rw [ocLagBlockUTheta_def]; exact hc (funext fun θ' ↦ congrFun (hgu k _ _ θ') _)
  have hV2 : ocBackwardVxx ℓ φ f z 0 2 = a • .id ℝ ℝ := by
    simpa [Fin.last, hTxx] using ocBackwardVxx_last ℓ φ f z 0 (N := 2)
  have hQuu1 : ocCoupledQuu ℓ φ f z 0 1 = q1 • .id ℝ ℝ := by
    rw [ocCoupledQuu, Fin.succ_one_eq_two, hUU 1, hfu 1, hV2]; ext
    simp [q1, ContinuousLinearMap.adjoint_id, add_smul]
  have hV1 : ocBackwardVxx ℓ φ f z 0 1 = (a / q1) • .id ℝ ℝ := by
    rw [show (1 : Fin (2 + 1)) = (1 : Fin 2).castSucc from rfl, ocBackwardVxx_castSucc,
      ocCoupledQxx, ocCoupledQxu, ocCoupledQux, Fin.succ_one_eq_two, hXX, hXU, hUX, hfx, hfu 1,
      hV2, hQuu1, (smul_id_isInvertible q1 ha.ne').2]
    ext; simp [ContinuousLinearMap.adjoint_id, smul_smul, ← sub_smul]; dsimp [q1]
    field_simp [ha.ne']; ring
  have hQuu0 : ocCoupledQuu ℓ φ f z 0 0 = q0 • .id ℝ ℝ := by
    rw [ocCoupledQuu, Fin.succ_zero_eq_one, hUU 0, hfu 0, hV1]; ext; simp only [add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      smul_apply, smul_eq_mul]; dsimp [q0, q1]; field_simp [ha.ne']; ring
  have hVxθ2 : ocBackwardVxθ ℓ φ f z 0 2 = b • .id ℝ ℝ := by
    simpa [Fin.last, hTxθ] using ocBackwardVxθ_last ℓ φ f z 0 (N := 2)
  have hVxθ1 : ocBackwardVxθ ℓ φ f z 0 1 = (b / q1) • .id ℝ ℝ := by
    rw [show (1 : Fin (2 + 1)) = (1 : Fin 2).castSucc from rfl, ocBackwardVxθ_castSucc,
      ocCoupledQxθ, ocCoupledQxu, ocCoupledQuθ, Fin.succ_one_eq_two, hXθ, hXU, hUθ 1, hfx, hfu 1,
      hfθ 1, hV2, hVxθ2, hQuu1, (smul_id_isInvertible q1 ha.ne').2]
    ext; simp [ContinuousLinearMap.adjoint_id, smul_smul, ← sub_smul]; dsimp [q1]
    field_simp [ha.ne']; ring
  have hQuθ0 : ocCoupledQuθ ℓ φ f z 0 0 = (b / q1) • .id ℝ ℝ := by
    rw [ocCoupledQuθ, Fin.succ_zero_eq_one, hUθ 0, hfu 0, hVxθ1, hfθ 0]; ext
    simp [ContinuousLinearMap.adjoint_id]
  exact ⟨hQuu1, hQuu0, hQuθ0, Fin.forall_fin_two.mpr
    ⟨hQuu0 ▸ (smul_id_isInvertible q0 hq0).1, hQuu1 ▸ (smul_id_isInvertible q1 ha.ne').1⟩⟩

/-- Smooth counterexample to causal Jacobian error bounds for coupled optimal control: on a
$C^\infty$, uniformly coercive (`1 * ‖v‖^2 ≤ ⟪ocCoupledQuu ... v, v⟫`) 2-stage scalar problem at
`θ₀ = 0`, `τStar = 0` is globally optimal, yet for every `ε > 0` and `C₀₀ : ℝ`, perturbing only
future components (`uHat_1 = δ` and terminal state `xHat_2 = δ`, while leaving `(xHat_0, uHat_0)`,
`xHat_1`, and all costates equal to `0`) yields a dynamically feasible `zHat ∈ closedBall zStar ε`
with nonzero stage-`0` control sensitivity error (`∂uHat_0 - ∂uStar_0 ≠ 0`). -/
theorem counterexample_jac_error_causal_bound :
    let ξ : ℝ → ℝ := fun _ ↦ 0; let f : Fin 2 → ℝ → ℝ → ℝ → ℝ := fun _ x u _ ↦ x + u
    let ℓ : Fin 2 → ℝ → ℝ → ℝ → ℝ := fun _ _ u _ ↦ (1 / 2 : ℝ) * u ^ 2
    let φ : ℝ → ℝ → ℝ := fun x θ ↦ (1 / 2 : ℝ) * x ^ 2 + (1 / 4 : ℝ) * x ^ 4 - θ * x
    let zStar : OcAugmented ℝ ℝ 2 := 0
    (∀ k : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ ↦ ℓ k p.1.1 p.1.2 p.2)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ φ p.1 p.2) ∧
      (∀ k : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ ↦ f k p.1.1 p.1.2 p.2)) ∧
      ContDiff ℝ (⊤ : ℕ∞) ξ ∧ IsParameterizedOcSolution ℓ φ f ξ 0 (ocAugTraj zStar) ∧
      (∀ k : Fin 2, (ocCoupledQuu ℓ φ f zStar 0 k).IsInvertible) ∧
      (∀ z : OcAugmented ℝ ℝ 2, ∀ k : Fin 2, ∀ v : ℝ,
        (1 : ℝ) * ‖v‖ ^ 2 ≤ ⟪ocCoupledQuu ℓ φ f z 0 k v, v⟫_ℝ) ∧
      ∀ ε > 0, ∀ C₀₀ : ℝ, ∃ zHat : OcAugmented ℝ ℝ 2, zHat ∈ Metric.closedBall zStar ε ∧
        IsFeasibleOcTraj f ξ 0 (ocAugTraj zHat) ∧
        (∀ k : Fin 2, (ocCoupledQuu ℓ φ f zHat 0 k).IsInvertible) ∧
        ocAugState zHat 0 = ocAugState zStar 0 ∧ ocAugControl zHat 0 = ocAugControl zStar 0 ∧
        C₀₀ * (‖ocAugState zHat 0 - ocAugState zStar 0‖ +
          ‖ocAugControl zHat 0 - ocAugControl zStar 0‖) <
          ‖ocCoupledJacControl ℓ φ f ξ zHat 0 0 - ocCoupledJacControl ℓ φ f ξ zStar 0 0‖ := by
  intro ξ f ℓ φ zStar
  have hgφ (θ' : ℝ) : (fun x : ℝ ↦ ∇ (fun x' : ℝ ↦ φ x' θ') x) = fun x ↦ x + x ^ 3 - θ' :=
    funext fun x ↦ ((((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).add
      ((hasDerivAt_pow 4 x).const_mul (1 / 4 : ℝ))).sub
      ((hasDerivAt_id x).const_mul θ')).congr_deriv (by ring) |>.hasGradientAt'.gradient
  have heval (z : OcAugmented ℝ ℝ 2) : let c := ocAugState z (Fin.last 2)
      (∀ k : Fin 2, (ocCoupledQuu ℓ φ f z 0 k).IsInvertible) ∧
      (∀ k : Fin 2, ∀ v : ℝ, (1 : ℝ) * ‖v‖ ^ 2 ≤ ⟪ocCoupledQuu ℓ φ f z 0 k v, v⟫_ℝ) ∧
      ocCoupledJacControl ℓ φ f ξ z 0 0 =
        (1 / (3 + 6 * c ^ 2)) • (ContinuousLinearMap.id ℝ ℝ) := by
    intro c
    have hTxx : ocTermBlockXX φ z 0 = (1 + 3 * c ^ 2) • (ContinuousLinearMap.id ℝ ℝ) :=
      ocTermBlockXX_def φ z 0 ▸
        hgφ 0 ▸ ((((hasDerivAt_id c).add (hasDerivAt_pow 3 c)).sub_const 0).hasFDerivAt.congr_fderiv
          (by ext; simp [smul_eq_mul])).fderiv
    have hTxθ : ocTermBlockXTheta φ z 0 = (-1 : ℝ) • (ContinuousLinearMap.id ℝ ℝ) :=
      ocTermBlockXTheta_def φ z 0 ▸
        by simp_rw [hgφ]; exact (((hasFDerivAt_const _ (0 : ℝ)).sub (hasFDerivAt_id 0)).congr_fderiv
          (by ext; simp)).fderiv
    have hq1 : (0 : ℝ) < 1 + (1 + 3 * c ^ 2) := by positivity
    have hq0 : (0 : ℝ) < (1 + 2 * (1 + 3 * c ^ 2)) / (1 + (1 + 3 * c ^ 2)) := by positivity
    obtain ⟨hQuu1, hQuu0, hQuθ0, hinv⟩ := quad_oc_riccati_scalar (φ := φ) z hq1 hTxx hTxθ hq0.ne'
    refine ⟨hinv, Fin.forall_fin_two.mpr ⟨fun v ↦ by
      rw [hQuu0, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      exact mul_le_mul_of_nonneg_right ((one_le_div hq1).mpr (by linarith [sq_nonneg c]))
        (sq_nonneg _), fun v ↦ by
      rw [hQuu1, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg c]) (sq_nonneg _)⟩, by
      rw [ocCoupledJacControl_eq, show (0 : Fin 2).castSucc = 0 from rfl,
        show ocCoupledJacState ℓ φ f ξ z 0 0 = 0 from ocCoupledJacState_zero ℓ φ f ξ z 0 ▸
          ocInitFDerivTheta_def ξ 0 ▸ (hasFDerivAt_const (0 : ℝ) _).fderiv,
        ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero, sub_zero, hQuu0,
        (smul_id_isInvertible _ hq0.ne').2,
          hQuθ0]; ext; simp [smul_eq_mul]; field_simp [hq1.ne']; ring⟩
  obtain ⟨hStarInv, _, hduStar⟩ := heval zStar
  refine ⟨fun _ ↦ by dsimp [ℓ]; fun_prop, by dsimp [φ]; fun_prop, fun _ ↦ by dsimp [f]; fun_prop,
    contDiff_const, by rw [ocAugTraj_zero]; exact ⟨⟨rfl, fun _ ↦ by dsimp [f]; simp⟩, fun _ _ ↦ by
      simp only [ocCost_def, Fin.sum_univ_two, ocTrajState_zero, ocTrajControl_zero,
        PiLp.zero_apply]; dsimp [ℓ, φ]; ring_nf; positivity⟩, hStarInv, fun z ↦ (heval z).2.1,
    fun ε hε _ ↦ ?_⟩
  let δ := min (ε / 2) 1; have hδ : 0 < δ := lt_min (half_pos hε) zero_lt_one
  let zHat : OcAugmented ℝ ℝ 2 :=
    mkOcAugmented (mkOcTraj (WithLp.toLp 2 ![0, 0, δ]) (WithLp.toLp 2 ![0, δ])) 0
  obtain ⟨hHatInv, _, hduHat⟩ := heval zHat
  have hx0 : ocAugState zHat 0 = ocAugState zStar 0 := by simp [zHat, zStar]
  have hu0 : ocAugControl zHat 0 = ocAugControl zStar 0 := by simp [zHat, zStar]
  have hball : zHat ∈ Metric.closedBall zStar ε := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine le_of_sq_le_sq ?_ hε.le
    rw [show ‖zHat - zStar‖ ^ 2 = 2 * δ ^ 2 by
      rw [show zHat - zStar = zHat from sub_zero zHat, norm_aug_sq]
      simp [zHat, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_two]
      ring]
    nlinarith [sq_nonneg δ, hδ, min_le_left (ε / 2) 1]
  refine ⟨zHat, hball,
    by rw [isFeasibleOcTraj_iff, ocAugTraj_mkOcAugmented, ocTrajState_mkOcTraj,
        ocTrajControl_mkOcTraj]
       exact ⟨rfl, Fin.forall_fin_two.mpr ⟨by simp [f], by simp [f]⟩⟩, hHatInv, hx0, hu0, ?_⟩
  rw [show ocAugState zStar (Fin.last 2) = 0 by simp [zStar]] at hduStar
  rw [show ocAugState zHat (Fin.last 2) = δ by simp [zHat]] at hduHat
  rw [show ocCoupledJacControl ℓ φ f ξ zHat 0 0 - ocCoupledJacControl ℓ φ f ξ zStar 0 0 =
      (1 / (3 + 6 * δ ^ 2) - 1 / 3) • (ContinuousLinearMap.id ℝ ℝ) by
        rw [hduHat, hduStar]; ext; simp [smul_eq_mul],
    norm_smul, ContinuousLinearMap.norm_id, mul_one, hx0, hu0, sub_self, sub_self, norm_zero,
    add_zero, mul_zero, Real.norm_eq_abs, abs_pos]
  intro h; have : (0 : ℝ) < 3 + 6 * δ ^ 2 := by positivity
  have : (3 + 6 * δ ^ 2 : ℝ) = 3 := by have := sub_eq_zero.mp h; field_simp at this; linarith
  nlinarith [sq_pos_of_pos hδ]
end Papers.arxiv_2308_08426
