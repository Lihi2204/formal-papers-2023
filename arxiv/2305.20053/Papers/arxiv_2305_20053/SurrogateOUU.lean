module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingcheng Luo, Thomas O'Leary-Roseberry,
   Peng Chen, Omar Ghattas, "Efficient PDE-Constrained optimization under high-dimensional
   uncertainty using derivative-informed neural operators", arXiv:2305.20053 (v1),
   https://arxiv.org/abs/2305.20053. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_20053.GradientError
public import Papers.arxiv_2305_20053.OUUBackground
public import Papers.arxiv_2305_20053.POD
public import Papers.arxiv_2305_20053.ReducedBasis

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# End-to-End Surrogate OUU Bounds and Multi-Dimensional Benchmark Non-Vacuity

Integrates the PDE-constrained optimization under uncertainty (OUU) risk functionals, performance
gradient error bounds, $H^{(0,1)}_{\nu_m \otimes \nu_z}$ derivative-informed neural operator (DINO)
risks, and multi-input reduced-basis neural operator (MR-DINO) Pythagorean loss decomposition of
Dingcheng Luo, Thomas O'Leary-Roseberry, Peng Chen, and Omar Ghattas (`arXiv:2305.20053v1`), under
standard Lean axioms.

## Main declarations

* `surrogateSaaRisk_eq_saaMeanRisk`, `expectedFullDinoLoss_eq_ouuDinoH01SqRisk`,
  `ouuDinoH01SqRisk_mrnoOp_eq_expectedReducedDinoLoss_add`, `isMinOn_ouuDinoH01SqRisk_mrnoOp_iff`,
  `norm_fderiv_mrnoOp_comp_sub_le`, `reducedControlJacobian_eq_of_wellPosedPDE`,
  `reducedControlJacobian_adjoint_eq_of_wellPosedPDE`.
* `lipschitzWith_deriv_smoothedPosPart`, `fderiv_saaSmoothedCvarCost`,
  `norm_fderiv_saaSmoothedCvarCost_sub_le`.
* `ellipticBenchmarkMass`, `ellipticBenchmarkBasis`, `ellipticBenchmarkEncoder`,
  `ellipticBenchmarkTarget`, `ellipticBenchmarkTracking`, `ellipticBenchmarkResidual`,
  `ellipticBenchmarkSolution`, `ellipticBenchmarkParamMeasure`,
  `ellipticBenchmark_joint_nonvacuity`.

## Source correspondence

* `\label{eq:saa}`, `\label{eq:neural_operator_risk}`: `surrogateSaaRisk_eq_saaMeanRisk`.
* `\label{eq:CVaR_saa_ouu}`, `\label{eq:ouu_risk_gradient}`, `\label{prop:gradient_error}`:
  `lipschitzWith_deriv_smoothedPosPart`, `fderiv_saaSmoothedCvarCost`,
  `norm_fderiv_saaSmoothedCvarCost_sub_le`.
* `\label{eq:ouu_dino_exp_risk_min}`, `\label{eq:rbnet}`,
  `\label{eq:reduced_basis_derivative_equivalence}`, `\label{eq:gradient_error}`:
  `expectedFullDinoLoss_eq_ouuDinoH01SqRisk`,
  `ouuDinoH01SqRisk_mrnoOp_eq_expectedReducedDinoLoss_add`,
  `isMinOn_ouuDinoH01SqRisk_mrnoOp_iff`, `norm_fderiv_mrnoOp_comp_sub_le`.
* `\label{eq:projected_sensitivity}`: `reducedControlJacobian_eq_of_wellPosedPDE`,
  `reducedControlJacobian_adjoint_eq_of_wellPosedPDE`.
* `\label{section:semilinear_elliptic}`: `ellipticBenchmark_joint_nonvacuity`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2305_20053
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

/-! ### 1. Cross-Section Bridges Connecting OUU Risks, Gradient Error, and MR-DINO -/

/-- Agreement of the neural-operator sample-average performance functional `surrogateSaaRisk` with
the sample-average mean risk `saaMeanRisk`. -/
@[grind =]
theorem surrogateSaaRisk_eq_saaMeanRisk {M Z U : Type*} {N : ℕ} (samples : Fin N → M)
    (Q : U → ℝ) (u : M → Z → U) (z : Z) :
    surrogateSaaRisk samples Q u z = saaMeanRisk samples Q u z := by
  rw [surrogateSaaRisk_apply, saaMeanRisk_apply]

section MrnoRiskBridges
variable {d_U r_U d_M r_M d_Z : ℕ} (M_u : Matrix (Fin d_U) (Fin d_U) ℝ) [Fact M_u.PosDef]
  (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ) (Φ : Matrix (Fin d_U) (Fin r_U) ℝ)
  (b : Matrix.WeightedEuclidean M_u)

/-- Identity between `expectedFullDinoLoss` and the $H^{(0,1)}_{\nu_m \otimes \nu_z}$ DINO expected
risk `ouuDinoH01SqRisk` evaluated on `mrnoOp`. -/
theorem expectedFullDinoLoss_eq_ouuDinoH01SqRisk
    (ν_m : Measure (EuclideanSpace ℝ (Fin d_M))) (ν_z : Measure (EuclideanSpace ℝ (Fin d_Z)))
    (φ_w : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin d_Z) → EuclideanSpace ℝ (Fin r_U))
    (u : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Z) → Matrix.WeightedEuclidean M_u) :
    expectedFullDinoLoss M_u Ψ Φ b ν_m ν_z φ_w u =
      ouuDinoH01SqRisk ν_m ν_z (mrnoOp M_u Ψ Φ b φ_w) u := by
  rw [expectedFullDinoLoss_apply, ouuDinoH01SqRisk_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ fullDinoPointwiseLoss_apply _ _ _ _
    _ _ _ _ _)

/-- Exact Pythagorean decomposition of `ouuDinoH01SqRisk` on `mrnoOp` into
`expectedReducedDinoLoss` plus the parameter-independent integrated orthogonal residual. -/
theorem ouuDinoH01SqRisk_mrnoOp_eq_expectedReducedDinoLoss_add
    (ν_m : Measure (EuclideanSpace ℝ (Fin d_M))) (ν_z : Measure (EuclideanSpace ℝ (Fin d_Z)))
    {φ_w : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin d_Z) → EuclideanSpace ℝ (Fin r_U)}
    (u : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Z) → Matrix.WeightedEuclidean M_u)
    (hΦ : IsWeightedOrthonormal M_u Φ)
    (hdiff : ∀ᵐ p ∂(ν_m.prod ν_z), DifferentiableAt ℝ (φ_w (rbReduceParam Ψ p.1)) p.2)
    (hint_red : Integrable (fun p ↦ reducedDinoPointwiseLoss M_u Ψ Φ b φ_w p.1 p.2 (u p.1 p.2)
      (fderiv ℝ (u p.1) p.2)) (ν_m.prod ν_z))
    (hint_orth : Integrable (fun p ↦ dinoOrthogonalResidual M_u Φ b (u p.1 p.2)
      (fderiv ℝ (u p.1) p.2)) (ν_m.prod ν_z)) :
    ouuDinoH01SqRisk ν_m ν_z (mrnoOp M_u Ψ Φ b φ_w) u =
      expectedReducedDinoLoss M_u Ψ Φ b ν_m ν_z φ_w u +
        ∫ p, dinoOrthogonalResidual M_u Φ b (u p.1 p.2) (fderiv ℝ (u p.1) p.2) ∂(ν_m.prod ν_z) := by
  rw [← expectedFullDinoLoss_eq_ouuDinoH01SqRisk]
  exact expectedFullDinoLoss_eq_add_residual M_u ν_m ν_z u hΦ b hdiff hint_red hint_orth

/-- Equivalence between minimizing `ouuDinoH01SqRisk` over `mrnoOp` network parameters `w ∈ S` and
minimizing `expectedReducedDinoLoss` over `S`. -/
theorem isMinOn_ouuDinoH01SqRisk_mrnoOp_iff {W : Type*} {S : Set W}
    {φ : W → EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin d_Z) → EuclideanSpace ℝ (Fin r_U)}
    {w_star : W}
    (ν_m : Measure (EuclideanSpace ℝ (Fin d_M))) (ν_z : Measure (EuclideanSpace ℝ (Fin d_Z)))
    (u : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Z) → Matrix.WeightedEuclidean M_u)
    (hΦ : IsWeightedOrthonormal M_u Φ) (hw_star : w_star ∈ S)
    (hdiff : ∀ w ∈ S, ∀ᵐ p ∂(ν_m.prod ν_z), DifferentiableAt ℝ (φ w (rbReduceParam Ψ p.1)) p.2)
    (hint_red : ∀ w ∈ S, Integrable (fun p ↦ reducedDinoPointwiseLoss M_u Ψ Φ b (φ w) p.1 p.2
      (u p.1 p.2) (fderiv ℝ (u p.1) p.2)) (ν_m.prod ν_z))
    (hint_orth : Integrable (fun p ↦ dinoOrthogonalResidual M_u Φ b (u p.1 p.2)
      (fderiv ℝ (u p.1) p.2)) (ν_m.prod ν_z)) :
    IsMinOn (fun w ↦ ouuDinoH01SqRisk ν_m ν_z (mrnoOp M_u Ψ Φ b (φ w)) u) S w_star ↔
      IsMinOn (fun w ↦ expectedReducedDinoLoss M_u Ψ Φ b ν_m ν_z (φ w) u) S w_star := by
  simp_rw [← expectedFullDinoLoss_eq_ouuDinoH01SqRisk]
  exact isMinOn_expectedDinoLoss_iff M_u ν_m ν_z u hΦ b hw_star hdiff hint_red hint_orth

/-- Pointwise control-gradient error bound for `mrnoOp` controlled directly by the square root of
the sum of `reducedDinoPointwiseLoss` and `dinoOrthogonalResidual`. -/
theorem norm_fderiv_mrnoOp_comp_sub_le {Q : Matrix.WeightedEuclidean M_u → ℝ} {L_Q : ℝ≥0}
    (hΦ : IsWeightedOrthonormal M_u Φ) (hQ_diff : Differentiable ℝ Q)
    (hQ_lip : LipschitzWith L_Q (fderiv ℝ Q))
    {u : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Z) → Matrix.WeightedEuclidean M_u}
    {φ_w : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin d_Z) → EuclideanSpace ℝ (Fin r_U)}
    {m : EuclideanSpace ℝ (Fin d_M)} {z : EuclideanSpace ℝ (Fin d_Z)}
    (hu : DifferentiableAt ℝ (u m) z) (hφ : DifferentiableAt ℝ (φ_w (rbReduceParam Ψ m)) z) :
    ‖fderiv ℝ (fun z' ↦ Q (u m z')) z -
        fderiv ℝ (fun z' ↦ Q (mrnoOp M_u Ψ Φ b φ_w m z')) z‖ ≤
      ((L_Q : ℝ) * ‖fderiv ℝ (u m) z‖ + ‖fderiv ℝ Q (mrnoOp M_u Ψ Φ b φ_w m z)‖) *
        Real.sqrt (reducedDinoPointwiseLoss M_u Ψ Φ b φ_w m z (u m z) (fderiv ℝ (u m) z) +
          dinoOrthogonalResidual M_u Φ b (u m z) (fderiv ℝ (u m) z)) := by
  let _ : CompleteSpace (Matrix.WeightedEuclidean M_u) :=
    FiniteDimensional.completeSpace ℝ (Matrix.WeightedEuclidean M_u)
  have hhs := norm_fderiv_comp_sub_le_hilbertSchmidt_of_finiteDimensional hQ_diff hQ_lip hu
    (differentiableAt_mrnoOp M_u (Φ := Φ) (b := b) hφ)
  have hsym : (fderiv ℝ (u m) z - fderiv ℝ (mrnoOp M_u Ψ Φ b φ_w m) z).hilbertSchmidtNorm =
      (fderiv ℝ (mrnoOp M_u Ψ Φ b φ_w m) z - fderiv ℝ (u m) z).hilbertSchmidtNorm := by
    have hneg : fderiv ℝ (u m) z - fderiv ℝ (mrnoOp M_u Ψ Φ b φ_w m) z =
        (-1 : ℝ) • (fderiv ℝ (mrnoOp M_u Ψ Φ b φ_w m) z - fderiv ℝ (u m) z) := by ext v; simp
    rw [hneg, ContinuousLinearMap.hilbertSchmidtNorm_smul]; simp
  let E_st := ‖mrnoOp M_u Ψ Φ b φ_w m z - u m z‖
  let E_jac := (fderiv ℝ (mrnoOp M_u Ψ Φ b φ_w m) z - fderiv ℝ (u m) z).hilbertSchmidtNorm
  let S_tot := reducedDinoPointwiseLoss M_u Ψ Φ b φ_w m z (u m z) (fderiv ℝ (u m) z) +
    dinoOrthogonalResidual M_u Φ b (u m z) (fderiv ℝ (u m) z)
  have hfull : E_st ^ 2 + E_jac ^ 2 = S_tot := by
    rw [← fullDinoPointwiseLoss_apply M_u Ψ Φ b φ_w m z (u m z) (fderiv ℝ (u m) z)]
    exact fullDinoPointwiseLoss_eq_add_residual M_u hΦ b (u m z) hφ (fderiv ℝ (u m) z)
  have hst_nn : 0 ≤ E_st := norm_nonneg _
  have hjac_nn : 0 ≤ E_jac := ContinuousLinearMap.hilbertSchmidtNorm_nonneg _
  have hst_le : E_st ≤ Real.sqrt S_tot := by
    rw [← Real.sqrt_sq hst_nn]
    exact Real.sqrt_le_sqrt (hfull ▸ le_add_of_nonneg_right (sq_nonneg E_jac))
  have hjac_le : E_jac ≤ Real.sqrt S_tot := by
    rw [← Real.sqrt_sq hjac_nn]
    exact Real.sqrt_le_sqrt (hfull ▸ le_add_of_nonneg_left (sq_nonneg E_st))
  rw [norm_sub_rev (u m z), hsym] at hhs
  exact hhs.trans ((by gcongr : (L_Q : ℝ) * ‖fderiv ℝ (u m) z‖ * E_st +
      ‖fderiv ℝ Q (mrnoOp M_u Ψ Φ b φ_w m z)‖ * E_jac ≤
    (L_Q : ℝ) * ‖fderiv ℝ (u m) z‖ * Real.sqrt S_tot +
      ‖fderiv ℝ Q (mrnoOp M_u Ψ Φ b φ_w m z)‖ * Real.sqrt S_tot).trans_eq (by ring))
end MrnoRiskBridges

section ProjectedSensitivityBridge

/-- End-to-end forward reduced control Jacobian formula `-(Φᵀ * M_u * A⁻¹ * B)` derived directly
from `IsWellPosedPDE R u` via the Banach-space implicit function theorem. -/
theorem reducedControlJacobian_eq_of_wellPosedPDE {d_U r_U d_Z : ℕ} {M : Type*}
    (M_u : Matrix (Fin d_U) (Fin d_U) ℝ) [Fact M_u.PosDef] (Φ : Matrix (Fin d_U) (Fin r_U) ℝ)
    {R : Matrix.WeightedEuclidean M_u × M × EuclideanSpace ℝ (Fin d_Z) →
      StrongDual ℝ (Matrix.WeightedEuclidean M_u)}
    {u : M → EuclideanSpace ℝ (Fin d_Z) → Matrix.WeightedEuclidean M_u} {m : M}
    {z : EuclideanSpace ℝ (Fin d_Z)}
    {R' : Matrix.WeightedEuclidean M_u × EuclideanSpace ℝ (Fin d_Z) →L[ℝ]
      StrongDual ℝ (Matrix.WeightedEuclidean M_u)}
    (L_u : Matrix.WeightedEuclidean M_u ≃L[ℝ] StrongDual ℝ (Matrix.WeightedEuclidean M_u))
    {A : Matrix (Fin d_U) (Fin d_U) ℝ} {B : Matrix (Fin d_U) (Fin d_Z) ℝ}
    (hWP : IsWellPosedPDE R u) (hA : IsUnit A.det)
    (hR : HasStrictFDerivAt
      (fun p : Matrix.WeightedEuclidean M_u × EuclideanSpace ℝ (Fin d_Z) ↦ R (p.1, m, p.2))
      R' (u m z, z))
    (hL_u : L_u.toContinuousLinearMap =
      R'.comp (.inl ℝ (Matrix.WeightedEuclidean M_u) (EuclideanSpace ℝ (Fin d_Z))))
    (hA_eq :
      (InnerProductSpace.toDual ℝ (Matrix.WeightedEuclidean M_u)).symm.toContinuousLinearMap.comp
        L_u.toContinuousLinearMap = Matrix.toWeightedCLM M_u A)
    (hB_eq : weightedClmMatrix M_u
      ((InnerProductSpace.toDual ℝ (Matrix.WeightedEuclidean M_u)).symm.toContinuousLinearMap.comp
        (R'.comp (.inr ℝ (Matrix.WeightedEuclidean M_u) (EuclideanSpace ℝ (Fin d_Z))))) = B) :
    reducedControlJacobian M_u Φ (fderiv ℝ (u m) z) = -(Φᵀ * M_u * A⁻¹ * B) := by
  let _ : CompleteSpace (Matrix.WeightedEuclidean M_u) :=
    FiniteDimensional.completeSpace ℝ (Matrix.WeightedEuclidean M_u)
  have hsol : fderiv ℝ (u m) z =
      -L_u.symm.toContinuousLinearMap.comp
        (R'.comp (.inr ℝ (Matrix.WeightedEuclidean M_u) (EuclideanSpace ℝ (Fin d_Z)))) :=
    (hWP.hasStrictFDerivAt_solution L_u hR hL_u).hasFDerivAt.fderiv
  let J_R : EuclideanSpace ℝ (Fin d_Z) →L[ℝ] Matrix.WeightedEuclidean M_u :=
    (InnerProductSpace.toDual ℝ (Matrix.WeightedEuclidean M_u)).symm.toContinuousLinearMap.comp
      (R'.comp (.inr ℝ (Matrix.WeightedEuclidean M_u) (EuclideanSpace ℝ (Fin d_Z))))
  have hlin : (Matrix.toWeightedCLM M_u A).comp (fderiv ℝ (u m) z) + J_R = 0 := by
    ext δz
    simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, hsol, neg_apply, map_neg, J_R]
    have hcomp := DFunLike.congr_fun hA_eq (L_u.symm (R' (0, δz)))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at hcomp
    simp only [ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe, hcomp, neg_add_cancel]
  rw [reducedControlJacobian_implicit_eq M_u Φ hA hlin, hB_eq]

/-- End-to-end adjoint reduced control Jacobian formula `-(P_adjᵀ * B)` derived directly from
`IsWellPosedPDE R u` via the Banach-space implicit function theorem and adjoint state equation
`Aᵀ * P_adj = M_u * Φ`. -/
theorem reducedControlJacobian_adjoint_eq_of_wellPosedPDE {d_U r_U d_Z : ℕ} {M : Type*}
    (M_u : Matrix (Fin d_U) (Fin d_U) ℝ) [Fact M_u.PosDef] (Φ : Matrix (Fin d_U) (Fin r_U) ℝ)
    {R : Matrix.WeightedEuclidean M_u × M × EuclideanSpace ℝ (Fin d_Z) →
      StrongDual ℝ (Matrix.WeightedEuclidean M_u)}
    {u : M → EuclideanSpace ℝ (Fin d_Z) → Matrix.WeightedEuclidean M_u} {m : M}
    {z : EuclideanSpace ℝ (Fin d_Z)}
    {R' : Matrix.WeightedEuclidean M_u × EuclideanSpace ℝ (Fin d_Z) →L[ℝ]
      StrongDual ℝ (Matrix.WeightedEuclidean M_u)}
    (L_u : Matrix.WeightedEuclidean M_u ≃L[ℝ] StrongDual ℝ (Matrix.WeightedEuclidean M_u))
    {A : Matrix (Fin d_U) (Fin d_U) ℝ} {B : Matrix (Fin d_U) (Fin d_Z) ℝ}
    {P_adj : Matrix (Fin d_U) (Fin r_U) ℝ}
    (hWP : IsWellPosedPDE R u) (hA : IsUnit A.det)
    (hR : HasStrictFDerivAt
      (fun p : Matrix.WeightedEuclidean M_u × EuclideanSpace ℝ (Fin d_Z) ↦ R (p.1, m, p.2))
      R' (u m z, z))
    (hL_u : L_u.toContinuousLinearMap =
      R'.comp (.inl ℝ (Matrix.WeightedEuclidean M_u) (EuclideanSpace ℝ (Fin d_Z))))
    (hA_eq :
      (InnerProductSpace.toDual ℝ (Matrix.WeightedEuclidean M_u)).symm.toContinuousLinearMap.comp
        L_u.toContinuousLinearMap = Matrix.toWeightedCLM M_u A)
    (hB_eq : weightedClmMatrix M_u
      ((InnerProductSpace.toDual ℝ (Matrix.WeightedEuclidean M_u)).symm.toContinuousLinearMap.comp
        (R'.comp (.inr ℝ (Matrix.WeightedEuclidean M_u) (EuclideanSpace ℝ (Fin d_Z))))) = B)
    (hadj : Aᵀ * P_adj = M_u * Φ) :
    reducedControlJacobian M_u Φ (fderiv ℝ (u m) z) = -(P_adjᵀ * B) := by
  rw [reducedControlJacobian_eq_of_wellPosedPDE M_u Φ L_u hWP hA hR hL_u hA_eq hB_eq,
    reducedControlJacobian_adjoint_eq (Fact.out : M_u.PosDef) Φ hA B hadj]

end ProjectedSensitivityBridge

/-! ### 2. Smoothed SAA CVaR Surrogate Gradient Error Bound -/

/-- Global `3 / (2 * ε)`-Lipschitz continuity of `deriv (smoothedPosPart ε)` for `ε > 0`. -/
theorem lipschitzWith_deriv_smoothedPosPart {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (NNReal.mk (3 / (2 * ε)) (by positivity)) (deriv (smoothedPosPart ε)) := by
  have hc2 := contDiff_two_smoothedPosPart hε
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv] at hc2
  refine lipschitzWith_of_nnNorm_deriv_le (hc2.2.2.differentiable one_ne_zero) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mk,
    Real.norm_of_nonneg (deriv_deriv_smoothedPosPart_nonneg hε x), deriv_deriv_smoothedPosPart hε]
  split_ifs with h0 hlt
  · positivity
  · linarith [show 3 / (2 * ε) - (6 * x / ε ^ 2 - 6 * x ^ 2 / ε ^ 3) =
        6 * (x - ε / 2) ^ 2 / ε ^ 3 by field_simp [hε.ne']; ring,
      show 0 ≤ 6 * (x - ε / 2) ^ 2 / ε ^ 3 by positivity]
  · positivity

/-- Fréchet derivative of `z' ↦ saaSmoothedCvarCost samples β ε Q u P z' t` with respect to `z`. -/
theorem fderiv_saaSmoothedCvarCost {U M Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {N : ℕ} (samples : Fin N → M) {β ε : ℝ} (hε : 0 < ε)
    {Q : U → ℝ} {u : M → Z → U} {P : Z → ℝ} {z : Z} (t : ℝ)
    (hP : DifferentiableAt ℝ P z) (hQ : ∀ i, DifferentiableAt ℝ Q (u (samples i) z))
    (hu : ∀ i, DifferentiableAt ℝ (u (samples i)) z) :
    fderiv ℝ (fun z' ↦ saaSmoothedCvarCost samples β ε Q u P z' t) z =
      (N : ℝ)⁻¹ • ∑ i, ((1 - β)⁻¹ * deriv (smoothedPosPart ε) (Q (u (samples i) z) - t)) •
        ((fderiv ℝ Q (u (samples i) z)).comp (fderiv ℝ (u (samples i)) z)) + fderiv ℝ P z := by
  have hsm := (contDiff_two_smoothedPosPart hε).differentiable (by decide)
  let g : ℝ → ℝ := fun y ↦ (1 - β)⁻¹ * smoothedPosPart ε (y - t)
  have hg : ∀ i, HasDerivAt g
      ((1 - β)⁻¹ * deriv (smoothedPosPart ε) (Q (u (samples i) z) - t)) (Q (u (samples i) z)) :=
    fun i ↦ by simpa [g, mul_one] using ((hsm (Q (u (samples i) z) - t)).hasDerivAt.comp
      (Q (u (samples i) z)) ((hasDerivAt_id (Q (u (samples i) z))).sub_const t)).const_mul (1 - β)⁻¹
  have hsaa := hasFDerivAt_saaShapedRisk (samples := samples) (f := g)
    hg (fun i ↦ (hQ i).hasFDerivAt) (fun i ↦ (hu i).hasFDerivAt)
  rw [show (fun z' ↦ saaSmoothedCvarCost samples β ε Q u P z' t) =
      fun z' ↦ t + saaShapedRisk samples g Q u z' + P z' by
    ext z'; simp [saaSmoothedCvarCost_apply, saaShapedRisk_apply, g]]
  exact (((hasFDerivAt_const t z).add hsaa).add hP.hasFDerivAt).fderiv.trans (by simp)

/-- Explicit upper bound on the control-gradient error of `saaSmoothedCvarCost` between `u` and a
surrogate `u_w`, in which `fderiv ℝ P z` cancels and the error is governed by sample-averaged state
and control-Jacobian errors. -/
theorem norm_fderiv_saaSmoothedCvarCost_sub_le {U M Z : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {N : ℕ} (samples : Fin N → M)
    {β ε : ℝ} (hβ : β ∈ Ico 0 1) (hε : 0 < ε) (t : ℝ) {P : Z → ℝ} {Q : U → ℝ} {L_Q : ℝ≥0}
    {u u_w : M → Z → U} {z : Z} (hP : DifferentiableAt ℝ P z) (hQ_diff : Differentiable ℝ Q)
    (hQ_lip : LipschitzWith L_Q (fderiv ℝ Q))
    (hu : ∀ i, DifferentiableAt ℝ (u (samples i)) z)
    (hu_w : ∀ i, DifferentiableAt ℝ (u_w (samples i)) z) :
    ‖fderiv ℝ (fun z' ↦ saaSmoothedCvarCost samples β ε Q u P z' t) z -
        fderiv ℝ (fun z' ↦ saaSmoothedCvarCost samples β ε Q u_w P z' t) z‖ ≤
      (N : ℝ)⁻¹ * (1 - β)⁻¹ * ∑ i,
        (((3 / (2 * ε)) * ‖fderiv ℝ Q (u (samples i) z)‖ *
            (‖fderiv ℝ Q (u (samples i) z)‖ +
              (L_Q : ℝ) * ‖u (samples i) z - u_w (samples i) z‖) + (L_Q : ℝ)) *
          ‖fderiv ℝ (u (samples i)) z‖ * ‖u (samples i) z - u_w (samples i) z‖ +
        ‖fderiv ℝ Q (u_w (samples i) z)‖ *
          ‖fderiv ℝ (u (samples i)) z - fderiv ℝ (u_w (samples i)) z‖) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  rw [fderiv_saaSmoothedCvarCost samples hε t hP (fun i ↦ hQ_diff _) hu,
    fderiv_saaSmoothedCvarCost samples hε t hP (fun i ↦ hQ_diff _) hu_w,
    add_sub_add_right_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)), mul_assoc, Finset.mul_sum]
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  set m_i := samples i
  set s₁ := deriv (smoothedPosPart ε) (Q (u m_i z) - t)
  set s₂ := deriv (smoothedPosPart ε) (Q (u_w m_i z) - t)
  set G₁ := (fderiv ℝ Q (u m_i z)).comp (fderiv ℝ (u m_i) z)
  set G₂ := (fderiv ℝ Q (u_w m_i z)).comp (fderiv ℝ (u_w m_i) z)
  have hsplit : ((1 - β)⁻¹ * s₁) • G₁ - ((1 - β)⁻¹ * s₂) • G₂ =
      (1 - β)⁻¹ • ((s₁ - s₂) • G₁ + s₂ • (G₁ - G₂)) := by
    ext v; simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add,
      Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsplit, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1β.le)]
  gcongr
  have hs_lip : |s₁ - s₂| ≤ (3 / (2 * ε)) * |Q (u m_i z) - Q (u_w m_i z)| := by
    simpa [s₁, s₂, Real.dist_eq, NNReal.coe_mk, sub_sub_sub_cancel_right] using
      (lipschitzWith_deriv_smoothedPosPart hε).dist_le_mul (Q (u m_i z) - t) (Q (u_w m_i z) - t)
  have hQ_mv : |Q (u m_i z) - Q (u_w m_i z)| ≤
      (‖fderiv ℝ Q (u m_i z)‖ + (L_Q : ℝ) * ‖u m_i z - u_w m_i z‖) * ‖u m_i z - u_w m_i z‖ := by
    let M_Q : ℝ := ‖fderiv ℝ Q (u m_i z)‖ + (L_Q : ℝ) * ‖u m_i z - u_w m_i z‖
    have hseg : ∀ y ∈ segment ℝ (u_w m_i z) (u m_i z), ‖fderiv ℝ Q y‖ ≤ M_Q := by
      rintro y ⟨a, b, ha, hb, hab, rfl⟩
      have heq : u m_i z - (a • u_w m_i z + b • u m_i z) = a • (u m_i z - u_w m_i z) := by
        nth_rw 1 [show u m_i z = a • u m_i z + b • u m_i z by rw [← add_smul, hab, one_smul]]
        rw [smul_sub]; abel
      have hy_dist : ‖u m_i z - (a • u_w m_i z + b • u m_i z)‖ ≤ ‖u m_i z - u_w m_i z‖ := by
        rw [heq, norm_smul, Real.norm_of_nonneg ha]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      have hlip_y : ‖fderiv ℝ Q (a • u_w m_i z + b • u m_i z) - fderiv ℝ Q (u m_i z)‖ ≤
          (L_Q : ℝ) * ‖u m_i z - (a • u_w m_i z + b • u m_i z)‖ := by
        rw [norm_sub_rev]
        simpa [dist_eq_norm] using hQ_lip.dist_le_mul (u m_i z) (a • u_w m_i z + b • u m_i z)
      exact (norm_le_insert' _ _).trans (add_le_add_right
        (hlip_y.trans (mul_le_mul_of_nonneg_left hy_dist (NNReal.coe_nonneg L_Q))) _)
    simpa [Real.norm_eq_abs, M_Q] using Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := segment ℝ (u_w m_i z) (u m_i z)) (fun y _ ↦ hQ_diff y) hseg
      (convex_segment _ _) (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  have hG_diff : ‖G₁ - G₂‖ ≤
      (L_Q : ℝ) * ‖fderiv ℝ (u m_i) z‖ * ‖u m_i z - u_w m_i z‖ +
        ‖fderiv ℝ Q (u_w m_i z)‖ * ‖fderiv ℝ (u m_i) z - fderiv ℝ (u_w m_i) z‖ := by
    simpa [G₁, G₂, fderiv_surrogate_performance (hQ_diff _) (hu i),
      fderiv_surrogate_performance (hQ_diff _) (hu_w i)] using
      norm_fderiv_comp_sub_le hQ_diff hQ_lip (hu i) (hu_w i)
  have hterm1 : ‖(s₁ - s₂) • G₁‖ ≤
      ((3 / (2 * ε)) * ‖fderiv ℝ Q (u m_i z)‖ *
        (‖fderiv ℝ Q (u m_i z)‖ + (L_Q : ℝ) * ‖u m_i z - u_w m_i z‖)) *
        ‖fderiv ℝ (u m_i) z‖ * ‖u m_i z - u_w m_i z‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hs_lip.trans (mul_le_mul_of_nonneg_left hQ_mv (by positivity)))
      (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hterm2 : ‖s₂ • (G₁ - G₂)‖ ≤
      (L_Q : ℝ) * ‖fderiv ℝ (u m_i) z‖ * ‖u m_i z - u_w m_i z‖ +
        ‖fderiv ℝ Q (u_w m_i z)‖ * ‖fderiv ℝ (u m_i) z - fderiv ℝ (u_w m_i) z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (deriv_smoothedPosPart_nonneg hε _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (deriv_smoothedPosPart_le_one hε _)).trans hG_diff
  exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-! ### 3. Multi-Dimensional Elliptic PDE OUU Joint Non-Vacuity Benchmark -/

/-- Non-identity symmetric positive-definite mass matrix `diag(2, 1, 1)` on the 3D state space. -/
def ellipticBenchmarkMass : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 1]

/-- Positive definiteness of `ellipticBenchmarkMass`. -/
theorem ellipticBenchmarkMass_posDef : ellipticBenchmarkMass.PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> simp

/-- `Fact` instance witnessing positive definiteness of `ellipticBenchmarkMass`. -/
instance instFactPosDefEllipticBenchmarkMass : Fact ellipticBenchmarkMass.PosDef :=
  ⟨ellipticBenchmarkMass_posDef⟩

/-- Rank-2 (`r_U = 2 < 3 = d_U`) `ellipticBenchmarkMass`-orthonormal reduced state basis matrix. -/
noncomputable def ellipticBenchmarkBasis : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (Real.sqrt 2)⁻¹ else if i = 1 ∧ j = 1 then 1 else 0

/-- Rank-1 (`r_M = 1 < 2 = d_M`) parameter encoder matrix projecting onto the first coordinate. -/
def ellipticBenchmarkEncoder : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Target state `(1, 1, 1)` in `Matrix.WeightedEuclidean ellipticBenchmarkMass`. -/
noncomputable def ellipticBenchmarkTarget : Matrix.WeightedEuclidean ellipticBenchmarkMass :=
  Matrix.toWeightedEuclidean ![1, 1, 1]

/-- Quadratic tracking performance functional `(1 / 2) * ‖v - ellipticBenchmarkTarget‖ ^ 2`. -/
noncomputable def ellipticBenchmarkTracking
    (v : Matrix.WeightedEuclidean ellipticBenchmarkMass) : ℝ :=
  (1 / 2 : ℝ) * ‖v - ellipticBenchmarkTarget‖ ^ 2

/-- Pointwise evaluation of `ellipticBenchmarkTracking`. -/
@[simp, grind =]
theorem ellipticBenchmarkTracking_apply (v : Matrix.WeightedEuclidean ellipticBenchmarkMass) :
    ellipticBenchmarkTracking v = (1 / 2 : ℝ) * ‖v - ellipticBenchmarkTarget‖ ^ 2 := by rfl

/-- Parameter-dependent 3D elliptic-type PDE residual in `StrongDual ℝ` with bounded strictly
positive stiffness coefficients `2 + sin(m₀)`, `2 + cos(m₁)`, and `3 + sin(m₀)`. -/
noncomputable def ellipticBenchmarkResidual
    (p : Matrix.WeightedEuclidean ellipticBenchmarkMass ×
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    StrongDual ℝ (Matrix.WeightedEuclidean ellipticBenchmarkMass) :=
  let u := Matrix.ofWeightedEuclidean p.1; let m := p.2.1.ofLp; let z := p.2.2.ofLp
  innerSL ℝ (Matrix.toWeightedEuclidean
    ![(1 / 2 : ℝ) * ((2 + Real.sin (m 0)) * u 0 - z 0),
      (2 + Real.cos (m 1)) * u 1 - z 1, (3 + Real.sin (m 0)) * u 2 - (z 0 + z 1)])

/-- Explicit smooth solution operator `u(m, z)` of `ellipticBenchmarkResidual (u, m, z) = 0`. -/
noncomputable def ellipticBenchmarkSolution
    (m : EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) :
    Matrix.WeightedEuclidean ellipticBenchmarkMass :=
  Matrix.toWeightedEuclidean
    ![z.ofLp 0 / (2 + Real.sin (m.ofLp 0)), z.ofLp 1 / (2 + Real.cos (m.ofLp 1)),
      (z.ofLp 0 + z.ofLp 1) / (3 + Real.sin (m.ofLp 0))]

/-- Non-degenerate 2D standard Gaussian parameter measure on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ellipticBenchmarkParamMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map (WithLp.toLp 2)

/-- `ellipticBenchmarkParamMeasure` is a probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
instance instIsProbabilityMeasureEllipticBenchmarkParamMeasure :
    IsProbabilityMeasure ellipticBenchmarkParamMeasure :=
  (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_toLp 2 _).aemeasurable).mpr inferInstance

/-- `ellipticBenchmarkBasis` is `ellipticBenchmarkMass`-orthonormal (`Φᵀ M_u Φ = 1`). -/
theorem isWeightedOrthonormal_ellipticBenchmarkBasis :
    IsWeightedOrthonormal ellipticBenchmarkMass ellipticBenchmarkBasis := by
  have hsq : ((Real.sqrt 2)⁻¹ : ℝ) * 2 * (Real.sqrt 2)⁻¹ = 1 := by
    linarith [show (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]]
  rw [isWeightedOrthonormal_iff]; ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
    ellipticBenchmarkBasis, ellipticBenchmarkMass]
  fin_cases i <;> fin_cases j
  · simpa using hsq
  · simp
  · simp
  · simp

private lemma hasFDerivAt_ellipticBenchmarkTracking
    (v : Matrix.WeightedEuclidean ellipticBenchmarkMass) :
    HasFDerivAt ellipticBenchmarkTracking (innerSL ℝ (v - ellipticBenchmarkTarget)) v := by
  have hsq : HasFDerivAt (fun y : Matrix.WeightedEuclidean ellipticBenchmarkMass ↦
      ‖y - ellipticBenchmarkTarget‖ ^ 2) ((2 : ℝ) • innerSL ℝ (v - ellipticBenchmarkTarget)) v := by
    simpa [two_smul] using ((hasFDerivAt_id v).sub_const ellipticBenchmarkTarget).norm_sq
  have hmul := hsq.const_mul (1 / 2 : ℝ)
  change HasFDerivAt ellipticBenchmarkTracking _ v at hmul
  exact hmul.congr_fderiv (by ext w; simp)

/-- Smooth Fréchet differentiability of `ellipticBenchmarkTracking`. -/
theorem differentiable_ellipticBenchmarkTracking :
    Differentiable ℝ ellipticBenchmarkTracking := fun v ↦
  (hasFDerivAt_ellipticBenchmarkTracking v).differentiableAt

/-- Explicit Fréchet derivative `fderiv ℝ ellipticBenchmarkTracking v = innerSL ℝ (v - target)`. -/
@[simp, grind =]
theorem fderiv_ellipticBenchmarkTracking (v : Matrix.WeightedEuclidean ellipticBenchmarkMass) :
    fderiv ℝ ellipticBenchmarkTracking v = innerSL ℝ (v - ellipticBenchmarkTarget) :=
  (hasFDerivAt_ellipticBenchmarkTracking v).fderiv

/-- `1`-Lipschitz continuity of `fderiv ℝ ellipticBenchmarkTracking`. -/
theorem lipschitzWith_fderiv_ellipticBenchmarkTracking :
    LipschitzWith 1 (fderiv ℝ ellipticBenchmarkTracking) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro u v
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, fderiv_ellipticBenchmarkTracking,
    fderiv_ellipticBenchmarkTracking, ← map_sub, sub_sub_sub_cancel_right, innerSL_apply_norm]

/-- Well-posedness of `ellipticBenchmarkResidual` with unique solution
`ellipticBenchmarkSolution`. -/
theorem isWellPosedPDE_ellipticBenchmark :
    IsWellPosedPDE ellipticBenchmarkResidual ellipticBenchmarkSolution := by
  rw [isWellPosedPDE_iff]; intro m z v
  have hs0 : 0 < 2 + Real.sin (m.ofLp 0) := by linarith [Real.neg_one_le_sin (m.ofLp 0)]
  have hc1 : 0 < 2 + Real.cos (m.ofLp 1) := by linarith [Real.neg_one_le_cos (m.ofLp 1)]
  have hs2 : 0 < 3 + Real.sin (m.ofLp 0) := by linarith [Real.neg_one_le_sin (m.ofLp 0)]
  let rVec : Fin 3 → ℝ :=
    ![(1 / 2 : ℝ) * ((2 + Real.sin (m.ofLp 0)) * Matrix.ofWeightedEuclidean v 0 - z.ofLp 0),
      (2 + Real.cos (m.ofLp 1)) * Matrix.ofWeightedEuclidean v 1 - z.ofLp 1,
      (3 + Real.sin (m.ofLp 0)) * Matrix.ofWeightedEuclidean v 2 - (z.ofLp 0 + z.ofLp 1)]
  change innerSL ℝ (Matrix.toWeightedEuclidean rVec) = 0 ↔ v = ellipticBenchmarkSolution m z
  have hinj : innerSL ℝ (Matrix.toWeightedEuclidean (P := ellipticBenchmarkMass) rVec) = 0 ↔
      Matrix.toWeightedEuclidean (P := ellipticBenchmarkMass) rVec = 0 := by
    rw [← map_zero (innerSL ℝ (E := Matrix.WeightedEuclidean ellipticBenchmarkMass))]
    exact innerSL_inj
  rw [hinj, Matrix.weightedEuclidean_ext_iff, Matrix.weightedEuclidean_ext_iff,
    Matrix.ofWeightedEuclidean_toWeightedEuclidean, map_zero, ellipticBenchmarkSolution,
    Matrix.ofWeightedEuclidean_toWeightedEuclidean]
  refine ⟨fun hr ↦ ?_, fun hv ↦ ?_⟩
  · have hr0 := congrFun hr 0; have hr1 := congrFun hr 1; have hr2 := congrFun hr 2
    simp only [rVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply] at hr0 hr1 hr2
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; exact (eq_div_iff hs0.ne').mpr (by linarith)
    · simp only [Fin.mk_one, Matrix.cons_val_one]; exact (eq_div_iff hc1.ne').mpr (by linarith)
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      exact (eq_div_iff hs2.ne').mpr (by linarith)
  · dsimp only [rVec]; rw [hv]; ext i; fin_cases i <;>
      simp [mul_div_cancel₀ _ hs0.ne', mul_div_cancel₀ _ hc1.ne', mul_div_cancel₀ _ hs2.ne']

private noncomputable def ellipticBenchmarkJacMatrix (m : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (2 + Real.sin (m.ofLp 0))⁻¹ | 0, 1 => 0
    | 1, 0 => 0 | 1, 1 => (2 + Real.cos (m.ofLp 1))⁻¹
    | 2, 0 => (3 + Real.sin (m.ofLp 0))⁻¹ | 2, 1 => (3 + Real.sin (m.ofLp 0))⁻¹

private noncomputable def ellipticBenchmarkSolCLM (m : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] Matrix.WeightedEuclidean ellipticBenchmarkMass :=
  (Matrix.toWeightedEuclidean.toLinearMap.comp
    ((Matrix.mulVecLin (ellipticBenchmarkJacMatrix m)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap)).toContinuousLinearMap

private lemma ofWeightedEuclidean_ellipticBenchmarkSolCLM (m z : EuclideanSpace ℝ (Fin 2)) :
    Matrix.ofWeightedEuclidean (ellipticBenchmarkSolCLM m z) =
      ellipticBenchmarkJacMatrix m *ᵥ z.ofLp :=
  Matrix.ofWeightedEuclidean_toWeightedEuclidean _

private lemma ellipticBenchmarkSolution_eq_clm (m z : EuclideanSpace ℝ (Fin 2)) :
    ellipticBenchmarkSolution m z = ellipticBenchmarkSolCLM m z := by
  rw [Matrix.weightedEuclidean_ext_iff, ofWeightedEuclidean_ellipticBenchmarkSolCLM,
    ellipticBenchmarkSolution, Matrix.ofWeightedEuclidean_toWeightedEuclidean]
  ext i; fin_cases i <;>
    simp [ellipticBenchmarkJacMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      div_eq_mul_inv, mul_comm, mul_add]

private lemma integrable_ellipticBenchmarkTracking_solution (z : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun m ↦ ellipticBenchmarkTracking (ellipticBenchmarkSolution m z))
      ellipticBenchmarkParamMeasure := by
  let f : EuclideanSpace ℝ (Fin 2) → (Fin 3 → ℝ) := fun m i ↦
    if i = 0 then z.ofLp 0 / (2 + Real.sin (m.ofLp 0))
    else if i = 1 then z.ofLp 1 / (2 + Real.cos (m.ofLp 1))
    else (z.ofLp 0 + z.ofLp 1) / (3 + Real.sin (m.ofLp 0))
  have hf_eq : (fun m ↦ ellipticBenchmarkSolution m z) =
      fun m ↦ Matrix.toWeightedEuclidean (f m) := by
    ext1 m; rw [Matrix.weightedEuclidean_ext_iff, ellipticBenchmarkSolution,
      Matrix.ofWeightedEuclidean_toWeightedEuclidean,
      Matrix.ofWeightedEuclidean_toWeightedEuclidean]
    ext i; fin_cases i <;> simp [f]
  have hcf : Continuous f := continuous_pi fun i ↦ by
    fin_cases i
    · change Continuous (fun m : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0 / (2 + Real.sin (m.ofLp 0)))
      exact continuous_const.div (continuous_const.add
        (Real.continuous_sin.comp ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))))
        fun m ↦ (by linarith [Real.neg_one_le_sin (m.ofLp 0)] : 0 < 2 + Real.sin (m.ofLp 0)).ne'
    · change Continuous (fun m : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1 / (2 + Real.cos (m.ofLp 1)))
      exact continuous_const.div (continuous_const.add
        (Real.continuous_cos.comp ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))))
        fun m ↦ (by linarith [Real.neg_one_le_cos (m.ofLp 1)] : 0 < 2 + Real.cos (m.ofLp 1)).ne'
    · change Continuous (fun m : EuclideanSpace ℝ (Fin 2) ↦
        (z.ofLp 0 + z.ofLp 1) / (3 + Real.sin (m.ofLp 0)))
      exact continuous_const.div (continuous_const.add
        (Real.continuous_sin.comp ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))))
        fun m ↦ (by linarith [Real.neg_one_le_sin (m.ofLp 0)] : 0 < 3 + Real.sin (m.ofLp 0)).ne'
  have hcont : Continuous (fun m ↦ ellipticBenchmarkTracking (ellipticBenchmarkSolution m z)) :=
    differentiable_ellipticBenchmarkTracking.continuous.comp
      (hf_eq ▸ Matrix.toWeightedEuclidean.toContinuousLinearEquiv.continuous.comp hcf)
  let Bz : ℝ := |z.ofLp 0| + |z.ofLp 1|; let B_norm : ℝ := 4 * Bz ^ 2
  have hnorm_sq : ∀ m : EuclideanSpace ℝ (Fin 2),
      ‖ellipticBenchmarkSolution m z‖ ^ 2 ≤ B_norm := fun m ↦ by
    have hs0 : 1 ≤ 2 + Real.sin (m.ofLp 0) := by linarith [Real.neg_one_le_sin (m.ofLp 0)]
    have hc1 : 1 ≤ 2 + Real.cos (m.ofLp 1) := by linarith [Real.neg_one_le_cos (m.ofLp 1)]
    have hs2 : 1 ≤ 3 + Real.sin (m.ofLp 0) := by linarith [Real.neg_one_le_sin (m.ofLp 0)]
    have h0 : |z.ofLp 0 / (2 + Real.sin (m.ofLp 0))| ≤ Bz := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 2 + Real.sin (m.ofLp 0))]
      exact (div_le_self (abs_nonneg _) hs0).trans (le_add_of_nonneg_right (abs_nonneg _))
    have h1 : |z.ofLp 1 / (2 + Real.cos (m.ofLp 1))| ≤ Bz := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 2 + Real.cos (m.ofLp 1))]
      exact (div_le_self (abs_nonneg _) hc1).trans (le_add_of_nonneg_left (abs_nonneg _))
    have h2 : |(z.ofLp 0 + z.ofLp 1) / (3 + Real.sin (m.ofLp 0))| ≤ Bz := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 3 + Real.sin (m.ofLp 0))]
      exact (div_le_self (abs_nonneg _) hs2).trans (abs_add_le _ _)
    have hsq0 := sq_abs (z.ofLp 0 / (2 + Real.sin (m.ofLp 0))) ▸
      pow_le_pow_left₀ (abs_nonneg _) h0 2
    have hsq1 := sq_abs (z.ofLp 1 / (2 + Real.cos (m.ofLp 1))) ▸
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsq2 := sq_abs ((z.ofLp 0 + z.ofLp 1) / (3 + Real.sin (m.ofLp 0))) ▸
      pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [Matrix.norm_sq_weightedEuclidean_apply, ellipticBenchmarkSolution,
      Matrix.ofWeightedEuclidean_toWeightedEuclidean]
    simp only [ellipticBenchmarkMass, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    dsimp only [B_norm]; nlinarith
  let B_Q : ℝ := (Real.sqrt B_norm + ‖ellipticBenchmarkTarget‖) ^ 2
  refine Integrable.of_bound hcont.aestronglyMeasurable B_Q (Filter.Eventually.of_forall fun m ↦ ?_)
  have hu_le : ‖ellipticBenchmarkSolution m z‖ ≤ Real.sqrt B_norm := by
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (hnorm_sq m)
  have hsub := (norm_sub_le (ellipticBenchmarkSolution m z) ellipticBenchmarkTarget).trans
    (add_le_add hu_le le_rfl)
  rw [Real.norm_of_nonneg (by rw [ellipticBenchmarkTracking_apply]; positivity),
    ellipticBenchmarkTracking_apply]
  have hsq_le := pow_le_pow_left₀ (norm_nonneg _) hsub 2
  have hsq_nn := sq_nonneg ‖ellipticBenchmarkSolution m z - ellipticBenchmarkTarget‖
  dsimp only [B_Q]; linarith

/-- Exact linearized PDE state operator $\partial_u R(u, 0, z)$ of `ellipticBenchmarkResidual` at
`m₀ = 0`, mapping `v ↦ innerSL ℝ (toWeightedEuclidean ![v 0, 3 * v 1, 3 * v 2])`. -/
noncomputable def ellipticBenchmarkStateEquiv :
    Matrix.WeightedEuclidean ellipticBenchmarkMass ≃L[ℝ]
      StrongDual ℝ (Matrix.WeightedEuclidean ellipticBenchmarkMass) :=
  let fwd : Matrix.WeightedEuclidean ellipticBenchmarkMass →ₗ[ℝ]
      Matrix.WeightedEuclidean ellipticBenchmarkMass :=
    Matrix.toWeightedEuclidean.toLinearMap.comp
      ((Matrix.mulVecLin (Matrix.diagonal ![1, 3, 3])).comp
        Matrix.ofWeightedEuclidean.toLinearMap)
  let inv : Matrix.WeightedEuclidean ellipticBenchmarkMass →ₗ[ℝ]
      Matrix.WeightedEuclidean ellipticBenchmarkMass :=
    Matrix.toWeightedEuclidean.toLinearMap.comp
      ((Matrix.mulVecLin (Matrix.diagonal ![1, 1 / 3, 1 / 3])).comp
        Matrix.ofWeightedEuclidean.toLinearMap)
  let eqv : Matrix.WeightedEuclidean ellipticBenchmarkMass ≃ₗ[ℝ]
      Matrix.WeightedEuclidean ellipticBenchmarkMass :=
    LinearEquiv.ofLinearMap fwd inv
      (LinearMap.ext fun v ↦ by
        rw [Matrix.weightedEuclidean_ext_iff]; ext i
        fin_cases i <;> simp [fwd, inv, Matrix.mulVec_diagonal])
      (LinearMap.ext fun v ↦ by
        rw [Matrix.weightedEuclidean_ext_iff]; ext i
        fin_cases i <;> simp [fwd, inv, Matrix.mulVec_diagonal])
  (eqv.trans (InnerProductSpace.toDual ℝ
    (Matrix.WeightedEuclidean ellipticBenchmarkMass)).toLinearEquiv).toContinuousLinearEquiv

/-- Exact linearized PDE control operator $\partial_z R(u, 0, z)$ of `ellipticBenchmarkResidual` at
`m₀ = 0`. -/
noncomputable def ellipticBenchmarkControlDeriv :
    EuclideanSpace ℝ (Fin 2) →L[ℝ]
      StrongDual ℝ (Matrix.WeightedEuclidean ellipticBenchmarkMass) :=
  let Bz : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -(1 / 2 : ℝ) | 0, 1 => 0
      | 1, 0 => 0 | 1, 1 => -1
      | 2, 0 => -1 | 2, 1 => -1
  ((InnerProductSpace.toDual ℝ
      (Matrix.WeightedEuclidean ellipticBenchmarkMass)).toLinearEquiv.toLinearMap.comp
    (Matrix.toWeightedEuclidean.toLinearMap.comp
      ((Matrix.mulVecLin Bz).comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap))).toContinuousLinearMap

private lemma ellipticBenchmarkResidual_zero_eq
    (v : Matrix.WeightedEuclidean ellipticBenchmarkMass) (z : EuclideanSpace ℝ (Fin 2)) :
    ellipticBenchmarkResidual (v, 0, z) =
      ellipticBenchmarkStateEquiv v + ellipticBenchmarkControlDeriv z := by
  have hinner : ∀ a b : Matrix.WeightedEuclidean ellipticBenchmarkMass,
      (InnerProductSpace.toDual ℝ _) a + (InnerProductSpace.toDual ℝ _) b =
        innerSL ℝ (a + b) := fun a b ↦ by ext w; simp
  change innerSL ℝ _ =
    (InnerProductSpace.toDual ℝ _) _ + (InnerProductSpace.toDual ℝ _) _
  rw [hinner]; congr 1
  rw [Matrix.weightedEuclidean_ext_iff]; ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

/-- Joint multi-dimensional non-vacuity of the PDE-constrained OUU, adjoint QoI gradient,
Rockafellar--Uryasev CVaR, Kouri--Surowiec smoothing, MR-DINO gradient error, and reduced-basis
Pythagorean loss theorems on `d_U = 3, d_M = 2, d_Z = 2, r_M = 1, r_U = 2` under
`ellipticBenchmarkParamMeasure` at confidence level `β = 19 / 20` and smoothing `ε = 1 / 100`. -/
theorem ellipticBenchmark_joint_nonvacuity :
    let m₀ : EuclideanSpace ℝ (Fin 2) := 0
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    let P_reg : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 20 : ℝ) * ‖z‖ ^ 2
    let g_u := fderiv ℝ ellipticBenchmarkTracking (ellipticBenchmarkSolution m₀ z₀)
    let φ_param : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) := fun w _ z ↦ WithLp.toLp 2 ![w * z.ofLp 0, z.ofLp 1 / 3]
    IsWellPosedPDE ellipticBenchmarkResidual ellipticBenchmarkSolution ∧
    adjointState ellipticBenchmarkStateEquiv g_u ≠ 0 ∧
    (∀ δz : EuclideanSpace ℝ (Fin 2),
      (g_u.comp (fderiv ℝ (ellipticBenchmarkSolution m₀) z₀)) δz =
        (ellipticBenchmarkControlDeriv δz) (adjointState ellipticBenchmarkStateEquiv g_u)) ∧
    IsLeast (range (cvarRockafellarCost ellipticBenchmarkParamMeasure (19 / 20)
        ellipticBenchmarkTracking ellipticBenchmarkSolution P_reg z₀))
      (ouuCost (rvExpectedShortfall ellipticBenchmarkParamMeasure (19 / 20))
        ellipticBenchmarkTracking ellipticBenchmarkSolution P_reg z₀) ∧
    (∀ t : ℝ, cvarRockafellarCost ellipticBenchmarkParamMeasure (19 / 20)
          ellipticBenchmarkTracking ellipticBenchmarkSolution P_reg z₀ t -
        smoothedCvarCost ellipticBenchmarkParamMeasure (19 / 20) (1 / 100)
          ellipticBenchmarkTracking ellipticBenchmarkSolution P_reg z₀ t ≤ 1 / 10) ∧
    ellipticBenchmarkSolution m₀ z₀ ≠
      mrnoOp ellipticBenchmarkMass ellipticBenchmarkEncoder ellipticBenchmarkBasis 0
        (φ_param 0) m₀ z₀ ∧
    fderiv ℝ (ellipticBenchmarkSolution m₀) z₀ ≠ 0 ∧
    fderiv ℝ (ellipticBenchmarkSolution m₀) z₀ ≠
      fderiv ℝ (mrnoOp ellipticBenchmarkMass ellipticBenchmarkEncoder ellipticBenchmarkBasis 0
        (φ_param 0) m₀) z₀ ∧
    ‖fderiv ℝ (fun z' ↦ ellipticBenchmarkTracking (ellipticBenchmarkSolution m₀ z')) z₀ -
        fderiv ℝ (fun z' ↦ ellipticBenchmarkTracking
          (mrnoOp ellipticBenchmarkMass ellipticBenchmarkEncoder ellipticBenchmarkBasis 0
            (φ_param 0) m₀ z')) z₀‖ ≤
      (1 * ‖fderiv ℝ (ellipticBenchmarkSolution m₀) z₀‖ +
        ‖fderiv ℝ ellipticBenchmarkTracking
          (mrnoOp ellipticBenchmarkMass ellipticBenchmarkEncoder ellipticBenchmarkBasis 0
            (φ_param 0) m₀ z₀)‖) *
        Real.sqrt (reducedDinoPointwiseLoss ellipticBenchmarkMass ellipticBenchmarkEncoder
            ellipticBenchmarkBasis 0 (φ_param 0) m₀ z₀ (ellipticBenchmarkSolution m₀ z₀)
            (fderiv ℝ (ellipticBenchmarkSolution m₀) z₀) +
          dinoOrthogonalResidual ellipticBenchmarkMass ellipticBenchmarkBasis 0
            (ellipticBenchmarkSolution m₀ z₀) (fderiv ℝ (ellipticBenchmarkSolution m₀) z₀)) ∧
    IsWeightedOrthonormal ellipticBenchmarkMass ellipticBenchmarkBasis ∧
    0 < dinoOrthogonalResidual ellipticBenchmarkMass ellipticBenchmarkBasis 0
      (ellipticBenchmarkSolution m₀ z₀) (fderiv ℝ (ellipticBenchmarkSolution m₀) z₀) ∧
    IsMinOn (fun w : ℝ ↦ reducedDinoPointwiseLoss ellipticBenchmarkMass ellipticBenchmarkEncoder
        ellipticBenchmarkBasis 0 (φ_param w) m₀ z₀ (ellipticBenchmarkSolution m₀ z₀)
        (fderiv ℝ (ellipticBenchmarkSolution m₀) z₀)) univ (Real.sqrt 2 / 2) ∧
    IsMinOn (fun w : ℝ ↦ fullDinoPointwiseLoss ellipticBenchmarkMass ellipticBenchmarkEncoder
        ellipticBenchmarkBasis 0 (φ_param w) m₀ z₀ (ellipticBenchmarkSolution m₀ z₀)
        (fderiv ℝ (ellipticBenchmarkSolution m₀) z₀)) univ (Real.sqrt 2 / 2) := by
  intro m₀ z₀ P_reg g_u φ_param
  have hβ_Ioo : (19 / 20 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have hint := integrable_ellipticBenchmarkTracking_solution z₀
  have hsol_m0 : ∀ z, ellipticBenchmarkSolution m₀ z = ellipticBenchmarkSolCLM m₀ z :=
    ellipticBenchmarkSolution_eq_clm m₀
  have hfd_sol : fderiv ℝ (ellipticBenchmarkSolution m₀) z₀ = ellipticBenchmarkSolCLM m₀ := by
    rw [funext hsol_m0]; exact (ellipticBenchmarkSolCLM m₀).fderiv
  have hu_coord :
      Matrix.ofWeightedEuclidean (ellipticBenchmarkSolution m₀ z₀) = ![1, 2 / 3, 4 / 3] := by
    rw [ellipticBenchmarkSolution, Matrix.ofWeightedEuclidean_toWeightedEuclidean]
    ext i; fin_cases i <;> simp [m₀, z₀] <;> norm_num
  let Lw : ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := fun w ↦
    ({ toFun := fun z ↦ WithLp.toLp 2 ![w * z.ofLp 0, z.ofLp 1 / 3]
       map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
       map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring } :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toContinuousLinearMap
  have hφ_diff : ∀ w : ℝ,
      DifferentiableAt ℝ (φ_param w (rbReduceParam ellipticBenchmarkEncoder m₀)) z₀ :=
    fun w ↦ (Lw w).differentiableAt
  let R' := ellipticBenchmarkStateEquiv.toContinuousLinearMap.coprod ellipticBenchmarkControlDeriv
  have hR_eq : (fun p : Matrix.WeightedEuclidean ellipticBenchmarkMass × EuclideanSpace ℝ (Fin 2) ↦
      ellipticBenchmarkResidual (p.1, m₀, p.2)) = R' := by
    ext ⟨v, z⟩ w; exact DFunLike.congr_fun (ellipticBenchmarkResidual_zero_eq v z) w
  refine ⟨isWellPosedPDE_ellipticBenchmark, ?_, ?_,
    isLeast_cvarRockafellarCost hβ_Ioo P_reg hint,
    fun t ↦ (cvarRockafellarCost_sub_smoothedCvarCost_le ⟨hβ_Ioo.1.le, hβ_Ioo.2⟩
      (by norm_num : (0 : ℝ) < 1 / 100) P_reg hint t).trans_eq (by norm_num),
    ?_, ?_, ?_, ?_, isWeightedOrthonormal_ellipticBenchmarkBasis, ?_, ?_⟩
  · intro hadj0
    have happ := adjointState_apply ellipticBenchmarkStateEquiv g_u
      (ellipticBenchmarkSolution m₀ z₀ - ellipticBenchmarkTarget)
    rw [hadj0, map_zero, show g_u = innerSL ℝ
        (ellipticBenchmarkSolution m₀ z₀ - ellipticBenchmarkTarget) from
        fderiv_ellipticBenchmarkTracking _, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, eq_comm, neg_eq_zero, sq_eq_zero_iff, norm_eq_zero,
      sub_eq_zero] at happ
    have hc1 := congrFun (congrArg Matrix.ofWeightedEuclidean happ) 1
    rw [hu_coord, ellipticBenchmarkTarget, Matrix.ofWeightedEuclidean_toWeightedEuclidean] at hc1
    norm_num at hc1
  · intro δz
    have hu_has : HasFDerivAt (ellipticBenchmarkSolution m₀)
        (fderiv ℝ (ellipticBenchmarkSolution m₀) z₀) z₀ := by
      rw [hfd_sol, funext hsol_m0]; exact (ellipticBenchmarkSolCLM m₀).hasFDerivAt
    have hR_has : HasFDerivAt
        (fun p : Matrix.WeightedEuclidean ellipticBenchmarkMass × EuclideanSpace ℝ (Fin 2) ↦
          ellipticBenchmarkResidual (p.1, m₀, p.2)) R'
        (ellipticBenchmarkSolution m₀ z₀, z₀) := by
      rw [hR_eq]; exact R'.hasFDerivAt
    simpa [R'] using adjoint_qoi_gradient_apply ellipticBenchmarkStateEquiv g_u
      (isWellPosedPDE_ellipticBenchmark.residual_eq_zero m₀) hR_has hu_has
      (by ext v w; simp [R']) δz
  · intro heq
    have hc2 := congrFun (congrArg Matrix.ofWeightedEuclidean heq) 2
    rw [hu_coord, ofWeightedEuclidean_mrnoOp, map_zero, add_zero] at hc2
    simp [ellipticBenchmarkBasis, Matrix.mulVec, dotProduct] at hc2
  · intro hJ0; rw [hfd_sol] at hJ0
    have he0 := congrFun (congrArg Matrix.ofWeightedEuclidean
      (DFunLike.congr_fun hJ0 (EuclideanSpace.basisFun (Fin 2) ℝ 0))) 0
    rw [ofWeightedEuclidean_ellipticBenchmarkSolCLM] at he0
    change (ellipticBenchmarkJacMatrix m₀ *ᵥ (EuclideanSpace.basisFun (Fin 2) ℝ 0).ofLp) 0 =
      Matrix.ofWeightedEuclidean (0 : Matrix.WeightedEuclidean ellipticBenchmarkMass) 0 at he0
    rw [map_zero Matrix.ofWeightedEuclidean] at he0
    simp [ellipticBenchmarkJacMatrix, m₀, Matrix.mulVec, dotProduct] at he0
  · intro hJeq
    have he0 := congrFun (congrArg Matrix.ofWeightedEuclidean
      (DFunLike.congr_fun hJeq (EuclideanSpace.basisFun (Fin 2) ℝ 0))) 2
    rw [hfd_sol, fderiv_mrnoOp ellipticBenchmarkMass (hφ_diff 0),
      ofWeightedEuclidean_ellipticBenchmarkSolCLM, ContinuousLinearMap.comp_apply,
      ofWeightedEuclidean_rbDecodeCLM] at he0
    simp [ellipticBenchmarkJacMatrix, ellipticBenchmarkBasis, m₀, Matrix.mulVec, dotProduct] at he0
  · have hsol_diff : DifferentiableAt ℝ (ellipticBenchmarkSolution m₀) z₀ := by
      rw [funext hsol_m0]; exact (ellipticBenchmarkSolCLM m₀).differentiableAt
    simpa only [NNReal.coe_one] using norm_fderiv_mrnoOp_comp_sub_le ellipticBenchmarkMass
      ellipticBenchmarkEncoder ellipticBenchmarkBasis 0 isWeightedOrthonormal_ellipticBenchmarkBasis
      differentiable_ellipticBenchmarkTracking lipschitzWith_fderiv_ellipticBenchmarkTracking
      hsol_diff (hφ_diff 0)
  · rw [dinoOrthogonalResidual_apply]
    refine add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr fun hproj0 ↦ ?_)) (sq_nonneg _)
    have hc2 := congrFun (congrArg Matrix.ofWeightedEuclidean (sub_eq_zero.mp hproj0)) 2
    rw [rbProjectorCLM_apply, ofWeightedEuclidean_rbDecodeCLM, zero_sub, map_neg, Pi.neg_apply,
      hu_coord] at hc2
    simp [ellipticBenchmarkBasis, Matrix.mulVec, dotProduct] at hc2
  · have hred_min : IsMinOn (fun w : ℝ ↦ reducedDinoPointwiseLoss ellipticBenchmarkMass
        ellipticBenchmarkEncoder ellipticBenchmarkBasis 0 (φ_param w) m₀ z₀
        (ellipticBenchmarkSolution m₀ z₀) (fderiv ℝ (ellipticBenchmarkSolution m₀) z₀))
        univ (Real.sqrt 2 / 2) := by
      have hsq2 : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
        rw [inv_eq_iff_eq_inv]; field_simp; exact Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)
      have henc : (rbEncodeCLM ellipticBenchmarkMass ellipticBenchmarkBasis
          (0 - ellipticBenchmarkSolution m₀ z₀)).ofLp = ![-(Real.sqrt 2), -(2 / 3 : ℝ)] := by
        rw [zero_sub, map_neg, WithLp.ofLp_neg, ofLp_rbEncodeCLM, hu_coord]
        ext j; fin_cases j <;>
          simp [ellipticBenchmarkBasis, ellipticBenchmarkMass, Matrix.mulVec, dotProduct, hsq2]
      have hrc : reducedControlJacobian ellipticBenchmarkMass ellipticBenchmarkBasis
          (fderiv ℝ (ellipticBenchmarkSolution m₀) z₀) =
          Matrix.of fun i j ↦
            if i = 0 ∧ j = 0 then Real.sqrt 2 / 2 else if i = 1 ∧ j = 1 then 1 / 3 else 0 := by
        rw [hfd_sol, reducedControlJacobian_def]; ext i j
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
          weightedClmMatrix_apply, ofWeightedEuclidean_ellipticBenchmarkSolCLM]
        fin_cases i <;> fin_cases j <;>
          simp [ellipticBenchmarkBasis, ellipticBenchmarkMass, ellipticBenchmarkJacMatrix, m₀,
            Matrix.mulVec, dotProduct, hsq2] <;> ring
      have hval : ∀ w : ℝ, reducedDinoPointwiseLoss ellipticBenchmarkMass ellipticBenchmarkEncoder
          ellipticBenchmarkBasis 0 (φ_param w) m₀ z₀ (ellipticBenchmarkSolution m₀ z₀)
          (fderiv ℝ (ellipticBenchmarkSolution m₀) z₀) = 5 * (w - Real.sqrt 2 / 2) ^ 2 := fun w ↦ by
        have hfd_w : fderiv ℝ (φ_param w (rbReduceParam ellipticBenchmarkEncoder m₀)) z₀ = Lw w :=
          (Lw w).fderiv
        rw [reducedDinoPointwiseLoss_apply, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, hfd_w,
          hrc, frobeniusNormSq_eq_sum]
        simp only [WithLp.ofLp_add, henc, φ_param, z₀, Fin.sum_univ_two, Matrix.sub_apply,
          euclidClmMatrix_apply]
        simp [Lw]; ring
      rw [isMinOn_univ_iff]; intro w; rw [hval (Real.sqrt 2 / 2), hval w]
      rw [show 5 * (Real.sqrt 2 / 2 - Real.sqrt 2 / 2) ^ 2 = 0 by ring]; positivity
    exact ⟨hred_min, (isMinOn_fullDinoPointwiseLoss_iff ellipticBenchmarkMass
      isWeightedOrthonormal_ellipticBenchmarkBasis 0 (ellipticBenchmarkSolution m₀ z₀)
      (fderiv ℝ (ellipticBenchmarkSolution m₀) z₀) (mem_univ _) fun w _ ↦ hφ_diff w).mpr hred_min⟩

end Papers.arxiv_2305_20053
