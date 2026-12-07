module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Badia, Wei Li, Alberto F. Martín,
   "Finite element interpolated neural networks for solving forward and inverse problems",
   arXiv:2306.06304, https://arxiv.org/abs/2306.06304v4, DOI:
   https://doi.org/10.1016/j.cma.2023.116505. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.MinimalResidual
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2306_06304.Defs

import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Discrete Well-Posedness, Residual Norms, Preconditioners, and IVPINN Comparison

Discrete variational well-posedness, residual dual norms, mass and Riesz projection operators,
spectrally equivalent preconditioning, and boundary-imposition comparisons for finite element
interpolated neural networks (FEINNs) following Badia, Li, and Martín (`arXiv:2306.06304v4`):

1. **Discrete Petrov–Galerkin and Galerkin well-posedness (§2.2)**: equal finite dimension of trial
   and test spaces, automatic discrete adjoint nondegeneracy, unique discrete weak solutions
   `FiniteElement.petrovGalerkinFeSol` and `FiniteElement.galerkinFeSol`, a priori stability,
   two-sided dual-residual error equivalence, stiffness-matrix invertibility, and the exact
   algebraic degree-of-freedom formula `A⁻¹ *ᵥ f`.
2. **Coordinate `ℓ²`, `ℓ¹`, and SPD Gram-weighted residual norms (§2.5, §5, §6.1.4)**:
   coordinate `ℓ²` and `ℓ¹` norms `FiniteElement.dualEuclidNorm` and `FiniteElement.dualL1Norm` on
   `StrongDual ℝ V_h`, FEINN losses `FiniteElement.feinnEuclidLoss` and `FiniteElement.feinnL1Loss`,
   sharp `1` and `√N` norm equivalences, and unifying positive-definite Gram-weighted dual norms
   `FiniteElement.dualWeightedNorm`.
3. **Discrete `L²` mass projection and quasi-uniform spectral scaling (§2.5)**: discrete `L²`
   projection operator `FiniteElement.discreteMassProj`, positive-definite mass matrix
   `FiniteElement.feMassMatrix`, mass-projected `L²` loss `FiniteElement.feinnMassL2Loss`, exact
   inverse-mass quadratic representation `r ⬝ᵥ M_h⁻¹ *ᵥ r`, and quasi-uniform mesh spectral
   equivalence with `‖r‖_{ℓ²}`.
4. **Discrete Riesz projector and spectrally equivalent preconditioners (§2.5)**: Hilbert Riesz
   projector `FiniteElement.discreteRieszProj`, Riesz `L²` and energy losses
   `FiniteElement.feinnRieszL2Loss` and `FiniteElement.feinnRieszEnergyLoss`, mesh-independent
   two-sided error control under discrete inf–sup stability, Gram-matrix unification, and spectral
   equivalence under SPD Riesz preconditioners `ContinuousLinearMap.IsRieszPreconditioner`.
5. **Algebraic preconditioned loss and IVPINN trial comparison (§6.1.1, §6.1.3)**: algebraic
   preconditioned loss `FiniteElement.precondAlgebraicLoss` with exact `B = A` data-fitting
   reduction, distance-weighted IVPINN trial ansatz `FiniteElement.ivpinnTrialFun`, nodal
   interpolation decomposition, coincidence with `FiniteElement.feinnFullState` when the distance
   factor vanishes on Dirichlet nodes, and a planar `P₁` intended-domain witness.

## Main declarations

* `FiniteElement.finrank_eq_of_testBasis`, `FiniteElement.petrovGalerkinFeSol`,
  `FiniteElement.existsUnique_isDiscreteWeakSolution_of_infSup`,
  `FiniteElement.norm_petrovGalerkinFeSol_le`,
  `FiniteElement.norm_discreteResidual_bounds_of_infSup`,
  `FiniteElement.isUnit_feStiffnessMatrix_of_infSup`,
  `FiniteElement.dofEquiv_petrovGalerkinFeSol_eq_inv_mulVec`,
  `FiniteElement.galerkinFeSol`,
  `FiniteElement.existsUnique_isDiscreteWeakSolution_of_coercive`,
  `FiniteElement.isUnit_feStiffnessMatrix_of_coercive`
* `FiniteElement.dualEuclidNorm`, `FiniteElement.feinnEuclidLoss`,
  `FiniteElement.dualL1Norm`, `FiniteElement.feinnL1Loss`,
  `FiniteElement.dualEuclidNorm_le_dualL1Norm`,
  `FiniteElement.dualL1Norm_le_sqrt_mul_dualEuclidNorm`,
  `FiniteElement.dualWeightedNorm`, `FiniteElement.dualWeightedNorm_eq_zero_iff`
* `FiniteElement.discreteMassEquiv`, `FiniteElement.discreteMassProj`,
  `FiniteElement.feMassMatrix`, `FiniteElement.posDef_feMassMatrix`,
  `FiniteElement.feinnMassL2Loss`,
  `FiniteElement.feinnMassL2Loss_sq_eq_dotProduct_inv_feMassMatrix`,
  `FiniteElement.feinnMassL2Loss_eq_dualWeightedNorm`,
  `FiniteElement.feinnMassL2Loss_bounds_of_spectral_feMassMatrix`
* `FiniteElement.discreteRieszProj`, `FiniteElement.feinnRieszL2Loss`,
  `FiniteElement.feinnRieszEnergyLoss`,
  `FiniteElement.feinnRieszEnergyLoss_eq_dualWeightedNorm`,
  `FiniteElement.feinnRieszL2Loss_eq_dualWeightedNorm`,
  `FiniteElement.feinnRieszEnergyLoss_bounds_of_infSup`,
  `FiniteElement.rieszDualNorm_discreteResidual_bounds`,
  `FiniteElement.norm_precond_discreteResidual_bounds`
* `FiniteElement.precondAlgebraicLoss`, `FiniteElement.precondAlgebraicLoss_self_eq`,
  `FiniteElement.precondAlgebraicLoss_eq_zero_iff`,
  `FiniteElement.ivpinnTrialFun`, `FiniteElement.interp_ivpinnTrialFun`,
  `FiniteElement.interp_ivpinnTrialFun_eq_feinnFullState`,
  `FiniteElement.planarP1HilbertSpace`, `FiniteElement.exists_planarP1_wellPosed_witness`

All declarations below live inside `namespace Papers.arxiv_2306_06304`.

## Source correspondence

* `method-forward.tex`:
  * `\label{sec:fem-appr}`, `\label{eq:conv_diff_react_fe_weak_form}`:
    `FiniteElement.finrank_eq_of_testBasis`, `FiniteElement.petrovGalerkinFeSol`,
    `FiniteElement.existsUnique_isDiscreteWeakSolution_of_infSup`,
    `FiniteElement.norm_petrovGalerkinFeSol_le`,
    `FiniteElement.norm_discreteResidual_bounds_of_infSup`,
    `FiniteElement.isUnit_feStiffnessMatrix_of_infSup`,
    `FiniteElement.dofEquiv_petrovGalerkinFeSol_eq_inv_mulVec`,
    `FiniteElement.galerkinFeSol`,
    `FiniteElement.existsUnique_isDiscreteWeakSolution_of_coercive`,
    `FiniteElement.isUnit_feStiffnessMatrix_of_coercive`
  * `\label{subsec:forward_loss}`, `\label{eq:preconditioner_l2}`:
    `FiniteElement.dualEuclidNorm`, `FiniteElement.feinnEuclidLoss`,
    `FiniteElement.dualWeightedNorm`, `FiniteElement.discreteMassProj`,
    `FiniteElement.feMassMatrix`, `FiniteElement.feinnMassL2Loss`,
    `FiniteElement.feinnMassL2Loss_sq_eq_dotProduct_inv_feMassMatrix`,
    `FiniteElement.feinnMassL2Loss_eq_dualWeightedNorm`,
    `FiniteElement.feinnMassL2Loss_bounds_of_spectral_feMassMatrix`,
    `FiniteElement.discreteRieszProj`, `FiniteElement.feinnRieszL2Loss`,
    `FiniteElement.feinnRieszEnergyLoss`,
    `FiniteElement.feinnRieszEnergyLoss_eq_dualWeightedNorm`,
    `FiniteElement.feinnRieszL2Loss_eq_dualWeightedNorm`,
    `FiniteElement.feinnRieszEnergyLoss_bounds_of_infSup`,
    `FiniteElement.rieszDualNorm_discreteResidual_bounds`,
    `FiniteElement.norm_precond_discreteResidual_bounds`
* `implmt.tex`:
  * `\label{sec:implementation}`, `\label{eq:inverse_loss_discrete}`:
    `FiniteElement.dualL1Norm`, `FiniteElement.feinnL1Loss`
* `numexp.tex`:
  * `\label{sec:advection_diffusion_eq_smooth}`:
    `FiniteElement.ivpinnTrialFun`, `FiniteElement.interp_ivpinnTrialFun`,
    `FiniteElement.interp_ivpinnTrialFun_eq_feinnFullState`
  * `\label{eq:preconditioner_l2_discrete}`:
    `FiniteElement.precondAlgebraicLoss`, `FiniteElement.precondAlgebraicLoss_self_eq`,
    `FiniteElement.precondAlgebraicLoss_eq_zero_iff`
  * `\label{subsubsec:poisson_complex_geometry}`:
    `FiniteElement.dualL1Norm`, `FiniteElement.feinnL1Loss`,
    `FiniteElement.dualEuclidNorm_le_dualL1Norm`,
    `FiniteElement.dualL1Norm_le_sqrt_mul_dualEuclidNorm`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_06304

open scoped InnerProductSpace Matrix

namespace FiniteElement

/-! ### 1. Discrete Petrov–Galerkin and Galerkin Well-Posedness (§2.2) -/

section DiscreteDimension

variable {d N : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]

open Module in
/-- When `S_trial` is an `N`-node Lagrangian trial space and `V_h` admits a basis indexed by
`Fin N`, the trial subspace `S_trial.space` and test subspace `V_h` have equal finite dimension. -/
theorem finrank_eq_of_testBasis (S_trial : NodalLagrangeSpace d N U)
    (V_h : Submodule ℝ U) (b_test : Basis (Fin N) ℝ V_h) :
    finrank ℝ S_trial.space = finrank ℝ V_h := by
  rw [S_trial.finrank_space, finrank_eq_card_basis b_test, Fintype.card_fin]

end DiscreteDimension

section DiscreteWellPosedness

variable {d N : ℕ} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Under a discrete trial inf–sup condition and a `Fin N`-indexed test basis on `V_h`, the
restricted bilinear form on `S_trial.space × V_h` is automatically adjoint-nondegenerate. -/
theorem isAdjointNondegenerate_of_infSup {a : U →L[ℝ] U →L[ℝ] ℝ}
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) {β : ℝ}
    (hβ : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).SatisfiesInfSupWith β) :
    (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).IsAdjointNondegenerate := by
  have : FiniteDimensional ℝ V_h := Module.Finite.of_basis b_test
  exact (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).isAdjointNondegenerate_of_finrank_eq
    hβ (finrank_eq_of_testBasis S_trial V_h b_test)

/-- The unique discrete Petrov–Galerkin zero-trace solution `u_tilde_h ∈ S_trial.space` solving
`a(u_tilde_h, v_h) = ℓ(v_h) - a(u_bar_h, v_h)` for all `v_h ∈ V_h` under discrete trial inf–sup
stability. -/
def petrovGalerkinFeSol {a : U →L[ℝ] U →L[ℝ] ℝ} (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) {β : ℝ}
    (hβ : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).SatisfiesInfSupWith β) : U :=
  have : FiniteDimensional ℝ V_h := Module.Finite.of_basis b_test
  have : CompleteSpace V_h := FiniteDimensional.completeSpace ℝ V_h
  (((a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).necasBabuskaEquiv hβ
      (isAdjointNondegenerate_of_infSup S_trial V_h b_test hβ)).symm
      (liftedRhs a ℓ V_h u_bar_h) : S_trial.space).1

theorem petrovGalerkinFeSol_def {a : U →L[ℝ] U →L[ℝ] ℝ} (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) {β : ℝ}
    (hβ : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).SatisfiesInfSupWith β) :
    have : FiniteDimensional ℝ V_h := Module.Finite.of_basis b_test
    have : CompleteSpace V_h := FiniteDimensional.completeSpace ℝ V_h
    petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ =
      (((a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).necasBabuskaEquiv hβ
        (isAdjointNondegenerate_of_infSup S_trial V_h b_test hβ)).symm
        (liftedRhs a ℓ V_h u_bar_h) : S_trial.space).1 := by
  rfl

@[simp]
theorem petrovGalerkinFeSol_mem {a : U →L[ℝ] U →L[ℝ] ℝ} (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) {β : ℝ}
    (hβ : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).SatisfiesInfSupWith β) :
    petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ ∈ S_trial.space := by
  have : FiniteDimensional ℝ V_h := Module.Finite.of_basis b_test
  have : CompleteSpace V_h := FiniteDimensional.completeSpace ℝ V_h
  rw [petrovGalerkinFeSol_def]
  exact Subtype.prop _

@[simp, grind =]
theorem apply_petrovGalerkinFeSol_eq {a : U →L[ℝ] U →L[ℝ] ℝ} (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) {β : ℝ}
    (hβ : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {v_h : U} (hv_h : v_h ∈ V_h) :
    a (petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ) v_h =
      ℓ v_h - a u_bar_h v_h := by
  have : FiniteDimensional ℝ V_h := Module.Finite.of_basis b_test
  have : CompleteSpace V_h := FiniteDimensional.completeSpace ℝ V_h
  let B_h := a.bilinearComp S_trial.space.subtypeL V_h.subtypeL
  simpa only [B_h, petrovGalerkinFeSol_def, ContinuousLinearMap.bilinearComp_apply,
    Submodule.subtypeL_apply, liftedRhs_apply] using
    B_h.apply_necasBabuskaEquiv_symm hβ
      (isAdjointNondegenerate_of_infSup S_trial V_h b_test hβ)
      (liftedRhs a ℓ V_h u_bar_h) ⟨v_h, hv_h⟩

/-- `petrovGalerkinFeSol` solves the discrete Petrov–Galerkin weak problem on
`S_trial.space × V_h`. -/
theorem isDiscreteWeakSolution_petrovGalerkinFeSol {a : U →L[ℝ] U →L[ℝ] ℝ}
    (ℓ : StrongDual ℝ U) (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U)
    (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h) {β : ℝ}
    (hβ : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).SatisfiesInfSupWith β) :
    IsDiscreteWeakSolution a ℓ u_bar_h S_trial.space V_h
      (petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ) :=
  isDiscreteWeakSolution_iff.mpr
    ⟨petrovGalerkinFeSol_mem ℓ u_bar_h S_trial V_h b_test hβ,
      fun _ hv_h ↦ apply_petrovGalerkinFeSol_eq ℓ u_bar_h S_trial V_h b_test hβ hv_h⟩

/-- Uniqueness of the discrete Petrov–Galerkin weak solution in `S_trial.space`. -/
theorem eq_petrovGalerkinFeSol {a : U →L[ℝ] U →L[ℝ] ℝ} (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) {β : ℝ}
    (hβ : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {u_tilde_h : U} (hu : IsDiscreteWeakSolution a ℓ u_bar_h S_trial.space V_h u_tilde_h) :
    u_tilde_h = petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ := by
  have : FiniteDimensional ℝ V_h := Module.Finite.of_basis b_test
  have : CompleteSpace V_h := FiniteDimensional.completeSpace ℝ V_h
  rcases isDiscreteWeakSolution_iff.mp hu with ⟨hu_mem, hu_eq⟩
  let B_h := a.bilinearComp S_trial.space.subtypeL V_h.subtypeL
  have hsub : (⟨u_tilde_h, hu_mem⟩ : S_trial.space) =
      (B_h.necasBabuskaEquiv hβ (isAdjointNondegenerate_of_infSup S_trial V_h b_test hβ)).symm
        (liftedRhs a ℓ V_h u_bar_h) :=
    B_h.eq_necasBabuskaEquiv_symm hβ (isAdjointNondegenerate_of_infSup S_trial V_h b_test hβ)
      fun v_h ↦ by
        simpa only [B_h, ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
          liftedRhs_apply] using hu_eq v_h.1 v_h.2
  exact congrArg Subtype.val hsub

/-- Existence and uniqueness of `u_tilde_h` solving `IsDiscreteWeakSolution` under discrete trial
inf–sup stability on `S_trial.space × V_h`. -/
theorem existsUnique_isDiscreteWeakSolution_of_infSup {a : U →L[ℝ] U →L[ℝ] ℝ}
    (ℓ : StrongDual ℝ U) (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U)
    (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h) {β : ℝ}
    (hβ : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).SatisfiesInfSupWith β) :
    ∃! u_tilde_h : U, IsDiscreteWeakSolution a ℓ u_bar_h S_trial.space V_h u_tilde_h :=
  ⟨petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ,
    isDiscreteWeakSolution_petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ,
    fun _ hu ↦ eq_petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ hu⟩

@[simp, grind =]
theorem discreteResidual_petrovGalerkinFeSol {a : U →L[ℝ] U →L[ℝ] ℝ}
    (ℓ : StrongDual ℝ U) (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U)
    (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h) {β : ℝ}
    (hβ : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).SatisfiesInfSupWith β) :
    discreteResidual a ℓ u_bar_h V_h
      (petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ) = 0 :=
  ((isDiscreteWeakSolution_iff_discreteResidual_eq_zero a ℓ u_bar_h S_trial.space V_h _).mp
    (isDiscreteWeakSolution_petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ)).2

/-- Discrete Nečas–Babuška a priori stability bound
`‖petrovGalerkinFeSol ...‖ ≤ (‖ℓ‖ + ‖a‖ * ‖u_bar_h‖) / β`. -/
theorem norm_petrovGalerkinFeSol_le {a : U →L[ℝ] U →L[ℝ] ℝ}
    (ℓ : StrongDual ℝ U) (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U)
    (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h) {β : ℝ}
    (hβ : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).SatisfiesInfSupWith β) :
    ‖petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ‖ ≤
      (‖ℓ‖ + ‖a‖ * ‖u_bar_h‖) / β := by
  have : FiniteDimensional ℝ V_h := Module.Finite.of_basis b_test
  have : CompleteSpace V_h := FiniteDimensional.completeSpace ℝ V_h
  let B_h := a.bilinearComp S_trial.space.subtypeL V_h.subtypeL
  have h1 := B_h.norm_necasBabuskaEquiv_symm_apply_le hβ
    (isAdjointNondegenerate_of_infSup S_trial V_h b_test hβ) (liftedRhs a ℓ V_h u_bar_h)
  rw [petrovGalerkinFeSol_def, Submodule.norm_coe]
  exact h1.trans (div_le_div_of_nonneg_right (norm_liftedRhs_le a ℓ V_h u_bar_h) hβ.pos.le)

/-- Two-sided discrete residual-error equivalence on `S_trial.space`: for any trial state
`w_h ∈ S_trial.space`, `‖discreteResidual‖` bounds `‖petrovGalerkinFeSol ... - w_h‖` with constants
`β` and `‖a‖`. -/
theorem norm_discreteResidual_bounds_of_infSup {a : U →L[ℝ] U →L[ℝ] ℝ}
    (ℓ : StrongDual ℝ U) (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U)
    (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h) {β : ℝ}
    (hβ : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {w_h : U} (hw_h : w_h ∈ S_trial.space) :
    β * ‖petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ - w_h‖ ≤
      ‖discreteResidual a ℓ u_bar_h V_h w_h‖ ∧
      ‖discreteResidual a ℓ u_bar_h V_h w_h‖ ≤
        ‖a‖ * ‖petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ - w_h‖ := by
  set u_h := petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ
  have he_mem : u_h - w_h ∈ S_trial.space :=
    S_trial.space.sub_mem (petrovGalerkinFeSol_mem ℓ u_bar_h S_trial V_h b_test hβ) hw_h
  have hres_eq : discreteResidual a ℓ u_bar_h V_h w_h =
      (a (u_h - w_h)).comp V_h.subtypeL := by
    have hdiff := discreteResidual_sub_discreteResidual a ℓ u_bar_h V_h w_h u_h
    rwa [discreteResidual_petrovGalerkinFeSol, sub_zero] at hdiff
  rw [hres_eq]
  refine ⟨?_, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v_h ↦ ?_⟩
  · have hinf := hβ.mul_norm_le ⟨u_h - w_h, he_mem⟩
    have hnorm : ‖(⟨u_h - w_h, he_mem⟩ : S_trial.space)‖ = ‖u_h - w_h‖ := rfl
    have hcomp : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL) ⟨u_h - w_h, he_mem⟩ =
        (a (u_h - w_h)).comp V_h.subtypeL := by ext v_h; simp
    rwa [hnorm, hcomp] at hinf
  · simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Submodule.norm_coe]
      using a.le_opNorm₂ (u_h - w_h) v_h.1

/-- Under discrete trial inf–sup stability, the Petrov–Galerkin stiffness matrix
`feStiffnessMatrix a S_trial.shape (fun i ↦ (b_test i : U))` is invertible (`IsUnit`). -/
theorem isUnit_feStiffnessMatrix_of_infSup {a : U →L[ℝ] U →L[ℝ] ℝ}
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) {β : ℝ}
    (hβ : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).SatisfiesInfSupWith β) :
    IsUnit (feStiffnessMatrix a S_trial.shape (fun i ↦ (b_test i : U))) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro c₁ c₂ hc
  have hdual : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL)
      ⟨S_trial.elemOfDofs (c₁ - c₂), S_trial.elemOfDofs_mem_space (c₁ - c₂)⟩ = 0 := by
    apply (dualCoordEquiv V_h b_test).injective
    ext i
    rw [map_zero, Pi.zero_apply, dualCoordEquiv_apply]
    change a (S_trial.elemOfDofs (c₁ - c₂)) (b_test i : U) = 0
    rw [← mulVec_feStiffnessMatrix_apply a S_trial (fun j ↦ (b_test j : U)) (c₁ - c₂) i,
      Matrix.mulVec_sub, hc, sub_self, Pi.zero_apply]
  have hzero_sub := hβ.injective (hdual.trans (map_zero _).symm)
  exact sub_eq_zero.mp (by simpa using congrArg S_trial.dofEquiv hzero_sub)

/-- Exact algebraic degree-of-freedom formula `c = A⁻¹ *ᵥ f` for `petrovGalerkinFeSol`. -/
theorem dofEquiv_petrovGalerkinFeSol_eq_inv_mulVec {a : U →L[ℝ] U →L[ℝ] ℝ}
    (ℓ : StrongDual ℝ U) (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U)
    (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h) {β : ℝ}
    (hβ : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).SatisfiesInfSupWith β) :
    S_trial.dofEquiv ⟨petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ,
      petrovGalerkinFeSol_mem ℓ u_bar_h S_trial V_h b_test hβ⟩ =
      (feStiffnessMatrix a S_trial.shape (fun i ↦ (b_test i : U)))⁻¹ *ᵥ
        feLoadVec a ℓ u_bar_h (fun i ↦ (b_test i : U)) := by
  set u_sub : S_trial.space := ⟨petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ,
    petrovGalerkinFeSol_mem ℓ u_bar_h S_trial V_h b_test hβ⟩
  set c := S_trial.dofEquiv u_sub
  set A := feStiffnessMatrix a S_trial.shape (fun i ↦ (b_test i : U))
  have hA : IsUnit A := isUnit_feStiffnessMatrix_of_infSup S_trial V_h b_test hβ
  have hres0 : discreteResidualCoord a ℓ u_bar_h (fun i ↦ (b_test i : U))
      (S_trial.elemOfDofs c) = 0 := by
    rw [S_trial.elemOfDofs_dofEquiv]
    exact (discreteResidual_eq_zero_iff_discreteResidualCoord_eq_zero a ℓ u_bar_h V_h b_test
      u_sub.1).mp (discreteResidual_petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ)
  rw [discreteResidualCoord_elemOfDofs] at hres0
  have hAc : A *ᵥ c = feLoadVec a ℓ u_bar_h (fun i ↦ (b_test i : U)) :=
    (sub_eq_zero.mp hres0).symm
  rw [← hAc, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.mp hA),
    Matrix.one_mulVec]

/-- Coercivity of the restricted bilinear form on `S_trial.space` implies discrete trial inf–sup
stability on `S_trial.space × S_trial.space`. -/
theorem exists_satisfiesInfSupWith_of_coercive {a : U →L[ℝ] U →L[ℝ] ℝ}
    {S_trial : NodalLagrangeSpace d N U}
    (ha : IsCoercive (a.bilinearComp S_trial.space.subtypeL S_trial.space.subtypeL)) :
    ∃ γ : ℝ,
      (a.bilinearComp S_trial.space.subtypeL S_trial.space.subtypeL).SatisfiesInfSupWith γ := by
  obtain ⟨γ, hγ, hcoer⟩ := ha
  refine ⟨γ, ContinuousLinearMap.satisfiesInfSupWith_iff.mpr ⟨hγ, fun u_h ↦ ?_⟩⟩
  rcases eq_or_lt_of_le (norm_nonneg u_h) with hu0 | hupos
  · rw [← hu0, mul_zero]; exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ hupos
    calc γ * ‖u_h‖ * ‖u_h‖
        ≤ (a.bilinearComp S_trial.space.subtypeL S_trial.space.subtypeL) u_h u_h := hcoer u_h
      _ ≤ |((a.bilinearComp S_trial.space.subtypeL S_trial.space.subtypeL) u_h u_h)| :=
          le_abs_self _
      _ ≤ ‖(a.bilinearComp S_trial.space.subtypeL S_trial.space.subtypeL) u_h‖ * ‖u_h‖ := by
          simpa only [Real.norm_eq_abs] using
            ((a.bilinearComp S_trial.space.subtypeL S_trial.space.subtypeL) u_h).le_opNorm u_h

/-- The unique discrete Galerkin zero-trace solution `u_tilde_h ∈ S_trial.space`
(`V_h = S_trial.space`) under coercivity of `a` on `S_trial.space`. -/
def galerkinFeSol {a : U →L[ℝ] U →L[ℝ] ℝ} {S_trial : NodalLagrangeSpace d N U}
    (ha : IsCoercive (a.bilinearComp S_trial.space.subtypeL S_trial.space.subtypeL))
    (ℓ : StrongDual ℝ U) (u_bar_h : U) : U :=
  (weakLiftedSolution ha ℓ u_bar_h).1

theorem galerkinFeSol_def {a : U →L[ℝ] U →L[ℝ] ℝ} {S_trial : NodalLagrangeSpace d N U}
    (ha : IsCoercive (a.bilinearComp S_trial.space.subtypeL S_trial.space.subtypeL))
    (ℓ : StrongDual ℝ U) (u_bar_h : U) :
    galerkinFeSol ha ℓ u_bar_h = (weakLiftedSolution ha ℓ u_bar_h).1 := by
  rfl

@[simp]
theorem galerkinFeSol_mem {a : U →L[ℝ] U →L[ℝ] ℝ} {S_trial : NodalLagrangeSpace d N U}
    (ha : IsCoercive (a.bilinearComp S_trial.space.subtypeL S_trial.space.subtypeL))
    (ℓ : StrongDual ℝ U) (u_bar_h : U) :
    galerkinFeSol ha ℓ u_bar_h ∈ S_trial.space :=
  (weakLiftedSolution ha ℓ u_bar_h).2

/-- `galerkinFeSol` solves the discrete Galerkin weak problem on `S_trial.space`. -/
theorem isDiscreteWeakSolution_galerkinFeSol {a : U →L[ℝ] U →L[ℝ] ℝ}
    {S_trial : NodalLagrangeSpace d N U}
    (ha : IsCoercive (a.bilinearComp S_trial.space.subtypeL S_trial.space.subtypeL))
    (ℓ : StrongDual ℝ U) (u_bar_h : U) :
    IsDiscreteWeakSolution a ℓ u_bar_h S_trial.space S_trial.space
      (galerkinFeSol ha ℓ u_bar_h) :=
  isDiscreteWeakSolution_iff.mpr ⟨galerkinFeSol_mem ha ℓ u_bar_h,
    isWeakLiftedSolution_iff.mp (isWeakLiftedSolution_weakLiftedSolution ha ℓ u_bar_h)⟩

/-- Uniqueness of the discrete Galerkin weak solution in `S_trial.space` under coercivity. -/
theorem eq_galerkinFeSol {a : U →L[ℝ] U →L[ℝ] ℝ} {S_trial : NodalLagrangeSpace d N U}
    (ha : IsCoercive (a.bilinearComp S_trial.space.subtypeL S_trial.space.subtypeL))
    {ℓ : StrongDual ℝ U} {u_bar_h u_tilde_h : U}
    (hu : IsDiscreteWeakSolution a ℓ u_bar_h S_trial.space S_trial.space u_tilde_h) :
    u_tilde_h = galerkinFeSol ha ℓ u_bar_h := by
  rcases isDiscreteWeakSolution_iff.mp hu with ⟨hu_mem, hu_eq⟩
  exact congrArg Subtype.val
    (eq_weakLiftedSolution ha (u_tilde := ⟨u_tilde_h, hu_mem⟩)
      (isWeakLiftedSolution_iff.mpr hu_eq))

/-- Existence and uniqueness of `u_tilde_h` solving the discrete Galerkin problem
(`V_h = S_trial.space`) when `a` is coercive on `S_trial.space`. -/
theorem existsUnique_isDiscreteWeakSolution_of_coercive {a : U →L[ℝ] U →L[ℝ] ℝ}
    {S_trial : NodalLagrangeSpace d N U}
    (ha : IsCoercive (a.bilinearComp S_trial.space.subtypeL S_trial.space.subtypeL))
    (ℓ : StrongDual ℝ U) (u_bar_h : U) :
    ∃! u_tilde_h : U,
      IsDiscreteWeakSolution a ℓ u_bar_h S_trial.space S_trial.space u_tilde_h :=
  ⟨galerkinFeSol ha ℓ u_bar_h, isDiscreteWeakSolution_galerkinFeSol ha ℓ u_bar_h,
    fun _ hu ↦ eq_galerkinFeSol ha hu⟩

@[simp, grind =]
theorem discreteResidual_galerkinFeSol {a : U →L[ℝ] U →L[ℝ] ℝ}
    {S_trial : NodalLagrangeSpace d N U}
    (ha : IsCoercive (a.bilinearComp S_trial.space.subtypeL S_trial.space.subtypeL))
    (ℓ : StrongDual ℝ U) (u_bar_h : U) :
    discreteResidual a ℓ u_bar_h S_trial.space (galerkinFeSol ha ℓ u_bar_h) = 0 :=
  ((isDiscreteWeakSolution_iff_discreteResidual_eq_zero a ℓ u_bar_h
    S_trial.space S_trial.space _).mp
    (isDiscreteWeakSolution_galerkinFeSol ha ℓ u_bar_h)).2

/-- Coercivity on `S_trial.space` implies invertibility (`IsUnit`) of the Galerkin stiffness matrix
`feStiffnessMatrix a S_trial.shape S_trial.shape`. -/
theorem isUnit_feStiffnessMatrix_of_coercive {a : U →L[ℝ] U →L[ℝ] ℝ}
    {S_trial : NodalLagrangeSpace d N U}
    (ha : IsCoercive (a.bilinearComp S_trial.space.subtypeL S_trial.space.subtypeL)) :
    IsUnit (feStiffnessMatrix a S_trial.shape S_trial.shape) := by
  obtain ⟨γ, hγ⟩ := exists_satisfiesInfSupWith_of_coercive ha
  simpa only [funext S_trial.coe_basis_apply] using
    isUnit_feStiffnessMatrix_of_infSup S_trial S_trial.space S_trial.basis hγ

/-- Exact algebraic degree-of-freedom formula `c = A⁻¹ *ᵥ f` for `galerkinFeSol`. -/
theorem dofEquiv_galerkinFeSol_eq_inv_mulVec {a : U →L[ℝ] U →L[ℝ] ℝ}
    {S_trial : NodalLagrangeSpace d N U}
    (ha : IsCoercive (a.bilinearComp S_trial.space.subtypeL S_trial.space.subtypeL))
    (ℓ : StrongDual ℝ U) (u_bar_h : U) :
    S_trial.dofEquiv ⟨galerkinFeSol ha ℓ u_bar_h, galerkinFeSol_mem ha ℓ u_bar_h⟩ =
      (feStiffnessMatrix a S_trial.shape S_trial.shape)⁻¹ *ᵥ
        feLoadVec a ℓ u_bar_h S_trial.shape := by
  obtain ⟨γ, hγ⟩ := exists_satisfiesInfSupWith_of_coercive ha
  have hsub_eq : (⟨galerkinFeSol ha ℓ u_bar_h, galerkinFeSol_mem ha ℓ u_bar_h⟩ : S_trial.space) =
      ⟨petrovGalerkinFeSol ℓ u_bar_h S_trial S_trial.space S_trial.basis hγ,
        petrovGalerkinFeSol_mem ℓ u_bar_h S_trial S_trial.space S_trial.basis hγ⟩ :=
    Subtype.ext (eq_petrovGalerkinFeSol ℓ u_bar_h S_trial S_trial.space S_trial.basis hγ
      (isDiscreteWeakSolution_galerkinFeSol ha ℓ u_bar_h))
  rw [hsub_eq, dofEquiv_petrovGalerkinFeSol_eq_inv_mulVec, funext S_trial.coe_basis_apply]

end DiscreteWellPosedness

/-! ### 2. Coordinate `ℓ²`, `ℓ¹`, and SPD Gram-Weighted Residual Norms (§2.5, §5, §6.1.4) -/

section CoordinateNorms

variable {d N : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Coordinate `ℓ²` norm `‖[φ(b_test_i)]_i‖_{ℓ²}` on `StrongDual ℝ V_h`. -/
def dualEuclidNorm (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h)
    (φ : StrongDual ℝ V_h) : ℝ :=
  ‖WithLp.toLp 2 (dualCoordEquiv V_h b_test φ)‖

theorem dualEuclidNorm_def (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h)
    (φ : StrongDual ℝ V_h) :
    dualEuclidNorm V_h b_test φ = ‖WithLp.toLp 2 (dualCoordEquiv V_h b_test φ)‖ := by
  rfl

/-- Nonnegativity of `dualEuclidNorm`. -/
theorem dualEuclidNorm_nonneg (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h)
    (φ : StrongDual ℝ V_h) : 0 ≤ dualEuclidNorm V_h b_test φ :=
  norm_nonneg _

@[simp, grind =]
theorem dualEuclidNorm_zero (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h) :
    dualEuclidNorm V_h b_test 0 = 0 := by simp [dualEuclidNorm_def]

@[simp, grind =]
theorem dualEuclidNorm_eq_zero_iff (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) (φ : StrongDual ℝ V_h) :
    dualEuclidNorm V_h b_test φ = 0 ↔ φ = 0 := by
  rw [dualEuclidNorm_def, norm_eq_zero, WithLp.toLp_eq_zero, LinearEquiv.map_eq_zero_iff]

/-- Triangle inequality for `dualEuclidNorm`. -/
theorem dualEuclidNorm_add_le (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h)
    (φ ψ : StrongDual ℝ V_h) :
    dualEuclidNorm V_h b_test (φ + ψ) ≤
      dualEuclidNorm V_h b_test φ + dualEuclidNorm V_h b_test ψ := by
  rw [dualEuclidNorm_def, map_add, WithLp.toLp_add]; exact norm_add_le _ _

/-- Standard coordinate `ℓ²` FEINN forward loss `L(w_N) = ‖r_h(π_h(w_N))‖_{ℓ²}`. -/
def feinnEuclidLoss (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) (w_N : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  feinnLoss a ℓ u_bar_h S_trial V_h (dualEuclidNorm V_h b_test) w_N

theorem feinnEuclidLoss_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnEuclidLoss a ℓ u_bar_h S_trial V_h b_test w_N =
      feinnLoss a ℓ u_bar_h S_trial V_h (dualEuclidNorm V_h b_test) w_N := by
  rfl

@[simp, grind =]
theorem feinnEuclidLoss_eq_norm_discreteResidualEuclid (a : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U)
    (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h)
    (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnEuclidLoss a ℓ u_bar_h S_trial V_h b_test w_N =
      ‖discreteResidualEuclid a ℓ u_bar_h (fun i ↦ (b_test i : U)) (S_trial.interp w_N)‖ := by
  rw [feinnEuclidLoss_def, feinnLoss_apply, dualEuclidNorm_def, dualCoordEquiv_discreteResidual,
    discreteResidualEuclid_def]

/-- Coordinate `ℓ¹` norm `∑_{i=1}^N |φ(b_test_i)|` on `StrongDual ℝ V_h`. -/
def dualL1Norm (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h)
    (φ : StrongDual ℝ V_h) : ℝ :=
  ∑ i : Fin N, |dualCoordEquiv V_h b_test φ i|

theorem dualL1Norm_def (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h)
    (φ : StrongDual ℝ V_h) :
    dualL1Norm V_h b_test φ = ∑ i : Fin N, |dualCoordEquiv V_h b_test φ i| := by
  rfl

/-- Nonnegativity of `dualL1Norm`. -/
theorem dualL1Norm_nonneg (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h)
    (φ : StrongDual ℝ V_h) : 0 ≤ dualL1Norm V_h b_test φ :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp, grind =]
theorem dualL1Norm_zero (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h) :
    dualL1Norm V_h b_test 0 = 0 := by simp [dualL1Norm_def]

@[simp, grind =]
theorem dualL1Norm_eq_zero_iff (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) (φ : StrongDual ℝ V_h) :
    dualL1Norm V_h b_test φ = 0 ↔ φ = 0 := by
  rw [dualL1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp only [Finset.mem_univ, true_imp_iff, abs_eq_zero]
  rw [← funext_iff, ← Pi.zero_def, LinearEquiv.map_eq_zero_iff]

/-- Triangle inequality for `dualL1Norm`. -/
theorem dualL1Norm_add_le (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h)
    (φ ψ : StrongDual ℝ V_h) :
    dualL1Norm V_h b_test (φ + ψ) ≤
      dualL1Norm V_h b_test φ + dualL1Norm V_h b_test ψ := by
  rw [dualL1Norm_def, dualL1Norm_def, dualL1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by rw [map_add, Pi.add_apply]; exact abs_add_le _ _

/-- Coordinate `ℓ¹` FEINN forward loss `L(w_N) = ‖r_h(π_h(w_N))‖_{ℓ¹}`. -/
def feinnL1Loss (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) (w_N : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  feinnLoss a ℓ u_bar_h S_trial V_h (dualL1Norm V_h b_test) w_N

theorem feinnL1Loss_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnL1Loss a ℓ u_bar_h S_trial V_h b_test w_N =
      feinnLoss a ℓ u_bar_h S_trial V_h (dualL1Norm V_h b_test) w_N := by
  rfl

@[simp, grind =]
theorem feinnL1Loss_apply (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnL1Loss a ℓ u_bar_h S_trial V_h b_test w_N =
      ∑ i : Fin N, |discreteResidualCoord a ℓ u_bar_h (fun j ↦ (b_test j : U))
        (S_trial.interp w_N) i| := by
  rw [feinnL1Loss_def, feinnLoss_apply, dualL1Norm_def, dualCoordEquiv_discreteResidual]

/-- Coordinate `ℓ²` residual norm is bounded above by the coordinate `ℓ¹` residual norm. -/
theorem dualEuclidNorm_le_dualL1Norm (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) (φ : StrongDual ℝ V_h) :
    dualEuclidNorm V_h b_test φ ≤ dualL1Norm V_h b_test φ := by
  set c := dualCoordEquiv V_h b_test φ
  refine le_of_sq_le_sq ?_ (dualL1Norm_nonneg V_h b_test φ)
  rw [dualEuclidNorm_def, PiLp.norm_sq_eq_of_L2, dualL1Norm_def, sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change ‖c i‖ ^ 2 ≤ (∑ j : Fin N, |c j|) * |c i|
  rw [Real.norm_eq_abs, sq]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (c j)) (Finset.mem_univ i)) (abs_nonneg (c i))

/-- Coordinate `ℓ¹` residual norm is bounded above by `√N` times `dualEuclidNorm`. -/
theorem dualL1Norm_le_sqrt_mul_dualEuclidNorm (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) (φ : StrongDual ℝ V_h) :
    dualL1Norm V_h b_test φ ≤ Real.sqrt N * dualEuclidNorm V_h b_test φ := by
  set c := dualCoordEquiv V_h b_test φ
  let ones : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ))
  let absc : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i : Fin N ↦ |c i|)
  have hinner : ⟪ones, absc⟫_ℝ = dualL1Norm V_h b_test φ := by
    rw [PiLp.inner_apply, dualL1Norm_def]
    exact Finset.sum_congr rfl fun i _ ↦ by change |c i| * 1 = |c i|; ring
  have hones : ‖ones‖ = Real.sqrt N := by
    have hsq : ‖ones‖ ^ 2 = (N : ℝ) := by rw [PiLp.norm_sq_eq_of_L2]; simp [ones]
    rw [← hsq, Real.sqrt_sq (norm_nonneg ones)]
  have habsc : ‖absc‖ = dualEuclidNorm V_h b_test φ := by
    have hsq : ‖absc‖ ^ 2 = (dualEuclidNorm V_h b_test φ) ^ 2 := by
      rw [dualEuclidNorm_def, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun i _ ↦ by change ‖|c i|‖ ^ 2 = ‖c i‖ ^ 2; simp
    exact le_antisymm (le_of_sq_le_sq hsq.le (dualEuclidNorm_nonneg V_h b_test φ))
      (le_of_sq_le_sq hsq.symm.le (norm_nonneg absc))
  calc dualL1Norm V_h b_test φ = ⟪ones, absc⟫_ℝ := hinner.symm
    _ ≤ ‖ones‖ * ‖absc‖ := real_inner_le_norm ones absc
    _ = Real.sqrt N * dualEuclidNorm V_h b_test φ := by rw [hones, habsc]

/-- FEINN `ℓ²` loss is bounded above by the FEINN `ℓ¹` loss. -/
theorem feinnEuclidLoss_le_feinnL1Loss (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnEuclidLoss a ℓ u_bar_h S_trial V_h b_test w_N ≤
      feinnL1Loss a ℓ u_bar_h S_trial V_h b_test w_N :=
  dualEuclidNorm_le_dualL1Norm V_h b_test _

/-- FEINN `ℓ¹` loss is bounded above by `√N` times the FEINN `ℓ²` loss. -/
theorem feinnL1Loss_le_sqrt_mul_feinnEuclidLoss (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnL1Loss a ℓ u_bar_h S_trial V_h b_test w_N ≤
      Real.sqrt N * feinnEuclidLoss a ℓ u_bar_h S_trial V_h b_test w_N :=
  dualL1Norm_le_sqrt_mul_dualEuclidNorm V_h b_test _

/-- Quadratic Gram-weighted residual norm `√(r ⬝ᵥ G *ᵥ r)` on `StrongDual ℝ V_h` induced by a
matrix `G : Matrix (Fin N) (Fin N) ℝ` and test basis `b_test`. -/
def dualWeightedNorm (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h)
    (G : Matrix (Fin N) (Fin N) ℝ) (φ : StrongDual ℝ V_h) : ℝ :=
  Real.sqrt (dotProduct (dualCoordEquiv V_h b_test φ) (G *ᵥ dualCoordEquiv V_h b_test φ))

theorem dualWeightedNorm_def (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h)
    (G : Matrix (Fin N) (Fin N) ℝ) (φ : StrongDual ℝ V_h) :
    dualWeightedNorm V_h b_test G φ =
      Real.sqrt (dotProduct (dualCoordEquiv V_h b_test φ) (G *ᵥ dualCoordEquiv V_h b_test φ)) := by
  rfl

/-- Nonnegativity of `dualWeightedNorm`. -/
theorem dualWeightedNorm_nonneg (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h)
    (G : Matrix (Fin N) (Fin N) ℝ) (φ : StrongDual ℝ V_h) :
    0 ≤ dualWeightedNorm V_h b_test G φ :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem dualWeightedNorm_zero (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h)
    (G : Matrix (Fin N) (Fin N) ℝ) :
    dualWeightedNorm V_h b_test G 0 = 0 := by simp [dualWeightedNorm_def]

/-- Squared identity `(dualWeightedNorm V_h b_test G φ) ^ 2 = r ⬝ᵥ G *ᵥ r` when `G` is positive
semidefinite. -/
theorem dualWeightedNorm_sq_of_posSemidef (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (φ : StrongDual ℝ V_h) :
    (dualWeightedNorm V_h b_test G φ) ^ 2 =
      dotProduct (dualCoordEquiv V_h b_test φ) (G *ᵥ dualCoordEquiv V_h b_test φ) := by
  rw [dualWeightedNorm_def, Real.sq_sqrt]
  simpa using hG.dotProduct_mulVec_nonneg (dualCoordEquiv V_h b_test φ)

/-- Positive definiteness of `G` makes `dualWeightedNorm V_h b_test G` strictly definite:
`dualWeightedNorm V_h b_test G φ = 0 ↔ φ = 0`. -/
theorem dualWeightedNorm_eq_zero_iff (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosDef) (φ : StrongDual ℝ V_h) :
    dualWeightedNorm V_h b_test G φ = 0 ↔ φ = 0 := by
  set c := dualCoordEquiv V_h b_test φ
  have hnn : 0 ≤ c ⬝ᵥ G *ᵥ c := by simpa using hG.posSemidef.dotProduct_mulVec_nonneg c
  rw [dualWeightedNorm_def, Real.sqrt_eq_zero hnn]
  refine ⟨fun h0 ↦ ?_, fun hφ ↦ by simp [c, hφ]⟩
  apply (dualCoordEquiv V_h b_test).map_eq_zero_iff.mp
  by_contra hc
  exact (hG.dotProduct_mulVec_pos hc).ne' (by simpa using h0)

@[simp, grind =]
theorem dualWeightedNorm_one_eq_dualEuclidNorm (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) (φ : StrongDual ℝ V_h) :
    dualWeightedNorm V_h b_test 1 φ = dualEuclidNorm V_h b_test φ := by
  set c := dualCoordEquiv V_h b_test φ
  rw [dualWeightedNorm_def, Matrix.one_mulVec, dualEuclidNorm_def, ← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  rw [PiLp.norm_sq_eq_of_L2, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by
    change c i * c i = ‖c i‖ ^ 2; rw [Real.norm_eq_abs, sq_abs, sq]

/-- Triangle inequality for `dualWeightedNorm` when `G` is positive definite. -/
theorem dualWeightedNorm_add_le (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosDef) (φ ψ : StrongDual ℝ V_h) :
    dualWeightedNorm V_h b_test G (φ + ψ) ≤
      dualWeightedNorm V_h b_test G φ + dualWeightedNorm V_h b_test G ψ := by
  set x := dualCoordEquiv V_h b_test φ
  set y := dualCoordEquiv V_h b_test ψ
  have hcs_sq : (x ⬝ᵥ G *ᵥ y) ^ 2 ≤
      (dualWeightedNorm V_h b_test G φ * dualWeightedNorm V_h b_test G ψ) ^ 2 := by
    rw [mul_pow, dualWeightedNorm_sq_of_posSemidef V_h b_test hG.posSemidef φ,
      dualWeightedNorm_sq_of_posSemidef V_h b_test hG.posSemidef ψ, sq]
    simpa using hG.star_dotProduct_mulVec_mul_le x y
  have hcs : x ⬝ᵥ G *ᵥ y ≤
      dualWeightedNorm V_h b_test G φ * dualWeightedNorm V_h b_test G ψ :=
    (le_abs_self _).trans (abs_le_of_sq_le_sq hcs_sq
      (mul_nonneg (dualWeightedNorm_nonneg V_h b_test G φ)
        (dualWeightedNorm_nonneg V_h b_test G ψ)))
  have hsymm : y ⬝ᵥ G *ᵥ x = x ⬝ᵥ G *ᵥ y := by
    simpa using hG.isHermitian.star_dotProduct_mulVec_comm y x
  refine le_of_sq_le_sq ?_
    (add_nonneg (dualWeightedNorm_nonneg V_h b_test G φ)
      (dualWeightedNorm_nonneg V_h b_test G ψ))
  rw [dualWeightedNorm_sq_of_posSemidef V_h b_test hG.posSemidef (φ + ψ), add_sq,
    dualWeightedNorm_sq_of_posSemidef V_h b_test hG.posSemidef φ,
    dualWeightedNorm_sq_of_posSemidef V_h b_test hG.posSemidef ψ, map_add]
  change (x + y) ⬝ᵥ G *ᵥ (x + y) ≤
    x ⬝ᵥ G *ᵥ x + 2 * dualWeightedNorm V_h b_test G φ * dualWeightedNorm V_h b_test G ψ +
      y ⬝ᵥ G *ᵥ y
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsymm]
  linarith

end CoordinateNorms

/-! ### 3. Discrete `L²` Mass Projection and Quasi-Uniform Spectral Scaling (§2.5) -/

section DiscreteMassProjection

variable {d N : ℕ} {U H_L2 : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup H_L2] [InnerProductSpace ℝ H_L2]

/-- Discrete `L²` mass isomorphism `M_h : V_h ≃L[ℝ] StrongDual ℝ V_h` induced by a continuous
linear map `ι_L2 : U →L[ℝ] H_L2` that is injective on the finite-dimensional test space `V_h`. -/
def discreteMassEquiv (V_h : Submodule ℝ U) [FiniteDimensional ℝ V_h]
    (ι_L2 : U →L[ℝ] H_L2) (h_inj : ∀ v ∈ V_h, ι_L2 v = 0 → v = 0) :
    V_h ≃L[ℝ] StrongDual ℝ V_h :=
  let ι_h : V_h →L[ℝ] H_L2 := ι_L2.comp V_h.subtypeL
  have hι_inj : Function.Injective ι_h :=
    (injective_iff_map_eq_zero ι_h).mpr fun v hv ↦ Subtype.ext (h_inj v.1 v.2 hv)
  ((ι_h.gelfandDual.comp ι_h : V_h →ₗ[ℝ] StrongDual ℝ V_h).linearEquivOfInjective
    ((ContinuousLinearMap.gelfandDual_comp_injective_iff ι_h).mpr hι_inj)
    (ContinuousLinearMap.dual_finrank_eq (𝕜 := ℝ) (E := V_h)).symm).toContinuousLinearEquiv

@[simp, grind =]
theorem discreteMassEquiv_apply (V_h : Submodule ℝ U) [FiniteDimensional ℝ V_h]
    (ι_L2 : U →L[ℝ] H_L2) (h_inj : ∀ v ∈ V_h, ι_L2 v = 0 → v = 0) (z_h v_h : V_h) :
    discreteMassEquiv V_h ι_L2 h_inj z_h v_h = ⟪ι_L2 z_h.1, ι_L2 v_h.1⟫_ℝ := by
  simp [discreteMassEquiv]

/-- Discrete `L²` mass projection `M_h⁻¹ : StrongDual ℝ V_h →L[ℝ] V_h` induced by `ι_L2`. -/
def discreteMassProj (V_h : Submodule ℝ U) [FiniteDimensional ℝ V_h]
    (ι_L2 : U →L[ℝ] H_L2) (h_inj : ∀ v ∈ V_h, ι_L2 v = 0 → v = 0) :
    StrongDual ℝ V_h →L[ℝ] V_h :=
  (discreteMassEquiv V_h ι_L2 h_inj).symm.toContinuousLinearMap

theorem discreteMassProj_def (V_h : Submodule ℝ U) [FiniteDimensional ℝ V_h]
    (ι_L2 : U →L[ℝ] H_L2) (h_inj : ∀ v ∈ V_h, ι_L2 v = 0 → v = 0) (φ : StrongDual ℝ V_h) :
    discreteMassProj V_h ι_L2 h_inj φ = (discreteMassEquiv V_h ι_L2 h_inj).symm φ := by
  rfl

/-- Defining `L²` variational identity `⟪ι_L2 (M_h⁻¹ φ), ι_L2 v_h⟫_ℝ = φ v_h` for all `v_h : V_h`.
-/
@[simp, grind =]
theorem apply_inner_discreteMassProj_eq (V_h : Submodule ℝ U) [FiniteDimensional ℝ V_h]
    (ι_L2 : U →L[ℝ] H_L2) (h_inj : ∀ v ∈ V_h, ι_L2 v = 0 → v = 0)
    (φ : StrongDual ℝ V_h) (v_h : V_h) :
    ⟪ι_L2 (discreteMassProj V_h ι_L2 h_inj φ).1, ι_L2 v_h.1⟫_ℝ = φ v_h := by
  rw [← discreteMassEquiv_apply V_h ι_L2 h_inj (discreteMassProj V_h ι_L2 h_inj φ) v_h,
    discreteMassProj_def, ContinuousLinearEquiv.apply_symm_apply]

/-- Uniqueness characterization of `discreteMassProj`: any `z_h : V_h` satisfying
`⟪ι_L2 z_h.1, ι_L2 v_h.1⟫_ℝ = φ v_h` for all `v_h : V_h` equals `discreteMassProj V_h ι_L2 h_inj φ`.
-/
theorem eq_discreteMassProj (V_h : Submodule ℝ U) [FiniteDimensional ℝ V_h]
    (ι_L2 : U →L[ℝ] H_L2) (h_inj : ∀ v ∈ V_h, ι_L2 v = 0 → v = 0)
    {φ : StrongDual ℝ V_h} {z_h : V_h}
    (hz : ∀ v_h : V_h, ⟪ι_L2 z_h.1, ι_L2 v_h.1⟫_ℝ = φ v_h) :
    z_h = discreteMassProj V_h ι_L2 h_inj φ := by
  set p := discreteMassProj V_h ι_L2 h_inj φ
  have h1 := hz (z_h - p)
  have h2 := apply_inner_discreteMassProj_eq V_h ι_L2 h_inj φ (z_h - p)
  have hdiff : ⟪ι_L2 (z_h - p).1, ι_L2 (z_h - p).1⟫_ℝ = 0 := by
    have heq : ι_L2 (z_h - p).1 = ι_L2 z_h.1 - ι_L2 p.1 := by rw [Submodule.coe_sub, map_sub]
    rw [heq, inner_sub_left, ← heq]
    linarith
  exact sub_eq_zero.mp (Subtype.ext (h_inj (z_h - p).1 (z_h - p).2 (inner_self_eq_zero.mp hdiff)))

/-- Finite element `L²` mass matrix `(M_h)_{ij} = ⟪ι_L2 (φ_test i), ι_L2 (φ_test j)⟫_ℝ`. -/
def feMassMatrix (ι_L2 : U →L[ℝ] H_L2) (φ_test : Fin N → U) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ⟪ι_L2 (φ_test i), ι_L2 (φ_test j)⟫_ℝ

theorem feMassMatrix_def (ι_L2 : U →L[ℝ] H_L2) (φ_test : Fin N → U) :
    feMassMatrix ι_L2 φ_test = Matrix.of fun i j ↦ ⟪ι_L2 (φ_test i), ι_L2 (φ_test j)⟫_ℝ := by
  rfl

@[simp, grind =]
theorem feMassMatrix_apply (ι_L2 : U →L[ℝ] H_L2) (φ_test : Fin N → U) (i j : Fin N) :
    feMassMatrix ι_L2 φ_test i j = ⟪ι_L2 (φ_test i), ι_L2 (φ_test j)⟫_ℝ := by
  rfl

private lemma dotProduct_mulVec_feMassMatrix (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) (ι_L2 : U →L[ℝ] H_L2) (c₁ c₂ : Fin N → ℝ) :
    c₁ ⬝ᵥ (feMassMatrix ι_L2 (fun i ↦ (b_test i : U))) *ᵥ c₂ =
      ⟪ι_L2 ((∑ i : Fin N, c₁ i • b_test i : V_h) : U),
        ι_L2 ((∑ j : Fin N, c₂ j • b_test j : V_h) : U)⟫_ℝ := by
  rw [Submodule.coe_sum, map_sum, sum_inner, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Submodule.coe_sum, map_sum, inner_sum, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [feMassMatrix_apply, Submodule.coe_smul_of_tower, map_smul, inner_smul_left,
    inner_smul_right, conj_trivial]
  ring

/-- Positive definiteness of the finite element `L²` mass matrix associated with a basis `b_test` of
`V_h` when `ι_L2` is injective on `V_h`. -/
theorem posDef_feMassMatrix (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h)
    (ι_L2 : U →L[ℝ] H_L2) (h_inj : ∀ v ∈ V_h, ι_L2 v = 0 → v = 0) :
    (feMassMatrix ι_L2 (fun i ↦ (b_test i : U))).PosDef := by
  have hsymm : (feMassMatrix ι_L2 (fun i ↦ (b_test i : U))).IsHermitian := by
    ext i j; simp [feMassMatrix_apply, real_inner_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun c hc ↦ ?_
  change 0 < c ⬝ᵥ (feMassMatrix ι_L2 (fun i ↦ (b_test i : U))) *ᵥ c
  rw [dotProduct_mulVec_feMassMatrix, real_inner_self_eq_norm_sq]
  apply sq_pos_of_ne_zero
  intro h0
  have hv0 : ∑ i : Fin N, c i • b_test i = 0 :=
    Subtype.ext (h_inj _ (Subtype.prop _) (norm_eq_zero.mp h0))
  exact hc (funext (Fintype.linearIndependent_iff.mp b_test.linearIndependent c hv0))

/-- Mass-projected `L²` FEINN forward loss `L(w_N) = ‖ι_L2 (M_h⁻¹ R_h(π_h(w_N)))‖_{L²}`. -/
def feinnMassL2Loss (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U) [FiniteDimensional ℝ V_h]
    (ι_L2 : U →L[ℝ] H_L2) (h_inj : ∀ v ∈ V_h, ι_L2 v = 0 → v = 0)
    (w_N : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  feinnLoss a ℓ u_bar_h S_trial V_h
    (fun φ ↦ ‖ι_L2 (discreteMassProj V_h ι_L2 h_inj φ).1‖) w_N

theorem feinnMassL2Loss_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U) [FiniteDimensional ℝ V_h]
    (ι_L2 : U →L[ℝ] H_L2) (h_inj : ∀ v ∈ V_h, ι_L2 v = 0 → v = 0)
    (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnMassL2Loss a ℓ u_bar_h S_trial V_h ι_L2 h_inj w_N =
      feinnLoss a ℓ u_bar_h S_trial V_h
        (fun φ ↦ ‖ι_L2 (discreteMassProj V_h ι_L2 h_inj φ).1‖) w_N := by
  rfl

@[simp, grind =]
theorem feinnMassL2Loss_apply (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U) [FiniteDimensional ℝ V_h]
    (ι_L2 : U →L[ℝ] H_L2) (h_inj : ∀ v ∈ V_h, ι_L2 v = 0 → v = 0)
    (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnMassL2Loss a ℓ u_bar_h S_trial V_h ι_L2 h_inj w_N =
      ‖ι_L2 (discreteMassProj V_h ι_L2 h_inj
        (discreteResidual a ℓ u_bar_h V_h (S_trial.interp w_N))).1‖ := by
  rfl

/-- Vanishing of `feinnMassL2Loss` is equivalent to vanishing of the discrete residual on `V_h`. -/
theorem feinnMassL2Loss_eq_zero_iff (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    [FiniteDimensional ℝ V_h] (ι_L2 : U →L[ℝ] H_L2)
    (h_inj : ∀ v ∈ V_h, ι_L2 v = 0 → v = 0) (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnMassL2Loss a ℓ u_bar_h S_trial V_h ι_L2 h_inj w_N = 0 ↔
      discreteResidual a ℓ u_bar_h V_h (S_trial.interp w_N) = 0 := by
  set φ := discreteResidual a ℓ u_bar_h V_h (S_trial.interp w_N)
  rw [feinnMassL2Loss_apply, norm_eq_zero]
  refine ⟨fun h0 ↦ ?_, fun hφ ↦ ?_⟩
  · ext v_h
    have hp0 : (discreteMassProj V_h ι_L2 h_inj φ).1 = 0 := h_inj _ (Subtype.prop _) h0
    rw [← apply_inner_discreteMassProj_eq V_h ι_L2 h_inj φ v_h, hp0, map_zero, inner_zero_left,
      zero_apply]
  · change ι_L2 (discreteMassProj V_h ι_L2 h_inj φ).1 = 0
    rw [hφ, map_zero, Submodule.coe_zero, map_zero]

/-- Squared `L²` norm of `discreteMassProj V_h ι_L2 h_inj φ` equals `r ⬝ᵥ M_h⁻¹ *ᵥ r`. -/
theorem norm_discreteMassProj_sq_eq_dotProduct_inv_feMassMatrix
    (V_h : Submodule ℝ U) [FiniteDimensional ℝ V_h] (b_test : Module.Basis (Fin N) ℝ V_h)
    (ι_L2 : U →L[ℝ] H_L2) (h_inj : ∀ v ∈ V_h, ι_L2 v = 0 → v = 0)
    (φ : StrongDual ℝ V_h) :
    ‖ι_L2 (discreteMassProj V_h ι_L2 h_inj φ).1‖ ^ 2 =
      dotProduct (dualCoordEquiv V_h b_test φ)
        ((feMassMatrix ι_L2 (fun i ↦ (b_test i : U)))⁻¹ *ᵥ dualCoordEquiv V_h b_test φ) := by
  set z := discreteMassProj V_h ι_L2 h_inj φ
  set c := b_test.equivFun z
  set r := dualCoordEquiv V_h b_test φ
  set M_h := feMassMatrix ι_L2 (fun i ↦ (b_test i : U))
  have hM : M_h.PosDef := posDef_feMassMatrix V_h b_test ι_L2 h_inj
  have hz_sum : (∑ j : Fin N, c j • b_test j : V_h) = z := b_test.sum_equivFun z
  have hMc : M_h *ᵥ c = r := by
    ext i
    have hvar : ⟪ι_L2 z.1, ι_L2 (b_test i).1⟫_ℝ = φ (b_test i) :=
      apply_inner_discreteMassProj_eq V_h ι_L2 h_inj φ (b_test i)
    rw [← hz_sum] at hvar
    change (M_h *ᵥ c) i = φ (b_test i)
    rw [Matrix.mulVec, dotProduct, ← hvar]
    simp only [M_h, feMassMatrix_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      map_sum, map_smul, sum_inner, inner_smul_left, conj_trivial]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm, mul_comm]
  have hc_eq : c = M_h⁻¹ *ᵥ r := by
    rw [← hMc, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (M_h.isUnit_iff_isUnit_det.mp hM.isUnit), Matrix.one_mulVec]
  change ‖ι_L2 z.1‖ ^ 2 = r ⬝ᵥ M_h⁻¹ *ᵥ r
  rw [← real_inner_self_eq_norm_sq, ← hz_sum,
    ← dotProduct_mulVec_feMassMatrix V_h b_test ι_L2 c c, hMc, hc_eq]
  exact dotProduct_comm (M_h⁻¹ *ᵥ r) r

/-- Exact quadratic matrix identity `(feinnMassL2Loss ...) ^ 2 = r ⬝ᵥ M_h⁻¹ *ᵥ r`. -/
theorem feinnMassL2Loss_sq_eq_dotProduct_inv_feMassMatrix
    (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U) [FiniteDimensional ℝ V_h]
    (b_test : Module.Basis (Fin N) ℝ V_h) (ι_L2 : U →L[ℝ] H_L2)
    (h_inj : ∀ v ∈ V_h, ι_L2 v = 0 → v = 0) (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    (feinnMassL2Loss a ℓ u_bar_h S_trial V_h ι_L2 h_inj w_N) ^ 2 =
      dotProduct (discreteResidualCoord a ℓ u_bar_h (fun i ↦ (b_test i : U)) (S_trial.interp w_N))
        ((feMassMatrix ι_L2 (fun i ↦ (b_test i : U)))⁻¹ *ᵥ
          discreteResidualCoord a ℓ u_bar_h (fun i ↦ (b_test i : U)) (S_trial.interp w_N)) := by
  simpa only [feinnMassL2Loss_apply, dualCoordEquiv_discreteResidual] using
    norm_discreteMassProj_sq_eq_dotProduct_inv_feMassMatrix V_h b_test ι_L2 h_inj
      (discreteResidual a ℓ u_bar_h V_h (S_trial.interp w_N))

/-- `feinnMassL2Loss` coincides with `feinnLoss` under `dualWeightedNorm` weighted by `M_h⁻¹`. -/
theorem feinnMassL2Loss_eq_dualWeightedNorm
    (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U) [FiniteDimensional ℝ V_h]
    (b_test : Module.Basis (Fin N) ℝ V_h) (ι_L2 : U →L[ℝ] H_L2)
    (h_inj : ∀ v ∈ V_h, ι_L2 v = 0 → v = 0) (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnMassL2Loss a ℓ u_bar_h S_trial V_h ι_L2 h_inj w_N =
      feinnLoss a ℓ u_bar_h S_trial V_h
        (dualWeightedNorm V_h b_test (feMassMatrix ι_L2 (fun i ↦ (b_test i : U)))⁻¹) w_N := by
  rw [feinnLoss_apply, dualWeightedNorm_def, dualCoordEquiv_discreteResidual,
    ← feinnMassL2Loss_sq_eq_dotProduct_inv_feMassMatrix a ℓ u_bar_h S_trial V_h b_test ι_L2
      h_inj w_N,
    Real.sqrt_sq (by rw [feinnMassL2Loss_apply]; exact norm_nonneg _)]

/-- Quasi-uniform mass-matrix spectral equivalence: if `c₁ * s * ‖c‖_{ℓ²}² ≤ c ⬝ᵥ M_h *ᵥ c ≤
c₂ * s * ‖c‖_{ℓ²}²` with `0 < c₁`, `0 < c₂`, `0 < s`, then `feinnMassL2Loss` is two-sidedly
equivalent to `feinnEuclidLoss` with scaling constants `1 / √(c₂ * s)` and `1 / √(c₁ * s)`. -/
theorem feinnMassL2Loss_bounds_of_spectral_feMassMatrix
    (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U) [FiniteDimensional ℝ V_h]
    (b_test : Module.Basis (Fin N) ℝ V_h) (ι_L2 : U →L[ℝ] H_L2)
    (h_inj : ∀ v ∈ V_h, ι_L2 v = 0 → v = 0) {c₁ c₂ s : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hs : 0 < s)
    (hspec : ∀ c : Fin N → ℝ,
      c₁ * s * ‖WithLp.toLp 2 c‖ ^ 2 ≤
          dotProduct c ((feMassMatrix ι_L2 (fun i ↦ (b_test i : U))) *ᵥ c) ∧
        dotProduct c ((feMassMatrix ι_L2 (fun i ↦ (b_test i : U))) *ᵥ c) ≤
          c₂ * s * ‖WithLp.toLp 2 c‖ ^ 2)
    (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    (1 / Real.sqrt (c₂ * s)) * feinnEuclidLoss a ℓ u_bar_h S_trial V_h b_test w_N ≤
        feinnMassL2Loss a ℓ u_bar_h S_trial V_h ι_L2 h_inj w_N ∧
      feinnMassL2Loss a ℓ u_bar_h S_trial V_h ι_L2 h_inj w_N ≤
        (1 / Real.sqrt (c₁ * s)) * feinnEuclidLoss a ℓ u_bar_h S_trial V_h b_test w_N := by
  set M_h := feMassMatrix ι_L2 (fun i ↦ (b_test i : U))
  set r := discreteResidualCoord a ℓ u_bar_h (fun i ↦ (b_test i : U)) (S_trial.interp w_N)
  set c := M_h⁻¹ *ᵥ r
  have hM : M_h.PosDef := posDef_feMassMatrix V_h b_test ι_L2 h_inj
  have hMc : M_h *ᵥ c = r := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (M_h.isUnit_iff_isUnit_det.mp hM.isUnit),
      Matrix.one_mulVec]
  have hquad : feinnMassL2Loss a ℓ u_bar_h S_trial V_h ι_L2 h_inj w_N ^ 2 = c ⬝ᵥ M_h *ᵥ c := by
    rw [feinnMassL2Loss_sq_eq_dotProduct_inv_feMassMatrix a ℓ u_bar_h S_trial V_h b_test ι_L2
      h_inj w_N, hMc]
    exact dotProduct_comm r c
  have heucl : feinnEuclidLoss a ℓ u_bar_h S_trial V_h b_test w_N = ‖WithLp.toLp 2 r‖ := by
    rw [feinnEuclidLoss_eq_norm_discreteResidualEuclid, discreteResidualEuclid_def]
  have hcr_le : c ⬝ᵥ r ≤ ‖WithLp.toLp 2 r‖ * ‖WithLp.toLp 2 c‖ := by
    have hin : c ⬝ᵥ r = ⟪WithLp.toLp 2 r, WithLp.toLp 2 c⟫_ℝ := by
      rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hin]; exact real_inner_le_norm _ _
  have hrr_eq : r ⬝ᵥ r = ‖WithLp.toLp 2 r‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change r i * r i = ‖r i‖ ^ 2; rw [Real.norm_eq_abs, sq_abs, sq]
  have hloss_nn : 0 ≤ feinnMassL2Loss a ℓ u_bar_h S_trial V_h ι_L2 h_inj w_N := by
    rw [feinnMassL2Loss_apply]; exact norm_nonneg _
  constructor
  · refine le_of_sq_le_sq ?_ hloss_nn
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (mul_pos hc₂ hs).le, heucl, hquad]
    by_cases hr0 : ‖WithLp.toLp 2 r‖ = 0
    · rw [hr0, zero_pow two_ne_zero, mul_zero]
      simpa using hM.posSemidef.dotProduct_mulVec_nonneg c
    · have hrpos : 0 < ‖WithLp.toLp 2 r‖ ^ 2 :=
        sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0))
      have hcs : (r ⬝ᵥ r) ^ 2 ≤ (r ⬝ᵥ M_h *ᵥ r) * (c ⬝ᵥ M_h *ᵥ c) := by
        have hcs0 : (r ⬝ᵥ M_h *ᵥ c) ^ 2 ≤ (r ⬝ᵥ M_h *ᵥ r) * (c ⬝ᵥ M_h *ᵥ c) := by
          rw [sq]; simpa using hM.star_dotProduct_mulVec_mul_le r c
        have hlhs : r ⬝ᵥ M_h *ᵥ c = r ⬝ᵥ r := by rw [hMc]
        rwa [hlhs] at hcs0
      rw [hrr_eq] at hcs
      have hnn_c : 0 ≤ c ⬝ᵥ M_h *ᵥ c := by simpa using hM.posSemidef.dotProduct_mulVec_nonneg c
      have h1 : (‖WithLp.toLp 2 r‖ ^ 2) * (‖WithLp.toLp 2 r‖ ^ 2) ≤
          (c₂ * s * (c ⬝ᵥ M_h *ᵥ c)) * ‖WithLp.toLp 2 r‖ ^ 2 := by
        calc (‖WithLp.toLp 2 r‖ ^ 2) * (‖WithLp.toLp 2 r‖ ^ 2)
            = (‖WithLp.toLp 2 r‖ ^ 2) ^ 2 := (sq _).symm
          _ ≤ (r ⬝ᵥ M_h *ᵥ r) * (c ⬝ᵥ M_h *ᵥ c) := hcs
          _ ≤ (c₂ * s * ‖WithLp.toLp 2 r‖ ^ 2) * (c ⬝ᵥ M_h *ᵥ c) :=
              mul_le_mul_of_nonneg_right (hspec r).2 hnn_c
          _ = (c₂ * s * (c ⬝ᵥ M_h *ᵥ c)) * ‖WithLp.toLp 2 r‖ ^ 2 := by ring
      rw [one_div_mul_eq_div, div_le_iff₀ (mul_pos hc₂ hs)]
      linarith [le_of_mul_le_mul_right h1 hrpos]
  · refine le_of_sq_le_sq ?_ (mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _))
      (by rw [heucl]; exact norm_nonneg _))
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (mul_pos hc₁ hs).le, heucl, hquad]
    have hlb_c : c₁ * s * ‖WithLp.toLp 2 c‖ ^ 2 ≤ ‖WithLp.toLp 2 r‖ * ‖WithLp.toLp 2 c‖ :=
      (hspec c).1.trans (hMc.symm ▸ hcr_le)
    have hc_bound : c₁ * s * ‖WithLp.toLp 2 c‖ ≤ ‖WithLp.toLp 2 r‖ := by
      rcases eq_or_lt_of_le (norm_nonneg (WithLp.toLp 2 c)) with hc0 | hcpos
      · rw [← hc0, mul_zero]; exact norm_nonneg _
      · exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hlb_c) hcpos
    rw [hMc, one_div_mul_eq_div, le_div_iff₀ (mul_pos hc₁ hs)]
    calc (c ⬝ᵥ r) * (c₁ * s) ≤ (‖WithLp.toLp 2 r‖ * ‖WithLp.toLp 2 c‖) * (c₁ * s) :=
          mul_le_mul_of_nonneg_right hcr_le (mul_pos hc₁ hs).le
      _ = ‖WithLp.toLp 2 r‖ * (c₁ * s * ‖WithLp.toLp 2 c‖) := by ring
      _ ≤ ‖WithLp.toLp 2 r‖ * ‖WithLp.toLp 2 r‖ :=
          mul_le_mul_of_nonneg_left hc_bound (norm_nonneg _)
      _ = ‖WithLp.toLp 2 r‖ ^ 2 := (sq _).symm

end DiscreteMassProjection

/-! ### 4. Discrete Riesz Projector and Spectrally Equivalent Preconditioners (§2.5) -/

section DiscreteRieszProjector

variable {d N : ℕ} {U H_L2 : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup H_L2] [InnerProductSpace ℝ H_L2]

/-- Discrete Riesz projector `B_h⁻¹ : StrongDual ℝ V_h →L[ℝ] V_h` induced by the ambient Hilbert
inner product of `U` restricted to a complete test subspace `V_h`. -/
def discreteRieszProj (V_h : Submodule ℝ U) [CompleteSpace V_h] :
    StrongDual ℝ V_h →L[ℝ] V_h :=
  (InnerProductSpace.toDual ℝ V_h).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem discreteRieszProj_def (V_h : Submodule ℝ U) [CompleteSpace V_h] :
    discreteRieszProj V_h =
      (InnerProductSpace.toDual ℝ V_h).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  rfl

/-- Subspace inner-product variational identity `⟪B_h⁻¹ φ, v_h⟫_ℝ = φ v_h`. -/
@[grind =]
theorem inner_discreteRieszProj_apply (V_h : Submodule ℝ U) [CompleteSpace V_h]
    (φ : StrongDual ℝ V_h) (v_h : V_h) :
    ⟪discreteRieszProj V_h φ, v_h⟫_ℝ = φ v_h := by
  change ⟪(InnerProductSpace.toDual ℝ V_h).symm φ, v_h⟫_ℝ = φ v_h
  exact InnerProductSpace.toDual_symm_apply

/-- Defining `U`-inner-product variational identity `⟪(B_h⁻¹ φ : U), v_h.1⟫_ℝ = φ v_h`. -/
@[simp, grind =]
theorem inner_discreteRieszProj_eq (V_h : Submodule ℝ U) [CompleteSpace V_h]
    (φ : StrongDual ℝ V_h) (v_h : V_h) :
    ⟪(discreteRieszProj V_h φ : U), v_h.1⟫_ℝ = φ v_h :=
  inner_discreteRieszProj_apply V_h φ v_h

/-- Uniqueness characterization of `discreteRieszProj`. -/
theorem eq_discreteRieszProj (V_h : Submodule ℝ U) [CompleteSpace V_h]
    {φ : StrongDual ℝ V_h} {z_h : V_h}
    (hz : ∀ v_h : V_h, ⟪(z_h : U), v_h.1⟫_ℝ = φ v_h) :
    z_h = discreteRieszProj V_h φ := by
  refine ext_inner_right ℝ fun v_h ↦ ?_
  change ⟪(z_h : U), v_h.1⟫_ℝ = ⟪(discreteRieszProj V_h φ : U), v_h.1⟫_ℝ
  rw [hz v_h, inner_discreteRieszProj_eq]

/-- Subspace-norm isometry `‖discreteRieszProj V_h φ‖ = ‖φ‖`. -/
@[grind =]
theorem norm_discreteRieszProj_apply (V_h : Submodule ℝ U) [CompleteSpace V_h]
    (φ : StrongDual ℝ V_h) :
    ‖discreteRieszProj V_h φ‖ = ‖φ‖ := by
  rw [discreteRieszProj_def]
  exact (InnerProductSpace.toDual ℝ V_h).symm.norm_map φ

/-- Exact dual-norm isometry `‖(discreteRieszProj V_h φ : U)‖ = ‖φ‖`. -/
@[simp, grind =]
theorem norm_discreteRieszProj_eq (V_h : Submodule ℝ U) [CompleteSpace V_h]
    (φ : StrongDual ℝ V_h) :
    ‖(discreteRieszProj V_h φ : U)‖ = ‖φ‖ := by
  rw [Submodule.norm_coe, norm_discreteRieszProj_apply]

/-- `discreteRieszProj V_h` is an exact SPD Riesz preconditioner with spectral constants `1, 1`. -/
theorem isRieszPreconditioner_discreteRieszProj (V_h : Submodule ℝ U) [CompleteSpace V_h] :
    (discreteRieszProj V_h).IsRieszPreconditioner 1 1 :=
  ContinuousLinearMap.isRieszPreconditioner_toDual_symm

/-- Riesz-preconditioned `L²` FEINN forward loss `‖ι_L2 (B_h⁻¹ R_h(π_h(w_N)))‖_{L²}`. -/
def feinnRieszL2Loss (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U) [CompleteSpace V_h]
    (ι_L2 : U →L[ℝ] H_L2) (w_N : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  feinnLoss a ℓ u_bar_h S_trial V_h (fun φ ↦ ‖ι_L2 (discreteRieszProj V_h φ : U)‖) w_N

theorem feinnRieszL2Loss_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U) [CompleteSpace V_h]
    (ι_L2 : U →L[ℝ] H_L2) (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnRieszL2Loss a ℓ u_bar_h S_trial V_h ι_L2 w_N =
      feinnLoss a ℓ u_bar_h S_trial V_h (fun φ ↦ ‖ι_L2 (discreteRieszProj V_h φ : U)‖) w_N := by
  rfl

@[simp, grind =]
theorem feinnRieszL2Loss_apply (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U) [CompleteSpace V_h]
    (ι_L2 : U →L[ℝ] H_L2) (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnRieszL2Loss a ℓ u_bar_h S_trial V_h ι_L2 w_N =
      ‖ι_L2 (discreteRieszProj V_h
        (discreteResidual a ℓ u_bar_h V_h (S_trial.interp w_N)) : U)‖ := by
  rfl

/-- Riesz-preconditioned energy-norm (`U` / `H¹`) FEINN forward loss
`‖B_h⁻¹ R_h(π_h(w_N))‖_U`. -/
def feinnRieszEnergyLoss (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U) [CompleteSpace V_h]
    (w_N : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  feinnLoss a ℓ u_bar_h S_trial V_h (fun φ ↦ ‖(discreteRieszProj V_h φ : U)‖) w_N

theorem feinnRieszEnergyLoss_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U) [CompleteSpace V_h]
    (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnRieszEnergyLoss a ℓ u_bar_h S_trial V_h w_N =
      feinnLoss a ℓ u_bar_h S_trial V_h (fun φ ↦ ‖(discreteRieszProj V_h φ : U)‖) w_N := by
  rfl

@[simp, grind =]
theorem feinnRieszEnergyLoss_eq_norm_discreteResidual (a : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U)
    (V_h : Submodule ℝ U) [CompleteSpace V_h] (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnRieszEnergyLoss a ℓ u_bar_h S_trial V_h w_N =
      ‖discreteResidual a ℓ u_bar_h V_h (S_trial.interp w_N)‖ := by
  rw [feinnRieszEnergyLoss_def, feinnLoss_apply, norm_discreteRieszProj_eq]

/-- `feinnRieszL2Loss` is bounded above by `‖ι_L2‖` times `feinnRieszEnergyLoss`. -/
theorem feinnRieszL2Loss_le_opNorm_mul_feinnRieszEnergyLoss
    (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U) [CompleteSpace V_h]
    (ι_L2 : U →L[ℝ] H_L2) (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnRieszL2Loss a ℓ u_bar_h S_trial V_h ι_L2 w_N ≤
      ‖ι_L2‖ * feinnRieszEnergyLoss a ℓ u_bar_h S_trial V_h w_N := by
  rw [feinnRieszL2Loss_apply, feinnRieszEnergyLoss_def, feinnLoss_apply]
  exact ι_L2.le_opNorm _

/-- Given a finite test basis `b_test` on `V_h`, `feinnRieszEnergyLoss` equals `dualWeightedNorm`
with inverse `U`-Gram matrix `B_h⁻¹`. -/
theorem feinnRieszEnergyLoss_eq_dualWeightedNorm
    (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U) [CompleteSpace V_h]
    (b_test : Module.Basis (Fin N) ℝ V_h) (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnRieszEnergyLoss a ℓ u_bar_h S_trial V_h w_N =
      feinnLoss a ℓ u_bar_h S_trial V_h
        (dualWeightedNorm V_h b_test
          (feMassMatrix (ContinuousLinearMap.id ℝ U) (fun i ↦ (b_test i : U)))⁻¹) w_N := by
  have : FiniteDimensional ℝ V_h := Module.Finite.of_basis b_test
  have hinj : ∀ v ∈ V_h, ContinuousLinearMap.id ℝ U v = 0 → v = 0 := fun _ _ h ↦ h
  have heq : ∀ φ : StrongDual ℝ V_h,
      discreteRieszProj V_h φ = discreteMassProj V_h (ContinuousLinearMap.id ℝ U) hinj φ :=
    fun φ ↦ eq_discreteMassProj V_h (ContinuousLinearMap.id ℝ U) hinj fun v_h ↦
      inner_discreteRieszProj_eq V_h φ v_h
  rw [← feinnMassL2Loss_eq_dualWeightedNorm a ℓ u_bar_h S_trial V_h b_test
      (ContinuousLinearMap.id ℝ U) hinj w_N,
    feinnRieszEnergyLoss_def, feinnLoss_apply, feinnMassL2Loss_apply, heq]
  rfl

/-- Given a finite test basis `b_test` on `V_h`, `feinnRieszL2Loss` equals `dualWeightedNorm` with
Gram matrix `B_h⁻¹ * M_h * B_h⁻¹`. -/
theorem feinnRieszL2Loss_eq_dualWeightedNorm
    (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U) [CompleteSpace V_h]
    (b_test : Module.Basis (Fin N) ℝ V_h) (ι_L2 : U →L[ℝ] H_L2)
    (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    let B_h := feMassMatrix (ContinuousLinearMap.id ℝ U) (fun i ↦ (b_test i : U))
    let M_h := feMassMatrix ι_L2 (fun i ↦ (b_test i : U))
    feinnRieszL2Loss a ℓ u_bar_h S_trial V_h ι_L2 w_N =
      feinnLoss a ℓ u_bar_h S_trial V_h
        (dualWeightedNorm V_h b_test (B_h⁻¹ * M_h * B_h⁻¹)) w_N := by
  intro B_h M_h
  set φ := discreteResidual a ℓ u_bar_h V_h (S_trial.interp w_N)
  set z := discreteRieszProj V_h φ
  set c := b_test.equivFun z
  set r := dualCoordEquiv V_h b_test φ
  have hB : B_h.PosDef := posDef_feMassMatrix V_h b_test (ContinuousLinearMap.id ℝ U)
    (fun _ _ h ↦ h)
  have hz_sum : (∑ j : Fin N, c j • b_test j : V_h) = z := b_test.sum_equivFun z
  have hBc : B_h *ᵥ c = r := by
    ext i
    have hvar : ⟪(z : U), (b_test i : U)⟫_ℝ = φ (b_test i) :=
      inner_discreteRieszProj_eq V_h φ (b_test i)
    rw [← hz_sum] at hvar
    change (B_h *ᵥ c) i = φ (b_test i)
    rw [Matrix.mulVec, dotProduct, ← hvar]
    simp only [B_h, feMassMatrix_apply, ContinuousLinearMap.id_apply, Submodule.coe_sum,
      Submodule.coe_smul_of_tower, sum_inner, inner_smul_left, conj_trivial]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm, mul_comm]
  have hc_eq : c = B_h⁻¹ *ᵥ r := by
    rw [← hBc, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (B_h.isUnit_iff_isUnit_det.mp hB.isUnit), Matrix.one_mulVec]
  have hsq : ‖ι_L2 (z : U)‖ ^ 2 = r ⬝ᵥ ((B_h⁻¹ * M_h * B_h⁻¹) *ᵥ r) := by
    rw [← real_inner_self_eq_norm_sq, ← hz_sum,
      ← dotProduct_mulVec_feMassMatrix V_h b_test ι_L2 c c]
    change c ⬝ᵥ M_h *ᵥ c = r ⬝ᵥ ((B_h⁻¹ * M_h * B_h⁻¹) *ᵥ r)
    have hsymm : B_h⁻¹.IsSymm := by simpa using hB.inv.isHermitian
    have hcomm : ∀ v : Fin N → ℝ, (B_h⁻¹ *ᵥ r) ⬝ᵥ v = r ⬝ᵥ (B_h⁻¹ *ᵥ v) := fun v ↦ by
      simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : B_h⁻¹ j i = B_h⁻¹ i j := congrFun (congrFun hsymm.eq i) j
      rw [hij]
      ring
    rw [hc_eq, hcomm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [feinnRieszL2Loss_apply, feinnLoss_apply, dualWeightedNorm_def]
  change ‖ι_L2 (z : U)‖ = Real.sqrt (r ⬝ᵥ ((B_h⁻¹ * M_h * B_h⁻¹) *ᵥ r))
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Mesh- and basis-independent two-sided error equivalence for `feinnRieszEnergyLoss` (`h ↓ 0`
stability): under discrete trial inf–sup `β`, `feinnRieszEnergyLoss` bounds the `U`-norm error
`‖petrovGalerkinFeSol ... - S_trial.interp w_N‖` with constants `β` and `‖a‖`. -/
theorem feinnRieszEnergyLoss_bounds_of_infSup (a : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U)
    (V_h : Submodule ℝ U) [CompleteSpace V_h] (b_test : Module.Basis (Fin N) ℝ V_h) {β : ℝ}
    (hβ : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    β * ‖petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ - S_trial.interp w_N‖ ≤
        feinnRieszEnergyLoss a ℓ u_bar_h S_trial V_h w_N ∧
      feinnRieszEnergyLoss a ℓ u_bar_h S_trial V_h w_N ≤
        ‖a‖ * ‖petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ - S_trial.interp w_N‖ := by
  rw [feinnRieszEnergyLoss_eq_norm_discreteResidual]
  exact norm_discreteResidual_bounds_of_infSup ℓ u_bar_h S_trial V_h b_test hβ
    (S_trial.interp_mem_space w_N)

/-- Spectral equivalence of `P.rieszDualNorm` with the discrete residual error when `B_h⁻¹` is
replaced by any SPD Riesz preconditioner `P` satisfying `P.IsRieszPreconditioner c₁ c₂`. -/
theorem rieszDualNorm_discreteResidual_bounds (a : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U)
    (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h) {β c₁ c₂ : ℝ}
    (hβ : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {P : StrongDual ℝ V_h →L[ℝ] V_h} (hP : P.IsRieszPreconditioner c₁ c₂)
    (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    Real.sqrt c₁ * β *
        ‖petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ - S_trial.interp w_N‖ ≤
        P.rieszDualNorm (discreteResidual a ℓ u_bar_h V_h (S_trial.interp w_N)) ∧
      P.rieszDualNorm (discreteResidual a ℓ u_bar_h V_h (S_trial.interp w_N)) ≤
        Real.sqrt c₂ * ‖a‖ *
          ‖petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ - S_trial.interp w_N‖ := by
  set φ := discreteResidual a ℓ u_bar_h V_h (S_trial.interp w_N)
  obtain ⟨hlb, hub⟩ := norm_discreteResidual_bounds_of_infSup ℓ u_bar_h S_trial V_h b_test hβ
    (S_trial.interp_mem_space w_N)
  refine ⟨?_, ?_⟩
  · calc Real.sqrt c₁ * β *
          ‖petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ - S_trial.interp w_N‖
        = Real.sqrt c₁ *
            (β * ‖petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ - S_trial.interp w_N‖) :=
          mul_assoc _ _ _
      _ ≤ Real.sqrt c₁ * ‖φ‖ := mul_le_mul_of_nonneg_left hlb (Real.sqrt_nonneg _)
      _ ≤ P.rieszDualNorm φ := hP.mul_norm_le_rieszDualNorm φ
  · calc P.rieszDualNorm φ ≤ Real.sqrt c₂ * ‖φ‖ := hP.rieszDualNorm_le_mul_norm φ
      _ ≤ Real.sqrt c₂ *
            (‖a‖ * ‖petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ - S_trial.interp w_N‖) :=
          mul_le_mul_of_nonneg_left hub (Real.sqrt_nonneg _)
      _ = Real.sqrt c₂ * ‖a‖ *
            ‖petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ - S_trial.interp w_N‖ :=
          (mul_assoc _ _ _).symm

/-- Two-sided `U`-norm equivalence `c₁ * ‖φ‖ ≤ ‖(P φ : U)‖ ≤ c₂ * ‖φ‖` for any SPD Riesz
preconditioner `P` on `V_h`, together with two-sided error bounds under discrete inf–sup `β`. -/
theorem norm_precond_discreteResidual_bounds (a : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U)
    (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h) {β c₁ c₂ : ℝ}
    (hβ : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {P : StrongDual ℝ V_h →L[ℝ] V_h} (hP : P.IsRieszPreconditioner c₁ c₂)
    (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    c₁ * β *
        ‖petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ - S_trial.interp w_N‖ ≤
        ‖(P (discreteResidual a ℓ u_bar_h V_h (S_trial.interp w_N)) : U)‖ ∧
      ‖(P (discreteResidual a ℓ u_bar_h V_h (S_trial.interp w_N)) : U)‖ ≤
        c₂ * ‖a‖ *
          ‖petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ - S_trial.interp w_N‖ := by
  have : FiniteDimensional ℝ V_h := Module.Finite.of_basis b_test
  have : CompleteSpace V_h := FiniteDimensional.completeSpace ℝ V_h
  set φ := discreteResidual a ℓ u_bar_h V_h (S_trial.interp w_N)
  obtain ⟨hlb, hub⟩ := norm_discreteResidual_bounds_of_infSup ℓ u_bar_h S_trial V_h b_test hβ
    (S_trial.interp_mem_space w_N)
  have hP_lb : c₁ * ‖φ‖ ≤ ‖(P φ : U)‖ := by
    rw [Submodule.norm_coe]
    rcases eq_or_lt_of_le (norm_nonneg φ) with hφ0 | hφpos
    · rw [← hφ0, mul_zero]; exact norm_nonneg _
    · refine le_of_mul_le_mul_right ?_ hφpos
      calc c₁ * ‖φ‖ * ‖φ‖ = c₁ * ‖φ‖ ^ 2 := by ring
        _ ≤ φ (P φ) := hP.le_apply_self φ
        _ ≤ |φ (P φ)| := le_abs_self _
        _ ≤ ‖P φ‖ * ‖φ‖ := by
            rw [mul_comm]; simpa only [Real.norm_eq_abs] using φ.le_opNorm (P φ)
  have hP_ub : ‖(P φ : U)‖ ≤ c₂ * ‖φ‖ := by
    rw [Submodule.norm_coe]; exact hP.norm_apply_le φ
  refine ⟨?_, ?_⟩
  · calc c₁ * β *
          ‖petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ - S_trial.interp w_N‖
        = c₁ * (β * ‖petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ - S_trial.interp w_N‖) :=
          mul_assoc _ _ _
      _ ≤ c₁ * ‖φ‖ := mul_le_mul_of_nonneg_left hlb hP.pos_left.le
      _ ≤ ‖(P φ : U)‖ := hP_lb
  · calc ‖(P φ : U)‖ ≤ c₂ * ‖φ‖ := hP_ub
      _ ≤ c₂ * (‖a‖ *
            ‖petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ - S_trial.interp w_N‖) :=
          mul_le_mul_of_nonneg_left hub hP.pos_right.le
      _ = c₂ * ‖a‖ *
            ‖petrovGalerkinFeSol ℓ u_bar_h S_trial V_h b_test hβ - S_trial.interp w_N‖ :=
          (mul_assoc _ _ _).symm

end DiscreteRieszProjector

/-! ### 5. Algebraic Preconditioned Loss, IVPINN Trial Comparison, and Planar `P₁` Witness -/

section PrecondAndIVPINN

/-- Algebraic preconditioned FEINN loss `‖B⁻¹ A u_dof - B⁻¹ f‖_{ℓ²}` (`numexp.tex:141`). -/
def precondAlgebraicLoss {N : ℕ} (B A : Matrix (Fin N) (Fin N) ℝ)
    (f u_dof : Fin N → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (B⁻¹ *ᵥ (A *ᵥ u_dof) - B⁻¹ *ᵥ f)‖

theorem precondAlgebraicLoss_def {N : ℕ} (B A : Matrix (Fin N) (Fin N) ℝ)
    (f u_dof : Fin N → ℝ) :
    precondAlgebraicLoss B A f u_dof = ‖WithLp.toLp 2 (B⁻¹ *ᵥ (A *ᵥ u_dof) - B⁻¹ *ᵥ f)‖ := by
  rfl

/-- Nonnegativity of `precondAlgebraicLoss`. -/
theorem precondAlgebraicLoss_nonneg {N : ℕ} (B A : Matrix (Fin N) (Fin N) ℝ)
    (f u_dof : Fin N → ℝ) : 0 ≤ precondAlgebraicLoss B A f u_dof :=
  norm_nonneg _

/-- Exact preconditioner reduction (`B = A`): when `A` is invertible, `precondAlgebraicLoss A A f`
reduces to the Euclidean DoF data-fitting norm `‖u_dof - A⁻¹ *ᵥ f‖_{ℓ²}` (`numexp.tex:146`). -/
theorem precondAlgebraicLoss_self_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUnit A)
    (f u_dof : Fin N → ℝ) :
    precondAlgebraicLoss A A f u_dof = ‖WithLp.toLp 2 (u_dof - A⁻¹ *ᵥ f)‖ := by
  rw [precondAlgebraicLoss_def, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.mp hA), Matrix.one_mulVec]

/-- For any invertible preconditioner `B`, `precondAlgebraicLoss B A f u_dof` vanishes if and only
if `u_dof` solves the discrete linear equation `A *ᵥ u_dof = f`. -/
theorem precondAlgebraicLoss_eq_zero_iff {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ} (hB : IsUnit B)
    (A : Matrix (Fin N) (Fin N) ℝ) (f u_dof : Fin N → ℝ) :
    precondAlgebraicLoss B A f u_dof = 0 ↔ A *ᵥ u_dof = f := by
  rw [precondAlgebraicLoss_def, norm_eq_zero, WithLp.toLp_eq_zero, ← Matrix.mulVec_sub]
  refine ⟨fun h0 ↦ sub_eq_zero.mp ?_, fun h ↦ by rw [sub_eq_zero.mpr h, Matrix.mulVec_zero]⟩
  calc A *ᵥ u_dof - f
      = (B * B⁻¹) *ᵥ (A *ᵥ u_dof - f) := by
          rw [Matrix.mul_nonsing_inv _ (B.isUnit_iff_isUnit_det.mp hB), Matrix.one_mulVec]
    _ = B *ᵥ (B⁻¹ *ᵥ (A *ᵥ u_dof - f)) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [h0, Matrix.mulVec_zero]

/-- Distance-weighted IVPINN trial ansatz `Φ(x) w_N(x) + u_offset(x)` (`numexp.tex:37–41`). -/
def ivpinnTrialFun {X : Type*} (Φ_dist u_offset w_N : X → ℝ) (x : X) : ℝ :=
  Φ_dist x * w_N x + u_offset x

theorem ivpinnTrialFun_def {X : Type*} (Φ_dist u_offset w_N : X → ℝ) (x : X) :
    ivpinnTrialFun Φ_dist u_offset w_N x = Φ_dist x * w_N x + u_offset x := by
  rfl

@[simp, grind =]
theorem ivpinnTrialFun_apply {X : Type*} (Φ_dist u_offset w_N : X → ℝ) (x : X) :
    ivpinnTrialFun Φ_dist u_offset w_N x = Φ_dist x * w_N x + u_offset x := by
  rfl

/-- Exact boundary preservation of `ivpinnTrialFun`: at any point `x` where `Φ_dist x = 0`, the
trial function equals `u_offset x`. -/
theorem ivpinnTrialFun_of_dist_eq_zero {X : Type*} (Φ_dist u_offset w_N : X → ℝ) {x : X}
    (hΦ : Φ_dist x = 0) :
    ivpinnTrialFun Φ_dist u_offset w_N x = u_offset x := by
  rw [ivpinnTrialFun_apply, hΦ, zero_mul, zero_add]

/-- Nodal interpolation of `ivpinnTrialFun` decomposes into the nodal interpolant of `u_offset`
plus the nodal interpolant of `x ↦ Φ_dist x * w_N x`. -/
theorem interp_ivpinnTrialFun {d N : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    (S : NodalLagrangeSpace d N U)
    (Φ_dist u_offset w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    S.interp (ivpinnTrialFun Φ_dist u_offset w_N) =
      S.interp u_offset + S.interp (fun x ↦ Φ_dist x * w_N x) := by
  have heq : ivpinnTrialFun Φ_dist u_offset w_N =
      u_offset + fun x ↦ Φ_dist x * w_N x := by
    ext x; simp [ivpinnTrialFun_apply, add_comm]
  rw [heq, S.interp_add]

/-- When `S_tilde` embeds the interior nodes/shapes of `S_full` along `emb : Fin N → Fin M` and
`Φ_dist` vanishes at all remaining (Dirichlet boundary) nodes of `S_full`, nodal interpolation of
`ivpinnTrialFun` recovers `feinnFullState (S_full.interp u_offset) S_tilde (Φ_dist * w_N)`. -/
theorem interp_ivpinnTrialFun_eq_feinnFullState {d M N : ℕ} {U : Type*}
    [AddCommGroup U] [Module ℝ U]
    (S_full : NodalLagrangeSpace d M U) (S_tilde : NodalLagrangeSpace d N U)
    {emb : Fin N → Fin M} (hemb : Function.Injective emb)
    (hnode : ∀ i : Fin N, S_full.node (emb i) = S_tilde.node i)
    (hshape : ∀ i : Fin N, S_full.shape (emb i) = S_tilde.shape i)
    (Φ_dist u_offset w_N : EuclideanSpace ℝ (Fin d) → ℝ)
    (hdir : ∀ j : Fin M, j ∉ Set.range emb → Φ_dist (S_full.node j) = 0) :
    S_full.interp (ivpinnTrialFun Φ_dist u_offset w_N) =
      feinnFullState (S_full.interp u_offset) S_tilde (fun x ↦ Φ_dist x * w_N x) := by
  rw [interp_ivpinnTrialFun, feinnFullState_def]
  congr 1
  rw [S_full.interp_eq_sum, S_tilde.interp_eq_sum,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)),
    Finset.sum_image fun _ _ _ _ h ↦ hemb h]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hnode i, hshape i]
  · intro j _ hj
    have hj_not : j ∉ Set.range emb := by
      simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using hj
    rw [hdir j hj_not, zero_mul, zero_smul]

/-- Hilbert-space planar `P₁` reference-triangle nodal finite element space (`d = 2`, `N = 3`) in
`EuclideanSpace ℝ (Fin 3)`, witnessing joint consistency of all Hilbert-space discrete residual,
mass-matrix, Riesz-projector, and Petrov–Galerkin well-posedness hypotheses. -/
def planarP1HilbertSpace : NodalLagrangeSpace 2 3 (EuclideanSpace ℝ (Fin 3)) where
  node := planarRefNode
  node_injective := planarP1LagrangeSpace.node_injective
  shapeCont := planarRefShape
  continuous_shapeCont := planarP1LagrangeSpace.continuous_shapeCont
  shapeCont_node := planarRefShape_node
  shape i := EuclideanSpace.single i 1
  linearIndependent_shape := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    simpa [Finset.sum_apply, Pi.single_apply] using
      congrFun (congrArg WithLp.ofLp hc) j

/-- Concrete intended-domain non-vacuity witness on `planarP1HilbertSpace` (`N = 3`, `d = 2`): the
ambient inner-product form is coercive and discrete inf–sup stable with constant `1`, both the
stiffness and mass matrices are invertible/positive-definite, and `petrovGalerkinFeSol` is nonzero
for nontrivial forcing. -/
theorem exists_planarP1_wellPosed_witness :
    let S := planarP1HilbertSpace
    let a := ContinuousLinearMap.realInnerForm (EuclideanSpace ℝ (Fin 3))
    IsCoercive (a.bilinearComp S.space.subtypeL S.space.subtypeL) ∧
      (a.bilinearComp S.space.subtypeL S.space.subtypeL).SatisfiesInfSupWith 1 ∧
      (feMassMatrix (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
        (fun i ↦ (S.basis i : EuclideanSpace ℝ (Fin 3)))).PosDef ∧
      ∃ (ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))
        (hβ : (a.bilinearComp S.space.subtypeL S.space.subtypeL).SatisfiesInfSupWith 1),
        petrovGalerkinFeSol ℓ 0 S S.space S.basis hβ ≠ 0 := by
  intro S a
  have ha_coer : IsCoercive (a.bilinearComp S.space.subtypeL S.space.subtypeL) := by
    refine ⟨1, zero_lt_one, fun u_h ↦ ?_⟩
    simp only [a, ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
      ContinuousLinearMap.realInnerForm_apply, real_inner_self_eq_norm_mul_norm,
      Submodule.norm_coe, one_mul, le_rfl]
  have hβ : (a.bilinearComp S.space.subtypeL S.space.subtypeL).SatisfiesInfSupWith 1 := by
    refine ContinuousLinearMap.satisfiesInfSupWith_iff.mpr ⟨zero_lt_one, fun u_h ↦ ?_⟩
    rcases eq_or_lt_of_le (norm_nonneg u_h) with hu0 | hupos
    · rw [← hu0, mul_zero]
      exact norm_nonneg ((a.bilinearComp S.space.subtypeL S.space.subtypeL) u_h)
    · refine le_of_mul_le_mul_right ?_ hupos
      calc 1 * ‖u_h‖ * ‖u_h‖
          = (a.bilinearComp S.space.subtypeL S.space.subtypeL) u_h u_h := by
              simp only [a, ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
                ContinuousLinearMap.realInnerForm_apply, real_inner_self_eq_norm_mul_norm,
                Submodule.norm_coe, one_mul]
        _ ≤ |((a.bilinearComp S.space.subtypeL S.space.subtypeL) u_h u_h)| := le_abs_self _
        _ ≤ ‖(a.bilinearComp S.space.subtypeL S.space.subtypeL) u_h‖ * ‖u_h‖ := by
            simpa only [Real.norm_eq_abs] using
              ((a.bilinearComp S.space.subtypeL S.space.subtypeL) u_h).le_opNorm u_h
  refine ⟨ha_coer, hβ, posDef_feMassMatrix S.space S.basis _ (fun _ _ h ↦ h),
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3), hβ, ?_⟩
  intro h0
  have hev := apply_petrovGalerkinFeSol_eq (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) 0 S
    S.space S.basis hβ (S.shape_mem_space 0)
  rw [h0, map_zero, zero_apply, sub_zero] at hev
  have h1 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) (S.shape 0) = 1 := by
    simp [S, planarP1HilbertSpace]
  linarith

end PrecondAndIVPINN

end FiniteElement

end Papers.arxiv_2306_06304
