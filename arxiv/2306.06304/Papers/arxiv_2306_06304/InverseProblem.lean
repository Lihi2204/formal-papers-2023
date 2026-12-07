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

public import PaperLib.Optimization.VariationalStability.ExactPenalization
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2306_06304.Defs

/-!
# PDE-Constrained Inverse FEINNs, Exact Penalization, and Matrix-Free VJP Assembly

Formalization of the PDE-constrained inverse problem discretization, three-step initialization
and coupled training algorithm (§4), penalty asymptotics versus finite-threshold exact $\ell^1$
penalization (§6.2), relative error metrics (§6.2), algebraic discrete inverse loss, partial
Fréchet derivative chain rules, and matrix-free cell-wise vector-Jacobian product (VJP) assembly
(§5) following Badia, Li, and Martín (`arXiv:2306.06304v4`):

1. **PDE-constrained inverse FEINN loss, quadrature-node equivalence, and three-step training
   (§4, §6.2)**: nonnegativity, penalty monotonicity, exact zero-loss characterization, and global
   optimality of consistent pairs for `FiniteElement.feinnInverseLoss` and
   `FiniteElement.feinnInverseStateLoss`; exact quadrature-sum equivalence
   `FiniteElement.quadratureSum_interpCont_eq` when parameter Lagrangian nodes coincide with
   quadrature points; Step 1 data-fitting loss `FiniteElement.inverseStep1DataLoss`, Step 2
   frozen-state parameter residual loss `FiniteElement.inverseStep2ParamLoss`, additive
   decomposition `FiniteElement.feinnInverseLoss_eq_step1_add_step2`, warm-start descent bounds
   `FiniteElement.feinnInverseLoss_step3_le_warmStart` and
   `FiniteElement.feinnInverseLoss_threeStep_bound`, and penalty-schedule monotonicity
   `FiniteElement.residual_anti_of_penalty_schedule` and
   `FiniteElement.misfit_mono_of_penalty_schedule`.
2. **Penalty asymptotics ($\alpha \to \infty$) vs finite-threshold exact $\ell^1$ penalization
   (§6.2)**: asymptotic PDE feasibility and global constrained optimality
   `FiniteElement.isConstrainedMin_of_tendsto_penaltyMin` as $\alpha_k \to +\infty$ with FEINN
   specialization `FiniteElement.feinnInverseLoss_limit_feasible_and_optimal`; equivalence
   `FiniteElement.isCalmAtWith_l1Constraint_iff` with `VariationalAnalysis.IsCalmAtWith` on
   `PiLp 1`; and finite-threshold exact $\ell^1$ penalty optimality
   `FiniteElement.exact_l1_penalty_minimizer` and
   `FiniteElement.exact_l1_penalty_minimizer_of_isCalmAtWith`.
3. **Relative error metrics and algebraic discrete $\ell^1$ inverse loss (§5, §6.2)**: relative
   norm error `FiniteElement.relErrorNorm` with scale invariance and nonzero-reference zero-error
   characterization; discrete Euclidean misfit `FiniteElement.misfitEuclidVec` and algebraic
   $\ell^1$-penalized loss `FiniteElement.discreteInverseL1Loss` bridged to
   `FiniteElement.feinnInverseLoss` via `FiniteElement.nodalDofMap` and
   `FiniteElement.dualCoordEquiv`.
4. **Partial Fréchet derivative chain rules (§5)**: Fréchet derivatives of the Euclidean norm
   `FiniteElement.hasFDerivAt_euclidNorm`, the $\ell^1$ norm away from zero crossings
   `FiniteElement.hasFDerivAt_l1Norm_of_forall_ne_zero` via `FiniteElement.l1SubgradCLM`, and the
   discrete misfit `FiniteElement.hasFDerivAt_misfitEuclidVec`; general partial chain rules
   `FiniteElement.hasFDerivAt_discreteInverseLoss_thetaU` and
   `FiniteElement.hasFDerivAt_discreteInverseLoss_thetaLambda` together with their concrete
   specializations `FiniteElement.hasFDerivAt_discreteInverseL1Loss_thetaU` and
   `FiniteElement.hasFDerivAt_discreteInverseL1Loss_thetaLambda`.
5. **Matrix-free cell-wise VJP assembly (§5)**: coordinate VJP operator `FiniteElement.vjpVec`
   with dot-product duality, matrix-transpose identity, and reverse composition; cell-assembled
   residual `FiniteElement.assembledResidual` with partial Fréchet derivatives and matrix-free
   cell-wise VJP assembly identities `FiniteElement.vjp_assembledResidual_lambda_eq_sum_cells` and
   `FiniteElement.vjp_assembledResidual_u_eq_sum_cells`; and cell-assembled observation misfit
   `FiniteElement.assembledMisfitCoord` with active-cell VJP assembly
   `FiniteElement.vjp_assembledMisfit_eq_sum_activeCells`.

## Main declarations

* `FiniteElement.feinnInverseLoss_nonneg`, `FiniteElement.feinnInverseStateLoss_nonneg`,
  `FiniteElement.feinnInverseLoss_mono_alpha`, `FiniteElement.feinnInverseLoss_eq_zero_iff`,
  `FiniteElement.isMinOn_feinnInverseLoss_of_exact`
* `FiniteElement.quadratureSum_interpCont_eq`, `FiniteElement.quadratureSum_vecInterpCont_eq`,
  `FiniteElement.feinnInverseLoss_interpCont_eq_id_of_quadratureNodes`
* `FiniteElement.inverseStep1DataLoss`, `FiniteElement.inverseStep2ParamLoss`,
  `FiniteElement.feinnInverseLoss_eq_step1_add_step2`,
  `FiniteElement.feinnInverseLoss_step3_le_warmStart`,
  `FiniteElement.feinnInverseLoss_threeStep_bound`,
  `FiniteElement.residual_anti_of_penalty_schedule`,
  `FiniteElement.misfit_mono_of_penalty_schedule`
* `FiniteElement.isConstrainedMin_of_tendsto_penaltyMin`,
  `FiniteElement.feinnInverseLoss_limit_feasible_and_optimal`,
  `FiniteElement.isCalmAtWith_l1Constraint_iff`, `FiniteElement.exact_l1_penalty_minimizer`,
  `FiniteElement.exact_l1_penalty_minimizer_of_isCalmAtWith`
* `FiniteElement.relErrorNorm`, `FiniteElement.relErrorNorm_eq_zero_iff`,
  `FiniteElement.relErrorNorm_scale`, `FiniteElement.misfitEuclidVec`,
  `FiniteElement.discreteInverseL1Loss`,
  `FiniteElement.discreteInverseL1Loss_nodalDofMap_eq_feinnInverseLoss`
* `FiniteElement.hasFDerivAt_euclidNorm`, `FiniteElement.l1SubgradCLM`,
  `FiniteElement.hasFDerivAt_l1Norm_of_forall_ne_zero`,
  `FiniteElement.euclidMulVecCLM`, `FiniteElement.hasFDerivAt_misfitEuclidVec`,
  `FiniteElement.hasFDerivAt_discreteInverseLoss_thetaU`,
  `FiniteElement.hasFDerivAt_discreteInverseLoss_thetaLambda`,
  `FiniteElement.hasFDerivAt_discreteInverseL1Loss_thetaU`,
  `FiniteElement.hasFDerivAt_discreteInverseL1Loss_thetaLambda`
* `FiniteElement.matMulVecCLM`, `FiniteElement.vjpVec`, `FiniteElement.assembledResidual`,
  `FiniteElement.hasFDerivAt_assembledResidual_lambda`,
  `FiniteElement.hasFDerivAt_assembledResidual_u`,
  `FiniteElement.vjp_assembledResidual_lambda_eq_sum_cells`,
  `FiniteElement.vjp_assembledResidual_u_eq_sum_cells`,
  `FiniteElement.assembledMisfitCoord`, `FiniteElement.hasFDerivAt_assembledMisfitCoord`,
  `FiniteElement.vjp_assembledMisfit_eq_sum_activeCells`

All declarations below live inside `namespace Papers.arxiv_2306_06304`.

## Source correspondence

* `method-inverse.tex`:
  * `\label{sec:method_inverse}`, `\label{eq:inverse_min}`:
    `FiniteElement.feinnInverseLoss_nonneg`, `FiniteElement.feinnInverseStateLoss_nonneg`,
    `FiniteElement.feinnInverseLoss_mono_alpha`, `FiniteElement.feinnInverseLoss_eq_zero_iff`,
    `FiniteElement.isMinOn_feinnInverseLoss_of_exact`,
    `FiniteElement.quadratureSum_interpCont_eq`, `FiniteElement.quadratureSum_vecInterpCont_eq`,
    `FiniteElement.feinnInverseLoss_interpCont_eq_id_of_quadratureNodes`,
    `FiniteElement.inverseStep1DataLoss`, `FiniteElement.inverseStep2ParamLoss`,
    `FiniteElement.feinnInverseLoss_eq_step1_add_step2`,
    `FiniteElement.feinnInverseLoss_step3_le_warmStart`,
    `FiniteElement.feinnInverseLoss_threeStep_bound`
* `implmt.tex`:
  * `\label{sec:implementation}`, `\label{eq:inverse_loss_discrete}`:
    `FiniteElement.misfitEuclidVec`, `FiniteElement.discreteInverseL1Loss`,
    `FiniteElement.discreteInverseL1Loss_nodalDofMap_eq_feinnInverseLoss`,
    `FiniteElement.hasFDerivAt_euclidNorm`, `FiniteElement.l1SubgradCLM`,
    `FiniteElement.hasFDerivAt_l1Norm_of_forall_ne_zero`,
    `FiniteElement.hasFDerivAt_discreteInverseLoss_thetaU`,
    `FiniteElement.hasFDerivAt_discreteInverseLoss_thetaLambda`,
    `FiniteElement.hasFDerivAt_discreteInverseL1Loss_thetaU`,
    `FiniteElement.hasFDerivAt_discreteInverseL1Loss_thetaLambda`,
    `FiniteElement.vjpVec`, `FiniteElement.assembledResidual`,
    `FiniteElement.hasFDerivAt_assembledResidual_lambda`,
    `FiniteElement.vjp_assembledResidual_lambda_eq_sum_cells`,
    `FiniteElement.vjp_assembledResidual_u_eq_sum_cells`,
    `FiniteElement.assembledMisfitCoord`,
    `FiniteElement.vjp_assembledMisfit_eq_sum_activeCells`
* `numexp.tex`:
  * `\label{sec:inverse}`:
    `FiniteElement.relErrorNorm`, `FiniteElement.relErrorNorm_eq_zero_iff`,
    `FiniteElement.relErrorNorm_scale`, `FiniteElement.residual_anti_of_penalty_schedule`,
    `FiniteElement.misfit_mono_of_penalty_schedule`,
    `FiniteElement.isConstrainedMin_of_tendsto_penaltyMin`,
    `FiniteElement.feinnInverseLoss_limit_feasible_and_optimal`,
    `FiniteElement.isCalmAtWith_l1Constraint_iff`, `FiniteElement.exact_l1_penalty_minimizer`,
    `FiniteElement.exact_l1_penalty_minimizer_of_isCalmAtWith`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_06304

open scoped Matrix

namespace FiniteElement

/-! ### 1. PDE-Constrained Inverse FEINN Loss, Quadrature, and Three-Step Training (§4) -/

section InverseFEINNLoss

variable {d N : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Nonnegativity of `feinnInverseLoss` for `0 ≤ α` and nonnegative `normY`. -/
theorem feinnInverseLoss_nonneg {Λ_type Λ_h : Type*} {M : ℕ} (π_Λ : Λ_type → Λ_h)
    (S_u : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (R_param : Λ_h → U → StrongDual ℝ V_h)
    (D_op : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin M))
    (d_obs : EuclideanSpace ℝ (Fin M)) {normY : StrongDual ℝ V_h → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hnorm : ∀ φ, 0 ≤ normY φ) (Λ_N : Λ_type)
    (u_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α Λ_N u_N := by
  rw [feinnInverseLoss_def]
  exact add_nonneg (norm_nonneg _) (mul_nonneg hα (hnorm _))

/-- Nonnegativity of `feinnInverseStateLoss` for `0 ≤ α` and nonnegative `normY`. -/
theorem feinnInverseStateLoss_nonneg {Λ_type Λ_h : Type*} {M : ℕ} (π_Λ : Λ_type → Λ_h)
    (u_bar_h : U) (S_u : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (R_param : Λ_h → U → StrongDual ℝ V_h) (D_state : U → EuclideanSpace ℝ (Fin M))
    (d_obs : EuclideanSpace ℝ (Fin M)) {normY : StrongDual ℝ V_h → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hnorm : ∀ φ, 0 ≤ normY φ) (Λ_N : Λ_type)
    (u_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ feinnInverseStateLoss π_Λ u_bar_h S_u V_h R_param D_state d_obs normY α Λ_N u_N := by
  rw [feinnInverseStateLoss_eq_feinnInverseLoss]
  exact feinnInverseLoss_nonneg π_Λ S_u V_h R_param _ d_obs hα hnorm Λ_N u_N

/-- Monotonicity of `feinnInverseLoss` in the penalty parameter `α` when `normY` is nonnegative. -/
theorem feinnInverseLoss_mono_alpha {Λ_type Λ_h : Type*} {M : ℕ} (π_Λ : Λ_type → Λ_h)
    (S_u : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (R_param : Λ_h → U → StrongDual ℝ V_h)
    (D_op : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin M))
    (d_obs : EuclideanSpace ℝ (Fin M)) {normY : StrongDual ℝ V_h → ℝ}
    (hnorm : ∀ φ, 0 ≤ normY φ) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (Λ_N : Λ_type)
    (u_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α₁ Λ_N u_N ≤
      feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α₂ Λ_N u_N := by
  rw [feinnInverseLoss_def, feinnInverseLoss_def]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hα (hnorm _))

/-- Monotonicity of `feinnInverseStateLoss` in `α` when `normY` is nonnegative. -/
theorem feinnInverseStateLoss_mono_alpha {Λ_type Λ_h : Type*} {M : ℕ} (π_Λ : Λ_type → Λ_h)
    (u_bar_h : U) (S_u : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (R_param : Λ_h → U → StrongDual ℝ V_h) (D_state : U → EuclideanSpace ℝ (Fin M))
    (d_obs : EuclideanSpace ℝ (Fin M)) {normY : StrongDual ℝ V_h → ℝ}
    (hnorm : ∀ φ, 0 ≤ normY φ) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (Λ_N : Λ_type)
    (u_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnInverseStateLoss π_Λ u_bar_h S_u V_h R_param D_state d_obs normY α₁ Λ_N u_N ≤
      feinnInverseStateLoss π_Λ u_bar_h S_u V_h R_param D_state d_obs normY α₂ Λ_N u_N := by
  rw [feinnInverseStateLoss_eq_feinnInverseLoss, feinnInverseStateLoss_eq_feinnInverseLoss]
  exact feinnInverseLoss_mono_alpha π_Λ S_u V_h R_param _ d_obs hnorm hα Λ_N u_N

/-- For `0 < α` and a nonnegative definite residual norm `normY`, `feinnInverseLoss` vanishes if
and only if both the observation misfit and the discrete PDE residual vanish. -/
theorem feinnInverseLoss_eq_zero_iff {Λ_type Λ_h : Type*} {M : ℕ} (π_Λ : Λ_type → Λ_h)
    (S_u : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (R_param : Λ_h → U → StrongDual ℝ V_h)
    (D_op : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin M))
    (d_obs : EuclideanSpace ℝ (Fin M)) {normY : StrongDual ℝ V_h → ℝ} {α : ℝ}
    (hα : 0 < α) (hnorm_nonneg : ∀ φ, 0 ≤ normY φ) (hnorm_zero : ∀ φ, normY φ = 0 ↔ φ = 0)
    (Λ_N : Λ_type) (u_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α Λ_N u_N = 0 ↔
      D_op u_N = d_obs ∧ R_param (π_Λ Λ_N) (S_u.interp u_N) = 0 := by
  rw [feinnInverseLoss_def]
  constructor
  · intro h
    have hm_nonneg : 0 ≤ ‖d_obs - D_op u_N‖ := norm_nonneg _
    have hr_nonneg : 0 ≤ α * normY (R_param (π_Λ Λ_N) (S_u.interp u_N)) :=
      mul_nonneg hα.le (hnorm_nonneg _)
    have hm_zero : ‖d_obs - D_op u_N‖ = 0 := by linarith
    have hr_zero : α * normY (R_param (π_Λ Λ_N) (S_u.interp u_N)) = 0 := by linarith
    exact ⟨(sub_eq_zero.mp (norm_eq_zero.mp hm_zero)).symm,
      (hnorm_zero _).mp ((mul_eq_zero.mp hr_zero).resolve_left hα.ne')⟩
  · rintro ⟨hd, hres⟩
    rw [hd, sub_self, norm_zero, hres, (hnorm_zero 0).mpr rfl, mul_zero, add_zero]

/-- Zero-loss characterization for `feinnInverseStateLoss` under `0 < α` and nonnegative definite
`normY`. -/
theorem feinnInverseStateLoss_eq_zero_iff {Λ_type Λ_h : Type*} {M : ℕ} (π_Λ : Λ_type → Λ_h)
    (u_bar_h : U) (S_u : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (R_param : Λ_h → U → StrongDual ℝ V_h) (D_state : U → EuclideanSpace ℝ (Fin M))
    (d_obs : EuclideanSpace ℝ (Fin M)) {normY : StrongDual ℝ V_h → ℝ} {α : ℝ}
    (hα : 0 < α) (hnorm_nonneg : ∀ φ, 0 ≤ normY φ) (hnorm_zero : ∀ φ, normY φ = 0 ↔ φ = 0)
    (Λ_N : Λ_type) (u_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnInverseStateLoss π_Λ u_bar_h S_u V_h R_param D_state d_obs normY α Λ_N u_N = 0 ↔
      D_state (feinnFullState u_bar_h S_u u_N) = d_obs ∧
        R_param (π_Λ Λ_N) (S_u.interp u_N) = 0 := by
  rw [feinnInverseStateLoss_eq_feinnInverseLoss]
  exact feinnInverseLoss_eq_zero_iff π_Λ S_u V_h R_param _ d_obs hα hnorm_nonneg hnorm_zero
    Λ_N u_N

/-- Any consistent pair `(Λ_N, u_N)` achieving `D_op u_N = d_obs` and
`R_param (π_Λ Λ_N) (S_u.interp u_N) = 0` globally minimizes `feinnInverseLoss` on any set `C`. -/
theorem isMinOn_feinnInverseLoss_of_exact {Λ_type Λ_h : Type*} {M : ℕ} (π_Λ : Λ_type → Λ_h)
    (S_u : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (R_param : Λ_h → U → StrongDual ℝ V_h)
    (D_op : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin M))
    (d_obs : EuclideanSpace ℝ (Fin M)) {normY : StrongDual ℝ V_h → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hnorm_nonneg : ∀ φ, 0 ≤ normY φ) (hnorm_zero : normY 0 = 0)
    (C : Set (Λ_type × (EuclideanSpace ℝ (Fin d) → ℝ)))
    {Λ_N : Λ_type} {u_N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmisfit : D_op u_N = d_obs) (hres : R_param (π_Λ Λ_N) (S_u.interp u_N) = 0) :
    IsMinOn (fun p ↦ feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α p.1 p.2)
      C (Λ_N, u_N) := by
  intro p _
  change feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α Λ_N u_N ≤
    feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α p.1 p.2
  have h0 : feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α Λ_N u_N = 0 := by
    rw [feinnInverseLoss_def, hmisfit, sub_self, norm_zero, hres, hnorm_zero, mul_zero, add_zero]
  rw [h0]
  exact feinnInverseLoss_nonneg π_Λ S_u V_h R_param D_op d_obs hα hnorm_nonneg p.1 p.2

/-- Global optimality of an exact state-parameter pair for `feinnInverseStateLoss` on `C`. -/
theorem isMinOn_feinnInverseStateLoss_of_exact {Λ_type Λ_h : Type*} {M : ℕ} (π_Λ : Λ_type → Λ_h)
    (u_bar_h : U) (S_u : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (R_param : Λ_h → U → StrongDual ℝ V_h) (D_state : U → EuclideanSpace ℝ (Fin M))
    (d_obs : EuclideanSpace ℝ (Fin M)) {normY : StrongDual ℝ V_h → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hnorm_nonneg : ∀ φ, 0 ≤ normY φ) (hnorm_zero : normY 0 = 0)
    (C : Set (Λ_type × (EuclideanSpace ℝ (Fin d) → ℝ)))
    {Λ_N : Λ_type} {u_N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmisfit : D_state (feinnFullState u_bar_h S_u u_N) = d_obs)
    (hres : R_param (π_Λ Λ_N) (S_u.interp u_N) = 0) :
    IsMinOn
      (fun p ↦ feinnInverseStateLoss π_Λ u_bar_h S_u V_h R_param D_state d_obs normY α p.1 p.2)
      C (Λ_N, u_N) :=
  isMinOn_feinnInverseLoss_of_exact π_Λ S_u V_h R_param
    (fun w ↦ D_state (feinnFullState u_bar_h S_u w)) d_obs hα hnorm_nonneg hnorm_zero C hmisfit hres

end InverseFEINNLoss

section QuadratureEquivalence

/-- Quadrature-node parameter interpolation equivalence: when the nodes `S_Λ.node` of a nodal
Lagrangian parameter space coincide with the quadrature points `g : Fin G`, replacing a scalar
parameter network `Λ_N` by its nodal FE interpolant `S_Λ.interpCont Λ_N` produces the exact same
quadrature sum. -/
theorem quadratureSum_interpCont_eq {d G : ℕ} {W_Λ : Type*} [AddCommGroup W_Λ] [Module ℝ W_Λ]
    (S_Λ : NodalLagrangeSpace d G W_Λ) (ω : Fin G → ℝ) (F : Fin G → ℝ → ℝ)
    (Λ_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∑ g : Fin G, ω g * F g (S_Λ.interpCont Λ_N (S_Λ.node g)) =
      ∑ g : Fin G, ω g * F g (Λ_N (S_Λ.node g)) :=
  Finset.sum_congr rfl fun g _ ↦ by rw [S_Λ.interpCont_node]

/-- Vector- and tensor-valued parameter quadrature equivalence: componentwise nodal FE
interpolation at quadrature nodes `S_Λ.node` preserves any quadrature sum over `Fin m`-valued
model parameter fields `Λ_N : ℝ^d → (Fin m → ℝ)`. -/
theorem quadratureSum_vecInterpCont_eq {d G m : ℕ} {W_Λ : Type*} [AddCommGroup W_Λ] [Module ℝ W_Λ]
    (S_Λ : NodalLagrangeSpace d G W_Λ) (ω : Fin G → ℝ) (F : Fin G → (Fin m → ℝ) → ℝ)
    (Λ_N : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    ∑ g : Fin G, ω g * F g (fun j ↦ S_Λ.interpCont (fun x ↦ Λ_N x j) (S_Λ.node g)) =
      ∑ g : Fin G, ω g * F g (Λ_N (S_Λ.node g)) := by
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have heq : (fun j ↦ S_Λ.interpCont (fun x ↦ Λ_N x j) (S_Λ.node g)) = Λ_N (S_Λ.node g) :=
    funext fun j ↦ S_Λ.interpCont_node (fun x ↦ Λ_N x j) g
  rw [heq]

/-- If the discrete PDE residual depends on the parameter field only through its values at the
quadrature nodes `S_Λ.node`, then interpolating `Λ_N` via `S_Λ.interpCont` yields the exact same
`feinnInverseLoss` as the uninterpolated parameter field. -/
theorem feinnInverseLoss_interpCont_eq_id_of_quadratureNodes {d N G M : ℕ}
    {U W_Λ : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [AddCommGroup W_Λ] [Module ℝ W_Λ]
    (S_Λ : NodalLagrangeSpace d G W_Λ) (S_u : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (R_param : (EuclideanSpace ℝ (Fin d) → ℝ) → U → StrongDual ℝ V_h)
    (hquad : ∀ Λ₁ Λ₂ : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ g : Fin G, Λ₁ (S_Λ.node g) = Λ₂ (S_Λ.node g)) → R_param Λ₁ = R_param Λ₂)
    (D_op : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin M))
    (d_obs : EuclideanSpace ℝ (Fin M)) (normY : StrongDual ℝ V_h → ℝ) (α : ℝ)
    (Λ_N u_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnInverseLoss S_Λ.interpCont S_u V_h R_param D_op d_obs normY α Λ_N u_N =
      feinnInverseLoss id S_u V_h R_param D_op d_obs normY α Λ_N u_N := by
  rw [feinnInverseLoss_def, feinnInverseLoss_def, id_eq,
    hquad (S_Λ.interpCont Λ_N) Λ_N (S_Λ.interpCont_node Λ_N)]

end QuadratureEquivalence

section ThreeStepAlgorithm

/-- Step 1 (data-fitting) loss `‖d_obs - D_op w_N‖_{ℓ²}` used to initialize the state neural
network from observations alone without PDE differential operators. -/
def inverseStep1DataLoss {X : Type*} {M : ℕ}
    (d_obs : EuclideanSpace ℝ (Fin M)) (D_op : X → EuclideanSpace ℝ (Fin M)) (w_N : X) : ℝ :=
  ‖d_obs - D_op w_N‖

theorem inverseStep1DataLoss_def {X : Type*} {M : ℕ}
    (d_obs : EuclideanSpace ℝ (Fin M)) (D_op : X → EuclideanSpace ℝ (Fin M)) (w_N : X) :
    inverseStep1DataLoss d_obs D_op w_N = ‖d_obs - D_op w_N‖ :=
  rfl

@[simp, grind =]
theorem inverseStep1DataLoss_apply {X : Type*} {M : ℕ}
    (d_obs : EuclideanSpace ℝ (Fin M)) (D_op : X → EuclideanSpace ℝ (Fin M)) (w_N : X) :
    inverseStep1DataLoss d_obs D_op w_N = ‖d_obs - D_op w_N‖ :=
  rfl

/-- Nonnegativity of `inverseStep1DataLoss`. -/
theorem inverseStep1DataLoss_nonneg {X : Type*} {M : ℕ}
    (d_obs : EuclideanSpace ℝ (Fin M)) (D_op : X → EuclideanSpace ℝ (Fin M)) (w_N : X) :
    0 ≤ inverseStep1DataLoss d_obs D_op w_N :=
  norm_nonneg _

/-- `inverseStep1DataLoss` vanishes if and only if `D_op w_N = d_obs`. -/
theorem inverseStep1DataLoss_eq_zero_iff {X : Type*} {M : ℕ}
    (d_obs : EuclideanSpace ℝ (Fin M)) (D_op : X → EuclideanSpace ℝ (Fin M)) (w_N : X) :
    inverseStep1DataLoss d_obs D_op w_N = 0 ↔ D_op w_N = d_obs := by
  rw [inverseStep1DataLoss_def, norm_eq_zero, sub_eq_zero, eq_comm]

section Step2AndCoupled

variable {d N : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Step 2 (model-parameter initialization) loss `‖R_h(π_Λ(Ξ_N), π_h(u_N^0))‖_Y` evaluating the
discrete PDE residual of candidate parameters `Ξ_N` at the frozen state `u_N0` from Step 1. -/
def inverseStep2ParamLoss {Λ_type Λ_h : Type*}
    (π_Λ : Λ_type → Λ_h) (S_u : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (R_param : Λ_h → U → StrongDual ℝ V_h) (normY : StrongDual ℝ V_h → ℝ)
    (u_N0 : EuclideanSpace ℝ (Fin d) → ℝ) (Ξ_N : Λ_type) : ℝ :=
  normY (R_param (π_Λ Ξ_N) (S_u.interp u_N0))

theorem inverseStep2ParamLoss_def {Λ_type Λ_h : Type*}
    (π_Λ : Λ_type → Λ_h) (S_u : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (R_param : Λ_h → U → StrongDual ℝ V_h) (normY : StrongDual ℝ V_h → ℝ)
    (u_N0 : EuclideanSpace ℝ (Fin d) → ℝ) (Ξ_N : Λ_type) :
    inverseStep2ParamLoss π_Λ S_u V_h R_param normY u_N0 Ξ_N =
      normY (R_param (π_Λ Ξ_N) (S_u.interp u_N0)) :=
  rfl

@[simp, grind =]
theorem inverseStep2ParamLoss_apply {Λ_type Λ_h : Type*}
    (π_Λ : Λ_type → Λ_h) (S_u : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (R_param : Λ_h → U → StrongDual ℝ V_h) (normY : StrongDual ℝ V_h → ℝ)
    (u_N0 : EuclideanSpace ℝ (Fin d) → ℝ) (Ξ_N : Λ_type) :
    inverseStep2ParamLoss π_Λ S_u V_h R_param normY u_N0 Ξ_N =
      normY (R_param (π_Λ Ξ_N) (S_u.interp u_N0)) :=
  rfl

/-- Nonnegativity of `inverseStep2ParamLoss` when `normY` is nonnegative. -/
theorem inverseStep2ParamLoss_nonneg {Λ_type Λ_h : Type*}
    (π_Λ : Λ_type → Λ_h) (S_u : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (R_param : Λ_h → U → StrongDual ℝ V_h) {normY : StrongDual ℝ V_h → ℝ}
    (hnorm : ∀ φ, 0 ≤ normY φ) (u_N0 : EuclideanSpace ℝ (Fin d) → ℝ) (Ξ_N : Λ_type) :
    0 ≤ inverseStep2ParamLoss π_Λ S_u V_h R_param normY u_N0 Ξ_N :=
  hnorm _

/-- Zero-loss characterization of `inverseStep2ParamLoss` when `normY φ = 0 ↔ φ = 0`. -/
theorem inverseStep2ParamLoss_eq_zero_iff {Λ_type Λ_h : Type*}
    (π_Λ : Λ_type → Λ_h) (S_u : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (R_param : Λ_h → U → StrongDual ℝ V_h) {normY : StrongDual ℝ V_h → ℝ}
    (hnorm_zero : ∀ φ, normY φ = 0 ↔ φ = 0)
    (u_N0 : EuclideanSpace ℝ (Fin d) → ℝ) (Ξ_N : Λ_type) :
    inverseStep2ParamLoss π_Λ S_u V_h R_param normY u_N0 Ξ_N = 0 ↔
      R_param (π_Λ Ξ_N) (S_u.interp u_N0) = 0 :=
  hnorm_zero _

/-- Exact decomposition of the coupled Step 3 loss `feinnInverseLoss` into the Step 1 data misfit
plus `α` times the Step 2 parameter residual loss. -/
theorem feinnInverseLoss_eq_step1_add_step2 {Λ_type Λ_h : Type*} {M : ℕ}
    (π_Λ : Λ_type → Λ_h) (S_u : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (R_param : Λ_h → U → StrongDual ℝ V_h)
    (D_op : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin M))
    (d_obs : EuclideanSpace ℝ (Fin M)) (normY : StrongDual ℝ V_h → ℝ) (α : ℝ)
    (Λ_N : Λ_type) (u_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α Λ_N u_N =
      inverseStep1DataLoss d_obs D_op u_N +
        α * inverseStep2ParamLoss π_Λ S_u V_h R_param normY u_N Λ_N := by
  rw [feinnInverseLoss_def, inverseStep1DataLoss_def, inverseStep2ParamLoss_def]

/-- Warm-start descent bound for Step 3: any coupled minimizer `(Λ_opt, u_opt)` on `C` containing
`(Λ_N0, u_N0)` achieves coupled loss at most the Step 1 misfit at `u_N0` plus `α` times the Step 2
residual loss at `(u_N0, Λ_N0)`. -/
theorem feinnInverseLoss_step3_le_warmStart {Λ_type Λ_h : Type*} {M : ℕ}
    (π_Λ : Λ_type → Λ_h) (S_u : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (R_param : Λ_h → U → StrongDual ℝ V_h)
    (D_op : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin M))
    (d_obs : EuclideanSpace ℝ (Fin M)) (normY : StrongDual ℝ V_h → ℝ) (α : ℝ)
    {C : Set (Λ_type × (EuclideanSpace ℝ (Fin d) → ℝ))}
    {Λ_N0 Λ_opt : Λ_type} {u_N0 u_opt : EuclideanSpace ℝ (Fin d) → ℝ}
    (hwarm : (Λ_N0, u_N0) ∈ C)
    (hstep3 : IsMinOn (fun p ↦ feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α p.1 p.2)
      C (Λ_opt, u_opt)) :
    feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α Λ_opt u_opt ≤
      inverseStep1DataLoss d_obs D_op u_N0 +
        α * inverseStep2ParamLoss π_Λ S_u V_h R_param normY u_N0 Λ_N0 := by
  have hle := isMinOn_iff.mp hstep3 (Λ_N0, u_N0) hwarm
  change feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α Λ_opt u_opt ≤
    feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α Λ_N0 u_N0 at hle
  rwa [feinnInverseLoss_eq_step1_add_step2] at hle

/-- Three-step coupled bound across `N_Λ ×ˢ N_u` combining Step 1, Step 2, and Step 3 optimality
for `0 ≤ α`. -/
theorem feinnInverseLoss_threeStep_bound {Λ_type Λ_h : Type*} {M : ℕ}
    (π_Λ : Λ_type → Λ_h) (S_u : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (R_param : Λ_h → U → StrongDual ℝ V_h)
    (D_op : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin M))
    (d_obs : EuclideanSpace ℝ (Fin M)) (normY : StrongDual ℝ V_h → ℝ) {α : ℝ} (hα : 0 ≤ α)
    {N_Λ : Set Λ_type} {N_u : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {u_N0 u_opt : EuclideanSpace ℝ (Fin d) → ℝ} {Λ_N0 Λ_opt : Λ_type}
    (hu0_mem : u_N0 ∈ N_u) (hstep1 : IsMinOn (inverseStep1DataLoss d_obs D_op) N_u u_N0)
    (hΛ0_mem : Λ_N0 ∈ N_Λ)
    (hstep2 : IsMinOn (inverseStep2ParamLoss π_Λ S_u V_h R_param normY u_N0) N_Λ Λ_N0)
    (hstep3 : IsMinOn (fun p ↦ feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α p.1 p.2)
      (N_Λ ×ˢ N_u) (Λ_opt, u_opt))
    {w_N : EuclideanSpace ℝ (Fin d) → ℝ} (hw : w_N ∈ N_u) {Ξ_N : Λ_type} (hΞ : Ξ_N ∈ N_Λ) :
    feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α Λ_opt u_opt ≤
      inverseStep1DataLoss d_obs D_op w_N +
        α * inverseStep2ParamLoss π_Λ S_u V_h R_param normY u_N0 Ξ_N := by
  have hwarm := feinnInverseLoss_step3_le_warmStart π_Λ S_u V_h R_param D_op d_obs normY α
    (Set.mk_mem_prod hΛ0_mem hu0_mem) hstep3
  have hs1 := isMinOn_iff.mp hstep1 w_N hw
  have hs2 := isMinOn_iff.mp hstep2 Ξ_N hΞ
  exact hwarm.trans (add_le_add hs1 (mul_le_mul_of_nonneg_left hs2 hα))

/-- Penalty-schedule residual antitonicity: along an increasing Step 3 penalty schedule `α₁ < α₂`,
minimizers `p₁ ∈ C` at `α₁` and `p₂ ∈ C` at `α₂` have non-increasing discrete PDE residual norm. -/
theorem residual_anti_of_penalty_schedule {Λ_type Λ_h : Type*} {M : ℕ}
    (π_Λ : Λ_type → Λ_h) (S_u : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (R_param : Λ_h → U → StrongDual ℝ V_h)
    (D_op : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin M))
    (d_obs : EuclideanSpace ℝ (Fin M)) (normY : StrongDual ℝ V_h → ℝ) {α₁ α₂ : ℝ} (hα : α₁ < α₂)
    {C : Set (Λ_type × (EuclideanSpace ℝ (Fin d) → ℝ))}
    {p₁ p₂ : Λ_type × (EuclideanSpace ℝ (Fin d) → ℝ)} (hp₁_mem : p₁ ∈ C)
    (hp₁_min : IsMinOn (fun p ↦ feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α₁ p.1 p.2)
      C p₁)
    (hp₂_mem : p₂ ∈ C)
    (hp₂_min : IsMinOn (fun p ↦ feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α₂ p.1 p.2)
      C p₂) :
    normY (R_param (π_Λ p₂.1) (S_u.interp p₂.2)) ≤
      normY (R_param (π_Λ p₁.1) (S_u.interp p₁.2)) := by
  have h12 : feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α₁ p₁.1 p₁.2 ≤
      feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α₁ p₂.1 p₂.2 := hp₁_min hp₂_mem
  have h21 : feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α₂ p₂.1 p₂.2 ≤
      feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α₂ p₁.1 p₁.2 := hp₂_min hp₁_mem
  rw [feinnInverseLoss_def, feinnInverseLoss_def] at h12 h21
  have hdiff : (α₂ - α₁) * (normY (R_param (π_Λ p₂.1) (S_u.interp p₂.2)) -
      normY (R_param (π_Λ p₁.1) (S_u.interp p₁.2))) ≤ 0 := by linarith
  have hle := nonpos_of_mul_nonpos_right hdiff (sub_pos.mpr hα)
  linarith

/-- Penalty-schedule data-misfit monotonicity: for `0 ≤ α₁ < α₂`, minimizers `p₁ ∈ C` at `α₁` and
`p₂ ∈ C` at `α₂` have non-decreasing data-fitting misfit `inverseStep1DataLoss`. -/
theorem misfit_mono_of_penalty_schedule {Λ_type Λ_h : Type*} {M : ℕ}
    (π_Λ : Λ_type → Λ_h) (S_u : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (R_param : Λ_h → U → StrongDual ℝ V_h)
    (D_op : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin M))
    (d_obs : EuclideanSpace ℝ (Fin M)) (normY : StrongDual ℝ V_h → ℝ)
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ < α₂)
    {C : Set (Λ_type × (EuclideanSpace ℝ (Fin d) → ℝ))}
    {p₁ p₂ : Λ_type × (EuclideanSpace ℝ (Fin d) → ℝ)} (hp₁_mem : p₁ ∈ C)
    (hp₁_min : IsMinOn (fun p ↦ feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α₁ p.1 p.2)
      C p₁)
    (hp₂_mem : p₂ ∈ C)
    (hp₂_min : IsMinOn (fun p ↦ feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α₂ p.1 p.2)
      C p₂) :
    inverseStep1DataLoss d_obs D_op p₁.2 ≤ inverseStep1DataLoss d_obs D_op p₂.2 := by
  have hres := residual_anti_of_penalty_schedule π_Λ S_u V_h R_param D_op d_obs normY hα
    hp₁_mem hp₁_min hp₂_mem hp₂_min
  have h12 : feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α₁ p₁.1 p₁.2 ≤
      feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α₁ p₂.1 p₂.2 := hp₁_min hp₂_mem
  rw [feinnInverseLoss_def, feinnInverseLoss_def] at h12
  rw [inverseStep1DataLoss_def, inverseStep1DataLoss_def]
  have hmul := mul_le_mul_of_nonneg_left hres hα₁
  linarith

end Step2AndCoupled

end ThreeStepAlgorithm

/-! ### 2. Penalty Asymptotics ($\alpha \to \infty$) vs Exact $\ell^1$ Penalty (§6.2) -/

section PenaltyTheory

/-- Asymptotic constrained optimality of penalty-method minimizers as `α_seq → +∞`: if `J` and `r`
are continuous and nonnegative on `K`, `{θ ∈ K | r θ = 0}` is nonempty, each `θ_seq k ∈ K` globally
minimizes `θ ↦ J θ + α_seq k * r θ` on `K`, and `θ_seq` converges to `θ_star ∈ K`, then
`r θ_star = 0` and `θ_star` globally minimizes `J` over `{θ ∈ K | r θ = 0}`. -/
theorem isConstrainedMin_of_tendsto_penaltyMin {Θ : Type*} [TopologicalSpace Θ]
    {K : Set Θ} {J r : Θ → ℝ} (hJ_cont : Continuous J) (hr_cont : Continuous r)
    (hJ_nonneg : ∀ θ ∈ K, 0 ≤ J θ) (hr_nonneg : ∀ θ ∈ K, 0 ≤ r θ)
    {α_seq : ℕ → ℝ} (hα : Filter.Tendsto α_seq Filter.atTop Filter.atTop)
    {θ_seq : ℕ → Θ} (hθ_mem : ∀ k, θ_seq k ∈ K)
    (hmin : ∀ k, ∀ θ ∈ K, J (θ_seq k) + α_seq k * r (θ_seq k) ≤ J θ + α_seq k * r θ)
    (hfeas_ne : {θ ∈ K | r θ = 0}.Nonempty) {θ_star : Θ} (hstar_mem : θ_star ∈ K)
    (htendsto : Filter.Tendsto θ_seq Filter.atTop (nhds θ_star)) :
    r θ_star = 0 ∧ ∀ θ ∈ K, r θ = 0 → J θ_star ≤ J θ := by
  obtain ⟨θ₀, hθ₀_K, hθ₀_r⟩ := hfeas_ne
  have hr_lim : Filter.Tendsto (fun k ↦ r (θ_seq k)) Filter.atTop (nhds (r θ_star)) :=
    (hr_cont.tendsto θ_star).comp htendsto
  have hJ_lim : Filter.Tendsto (fun k ↦ J (θ_seq k)) Filter.atTop (nhds (J θ_star)) :=
    (hJ_cont.tendsto θ_star).comp htendsto
  constructor
  · have hdiv_lim : Filter.Tendsto (fun k ↦ J θ₀ / α_seq k) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hα
    have hev_le : ∀ᶠ k in Filter.atTop, r (θ_seq k) ≤ J θ₀ / α_seq k := by
      filter_upwards [hα.eventually_gt_atTop 0] with k hk_pos
      have hk_opt := hmin k θ₀ hθ₀_K
      rw [hθ₀_r, mul_zero, add_zero] at hk_opt
      have hJ_k := hJ_nonneg (θ_seq k) (hθ_mem k)
      exact (le_div_iff₀ hk_pos).mpr (by linarith)
    exact le_antisymm (le_of_tendsto_of_tendsto hr_lim hdiv_lim hev_le)
      (hr_nonneg θ_star hstar_mem)
  · intro θ hθ_K hθ_r
    have hev_J : ∀ᶠ k in Filter.atTop, J (θ_seq k) ≤ J θ := by
      filter_upwards [hα.eventually_ge_atTop 0] with k hk_nonneg
      have hk_opt := hmin k θ hθ_K
      rw [hθ_r, mul_zero, add_zero] at hk_opt
      have hr_k := mul_nonneg hk_nonneg (hr_nonneg (θ_seq k) (hθ_mem k))
      linarith
    exact le_of_tendsto hJ_lim hev_J

/-- Specialization of `isConstrainedMin_of_tendsto_penaltyMin` to `feinnInverseLoss`: any limit
`p_star ∈ K` of coupled penalty minimizers along `α_seq → +∞` satisfies exact discrete PDE
feasibility and minimizes `inverseStep1DataLoss` among all PDE-consistent pairs in `K`. -/
theorem feinnInverseLoss_limit_feasible_and_optimal {Θ_Λ Θ_u Λ_type Λ_h U : Type*}
    [TopologicalSpace Θ_Λ] [TopologicalSpace Θ_u] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {d N M : ℕ} (π_Λ : Λ_type → Λ_h) (S_u : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (R_param : Λ_h → U → StrongDual ℝ V_h)
    (D_op : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin M))
    (d_obs : EuclideanSpace ℝ (Fin M)) {normY : StrongDual ℝ V_h → ℝ}
    (hnorm_nonneg : ∀ φ, 0 ≤ normY φ) (hnorm_zero : ∀ φ, normY φ = 0 ↔ φ = 0)
    {Λ_param : Θ_Λ → Λ_type} {u_param : Θ_u → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hJ_cont : Continuous fun p : Θ_Λ × Θ_u ↦ inverseStep1DataLoss d_obs D_op (u_param p.2))
    (hr_cont : Continuous fun p : Θ_Λ × Θ_u ↦
      normY (R_param (π_Λ (Λ_param p.1)) (S_u.interp (u_param p.2))))
    {K : Set (Θ_Λ × Θ_u)} {α_seq : ℕ → ℝ} (hα : Filter.Tendsto α_seq Filter.atTop Filter.atTop)
    {p_seq : ℕ → Θ_Λ × Θ_u} (hp_mem : ∀ k, p_seq k ∈ K)
    (hmin : ∀ k, IsMinOn (fun p : Θ_Λ × Θ_u ↦
        feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY (α_seq k)
          (Λ_param p.1) (u_param p.2)) K (p_seq k))
    (hfeas_ne : {p ∈ K | R_param (π_Λ (Λ_param p.1)) (S_u.interp (u_param p.2)) = 0}.Nonempty)
    {p_star : Θ_Λ × Θ_u} (hstar_mem : p_star ∈ K)
    (htendsto : Filter.Tendsto p_seq Filter.atTop (nhds p_star)) :
    R_param (π_Λ (Λ_param p_star.1)) (S_u.interp (u_param p_star.2)) = 0 ∧
      ∀ p ∈ K, R_param (π_Λ (Λ_param p.1)) (S_u.interp (u_param p.2)) = 0 →
        inverseStep1DataLoss d_obs D_op (u_param p_star.2) ≤
          inverseStep1DataLoss d_obs D_op (u_param p.2) := by
  have hfeas_norm : {p ∈ K |
      normY (R_param (π_Λ (Λ_param p.1)) (S_u.interp (u_param p.2))) = 0}.Nonempty := by
    obtain ⟨p₀, hp₀K, hp₀R⟩ := hfeas_ne
    exact ⟨p₀, hp₀K, (hnorm_zero _).mpr hp₀R⟩
  have hres := isConstrainedMin_of_tendsto_penaltyMin hJ_cont hr_cont
    (fun p _ ↦ inverseStep1DataLoss_nonneg d_obs D_op (u_param p.2))
    (fun _ _ ↦ hnorm_nonneg _) hα hp_mem
    (fun k p hp ↦ by
      have hk : feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY (α_seq k)
          (Λ_param (p_seq k).1) (u_param (p_seq k).2) ≤
        feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY (α_seq k)
          (Λ_param p.1) (u_param p.2) := hmin k hp
      simpa only [feinnInverseLoss_def, inverseStep1DataLoss_def] using hk)
    hfeas_norm hstar_mem htendsto
  exact ⟨(hnorm_zero _).mp hres.1, fun p hpK hpR ↦ hres.2 p hpK ((hnorm_zero _).mpr hpR)⟩

private lemma infDist_toLp_one_zero {N : ℕ} (v : Fin N → ℝ) :
    Metric.infDist (WithLp.toLp 1 v) ({0} : Set (PiLp 1 fun _ : Fin N ↦ ℝ)) =
      ∑ i : Fin N, |v i| := by
  rw [Metric.infDist_singleton, dist_zero_right, PiLp.norm_eq_of_L1]
  exact Finset.sum_congr rfl fun i _ ↦ Real.norm_eq_abs (v i)

/-- Exact characterization linking `VariationalAnalysis.IsCalmAtWith` on `PiLp 1` (via
`VariationalAnalysis.isCalmAtWith_iff_penaltyValueFn_eq`) to the metric $\ell^1$ calmness
inequality at a constrained global minimizer `θ_feas ∈ K`. -/
theorem isCalmAtWith_l1Constraint_iff {Θ : Type*} {N : ℕ}
    {K : Set Θ} {J : Θ → ℝ} {r_vec : Θ → Fin N → ℝ} {θ_feas : Θ} (hK : θ_feas ∈ K)
    (hfeas : r_vec θ_feas = 0) (hopt : ∀ θ ∈ K, r_vec θ = 0 → J θ_feas ≤ J θ) (α_star : ℝ) :
    VariationalAnalysis.IsCalmAtWith K ({0} : Set (PiLp 1 fun _ : Fin N ↦ ℝ))
      (fun _ : Unit ↦ J) (fun _ θ ↦ WithLp.toLp 1 (r_vec θ)) () α_star ↔
      0 ≤ α_star ∧ ∀ θ ∈ K, J θ_feas - J θ ≤ α_star * ∑ i : Fin N, |r_vec θ i| := by
  have hD : ({0} : Set (PiLp 1 fun _ : Fin N ↦ ℝ)).Nonempty := Set.singleton_nonempty 0
  constructor
  · intro hcalm
    have hα_nonneg : 0 ≤ α_star := hcalm.nonneg
    have hpen_eq := (VariationalAnalysis.isCalmAtWith_iff_penaltyValueFn_eq hD hα_nonneg).mp hcalm
    have hpert_ge : (J θ_feas : EReal) ≤
        VariationalAnalysis.pertValueFn K ({0} : Set (PiLp 1 fun _ : Fin N ↦ ℝ))
          (fun _ : Unit ↦ J) (fun _ θ ↦ WithLp.toLp 1 (r_vec θ)) () 0 := by
      refine VariationalAnalysis.le_pertValueFn_iff.mpr fun θ hθK hmem ↦ ?_
      rw [add_zero, Set.mem_singleton_iff] at hmem
      exact EReal.coe_le_coe_iff.mpr (hopt θ hθK (by simpa using congrArg WithLp.ofLp hmem))
    refine ⟨hα_nonneg, fun θ hθK ↦ ?_⟩
    have hpen_le := VariationalAnalysis.penaltyValueFn_le_of_mem
      (D := ({0} : Set (PiLp 1 fun _ : Fin N ↦ ℝ))) (g := fun _ : Unit ↦ J)
      (H := fun _ θ ↦ WithLp.toLp 1 (r_vec θ)) (x := ()) (l := α_star) hθK
    have hineq := (hpert_ge.trans hpen_eq.symm.le).trans hpen_le
    rw [EReal.coe_le_coe_iff, infDist_toLp_one_zero] at hineq
    linarith
  · rintro ⟨hα_nonneg, hbound⟩
    refine (VariationalAnalysis.isCalmAtWith_iff_penaltyValueFn_eq hD hα_nonneg).mpr ?_
    refine le_antisymm
      (VariationalAnalysis.penaltyValueFn_le_pertValueFn_zero _ _ _ _ () α_star) ?_
    have hpert_le : VariationalAnalysis.pertValueFn K ({0} : Set (PiLp 1 fun _ : Fin N ↦ ℝ))
        (fun _ : Unit ↦ J) (fun _ θ ↦ WithLp.toLp 1 (r_vec θ)) () 0 ≤ (J θ_feas : EReal) :=
      VariationalAnalysis.pertValueFn_zero_le_of_mem hK (by simp [hfeas])
    refine hpert_le.trans (VariationalAnalysis.le_penaltyValueFn_iff.mpr fun θ hθK ↦ ?_)
    rw [EReal.coe_le_coe_iff, infDist_toLp_one_zero]
    have hb := hbound θ hθK
    linarith

/-- Finite-threshold exact $\ell^1$ penalty optimality: if `θ_feas ∈ K` satisfies
`r_vec θ_feas = 0` and `J θ_feas - J θ ≤ α_star * ∑ i, |r_vec θ i|` on `K`, then:
1. For every `α ≥ α_star`, `θ_feas` globally minimizes `θ ↦ J θ + α * ∑ i, |r_vec θ i|` on `K`.
2. Conversely, for every `α > α_star`, every global minimizer `θ_opt ∈ K` of
   `θ ↦ J θ + α * ∑ i, |r_vec θ i|` on `K` is strictly feasible (`r_vec θ_opt = 0`) and minimizes
   `J` over `{θ ∈ K | r_vec θ = 0}`. -/
theorem exact_l1_penalty_minimizer {Θ : Type*} {N : ℕ}
    {K : Set Θ} {J : Θ → ℝ} {r_vec : Θ → Fin N → ℝ} {θ_feas : Θ} (hK : θ_feas ∈ K)
    (hfeas : r_vec θ_feas = 0)
    {α_star : ℝ} (hcalm : ∀ θ ∈ K, J θ_feas - J θ ≤ α_star * ∑ i : Fin N, |r_vec θ i|) :
    (∀ α : ℝ, α_star ≤ α → IsMinOn (fun θ ↦ J θ + α * ∑ i : Fin N, |r_vec θ i|) K θ_feas) ∧
    (∀ α : ℝ, α_star < α → ∀ θ_opt ∈ K,
      IsMinOn (fun θ ↦ J θ + α * ∑ i : Fin N, |r_vec θ i|) K θ_opt →
        r_vec θ_opt = 0 ∧ ∀ θ ∈ K, r_vec θ = 0 → J θ_opt ≤ J θ) := by
  have hsum_feas : ∑ i : Fin N, |r_vec θ_feas i| = 0 := by simp [hfeas]
  constructor
  · intro α hα θ hθK
    change J θ_feas + α * ∑ i : Fin N, |r_vec θ_feas i| ≤ J θ + α * ∑ i : Fin N, |r_vec θ i|
    rw [hsum_feas, mul_zero, add_zero]
    have hc := hcalm θ hθK
    have hmul : α_star * ∑ i : Fin N, |r_vec θ i| ≤ α * ∑ i : Fin N, |r_vec θ i| :=
      mul_le_mul_of_nonneg_right hα (Finset.sum_nonneg fun i _ ↦ abs_nonneg (r_vec θ i))
    linarith
  · intro α hα θ_opt hoptK hmin_opt
    have hle_feas : J θ_opt + α * ∑ i : Fin N, |r_vec θ_opt i| ≤
        J θ_feas + α * ∑ i : Fin N, |r_vec θ_feas i| := hmin_opt hK
    rw [hsum_feas, mul_zero, add_zero] at hle_feas
    have hc_opt := hcalm θ_opt hoptK
    have hdiff : (α - α_star) * ∑ i : Fin N, |r_vec θ_opt i| ≤ 0 := by linarith
    have hsum_eq_zero : ∑ i : Fin N, |r_vec θ_opt i| = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hdiff (sub_pos.mpr hα))
        (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
    have hr_opt : r_vec θ_opt = 0 := funext fun i ↦ abs_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg _).mp
        hsum_eq_zero i (Finset.mem_univ i))
    refine ⟨hr_opt, fun θ hθK hθr ↦ ?_⟩
    have hle_θ : J θ_opt + α * ∑ i : Fin N, |r_vec θ_opt i| ≤
        J θ + α * ∑ i : Fin N, |r_vec θ i| := hmin_opt hθK
    have hsum_θ : ∑ i : Fin N, |r_vec θ i| = 0 := by simp [hθr]
    rw [hsum_eq_zero, hsum_θ, mul_zero, add_zero, add_zero] at hle_θ
    exact hle_θ

/-- Exact $\ell^1$ penalty optimality formulated directly from `VariationalAnalysis.IsCalmAtWith`
on `PiLp 1 (fun _ : Fin N ↦ ℝ)`. -/
theorem exact_l1_penalty_minimizer_of_isCalmAtWith {Θ : Type*} {N : ℕ}
    {K : Set Θ} {J : Θ → ℝ} {r_vec : Θ → Fin N → ℝ} {θ_feas : Θ} (hK : θ_feas ∈ K)
    (hfeas : r_vec θ_feas = 0) (hopt : ∀ θ ∈ K, r_vec θ = 0 → J θ_feas ≤ J θ) {α_star : ℝ}
    (hcalm : VariationalAnalysis.IsCalmAtWith K ({0} : Set (PiLp 1 fun _ : Fin N ↦ ℝ))
      (fun _ : Unit ↦ J) (fun _ θ ↦ WithLp.toLp 1 (r_vec θ)) () α_star) :
    (∀ α : ℝ, α_star ≤ α → IsMinOn (fun θ ↦ J θ + α * ∑ i : Fin N, |r_vec θ i|) K θ_feas) ∧
    (∀ α : ℝ, α_star < α → ∀ θ_opt ∈ K,
      IsMinOn (fun θ ↦ J θ + α * ∑ i : Fin N, |r_vec θ i|) K θ_opt →
        r_vec θ_opt = 0 ∧ ∀ θ ∈ K, r_vec θ = 0 → J θ_opt ≤ J θ) :=
  exact_l1_penalty_minimizer hK hfeas
    ((isCalmAtWith_l1Constraint_iff hK hfeas hopt α_star).mp hcalm).2

end PenaltyTheory

/-! ### 3. Relative Error Metrics and Algebraic Discrete $\ell^1$ Inverse Loss (§5, §6.2) -/

section RelativeError

/-- Relative norm error `ε_E(z_id) = ‖z_id - z‖ / ‖z‖` of an identified solution `z_id` against a
ground-truth state or coefficient `z`. -/
def relErrorNorm {E : Type*} [SeminormedAddCommGroup E] (z z_id : E) : ℝ :=
  ‖z_id - z‖ / ‖z‖

theorem relErrorNorm_def {E : Type*} [SeminormedAddCommGroup E] (z z_id : E) :
    relErrorNorm z z_id = ‖z_id - z‖ / ‖z‖ :=
  rfl

/-- Nonnegativity of `relErrorNorm`. -/
theorem relErrorNorm_nonneg {E : Type*} [SeminormedAddCommGroup E] (z z_id : E) :
    0 ≤ relErrorNorm z z_id :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

@[simp, grind =]
theorem relErrorNorm_self {E : Type*} [SeminormedAddCommGroup E] (z : E) :
    relErrorNorm z z = 0 := by
  simp [relErrorNorm_def]

/-- For nonzero ground truth `z ≠ 0` in a normed group, `relErrorNorm z z_id = 0` holds if and only
if `z_id = z`. -/
theorem relErrorNorm_eq_zero_iff {E : Type*} [NormedAddCommGroup E] {z z_id : E} (hz : z ≠ 0) :
    relErrorNorm z z_id = 0 ↔ z_id = z := by
  rw [relErrorNorm_def, div_eq_zero_iff]
  have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  exact ⟨fun h ↦ sub_eq_zero.mp (norm_eq_zero.mp (h.resolve_right hnorm_ne)),
    fun h ↦ Or.inl (by simp [h])⟩

/-- Evaluating `relErrorNorm` at `z_id = 0` against `z ≠ 0` gives `1`. -/
theorem relErrorNorm_zero_right {E : Type*} [NormedAddCommGroup E] {z : E} (hz : z ≠ 0) :
    relErrorNorm z 0 = 1 := by
  rw [relErrorNorm_def, zero_sub, norm_neg]
  exact div_self (norm_ne_zero_iff.mpr hz)

/-- Simultaneous nonzero scalar rescaling invariance of `relErrorNorm`. -/
theorem relErrorNorm_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0) (z z_id : E) :
    relErrorNorm (c • z) (c • z_id) = relErrorNorm z z_id := by
  rw [relErrorNorm_def, relErrorNorm_def, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs]
  exact mul_div_mul_left ‖z_id - z‖ ‖z‖ (abs_ne_zero.mpr hc)

/-- Relative error of `c • z` against a nonzero ground truth `z ≠ 0` equals `|c - 1|`. -/
theorem relErrorNorm_smul_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} (hz : z ≠ 0) (c : ℝ) :
    relErrorNorm z (c • z) = |c - 1| := by
  have hsub : c • z - z = (c - 1) • z := by rw [sub_smul, one_smul]
  rw [relErrorNorm_def, hsub, norm_smul, Real.norm_eq_abs,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz)]

end RelativeError

section DiscreteAlgebraicLoss

/-- Discrete Euclidean observation misfit vector `e(u_h) = d_obs - D_mat *ᵥ u_h` in
`EuclideanSpace ℝ (Fin M)`. -/
def misfitEuclidVec {N_u M : ℕ} (d_obs : EuclideanSpace ℝ (Fin M))
    (D_mat : Matrix (Fin M) (Fin N_u) ℝ) (u_dof : Fin N_u → ℝ) : EuclideanSpace ℝ (Fin M) :=
  d_obs - WithLp.toLp 2 (D_mat *ᵥ u_dof)

theorem misfitEuclidVec_def {N_u M : ℕ} (d_obs : EuclideanSpace ℝ (Fin M))
    (D_mat : Matrix (Fin M) (Fin N_u) ℝ) (u_dof : Fin N_u → ℝ) :
    misfitEuclidVec d_obs D_mat u_dof = d_obs - WithLp.toLp 2 (D_mat *ᵥ u_dof) :=
  rfl

@[simp, grind =]
theorem ofLp_misfitEuclidVec {N_u M : ℕ} (d_obs : EuclideanSpace ℝ (Fin M))
    (D_mat : Matrix (Fin M) (Fin N_u) ℝ) (u_dof : Fin N_u → ℝ) :
    (misfitEuclidVec d_obs D_mat u_dof).ofLp = d_obs.ofLp - D_mat *ᵥ u_dof :=
  rfl

theorem misfitEuclidVec_apply {N_u M : ℕ} (d_obs : EuclideanSpace ℝ (Fin M))
    (D_mat : Matrix (Fin M) (Fin N_u) ℝ) (u_dof : Fin N_u → ℝ) (i : Fin M) :
    misfitEuclidVec d_obs D_mat u_dof i = d_obs i - (D_mat *ᵥ u_dof) i :=
  rfl

@[simp, grind =]
theorem misfitEuclidVec_eq_zero_iff {N_u M : ℕ} (d_obs : EuclideanSpace ℝ (Fin M))
    (D_mat : Matrix (Fin M) (Fin N_u) ℝ) (u_dof : Fin N_u → ℝ) :
    misfitEuclidVec d_obs D_mat u_dof = 0 ↔ WithLp.toLp 2 (D_mat *ᵥ u_dof) = d_obs := by
  rw [misfitEuclidVec_def, sub_eq_zero, eq_comm]

/-- Algebraic discrete FEINN inverse loss functional
`L(θ_u, θ_lam) = ‖e(u_h(θ_u))‖_{ℓ²} + α ‖r_h(u_h(θ_u), lam_h(θ_lam))‖_{ℓ¹}` with Euclidean
observation misfit and $\ell^1$ variational residual penalty. -/
def discreteInverseL1Loss {Θ_u Θ_lam : Type*} {N_u N_lam N_r M : ℕ}
    (d_obs : EuclideanSpace ℝ (Fin M)) (D_mat : Matrix (Fin M) (Fin N_u) ℝ)
    (r_alg : (Fin N_u → ℝ) → (Fin N_lam → ℝ) → (Fin N_r → ℝ)) (α : ℝ)
    (u_map : Θ_u → (Fin N_u → ℝ)) (lam_map : Θ_lam → (Fin N_lam → ℝ))
    (θ_u : Θ_u) (θ_lam : Θ_lam) : ℝ :=
  ‖misfitEuclidVec d_obs D_mat (u_map θ_u)‖ +
    α * ∑ i : Fin N_r, |r_alg (u_map θ_u) (lam_map θ_lam) i|

theorem discreteInverseL1Loss_def {Θ_u Θ_lam : Type*} {N_u N_lam N_r M : ℕ}
    (d_obs : EuclideanSpace ℝ (Fin M)) (D_mat : Matrix (Fin M) (Fin N_u) ℝ)
    (r_alg : (Fin N_u → ℝ) → (Fin N_lam → ℝ) → (Fin N_r → ℝ)) (α : ℝ)
    (u_map : Θ_u → (Fin N_u → ℝ)) (lam_map : Θ_lam → (Fin N_lam → ℝ))
    (θ_u : Θ_u) (θ_lam : Θ_lam) :
    discreteInverseL1Loss d_obs D_mat r_alg α u_map lam_map θ_u θ_lam =
      ‖misfitEuclidVec d_obs D_mat (u_map θ_u)‖ +
        α * ∑ i : Fin N_r, |r_alg (u_map θ_u) (lam_map θ_lam) i| :=
  rfl

@[simp, grind =]
theorem discreteInverseL1Loss_apply {Θ_u Θ_lam : Type*} {N_u N_lam N_r M : ℕ}
    (d_obs : EuclideanSpace ℝ (Fin M)) (D_mat : Matrix (Fin M) (Fin N_u) ℝ)
    (r_alg : (Fin N_u → ℝ) → (Fin N_lam → ℝ) → (Fin N_r → ℝ)) (α : ℝ)
    (u_map : Θ_u → (Fin N_u → ℝ)) (lam_map : Θ_lam → (Fin N_lam → ℝ))
    (θ_u : Θ_u) (θ_lam : Θ_lam) :
    discreteInverseL1Loss d_obs D_mat r_alg α u_map lam_map θ_u θ_lam =
      ‖misfitEuclidVec d_obs D_mat (u_map θ_u)‖ +
        α * ∑ i : Fin N_r, |r_alg (u_map θ_u) (lam_map θ_lam) i| :=
  rfl

/-- Nonnegativity of `discreteInverseL1Loss` for `0 ≤ α`. -/
theorem discreteInverseL1Loss_nonneg {Θ_u Θ_lam : Type*} {N_u N_lam N_r M : ℕ}
    (d_obs : EuclideanSpace ℝ (Fin M)) (D_mat : Matrix (Fin M) (Fin N_u) ℝ)
    (r_alg : (Fin N_u → ℝ) → (Fin N_lam → ℝ) → (Fin N_r → ℝ)) {α : ℝ} (hα : 0 ≤ α)
    (u_map : Θ_u → (Fin N_u → ℝ)) (lam_map : Θ_lam → (Fin N_lam → ℝ))
    (θ_u : Θ_u) (θ_lam : Θ_lam) :
    0 ≤ discreteInverseL1Loss d_obs D_mat r_alg α u_map lam_map θ_u θ_lam := by
  rw [discreteInverseL1Loss_def]
  exact add_nonneg (norm_nonneg _) (mul_nonneg hα (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Monotonicity of `discreteInverseL1Loss` in the penalty weight `α`. -/
theorem discreteInverseL1Loss_mono_alpha {Θ_u Θ_lam : Type*} {N_u N_lam N_r M : ℕ}
    (d_obs : EuclideanSpace ℝ (Fin M)) (D_mat : Matrix (Fin M) (Fin N_u) ℝ)
    (r_alg : (Fin N_u → ℝ) → (Fin N_lam → ℝ) → (Fin N_r → ℝ)) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    (u_map : Θ_u → (Fin N_u → ℝ)) (lam_map : Θ_lam → (Fin N_lam → ℝ))
    (θ_u : Θ_u) (θ_lam : Θ_lam) :
    discreteInverseL1Loss d_obs D_mat r_alg α₁ u_map lam_map θ_u θ_lam ≤
      discreteInverseL1Loss d_obs D_mat r_alg α₂ u_map lam_map θ_u θ_lam := by
  rw [discreteInverseL1Loss_def, discreteInverseL1Loss_def]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hα (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Zero-loss characterization of `discreteInverseL1Loss` for `0 < α`. -/
theorem discreteInverseL1Loss_eq_zero_iff {Θ_u Θ_lam : Type*} {N_u N_lam N_r M : ℕ}
    (d_obs : EuclideanSpace ℝ (Fin M)) (D_mat : Matrix (Fin M) (Fin N_u) ℝ)
    (r_alg : (Fin N_u → ℝ) → (Fin N_lam → ℝ) → (Fin N_r → ℝ)) {α : ℝ} (hα : 0 < α)
    (u_map : Θ_u → (Fin N_u → ℝ)) (lam_map : Θ_lam → (Fin N_lam → ℝ))
    (θ_u : Θ_u) (θ_lam : Θ_lam) :
    discreteInverseL1Loss d_obs D_mat r_alg α u_map lam_map θ_u θ_lam = 0 ↔
      WithLp.toLp 2 (D_mat *ᵥ u_map θ_u) = d_obs ∧ r_alg (u_map θ_u) (lam_map θ_lam) = 0 := by
  rw [discreteInverseL1Loss_def]
  constructor
  · intro h
    have hm_nonneg : 0 ≤ ‖misfitEuclidVec d_obs D_mat (u_map θ_u)‖ := norm_nonneg _
    have hs_nonneg : 0 ≤ ∑ i : Fin N_r, |r_alg (u_map θ_u) (lam_map θ_lam) i| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hmul_nonneg := mul_nonneg hα.le hs_nonneg
    have hm_zero : ‖misfitEuclidVec d_obs D_mat (u_map θ_u)‖ = 0 := by linarith
    have hmul_zero : α * ∑ i : Fin N_r, |r_alg (u_map θ_u) (lam_map θ_lam) i| = 0 := by linarith
    have hs_zero := (mul_eq_zero.mp hmul_zero).resolve_left hα.ne'
    refine ⟨(misfitEuclidVec_eq_zero_iff d_obs D_mat (u_map θ_u)).mp (norm_eq_zero.mp hm_zero),
      funext fun i ↦ abs_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg _).mp
          hs_zero i (Finset.mem_univ i))⟩
  · rintro ⟨hm, hr⟩
    simp [(misfitEuclidVec_eq_zero_iff d_obs D_mat (u_map θ_u)).mpr hm, hr]

/-- Exact bridge between `feinnInverseLoss` (with $\ell^1$ test-basis coordinate norm) and
`discreteInverseL1Loss` evaluated through `nodalDofMap` for state and model-parameter networks. -/
theorem discreteInverseL1Loss_nodalDofMap_eq_feinnInverseLoss
    {d N_u N_lam N_r M : ℕ} {U W_lam : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [AddCommGroup W_lam] [Module ℝ W_lam]
    (S_u : NodalLagrangeSpace d N_u U) (S_lam : NodalLagrangeSpace d N_lam W_lam)
    (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N_r) ℝ V_h)
    (R_param : W_lam → U → StrongDual ℝ V_h)
    (D_mat : Matrix (Fin M) (Fin N_u) ℝ) (d_obs : EuclideanSpace ℝ (Fin M)) (α : ℝ)
    (c_u : _root_.NeuralNetwork.ANNChain d 1) (ρ_u : ℝ → ℝ)
    (c_lam : _root_.NeuralNetwork.ANNChain d 1) (ρ_lam : ℝ → ℝ)
    (θ_u : EuclideanSpace ℝ (Fin c_u.paramCount))
    (θ_lam : EuclideanSpace ℝ (Fin c_lam.paramCount)) :
    discreteInverseL1Loss d_obs D_mat
      (fun u_dof lam_dof ↦
        dualCoordEquiv V_h b_test (R_param (S_lam.elemOfDofs lam_dof) (S_u.elemOfDofs u_dof)))
      α (nodalDofMap S_u c_u ρ_u) (nodalDofMap S_lam c_lam ρ_lam) θ_u θ_lam =
    feinnInverseLoss S_lam.interp S_u V_h R_param
      (fun w ↦ WithLp.toLp 2 (D_mat *ᵥ fun i ↦ w (S_u.node i))) d_obs
      (fun R ↦ ∑ i : Fin N_r, |dualCoordEquiv V_h b_test R i|) α
      (NeuralNetwork.ANNChain.paramRealizeScalar c_lam ρ_lam θ_lam)
      (NeuralNetwork.ANNChain.paramRealizeScalar c_u ρ_u θ_u) := by
  rw [discreteInverseL1Loss_def, feinnInverseLoss_def, misfitEuclidVec_def,
    ← interp_paramRealizeScalar_eq_elemOfDofs_nodalDofMap,
    ← interp_paramRealizeScalar_eq_elemOfDofs_nodalDofMap]
  rfl

end DiscreteAlgebraicLoss

/-! ### 4. Partial Fréchet Derivative Chain Rules (§5) -/

section FrechetChainRules

/-- Fréchet derivative of the Euclidean $\ell^2$ norm on `EuclideanSpace ℝ (Fin M)` at `e ≠ 0`:
`D(‖·‖)(e) = ‖e‖⁻¹ • innerSL ℝ e`. -/
theorem hasFDerivAt_euclidNorm {M : ℕ} {e : EuclideanSpace ℝ (Fin M)} (he : e ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin M) ↦ ‖y‖) (‖e‖⁻¹ • innerSL ℝ e) e := by
  have hpos : 0 < ‖e‖ := norm_pos_iff.mpr he
  have hsq_ne : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin M) ↦ Real.sqrt (‖y‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖e‖ ^ 2))) • (2 • innerSL ℝ e)) e :=
    (Real.hasDerivAt_sqrt hsq_ne).comp_hasFDerivAt e (hasStrictFDerivAt_norm_sq e).hasFDerivAt
  have hfun : (fun y : EuclideanSpace ℝ (Fin M) ↦ Real.sqrt (‖y‖ ^ 2)) = fun y ↦ ‖y‖ :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
  have hclm : ((1 / (2 * Real.sqrt (‖e‖ ^ 2))) • (2 • innerSL ℝ e)) = ‖e‖⁻¹ • innerSL ℝ e := by
    rw [Real.sqrt_sq hpos.le]
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  rwa [hfun, hclm] at hcomp

private lemma hasDerivAt_abs_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt abs (Real.sign x) x := by
  rcases hx.lt_or_gt with hneg | hpos
  · rw [Real.sign_of_neg hneg]
    refine (hasDerivAt_id x).neg.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with y hy using abs_of_neg hy
  · rw [Real.sign_of_pos hpos]
    refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpos] with y hy using abs_of_pos hy

/-- Continuous linear functional `v ↦ ∑ i : Fin N, Real.sign (r i) * v i` representing the exact
Fréchet derivative of the $\ell^1$ norm on `Fin N → ℝ` away from zero crossings. -/
def l1SubgradCLM {N : ℕ} (r : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin N, Real.sign (r i) • ContinuousLinearMap.proj (R := ℝ) i

theorem l1SubgradCLM_def {N : ℕ} (r : Fin N → ℝ) :
    l1SubgradCLM r = ∑ i : Fin N, Real.sign (r i) • ContinuousLinearMap.proj (R := ℝ) i :=
  rfl

@[simp, grind =]
theorem l1SubgradCLM_apply {N : ℕ} (r v : Fin N → ℝ) :
    l1SubgradCLM r v = ∑ i : Fin N, Real.sign (r i) * v i := by
  simp [l1SubgradCLM_def]

/-- Fréchet derivative of the $\ell^1$ norm `y ↦ ∑ i : Fin N, |y i|` on `Fin N → ℝ` at any
residual vector `r` with `∀ i, r i ≠ 0`. -/
theorem hasFDerivAt_l1Norm_of_forall_ne_zero {N : ℕ} {r : Fin N → ℝ} (hr : ∀ i, r i ≠ 0) :
    HasFDerivAt (fun y : Fin N → ℝ ↦ ∑ i : Fin N, |y i|) (l1SubgradCLM r) r := by
  rw [l1SubgradCLM_def]
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
    (hasDerivAt_abs_of_ne_zero (hr i)).comp_hasFDerivAt r
      (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt
  have hfn : (∑ i ∈ (Finset.univ : Finset (Fin N)),
      abs ∘ ⇑(ContinuousLinearMap.proj (R := ℝ) i)) = fun y : Fin N → ℝ ↦ ∑ i : Fin N, |y i| := by
    ext y
    simp
  rwa [hfn] at hsum

/-- Continuous linear map `(Fin N → ℝ) →L[ℝ] (Fin M → ℝ)` induced by `v ↦ A *ᵥ v`. -/
def matMulVecCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
  A.mulVecLin.toContinuousLinearMap

theorem matMulVecCLM_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matMulVecCLM A = A.mulVecLin.toContinuousLinearMap :=
  rfl

@[simp, grind =]
theorem matMulVecCLM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    matMulVecCLM A v = A *ᵥ v :=
  rfl

/-- Fréchet derivative of `v ↦ A *ᵥ v` at any `v : Fin n → ℝ` is `matMulVecCLM A`. -/
theorem hasFDerivAt_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    HasFDerivAt (A *ᵥ ·) (matMulVecCLM A) v :=
  (matMulVecCLM A).hasFDerivAt

/-- Continuous linear map `(Fin N_u → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin M)` induced by multiplying by
`D_mat : Matrix (Fin M) (Fin N_u) ℝ` and embedding into `EuclideanSpace ℝ (Fin M)`. -/
def euclidMulVecCLM {M N_u : ℕ} (D_mat : Matrix (Fin M) (Fin N_u) ℝ) :
    (Fin N_u → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
  (EuclideanSpace.equiv (Fin M) ℝ).symm.toContinuousLinearMap.comp (matMulVecCLM D_mat)

theorem euclidMulVecCLM_def {M N_u : ℕ} (D_mat : Matrix (Fin M) (Fin N_u) ℝ) :
    euclidMulVecCLM D_mat =
      (EuclideanSpace.equiv (Fin M) ℝ).symm.toContinuousLinearMap.comp (matMulVecCLM D_mat) :=
  rfl

@[simp, grind =]
theorem euclidMulVecCLM_apply {M N_u : ℕ} (D_mat : Matrix (Fin M) (Fin N_u) ℝ)
    (u_dof : Fin N_u → ℝ) :
    euclidMulVecCLM D_mat u_dof = WithLp.toLp 2 (D_mat *ᵥ u_dof) :=
  rfl

@[simp, grind =]
theorem ofLp_euclidMulVecCLM {M N_u : ℕ} (D_mat : Matrix (Fin M) (Fin N_u) ℝ)
    (u_dof : Fin N_u → ℝ) :
    (euclidMulVecCLM D_mat u_dof).ofLp = D_mat *ᵥ u_dof :=
  rfl

/-- Exact Fréchet derivative `∂e/∂u_h = -D_mat` of `misfitEuclidVec d_obs D_mat`. -/
theorem hasFDerivAt_misfitEuclidVec {M N_u : ℕ} (d_obs : EuclideanSpace ℝ (Fin M))
    (D_mat : Matrix (Fin M) (Fin N_u) ℝ) (u_dof : Fin N_u → ℝ) :
    HasFDerivAt (misfitEuclidVec d_obs D_mat) (-euclidMulVecCLM D_mat) u_dof := by
  have hsub := (hasFDerivAt_const d_obs u_dof).fun_sub (euclidMulVecCLM D_mat).hasFDerivAt
  rw [zero_sub] at hsub
  exact hsub

/-- General partial Fréchet derivative chain rule with respect to the state network parameters
`θ_u`: `∂L/∂θ_u = ((∂L_r/∂r_h)(∂r_h/∂u_h) + (∂L_e/∂e)(∂e/∂u_h))(∂u_h/∂θ_u)`. -/
theorem hasFDerivAt_discreteInverseLoss_thetaU
    {Θ_u U_dof Λ_dof E_obs R_space : Type*}
    [NormedAddCommGroup Θ_u] [NormedSpace ℝ Θ_u] [NormedAddCommGroup U_dof] [NormedSpace ℝ U_dof]
    [NormedAddCommGroup E_obs] [NormedSpace ℝ E_obs]
    [NormedAddCommGroup R_space] [NormedSpace ℝ R_space]
    {L_e : E_obs → ℝ} {L_r : R_space → ℝ}
    {e_map : U_dof → E_obs} {r_alg : U_dof → Λ_dof → R_space}
    {u_map : Θ_u → U_dof} (lam_dof : Λ_dof) {θ_u : Θ_u}
    {du : Θ_u →L[ℝ] U_dof} {de : U_dof →L[ℝ] E_obs} {dr_u : U_dof →L[ℝ] R_space}
    {dLe : E_obs →L[ℝ] ℝ} {dLr : R_space →L[ℝ] ℝ}
    (hu : HasFDerivAt u_map du θ_u) (he : HasFDerivAt e_map de (u_map θ_u))
    (hr : HasFDerivAt (fun u ↦ r_alg u lam_dof) dr_u (u_map θ_u))
    (hLe : HasFDerivAt L_e dLe (e_map (u_map θ_u)))
    (hLr : HasFDerivAt L_r dLr (r_alg (u_map θ_u) lam_dof)) :
    HasFDerivAt (fun θ_u' ↦ L_e (e_map (u_map θ_u')) + L_r (r_alg (u_map θ_u') lam_dof))
      ((dLr.comp dr_u + dLe.comp de).comp du) θ_u := by
  have h1 := (hLe.comp (u_map θ_u) he).comp θ_u hu
  have h2 := (hLr.comp (u_map θ_u) hr).comp θ_u hu
  have hsum := h1.fun_add h2
  have hclm : (dLe.comp de).comp du + (dLr.comp dr_u).comp du =
      (dLr.comp dr_u + dLe.comp de).comp du := by rw [add_comm, ContinuousLinearMap.add_comp]
  rwa [hclm] at hsum

/-- General partial Fréchet derivative chain rule with respect to the model-parameter network
parameters `θ_lam`: `∂L/∂θ_lam = (∂L_r/∂r_h)(∂r_h/∂lam_h)(∂lam_h/∂θ_lam)`. -/
theorem hasFDerivAt_discreteInverseLoss_thetaLambda
    {Θ_lam U_dof Λ_dof E_obs R_space : Type*}
    [NormedAddCommGroup Θ_lam] [NormedSpace ℝ Θ_lam]
    [NormedAddCommGroup Λ_dof] [NormedSpace ℝ Λ_dof]
    [NormedAddCommGroup R_space] [NormedSpace ℝ R_space]
    (L_e : E_obs → ℝ) {L_r : R_space → ℝ}
    (e_map : U_dof → E_obs) {r_alg : U_dof → Λ_dof → R_space}
    (u_dof : U_dof) {lam_map : Θ_lam → Λ_dof} {θ_lam : Θ_lam}
    {dlam : Θ_lam →L[ℝ] Λ_dof} {dr_lam : Λ_dof →L[ℝ] R_space} {dLr : R_space →L[ℝ] ℝ}
    (hlam : HasFDerivAt lam_map dlam θ_lam)
    (hr : HasFDerivAt (r_alg u_dof) dr_lam (lam_map θ_lam))
    (hLr : HasFDerivAt L_r dLr (r_alg u_dof (lam_map θ_lam))) :
    HasFDerivAt (fun θ_lam' ↦ L_e (e_map u_dof) + L_r (r_alg u_dof (lam_map θ_lam')))
      ((dLr.comp dr_lam).comp dlam) θ_lam := by
  have h := (hasFDerivAt_const (L_e (e_map u_dof)) θ_lam).fun_add
    ((hLr.comp (lam_map θ_lam) hr).comp θ_lam hlam)
  rw [zero_add] at h
  exact h

/-- Concrete partial Fréchet derivative of `discreteInverseL1Loss` with respect to `θ_u` at a
nonvanishing misfit vector and away from residual zero crossings. -/
theorem hasFDerivAt_discreteInverseL1Loss_thetaU
    {Θ_u Θ_lam : Type*} [NormedAddCommGroup Θ_u] [NormedSpace ℝ Θ_u] {N_u N_lam N_r M : ℕ}
    (d_obs : EuclideanSpace ℝ (Fin M)) (D_mat : Matrix (Fin M) (Fin N_u) ℝ)
    (r_alg : (Fin N_u → ℝ) → (Fin N_lam → ℝ) → (Fin N_r → ℝ)) (α : ℝ)
    {u_map : Θ_u → (Fin N_u → ℝ)} (lam_map : Θ_lam → (Fin N_lam → ℝ))
    {θ_u : Θ_u} (θ_lam : Θ_lam)
    {du : Θ_u →L[ℝ] (Fin N_u → ℝ)} {dr_u : (Fin N_u → ℝ) →L[ℝ] (Fin N_r → ℝ)}
    (hu : HasFDerivAt u_map du θ_u)
    (hr_u : HasFDerivAt (fun u ↦ r_alg u (lam_map θ_lam)) dr_u (u_map θ_u))
    (he_nz : misfitEuclidVec d_obs D_mat (u_map θ_u) ≠ 0)
    (hr_nz : ∀ i : Fin N_r, r_alg (u_map θ_u) (lam_map θ_lam) i ≠ 0) :
    HasFDerivAt
      (fun θ_u' ↦ discreteInverseL1Loss d_obs D_mat r_alg α u_map lam_map θ_u' θ_lam)
      (((α • l1SubgradCLM (r_alg (u_map θ_u) (lam_map θ_lam))).comp dr_u -
        (‖misfitEuclidVec d_obs D_mat (u_map θ_u)‖⁻¹ •
          innerSL ℝ (misfitEuclidVec d_obs D_mat (u_map θ_u))).comp
          (euclidMulVecCLM D_mat)).comp du) θ_u := by
  have hLr := (hasFDerivAt_l1Norm_of_forall_ne_zero hr_nz).const_mul α
  have hgen := hasFDerivAt_discreteInverseLoss_thetaU (lam_map θ_lam) hu
    (hasFDerivAt_misfitEuclidVec d_obs D_mat (u_map θ_u)) hr_u (hasFDerivAt_euclidNorm he_nz) hLr
  rw [ContinuousLinearMap.comp_neg, ← sub_eq_add_neg] at hgen
  exact hgen

/-- Concrete partial Fréchet derivative of `discreteInverseL1Loss` with respect to `θ_lam` away
from residual zero crossings. -/
theorem hasFDerivAt_discreteInverseL1Loss_thetaLambda
    {Θ_u Θ_lam : Type*} [NormedAddCommGroup Θ_lam] [NormedSpace ℝ Θ_lam] {N_u N_lam N_r M : ℕ}
    (d_obs : EuclideanSpace ℝ (Fin M)) (D_mat : Matrix (Fin M) (Fin N_u) ℝ)
    (r_alg : (Fin N_u → ℝ) → (Fin N_lam → ℝ) → (Fin N_r → ℝ)) (α : ℝ)
    (u_map : Θ_u → (Fin N_u → ℝ)) {lam_map : Θ_lam → (Fin N_lam → ℝ)}
    (θ_u : Θ_u) {θ_lam : Θ_lam}
    {dlam : Θ_lam →L[ℝ] (Fin N_lam → ℝ)} {dr_lam : (Fin N_lam → ℝ) →L[ℝ] (Fin N_r → ℝ)}
    (hlam : HasFDerivAt lam_map dlam θ_lam)
    (hr_lam : HasFDerivAt (r_alg (u_map θ_u)) dr_lam (lam_map θ_lam))
    (hr_nz : ∀ i : Fin N_r, r_alg (u_map θ_u) (lam_map θ_lam) i ≠ 0) :
    HasFDerivAt
      (fun θ_lam' ↦ discreteInverseL1Loss d_obs D_mat r_alg α u_map lam_map θ_u θ_lam')
      (((α • l1SubgradCLM (r_alg (u_map θ_u) (lam_map θ_lam))).comp dr_lam).comp dlam) θ_lam := by
  have hLr := (hasFDerivAt_l1Norm_of_forall_ne_zero hr_nz).const_mul α
  exact hasFDerivAt_discreteInverseLoss_thetaLambda
    (fun e : EuclideanSpace ℝ (Fin M) ↦ ‖e‖) (misfitEuclidVec d_obs D_mat)
    (u_map θ_u) hlam hr_lam hLr

end FrechetChainRules

/-! ### 5. Matrix-Free Cell-Wise Vector-Jacobian Product (VJP) Assembly (§5) -/

section CellWiseVJP

/-- Vector-Jacobian product (VJP) `Jᵀ g : Fin n → ℝ` of a continuous linear map
`J : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)` against a cotangent vector `g : Fin m → ℝ`, defined
coordinatewise without forming a dense matrix by `(vjpVec J g)_j = g ⬝ᵥ J (Pi.single j 1)`. -/
def vjpVec {m n : ℕ} (J : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) (g : Fin m → ℝ) : Fin n → ℝ :=
  fun j ↦ g ⬝ᵥ J (Pi.single j 1)

theorem vjpVec_def {m n : ℕ} (J : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) (g : Fin m → ℝ) :
    vjpVec J g = fun j ↦ g ⬝ᵥ J (Pi.single j 1) :=
  rfl

@[simp, grind =]
theorem vjpVec_apply {m n : ℕ} (J : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) (g : Fin m → ℝ) (j : Fin n) :
    vjpVec J g j = g ⬝ᵥ J (Pi.single j 1) :=
  rfl

/-- Fundamental adjointness identity `vjpVec J g ⬝ᵥ v = g ⬝ᵥ J v`. -/
theorem dotProduct_vjpVec {m n : ℕ} (J : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ))
    (g : Fin m → ℝ) (v : Fin n → ℝ) :
    vjpVec J g ⬝ᵥ v = g ⬝ᵥ J v := by
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp only [dotProduct, vjpVec_apply, Finset.mul_sum, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Uniqueness characterization: `w = vjpVec J g` iff `w ⬝ᵥ v = g ⬝ᵥ J v` for all `v`. -/
theorem eq_vjpVec_iff_forall_dotProduct {m n : ℕ} (J : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ))
    (g : Fin m → ℝ) (w : Fin n → ℝ) :
    w = vjpVec J g ↔ ∀ v : Fin n → ℝ, w ⬝ᵥ v = g ⬝ᵥ J v := by
  refine ⟨fun h v ↦ h ▸ dotProduct_vjpVec J g v, fun h ↦ funext fun j ↦ ?_⟩
  simpa [vjpVec_apply] using h (Pi.single j 1)

/-- The VJP of `matMulVecCLM A` equals multiplication by `Aᵀ`. -/
@[simp, grind =]
theorem vjpVec_matMulVecCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ) :
    vjpVec (matMulVecCLM A) g = Aᵀ *ᵥ g := by
  symm
  rw [eq_vjpVec_iff_forall_dotProduct]
  intro v
  rw [matMulVecCLM_apply, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]

/-- Reverse-mode chain rule for `vjpVec`: `vjpVec (J₁.comp J₂) g = vjpVec J₂ (vjpVec J₁ g)`. -/
@[simp, grind =]
theorem vjpVec_comp {m k n : ℕ} (J₁ : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ))
    (J₂ : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ)) (g : Fin m → ℝ) :
    vjpVec (J₁.comp J₂) g = vjpVec J₂ (vjpVec J₁ g) := by
  symm
  rw [eq_vjpVec_iff_forall_dotProduct]
  intro v
  rw [dotProduct_vjpVec, dotProduct_vjpVec, ContinuousLinearMap.comp_apply]

@[simp, grind =]
theorem vjpVec_zero {m n : ℕ} (g : Fin m → ℝ) :
    vjpVec (0 : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) g = 0 :=
  funext fun j ↦ by simp [vjpVec_apply]

theorem vjpVec_add {m n : ℕ} (J₁ J₂ : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) (g : Fin m → ℝ) :
    vjpVec (J₁ + J₂) g = vjpVec J₁ g + vjpVec J₂ g :=
  funext fun j ↦ by simp [vjpVec_apply, dotProduct_add]

theorem vjpVec_neg {m n : ℕ} (J : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) (g : Fin m → ℝ) :
    vjpVec (-J) g = -vjpVec J g :=
  funext fun j ↦ by simp [vjpVec_apply]

theorem vjpVec_sum {ι : Type*} {m n : ℕ} (s : Finset ι)
    (J : ι → (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) (g : Fin m → ℝ) :
    vjpVec (∑ c ∈ s, J c) g = ∑ c ∈ s, vjpVec (J c) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, vjpVec_add, ih, Finset.sum_insert ha]

/-- Cell-assembled global finite element residual vector
`r_h(u_h, lam_h) = ∑ c : Fin E, (R_test c)ᵀ *ᵥ r_cell c (R_u c *ᵥ u_h) (R_lam c *ᵥ lam_h)`. -/
def assembledResidual {E N_u N_lam N_r d_u d_lam d_r : ℕ}
    (R_test : Fin E → Matrix (Fin d_r) (Fin N_r) ℝ)
    (R_u : Fin E → Matrix (Fin d_u) (Fin N_u) ℝ)
    (R_lam : Fin E → Matrix (Fin d_lam) (Fin N_lam) ℝ)
    (r_cell : Fin E → (Fin d_u → ℝ) → (Fin d_lam → ℝ) → (Fin d_r → ℝ))
    (u_dof : Fin N_u → ℝ) (lam_dof : Fin N_lam → ℝ) : Fin N_r → ℝ :=
  ∑ c : Fin E, (R_test c)ᵀ *ᵥ r_cell c (R_u c *ᵥ u_dof) (R_lam c *ᵥ lam_dof)

theorem assembledResidual_def {E N_u N_lam N_r d_u d_lam d_r : ℕ}
    (R_test : Fin E → Matrix (Fin d_r) (Fin N_r) ℝ)
    (R_u : Fin E → Matrix (Fin d_u) (Fin N_u) ℝ)
    (R_lam : Fin E → Matrix (Fin d_lam) (Fin N_lam) ℝ)
    (r_cell : Fin E → (Fin d_u → ℝ) → (Fin d_lam → ℝ) → (Fin d_r → ℝ))
    (u_dof : Fin N_u → ℝ) (lam_dof : Fin N_lam → ℝ) :
    assembledResidual R_test R_u R_lam r_cell u_dof lam_dof =
      ∑ c : Fin E, (R_test c)ᵀ *ᵥ r_cell c (R_u c *ᵥ u_dof) (R_lam c *ᵥ lam_dof) :=
  rfl

@[simp, grind =]
theorem assembledResidual_apply {E N_u N_lam N_r d_u d_lam d_r : ℕ}
    (R_test : Fin E → Matrix (Fin d_r) (Fin N_r) ℝ)
    (R_u : Fin E → Matrix (Fin d_u) (Fin N_u) ℝ)
    (R_lam : Fin E → Matrix (Fin d_lam) (Fin N_lam) ℝ)
    (r_cell : Fin E → (Fin d_u → ℝ) → (Fin d_lam → ℝ) → (Fin d_r → ℝ))
    (u_dof : Fin N_u → ℝ) (lam_dof : Fin N_lam → ℝ) (i : Fin N_r) :
    assembledResidual R_test R_u R_lam r_cell u_dof lam_dof i =
      ∑ c : Fin E, ((R_test c)ᵀ *ᵥ r_cell c (R_u c *ᵥ u_dof) (R_lam c *ᵥ lam_dof)) i := by
  simp [assembledResidual_def, Finset.sum_apply]

/-- Partial Fréchet derivative of `assembledResidual` with respect to global parameter DoFs
`lam_dof` as the sum over cells of restricted-and-prolonged cell Jacobians `dr_lam c`. -/
theorem hasFDerivAt_assembledResidual_lambda {E N_u N_lam N_r d_u d_lam d_r : ℕ}
    (R_test : Fin E → Matrix (Fin d_r) (Fin N_r) ℝ)
    (R_u : Fin E → Matrix (Fin d_u) (Fin N_u) ℝ)
    (R_lam : Fin E → Matrix (Fin d_lam) (Fin N_lam) ℝ)
    (r_cell : Fin E → (Fin d_u → ℝ) → (Fin d_lam → ℝ) → (Fin d_r → ℝ))
    (u_dof : Fin N_u → ℝ) (lam_dof : Fin N_lam → ℝ)
    {dr_lam : Fin E → (Fin d_lam → ℝ) →L[ℝ] (Fin d_r → ℝ)}
    (hr_lam : ∀ c : Fin E, HasFDerivAt (r_cell c (R_u c *ᵥ u_dof)) (dr_lam c)
      (R_lam c *ᵥ lam_dof)) :
    HasFDerivAt (assembledResidual R_test R_u R_lam r_cell u_dof)
      (∑ c : Fin E, (matMulVecCLM (R_test c)ᵀ).comp ((dr_lam c).comp (matMulVecCLM (R_lam c))))
      lam_dof := by
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun c _ ↦
    (hasFDerivAt_mulVec (R_test c)ᵀ _).comp lam_dof
      ((hr_lam c).comp lam_dof (hasFDerivAt_mulVec (R_lam c) lam_dof))
  have hfn : (∑ c ∈ (Finset.univ : Finset (Fin E)),
      ((R_test c)ᵀ *ᵥ ·) ∘ (r_cell c (R_u c *ᵥ u_dof) ∘ (R_lam c *ᵥ ·))) =
      assembledResidual R_test R_u R_lam r_cell u_dof := by
    ext lam' i
    simp
  rwa [hfn] at hsum

/-- Partial Fréchet derivative of `assembledResidual` with respect to global state DoFs `u_dof`. -/
theorem hasFDerivAt_assembledResidual_u {E N_u N_lam N_r d_u d_lam d_r : ℕ}
    (R_test : Fin E → Matrix (Fin d_r) (Fin N_r) ℝ)
    (R_u : Fin E → Matrix (Fin d_u) (Fin N_u) ℝ)
    (R_lam : Fin E → Matrix (Fin d_lam) (Fin N_lam) ℝ)
    (r_cell : Fin E → (Fin d_u → ℝ) → (Fin d_lam → ℝ) → (Fin d_r → ℝ))
    (u_dof : Fin N_u → ℝ) (lam_dof : Fin N_lam → ℝ)
    {dr_u : Fin E → (Fin d_u → ℝ) →L[ℝ] (Fin d_r → ℝ)}
    (hr_u : ∀ c : Fin E,
      HasFDerivAt (fun u_loc ↦ r_cell c u_loc (R_lam c *ᵥ lam_dof)) (dr_u c) (R_u c *ᵥ u_dof)) :
    HasFDerivAt (fun u' ↦ assembledResidual R_test R_u R_lam r_cell u' lam_dof)
      (∑ c : Fin E, (matMulVecCLM (R_test c)ᵀ).comp ((dr_u c).comp (matMulVecCLM (R_u c))))
      u_dof := by
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun c _ ↦
    (hasFDerivAt_mulVec (R_test c)ᵀ _).comp u_dof
      ((hr_u c).comp u_dof (hasFDerivAt_mulVec (R_u c) u_dof))
  have hfn : (∑ c ∈ (Finset.univ : Finset (Fin E)),
      ((R_test c)ᵀ *ᵥ ·) ∘ ((fun u_loc ↦ r_cell c u_loc (R_lam c *ᵥ lam_dof)) ∘ (R_u c *ᵥ ·))) =
      fun u' ↦ assembledResidual R_test R_u R_lam r_cell u' lam_dof := by
    ext u' i
    simp
  rwa [hfn] at hsum

/-- Matrix-free cell-wise VJP identity for `∂r_h/∂lam_h`: the global VJP of `assembledResidual`
with respect to `lam_dof` against any global residual cotangent `g : Fin N_r → ℝ` equals the
cell-assembled sum of local cell VJPs against `R_test c *ᵥ g`. -/
theorem vjp_assembledResidual_lambda_eq_sum_cells {E N_u N_lam N_r d_u d_lam d_r : ℕ}
    (R_test : Fin E → Matrix (Fin d_r) (Fin N_r) ℝ)
    (R_u : Fin E → Matrix (Fin d_u) (Fin N_u) ℝ)
    (R_lam : Fin E → Matrix (Fin d_lam) (Fin N_lam) ℝ)
    (r_cell : Fin E → (Fin d_u → ℝ) → (Fin d_lam → ℝ) → (Fin d_r → ℝ))
    (u_dof : Fin N_u → ℝ) (lam_dof : Fin N_lam → ℝ)
    {dr_lam : Fin E → (Fin d_lam → ℝ) →L[ℝ] (Fin d_r → ℝ)}
    (hr_lam : ∀ c : Fin E, HasFDerivAt (r_cell c (R_u c *ᵥ u_dof)) (dr_lam c)
      (R_lam c *ᵥ lam_dof))
    (g : Fin N_r → ℝ) :
    vjpVec (fderiv ℝ (assembledResidual R_test R_u R_lam r_cell u_dof) lam_dof) g =
      ∑ c : Fin E, (R_lam c)ᵀ *ᵥ vjpVec (dr_lam c) (R_test c *ᵥ g) := by
  rw [(hasFDerivAt_assembledResidual_lambda R_test R_u R_lam r_cell u_dof lam_dof hr_lam).fderiv,
    vjpVec_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [vjpVec_comp, vjpVec_comp, vjpVec_matMulVecCLM, vjpVec_matMulVecCLM,
    Matrix.transpose_transpose]

/-- Matrix-free cell-wise VJP identity for `∂r_h/∂u_h`: the global VJP of `assembledResidual` with
respect to `u_dof` against any global residual cotangent `g : Fin N_r → ℝ` equals the
cell-assembled sum of local state VJPs against `R_test c *ᵥ g`. -/
theorem vjp_assembledResidual_u_eq_sum_cells {E N_u N_lam N_r d_u d_lam d_r : ℕ}
    (R_test : Fin E → Matrix (Fin d_r) (Fin N_r) ℝ)
    (R_u : Fin E → Matrix (Fin d_u) (Fin N_u) ℝ)
    (R_lam : Fin E → Matrix (Fin d_lam) (Fin N_lam) ℝ)
    (r_cell : Fin E → (Fin d_u → ℝ) → (Fin d_lam → ℝ) → (Fin d_r → ℝ))
    (u_dof : Fin N_u → ℝ) (lam_dof : Fin N_lam → ℝ)
    {dr_u : Fin E → (Fin d_u → ℝ) →L[ℝ] (Fin d_r → ℝ)}
    (hr_u : ∀ c : Fin E,
      HasFDerivAt (fun u_loc ↦ r_cell c u_loc (R_lam c *ᵥ lam_dof)) (dr_u c) (R_u c *ᵥ u_dof))
    (g : Fin N_r → ℝ) :
    vjpVec (fderiv ℝ (fun u' ↦ assembledResidual R_test R_u R_lam r_cell u' lam_dof) u_dof) g =
      ∑ c : Fin E, (R_u c)ᵀ *ᵥ vjpVec (dr_u c) (R_test c *ᵥ g) := by
  rw [(hasFDerivAt_assembledResidual_u R_test R_u R_lam r_cell u_dof lam_dof hr_u).fderiv,
    vjpVec_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [vjpVec_comp, vjpVec_comp, vjpVec_matMulVecCLM, vjpVec_matMulVecCLM,
    Matrix.transpose_transpose]

/-- Cell-assembled observation misfit vector
`e(u_h) = d_obs - ∑ c : Fin E, (P_obs c)ᵀ *ᵥ (D_cell c *ᵥ (R_u c *ᵥ u_h))` allowing cell-dependent
observation counts `m_obs c`. -/
def assembledMisfitCoord {E N_u M d_u : ℕ} {m_obs : Fin E → ℕ} (d_obs : Fin M → ℝ)
    (P_obs : ∀ c : Fin E, Matrix (Fin (m_obs c)) (Fin M) ℝ)
    (D_cell : ∀ c : Fin E, Matrix (Fin (m_obs c)) (Fin d_u) ℝ)
    (R_u : Fin E → Matrix (Fin d_u) (Fin N_u) ℝ) (u_dof : Fin N_u → ℝ) : Fin M → ℝ :=
  d_obs - ∑ c : Fin E, (P_obs c)ᵀ *ᵥ (D_cell c *ᵥ (R_u c *ᵥ u_dof))

theorem assembledMisfitCoord_def {E N_u M d_u : ℕ} {m_obs : Fin E → ℕ} (d_obs : Fin M → ℝ)
    (P_obs : ∀ c : Fin E, Matrix (Fin (m_obs c)) (Fin M) ℝ)
    (D_cell : ∀ c : Fin E, Matrix (Fin (m_obs c)) (Fin d_u) ℝ)
    (R_u : Fin E → Matrix (Fin d_u) (Fin N_u) ℝ) (u_dof : Fin N_u → ℝ) :
    assembledMisfitCoord d_obs P_obs D_cell R_u u_dof =
      d_obs - ∑ c : Fin E, (P_obs c)ᵀ *ᵥ (D_cell c *ᵥ (R_u c *ᵥ u_dof)) :=
  rfl

@[simp, grind =]
theorem assembledMisfitCoord_apply {E N_u M d_u : ℕ} {m_obs : Fin E → ℕ} (d_obs : Fin M → ℝ)
    (P_obs : ∀ c : Fin E, Matrix (Fin (m_obs c)) (Fin M) ℝ)
    (D_cell : ∀ c : Fin E, Matrix (Fin (m_obs c)) (Fin d_u) ℝ)
    (R_u : Fin E → Matrix (Fin d_u) (Fin N_u) ℝ) (u_dof : Fin N_u → ℝ) (i : Fin M) :
    assembledMisfitCoord d_obs P_obs D_cell R_u u_dof i =
      d_obs i - ∑ c : Fin E, ((P_obs c)ᵀ *ᵥ (D_cell c *ᵥ (R_u c *ᵥ u_dof))) i := by
  simp [assembledMisfitCoord_def, Finset.sum_apply]

/-- When `D_mat = ∑ c : Fin E, (P_obs c)ᵀ * D_cell c * R_u c`, `misfitEuclidVec` coincides
coordinatewise with `assembledMisfitCoord`. -/
theorem ofLp_misfitEuclidVec_eq_assembledMisfitCoord {E N_u M d_u : ℕ} {m_obs : Fin E → ℕ}
    (d_obs : EuclideanSpace ℝ (Fin M))
    (P_obs : ∀ c : Fin E, Matrix (Fin (m_obs c)) (Fin M) ℝ)
    (D_cell : ∀ c : Fin E, Matrix (Fin (m_obs c)) (Fin d_u) ℝ)
    (R_u : Fin E → Matrix (Fin d_u) (Fin N_u) ℝ) (u_dof : Fin N_u → ℝ) :
    (misfitEuclidVec d_obs (∑ c : Fin E, (P_obs c)ᵀ * D_cell c * R_u c) u_dof).ofLp =
      assembledMisfitCoord d_obs.ofLp P_obs D_cell R_u u_dof := by
  ext i
  rw [ofLp_misfitEuclidVec, Pi.sub_apply, assembledMisfitCoord_apply, Matrix.sum_mulVec]
  simp only [Finset.sum_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Exact Fréchet derivative of `assembledMisfitCoord` with respect to `u_dof`. -/
theorem hasFDerivAt_assembledMisfitCoord {E N_u M d_u : ℕ} {m_obs : Fin E → ℕ} (d_obs : Fin M → ℝ)
    (P_obs : ∀ c : Fin E, Matrix (Fin (m_obs c)) (Fin M) ℝ)
    (D_cell : ∀ c : Fin E, Matrix (Fin (m_obs c)) (Fin d_u) ℝ)
    (R_u : Fin E → Matrix (Fin d_u) (Fin N_u) ℝ) (u_dof : Fin N_u → ℝ) :
    HasFDerivAt (assembledMisfitCoord d_obs P_obs D_cell R_u)
      (-∑ c : Fin E,
        (matMulVecCLM (P_obs c)ᵀ).comp ((matMulVecCLM (D_cell c)).comp (matMulVecCLM (R_u c))))
      u_dof := by
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun c _ ↦
    (hasFDerivAt_mulVec (P_obs c)ᵀ _).comp u_dof
      ((hasFDerivAt_mulVec (D_cell c) _).comp u_dof (hasFDerivAt_mulVec (R_u c) u_dof))
  have hsub := (hasFDerivAt_const d_obs u_dof).sub hsum
  have hfn : ((fun _ : Fin N_u → ℝ ↦ d_obs) -
      ∑ c ∈ (Finset.univ : Finset (Fin E)), ((P_obs c)ᵀ *ᵥ ·) ∘ ((D_cell c *ᵥ ·) ∘ (R_u c *ᵥ ·))) =
      assembledMisfitCoord d_obs P_obs D_cell R_u := by
    ext u' i
    simp
  rw [zero_sub] at hsub
  rwa [hfn] at hsub

/-- Active-cell matrix-free VJP assembly for `(∂e/∂u_h)ᵀ g_e`: for any `activeCells` outside which
`D_cell c = 0`, the global misfit VJP sums strictly over `activeCells`. -/
theorem vjp_assembledMisfit_eq_sum_activeCells {E N_u M d_u : ℕ} {m_obs : Fin E → ℕ}
    (d_obs : Fin M → ℝ)
    (P_obs : ∀ c : Fin E, Matrix (Fin (m_obs c)) (Fin M) ℝ)
    (D_cell : ∀ c : Fin E, Matrix (Fin (m_obs c)) (Fin d_u) ℝ)
    (R_u : Fin E → Matrix (Fin d_u) (Fin N_u) ℝ)
    (activeCells : Finset (Fin E)) (hinactive : ∀ c : Fin E, c ∉ activeCells → D_cell c = 0)
    (u_dof : Fin N_u → ℝ) (g_e : Fin M → ℝ) :
    vjpVec (fderiv ℝ (assembledMisfitCoord d_obs P_obs D_cell R_u) u_dof) g_e =
      -∑ c ∈ activeCells, (R_u c)ᵀ *ᵥ ((D_cell c)ᵀ *ᵥ (P_obs c *ᵥ g_e)) := by
  rw [(hasFDerivAt_assembledMisfitCoord d_obs P_obs D_cell R_u u_dof).fderiv,
    vjpVec_neg, vjpVec_sum]
  congr 1
  have hterm : ∀ c : Fin E,
      vjpVec ((matMulVecCLM (P_obs c)ᵀ).comp
        ((matMulVecCLM (D_cell c)).comp (matMulVecCLM (R_u c)))) g_e =
      (R_u c)ᵀ *ᵥ ((D_cell c)ᵀ *ᵥ (P_obs c *ᵥ g_e)) := fun c ↦ by
    rw [vjpVec_comp, vjpVec_comp, vjpVec_matMulVecCLM, vjpVec_matMulVecCLM,
      vjpVec_matMulVecCLM, Matrix.transpose_transpose]
  simp_rw [hterm]
  symm
  refine Finset.sum_subset (Finset.subset_univ activeCells) fun c _ hc ↦ ?_
  rw [hinactive c hc, Matrix.transpose_zero, Matrix.zero_mulVec, Matrix.mulVec_zero]

end CellWiseVJP

/-! ### 6. Planar `P₁` Intended-Domain Non-Vacuity Witness -/

section PlanarP1InverseWitness

/-- Concrete planar `P₁` (`d = 2`, `N = 3`) witness verifying joint consistency of quadrature-node
parameter interpolation equivalence on `planarP1LagrangeSpace` and exact finite-threshold $\ell^1$
penalization on a nontrivial `3`-DoF linear system. -/
theorem planarP1LagrangeSpace_quadrature_and_exact_l1_witness :
    (∀ (ω : Fin 3 → ℝ) (F : Fin 3 → ℝ → ℝ) (Λ_N : EuclideanSpace ℝ (Fin 2) → ℝ),
      ∑ g : Fin 3, ω g * F g (planarP1LagrangeSpace.interpCont Λ_N (planarP1LagrangeSpace.node g)) =
        ∑ g : Fin 3, ω g * F g (Λ_N (planarP1LagrangeSpace.node g))) ∧
    (∀ α : ℝ, 1 < α → ∀ θ_opt ∈ (Set.univ : Set (Fin 3 → ℝ)),
      IsMinOn (fun θ : Fin 3 → ℝ ↦ (∑ i : Fin 3, θ i) + α * ∑ i : Fin 3, |θ i - 1|)
        Set.univ θ_opt →
      θ_opt = fun _ ↦ 1) := by
  refine ⟨fun ω F Λ_N ↦ quadratureSum_interpCont_eq planarP1LagrangeSpace ω F Λ_N, ?_⟩
  have hexact := exact_l1_penalty_minimizer
    (K := (Set.univ : Set (Fin 3 → ℝ)))
    (J := fun θ : Fin 3 → ℝ ↦ ∑ i : Fin 3, θ i)
    (r_vec := fun (θ : Fin 3 → ℝ) (i : Fin 3) ↦ θ i - 1)
    (θ_feas := fun _ : Fin 3 ↦ (1 : ℝ)) (α_star := 1) (Set.mem_univ _)
    (by ext i; simp)
    (fun θ _ ↦ by
      rw [one_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h := neg_abs_le (θ i - 1)
      linarith)
  intro α hα θ_opt hmem hmin
  have hr0 := (hexact.2 α hα θ_opt hmem hmin).1
  ext i
  have hi : θ_opt i - 1 = 0 := congrFun hr0 i
  linarith

end PlanarP1InverseWitness

end FiniteElement

end Papers.arxiv_2306_06304
