module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Vacek, Erin Carson, Kirk M.
   Soodhalter, "The Effect of Approximate Coarsest-Level Solves on the Convergence of Multigrid
   V-Cycle Methods", arXiv:2306.06182 (v2, arXiv:2306.06182v2), https://arxiv.org/abs/2306.06182,
   DOI: https://doi.org/10.1137/23m1578255, SIAM Journal on Scientific Computing (2024).
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2306_06182.Perturbation

/-!
# Relative Residual Stopping Criterion and Fine-to-Coarse Residual Propagation

Formalization of Section 4 (effect of the tolerance in a coarsest-level relative residual stopping
criterion on the convergence of the inexact V-cycle method) and Appendix B (Euclidean residual vs.
energy-norm error inequalities) of Petr Vacek, Erin Carson, and Kirk M. Soodhalter, *The Effect of
Approximate Coarsest-Level Solves on the Convergence of Multigrid V-Cycle Methods*
(`arXiv:2306.06182v2`, *SIAM Journal on Scientific Computing*, 2024, `doi:10.1137/23m1578255`),
proved under standard Lean axioms on canonical `Mathlib` and `PaperLib` matrix carriers.

This module establishes the coarsest- and finest-level residual-to-energy comparison bounds,
defines the fine-to-coarse residual propagation matrix $\mathbf{T}$ together with its exact
representation $\vec{f}_0 = \mathbf{T}(\vec{b} - \mathbf{A}\vec{x}^{\mathrm{prev}})$ of the
coarsest-level right-hand side and submultiplicative product norm bound, and derives both the
zero-denominator-guarded ratio form and the unconditional scale-cleared form of the relative
coarse-error bound with factor
$\gamma = \tau \|\mathbf{T}\| \|\mathbf{A}\|^{1/2} \|\mathbf{A}_0^{-1}\|^{1/2}$, yielding the
resulting single-step inexact V-cycle error estimates and a concrete two-level SPD witness.

## Main declarations

- **Residual vs. energy-norm comparison bounds**:
  `Papers.arxiv_2306_06182.coarse_error_energyNorm_le_sqrt_opNorm_inv_mul_residual`,
  `Papers.arxiv_2306_06182.inv_sqrt_opNorm_inv_mul_coarse_error_le_residual`,
  `Papers.arxiv_2306_06182.finest_residual_norm_le_sqrt_opNorm_mul_energyNorm`.
- **Fine-to-coarse residual propagation matrix $\mathbf{T}$**:
  `Papers.arxiv_2306_06182.residualPropMatrix`,
  `Papers.arxiv_2306_06182.residualPropMatrix_def`,
  `Papers.arxiv_2306_06182.residualPropMatrix_zero`,
  `Papers.arxiv_2306_06182.residualPropMatrix_succ`,
  `Papers.arxiv_2306_06182.residualPropMatrix_one`,
  `Papers.arxiv_2306_06182.restricted_presmoothed_residual_eq`,
  `Papers.arxiv_2306_06182.vCycleCoarseRhs_zero_init_eq`,
  `Papers.arxiv_2306_06182.vCycleCoarseRhs_eq_residualPropMatrix_mul`,
  `Papers.arxiv_2306_06182.norm_vCycleCoarseRhs_le`,
  `Papers.arxiv_2306_06182.l2_opNorm_residualPropMatrix_le_prod`.
- **Relative residual stopping criterion & single-step inexact V-cycle bounds**:
  `Papers.arxiv_2306_06182.relResidualGamma`,
  `Papers.arxiv_2306_06182.relResidualGamma_def`,
  `Papers.arxiv_2306_06182.relResidualGamma_nonneg`,
  `Papers.arxiv_2306_06182.residualPropMatrix_mul_residual_norm_pos`,
  `Papers.arxiv_2306_06182.coarse_residual_div_residualProp_le`,
  `Papers.arxiv_2306_06182.residualPropMatrix_mul_sqrt_opNorm_mul_energyNorm_pos`,
  `Papers.arxiv_2306_06182.inv_sqrt_opNorm_inv_mul_coarse_error_div_le`,
  `Papers.arxiv_2306_06182.coarse_error_energyNorm_le_relResidualGamma_of_div_le`,
  `Papers.arxiv_2306_06182.energyNorm_sub_inVCycleStep_le_relResidualGamma_of_div_le`,
  `Papers.arxiv_2306_06182.coarse_error_energyNorm_le_relResidualGamma`,
  `Papers.arxiv_2306_06182.energyNorm_exVCycleStep_sub_inVCycleStep_le_relResidualGamma`,
  `Papers.arxiv_2306_06182.energyNorm_sub_inVCycleStep_le_relResidualGamma`,
  `Papers.arxiv_2306_06182.exists_relResidual_stopping_witness_fin_two`.

## Source correspondence

- `ex_article_current.tex` (`arXiv:2306.06182v2`):
  - Appendix `\label{apendix:inequalities}`,
    `\label{eq:error_A_norm_by_residual_Eucl_norm_bound_upper}`, and
    `\label{eq:error_A_norm_by_residual_Eucl_norm_bound_lower}`:
    `coarse_error_energyNorm_le_sqrt_opNorm_inv_mul_residual`,
    `inv_sqrt_opNorm_inv_mul_coarse_error_le_residual`,
    `finest_residual_norm_le_sqrt_opNorm_mul_energyNorm`.
  - Section `\label{sec:effects_rel_res}`, `\label{eq:rhs_coarse_rewrite}`,
    `\label{eq:rhs_fine_minus_one_rewrite}`, and `\label{eq:rhs_coarse_level_euclid_norm_bound}`:
    `residualPropMatrix`, `restricted_presmoothed_residual_eq`, `vCycleCoarseRhs_zero_init_eq`,
    `vCycleCoarseRhs_eq_residualPropMatrix_mul`, `norm_vCycleCoarseRhs_le`,
    `l2_opNorm_residualPropMatrix_le_prod`.
  - `\label{eq:relative_res_stop_crit}` and `\label{eq:rel_res_gamma}`:
    `relResidualGamma`, `residualPropMatrix_mul_residual_norm_pos`,
    `coarse_residual_div_residualProp_le`,
    `residualPropMatrix_mul_sqrt_opNorm_mul_energyNorm_pos`,
    `inv_sqrt_opNorm_inv_mul_coarse_error_div_le`,
    `coarse_error_energyNorm_le_relResidualGamma_of_div_le`,
    `energyNorm_sub_inVCycleStep_le_relResidualGamma_of_div_le`,
    `coarse_error_energyNorm_le_relResidualGamma`,
    `energyNorm_exVCycleStep_sub_inVCycleStep_le_relResidualGamma`,
    `energyNorm_sub_inVCycleStep_le_relResidualGamma`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06182

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Private Linear-Action Helpers -/

section Helpers

private lemma toEuclideanLin_mul_apply {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (X : Matrix l m ℝ) (Y : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    (X * Y).toEuclideanLin v = X.toEuclideanLin (Y.toEuclideanLin v) :=
  WithLp.ofLp_injective 2
    (by change (X * Y) *ᵥ v.ofLp = X *ᵥ (Y *ᵥ v.ofLp); rw [mulVec_mulVec])

private lemma toEuclideanLin_one_apply {n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) : (1 : Matrix n n ℝ).toEuclideanLin v = v :=
  WithLp.ofLp_injective 2 (one_mulVec v.ofLp)

private lemma toEuclideanLin_one_sub_apply {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (v : EuclideanSpace ℝ n) :
    (1 - X).toEuclideanLin v = v - X.toEuclideanLin v :=
  WithLp.ofLp_injective 2
    (by change (1 - X) *ᵥ v.ofLp = v.ofLp - X *ᵥ v.ofLp; rw [sub_mulVec, one_mulVec])

private lemma toEuclideanLin_inv_cancel {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) (v : EuclideanSpace ℝ n) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply, mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM),
    toEuclideanLin_one_apply]

private lemma nonempty_of_ne_zero {n : Type*} {v : EuclideanSpace ℝ n} (hv : v ≠ 0) :
    Nonempty n := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact hv (WithLp.ofLp_injective 2 (funext fun i ↦ h.elim i))

end Helpers

/-! ### 2. Coarsest- and Finest-Level Residual vs. Energy-Norm Bounds -/

section ResidualEnergyInequalities

variable {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]

/-- Upper bound on the `A 0`-energy norm of the coarsest-level solver error
`exactSolveCoarse (A 0) f₀ - v` by `√‖(A 0)⁻¹‖` times the Euclidean coarsest-level residual norm
`‖f₀ - (A 0).toEuclideanLin v‖`. -/
theorem coarse_error_energyNorm_le_sqrt_opNorm_inv_mul_residual
    {A : ∀ k, Matrix (I k) (I k) ℝ} (hA0 : (A 0).PosDef) (f₀ v : EuclideanSpace ℝ (I 0)) :
    (A 0).energyNorm (exactSolveCoarse (A 0) f₀ - v) ≤
      Real.sqrt ‖(A 0)⁻¹‖ * ‖f₀ - (A 0).toEuclideanLin v‖ := by
  have hres : (A 0).toEuclideanLin (exactSolveCoarse (A 0) f₀ - v) =
      f₀ - (A 0).toEuclideanLin v := by
    rw [map_sub, exactSolveCoarse_apply, toEuclideanLin_inv_cancel hA0.isUnit f₀]
  rw [← hres]
  exact hA0.energyNorm_le_sqrt_l2_opNorm_inv_mul_norm (exactSolveCoarse (A 0) f₀ - v)

/-- Lower bound on the Euclidean coarsest-level residual norm `‖f₀ - (A 0).toEuclideanLin v‖` by
`(√‖(A 0)⁻¹‖)⁻¹` times the `A 0`-energy norm of the coarsest-level error on nonempty `I 0`. -/
theorem inv_sqrt_opNorm_inv_mul_coarse_error_le_residual [Nonempty (I 0)]
    {A : ∀ k, Matrix (I k) (I k) ℝ} (hA0 : (A 0).PosDef) (f₀ v : EuclideanSpace ℝ (I 0)) :
    (Real.sqrt ‖(A 0)⁻¹‖)⁻¹ * (A 0).energyNorm (exactSolveCoarse (A 0) f₀ - v) ≤
      ‖f₀ - (A 0).toEuclideanLin v‖ :=
  (inv_mul_le_iff₀ (Real.sqrt_pos.mpr hA0.l2_opNorm_inv_pos)).mpr
    (coarse_error_energyNorm_le_sqrt_opNorm_inv_mul_residual hA0 f₀ v)

/-- Upper bound on the Euclidean finest-level residual norm `‖b - (A J).toEuclideanLin x_prev‖` by
`√‖A J‖` times the `A J`-energy norm of the finest-level error `x - x_prev` when `A J x = b`. -/
theorem finest_residual_norm_le_sqrt_opNorm_mul_energyNorm {J : ℕ}
    {A : ∀ k, Matrix (I k) (I k) ℝ} (hAJ : (A J).PosDef)
    {b x : EuclideanSpace ℝ (I J)} (hx : (A J).toEuclideanLin x = b)
    (x_prev : EuclideanSpace ℝ (I J)) :
    ‖b - (A J).toEuclideanLin x_prev‖ ≤ Real.sqrt ‖A J‖ * (A J).energyNorm (x - x_prev) := by
  have hres : b - (A J).toEuclideanLin x_prev = (A J).toEuclideanLin (x - x_prev) := by
    rw [map_sub, hx]
  rw [hres]
  exact hAJ.norm_toEuclideanLin_le_sqrt_l2_opNorm_mul_energyNorm (x - x_prev)

end ResidualEnergyInequalities

/-! ### 3. Fine-to-Coarse Residual Propagation Matrix `T` -/

section ResidualPropagation

variable {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]

/-- Fine-to-coarse residual propagation matrix `T_j : ℝ^{I_j} → ℝ^{I_0}` across the downward leg
of a V-cycle: `T_0 = 1` and `T_{j+1} = T_j * P_jᵀ * (1 - A_{j+1} * M_{j+1})`. -/
def residualPropMatrix (A : ∀ k, Matrix (I k) (I k) ℝ)
    (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ) (M : ∀ k, Matrix (I k) (I k) ℝ) :
    ∀ j : ℕ, Matrix (I 0) (I j) ℝ
  | 0 => 1
  | j + 1 => residualPropMatrix A P M j * (P j)ᵀ * (1 - A (j + 1) * M (j + 1))

/-- Definitional expansion of `residualPropMatrix`. -/
theorem residualPropMatrix_def (A : ∀ k, Matrix (I k) (I k) ℝ)
    (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ) (M : ∀ k, Matrix (I k) (I k) ℝ) :
    residualPropMatrix A P M = fun j ↦ match j with
      | 0 => 1
      | k + 1 => residualPropMatrix A P M k * (P k)ᵀ * (1 - A (k + 1) * M (k + 1)) := by
  funext j
  cases j <;> rfl

/-- At level `0`, `residualPropMatrix` is the identity matrix `1`. -/
@[simp, grind =]
theorem residualPropMatrix_zero (A : ∀ k, Matrix (I k) (I k) ℝ)
    (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ) (M : ∀ k, Matrix (I k) (I k) ℝ) :
    residualPropMatrix A P M 0 = 1 := rfl

/-- Recursive step equation for `residualPropMatrix` at level `j + 1`. -/
theorem residualPropMatrix_succ (A : ∀ k, Matrix (I k) (I k) ℝ)
    (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ) (M : ∀ k, Matrix (I k) (I k) ℝ) (j : ℕ) :
    residualPropMatrix A P M (j + 1) =
      residualPropMatrix A P M j * (P j)ᵀ * (1 - A (j + 1) * M (j + 1)) := rfl

/-- Two-level specialization (`j = 1`) of `residualPropMatrix`: `(P 0)ᵀ * (1 - A 1 * M 1)`. -/
theorem residualPropMatrix_one (A : ∀ k, Matrix (I k) (I k) ℝ)
    (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ) (M : ∀ k, Matrix (I k) (I k) ℝ) :
    residualPropMatrix A P M 1 = (P 0)ᵀ * (1 - A 1 * M 1) := by
  simp [residualPropMatrix_succ]

/-- Single-level restricted pre-smoothed residual identity: after one pre-smoothing step
`v₁ = v₀ + M_{j+1}(f - A_{j+1} v₀)`, the restricted residual `P_jᵀ(f - A_{j+1} v₁)` equals
`(P_jᵀ * (1 - A_{j+1} * M_{j+1}))(f - A_{j+1} v₀)`. -/
theorem restricted_presmoothed_residual_eq (A : ∀ k, Matrix (I k) (I k) ℝ)
    (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ) (M : ∀ k, Matrix (I k) (I k) ℝ)
    (j : ℕ) (f v₀ : EuclideanSpace ℝ (I (j + 1))) :
    let v₁ := v₀ + (M (j + 1)).toEuclideanLin (f - (A (j + 1)).toEuclideanLin v₀)
    (P j)ᵀ.toEuclideanLin (f - (A (j + 1)).toEuclideanLin v₁) =
      ((P j)ᵀ * (1 - A (j + 1) * M (j + 1))).toEuclideanLin
        (f - (A (j + 1)).toEuclideanLin v₀) := by
  dsimp only
  set r := f - (A (j + 1)).toEuclideanLin v₀
  have hpres : f - (A (j + 1)).toEuclideanLin (v₀ + (M (j + 1)).toEuclideanLin r) =
      (1 - A (j + 1) * M (j + 1)).toEuclideanLin r := by
    rw [map_add, sub_add_eq_sub_sub, ← toEuclideanLin_mul_apply, ← toEuclideanLin_one_sub_apply]
  rw [hpres, ← toEuclideanLin_mul_apply]

/-- With zero initial guess at level `j`, the downward V-cycle leg produces coarsest-level
right-hand side `vCycleCoarseRhs A P M j f 0 = (residualPropMatrix A P M j).toEuclideanLin f`. -/
theorem vCycleCoarseRhs_zero_init_eq (A : ∀ k, Matrix (I k) (I k) ℝ)
    (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ) (M : ∀ k, Matrix (I k) (I k) ℝ)
    (j : ℕ) (f : EuclideanSpace ℝ (I j)) :
    vCycleCoarseRhs A P M j f 0 = (residualPropMatrix A P M j).toEuclideanLin f := by
  induction j with
  | zero => rw [vCycleCoarseRhs_zero, residualPropMatrix_zero, toEuclideanLin_one_apply]
  | succ j ih =>
    rw [vCycleCoarseRhs_succ]
    dsimp only
    rw [restricted_presmoothed_residual_eq, map_zero, sub_zero, ih,
      ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, ← residualPropMatrix_succ]

/-- For a multilevel hierarchy of depth `1 ≤ J`, the coarsest-level right-hand side `f₀` equals
`residualPropMatrix A P M J` applied to the finest-level residual `b - A_J x_prev`. -/
theorem vCycleCoarseRhs_eq_residualPropMatrix_mul (A : ∀ k, Matrix (I k) (I k) ℝ)
    (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ) (M : ∀ k, Matrix (I k) (I k) ℝ)
    {J : ℕ} (hJ : 1 ≤ J) (b x_prev : EuclideanSpace ℝ (I J)) :
    vCycleCoarseRhs A P M J b x_prev =
      (residualPropMatrix A P M J).toEuclideanLin (b - (A J).toEuclideanLin x_prev) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hJ
  rw [vCycleCoarseRhs_succ]
  dsimp only
  rw [restricted_presmoothed_residual_eq, vCycleCoarseRhs_zero_init_eq,
    ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, ← residualPropMatrix_succ]

/-- Euclidean norm bound on the coarsest-level right-hand side `f₀` in terms of the operator norm
of `residualPropMatrix` and the finest-level residual norm `‖b - A_J x_prev‖` for `1 ≤ J`. -/
theorem norm_vCycleCoarseRhs_le (A : ∀ k, Matrix (I k) (I k) ℝ)
    (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ) (M : ∀ k, Matrix (I k) (I k) ℝ)
    {J : ℕ} (hJ : 1 ≤ J) (b x_prev : EuclideanSpace ℝ (I J)) :
    ‖vCycleCoarseRhs A P M J b x_prev‖ ≤
      ‖residualPropMatrix A P M J‖ * ‖b - (A J).toEuclideanLin x_prev‖ := by
  rw [vCycleCoarseRhs_eq_residualPropMatrix_mul A P M hJ b x_prev]
  exact (residualPropMatrix A P M J).l2_opNorm_mulVec (b - (A J).toEuclideanLin x_prev)

/-- Submultiplicative product upper bound on the Euclidean operator norm of
`residualPropMatrix A P M J`:
`‖T_J‖ ≤ ∏ k < J, ‖(P k)ᵀ‖ * ‖1 - A (k + 1) * M (k + 1)‖`. -/
theorem l2_opNorm_residualPropMatrix_le_prod (A : ∀ k, Matrix (I k) (I k) ℝ)
    (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ) (M : ∀ k, Matrix (I k) (I k) ℝ) (J : ℕ) :
    ‖residualPropMatrix A P M J‖ ≤
      ∏ k ∈ Finset.range J, ‖(P k)ᵀ‖ * ‖1 - A (k + 1) * M (k + 1)‖ := by
  induction J with
  | zero =>
    rw [residualPropMatrix_zero, Finset.range_zero, Finset.prod_empty]
    simpa only [twoMetricEnergyOpNorm_one_one] using
      twoMetricEnergyOpNorm_one_self_le (PosDef.one : (1 : Matrix (I 0) (I 0) ℝ).PosDef)
  | succ j ih =>
    calc ‖residualPropMatrix A P M (j + 1)‖
        = ‖residualPropMatrix A P M j * ((P j)ᵀ * (1 - A (j + 1) * M (j + 1)))‖ := by
            rw [residualPropMatrix_succ, Matrix.mul_assoc]
      _ ≤ ‖residualPropMatrix A P M j‖ * ‖(P j)ᵀ * (1 - A (j + 1) * M (j + 1))‖ :=
            l2_opNorm_mul _ _
      _ ≤ (∏ k ∈ Finset.range j, ‖(P k)ᵀ‖ * ‖1 - A (k + 1) * M (k + 1)‖) *
            (‖(P j)ᵀ‖ * ‖1 - A (j + 1) * M (j + 1)‖) :=
            mul_le_mul ih (l2_opNorm_mul _ _) (norm_nonneg _)
              (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ∏ k ∈ Finset.range (j + 1), ‖(P k)ᵀ‖ * ‖1 - A (k + 1) * M (k + 1)‖ :=
            (Finset.prod_range_succ _ j).symm

end ResidualPropagation

/-! ### 4. Relative Residual Stopping Criterion and Convergence Bounds -/

section RelativeResidualCriterion

variable {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]

/-- Relative coarse-error amplification factor
`γ = τ * ‖residualPropMatrix A P M J‖ * √‖A J‖ * √‖(A 0)⁻¹‖` induced by a coarsest-level
relative residual tolerance `τ`. -/
noncomputable def relResidualGamma (A : ∀ k, Matrix (I k) (I k) ℝ)
    (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ) (M : ∀ k, Matrix (I k) (I k) ℝ)
    (J : ℕ) (τ : ℝ) : ℝ :=
  τ * ‖residualPropMatrix A P M J‖ * Real.sqrt ‖A J‖ * Real.sqrt ‖(A 0)⁻¹‖

/-- Definitional expansion of `relResidualGamma`. -/
theorem relResidualGamma_def (A : ∀ k, Matrix (I k) (I k) ℝ)
    (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ) (M : ∀ k, Matrix (I k) (I k) ℝ)
    (J : ℕ) (τ : ℝ) :
    relResidualGamma A P M J τ =
      τ * ‖residualPropMatrix A P M J‖ * Real.sqrt ‖A J‖ * Real.sqrt ‖(A 0)⁻¹‖ := rfl

/-- For a nonnegative tolerance `0 ≤ τ`, `relResidualGamma A P M J τ` is nonnegative. -/
theorem relResidualGamma_nonneg (A : ∀ k, Matrix (I k) (I k) ℝ)
    (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ) (M : ∀ k, Matrix (I k) (I k) ℝ)
    (J : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ relResidualGamma A P M J τ := by
  rw [relResidualGamma_def]
  positivity

/-- When `1 ≤ J` and the coarsest-level right-hand side `f₀ = vCycleCoarseRhs A P M J b x_prev`
is nonzero, the propagated residual bound `‖T_J‖ * ‖b - A_J x_prev‖` is strictly positive. -/
theorem residualPropMatrix_mul_residual_norm_pos {A : ∀ k, Matrix (I k) (I k) ℝ}
    {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ} {M : ∀ k, Matrix (I k) (I k) ℝ}
    {J : ℕ} (hJ : 1 ≤ J) {b x_prev : EuclideanSpace ℝ (I J)}
    (hf₀ : vCycleCoarseRhs A P M J b x_prev ≠ 0) :
    0 < ‖residualPropMatrix A P M J‖ * ‖b - (A J).toEuclideanLin x_prev‖ :=
  lt_of_lt_of_le (norm_pos_iff.mpr hf₀) (norm_vCycleCoarseRhs_le A P M hJ b x_prev)

/-- Guarded ratio bound on the coarsest-level residual divided by `‖T_J‖ * ‖b - A_J x_prev‖`
under the coarsest-level relative residual stopping criterion `‖f₀ - A_0 v‖ / ‖f₀‖ ≤ τ` with
`f₀ ≠ 0`. -/
theorem coarse_residual_div_residualProp_le {A : ∀ k, Matrix (I k) (I k) ℝ}
    {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ} {M : ∀ k, Matrix (I k) (I k) ℝ}
    {J : ℕ} (hJ : 1 ≤ J) {b x_prev : EuclideanSpace ℝ (I J)}
    {v : EuclideanSpace ℝ (I 0)} {τ : ℝ}
    (hf₀ : vCycleCoarseRhs A P M J b x_prev ≠ 0)
    (hstop : ‖vCycleCoarseRhs A P M J b x_prev - (A 0).toEuclideanLin v‖ /
      ‖vCycleCoarseRhs A P M J b x_prev‖ ≤ τ) :
    ‖vCycleCoarseRhs A P M J b x_prev - (A 0).toEuclideanLin v‖ /
      (‖residualPropMatrix A P M J‖ * ‖b - (A J).toEuclideanLin x_prev‖) ≤ τ :=
  (div_le_div_of_nonneg_left (norm_nonneg _) (norm_pos_iff.mpr hf₀)
    (norm_vCycleCoarseRhs_le A P M hJ b x_prev)).trans hstop

/-- When `1 ≤ J`, `IsGalerkinHierarchy J A P`, `A_J x = b`, and
`vCycleCoarseRhs A P M J b x_prev ≠ 0`, the energy-norm denominator
`‖T_J‖ * √‖A_J‖ * ‖x - x_prev‖_{A_J}` is strictly positive. -/
theorem residualPropMatrix_mul_sqrt_opNorm_mul_energyNorm_pos
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    {M : ∀ k, Matrix (I k) (I k) ℝ} {J : ℕ} (hJ : 1 ≤ J) (hH : IsGalerkinHierarchy J A P)
    {b x x_prev : EuclideanSpace ℝ (I J)} (hx : (A J).toEuclideanLin x = b)
    (hf₀ : vCycleCoarseRhs A P M J b x_prev ≠ 0) :
    0 < ‖residualPropMatrix A P M J‖ * Real.sqrt ‖A J‖ * (A J).energyNorm (x - x_prev) := by
  refine lt_of_lt_of_le (residualPropMatrix_mul_residual_norm_pos hJ hf₀) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (finest_residual_norm_le_sqrt_opNorm_mul_energyNorm hH.posDef_finest hx x_prev)
    (norm_nonneg _)

/-- Guarded ratio inequality bounding
`((√‖(A 0)⁻¹‖)⁻¹ * ‖v_0 - v‖_{A_0}) / (‖T_J‖ * √‖A_J‖ * ‖x - x_prev‖_{A_J}) ≤ τ`
when `f₀ = vCycleCoarseRhs A P M J b x_prev ≠ 0` and `‖f₀ - A_0 v‖ / ‖f₀‖ ≤ τ`. -/
theorem inv_sqrt_opNorm_inv_mul_coarse_error_div_le
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    {M : ∀ k, Matrix (I k) (I k) ℝ} {J : ℕ} (hJ : 1 ≤ J) (hH : IsGalerkinHierarchy J A P)
    {b x x_prev : EuclideanSpace ℝ (I J)} (hx : (A J).toEuclideanLin x = b)
    {v : EuclideanSpace ℝ (I 0)} {τ : ℝ}
    (hf₀ : vCycleCoarseRhs A P M J b x_prev ≠ 0)
    (hstop : ‖vCycleCoarseRhs A P M J b x_prev - (A 0).toEuclideanLin v‖ /
      ‖vCycleCoarseRhs A P M J b x_prev‖ ≤ τ) :
    ((Real.sqrt ‖(A 0)⁻¹‖)⁻¹ *
        (A 0).energyNorm
          (exactSolveCoarse (A 0) (vCycleCoarseRhs A P M J b x_prev) - v)) /
      (‖residualPropMatrix A P M J‖ * Real.sqrt ‖A J‖ *
        (A J).energyNorm (x - x_prev)) ≤ τ := by
  set f₀ := vCycleCoarseRhs A P M J b x_prev
  have hne0 : Nonempty (I 0) := nonempty_of_ne_zero hf₀
  have hA0 : (A 0).PosDef := hH.posDef_level 0 (Nat.zero_le J)
  have hpos1 := residualPropMatrix_mul_residual_norm_pos hJ hf₀
  have hden_le : ‖residualPropMatrix A P M J‖ * ‖b - (A J).toEuclideanLin x_prev‖ ≤
      ‖residualPropMatrix A P M J‖ * Real.sqrt ‖A J‖ * (A J).energyNorm (x - x_prev) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (finest_residual_norm_le_sqrt_opNorm_mul_energyNorm hH.posDef_finest hx x_prev)
      (norm_nonneg _)
  calc ((Real.sqrt ‖(A 0)⁻¹‖)⁻¹ * (A 0).energyNorm (exactSolveCoarse (A 0) f₀ - v)) /
        (‖residualPropMatrix A P M J‖ * Real.sqrt ‖A J‖ * (A J).energyNorm (x - x_prev))
      ≤ ((Real.sqrt ‖(A 0)⁻¹‖)⁻¹ * (A 0).energyNorm (exactSolveCoarse (A 0) f₀ - v)) /
          (‖residualPropMatrix A P M J‖ * ‖b - (A J).toEuclideanLin x_prev‖) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) ((A 0).energyNorm_nonneg _))
          hpos1 hden_le
    _ ≤ ‖f₀ - (A 0).toEuclideanLin v‖ /
          (‖residualPropMatrix A P M J‖ * ‖b - (A J).toEuclideanLin x_prev‖) :=
        div_le_div_of_nonneg_right
          (inv_sqrt_opNorm_inv_mul_coarse_error_le_residual hA0 f₀ v) hpos1.le
    _ ≤ τ := coarse_residual_div_residualProp_le hJ hf₀ hstop

/-- Relative coarsest-level error bound
`‖v_0 - v‖_{A_0} ≤ relResidualGamma A P M J τ * ‖x - x_prev‖_{A_J}` derived from the guarded
ratio-form relative residual stopping criterion `‖f₀ - A_0 v‖ / ‖f₀‖ ≤ τ` with `f₀ ≠ 0`. -/
theorem coarse_error_energyNorm_le_relResidualGamma_of_div_le
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    {M : ∀ k, Matrix (I k) (I k) ℝ} {J : ℕ} (hJ : 1 ≤ J) (hH : IsGalerkinHierarchy J A P)
    {b x x_prev : EuclideanSpace ℝ (I J)} (hx : (A J).toEuclideanLin x = b)
    {v : EuclideanSpace ℝ (I 0)} {τ : ℝ}
    (hf₀ : vCycleCoarseRhs A P M J b x_prev ≠ 0)
    (hstop : ‖vCycleCoarseRhs A P M J b x_prev - (A 0).toEuclideanLin v‖ /
      ‖vCycleCoarseRhs A P M J b x_prev‖ ≤ τ) :
    (A 0).energyNorm (exactSolveCoarse (A 0) (vCycleCoarseRhs A P M J b x_prev) - v) ≤
      relResidualGamma A P M J τ * (A J).energyNorm (x - x_prev) := by
  have hne0 : Nonempty (I 0) := nonempty_of_ne_zero hf₀
  have hsqrt0_pos : 0 < Real.sqrt ‖(A 0)⁻¹‖ :=
    Real.sqrt_pos.mpr (hH.posDef_level 0 (Nat.zero_le J)).l2_opNorm_inv_pos
  have hden_pos := residualPropMatrix_mul_sqrt_opNorm_mul_energyNorm_pos hJ hH hx hf₀
  have herr := (inv_mul_le_iff₀ hsqrt0_pos).mp
    ((div_le_iff₀ hden_pos).mp (inv_sqrt_opNorm_inv_mul_coarse_error_div_le hJ hH hx hf₀ hstop))
  exact herr.trans_eq (by rw [relResidualGamma_def]; ring)

/-- Unconditional scale-cleared relative coarsest-level error bound (including `f₀ = 0`): if
`0 ≤ τ` and `‖f₀ - A_0 v‖ ≤ τ * ‖f₀‖` for `f₀ = vCycleCoarseRhs A P M J b x_prev`, then
`‖v_0 - v‖_{A_0} ≤ relResidualGamma A P M J τ * ‖x - x_prev‖_{A_J}`. -/
theorem coarse_error_energyNorm_le_relResidualGamma
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    {M : ∀ k, Matrix (I k) (I k) ℝ} {J : ℕ} (hJ : 1 ≤ J) (hH : IsGalerkinHierarchy J A P)
    {b x x_prev : EuclideanSpace ℝ (I J)} (hx : (A J).toEuclideanLin x = b)
    {v : EuclideanSpace ℝ (I 0)} {τ : ℝ} (hτ : 0 ≤ τ)
    (hstop : ‖vCycleCoarseRhs A P M J b x_prev - (A 0).toEuclideanLin v‖ ≤
      τ * ‖vCycleCoarseRhs A P M J b x_prev‖) :
    (A 0).energyNorm (exactSolveCoarse (A 0) (vCycleCoarseRhs A P M J b x_prev) - v) ≤
      relResidualGamma A P M J τ * (A J).energyNorm (x - x_prev) := by
  set f₀ := vCycleCoarseRhs A P M J b x_prev
  calc (A 0).energyNorm (exactSolveCoarse (A 0) f₀ - v)
      ≤ Real.sqrt ‖(A 0)⁻¹‖ * ‖f₀ - (A 0).toEuclideanLin v‖ :=
        coarse_error_energyNorm_le_sqrt_opNorm_inv_mul_residual
          (hH.posDef_level 0 (Nat.zero_le J)) f₀ v
    _ ≤ Real.sqrt ‖(A 0)⁻¹‖ * (τ * ‖f₀‖) :=
        mul_le_mul_of_nonneg_left hstop (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt ‖(A 0)⁻¹‖ *
          (τ * (‖residualPropMatrix A P M J‖ * ‖b - (A J).toEuclideanLin x_prev‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_vCycleCoarseRhs_le A P M hJ b x_prev) hτ)
          (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt ‖(A 0)⁻¹‖ *
          (τ * (‖residualPropMatrix A P M J‖ *
            (Real.sqrt ‖A J‖ * (A J).energyNorm (x - x_prev)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (finest_residual_norm_le_sqrt_opNorm_mul_energyNorm hH.posDef_finest hx x_prev)
              (norm_nonneg _))
            hτ)
          (Real.sqrt_nonneg _)
    _ = relResidualGamma A P M J τ * (A J).energyNorm (x - x_prev) := by
        rw [relResidualGamma_def]; ring

/-- Single-step `A J`-energy discrepancy bound between exact and inexact V-cycle iterates under
the scale-cleared relative residual criterion `‖f₀ - A_0 (sc f₀)‖ ≤ τ * ‖f₀‖`. -/
theorem energyNorm_exVCycleStep_sub_inVCycleStep_le_relResidualGamma
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (sc : EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    {J : ℕ} (hJ : 1 ≤ J) (hH : IsGalerkinHierarchy J A P)
    {b x x_prev : EuclideanSpace ℝ (I J)} (hx : (A J).toEuclideanLin x = b)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hstop : ‖vCycleCoarseRhs A P M J b x_prev -
        (A 0).toEuclideanLin (sc (vCycleCoarseRhs A P M J b x_prev))‖ ≤
      τ * ‖vCycleCoarseRhs A P M J b x_prev‖) :
    (A J).energyNorm (exVCycleStep A P M N J b x_prev - vCycleStep A P M N sc J b x_prev) ≤
      twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) *
        relResidualGamma A P M J τ * (A J).energyNorm (x - x_prev) := by
  calc (A J).energyNorm (exVCycleStep A P M N J b x_prev - vCycleStep A P M N sc J b x_prev)
      ≤ twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) *
          (A 0).energyNorm
            (exactSolveCoarse (A 0) (vCycleCoarseRhs A P M J b x_prev) -
              sc (vCycleCoarseRhs A P M J b x_prev)) :=
        energyNorm_exVCycleStep_sub_inVCycleStep_le A P M N sc
          (hH.posDef_level 0 (Nat.zero_le J)) hH.posDef_finest b x_prev
    _ ≤ twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) *
          (relResidualGamma A P M J τ * (A J).energyNorm (x - x_prev)) :=
        mul_le_mul_of_nonneg_left
          (coarse_error_energyNorm_le_relResidualGamma hJ hH hx hτ hstop)
          (twoMetricEnergyOpNorm_nonneg _ _ _)
    _ = twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) *
          relResidualGamma A P M J τ * (A J).energyNorm (x - x_prev) :=
        (mul_assoc _ _ _).symm

/-- Single-step `A J`-energy error bound for the inexact V-cycle method under the scale-cleared
relative residual criterion `‖f₀ - A_0 (sc f₀)‖ ≤ τ * ‖f₀‖` (handling `f₀ = 0` as well as
`f₀ ≠ 0`):
`‖x - x^{new}_{in}‖_{A_J} ≤ (‖E_J‖_{A_J} + ‖S_J‖_{A_0, A_J} * γ) * ‖x - x_prev‖_{A_J}`. -/
theorem energyNorm_sub_inVCycleStep_le_relResidualGamma
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (sc : EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    {J : ℕ} (hJ : 1 ≤ J) (hH : IsGalerkinHierarchy J A P)
    {b x x_prev : EuclideanSpace ℝ (I J)} (hx : (A J).toEuclideanLin x = b)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hstop : ‖vCycleCoarseRhs A P M J b x_prev -
        (A 0).toEuclideanLin (sc (vCycleCoarseRhs A P M J b x_prev))‖ ≤
      τ * ‖vCycleCoarseRhs A P M J b x_prev‖) :
    (A J).energyNorm (x - vCycleStep A P M N sc J b x_prev) ≤
      (twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) +
        twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) *
          relResidualGamma A P M J τ) * (A J).energyNorm (x - x_prev) := by
  calc (A J).energyNorm (x - vCycleStep A P M N sc J b x_prev)
      ≤ twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) *
            (A J).energyNorm (x - x_prev) +
          (A J).energyNorm (exVCycleStep A P M N J b x_prev - vCycleStep A P M N sc J b x_prev) :=
        energyNorm_sub_inVCycleStep_le A P M N sc hH.isUnit_level hH.posDef_finest hx x_prev
    _ ≤ twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) *
            (A J).energyNorm (x - x_prev) +
          twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) *
            relResidualGamma A P M J τ * (A J).energyNorm (x - x_prev) :=
        add_le_add le_rfl
          (energyNorm_exVCycleStep_sub_inVCycleStep_le_relResidualGamma M N sc hJ hH hx hτ hstop)
    _ = (twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) +
          twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) *
            relResidualGamma A P M J τ) * (A J).energyNorm (x - x_prev) := by ring

/-- Single-step `A J`-energy error bound for the inexact V-cycle method under the guarded
ratio-form relative residual criterion `‖f₀ - A_0 (sc f₀)‖ / ‖f₀‖ ≤ τ` with `f₀ ≠ 0`. -/
theorem energyNorm_sub_inVCycleStep_le_relResidualGamma_of_div_le
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (sc : EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    {J : ℕ} (hJ : 1 ≤ J) (hH : IsGalerkinHierarchy J A P)
    {b x x_prev : EuclideanSpace ℝ (I J)} (hx : (A J).toEuclideanLin x = b)
    {τ : ℝ} (hf₀ : vCycleCoarseRhs A P M J b x_prev ≠ 0)
    (hstop : ‖vCycleCoarseRhs A P M J b x_prev -
        (A 0).toEuclideanLin (sc (vCycleCoarseRhs A P M J b x_prev))‖ /
      ‖vCycleCoarseRhs A P M J b x_prev‖ ≤ τ) :
    (A J).energyNorm (x - vCycleStep A P M N sc J b x_prev) ≤
      (twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) +
        twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) *
          relResidualGamma A P M J τ) * (A J).energyNorm (x - x_prev) := by
  have hτ : 0 ≤ τ := (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans hstop
  exact energyNorm_sub_inVCycleStep_le_relResidualGamma M N sc hJ hH hx hτ
    ((div_le_iff₀ (norm_pos_iff.mpr hf₀)).mp hstop)

end RelativeResidualCriterion

/-! ### 5. Nontrivial Two-Level SPD Relative-Residual Witness -/

section Witness

private abbrev relResIdx : ℕ → Type | 0 => Fin 1 | _ + 1 => Fin 2

private instance relResIdxFintype : ∀ k, Fintype (relResIdx k)
  | 0 => inferInstanceAs (Fintype (Fin 1)) | _ + 1 => inferInstanceAs (Fintype (Fin 2))

private instance relResIdxDecEq : ∀ k, DecidableEq (relResIdx k)
  | 0 => inferInstanceAs (DecidableEq (Fin 1)) | _ + 1 => inferInstanceAs (DecidableEq (Fin 2))

private def relResP : ∀ k, Matrix (relResIdx (k + 1)) (relResIdx k) ℝ
  | 0 => Matrix.of fun _ _ ↦ 1 | _ + 1 => (1 : Matrix (Fin 2) (Fin 2) ℝ)

private def relResA1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else -1

private noncomputable def relResA : ∀ k, Matrix (relResIdx k) (relResIdx k) ℝ
  | 0 => Matrix.amgCoarseMatrix (relResP 0)ᵀ relResA1 (relResP 0) | _ + 1 => relResA1

private noncomputable def relResM : ∀ k, Matrix (relResIdx k) (relResIdx k) ℝ
  | 0 => 1 | _ + 1 => (1 / 3 : ℝ) • 1

private lemma relResA1_posDef : relResA1.PosDef := by
  have hHerm : relResA1.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [relResA1]
  refine PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  rw [show star x ⬝ᵥ (relResA1 *ᵥ x) = (x 0 - x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, relResA1, of_apply,
      ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0)]; ring]
  fin_cases i <;> simp at hi
  · nlinarith [sq_nonneg (x 0 - x 1), sq_pos_of_ne_zero hi, sq_nonneg (x 1)]
  · nlinarith [sq_nonneg (x 0 - x 1), sq_pos_of_ne_zero hi, sq_nonneg (x 0)]

/-- Concrete non-diagonal two-level SPD Galerkin witness (`I 0 = Fin 1`, `I 1 = Fin 2`,
`A₁ = [[2, -1], [-1, 2]]`) jointly inhabiting `IsGalerkinHierarchy 1 A P`, `(A 1) x = b`,
nonzero coarsest-level right-hand side `f₀ = vCycleCoarseRhs A P M 1 b x_prev ≠ 0`, a genuinely
inexact coarse solver `sc f₀ ≠ exactSolveCoarse (A 0) f₀`, and the guarded relative residual
stopping criterion `‖f₀ - A_0 (sc f₀)‖ / ‖f₀‖ ≤ τ` with `0 < relResidualGamma A P M 1 τ`. -/
theorem exists_relResidual_stopping_witness_fin_two :
    ∃ (I : ℕ → Type) (_ : ∀ k, Fintype (I k)) (_ : ∀ k, DecidableEq (I k))
      (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
      (M : ∀ k, Matrix (I k) (I k) ℝ)
      (sc : EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
      (b x x_prev : EuclideanSpace ℝ (I 1)) (τ : ℝ),
      IsGalerkinHierarchy 1 A P ∧ A 1 ≠ Matrix.diagonal (A 1).diag ∧
      (A 1).toEuclideanLin x = b ∧ vCycleCoarseRhs A P M 1 b x_prev ≠ 0 ∧
      sc (vCycleCoarseRhs A P M 1 b x_prev) ≠
        exactSolveCoarse (A 0) (vCycleCoarseRhs A P M 1 b x_prev) ∧
      ‖vCycleCoarseRhs A P M 1 b x_prev -
          (A 0).toEuclideanLin (sc (vCycleCoarseRhs A P M 1 b x_prev))‖ /
        ‖vCycleCoarseRhs A P M 1 b x_prev‖ ≤ τ ∧
      0 < relResidualGamma A P M 1 τ := by
  have hP0_inj : Function.Injective (relResP 0).mulVec := fun u v huv ↦ by
    have huv0 := congr_fun huv (0 : Fin 2)
    change (relResP 0 *ᵥ u) (0 : Fin 2) = (relResP 0 *ᵥ v) (0 : Fin 2) at huv0
    simp only [relResP, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, one_mul] at huv0
    funext j; fin_cases j; exact huv0
  have hH : IsGalerkinHierarchy 1 relResA relResP :=
    { posDef_finest := relResA1_posDef
      injective_prolongation := fun k hk ↦ (Nat.lt_one_iff.mp hk ▸ hP0_inj)
      galerkin_eq := fun k hk ↦ by obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; rfl }
  have hA1_nondiag : relResA 1 ≠ Matrix.diagonal (relResA 1).diag := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1; simp [relResA, relResA1] at h01
  let x : EuclideanSpace ℝ (relResIdx 1) := WithLp.toLp 2 ![1, 1]
  let b : EuclideanSpace ℝ (relResIdx 1) := (relResA 1).toEuclideanLin x
  let sc : EuclideanSpace ℝ (relResIdx 0) → EuclideanSpace ℝ (relResIdx 0) :=
    fun r ↦ (3 / 8 : ℝ) • r
  let f₀ := vCycleCoarseRhs relResA relResP relResM 1 b 0
  have hf₀_val : f₀.ofLp 0 = 4 / 3 := by
    have hf₀_eq : f₀ = (residualPropMatrix relResA relResP relResM 1).toEuclideanLin
        (b - (relResA 1).toEuclideanLin 0) :=
      vCycleCoarseRhs_eq_residualPropMatrix_mul relResA relResP relResM le_rfl b 0
    rw [hf₀_eq, residualPropMatrix_one, map_zero, sub_zero]
    change (((relResP 0)ᵀ * (1 - relResA 1 * relResM 1)) *ᵥ (relResA 1 *ᵥ ![1, 1])) 0 = 4 / 3
    simp only [relResP, relResA, relResA1, relResM, mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ↓reduceIte,
      (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hf₀_ne : f₀ ≠ 0 := fun h ↦ by
    have h0 : f₀.ofLp 0 = 0 := by rw [h]; rfl
    linarith
  have hA0_entry : relResA 0 0 0 = 2 := by
    change (Matrix.amgCoarseMatrix (relResP 0)ᵀ relResA1 (relResP 0)) 0 0 = 2
    simp only [amgCoarseMatrix_def, Matrix.mul_apply, Fin.sum_univ_two, relResP, relResA1,
      Matrix.transpose_apply, Matrix.of_apply, ↓reduceIte,
      (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0)]
    norm_num
  have hres_smul : f₀ - (relResA 0).toEuclideanLin (sc f₀) = (1 / 4 : ℝ) • f₀ := by
    apply WithLp.ofLp_injective 2; funext i; fin_cases i
    change f₀.ofLp 0 - (relResA 0 *ᵥ ((3 / 8 : ℝ) • f₀.ofLp)) 0 = (1 / 4 : ℝ) * f₀.ofLp 0
    simp only [mulVec, dotProduct, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, hA0_entry]; ring
  have hsc_ne : sc f₀ ≠ exactSolveCoarse (relResA 0) f₀ := fun h ↦ by
    have hex : (relResA 0).toEuclideanLin (exactSolveCoarse (relResA 0) f₀) = f₀ := by
      rw [exactSolveCoarse_apply]
      exact toEuclideanLin_inv_cancel (hH.isUnit_level 0 (Nat.zero_le 1)) f₀
    have hzero : f₀ - (relResA 0).toEuclideanLin (sc f₀) = 0 := by rw [h, hex, sub_self]
    rw [hres_smul, smul_eq_zero] at hzero; exact hzero.elim (by norm_num) hf₀_ne
  have hstop : ‖f₀ - (relResA 0).toEuclideanLin (sc f₀)‖ / ‖f₀‖ ≤ (1 / 4 : ℝ) := by
    rw [hres_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hf₀_ne)]
  have hgamma_pos : 0 < relResidualGamma relResA relResP relResM 1 (1 / 4 : ℝ) := by
    rw [relResidualGamma_def]
    have hT_pos : 0 < ‖residualPropMatrix relResA relResP relResM 1‖ :=
      pos_of_mul_pos_left (residualPropMatrix_mul_residual_norm_pos (J := 1) le_rfl hf₀_ne)
        (norm_nonneg _)
    have hNe0 : Nonempty (relResIdx 0) := inferInstanceAs (Nonempty (Fin 1))
    have hNe1 : Nonempty (relResIdx 1) := inferInstanceAs (Nonempty (Fin 2))
    have hA1_pos := Real.sqrt_pos.mpr hH.posDef_finest.l2_opNorm_pos
    have hA0_pos := Real.sqrt_pos.mpr (hH.posDef_level 0 (Nat.zero_le 1)).l2_opNorm_inv_pos
    positivity
  exact ⟨relResIdx, relResIdxFintype, relResIdxDecEq, relResA, relResP, relResM, sc,
    b, x, 0, 1 / 4, hH, hA1_nondiag, rfl, hf₀_ne, hsc_ne, hstop, hgamma_pos⟩

end Witness

end Papers.arxiv_2306_06182
