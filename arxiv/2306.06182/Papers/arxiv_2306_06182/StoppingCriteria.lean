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

public import Papers.arxiv_2306_06182.Convergence
public import Papers.arxiv_2306_06182.RelativeResidual

/-!
# Coarsest-Level Stopping Criteria and Finest-Level Error Control

Formalization of the multi-step convergence corollaries of Section 4 and all of Section 5
(computable absolute coarsest-level stopping criteria, over-approximation bounds, target accuracy
calibration, and residual-based coarsest-level error estimation) of Petr Vacek, Erin Carson, and
Kirk M. Soodhalter, *The Effect of Approximate Coarsest-Level Solves on the Convergence of
Multigrid V-Cycle Methods* (`arXiv:2306.06182v2`, *SIAM Journal on Scientific Computing*, 2024,
`doi:10.1137/23m1578255`), proved under standard Lean axioms.

## Main declarations

- **Section 4 multi-step relative-residual convergence**:
  `Papers.arxiv_2306_06182.energyNorm_exVCycleStep_sub_inVCycleStep_div_le_relResidualGamma`,
  `Papers.arxiv_2306_06182.energyNorm_sub_inVCycleIterate_le_relResidualGamma`,
  `Papers.arxiv_2306_06182.tendsto_inVCycleIterate_of_relResidual`.
- **Section 5 computable absolute stopping criteria & target calibration**:
  `Papers.arxiv_2306_06182.energyNorm_exVCycleIterate_sub_inVCycleIterate_le_of_estimator`,
  `Papers.arxiv_2306_06182.energyNorm_exVCycleIterate_sub_inVCycleIterate_le_div_one_sub`,
  `Papers.arxiv_2306_06182.energyNorm_sub_inVCycleIterate_le_add_theta_of_estimator`.
- **Residual-based coarsest-level error estimator & statement-discrepancy counterexample**:
  `Papers.arxiv_2306_06182.resErrorEstimator`,
  `Papers.arxiv_2306_06182.resErrorEstimator_def`,
  `Papers.arxiv_2306_06182.resErrorEstimator_nonneg`,
  `Papers.arxiv_2306_06182.coarse_error_le_resErrorEstimator`,
  `Papers.arxiv_2306_06182.energyNorm_exVCycleIterate_sub_le_of_resErrorEstimator`,
  `Papers.arxiv_2306_06182.energyNorm_sub_inVCycleIterate_le_theta_of_resErrorEstimator`,
  `Papers.arxiv_2306_06182.errata_eq_res_upper_bound_neg_half_counterexample`.

## Source correspondence

- `ex_article_current.tex` (`arXiv:2306.06182v2`):
  - Section `\label{sec:effects_rel_res}` combined with `\label{thm:oneV-cycle}`:
    `energyNorm_exVCycleStep_sub_inVCycleStep_div_le_relResidualGamma`,
    `energyNorm_sub_inVCycleIterate_le_relResidualGamma`,
    `tendsto_inVCycleIterate_of_relResidual`.
  - Section `\label{sec:new_stopping_criteria}`, `\label{eq:coarsest_level_eta_estimate}`,
    `\label{eq:computable_absolute_stopping_crit}`, `\label{eq:rel_diff_abs_stop_E_norm}`:
    `energyNorm_exVCycleIterate_sub_inVCycleIterate_le_of_estimator`.
  - `\label{eq:rel_diff_abs_stop}` & target tolerance calibration $\epsilon = (1 - \alpha)\theta$:
    `energyNorm_exVCycleIterate_sub_inVCycleIterate_le_div_one_sub`,
    `energyNorm_sub_inVCycleIterate_le_add_theta_of_estimator`.
  - `\label{eq:res_upper_bound}` (repaired exponent $+1/2$ & counterexample for printed $-1/2$):
    `resErrorEstimator`, `coarse_error_le_resErrorEstimator`,
    `energyNorm_exVCycleIterate_sub_le_of_resErrorEstimator`,
    `energyNorm_sub_inVCycleIterate_le_theta_of_resErrorEstimator`,
    `errata_eq_res_upper_bound_neg_half_counterexample`.

## Formalization notes

In Section 5, equation `\label{eq:res_upper_bound}` (`ex_article_current.tex` line 640 in
`arXiv:2306.06182v2`), rearranging `\label{eq:error_A_norm_by_residual_Eucl_norm_bound_upper}`
($\|\mathbf{A}_0^{-1}\|^{-1/2} \|\vec{v}_0 - \vec{v}_{0,\mathrm{in}}\|_{\mathbf{A}_0} \le
\|\vec{f}_0 - \mathbf{A}_0 \vec{v}_{0,\mathrm{in}}\|$) into an upper bound on
$\|\vec{v}_0 - \vec{v}_{0,\mathrm{in}}\|_{\mathbf{A}_0}$ requires exponent $+1/2$, namely
$\eta(\vec{v}_{0,\mathrm{in}}) = \|\mathbf{A}_0^{-1}\|^{1/2}
\|\vec{f}_0 - \mathbf{A}_0 \vec{v}_{0,\mathrm{in}}\|$, rather than the printed exponent $-1/2$.
Both `resErrorEstimator` (with exponent $+1/2$) and a concrete two-level SPD Galerkin V-cycle
counterexample (`errata_eq_res_upper_bound_neg_half_counterexample`) showing that exponent $-1/2$
need not satisfy either `\label{eq:coarsest_level_eta_estimate}` or
`\label{eq:rel_diff_abs_stop_E_norm}` when $\|\mathbf{A}_0^{-1}\| > 1$ are formalized below.
-/

@[expose] public section

namespace Papers.arxiv_2306_06182

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Multi-Step Convergence under Relative Residual Stopping Criterion -/

section RelativeResidualConvergence

variable {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]

/-- Guarded single-step relative discrepancy ratio bound under the coarsest-level relative
residual stopping criterion `‖f₀ - A_0 (sc f₀)‖ / ‖f₀‖ ≤ τ` with `f₀ ≠ 0`. -/
theorem energyNorm_exVCycleStep_sub_inVCycleStep_div_le_relResidualGamma
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (sc : EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    {J : ℕ} (hJ : 1 ≤ J) (hH : IsGalerkinHierarchy J A P)
    {b x x_prev : EuclideanSpace ℝ (I J)} (hx : (A J).toEuclideanLin x = b)
    {τ : ℝ} (hf₀ : vCycleCoarseRhs A P M J b x_prev ≠ 0)
    (hstop : ‖vCycleCoarseRhs A P M J b x_prev -
        (A 0).toEuclideanLin (sc (vCycleCoarseRhs A P M J b x_prev))‖ /
      ‖vCycleCoarseRhs A P M J b x_prev‖ ≤ τ) :
    (A J).energyNorm (exVCycleStep A P M N J b x_prev - vCycleStep A P M N sc J b x_prev) /
        (A J).energyNorm (x - x_prev) ≤
      twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) *
        relResidualGamma A P M J τ := by
  have hx_ne : x_prev ≠ x := by
    rintro rfl
    apply hf₀
    rw [vCycleCoarseRhs_eq_residualPropMatrix_mul A P M hJ b x_prev, hx, sub_self, map_zero]
  exact energyNorm_exVCycleStep_sub_vCycleStep_div_le_of_rel A P M N sc
    (hH.posDef_level 0 (Nat.zero_le J)) hH.posDef_finest hx_ne
    (coarse_error_energyNorm_le_relResidualGamma_of_div_le hJ hH hx hf₀ hstop)

/-- Multi-step geometric `A J`-energy error bound when every coarsest-level solve satisfies the
scale-cleared relative residual stopping criterion `‖f₀ - A_0 (scSeq (k + 1) f₀)‖ ≤ τ * ‖f₀‖`. -/
theorem energyNorm_sub_inVCycleIterate_le_relResidualGamma
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (scSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    {J : ℕ} (hJ : 1 ≤ J) (hH : IsGalerkinHierarchy J A P)
    {b x x₀ : EuclideanSpace ℝ (I J)} (hx : (A J).toEuclideanLin x = b)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hstop : ∀ k : ℕ,
      ‖inVCycleCoarseRhs A P M N scSeq J b x₀ k -
          (A 0).toEuclideanLin (scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x₀ k))‖ ≤
        τ * ‖inVCycleCoarseRhs A P M N scSeq J b x₀ k‖) (n : ℕ) :
    (A J).energyNorm (x - inVCycleIterate A P M N scSeq J b x₀ n) ≤
      (twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) +
        twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) *
          relResidualGamma A P M J τ) ^ n *
        (A J).energyNorm (x - x₀) :=
  energyNorm_sub_inVCycleIterate_le_of_rel hH M N scSeq hx
    (relResidualGamma_nonneg A P M J hτ)
    (fun k ↦ coarse_error_energyNorm_le_relResidualGamma hJ hH hx hτ (hstop k)) n

/-- Convergence of `inVCycleIterate` to the exact solution `x` when every coarsest-level solve
satisfies `‖f₀ - A_0 (scSeq (k + 1) f₀)‖ ≤ τ * ‖f₀‖` with
`‖E_J‖_{A_J} + ‖S_J‖_{A_0, A_J} * relResidualGamma A P M J τ < 1`. -/
theorem tendsto_inVCycleIterate_of_relResidual
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (scSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    {J : ℕ} (hJ : 1 ≤ J) (hH : IsGalerkinHierarchy J A P)
    {b x x₀ : EuclideanSpace ℝ (I J)} (hx : (A J).toEuclideanLin x = b)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hcontr : twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) +
      twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) *
        relResidualGamma A P M J τ < 1)
    (hstop : ∀ k : ℕ,
      ‖inVCycleCoarseRhs A P M N scSeq J b x₀ k -
          (A 0).toEuclideanLin (scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x₀ k))‖ ≤
        τ * ‖inVCycleCoarseRhs A P M N scSeq J b x₀ k‖) :
    Filter.Tendsto (inVCycleIterate A P M N scSeq J b x₀) Filter.atTop (nhds x) :=
  tendsto_inVCycleIterate_of_rel hH M N scSeq hx
    (relResidualGamma_nonneg A P M J hτ) hcontr
    (fun k ↦ coarse_error_energyNorm_le_relResidualGamma hJ hH hx hτ (hstop k))

end RelativeResidualConvergence

/-! ### 2. Computable Absolute Coarsest-Level Stopping Criteria and Target Calibration -/

section AbsoluteStoppingCriteria

variable {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]

/-- Computable absolute coarsest-level stopping criterion bound: if `η k` upper-bounds the
`A 0`-energy error of the `(k + 1)`-th coarsest-level solve and satisfies `η k ≤ ε` (`0 ≤ ε`) for
all `k < n`, then on any Galerkin hierarchy with admissible post-smoothers and `‖E_J‖_{A_J} < 1`,
`‖x^{(n)}_{ex} - x^{(n)}_{in}‖_{A_J} ≤ ε / (1 - ‖E_J‖_{A_J})`. -/
theorem energyNorm_exVCycleIterate_sub_inVCycleIterate_le_of_estimator
    {J : ℕ} {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (hH : IsGalerkinHierarchy J A P) (M : ∀ k, Matrix (I k) (I k) ℝ)
    {N : ∀ k, Matrix (I k) (I k) ℝ} (hN : ∀ k < J, IsAdmissibleSmoother (A (k + 1)) (N (k + 1)))
    (hE : twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) < 1)
    (scSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    (η : ℕ → EuclideanSpace ℝ (I 0) → ℝ) (b x₀ : EuclideanSpace ℝ (I J))
    {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hη_upper : ∀ k < n,
      (A 0).energyNorm (exactSolveCoarse (A 0) (inVCycleCoarseRhs A P M N scSeq J b x₀ k) -
        scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x₀ k)) ≤
        η k (scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x₀ k)))
    (hstop : ∀ k < n, η k (scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x₀ k)) ≤ ε) :
    (A J).energyNorm (exVCycleIterate A P M N J b x₀ n -
      inVCycleIterate A P M N scSeq J b x₀ n) ≤
      ε / (1 - twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J)) := by
  have habs : ∀ k < n,
      (A 0).energyNorm (exactSolveCoarse (A 0) (inVCycleCoarseRhs A P M N scSeq J b x₀ k) -
        scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x₀ k)) ≤ ε :=
    fun k hk ↦ (hη_upper k hk).trans (hstop k hk)
  have hS_le : twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) ≤ 1 :=
    energyOpNorm_coarseErrorPropMatrix_le_one hH hN
  have hpos :
      0 < 1 - twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) := sub_pos.mpr hE
  refine (energyNorm_exVCycleIterate_sub_inVCycleIterate_le_of_abs
    hH M N hE scSeq b x₀ hε habs).trans ?_
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hS_le hε).trans_eq (mul_one ε)) hpos.le

/-- Over-approximation bound when `‖E_J‖_{A_J} ≤ α < 1` (including `‖E_J‖_{A_J} < α < 1`):
`‖x^{(n)}_{ex} - x^{(n)}_{in}‖_{A_J} ≤ ε / (1 - α)`. -/
theorem energyNorm_exVCycleIterate_sub_inVCycleIterate_le_div_one_sub
    {J : ℕ} {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (hH : IsGalerkinHierarchy J A P) (M : ∀ k, Matrix (I k) (I k) ℝ)
    {N : ∀ k, Matrix (I k) (I k) ℝ} (hN : ∀ k < J, IsAdmissibleSmoother (A (k + 1)) (N (k + 1)))
    {α : ℝ} (hEα : twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) ≤ α)
    (hα1 : α < 1)
    (scSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    (η : ℕ → EuclideanSpace ℝ (I 0) → ℝ) (b x₀ : EuclideanSpace ℝ (I J))
    {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hη_upper : ∀ k < n,
      (A 0).energyNorm (exactSolveCoarse (A 0) (inVCycleCoarseRhs A P M N scSeq J b x₀ k) -
        scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x₀ k)) ≤
        η k (scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x₀ k)))
    (hstop : ∀ k < n, η k (scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x₀ k)) ≤ ε) :
    (A J).energyNorm (exVCycleIterate A P M N J b x₀ n -
      inVCycleIterate A P M N scSeq J b x₀ n) ≤ ε / (1 - α) := by
  have hE1 : twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) < 1 :=
    lt_of_le_of_lt hEα hα1
  refine (energyNorm_exVCycleIterate_sub_inVCycleIterate_le_of_estimator
    hH M hN hE1 scSeq η b x₀ hε hη_upper hstop).trans ?_
  exact div_le_div_of_nonneg_left hε (sub_pos.mpr hα1) (sub_le_sub_left hEα 1)

/-- Target finest-level accuracy calibration `ε = (1 - α) * θ` (`‖E_J‖_{A_J} ≤ α < 1`, `0 ≤ θ`):
stopping each coarsest-level solve once `η k ≤ (1 - α) * θ` guarantees both
`‖x^{(n)}_{ex} - x^{(n)}_{in}‖_{A_J} ≤ θ` and
`‖x - x^{(n)}_{in}‖_{A_J} ≤ ‖x - x^{(n)}_{ex}‖_{A_J} + θ`. -/
theorem energyNorm_sub_inVCycleIterate_le_add_theta_of_estimator
    {J : ℕ} {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (hH : IsGalerkinHierarchy J A P) (M : ∀ k, Matrix (I k) (I k) ℝ)
    {N : ∀ k, Matrix (I k) (I k) ℝ} (hN : ∀ k < J, IsAdmissibleSmoother (A (k + 1)) (N (k + 1)))
    {α : ℝ} (hEα : twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) ≤ α)
    (hα1 : α < 1)
    (scSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    (η : ℕ → EuclideanSpace ℝ (I 0) → ℝ) (b x x₀ : EuclideanSpace ℝ (I J))
    {n : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (hη_upper : ∀ k < n,
      (A 0).energyNorm (exactSolveCoarse (A 0) (inVCycleCoarseRhs A P M N scSeq J b x₀ k) -
        scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x₀ k)) ≤
        η k (scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x₀ k)))
    (hstop : ∀ k < n,
      η k (scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x₀ k)) ≤ (1 - α) * θ) :
    (A J).energyNorm (exVCycleIterate A P M N J b x₀ n -
        inVCycleIterate A P M N scSeq J b x₀ n) ≤ θ ∧
      (A J).energyNorm (x - inVCycleIterate A P M N scSeq J b x₀ n) ≤
        (A J).energyNorm (x - exVCycleIterate A P M N J b x₀ n) + θ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hdiff :
      (A J).energyNorm (exVCycleIterate A P M N J b x₀ n -
        inVCycleIterate A P M N scSeq J b x₀ n) ≤ θ := by
    refine (energyNorm_exVCycleIterate_sub_inVCycleIterate_le_div_one_sub
      hH M hN hEα hα1 scSeq η b x₀ (mul_nonneg h1α.le hθ) hη_upper hstop).trans_eq ?_
    exact mul_div_cancel_left₀ θ h1α.ne'
  refine ⟨hdiff, ?_⟩
  rw [show x - inVCycleIterate A P M N scSeq J b x₀ n =
    (x - exVCycleIterate A P M N J b x₀ n) +
      (exVCycleIterate A P M N J b x₀ n - inVCycleIterate A P M N scSeq J b x₀ n) by abel]
  exact (energyNorm_add_le hH.posDef_finest _ _).trans (add_le_add le_rfl hdiff)

end AbsoluteStoppingCriteria

/-! ### 3. Residual-Based Error Estimator and Repaired Exponent Analysis -/

section ResidualErrorEstimator

/-- Residual-based upper-bound estimator `‖A₀⁻¹‖^{1/2} * ‖f₀ - A₀ v‖` on the `A₀`-energy norm of
the coarsest-level error `A₀⁻¹ f₀ - v` (repaired `+1/2` exponent on `‖A₀⁻¹‖`). -/
noncomputable def resErrorEstimator {n : Type*} [Fintype n] [DecidableEq n]
    (A₀ : Matrix n n ℝ) (f₀ v : EuclideanSpace ℝ n) : ℝ :=
  Real.sqrt ‖A₀⁻¹‖ * ‖f₀ - A₀.toEuclideanLin v‖

/-- Definitional expansion of `resErrorEstimator`. -/
theorem resErrorEstimator_def {n : Type*} [Fintype n] [DecidableEq n]
    (A₀ : Matrix n n ℝ) (f₀ v : EuclideanSpace ℝ n) :
    resErrorEstimator A₀ f₀ v = Real.sqrt ‖A₀⁻¹‖ * ‖f₀ - A₀.toEuclideanLin v‖ := rfl

/-- `resErrorEstimator` is always nonnegative. -/
theorem resErrorEstimator_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (A₀ : Matrix n n ℝ) (f₀ v : EuclideanSpace ℝ n) :
    0 ≤ resErrorEstimator A₀ f₀ v :=
  mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

/-- For symmetric positive definite `A₀`, `resErrorEstimator A₀ f₀ v` upper-bounds the `A₀`-energy
error `‖exactSolveCoarse A₀ f₀ - v‖_{A₀}`. -/
theorem coarse_error_le_resErrorEstimator {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ : Matrix n n ℝ} (hA₀ : A₀.PosDef) (f₀ v : EuclideanSpace ℝ n) :
    A₀.energyNorm (exactSolveCoarse A₀ f₀ - v) ≤ resErrorEstimator A₀ f₀ v := by
  have hsol : A₀.toEuclideanLin (exactSolveCoarse A₀ f₀) = f₀ := by
    rw [exactSolveCoarse_apply]
    exact WithLp.ofLp_injective 2 (by
      change A₀ *ᵥ (A₀⁻¹ *ᵥ f₀.ofLp) = f₀.ofLp
      rw [mulVec_mulVec, mul_nonsing_inv A₀ (A₀.isUnit_iff_isUnit_det.mp hA₀.isUnit),
        one_mulVec])
  calc A₀.energyNorm (exactSolveCoarse A₀ f₀ - v)
      ≤ Real.sqrt ‖A₀⁻¹‖ * ‖A₀.toEuclideanLin (exactSolveCoarse A₀ f₀ - v)‖ :=
        hA₀.energyNorm_le_sqrt_l2_opNorm_inv_mul_norm _
    _ = resErrorEstimator A₀ f₀ v := by
        rw [map_sub, hsol, resErrorEstimator_def]

/-- Multi-step difference bound `‖x^{(n)}_{ex} - x^{(n)}_{in}‖_{A_J} ≤ ε / (1 - ‖E_J‖_{A_J})`
when every coarsest-level solve satisfies `resErrorEstimator (A 0) f₀ v ≤ ε`. -/
theorem energyNorm_exVCycleIterate_sub_le_of_resErrorEstimator
    {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    {J : ℕ} {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (hH : IsGalerkinHierarchy J A P) (M : ∀ k, Matrix (I k) (I k) ℝ)
    {N : ∀ k, Matrix (I k) (I k) ℝ} (hN : ∀ k < J, IsAdmissibleSmoother (A (k + 1)) (N (k + 1)))
    (hE : twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) < 1)
    (scSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    (b x₀ : EuclideanSpace ℝ (I J)) {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hstop : ∀ k < n,
      resErrorEstimator (A 0) (inVCycleCoarseRhs A P M N scSeq J b x₀ k)
        (scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x₀ k)) ≤ ε) :
    (A J).energyNorm (exVCycleIterate A P M N J b x₀ n -
      inVCycleIterate A P M N scSeq J b x₀ n) ≤
      ε / (1 - twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J)) :=
  energyNorm_exVCycleIterate_sub_inVCycleIterate_le_of_estimator hH M hN hE scSeq
    (fun k v ↦ resErrorEstimator (A 0) (inVCycleCoarseRhs A P M N scSeq J b x₀ k) v)
    b x₀ hε
    (fun _ _ ↦ coarse_error_le_resErrorEstimator (hH.posDef_level 0 (Nat.zero_le J)) _ _)
    hstop

/-- Target finest-level accuracy calibration `ε = (1 - α) * θ` specialized to
`resErrorEstimator`. -/
theorem energyNorm_sub_inVCycleIterate_le_theta_of_resErrorEstimator
    {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    {J : ℕ} {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (hH : IsGalerkinHierarchy J A P) (M : ∀ k, Matrix (I k) (I k) ℝ)
    {N : ∀ k, Matrix (I k) (I k) ℝ} (hN : ∀ k < J, IsAdmissibleSmoother (A (k + 1)) (N (k + 1)))
    {α : ℝ} (hEα : twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) ≤ α)
    (hα1 : α < 1)
    (scSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    (b x x₀ : EuclideanSpace ℝ (I J)) {n : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (hstop : ∀ k < n,
      resErrorEstimator (A 0) (inVCycleCoarseRhs A P M N scSeq J b x₀ k)
        (scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x₀ k)) ≤ (1 - α) * θ) :
    (A J).energyNorm (exVCycleIterate A P M N J b x₀ n -
        inVCycleIterate A P M N scSeq J b x₀ n) ≤ θ ∧
      (A J).energyNorm (x - inVCycleIterate A P M N scSeq J b x₀ n) ≤
        (A J).energyNorm (x - exVCycleIterate A P M N J b x₀ n) + θ :=
  energyNorm_sub_inVCycleIterate_le_add_theta_of_estimator hH M hN hEα hα1 scSeq
    (fun k v ↦ resErrorEstimator (A 0) (inVCycleCoarseRhs A P M N scSeq J b x₀ k) v)
    b x x₀ hθ
    (fun _ _ ↦ coarse_error_le_resErrorEstimator (hH.posDef_level 0 (Nat.zero_le J)) _ _)
    hstop

end ResidualErrorEstimator

/-! ### 4. Counterexample for the Printed `-1/2` Exponent in `res_upper_bound` -/

section ResUpperBoundCounterexample

private abbrev resErrIdx : ℕ → Type
  | 0 => Fin 1
  | _ + 1 => Fin 2

private instance resErrIdxFintype : ∀ k, Fintype (resErrIdx k)
  | 0 => inferInstanceAs (Fintype (Fin 1))
  | _ + 1 => inferInstanceAs (Fintype (Fin 2))

private instance resErrIdxDecEq : ∀ k, DecidableEq (resErrIdx k)
  | 0 => inferInstanceAs (DecidableEq (Fin 1))
  | _ + 1 => inferInstanceAs (DecidableEq (Fin 2))

private def resErrP : ∀ k, Matrix (resErrIdx (k + 1)) (resErrIdx k) ℝ
  | 0 => Matrix.of fun _ _ ↦ 1
  | _ + 1 => 1

private noncomputable def resErrA1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 / 4 else -1 / 8

private noncomputable def resErrA : ∀ k, Matrix (resErrIdx k) (resErrIdx k) ℝ
  | 0 => Matrix.amgCoarseMatrix (resErrP 0)ᵀ resErrA1 (resErrP 0)
  | _ + 1 => resErrA1

private noncomputable def resErrM : ∀ k, Matrix (resErrIdx k) (resErrIdx k) ℝ
  | 0 => 1
  | _ + 1 => (8 / 3 : ℝ) • 1

private lemma resErrA1_posDef : resErrA1.PosDef := by
  have hHerm : resErrA1.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [resErrA1]
  refine PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  rw [show star x ⬝ᵥ (resErrA1 *ᵥ x) =
      (1 / 8 : ℝ) * ((x 0 - x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2) by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, resErrA1, of_apply,
      ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0)]
    ring]
  rcases hne with h0 | h1
  · nlinarith [sq_nonneg (x 0 - x 1), sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
  · nlinarith [sq_nonneg (x 0 - x 1), sq_pos_of_ne_zero h1, sq_nonneg (x 0)]

/-- Concrete non-diagonal two-level SPD Galerkin V-cycle counterexample (`I 0 = Fin 1`,
`I 1 = Fin 2`, `A₁ = [[1/4, -1/8], [-1/8, 1/4]]`, `P₀ = [1, 1]ᵀ`, `A₀ = [[1/4]]`, contractive
damped Jacobi smoothers `M₁ = N₁ = (8/3) • I` with `‖E₁‖_{A₁} = 0 < 1`): at `b = [3/4, 3/4]ᵀ`,
`x₀ = 0`, and `scSeq _ _ = 0` (`n = 1`, `ε = 1 / 2`), the printed `-1/2` formula
`(Real.sqrt ‖(A 0)⁻¹‖)⁻¹ * ‖f₀ - A_0 v_{0,in}‖ = 1 / 2 ≤ ε` satisfies the stopping inequality,
yet both the coarsest-level error bound (`‖v_0 - v_{0,in}‖_{A_0} = 2 > 1 / 2`) and the resulting
finest-level iterate-difference bound (`‖x^{(1)}_{ex} - x^{(1)}_{in}‖_{A_1} = 4 / 3 > 1 / 2 =
ε / (1 - ‖E₁‖_{A₁})`) fail, whereas `resErrorEstimator` (`+1/2` exponent) equals `2` and satisfies
both bounds. -/
theorem errata_eq_res_upper_bound_neg_half_counterexample :
    ∃ (I : ℕ → Type) (_ : ∀ k, Fintype (I k)) (_ : ∀ k, DecidableEq (I k))
      (_ : Nonempty (I 0))
      (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
      (M : ∀ k, Matrix (I k) (I k) ℝ)
      (scSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
      (b x₀ : EuclideanSpace ℝ (I 1)) (ε : ℝ),
      IsGalerkinHierarchy 1 A P ∧
      IsContractiveSmoother (A 1) (M 1) ∧
      twoMetricEnergyOpNorm (A 1) (A 1) (exVCycleErrorMatrix A P M M 1) < 1 ∧
      0 < ε ∧
      let f₀ := inVCycleCoarseRhs A P M M scSeq 1 b x₀ 0
      let v_in := scSeq 1 f₀
      let η_neg := (Real.sqrt ‖(A 0)⁻¹‖)⁻¹ * ‖f₀ - (A 0).toEuclideanLin v_in‖
      η_neg ≤ ε ∧
      ¬ ((A 0).energyNorm (exactSolveCoarse (A 0) f₀ - v_in) ≤ η_neg) ∧
      ¬ ((A 1).energyNorm (exVCycleIterate A P M M 1 b x₀ 1 -
          inVCycleIterate A P M M scSeq 1 b x₀ 1) ≤
          ε / (1 - twoMetricEnergyOpNorm (A 1) (A 1) (exVCycleErrorMatrix A P M M 1))) ∧
      (A 0).energyNorm (exactSolveCoarse (A 0) f₀ - v_in) ≤ resErrorEstimator (A 0) f₀ v_in := by
  have hP0_inj : Function.Injective (resErrP 0).mulVec := fun u v huv ↦ by
    have huv0 := congr_fun huv (0 : Fin 2)
    change (resErrP 0 *ᵥ u) (0 : Fin 2) = (resErrP 0 *ᵥ v) (0 : Fin 2) at huv0
    simp only [resErrP, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, one_mul] at huv0
    funext j; fin_cases j; exact huv0
  have hH : IsGalerkinHierarchy 1 resErrA resErrP :=
    { posDef_finest := resErrA1_posDef
      injective_prolongation := fun k hk ↦ by
        obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact hP0_inj
      galerkin_eq := fun k hk ↦ by
        obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; rfl }
  have hM1_unit : IsUnit (resErrM 1) := by
    refine isUnit_iff_exists_inv.mpr ⟨(3 / 8 : ℝ) • 1, ?_⟩
    change ((8 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ((3 / 8 : ℝ) • 1) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]; norm_num
  have hM1_norm :
      twoMetricEnergyOpNorm (resErrA 1) (resErrA 1) (1 - resErrM 1 * resErrA 1) < 1 := by
    change twoMetricEnergyOpNorm resErrA1 resErrA1 (1 - ((8 / 3 : ℝ) • 1) * resErrA1) < 1
    have hle :
        twoMetricEnergyOpNorm resErrA1 resErrA1 (1 - ((8 / 3 : ℝ) • 1) * resErrA1) ≤ 2 / 3 := by
      refine (resErrA1_posDef.twoMetricEnergyOpNorm_le_iff resErrA1_posDef _ (by norm_num)).mpr
        fun v ↦ ?_
      rw [energyNorm_def, energyNorm_def]
      have hlhs : RCLike.re ⟪((1 - ((8 / 3 : ℝ) • 1) * resErrA1).toEuclideanLin v),
          resErrA1.toEuclideanLin ((1 - ((8 / 3 : ℝ) • 1) * resErrA1).toEuclideanLin v)⟫_ℝ =
          (1 / 36 : ℝ) * (v 0 + v 1) ^ 2 := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, RCLike.re_to_real]
        change (resErrA1 *ᵥ ((1 - ((8 / 3 : ℝ) • 1) * resErrA1) *ᵥ v.ofLp)) ⬝ᵥ
            ((1 - ((8 / 3 : ℝ) • 1) * resErrA1) *ᵥ v.ofLp) = (1 / 36 : ℝ) * (v 0 + v 1) ^ 2
        simp only [dotProduct, mulVec, Fin.sum_univ_two, resErrA1, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul,
          ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0)]
        ring
      have hrhs : RCLike.re ⟪v, resErrA1.toEuclideanLin v⟫_ℝ =
          (1 / 16 : ℝ) * (v 0 + v 1) ^ 2 + (3 / 16 : ℝ) * (v 0 - v 1) ^ 2 := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, RCLike.re_to_real]
        change (resErrA1 *ᵥ v.ofLp) ⬝ᵥ v.ofLp =
            (1 / 16 : ℝ) * (v 0 + v 1) ^ 2 + (3 / 16 : ℝ) * (v 0 - v 1) ^ 2
        simp only [dotProduct, mulVec, Fin.sum_univ_two, resErrA1, Matrix.of_apply,
          ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0)]
        ring
      rw [hlhs, hrhs]
      have hsq : (1 / 36 : ℝ) * (v 0 + v 1) ^ 2 ≤
          (2 / 3 : ℝ) ^ 2 *
            ((1 / 16 : ℝ) * (v 0 + v 1) ^ 2 + (3 / 16 : ℝ) * (v 0 - v 1) ^ 2) := by
        nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0 + v 1)]
      calc Real.sqrt ((1 / 36 : ℝ) * (v 0 + v 1) ^ 2)
          ≤ Real.sqrt ((2 / 3 : ℝ) ^ 2 *
              ((1 / 16 : ℝ) * (v 0 + v 1) ^ 2 + (3 / 16 : ℝ) * (v 0 - v 1) ^ 2)) :=
            Real.sqrt_le_sqrt hsq
        _ = (2 / 3 : ℝ) *
              Real.sqrt ((1 / 16 : ℝ) * (v 0 + v 1) ^ 2 + (3 / 16 : ℝ) * (v 0 - v 1) ^ 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    exact lt_of_le_of_lt hle (by norm_num)
  have hCS : IsContractiveSmoother (resErrA 1) (resErrM 1) := ⟨hM1_unit, hM1_norm⟩
  have hA0_eq : resErrA 0 = Matrix.diagonal (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j
    simp [resErrA, amgCoarseMatrix_def, resErrP, resErrA1, Matrix.mul_apply,
      Function.swap, Fin.sum_univ_two]
    norm_num
  have hA0_inv : (resErrA 0)⁻¹ = Matrix.diagonal (fun _ : Fin 1 ↦ (4 : ℝ)) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hA0_eq, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i; fin_cases j; simp
  have hA0_inv_norm : ‖(resErrA 0)⁻¹‖ = 4 := by
    rw [hA0_inv, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ ↦ by norm_num) ?_
    simp
  have hE_eq_zero : exVCycleErrorMatrix resErrA resErrP resErrM resErrM 1 = 0 := by
    rw [exVCycleErrorMatrix_one, hA0_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [resErrA, resErrA1, resErrP, resErrM, Matrix.mul_apply, Function.swap,
        Fin.sum_univ_two] <;>
      norm_num
  have hE_norm_zero :
      twoMetricEnergyOpNorm (resErrA 1) (resErrA 1)
        (exVCycleErrorMatrix resErrA resErrP resErrM resErrM 1) = 0 := by
    rw [hE_eq_zero, twoMetricEnergyOpNorm_zero_right]
  let b : EuclideanSpace ℝ (resErrIdx 1) := WithLp.toLp 2 ![(3 / 4 : ℝ), (3 / 4 : ℝ)]
  let x₀ : EuclideanSpace ℝ (resErrIdx 1) := 0
  let scSeq : ℕ → EuclideanSpace ℝ (resErrIdx 0) → EuclideanSpace ℝ (resErrIdx 0) :=
    fun _ _ ↦ 0
  have hf₀_eq : inVCycleCoarseRhs resErrA resErrP resErrM resErrM scSeq 1 b x₀ 0 =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    rw [inVCycleCoarseRhs_zero,
      vCycleCoarseRhs_eq_residualPropMatrix_mul resErrA resErrP resErrM le_rfl b x₀]
    simp only [x₀, map_zero, sub_zero, residualPropMatrix_one]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i
    change (((resErrP 0)ᵀ * (1 - resErrA 1 * resErrM 1)) *ᵥ b.ofLp) 0 = 1
    simp [resErrP, resErrA, resErrA1, resErrM, mulVec, dotProduct, Matrix.mul_apply,
      Function.swap, Fin.sum_univ_two, b]
    norm_num
  have hf₀_norm :
      ‖inVCycleCoarseRhs resErrA resErrP resErrM resErrM scSeq 1 b x₀ 0 -
        (resErrA 0).toEuclideanLin (scSeq 1
          (inVCycleCoarseRhs resErrA resErrP resErrM resErrM scSeq 1 b x₀ 0))‖ = 1 := by
    simp only [scSeq, map_zero, sub_zero, hf₀_eq]
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hv₀_err :
      (resErrA 0).energyNorm
        (exactSolveCoarse (resErrA 0)
          (inVCycleCoarseRhs resErrA resErrP resErrM resErrM scSeq 1 b x₀ 0) -
          scSeq 1 (inVCycleCoarseRhs resErrA resErrP resErrM resErrM scSeq 1 b x₀ 0)) = 2 := by
    simp only [scSeq, sub_zero, hf₀_eq, exactSolveCoarse_apply, energyNorm_def,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, RCLike.re_to_real]
    have hvec : ((resErrA 0)⁻¹.toEuclideanLin (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))).ofLp =
        fun _ : Fin 1 ↦ (4 : ℝ) := by
      change (resErrA 0)⁻¹ *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = fun _ : Fin 1 ↦ (4 : ℝ)
      rw [hA0_inv]; ext i; fin_cases i; simp [mulVec, dotProduct]
    change Real.sqrt
      (((resErrA 0) *ᵥ
          ((resErrA 0)⁻¹.toEuclideanLin (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))).ofLp) ⬝ᵥ
        ((resErrA 0)⁻¹.toEuclideanLin (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))).ofLp) = 2
    rw [show ((resErrA 0) *ᵥ
          ((resErrA 0)⁻¹.toEuclideanLin (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))).ofLp) ⬝ᵥ
        ((resErrA 0)⁻¹.toEuclideanLin (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))).ofLp = 4 by
      rw [hvec, hA0_eq]; simp [mulVec, dotProduct]]
    exact hsqrt4
  have hdiff_iter :
      (resErrA 1).energyNorm
        (exVCycleIterate resErrA resErrP resErrM resErrM 1 b x₀ 1 -
          inVCycleIterate resErrA resErrP resErrM resErrM scSeq 1 b x₀ 1) = 4 / 3 := by
    simp only [exVCycleIterate_succ, exVCycleIterate_zero, inVCycleIterate_succ,
      inVCycleIterate_zero, exVCycleStep_sub_vCycleStep, x₀, scSeq, sub_zero]
    have hf₀_step : vCycleCoarseRhs resErrA resErrP resErrM 1 b 0 =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      simpa [inVCycleCoarseRhs_zero, x₀] using hf₀_eq
    rw [hf₀_step, exactSolveCoarse_apply, energyNorm_def,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, RCLike.re_to_real]
    let w := (coarseErrorPropMatrix resErrA resErrP resErrM 1).toEuclideanLin
      ((resErrA 0)⁻¹.toEuclideanLin (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)))
    have hw : w.ofLp = ![(8 / 3 : ℝ), (8 / 3 : ℝ)] := by
      change coarseErrorPropMatrix resErrA resErrP resErrM 1 *ᵥ
        ((resErrA 0)⁻¹ *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ))) = ![(8 / 3 : ℝ), (8 / 3 : ℝ)]
      rw [coarseErrorPropMatrix_one, hA0_inv]
      ext i; fin_cases i <;>
        simp [resErrA, resErrA1, resErrP, resErrM, mulVec, dotProduct, Matrix.mul_apply,
          Fin.sum_univ_two] <;>
        norm_num
    change Real.sqrt ((resErrA 1 *ᵥ w.ofLp) ⬝ᵥ w.ofLp) = 4 / 3
    rw [show (resErrA 1 *ᵥ w.ofLp) ⬝ᵥ w.ofLp = (4 / 3 : ℝ) ^ 2 by
      rw [hw]; simp [resErrA, resErrA1, mulVec, dotProduct, Fin.sum_univ_two]; norm_num,
      Real.sqrt_sq (by norm_num)]
  let hNe : Nonempty (resErrIdx 0) := inferInstanceAs (Nonempty (Fin 1))
  refine ⟨resErrIdx, resErrIdxFintype, resErrIdxDecEq, hNe, resErrA, resErrP, resErrM,
    scSeq, b, x₀, (1 / 2 : ℝ), hH, hCS, ?_, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [hE_norm_zero]; norm_num
  · rw [hA0_inv_norm, hf₀_norm, hsqrt4]
    norm_num
  · rw [hv₀_err, hA0_inv_norm, hf₀_norm, hsqrt4]
    norm_num
  · rw [hdiff_iter, hE_norm_zero]
    norm_num
  · exact coarse_error_le_resErrorEstimator (hH.posDef_level 0 (Nat.zero_le 1)) _ _

end ResUpperBoundCounterexample

end Papers.arxiv_2306_06182
