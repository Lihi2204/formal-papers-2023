module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Pilipovsky, Panagiotis Tsiotras,
   "Data-Driven Covariance Steering Control Design", arXiv:2303.17675 (v1),
   https://arxiv.org/abs/2303.17675v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.WillemsFundamentalLemma
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2303_17675.DirectCovarianceSteering
public import Papers.arxiv_2303_17675.IndirectMeanSteering
public import Papers.arxiv_2303_17675.ProblemFormulation
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Double Integrator Benchmark and Strict Covariance Inclusion (`arXiv:2303.17675v1`, Section VI)

Formalization of Section VI of Joshua Pilipovsky and Panagiotis Tsiotras,
*Data-Driven Covariance Steering Control Design* (`arXiv:2303.17675v1`), constructing the
discrete-time double-integrator benchmark ($N = 10$, $T = 15$), verifying controllability,
persistence of excitation, and exact Moore–Penrose system identification, exhibiting explicit
closed-form feasible solutions across the stochastic, mean-steering, covariance-steering, indirect
mean, and direct SDP problems, witnessing strict closed-loop terminal covariance inclusion
$\tilde{\Sigma}_N \prec \Sigma_f$ (Figure 1), and defining the empirical relative cost error
functional $\mathcal{E}_k$ (eq. (28) and Table I).

## Main declarations

- `Papers.arxiv_2303_17675.doubleIntegratorSys` and
  `Papers.arxiv_2303_17675.doubleIntegratorSpec`: Section VI discrete-time double-integrator
  system $(A, B)$ and finite-horizon covariance steering specification with $N = 10$,
  $\mu_i = [20, -2]^\top$, $\Sigma_i = \mathrm{diag}(1, 1/2)$, $\mu_f = [0, 8]^\top$,
  $\Sigma_f = \frac{1}{2} I_2$, $Q_k = \frac{1}{100} I_2$, and $R_k = [1]$.
- `Papers.arxiv_2303_17675.doubleIntegratorDataU`,
  `Papers.arxiv_2303_17675.doubleIntegratorDataX`,
  `Papers.arxiv_2303_17675.doubleIntegratorSys_isControllable`,
  `Papers.arxiv_2303_17675.doubleIntegratorData_isTrajectory`,
  `Papers.arxiv_2303_17675.doubleIntegratorDataU_isPersistentlyExciting`,
  `Papers.arxiv_2303_17675.doubleIntegrator_dataHorizon_le`,
  `Papers.arxiv_2303_17675.doubleIntegrator_willems_rank`, and
  `Papers.arxiv_2303_17675.doubleIntegrator_sysId`: $T = 15$ excitation trajectory,
  persistence-of-excitation horizon bound, Willems full-rank condition, and exact identification
  $F = [B \ \ A]$.
- `Papers.arxiv_2303_17675.doubleIntegratorFeedforward`,
  `Papers.arxiv_2303_17675.doubleIntegratorGain`,
  `Papers.arxiv_2303_17675.doubleIntegrator_problem2aFeasible`,
  `Papers.arxiv_2303_17675.doubleIntegrator_indirectMeanFeasible`,
  `Papers.arxiv_2303_17675.doubleIntegrator_problem2bFeasible`,
  `Papers.arxiv_2303_17675.doubleIntegrator_problem1Feasible`, and
  `Papers.arxiv_2303_17675.doubleIntegrator_directCovSdpFeasible`: closed-form feasible
  solutions across all model-based and data-driven covariance-steering formulations.
- `Papers.arxiv_2303_17675.KRel`, `Papers.arxiv_2303_17675.SigmaRel`,
  `Papers.arxiv_2303_17675.SRel`, `Papers.arxiv_2303_17675.YRel`,
  `Papers.arxiv_2303_17675.doubleIntegrator_strict_terminal_cov_inclusion`, and
  `Papers.arxiv_2303_17675.doubleIntegrator_strict_terminal_cov_lmiFeasible`: purely rational
  strictly relaxed direct SDP witness demonstrating $\tilde{\Sigma}_{10} \preceq \Sigma_f$ with
  $\tilde{\Sigma}_{10} \ne \Sigma_f$.
- `Papers.arxiv_2303_17675.empiricalRelativeCostError`,
  `Papers.arxiv_2303_17675.empiricalRelativeCostError_nonneg`,
  `Papers.arxiv_2303_17675.empiricalRelativeCostError_self`,
  `Papers.arxiv_2303_17675.doubleIntegrator_optVal_relations`, and
  `Papers.arxiv_2303_17675.doubleIntegrator_joint_nonvacuity`: empirical relative cost error
  functional, optimal-value relations, and joint intended-domain non-vacuity summary.

## Source correspondence

Formalized from `DataDrivenLouisville.tex` (`arXiv:2303.17675v1`,
Section VI ):
- System matrices and covariance steering parameters (lines 471–488): `doubleIntegratorSys`,
  `doubleIntegratorSpec`, `doubleIntegratorDataU`, `doubleIntegratorDataX`,
  `doubleIntegratorSys_isControllable`, `doubleIntegratorData_isTrajectory`,
  `doubleIntegratorDataU_isPersistentlyExciting`, `doubleIntegrator_dataHorizon_le`,
  `doubleIntegrator_willems_rank`, `doubleIntegrator_sysId`.
- Closed-form steering solutions and strict terminal covariance inclusion $\tilde{\Sigma}_N \prec
  \Sigma_f$ (Figure 1, lines 491–502): `doubleIntegratorFeedforward`,
  `doubleIntegrator_problem2aFeasible`, `doubleIntegrator_indirectMeanFeasible`,
  `doubleIntegratorGain`, `doubleIntegrator_problem2bFeasible`, `doubleIntegrator_problem1Feasible`,
  `doubleIntegrator_directCovSdpFeasible`, `KRel`, `SigmaRel`, `SRel`, `YRel`,
  `doubleIntegrator_strict_terminal_cov_inclusion`,
  `doubleIntegrator_strict_terminal_cov_lmiFeasible`.
- Empirical relative cost error functional (eq. (28) and Table I, lines 556–560):
  `empiricalRelativeCostError`, `empiricalRelativeCostError_nonneg`,
  `empiricalRelativeCostError_self`, `doubleIntegrator_optVal_relations`,
  `doubleIntegrator_joint_nonvacuity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_17675

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ### Section 1: Double-Integrator Benchmark Specification and Data Collection -/

section BenchmarkSpecification

/-- Discrete-time double-integrator state-space system with transition matrix
$A = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$ and input matrix
$B = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$. -/
def doubleIntegratorSys : LtiSystem (Fin 2) (Fin 1) where
  A := Matrix.of fun i j => if i = 0 then 1 else if j = 0 then 0 else 1
  B := Matrix.of fun i _ => if i = 0 then 0 else 1

/-- Definitional formula for `doubleIntegratorSys`. -/
lemma doubleIntegratorSys_def :
    doubleIntegratorSys =
      ⟨Matrix.of fun i j => if i = 0 then 1 else if j = 0 then 0 else 1,
        Matrix.of fun i _ => if i = 0 then 0 else 1⟩ := rfl

/-- Entrywise evaluation of the double-integrator state matrix $A$. -/
@[simp, grind =]
lemma doubleIntegratorSys_A_apply (i j : Fin 2) :
    doubleIntegratorSys.A i j = if i = 0 then 1 else if j = 0 then 0 else 1 := rfl

/-- Entrywise evaluation of the double-integrator input matrix $B$. -/
@[simp, grind =]
lemma doubleIntegratorSys_B_apply (i : Fin 2) (j : Fin 1) :
    doubleIntegratorSys.B i j = if i = 0 then 0 else 1 := rfl

/-- Finite-horizon covariance steering specification for the double-integrator benchmark:
horizon $N = 10$, initial mean $\mu_i = [20, -2]^\top$, initial covariance
$\Sigma_i = \mathrm{diag}(1, 1/2)$, terminal mean $\mu_f = [0, 8]^\top$, terminal covariance
$\Sigma_f = \frac{1}{2} I_2$, state weight $Q_k = \frac{1}{100} I_2$, and control weight
$R_k = [1]$. -/
noncomputable def doubleIntegratorSpec : CovarianceSteeringSpec (Fin 2) (Fin 1) where
  horizon := 10
  initMean := WithLp.toLp 2 ![20, -2]
  initCov := Matrix.diagonal ![1, (1 / 2 : ℝ)]
  initCov_posDef := Matrix.PosDef.diagonal fun i => by fin_cases i <;> norm_num
  termMean := WithLp.toLp 2 ![0, 8]
  termCov := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  termCov_posDef := Matrix.PosDef.one.smul (by norm_num)
  stateWeight := fun _ => (1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  stateWeight_posSemidef := fun _ =>
    (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 100)).posSemidef
  ctrlWeight := fun _ => 1
  ctrlWeight_posDef := fun _ => Matrix.PosDef.one

/-- Definitional formula for `doubleIntegratorSpec`. -/
lemma doubleIntegratorSpec_def :
    doubleIntegratorSpec =
      { horizon := 10
        initMean := WithLp.toLp 2 ![20, -2]
        initCov := Matrix.diagonal ![1, (1 / 2 : ℝ)]
        initCov_posDef := Matrix.PosDef.diagonal fun i => by fin_cases i <;> norm_num
        termMean := WithLp.toLp 2 ![0, 8]
        termCov := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
        termCov_posDef := Matrix.PosDef.one.smul (by norm_num)
        stateWeight := fun _ => (1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
        stateWeight_posSemidef := fun _ =>
          (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 100)).posSemidef
        ctrlWeight := fun _ => 1
        ctrlWeight_posDef := fun _ => Matrix.PosDef.one } := rfl

/-- Steering horizon $N = 10$ of `doubleIntegratorSpec`. -/
@[simp, grind =]
lemma doubleIntegratorSpec_horizon : doubleIntegratorSpec.horizon = 10 := rfl

/-- Initial mean $\mu_i = [20, -2]^\top$ of `doubleIntegratorSpec`. -/
@[simp, grind =]
lemma doubleIntegratorSpec_initMean :
    doubleIntegratorSpec.initMean = WithLp.toLp 2 ![20, -2] := rfl

/-- Initial covariance $\Sigma_i = \mathrm{diag}(1, 1/2)$ of `doubleIntegratorSpec`. -/
@[simp, grind =]
lemma doubleIntegratorSpec_initCov :
    doubleIntegratorSpec.initCov = Matrix.diagonal ![1, (1 / 2 : ℝ)] := rfl

/-- Terminal mean $\mu_f = [0, 8]^\top$ of `doubleIntegratorSpec`. -/
@[simp, grind =]
lemma doubleIntegratorSpec_termMean :
    doubleIntegratorSpec.termMean = WithLp.toLp 2 ![0, 8] := rfl

/-- Terminal covariance $\Sigma_f = \frac{1}{2} I_2$ of `doubleIntegratorSpec`. -/
@[simp, grind =]
lemma doubleIntegratorSpec_termCov :
    doubleIntegratorSpec.termCov = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Running state weight $Q_k = \frac{1}{100} I_2$ of `doubleIntegratorSpec`. -/
@[simp, grind =]
lemma doubleIntegratorSpec_stateWeight (k : ℕ) :
    doubleIntegratorSpec.stateWeight k =
      (1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Running control weight $R_k = [1]$ of `doubleIntegratorSpec`. -/
@[simp, grind =]
lemma doubleIntegratorSpec_ctrlWeight (k : ℕ) :
    doubleIntegratorSpec.ctrlWeight k = 1 := rfl

/-- Persistently exciting unit impulse input sequence $u_k = \mathbf{1}_{k = 2}$ used for
offline trajectory collection on horizon $T = 15$. -/
def doubleIntegratorDataU : ℕ → Fin 1 → ℝ :=
  fun k _ => if k = 2 then 1 else 0

/-- Definitional formula for `doubleIntegratorDataU`. -/
lemma doubleIntegratorDataU_def :
    doubleIntegratorDataU = fun k (_ : Fin 1) => if k = 2 then (1 : ℝ) else 0 := rfl

/-- Entrywise evaluation of `doubleIntegratorDataU`. -/
@[simp, grind =]
lemma doubleIntegratorDataU_apply (k : ℕ) (j : Fin 1) :
    doubleIntegratorDataU k j = if k = 2 then 1 else 0 := rfl

/-- State trajectory generated from the zero initial state under `doubleIntegratorDataU`. -/
def doubleIntegratorDataX : ℕ → Fin 2 → ℝ :=
  Matrix.controlTrajectory doubleIntegratorSys.A doubleIntegratorSys.B 0 doubleIntegratorDataU

/-- Definitional formula for `doubleIntegratorDataX`. -/
lemma doubleIntegratorDataX_def :
    doubleIntegratorDataX =
      Matrix.controlTrajectory doubleIntegratorSys.A doubleIntegratorSys.B 0
        doubleIntegratorDataU := rfl

/-- Initial state of `doubleIntegratorDataX` at $k = 0$. -/
@[simp, grind =]
lemma doubleIntegratorDataX_zero : doubleIntegratorDataX 0 = 0 := rfl

/-- One-step state recursion of `doubleIntegratorDataX`. -/
@[simp, grind =]
lemma doubleIntegratorDataX_succ (k : ℕ) :
    doubleIntegratorDataX (k + 1) =
      doubleIntegratorSys.A *ᵥ doubleIntegratorDataX k +
        doubleIntegratorSys.B *ᵥ doubleIntegratorDataU k := rfl

/-- Controllability of the double-integrator pair $(A, B)$. -/
theorem doubleIntegratorSys_isControllable :
    Matrix.IsControllable doubleIntegratorSys.A doubleIntegratorSys.B := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro y
  let v : Fin 1 → ℝ := fun _ => 1
  have h0 : (doubleIntegratorSys.A ^ 0 * doubleIntegratorSys.B) *ᵥ v ∈
      Matrix.reachableSubmodule doubleIntegratorSys.A doubleIntegratorSys.B :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 0 v
  have h1 : (doubleIntegratorSys.A ^ 1 * doubleIntegratorSys.B) *ᵥ v ∈
      Matrix.reachableSubmodule doubleIntegratorSys.A doubleIntegratorSys.B :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 1 v
  have hsub := Submodule.sub_mem _ h1 h0
  have he0 : (doubleIntegratorSys.A ^ 1 * doubleIntegratorSys.B) *ᵥ v -
      (doubleIntegratorSys.A ^ 0 * doubleIntegratorSys.B) *ᵥ v = Pi.single 0 (1 : ℝ) := by
    ext i
    fin_cases i <;>
      simp [v, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
  have he1 : (doubleIntegratorSys.A ^ 0 * doubleIntegratorSys.B) *ᵥ v = Pi.single 1 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [v, Matrix.mulVec, dotProduct]
  rw [he0] at hsub
  rw [he1] at h0
  have hy : y = y 0 • Pi.single (0 : Fin 2) (1 : ℝ) + y 1 • Pi.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  rw [hy]
  exact Submodule.add_mem _ (Submodule.smul_mem _ (y 0) hsub) (Submodule.smul_mem _ (y 1) h0)

/-- The collected input–state pair `(doubleIntegratorDataU, doubleIntegratorDataX)` satisfies the
double-integrator dynamics over horizon $T = 15$. -/
theorem doubleIntegratorData_isTrajectory :
    IsLtiTrajectoryData doubleIntegratorSys doubleIntegratorDataU doubleIntegratorDataX 15 :=
  fun k _ =>
    Matrix.controlTrajectory_succ doubleIntegratorSys.A doubleIntegratorSys.B 0
      doubleIntegratorDataU k

/-- The offline input sequence `doubleIntegratorDataU` is persistently exciting of order
$n + 1 = 3$ on horizon $T = 15$. -/
theorem doubleIntegratorDataU_isPersistentlyExciting :
    Dynamics.IsPersistentlyExciting doubleIntegratorDataU 15 (Fintype.card (Fin 2) + 1) := by
  rw [Dynamics.isPersistentlyExciting_iff]
  refine ⟨by decide, ?_⟩
  have hinj :
      Function.Injective (Dynamics.hankelMatrixNat doubleIntegratorDataU 0 3 13).vecMul := by
    intro w₁ w₂ hw
    change w₁ ᵥ* Dynamics.hankelMatrixNat doubleIntegratorDataU 0 3 13 =
      w₂ ᵥ* Dynamics.hankelMatrixNat doubleIntegratorDataU 0 3 13 at hw
    have hdiff : (w₁ - w₂) ᵥ* Dynamics.hankelMatrixNat doubleIntegratorDataU 0 3 13 = 0 := by
      rw [Matrix.sub_vecMul, hw, sub_self]
    have h2 : (w₁ - w₂) ((2 : Fin 3), (0 : Fin 1)) = 0 := by
      simpa [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three] using
        congr_fun hdiff (0 : Fin 13)
    have h1 : (w₁ - w₂) ((1 : Fin 3), (0 : Fin 1)) = 0 := by
      simpa [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three] using
        congr_fun hdiff (1 : Fin 13)
    have h0 : (w₁ - w₂) ((0 : Fin 3), (0 : Fin 1)) = 0 := by
      simpa [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three] using
        congr_fun hdiff (2 : Fin 13)
    ext ⟨r, j⟩
    fin_cases j
    fin_cases r
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1
    · exact sub_eq_zero.mp h2
  have hrank := (Matrix.rank_eq_card_iff_vecMul_injective
    (Dynamics.hankelMatrixNat doubleIntegratorDataU 0 3 13)).mpr hinj
  change (Dynamics.hankelMatrixNat doubleIntegratorDataU 0 3 13).rank = 3
  simpa using hrank

/-- Persistence-of-excitation experiment-length condition $(m + 1) n + m = 5 \le 15 = T$ for the
double-integrator benchmark. -/
theorem doubleIntegrator_dataHorizon_le :
    (Fintype.card (Fin 1) + 1) * Fintype.card (Fin 2) + Fintype.card (Fin 1) ≤ 15 :=
  doubleIntegratorDataU_isPersistentlyExciting.length_ge_of_succ

/-- Willems' fundamental lemma full row rank condition on the $T = 15$ double-integrator data. -/
theorem doubleIntegrator_willems_rank :
    (Matrix.fromRows (Dynamics.hankelWindowNat doubleIntegratorDataU 0 15)
      (Dynamics.hankelWindowNat doubleIntegratorDataX 0 15)).rank =
      Fintype.card (Fin 2) + Fintype.card (Fin 1) :=
  (willems_fundamental_lemma_for_spec doubleIntegratorSys_isControllable
    doubleIntegratorData_isTrajectory doubleIntegratorDataU_isPersistentlyExciting).1

/-- Exact Moore–Penrose system identification $F = X_{1,15} W_0^\dagger = [B \ \ A]$ on the
double-integrator benchmark data. -/
theorem doubleIntegrator_sysId :
    sysIdMatrix doubleIntegratorDataU doubleIntegratorDataX 15 =
      Matrix.fromCols doubleIntegratorSys.B doubleIntegratorSys.A :=
  sysIdMatrix_eq_fromCols_system doubleIntegratorSys_isControllable
    doubleIntegratorData_isTrajectory doubleIntegratorDataU_isPersistentlyExciting

end BenchmarkSpecification

/-! ### Section 2: Exact Closed-Form Solutions on the Benchmark (`N = 10`, `T = 15`) -/

section ClosedFormSolutions

private lemma doubleIntegrator_mean_step (μk : EuclideanSpace ℝ (Fin 2))
    (vk : EuclideanSpace ℝ (Fin 1)) :
    doubleIntegratorSys.A.toEuclideanLin μk + doubleIntegratorSys.B.toEuclideanLin vk =
      WithLp.toLp 2 ![μk 0 + μk 1, μk 1 + vk 0] := by
  ext i
  fin_cases i <;>
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Closed-form feedforward control sequence $v_0 = -80$, $v_1 = 90$, $v_k = 0$ ($k \ge 2$)
steering $\mu_0 = [20, -2]^\top$ to $\mu_{10} = [0, 8]^\top$ in $N = 10$ steps. -/
def doubleIntegratorFeedforward : ℕ → EuclideanSpace ℝ (Fin 1) :=
  fun k => WithLp.toLp 2 ![if k = 0 then (-80 : ℝ) else if k = 1 then 90 else 0]

/-- Definitional formula for `doubleIntegratorFeedforward`. -/
lemma doubleIntegratorFeedforward_def :
    doubleIntegratorFeedforward =
      fun k => WithLp.toLp 2 ![if k = 0 then (-80 : ℝ) else if k = 1 then 90 else 0] := rfl

/-- Pointwise evaluation of `doubleIntegratorFeedforward`. -/
@[simp, grind =]
lemma doubleIntegratorFeedforward_apply (k : ℕ) :
    doubleIntegratorFeedforward k =
      WithLp.toLp 2 ![if k = 0 then (-80 : ℝ) else if k = 1 then 90 else 0] := rfl

private lemma doubleIntegrator_meanTrajectory_add_two (m : ℕ) :
    meanTrajectory doubleIntegratorSys doubleIntegratorSpec.initMean
        doubleIntegratorFeedforward (m + 2) =
      WithLp.toLp 2 ![(-64 : ℝ) + 8 * m, 8] := by
  induction m with
  | zero =>
    rw [zero_add, meanTrajectory_succ, meanTrajectory_succ, meanTrajectory_zero,
      doubleIntegratorSpec_initMean, doubleIntegratorFeedforward_apply,
      doubleIntegrator_mean_step, doubleIntegratorFeedforward_apply, doubleIntegrator_mean_step]
    ext i
    fin_cases i <;> simp <;> norm_num
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, meanTrajectory_succ, ih,
      doubleIntegratorFeedforward_apply, doubleIntegrator_mean_step]
    have h1 : m + 2 ≠ 1 := by omega
    ext i
    fin_cases i
    · simp [h1]
      ring
    · simp [h1]

/-- Exact feasibility of `doubleIntegratorFeedforward` for the model-based mean-steering subproblem
on `doubleIntegratorSpec` ($N = 10$). -/
theorem doubleIntegrator_problem2aFeasible :
    Problem2aFeasible doubleIntegratorSys doubleIntegratorSpec
      (meanTrajectory doubleIntegratorSys doubleIntegratorSpec.initMean doubleIntegratorFeedforward)
      doubleIntegratorFeedforward := by
  rw [problem2aFeasible_meanTrajectory_iff, doubleIntegratorSpec_horizon,
    show (10 : ℕ) = 8 + 2 by decide, doubleIntegrator_meanTrajectory_add_two,
    doubleIntegratorSpec_termMean]
  ext i
  fin_cases i <;> norm_num

/-- Exact feasibility of `doubleIntegratorFeedforward` for the indirect data-driven mean-steering
quadratic program on the $T = 15$ double-integrator data. -/
theorem doubleIntegrator_indirectMeanFeasible :
    IndirectMeanFeasible doubleIntegratorSpec doubleIntegratorDataU doubleIntegratorDataX 15
      (meanTrajectory doubleIntegratorSys doubleIntegratorSpec.initMean doubleIntegratorFeedforward)
      doubleIntegratorFeedforward :=
  (indirectMeanFeasible_iff_problem2aFeasible doubleIntegratorSys_isControllable
    doubleIntegratorData_isTrajectory doubleIntegratorDataU_isPersistentlyExciting
    doubleIntegratorSpec _ _).mpr doubleIntegrator_problem2aFeasible

/-- Closed-form feedback gain sequence steering $\Sigma_0 = \mathrm{diag}(1, 1/2)$ to
$\Sigma_{10} = \frac{1}{2} I_2$ in $N = 10$ steps, using $s = \sqrt{2}$ on steps $k = 0, 1$ and
the involutive deadbeat gain $[0 \ \ -2]$ for $k \ge 2$. -/
noncomputable def doubleIntegratorGain (k : ℕ) : Matrix (Fin 1) (Fin 2) ℝ :=
  let s := Real.sqrt 2
  if k = 0 then Matrix.of fun _ j => if j = 0 then 1 / s - 1 else -2
  else if k = 1 then Matrix.of fun _ j => if j = 0 then 1 - s else -s - 1
  else Matrix.of fun _ j => if j = 0 then 0 else -2

/-- Definitional formula for `doubleIntegratorGain`. -/
lemma doubleIntegratorGain_def (k : ℕ) :
    doubleIntegratorGain k =
      let s := Real.sqrt 2
      if k = 0 then Matrix.of fun _ j => if j = 0 then 1 / s - 1 else -2
      else if k = 1 then Matrix.of fun _ j => if j = 0 then 1 - s else -s - 1
      else Matrix.of fun _ j => if j = 0 then 0 else -2 := rfl

/-- Evaluation of `doubleIntegratorGain` at step $k = 0$. -/
@[simp, grind =]
lemma doubleIntegratorGain_zero :
    doubleIntegratorGain 0 =
      Matrix.of fun _ j => if j = 0 then 1 / Real.sqrt 2 - 1 else -2 := rfl

/-- Evaluation of `doubleIntegratorGain` at step $k = 1$. -/
@[simp, grind =]
lemma doubleIntegratorGain_one :
    doubleIntegratorGain 1 =
      Matrix.of fun _ j => if j = 0 then 1 - Real.sqrt 2 else -Real.sqrt 2 - 1 := rfl

/-- Evaluation of `doubleIntegratorGain` for steps $k + 2 \ge 2$. -/
@[simp, grind =]
lemma doubleIntegratorGain_add_two (k : ℕ) :
    doubleIntegratorGain (k + 2) = Matrix.of fun _ j => if j = 0 then 0 else -2 := rfl

private lemma covTrajectory_two_step_involution
    (sys : LtiSystem (Fin 2) (Fin 1)) (Sigma₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (K : ℕ → Matrix (Fin 1) (Fin 2) ℝ) (Kconst : Matrix (Fin 1) (Fin 2) ℝ)
    (hK : ∀ k, K (k + 2) = Kconst)
    (hsq : (sys.A + sys.B * Kconst) * (sys.A + sys.B * Kconst) = 1) (m : ℕ) :
    covTrajectory sys Sigma₀ K (2 * m + 2) = covTrajectory sys Sigma₀ K 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hstep : 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 := by omega
    have h1 : K (2 * m + 2 + 1) = Kconst := by
      rw [show 2 * m + 2 + 1 = (2 * m + 1) + 2 by omega, hK]
    have h0 : K (2 * m + 2) = Kconst := hK (2 * m)
    rw [hstep, covTrajectory_succ, covTrajectory_succ, ih, h1, h0]
    set M := sys.A + sys.B * Kconst
    calc M * (M * covTrajectory sys Sigma₀ K 2 * Mᵀ) * Mᵀ
        = (M * M) * covTrajectory sys Sigma₀ K 2 * (M * M)ᵀ := by
            rw [Matrix.transpose_mul]
            simp only [Matrix.mul_assoc]
      _ = covTrajectory sys Sigma₀ K 2 := by
            rw [hsq, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

private lemma doubleIntegrator_involution_sq :
    let Kconst : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j => if j = 0 then 0 else -2
    (doubleIntegratorSys.A + doubleIntegratorSys.B * Kconst) *
      (doubleIntegratorSys.A + doubleIntegratorSys.B * Kconst) = 1 := by
  intro Kconst
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Kconst, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma doubleIntegrator_exact_cov_two :
    covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov doubleIntegratorGain 2 =
      doubleIntegratorSpec.termCov := by
  have hs_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hs_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  set M₀ := doubleIntegratorSys.A + doubleIntegratorSys.B * doubleIntegratorGain 0
  set M₁ := doubleIntegratorSys.A + doubleIntegratorSys.B * doubleIntegratorGain 1
  have hM10 : M₁ * M₀ = Matrix.diagonal ![1 / Real.sqrt 2, (1 : ℝ)] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [M₁, M₀, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [M₁, M₀, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    · suffices (M₁ * M₀) 1 0 = 0 by simpa using this
      have h10 : (M₁ * M₀) 1 0 = 1 - Real.sqrt 2 + -(Real.sqrt 2 * ((Real.sqrt 2)⁻¹ - 1)) := by
        simp [M₁, M₀, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h10, mul_sub, mul_inv_cancel₀ hs_ne]
      ring
    · simp [M₁, M₀, Matrix.mul_apply, Fin.sum_univ_two]
      ring
  have hcov2 :
      covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov doubleIntegratorGain 2 =
        (M₁ * M₀) * doubleIntegratorSpec.initCov * (M₁ * M₀)ᵀ := by
    rw [covTrajectory_succ, covTrajectory_succ, covTrajectory_zero, Matrix.transpose_mul]
    simp only [M₁, M₀, Matrix.mul_assoc]
  rw [hcov2, hM10]
  ext i j
  fin_cases i <;> fin_cases j
  · suffices (Matrix.diagonal ![1 / Real.sqrt 2, (1 : ℝ)] * doubleIntegratorSpec.initCov *
        (Matrix.diagonal ![1 / Real.sqrt 2, (1 : ℝ)])ᵀ) 0 0 = 2⁻¹ by
      simpa using this
    have h00 : (Matrix.diagonal ![1 / Real.sqrt 2, (1 : ℝ)] * doubleIntegratorSpec.initCov *
        (Matrix.diagonal ![1 / Real.sqrt 2, (1 : ℝ)])ᵀ) 0 0 =
        (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [h00, ← mul_inv, hs_sq]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact feasibility of `doubleIntegratorGain` for the covariance-steering subproblem on
`doubleIntegratorSpec` ($N = 10$). -/
theorem doubleIntegrator_problem2bFeasible :
    Problem2bFeasible doubleIntegratorSys doubleIntegratorSpec
      (covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov doubleIntegratorGain)
      doubleIntegratorGain := by
  rw [problem2bFeasible_covTrajectory_iff, doubleIntegratorSpec_horizon,
    show (10 : ℕ) = 2 * 4 + 2 by decide,
    covTrajectory_two_step_involution doubleIntegratorSys doubleIntegratorSpec.initCov
      doubleIntegratorGain _ doubleIntegratorGain_add_two doubleIntegrator_involution_sq 4]
  exact doubleIntegrator_exact_cov_two

/-- Exact feasibility of the affine feedback policy
$\pi = (\mathrm{doubleIntegratorGain}, \mathrm{doubleIntegratorFeedforward})$ for the stochastic
covariance steering problem on `doubleIntegratorSpec` ($N = 10$). -/
theorem doubleIntegrator_problem1Feasible :
    let P := multivariateGaussian doubleIntegratorSpec.initMean doubleIntegratorSpec.initCov
    let π : AffineFeedbackPolicy (Fin 2) (Fin 1) :=
      ⟨doubleIntegratorGain, doubleIntegratorFeedforward⟩
    Problem1Feasible doubleIntegratorSys doubleIntegratorSpec P id π := by
  intro P π
  exact (problem1Feasible_iff_problem2 doubleIntegratorSys doubleIntegratorSpec P id
    HasLaw.id π).mpr ⟨doubleIntegrator_problem2aFeasible, doubleIntegrator_problem2bFeasible⟩

/-- Exact feasibility and objective equality of the lifted covariance trajectory for both
`DirectCovSdpFeasible` and `DirectCovSdpLmiFeasible` on the $T = 15$ double-integrator data. -/
theorem doubleIntegrator_directCovSdpFeasible :
    ∃ (S : ℕ → Matrix (Fin 15) (Fin 2) ℝ) (Y : ℕ → Matrix (Fin 15) (Fin 15) ℝ),
      DirectCovSdpFeasible doubleIntegratorSpec doubleIntegratorDataX 15
        (covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov doubleIntegratorGain)
        S Y ∧
      DirectCovSdpLmiFeasible doubleIntegratorSpec doubleIntegratorDataX 15
        (covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov doubleIntegratorGain)
        S Y ∧
      directCovSdpCost doubleIntegratorSpec doubleIntegratorDataU 15
        (covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov doubleIntegratorGain)
        Y =
        covCost doubleIntegratorSpec
          (covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov
            doubleIntegratorGain)
          doubleIntegratorGain :=
  problem2bFeasible_to_directCovSdp doubleIntegratorSys_isControllable
    doubleIntegratorData_isTrajectory doubleIntegratorDataU_isPersistentlyExciting
    doubleIntegrator_problem2bFeasible

end ClosedFormSolutions

/-! ### Section 3: Strictly Relaxed Direct SDP Witness and Strict Covariance Inclusion -/

section StrictCovarianceInclusion

/-- Purely rational two-step feedback gain sequence steering $\Sigma_0 = \mathrm{diag}(1, 1/2)$ to
$\tilde{\Sigma}'_{10} = \mathrm{diag}(1/2, 1/4) \prec \Sigma_f$. -/
noncomputable def KRel (k : ℕ) : Matrix (Fin 1) (Fin 2) ℝ :=
  if k = 0 then Matrix.of fun _ _ => -1
  else if k = 1 then Matrix.of fun _ j => if j = 0 then 0 else -(3 / 2 : ℝ)
  else Matrix.of fun _ j => if j = 0 then 0 else -2

/-- Definitional formula for `KRel`. -/
lemma KRel_def (k : ℕ) :
    KRel k =
      if k = 0 then Matrix.of fun _ _ => -1
      else if k = 1 then Matrix.of fun _ j => if j = 0 then 0 else -(3 / 2 : ℝ)
      else Matrix.of fun _ j => if j = 0 then 0 else -2 := rfl

/-- Evaluation of `KRel` at step $k = 0$. -/
@[simp, grind =]
lemma KRel_zero : KRel 0 = Matrix.of fun _ _ => -1 := rfl

/-- Evaluation of `KRel` at step $k = 1$. -/
@[simp, grind =]
lemma KRel_one : KRel 1 = Matrix.of fun _ j => if j = 0 then 0 else -(3 / 2 : ℝ) := rfl

/-- Evaluation of `KRel` for steps $k + 2 \ge 2$. -/
@[simp, grind =]
lemma KRel_add_two (k : ℕ) : KRel (k + 2) = Matrix.of fun _ j => if j = 0 then 0 else -2 := rfl

private lemma covTrajectory_KRel_two :
    covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov KRel 2 =
      Matrix.diagonal ![(1 / 2 : ℝ), 1 / 4] := by
  rw [covTrajectory_succ, covTrajectory_succ, covTrajectory_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

private lemma covTrajectory_KRel_ten :
    covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov KRel 10 =
      Matrix.diagonal ![(1 / 2 : ℝ), 1 / 4] := by
  rw [show (10 : ℕ) = 2 * 4 + 2 by decide,
    covTrajectory_two_step_involution doubleIntegratorSys doubleIntegratorSpec.initCov
      KRel _ KRel_add_two doubleIntegrator_involution_sq 4]
  exact covTrajectory_KRel_two

private lemma covTrajectory_KRel_posDef (k : ℕ) :
    (covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov KRel k).PosDef := by
  induction k with
  | zero =>
    rw [covTrajectory_zero]
    exact doubleIntegratorSpec.initCov_posDef
  | succ k ih =>
    rw [covTrajectory_succ]
    set Mk := doubleIntegratorSys.A + doubleIntegratorSys.B * KRel k
    have hUnit : IsUnit Mk := by
      rw [Matrix.isUnit_iff_isUnit_det]
      rcases k with _ | _ | k
      · have hdet : Mk.det = 1 := by
          simp [Mk, Matrix.det_fin_two, Matrix.mul_apply]
        rw [hdet]
        exact isUnit_one
      · have hdet : Mk.det = -(1 / 2 : ℝ) := by
          simp [Mk, Matrix.det_fin_two, Matrix.mul_apply]
          norm_num
        rw [hdet]
        exact Ne.isUnit (by norm_num)
      · have hdet : Mk.det = -1 := by
          simp [Mk, Matrix.det_fin_two, Matrix.mul_apply]
          norm_num
        rw [hdet]
        exact Ne.isUnit (by norm_num)
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hUnit).mpr ih

/-- Relaxed SDP covariance trajectory matching `covTrajectory ... KRel k` for $k \le 9$ and
taking the desired terminal covariance $\Sigma_f = \frac{1}{2} I_2$ at $k = 10$. -/
noncomputable def SigmaRel (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if k ≤ 9 then covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov KRel k
  else doubleIntegratorSpec.termCov

/-- Definitional formula for `SigmaRel`. -/
lemma SigmaRel_def (k : ℕ) :
    SigmaRel k =
      if k ≤ 9 then covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov KRel k
      else doubleIntegratorSpec.termCov := rfl

/-- Evaluation of `SigmaRel` on steps $k \le 9$. -/
@[simp, grind =]
lemma SigmaRel_of_le_nine {k : ℕ} (hk : k ≤ 9) :
    SigmaRel k = covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov KRel k := by
  rw [SigmaRel_def]
  split_ifs
  rfl

/-- Evaluation of `SigmaRel` at the terminal step $k = 10$. -/
@[simp, grind =]
lemma SigmaRel_ten : SigmaRel 10 = doubleIntegratorSpec.termCov := rfl

/-- Data-space slack matrix $S_{\mathrm{rel}, k} = G'_k \Sigma_{\mathrm{rel}, k}$ lifting the
gain sequence `KRel` across the $T = 15$ double-integrator trajectory data. -/
noncomputable def SRel (k : ℕ) : Matrix (Fin 15) (Fin 2) ℝ :=
  (exists_gainParamEq doubleIntegratorSys_isControllable doubleIntegratorData_isTrajectory
    doubleIntegratorDataU_isPersistentlyExciting (KRel k)).choose *
    covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov KRel k

/-- Definitional formula for `SRel`. -/
lemma SRel_def (k : ℕ) :
    SRel k =
      (exists_gainParamEq doubleIntegratorSys_isControllable doubleIntegratorData_isTrajectory
        doubleIntegratorDataU_isPersistentlyExciting (KRel k)).choose *
        covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov KRel k := rfl

/-- Entrywise evaluation of `SRel`. -/
@[simp, grind =]
lemma SRel_apply (k : ℕ) (i : Fin 15) (j : Fin 2) :
    SRel k i j =
      ((exists_gainParamEq doubleIntegratorSys_isControllable doubleIntegratorData_isTrajectory
        doubleIntegratorDataU_isPersistentlyExciting (KRel k)).choose *
        covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov KRel k) i j := rfl

/-- Relaxed quadratic slack matrix $Y_{\mathrm{rel}, k}$ equal to
$S_{\mathrm{rel}, k} \Sigma_{\mathrm{rel}, k}^{-1} S_{\mathrm{rel}, k}^\top$ for $k \ne 9$ and
augmented by the rank-one null-state slack $z z^\top$ at $k = 9$. -/
noncomputable def YRel (k : ℕ) : Matrix (Fin 15) (Fin 15) ℝ :=
  let z := (Dynamics.surjective_mulVec_fromRows_hankelWindow doubleIntegratorSys_isControllable
    doubleIntegratorData_isTrajectory doubleIntegratorDataU_isPersistentlyExciting
    (Sum.elim (fun _ => (1 / 2 : ℝ)) (0 : Fin 2 → ℝ))).choose
  let Yk := SRel k * (SigmaRel k)⁻¹ * (SRel k)ᵀ
  if k = 9 then Yk + Matrix.of fun i j => z i * z j else Yk

/-- Definitional formula for `YRel`. -/
lemma YRel_def (k : ℕ) :
    YRel k =
      let z := (Dynamics.surjective_mulVec_fromRows_hankelWindow doubleIntegratorSys_isControllable
        doubleIntegratorData_isTrajectory doubleIntegratorDataU_isPersistentlyExciting
        (Sum.elim (fun _ => (1 / 2 : ℝ)) (0 : Fin 2 → ℝ))).choose
      let Yk := SRel k * (SigmaRel k)⁻¹ * (SRel k)ᵀ
      if k = 9 then Yk + Matrix.of fun i j => z i * z j else Yk := rfl

/-- Exactness of `YRel` on steps $k \ne 9$. -/
@[simp, grind =]
lemma YRel_of_ne_nine {k : ℕ} (hk : k ≠ 9) :
    YRel k = SRel k * (SigmaRel k)⁻¹ * (SRel k)ᵀ := by
  rw [YRel_def]
  split_ifs with h
  · exact absurd h hk
  · rfl

/-- Strict relaxation form of `YRel` at step $k = 9$. -/
@[simp, grind =]
lemma YRel_nine :
    YRel 9 = SRel 9 * (SigmaRel 9)⁻¹ * (SRel 9)ᵀ +
      let z := (Dynamics.surjective_mulVec_fromRows_hankelWindow doubleIntegratorSys_isControllable
        doubleIntegratorData_isTrajectory doubleIntegratorDataU_isPersistentlyExciting
        (Sum.elim (fun _ => (1 / 2 : ℝ)) (0 : Fin 2 → ℝ))).choose
      Matrix.of fun i j => z i * z j := rfl

private lemma posSemidef_vecMulVec_self {ι : Type*} [Finite ι] (v : ι → ℝ) :
    (Matrix.of fun i j => v i * v j).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
  · ext i j
    simp [mul_comm]
  · have hid : (star w ⬝ᵥ (Matrix.of fun i j => v i * v j) *ᵥ w) =
        (∑ i : ι, w i * v i) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, sq]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hid]
    exact sq_nonneg _

private lemma mul_vecMulVec_self_mul_transpose {p q : Type*} [Fintype q]
    (M : Matrix p q ℝ) (v : q → ℝ) :
    M * (Matrix.of fun i j => v i * v j) * Mᵀ =
      Matrix.of fun a b => (M *ᵥ v) a * (M *ᵥ v) b := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.mulVec, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma strict_rel_step_nine_slack :
    let z := (Dynamics.surjective_mulVec_fromRows_hankelWindow doubleIntegratorSys_isControllable
      doubleIntegratorData_isTrajectory doubleIntegratorDataU_isPersistentlyExciting
      (Sum.elim (fun _ => (1 / 2 : ℝ)) (0 : Fin 2 → ℝ))).choose
    Dynamics.hankelWindowNat doubleIntegratorDataX 1 15 *
      (Matrix.of fun i j => z i * z j) *
      (Dynamics.hankelWindowNat doubleIntegratorDataX 1 15)ᵀ =
      Matrix.diagonal ![(0 : ℝ), 1 / 4] := by
  intro z
  have hz := (Dynamics.surjective_mulVec_fromRows_hankelWindow doubleIntegratorSys_isControllable
    doubleIntegratorData_isTrajectory doubleIntegratorDataU_isPersistentlyExciting
    (Sum.elim (fun _ => (1 / 2 : ℝ)) (0 : Fin 2 → ℝ))).choose_spec
  rw [Matrix.fromRows_mulVec] at hz
  have hu_z : Dynamics.hankelWindowNat doubleIntegratorDataU 0 15 *ᵥ z =
      fun _ => (1 / 2 : ℝ) := by
    ext j
    exact congr_fun hz (Sum.inl j)
  have hx0_z : Dynamics.hankelWindowNat doubleIntegratorDataX 0 15 *ᵥ z = 0 := by
    ext i
    exact congr_fun hz (Sum.inr i)
  have hx1_z : Dynamics.hankelWindowNat doubleIntegratorDataX 1 15 *ᵥ z =
      doubleIntegratorSys.B *ᵥ (fun _ => (1 / 2 : ℝ)) := by
    rw [hankelWindowNat_succ_eq_sys_mul doubleIntegratorData_isTrajectory, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx0_z, hu_z, Matrix.mulVec_zero, zero_add]
  rw [mul_vecMulVec_self_mul_transpose, hx1_z]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mulVec, dotProduct]
  norm_num

/-- Strict closed-loop terminal covariance inclusion witness on the double-integrator benchmark:
`(SigmaRel, SRel, YRel)` is feasible for the relaxed direct data-driven SDP while the true
closed-loop terminal covariance $\tilde{\Sigma}_{10} = \mathrm{diag}(1/2, 1/4)$ under `KRel`
satisfies $\tilde{\Sigma}_{10} \preceq \Sigma_f$ and $\tilde{\Sigma}_{10} \ne \Sigma_f$. -/
theorem doubleIntegrator_strict_terminal_cov_inclusion :
    DirectCovSdpFeasible doubleIntegratorSpec doubleIntegratorDataX 15
      SigmaRel SRel YRel ∧
    (doubleIntegratorSpec.termCov -
      covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov KRel 10).PosSemidef ∧
    covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov KRel 10 ≠
      doubleIntegratorSpec.termCov := by
  refine ⟨⟨rfl, rfl, fun k hk => ?_⟩, ?_, ?_⟩
  · rw [doubleIntegratorSpec_horizon] at hk
    have hk9 : k ≤ 9 := by omega
    have hPosk : (SigmaRel k).PosDef := by
      rw [SigmaRel_of_le_nine hk9]
      exact covTrajectory_KRel_posDef k
    set Gk := (exists_gainParamEq doubleIntegratorSys_isControllable
      doubleIntegratorData_isTrajectory doubleIntegratorDataU_isPersistentlyExciting
      (KRel k)).choose
    have hGk : GainParamEq doubleIntegratorDataU doubleIntegratorDataX 15 (KRel k) Gk :=
      (exists_gainParamEq doubleIntegratorSys_isControllable doubleIntegratorData_isTrajectory
        doubleIntegratorDataU_isPersistentlyExciting (KRel k)).choose_spec
    have hSk_eq : SRel k = Gk * SigmaRel k := by
      rw [SRel_def, SigmaRel_of_le_nine hk9]
    have hState : SigmaRel k = Dynamics.hankelWindowNat doubleIntegratorDataX 0 15 * SRel k := by
      rw [hSk_eq, ← Matrix.mul_assoc, hGk.state_eq, Matrix.one_mul]
    have hBaseDyn :
        Dynamics.hankelWindowNat doubleIntegratorDataX 1 15 *
          (SRel k * (SigmaRel k)⁻¹ * (SRel k)ᵀ) *
          (Dynamics.hankelWindowNat doubleIntegratorDataX 1 15)ᵀ =
          covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov KRel (k + 1) := by
      have hcov := covDynamics_eq_data_S doubleIntegratorData_isTrajectory hGk hPosk
      dsimp only at hcov
      rw [← hSk_eq] at hcov
      rw [covTrajectory_succ, ← SigmaRel_of_le_nine hk9, hcov]
      simp only [Matrix.mul_assoc]
    rcases eq_or_ne k 9 with rfl | hne
    · refine ⟨⟨hPosk, ?_⟩, ?_, hState⟩
      · rw [YRel_nine, add_sub_cancel_left]
        exact posSemidef_vecMulVec_self _
      · rw [YRel_nine, Matrix.mul_add, Matrix.add_mul, hBaseDyn, strict_rel_step_nine_slack,
          covTrajectory_KRel_ten, SigmaRel_ten]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
        norm_num
    · have hk1_le : k + 1 ≤ 9 := by omega
      refine ⟨⟨hPosk, ?_⟩, ?_, hState⟩
      · rw [YRel_of_ne_nine hne, sub_self]
        exact Matrix.PosSemidef.zero
      · rw [YRel_of_ne_nine hne, hBaseDyn, SigmaRel_of_le_nine hk1_le]
  · have hdiff :
        doubleIntegratorSpec.termCov -
          covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov KRel 10 =
          Matrix.diagonal ![(0 : ℝ), 1 / 4] := by
      rw [covTrajectory_KRel_ten]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      norm_num
    rw [hdiff]
    exact Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> norm_num
  · intro heq
    have h11 := congr_fun (congr_fun heq 1) 1
    rw [covTrajectory_KRel_ten] at h11
    simp at h11

/-- Block LMI feasibility of the strictly relaxed direct SDP triple `(SigmaRel, SRel, YRel)`. -/
theorem doubleIntegrator_strict_terminal_cov_lmiFeasible :
    DirectCovSdpLmiFeasible doubleIntegratorSpec doubleIntegratorDataX 15
      SigmaRel SRel YRel :=
  doubleIntegrator_strict_terminal_cov_inclusion.1.to_lmi

end StrictCovarianceInclusion

/-! ### Section 4: Empirical Relative Cost Error and Joint Intended-Domain Non-Vacuity -/

section EmpiricalErrorAndNonVacuity

/-- Empirical relative cost error $\mathcal{E}(J^*, \hat{J}) := |J^* - \hat{J}| / J^*$ between
the optimal model-based cost $J^*$ and a data-driven cost $\hat{J}$. -/
noncomputable def empiricalRelativeCostError (J_star J_hat : ℝ) : ℝ :=
  |J_star - J_hat| / J_star

/-- Definitional formula for `empiricalRelativeCostError`. -/
lemma empiricalRelativeCostError_def (J_star J_hat : ℝ) :
    empiricalRelativeCostError J_star J_hat = |J_star - J_hat| / J_star := rfl

/-- Nonnegativity of `empiricalRelativeCostError` whenever $0 < J^*$. -/
theorem empiricalRelativeCostError_nonneg (J_star J_hat : ℝ) (hJ : 0 < J_star) :
    0 ≤ empiricalRelativeCostError J_star J_hat :=
  div_nonneg (abs_nonneg _) hJ.le

/-- Vanishing of `empiricalRelativeCostError` when $\hat{J} = J^*$ and $J^* \ne 0$. -/
@[simp, grind =]
theorem empiricalRelativeCostError_self (J_star : ℝ) (hJ : J_star ≠ 0) :
    empiricalRelativeCostError J_star J_star = 0 := by
  calc empiricalRelativeCostError J_star J_star
      = |J_star - J_star| / J_star := rfl
    _ = (0 * J_star) / J_star := by simp
    _ = 0 := mul_div_cancel_right₀ 0 hJ

/-- Optimal-value decoupling and relaxation inequalities on the Section VI double-integrator
benchmark ($N = 10$, $T = 15$). -/
theorem doubleIntegrator_optVal_relations :
    let P := multivariateGaussian doubleIntegratorSpec.initMean doubleIntegratorSpec.initCov
    problem1OptVal doubleIntegratorSys doubleIntegratorSpec P id =
      problem2aOptVal doubleIntegratorSys doubleIntegratorSpec +
        problem2bOptVal doubleIntegratorSys doubleIntegratorSpec ∧
    indirectMeanOptVal doubleIntegratorSpec doubleIntegratorDataU doubleIntegratorDataX 15 =
      problem2aOptVal doubleIntegratorSys doubleIntegratorSpec ∧
    directCovSdpOptVal doubleIntegratorSpec doubleIntegratorDataU doubleIntegratorDataX 15 ≤
      problem2bOptVal doubleIntegratorSys doubleIntegratorSpec := by
  refine ⟨?_, ?_, ?_⟩
  · exact problem1OptVal_eq_problem2aOptVal_add_problem2bOptVal doubleIntegratorSys
      doubleIntegratorSpec _ id HasLaw.id ⟨_, _, doubleIntegrator_problem2aFeasible⟩
      ⟨_, _, doubleIntegrator_problem2bFeasible⟩
  · exact indirectMeanOptVal_eq_problem2aOptVal doubleIntegratorSys_isControllable
      doubleIntegratorData_isTrajectory doubleIntegratorDataU_isPersistentlyExciting
      doubleIntegratorSpec
  · exact directCovSdpOptVal_le_problem2bOptVal doubleIntegratorSpec
      doubleIntegratorSys_isControllable doubleIntegratorData_isTrajectory
      doubleIntegratorDataU_isPersistentlyExciting ⟨_, _, doubleIntegrator_problem2bFeasible⟩

/-- Joint intended-domain non-vacuity witness across all stochastic, model-based, indirect
data-driven, and direct SDP covariance-steering problems on the Section VI double-integrator
benchmark (`N = 10`, `T = 15`), including strict terminal covariance inclusion
$\tilde{\Sigma}_{10} \prec \Sigma_f$. -/
theorem doubleIntegrator_joint_nonvacuity :
    let P := multivariateGaussian doubleIntegratorSpec.initMean doubleIntegratorSpec.initCov
    let π : AffineFeedbackPolicy (Fin 2) (Fin 1) :=
      ⟨doubleIntegratorGain, doubleIntegratorFeedforward⟩
    Matrix.IsControllable doubleIntegratorSys.A doubleIntegratorSys.B ∧
    IsLtiTrajectoryData doubleIntegratorSys doubleIntegratorDataU doubleIntegratorDataX 15 ∧
    Dynamics.IsPersistentlyExciting doubleIntegratorDataU 15 (Fintype.card (Fin 2) + 1) ∧
    sysIdMatrix doubleIntegratorDataU doubleIntegratorDataX 15 =
      Matrix.fromCols doubleIntegratorSys.B doubleIntegratorSys.A ∧
    Problem1Feasible doubleIntegratorSys doubleIntegratorSpec P id π ∧
    Problem2aFeasible doubleIntegratorSys doubleIntegratorSpec
      (meanTrajectory doubleIntegratorSys doubleIntegratorSpec.initMean doubleIntegratorFeedforward)
      doubleIntegratorFeedforward ∧
    IndirectMeanFeasible doubleIntegratorSpec doubleIntegratorDataU doubleIntegratorDataX 15
      (meanTrajectory doubleIntegratorSys doubleIntegratorSpec.initMean doubleIntegratorFeedforward)
      doubleIntegratorFeedforward ∧
    Problem2bFeasible doubleIntegratorSys doubleIntegratorSpec
      (covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov doubleIntegratorGain)
      doubleIntegratorGain ∧
    (∃ S Y,
      DirectCovSdpFeasible doubleIntegratorSpec doubleIntegratorDataX 15
        (covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov doubleIntegratorGain)
        S Y ∧
      DirectCovSdpLmiFeasible doubleIntegratorSpec doubleIntegratorDataX 15
        (covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov doubleIntegratorGain)
        S Y ∧
      directCovSdpCost doubleIntegratorSpec doubleIntegratorDataU 15
        (covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov doubleIntegratorGain) Y =
        covCost doubleIntegratorSpec
          (covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov doubleIntegratorGain)
          doubleIntegratorGain) ∧
    (DirectCovSdpFeasible doubleIntegratorSpec doubleIntegratorDataX 15
      SigmaRel SRel YRel ∧
      (doubleIntegratorSpec.termCov -
        covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov KRel 10).PosSemidef ∧
      covTrajectory doubleIntegratorSys doubleIntegratorSpec.initCov KRel 10 ≠
        doubleIntegratorSpec.termCov) :=
  ⟨doubleIntegratorSys_isControllable,
   doubleIntegratorData_isTrajectory,
   doubleIntegratorDataU_isPersistentlyExciting,
   doubleIntegrator_sysId,
   doubleIntegrator_problem1Feasible,
   doubleIntegrator_problem2aFeasible,
   doubleIntegrator_indirectMeanFeasible,
   doubleIntegrator_problem2bFeasible,
   doubleIntegrator_directCovSdpFeasible,
   doubleIntegrator_strict_terminal_cov_inclusion⟩

end EmpiricalErrorAndNonVacuity

end Papers.arxiv_2303_17675
