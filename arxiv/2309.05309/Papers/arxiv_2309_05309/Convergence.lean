module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Tsipinakis, Panos Parpas, "Simba: A
   Scalable Bilevel Preconditioned Gradient Method for Fast Evasion of Flat Areas and Saddle
   Points", arXiv:2309.05309v1, https://arxiv.org/abs/2309.05309. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05309.Defs
public import Papers.arxiv_2309_05309.Objectives

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Linear Convergence of Simba Coarse, Fine, and Adaptive Steps

This module formalizes under standard Lean axioms the deterministic Section 3 convergence results
of Nick Tsipinakis and Panos Parpas, *Simba: A Scalable Bilevel Preconditioned Gradient Method for
Fast Evasion of Flat Areas and Saddle Points* (`arXiv:2309.05309v1`): coarse-step linear
convergence (Theorem 3.4), fine-step linear convergence (Theorem 3.5), sharp rate and complexity
comparisons, and unconditional convergence of adaptive coarse/fine switching.

## Main declarations

* `Papers.arxiv_2309_05309.coarseLambdaSq`, `Papers.arxiv_2309_05309.coarseLambda`,
  `Papers.arxiv_2309_05309.coarseStepSize`, `Papers.arxiv_2309_05309.coarseContractionFactor`,
  `Papers.arxiv_2309_05309.coarseIterationBound`, `Papers.arxiv_2309_05309.simbaCoarseStep`,
  `Papers.arxiv_2309_05309.simbaCoarseIter`, `Papers.arxiv_2309_05309.simbaCoarseConstIter`:
  coarse preconditioned local decrement, step size, contraction factor, iteration-complexity
  bound, and momentum-free coarse iterates.
* `Papers.arxiv_2309_05309.norm_simbaCoarseDir_le`, `Papers.arxiv_2309_05309.le_coarseLambdaSq`,
  `Papers.arxiv_2309_05309.coarse_steps_inductive_bounds_seq`,
  `Papers.arxiv_2309_05309.coarse_steps_explicit_rate_seq`,
  `Papers.arxiv_2309_05309.coarse_steps_linear_convergence_seq`,
  `Papers.arxiv_2309_05309.coarse_steps_linear_convergence`,
  `Papers.arxiv_2309_05309.coarse_steps_tendsto`,
  `Papers.arxiv_2309_05309.coarse_steps_iteration_complexity`,
  `Papers.arxiv_2309_05309.coarse_steps_ceil_accuracy`: inductive sublevel/preconditioner
  bounds, coarse-step linear convergence, limit to the optimal value, and guarded logarithmic
  iteration complexity.
* `Papers.arxiv_2309_05309.fineStepSize`, `Papers.arxiv_2309_05309.fineContractionFactor`,
  `Papers.arxiv_2309_05309.fineIterationBound`, `Papers.arxiv_2309_05309.simbaFineStep`,
  `Papers.arxiv_2309_05309.simbaFineIter`, `Papers.arxiv_2309_05309.fine_steps_explicit_rate`,
  `Papers.arxiv_2309_05309.fine_steps_linear_convergence`,
  `Papers.arxiv_2309_05309.fine_steps_tendsto`,
  `Papers.arxiv_2309_05309.fine_steps_iteration_complexity`,
  `Papers.arxiv_2309_05309.fine_steps_ceil_accuracy`: fine-step linear convergence and complexity.
* `Papers.arxiv_2309_05309.fineContractionFactor_lt_coarseContractionFactor`,
  `Papers.arxiv_2309_05309.fineIterationBound_lt_coarseIterationBound`,
  `Papers.arxiv_2309_05309.IsEffectiveCoarseDir`, `Papers.arxiv_2309_05309.simbaAdaptiveStep`,
  `Papers.arxiv_2309_05309.simbaAdaptiveIter`,
  `Papers.arxiv_2309_05309.adaptive_steps_linear_convergence`,
  `Papers.arxiv_2309_05309.adaptive_steps_eventually_fine`: sharp contraction-factor and
  iteration-count comparison (`c < c_hat`) and unconditional global linear convergence of adaptive
  coarse/fine switching with eventual transition to fine steps.

## Source correspondence

From `template.tex` (`arXiv:2309.05309v1`):

* Section 3, Assumption `\label{ass: coarse}` and lines 199–203 / 302–309: `IsEffectiveCoarseDir`.
* Section 3, Theorem `\label{theorem: coarse steps}` (lines 311–390),
  `\label{ineq: d_h upper bound}` (lines 355–360), `\label{ineq: lambda lower bound}`
  (lines 362–365): `coarseLambdaSq`, `coarseLambda`, `coarseStepSize`, `coarseContractionFactor`,
  `coarseIterationBound`, `simbaCoarseStep`, `simbaCoarseIter`, `simbaCoarseConstIter`,
  `norm_simbaCoarseDir_le`, `le_coarseLambdaSq`, `coarse_steps_inductive_bounds_seq`,
  `coarse_steps_explicit_rate_seq`, `coarse_steps_linear_convergence_seq`,
  `coarse_steps_linear_convergence`, `coarse_steps_tendsto`, `coarse_steps_iteration_complexity`,
  `coarse_steps_ceil_accuracy`.
* Section 3, Theorem `\label{theorem: fine steps}` (lines 420–440): `fineStepSize`,
  `fineContractionFactor`, `fineIterationBound`, `simbaFineStep`, `simbaFineIter`,
  `fine_steps_explicit_rate`, `fine_steps_linear_convergence`, `fine_steps_tendsto`,
  `fine_steps_iteration_complexity`, `fine_steps_ceil_accuracy`,
  `fineContractionFactor_lt_coarseContractionFactor`, `fineIterationBound_lt_coarseIterationBound`,
  `adaptive_steps_linear_convergence`, `adaptive_steps_eventually_fine`.

## Formalization Notes

* Line 323 & 387 (`\hat{K}`), line 432 (`K`): the printed ratio writes `f(x₀) - f(x*) / ε`
  without parentheses around `f(x₀) - f(x*)`; we formalize the parenthesized quantity
  `log ((f(x₀) - f(x*)) / ε) / log (1 / c_hat)` required by the suboptimality decay inequality.
* Line 425 (Theorem `\label{theorem: fine steps}`): the fine-step update prints `\hat{d}_k`
  instead of `d_k`; `simbaFineIter` uses the fine direction `simbaFineDir` defined in line 423.
* Line 438 (proof of Theorem `\label{theorem: fine steps}`): the printed chain `0 < \hat{c} ≤ c < 1`
  reverses the direction of the comparison; since `ξ < ω`, we have `ξ^4 / ω^4 < 1`, so
  `c = 1 - m * μ / (M * L) < 1 - ξ^4 * m * μ / (ω^4 * M * L) = \hat{c}` (as stated in line 440,
  where the fine-step method is strictly faster).
-/

@[expose] public section

open Filter InnerProductSpace Set Topology
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2309_05309

noncomputable section

/-! ### Coarse-step decrement, step size, contraction factor, and Theorem 3.4 -/

section CoarseSteps

/-- Squared local coarse decrement `\hat{λ}(x)^2 = -⟪∇f(x), d̂(x)⟫_ℝ`. -/
def coarseLambdaSq {n n_l r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ)
    (hr : r + 1 ≤ n_l) (m : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -⟪gradient f x, simbaCoarseDir R P (gradient f x) hr m⟫_ℝ

/-- Definitional formula for `coarseLambdaSq`. -/
theorem coarseLambdaSq_def {n n_l r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ)
    (hr : r + 1 ≤ n_l) (m : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    coarseLambdaSq f R P hr m x =
      -⟪gradient f x, simbaCoarseDir R P (gradient f x) hr m⟫_ℝ :=
  rfl

/-- Local coarse decrement `\hat{λ}(x) = √(coarseLambdaSq f R P hr m x)`. -/
def coarseLambda {n n_l r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ)
    (hr : r + 1 ≤ n_l) (m : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (coarseLambdaSq f R P hr m x)

/-- Definitional formula for `coarseLambda`. -/
theorem coarseLambda_def {n n_l r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ)
    (hr : r + 1 ≤ n_l) (m : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    coarseLambda f R P hr m x = Real.sqrt (coarseLambdaSq f R P hr m x) :=
  rfl

/-- Nonnegativity of `coarseLambda`. -/
theorem coarseLambda_nonneg {n n_l r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ)
    (hr : r + 1 ≤ n_l) (m : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ coarseLambda f R P hr m x :=
  Real.sqrt_nonneg _

/-- Quadratic-form identity for `coarseLambdaSq` in terms of `P * Q̃_l^{-1/2} * R`. -/
theorem coarseLambdaSq_eq_quadForm {n n_l r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ)
    (hr : r + 1 ≤ n_l) (m : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    coarseLambdaSq f R P hr m x =
      ⟪gradient f x,
        euclidCLM (P * regInvSqrtPrecond (isHermitian_simbaCoarsePrecond R (gradient f x)) hr m *
          R) (gradient f x)⟫_ℝ := by
  rw [coarseLambdaSq_def, simbaCoarseDir_def, inner_neg_right, neg_neg,
    euclidCLM_mul_apply, euclidCLM_mul_apply]

/-- Closed-form expression for `coarseLambdaSq` when `P = Rᵀ`:
`coarseLambdaSq f R P hr m x = (Real.sqrt (max (‖R ∇f(x)‖^2) m))⁻¹ * ‖R ∇f(x)‖^2`. -/
theorem coarseLambdaSq_eq_of_transpose {n n_l r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {R : Matrix (Fin n_l) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n_l) ℝ} (hP : P = Rᵀ)
    (hr : r + 1 ≤ n_l) (m : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    coarseLambdaSq f R P hr m x =
      (Real.sqrt (max (‖euclidCLM R (gradient f x)‖ ^ 2) m))⁻¹ *
        ‖euclidCLM R (gradient f x)‖ ^ 2 := by
  rw [coarseLambdaSq_def, simbaCoarseDir_eq_smul, real_inner_smul_right, neg_mul, neg_neg,
    inner_euclidCLM_right, hP, Matrix.transpose_transpose, real_inner_self_eq_norm_sq]

/-- Nonnegativity of `coarseLambdaSq` whenever `P = Rᵀ` (for any `m : ℝ`). -/
theorem coarseLambdaSq_nonneg {n n_l r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {R : Matrix (Fin n_l) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n_l) ℝ} (hP : P = Rᵀ)
    (hr : r + 1 ≤ n_l) (m : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ coarseLambdaSq f R P hr m x := by
  rw [coarseLambdaSq_eq_of_transpose f hP hr m x]; positivity

/-- When `P = Rᵀ`, `(coarseLambda f R P hr m x) ^ 2 = coarseLambdaSq f R P hr m x`. -/
theorem sq_coarseLambda {n n_l r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {R : Matrix (Fin n_l) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n_l) ℝ} (hP : P = Rᵀ)
    (hr : r + 1 ≤ n_l) (m : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (coarseLambda f R P hr m x) ^ 2 = coarseLambdaSq f R P hr m x := by
  rw [coarseLambda_def, Real.sq_sqrt (coarseLambdaSq_nonneg f hP hr m x)]

/-- Coarse step size `t_k = ξ^2 * m / (L * √M * ω^4)`. -/
def coarseStepSize (ξ m L M ω : ℝ) : ℝ :=
  ξ ^ 2 * m / (L * Real.sqrt M * ω ^ 4)

/-- Definitional formula for `coarseStepSize`. -/
theorem coarseStepSize_def (ξ m L M ω : ℝ) :
    coarseStepSize ξ m L M ω = ξ ^ 2 * m / (L * Real.sqrt M * ω ^ 4) :=
  rfl

/-- Strict positivity of `coarseStepSize` under positive parameters. -/
theorem coarseStepSize_pos {ξ m L M ω : ℝ} (hξ : 0 < ξ) (hm : 0 < m) (hL : 0 < L)
    (hM : 0 < M) (hω : 0 < ω) : 0 < coarseStepSize ξ m L M ω := by
  rw [coarseStepSize_def]
  have hsqM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  positivity

/-- Coarse linear contraction factor `c_hat = 1 - ξ^4 * m * μ / (ω^4 * M * L)`. -/
def coarseContractionFactor (ξ m μ ω M L : ℝ) : ℝ :=
  1 - ξ ^ 4 * m * μ / (ω ^ 4 * M * L)

/-- Definitional formula for `coarseContractionFactor`. -/
theorem coarseContractionFactor_def (ξ m μ ω M L : ℝ) :
    coarseContractionFactor ξ m μ ω M L = 1 - ξ ^ 4 * m * μ / (ω ^ 4 * M * L) :=
  rfl

/-- Strict interval membership `coarseContractionFactor ξ m μ ω M L ∈ Set.Ioo 0 1` when
`0 < μ < L`, `0 < m ≤ M`, and `0 < ξ < ω`. -/
theorem coarseContractionFactor_mem_Ioo {ξ m μ ω M L : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (hm : 0 < m) (hmM : m ≤ M) (hξ : 0 < ξ) (hξω : ξ < ω) :
    coarseContractionFactor ξ m μ ω M L ∈ Set.Ioo 0 1 := by
  rw [coarseContractionFactor_def, Set.mem_Ioo]
  have hL : 0 < L := hμ.trans hμL
  have hM : 0 < M := hm.trans_le hmM
  have hω : 0 < ω := hξ.trans hξω
  have hξ4 : ξ ^ 4 < ω ^ 4 := by gcongr
  have hnum : 0 < ξ ^ 4 * m * μ := by positivity
  have hden : 0 < ω ^ 4 * M * L := by positivity
  have hlt : ξ ^ 4 * m * μ < ω ^ 4 * M * L := by
    calc ξ ^ 4 * m * μ
        < ω ^ 4 * m * μ := by gcongr
      _ ≤ ω ^ 4 * M * μ := by gcongr
      _ < ω ^ 4 * M * L := by gcongr
  refine ⟨sub_pos.mpr ((div_lt_one hden).mpr hlt), ?_⟩
  linarith [div_pos hnum hden]

/-- Logarithmic coarse iteration-complexity bound `log ((f₀ - f*) / ε) / log (1 / c_hat)`. -/
def coarseIterationBound (f0 fStar ε c_hat : ℝ) : ℝ :=
  Real.log ((f0 - fStar) / ε) / Real.log (1 / c_hat)

/-- Definitional formula for `coarseIterationBound`. -/
theorem coarseIterationBound_def (f0 fStar ε c_hat : ℝ) :
    coarseIterationBound f0 fStar ε c_hat =
      Real.log ((f0 - fStar) / ε) / Real.log (1 / c_hat) :=
  rfl

/-- One momentum-free Simba coarse step `x + t_k • d̂(x)`. -/
def simbaCoarseStep {n n_l r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ)
    (hr : r + 1 ≤ n_l) (ξ m L M ω : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x + coarseStepSize ξ m L M ω • simbaCoarseDir R P (gradient f x) hr m

/-- Definitional formula for `simbaCoarseStep`. -/
theorem simbaCoarseStep_def {n n_l r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ)
    (hr : r + 1 ≤ n_l) (ξ m L M ω : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    simbaCoarseStep f R P hr ξ m L M ω x =
      x + coarseStepSize ξ m L M ω • simbaCoarseDir R P (gradient f x) hr m :=
  rfl

/-- Sequence of momentum-free Simba coarse iterates with time-varying transfer operators
`(R k, P k)` starting from `x0`. -/
def simbaCoarseIter {n n_l r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : ℕ → Matrix (Fin n_l) (Fin n) ℝ) (P : ℕ → Matrix (Fin n) (Fin n_l) ℝ)
    (hr : r + 1 ≤ n_l) (ξ m L M ω : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x0
  | k + 1 =>
    simbaCoarseStep f (R k) (P k) hr ξ m L M ω (simbaCoarseIter f R P hr ξ m L M ω x0 k)

/-- Definitional equation of `simbaCoarseIter` at index `0`. -/
@[simp, grind =]
theorem simbaCoarseIter_zero {n n_l r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : ℕ → Matrix (Fin n_l) (Fin n) ℝ) (P : ℕ → Matrix (Fin n) (Fin n_l) ℝ)
    (hr : r + 1 ≤ n_l) (ξ m L M ω : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) :
    simbaCoarseIter f R P hr ξ m L M ω x0 0 = x0 :=
  rfl

/-- Definitional step equation of `simbaCoarseIter` at `k + 1`. -/
@[simp, grind =]
theorem simbaCoarseIter_succ {n n_l r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : ℕ → Matrix (Fin n_l) (Fin n) ℝ) (P : ℕ → Matrix (Fin n) (Fin n_l) ℝ)
    (hr : r + 1 ≤ n_l) (ξ m L M ω : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    simbaCoarseIter f R P hr ξ m L M ω x0 (k + 1) =
      simbaCoarseStep f (R k) (P k) hr ξ m L M ω
        (simbaCoarseIter f R P hr ξ m L M ω x0 k) :=
  rfl

/-- Momentum-free Simba coarse iterates with fixed transfer operators `(R, P)` and joint norm
bound `ω = opNormBound R P`. -/
abbrev simbaCoarseConstIter {n n_l r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ)
    (hr : r + 1 ≤ n_l) (ξ m L M : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) :=
  simbaCoarseIter f (fun _ ↦ R) (fun _ ↦ P) hr ξ m L M (opNormBound R P) x0

/-- Norm upper bound on the Simba coarse direction: when `opNormBound R P ≤ ω`, `0 ≤ ω`, and
`0 < m`, `‖simbaCoarseDir R P (gradient f x) hr m‖ ≤ (ω ^ 2 / Real.sqrt m) * ‖gradient f x‖`. -/
theorem norm_simbaCoarseDir_le {n n_l r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ)
    (hr : r + 1 ≤ n_l) {m ω : ℝ} (hm : 0 < m) (hω : 0 ≤ ω) (hRP : opNormBound R P ≤ ω)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖simbaCoarseDir R P (gradient f x) hr m‖ ≤ (ω ^ 2 / Real.sqrt m) * ‖gradient f x‖ := by
  rw [simbaCoarseDir_def, norm_neg]
  have hP : l2OpNorm P ≤ ω := (l2OpNorm_right_le_opNormBound R P).trans hRP
  have hR : l2OpNorm R ≤ ω := (l2OpNorm_left_le_opNormBound R P).trans hRP
  have h1 : ‖euclidCLM P (euclidCLM (regInvSqrtPrecond (isHermitian_simbaCoarsePrecond R
      (gradient f x)) hr m) (euclidCLM R (gradient f x)))‖ ≤
      ω * ‖euclidCLM (regInvSqrtPrecond (isHermitian_simbaCoarsePrecond R (gradient f x)) hr m)
        (euclidCLM R (gradient f x))‖ :=
    (norm_euclidCLM_le P _).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
  have h2 : ‖euclidCLM (regInvSqrtPrecond (isHermitian_simbaCoarsePrecond R (gradient f x)) hr m)
      (euclidCLM R (gradient f x))‖ ≤
      (1 / Real.sqrt m) * ‖euclidCLM R (gradient f x)‖ :=
    norm_euclidCLM_regInvSqrtPrecond_le _ hr hm _
  have h3 : ‖euclidCLM R (gradient f x)‖ ≤ ω * ‖gradient f x‖ :=
    (norm_euclidCLM_le R _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
  have hstep : ω * ((1 / Real.sqrt m) * (ω * ‖gradient f x‖)) =
      (ω ^ 2 / Real.sqrt m) * ‖gradient f x‖ := by ring
  calc ‖euclidCLM P (euclidCLM (regInvSqrtPrecond (isHermitian_simbaCoarsePrecond R
          (gradient f x)) hr m) (euclidCLM R (gradient f x)))‖
      ≤ ω * ((1 / Real.sqrt m) * ‖euclidCLM R (gradient f x)‖) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hω)
    _ ≤ ω * ((1 / Real.sqrt m) * (ω * ‖gradient f x‖)) := by gcongr
    _ = (ω ^ 2 / Real.sqrt m) * ‖gradient f x‖ := hstep

/-- Coarse-decrement lower bound in terms of the restricted gradient: when `P = Rᵀ`, `0 < m ≤ M`,
and `‖euclidCLM R (gradient f x)‖ ^ 2 ≤ M`,
`(1 / Real.sqrt M) * ‖euclidCLM R (gradient f x)‖ ^ 2 ≤ coarseLambdaSq f R P hr m x`. -/
theorem le_coarseLambdaSq_restricted {n n_l r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {R : Matrix (Fin n_l) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n_l) ℝ} (hP : P = Rᵀ)
    (hr : r + 1 ≤ n_l) {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hR : ‖euclidCLM R (gradient f x)‖ ^ 2 ≤ M) :
    (1 / Real.sqrt M) * ‖euclidCLM R (gradient f x)‖ ^ 2 ≤ coarseLambdaSq f R P hr m x := by
  rw [coarseLambdaSq_eq_quadForm f R P hr m x]
  refine le_inner_prolong_regInvSqrtPrecond_restrict hP _ hr hm hmM (fun i ↦ ?_) (gradient f x)
  exact (sortedEigenvalues_simbaCoarsePrecond_le R (gradient f x) i).trans hR

/-- Coarse-decrement lower bound in terms of the full gradient: under `P = Rᵀ`, `0 < m ≤ M`,
`‖euclidCLM R (gradient f x)‖ ^ 2 ≤ M`, and `ξ * ‖gradient f x‖ ≤ ‖euclidCLM R (gradient f x)‖`
with `0 ≤ ξ`, `(ξ ^ 2 / Real.sqrt M) * ‖gradient f x‖ ^ 2 ≤ coarseLambdaSq f R P hr m x`. -/
theorem le_coarseLambdaSq {n n_l r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {R : Matrix (Fin n_l) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n_l) ℝ} (hP : P = Rᵀ)
    (hr : r + 1 ≤ n_l) {m M ξ : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hξ : 0 ≤ ξ)
    {x : EuclideanSpace ℝ (Fin n)} (hR : ‖euclidCLM R (gradient f x)‖ ^ 2 ≤ M)
    (hcap : ξ * ‖gradient f x‖ ≤ ‖euclidCLM R (gradient f x)‖) :
    (ξ ^ 2 / Real.sqrt M) * ‖gradient f x‖ ^ 2 ≤ coarseLambdaSq f R P hr m x := by
  have hM : 0 < M := hm.trans_le hmM
  have hsq : ξ ^ 2 * ‖gradient f x‖ ^ 2 ≤ ‖euclidCLM R (gradient f x)‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hξ (norm_nonneg _)) hcap 2
  calc (ξ ^ 2 / Real.sqrt M) * ‖gradient f x‖ ^ 2
      = (1 / Real.sqrt M) * (ξ ^ 2 * ‖gradient f x‖ ^ 2) := by ring
    _ ≤ (1 / Real.sqrt M) * ‖euclidCLM R (gradient f x)‖ ^ 2 := by gcongr
    _ ≤ coarseLambdaSq f R P hr m x := le_coarseLambdaSq_restricted f hP hr hm hmM hR

/-- One-step function-value decrease for `simbaCoarseStep` under `P = Rᵀ` and coarse capture. -/
theorem simbaCoarseStep_le_of_capture {n n_l r : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    {R : Matrix (Fin n_l) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n_l) ℝ} (hP : P = Rᵀ)
    (hr : r + 1 ≤ n_l) {ξ m M ω : ℝ} (hξ : 0 ≤ ξ) (hm : 0 < m) (hmM : m ≤ M)
    (hω : 0 < ω) (hRP : opNormBound R P ≤ ω) {x : EuclideanSpace ℝ (Fin n)}
    (hR : ‖euclidCLM R (gradient f x)‖ ^ 2 ≤ M)
    (hcap : ξ * ‖gradient f x‖ ≤ ‖euclidCLM R (gradient f x)‖) :
    f (simbaCoarseStep f R P hr ξ m L M ω x) ≤
      f x - (ξ ^ 4 * m / (2 * ω ^ 4 * M * L)) * ‖gradient f x‖ ^ 2 := by
  have hL : 0 < L := hf.lipschitz_pos
  have hM : 0 < M := hm.trans_le hmM
  have ht_nonneg : 0 ≤ coarseStepSize ξ m L M ω := by rw [coarseStepSize_def]; positivity
  have hdesc := hf.apply_add_smul_le x (simbaCoarseDir R P (gradient f x) hr m)
    (coarseStepSize ξ m L M ω)
  rw [← simbaCoarseStep_def f R P hr ξ m L M ω x] at hdesc
  have hlam := le_coarseLambdaSq f hP hr hm hmM hξ hR hcap
  have hinner : ⟪gradient f x, simbaCoarseDir R P (gradient f x) hr m⟫_ℝ =
      -coarseLambdaSq f R P hr m x := by rw [coarseLambdaSq_def, neg_neg]
  have hd_norm : ‖simbaCoarseDir R P (gradient f x) hr m‖ ^ 2 ≤
      (ω ^ 4 / m) * ‖gradient f x‖ ^ 2 := by
    have hn := norm_simbaCoarseDir_le f R P hr hm hω.le hRP x
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    rwa [mul_pow, div_pow, Real.sq_sqrt hm.le, show (ω ^ 2) ^ 2 = ω ^ 4 by ring] at hsq
  have hid : coarseStepSize ξ m L M ω * ((ξ ^ 2 / Real.sqrt M) * ‖gradient f x‖ ^ 2) -
      (coarseStepSize ξ m L M ω) ^ 2 * (L / 2) * ((ω ^ 4 / m) * ‖gradient f x‖ ^ 2) =
      (ξ ^ 4 * m / (2 * ω ^ 4 * M * L)) * ‖gradient f x‖ ^ 2 := by
    rw [coarseStepSize_def]
    have hsqM : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
    have hsqM_ne : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
    field_simp [hL.ne', hsqM_ne, hω.ne', hm.ne', hM.ne']; rw [hsqM]; ring
  calc f (simbaCoarseStep f R P hr ξ m L M ω x)
      ≤ f x + coarseStepSize ξ m L M ω * (-coarseLambdaSq f R P hr m x) +
          (coarseStepSize ξ m L M ω) ^ 2 * (L / 2) *
            ‖simbaCoarseDir R P (gradient f x) hr m‖ ^ 2 := by rwa [hinner] at hdesc
    _ ≤ f x - coarseStepSize ξ m L M ω * ((ξ ^ 2 / Real.sqrt M) * ‖gradient f x‖ ^ 2) +
          (coarseStepSize ξ m L M ω) ^ 2 * (L / 2) * ((ω ^ 4 / m) * ‖gradient f x‖ ^ 2) := by
        have h1 : coarseStepSize ξ m L M ω * (-coarseLambdaSq f R P hr m x) ≤
            -(coarseStepSize ξ m L M ω * ((ξ ^ 2 / Real.sqrt M) * ‖gradient f x‖ ^ 2)) := by
          rw [mul_neg, neg_le_neg_iff]; exact mul_le_mul_of_nonneg_left hlam ht_nonneg
        have h2 : (coarseStepSize ξ m L M ω) ^ 2 * (L / 2) *
              ‖simbaCoarseDir R P (gradient f x) hr m‖ ^ 2 ≤
            (coarseStepSize ξ m L M ω) ^ 2 * (L / 2) * ((ω ^ 4 / m) * ‖gradient f x‖ ^ 2) := by
          gcongr
        linarith
    _ = f x - (ξ ^ 4 * m / (2 * ω ^ 4 * M * L)) * ‖gradient f x‖ ^ 2 := by linarith [hid]

/-- One-step suboptimality contraction for `simbaCoarseStep`. -/
theorem simbaCoarseStep_sub_minimizer_le {n n_l r : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    {R : Matrix (Fin n_l) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n_l) ℝ} (hP : P = Rᵀ)
    (hr : r + 1 ≤ n_l) {ξ m M ω : ℝ} (hξ : 0 ≤ ξ) (hm : 0 < m) (hmM : m ≤ M)
    (hω : 0 < ω) (hRP : opNormBound R P ≤ ω) {x : EuclideanSpace ℝ (Fin n)}
    (hR : ‖euclidCLM R (gradient f x)‖ ^ 2 ≤ M)
    (hcap : ξ * ‖gradient f x‖ ≤ ‖euclidCLM R (gradient f x)‖) :
    f (simbaCoarseStep f R P hr ξ m L M ω x) - f (minimizer hf) ≤
      coarseContractionFactor ξ m μ ω M L * (f x - f (minimizer hf)) := by
  have hdec := simbaCoarseStep_le_of_capture hf hP hr hξ hm hmM hω hRP hR hcap
  have hL : 0 < L := hf.lipschitz_pos
  have hM : 0 < M := hm.trans_le hmM
  have hsub := hf.sub_minimizer_le_of_grad_sq_decrease (by positivity) hdec
  have hc : 1 - 2 * μ * (ξ ^ 4 * m / (2 * ω ^ 4 * M * L)) =
      coarseContractionFactor ξ m μ ω M L := by rw [coarseContractionFactor_def]; field_simp
  rwa [hc] at hsub

private theorem coarse_capture_le_of_ne_zero {n n_l : ℕ}
    (R : Matrix (Fin n_l) (Fin n) ℝ) (ξ : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (h : g ≠ 0 → ξ * ‖g‖ < ‖euclidCLM R g‖) : ξ * ‖g‖ ≤ ‖euclidCLM R g‖ := by
  by_cases hg : g = 0
  · subst hg; simp
  · exact (h hg).le

/-- Sublevel bound for the restricted gradient `‖R ∇f(x)‖^2 ≤ M` when `f x ≤ f x0`. -/
theorem norm_restrict_grad_sq_le_of_sublevel {n n_l : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    {R : Matrix (Fin n_l) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n_l) ℝ}
    {ω M : ℝ} (hRP : opNormBound R P ≤ ω)
    {x x0 : EuclideanSpace ℝ (Fin n)} (hx : f x ≤ f x0)
    (hM_init : 2 * L * ω ^ 2 * (f x0 - f (minimizer hf)) ≤ M) :
    ‖euclidCLM R (gradient f x)‖ ^ 2 ≤ M := by
  have hR : l2OpNorm R ≤ ω := (l2OpNorm_left_le_opNormBound R P).trans hRP
  have h1 : ‖euclidCLM R (gradient f x)‖ ^ 2 ≤ ω ^ 2 * ‖gradient f x‖ ^ 2 := by
    have hn : ‖euclidCLM R (gradient f x)‖ ≤ ω * ‖gradient f x‖ :=
      (norm_euclidCLM_le R _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    rwa [mul_pow] at hsq
  have h2 : ω ^ 2 * ‖gradient f x‖ ^ 2 ≤ ω ^ 2 * (2 * L * (f x0 - f (minimizer hf))) :=
    mul_le_mul_of_nonneg_left (hf.norm_grad_sq_le_of_le hx) (sq_nonneg ω)
  calc ‖euclidCLM R (gradient f x)‖ ^ 2
      ≤ ω ^ 2 * (2 * L * (f x0 - f (minimizer hf))) := h1.trans h2
    _ = 2 * L * ω ^ 2 * (f x0 - f (minimizer hf)) := by ring
    _ ≤ M := hM_init

/-- Sublevel implication `f x ≤ f x0` from geometric suboptimality contraction. -/
theorem geometric_sublevel_le {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) {c : ℝ} (hc : c ∈ Set.Ioo 0 1)
    {x x0 : EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hk : f x - f (minimizer hf) ≤ c ^ k * (f x0 - f (minimizer hf))) :
    f x ≤ f x0 := by
  have h1 : f x - f (minimizer hf) ≤ 1 * (f x0 - f (minimizer hf)) :=
    hk.trans (mul_le_mul_of_nonneg_right (pow_le_one₀ hc.1.le hc.2.le) (suboptimality_nonneg hf x0))
  linarith

/-- Inductive sublevel, preconditioner, and geometric decay bounds along `simbaCoarseIter`. -/
theorem coarse_steps_inductive_bounds_seq {n n_l r : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    {R : ℕ → Matrix (Fin n_l) (Fin n) ℝ} {P : ℕ → Matrix (Fin n) (Fin n_l) ℝ}
    (hr : r + 1 ≤ n_l) {ξ m M ω : ℝ}
    (hTrans : ∀ k : ℕ, IsTransferPair (R k) (P k))
    (hω_pos : 0 < ω) (hRP : ∀ k : ℕ, opNormBound (R k) (P k) ≤ ω)
    (hξ : 0 < ξ) (hξω : ξ < ω) (hm : 0 < m) (hmM : m ≤ M)
    (x0 : EuclideanSpace ℝ (Fin n))
    (hM_init : 2 * L * ω ^ 2 * (f x0 - f (minimizer hf)) ≤ M)
    (hCoarse : ∀ k : ℕ,
      gradient f (simbaCoarseIter f R P hr ξ m L M ω x0 k) ≠ 0 →
        ξ * ‖gradient f (simbaCoarseIter f R P hr ξ m L M ω x0 k)‖ <
          ‖euclidCLM (R k) (gradient f (simbaCoarseIter f R P hr ξ m L M ω x0 k))‖) (k : ℕ) :
    let x := simbaCoarseIter f R P hr ξ m L M ω x0
    let c_hat := coarseContractionFactor ξ m μ ω M L
    f (x k) - f (minimizer hf) ≤ c_hat ^ k * (f x0 - f (minimizer hf)) ∧
      ‖euclidCLM (R k) (gradient f (x k))‖ ^ 2 ≤ M ∧
        (M • (1 : Matrix (Fin n_l) (Fin n_l) ℝ) -
          regPrecond (isHermitian_simbaCoarsePrecond (R k) (gradient f (x k))) hr m).PosSemidef :=
  by
  dsimp only
  set x := simbaCoarseIter f R P hr ξ m L M ω x0
  set c_hat := coarseContractionFactor ξ m μ ω M L
  have hc_mem := coarseContractionFactor_mem_Ioo hf.mu_pos hf.mu_lt_lipschitz hm hmM hξ hξω
  have hmain : ∀ j : ℕ, f (x j) - f (minimizer hf) ≤ c_hat ^ j * (f x0 - f (minimizer hf)) := by
    intro j
    induction j with
    | zero => simp [x]
    | succ j ih =>
      have hfxj : f (x j) ≤ f x0 := geometric_sublevel_le hf hc_mem ih
      have hRj := norm_restrict_grad_sq_le_of_sublevel hf (hRP j) hfxj hM_init
      have hstep : f (x (j + 1)) - f (minimizer hf) ≤ c_hat * (f (x j) - f (minimizer hf)) := by
        simpa [x, simbaCoarseIter_succ, c_hat] using
          simbaCoarseStep_sub_minimizer_le hf (hTrans j).1 hr hξ.le hm hmM hω_pos (hRP j) hRj
            (coarse_capture_le_of_ne_zero (R j) ξ _ (hCoarse j))
      calc f (x (j + 1)) - f (minimizer hf)
          ≤ c_hat * (f (x j) - f (minimizer hf)) := hstep
        _ ≤ c_hat * (c_hat ^ j * (f x0 - f (minimizer hf))) :=
            mul_le_mul_of_nonneg_left ih hc_mem.1.le
        _ = c_hat ^ (j + 1) * (f x0 - f (minimizer hf)) := by rw [pow_succ']; ring
  have hk_dec := hmain k
  have hfxk : f (x k) ≤ f x0 := geometric_sublevel_le hf hc_mem hk_dec
  have hRk := norm_restrict_grad_sq_le_of_sublevel hf (hRP k) hfxk hM_init
  refine ⟨hk_dec, hRk, posSemidef_smul_one_sub_regPrecond _ hr hmM fun i ↦ ?_⟩
  exact (sortedEigenvalues_simbaCoarsePrecond_le (R k) (gradient f (x k)) i).trans hRk

/-- Explicit per-step linear contraction for `simbaCoarseIter`. -/
theorem coarse_steps_explicit_rate_seq {n n_l r : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    {R : ℕ → Matrix (Fin n_l) (Fin n) ℝ} {P : ℕ → Matrix (Fin n) (Fin n_l) ℝ}
    (hr : r + 1 ≤ n_l) {ξ m M ω : ℝ}
    (hTrans : ∀ k : ℕ, IsTransferPair (R k) (P k))
    (hω_pos : 0 < ω) (hRP : ∀ k : ℕ, opNormBound (R k) (P k) ≤ ω)
    (hξ : 0 < ξ) (hξω : ξ < ω) (hm : 0 < m) (hmM : m ≤ M)
    (x0 : EuclideanSpace ℝ (Fin n))
    (hM_init : 2 * L * ω ^ 2 * (f x0 - f (minimizer hf)) ≤ M)
    (hCoarse : ∀ k : ℕ,
      gradient f (simbaCoarseIter f R P hr ξ m L M ω x0 k) ≠ 0 →
        ξ * ‖gradient f (simbaCoarseIter f R P hr ξ m L M ω x0 k)‖ <
          ‖euclidCLM (R k) (gradient f (simbaCoarseIter f R P hr ξ m L M ω x0 k))‖) (k : ℕ) :
    let x := simbaCoarseIter f R P hr ξ m L M ω x0
    f (x (k + 1)) - f (minimizer hf) ≤
      coarseContractionFactor ξ m μ ω M L * (f (x k) - f (minimizer hf)) := by
  have hbound := coarse_steps_inductive_bounds_seq hf hr hTrans hω_pos hRP hξ hξω hm hmM x0
    hM_init hCoarse k
  exact simbaCoarseStep_sub_minimizer_le hf (hTrans k).1 hr hξ.le hm hmM hω_pos (hRP k)
    hbound.2.1 (coarse_capture_le_of_ne_zero (R k) ξ _ (hCoarse k))

/-- Existential linear convergence for `simbaCoarseIter` with time-varying transfer operators
`(R k, P k)`: there exists `c_hat ∈ Set.Ioo 0 1` such that every step contracts suboptimality by
at least `c_hat`. -/
theorem coarse_steps_linear_convergence_seq {n n_l r : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    {R : ℕ → Matrix (Fin n_l) (Fin n) ℝ} {P : ℕ → Matrix (Fin n) (Fin n_l) ℝ}
    (hr : r + 1 ≤ n_l) {ξ m M ω : ℝ}
    (hTrans : ∀ k : ℕ, IsTransferPair (R k) (P k))
    (hω_pos : 0 < ω) (hRP : ∀ k : ℕ, opNormBound (R k) (P k) ≤ ω)
    (hξ : 0 < ξ) (hξω : ξ < ω) (hm : 0 < m) (hmM : m ≤ M)
    (x0 : EuclideanSpace ℝ (Fin n))
    (hM_init : 2 * L * ω ^ 2 * (f x0 - f (minimizer hf)) ≤ M)
    (hCoarse : ∀ k : ℕ,
      gradient f (simbaCoarseIter f R P hr ξ m L M ω x0 k) ≠ 0 →
        ξ * ‖gradient f (simbaCoarseIter f R P hr ξ m L M ω x0 k)‖ <
          ‖euclidCLM (R k) (gradient f (simbaCoarseIter f R P hr ξ m L M ω x0 k))‖) :
    ∃ c_hat ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
      f (simbaCoarseIter f R P hr ξ m L M ω x0 (k + 1)) - f (minimizer hf) ≤
        c_hat * (f (simbaCoarseIter f R P hr ξ m L M ω x0 k) - f (minimizer hf)) :=
  ⟨coarseContractionFactor ξ m μ ω M L,
    coarseContractionFactor_mem_Ioo hf.mu_pos hf.mu_lt_lipschitz hm hmM hξ hξω,
    coarse_steps_explicit_rate_seq hf hr hTrans hω_pos hRP hξ hξω hm hmM x0 hM_init hCoarse⟩

/-- Fixed-operator linear convergence for `simbaCoarseConstIter`, matching the coarse-step
theorem with `ξ ∈ Set.Ioo 0 (min 1 (l2OpNorm R))` and `ω = opNormBound R P = l2OpNorm R`. -/
theorem coarse_steps_linear_convergence {n n_l r : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    {R : Matrix (Fin n_l) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n_l) ℝ}
    (hRP : IsTransferPair R P) (hr : r + 1 ≤ n_l) {ξ m M : ℝ}
    (hξ : ξ ∈ Set.Ioo 0 (min 1 (l2OpNorm R))) (hm : 0 < m) (hmM : m ≤ M)
    (x0 : EuclideanSpace ℝ (Fin n))
    (hM_init : 2 * L * (opNormBound R P) ^ 2 * (f x0 - f (minimizer hf)) ≤ M)
    (hCoarse : ∀ k : ℕ,
      gradient f (simbaCoarseConstIter f R P hr ξ m L M x0 k) ≠ 0 →
        ξ * ‖gradient f (simbaCoarseConstIter f R P hr ξ m L M x0 k)‖ <
          ‖euclidCLM R (gradient f (simbaCoarseConstIter f R P hr ξ m L M x0 k))‖) :
    ∃ c_hat ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
      f (simbaCoarseConstIter f R P hr ξ m L M x0 (k + 1)) - f (minimizer hf) ≤
        c_hat * (f (simbaCoarseConstIter f R P hr ξ m L M x0 k) - f (minimizer hf)) := by
  have hn_l : 0 < n_l := Nat.lt_of_lt_of_le (Nat.zero_lt_succ r) hr
  have hω_pos : 0 < opNormBound R P := opNormBound_pos_of_isTransferPair hRP hn_l
  have hξω : ξ < opNormBound R P := by
    have h1 : ξ < l2OpNorm R := lt_of_lt_of_le hξ.2 (min_le_right _ _)
    rwa [opNormBound_eq_of_transpose hRP.1]
  exact coarse_steps_linear_convergence_seq hf hr (fun _ ↦ hRP) hω_pos (fun _ ↦ le_rfl) hξ.1 hξω
    hm hmM x0 hM_init hCoarse

/-- Geometric squeeze convergence helper for suboptimality sequences. -/
theorem tendsto_suboptimality_of_geometric {c u0 : ℝ} (hc : c ∈ Set.Ioo 0 1)
    {u : ℕ → ℝ} (hu_nonneg : ∀ k, 0 ≤ u k) (hu_le : ∀ k, u k ≤ c ^ k * u0) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun k : ℕ ↦ c ^ k * u0) Filter.atTop (nhds (0 * u0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc.1.le hc.2).mul_const u0
  rw [zero_mul] at hpow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow hu_nonneg hu_le

private theorem geometric_le_eps_of_log_bound {c_hat u0 ε : ℝ} (hc : c_hat ∈ Set.Ioo 0 1)
    (hε : 0 < ε) (hu0 : 0 < u0) {k : ℕ}
    (hk : Real.log (u0 / ε) / Real.log (1 / c_hat) ≤ (k : ℝ)) :
    c_hat ^ k * u0 ≤ ε := by
  have hc_pos : 0 < c_hat := hc.1
  have hinv_gt : 1 < 1 / c_hat := (one_lt_div hc_pos).mpr hc.2
  have hk_mul : Real.log (u0 / ε) ≤ (k : ℝ) * Real.log (1 / c_hat) :=
    (div_le_iff₀ (Real.log_pos hinv_gt)).mp hk
  have hk_pow : Real.log (u0 / ε) ≤ Real.log ((1 / c_hat) ^ (k : ℝ)) := by
    rwa [Real.log_rpow (zero_lt_one.trans hinv_gt)]
  have hratio : u0 / ε ≤ (1 / c_hat) ^ (k : ℝ) :=
    (Real.log_le_log_iff (div_pos hu0 hε) (Real.rpow_pos_of_pos (zero_lt_one.trans hinv_gt) _)).mp
      hk_pow
  rw [one_div, Real.inv_rpow hc_pos.le, Real.rpow_natCast, div_le_iff₀ hε] at hratio
  have hcpow_pos : 0 < c_hat ^ k := pow_pos hc_pos k
  have hmul := mul_le_mul_of_nonneg_left hratio hcpow_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hcpow_pos.ne', one_mul] at hmul

/-- Function values along `simbaCoarseIter` converge to the optimal value `f (minimizer hf)`. -/
theorem coarse_steps_tendsto {n n_l r : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    {R : ℕ → Matrix (Fin n_l) (Fin n) ℝ} {P : ℕ → Matrix (Fin n) (Fin n_l) ℝ}
    (hr : r + 1 ≤ n_l) {ξ m M ω : ℝ}
    (hTrans : ∀ k : ℕ, IsTransferPair (R k) (P k))
    (hω_pos : 0 < ω) (hRP : ∀ k : ℕ, opNormBound (R k) (P k) ≤ ω)
    (hξ : 0 < ξ) (hξω : ξ < ω) (hm : 0 < m) (hmM : m ≤ M)
    (x0 : EuclideanSpace ℝ (Fin n))
    (hM_init : 2 * L * ω ^ 2 * (f x0 - f (minimizer hf)) ≤ M)
    (hCoarse : ∀ k : ℕ,
      gradient f (simbaCoarseIter f R P hr ξ m L M ω x0 k) ≠ 0 →
        ξ * ‖gradient f (simbaCoarseIter f R P hr ξ m L M ω x0 k)‖ <
          ‖euclidCLM (R k) (gradient f (simbaCoarseIter f R P hr ξ m L M ω x0 k))‖) :
    Filter.Tendsto (fun k ↦ f (simbaCoarseIter f R P hr ξ m L M ω x0 k))
      Filter.atTop (nhds (f (minimizer hf))) := by
  have hc_mem := coarseContractionFactor_mem_Ioo hf.mu_pos hf.mu_lt_lipschitz hm hmM hξ hξω
  have hsub_tend := tendsto_suboptimality_of_geometric hc_mem (fun k ↦ suboptimality_nonneg hf _)
    (fun k ↦ (coarse_steps_inductive_bounds_seq hf hr hTrans hω_pos hRP hξ hξω hm hmM x0
      hM_init hCoarse k).1)
  simpa using hsub_tend.add_const (f (minimizer hf))

/-- Iteration-complexity bound for `simbaCoarseIter`: guarded by `0 < ε` and `x0 ≠ minimizer hf`,
any `k ≥ coarseIterationBound ...` achieves `f (x k) - f (minimizer hf) ≤ ε`. -/
theorem coarse_steps_iteration_complexity {n n_l r : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    {R : ℕ → Matrix (Fin n_l) (Fin n) ℝ} {P : ℕ → Matrix (Fin n) (Fin n_l) ℝ}
    (hr : r + 1 ≤ n_l) {ξ m M ω : ℝ}
    (hTrans : ∀ k : ℕ, IsTransferPair (R k) (P k))
    (hω_pos : 0 < ω) (hRP : ∀ k : ℕ, opNormBound (R k) (P k) ≤ ω)
    (hξ : 0 < ξ) (hξω : ξ < ω) (hm : 0 < m) (hmM : m ≤ M)
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ≠ minimizer hf)
    (hM_init : 2 * L * ω ^ 2 * (f x0 - f (minimizer hf)) ≤ M)
    (hCoarse : ∀ k : ℕ,
      gradient f (simbaCoarseIter f R P hr ξ m L M ω x0 k) ≠ 0 →
        ξ * ‖gradient f (simbaCoarseIter f R P hr ξ m L M ω x0 k)‖ <
          ‖euclidCLM (R k) (gradient f (simbaCoarseIter f R P hr ξ m L M ω x0 k))‖)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (hk : coarseIterationBound (f x0) (f (minimizer hf)) ε
      (coarseContractionFactor ξ m μ ω M L) ≤ (k : ℝ)) :
    f (simbaCoarseIter f R P hr ξ m L M ω x0 k) - f (minimizer hf) ≤ ε := by
  have hc_mem := coarseContractionFactor_mem_Ioo hf.mu_pos hf.mu_lt_lipschitz hm hmM hξ hξω
  have hdec := (coarse_steps_inductive_bounds_seq hf hr hTrans hω_pos hRP hξ hξω hm hmM x0
    hM_init hCoarse k).1
  rw [coarseIterationBound_def] at hk
  exact hdec.trans (geometric_le_eps_of_log_bound hc_mem hε ((suboptimality_pos_iff hf).mpr hx0) hk)

/-- Explicit ceiling-iteration `ε`-accuracy bound for `simbaCoarseIter`. -/
theorem coarse_steps_ceil_accuracy {n n_l r : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    {R : ℕ → Matrix (Fin n_l) (Fin n) ℝ} {P : ℕ → Matrix (Fin n) (Fin n_l) ℝ}
    (hr : r + 1 ≤ n_l) {ξ m M ω : ℝ}
    (hTrans : ∀ k : ℕ, IsTransferPair (R k) (P k))
    (hω_pos : 0 < ω) (hRP : ∀ k : ℕ, opNormBound (R k) (P k) ≤ ω)
    (hξ : 0 < ξ) (hξω : ξ < ω) (hm : 0 < m) (hmM : m ≤ M)
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ≠ minimizer hf)
    (hM_init : 2 * L * ω ^ 2 * (f x0 - f (minimizer hf)) ≤ M)
    (hCoarse : ∀ k : ℕ,
      gradient f (simbaCoarseIter f R P hr ξ m L M ω x0 k) ≠ 0 →
        ξ * ‖gradient f (simbaCoarseIter f R P hr ξ m L M ω x0 k)‖ <
          ‖euclidCLM (R k) (gradient f (simbaCoarseIter f R P hr ξ m L M ω x0 k))‖)
    {ε : ℝ} (hε : 0 < ε) :
    let K := Nat.ceil (coarseIterationBound (f x0) (f (minimizer hf)) ε
      (coarseContractionFactor ξ m μ ω M L))
    f (simbaCoarseIter f R P hr ξ m L M ω x0 K) - f (minimizer hf) ≤ ε :=
  coarse_steps_iteration_complexity hf hr hTrans hω_pos hRP hξ hξω hm hmM hx0 hM_init hCoarse
    hε _ (Nat.le_ceil _)

end CoarseSteps

/-! ### Fine-step linear convergence (Theorem 3.5), sharp comparison, and adaptive switching -/

section FineAndAdaptiveSteps

/-- Fine step size `t = m / (L * √M)`. -/
def fineStepSize (m L M : ℝ) : ℝ := m / (L * Real.sqrt M)

/-- Definitional formula for `fineStepSize`. -/
theorem fineStepSize_def (m L M : ℝ) : fineStepSize m L M = m / (L * Real.sqrt M) := rfl

/-- Strict positivity of `fineStepSize` for positive parameters. -/
theorem fineStepSize_pos {m L M : ℝ} (hm : 0 < m) (hL : 0 < L) (hM : 0 < M) :
    0 < fineStepSize m L M := by
  rw [fineStepSize_def]; have hsqM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM; positivity

/-- Fine linear contraction factor `c = 1 - m * μ / (M * L)`. -/
def fineContractionFactor (m μ M L : ℝ) : ℝ := 1 - m * μ / (M * L)

/-- Definitional formula for `fineContractionFactor`. -/
theorem fineContractionFactor_def (m μ M L : ℝ) :
    fineContractionFactor m μ M L = 1 - m * μ / (M * L) := rfl

/-- Strict interval membership `fineContractionFactor m μ M L ∈ Set.Ioo 0 1` when `0 < μ < L` and
`0 < m ≤ M`. -/
theorem fineContractionFactor_mem_Ioo {m μ M L : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (hm : 0 < m) (hmM : m ≤ M) :
    fineContractionFactor m μ M L ∈ Set.Ioo 0 1 := by
  rw [fineContractionFactor_def, Set.mem_Ioo]
  have hL : 0 < L := hμ.trans hμL
  have hM : 0 < M := hm.trans_le hmM
  have hnum : 0 < m * μ := by positivity
  have hden : 0 < M * L := by positivity
  have hlt : m * μ < M * L := calc
    m * μ ≤ M * μ := by gcongr
    _ < M * L := by gcongr
  refine ⟨sub_pos.mpr ((div_lt_one hden).mpr hlt), ?_⟩
  linarith [div_pos hnum hden]

/-- Logarithmic fine iteration-complexity bound `log ((f₀ - f*) / ε) / log (1 / c)`. -/
def fineIterationBound (f0 fStar ε c : ℝ) : ℝ :=
  Real.log ((f0 - fStar) / ε) / Real.log (1 / c)

/-- Definitional formula for `fineIterationBound`. -/
theorem fineIterationBound_def (f0 fStar ε c : ℝ) :
    fineIterationBound f0 fStar ε c = Real.log ((f0 - fStar) / ε) / Real.log (1 / c) := rfl

/-- One momentum-free Simba fine step `x + fineStepSize m L M • simbaFineDir (gradient f x) hr m`.
-/
def simbaFineStep {n r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hr : r + 1 ≤ n) (m L M : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x + fineStepSize m L M • simbaFineDir (gradient f x) hr m

/-- Definitional formula for `simbaFineStep`. -/
theorem simbaFineStep_def {n r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hr : r + 1 ≤ n) (m L M : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    simbaFineStep f hr m L M x = x + fineStepSize m L M • simbaFineDir (gradient f x) hr m := rfl

/-- Momentum-free Simba fine iterate sequence `x_{k+1} = simbaFineStep f hr m L M x_k`. -/
def simbaFineIter {n r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hr : r + 1 ≤ n) (m L M : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x0
  | k + 1 => simbaFineStep f hr m L M (simbaFineIter f hr m L M x0 k)

/-- Definitional equation of `simbaFineIter` at index `0`. -/
@[simp, grind =]
theorem simbaFineIter_zero {n r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hr : r + 1 ≤ n) (m L M : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) :
    simbaFineIter f hr m L M x0 0 = x0 := rfl

/-- Definitional step equation of `simbaFineIter` at `k + 1`. -/
@[simp, grind =]
theorem simbaFineIter_succ {n r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hr : r + 1 ≤ n) (m L M : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    simbaFineIter f hr m L M x0 (k + 1) =
      simbaFineStep f hr m L M (simbaFineIter f hr m L M x0 k) := rfl

/-- Exact bridge identity: `simbaFineStep` equals `simbaCoarseStep` with identity transfer
operators `R = 1, P = 1` and parameters `ξ = 1, ω = 1`. -/
theorem simbaFineStep_eq_simbaCoarseStep_one {n r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hr : r + 1 ≤ n) (m L M : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    simbaFineStep f hr m L M x =
      simbaCoarseStep f (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
        hr 1 m L M 1 x := by
  rw [simbaFineStep_def, simbaCoarseStep_def, fineStepSize_def, coarseStepSize_def,
    simbaCoarseDir_one]
  ring_nf

private theorem simbaFineStep_le {n r : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) (hr : r + 1 ≤ n) {m M : ℝ} (hm : 0 < m)
    (hmM : m ≤ M) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖gradient f x‖ ^ 2 ≤ M) :
    f (simbaFineStep f hr m L M x) ≤ f x - (m / (2 * M * L)) * ‖gradient f x‖ ^ 2 := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have hn : 0 < n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ r) hr
    exact ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨0, hn⟩) h
      simp at h0⟩⟩
  have h1 : opNormBound (1 : Matrix (Fin n) (Fin n) ℝ) 1 ≤ 1 := by
    rw [opNormBound_def, l2OpNorm_def, euclidCLM_one, ContinuousLinearMap.norm_id, max_self]
  have hR : ‖euclidCLM (1 : Matrix (Fin n) (Fin n) ℝ) (gradient f x)‖ ^ 2 ≤ M := by simpa using hx
  have hcap : 1 * ‖gradient f x‖ ≤
      ‖euclidCLM (1 : Matrix (Fin n) (Fin n) ℝ) (gradient f x)‖ := by simp
  have hdec := simbaCoarseStep_le_of_capture hf (R := 1) (P := 1) (by simp) hr zero_le_one hm hmM
    zero_lt_one h1 hR hcap
  rw [← simbaFineStep_eq_simbaCoarseStep_one] at hdec
  simpa using hdec

/-- One-step suboptimality contraction for `simbaFineStep` whenever `0 < m ≤ M` and
`‖gradient f x‖ ^ 2 ≤ M`. -/
theorem simbaFineStep_sub_minimizer_le {n r : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) (hr : r + 1 ≤ n) {m M : ℝ} (hm : 0 < m)
    (hmM : m ≤ M) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖gradient f x‖ ^ 2 ≤ M) :
    f (simbaFineStep f hr m L M x) - f (minimizer hf) ≤
      fineContractionFactor m μ M L * (f x - f (minimizer hf)) := by
  have hM : 0 < M := hm.trans_le hmM
  have hL : 0 < L := hf.lipschitz_pos
  have hdec := simbaFineStep_le hf hr hm hmM hx
  have hsub := hf.sub_minimizer_le_of_grad_sq_decrease (by positivity) hdec
  have hc : 1 - 2 * μ * (m / (2 * M * L)) = fineContractionFactor m μ M L := by
    rw [fineContractionFactor_def]; field_simp
  rwa [hc] at hsub

/-- Explicit per-step contraction, geometric decay, and preconditioner spectrum upper bound for
`simbaFineIter` (Theorem 3.5). -/
theorem fine_steps_explicit_rate {n r : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) (hr : r + 1 ≤ n) {m M : ℝ} (hm : 0 < m)
    (hmM : m ≤ M) (x0 : EuclideanSpace ℝ (Fin n))
    (hM_init : 2 * L * (f x0 - f (minimizer hf)) ≤ M) (k : ℕ) :
    let x := simbaFineIter f hr m L M x0
    let c := fineContractionFactor m μ M L
    f (x (k + 1)) - f (minimizer hf) ≤ c * (f (x k) - f (minimizer hf)) ∧
      f (x k) - f (minimizer hf) ≤ c ^ k * (f x0 - f (minimizer hf)) ∧
      (M • (1 : Matrix (Fin n) (Fin n) ℝ) -
        regPrecond (isHermitian_simbaFinePrecond (gradient f (x k))) hr m).PosSemidef := by
  dsimp only
  set x := simbaFineIter f hr m L M x0
  set c := fineContractionFactor m μ M L
  have hc_mem := fineContractionFactor_mem_Ioo hf.mu_pos hf.mu_lt_lipschitz hm hmM
  have hmain : ∀ j : ℕ, f (x j) - f (minimizer hf) ≤ c ^ j * (f x0 - f (minimizer hf)) := by
    intro j
    induction j with
    | zero => simp [x]
    | succ j ih =>
      have hfxj : f (x j) ≤ f x0 := geometric_sublevel_le hf hc_mem ih
      have hgradj : ‖gradient f (x j)‖ ^ 2 ≤ M := (hf.norm_grad_sq_le_of_le hfxj).trans hM_init
      calc f (x (j + 1)) - f (minimizer hf)
          ≤ c * (f (x j) - f (minimizer hf)) := simbaFineStep_sub_minimizer_le hf hr hm hmM hgradj
        _ ≤ c * (c ^ j * (f x0 - f (minimizer hf))) :=
            mul_le_mul_of_nonneg_left ih hc_mem.1.le
        _ = c ^ (j + 1) * (f x0 - f (minimizer hf)) := by rw [pow_succ']; ring
  have hk_dec := hmain k
  have hfxk : f (x k) ≤ f x0 := geometric_sublevel_le hf hc_mem hk_dec
  have hgradk : ‖gradient f (x k)‖ ^ 2 ≤ M := (hf.norm_grad_sq_le_of_le hfxk).trans hM_init
  refine ⟨simbaFineStep_sub_minimizer_le hf hr hm hmM hgradk, hk_dec,
    posSemidef_smul_one_sub_regPrecond _ hr hmM fun i ↦ ?_⟩
  exact (sortedEigenvalues_simbaFinePrecond_le (gradient f (x k)) i).trans hgradk

/-- Existential linear convergence for `simbaFineIter`: there exists `c ∈ Set.Ioo 0 1` such that
`f (x (k + 1)) - f (minimizer hf) ≤ c * (f (x k) - f (minimizer hf))` for all `k`. -/
theorem fine_steps_linear_convergence {n r : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) (hr : r + 1 ≤ n) {m M : ℝ} (hm : 0 < m)
    (hmM : m ≤ M) (x0 : EuclideanSpace ℝ (Fin n))
    (hM_init : 2 * L * (f x0 - f (minimizer hf)) ≤ M) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
      f (simbaFineIter f hr m L M x0 (k + 1)) - f (minimizer hf) ≤
        c * (f (simbaFineIter f hr m L M x0 k) - f (minimizer hf)) :=
  ⟨fineContractionFactor m μ M L,
    fineContractionFactor_mem_Ioo hf.mu_pos hf.mu_lt_lipschitz hm hmM,
    fun k ↦ (fine_steps_explicit_rate hf hr hm hmM x0 hM_init k).1⟩

/-- Function values along `simbaFineIter` converge to the optimal value `f (minimizer hf)`. -/
theorem fine_steps_tendsto {n r : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) (hr : r + 1 ≤ n) {m M : ℝ} (hm : 0 < m)
    (hmM : m ≤ M) (x0 : EuclideanSpace ℝ (Fin n))
    (hM_init : 2 * L * (f x0 - f (minimizer hf)) ≤ M) :
    Filter.Tendsto (fun k ↦ f (simbaFineIter f hr m L M x0 k))
      Filter.atTop (nhds (f (minimizer hf))) := by
  have hc_mem := fineContractionFactor_mem_Ioo hf.mu_pos hf.mu_lt_lipschitz hm hmM
  have hsub_tend := tendsto_suboptimality_of_geometric hc_mem (fun k ↦ suboptimality_nonneg hf _)
    (fun k ↦ (fine_steps_explicit_rate hf hr hm hmM x0 hM_init k).2.1)
  simpa using hsub_tend.add_const (f (minimizer hf))

/-- Iteration-complexity bound for `simbaFineIter`: guarded by `0 < ε` and `x0 ≠ minimizer hf`,
any `k ≥ fineIterationBound (f x0) (f (minimizer hf)) ε (fineContractionFactor m μ M L)`
satisfies `f (x k) - f (minimizer hf) ≤ ε`. -/
theorem fine_steps_iteration_complexity {n r : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) (hr : r + 1 ≤ n) {m M : ℝ} (hm : 0 < m)
    (hmM : m ≤ M) {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ≠ minimizer hf)
    (hM_init : 2 * L * (f x0 - f (minimizer hf)) ≤ M)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (hk : fineIterationBound (f x0) (f (minimizer hf)) ε
      (fineContractionFactor m μ M L) ≤ (k : ℝ)) :
    f (simbaFineIter f hr m L M x0 k) - f (minimizer hf) ≤ ε := by
  have hc_mem := fineContractionFactor_mem_Ioo hf.mu_pos hf.mu_lt_lipschitz hm hmM
  have hdec := (fine_steps_explicit_rate hf hr hm hmM x0 hM_init k).2.1
  rw [fineIterationBound_def] at hk
  exact hdec.trans (geometric_le_eps_of_log_bound hc_mem hε ((suboptimality_pos_iff hf).mpr hx0) hk)

/-- Explicit ceiling-iteration `ε`-accuracy bound for `simbaFineIter`. -/
theorem fine_steps_ceil_accuracy {n r : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) (hr : r + 1 ≤ n) {m M : ℝ} (hm : 0 < m)
    (hmM : m ≤ M) {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ≠ minimizer hf)
    (hM_init : 2 * L * (f x0 - f (minimizer hf)) ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    let K := Nat.ceil (fineIterationBound (f x0) (f (minimizer hf)) ε
      (fineContractionFactor m μ M L))
    f (simbaFineIter f hr m L M x0 K) - f (minimizer hf) ≤ ε :=
  fine_steps_iteration_complexity hf hr hm hmM hx0 hM_init hε _ (Nat.le_ceil _)

/-- Sharp rate comparison between fine and coarse contraction factors: when `0 < μ < L`,
`0 < m ≤ M`, and `0 < ξ < ω`, we have
`0 < fineContractionFactor m μ M L < coarseContractionFactor ξ m μ ω M L < 1`. -/
theorem fineContractionFactor_lt_coarseContractionFactor {ξ m μ ω M L : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) (hm : 0 < m) (hmM : m ≤ M) (hξ : 0 < ξ) (hξω : ξ < ω) :
    0 < fineContractionFactor m μ M L ∧
      fineContractionFactor m μ M L < coarseContractionFactor ξ m μ ω M L ∧
      coarseContractionFactor ξ m μ ω M L < 1 := by
  have hc := fineContractionFactor_mem_Ioo hμ hμL hm hmM
  have hchat := coarseContractionFactor_mem_Ioo hμ hμL hm hmM hξ hξω
  refine ⟨hc.1, ?_, hchat.2⟩
  rw [fineContractionFactor_def, coarseContractionFactor_def, sub_lt_sub_iff_left]
  have hL : 0 < L := hμ.trans hμL
  have hM : 0 < M := hm.trans_le hmM
  have hω : 0 < ω := hξ.trans hξω
  have hξ4 : ξ ^ 4 < ω ^ 4 := by gcongr
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  calc ξ ^ 4 * m * μ * (M * L)
      < ω ^ 4 * m * μ * (M * L) := by gcongr
    _ = m * μ * (ω ^ 4 * M * L) := by ring

/-- Sharp iteration-complexity comparison: for `0 < ε < f0 - fStar`, `0 < μ < L`, `0 < m ≤ M`,
and `0 < ξ < ω`, the fine-step bound `K` is strictly smaller than the coarse-step bound `K_hat`. -/
theorem fineIterationBound_lt_coarseIterationBound {f0 fStar ε ξ m μ ω M L : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) (hm : 0 < m) (hmM : m ≤ M) (hξ : 0 < ξ) (hξω : ξ < ω)
    (hε : 0 < ε) (hε_lt : ε < f0 - fStar) :
    fineIterationBound f0 fStar ε (fineContractionFactor m μ M L) <
      coarseIterationBound f0 fStar ε (coarseContractionFactor ξ m μ ω M L) := by
  obtain ⟨hc_pos, hc_lt, hchat_lt⟩ :=
    fineContractionFactor_lt_coarseContractionFactor hμ hμL hm hmM hξ hξω
  rw [fineIterationBound_def, coarseIterationBound_def]
  have hlog_num_pos : 0 < Real.log ((f0 - fStar) / ε) :=
    Real.log_pos ((one_lt_div hε).mpr hε_lt)
  have hinv_lt : 1 / coarseContractionFactor ξ m μ ω M L < 1 / fineContractionFactor m μ M L :=
    one_div_lt_one_div_of_lt hc_pos hc_lt
  have hinv_chat_gt : 1 < 1 / coarseContractionFactor ξ m μ ω M L :=
    (one_lt_div (hc_pos.trans hc_lt)).mpr hchat_lt
  exact div_lt_div_of_pos_left hlog_num_pos (Real.log_pos hinv_chat_gt)
    (Real.log_lt_log (zero_lt_one.trans hinv_chat_gt) hinv_lt)

/-- Effective coarse-direction criterion: `ξ * ‖g‖ < ‖R g‖` and `e < ‖R g‖`. -/
def IsEffectiveCoarseDir {n n_l : ℕ} (R : Matrix (Fin n_l) (Fin n) ℝ) (ξ e : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) : Prop :=
  ξ * ‖g‖ < ‖euclidCLM R g‖ ∧ e < ‖euclidCLM R g‖

/-- Definitional equivalence for `IsEffectiveCoarseDir`. -/
theorem isEffectiveCoarseDir_def {n n_l : ℕ} (R : Matrix (Fin n_l) (Fin n) ℝ) (ξ e : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) :
    IsEffectiveCoarseDir R ξ e g ↔ ξ * ‖g‖ < ‖euclidCLM R g‖ ∧ e < ‖euclidCLM R g‖ := Iff.rfl

/-- Unfolding lemma for `IsEffectiveCoarseDir`. -/
@[simp, grind =]
theorem isEffectiveCoarseDir_iff {n n_l : ℕ} (R : Matrix (Fin n_l) (Fin n) ℝ) (ξ e : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) :
    IsEffectiveCoarseDir R ξ e g ↔ ξ * ‖g‖ < ‖euclidCLM R g‖ ∧ e < ‖euclidCLM R g‖ := Iff.rfl

/-- Adaptive coarse/fine Simba step: takes the coarse step when `IsEffectiveCoarseDir R ξ e (∇f x)`
holds, and the fine step otherwise. -/
def simbaAdaptiveStep {n n_l r_c r_f : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ)
    (hr_c : r_c + 1 ≤ n_l) (hr_f : r_f + 1 ≤ n) (ξ e m L M ω : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let _ := Classical.propDecidable
  if IsEffectiveCoarseDir R ξ e (gradient f x) then
    simbaCoarseStep f R P hr_c ξ m L M ω x
  else
    simbaFineStep f hr_f m L M x

/-- Definitional formula for `simbaAdaptiveStep`. -/
theorem simbaAdaptiveStep_def {n n_l r_c r_f : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ)
    (hr_c : r_c + 1 ≤ n_l) (hr_f : r_f + 1 ≤ n) (ξ e m L M ω : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    let _ := Classical.propDecidable
    simbaAdaptiveStep f R P hr_c hr_f ξ e m L M ω x =
      if IsEffectiveCoarseDir R ξ e (gradient f x) then
        simbaCoarseStep f R P hr_c ξ m L M ω x
      else
        simbaFineStep f hr_f m L M x :=
  rfl

/-- Adaptive coarse/fine Simba iterate sequence with time-varying transfer operators
`(R k, P k)`. -/
def simbaAdaptiveIter {n n_l r_c r_f : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : ℕ → Matrix (Fin n_l) (Fin n) ℝ) (P : ℕ → Matrix (Fin n) (Fin n_l) ℝ)
    (hr_c : r_c + 1 ≤ n_l) (hr_f : r_f + 1 ≤ n) (ξ e m L M ω : ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x0
  | k + 1 =>
    simbaAdaptiveStep f (R k) (P k) hr_c hr_f ξ e m L M ω
      (simbaAdaptiveIter f R P hr_c hr_f ξ e m L M ω x0 k)

/-- Definitional equation of `simbaAdaptiveIter` at index `0`. -/
@[simp, grind =]
theorem simbaAdaptiveIter_zero {n n_l r_c r_f : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : ℕ → Matrix (Fin n_l) (Fin n) ℝ) (P : ℕ → Matrix (Fin n) (Fin n_l) ℝ)
    (hr_c : r_c + 1 ≤ n_l) (hr_f : r_f + 1 ≤ n) (ξ e m L M ω : ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) :
    simbaAdaptiveIter f R P hr_c hr_f ξ e m L M ω x0 0 = x0 := rfl

/-- Definitional step equation of `simbaAdaptiveIter` at `k + 1`. -/
@[simp, grind =]
theorem simbaAdaptiveIter_succ {n n_l r_c r_f : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : ℕ → Matrix (Fin n_l) (Fin n) ℝ) (P : ℕ → Matrix (Fin n) (Fin n_l) ℝ)
    (hr_c : r_c + 1 ≤ n_l) (hr_f : r_f + 1 ≤ n) (ξ e m L M ω : ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    simbaAdaptiveIter f R P hr_c hr_f ξ e m L M ω x0 (k + 1) =
      simbaAdaptiveStep f (R k) (P k) hr_c hr_f ξ e m L M ω
        (simbaAdaptiveIter f R P hr_c hr_f ξ e m L M ω x0 k) := rfl

private theorem mul_subopt_le_of_max {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) {x0 : EuclideanSpace ℝ (Fin n)} {M ω : ℝ}
    (hM_init : 2 * L * max 1 (ω ^ 2) * (f x0 - f (minimizer hf)) ≤ M) :
    2 * L * (f x0 - f (minimizer hf)) ≤ M ∧
      2 * L * ω ^ 2 * (f x0 - f (minimizer hf)) ≤ M := by
  have hsub0 : 0 ≤ f x0 - f (minimizer hf) := suboptimality_nonneg hf x0
  have hL0 : 0 ≤ L := hf.lipschitz_pos.le
  have h1 :
      2 * L * (f x0 - f (minimizer hf)) ≤
        2 * L * max 1 (ω ^ 2) * (f x0 - f (minimizer hf)) := by
    calc 2 * L * (f x0 - f (minimizer hf))
        = 2 * L * 1 * (f x0 - f (minimizer hf)) := by ring
      _ ≤ 2 * L * max 1 (ω ^ 2) * (f x0 - f (minimizer hf)) := by
          gcongr; exact le_max_left 1 (ω ^ 2)
  have h2 :
      2 * L * ω ^ 2 * (f x0 - f (minimizer hf)) ≤
        2 * L * max 1 (ω ^ 2) * (f x0 - f (minimizer hf)) := by
    gcongr; exact le_max_right 1 (ω ^ 2)
  exact ⟨h1.trans hM_init, h2.trans hM_init⟩

/-- Unconditional global linear convergence of `simbaAdaptiveIter`: without any coarse-capture
assumption, every step contracts suboptimality by at least `coarseContractionFactor ξ m μ ω M L`,
and any fine step contracts by the strictly faster rate `fineContractionFactor m μ M L`. -/
theorem adaptive_steps_linear_convergence {n n_l r_c r_f : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    {R : ℕ → Matrix (Fin n_l) (Fin n) ℝ} {P : ℕ → Matrix (Fin n) (Fin n_l) ℝ}
    (hr_c : r_c + 1 ≤ n_l) (hr_f : r_f + 1 ≤ n) {ξ e m M ω : ℝ}
    (hTrans : ∀ k : ℕ, IsTransferPair (R k) (P k))
    (hω_pos : 0 < ω) (hRP : ∀ k : ℕ, opNormBound (R k) (P k) ≤ ω)
    (hξ : 0 < ξ) (hξω : ξ < ω) (hm : 0 < m) (hmM : m ≤ M)
    (x0 : EuclideanSpace ℝ (Fin n))
    (hM_init : 2 * L * max 1 (ω ^ 2) * (f x0 - f (minimizer hf)) ≤ M) (k : ℕ) :
    let x := simbaAdaptiveIter f R P hr_c hr_f ξ e m L M ω x0
    f (x (k + 1)) - f (minimizer hf) ≤
      coarseContractionFactor ξ m μ ω M L * (f (x k) - f (minimizer hf)) ∧
    f (x k) - f (minimizer hf) ≤
      (coarseContractionFactor ξ m μ ω M L) ^ k * (f x0 - f (minimizer hf)) := by
  classical
  dsimp only
  set x := simbaAdaptiveIter f R P hr_c hr_f ξ e m L M ω x0
  set c_hat := coarseContractionFactor ξ m μ ω M L
  obtain ⟨_, hc_lt, _⟩ := fineContractionFactor_lt_coarseContractionFactor
    hf.mu_pos hf.mu_lt_lipschitz hm hmM hξ hξω
  have hchat_mem := coarseContractionFactor_mem_Ioo hf.mu_pos hf.mu_lt_lipschitz hm hmM hξ hξω
  obtain ⟨hM_fine, hM_coarse⟩ := mul_subopt_le_of_max hf hM_init
  have hstep : ∀ j : ℕ, f (x j) ≤ f x0 →
      f (x (j + 1)) - f (minimizer hf) ≤ c_hat * (f (x j) - f (minimizer hf)) := fun j hfxj ↦ by
    change f (simbaAdaptiveStep f (R j) (P j) hr_c hr_f ξ e m L M ω (x j)) - f (minimizer hf) ≤ _
    rw [simbaAdaptiveStep_def]
    split_ifs with heff
    · have hRj := norm_restrict_grad_sq_le_of_sublevel hf (hRP j) hfxj hM_coarse
      exact simbaCoarseStep_sub_minimizer_le hf (hTrans j).1 hr_c hξ.le hm hmM hω_pos (hRP j) hRj
        heff.1.le
    · have hgradj : ‖gradient f (x j)‖ ^ 2 ≤ M := (hf.norm_grad_sq_le_of_le hfxj).trans hM_fine
      exact (simbaFineStep_sub_minimizer_le hf hr_f hm hmM hgradj).trans
        (mul_le_mul_of_nonneg_right hc_lt.le (suboptimality_nonneg hf (x j)))
  have hmain : ∀ j : ℕ, f (x j) - f (minimizer hf) ≤ c_hat ^ j * (f x0 - f (minimizer hf)) := by
    intro j
    induction j with
    | zero => simp [x]
    | succ j ih =>
      have hfxj := geometric_sublevel_le hf hchat_mem ih
      calc f (x (j + 1)) - f (minimizer hf)
          ≤ c_hat * (f (x j) - f (minimizer hf)) := hstep j hfxj
        _ ≤ c_hat * (c_hat ^ j * (f x0 - f (minimizer hf))) :=
            mul_le_mul_of_nonneg_left ih hchat_mem.1.le
        _ = c_hat ^ (j + 1) * (f x0 - f (minimizer hf)) := by rw [pow_succ']; ring
  exact ⟨hstep k (geometric_sublevel_le hf hchat_mem (hmain k)), hmain k⟩

/-- Eventual fine-step transition of `simbaAdaptiveIter`: for any `e > 0`, once
`c_hat ^ k * (f x0 - f (minimizer hf)) ≤ e ^ 2 / (2 * L * ω ^ 2)`, the coarse-effectiveness test
fails (`¬ IsEffectiveCoarseDir (R k) ξ e (gradient f (x k))`) and the iterate takes a fine step
with contraction rate `fineContractionFactor m μ M L`. -/
theorem adaptive_steps_eventually_fine {n n_l r_c r_f : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    {R : ℕ → Matrix (Fin n_l) (Fin n) ℝ} {P : ℕ → Matrix (Fin n) (Fin n_l) ℝ}
    (hr_c : r_c + 1 ≤ n_l) (hr_f : r_f + 1 ≤ n) {ξ e m M ω : ℝ}
    (hTrans : ∀ k : ℕ, IsTransferPair (R k) (P k))
    (hω_pos : 0 < ω) (hRP : ∀ k : ℕ, opNormBound (R k) (P k) ≤ ω)
    (hξ : 0 < ξ) (hξω : ξ < ω) (he : 0 < e) (hm : 0 < m) (hmM : m ≤ M)
    (x0 : EuclideanSpace ℝ (Fin n))
    (hM_init : 2 * L * max 1 (ω ^ 2) * (f x0 - f (minimizer hf)) ≤ M) (k : ℕ)
    (hk_small : (coarseContractionFactor ξ m μ ω M L) ^ k * (f x0 - f (minimizer hf)) ≤
      e ^ 2 / (2 * L * ω ^ 2)) :
    let x := simbaAdaptiveIter f R P hr_c hr_f ξ e m L M ω x0
    ¬ IsEffectiveCoarseDir (R k) ξ e (gradient f (x k)) ∧
      x (k + 1) = simbaFineStep f hr_f m L M (x k) ∧
      f (x (k + 1)) - f (minimizer hf) ≤
        fineContractionFactor m μ M L * (f (x k) - f (minimizer hf)) := by
  classical
  dsimp only
  set x := simbaAdaptiveIter f R P hr_c hr_f ξ e m L M ω x0
  have hadapt := adaptive_steps_linear_convergence hf hr_c hr_f (e := e) hTrans hω_pos hRP hξ hξω
    hm hmM x0 hM_init k
  have hsub_le : f (x k) - f (minimizer hf) ≤ e ^ 2 / (2 * L * ω ^ 2) :=
    hadapt.2.trans hk_small
  have hR_le : l2OpNorm (R k) ≤ ω := (l2OpNorm_left_le_opNormBound (R k) (P k)).trans (hRP k)
  have hL : 0 < L := hf.lipschitz_pos
  have hRk_sq : ‖euclidCLM (R k) (gradient f (x k))‖ ^ 2 ≤ e ^ 2 := by
    have hn : ‖euclidCLM (R k) (gradient f (x k))‖ ≤ ω * ‖gradient f (x k)‖ :=
      (norm_euclidCLM_le (R k) _).trans (mul_le_mul_of_nonneg_right hR_le (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [mul_pow] at hsq
    calc ‖euclidCLM (R k) (gradient f (x k))‖ ^ 2
        ≤ ω ^ 2 * ‖gradient f (x k)‖ ^ 2 := hsq
      _ ≤ ω ^ 2 * (2 * L * (f (x k) - f (minimizer hf))) :=
          mul_le_mul_of_nonneg_left (hf.norm_grad_sq_le_two_mul_lipschitz_sub_minimizer _)
            (sq_nonneg ω)
      _ ≤ ω ^ 2 * (2 * L * (e ^ 2 / (2 * L * ω ^ 2))) := by gcongr
      _ = e ^ 2 := by field_simp [hL.ne', hω_pos.ne']
  have hnot : ¬ IsEffectiveCoarseDir (R k) ξ e (gradient f (x k)) := by
    intro heff
    have hgt : e ^ 2 < ‖euclidCLM (R k) (gradient f (x k))‖ ^ 2 :=
      pow_lt_pow_left₀ heff.2 he.le two_ne_zero
    linarith
  have hnext : x (k + 1) = simbaFineStep f hr_f m L M (x k) := by
    change simbaAdaptiveStep f (R k) (P k) hr_c hr_f ξ e m L M ω (x k) = _
    rw [simbaAdaptiveStep_def]
    split_ifs
    rfl
  have hchat_mem := coarseContractionFactor_mem_Ioo hf.mu_pos hf.mu_lt_lipschitz hm hmM hξ hξω
  have hfxk := geometric_sublevel_le hf hchat_mem hadapt.2
  have hgradk : ‖gradient f (x k)‖ ^ 2 ≤ M :=
    (hf.norm_grad_sq_le_of_le hfxk).trans (mul_subopt_le_of_max hf hM_init).1
  refine ⟨hnot, hnext, ?_⟩
  rw [hnext]
  exact simbaFineStep_sub_minimizer_le hf hr_f hm hmM hgradk

end FineAndAdaptiveSteps

end

end Papers.arxiv_2309_05309
