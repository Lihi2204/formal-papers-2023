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

public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Problem Statement and Mean–Covariance Decoupling (`arXiv:2303.17675v1`, Sections II–III)

Formalization of Sections II and III of Joshua Pilipovsky and Panagiotis Tsiotras,
*Data-Driven Covariance Steering Control Design* (`arXiv:2303.17675v1`), establishing the
discrete-time finite-horizon covariance steering problem under affine state-feedback policies and
its exact separation into decoupled mean-steering and covariance-steering subproblems.

## Main declarations

- `Papers.arxiv_2303_17675.LtiSystem`: discrete-time linear time-invariant system matrices
  $(A, B)$.
- `Papers.arxiv_2303_17675.CovarianceSteeringSpec`: finite-horizon covariance steering problem
  data $(N, \mu_i, \Sigma_i, \mu_f, \Sigma_f, Q_k, R_k)$ with $\Sigma_i, \Sigma_f, R_k \succ 0$ and
  $Q_k \succeq 0$.
- `Papers.arxiv_2303_17675.AffineFeedbackPolicy`: time-varying affine feedback policy
  $u_k = K_k (x_k - \mu_k) + v_k$.
- `Papers.arxiv_2303_17675.meanTrajectory` and `Papers.arxiv_2303_17675.covTrajectory`:
  decoupled mean and covariance trajectories and positive-semidefiniteness propagation
  `Papers.arxiv_2303_17675.covTrajectory_posSemidef`.
- `Papers.arxiv_2303_17675.closedLoopStateProcess`,
  `Papers.arxiv_2303_17675.closedLoopControlProcess`,
  `Papers.arxiv_2303_17675.hasLaw_closedLoopStateProcess`, and
  `Papers.arxiv_2303_17675.hasLaw_closedLoopControlProcess`: closed-loop stochastic state and
  control processes and exact propagation of multivariate Gaussian laws.
- `Papers.arxiv_2303_17675.meanCost`, `Papers.arxiv_2303_17675.covCost`,
  `Papers.arxiv_2303_17675.policyExpectationCost`, and
  `Papers.arxiv_2303_17675.policyExpectationCost_eq_meanCost_add_covCost`: exact quadratic cost
  decoupling $J = J_\mu + J_\Sigma$.
- `Papers.arxiv_2303_17675.Problem1Feasible`, `Papers.arxiv_2303_17675.Problem2aFeasible`,
  `Papers.arxiv_2303_17675.Problem2bFeasible`, `Papers.arxiv_2303_17675.IsProblem1Optimal`,
  `Papers.arxiv_2303_17675.IsProblem2aOptimal`, `Papers.arxiv_2303_17675.IsProblem2bOptimal`,
  `Papers.arxiv_2303_17675.problem1Feasible_iff_problem2`,
  `Papers.arxiv_2303_17675.problem1_optimal_iff_problem2_optimal`, and optimal-value decoupling
  `Papers.arxiv_2303_17675.problem1OptVal_eq_problem2aOptVal_add_problem2bOptVal`.
- `Papers.arxiv_2303_17675.exists_problem1Feasible_and_optimal_mean_fin_two` and
  `Papers.arxiv_2303_17675.exists_problem1Optimal_fin_two`: non-vacuity and joint optimality
  witnesses on a non-degenerate two-dimensional system.

## Source correspondence

Formalized from `DataDrivenLouisville.tex` (`arXiv:2303.17675v1`,
compiled Sections II–III, omitting the `\begin{comment}` block at lines 128–130):
- Section II, eq. (1)–(4) and : `LtiSystem`,
  `CovarianceSteeringSpec`, `policyExpectationCost`, `Problem1Feasible`, `IsProblem1Optimal`.
- Section III, eq. (5)–(8b) and ,
  : `AffineFeedbackPolicy`, `meanTrajectory`, `covTrajectory`,
  `closedLoopStateProcess`, `closedLoopControlProcess`, `hasLaw_closedLoopStateProcess`,
  `hasLaw_closedLoopControlProcess`, `meanCost`, `covCost`,
  `policyExpectationCost_eq_meanCost_add_covCost`, `Problem2aFeasible`, `Problem2bFeasible`,
  `IsProblem2aOptimal`, `IsProblem2bOptimal`, `problem1Feasible_iff_problem2`,
  `problem1_optimal_iff_problem2_optimal`, `problem1OptVal_eq_problem2aOptVal_add_problem2bOptVal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_17675

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

/-! ### Section 1: System Model, Problem Specification, and Affine Control Policy -/

section ModelsAndSpecifications

/-- Discrete-time linear time-invariant control system $x_{k+1} = A x_k + B u_k$ with state
dimension indexed by `n` and input dimension indexed by `m`. -/
@[ext]
structure LtiSystem (n m : Type*) where
  /-- State transition matrix $A \in \mathbb{R}^{n \times n}$. -/
  A : Matrix n n ℝ
  /-- Input matrix $B \in \mathbb{R}^{n \times m}$. -/
  B : Matrix n m ℝ

/-- Eta rule for `LtiSystem`. -/
@[simp] lemma LtiSystem.eta {n m : Type*} (sys : LtiSystem n m) :
    LtiSystem.mk sys.A sys.B = sys := rfl

/-- Finite-horizon covariance steering problem specification: horizon $N$, initial Gaussian
parameters $(\mu_i, \Sigma_i)$ with $\Sigma_i \succ 0$, terminal Gaussian parameters
$(\mu_f, \Sigma_f)$ with $\Sigma_f \succ 0$, and running quadratic cost weights
$Q_k \succeq 0$ and $R_k \succ 0$. -/
@[ext]
structure CovarianceSteeringSpec (n m : Type*) [Fintype n] [Fintype m] where
  /-- Steering horizon $N \in \mathbb{N}$. -/
  horizon : ℕ
  /-- Initial state mean $\mu_i \in \mathbb{R}^n$. -/
  initMean : EuclideanSpace ℝ n
  /-- Initial state covariance $\Sigma_i \in \mathbb{R}^{n \times n}$. -/
  initCov : Matrix n n ℝ
  /-- Positive definiteness $\Sigma_i \succ 0$ of the initial covariance. -/
  initCov_posDef : initCov.PosDef
  /-- Desired terminal state mean $\mu_f \in \mathbb{R}^n$. -/
  termMean : EuclideanSpace ℝ n
  /-- Desired terminal state covariance $\Sigma_f \in \mathbb{R}^{n \times n}$. -/
  termCov : Matrix n n ℝ
  /-- Positive definiteness $\Sigma_f \succ 0$ of the terminal covariance. -/
  termCov_posDef : termCov.PosDef
  /-- Running state weight matrices $Q_k \in \mathbb{R}^{n \times n}$. -/
  stateWeight : ℕ → Matrix n n ℝ
  /-- Positive semidefiniteness $Q_k \succeq 0$ for all $k$. -/
  stateWeight_posSemidef : ∀ k, (stateWeight k).PosSemidef
  /-- Running control weight matrices $R_k \in \mathbb{R}^{m \times m}$. -/
  ctrlWeight : ℕ → Matrix m m ℝ
  /-- Positive definiteness $R_k \succ 0$ for all $k$. -/
  ctrlWeight_posDef : ∀ k, (ctrlWeight k).PosDef

/-- Positive semidefiniteness of the initial covariance $\Sigma_i \succeq 0$. -/
lemma CovarianceSteeringSpec.initCov_posSemidef {n m : Type*} [Fintype n] [Fintype m]
    (spec : CovarianceSteeringSpec n m) : spec.initCov.PosSemidef := spec.initCov_posDef.posSemidef
/-- Positive semidefiniteness of the terminal covariance $\Sigma_f \succeq 0$. -/
lemma CovarianceSteeringSpec.termCov_posSemidef {n m : Type*} [Fintype n] [Fintype m]
    (spec : CovarianceSteeringSpec n m) : spec.termCov.PosSemidef := spec.termCov_posDef.posSemidef
/-- Positive semidefiniteness of every running control weight $R_k \succeq 0$. -/
lemma CovarianceSteeringSpec.ctrlWeight_posSemidef {n m : Type*} [Fintype n] [Fintype m]
    (spec : CovarianceSteeringSpec n m) (k : ℕ) : (spec.ctrlWeight k).PosSemidef :=
  (spec.ctrlWeight_posDef k).posSemidef

/-- Time-varying affine state-feedback policy $u_k = K_k (x_k - \mu_k) + v_k$ parameterized by
feedback gains $K_k \in \mathbb{R}^{m \times n}$ and feedforward inputs $v_k \in \mathbb{R}^m$. -/
@[ext]
structure AffineFeedbackPolicy (n m : Type*) where
  /-- Time-varying feedback gain sequence $K_k \in \mathbb{R}^{m \times n}$. -/
  gain : ℕ → Matrix m n ℝ
  /-- Time-varying feedforward control sequence $v_k \in \mathbb{R}^m$. -/
  feedforward : ℕ → EuclideanSpace ℝ m

/-- Eta rule for `AffineFeedbackPolicy`. -/
@[simp] lemma AffineFeedbackPolicy.eta {n m : Type*} (π : AffineFeedbackPolicy n m) :
    AffineFeedbackPolicy.mk π.gain π.feedforward = π := rfl

end ModelsAndSpecifications

/-! ### Section 2: Decoupled Mean and Covariance Trajectories -/

section DecoupledTrajectories

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Nominal mean trajectory $\mu_k$ generated by $\mu_0$ and feedforward sequence $\{v_k\}$ under
$\mu_{k+1} = A \mu_k + B v_k$. -/
noncomputable def meanTrajectory [DecidableEq n] [DecidableEq m]
    (sys : LtiSystem n m) (μ₀ : EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) :
    ℕ → EuclideanSpace ℝ n :=
  Nat.rec μ₀ fun k μk => sys.A.toEuclideanLin μk + sys.B.toEuclideanLin (v k)
/-- Definitional formula for `meanTrajectory`. -/
lemma meanTrajectory_def [DecidableEq n] [DecidableEq m]
    (sys : LtiSystem n m) (μ₀ : EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) :
    meanTrajectory sys μ₀ v =
      Nat.rec μ₀ fun k μk => sys.A.toEuclideanLin μk + sys.B.toEuclideanLin (v k) := rfl
/-- Initial value of `meanTrajectory` at $k = 0$. -/
@[simp, grind =] lemma meanTrajectory_zero [DecidableEq n] [DecidableEq m]
    (sys : LtiSystem n m) (μ₀ : EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) :
    meanTrajectory sys μ₀ v 0 = μ₀ := rfl
/-- One-step recursion for `meanTrajectory` at $k + 1$. -/
@[simp, grind =] lemma meanTrajectory_succ [DecidableEq n] [DecidableEq m]
    (sys : LtiSystem n m) (μ₀ : EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) (k : ℕ) :
    meanTrajectory sys μ₀ v (k + 1) =
      sys.A.toEuclideanLin (meanTrajectory sys μ₀ v k) + sys.B.toEuclideanLin (v k) := rfl

/-- Closed-loop covariance trajectory $\Sigma_k$ generated by $\Sigma_0$ and feedback gains
$\{K_k\}$ under $\Sigma_{k+1} = (A + B K_k) \Sigma_k (A + B K_k)^\top$. -/
def covTrajectory (sys : LtiSystem n m) (Sigma₀ : Matrix n n ℝ) (K : ℕ → Matrix m n ℝ) :
    ℕ → Matrix n n ℝ :=
  Nat.rec Sigma₀ fun k Sigmak =>
    (sys.A + sys.B * K k) * Sigmak * (sys.A + sys.B * K k)ᵀ
/-- Definitional formula for `covTrajectory`. -/
lemma covTrajectory_def (sys : LtiSystem n m) (Sigma₀ : Matrix n n ℝ) (K : ℕ → Matrix m n ℝ) :
    covTrajectory sys Sigma₀ K =
      Nat.rec Sigma₀ fun k Sigmak =>
        (sys.A + sys.B * K k) * Sigmak * (sys.A + sys.B * K k)ᵀ := rfl
/-- Initial value of `covTrajectory` at $k = 0$. -/
@[simp, grind =] lemma covTrajectory_zero (sys : LtiSystem n m) (Sigma₀ : Matrix n n ℝ)
    (K : ℕ → Matrix m n ℝ) : covTrajectory sys Sigma₀ K 0 = Sigma₀ := rfl
/-- One-step recursion for `covTrajectory` at $k + 1$. -/
@[simp, grind =] lemma covTrajectory_succ (sys : LtiSystem n m) (Sigma₀ : Matrix n n ℝ)
    (K : ℕ → Matrix m n ℝ) (k : ℕ) :
    covTrajectory sys Sigma₀ K (k + 1) =
      (sys.A + sys.B * K k) * covTrajectory sys Sigma₀ K k * (sys.A + sys.B * K k)ᵀ := rfl

/-- Positive semidefiniteness of `covTrajectory` at all times whenever $\Sigma_0 \succeq 0$. -/
theorem covTrajectory_posSemidef (sys : LtiSystem n m) {Sigma₀ : Matrix n n ℝ}
    (hSigma₀ : Sigma₀.PosSemidef) (K : ℕ → Matrix m n ℝ) (k : ℕ) :
    (covTrajectory sys Sigma₀ K k).PosSemidef := by
  induction k with
  | zero => simpa only [covTrajectory_zero] using hSigma₀
  | succ k ih =>
    rw [covTrajectory_succ]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      ih.mul_mul_conjTranspose_same (sys.A + sys.B * K k)

end DecoupledTrajectories

/-! ### Section 3: Closed-Loop Stochastic Processes and Gaussian Law Propagation -/

section ClosedLoopProcesses

private lemma toEuclideanLin_mul {p q r : Type*} [Fintype q] [Fintype r]
    [DecidableEq q] [DecidableEq r]
    (M : Matrix p q ℝ) (N : Matrix q r ℝ) (x : EuclideanSpace ℝ r) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma control_affine_eq {n m : Type*} [Fintype n] [DecidableEq n]
    (Kk : Matrix m n ℝ) (μk : EuclideanSpace ℝ n)
    (vk : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    Kk.toEuclideanLin (x - μk) + vk =
      Kk.toEuclideanLin x + (vk - Kk.toEuclideanLin μk) := by
  rw [map_sub]
  abel

private lemma state_step_affine_eq {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (sys : LtiSystem n m) (Kk : Matrix m n ℝ)
    (μk : EuclideanSpace ℝ n) (vk : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    sys.A.toEuclideanLin x + sys.B.toEuclideanLin (Kk.toEuclideanLin (x - μk) + vk) =
      (sys.A + sys.B * Kk).toEuclideanLin x +
        ((sys.A.toEuclideanLin μk + sys.B.toEuclideanLin vk) -
          (sys.A + sys.B * Kk).toEuclideanLin μk) := by
  simp only [map_add, map_sub, LinearMap.add_apply]
  rw [toEuclideanLin_mul, toEuclideanLin_mul]
  abel

private lemma measurable_euclideanLin_add {p q : Type*} [Finite p] [Fintype q]
    [DecidableEq q] (L : Matrix p q ℝ) (c : EuclideanSpace ℝ p) :
    Measurable fun x : EuclideanSpace ℝ q => L.toEuclideanLin x + c := by
  have := Fintype.ofFinite p
  exact (measurable_add_const c).comp L.toEuclideanLin.toContinuousLinearMap.measurable

variable {n m Ω : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Closed-loop random state trajectory $x_k(\omega)$ driven by initial state $x_0$ and affine
feedback policy $\pi = (\{K_k\}, \{v_k\})$ with nominal mean reference $\mu_k$. -/
noncomputable def closedLoopStateProcess (sys : LtiSystem n m) (μ₀ : EuclideanSpace ℝ n)
    (π : AffineFeedbackPolicy n m) (x₀ : Ω → EuclideanSpace ℝ n) :
    ℕ → Ω → EuclideanSpace ℝ n :=
  Nat.rec x₀ fun k xk ω =>
    let μk := meanTrajectory sys μ₀ π.feedforward k
    let uk := (π.gain k).toEuclideanLin (xk ω - μk) + π.feedforward k
    sys.A.toEuclideanLin (xk ω) + sys.B.toEuclideanLin uk
/-- Definitional formula for `closedLoopStateProcess`. -/
lemma closedLoopStateProcess_def (sys : LtiSystem n m) (μ₀ : EuclideanSpace ℝ n)
    (π : AffineFeedbackPolicy n m) (x₀ : Ω → EuclideanSpace ℝ n) :
    closedLoopStateProcess sys μ₀ π x₀ =
      Nat.rec x₀ fun k xk ω =>
        let μk := meanTrajectory sys μ₀ π.feedforward k
        let uk := (π.gain k).toEuclideanLin (xk ω - μk) + π.feedforward k
        sys.A.toEuclideanLin (xk ω) + sys.B.toEuclideanLin uk := rfl

/-- Closed-loop random control process $u_k(\omega) = K_k (x_k(\omega) - \mu_k) + v_k$. -/
noncomputable def closedLoopControlProcess (sys : LtiSystem n m) (μ₀ : EuclideanSpace ℝ n)
    (π : AffineFeedbackPolicy n m) (x₀ : Ω → EuclideanSpace ℝ n) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ m :=
  (π.gain k).toEuclideanLin
      (closedLoopStateProcess sys μ₀ π x₀ k ω - meanTrajectory sys μ₀ π.feedforward k) +
    π.feedforward k
/-- Definitional formula for `closedLoopControlProcess`. -/
lemma closedLoopControlProcess_def (sys : LtiSystem n m) (μ₀ : EuclideanSpace ℝ n)
    (π : AffineFeedbackPolicy n m) (x₀ : Ω → EuclideanSpace ℝ n) :
    closedLoopControlProcess sys μ₀ π x₀ = fun k ω =>
      (π.gain k).toEuclideanLin
          (closedLoopStateProcess sys μ₀ π x₀ k ω - meanTrajectory sys μ₀ π.feedforward k) +
        π.feedforward k := rfl
/-- Pointwise evaluation of `closedLoopControlProcess`. -/
@[simp, grind =] lemma closedLoopControlProcess_apply (sys : LtiSystem n m)
    (μ₀ : EuclideanSpace ℝ n) (π : AffineFeedbackPolicy n m)
    (x₀ : Ω → EuclideanSpace ℝ n) (k : ℕ) (ω : Ω) :
    closedLoopControlProcess sys μ₀ π x₀ k ω =
      (π.gain k).toEuclideanLin
          (closedLoopStateProcess sys μ₀ π x₀ k ω - meanTrajectory sys μ₀ π.feedforward k) +
        π.feedforward k := rfl
/-- Initial state process equality at $k = 0$. -/
@[simp, grind =] lemma closedLoopStateProcess_zero (sys : LtiSystem n m)
    (μ₀ : EuclideanSpace ℝ n) (π : AffineFeedbackPolicy n m) (x₀ : Ω → EuclideanSpace ℝ n) :
    closedLoopStateProcess sys μ₀ π x₀ 0 = x₀ := rfl
/-- Pointwise initial state evaluation at $k = 0$. -/
@[simp, grind =] lemma closedLoopStateProcess_zero_apply (sys : LtiSystem n m)
    (μ₀ : EuclideanSpace ℝ n) (π : AffineFeedbackPolicy n m)
    (x₀ : Ω → EuclideanSpace ℝ n) (ω : Ω) :
    closedLoopStateProcess sys μ₀ π x₀ 0 ω = x₀ ω := rfl
/-- Closed-loop state transition equation $x_{k+1}(\omega) = A x_k(\omega) + B u_k(\omega)$. -/
@[simp, grind =] lemma closedLoopStateProcess_succ (sys : LtiSystem n m)
    (μ₀ : EuclideanSpace ℝ n) (π : AffineFeedbackPolicy n m)
    (x₀ : Ω → EuclideanSpace ℝ n) (k : ℕ) (ω : Ω) :
    closedLoopStateProcess sys μ₀ π x₀ (k + 1) ω =
      sys.A.toEuclideanLin (closedLoopStateProcess sys μ₀ π x₀ k ω) +
        sys.B.toEuclideanLin (closedLoopControlProcess sys μ₀ π x₀ k ω) := rfl

/-- Gaussian law propagation along the closed-loop state trajectory: if
$x_0 \sim \mathcal{N}(\mu_0, \Sigma_0)$ with $\Sigma_0 \succeq 0$, then at every step $k$ the
closed-loop state has law $\mathcal{N}(\mu_k, \Sigma_k)$. -/
theorem hasLaw_closedLoopStateProcess [MeasurableSpace Ω] {P : Measure Ω}
    (sys : LtiSystem n m) (μ₀ : EuclideanSpace ℝ n) {Sigma₀ : Matrix n n ℝ}
    (hSigma₀ : Sigma₀.PosSemidef) (π : AffineFeedbackPolicy n m) {x₀ : Ω → EuclideanSpace ℝ n}
    (hx₀ : HasLaw x₀ (multivariateGaussian μ₀ Sigma₀) P) (k : ℕ) :
    HasLaw (closedLoopStateProcess sys μ₀ π x₀ k)
      (multivariateGaussian (meanTrajectory sys μ₀ π.feedforward k)
        (covTrajectory sys Sigma₀ π.gain k)) P := by
  induction k with
  | zero => simpa only [closedLoopStateProcess_zero, meanTrajectory_zero, covTrajectory_zero]
      using hx₀
  | succ k ih =>
    set μk := meanTrajectory sys μ₀ π.feedforward k
    set Sigmak := covTrajectory sys Sigma₀ π.gain k
    set L := sys.A + sys.B * π.gain k
    set c := (sys.A.toEuclideanLin μk + sys.B.toEuclideanLin (π.feedforward k)) -
      L.toEuclideanLin μk
    set f : EuclideanSpace ℝ n → EuclideanSpace ℝ n := fun x => L.toEuclideanLin x + c
    have hSigmak : Sigmak.PosSemidef := covTrajectory_posSemidef sys hSigma₀ π.gain k
    have hmap : (multivariateGaussian μk Sigmak).map f =
        multivariateGaussian (meanTrajectory sys μ₀ π.feedforward (k + 1))
          (covTrajectory sys Sigma₀ π.gain (k + 1)) := by
      have haff := TauCeti.Probability.map_affine_multivariateGaussian μk hSigmak L c
      have hmean : L.toEuclideanLin μk + c = meanTrajectory sys μ₀ π.feedforward (k + 1) := by
        dsimp only [c, μk]; rw [add_sub_cancel, meanTrajectory_succ]
      have hcov : L * Sigmak * Lᵀ = covTrajectory sys Sigma₀ π.gain (k + 1) := by
        dsimp only [L, Sigmak]; rw [covTrajectory_succ]
      rwa [hmean, hcov] at haff
    have hcomp : closedLoopStateProcess sys μ₀ π x₀ (k + 1) =
        f ∘ closedLoopStateProcess sys μ₀ π x₀ k := by
      ext ω i
      rw [Function.comp_apply, closedLoopStateProcess_succ, closedLoopControlProcess_apply]
      dsimp only [f, L, c, μk]; rw [state_step_affine_eq]
    rw [hcomp, ← hmap]
    exact (hasLaw_map (measurable_euclideanLin_add L c).aemeasurable).comp ih

/-- Gaussian law propagation for the closed-loop control input: if
$x_0 \sim \mathcal{N}(\mu_0, \Sigma_0)$ with $\Sigma_0 \succeq 0$, then at every step $k$ the
control input has law $\mathcal{N}(v_k, K_k \Sigma_k K_k^\top)$. -/
theorem hasLaw_closedLoopControlProcess [MeasurableSpace Ω] {P : Measure Ω}
    (sys : LtiSystem n m) (μ₀ : EuclideanSpace ℝ n) {Sigma₀ : Matrix n n ℝ}
    (hSigma₀ : Sigma₀.PosSemidef) (π : AffineFeedbackPolicy n m) {x₀ : Ω → EuclideanSpace ℝ n}
    (hx₀ : HasLaw x₀ (multivariateGaussian μ₀ Sigma₀) P) (k : ℕ) :
    HasLaw (closedLoopControlProcess sys μ₀ π x₀ k)
      (multivariateGaussian (π.feedforward k)
        (π.gain k * covTrajectory sys Sigma₀ π.gain k * (π.gain k)ᵀ)) P := by
  set μk := meanTrajectory sys μ₀ π.feedforward k
  set Sigmak := covTrajectory sys Sigma₀ π.gain k
  set c := π.feedforward k - (π.gain k).toEuclideanLin μk
  set g : EuclideanSpace ℝ n → EuclideanSpace ℝ m := fun x => (π.gain k).toEuclideanLin x + c
  have hxk := hasLaw_closedLoopStateProcess sys μ₀ hSigma₀ π hx₀ k
  have hSigmak : Sigmak.PosSemidef := covTrajectory_posSemidef sys hSigma₀ π.gain k
  have hmap : (multivariateGaussian μk Sigmak).map g =
      multivariateGaussian (π.feedforward k) (π.gain k * Sigmak * (π.gain k)ᵀ) := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian μk hSigmak (π.gain k) c
    have hmean : (π.gain k).toEuclideanLin μk + c = π.feedforward k := by
      dsimp only [c]; exact add_sub_cancel _ _
    rwa [hmean] at haff
  have hcomp : closedLoopControlProcess sys μ₀ π x₀ k =
      g ∘ closedLoopStateProcess sys μ₀ π x₀ k := by
    ext ω i
    rw [Function.comp_apply, closedLoopControlProcess_apply]
    dsimp only [g, c, μk]; rw [control_affine_eq]
  rw [hcomp, ← hmap]
  exact (hasLaw_map (measurable_euclideanLin_add (π.gain k) c).aemeasurable).comp hxk

end ClosedLoopProcesses

/-! ### Section 4: Quadratic Cost Decoupling -/

section CostDecoupling

open scoped MatrixOrder

private lemma trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  have hsqrt : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hsymm : (CFC.sqrt B)ᵀ = CFC.sqrt B := by
    have h : (CFC.sqrt B).IsHermitian := by simpa using (CFC.sqrt_nonneg B).1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hpos : (CFC.sqrt B * A * CFC.sqrt B).PosSemidef := by
    have h := hA.mul_mul_conjTranspose_same (CFC.sqrt B)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hsymm] at h
  calc
    0 ≤ (CFC.sqrt B * A * CFC.sqrt B).trace :=
      Finset.sum_nonneg fun i _ => by simpa using hpos.diag_nonneg
    _ = (A * (CFC.sqrt B * CFC.sqrt B)).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm (CFC.sqrt B) (A * CFC.sqrt B),
        ← Matrix.mul_assoc]
    _ = (A * B).trace := by rw [hsqrt]

private lemma memLp_coord_of_hasLaw_multivariateGaussian {ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hZ : HasLaw Z (multivariateGaussian m S) P) (i : ι) :
    MemLp (fun ω => (Z ω).ofLp i) 2 P := by
  have h1 : MemLp (fun z : EuclideanSpace ℝ ι => z i) 2 (multivariateGaussian m S) := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      (IsGaussian.memLp_two_id (μ := multivariateGaussian m S)).continuousLinearMap_comp
        (𝕜 := ℝ) (EuclideanSpace.proj i)
  rw [← hZ.map_eq] at h1
  exact (memLp_map_measure_iff (EuclideanSpace.proj i).continuous.aestronglyMeasurable
    hZ.aemeasurable).mp h1

private lemma integrable_quadraticForm_of_hasLaw_multivariateGaussian {ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hZ : HasLaw Z (multivariateGaussian m S) P) (Q : Matrix ι ι ℝ) :
    Integrable (fun ω => (Z ω).ofLp ⬝ᵥ (Q *ᵥ (Z ω).ofLp)) P := by
  have hcoord := memLp_coord_of_hasLaw_multivariateGaussian hZ
  have hpt : (fun ω => (Z ω).ofLp ⬝ᵥ (Q *ᵥ (Z ω).ofLp)) =
      fun ω => ∑ i : ι, ∑ j : ι, Q i j * ((Z ω).ofLp j * (Z ω).ofLp i) := by
    ext ω
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hpt]
  exact integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ =>
      ((hcoord j).integrable_mul (hcoord i)).const_mul (Q i j)

private lemma integral_quadraticForm_of_hasLaw_multivariateGaussian {ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hZ : HasLaw Z (multivariateGaussian m S) P) (hS : S.PosSemidef)
    (Q : Matrix ι ι ℝ) :
    ∫ ω, (Z ω).ofLp ⬝ᵥ (Q *ᵥ (Z ω).ofLp) ∂P =
      (Q * S).trace + m.ofLp ⬝ᵥ (Q *ᵥ m.ofLp) := by
  have hcoord := memLp_coord_of_hasLaw_multivariateGaussian hZ
  have hmean : vecMean P (fun ω => (Z ω).ofLp) = m.ofLp := by
    ext i
    rw [vecMean_apply]
    change ∫ ω, (EuclideanSpace.proj (𝕜 := ℝ) i) (Z ω) ∂P = m i
    rw [← integral_map hZ.aemeasurable (EuclideanSpace.proj i).continuous.aestronglyMeasurable,
      hZ.map_eq]
    exact TauCeti.Probability.integral_eval_multivariateGaussian m S i
  have hcov : vecCov P (fun ω => (Z ω).ofLp) = S := by
    ext i j
    rw [vecCov_apply]
    have hmap : cov[fun z : EuclideanSpace ℝ ι => z i, fun z => z j; P.map Z] =
        cov[fun ω => (Z ω).ofLp i, fun ω => (Z ω).ofLp j; P] :=
      covariance_map_fun (EuclideanSpace.proj i).continuous.aestronglyMeasurable
        (EuclideanSpace.proj j).continuous.aestronglyMeasurable hZ.aemeasurable
    rw [← hmap, hZ.map_eq, ← TauCeti.covMatrix_apply]
    exact congrFun (congrFun (TauCeti.Probability.covMatrix_multivariateGaussian m hS) i) j
  rw [ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_add Q hcoord, hmean, hcov]

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Inner product representation of a symmetric quadratic form on `EuclideanSpace ℝ n`. -/
lemma inner_toEuclideanLin_eq_dotProduct_mulVec [DecidableEq n]
    (Q : Matrix n n ℝ) (x y : EuclideanSpace ℝ n) :
    ⟪x, Q.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ (Q *ᵥ y.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
    Matrix.toLpLin_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Deterministic mean-steering quadratic cost
$J_\mu(\mu, v) = \sum_{k=0}^{N-1} (\mu_k^\top Q_k \mu_k + v_k^\top R_k v_k)$. -/
def meanCost (spec : CovarianceSteeringSpec n m)
    (μ : ℕ → EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) : ℝ :=
  ∑ k ∈ Finset.range spec.horizon,
    ((μ k).ofLp ⬝ᵥ (spec.stateWeight k *ᵥ (μ k).ofLp) +
      (v k).ofLp ⬝ᵥ (spec.ctrlWeight k *ᵥ (v k).ofLp))
/-- Definitional formula for `meanCost`. -/
lemma meanCost_def (spec : CovarianceSteeringSpec n m)
    (μ : ℕ → EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) :
    meanCost spec μ v =
      ∑ k ∈ Finset.range spec.horizon,
        ((μ k).ofLp ⬝ᵥ (spec.stateWeight k *ᵥ (μ k).ofLp) +
          (v k).ofLp ⬝ᵥ (spec.ctrlWeight k *ᵥ (v k).ofLp)) := rfl
/-- Zero-horizon evaluation of `meanCost`. -/
@[simp] lemma meanCost_zero_horizon (spec : CovarianceSteeringSpec n m) (hN : spec.horizon = 0)
    (μ : ℕ → EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) :
    meanCost spec μ v = 0 := by simp [meanCost_def, hN]

/-- Nonnegativity of `meanCost` for all mean and feedforward sequences. -/
theorem meanCost_nonneg (spec : CovarianceSteeringSpec n m)
    (μ : ℕ → EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) :
    0 ≤ meanCost spec μ v := by
  refine Finset.sum_nonneg fun k _ => add_nonneg ?_ ?_
  · simpa only [star_trivial] using
      (spec.stateWeight_posSemidef k).dotProduct_mulVec_nonneg (μ k).ofLp
  · simpa only [star_trivial] using
      (spec.ctrlWeight_posSemidef k).dotProduct_mulVec_nonneg (v k).ofLp

/-- Covariance-steering quadratic cost
$J_\Sigma(\Sigma, K) = \sum_{k=0}^{N-1} (\mathrm{tr}(Q_k \Sigma_k) +
\mathrm{tr}(R_k K_k \Sigma_k K_k^\top))$. -/
def covCost (spec : CovarianceSteeringSpec n m)
    (Sigma : ℕ → Matrix n n ℝ) (K : ℕ → Matrix m n ℝ) : ℝ :=
  ∑ k ∈ Finset.range spec.horizon,
    ((spec.stateWeight k * Sigma k).trace +
      (spec.ctrlWeight k * K k * Sigma k * (K k)ᵀ).trace)
/-- Definitional formula for `covCost`. -/
lemma covCost_def (spec : CovarianceSteeringSpec n m)
    (Sigma : ℕ → Matrix n n ℝ) (K : ℕ → Matrix m n ℝ) :
    covCost spec Sigma K =
      ∑ k ∈ Finset.range spec.horizon,
        ((spec.stateWeight k * Sigma k).trace +
          (spec.ctrlWeight k * K k * Sigma k * (K k)ᵀ).trace) := rfl
/-- Zero-horizon evaluation of `covCost`. -/
@[simp] lemma covCost_zero_horizon (spec : CovarianceSteeringSpec n m) (hN : spec.horizon = 0)
    (Sigma : ℕ → Matrix n n ℝ) (K : ℕ → Matrix m n ℝ) :
    covCost spec Sigma K = 0 := by simp [covCost_def, hN]

/-- Expected finite-horizon quadratic cost
$J(\pi) = \mathbb{E}\left[\sum_{k=0}^{N-1} (x_k^\top Q_k x_k + u_k^\top R_k u_k)\right]$
along the closed-loop trajectory generated by an affine feedback policy $\pi$. -/
noncomputable def policyExpectationCost {Ω : Type*} [DecidableEq n] [DecidableEq m]
    [MeasurableSpace Ω] (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (P : Measure Ω) (x₀ : Ω → EuclideanSpace ℝ n) (π : AffineFeedbackPolicy n m) : ℝ :=
  ∫ ω, ∑ k ∈ Finset.range spec.horizon,
    ((closedLoopStateProcess sys spec.initMean π x₀ k ω).ofLp ⬝ᵥ
        (spec.stateWeight k *ᵥ (closedLoopStateProcess sys spec.initMean π x₀ k ω).ofLp) +
      (closedLoopControlProcess sys spec.initMean π x₀ k ω).ofLp ⬝ᵥ
        (spec.ctrlWeight k *ᵥ (closedLoopControlProcess sys spec.initMean π x₀ k ω).ofLp)) ∂P
/-- Definitional formula for `policyExpectationCost`. -/
lemma policyExpectationCost_def {Ω : Type*} [DecidableEq n] [DecidableEq m]
    [MeasurableSpace Ω] (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (P : Measure Ω) (x₀ : Ω → EuclideanSpace ℝ n) (π : AffineFeedbackPolicy n m) :
    policyExpectationCost sys spec P x₀ π =
      ∫ ω, ∑ k ∈ Finset.range spec.horizon,
        ((closedLoopStateProcess sys spec.initMean π x₀ k ω).ofLp ⬝ᵥ
            (spec.stateWeight k *ᵥ
              (closedLoopStateProcess sys spec.initMean π x₀ k ω).ofLp) +
          (closedLoopControlProcess sys spec.initMean π x₀ k ω).ofLp ⬝ᵥ
            (spec.ctrlWeight k *ᵥ
              (closedLoopControlProcess sys spec.initMean π x₀ k ω).ofLp)) ∂P := rfl
/-- Zero-horizon evaluation of `policyExpectationCost`. -/
@[simp] lemma policyExpectationCost_zero_horizon {Ω : Type*} [DecidableEq n] [DecidableEq m]
    [MeasurableSpace Ω] (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (hN : spec.horizon = 0) (P : Measure Ω) (x₀ : Ω → EuclideanSpace ℝ n)
    (π : AffineFeedbackPolicy n m) :
    policyExpectationCost sys spec P x₀ π = 0 := by simp [policyExpectationCost_def, hN]

/-- Exact quadratic cost decoupling $J(\pi) = J_\mu(\mu, v) + J_\Sigma(\Sigma, K)$ under an
initial Gaussian state $x_0 \sim \mathcal{N}(\mu_i, \Sigma_i)$. -/
theorem policyExpectationCost_eq_meanCost_add_covCost {Ω : Type*}
    [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (P : Measure Ω) [IsProbabilityMeasure P] (x₀ : Ω → EuclideanSpace ℝ n)
    (hx₀ : HasLaw x₀ (multivariateGaussian spec.initMean spec.initCov) P)
    (π : AffineFeedbackPolicy n m) :
    policyExpectationCost sys spec P x₀ π =
      meanCost spec (meanTrajectory sys spec.initMean π.feedforward) π.feedforward +
        covCost spec (covTrajectory sys spec.initCov π.gain) π.gain := by
  set μ := meanTrajectory sys spec.initMean π.feedforward
  set Sigma := covTrajectory sys spec.initCov π.gain
  have hxLaw : ∀ k, HasLaw (closedLoopStateProcess sys spec.initMean π x₀ k)
      (multivariateGaussian (μ k) (Sigma k)) P :=
    fun k => hasLaw_closedLoopStateProcess sys spec.initMean spec.initCov_posSemidef π hx₀ k
  have huLaw : ∀ k, HasLaw (closedLoopControlProcess sys spec.initMean π x₀ k)
      (multivariateGaussian (π.feedforward k) (π.gain k * Sigma k * (π.gain k)ᵀ)) P :=
    fun k => hasLaw_closedLoopControlProcess sys spec.initMean spec.initCov_posSemidef π hx₀ k
  have hxInt : ∀ k, Integrable (fun ω =>
      (closedLoopStateProcess sys spec.initMean π x₀ k ω).ofLp ⬝ᵥ
        (spec.stateWeight k *ᵥ (closedLoopStateProcess sys spec.initMean π x₀ k ω).ofLp)) P :=
    fun k => integrable_quadraticForm_of_hasLaw_multivariateGaussian (hxLaw k) (spec.stateWeight k)
  have huInt : ∀ k, Integrable (fun ω =>
      (closedLoopControlProcess sys spec.initMean π x₀ k ω).ofLp ⬝ᵥ
        (spec.ctrlWeight k *ᵥ (closedLoopControlProcess sys spec.initMean π x₀ k ω).ofLp)) P :=
    fun k => integrable_quadraticForm_of_hasLaw_multivariateGaussian (huLaw k) (spec.ctrlWeight k)
  have hsumInt : ∀ k ∈ Finset.range spec.horizon, Integrable (fun ω =>
      (closedLoopStateProcess sys spec.initMean π x₀ k ω).ofLp ⬝ᵥ
          (spec.stateWeight k *ᵥ (closedLoopStateProcess sys spec.initMean π x₀ k ω).ofLp) +
        (closedLoopControlProcess sys spec.initMean π x₀ k ω).ofLp ⬝ᵥ
          (spec.ctrlWeight k *ᵥ (closedLoopControlProcess sys spec.initMean π x₀ k ω).ofLp)) P :=
    fun k _ => (hxInt k).add (huInt k)
  rw [policyExpectationCost_def, integral_finsetSum (Finset.range spec.horizon) hsumInt]
  have hterm : ∀ k,
      (∫ ω, (closedLoopStateProcess sys spec.initMean π x₀ k ω).ofLp ⬝ᵥ
          (spec.stateWeight k *ᵥ (closedLoopStateProcess sys spec.initMean π x₀ k ω).ofLp) +
        (closedLoopControlProcess sys spec.initMean π x₀ k ω).ofLp ⬝ᵥ
          (spec.ctrlWeight k *ᵥ (closedLoopControlProcess sys spec.initMean π x₀ k ω).ofLp) ∂P) =
      ((μ k).ofLp ⬝ᵥ (spec.stateWeight k *ᵥ (μ k).ofLp) +
        (π.feedforward k).ofLp ⬝ᵥ (spec.ctrlWeight k *ᵥ (π.feedforward k).ofLp)) +
      ((spec.stateWeight k * Sigma k).trace +
        (spec.ctrlWeight k * π.gain k * Sigma k * (π.gain k)ᵀ).trace) := by
    intro k
    have hSigmak : (Sigma k).PosSemidef :=
      covTrajectory_posSemidef sys spec.initCov_posSemidef π.gain k
    have hKuK : (π.gain k * Sigma k * (π.gain k)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hSigmak.mul_mul_conjTranspose_same (π.gain k)
    rw [integral_add (hxInt k) (huInt k),
      integral_quadraticForm_of_hasLaw_multivariateGaussian (hxLaw k) hSigmak (spec.stateWeight k),
      integral_quadraticForm_of_hasLaw_multivariateGaussian (huLaw k) hKuK (spec.ctrlWeight k)]
    simp only [Matrix.mul_assoc]
    ring
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib]
  rfl

end CostDecoupling

/-! ### Section 5: Stochastic Covariance Steering and Decoupled Subproblems -/

section SeparationAndOptimality

variable {n m Ω : Type*} [Fintype n] [Fintype m]

/-- Feasibility predicate for the stochastic covariance steering problem under an affine feedback
policy $\pi$: the initial state has law $\mathcal{N}(\mu_i, \Sigma_i)$ and the terminal closed-loop
state at $k = N$ has law $\mathcal{N}(\mu_f, \Sigma_f)$. -/
def Problem1Feasible [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (P : Measure Ω) (x₀ : Ω → EuclideanSpace ℝ n) (π : AffineFeedbackPolicy n m) : Prop :=
  HasLaw x₀ (multivariateGaussian spec.initMean spec.initCov) P ∧
    HasLaw (closedLoopStateProcess sys spec.initMean π x₀ spec.horizon)
      (multivariateGaussian spec.termMean spec.termCov) P
/-- Definitional unfolding of `Problem1Feasible`. -/
lemma problem1Feasible_def [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (P : Measure Ω) (x₀ : Ω → EuclideanSpace ℝ n) (π : AffineFeedbackPolicy n m) :
    Problem1Feasible sys spec P x₀ π =
      (HasLaw x₀ (multivariateGaussian spec.initMean spec.initCov) P ∧
        HasLaw (closedLoopStateProcess sys spec.initMean π x₀ spec.horizon)
          (multivariateGaussian spec.termMean spec.termCov) P) := rfl
/-- Characterization of `Problem1Feasible`. -/
@[grind =] lemma problem1Feasible_iff [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (P : Measure Ω) (x₀ : Ω → EuclideanSpace ℝ n) (π : AffineFeedbackPolicy n m) :
    Problem1Feasible sys spec P x₀ π ↔
      HasLaw x₀ (multivariateGaussian spec.initMean spec.initCov) P ∧
        HasLaw (closedLoopStateProcess sys spec.initMean π x₀ spec.horizon)
          (multivariateGaussian spec.termMean spec.termCov) P := Iff.rfl

/-- Feasibility predicate for the deterministic mean-steering subproblem: the mean trajectory
satisfies the initial and terminal boundary conditions $\mu_0 = \mu_i$, $\mu_N = \mu_f$ and the
affine state recursion $\mu_{k+1} = A \mu_k + B v_k$ for $0 \le k < N$. -/
def Problem2aFeasible [DecidableEq n] [DecidableEq m]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (μ : ℕ → EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) : Prop :=
  μ 0 = spec.initMean ∧
    μ spec.horizon = spec.termMean ∧
    ∀ k < spec.horizon, μ (k + 1) = sys.A.toEuclideanLin (μ k) + sys.B.toEuclideanLin (v k)
/-- Definitional unfolding of `Problem2aFeasible`. -/
lemma problem2aFeasible_def [DecidableEq n] [DecidableEq m]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (μ : ℕ → EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) :
    Problem2aFeasible sys spec μ v =
      (μ 0 = spec.initMean ∧
        μ spec.horizon = spec.termMean ∧
        ∀ k < spec.horizon,
          μ (k + 1) = sys.A.toEuclideanLin (μ k) + sys.B.toEuclideanLin (v k)) := rfl
/-- Characterization of `Problem2aFeasible`. -/
@[grind =] lemma problem2aFeasible_iff [DecidableEq n] [DecidableEq m]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (μ : ℕ → EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) :
    Problem2aFeasible sys spec μ v ↔
      μ 0 = spec.initMean ∧
        μ spec.horizon = spec.termMean ∧
        ∀ k < spec.horizon,
          μ (k + 1) = sys.A.toEuclideanLin (μ k) + sys.B.toEuclideanLin (v k) := Iff.rfl

/-- Feasibility predicate for the covariance-steering subproblem: the covariance trajectory
satisfies $\Sigma_0 = \Sigma_i$, $\Sigma_N = \Sigma_f$, and
$\Sigma_{k+1} = (A + B K_k) \Sigma_k (A + B K_k)^\top$ for $0 \le k < N$. -/
def Problem2bFeasible (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (Sigma : ℕ → Matrix n n ℝ) (K : ℕ → Matrix m n ℝ) : Prop :=
  Sigma 0 = spec.initCov ∧
    Sigma spec.horizon = spec.termCov ∧
    ∀ k < spec.horizon,
      Sigma (k + 1) = (sys.A + sys.B * K k) * Sigma k * (sys.A + sys.B * K k)ᵀ
/-- Definitional unfolding of `Problem2bFeasible`. -/
lemma problem2bFeasible_def (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (Sigma : ℕ → Matrix n n ℝ) (K : ℕ → Matrix m n ℝ) :
    Problem2bFeasible sys spec Sigma K =
      (Sigma 0 = spec.initCov ∧
        Sigma spec.horizon = spec.termCov ∧
        ∀ k < spec.horizon,
          Sigma (k + 1) = (sys.A + sys.B * K k) * Sigma k * (sys.A + sys.B * K k)ᵀ) := rfl
/-- Characterization of `Problem2bFeasible`. -/
@[grind =] lemma problem2bFeasible_iff (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (Sigma : ℕ → Matrix n n ℝ) (K : ℕ → Matrix m n ℝ) :
    Problem2bFeasible sys spec Sigma K ↔
      Sigma 0 = spec.initCov ∧
        Sigma spec.horizon = spec.termCov ∧
        ∀ k < spec.horizon,
          Sigma (k + 1) = (sys.A + sys.B * K k) * Sigma k * (sys.A + sys.B * K k)ᵀ := Iff.rfl

/-- Any feasible mean trajectory coincides with `meanTrajectory` on $0 \le k \le N$. -/
lemma Problem2aFeasible.eq_meanTrajectory [DecidableEq n] [DecidableEq m]
    {sys : LtiSystem n m} {spec : CovarianceSteeringSpec n m}
    {μ : ℕ → EuclideanSpace ℝ n} {v : ℕ → EuclideanSpace ℝ m}
    (h : Problem2aFeasible sys spec μ v) {k : ℕ} (hk : k ≤ spec.horizon) :
    μ k = meanTrajectory sys spec.initMean v k := by
  induction k with
  | zero => exact h.1
  | succ k ih =>
    have hklt : k < spec.horizon := Nat.lt_of_succ_le hk
    rw [h.2.2 k hklt, ih hklt.le, meanTrajectory_succ]

/-- Canonical `meanTrajectory` form of a feasible mean-steering pair. -/
lemma Problem2aFeasible.meanTrajectory_feasible [DecidableEq n] [DecidableEq m]
    {sys : LtiSystem n m} {spec : CovarianceSteeringSpec n m}
    {μ : ℕ → EuclideanSpace ℝ n} {v : ℕ → EuclideanSpace ℝ m}
    (h : Problem2aFeasible sys spec μ v) :
    Problem2aFeasible sys spec (meanTrajectory sys spec.initMean v) v :=
  ⟨rfl, (h.eq_meanTrajectory le_rfl).symm.trans h.2.1, fun _ _ => rfl⟩

/-- Feasibility of `meanTrajectory sys spec.initMean v` reduces to the terminal condition. -/
lemma problem2aFeasible_meanTrajectory_iff [DecidableEq n] [DecidableEq m]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m) (v : ℕ → EuclideanSpace ℝ m) :
    Problem2aFeasible sys spec (meanTrajectory sys spec.initMean v) v ↔
      meanTrajectory sys spec.initMean v spec.horizon = spec.termMean :=
  ⟨fun h => h.2.1, fun h => ⟨rfl, h, fun _ _ => rfl⟩⟩

/-- Cost invariance under replacing a feasible mean trajectory with `meanTrajectory`. -/
lemma Problem2aFeasible.meanCost_eq [DecidableEq n] [DecidableEq m]
    {sys : LtiSystem n m} {spec : CovarianceSteeringSpec n m}
    {μ : ℕ → EuclideanSpace ℝ n} {v : ℕ → EuclideanSpace ℝ m}
    (h : Problem2aFeasible sys spec μ v) :
    meanCost spec μ v = meanCost spec (meanTrajectory sys spec.initMean v) v :=
  Finset.sum_congr rfl fun _ hk => by rw [h.eq_meanTrajectory (Finset.mem_range.mp hk).le]

/-- Any feasible covariance trajectory coincides with `covTrajectory` on $0 \le k \le N$. -/
lemma Problem2bFeasible.eq_covTrajectory
    {sys : LtiSystem n m} {spec : CovarianceSteeringSpec n m}
    {Sigma : ℕ → Matrix n n ℝ} {K : ℕ → Matrix m n ℝ}
    (h : Problem2bFeasible sys spec Sigma K) {k : ℕ} (hk : k ≤ spec.horizon) :
    Sigma k = covTrajectory sys spec.initCov K k := by
  induction k with
  | zero => exact h.1
  | succ k ih =>
    have hklt : k < spec.horizon := Nat.lt_of_succ_le hk
    rw [h.2.2 k hklt, ih hklt.le, covTrajectory_succ]

/-- Canonical `covTrajectory` form of a feasible covariance-steering pair. -/
lemma Problem2bFeasible.covTrajectory_feasible
    {sys : LtiSystem n m} {spec : CovarianceSteeringSpec n m}
    {Sigma : ℕ → Matrix n n ℝ} {K : ℕ → Matrix m n ℝ}
    (h : Problem2bFeasible sys spec Sigma K) :
    Problem2bFeasible sys spec (covTrajectory sys spec.initCov K) K :=
  ⟨rfl, (h.eq_covTrajectory le_rfl).symm.trans h.2.1, fun _ _ => rfl⟩

/-- Feasibility of `covTrajectory sys spec.initCov K` reduces to the terminal condition. -/
lemma problem2bFeasible_covTrajectory_iff
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m) (K : ℕ → Matrix m n ℝ) :
    Problem2bFeasible sys spec (covTrajectory sys spec.initCov K) K ↔
      covTrajectory sys spec.initCov K spec.horizon = spec.termCov :=
  ⟨fun h => h.2.1, fun h => ⟨rfl, h, fun _ _ => rfl⟩⟩

/-- Cost invariance under replacing a feasible covariance trajectory with `covTrajectory`. -/
lemma Problem2bFeasible.covCost_eq
    {sys : LtiSystem n m} {spec : CovarianceSteeringSpec n m}
    {Sigma : ℕ → Matrix n n ℝ} {K : ℕ → Matrix m n ℝ}
    (h : Problem2bFeasible sys spec Sigma K) :
    covCost spec Sigma K = covCost spec (covTrajectory sys spec.initCov K) K :=
  Finset.sum_congr rfl fun _ hk => by rw [h.eq_covTrajectory (Finset.mem_range.mp hk).le]

/-- Every feasible covariance trajectory is positive semidefinite across the steering horizon. -/
theorem Problem2bFeasible.posSemidef
    {sys : LtiSystem n m} {spec : CovarianceSteeringSpec n m}
    {Sigma : ℕ → Matrix n n ℝ} {K : ℕ → Matrix m n ℝ}
    (h : Problem2bFeasible sys spec Sigma K) {k : ℕ} (hk : k ≤ spec.horizon) :
    (Sigma k).PosSemidef := by
  rw [h.eq_covTrajectory hk]
  exact covTrajectory_posSemidef sys spec.initCov_posSemidef K k

/-- Nonnegativity of `covCost` along any feasible covariance-steering trajectory. -/
theorem covCost_nonneg_of_feasible
    {sys : LtiSystem n m} {spec : CovarianceSteeringSpec n m}
    {Sigma : ℕ → Matrix n n ℝ} {K : ℕ → Matrix m n ℝ}
    (h : Problem2bFeasible sys spec Sigma K) :
    0 ≤ covCost spec Sigma K := by
  refine Finset.sum_nonneg fun k hk => add_nonneg ?_ ?_
  · exact trace_mul_nonneg_of_posSemidef (spec.stateWeight_posSemidef k)
      (h.posSemidef (Finset.mem_range.mp hk).le)
  · have hKuK : (K k * Sigma k * (K k)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (h.posSemidef (Finset.mem_range.mp hk).le).mul_mul_conjTranspose_same (K k)
    simpa only [Matrix.mul_assoc] using
      trace_mul_nonneg_of_posSemidef (spec.ctrlWeight_posSemidef k) hKuK

/-- Optimality predicate for the stochastic covariance steering problem over affine policies. -/
def IsProblem1Optimal [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (P : Measure Ω) (x₀ : Ω → EuclideanSpace ℝ n) (π : AffineFeedbackPolicy n m) : Prop :=
  Problem1Feasible sys spec P x₀ π ∧
    ∀ π', Problem1Feasible sys spec P x₀ π' →
      policyExpectationCost sys spec P x₀ π ≤ policyExpectationCost sys spec P x₀ π'
/-- Definitional unfolding of `IsProblem1Optimal`. -/
lemma isProblem1Optimal_def [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (P : Measure Ω) (x₀ : Ω → EuclideanSpace ℝ n) (π : AffineFeedbackPolicy n m) :
    IsProblem1Optimal sys spec P x₀ π =
      (Problem1Feasible sys spec P x₀ π ∧
        ∀ π', Problem1Feasible sys spec P x₀ π' →
          policyExpectationCost sys spec P x₀ π ≤ policyExpectationCost sys spec P x₀ π') := rfl
/-- Characterization of `IsProblem1Optimal`. -/
@[grind =] lemma isProblem1Optimal_iff [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (P : Measure Ω) (x₀ : Ω → EuclideanSpace ℝ n) (π : AffineFeedbackPolicy n m) :
    IsProblem1Optimal sys spec P x₀ π ↔
      Problem1Feasible sys spec P x₀ π ∧
        ∀ π', Problem1Feasible sys spec P x₀ π' →
          policyExpectationCost sys spec P x₀ π ≤ policyExpectationCost sys spec P x₀ π' := Iff.rfl

/-- Optimality predicate for the deterministic mean-steering subproblem. -/
def IsProblem2aOptimal [DecidableEq n] [DecidableEq m]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (μ : ℕ → EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) : Prop :=
  Problem2aFeasible sys spec μ v ∧
    ∀ μ' v', Problem2aFeasible sys spec μ' v' → meanCost spec μ v ≤ meanCost spec μ' v'
/-- Definitional unfolding of `IsProblem2aOptimal`. -/
lemma isProblem2aOptimal_def [DecidableEq n] [DecidableEq m]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (μ : ℕ → EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) :
    IsProblem2aOptimal sys spec μ v =
      (Problem2aFeasible sys spec μ v ∧
        ∀ μ' v', Problem2aFeasible sys spec μ' v' →
          meanCost spec μ v ≤ meanCost spec μ' v') := rfl
/-- Characterization of `IsProblem2aOptimal`. -/
@[grind =] lemma isProblem2aOptimal_iff [DecidableEq n] [DecidableEq m]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (μ : ℕ → EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) :
    IsProblem2aOptimal sys spec μ v ↔
      Problem2aFeasible sys spec μ v ∧
        ∀ μ' v', Problem2aFeasible sys spec μ' v' →
          meanCost spec μ v ≤ meanCost spec μ' v' := Iff.rfl

/-- Optimality predicate for the covariance-steering subproblem. -/
def IsProblem2bOptimal (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (Sigma : ℕ → Matrix n n ℝ) (K : ℕ → Matrix m n ℝ) : Prop :=
  Problem2bFeasible sys spec Sigma K ∧
    ∀ Sigma' K', Problem2bFeasible sys spec Sigma' K' →
      covCost spec Sigma K ≤ covCost spec Sigma' K'
/-- Definitional unfolding of `IsProblem2bOptimal`. -/
lemma isProblem2bOptimal_def (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (Sigma : ℕ → Matrix n n ℝ) (K : ℕ → Matrix m n ℝ) :
    IsProblem2bOptimal sys spec Sigma K =
      (Problem2bFeasible sys spec Sigma K ∧
        ∀ Sigma' K', Problem2bFeasible sys spec Sigma' K' →
          covCost spec Sigma K ≤ covCost spec Sigma' K') := rfl
/-- Characterization of `IsProblem2bOptimal`. -/
@[grind =] lemma isProblem2bOptimal_iff (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (Sigma : ℕ → Matrix n n ℝ) (K : ℕ → Matrix m n ℝ) :
    IsProblem2bOptimal sys spec Sigma K ↔
      Problem2bFeasible sys spec Sigma K ∧
        ∀ Sigma' K', Problem2bFeasible sys spec Sigma' K' →
          covCost spec Sigma K ≤ covCost spec Sigma' K' := Iff.rfl

private lemma multivariateGaussian_eq_iff [DecidableEq n]
    (μ₁ μ₂ : EuclideanSpace ℝ n) {Sigma₁ Sigma₂ : Matrix n n ℝ}
    (hSigma₁ : Sigma₁.PosSemidef) (hSigma₂ : Sigma₂.PosSemidef) :
    multivariateGaussian μ₁ Sigma₁ = multivariateGaussian μ₂ Sigma₂ ↔
      μ₁ = μ₂ ∧ Sigma₁ = Sigma₂ := by
  refine ⟨fun h => ⟨?_, ?_⟩, ?_⟩
  · rw [← integral_id_multivariateGaussian (μ := μ₁) (S := Sigma₁), h,
      integral_id_multivariateGaussian]
  · rw [← TauCeti.Probability.covMatrix_multivariateGaussian μ₁ hSigma₁, h,
      TauCeti.Probability.covMatrix_multivariateGaussian μ₂ hSigma₂]
  · rintro ⟨rfl, rfl⟩; rfl

/-- Exact feasibility separation: an affine feedback policy $\pi = (\{K_k\}, \{v_k\})$ steers
$\mathcal{N}(\mu_i, \Sigma_i)$ to $\mathcal{N}(\mu_f, \Sigma_f)$ if and only if its nominal mean
trajectory steers $\mu_i$ to $\mu_f$ and its closed-loop covariance trajectory steers $\Sigma_i$
to $\Sigma_f$. -/
theorem problem1Feasible_iff_problem2 [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (P : Measure Ω) (x₀ : Ω → EuclideanSpace ℝ n)
    (hx₀ : HasLaw x₀ (multivariateGaussian spec.initMean spec.initCov) P)
    (π : AffineFeedbackPolicy n m) :
    Problem1Feasible sys spec P x₀ π ↔
      Problem2aFeasible sys spec (meanTrajectory sys spec.initMean π.feedforward) π.feedforward ∧
        Problem2bFeasible sys spec (covTrajectory sys spec.initCov π.gain) π.gain := by
  have hxN : HasLaw (closedLoopStateProcess sys spec.initMean π x₀ spec.horizon)
      (multivariateGaussian (meanTrajectory sys spec.initMean π.feedforward spec.horizon)
        (covTrajectory sys spec.initCov π.gain spec.horizon)) P :=
    hasLaw_closedLoopStateProcess sys spec.initMean spec.initCov_posSemidef π hx₀ spec.horizon
  have hSigmaN : (covTrajectory sys spec.initCov π.gain spec.horizon).PosSemidef :=
    covTrajectory_posSemidef sys spec.initCov_posSemidef π.gain spec.horizon
  rw [problem1Feasible_iff, problem2aFeasible_meanTrajectory_iff,
    problem2bFeasible_covTrajectory_iff]
  refine ⟨fun h => ?_, fun h => ⟨hx₀, by simpa only [h.1, h.2] using hxN⟩⟩
  have hmeas : multivariateGaussian
      (meanTrajectory sys spec.initMean π.feedforward spec.horizon)
      (covTrajectory sys spec.initCov π.gain spec.horizon) =
      multivariateGaussian spec.termMean spec.termCov :=
    hxN.map_eq.symm.trans h.2.map_eq
  exact (multivariateGaussian_eq_iff _ _ hSigmaN spec.termCov_posSemidef).mp hmeas

/-- Exact optimality separation: an affine feedback policy $\pi = (\{K_k\}, \{v_k\})$ is optimal
for the stochastic covariance steering problem if and only if $(meanTrajectory, v)$ is optimal for
the mean-steering subproblem and $(covTrajectory, K)$ is optimal for the covariance-steering
subproblem. -/
theorem problem1_optimal_iff_problem2_optimal [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (P : Measure Ω) (x₀ : Ω → EuclideanSpace ℝ n)
    (hx₀ : HasLaw x₀ (multivariateGaussian spec.initMean spec.initCov) P)
    (π : AffineFeedbackPolicy n m) :
    IsProblem1Optimal sys spec P x₀ π ↔
      IsProblem2aOptimal sys spec (meanTrajectory sys spec.initMean π.feedforward) π.feedforward ∧
        IsProblem2bOptimal sys spec (covTrajectory sys spec.initCov π.gain) π.gain := by
  have hprob : IsProbabilityMeasure P := hx₀.isProbabilityMeasure
  rw [isProblem1Optimal_iff, isProblem2aOptimal_iff, isProblem2bOptimal_iff,
    problem1Feasible_iff_problem2 sys spec P x₀ hx₀ π]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine ⟨⟨h.1.1, fun μ' v' h2a' => ?_⟩, ⟨h.1.2, fun Sigma' K' h2b' => ?_⟩⟩
    · let π' : AffineFeedbackPolicy n m := ⟨π.gain, v'⟩
      have hfeas' := (problem1Feasible_iff_problem2 sys spec P x₀ hx₀ π').mpr
        ⟨h2a'.meanTrajectory_feasible, h.1.2⟩
      have hcost := h.2 π' hfeas'
      rw [policyExpectationCost_eq_meanCost_add_covCost sys spec P x₀ hx₀ π,
        policyExpectationCost_eq_meanCost_add_covCost sys spec P x₀ hx₀ π'] at hcost
      exact (le_of_add_le_add_right hcost).trans h2a'.meanCost_eq.symm.le
    · let π' : AffineFeedbackPolicy n m := ⟨K', π.feedforward⟩
      have hfeas' := (problem1Feasible_iff_problem2 sys spec P x₀ hx₀ π').mpr
        ⟨h.1.1, h2b'.covTrajectory_feasible⟩
      have hcost := h.2 π' hfeas'
      rw [policyExpectationCost_eq_meanCost_add_covCost sys spec P x₀ hx₀ π,
        policyExpectationCost_eq_meanCost_add_covCost sys spec P x₀ hx₀ π'] at hcost
      exact (le_of_add_le_add_left hcost).trans h2b'.covCost_eq.symm.le
  · refine ⟨⟨h.1.1, h.2.1⟩, fun π' hfeas' => ?_⟩
    have h2' := (problem1Feasible_iff_problem2 sys spec P x₀ hx₀ π').mp hfeas'
    rw [policyExpectationCost_eq_meanCost_add_covCost sys spec P x₀ hx₀ π,
      policyExpectationCost_eq_meanCost_add_covCost sys spec P x₀ hx₀ π']
    exact add_le_add (h.1.2 _ _ h2'.1) (h.2.2 _ _ h2'.2)

/-- Combining any optimal pair $(\mu, v)$ for the mean subproblem and any optimal pair $(\Sigma, K)$
for the covariance subproblem yields an optimal affine feedback policy $\pi = (K, v)$ for the
stochastic covariance steering problem. -/
theorem isProblem1Optimal_mk_of_isProblem2Optimal [DecidableEq n] [DecidableEq m]
    [MeasurableSpace Ω] (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (P : Measure Ω) (x₀ : Ω → EuclideanSpace ℝ n)
    (hx₀ : HasLaw x₀ (multivariateGaussian spec.initMean spec.initCov) P)
    {μ : ℕ → EuclideanSpace ℝ n} {v : ℕ → EuclideanSpace ℝ m}
    {Sigma : ℕ → Matrix n n ℝ} {K : ℕ → Matrix m n ℝ}
    (h2a : IsProblem2aOptimal sys spec μ v) (h2b : IsProblem2bOptimal sys spec Sigma K) :
    IsProblem1Optimal sys spec P x₀ ⟨K, v⟩ := by
  rw [problem1_optimal_iff_problem2_optimal sys spec P x₀ hx₀ ⟨K, v⟩]
  refine ⟨⟨h2a.1.meanTrajectory_feasible, fun μ' v' h2a' => ?_⟩,
    ⟨h2b.1.covTrajectory_feasible, fun Sigma' K' h2b' => ?_⟩⟩
  · rw [← h2a.1.meanCost_eq]; exact h2a.2 μ' v' h2a'
  · rw [← h2b.1.covCost_eq]; exact h2b.2 Sigma' K' h2b'

/-- Existence of an optimal affine feedback policy for the stochastic problem is equivalent to
simultaneous existence of optimal solutions to the mean and covariance subproblems. -/
theorem exists_problem1_optimal_iff [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (P : Measure Ω) (x₀ : Ω → EuclideanSpace ℝ n)
    (hx₀ : HasLaw x₀ (multivariateGaussian spec.initMean spec.initCov) P) :
    (∃ π, IsProblem1Optimal sys spec P x₀ π) ↔
      (∃ μ v, IsProblem2aOptimal sys spec μ v) ∧
        (∃ Sigma K, IsProblem2bOptimal sys spec Sigma K) := by
  refine ⟨fun ⟨π, hπ⟩ => ?_, fun ⟨⟨μ, v, h2a⟩, ⟨Sigma, K, h2b⟩⟩ =>
    ⟨⟨K, v⟩, isProblem1Optimal_mk_of_isProblem2Optimal sys spec P x₀ hx₀ h2a h2b⟩⟩
  rw [problem1_optimal_iff_problem2_optimal sys spec P x₀ hx₀ π] at hπ
  exact ⟨⟨_, _, hπ.1⟩, ⟨_, _, hπ.2⟩⟩

/-- Optimal value $J^*$ of the stochastic covariance steering problem over affine policies. -/
noncomputable def problem1OptVal [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (P : Measure Ω) (x₀ : Ω → EuclideanSpace ℝ n) : ℝ :=
  sInf { c : ℝ | ∃ π, Problem1Feasible sys spec P x₀ π ∧
    c = policyExpectationCost sys spec P x₀ π }
/-- Definitional formula for `problem1OptVal`. -/
lemma problem1OptVal_def [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (P : Measure Ω) (x₀ : Ω → EuclideanSpace ℝ n) :
    problem1OptVal sys spec P x₀ = sInf { c : ℝ | ∃ π, Problem1Feasible sys spec P x₀ π ∧
      c = policyExpectationCost sys spec P x₀ π } := rfl

/-- Optimal value $J_\mu^*$ of the deterministic mean-steering subproblem. -/
noncomputable def problem2aOptVal [DecidableEq n] [DecidableEq m]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m) : ℝ :=
  sInf { c : ℝ | ∃ μ v, Problem2aFeasible sys spec μ v ∧ c = meanCost spec μ v }
/-- Definitional formula for `problem2aOptVal`. -/
lemma problem2aOptVal_def [DecidableEq n] [DecidableEq m]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m) :
    problem2aOptVal sys spec =
      sInf { c : ℝ | ∃ μ v, Problem2aFeasible sys spec μ v ∧ c = meanCost spec μ v } := rfl

/-- Optimal value $J_\Sigma^*$ of the covariance-steering subproblem. -/
noncomputable def problem2bOptVal (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m) : ℝ :=
  sInf { c : ℝ | ∃ Sigma K, Problem2bFeasible sys spec Sigma K ∧ c = covCost spec Sigma K }
/-- Definitional formula for `problem2bOptVal`. -/
lemma problem2bOptVal_def (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m) :
    problem2bOptVal sys spec =
      sInf { c : ℝ | ∃ Sigma K, Problem2bFeasible sys spec Sigma K ∧ c = covCost spec Sigma K } :=
  rfl

private lemma bddBelow_problem2aCost [DecidableEq n] [DecidableEq m]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m) :
    BddBelow { c : ℝ | ∃ μ v, Problem2aFeasible sys spec μ v ∧ c = meanCost spec μ v } :=
  ⟨0, by rintro c ⟨μ, v, _, rfl⟩; exact meanCost_nonneg spec μ v⟩

private lemma bddBelow_problem2bCost (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m) :
    BddBelow { c : ℝ | ∃ Sigma K, Problem2bFeasible sys spec Sigma K ∧ c = covCost spec Sigma K } :=
  ⟨0, by rintro c ⟨Sigma, K, h, rfl⟩; exact covCost_nonneg_of_feasible h⟩

private lemma bddBelow_problem1Cost [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (P : Measure Ω) (x₀ : Ω → EuclideanSpace ℝ n)
    (hx₀ : HasLaw x₀ (multivariateGaussian spec.initMean spec.initCov) P) :
    BddBelow { c : ℝ | ∃ π, Problem1Feasible sys spec P x₀ π ∧
      c = policyExpectationCost sys spec P x₀ π } := by
  have hprob : IsProbabilityMeasure P := hx₀.isProbabilityMeasure
  refine ⟨0, ?_⟩
  rintro c ⟨π, hπ, rfl⟩
  have h2 := (problem1Feasible_iff_problem2 sys spec P x₀ hx₀ π).mp hπ
  rw [policyExpectationCost_eq_meanCost_add_covCost sys spec P x₀ hx₀ π]
  exact add_nonneg (meanCost_nonneg spec _ _) (covCost_nonneg_of_feasible h2.2)

/-- Optimal value decoupling $J^* = J_\mu^* + J_\Sigma^*$ whenever both decoupled subproblems
have nonempty feasible sets. -/
theorem problem1OptVal_eq_problem2aOptVal_add_problem2bOptVal [DecidableEq n] [DecidableEq m]
    [MeasurableSpace Ω] (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (P : Measure Ω) (x₀ : Ω → EuclideanSpace ℝ n)
    (hx₀ : HasLaw x₀ (multivariateGaussian spec.initMean spec.initCov) P)
    (h2a : ∃ μ v, Problem2aFeasible sys spec μ v)
    (h2b : ∃ Sigma K, Problem2bFeasible sys spec Sigma K) :
    problem1OptVal sys spec P x₀ = problem2aOptVal sys spec + problem2bOptVal sys spec := by
  have hprob : IsProbabilityMeasure P := hx₀.isProbabilityMeasure
  set S1 := { c : ℝ | ∃ π, Problem1Feasible sys spec P x₀ π ∧
    c = policyExpectationCost sys spec P x₀ π }
  set S2a := { c : ℝ | ∃ μ v, Problem2aFeasible sys spec μ v ∧ c = meanCost spec μ v }
  set S2b := { c : ℝ | ∃ Sigma K, Problem2bFeasible sys spec Sigma K ∧ c = covCost spec Sigma K }
  have hB1 := bddBelow_problem1Cost sys spec P x₀ hx₀
  have hB2a := bddBelow_problem2aCost sys spec
  have hB2b := bddBelow_problem2bCost sys spec
  obtain ⟨μ₀, v₀, hμ₀⟩ := h2a
  obtain ⟨Sigma₀, K₀, hSigma₀⟩ := h2b
  have hne1 : S1.Nonempty := ⟨_, ⟨K₀, v₀⟩,
    (problem1Feasible_iff_problem2 sys spec P x₀ hx₀ ⟨K₀, v₀⟩).mpr
      ⟨hμ₀.meanTrajectory_feasible, hSigma₀.covTrajectory_feasible⟩, rfl⟩
  have hne2a : S2a.Nonempty := ⟨_, μ₀, v₀, hμ₀, rfl⟩
  have hne2b : S2b.Nonempty := ⟨_, Sigma₀, K₀, hSigma₀, rfl⟩
  rw [problem1OptVal_def, problem2aOptVal_def, problem2bOptVal_def]
  change sInf S1 = sInf S2a + sInf S2b
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_csInf hne2a fun a ⟨μ, v, hμ, ha⟩ => ?_
    rw [ha, sub_le_comm]
    refine le_csInf hne2b fun b ⟨Sigma, K, hSigma, hb⟩ => ?_
    rw [hb, sub_le_iff_le_add]
    refine csInf_le hB1 ⟨⟨K, v⟩, (problem1Feasible_iff_problem2 sys spec P x₀ hx₀ ⟨K, v⟩).mpr
      ⟨hμ.meanTrajectory_feasible, hSigma.covTrajectory_feasible⟩, ?_⟩
    rw [policyExpectationCost_eq_meanCost_add_covCost sys spec P x₀ hx₀ ⟨K, v⟩,
      hμ.meanCost_eq, hSigma.covCost_eq]
    exact add_comm _ _
  · refine le_csInf hne1 fun c ⟨π, hπ, hc⟩ => ?_
    have h2 := (problem1Feasible_iff_problem2 sys spec P x₀ hx₀ π).mp hπ
    rw [hc, policyExpectationCost_eq_meanCost_add_covCost sys spec P x₀ hx₀ π]
    exact add_le_add (csInf_le hB2a ⟨_, _, h2.1, rfl⟩) (csInf_le hB2b ⟨_, _, h2.2, rfl⟩)

/-- Characterization of optimality in terms of attainment of `problem1OptVal`. -/
theorem isProblem1Optimal_iff_feasible_and_eq_optVal [DecidableEq n] [DecidableEq m]
    [MeasurableSpace Ω] (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (P : Measure Ω) (x₀ : Ω → EuclideanSpace ℝ n)
    (hx₀ : HasLaw x₀ (multivariateGaussian spec.initMean spec.initCov) P)
    (π : AffineFeedbackPolicy n m) :
    IsProblem1Optimal sys spec P x₀ π ↔
      Problem1Feasible sys spec P x₀ π ∧
        policyExpectationCost sys spec P x₀ π = problem1OptVal sys spec P x₀ := by
  have hB1 := bddBelow_problem1Cost sys spec P x₀ hx₀
  rw [isProblem1Optimal_iff, problem1OptVal_def]
  refine ⟨fun ⟨hfeas, hmin⟩ => ⟨hfeas, le_antisymm ?_ (csInf_le hB1 ⟨π, hfeas, rfl⟩)⟩,
    fun ⟨hfeas, heq⟩ => ⟨hfeas, fun π' hfeas' => heq ▸ csInf_le hB1 ⟨π', hfeas', rfl⟩⟩⟩
  exact le_csInf ⟨_, π, hfeas, rfl⟩ fun c ⟨π', hfeas', hc⟩ => hc ▸ hmin π' hfeas'

/-- Characterization of mean-subproblem optimality in terms of attainment of `problem2aOptVal`. -/
theorem isProblem2aOptimal_iff_feasible_and_eq_optVal [DecidableEq n] [DecidableEq m]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (μ : ℕ → EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) :
    IsProblem2aOptimal sys spec μ v ↔
      Problem2aFeasible sys spec μ v ∧ meanCost spec μ v = problem2aOptVal sys spec := by
  have hB2a := bddBelow_problem2aCost sys spec
  rw [isProblem2aOptimal_iff, problem2aOptVal_def]
  refine ⟨fun ⟨hfeas, hmin⟩ => ⟨hfeas, le_antisymm ?_ (csInf_le hB2a ⟨μ, v, hfeas, rfl⟩)⟩,
    fun ⟨hfeas, heq⟩ => ⟨hfeas, fun μ' v' hfeas' => heq ▸ csInf_le hB2a ⟨μ', v', hfeas', rfl⟩⟩⟩
  exact le_csInf ⟨_, μ, v, hfeas, rfl⟩ fun c ⟨μ', v', hfeas', hc⟩ => hc ▸ hmin μ' v' hfeas'

/-- Characterization of covariance-subproblem optimality in terms of attainment of
`problem2bOptVal`. -/
theorem isProblem2bOptimal_iff_feasible_and_eq_optVal
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (Sigma : ℕ → Matrix n n ℝ) (K : ℕ → Matrix m n ℝ) :
    IsProblem2bOptimal sys spec Sigma K ↔
      Problem2bFeasible sys spec Sigma K ∧ covCost spec Sigma K = problem2bOptVal sys spec := by
  have hB2b := bddBelow_problem2bCost sys spec
  rw [isProblem2bOptimal_iff, problem2bOptVal_def]
  refine ⟨fun ⟨hfeas, hmin⟩ => ⟨hfeas, le_antisymm ?_ (csInf_le hB2b ⟨Sigma, K, hfeas, rfl⟩)⟩,
    fun ⟨hfeas, heq⟩ => ⟨hfeas, fun Sigma' K' hfeas' =>
      heq ▸ csInf_le hB2b ⟨Sigma', K', hfeas', rfl⟩⟩⟩
  exact le_csInf ⟨_, Sigma, K, hfeas, rfl⟩ fun c ⟨Sigma', K', hfeas', hc⟩ =>
    hc ▸ hmin Sigma' K' hfeas'

/-- Direct cost-sum characterization of optimality: an affine policy $\pi$ is optimal for the
stochastic problem if and only if it is feasible and its mean and covariance trajectories attain
`problem2aOptVal` and `problem2bOptVal` simultaneously. -/
theorem problem1_optimal_iff_optVal_decomposition [DecidableEq n] [DecidableEq m]
    [MeasurableSpace Ω] (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (P : Measure Ω) (x₀ : Ω → EuclideanSpace ℝ n)
    (hx₀ : HasLaw x₀ (multivariateGaussian spec.initMean spec.initCov) P)
    (π : AffineFeedbackPolicy n m) :
    IsProblem1Optimal sys spec P x₀ π ↔
      Problem1Feasible sys spec P x₀ π ∧
        meanCost spec (meanTrajectory sys spec.initMean π.feedforward) π.feedforward =
          problem2aOptVal sys spec ∧
        covCost spec (covTrajectory sys spec.initCov π.gain) π.gain =
          problem2bOptVal sys spec := by
  rw [problem1_optimal_iff_problem2_optimal sys spec P x₀ hx₀ π,
    isProblem2aOptimal_iff_feasible_and_eq_optVal,
    isProblem2bOptimal_iff_feasible_and_eq_optVal,
    problem1Feasible_iff_problem2 sys spec P x₀ hx₀ π]
  tauto

end SeparationAndOptimality

/-! ### Section 6: Non-Vacuity Benchmark Witness -/

section BenchmarkWitness

/-- Non-vacuity witness on a two-dimensional discrete-time system: `CovarianceSteeringSpec`,
`Problem1Feasible`, `Problem2aFeasible`, `Problem2bFeasible`, and `IsProblem2aOptimal` are jointly
inhabited on a non-degenerate system with distinct initial and terminal mean and covariance. -/
theorem exists_problem1Feasible_and_optimal_mean_fin_two :
    ∃ (sys : LtiSystem (Fin 2) (Fin 2)) (spec : CovarianceSteeringSpec (Fin 2) (Fin 2))
      (P : Measure (EuclideanSpace ℝ (Fin 2)))
      (x₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (π : AffineFeedbackPolicy (Fin 2) (Fin 2)),
      HasLaw x₀ (multivariateGaussian spec.initMean spec.initCov) P ∧
        Problem1Feasible sys spec P x₀ π ∧
        IsProblem2aOptimal sys spec (meanTrajectory sys spec.initMean π.feedforward)
          π.feedforward ∧
        Problem2bFeasible sys spec (covTrajectory sys spec.initCov π.gain) π.gain := by
  let sys : LtiSystem (Fin 2) (Fin 2) := ⟨1, 1⟩
  let μf : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let Sigmaf : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  have hSigmaf : Sigmaf.PosDef := Matrix.PosDef.diagonal fun i => by fin_cases i <;> norm_num
  let spec : CovarianceSteeringSpec (Fin 2) (Fin 2) :=
    { horizon := 1, initMean := 0, initCov := 1, initCov_posDef := Matrix.PosDef.one,
      termMean := μf, termCov := Sigmaf, termCov_posDef := hSigmaf,
      stateWeight := fun _ => 1, stateWeight_posSemidef := fun _ => Matrix.PosSemidef.one,
      ctrlWeight := fun _ => 1, ctrlWeight_posDef := fun _ => Matrix.PosDef.one }
  let K : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => Matrix.diagonal ![1, 2] - 1
  let v : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ => μf
  let π : AffineFeedbackPolicy (Fin 2) (Fin 2) := ⟨K, v⟩
  let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
    multivariateGaussian spec.initMean spec.initCov
  have hx₀ : HasLaw id (multivariateGaussian spec.initMean spec.initCov) P := HasLaw.id
  have hmean : meanTrajectory sys spec.initMean π.feedforward spec.horizon = spec.termMean := by
    change sys.A.toEuclideanLin 0 + sys.B.toEuclideanLin μf = μf; simp [sys]
  have hcov : covTrajectory sys spec.initCov π.gain spec.horizon = spec.termCov := by
    rw [show spec.horizon = 1 from rfl, covTrajectory_succ, covTrajectory_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sys, spec, π, K, Sigmaf]; norm_num
  have h2a := (problem2aFeasible_meanTrajectory_iff sys spec π.feedforward).mpr hmean
  have h2b := (problem2bFeasible_covTrajectory_iff sys spec π.gain).mpr hcov
  have h1 := (problem1Feasible_iff_problem2 sys spec P id hx₀ π).mpr ⟨h2a, h2b⟩
  have h2aOpt : IsProblem2aOptimal sys spec
      (meanTrajectory sys spec.initMean π.feedforward) π.feedforward := by
    refine ⟨h2a, fun μ' v' h2a' => ?_⟩
    have hv0 : v' 0 = μf := by
      have h1' := h2a'.2.2 0 (by simp [spec])
      rw [h2a'.1] at h1'
      simp [sys, spec] at h1'
      exact h1'.symm.trans h2a'.2.1
    have hnonneg : 0 ≤ (μ' 0).ofLp ⬝ᵥ (spec.stateWeight 0 *ᵥ (μ' 0).ofLp) := by
      simpa only [star_trivial] using
        (spec.stateWeight_posSemidef 0).dotProduct_mulVec_nonneg (μ' 0).ofLp
    rw [meanCost_def, meanCost_def, show spec.horizon = 1 from rfl, Finset.sum_range_one,
      Finset.sum_range_one, hv0]
    have hzero : (meanTrajectory sys spec.initMean π.feedforward 0).ofLp ⬝ᵥ
        (spec.stateWeight 0 *ᵥ (meanTrajectory sys spec.initMean π.feedforward 0).ofLp) = 0 := by
      simp [spec]
    rw [hzero, zero_add]
    exact le_add_of_nonneg_left hnonneg
  exact ⟨sys, spec, P, id, π, hx₀, h1, h2aOpt, h2b⟩

/-- Joint optimality witness on a two-dimensional discrete-time system: `CovarianceSteeringSpec`,
`IsProblem1Optimal`, `IsProblem2aOptimal`, and `IsProblem2bOptimal` are jointly inhabited on a
non-degenerate system with distinct initial and terminal mean and covariance. -/
theorem exists_problem1Optimal_fin_two :
    ∃ (sys : LtiSystem (Fin 2) (Fin 2)) (spec : CovarianceSteeringSpec (Fin 2) (Fin 2))
      (P : Measure (EuclideanSpace ℝ (Fin 2)))
      (x₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (π : AffineFeedbackPolicy (Fin 2) (Fin 2)),
      HasLaw x₀ (multivariateGaussian spec.initMean spec.initCov) P ∧
        IsProblem1Optimal sys spec P x₀ π ∧
        IsProblem2aOptimal sys spec (meanTrajectory sys spec.initMean π.feedforward)
          π.feedforward ∧
        IsProblem2bOptimal sys spec (covTrajectory sys spec.initCov π.gain) π.gain := by
  let sys : LtiSystem (Fin 2) (Fin 2) := ⟨1, 1⟩
  let μf : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let Sigmaf : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  have hSigmaf : Sigmaf.PosDef := Matrix.PosDef.diagonal fun i => by fin_cases i <;> norm_num
  let spec : CovarianceSteeringSpec (Fin 2) (Fin 2) :=
    { horizon := 1, initMean := 0, initCov := 1, initCov_posDef := Matrix.PosDef.one,
      termMean := μf, termCov := Sigmaf, termCov_posDef := hSigmaf,
      stateWeight := fun _ => 1, stateWeight_posSemidef := fun _ => Matrix.PosSemidef.one,
      ctrlWeight := fun _ => 1, ctrlWeight_posDef := fun _ => Matrix.PosDef.one }
  let K : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => Matrix.diagonal ![1, 2] - 1
  let v : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ => μf
  let π : AffineFeedbackPolicy (Fin 2) (Fin 2) := ⟨K, v⟩
  let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
    multivariateGaussian spec.initMean spec.initCov
  have hx₀ : HasLaw id (multivariateGaussian spec.initMean spec.initCov) P := HasLaw.id
  have hmean : meanTrajectory sys spec.initMean π.feedforward spec.horizon = spec.termMean := by
    change sys.A.toEuclideanLin 0 + sys.B.toEuclideanLin μf = μf; simp [sys]
  have hcov : covTrajectory sys spec.initCov π.gain spec.horizon = spec.termCov := by
    rw [show spec.horizon = 1 from rfl, covTrajectory_succ, covTrajectory_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sys, spec, π, K, Sigmaf]; norm_num
  have h2a := (problem2aFeasible_meanTrajectory_iff sys spec π.feedforward).mpr hmean
  have h2b := (problem2bFeasible_covTrajectory_iff sys spec π.gain).mpr hcov
  have h2aOpt : IsProblem2aOptimal sys spec
      (meanTrajectory sys spec.initMean π.feedforward) π.feedforward := by
    refine ⟨h2a, fun μ' v' h2a' => ?_⟩
    have hv0 : v' 0 = μf := by
      have h1' := h2a'.2.2 0 (by simp [spec])
      rw [h2a'.1] at h1'
      simp [sys, spec] at h1'
      exact h1'.symm.trans h2a'.2.1
    have hnonneg : 0 ≤ (μ' 0).ofLp ⬝ᵥ (spec.stateWeight 0 *ᵥ (μ' 0).ofLp) := by
      simpa only [star_trivial] using
        (spec.stateWeight_posSemidef 0).dotProduct_mulVec_nonneg (μ' 0).ofLp
    rw [meanCost_def, meanCost_def, show spec.horizon = 1 from rfl, Finset.sum_range_one,
      Finset.sum_range_one, hv0]
    have hzero : (meanTrajectory sys spec.initMean π.feedforward 0).ofLp ⬝ᵥ
        (spec.stateWeight 0 *ᵥ (meanTrajectory sys spec.initMean π.feedforward 0).ofLp) = 0 := by
      simp [spec]
    rw [hzero, zero_add]
    exact le_add_of_nonneg_left hnonneg
  have h2bOpt : IsProblem2bOptimal sys spec
      (covTrajectory sys spec.initCov π.gain) π.gain := by
    refine ⟨h2b, fun Sigma' K' h2b' => ?_⟩
    have hcovCost : covCost spec (covTrajectory sys spec.initCov π.gain) π.gain = 3 := by
      rw [covCost_def, show spec.horizon = 1 from rfl, Finset.sum_range_one, covTrajectory_zero]
      simp only [spec, π, K, Matrix.one_mul, Matrix.mul_one, Matrix.trace, Matrix.diag,
        Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
        Matrix.diagonal_apply, Matrix.one_apply]
      norm_num
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1 + K' 0
    have hMMT : M * Mᵀ = Sigmaf := by
      have h1' := h2b'.2.2 0 (by simp [spec])
      rw [h2b'.1] at h1'
      have h1'' : M * Mᵀ = Sigma' 1 := by simpa [M, sys, spec] using h1'.symm
      exact h1''.trans h2b'.2.1
    have h00 : M 0 0 * M 0 0 + M 0 1 * M 0 1 = 1 := by
      have h := congrFun (congrFun hMMT 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Sigmaf] using h
    have h11 : M 1 0 * M 1 0 + M 1 1 * M 1 1 = 4 := by
      have h := congrFun (congrFun hMMT 1) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Sigmaf] using h
    have hK0 : K' 0 = M - 1 := by simp [M]
    have hcost' : covCost spec Sigma' K' =
        2 + ((M 0 0 - 1) ^ 2 + (M 0 1) ^ 2 + (M 1 0) ^ 2 + (M 1 1 - 1) ^ 2) := by
      rw [covCost_def, show spec.horizon = 1 from rfl, Finset.sum_range_one, h2b'.1, hK0]
      simp only [spec, Matrix.one_mul, Matrix.mul_one, Matrix.trace, Matrix.diag,
        Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
        Matrix.one_apply]
      norm_num
      ring
    rw [hcovCost, hcost']
    nlinarith [sq_nonneg (M 0 0 - 1), sq_nonneg (M 0 1), sq_nonneg (M 1 0),
      sq_nonneg (M 1 1 - 2)]
  have h1Opt : IsProblem1Optimal sys spec P id π :=
    isProblem1Optimal_mk_of_isProblem2Optimal sys spec P id hx₀ h2aOpt h2bOpt
  exact ⟨sys, spec, P, id, π, hx₀, h1Opt, h2aOpt, h2bOpt⟩

end BenchmarkWitness

end Papers.arxiv_2303_17675
