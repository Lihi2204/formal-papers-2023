module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathanael Bosch, Philipp Hennig, Filip
   Tronarp, "Probabilistic Exponential Integrators", arXiv:2305.14978,
   https://arxiv.org/abs/2305.14978v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RosenbrockLinearization
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Papers.arxiv_2305_14978.IOUPTransition

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Probabilistic Exponential Rosenbrock-Type Methods and Discretized PDE/ODE Models

Complete formalization in Lean with standard axioms of the probabilistic exponential
Rosenbrock-type ODE solver and the three benchmark initial-value problems in Bosch, Hennig, and
Tronarp (*Probabilistic Exponential Integrators*, `arXiv:2305.14978v2`): local linearization
around the filtering mean $E_0 \mu_n$, step-dependent IOUP rate updates $L_n = J_n$, default `EK1`
Rosenbrock steps and multi-step runs, vanishing spatial Fréchet derivative of the Rosenbrock
remainder at the linearization point, exact reduction to fixed-rate probabilistic exponential
integrators on affine vector fields, covariance positive semidefiniteness preservation, the
one-dimensional logistic ODE with varying carrying capacity $K$, and method-of-lines finite
difference discretizations of the viscous Burgers equation and the Fisher–KPP reaction-diffusion
model.

## Main declarations

- `Papers.arxiv_2305_14978.rosenbrockLinearizationPoint`,
  `Papers.arxiv_2305_14978.rosenbrockLocalJacobian`,
  `Papers.arxiv_2305_14978.rosenbrockRemainder`,
  `Papers.arxiv_2305_14978.peiRosenbrockStep`,
  `Papers.arxiv_2305_14978.peiRosenbrockEk1Step`,
  `Papers.arxiv_2305_14978.peiRosenbrockRun`,
  `Papers.arxiv_2305_14978.peiRosenbrockEk1Run`,
  `Papers.arxiv_2305_14978.semilinearField_rosenbrock_eq`,
  `Papers.arxiv_2305_14978.fderiv_rosenbrockRemainder_self_eq_zero`,
  `Papers.arxiv_2305_14978.peiRosenbrockStep_eq_peiStep_of_affine`,
  `Papers.arxiv_2305_14978.posSemidef_peiRosenbrockStep_snd`,
  `Papers.arxiv_2305_14978.exists_peiRosenbrockEk1_step_witness`: probabilistic exponential
  Rosenbrock-type linearization, step and filter recursion, exact local semilinear splitting,
  vanishing remainder differential at the linearization point, exact reduction on affine ODEs,
  posterior covariance positive semidefiniteness, and an unconditional non-degenerate `EK1`
  Rosenbrock step witness on the nonlinear logistic ODE.
- `Papers.arxiv_2305_14978.logisticLinearRate`, `Papers.arxiv_2305_14978.logisticNonlinear`,
  `Papers.arxiv_2305_14978.logisticField`, `Papers.arxiv_2305_14978.logisticExactSolution`,
  `Papers.arxiv_2305_14978.logisticExactSolution_zero`,
  `Papers.arxiv_2305_14978.hasDerivAt_logisticExactSolution`,
  `Papers.arxiv_2305_14978.ek1Jacobian_logisticField`,
  `Papers.arxiv_2305_14978.tendsto_logisticNonlinear_atTop`: scalar logistic IVP with carrying
  capacity $K$, closed-form solution, exact `EK1` Jacobian, and linear-decay limit as
  $K \to \infty$.
- `Papers.arxiv_2305_14978.burgersGridSize`, `Papers.arxiv_2305_14978.burgersDiffusion`,
  `Papers.arxiv_2305_14978.burgersTimeSpan`,
  `Papers.arxiv_2305_14978.burgersDiscreteLaplacian`,
  `Papers.arxiv_2305_14978.isSymm_burgersDiscreteLaplacian`,
  `Papers.arxiv_2305_14978.posSemidef_neg_burgersDiscreteLaplacian`,
  `Papers.arxiv_2305_14978.burgersAdvection`,
  `Papers.arxiv_2305_14978.burgersSemilinearField`,
  `Papers.arxiv_2305_14978.burgersInitialCondition`: method-of-lines discretization of Burgers'
  equation with zero-Dirichlet Laplacian, symmetric negative semidefiniteness, finite-difference
  advection, and boundary-vanishing initial profile.
- `Papers.arxiv_2305_14978.reactionDiffusionGridSize`,
  `Papers.arxiv_2305_14978.reactionDiffusionDiffusion`,
  `Papers.arxiv_2305_14978.reactionDiffusionTimeSpan`,
  `Papers.arxiv_2305_14978.neumannDiscreteLaplacian`,
  `Papers.arxiv_2305_14978.isSymm_neumannDiscreteLaplacian`,
  `Papers.arxiv_2305_14978.neumannDiscreteLaplacian_mulVec_const`,
  `Papers.arxiv_2305_14978.posSemidef_neg_neumannDiscreteLaplacian`,
  `Papers.arxiv_2305_14978.logisticReaction`,
  `Papers.arxiv_2305_14978.reactionDiffusionSemilinearField`,
  `Papers.arxiv_2305_14978.reactionDiffusionInitialCondition`,
  `Papers.arxiv_2305_14978.reactionDiffusionSemilinearField_const_zero`,
  `Papers.arxiv_2305_14978.reactionDiffusionSemilinearField_const_one`: method-of-lines
  discretization of the Fisher–KPP reaction-diffusion PDE with zero-Neumann Laplacian, summation
  by parts positive semidefiniteness, exact constant steady states, and bounded initial profile.

## Source correspondence

- `paper.tex` (`arXiv:2305.14978v2`):
  - `\label{sec:rosenbrock}`, `\label{eq:rosenbrock-ivp}`:
    `rosenbrockLinearizationPoint`, `rosenbrockLocalJacobian`, `rosenbrockRemainder`,
    `peiRosenbrockStep`, `peiRosenbrockEk1Step`, `peiRosenbrockRun`, `peiRosenbrockEk1Run`,
    `semilinearField_rosenbrock_eq`, `fderiv_rosenbrockRemainder_self_eq_zero`,
    `peiRosenbrockStep_eq_peiStep_of_affine`, `posSemidef_peiRosenbrockStep_snd`,
    `exists_peiRosenbrockEk1_step_witness`.
  - `\label{sec:experiments:logistic}`:
    `logisticLinearRate`, `logisticNonlinear`, `logisticField`, `logisticExactSolution`,
    `logisticExactSolution_zero`, `hasDerivAt_logisticExactSolution`,
    `ek1Jacobian_logisticField`, `tendsto_logisticNonlinear_atTop`.
  - `\label{sec:experiments:burgers}`, `\label{eq:burgers-pde}`:
    `burgersGridSize`, `burgersDiffusion`, `burgersTimeSpan`, `burgersDiscreteLaplacian`,
    `burgersAdvection`, `burgersSemilinearField`, `burgersInitialCondition`.
  - `\label{sec:experiments:reaction-diffusion}`, `\label{eq:reaction-diffusion-pde}`:
    `reactionDiffusionGridSize`, `reactionDiffusionDiffusion`, `reactionDiffusionTimeSpan`,
    `neumannDiscreteLaplacian`, `logisticReaction`, `reactionDiffusionSemilinearField`,
    `reactionDiffusionInitialCondition`.
- `appendix.tex` (`arXiv:2305.14978v2`):
  - `\label{appendix:experiments}`, `\label{eq:burgers-ode}`:
    `burgersDiscreteLaplacian_apply`, `isSymm_burgersDiscreteLaplacian`,
    `posSemidef_neg_burgersDiscreteLaplacian`, `burgersAdvection_apply`,
    `burgersInitialCondition_zero`, `burgersInitialCondition_one`,
    `neumannDiscreteLaplacian_apply`, `isSymm_neumannDiscreteLaplacian`,
    `neumannDiscreteLaplacian_mulVec_const`, `posSemidef_neg_neumannDiscreteLaplacian`,
    `reactionDiffusionSemilinearField_const_zero`, `reactionDiffusionSemilinearField_const_one`,
    `reactionDiffusionInitialCondition_pos`, `reactionDiffusionInitialCondition_lt_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped Matrix Topology

namespace Papers.arxiv_2305_14978

/-! ### 1. Probabilistic Exponential Rosenbrock-Type Methods -/

section RosenbrockMethods

section RosenbrockLinearization

variable {ι : Type*} [Fintype ι]

/-- Local Rosenbrock linearization point $\hat{y}_n = E_0 \mu_n \in \mathbb{R}^\iota$ extracted
from the current filtering state mean $\mu_n$. -/
def rosenbrockLinearizationPoint [DecidableEq ι] {q : ℕ} (μ : Fin (q + 1) × ι → ℝ) : ι → ℝ :=
  selectMatrix q 0 *ᵥ μ

/-- Definitional unfolding of `rosenbrockLinearizationPoint`. -/
theorem rosenbrockLinearizationPoint_def [DecidableEq ι] {q : ℕ} (μ : Fin (q + 1) × ι → ℝ) :
    rosenbrockLinearizationPoint μ = selectMatrix q 0 *ᵥ μ := rfl

@[simp, grind =]
theorem rosenbrockLinearizationPoint_apply [DecidableEq ι] {q : ℕ} (μ : Fin (q + 1) × ι → ℝ)
    (i : ι) :
    rosenbrockLinearizationPoint μ i = μ (0, i) := by
  simp [rosenbrockLinearizationPoint_def]

/-- Local spatial Jacobian $J_n = \partial_y f(E_0 \mu_n, t_n)$ of the vector field $f$ evaluated
at the current filtering mean $E_0 \mu_n$ and time $t_n$. -/
noncomputable def rosenbrockLocalJacobian [DecidableEq ι] {q : ℕ}
    (f : (ι → ℝ) → ℝ → (ι → ℝ)) (μ : Fin (q + 1) × ι → ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  ek1Jacobian f (rosenbrockLinearizationPoint μ) t

/-- Definitional unfolding of `rosenbrockLocalJacobian`. -/
theorem rosenbrockLocalJacobian_def [DecidableEq ι] {q : ℕ}
    (f : (ι → ℝ) → ℝ → (ι → ℝ)) (μ : Fin (q + 1) × ι → ℝ) (t : ℝ) :
    rosenbrockLocalJacobian f μ t = ek1Jacobian f (rosenbrockLinearizationPoint μ) t := rfl

@[simp, grind =]
theorem rosenbrockLocalJacobian_apply [DecidableEq ι] {q : ℕ}
    (f : (ι → ℝ) → ℝ → (ι → ℝ)) (μ : Fin (q + 1) × ι → ℝ) (t : ℝ) (i j : ι) :
    rosenbrockLocalJacobian f μ t i j =
      ek1Jacobian f (rosenbrockLinearizationPoint μ) t i j := rfl

/-- Local Rosenbrock nonlinear remainder $N_n(y, t) = f(y, t) - J_n y$ obtained by subtracting the
linearized drift $J_n y$ from $f(y, t)$. -/
def rosenbrockRemainder (f : (ι → ℝ) → ℝ → (ι → ℝ)) (J : Matrix ι ι ℝ) (y : ι → ℝ) (t : ℝ) :
    ι → ℝ :=
  f y t - J *ᵥ y

/-- Definitional unfolding of `rosenbrockRemainder`. -/
theorem rosenbrockRemainder_def (f : (ι → ℝ) → ℝ → (ι → ℝ)) (J : Matrix ι ι ℝ) (y : ι → ℝ)
    (t : ℝ) :
    rosenbrockRemainder f J y t = f y t - J *ᵥ y := rfl

@[simp, grind =]
theorem rosenbrockRemainder_apply (f : (ι → ℝ) → ℝ → (ι → ℝ)) (J : Matrix ι ι ℝ) (y : ι → ℝ)
    (t : ℝ) (i : ι) :
    rosenbrockRemainder f J y t i = f y t i - (J *ᵥ y) i := rfl

/-- **Exact Local Semilinear Reformulation**: for every matrix
$J \in \mathbb{R}^{\iota \times \iota}$, the semilinear vector field with linear rate $J$ and
Rosenbrock remainder `rosenbrockRemainder f J` recovers $f(y, t)$ identically. -/
theorem semilinearField_rosenbrock_eq (f : (ι → ℝ) → ℝ → (ι → ℝ)) (J : Matrix ι ι ℝ)
    (y : ι → ℝ) (t : ℝ) :
    semilinearField J (rosenbrockRemainder f J) y t = f y t := by
  ext i
  rw [semilinearField_apply, rosenbrockRemainder_apply]
  ring

/-- **Vanishing Fréchet Derivative of the Rosenbrock Remainder at the Linearization Point**: when
$x \mapsto f(x, t_n)$ is differentiable at $y_n = E_0 \mu_n$, the spatial Fréchet derivative of
`rosenbrockRemainder f (rosenbrockLocalJacobian f μₙ tₙ) · tₙ` at $y_n$ is identically zero. -/
theorem fderiv_rosenbrockRemainder_self_eq_zero [DecidableEq ι] {q : ℕ}
    {f : (ι → ℝ) → ℝ → (ι → ℝ)} {μₙ : Fin (q + 1) × ι → ℝ} {tₙ : ℝ}
    (hf : DifferentiableAt ℝ (fun x ↦ f x tₙ) (rosenbrockLinearizationPoint μₙ)) :
    fderiv ℝ (fun x ↦ rosenbrockRemainder f (rosenbrockLocalJacobian f μₙ tₙ) x tₙ)
      (rosenbrockLinearizationPoint μₙ) = 0 := by
  have hfun : (fun x ↦ rosenbrockRemainder f (rosenbrockLocalJacobian f μₙ tₙ) x tₙ) =
      ODE.rosenbrockRemainder (fun x ↦ f x tₙ) (rosenbrockLinearizationPoint μₙ) := by
    ext x i
    rw [rosenbrockRemainder_apply, ODE.rosenbrockRemainder_def, Pi.sub_apply,
      rosenbrockLocalJacobian_def, ek1Jacobian_mulVec hf x, ODE.rosenbrockJacobian_def]
  rw [hfun]
  exact ODE.fderiv_rosenbrockRemainder_self hf

end RosenbrockLinearization

section RosenbrockSteps

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-step probabilistic exponential Rosenbrock-type transition: evaluates the local Jacobian
$J_n = \partial_y f(E_0 \mu_n, t_{\mathrm{curr}})$ at the current filtering mean and executes one
probabilistic exponential integrator step with IOUP rate $L_n = J_n$ and remainder
$N_n(y, t) = f(y, t) - J_n y$. -/
noncomputable def peiRosenbrockStep {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (κ h : ℝ) (jac : (ι → ℝ) → ℝ → Matrix ι ι ℝ) (tCurr tNext : ℝ)
    (state : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ :=
  let Jₙ := rosenbrockLocalJacobian f state.1 tCurr
  peiStep hq Jₙ (rosenbrockRemainder f Jₙ) κ h jac tNext state

/-- Definitional unfolding of `peiRosenbrockStep`. -/
theorem peiRosenbrockStep_def {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (κ h : ℝ) (jac : (ι → ℝ) → ℝ → Matrix ι ι ℝ) (tCurr tNext : ℝ)
    (state : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    peiRosenbrockStep hq f κ h jac tCurr tNext state =
      let Jₙ := rosenbrockLocalJacobian f state.1 tCurr
      peiStep hq Jₙ (rosenbrockRemainder f Jₙ) κ h jac tNext state := rfl

/-- Default single-step probabilistic exponential Rosenbrock-type integrator using exact `EK1`
information-operator linearization (`jac = ek1Jacobian f`). -/
noncomputable def peiRosenbrockEk1Step {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (κ h : ℝ) (tCurr tNext : ℝ)
    (state : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ :=
  peiRosenbrockStep hq f κ h (ek1Jacobian f) tCurr tNext state

/-- Definitional unfolding of `peiRosenbrockEk1Step`. -/
theorem peiRosenbrockEk1Step_def {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (κ h : ℝ) (tCurr tNext : ℝ)
    (state : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    peiRosenbrockEk1Step hq f κ h tCurr tNext state =
      peiRosenbrockStep hq f κ h (ek1Jacobian f) tCurr tNext state := rfl

/-- Multi-step probabilistic exponential Rosenbrock-type solver recursion over a discrete time grid
`t : ℕ → ℝ` starting from `init = (μ₀, P₀)`, re-linearizing and re-discretizing the IOUP prior at
every step. -/
noncomputable def peiRosenbrockRun {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (κ : ℝ) (jac : (ι → ℝ) → ℝ → Matrix ι ι ℝ) (t : ℕ → ℝ)
    (init : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    ℕ → (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ
  | 0 => init
  | n + 1 =>
      peiRosenbrockStep hq f κ (t (n + 1) - t n) jac (t n) (t (n + 1))
        (peiRosenbrockRun hq f κ jac t init n)

/-- Recursor characterization of `peiRosenbrockRun`. -/
theorem peiRosenbrockRun_def {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (κ : ℝ) (jac : (ι → ℝ) → ℝ → Matrix ι ι ℝ) (t : ℕ → ℝ)
    (init : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    peiRosenbrockRun hq f κ jac t init =
      Nat.rec init fun n st ↦
        peiRosenbrockStep hq f κ (t (n + 1) - t n) jac (t n) (t (n + 1)) st := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp [peiRosenbrockRun, ih]

@[simp, grind =]
theorem peiRosenbrockRun_zero {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (κ : ℝ) (jac : (ι → ℝ) → ℝ → Matrix ι ι ℝ) (t : ℕ → ℝ)
    (init : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    peiRosenbrockRun hq f κ jac t init 0 = init := rfl

@[simp, grind =]
theorem peiRosenbrockRun_succ {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (κ : ℝ) (jac : (ι → ℝ) → ℝ → Matrix ι ι ℝ) (t : ℕ → ℝ)
    (init : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) (n : ℕ) :
    peiRosenbrockRun hq f κ jac t init (n + 1) =
      peiRosenbrockStep hq f κ (t (n + 1) - t n) jac (t n) (t (n + 1))
        (peiRosenbrockRun hq f κ jac t init n) := rfl

/-- Default multi-step probabilistic exponential Rosenbrock-type solver pass using exact `EK1`
linearization (`jac = ek1Jacobian f`). -/
noncomputable def peiRosenbrockEk1Run {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (κ : ℝ) (t : ℕ → ℝ)
    (init : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    ℕ → (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ :=
  peiRosenbrockRun hq f κ (ek1Jacobian f) t init

/-- Definitional unfolding of `peiRosenbrockEk1Run`. -/
theorem peiRosenbrockEk1Run_def {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (κ : ℝ) (t : ℕ → ℝ)
    (init : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    peiRosenbrockEk1Run hq f κ t init = peiRosenbrockRun hq f κ (ek1Jacobian f) t init := rfl

@[simp, grind =]
theorem peiRosenbrockEk1Run_zero {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (κ : ℝ) (t : ℕ → ℝ)
    (init : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    peiRosenbrockEk1Run hq f κ t init 0 = init := rfl

@[simp, grind =]
theorem peiRosenbrockEk1Run_succ {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (κ : ℝ) (t : ℕ → ℝ)
    (init : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) (n : ℕ) :
    peiRosenbrockEk1Run hq f κ t init (n + 1) =
      peiRosenbrockEk1Step hq f κ (t (n + 1) - t n) (t n) (t (n + 1))
        (peiRosenbrockEk1Run hq f κ t init n) := rfl

private theorem ek1Jacobian_of_affine {f : (ι → ℝ) → ℝ → (ι → ℝ)} {L : Matrix ι ι ℝ}
    {g : ℝ → ι → ℝ} (hf : ∀ y s, f y s = L *ᵥ y + g s) (y : ι → ℝ) (t : ℝ) :
    ek1Jacobian f y t = L := by
  let Lclm : (ι → ℝ) →L[ℝ] (ι → ℝ) := (Matrix.mulVecLin L).toContinuousLinearMap
  have hfun : (fun x ↦ f x t) = fun x ↦ Lclm x + g t := funext fun x ↦ hf x t
  have hfd : HasFDerivAt (fun x ↦ f x t) Lclm y := by
    rw [hfun]
    exact Lclm.hasFDerivAt.add_const (g t)
  ext i j
  have hcol := congr_fun (ek1Jacobian_mulVec hfd.differentiableAt (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, hfd.fderiv] at hcol
  simpa [Lclm, Matrix.mulVec_single_one, Matrix.col_apply] using hcol

/-- **Exact Affine Reduction of Probabilistic Exponential Rosenbrock Steps**: whenever the ODE
right-hand side is affine in the state, $f(y, t) = L y + g(t)$, the local Rosenbrock Jacobian
equals $L$ everywhere and `peiRosenbrockStep` coincides identically with the fixed-rate
probabilistic exponential integrator step `peiStep hq L (fun _ s ↦ g s)`. -/
theorem peiRosenbrockStep_eq_peiStep_of_affine {q : ℕ} (hq : 1 ≤ q)
    {f : (ι → ℝ) → ℝ → (ι → ℝ)} {L : Matrix ι ι ℝ} {g : ℝ → ι → ℝ}
    (hf : ∀ y s, f y s = L *ᵥ y + g s) (κ h : ℝ)
    (jac : (ι → ℝ) → ℝ → Matrix ι ι ℝ) (tCurr tNext : ℝ)
    (state : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    rosenbrockLocalJacobian f state.1 tCurr = L ∧
      peiRosenbrockStep hq f κ h jac tCurr tNext state =
        peiStep hq L (fun _ s ↦ g s) κ h jac tNext state := by
  have hJ : rosenbrockLocalJacobian f state.1 tCurr = L := by
    rw [rosenbrockLocalJacobian_def]
    exact ek1Jacobian_of_affine hf _ tCurr
  have hrem : rosenbrockRemainder f L = fun _ s ↦ g s := by
    funext y s
    ext i
    rw [rosenbrockRemainder_apply, hf y s, Pi.add_apply]
    ring
  refine ⟨hJ, ?_⟩
  rw [peiRosenbrockStep_def]
  dsimp only
  rw [hJ, hrem]

/-- **Posterior Covariance Positive Semidefiniteness for Rosenbrock Steps**: for any nonnegative
step size $h \ge 0$ and positive semidefinite prior covariance `state.2`, if the innovation
covariance at the predicted state is invertible, then the posterior covariance produced by
`peiRosenbrockStep` is positive semidefinite. -/
theorem posSemidef_peiRosenbrockStep_snd {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (κ : ℝ) {h : ℝ} (hh : 0 ≤ h) (jac : (ι → ℝ) → ℝ → Matrix ι ι ℝ) (tCurr tNext : ℝ)
    {state : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ}
    (hP : state.2.PosSemidef)
    (hS :
      let Jₙ := rosenbrockLocalJacobian f state.1 tCurr
      let Φₙ := ltiTransition (ioupDrift q Jₙ) h
      let Qₙ := ltiNoiseCov (ioupDrift q Jₙ) (ioupDiffusion q) h
      let Ppred := ekfPredictCov Φₙ Qₙ κ state.2
      let μPred := ekfPredictMean Φₙ state.1
      let Hₙ := ekfObsMatrix hq (jac (selectMatrix q 0 *ᵥ μPred) tNext)
      IsUnit (ekfInnovCov Hₙ Ppred)) :
    (peiRosenbrockStep hq f κ h jac tCurr tNext state).2.PosSemidef := by
  dsimp only at hS
  rw [peiRosenbrockStep_def]
  dsimp only
  rw [peiStep_def]
  have hQ : (ltiNoiseCov (ioupDrift q (rosenbrockLocalJacobian f state.1 tCurr))
      (ioupDiffusion q) h).PosSemidef := posSemidef_ltiNoiseCov _ _ hh
  have hPpred := posSemidef_ekfPredictCov
    (ltiTransition (ioupDrift q (rosenbrockLocalJacobian f state.1 tCurr)) h) κ hQ hP
  exact posSemidef_ekfCorrectCov hPpred hS

end RosenbrockSteps

end RosenbrockMethods

/-! ### 2. Experiment 1: Logistic ODE with Varying Non-Linearity -/

section LogisticExperiment

/-- Linear decay rate $r = -1$ of the scalar logistic benchmark problem. -/
def logisticLinearRate : Matrix (Fin 1) (Fin 1) ℝ := -1

/-- Definitional unfolding of `logisticLinearRate`. -/
theorem logisticLinearRate_def : logisticLinearRate = -1 := rfl

@[simp, grind =]
theorem logisticLinearRate_apply (i j : Fin 1) : logisticLinearRate i j = -1 := by
  rw [logisticLinearRate_def, Subsingleton.elim i j, Matrix.neg_apply, Matrix.one_apply_eq]

/-- Nonlinear quadratic carrying-capacity term $N_K(y, t) = \frac{1}{K} y^2$ of the scalar
logistic ODE. -/
noncomputable def logisticNonlinear (K : ℝ) (y : Fin 1 → ℝ) (_t : ℝ) : Fin 1 → ℝ :=
  fun i ↦ (1 / K) * (y i) ^ 2

/-- Definitional unfolding of `logisticNonlinear`. -/
theorem logisticNonlinear_def (K : ℝ) (y : Fin 1 → ℝ) (t : ℝ) :
    logisticNonlinear K y t = fun i ↦ (1 / K) * (y i) ^ 2 := rfl

@[simp, grind =]
theorem logisticNonlinear_apply (K : ℝ) (y : Fin 1 → ℝ) (t : ℝ) (i : Fin 1) :
    logisticNonlinear K y t i = (1 / K) * (y i) ^ 2 := rfl

/-- Semilinear right-hand side $f_K(y, t) = -y + \frac{1}{K} y^2$ of the logistic ODE with
carrying capacity $K$. -/
noncomputable def logisticField (K : ℝ) : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) :=
  semilinearField logisticLinearRate (logisticNonlinear K)

/-- Definitional unfolding of `logisticField`. -/
theorem logisticField_def (K : ℝ) :
    logisticField K = semilinearField logisticLinearRate (logisticNonlinear K) := rfl

@[simp, grind =]
theorem logisticField_apply (K : ℝ) (y : Fin 1 → ℝ) (t : ℝ) (i : Fin 1) :
    logisticField K y t i = -y i + (1 / K) * (y i) ^ 2 := by
  rw [logisticField_def, semilinearField_apply, logisticNonlinear_apply, Matrix.mulVec, dotProduct]
  simp [logisticLinearRate_apply, Subsingleton.elim 0 i]

/-- Closed-form analytical solution $y(t) = \bigl(\frac{1}{K} + (1 - \frac{1}{K}) e^t\bigr)^{-1}$
of the logistic initial-value problem $\dot{y} = -y + \frac{1}{K} y^2$, $y(0) = 1$. -/
noncomputable def logisticExactSolution (K t : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ 1 / (1 / K + (1 - 1 / K) * Real.exp t)

/-- Definitional unfolding of `logisticExactSolution`. -/
theorem logisticExactSolution_def (K t : ℝ) :
    logisticExactSolution K t = fun _ ↦ 1 / (1 / K + (1 - 1 / K) * Real.exp t) := rfl

@[simp, grind =]
theorem logisticExactSolution_apply (K t : ℝ) (i : Fin 1) :
    logisticExactSolution K t i = 1 / (1 / K + (1 - 1 / K) * Real.exp t) := rfl

/-- Initial value `logisticExactSolution K 0 = fun _ ↦ 1`. -/
theorem logisticExactSolution_zero (K : ℝ) :
    logisticExactSolution K 0 = fun _ ↦ 1 := by
  ext i
  rw [logisticExactSolution_apply, Real.exp_zero, mul_one, add_sub_cancel, div_one]

/-- **Exact Differential Equation Verification for `logisticExactSolution`**: at every time
$t \in \mathbb{R}$ where the denominator $1 / K + (1 - 1 / K) e^t$ is nonzero,
`logisticExactSolution K` solves $\dot{y}(t) = -y(t) + \frac{1}{K} y(t)^2$. -/
theorem hasDerivAt_logisticExactSolution (K t : ℝ)
    (hD : 1 / K + (1 - 1 / K) * Real.exp t ≠ 0) :
    HasDerivAt (logisticExactSolution K) (logisticField K (logisticExactSolution K t) t) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ 1 / K + (1 - 1 / K) * Real.exp s)
      ((1 - 1 / K) * Real.exp t) t := by
    simpa using ((Real.hasDerivAt_exp t).const_mul (1 - 1 / K)).const_add (1 / K)
  have hinv : HasDerivAt (fun s : ℝ ↦ (1 / K + (1 - 1 / K) * Real.exp s)⁻¹)
      (-((1 - 1 / K) * Real.exp t) / (1 / K + (1 - 1 / K) * Real.exp t) ^ 2) t :=
    hexp.inv hD
  let lift : ℝ →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ
  have hcomp : HasDerivAt (fun s : ℝ ↦ lift ((1 / K + (1 - 1 / K) * Real.exp s)⁻¹))
      (lift (-((1 - 1 / K) * Real.exp t) / (1 / K + (1 - 1 / K) * Real.exp t) ^ 2)) t :=
    lift.hasFDerivAt.comp_hasDerivAt t hinv
  have hfun : (fun s : ℝ ↦ lift ((1 / K + (1 - 1 / K) * Real.exp s)⁻¹)) =
      logisticExactSolution K := by
    ext s i
    simp [lift, logisticExactSolution_apply, one_div]
  rw [hfun] at hcomp
  refine hcomp.congr_deriv ?_
  ext i
  change -((1 - 1 / K) * Real.exp t) / (1 / K + (1 - 1 / K) * Real.exp t) ^ 2 =
    logisticField K (logisticExactSolution K t) t i
  rw [logisticField_apply, logisticExactSolution_apply]
  field_simp [hD]
  ring

/-- For every carrying capacity $K \ge 1$, the denominator $1 / K + (1 - 1 / K) e^t$ is strictly
positive for all $t \in \mathbb{R}$, so `logisticExactSolution K` is a global classical solution
on $\mathbb{R}$. -/
theorem hasDerivAt_logisticExactSolution_of_one_le {K : ℝ} (hK : 1 ≤ K) (t : ℝ) :
    HasDerivAt (logisticExactSolution K) (logisticField K (logisticExactSolution K t) t) t := by
  have hK_pos : 0 < K := by linarith
  have h1 : 0 < 1 / K := one_div_pos.mpr hK_pos
  have h2 : 0 ≤ 1 - 1 / K := sub_nonneg.mpr ((div_le_one hK_pos).mpr hK)
  have hpos : 0 < 1 / K + (1 - 1 / K) * Real.exp t := by
    linarith [mul_nonneg h2 (Real.exp_pos t).le]
  exact hasDerivAt_logisticExactSolution K t hpos.ne'

/-- **Exact `EK1` Jacobian of the Logistic Vector Field**:
$\partial_y f_K(y, t)_{0, 0} = -1 + \frac{2}{K} y_0$. -/
theorem ek1Jacobian_logisticField (K : ℝ) (y : Fin 1 → ℝ) (t : ℝ) :
    ek1Jacobian (logisticField K) y t 0 0 = -1 + (2 / K) * y 0 := by
  rw [ek1Jacobian_apply]
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 1)
  have hp : HasFDerivAt (fun x : Fin 1 → ℝ ↦ x 0) p0 y := hasFDerivAt_apply (0 : Fin 1) y
  have hsq : HasFDerivAt (fun x : Fin 1 → ℝ ↦ (x 0) ^ 2) ((2 * y 0) • p0) y := by
    have hmul : HasFDerivAt (fun x : Fin 1 → ℝ ↦ x 0 * x 0) (y 0 • p0 + y 0 • p0) y := hp.mul hp
    have hsq_eq : (fun x : Fin 1 → ℝ ↦ x 0 * x 0) = fun x ↦ (x 0) ^ 2 := funext fun x ↦ (sq _).symm
    rw [hsq_eq] at hmul
    refine hmul.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hfd : HasFDerivAt (fun x : Fin 1 → ℝ ↦ logisticField K x t 0)
      (-p0 + (1 / K) • ((2 * y 0) • p0)) y := by
    have hfun : (fun x : Fin 1 → ℝ ↦ logisticField K x t 0) =
        fun x ↦ -x 0 + (1 / K) * (x 0) ^ 2 := funext fun x ↦ logisticField_apply K x t 0
    rw [hfun]
    exact hp.neg.add (hsq.const_mul (1 / K))
  rw [hfd.fderiv]
  simp only [p0, add_apply, neg_apply, smul_apply, ContinuousLinearMap.proj_apply,
    Pi.single_eq_same, smul_eq_mul]
  ring

/-- **Linear-Decay Limit as $K \to \infty$**: for every fixed state $y$ and time $t$, the
nonlinear logistic remainder `logisticNonlinear K y t` converges to $0$ as $K \to \infty$. -/
theorem tendsto_logisticNonlinear_atTop (y : Fin 1 → ℝ) (t : ℝ) :
    Tendsto (fun K : ℝ ↦ logisticNonlinear K y t) atTop (nhds 0) := by
  rw [tendsto_pi_nhds]
  intro i
  have hlim : Tendsto (fun K : ℝ ↦ (1 / K) * (y i) ^ 2) atTop (nhds (0 * (y i) ^ 2)) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.mul_const ((y i) ^ 2)
  simpa only [logisticNonlinear_apply, Pi.zero_apply, zero_mul] using hlim

/-- **Non-Degenerate Intended-Domain Witness for `peiRosenbrockEk1Step`**: on the nonlinear
logistic ODE $f_{10}(y, t) = -y + \frac{1}{10} y^2$ with order $q = 1$, initial filtering mean
$\mu_0 = (1, -9/10)$, positive definite prior covariance $P_0 = I$, $\kappa = 1$, step size
$h = 1$, and times $t_{\mathrm{curr}} = 0$, $t_{\mathrm{next}} = 1$: the local Rosenbrock
Jacobian is nonzero (in fact $-4/5$), the spatial Fréchet derivative of the Rosenbrock remainder
vanishes at the linearization point, $P_0$ is positive semidefinite, the `EK1` innovation
covariance is invertible, and the posterior covariance produced by `peiRosenbrockEk1Step` is
positive semidefinite. -/
theorem exists_peiRosenbrockEk1_step_witness :
    let f := logisticField 10
    let μ₀ : Fin 2 × Fin 1 → ℝ := fun x ↦ if x.1 = 0 then 1 else -9 / 10
    let P₀ : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := 1
    let Jₙ := rosenbrockLocalJacobian f μ₀ 0
    let Φₙ := ltiTransition (ioupDrift 1 Jₙ) 1
    let Qₙ := ltiNoiseCov (ioupDrift 1 Jₙ) (ioupDiffusion 1) 1
    let Ppred := ekfPredictCov Φₙ Qₙ 1 P₀
    let μPred := ekfPredictMean Φₙ μ₀
    let Hₙ := ekfObsMatrix le_rfl (ek1Jacobian f (selectMatrix 1 0 *ᵥ μPred) 1)
    Jₙ ≠ 0 ∧
      fderiv ℝ (fun x ↦ rosenbrockRemainder f Jₙ x 0) (rosenbrockLinearizationPoint μ₀) = 0 ∧
      P₀.PosSemidef ∧
      IsUnit (ekfInnovCov Hₙ Ppred) ∧
      (peiRosenbrockEk1Step le_rfl f 1 1 0 1 (μ₀, P₀)).2.PosSemidef := by
  intro f μ₀ P₀ Jₙ Φₙ Qₙ Ppred μPred Hₙ
  have hJ00 : Jₙ 0 0 = -4 / 5 := by
    change rosenbrockLocalJacobian (logisticField 10) μ₀ 0 0 0 = -4 / 5
    rw [rosenbrockLocalJacobian_apply, ek1Jacobian_logisticField,
      rosenbrockLinearizationPoint_apply]
    norm_num [μ₀]
  have hJ : Jₙ ≠ 0 := fun h0 ↦ by
    have h := congr_fun (congr_fun h0 0) 0
    rw [hJ00, Matrix.zero_apply] at h
    norm_num at h
  have hdiff : DifferentiableAt ℝ (fun x ↦ f x 0) (rosenbrockLinearizationPoint μ₀) := by
    rw [differentiableAt_pi]
    intro i
    have hfun : (fun x : Fin 1 → ℝ ↦ f x 0 i) = fun x ↦ -x i + (1 / 10) * (x i) ^ 2 :=
      funext fun x ↦ logisticField_apply 10 x 0 i
    rw [hfun]
    exact (differentiableAt_apply i _).neg.add
      (((differentiableAt_apply i _).pow 2).const_mul (1 / 10))
  have hrem : fderiv ℝ (fun x ↦ rosenbrockRemainder f Jₙ x 0)
      (rosenbrockLinearizationPoint μ₀) = 0 :=
    fderiv_rosenbrockRemainder_self_eq_zero hdiff
  have hP₀ : P₀.PosSemidef := Matrix.PosSemidef.one
  have hQ : Qₙ.PosSemidef := posSemidef_ltiNoiseCov _ _ zero_le_one
  have hΦ : IsUnit Φₙ := isUnit_ltiTransition _ 1
  have hPpred_pd : Ppred.PosDef := by
    rw [show Ppred = Φₙ * P₀ * Φₙᵀ + (1 : ℝ) ^ 2 • Qₙ from ekfPredictCov_def Φₙ Qₙ 1 P₀]
    have hdet : IsUnit Φₙ.det := (Matrix.isUnit_iff_isUnit_det Φₙ).mp hΦ
    have hHerm : (Φₙ * P₀ * Φₙᵀ).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr <| by
        rw [Matrix.IsSymm, Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_transpose]
    refine (Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_).add_posSemidef
      (hQ.smul (by positivity))
    have hne : Φₙᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
      have h1 := congr_arg (Φₙᵀ⁻¹ *ᵥ ·) h0
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Φₙᵀ (by simpa using hdet),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    have heq : star x ⬝ᵥ ((Φₙ * P₀ * Φₙᵀ) *ᵥ x) =
        star (Φₙᵀ *ᵥ x) ⬝ᵥ ((1 : Matrix _ _ ℝ) *ᵥ (Φₙᵀ *ᵥ x)) := by
      simp only [P₀, star_trivial, Matrix.mul_one, Matrix.one_mulVec]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    exact heq ▸ Matrix.PosDef.one.dotProduct_mulVec_pos hne
  have hS : IsUnit (ekfInnovCov Hₙ Ppred) := by
    have hHermS : (ekfInnovCov Hₙ Ppred).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr <| by
      rw [ekfInnovCov_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hPpred_pd.isHermitian.isSymm.eq, Matrix.mul_assoc]
    refine (Matrix.PosDef.of_dotProduct_mulVec_pos hHermS fun v hv ↦ ?_).isUnit
    have hv' : Hₙᵀ *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
      have h1 := congr_arg (selectMatrix (ι := Fin 1) 1 1 *ᵥ ·) h0
      have hprod : selectMatrix 1 1 * Hₙᵀ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        simp only [Hₙ, ekfObsMatrix_def, Matrix.transpose_sub, Matrix.transpose_mul,
          Matrix.mul_sub, ← Matrix.mul_assoc, selectMatrix_mul_transpose,
          Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, Matrix.zero_mul, sub_zero]
        rfl
      rwa [Matrix.mulVec_mulVec, hprod, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    have heq : star v ⬝ᵥ (ekfInnovCov Hₙ Ppred *ᵥ v) =
        star (Hₙᵀ *ᵥ v) ⬝ᵥ (Ppred *ᵥ (Hₙᵀ *ᵥ v)) := by
      simp only [ekfInnovCov_def, star_trivial, Matrix.mul_assoc]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.mulVec_transpose]
    exact heq ▸ hPpred_pd.dotProduct_mulVec_pos hv'
  exact ⟨hJ, hrem, hP₀, hS,
    posSemidef_peiRosenbrockStep_snd le_rfl f 1 zero_le_one (ek1Jacobian f) 0 1 hP₀ hS⟩

end LogisticExperiment

/-! ### 3. Experiment 2: Discretized Burgers' Equation -/

section BurgersExperiment

/-- Default spatial grid size $N = 250$ for the Burgers benchmark problem. -/
def burgersGridSize : ℕ := 250

/-- Definitional unfolding of `burgersGridSize`. -/
theorem burgersGridSize_def : burgersGridSize = 250 := rfl

/-- Default kinematic viscosity / diffusion coefficient $D = 0.075$ for Burgers' equation. -/
def burgersDiffusion : ℝ := 0.075

/-- Definitional unfolding of `burgersDiffusion`. -/
theorem burgersDiffusion_def : burgersDiffusion = 0.075 := rfl

/-- Default final integration time $T = 1$ for Burgers' equation. -/
def burgersTimeSpan : ℝ := 1

/-- Definitional unfolding of `burgersTimeSpan`. -/
theorem burgersTimeSpan_def : burgersTimeSpan = 1 := rfl

/-- Zero-Dirichlet finite-difference discrete Laplacian $L \in \mathbb{R}^{N \times N}$ on
$\Omega = (0, 1)$ with grid spacing $\Delta x = 1 / N$, defined as the negated 1D Dirichlet
Laplacian stencil `-(Matrix.dirichletLaplacian1D N (1 / (N : ℝ)))`. -/
noncomputable def burgersDiscreteLaplacian (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  -(Matrix.dirichletLaplacian1D N (1 / (N : ℝ)))

/-- Definitional unfolding of `burgersDiscreteLaplacian`. -/
theorem burgersDiscreteLaplacian_def (N : ℕ) :
    burgersDiscreteLaplacian N = -(Matrix.dirichletLaplacian1D N (1 / (N : ℝ))) := rfl

/-- Closed-form entry formula for `burgersDiscreteLaplacian N`: $N^2 \cdot (-2)$ on the main
diagonal, $N^2 \cdot 1$ on the first sub- and super-diagonals, and $0$ elsewhere. -/
@[simp, grind =]
theorem burgersDiscreteLaplacian_apply (N : ℕ) (i j : Fin N) :
    burgersDiscreteLaplacian N i j =
      if i = j then (N : ℝ) ^ 2 * (-2)
      else if |(i : ℤ) - (j : ℤ)| = 1 then (N : ℝ) ^ 2 * 1
      else 0 := by
  rw [burgersDiscreteLaplacian_def, Matrix.neg_apply, Matrix.dirichletLaplacian1D_apply,
    Matrix.poissonTridiag_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    by_cases hadj : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)
    · have habs : |(i : ℤ) - (j : ℤ)| = 1 := by
        rw [abs_eq zero_le_one]
        omega
      simp [hij, hval, hadj, habs]
    · have habs : |(i : ℤ) - (j : ℤ)| ≠ 1 := by
        rw [ne_eq, abs_eq zero_le_one]
        omega
      simp [hij, hval, hadj, habs]

/-- Symmetry of the zero-Dirichlet discrete Laplacian `burgersDiscreteLaplacian N`. -/
theorem isSymm_burgersDiscreteLaplacian (N : ℕ) : (burgersDiscreteLaplacian N).IsSymm := by
  rw [burgersDiscreteLaplacian_def]
  exact (Matrix.isSymm_dirichletLaplacian1D N (1 / (N : ℝ))).neg

/-- **Negative Semidefiniteness of `burgersDiscreteLaplacian N`**: the negated operator
`-burgersDiscreteLaplacian N` is symmetric positive semidefinite for every grid size $N$. -/
theorem posSemidef_neg_burgersDiscreteLaplacian (N : ℕ) :
    (-burgersDiscreteLaplacian N).PosSemidef := by
  rw [burgersDiscreteLaplacian_def, neg_neg]
  by_cases hN : N = 0
  · subst hN
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_dirichletLaplacian1D 0 _)) fun x ↦ ?_
    simp
  · have hne : (1 / (N : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hN)
    exact (Matrix.posDef_dirichletLaplacian1D N hne).posSemidef

/-- Finite-difference nonlinear advection term $[F(y)]_i$ of the discretized Burgers equation on
a uniform grid with spacing $\Delta x = 1 / N$. -/
noncomputable def burgersAdvection (N : ℕ) (y : Fin N → ℝ) : Fin N → ℝ :=
  fun (i : Fin N) ↦
    if h0 : (i : ℕ) = 0 then
      ((N : ℝ) / 4) * (if h1 : 1 < N then (y ⟨1, h1⟩) ^ 2 else 0)
    else if hlast : (i : ℕ) = N - 1 then
      ((N : ℝ) / 4) * (y ⟨N - 2, by have := i.isLt; omega⟩) ^ 2
    else
      ((N : ℝ) / 4) *
        ((y ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩) ^ 2 -
          (y ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩) ^ 2)

/-- Definitional unfolding of `burgersAdvection`. -/
theorem burgersAdvection_def (N : ℕ) (y : Fin N → ℝ) :
    burgersAdvection N y = fun (i : Fin N) ↦
      if h0 : (i : ℕ) = 0 then
        ((N : ℝ) / 4) * (if h1 : 1 < N then (y ⟨1, h1⟩) ^ 2 else 0)
      else if hlast : (i : ℕ) = N - 1 then
        ((N : ℝ) / 4) * (y ⟨N - 2, by have := i.isLt; omega⟩) ^ 2
      else
        ((N : ℝ) / 4) *
          ((y ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩) ^ 2 -
            (y ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩) ^ 2) :=
  rfl

@[simp, grind =]
theorem burgersAdvection_apply (N : ℕ) (y : Fin N → ℝ) (i : Fin N) :
    burgersAdvection N y i =
      if h0 : (i : ℕ) = 0 then
        ((N : ℝ) / 4) * (if h1 : 1 < N then (y ⟨1, h1⟩) ^ 2 else 0)
      else if hlast : (i : ℕ) = N - 1 then
        ((N : ℝ) / 4) * (y ⟨N - 2, by have := i.isLt; omega⟩) ^ 2
      else
        ((N : ℝ) / 4) *
          ((y ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩) ^ 2 -
            (y ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩) ^ 2) :=
  rfl

/-- Semi-linear method-of-lines ODE right-hand side
$\dot{y}(t) = D L y(t) + F(y(t))$ for the discretized Burgers equation. -/
noncomputable def burgersSemilinearField (N : ℕ) (D : ℝ) : (Fin N → ℝ) → ℝ → (Fin N → ℝ) :=
  semilinearField (D • burgersDiscreteLaplacian N) (fun y _ ↦ burgersAdvection N y)

/-- Definitional unfolding of `burgersSemilinearField`. -/
theorem burgersSemilinearField_def (N : ℕ) (D : ℝ) :
    burgersSemilinearField N D =
      semilinearField (D • burgersDiscreteLaplacian N) (fun y _ ↦ burgersAdvection N y) := rfl

@[simp, grind =]
theorem burgersSemilinearField_apply (N : ℕ) (D : ℝ) (y : Fin N → ℝ) (t : ℝ) (i : Fin N) :
    burgersSemilinearField N D y t i =
      ((D • burgersDiscreteLaplacian N) *ᵥ y) i + burgersAdvection N y i := rfl

/-- Initial spatial profile $u(x, 0) = \sin(3 \pi x)^3 (1 - x)^{3/2}$ for Burgers' equation on
$[0, 1]$. -/
noncomputable def burgersInitialCondition (x : ℝ) : ℝ :=
  Real.sin (3 * Real.pi * x) ^ 3 * (1 - x) ^ ((3 : ℝ) / 2)

/-- Definitional unfolding of `burgersInitialCondition`. -/
theorem burgersInitialCondition_def (x : ℝ) :
    burgersInitialCondition x = Real.sin (3 * Real.pi * x) ^ 3 * (1 - x) ^ ((3 : ℝ) / 2) := rfl

/-- Left Dirichlet boundary vanishing $u(0, 0) = 0$ of `burgersInitialCondition`. -/
theorem burgersInitialCondition_zero : burgersInitialCondition 0 = 0 := by
  rw [burgersInitialCondition_def]
  simp

/-- Right Dirichlet boundary vanishing $u(1, 0) = 0$ of `burgersInitialCondition`. -/
theorem burgersInitialCondition_one : burgersInitialCondition 1 = 0 := by
  rw [burgersInitialCondition_def, sub_self, Real.zero_rpow (by norm_num), mul_zero]

end BurgersExperiment

/-! ### 4. Experiment 3: Discretized Reaction-Diffusion (Fisher–KPP) Model -/

section ReactionDiffusionExperiment

/-- Default spatial grid size $N = 100$ for the reaction-diffusion benchmark problem. -/
def reactionDiffusionGridSize : ℕ := 100

/-- Definitional unfolding of `reactionDiffusionGridSize`. -/
theorem reactionDiffusionGridSize_def : reactionDiffusionGridSize = 100 := rfl

/-- Default diffusion coefficient $D = 0.25$ for the reaction-diffusion model. -/
def reactionDiffusionDiffusion : ℝ := 0.25

/-- Definitional unfolding of `reactionDiffusionDiffusion`. -/
theorem reactionDiffusionDiffusion_def : reactionDiffusionDiffusion = 0.25 := rfl

/-- Default final integration time $T = 2$ for the reaction-diffusion model. -/
def reactionDiffusionTimeSpan : ℝ := 2

/-- Definitional unfolding of `reactionDiffusionTimeSpan`. -/
theorem reactionDiffusionTimeSpan_def : reactionDiffusionTimeSpan = 2 := rfl

/-- Zero-Neumann finite-difference discrete Laplacian $L_{\mathrm{Neu}} \in \mathbb{R}^{N \times N}$
on $\Omega = (0, 1)$ with grid spacing $\Delta x = 1 / N$, having $-N^2$ at the two boundary
diagonal entries, $-2 N^2$ at interior diagonal entries, $N^2$ on the first sub- and
super-diagonals, and $0$ elsewhere. -/
def neumannDiscreteLaplacian (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun (i j : Fin N) ↦
    if i = j ∧ ((i : ℕ) = 0 ∨ (i : ℕ) = N - 1) then (N : ℝ) ^ 2 * (-1)
    else if i = j ∧ 0 < (i : ℕ) ∧ (i : ℕ) < N - 1 then (N : ℝ) ^ 2 * (-2)
    else if |(i : ℤ) - (j : ℤ)| = 1 then (N : ℝ) ^ 2 * 1
    else 0

/-- Definitional unfolding of `neumannDiscreteLaplacian`. -/
theorem neumannDiscreteLaplacian_def (N : ℕ) :
    neumannDiscreteLaplacian N = Matrix.of fun (i j : Fin N) ↦
      if i = j ∧ ((i : ℕ) = 0 ∨ (i : ℕ) = N - 1) then (N : ℝ) ^ 2 * (-1)
      else if i = j ∧ 0 < (i : ℕ) ∧ (i : ℕ) < N - 1 then (N : ℝ) ^ 2 * (-2)
      else if |(i : ℤ) - (j : ℤ)| = 1 then (N : ℝ) ^ 2 * 1
      else 0 := rfl

@[simp, grind =]
theorem neumannDiscreteLaplacian_apply (N : ℕ) (i j : Fin N) :
    neumannDiscreteLaplacian N i j =
      if i = j ∧ ((i : ℕ) = 0 ∨ (i : ℕ) = N - 1) then (N : ℝ) ^ 2 * (-1)
      else if i = j ∧ 0 < (i : ℕ) ∧ (i : ℕ) < N - 1 then (N : ℝ) ^ 2 * (-2)
      else if |(i : ℤ) - (j : ℤ)| = 1 then (N : ℝ) ^ 2 * 1
      else 0 := rfl

/-- Symmetry of the zero-Neumann discrete Laplacian `neumannDiscreteLaplacian N`. -/
theorem isSymm_neumannDiscreteLaplacian (N : ℕ) : (neumannDiscreteLaplacian N).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [neumannDiscreteLaplacian_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    have habs : |(i : ℤ) - (j : ℤ)| = |(j : ℤ) - (i : ℤ)| := abs_sub_comm _ _
    simp [hij, hji, habs]

private theorem row_sum_neumannDiscreteLaplacian_mul {N : ℕ} (hN : 2 ≤ N) (g : Fin N → ℝ)
    (i : Fin N) :
    (∑ j : Fin N, neumannDiscreteLaplacian N i j * g j) =
      (N : ℝ) ^ 2 *
        ((if h1 : 0 < (i : ℕ) then g ⟨(i : ℕ) - 1, by omega⟩ - g i else 0) +
          (if h2 : (i : ℕ) < N - 1 then g ⟨(i : ℕ) + 1, by omega⟩ - g i else 0)) := by
  by_cases hi0 : (i : ℕ) = 0
  · let i1 : Fin N := ⟨1, by omega⟩
    have hi_ne_i1 : i ≠ i1 := fun h ↦ by
      have := congr_arg Fin.val h; dsimp [i1] at this; omega
    have hpt : ∀ j : Fin N, neumannDiscreteLaplacian N i j * g j =
        (if j = i then (N : ℝ) ^ 2 * (-1) * g i else 0) +
          (if j = i1 then (N : ℝ) ^ 2 * 1 * g i1 else 0) := fun j ↦ by
      by_cases hj0 : j = i
      · rw [hj0, neumannDiscreteLaplacian_apply, ite_eq_left ⟨rfl, Or.inl hi0⟩,
          ite_eq_left rfl, ite_eq_right hi_ne_i1, add_zero]
      · by_cases hj1 : j = i1
        · have habs1 : |(i : ℤ) - (i1 : ℤ)| = 1 := by
            rw [abs_eq zero_le_one]
            dsimp [i1]
            omega
          rw [hj1, neumannDiscreteLaplacian_apply,
            ite_eq_right (fun h ↦ hi_ne_i1 h.1), ite_eq_right (fun h ↦ hi_ne_i1 h.1),
            ite_eq_left habs1, ite_eq_right hi_ne_i1.symm, ite_eq_left rfl, zero_add]
        · have habs : |(i : ℤ) - (j : ℤ)| ≠ 1 := by
            rw [ne_eq, abs_eq zero_le_one]
            intro h
            have hval : (j : ℕ) = 1 := by omega
            exact hj1 (Fin.ext hval)
          rw [neumannDiscreteLaplacian_apply, ite_eq_right (fun h ↦ hj0 h.1.symm),
            ite_eq_right (fun h ↦ hj0 h.1.symm), ite_eq_right habs, zero_mul,
            ite_eq_right hj0, ite_eq_right hj1, add_zero]
    simp_rw [hpt, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hi0, lt_irrefl, ↓reduceDIte,
      show (0 : ℕ) < N - 1 by omega, zero_add]
    have hidx : (⟨0 + 1, by omega⟩ : Fin N) = i1 := rfl
    rw [hidx]
    ring
  · by_cases hilast : (i : ℕ) = N - 1
    · let iprev : Fin N := ⟨N - 2, by omega⟩
      have hi_ne_prev : i ≠ iprev := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [iprev] at this; omega
      have hpt : ∀ j : Fin N, neumannDiscreteLaplacian N i j * g j =
          (if j = i then (N : ℝ) ^ 2 * (-1) * g i else 0) +
            (if j = iprev then (N : ℝ) ^ 2 * 1 * g iprev else 0) := fun j ↦ by
        by_cases hj : j = i
        · rw [hj, neumannDiscreteLaplacian_apply, ite_eq_left ⟨rfl, Or.inr hilast⟩,
            ite_eq_left rfl, ite_eq_right hi_ne_prev, add_zero]
        · by_cases hjp : j = iprev
          · have habs1 : |(i : ℤ) - (iprev : ℤ)| = 1 := by
              rw [abs_eq zero_le_one]
              dsimp [iprev]
              omega
            rw [hjp, neumannDiscreteLaplacian_apply,
              ite_eq_right (fun h ↦ hi_ne_prev h.1), ite_eq_right (fun h ↦ hi_ne_prev h.1),
              ite_eq_left habs1, ite_eq_right hi_ne_prev.symm, ite_eq_left rfl, zero_add]
          · have habs : |(i : ℤ) - (j : ℤ)| ≠ 1 := by
              rw [ne_eq, abs_eq zero_le_one]
              intro h
              have hj_lt : (j : ℕ) < N := j.isLt
              have hval : (j : ℕ) = N - 2 := by omega
              exact hjp (Fin.ext hval)
            rw [neumannDiscreteLaplacian_apply, ite_eq_right (fun h ↦ hj h.1.symm),
              ite_eq_right (fun h ↦ hj h.1.symm), ite_eq_right habs, zero_mul,
              ite_eq_right hj, ite_eq_right hjp, add_zero]
      simp_rw [hpt, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hilast, lt_irrefl, ↓reduceDIte]
      rw [dite_eq_left (by omega : 0 < N - 1)]
      have hidx : (⟨N - 1 - 1, by omega⟩ : Fin N) = iprev := Fin.ext (by dsimp [iprev]; omega)
      rw [hidx]
      ring
    · have hint : 0 < (i : ℕ) ∧ (i : ℕ) < N - 1 := by omega
      let iprev : Fin N := ⟨(i : ℕ) - 1, by omega⟩
      let inext : Fin N := ⟨(i : ℕ) + 1, by omega⟩
      have hi_ne_prev : i ≠ iprev := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [iprev] at this; omega
      have hi_ne_next : i ≠ inext := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [inext] at this; omega
      have hprev_ne_next : iprev ≠ inext := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [iprev, inext] at this; omega
      have hpt : ∀ j : Fin N, neumannDiscreteLaplacian N i j * g j =
          (if j = i then (N : ℝ) ^ 2 * (-2) * g i else 0) +
            (if j = iprev then (N : ℝ) ^ 2 * 1 * g iprev else 0) +
            (if j = inext then (N : ℝ) ^ 2 * 1 * g inext else 0) := fun j ↦ by
        by_cases hj : j = i
        · rw [hj, neumannDiscreteLaplacian_apply,
            ite_eq_right (by omega), ite_eq_left ⟨rfl, hint.1, hint.2⟩,
            ite_eq_left rfl, ite_eq_right hi_ne_prev, ite_eq_right hi_ne_next,
            add_zero, add_zero]
        · by_cases hjp : j = iprev
          · have habs1 : |(i : ℤ) - (iprev : ℤ)| = 1 := by
              rw [abs_eq zero_le_one]
              dsimp [iprev]
              omega
            rw [hjp, neumannDiscreteLaplacian_apply,
              ite_eq_right (fun h ↦ hi_ne_prev h.1), ite_eq_right (fun h ↦ hi_ne_prev h.1),
              ite_eq_left habs1, ite_eq_right hi_ne_prev.symm, ite_eq_left rfl,
              ite_eq_right hprev_ne_next, zero_add, add_zero]
          · by_cases hjn : j = inext
            · have habs1 : |(i : ℤ) - (inext : ℤ)| = 1 := by
                rw [abs_eq zero_le_one]
                dsimp [inext]
                omega
              rw [hjn, neumannDiscreteLaplacian_apply,
                ite_eq_right (fun h ↦ hi_ne_next h.1), ite_eq_right (fun h ↦ hi_ne_next h.1),
                ite_eq_left habs1, ite_eq_right hi_ne_next.symm,
                ite_eq_right hprev_ne_next.symm, ite_eq_left rfl, zero_add, zero_add]
            · have habs : |(i : ℤ) - (j : ℤ)| ≠ 1 := by
                rw [ne_eq, abs_eq zero_le_one]
                intro h
                have hval : (j : ℕ) = (i : ℕ) - 1 ∨ (j : ℕ) = (i : ℕ) + 1 := by omega
                rcases hval with h1 | h2
                · exact hjp (Fin.ext h1)
                · exact hjn (Fin.ext h2)
              rw [neumannDiscreteLaplacian_apply, ite_eq_right (fun h ↦ hj h.1.symm),
                ite_eq_right (fun h ↦ hj h.1.symm), ite_eq_right habs, zero_mul,
                ite_eq_right hj, ite_eq_right hjp, ite_eq_right hjn, add_zero, add_zero]
      simp_rw [hpt, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hint.1, hint.2, ↓reduceDIte]
      change (N : ℝ) ^ 2 * (-2) * g i + (N : ℝ) ^ 2 * 1 * g iprev + (N : ℝ) ^ 2 * 1 * g inext =
        (N : ℝ) ^ 2 * ((g iprev - g i) + (g inext - g i))
      ring

/-- **Zero-Neumann Constant Annihilation**: for every grid size $N \ge 2$, the discrete Neumann
Laplacian `neumannDiscreteLaplacian N` annihilates every constant vector `fun _ ↦ c`. -/
theorem neumannDiscreteLaplacian_mulVec_const {N : ℕ} (hN : 2 ≤ N) (c : ℝ) :
    neumannDiscreteLaplacian N *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  rw [Matrix.mulVec, dotProduct, row_sum_neumannDiscreteLaplacian_mul hN (fun _ ↦ c) i]
  simp

private theorem sum_by_parts_range (m : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (m + 2),
        f k * ((if 0 < k then f k - f (k - 1) else 0) +
          (if k < m + 1 then f k - f (k + 1) else 0))) =
      ∑ k ∈ Finset.range (m + 1), (f (k + 1) - f k) ^ 2 := by
  induction m with
  | zero =>
    simp [Finset.sum_range_succ]
    ring
  | succ m ih =>
    conv_lhs => rw [Finset.sum_range_succ]
    have hsplit : (∑ k ∈ Finset.range (m + 2),
          f k * ((if 0 < k then f k - f (k - 1) else 0) +
            (if k < m + 1 + 1 then f k - f (k + 1) else 0))) =
        (∑ k ∈ Finset.range (m + 2),
          f k * ((if 0 < k then f k - f (k - 1) else 0) +
            (if k < m + 1 then f k - f (k + 1) else 0))) +
          f (m + 1) * (f (m + 1) - f (m + 2)) := by
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ]
      have hcongr : (∑ k ∈ Finset.range (m + 1),
            f k * ((if 0 < k then f k - f (k - 1) else 0) +
              (if k < m + 1 + 1 then f k - f (k + 1) else 0))) =
          ∑ k ∈ Finset.range (m + 1),
            f k * ((if 0 < k then f k - f (k - 1) else 0) +
              (if k < m + 1 then f k - f (k + 1) else 0)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k < m + 1 := Finset.mem_range.mp hk
        have hlt' : k < m + 1 + 1 := by omega
        simp [hlt, hlt']
      rw [hcongr]
      simp only [lt_irrefl, ↓reduceIte, add_zero, show m + 1 < m + 1 + 1 by omega]
      ring
    rw [hsplit, ih]
    simp only [show 0 < m + 2 by omega, ↓reduceIte, lt_irrefl, add_zero]
    rw [show m + 2 - 1 = m + 1 by omega]
    conv_rhs => rw [Finset.sum_range_succ]
    ring

/-- **Discrete Summation-by-Parts Quadratic Form** for `-neumannDiscreteLaplacian N`:
$x^\top (-L_{\mathrm{Neu}}) x = N^2 \sum_{k=0}^{N-2} (x_{k+1} - x_k)^2$ for every $N \ge 2$. -/
theorem dotProduct_neg_neumannDiscreteLaplacian_mulVec {N : ℕ} (hN : 2 ≤ N) (x : Fin N → ℝ) :
    x ⬝ᵥ ((-neumannDiscreteLaplacian N) *ᵥ x) =
      (N : ℝ) ^ 2 * ∑ k : Fin (N - 1),
        (x ⟨(k : ℕ) + 1, by omega⟩ - x ⟨(k : ℕ), by omega⟩) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [dotProduct]
  have hrow : ∀ i : Fin (m + 2),
      x i * (((-neumannDiscreteLaplacian (m + 2)) *ᵥ x) i) =
        ((m + 2 : ℕ) : ℝ) ^ 2 *
          (x i * ((if h1 : 0 < (i : ℕ) then x i - x ⟨(i : ℕ) - 1, by omega⟩ else 0) +
            (if h2 : (i : ℕ) < m + 2 - 1 then x i - x ⟨(i : ℕ) + 1, by omega⟩ else 0))) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib,
      row_sum_neumannDiscreteLaplacian_mul hN x i]
    split_ifs <;> ring
  simp_rw [hrow, ← Finset.mul_sum]
  congr 1
  let f : ℕ → ℝ := fun k ↦ if hk : k < m + 2 then x ⟨k, hk⟩ else 0
  let g : ℕ → ℝ := fun k ↦
    f k * ((if 0 < k then f k - f (k - 1) else 0) +
      (if k < m + 1 then f k - f (k + 1) else 0))
  have hterm : ∀ i : Fin (m + 2),
      x i * ((if h1 : 0 < (i : ℕ) then x i - x ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        (if h2 : (i : ℕ) < m + 2 - 1 then x i - x ⟨(i : ℕ) + 1, by omega⟩ else 0)) =
      g i := fun i ↦ by
    have hi : (i : ℕ) < m + 2 := i.isLt
    simp only [g, f, dite_eq_left hi, show m + 2 - 1 = m + 1 by omega]
    by_cases h1 : 0 < (i : ℕ)
    · have h1' : (i : ℕ) - 1 < m + 2 := by omega
      by_cases h2 : (i : ℕ) < m + 1
      · have h2' : (i : ℕ) + 1 < m + 2 := by omega
        simp [h1, h2, h1', h2']
      · simp [h1, h2, h1']
    · by_cases h2 : (i : ℕ) < m + 1
      · have h2' : (i : ℕ) + 1 < m + 2 := by omega
        simp [h1, h2, h2']
      · simp [h1, h2]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range g (m + 2), sum_by_parts_range]
  have hcongr : (∑ k : Fin (m + 2 - 1),
        (x ⟨(k : ℕ) + 1, by omega⟩ - x ⟨(k : ℕ), by omega⟩) ^ 2) =
      ∑ k : Fin (m + 2 - 1), (f ((k : ℕ) + 1) - f (k : ℕ)) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := k.isLt
    simp [f, dite_eq_left (by omega : (k : ℕ) < m + 2),
      dite_eq_left (by omega : (k : ℕ) + 1 < m + 2)]
  rw [hcongr, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (f (k + 1) - f k) ^ 2) (m + 2 - 1),
    show m + 2 - 1 = m + 1 by omega]

/-- **Positive Semidefiniteness of `-neumannDiscreteLaplacian N`**: the negated zero-Neumann
discrete Laplacian is symmetric positive semidefinite for every grid size $N$. -/
theorem posSemidef_neg_neumannDiscreteLaplacian (N : ℕ) :
    (-neumannDiscreteLaplacian N).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_neumannDiscreteLaplacian N).neg) fun x ↦ ?_
  simp only [star_trivial]
  rcases Nat.lt_trichotomy N 1 with h0 | rfl | h2
  · have hN0 : N = 0 := by omega
    subst hN0
    simp
  · simpa [dotProduct, Matrix.mulVec, neumannDiscreteLaplacian_apply] using mul_self_nonneg (x 0)
  · rw [dotProduct_neg_neumannDiscreteLaplacian_mulVec (by omega) x]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)

/-- Elementwise logistic Fisher–KPP reaction term $[R(y)]_i = y_i (1 - y_i)$. -/
def logisticReaction {N : ℕ} (y : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ y i * (1 - y i)

/-- Definitional unfolding of `logisticReaction`. -/
theorem logisticReaction_def {N : ℕ} (y : Fin N → ℝ) :
    logisticReaction y = fun i ↦ y i * (1 - y i) := rfl

@[simp, grind =]
theorem logisticReaction_apply {N : ℕ} (y : Fin N → ℝ) (i : Fin N) :
    logisticReaction y i = y i * (1 - y i) := rfl

/-- Semi-linear method-of-lines ODE right-hand side
$\dot{y}(t) = D L_{\mathrm{Neu}} y(t) + R(y(t))$ for the discretized Fisher–KPP reaction-diffusion
model. -/
def reactionDiffusionSemilinearField (N : ℕ) (D : ℝ) : (Fin N → ℝ) → ℝ → (Fin N → ℝ) :=
  semilinearField (D • neumannDiscreteLaplacian N) (fun y _ ↦ logisticReaction y)

/-- Definitional unfolding of `reactionDiffusionSemilinearField`. -/
theorem reactionDiffusionSemilinearField_def (N : ℕ) (D : ℝ) :
    reactionDiffusionSemilinearField N D =
      semilinearField (D • neumannDiscreteLaplacian N) (fun y _ ↦ logisticReaction y) := rfl

@[simp, grind =]
theorem reactionDiffusionSemilinearField_apply (N : ℕ) (D : ℝ) (y : Fin N → ℝ) (t : ℝ)
    (i : Fin N) :
    reactionDiffusionSemilinearField N D y t i =
      ((D • neumannDiscreteLaplacian N) *ᵥ y) i + logisticReaction y i := rfl

/-- The identically zero state is an exact steady state of
`reactionDiffusionSemilinearField N D`. -/
theorem reactionDiffusionSemilinearField_const_zero (N : ℕ) (D : ℝ) (t : ℝ) :
    reactionDiffusionSemilinearField N D (fun _ ↦ 0) t = 0 := by
  ext i
  rw [reactionDiffusionSemilinearField_apply, logisticReaction_apply]
  change ((D • neumannDiscreteLaplacian N) *ᵥ 0) i + 0 * (1 - 0) = 0
  rw [Matrix.mulVec_zero]
  simp

/-- For every grid size $N \ge 2$, the homogeneous carrying-capacity state $y \equiv 1$ is an
exact steady state of `reactionDiffusionSemilinearField N D`. -/
theorem reactionDiffusionSemilinearField_const_one {N : ℕ} (hN : 2 ≤ N) (D : ℝ) (t : ℝ) :
    reactionDiffusionSemilinearField N D (fun _ ↦ 1) t = 0 := by
  ext i
  rw [reactionDiffusionSemilinearField_apply, Matrix.smul_mulVec, Pi.smul_apply,
    neumannDiscreteLaplacian_mulVec_const hN 1, Pi.zero_apply, smul_zero, zero_add,
    logisticReaction_apply]
  norm_num

/-- Initial spatial profile $u(x, 0) = (1 + e^{30 x - 10})^{-1}$ for the reaction-diffusion model
on $[0, 1]$. -/
noncomputable def reactionDiffusionInitialCondition (x : ℝ) : ℝ :=
  1 / (1 + Real.exp (30 * x - 10))

/-- Definitional unfolding of `reactionDiffusionInitialCondition`. -/
theorem reactionDiffusionInitialCondition_def (x : ℝ) :
    reactionDiffusionInitialCondition x = 1 / (1 + Real.exp (30 * x - 10)) := rfl

/-- Strict positivity $0 < u(x, 0)$ of `reactionDiffusionInitialCondition`. -/
theorem reactionDiffusionInitialCondition_pos (x : ℝ) :
    0 < reactionDiffusionInitialCondition x := by
  rw [reactionDiffusionInitialCondition_def]
  positivity

/-- Strict upper bound $u(x, 0) < 1$ of `reactionDiffusionInitialCondition`. -/
theorem reactionDiffusionInitialCondition_lt_one (x : ℝ) :
    reactionDiffusionInitialCondition x < 1 := by
  rw [reactionDiffusionInitialCondition_def, div_lt_one (by positivity)]
  linarith [Real.exp_pos (30 * x - 10)]

end ReactionDiffusionExperiment

end Papers.arxiv_2305_14978
