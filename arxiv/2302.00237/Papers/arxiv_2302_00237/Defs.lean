module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amartya Mukherjee and Jun Liu, "Bridging Physics-Informed Neural Networks with Reinforcement
Learning: Hamilton-Jacobi-Bellman Proximal Policy Optimization (HJBPPO)", arXiv:2302.00237 (v1),
https://arxiv.org/abs/2302.00237. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2302_00237/README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Hamilton-Jacobi-Bellman Proximal Policy Optimization (HJBPPO)

This module formalizes the foundational definitions and basic algebraic and analytical projection
lemmas for `arXiv:2302.00237v1` ("Bridging Physics-Informed Neural Networks with Reinforcement
Learning: Hamilton-Jacobi-Bellman Proximal Policy Optimization (HJBPPO)", by Amartya Mukherjee and
Jun Liu):

1. **Controlled dynamical systems and discounted returns (Section 2)**:
   continuous-time controlled trajectories $\dot{x} = f(x, u)$ with initial condition
   $x(t_0) = x_0$, the discounted reward integrand $\gamma^{\tau - t_0} R(x(\tau), u(\tau))$,
   finite-horizon and infinite-horizon discounted trajectory returns, admissible control
   trajectories, and the optimal value function $V^*(x_0)$ defined as the supremum of discounted
   returns over admissible trajectories.
2. **Hamilton-Jacobi-Bellman (HJB) operators and optimality conditions (Section 2)**:
   the Hamiltonian term $R(x, u) + D V(x)(f(x, u))$ (and its Hilbert-space gradient representation
   $R(x, u) + \langle \nabla V(x), f(x, u) \rangle$ and Euclidean coordinate inner-product formula
   $R(x, u) + \nabla_x V(x)^T f(x, u)$), the supremal Hamiltonian
   $\sup_{u \in U} \{R(x, u) + D V(x)(f(x, u))\}$, the pointwise and supremal HJB residuals
   $V(x) \ln \gamma + R(x, u) + D V(x)(f(x, u))$ and
   $V(x) \ln \gamma + \sup_{u \in U} \{R(x, u) + D V(x)(f(x, u))\}$, the $C^1$ HJB equation
   predicate, and the HJB optimal controller condition.
3. **Physics-informed HJB losses, Bellman value loss, and combined HJBPPO loss (Sections 2 & 4)**:
   the exact-dynamics episode HJB mean-squared residual loss $\mathrm{MSE}_f$, the finite-difference
   velocity approximation $(x_{t+1} - x_t) / \Delta t$ and finite-difference HJB episode loss, the
   temporal-difference residual $\delta_t = R_t + \gamma V(s_{t+1}) - V(s_t)$, the discrete-time
   Bellman value loss $\mathrm{MSE}_u$, and the combined HJBPPO critic loss
   $J(\phi) = \tfrac{1}{2} \mathrm{MSE}_u + \lambda_{\mathrm{HJB}} \mathrm{MSE}_f$.
4. **Algorithm 1 (`HJBPPO`) and $\tanh$ PINN value network (Section 4.2)**:
   Generalized Advantage Estimation (GAE) $A_t = \sum_{n=t}^{T-1} (\gamma \lambda)^{n-t} \delta_n$,
   the PPO probability ratio $r_t(\theta)$, the clipping map $\mathrm{clip}(r, 1 - \epsilon,
   1 + \epsilon)$, the PPO-Clipped surrogate objective $L(\theta)$, gradient ascent/descent update
   rules for policy and value parameters, and single-hidden-layer $\tanh$ physics-informed value
   networks on $\mathbb{R}^n$.

## Main declarations

* `Papers.arxiv_2302_00237.IsControlTrajectory`: trajectory $(x, u)$ satisfying $x(t_0) = x_0$ and
  $\dot{x}(t) = f(x(t), u(t))$ on $[t_0, \infty)$.
* `Papers.arxiv_2302_00237.discountedRewardIntegrand`: discounted instantaneous reward
  $\tau \mapsto \gamma^{\tau - t_0} R(x(\tau), u(\tau))$.
* `Papers.arxiv_2302_00237.finiteHorizonDiscountedReturn`: finite-horizon discounted return
  $\int_{t_0}^T \gamma^{\tau - t_0} R(x(\tau), u(\tau))\,d\tau$.
* `Papers.arxiv_2302_00237.discountedTrajectoryReturn`: infinite-horizon discounted return
  $\int_{(t_0, \infty)} \gamma^{\tau - t_0} R(x(\tau), u(\tau))\,d\tau$.
* `Papers.arxiv_2302_00237.IsAdmissibleTrajectory`: control trajectory with continuous velocity
  and locally and globally integrable discounted reward on $[t_0, \infty)$.
* `Papers.arxiv_2302_00237.admissibleReturnSet`: set of infinite-horizon discounted returns
  achievable by admissible trajectories from $(t_0, x_0)$.
* `Papers.arxiv_2302_00237.optimalValueFunction`: optimal value function
  $V^*(x_0) = \sup \mathcal{J}(t_0, x_0)$.
* `Papers.arxiv_2302_00237.hjbHamiltonianTerm`: Hamiltonian term $R(x, u) + D V(x)(f(x, u))$.
* `Papers.arxiv_2302_00237.hjbSupHamiltonian`: supremal Hamiltonian
  $\sup_{u \in U} (R(x, u) + D V(x)(f(x, u)))$.
* `Papers.arxiv_2302_00237.hjbPointwiseResidual`: pointwise HJB residual
  $V(x) \ln \gamma + R(x, u) + D V(x)(f(x, u))$.
* `Papers.arxiv_2302_00237.hjbEquationResidual`: HJB equation residual
  $V(x) \ln \gamma + \sup_{u \in U} (R(x, u) + D V(x)(f(x, u)))$.
* `Papers.arxiv_2302_00237.SatisfiesHJBEquation`: $C^1$ HJB equation condition.
* `Papers.arxiv_2302_00237.IsHJBOptimalController`: HJB optimal feedback controller condition.
* `Papers.arxiv_2302_00237.hjbEpisodeLossExact`: exact-dynamics episode HJB loss $\mathrm{MSE}_f$.
* `Papers.arxiv_2302_00237.finiteDiffVelocity`: finite-difference velocity
  $(x_{\mathrm{next}} - x_{\mathrm{curr}}) / \Delta t$.
* `Papers.arxiv_2302_00237.hjbFiniteDiffResidual`: finite-difference HJB residual.
* `Papers.arxiv_2302_00237.hjbEpisodeLossFiniteDiff`: finite-difference episode HJB loss
  $\mathrm{MSE}_f$.
* `Papers.arxiv_2302_00237.hjbTransitionLossFiniteDiff`: finite-difference HJB loss over a batch of
  decoupled transitions $(x_{\mathrm{curr}, t}, a_t, x_{\mathrm{next}, t})$.
* `Papers.arxiv_2302_00237.tdResidual`: one-step temporal-difference residual $\delta_t$.
* `Papers.arxiv_2302_00237.bellmanValueLoss`: discrete-time Bellman value loss $\mathrm{MSE}_u$.
* `Papers.arxiv_2302_00237.hjbppoValueLoss`: combined HJBPPO value network loss
  $J(\phi) = \tfrac{1}{2} \mathrm{MSE}_u + \lambda_{\mathrm{HJB}} \mathrm{MSE}_f$.
* `Papers.arxiv_2302_00237.gaeAdvantage`: Generalized Advantage Estimation (GAE) sum $A_t$.
* `Papers.arxiv_2302_00237.ppoProbabilityRatio`, `Papers.arxiv_2302_00237.ppoClip`,
  `Papers.arxiv_2302_00237.ppoClippedStepObjective`,
  `Papers.arxiv_2302_00237.ppoClippedObjective`:
  PPO-Clipped surrogate policy objective components.
* `Papers.arxiv_2302_00237.ppoPolicyUpdate`, `Papers.arxiv_2302_00237.hjbppoValueUpdate`:
  policy gradient ascent and value gradient descent parameter updates.
* `Papers.arxiv_2302_00237.tanhActivation`, `Papers.arxiv_2302_00237.tanhValueNetwork`:
  $\tanh$ activation and physics-informed $\tanh$ value network architecture on $\mathbb{R}^n$.

## Source correspondence

* Section 2, Equation (1) (unlabelled display, line 148):
  `Papers.arxiv_2302_00237.IsControlTrajectory`.
* Section 2, Equation (2) (line 153):
  `Papers.arxiv_2302_00237.discountedRewardIntegrand`,
  `Papers.arxiv_2302_00237.discountedTrajectoryReturn`,
  `Papers.arxiv_2302_00237.optimalValueFunction`.
* Section 2, Theorem 2.1, Equation (3) (lines 158–167):
  `Papers.arxiv_2302_00237.hjbHamiltonianTerm`,
  `Papers.arxiv_2302_00237.hjbSupHamiltonian`,
  `Papers.arxiv_2302_00237.hjbEquationResidual`,
  `Papers.arxiv_2302_00237.SatisfiesHJBEquation`.
* Section 2, Theorem 2.1, Equation (4) (lines 168–173):
  `Papers.arxiv_2302_00237.hjbPointwiseResidual`,
  `Papers.arxiv_2302_00237.IsHJBOptimalController`.
* Section 2, Equation (5) (lines 180–182):
  `Papers.arxiv_2302_00237.hjbEpisodeLossExact`.
* Section 2, Equation (6) (lines 185–188):
  `Papers.arxiv_2302_00237.finiteDiffVelocity`,
  `Papers.arxiv_2302_00237.hjbFiniteDiffResidual`,
  `Papers.arxiv_2302_00237.hjbEpisodeLossFiniteDiff`,
  `Papers.arxiv_2302_00237.hjbTransitionLossFiniteDiff`.
* Section 4.1, Equation (7) (lines 235–238) and Line 242:
  `Papers.arxiv_2302_00237.hjbppoValueLoss`.
* Section 4.1, Equation (8) (lines 245–247):
  `Papers.arxiv_2302_00237.bellmanValueLoss`.
* Section 4.2, Algorithm 1 (lines 253–275):
  `Papers.arxiv_2302_00237.tdResidual`, `Papers.arxiv_2302_00237.gaeAdvantage`,
  `Papers.arxiv_2302_00237.ppoProbabilityRatio`, `Papers.arxiv_2302_00237.ppoClip`,
  `Papers.arxiv_2302_00237.ppoClippedStepObjective`,
  `Papers.arxiv_2302_00237.ppoClippedObjective`,
  `Papers.arxiv_2302_00237.ppoPolicyUpdate`, `Papers.arxiv_2302_00237.hjbppoValueUpdate`,
  `Papers.arxiv_2302_00237.tanhActivation`, `Papers.arxiv_2302_00237.tanhValueNetwork`.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2302_00237

/-! ### 1. Controlled Dynamical System and Discounted Returns (Section 2) -/

section DiscountedReturnIntegrals

variable {E U : Type*}

/-- The discounted instantaneous reward integrand
$\tau \mapsto \gamma^{\tau - t_0} R(x(\tau), u(\tau))$ appearing in the continuous-time value
function integral (`\label{eq:value1}`). -/
noncomputable def discountedRewardIntegrand (γ : ℝ) (R : E → U → ℝ) (t₀ : ℝ) (x : ℝ → E)
    (u : ℝ → U) (τ : ℝ) : ℝ :=
  (γ ^ (τ - t₀)) * R (x τ) (u τ)

theorem discountedRewardIntegrand_def (γ : ℝ) (R : E → U → ℝ) (t₀ : ℝ) (x : ℝ → E)
    (u : ℝ → U) :
    discountedRewardIntegrand γ R t₀ x u = fun τ ↦ (γ ^ (τ - t₀)) * R (x τ) (u τ) :=
  rfl

@[simp, grind =]
theorem discountedRewardIntegrand_apply (γ : ℝ) (R : E → U → ℝ) (t₀ : ℝ) (x : ℝ → E)
    (u : ℝ → U) (τ : ℝ) :
    discountedRewardIntegrand γ R t₀ x u τ = (γ ^ (τ - t₀)) * R (x τ) (u τ) :=
  rfl

/-- At initial time $t_0 = 0$, the discounted reward integrand simplifies to
$\tau \mapsto \gamma^\tau R(x(\tau), u(\tau))$. -/
theorem discountedRewardIntegrand_zero (γ : ℝ) (R : E → U → ℝ) (x : ℝ → E) (u : ℝ → U)
    (τ : ℝ) :
    discountedRewardIntegrand γ R 0 x u τ = (γ ^ τ) * R (x τ) (u τ) := by
  simp [discountedRewardIntegrand]

/-- The finite-horizon discounted return
$\int_{t_0}^T \gamma^{\tau - t_0} R(x(\tau), u(\tau))\,d\tau$ over $[t_0, T]$. -/
noncomputable def finiteHorizonDiscountedReturn (γ : ℝ) (R : E → U → ℝ) (t₀ T : ℝ) (x : ℝ → E)
    (u : ℝ → U) : ℝ :=
  ∫ τ in t₀..T, discountedRewardIntegrand γ R t₀ x u τ

theorem finiteHorizonDiscountedReturn_def (γ : ℝ) (R : E → U → ℝ) (t₀ T : ℝ) (x : ℝ → E)
    (u : ℝ → U) :
    finiteHorizonDiscountedReturn γ R t₀ T x u =
      ∫ τ in t₀..T, discountedRewardIntegrand γ R t₀ x u τ :=
  rfl

@[simp, grind =]
theorem finiteHorizonDiscountedReturn_apply (γ : ℝ) (R : E → U → ℝ) (t₀ T : ℝ) (x : ℝ → E)
    (u : ℝ → U) :
    finiteHorizonDiscountedReturn γ R t₀ T x u =
      ∫ τ in t₀..T, (γ ^ (τ - t₀)) * R (x τ) (u τ) :=
  rfl

/-- The infinite-horizon discounted return
$\int_{(t_0, \infty)} \gamma^{\tau - t_0} R(x(\tau), u(\tau))\,d\tau$ along a trajectory $(x, u)$
starting at time $t_0$ (`\label{eq:value1}`). -/
noncomputable def discountedTrajectoryReturn (γ : ℝ) (R : E → U → ℝ) (t₀ : ℝ) (x : ℝ → E)
    (u : ℝ → U) : ℝ :=
  ∫ τ in Set.Ioi t₀, discountedRewardIntegrand γ R t₀ x u τ

theorem discountedTrajectoryReturn_def (γ : ℝ) (R : E → U → ℝ) (t₀ : ℝ) (x : ℝ → E)
    (u : ℝ → U) :
    discountedTrajectoryReturn γ R t₀ x u =
      ∫ τ in Set.Ioi t₀, discountedRewardIntegrand γ R t₀ x u τ :=
  rfl

@[simp, grind =]
theorem discountedTrajectoryReturn_apply (γ : ℝ) (R : E → U → ℝ) (t₀ : ℝ) (x : ℝ → E)
    (u : ℝ → U) :
    discountedTrajectoryReturn γ R t₀ x u =
      ∫ τ in Set.Ioi t₀, (γ ^ (τ - t₀)) * R (x τ) (u τ) :=
  rfl

end DiscountedReturnIntegrals

section ControlledDynamics

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A state-control pair $(x, u) : \mathbb{R} \to E \times U$ is a trajectory of the controlled
dynamical system $\dot{x} = f(x, u)$ starting at $(t_0, x_0)$ if $x(t_0) = x_0$ and $x$ has right
derivative $f(x(t), u(t))$ within $[t_0, \infty)$ at every time $t \ge t_0$. -/
def IsControlTrajectory (f : E → U → E) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) (u : ℝ → U) : Prop :=
  x t₀ = x₀ ∧ ∀ t ≥ t₀, HasDerivWithinAt x (f (x t) (u t)) (Set.Ici t₀) t

theorem isControlTrajectory_def (f : E → U → E) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) (u : ℝ → U) :
    IsControlTrajectory f t₀ x₀ x u =
      (x t₀ = x₀ ∧ ∀ t ≥ t₀, HasDerivWithinAt x (f (x t) (u t)) (Set.Ici t₀) t) :=
  rfl

@[simp, grind =]
theorem isControlTrajectory_iff (f : E → U → E) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) (u : ℝ → U) :
    IsControlTrajectory f t₀ x₀ x u ↔
      x t₀ = x₀ ∧ ∀ t ≥ t₀, HasDerivWithinAt x (f (x t) (u t)) (Set.Ici t₀) t :=
  Iff.rfl

theorem IsControlTrajectory.initial {f : E → U → E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → U}
    (h : IsControlTrajectory f t₀ x₀ x u) : x t₀ = x₀ :=
  h.1

theorem IsControlTrajectory.hasDerivWithinAt {f : E → U → E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E}
    {u : ℝ → U} (h : IsControlTrajectory f t₀ x₀ x u) {t : ℝ} (ht : t ≥ t₀) :
    HasDerivWithinAt x (f (x t) (u t)) (Set.Ici t₀) t :=
  h.2 t ht

/-- A trajectory with two-sided derivative $\dot{x}(t) = f(x(t), u(t))$ for all $t \ge t_0$ and
initial value $x(t_0) = x_0$ is a control trajectory on $[t_0, \infty)$. -/
theorem isControlTrajectory_of_hasDerivAt {f : E → U → E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E}
    {u : ℝ → U} (h₀ : x t₀ = x₀) (hd : ∀ t ≥ t₀, HasDerivAt x (f (x t) (u t)) t) :
    IsControlTrajectory f t₀ x₀ x u :=
  ⟨h₀, fun t ht ↦ (hd t ht).hasDerivWithinAt⟩

/-- A trajectory $(x, u)$ starting at $(t_0, x_0)$ is admissible for the infinite-horizon
discounted control problem if it satisfies the controlled ODE $\dot{x} = f(x, u)$ on
$[t_0, \infty)$ with $x(t_0) = x_0$, its velocity $\tau \mapsto f(x(\tau), u(\tau))$ is continuous
on $[t_0, \infty)$, and its discounted reward integrand is interval-integrable on $[t_0, T]$ for
every $T \ge t_0$ as well as integrable on $(t_0, \infty)$. -/
def IsAdmissibleTrajectory (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (t₀ : ℝ) (x₀ : E)
    (x : ℝ → E) (u : ℝ → U) : Prop :=
  IsControlTrajectory f t₀ x₀ x u ∧
    ContinuousOn (fun τ ↦ f (x τ) (u τ)) (Set.Ici t₀) ∧
    (∀ T ≥ t₀, IntervalIntegrable (discountedRewardIntegrand γ R t₀ x u) volume t₀ T) ∧
    IntegrableOn (discountedRewardIntegrand γ R t₀ x u) (Set.Ioi t₀) volume

theorem isAdmissibleTrajectory_def (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (t₀ : ℝ) (x₀ : E)
    (x : ℝ → E) (u : ℝ → U) :
    IsAdmissibleTrajectory γ f R t₀ x₀ x u =
      (IsControlTrajectory f t₀ x₀ x u ∧
        ContinuousOn (fun τ ↦ f (x τ) (u τ)) (Set.Ici t₀) ∧
        (∀ T ≥ t₀, IntervalIntegrable (discountedRewardIntegrand γ R t₀ x u) volume t₀ T) ∧
        IntegrableOn (discountedRewardIntegrand γ R t₀ x u) (Set.Ioi t₀) volume) :=
  rfl

@[simp, grind =]
theorem isAdmissibleTrajectory_iff (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (t₀ : ℝ) (x₀ : E)
    (x : ℝ → E) (u : ℝ → U) :
    IsAdmissibleTrajectory γ f R t₀ x₀ x u ↔
      IsControlTrajectory f t₀ x₀ x u ∧
        ContinuousOn (fun τ ↦ f (x τ) (u τ)) (Set.Ici t₀) ∧
        (∀ T ≥ t₀, IntervalIntegrable (discountedRewardIntegrand γ R t₀ x u) volume t₀ T) ∧
        IntegrableOn (discountedRewardIntegrand γ R t₀ x u) (Set.Ioi t₀) volume :=
  Iff.rfl

theorem IsAdmissibleTrajectory.isControlTrajectory {γ : ℝ} {f : E → U → E} {R : E → U → ℝ}
    {t₀ : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → U}
    (h : IsAdmissibleTrajectory γ f R t₀ x₀ x u) :
    IsControlTrajectory f t₀ x₀ x u :=
  h.1

theorem IsAdmissibleTrajectory.continuousOn_velocity {γ : ℝ} {f : E → U → E} {R : E → U → ℝ}
    {t₀ : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → U}
    (h : IsAdmissibleTrajectory γ f R t₀ x₀ x u) :
    ContinuousOn (fun τ ↦ f (x τ) (u τ)) (Set.Ici t₀) :=
  h.2.1

theorem IsAdmissibleTrajectory.intervalIntegrable {γ : ℝ} {f : E → U → E} {R : E → U → ℝ}
    {t₀ : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → U}
    (h : IsAdmissibleTrajectory γ f R t₀ x₀ x u) {T : ℝ} (hT : T ≥ t₀) :
    IntervalIntegrable (discountedRewardIntegrand γ R t₀ x u) volume t₀ T :=
  h.2.2.1 T hT

theorem IsAdmissibleTrajectory.integrableOn {γ : ℝ} {f : E → U → E} {R : E → U → ℝ}
    {t₀ : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → U}
    (h : IsAdmissibleTrajectory γ f R t₀ x₀ x u) :
    IntegrableOn (discountedRewardIntegrand γ R t₀ x u) (Set.Ioi t₀) volume :=
  h.2.2.2

/-- The set of infinite-horizon discounted returns achievable by admissible trajectories starting
at $(t_0, x_0)$. -/
def admissibleReturnSet (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (t₀ : ℝ) (x₀ : E) : Set ℝ :=
  {J : ℝ | ∃ (x : ℝ → E) (u : ℝ → U),
    IsAdmissibleTrajectory γ f R t₀ x₀ x u ∧ J = discountedTrajectoryReturn γ R t₀ x u}

theorem admissibleReturnSet_def (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (t₀ : ℝ) (x₀ : E) :
    admissibleReturnSet γ f R t₀ x₀ =
      {J : ℝ | ∃ (x : ℝ → E) (u : ℝ → U),
        IsAdmissibleTrajectory γ f R t₀ x₀ x u ∧ J = discountedTrajectoryReturn γ R t₀ x u} :=
  rfl

@[simp, grind =]
theorem mem_admissibleReturnSet_iff (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (t₀ : ℝ) (x₀ : E)
    (J : ℝ) :
    J ∈ admissibleReturnSet γ f R t₀ x₀ ↔
      ∃ (x : ℝ → E) (u : ℝ → U),
        IsAdmissibleTrajectory γ f R t₀ x₀ x u ∧ J = discountedTrajectoryReturn γ R t₀ x u :=
  Iff.rfl

/-- The optimal value function
$V^*(x_0) = \sup_{(x, u)} \int_{t_0}^\infty \gamma^{\tau - t_0} R(x(\tau), u(\tau))\,d\tau$
defined as the supremum of the set of admissible trajectory returns from $(t_0, x_0)$
(`\label{eq:value1}`, Equation (2)). -/
noncomputable def optimalValueFunction (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (t₀ : ℝ)
    (x₀ : E) : ℝ :=
  sSup (admissibleReturnSet γ f R t₀ x₀)

theorem optimalValueFunction_def (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (t₀ : ℝ) :
    optimalValueFunction γ f R t₀ = fun x₀ ↦ sSup (admissibleReturnSet γ f R t₀ x₀) :=
  rfl

@[simp, grind =]
theorem optimalValueFunction_apply (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (t₀ : ℝ) (x₀ : E) :
    optimalValueFunction γ f R t₀ x₀ = sSup (admissibleReturnSet γ f R t₀ x₀) :=
  rfl

/-- Any admissible trajectory's discounted return is bounded above by the optimal value function,
provided the admissible return set is bounded above. -/
theorem le_optimalValueFunction_of_isAdmissibleTrajectory {γ : ℝ} {f : E → U → E}
    {R : E → U → ℝ} {t₀ : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → U}
    (hAdm : IsAdmissibleTrajectory γ f R t₀ x₀ x u)
    (hBdd : BddAbove (admissibleReturnSet γ f R t₀ x₀)) :
    discountedTrajectoryReturn γ R t₀ x u ≤ optimalValueFunction γ f R t₀ x₀ :=
  le_csSup hBdd ⟨x, u, hAdm, rfl⟩

/-- If every admissible trajectory from $(t_0, x_0)$ has discounted return at most $c$, and at
least one admissible trajectory exists, then the optimal value function at $(t_0, x_0)$ is at
most $c$. -/
theorem optimalValueFunction_le_of_forall_isAdmissibleTrajectory {γ : ℝ} {f : E → U → E}
    {R : E → U → ℝ} {t₀ : ℝ} {x₀ : E} {c : ℝ}
    (hNonempty : ∃ (x : ℝ → E) (u : ℝ → U), IsAdmissibleTrajectory γ f R t₀ x₀ x u)
    (hBound : ∀ (x : ℝ → E) (u : ℝ → U), IsAdmissibleTrajectory γ f R t₀ x₀ x u →
      discountedTrajectoryReturn γ R t₀ x u ≤ c) :
    optimalValueFunction γ f R t₀ x₀ ≤ c := by
  rcases hNonempty with ⟨x, u, hAdm⟩
  have hSetNonempty : (admissibleReturnSet γ f R t₀ x₀).Nonempty :=
    ⟨discountedTrajectoryReturn γ R t₀ x u, x, u, hAdm, rfl⟩
  apply csSup_le hSetNonempty
  rintro J ⟨x', u', hAdm', rfl⟩
  exact hBound x' u' hAdm'

end ControlledDynamics

/-! ### 2. Hamilton-Jacobi-Bellman Operators and Optimality Conditions (Section 2) -/

section HJBOperators

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Hamiltonian term $R(x, u) + D V(x)(f(x, u))$ appearing inside the supremum of the
Hamilton-Jacobi-Bellman equation (`\label{thm:1}`, Equation (3)). -/
noncomputable def hjbHamiltonianTerm (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ) (x : E)
    (u : U) : ℝ :=
  R x u + fderiv ℝ V x (f x u)

theorem hjbHamiltonianTerm_def (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ) (x : E) :
    hjbHamiltonianTerm f R V x = fun u ↦ R x u + fderiv ℝ V x (f x u) :=
  rfl

@[simp, grind =]
theorem hjbHamiltonianTerm_apply (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ) (x : E) (u : U) :
    hjbHamiltonianTerm f R V x u = R x u + fderiv ℝ V x (f x u) :=
  rfl

/-- The supremal Hamiltonian $\sup_{u \in U} \{R(x, u) + D V(x)(f(x, u))\}$ in the HJB equation
(`\label{thm:1}`, Equation (3)). -/
noncomputable def hjbSupHamiltonian (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ) (x : E) : ℝ :=
  ⨆ u : U, hjbHamiltonianTerm f R V x u

theorem hjbSupHamiltonian_def (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ) :
    hjbSupHamiltonian f R V = fun x ↦ ⨆ u : U, hjbHamiltonianTerm f R V x u :=
  rfl

@[simp, grind =]
theorem hjbSupHamiltonian_apply (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ) (x : E) :
    hjbSupHamiltonian f R V x = ⨆ u : U, hjbHamiltonianTerm f R V x u :=
  rfl

/-- For any control value $u \in U$, the Hamiltonian term at $(x, u)$ is at most the supremal
Hamiltonian at $x$, provided the range of $u \mapsto R(x, u) + D V(x)(f(x, u))$ is bounded
above. -/
theorem hjbHamiltonianTerm_le_hjbSupHamiltonian {f : E → U → E} {R : E → U → ℝ} {V : E → ℝ}
    {x : E} (hBdd : BddAbove (Set.range (hjbHamiltonianTerm f R V x))) (u : U) :
    hjbHamiltonianTerm f R V x u ≤ hjbSupHamiltonian f R V x :=
  le_ciSup hBdd u

/-- The pointwise HJB residual $V(x) \ln \gamma + R(x, u) + D V(x)(f(x, u))$ evaluated at a state
$x$ and control input $u$ (`\label{eq:optimalcontrol}`, `\label{eq:HJBLoss1}`). -/
noncomputable def hjbPointwiseResidual (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ)
    (x : E) (u : U) : ℝ :=
  V x * Real.log γ + hjbHamiltonianTerm f R V x u

theorem hjbPointwiseResidual_def (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ) (x : E) :
    hjbPointwiseResidual γ f R V x = fun u ↦ V x * Real.log γ + hjbHamiltonianTerm f R V x u :=
  rfl

@[simp, grind =]
theorem hjbPointwiseResidual_apply (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ) (x : E)
    (u : U) :
    hjbPointwiseResidual γ f R V x u = V x * Real.log γ + hjbHamiltonianTerm f R V x u :=
  rfl

/-- The full HJB equation residual
$V(x) \ln \gamma + \sup_{u \in U} \{R(x, u) + D V(x)(f(x, u))\}$ (`\label{thm:1}`, Equation (3)). -/
noncomputable def hjbEquationResidual (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ)
    (x : E) : ℝ :=
  V x * Real.log γ + hjbSupHamiltonian f R V x

theorem hjbEquationResidual_def (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ) :
    hjbEquationResidual γ f R V = fun x ↦ V x * Real.log γ + hjbSupHamiltonian f R V x :=
  rfl

@[simp, grind =]
theorem hjbEquationResidual_apply (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ) (x : E) :
    hjbEquationResidual γ f R V x = V x * Real.log γ + hjbSupHamiltonian f R V x :=
  rfl

/-- The pointwise HJB residual at $(x, u)$ is bounded above by the full HJB equation residual at
$x$, provided the Hamiltonian family at $x$ is bounded above. -/
theorem hjbPointwiseResidual_le_hjbEquationResidual {γ : ℝ} {f : E → U → E} {R : E → U → ℝ}
    {V : E → ℝ} {x : E} (hBdd : BddAbove (Set.range (hjbHamiltonianTerm f R V x))) (u : U) :
    hjbPointwiseResidual γ f R V x u ≤ hjbEquationResidual γ f R V x := by
  simpa [hjbPointwiseResidual, hjbEquationResidual] using
    hjbHamiltonianTerm_le_hjbSupHamiltonian hBdd u

/-- Condition 1 of the HJB verification characterization (`\label{thm:1}`): $V \in C^1(E)$, the
Hamiltonian family $u \mapsto R(x, u) + D V(x)(f(x, u))$ is bounded above at every $x \in E$, and
$V(x) \ln \gamma + \sup_{u \in U} \{R(x, u) + D V(x)(f(x, u))\} = 0$ holds for all $x \in E$. -/
def SatisfiesHJBEquation (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ) : Prop :=
  ContDiff ℝ 1 V ∧
    (∀ x : E, BddAbove (Set.range (hjbHamiltonianTerm f R V x))) ∧
    ∀ x : E, hjbEquationResidual γ f R V x = 0

theorem satisfiesHJBEquation_def (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ) :
    SatisfiesHJBEquation γ f R V =
      (ContDiff ℝ 1 V ∧
        (∀ x : E, BddAbove (Set.range (hjbHamiltonianTerm f R V x))) ∧
        ∀ x : E, hjbEquationResidual γ f R V x = 0) :=
  rfl

@[simp, grind =]
theorem satisfiesHJBEquation_iff (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ) :
    SatisfiesHJBEquation γ f R V ↔
      ContDiff ℝ 1 V ∧
        (∀ x : E, BddAbove (Set.range (hjbHamiltonianTerm f R V x))) ∧
        ∀ x : E, hjbEquationResidual γ f R V x = 0 :=
  Iff.rfl

theorem SatisfiesHJBEquation.contDiff {γ : ℝ} {f : E → U → E} {R : E → U → ℝ} {V : E → ℝ}
    (h : SatisfiesHJBEquation γ f R V) : ContDiff ℝ 1 V :=
  h.1

theorem SatisfiesHJBEquation.bddAbove {γ : ℝ} {f : E → U → E} {R : E → U → ℝ} {V : E → ℝ}
    (h : SatisfiesHJBEquation γ f R V) (x : E) :
    BddAbove (Set.range (hjbHamiltonianTerm f R V x)) :=
  h.2.1 x

theorem SatisfiesHJBEquation.hjbEquationResidual_eq_zero {γ : ℝ} {f : E → U → E}
    {R : E → U → ℝ} {V : E → ℝ} (h : SatisfiesHJBEquation γ f R V) (x : E) :
    hjbEquationResidual γ f R V x = 0 :=
  h.2.2 x

/-- Any solution $V$ of the HJB equation has nonpositive pointwise HJB residual
$V(x) \ln \gamma + R(x, u) + D V(x)(f(x, u)) \le 0$ for all $x \in E$ and $u \in U$. -/
theorem SatisfiesHJBEquation.hjbPointwiseResidual_nonpos {γ : ℝ} {f : E → U → E}
    {R : E → U → ℝ} {V : E → ℝ} (h : SatisfiesHJBEquation γ f R V) (x : E) (u : U) :
    hjbPointwiseResidual γ f R V x u ≤ 0 := by
  calc
    hjbPointwiseResidual γ f R V x u ≤ hjbEquationResidual γ f R V x :=
      hjbPointwiseResidual_le_hjbEquationResidual (h.bddAbove x) u
    _ = 0 := h.hjbEquationResidual_eq_zero x

/-- Condition 2 of the HJB verification characterization (`\label{eq:optimalcontrol}`,
Equation (4)): a feedback controller $u^* : E \to U$ attains the supremum in the HJB equation at
every state $x \in E$. -/
def IsHJBOptimalController (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ)
    (uStar : E → U) : Prop :=
  (∀ x : E, BddAbove (Set.range (hjbHamiltonianTerm f R V x))) ∧
    ∀ x : E, hjbPointwiseResidual γ f R V x (uStar x) = hjbEquationResidual γ f R V x

theorem isHJBOptimalController_def (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ)
    (uStar : E → U) :
    IsHJBOptimalController γ f R V uStar =
      ((∀ x : E, BddAbove (Set.range (hjbHamiltonianTerm f R V x))) ∧
        ∀ x : E, hjbPointwiseResidual γ f R V x (uStar x) = hjbEquationResidual γ f R V x) :=
  rfl

@[simp, grind =]
theorem isHJBOptimalController_iff (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ)
    (uStar : E → U) :
    IsHJBOptimalController γ f R V uStar ↔
      (∀ x : E, BddAbove (Set.range (hjbHamiltonianTerm f R V x))) ∧
        ∀ x : E, hjbPointwiseResidual γ f R V x (uStar x) = hjbEquationResidual γ f R V x :=
  Iff.rfl

theorem IsHJBOptimalController.bddAbove {γ : ℝ} {f : E → U → E} {R : E → U → ℝ} {V : E → ℝ}
    {uStar : E → U} (h : IsHJBOptimalController γ f R V uStar) (x : E) :
    BddAbove (Set.range (hjbHamiltonianTerm f R V x)) :=
  h.1 x

theorem IsHJBOptimalController.hjbPointwiseResidual_eq {γ : ℝ} {f : E → U → E} {R : E → U → ℝ}
    {V : E → ℝ} {uStar : E → U} (h : IsHJBOptimalController γ f R V uStar) (x : E) :
    hjbPointwiseResidual γ f R V x (uStar x) = hjbEquationResidual γ f R V x :=
  h.2 x

/-- Cancellation of the additive term $V(x) \ln \gamma$ in `\label{eq:optimalcontrol}` shows that
`IsHJBOptimalController` is equivalent to $u^*(x)$ attaining $\sup_{u \in U} (R(x, u) +
D V(x)(f(x, u)))$ at every state $x \in E$. -/
theorem isHJBOptimalController_iff_hjbHamiltonianTerm_eq_sup (γ : ℝ) (f : E → U → E)
    (R : E → U → ℝ) (V : E → ℝ) (uStar : E → U) :
    IsHJBOptimalController γ f R V uStar ↔
      (∀ x : E, BddAbove (Set.range (hjbHamiltonianTerm f R V x))) ∧
        ∀ x : E, hjbHamiltonianTerm f R V x (uStar x) = hjbSupHamiltonian f R V x := by
  simp [IsHJBOptimalController, hjbPointwiseResidual, hjbEquationResidual]

theorem IsHJBOptimalController.hjbHamiltonianTerm_eq_sup {γ : ℝ} {f : E → U → E} {R : E → U → ℝ}
    {V : E → ℝ} {uStar : E → U} (h : IsHJBOptimalController γ f R V uStar) (x : E) :
    hjbHamiltonianTerm f R V x (uStar x) = hjbSupHamiltonian f R V x :=
  ((isHJBOptimalController_iff_hjbHamiltonianTerm_eq_sup γ f R V uStar).mp h).2 x

theorem IsHJBOptimalController.le_hjbHamiltonianTerm {γ : ℝ} {f : E → U → E} {R : E → U → ℝ}
    {V : E → ℝ} {uStar : E → U} (h : IsHJBOptimalController γ f R V uStar) (x : E) (u : U) :
    hjbHamiltonianTerm f R V x u ≤ hjbHamiltonianTerm f R V x (uStar x) := by
  rw [h.hjbHamiltonianTerm_eq_sup x]
  exact hjbHamiltonianTerm_le_hjbSupHamiltonian (h.bddAbove x) u

/-- Equivalence of `IsHJBOptimalController` with pointwise maximization of the Hamiltonian over
$U$: a feedback law $u^* : E \to U$ is an HJB optimal controller if and only if
$R(x, u) + D V(x)(f(x, u)) \le R(x, u^*(x)) + D V(x)(f(x, u^*(x)))$ for all $x \in E$ and
$u \in U$. -/
theorem isHJBOptimalController_iff_forall_le (γ : ℝ) (f : E → U → E) (R : E → U → ℝ)
    (V : E → ℝ) (uStar : E → U) :
    IsHJBOptimalController γ f R V uStar ↔
      ∀ (x : E) (u : U), hjbHamiltonianTerm f R V x u ≤ hjbHamiltonianTerm f R V x (uStar x) := by
  rw [isHJBOptimalController_iff_hjbHamiltonianTerm_eq_sup]
  constructor
  · intro h x u
    rw [h.2 x]
    exact hjbHamiltonianTerm_le_hjbSupHamiltonian (h.1 x) u
  · intro h
    have hBdd : ∀ x : E, BddAbove (Set.range (hjbHamiltonianTerm f R V x)) := by
      intro x
      refine ⟨hjbHamiltonianTerm f R V x (uStar x), ?_⟩
      rintro _ ⟨u, rfl⟩
      exact h x u
    refine ⟨hBdd, fun x ↦ ?_⟩
    have : Nonempty U := ⟨uStar x⟩
    apply le_antisymm
    · exact hjbHamiltonianTerm_le_hjbSupHamiltonian (hBdd x) (uStar x)
    · exact ciSup_le (h x)

end HJBOperators

section HJBInnerProductGradient

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a real Hilbert space $E$, the Hamiltonian term $R(x, u) + D V(x)(f(x, u))$ coincides with
$R(x, u) + \langle \nabla V(x), f(x, u) \rangle_{\mathbb{R}}$. -/
theorem hjbHamiltonianTerm_eq_add_inner_gradient (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ)
    (x : E) (u : U) :
    hjbHamiltonianTerm f R V x u = R x u + ⟪gradient V x, f x u⟫_ℝ := by
  simp [hjbHamiltonianTerm, gradient]

end HJBInnerProductGradient

section HJBEuclideanGradient

variable {n : ℕ} {U : Type*}

/-- On $\mathbb{R}^n = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$, the Hamiltonian
term equals the coordinate inner-product formula
$R(x, u) + \sum_{i=1}^n (\nabla_x V(x))_i f_i(x, u) = R(x, u) + \nabla_x V^T(x) f(x, u)$ from
`\label{thm:1}` (Equation (3)). -/
theorem hjbHamiltonianTerm_euclidean_eq_sum (f : EuclideanSpace ℝ (Fin n) → U →
      EuclideanSpace ℝ (Fin n))
    (R : EuclideanSpace ℝ (Fin n) → U → ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : U) :
    hjbHamiltonianTerm f R V x u =
      R x u + ∑ i : Fin n, (gradient V x).ofLp i * (f x u).ofLp i := by
  rw [hjbHamiltonianTerm_eq_add_inner_gradient]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

end HJBEuclideanGradient

/-! ### 3. Physics-Informed HJB Losses, Bellman Value Loss, and Combined HJBPPO Loss -/

section HJBLosses

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exact-dynamics episode HJB loss (`\label{eq:HJBLoss1}`, Equation (5)):
$$\mathrm{MSE}_f = \frac{1}{T} \sum_{t=0}^{T-1}
  \bigl(V(x_t) \ln \gamma + R(x_t, a_t) + D V(x_t)(f(x_t, a_t))\bigr)^2.$$ -/
noncomputable def hjbEpisodeLossExact (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ)
    (T : ℕ) (x : Fin T → E) (a : Fin T → U) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, (hjbPointwiseResidual γ f R V (x t) (a t)) ^ 2

theorem hjbEpisodeLossExact_def (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ) (T : ℕ)
    (x : Fin T → E) (a : Fin T → U) :
    hjbEpisodeLossExact γ f R V T x a =
      (T : ℝ)⁻¹ * ∑ t : Fin T, (hjbPointwiseResidual γ f R V (x t) (a t)) ^ 2 :=
  rfl

@[simp, grind =]
theorem hjbEpisodeLossExact_apply (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ) (T : ℕ)
    (x : Fin T → E) (a : Fin T → U) :
    hjbEpisodeLossExact γ f R V T x a =
      (T : ℝ)⁻¹ * ∑ t : Fin T, (hjbPointwiseResidual γ f R V (x t) (a t)) ^ 2 :=
  rfl

/-- The forward finite-difference velocity approximation
$\frac{x_{t+1} - x_t}{\Delta t} = (\Delta t)^{-1} \cdot (x_{\mathrm{next}} - x_{\mathrm{curr}})$
used to approximate $f(x_t, a_t)$ in `\label{eq:HJBLoss2}` (Equation (6)). -/
noncomputable def finiteDiffVelocity (dt : ℝ) (xCurr xNext : E) : E :=
  dt⁻¹ • (xNext - xCurr)

theorem finiteDiffVelocity_def (dt : ℝ) (xCurr xNext : E) :
    finiteDiffVelocity dt xCurr xNext = dt⁻¹ • (xNext - xCurr) :=
  rfl

@[simp, grind =]
theorem finiteDiffVelocity_apply (dt : ℝ) (xCurr xNext : E) :
    finiteDiffVelocity dt xCurr xNext = dt⁻¹ • (xNext - xCurr) :=
  rfl

/-- The single-step finite-difference HJB residual
$V(x_t) \ln \gamma + R(x_t, a_t) + D V(x_t)\bigl(\frac{x_{t+1} - x_t}{\Delta t}\bigr)$
appearing in `\label{eq:HJBLoss2}` (Equation (6)). -/
noncomputable def hjbFiniteDiffResidual (γ dt : ℝ) (R : E → U → ℝ) (V : E → ℝ)
    (xCurr xNext : E) (a : U) : ℝ :=
  V xCurr * Real.log γ + R xCurr a + fderiv ℝ V xCurr (finiteDiffVelocity dt xCurr xNext)

theorem hjbFiniteDiffResidual_def (γ dt : ℝ) (R : E → U → ℝ) (V : E → ℝ) (xCurr xNext : E)
    (a : U) :
    hjbFiniteDiffResidual γ dt R V xCurr xNext a =
      V xCurr * Real.log γ + R xCurr a + fderiv ℝ V xCurr (finiteDiffVelocity dt xCurr xNext) :=
  rfl

@[simp, grind =]
theorem hjbFiniteDiffResidual_apply (γ dt : ℝ) (R : E → U → ℝ) (V : E → ℝ) (xCurr xNext : E)
    (a : U) :
    hjbFiniteDiffResidual γ dt R V xCurr xNext a =
      V xCurr * Real.log γ + R xCurr a + fderiv ℝ V xCurr (finiteDiffVelocity dt xCurr xNext) :=
  rfl

/-- When the finite-difference velocity $(x_{\mathrm{next}} - x_{\mathrm{curr}}) / \Delta t$ equals
the exact drift $f(x_{\mathrm{curr}}, a)$, the finite-difference HJB residual coincides with the
exact pointwise HJB residual. -/
theorem hjbFiniteDiffResidual_eq_hjbPointwiseResidual {γ dt : ℝ} {f : E → U → E}
    {R : E → U → ℝ} {V : E → ℝ} {xCurr xNext : E} {a : U}
    (hVel : finiteDiffVelocity dt xCurr xNext = f xCurr a) :
    hjbFiniteDiffResidual γ dt R V xCurr xNext a = hjbPointwiseResidual γ f R V xCurr a := by
  rw [hjbFiniteDiffResidual_apply, hVel, hjbPointwiseResidual_apply, hjbHamiltonianTerm_apply,
    add_assoc]

/-- The finite-difference episode HJB loss (`\label{eq:HJBLoss2}`, Equation (6)):
$$\mathrm{MSE}_f = \frac{1}{T} \sum_{t=0}^{T-1}
  \Bigl(V(x_t) \ln \gamma + R(x_t, a_t) +
    D V(x_t)\Bigl(\frac{x_{t+1} - x_t}{\Delta t}\Bigr)\Bigr)^2.$$ -/
noncomputable def hjbEpisodeLossFiniteDiff (γ dt : ℝ) (R : E → U → ℝ) (V : E → ℝ) (T : ℕ)
    (x : Fin (T + 1) → E) (a : Fin T → U) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, (hjbFiniteDiffResidual γ dt R V (x t.castSucc) (x t.succ) (a t)) ^ 2

theorem hjbEpisodeLossFiniteDiff_def (γ dt : ℝ) (R : E → U → ℝ) (V : E → ℝ) (T : ℕ)
    (x : Fin (T + 1) → E) (a : Fin T → U) :
    hjbEpisodeLossFiniteDiff γ dt R V T x a =
      (T : ℝ)⁻¹ *
        ∑ t : Fin T, (hjbFiniteDiffResidual γ dt R V (x t.castSucc) (x t.succ) (a t)) ^ 2 :=
  rfl

@[simp, grind =]
theorem hjbEpisodeLossFiniteDiff_apply (γ dt : ℝ) (R : E → U → ℝ) (V : E → ℝ) (T : ℕ)
    (x : Fin (T + 1) → E) (a : Fin T → U) :
    hjbEpisodeLossFiniteDiff γ dt R V T x a =
      (T : ℝ)⁻¹ *
        ∑ t : Fin T, (hjbFiniteDiffResidual γ dt R V (x t.castSucc) (x t.succ) (a t)) ^ 2 :=
  rfl

/-- The finite-difference HJB loss over a batch of decoupled transitions
$\{(x_{\mathrm{curr}, t}, a_t, x_{\mathrm{next}, t})\}_{t=0}^{T-1}$ (cf. Algorithm 1, line 3 and
Equation (6)):
$$\mathrm{MSE}_f = \frac{1}{T} \sum_{t=0}^{T-1}
  \Bigl(V(x_{\mathrm{curr}, t}) \ln \gamma + R(x_{\mathrm{curr}, t}, a_t) +
    D V(x_{\mathrm{curr}, t})\Bigl(\frac{x_{\mathrm{next}, t} - x_{\mathrm{curr}, t}}{\Delta
    t}\Bigr)\Bigr)^2.$$ -/
noncomputable def hjbTransitionLossFiniteDiff (γ dt : ℝ) (R : E → U → ℝ) (V : E → ℝ) (T : ℕ)
    (xCurr xNext : Fin T → E) (a : Fin T → U) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, (hjbFiniteDiffResidual γ dt R V (xCurr t) (xNext t) (a t)) ^ 2

theorem hjbTransitionLossFiniteDiff_def (γ dt : ℝ) (R : E → U → ℝ) (V : E → ℝ) (T : ℕ)
    (xCurr xNext : Fin T → E) (a : Fin T → U) :
    hjbTransitionLossFiniteDiff γ dt R V T xCurr xNext a =
      (T : ℝ)⁻¹ * ∑ t : Fin T, (hjbFiniteDiffResidual γ dt R V (xCurr t) (xNext t) (a t)) ^ 2 :=
  rfl

@[simp, grind =]
theorem hjbTransitionLossFiniteDiff_apply (γ dt : ℝ) (R : E → U → ℝ) (V : E → ℝ) (T : ℕ)
    (xCurr xNext : Fin T → E) (a : Fin T → U) :
    hjbTransitionLossFiniteDiff γ dt R V T xCurr xNext a =
      (T : ℝ)⁻¹ * ∑ t : Fin T, (hjbFiniteDiffResidual γ dt R V (xCurr t) (xNext t) (a t)) ^ 2 :=
  rfl

/-- On a chained episode `x : Fin (T + 1) → E`, the finite-difference episode HJB loss coincides
with the decoupled transition loss evaluated at `(fun t ↦ x t.castSucc)` and
`(fun t ↦ x t.succ)`. -/
theorem hjbEpisodeLossFiniteDiff_eq_hjbTransitionLossFiniteDiff (γ dt : ℝ) (R : E → U → ℝ)
    (V : E → ℝ) (T : ℕ) (x : Fin (T + 1) → E) (a : Fin T → U) :
    hjbEpisodeLossFiniteDiff γ dt R V T x a =
      hjbTransitionLossFiniteDiff γ dt R V T (fun t ↦ x t.castSucc) (fun t ↦ x t.succ) a :=
  rfl

end HJBLosses

section BellmanAndCombinedLosses

variable {E U : Type*}

/-- The one-step temporal-difference (TD) residual
$\delta_t = R_t + \gamma V_\phi(s_{t+1}) - V_\phi(s_t)$ used in Generalized Advantage Estimation
(Section 4.2, line 272). -/
def tdResidual (γ : ℝ) (R : ℝ) (vCurr vNext : ℝ) : ℝ :=
  R + γ * vNext - vCurr

theorem tdResidual_def (γ : ℝ) (R : ℝ) (vCurr vNext : ℝ) :
    tdResidual γ R vCurr vNext = R + γ * vNext - vCurr :=
  rfl

@[simp, grind =]
theorem tdResidual_apply (γ : ℝ) (R : ℝ) (vCurr vNext : ℝ) :
    tdResidual γ R vCurr vNext = R + γ * vNext - vCurr :=
  rfl

/-- The discrete-time Bellman optimality mean-squared value loss (`\label{eq:ValueLoss}`,
Equation (8)):
$$\mathrm{MSE}_u = \frac{1}{T} \sum_{t=0}^{T-1}
  \bigl(V(x_t) - (R(x_t, a_t) + \gamma V(x_{t+1}))\bigr)^2.$$ -/
noncomputable def bellmanValueLoss (γ : ℝ) (R : E → U → ℝ) (V : E → ℝ) (T : ℕ)
    (x : Fin (T + 1) → E) (a : Fin T → U) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, (V (x t.castSucc) - (R (x t.castSucc) (a t) + γ * V (x t.succ))) ^ 2

theorem bellmanValueLoss_def (γ : ℝ) (R : E → U → ℝ) (V : E → ℝ) (T : ℕ)
    (x : Fin (T + 1) → E) (a : Fin T → U) :
    bellmanValueLoss γ R V T x a =
      (T : ℝ)⁻¹ *
        ∑ t : Fin T, (V (x t.castSucc) - (R (x t.castSucc) (a t) + γ * V (x t.succ))) ^ 2 :=
  rfl

@[simp, grind =]
theorem bellmanValueLoss_apply (γ : ℝ) (R : E → U → ℝ) (V : E → ℝ) (T : ℕ)
    (x : Fin (T + 1) → E) (a : Fin T → U) :
    bellmanValueLoss γ R V T x a =
      (T : ℝ)⁻¹ *
        ∑ t : Fin T, (V (x t.castSucc) - (R (x t.castSucc) (a t) + γ * V (x t.succ))) ^ 2 :=
  rfl

/-- The combined HJBPPO value network objective
$J(\phi) = \tfrac{1}{2} \mathrm{MSE}_u + \lambda_{\mathrm{HJB}} \mathrm{MSE}_f$ combining the
discrete-time Bellman value loss $\mathrm{MSE}_u$ and the physics-informed HJB PDE residual loss
$\mathrm{MSE}_f$ (Section 4.1, line 242; Algorithm 1, line 266). -/
noncomputable def hjbppoValueLoss (lamHJB : ℝ) (mseU mseF : ℝ) : ℝ :=
  (1 / 2 : ℝ) * mseU + lamHJB * mseF

theorem hjbppoValueLoss_def (lamHJB : ℝ) (mseU mseF : ℝ) :
    hjbppoValueLoss lamHJB mseU mseF = (1 / 2 : ℝ) * mseU + lamHJB * mseF :=
  rfl

@[simp, grind =]
theorem hjbppoValueLoss_apply (lamHJB : ℝ) (mseU mseF : ℝ) :
    hjbppoValueLoss lamHJB mseU mseF = (1 / 2 : ℝ) * mseU + lamHJB * mseF :=
  rfl

end BellmanAndCombinedLosses

/-! ### 4. Algorithm 1 (`HJBPPO`), $\tanh$ PINN Value Network, and Hyperparameters -/

section AlgorithmAndArchitecture

/-- Generalized Advantage Estimation (GAE) over an episode of horizon $T$:
$A_t = \sum_{n=t}^{T-1} (\gamma \lambda)^{n-t} \delta_n$ (Section 4.2, line 272). -/
noncomputable def gaeAdvantage (γ lam : ℝ) (T : ℕ) (δ : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico t T, (γ * lam) ^ (n - t) * δ n

theorem gaeAdvantage_def (γ lam : ℝ) (T : ℕ) (δ : ℕ → ℝ) (t : ℕ) :
    gaeAdvantage γ lam T δ t = ∑ n ∈ Finset.Ico t T, (γ * lam) ^ (n - t) * δ n :=
  rfl

@[simp, grind =]
theorem gaeAdvantage_apply (γ lam : ℝ) (T : ℕ) (δ : ℕ → ℝ) (t : ℕ) :
    gaeAdvantage γ lam T δ t = ∑ n ∈ Finset.Ico t T, (γ * lam) ^ (n - t) * δ n :=
  rfl

/-- The PPO importance-sampling probability ratio
$r_t(\theta) = \frac{\pi_\theta(a_t \mid s_t)}{\pi_{\theta_{\mathrm{old}}}(a_t \mid s_t)}$
(`\label{alg:HJBPPO}`, Algorithm 1, line 263). -/
noncomputable def ppoProbabilityRatio (πNew πOld : ℝ) : ℝ :=
  πNew / πOld

theorem ppoProbabilityRatio_def (πNew πOld : ℝ) :
    ppoProbabilityRatio πNew πOld = πNew / πOld :=
  rfl

@[simp, grind =]
theorem ppoProbabilityRatio_apply (πNew πOld : ℝ) :
    ppoProbabilityRatio πNew πOld = πNew / πOld :=
  rfl

/-- The two-sided PPO clipping function
$\mathrm{clip}(r, 1 - \epsilon, 1 + \epsilon) = \max(1 - \epsilon, \min(r, 1 + \epsilon))$
(`\label{alg:HJBPPO}`, Algorithm 1, line 264). -/
def ppoClip (r eps : ℝ) : ℝ :=
  max (1 - eps) (min r (1 + eps))

theorem ppoClip_def (r eps : ℝ) :
    ppoClip r eps = max (1 - eps) (min r (1 + eps)) :=
  rfl

@[simp, grind =]
theorem ppoClip_apply (r eps : ℝ) :
    ppoClip r eps = max (1 - eps) (min r (1 + eps)) :=
  rfl

/-- The single-timestep PPO-Clipped surrogate objective term
$\min\bigl(r_t(\theta) A_t, \mathrm{clip}(r_t(\theta), 1 - \epsilon, 1 + \epsilon) A_t\bigr)$
(`\label{alg:HJBPPO}`, Algorithm 1, line 264). -/
def ppoClippedStepObjective (r A eps : ℝ) : ℝ :=
  min (r * A) (ppoClip r eps * A)

theorem ppoClippedStepObjective_def (r A eps : ℝ) :
    ppoClippedStepObjective r A eps = min (r * A) (ppoClip r eps * A) :=
  rfl

@[simp, grind =]
theorem ppoClippedStepObjective_apply (r A eps : ℝ) :
    ppoClippedStepObjective r A eps = min (r * A) (ppoClip r eps * A) :=
  rfl

/-- The episode-averaged PPO-Clipped surrogate policy objective (`\label{alg:HJBPPO}`, Algorithm 1,
line 264):
$$L(\theta) = \frac{1}{T} \sum_{t=0}^{T-1}
  \min\bigl(r_t(\theta) A_t, \mathrm{clip}(r_t(\theta), 1 - \epsilon, 1 + \epsilon) A_t\bigr).$$ -/
noncomputable def ppoClippedObjective (eps : ℝ) (T : ℕ) (r A : Fin T → ℝ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, ppoClippedStepObjective (r t) (A t) eps

theorem ppoClippedObjective_def (eps : ℝ) (T : ℕ) (r A : Fin T → ℝ) :
    ppoClippedObjective eps T r A =
      (T : ℝ)⁻¹ * ∑ t : Fin T, ppoClippedStepObjective (r t) (A t) eps :=
  rfl

@[simp, grind =]
theorem ppoClippedObjective_apply (eps : ℝ) (T : ℕ) (r A : Fin T → ℝ) :
    ppoClippedObjective eps T r A =
      (T : ℝ)⁻¹ * ∑ t : Fin T, ppoClippedStepObjective (r t) (A t) eps :=
  rfl

/-- The policy network gradient-ascent parameter update
$\theta \leftarrow \theta + \alpha_1 \nabla_\theta L(\theta)$
(`\label{alg:HJBPPO}`, Algorithm 1, line 265). -/
def ppoPolicyUpdate {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ] (α₁ : ℝ) (θ gradL : Θ) : Θ :=
  θ + α₁ • gradL

theorem ppoPolicyUpdate_def {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ] (α₁ : ℝ) (θ gradL : Θ) :
    ppoPolicyUpdate α₁ θ gradL = θ + α₁ • gradL :=
  rfl

@[simp, grind =]
theorem ppoPolicyUpdate_apply {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ] (α₁ : ℝ) (θ gradL : Θ) :
    ppoPolicyUpdate α₁ θ gradL = θ + α₁ • gradL :=
  rfl

/-- The physics-informed value network gradient-descent parameter update
$\phi \leftarrow \phi - \alpha_2 \nabla_\phi J(\phi)$
(`\label{alg:HJBPPO}`, Algorithm 1, line 267). -/
def hjbppoValueUpdate {Φ : Type*} [AddCommGroup Φ] [Module ℝ Φ] (α₂ : ℝ) (φ gradJ : Φ) : Φ :=
  φ - α₂ • gradJ

theorem hjbppoValueUpdate_def {Φ : Type*} [AddCommGroup Φ] [Module ℝ Φ] (α₂ : ℝ) (φ gradJ : Φ) :
    hjbppoValueUpdate α₂ φ gradJ = φ - α₂ • gradJ :=
  rfl

@[simp, grind =]
theorem hjbppoValueUpdate_apply {Φ : Type*} [AddCommGroup Φ] [Module ℝ Φ] (α₂ : ℝ) (φ gradJ : Φ) :
    hjbppoValueUpdate α₂ φ gradJ = φ - α₂ • gradJ :=
  rfl

/-- The hyperbolic tangent activation function $\tanh : \mathbb{R} \to \mathbb{R}$ used in the
HJBPPO value network so that $V_\phi \in C^\infty(\mathbb{R}^n) \subseteq C^1(\mathbb{R}^n)$
satisfies the regularity requirement of the HJB theorem (Section 4.2, line 253). -/
noncomputable def tanhActivation (z : ℝ) : ℝ :=
  Real.tanh z

theorem tanhActivation_def :
    tanhActivation = Real.tanh :=
  rfl

@[simp, grind =]
theorem tanhActivation_apply (z : ℝ) :
    tanhActivation z = Real.tanh z :=
  rfl

/-- A single-hidden-layer $\tanh$ physics-informed neural network value function
$V_\phi(x) = \sum_{j=1}^m c_j \tanh(\langle w_j, x \rangle + b_j) + b_0$ on
$\mathbb{R}^n = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$ (Section 4.2, line 253). -/
noncomputable def tanhValueNetwork {n m : ℕ} (w : Fin m → EuclideanSpace ℝ (Fin n))
    (b c : Fin m → ℝ) (b₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ j : Fin m, c j * tanhActivation (⟪w j, x⟫_ℝ + b j)) + b₀

theorem tanhValueNetwork_def {n m : ℕ} (w : Fin m → EuclideanSpace ℝ (Fin n))
    (b c : Fin m → ℝ) (b₀ : ℝ) :
    tanhValueNetwork w b c b₀ =
      fun x ↦ (∑ j : Fin m, c j * tanhActivation (⟪w j, x⟫_ℝ + b j)) + b₀ :=
  rfl

@[simp, grind =]
theorem tanhValueNetwork_apply {n m : ℕ} (w : Fin m → EuclideanSpace ℝ (Fin n))
    (b c : Fin m → ℝ) (b₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tanhValueNetwork w b c b₀ x =
      (∑ j : Fin m, c j * tanhActivation (⟪w j, x⟫_ℝ + b j)) + b₀ :=
  rfl

end AlgorithmAndArchitecture

end Papers.arxiv_2302_00237
