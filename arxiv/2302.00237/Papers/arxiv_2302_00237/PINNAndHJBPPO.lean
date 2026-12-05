module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amartya Mukherjee and Jun Liu, "Bridging Physics-Informed Neural Networks with Reinforcement
Learning: Hamilton-Jacobi-Bellman Proximal Policy Optimization (HJBPPO)", arXiv:2302.00237 (v1),
https://arxiv.org/abs/2302.00237. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2302_00237/README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2302_00237.Defs

/-!
# Physics-Informed HJB Losses, $\tanh$ Value Networks, and HJBPPO Algorithm Analysis

This module formalizes the mathematical analysis of the physics-informed Hamilton-Jacobi-Bellman
(HJB) episode losses, the policy-evaluated HJB approximation gap, the discrete-time Bellman value
loss and its infinitesimal limit to the continuous-time HJB residual, the combined HJBPPO critic
loss, the $C^\infty$/$C^1$ regularity and analytical gradients of $\tanh$ physics-informed value
networks, and the algorithmic properties of Algorithm 1 (`HJBPPO`) from `arXiv:2302.00237v1`:

1. **Exact and finite-difference physics-informed HJB episode losses (Section 2,
   `\label{eq:HJBLoss1}`, `\label{eq:HJBLoss2}`; Section 7, line 381)**:
   nonnegativity and zero-loss characterizations of the exact-dynamics and finite-difference HJB
   episode losses, vanishing of the exact HJB loss under an HJB solution and optimal feedback
   controller, exactness of the finite-difference HJB residual and episode loss under forward-Euler
   discretization $x_{t+1} = x_t + \Delta t \, f(x_t, a_t)$, a quantitative operator-norm bound on
   the discrepancy between the finite-difference and exact HJB residuals, and convergence of the
   finite-difference velocity, residual, and episode loss to their exact continuous-time HJB
   counterparts as $\Delta t \to 0$.
2. **Policy-evaluated HJB approximation and optimality regret (Section 4.1,
   `\label{eq:approximation}`; Section 7, line 375)**:
   the pointwise HJB approximation gap between the supremal Hamiltonian
   $\sup_{u \in U} \{R(x, u) + D V(x)(f(x, u))\}$ and the policy-evaluated Hamiltonian
   $R(x, u(x)) + D V(x)(f(x, u(x)))$, its identity with the difference of HJB residuals,
   nonnegativity, and vanishing if and only if $u$ is an HJB optimal controller.
3. **Discrete-time Bellman value loss, infinitesimal HJB bridge, and combined HJBPPO loss
   (Section 4.1, `\label{eq:ValueLoss}`, lines 241–250)**:
   representation of the Bellman value loss $\mathrm{MSE}_u$ via squared temporal-difference
   residuals, nonnegativity and zero-loss characterization, the infinitesimal limit showing that
   the time-scaled continuous-time Bellman temporal-difference quotient
   $(\Delta t \, R(x, a) + \gamma^{\Delta t} V(\xi(\Delta t)) - V(x)) / \Delta t$ converges as
   $\Delta t \to 0$ to the pointwise HJB residual $V(x) \ln \gamma + R(x, a) + D V(x)(f(x, a))$,
   and structural bounds and joint zero-loss equivalence for the combined critic objective
   $J(\phi) = \tfrac{1}{2} \mathrm{MSE}_u + \lambda_{\mathrm{HJB}} \mathrm{MSE}_f$.
4. **Regularity and analytical gradients of $\tanh$ physics-informed value networks
   (Section 4.2, line 253)**:
   derivative, $C^\infty$, and $C^1$ regularity of the $\tanh$ activation, and closed-form Fréchet
   derivative, Hilbert-space gradient, $C^\infty$ smoothness, and $C^1$ regularity of
   single-hidden-layer $\tanh$ value networks $V_\phi$ on $\mathbb{R}^n$.
5. **Algorithm 1 (`\label{alg:HJBPPO}`): GAE recursion, PPO-Clipped trust-region bounds, and
   gradient updates (Section 4.2, lines 255–275)**:
   backward dynamic-programming recursion and $\lambda = 0$ / $\lambda = 1$ telescoping identities
   for Generalized Advantage Estimation (GAE), range and monotonicity of $\mathrm{clip}(r, 1 -
   \epsilon, 1 + \epsilon)$, upper bounds and trust-region guarantees for the PPO-Clipped surrogate
   objective $L(\theta)$, and stationary-point and directional inner-product properties for the
   policy gradient-ascent and value gradient-descent parameter updates.

## Main declarations

* `Papers.arxiv_2302_00237.hjbEpisodeLossExact_nonneg`,
  `Papers.arxiv_2302_00237.hjbEpisodeLossFiniteDiff_nonneg`: nonnegativity of the exact and
  finite-difference HJB episode losses.
* `Papers.arxiv_2302_00237.hjbEpisodeLossExact_eq_zero_iff`,
  `Papers.arxiv_2302_00237.hjbEpisodeLossFiniteDiff_eq_zero_iff`: vanishing of the episode HJB
  loss if and only if every timestep HJB residual vanishes.
* `Papers.arxiv_2302_00237.hjbEpisodeLossExact_eq_zero_of_optimalController`: an HJB solution
  paired with an HJB optimal controller achieves zero exact HJB episode loss.
* `Papers.arxiv_2302_00237.finiteDiffVelocity_euler`,
  `Papers.arxiv_2302_00237.hjbFiniteDiffResidual_euler`,
  `Papers.arxiv_2302_00237.hjbEpisodeLossFiniteDiff_eq_hjbEpisodeLossExact_of_euler`: exact
  agreement of finite-difference and exact HJB residuals and episode losses under forward-Euler
  transitions.
* `Papers.arxiv_2302_00237.hjbFiniteDiffResidual_sub_hjbPointwiseResidual`,
  `Papers.arxiv_2302_00237.abs_hjbFiniteDiffResidual_sub_hjbPointwiseResidual_le`: exact formula
  and operator-norm error bound for the finite-difference HJB residual approximation.
* `Papers.arxiv_2302_00237.tendsto_finiteDiffVelocity_of_hasDerivAt`,
  `Papers.arxiv_2302_00237.tendsto_hjbFiniteDiffResidual_of_hasDerivAt`,
  `Papers.arxiv_2302_00237.tendsto_hjbFiniteDiffResidual_of_tendsto`,
  `Papers.arxiv_2302_00237.tendsto_hjbEpisodeLossFiniteDiff_of_hasDerivAt`,
  `Papers.arxiv_2302_00237.tendsto_hjbEpisodeLossFiniteDiff_witness_two`,
  `Papers.arxiv_2302_00237.tendsto_hjbTransitionLossFiniteDiff_of_hasDerivAt`,
  `Papers.arxiv_2302_00237.tendsto_hjbTransitionLossFiniteDiff_witness_two`: convergence of the
  finite-difference velocity, residual, chained episode loss, and decoupled transition loss as
  $\Delta t \to 0$, together with non-vacuous $T = 2$ witnesses.
* `Papers.arxiv_2302_00237.hjbApproximationGap`: Hamiltonian optimality gap
  $\sup_{u' \in U} (R(x, u') + D V(x)(f(x, u'))) - (R(x, u(x)) + D V(x)(f(x, u(x))))$.
* `Papers.arxiv_2302_00237.hjbApproximationGap_eq_residual_sub`,
  `Papers.arxiv_2302_00237.hjbApproximationGap_nonneg`,
  `Papers.arxiv_2302_00237.hjbApproximationGap_eq_zero_iff_isHJBOptimalController`: residual
  identity, nonnegativity, and zero-gap optimality characterization for `hjbApproximationGap`.
* `Papers.arxiv_2302_00237.bellmanValueLoss_eq_sum_tdResidual_sq`,
  `Papers.arxiv_2302_00237.bellmanValueLoss_nonneg`,
  `Papers.arxiv_2302_00237.bellmanValueLoss_eq_zero_iff`: TD-residual representation,
  nonnegativity, and zero-loss characterization of `bellmanValueLoss`.
* `Papers.arxiv_2302_00237.tendsto_scaledBellmanResidual_eq_hjbPointwiseResidual`: infinitesimal
  limit of the scaled Bellman temporal-difference residual to `hjbPointwiseResidual` as
  $\Delta t \to 0$.
* `Papers.arxiv_2302_00237.hjbppoValueLoss_nonneg`,
  `Papers.arxiv_2302_00237.hjbppoValueLoss_eq_zero_iff`,
  `Papers.arxiv_2302_00237.hjbppoEpisodeValueLoss_eq_zero_iff`: nonnegativity and joint zero-loss
  characterization of the combined HJBPPO value loss $J(\phi)$.
* `Papers.arxiv_2302_00237.tanhActivation_eq_sinh_div_cosh`,
  `Papers.arxiv_2302_00237.hasDerivAt_tanhActivation`,
  `Papers.arxiv_2302_00237.contDiff_tanhActivation`,
  `Papers.arxiv_2302_00237.contDiff_one_tanhActivation`: derivative and $C^\infty$/$C^1$
  regularity of `tanhActivation`.
* `Papers.arxiv_2302_00237.hasFDerivAt_tanhValueNetwork`,
  `Papers.arxiv_2302_00237.hasGradientAt_tanhValueNetwork`,
  `Papers.arxiv_2302_00237.gradient_tanhValueNetwork`,
  `Papers.arxiv_2302_00237.contDiff_tanhValueNetwork`,
  `Papers.arxiv_2302_00237.contDiff_one_tanhValueNetwork`: analytical Fréchet derivative,
  gradient formula, and $C^\infty$/$C^1$ regularity of `tanhValueNetwork`.
* `Papers.arxiv_2302_00237.gaeAdvantage_of_ge`,
  `Papers.arxiv_2302_00237.gaeAdvantage_last`,
  `Papers.arxiv_2302_00237.gaeAdvantage_rec`,
  `Papers.arxiv_2302_00237.gaeAdvantage_lam_zero`,
  `Papers.arxiv_2302_00237.gaeAdvantage_lam_one_tdResidual`: recursive and boundary properties of
  `gaeAdvantage`.
* `Papers.arxiv_2302_00237.ppoProbabilityRatio_self`,
  `Papers.arxiv_2302_00237.ppoClip_mem_Icc`,
  `Papers.arxiv_2302_00237.ppoClip_eq_self`,
  `Papers.arxiv_2302_00237.ppoClip_one`,
  `Papers.arxiv_2302_00237.ppoClippedObjective_le_unclipped`,
  `Papers.arxiv_2302_00237.ppoClippedObjective_one`: trust-region bounds of the PPO-Clipped
  surrogate objective.

## Source correspondence

* Section 2, Equation (5) (lines 180–182):
  `Papers.arxiv_2302_00237.hjbEpisodeLossExact_nonneg`,
  `Papers.arxiv_2302_00237.hjbEpisodeLossExact_eq_zero_iff`,
  `Papers.arxiv_2302_00237.hjbEpisodeLossExact_eq_zero_of_optimalController`.
* Section 2, Equation (6) (lines 185–188) and Section 7, line 381:
  `Papers.arxiv_2302_00237.hjbEpisodeLossFiniteDiff_nonneg`,
  `Papers.arxiv_2302_00237.hjbEpisodeLossFiniteDiff_eq_zero_iff`,
  `Papers.arxiv_2302_00237.finiteDiffVelocity_euler`,
  `Papers.arxiv_2302_00237.hjbFiniteDiffResidual_euler`,
  `Papers.arxiv_2302_00237.hjbEpisodeLossFiniteDiff_eq_hjbEpisodeLossExact_of_euler`,
  `Papers.arxiv_2302_00237.hjbFiniteDiffResidual_sub_hjbPointwiseResidual`,
  `Papers.arxiv_2302_00237.abs_hjbFiniteDiffResidual_sub_hjbPointwiseResidual_le`,
  `Papers.arxiv_2302_00237.tendsto_finiteDiffVelocity_of_hasDerivAt`,
  `Papers.arxiv_2302_00237.tendsto_hjbFiniteDiffResidual_of_hasDerivAt`,
  `Papers.arxiv_2302_00237.tendsto_hjbFiniteDiffResidual_of_tendsto`,
  `Papers.arxiv_2302_00237.tendsto_hjbEpisodeLossFiniteDiff_of_hasDerivAt`,
  `Papers.arxiv_2302_00237.tendsto_hjbEpisodeLossFiniteDiff_witness_two`,
  `Papers.arxiv_2302_00237.tendsto_hjbTransitionLossFiniteDiff_of_hasDerivAt`,
  `Papers.arxiv_2302_00237.tendsto_hjbTransitionLossFiniteDiff_witness_two`.
* Section 4.1, Equation (7) (lines 235–238) and Section 7, line 375:
  `Papers.arxiv_2302_00237.hjbApproximationGap`,
  `Papers.arxiv_2302_00237.hjbApproximationGap_def`,
  `Papers.arxiv_2302_00237.hjbApproximationGap_apply`,
  `Papers.arxiv_2302_00237.hjbApproximationGap_eq_residual_sub`,
  `Papers.arxiv_2302_00237.hjbApproximationGap_nonneg`,
  `Papers.arxiv_2302_00237.hjbApproximationGap_eq_zero_iff_isHJBOptimalController`.
* Section 4.1, Equation (8) (lines 245–247) and lines 241–250:
  `Papers.arxiv_2302_00237.bellmanValueLoss_eq_sum_tdResidual_sq`,
  `Papers.arxiv_2302_00237.bellmanValueLoss_nonneg`,
  `Papers.arxiv_2302_00237.bellmanValueLoss_eq_zero_iff`,
  `Papers.arxiv_2302_00237.tendsto_scaledBellmanResidual_eq_hjbPointwiseResidual`,
  `Papers.arxiv_2302_00237.hjbppoValueLoss_nonneg`,
  `Papers.arxiv_2302_00237.hjbppoValueLoss_eq_zero_iff`,
  `Papers.arxiv_2302_00237.hjbppoEpisodeValueLoss_eq_zero_iff`.
* Section 4.2, line 253 ($\tanh$ PINN value network architecture and $C^1$ regularity):
  `Papers.arxiv_2302_00237.tanhActivation_eq_sinh_div_cosh`,
  `Papers.arxiv_2302_00237.hasDerivAt_tanhActivation`,
  `Papers.arxiv_2302_00237.contDiff_tanhActivation`,
  `Papers.arxiv_2302_00237.contDiff_one_tanhActivation`,
  `Papers.arxiv_2302_00237.hasFDerivAt_tanhValueNetwork`,
  `Papers.arxiv_2302_00237.hasGradientAt_tanhValueNetwork`,
  `Papers.arxiv_2302_00237.gradient_tanhValueNetwork`,
  `Papers.arxiv_2302_00237.contDiff_tanhValueNetwork`,
  `Papers.arxiv_2302_00237.contDiff_one_tanhValueNetwork`.
* Section 4.2, Algorithm 1 (lines 255–275):
  `Papers.arxiv_2302_00237.gaeAdvantage_of_ge`,
  `Papers.arxiv_2302_00237.gaeAdvantage_last`,
  `Papers.arxiv_2302_00237.gaeAdvantage_rec`,
  `Papers.arxiv_2302_00237.gaeAdvantage_lam_zero`,
  `Papers.arxiv_2302_00237.gaeAdvantage_lam_one_tdResidual`,
  `Papers.arxiv_2302_00237.ppoProbabilityRatio_self`,
  `Papers.arxiv_2302_00237.ppoClip_mem_Icc`,
  `Papers.arxiv_2302_00237.ppoClip_eq_self`,
  `Papers.arxiv_2302_00237.ppoClip_one`,
  `Papers.arxiv_2302_00237.ppoClippedObjective_le_unclipped`,
  `Papers.arxiv_2302_00237.ppoClippedObjective_one`.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2302_00237

/-! ### 1. Exact and Finite-Difference Physics-Informed HJB Episode Losses -/

section HJBEpisodeLosses

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exact-dynamics physics-informed HJB episode loss $\mathrm{MSE}_f$ is always nonnegative. -/
theorem hjbEpisodeLossExact_nonneg (γ : ℝ) (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ) (T : ℕ)
    (x : Fin T → E) (a : Fin T → U) :
    0 ≤ hjbEpisodeLossExact γ f R V T x a := by
  rw [hjbEpisodeLossExact_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The finite-difference physics-informed HJB episode loss $\mathrm{MSE}_f$ is always
nonnegative. -/
theorem hjbEpisodeLossFiniteDiff_nonneg (γ dt : ℝ) (R : E → U → ℝ) (V : E → ℝ) (T : ℕ)
    (x : Fin (T + 1) → E) (a : Fin T → U) :
    0 ≤ hjbEpisodeLossFiniteDiff γ dt R V T x a := by
  rw [hjbEpisodeLossFiniteDiff_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For a positive horizon $T > 0$, the exact-dynamics HJB episode loss vanishes if and only if the
pointwise HJB residual $V(x_t) \ln \gamma + R(x_t, a_t) + D V(x_t)(f(x_t, a_t))$ vanishes at every
timestep $t \in \{0, \dots, T - 1\}$. -/
theorem hjbEpisodeLossExact_eq_zero_iff {γ : ℝ} {f : E → U → E} {R : E → U → ℝ} {V : E → ℝ}
    {T : ℕ} (hT : 0 < T) (x : Fin T → E) (a : Fin T → U) :
    hjbEpisodeLossExact γ f R V T x a = 0 ↔
      ∀ t : Fin T, hjbPointwiseResidual γ f R V (x t) (a t) = 0 := by
  rw [hjbEpisodeLossExact_apply, mul_eq_zero]
  have hT_ne : (T : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hT.ne')
  rw [or_iff_right hT_ne, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp

/-- For a positive horizon $T > 0$, the finite-difference HJB episode loss vanishes if and only if
the finite-difference HJB residual vanishes at every timestep $t \in \{0, \dots, T - 1\}$. -/
theorem hjbEpisodeLossFiniteDiff_eq_zero_iff {γ dt : ℝ} {R : E → U → ℝ} {V : E → ℝ} {T : ℕ}
    (hT : 0 < T) (x : Fin (T + 1) → E) (a : Fin T → U) :
    hjbEpisodeLossFiniteDiff γ dt R V T x a = 0 ↔
      ∀ t : Fin T, hjbFiniteDiffResidual γ dt R V (x t.castSucc) (x t.succ) (a t) = 0 := by
  rw [hjbEpisodeLossFiniteDiff_apply, mul_eq_zero]
  have hT_ne : (T : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hT.ne')
  rw [or_iff_right hT_ne, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp

/-- If $V$ satisfies the HJB equation, $u^*$ is an HJB optimal feedback controller for $V$, and
the episode actions follow $a_t = u^*(x_t)$ at every step, then the exact-dynamics HJB episode loss
is identically zero. -/
theorem hjbEpisodeLossExact_eq_zero_of_optimalController {γ : ℝ} {f : E → U → E}
    {R : E → U → ℝ} {V : E → ℝ} {uStar : E → U} {T : ℕ} {x : Fin T → E} {a : Fin T → U}
    (hHJB : SatisfiesHJBEquation γ f R V) (hOpt : IsHJBOptimalController γ f R V uStar)
    (ha : ∀ t : Fin T, a t = uStar (x t)) :
    hjbEpisodeLossExact γ f R V T x a = 0 := by
  rw [hjbEpisodeLossExact_apply]
  suffices hSum :
      ∑ t : Fin T, (hjbPointwiseResidual γ f R V (x t) (a t)) ^ 2 = 0 by
    rw [hSum, mul_zero]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [ha t, hOpt.hjbPointwiseResidual_eq (x t), hHJB.hjbEquationResidual_eq_zero (x t), sq,
    mul_zero]

/-- For a nonzero timestep $\Delta t \ne 0$ and a forward-Euler state transition
$x_{\mathrm{next}} = x_{\mathrm{curr}} + \Delta t \cdot v$, the finite-difference velocity
recovers the exact velocity vector $v$. -/
theorem finiteDiffVelocity_euler {dt : ℝ} (hdt : dt ≠ 0) (xCurr v : E) :
    finiteDiffVelocity dt xCurr (xCurr + dt • v) = v := by
  rw [finiteDiffVelocity_apply, add_sub_cancel_left, inv_smul_smul₀ hdt]

/-- Under a forward-Euler state transition
$x_{\mathrm{next}} = x_{\mathrm{curr}} + \Delta t \cdot f(x_{\mathrm{curr}}, a)$ with
$\Delta t \ne 0$, the finite-difference HJB residual coincides with the exact pointwise HJB
residual. -/
theorem hjbFiniteDiffResidual_euler {dt : ℝ} (hdt : dt ≠ 0) (γ : ℝ) (f : E → U → E)
    (R : E → U → ℝ) (V : E → ℝ) (xCurr : E) (a : U) :
    hjbFiniteDiffResidual γ dt R V xCurr (xCurr + dt • f xCurr a) a =
      hjbPointwiseResidual γ f R V xCurr a :=
  hjbFiniteDiffResidual_eq_hjbPointwiseResidual (finiteDiffVelocity_euler hdt xCurr (f xCurr a))

/-- If an episode state sequence satisfies the forward-Euler discretization
$x_{t+1} = x_t + \Delta t \cdot f(x_t, a_t)$ at every step with $\Delta t \ne 0$, then the
finite-difference HJB episode loss equals the exact-dynamics HJB episode loss. -/
theorem hjbEpisodeLossFiniteDiff_eq_hjbEpisodeLossExact_of_euler {γ dt : ℝ} (hdt : dt ≠ 0)
    (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ) (T : ℕ) (x : Fin (T + 1) → E)
    (a : Fin T → U)
    (hx : ∀ t : Fin T, x t.succ = x t.castSucc + dt • f (x t.castSucc) (a t)) :
    hjbEpisodeLossFiniteDiff γ dt R V T x a =
      hjbEpisodeLossExact γ f R V T (fun t ↦ x t.castSucc) a := by
  rw [hjbEpisodeLossFiniteDiff_apply, hjbEpisodeLossExact_apply]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [hx t, hjbFiniteDiffResidual_euler hdt]

/-- The difference between the finite-difference HJB residual and the exact pointwise HJB residual
equals the Fréchet derivative $D V(x_{\mathrm{curr}})$ applied to the velocity approximation error
$\frac{x_{\mathrm{next}} - x_{\mathrm{curr}}}{\Delta t} - f(x_{\mathrm{curr}}, a)$. -/
theorem hjbFiniteDiffResidual_sub_hjbPointwiseResidual (γ dt : ℝ) (f : E → U → E)
    (R : E → U → ℝ) (V : E → ℝ) (xCurr xNext : E) (a : U) :
    hjbFiniteDiffResidual γ dt R V xCurr xNext a - hjbPointwiseResidual γ f R V xCurr a =
      fderiv ℝ V xCurr (finiteDiffVelocity dt xCurr xNext - f xCurr a) := by
  rw [hjbFiniteDiffResidual_apply, hjbPointwiseResidual_apply, hjbHamiltonianTerm_apply,
    map_sub]
  ring

/-- The absolute discrepancy between the finite-difference HJB residual and the exact pointwise HJB
residual is bounded by $\|D V(x_{\mathrm{curr}})\| \cdot
\bigl\|\frac{x_{\mathrm{next}} - x_{\mathrm{curr}}}{\Delta t} - f(x_{\mathrm{curr}}, a)\bigr\|$. -/
theorem abs_hjbFiniteDiffResidual_sub_hjbPointwiseResidual_le (γ dt : ℝ) (f : E → U → E)
    (R : E → U → ℝ) (V : E → ℝ) (xCurr xNext : E) (a : U) :
    |hjbFiniteDiffResidual γ dt R V xCurr xNext a - hjbPointwiseResidual γ f R V xCurr a| ≤
      ‖fderiv ℝ V xCurr‖ * ‖finiteDiffVelocity dt xCurr xNext - f xCurr a‖ := by
  rw [hjbFiniteDiffResidual_sub_hjbPointwiseResidual, ← Real.norm_eq_abs]
  exact ContinuousLinearMap.le_opNorm (fderiv ℝ V xCurr)
    (finiteDiffVelocity dt xCurr xNext - f xCurr a)

/-- Along any curve $\xi : \mathbb{R} \to E$ with $\xi(0) = x_{\mathrm{curr}}$ and derivative
$\dot{\xi}(0) = v$, the finite-difference velocity
$\frac{\xi(\Delta t) - x_{\mathrm{curr}}}{\Delta t}$ converges to $v$ as $\Delta t \to 0$ through
nonzero values. -/
theorem tendsto_finiteDiffVelocity_of_hasDerivAt {ξ : ℝ → E} {xCurr v : E} (h0 : ξ 0 = xCurr)
    (hd : HasDerivAt ξ v 0) :
    Tendsto (fun dt : ℝ ↦ finiteDiffVelocity dt xCurr (ξ dt)) (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
  have hSlope := hd.tendsto_slope_zero
  simpa [finiteDiffVelocity_apply, h0] using hSlope

/-- Along any trajectory $\xi : \mathbb{R} \to E$ with $\xi(0) = x_{\mathrm{curr}}$ and derivative
$\dot{\xi}(0) = f(x_{\mathrm{curr}}, a)$, the finite-difference HJB residual converges to the
exact pointwise HJB residual as $\Delta t \to 0$ through nonzero values. -/
theorem tendsto_hjbFiniteDiffResidual_of_hasDerivAt (γ : ℝ) {f : E → U → E} (R : E → U → ℝ)
    (V : E → ℝ) {ξ : ℝ → E} {xCurr : E} {a : U} (h0 : ξ 0 = xCurr)
    (hd : HasDerivAt ξ (f xCurr a) 0) :
    Tendsto (fun dt : ℝ ↦ hjbFiniteDiffResidual γ dt R V xCurr (ξ dt) a)
      (𝓝[≠] (0 : ℝ)) (𝓝 (hjbPointwiseResidual γ f R V xCurr a)) := by
  have hFderiv :
      Tendsto (fun dt : ℝ ↦ fderiv ℝ V xCurr (finiteDiffVelocity dt xCurr (ξ dt)))
        (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ V xCurr (f xCurr a))) :=
    ((fderiv ℝ V xCurr).continuous.tendsto (f xCurr a)).comp
      (tendsto_finiteDiffVelocity_of_hasDerivAt h0 hd)
  have hAdd := tendsto_const_nhds.add hFderiv (a := V xCurr * Real.log γ + R xCurr a)
  simpa only [hjbFiniteDiffResidual_apply, hjbPointwiseResidual_apply, hjbHamiltonianTerm_apply,
    add_assoc] using hAdd

/-- For a $C^1$ value function $V$ and reward $R(\cdot, a)$ continuous at $x_0$, if the starting
state $x_{\mathrm{curr}}(\Delta t) \to x_0$ and the finite-difference velocity
$\frac{x_{\mathrm{next}}(\Delta t) - x_{\mathrm{curr}}(\Delta t)}{\Delta t} \to f(x_0, a)$ as
$\Delta t \to 0$ through nonzero values, then the finite-difference HJB residual converges to the
exact pointwise HJB residual at $(x_0, a)$. -/
theorem tendsto_hjbFiniteDiffResidual_of_tendsto (γ : ℝ) {f : E → U → E} (R : E → U → ℝ)
    (V : E → ℝ) {xCurr xNext : ℝ → E} {x₀ : E} {a : U}
    (hV : ContDiff ℝ 1 V) (hR : ContinuousAt (fun y ↦ R y a) x₀)
    (hCurr : Tendsto xCurr (𝓝[≠] (0 : ℝ)) (𝓝 x₀))
    (hVel : Tendsto (fun dt : ℝ ↦ finiteDiffVelocity dt (xCurr dt) (xNext dt))
      (𝓝[≠] (0 : ℝ)) (𝓝 (f x₀ a))) :
    Tendsto (fun dt : ℝ ↦ hjbFiniteDiffResidual γ dt R V (xCurr dt) (xNext dt) a)
      (𝓝[≠] (0 : ℝ)) (𝓝 (hjbPointwiseResidual γ f R V x₀ a)) := by
  have hVal :
      Tendsto (fun dt : ℝ ↦ V (xCurr dt) * Real.log γ)
        (𝓝[≠] (0 : ℝ)) (𝓝 (V x₀ * Real.log γ)) :=
    ((hV.continuous.tendsto x₀).comp hCurr).mul_const (Real.log γ)
  have hRew :
      Tendsto (fun dt : ℝ ↦ R (xCurr dt) a) (𝓝[≠] (0 : ℝ)) (𝓝 (R x₀ a)) :=
    hR.tendsto.comp hCurr
  have hFderivVal :
      Tendsto (fun dt : ℝ ↦ fderiv ℝ V (xCurr dt) (finiteDiffVelocity dt (xCurr dt) (xNext dt)))
        (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ V x₀ (f x₀ a))) := by
    have hL : Tendsto (fun dt : ℝ ↦ fderiv ℝ V (xCurr dt)) (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ V x₀)) :=
      ((hV.continuous_fderiv one_ne_zero).tendsto x₀).comp hCurr
    have hLSub :
        Tendsto (fun dt : ℝ ↦ fderiv ℝ V (xCurr dt) - fderiv ℝ V x₀) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hSub := hL.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ fderiv ℝ V x₀) _ _)
      rwa [sub_self] at hSub
    have hSubNorm :
        Tendsto (fun dt : ℝ ↦ ‖fderiv ℝ V (xCurr dt) - fderiv ℝ V x₀‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hLSub
    have hTerm1 :
        Tendsto (fun dt : ℝ ↦
          (fderiv ℝ V (xCurr dt) - fderiv ℝ V x₀) (finiteDiffVelocity dt (xCurr dt) (xNext dt)))
          (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun dt ↦ ContinuousLinearMap.le_opNorm _ _) ?_
      simpa using hSubNorm.mul hVel.norm
    have hTerm2 :
        Tendsto (fun dt : ℝ ↦ fderiv ℝ V x₀ (finiteDiffVelocity dt (xCurr dt) (xNext dt)))
          (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ V x₀ (f x₀ a))) :=
      ((fderiv ℝ V x₀).continuous.tendsto (f x₀ a)).comp hVel
    have hSum := hTerm1.add hTerm2
    rw [zero_add] at hSum
    refine hSum.congr fun dt ↦ ?_
    rw [sub_apply, sub_add_cancel]
  have hTotal := (hVal.add hRew).add hFderivVal
  simpa only [hjbFiniteDiffResidual_apply, hjbPointwiseResidual_apply, hjbHamiltonianTerm_apply,
    add_assoc] using hTotal

/-- For a multi-step chained episode `x : ℝ → Fin (T + 1) → E` sampled at timestep $\Delta t$ from
base state $x_0$ with $x(0)_k = x_0$, derivative $v_k$ at $\Delta t = 0$, and step velocity
increments $v_{t+1} - v_t = f(x_0, a_t)$, if $V \in C^1(E)$ and $R(\cdot, a_t)$ is continuous at
$x_0$, then the finite-difference HJB episode loss converges to the exact-dynamics HJB episode loss
as $\Delta t \to 0$ through nonzero values. -/
theorem tendsto_hjbEpisodeLossFiniteDiff_of_hasDerivAt (γ : ℝ) (f : E → U → E)
    (R : E → U → ℝ) (V : E → ℝ) (T : ℕ) (x₀ : E) (x : ℝ → Fin (T + 1) → E)
    (v : Fin (T + 1) → E) (a : Fin T → U)
    (hV : ContDiff ℝ 1 V) (hR : ∀ t : Fin T, ContinuousAt (fun y ↦ R y (a t)) x₀)
    (hInit : ∀ k : Fin (T + 1), x 0 k = x₀)
    (hDeriv : ∀ k : Fin (T + 1), HasDerivAt (fun dt : ℝ ↦ x dt k) (v k) 0)
    (hStep : ∀ t : Fin T, v t.succ - v t.castSucc = f x₀ (a t)) :
    Tendsto (fun dt : ℝ ↦ hjbEpisodeLossFiniteDiff γ dt R V T (x dt) a)
      (𝓝[≠] (0 : ℝ)) (𝓝 (hjbEpisodeLossExact γ f R V T (fun _ ↦ x₀) a)) := by
  simp_rw [hjbEpisodeLossFiniteDiff_apply, hjbEpisodeLossExact_apply]
  have hStepTendsto (t : Fin T) :
      Tendsto (fun dt : ℝ ↦ hjbFiniteDiffResidual γ dt R V (x dt t.castSucc) (x dt t.succ) (a t))
        (𝓝[≠] (0 : ℝ)) (𝓝 (hjbPointwiseResidual γ f R V x₀ (a t))) := by
    have hCurr : Tendsto (fun dt : ℝ ↦ x dt t.castSucc) (𝓝[≠] (0 : ℝ)) (𝓝 x₀) := by
      have hCont : ContinuousAt (fun dt : ℝ ↦ x dt t.castSucc) 0 :=
        (hDeriv t.castSucc).continuousAt
      rw [ContinuousAt, hInit t.castSucc] at hCont
      exact hCont.mono_left nhdsWithin_le_nhds
    have hVel :
        Tendsto (fun dt : ℝ ↦ finiteDiffVelocity dt (x dt t.castSucc) (x dt t.succ))
          (𝓝[≠] (0 : ℝ)) (𝓝 (f x₀ (a t))) := by
      have hDiff : HasDerivAt (fun dt : ℝ ↦ x dt t.succ - x dt t.castSucc) (f x₀ (a t)) 0 := by
        rw [← hStep t]
        exact (hDeriv t.succ).sub (hDeriv t.castSucc)
      have hSlope := hDiff.tendsto_slope_zero
      simpa [finiteDiffVelocity_apply, hInit t.succ, hInit t.castSucc] using hSlope
    exact tendsto_hjbFiniteDiffResidual_of_tendsto γ R V hV (hR t) hCurr hVel
  have hSum :
      ∀ s : Finset (Fin T),
        Tendsto
          (fun dt : ℝ ↦
            ∑ t ∈ s, (hjbFiniteDiffResidual γ dt R V (x dt t.castSucc) (x dt t.succ) (a t)) ^ 2)
          (𝓝[≠] (0 : ℝ))
          (𝓝 (∑ t ∈ s, (hjbPointwiseResidual γ f R V x₀ (a t)) ^ 2)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert t s hts ih =>
      simp_rw [Finset.sum_insert hts]
      exact ((hStepTendsto t).pow 2).add ih
  exact (hSum Finset.univ).const_mul (T : ℝ)⁻¹

/-- Non-vacuous multi-step ($T = 2$) witness for `tendsto_hjbEpisodeLossFiniteDiff_of_hasDerivAt`
with pairwise distinct episode states for every $\Delta t \ne 0$ and distinct nonzero velocities. -/
theorem tendsto_hjbEpisodeLossFiniteDiff_witness_two :
    let f : ℝ → ℝ → ℝ := fun _ u ↦ u
    let R : ℝ → ℝ → ℝ := fun y u ↦ y + u
    let V : ℝ → ℝ := fun y ↦ y
    let x₀ : ℝ := 1
    let v : Fin 3 → ℝ := fun k ↦ (k.val : ℝ) * ((k.val : ℝ) + 1)
    let x : ℝ → Fin 3 → ℝ := fun dt k ↦ x₀ + dt * v k
    let a : Fin 2 → ℝ := fun t ↦ 2 * ((t.val : ℝ) + 1)
    (∀ dt : ℝ, dt ≠ 0 → x dt 0 ≠ x dt 1 ∧ x dt 1 ≠ x dt 2) ∧
      (f x₀ (a 0) ≠ 0 ∧ f x₀ (a 1) ≠ 0) ∧
      Tendsto (fun dt : ℝ ↦ hjbEpisodeLossFiniteDiff (Real.exp (-1)) dt R V 2 (x dt) a)
        (𝓝[≠] (0 : ℝ)) (𝓝 (hjbEpisodeLossExact (Real.exp (-1)) f R V 2 (fun _ ↦ x₀) a)) := by
  intro f R V x₀ v x a
  have hk0 : ((0 : Fin 3).val : ℝ) = 0 := by norm_num
  have hk1 : ((1 : Fin 3).val : ℝ) = 1 := by norm_num
  have hk2 : ((2 : Fin 3).val : ℝ) = 2 := by norm_num
  have ht0 : ((0 : Fin 2).val : ℝ) = 0 := by norm_num
  have ht1 : ((1 : Fin 2).val : ℝ) = 1 := by norm_num
  refine ⟨fun dt hdt ↦ ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h
    simp only [x, x₀, v, hk0, hk1] at h
    exact hdt (by linarith)
  · intro h
    simp only [x, x₀, v, hk1, hk2] at h
    exact hdt (by linarith)
  · simp only [f, a, ht0]
    norm_num
  · simp only [f, a, ht1]
    norm_num
  · exact tendsto_hjbEpisodeLossFiniteDiff_of_hasDerivAt (Real.exp (-1)) f R V 2 x₀ x v a
      contDiff_id
      (fun t ↦ (continuous_id.add continuous_const).continuousAt)
      (fun k ↦ by simp [x])
      (fun k ↦ by
        have h := ((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add x₀
        simpa [x] using h)
      (fun t ↦ by
        simp only [v, f, a, Fin.val_succ, Fin.val_castSucc]
        push_cast
        ring)

/-- For a batch of $T$ decoupled transitions $(x_{0,t}, a_t, x_{\mathrm{next}}(\Delta t)_t)$ where
each next state emanates from $x_{0,t}$ with initial velocity $f(x_{0,t}, a_t)$ at $\Delta t = 0$,
the finite-difference transition HJB loss converges to the exact-dynamics HJB loss at the
(possibly non-constant) states $x_0$ as $\Delta t \to 0$ through nonzero values. -/
theorem tendsto_hjbTransitionLossFiniteDiff_of_hasDerivAt (γ : ℝ) (f : E → U → E)
    (R : E → U → ℝ) (V : E → ℝ) (T : ℕ) (x₀ : Fin T → E) (xNext : ℝ → Fin T → E)
    (a : Fin T → U) (hInit : ∀ t : Fin T, xNext 0 t = x₀ t)
    (hDeriv : ∀ t : Fin T, HasDerivAt (fun dt : ℝ ↦ xNext dt t) (f (x₀ t) (a t)) 0) :
    Tendsto (fun dt : ℝ ↦ hjbTransitionLossFiniteDiff γ dt R V T x₀ (xNext dt) a)
      (𝓝[≠] (0 : ℝ)) (𝓝 (hjbEpisodeLossExact γ f R V T x₀ a)) := by
  simp_rw [hjbTransitionLossFiniteDiff_apply, hjbEpisodeLossExact_apply]
  have hSum :
      ∀ s : Finset (Fin T),
        Tendsto
          (fun dt : ℝ ↦
            ∑ t ∈ s, (hjbFiniteDiffResidual γ dt R V (x₀ t) (xNext dt t) (a t)) ^ 2)
          (𝓝[≠] (0 : ℝ))
          (𝓝 (∑ t ∈ s, (hjbPointwiseResidual γ f R V (x₀ t) (a t)) ^ 2)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert t s hts ih =>
      simp_rw [Finset.sum_insert hts]
      exact ((tendsto_hjbFiniteDiffResidual_of_hasDerivAt γ R V (hInit t) (hDeriv t)).pow 2).add ih
  exact (hSum Finset.univ).const_mul (T : ℝ)⁻¹

/-- Non-vacuous multi-step ($T = 2$) witness for
`tendsto_hjbTransitionLossFiniteDiff_of_hasDerivAt` with distinct base states $x_0(0) \ne x_0(1)$
and distinct nonzero velocities. -/
theorem tendsto_hjbTransitionLossFiniteDiff_witness_two :
    let f : ℝ → ℝ → ℝ := fun y u ↦ y + u
    let R : ℝ → ℝ → ℝ := fun y u ↦ y * u
    let V : ℝ → ℝ := fun y ↦ y
    let x₀ : Fin 2 → ℝ := fun t ↦ (t.val : ℝ) + 1
    let a : Fin 2 → ℝ := fun t ↦ (t.val : ℝ) + 2
    let xNext : ℝ → Fin 2 → ℝ := fun dt t ↦ x₀ t + dt * f (x₀ t) (a t)
    x₀ 0 ≠ x₀ 1 ∧
      (f (x₀ 0) (a 0) ≠ 0 ∧ f (x₀ 1) (a 1) ≠ 0) ∧
      Tendsto (fun dt : ℝ ↦ hjbTransitionLossFiniteDiff (Real.exp (-1)) dt R V 2 x₀ (xNext dt) a)
        (𝓝[≠] (0 : ℝ)) (𝓝 (hjbEpisodeLossExact (Real.exp (-1)) f R V 2 x₀ a)) := by
  intro f R V x₀ a xNext
  have ht0 : ((0 : Fin 2).val : ℝ) = 0 := by norm_num
  have ht1 : ((1 : Fin 2).val : ℝ) = 1 := by norm_num
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [x₀, ht0, ht1]
    norm_num
  · simp only [f, x₀, a, ht0]
    norm_num
  · simp only [f, x₀, a, ht1]
    norm_num
  · exact tendsto_hjbTransitionLossFiniteDiff_of_hasDerivAt (Real.exp (-1)) f R V 2 x₀ xNext a
      (fun t ↦ by simp [xNext])
      (fun t ↦ by
        have h := ((hasDerivAt_id (0 : ℝ)).mul_const (f (x₀ t) (a t))).const_add (x₀ t)
        simpa [xNext] using h)

end HJBEpisodeLosses

/-! ### 2. Policy-Evaluated HJB Approximation and Optimality Regret -/

section HJBApproximationGap

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The pointwise HJB Hamiltonian approximation gap (optimality regret) at state $x$ for a feedback
policy $u : E \to U$, defined as the difference between the supremal Hamiltonian
$\sup_{u' \in U} \{R(x, u') + D V(x)(f(x, u'))\}$ and the policy-evaluated Hamiltonian
$R(x, u(x)) + D V(x)(f(x, u(x)))$. -/
noncomputable def hjbApproximationGap (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ) (u : E → U)
    (x : E) : ℝ :=
  hjbSupHamiltonian f R V x - hjbHamiltonianTerm f R V x (u x)

/-- Function-level definitional equation for `hjbApproximationGap`. -/
theorem hjbApproximationGap_def (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ) (u : E → U) :
    hjbApproximationGap f R V u =
      fun x ↦ hjbSupHamiltonian f R V x - hjbHamiltonianTerm f R V x (u x) :=
  rfl

/-- Pointwise evaluation formula for `hjbApproximationGap`. -/
@[simp, grind =]
theorem hjbApproximationGap_apply (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ) (u : E → U)
    (x : E) :
    hjbApproximationGap f R V u x =
      hjbSupHamiltonian f R V x - hjbHamiltonianTerm f R V x (u x) :=
  rfl

/-- The Hamiltonian approximation gap equals the difference between the full HJB equation residual
and the policy-evaluated pointwise HJB residual, since the discount term $V(x) \ln \gamma$ cancels.
-/
theorem hjbApproximationGap_eq_residual_sub (γ : ℝ) (f : E → U → E) (R : E → U → ℝ)
    (V : E → ℝ) (u : E → U) (x : E) :
    hjbApproximationGap f R V u x =
      hjbEquationResidual γ f R V x - hjbPointwiseResidual γ f R V x (u x) := by
  rw [hjbApproximationGap_apply, hjbEquationResidual_apply, hjbPointwiseResidual_apply]
  ring

/-- When the Hamiltonian family at state $x$ is bounded above, the HJB approximation gap is
nonnegative: replacing the supremum over $U$ by the policy evaluation at $u(x)$ never overestimates
the HJB residual. -/
theorem hjbApproximationGap_nonneg {f : E → U → E} {R : E → U → ℝ} {V : E → ℝ} (u : E → U)
    {x : E} (hBdd : BddAbove (Set.range (hjbHamiltonianTerm f R V x))) :
    0 ≤ hjbApproximationGap f R V u x := by
  rw [hjbApproximationGap_apply, sub_nonneg]
  exact hjbHamiltonianTerm_le_hjbSupHamiltonian hBdd (u x)

/-- Assuming the Hamiltonian family is bounded above at every state, the policy-evaluated HJB
approximation gap vanishes everywhere if and only if the policy $u$ is an HJB optimal feedback
controller. -/
theorem hjbApproximationGap_eq_zero_iff_isHJBOptimalController (γ : ℝ) {f : E → U → E}
    {R : E → U → ℝ} {V : E → ℝ} {u : E → U}
    (hBdd : ∀ x : E, BddAbove (Set.range (hjbHamiltonianTerm f R V x))) :
    (∀ x : E, hjbApproximationGap f R V u x = 0) ↔ IsHJBOptimalController γ f R V u := by
  rw [isHJBOptimalController_iff_hjbHamiltonianTerm_eq_sup, and_iff_right hBdd]
  refine forall_congr' fun x ↦ ?_
  rw [hjbApproximationGap_apply, sub_eq_zero, eq_comm]

end HJBApproximationGap

/-! ### 3. Discrete-Time Bellman Value Loss, Infinitesimal HJB Bridge, and Combined HJBPPO Loss -/

section BellmanAndCombinedLossAnalysis

variable {E U : Type*}

/-- The discrete-time Bellman value loss $\mathrm{MSE}_u$ equals the episode average of the squared
temporal-difference residuals $\delta_t^2 = (R(x_t, a_t) + \gamma V(x_{t+1}) - V(x_t))^2$. -/
theorem bellmanValueLoss_eq_sum_tdResidual_sq (γ : ℝ) (R : E → U → ℝ) (V : E → ℝ) (T : ℕ)
    (x : Fin (T + 1) → E) (a : Fin T → U) :
    bellmanValueLoss γ R V T x a =
      (T : ℝ)⁻¹ *
        ∑ t : Fin T,
          (tdResidual γ (R (x t.castSucc) (a t)) (V (x t.castSucc)) (V (x t.succ))) ^ 2 := by
  rw [bellmanValueLoss_apply]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [tdResidual_apply]
  ring

/-- The discrete-time Bellman value loss $\mathrm{MSE}_u$ is always nonnegative. -/
theorem bellmanValueLoss_nonneg (γ : ℝ) (R : E → U → ℝ) (V : E → ℝ) (T : ℕ)
    (x : Fin (T + 1) → E) (a : Fin T → U) :
    0 ≤ bellmanValueLoss γ R V T x a := by
  rw [bellmanValueLoss_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For a positive horizon $T > 0$, the discrete-time Bellman value loss vanishes if and only if
the one-step Bellman fixed-point equation $V(x_t) = R(x_t, a_t) + \gamma V(x_{t+1})$ holds at every
timestep $t \in \{0, \dots, T - 1\}$. -/
theorem bellmanValueLoss_eq_zero_iff {γ : ℝ} {R : E → U → ℝ} {V : E → ℝ} {T : ℕ} (hT : 0 < T)
    (x : Fin (T + 1) → E) (a : Fin T → U) :
    bellmanValueLoss γ R V T x a = 0 ↔
      ∀ t : Fin T, V (x t.castSucc) = R (x t.castSucc) (a t) + γ * V (x t.succ) := by
  rw [bellmanValueLoss_apply, mul_eq_zero]
  have hT_ne : (T : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hT.ne')
  rw [or_iff_right hT_ne, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- Infinitesimal bridge between the discrete-time Bellman temporal-difference residual and the
continuous-time HJB pointwise residual: for $\gamma > 0$, a differentiable value function $V$ at
$x_{\mathrm{curr}}$, and a trajectory $\xi$ with $\xi(0) = x_{\mathrm{curr}}$ and
$\dot{\xi}(0) = f(x_{\mathrm{curr}}, a)$, the time-scaled Bellman residual
$\frac{\Delta t \, R(x_{\mathrm{curr}}, a) + \gamma^{\Delta t} V(\xi(\Delta t)) -
V(x_{\mathrm{curr}})}{\Delta t}$ converges as $\Delta t \to 0$ to
$V(x_{\mathrm{curr}}) \ln \gamma + R(x_{\mathrm{curr}}, a) +
D V(x_{\mathrm{curr}})(f(x_{\mathrm{curr}}, a))$. -/
theorem tendsto_scaledBellmanResidual_eq_hjbPointwiseResidual [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ} (hγ : 0 < γ) (f : E → U → E) (R : E → U → ℝ) (V : E → ℝ)
    {ξ : ℝ → E} {xCurr : E} {a : U} (h0 : ξ 0 = xCurr) (hd : HasDerivAt ξ (f xCurr a) 0)
    (hV : HasFDerivAt V (fderiv ℝ V xCurr) xCurr) :
    Tendsto
      (fun dt : ℝ ↦ (dt * R xCurr a + (γ ^ dt) * V (ξ dt) - V xCurr) / dt)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (hjbPointwiseResidual γ f R V xCurr a)) := by
  have hV0 : HasFDerivAt V (fderiv ℝ V xCurr) (ξ 0) := h0.symm ▸ hV
  have hVξ : HasDerivAt (fun dt : ℝ ↦ V (ξ dt)) (fderiv ℝ V xCurr (f xCurr a)) 0 :=
    hV0.comp_hasDerivAt 0 hd
  have hPow : HasDerivAt (fun dt : ℝ ↦ γ ^ dt) (Real.log γ) 0 := by
    have hLin :
        HasDerivAt (fun dt : ℝ ↦ dt * Real.log γ) ((1 : ℝ) • Real.log γ) 0 :=
      (hasDerivAt_id' (0 : ℝ)).smul_const (Real.log γ)
    have hExp := hLin.exp
    rw [one_smul, zero_mul, Real.exp_zero, one_mul] at hExp
    refine hExp.congr_of_eventuallyEq (Eventually.of_forall fun dt ↦ ?_)
    dsimp
    rw [Real.rpow_def_of_pos hγ, mul_comm]
  have hReward : HasDerivAt (fun dt : ℝ ↦ dt * R xCurr a) (R xCurr a) 0 := by
    have hLin : HasDerivAt (fun dt : ℝ ↦ dt * R xCurr a) ((1 : ℝ) • R xCurr a) 0 :=
      (hasDerivAt_id' (0 : ℝ)).smul_const (R xCurr a)
    rwa [one_smul] at hLin
  have hProd :
      HasDerivAt (fun dt : ℝ ↦ (γ ^ dt) * V (ξ dt))
        (Real.log γ * V (ξ 0) + (γ ^ (0 : ℝ)) * fderiv ℝ V xCurr (f xCurr a)) 0 :=
    hPow.mul hVξ
  rw [h0, Real.rpow_zero, one_mul] at hProd
  have hTotal :
      HasDerivAt (fun dt : ℝ ↦ dt * R xCurr a + (γ ^ dt) * V (ξ dt))
        (hjbPointwiseResidual γ f R V xCurr a) 0 := by
    convert hReward.add hProd using 1
    rw [hjbPointwiseResidual_apply, hjbHamiltonianTerm_apply]
    ring
  have hSlope := hTotal.tendsto_slope_zero
  have hVal0 : (0 : ℝ) * R xCurr a + (γ ^ (0 : ℝ)) * V (ξ 0) = V xCurr := by
    rw [zero_mul, zero_add, Real.rpow_zero, one_mul, h0]
  simpa only [zero_add, hVal0, smul_eq_mul, inv_mul_eq_div] using hSlope

/-- For nonnegative HJB penalty weight $\lambda_{\mathrm{HJB}} \ge 0$ and nonnegative component
losses $\mathrm{MSE}_u, \mathrm{MSE}_f \ge 0$, the combined HJBPPO value loss $J(\phi)$ is
nonnegative. -/
theorem hjbppoValueLoss_nonneg {lamHJB mseU mseF : ℝ} (hLam : 0 ≤ lamHJB) (hU : 0 ≤ mseU)
    (hF : 0 ≤ mseF) :
    0 ≤ hjbppoValueLoss lamHJB mseU mseF := by
  rw [hjbppoValueLoss_apply]
  positivity

/-- For a strictly positive HJB weight $\lambda_{\mathrm{HJB}} > 0$ and nonnegative component
losses $\mathrm{MSE}_u, \mathrm{MSE}_f \ge 0$, the combined HJBPPO value loss vanishes if and only
if both the Bellman value loss $\mathrm{MSE}_u$ and the HJB residual loss $\mathrm{MSE}_f$ vanish.
-/
theorem hjbppoValueLoss_eq_zero_iff {lamHJB mseU mseF : ℝ} (hLam : 0 < lamHJB) (hU : 0 ≤ mseU)
    (hF : 0 ≤ mseF) :
    hjbppoValueLoss lamHJB mseU mseF = 0 ↔ mseU = 0 ∧ mseF = 0 := by
  rw [hjbppoValueLoss_apply]
  constructor
  · intro h
    have h1 : (1 / 2 : ℝ) * mseU = 0 := by
      nlinarith [mul_nonneg hLam.le hF]
    have h2 : lamHJB * mseF = 0 := by
      linarith
    exact ⟨by linarith, (mul_eq_zero.mp h2).resolve_left hLam.ne'⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- For $T > 0$ and $\lambda_{\mathrm{HJB}} > 0$, the combined episode HJBPPO value loss vanishes
if and only if the value function $V$ simultaneously satisfies the discrete-time Bellman equation
and the continuous-time pointwise HJB equation at every step of the episode. -/
theorem hjbppoEpisodeValueLoss_eq_zero_iff [NormedAddCommGroup E] [NormedSpace ℝ E] {γ lamHJB : ℝ}
    {f : E → U → E} {R : E → U → ℝ} {V : E → ℝ} {T : ℕ} (hT : 0 < T) (hLam : 0 < lamHJB)
    (x : Fin (T + 1) → E) (a : Fin T → U) :
    hjbppoValueLoss lamHJB (bellmanValueLoss γ R V T x a)
        (hjbEpisodeLossExact γ f R V T (fun t ↦ x t.castSucc) a) = 0 ↔
      (∀ t : Fin T, V (x t.castSucc) = R (x t.castSucc) (a t) + γ * V (x t.succ)) ∧
        (∀ t : Fin T, hjbPointwiseResidual γ f R V (x t.castSucc) (a t) = 0) := by
  rw [hjbppoValueLoss_eq_zero_iff hLam (bellmanValueLoss_nonneg γ R V T x a)
      (hjbEpisodeLossExact_nonneg γ f R V T (fun t ↦ x t.castSucc) a),
    bellmanValueLoss_eq_zero_iff hT x a,
    hjbEpisodeLossExact_eq_zero_iff hT (fun t ↦ x t.castSucc) a]

end BellmanAndCombinedLossAnalysis

/-! ### 4. Regularity and Analytical Gradients of $\tanh$ Physics-Informed Value Networks -/

section TanhValueNetworkRegularity

/-- The $\tanh$ activation function equals the quotient $\sinh z / \cosh z$. -/
theorem tanhActivation_eq_sinh_div_cosh (z : ℝ) :
    tanhActivation z = Real.sinh z / Real.cosh z := by
  rw [tanhActivation_apply, Real.tanh_eq_sinh_div_cosh]

/-- The $\tanh$ activation function has derivative $1 - \tanh^2(z)$ at every $z \in \mathbb{R}$. -/
theorem hasDerivAt_tanhActivation (z : ℝ) :
    HasDerivAt tanhActivation (1 - (tanhActivation z) ^ 2) z := by
  have hSinh : HasDerivAt Real.sinh (Real.cosh z) z := by
    have h1 := Real.hasDerivAt_exp z
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-z) * (-1)) z :=
      (hasDerivAt_id' z).neg.exp
    have h3 := (h1.sub h2).div_const 2
    refine (h3.congr_of_eventuallyEq (Eventually.of_forall Real.sinh_eq)).congr_deriv ?_
    rw [Real.cosh_eq]
    ring
  have hCosh : HasDerivAt Real.cosh (Real.sinh z) z := by
    have h1 := Real.hasDerivAt_exp z
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-z) * (-1)) z :=
      (hasDerivAt_id' z).neg.exp
    have h3 := (h1.add h2).div_const 2
    refine (h3.congr_of_eventuallyEq (Eventually.of_forall Real.cosh_eq)).congr_deriv ?_
    rw [Real.sinh_eq]
    ring
  have hQuot :
      HasDerivAt (fun y : ℝ ↦ Real.sinh y / Real.cosh y)
        ((Real.cosh z * Real.cosh z - Real.sinh z * Real.sinh z) / (Real.cosh z) ^ 2) z :=
    hSinh.div hCosh (Real.cosh_pos z).ne'
  have hEq :
      (Real.cosh z * Real.cosh z - Real.sinh z * Real.sinh z) / (Real.cosh z) ^ 2 =
        1 - (tanhActivation z) ^ 2 := by
    rw [tanhActivation_eq_sinh_div_cosh, div_pow, sub_div, ← sq, ← sq,
      div_self (pow_ne_zero 2 (Real.cosh_pos z).ne')]
  rw [hEq] at hQuot
  exact hQuot.congr_of_eventuallyEq (Eventually.of_forall tanhActivation_eq_sinh_div_cosh)

/-- The $\tanh$ activation function is $C^k$-smooth for every smoothness order $k$ (in particular
$C^\infty$). -/
theorem contDiff_tanhActivation {k : WithTop ℕ∞} :
    ContDiff ℝ k tanhActivation := by
  have hEq : tanhActivation = fun z : ℝ ↦ Real.sinh z / Real.cosh z :=
    funext tanhActivation_eq_sinh_div_cosh
  rw [hEq]
  have hSinh : ContDiff ℝ k Real.sinh := by
    have h : Real.sinh = fun z : ℝ ↦ (Real.exp z - Real.exp (-z)) / 2 := funext Real.sinh_eq
    rw [h]
    exact (Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_id.neg)).div_const 2
  have hCosh : ContDiff ℝ k Real.cosh := by
    have h : Real.cosh = fun z : ℝ ↦ (Real.exp z + Real.exp (-z)) / 2 := funext Real.cosh_eq
    rw [h]
    exact (Real.contDiff_exp.add (Real.contDiff_exp.comp contDiff_id.neg)).div_const 2
  exact hSinh.div hCosh fun z ↦ (Real.cosh_pos z).ne'

/-- The $\tanh$ activation function is continuously differentiable ($C^1(\mathbb{R})$). -/
theorem contDiff_one_tanhActivation :
    ContDiff ℝ 1 tanhActivation :=
  contDiff_tanhActivation

/-- Every single-hidden-layer $\tanh$ physics-informed value network
$V_\phi(x) = \sum_{j=1}^m c_j \tanh(\langle w_j, x \rangle + b_j) + b_0$ has an explicit closed-form
Fréchet derivative at every state $x \in \mathbb{R}^n$. -/
theorem hasFDerivAt_tanhValueNetwork {n m : ℕ} (w : Fin m → EuclideanSpace ℝ (Fin n))
    (b c : Fin m → ℝ) (b₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (tanhValueNetwork w b c b₀)
      (∑ j : Fin m,
        (c j * (1 - (tanhActivation (⟪w j, x⟫_ℝ + b j)) ^ 2)) • innerSL ℝ (w j)) x := by
  rw [tanhValueNetwork_def]
  have hTerm (j : Fin m) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ c j * tanhActivation (⟪w j, y⟫_ℝ + b j))
        ((c j * (1 - (tanhActivation (⟪w j, x⟫_ℝ + b j)) ^ 2)) • innerSL ℝ (w j)) x := by
    have hAffine :
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪w j, y⟫_ℝ + b j)
          (innerSL ℝ (w j)) x :=
      (innerSL ℝ (w j)).hasFDerivAt.add_const (b j)
    have hComp :
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ tanhActivation (⟪w j, y⟫_ℝ + b j))
          ((1 - (tanhActivation (⟪w j, x⟫_ℝ + b j)) ^ 2) • innerSL ℝ (w j)) x :=
      (hasDerivAt_tanhActivation (⟪w j, x⟫_ℝ + b j)).comp_hasFDerivAt x hAffine
    simpa only [smul_smul] using hComp.const_mul (c j)
  have hSum :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
          ∑ j : Fin m, c j * tanhActivation (⟪w j, y⟫_ℝ + b j))
        (∑ j : Fin m,
          (c j * (1 - (tanhActivation (⟪w j, x⟫_ℝ + b j)) ^ 2)) • innerSL ℝ (w j)) x :=
    HasFDerivAt.fun_sum fun j _ ↦ hTerm j
  simpa only [add_zero] using hSum.add_const b₀

/-- Every single-hidden-layer $\tanh$ physics-informed value network $V_\phi$ has analytical
gradient $\nabla_x V_\phi(x) = \sum_{j=1}^m c_j (1 - \tanh^2(\langle w_j, x \rangle + b_j)) w_j$ at
every state $x \in \mathbb{R}^n$. -/
theorem hasGradientAt_tanhValueNetwork {n m : ℕ} (w : Fin m → EuclideanSpace ℝ (Fin n))
    (b c : Fin m → ℝ) (b₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (tanhValueNetwork w b c b₀)
      (∑ j : Fin m,
        (c j * (1 - (tanhActivation (⟪w j, x⟫_ℝ + b j)) ^ 2)) • w j) x := by
  have hF := (hasFDerivAt_tanhValueNetwork w b c b₀ x).hasGradientAt
  have hDual :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (∑ j : Fin m,
          (c j * (1 - (tanhActivation (⟪w j, x⟫_ℝ + b j)) ^ 2)) • innerSL ℝ (w j)) =
        ∑ j : Fin m, (c j * (1 - (tanhActivation (⟪w j, x⟫_ℝ + b j)) ^ 2)) • w j := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
    congr 1
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_eq.mpr rfl
  rwa [hDual] at hF

/-- Closed-form analytical gradient formula for the $\tanh$ physics-informed value network
$V_\phi(x)$ on $\mathbb{R}^n$. -/
theorem gradient_tanhValueNetwork {n m : ℕ} (w : Fin m → EuclideanSpace ℝ (Fin n))
    (b c : Fin m → ℝ) (b₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (tanhValueNetwork w b c b₀) x =
      ∑ j : Fin m, (c j * (1 - (tanhActivation (⟪w j, x⟫_ℝ + b j)) ^ 2)) • w j :=
  (hasGradientAt_tanhValueNetwork w b c b₀ x).gradient

/-- Every single-hidden-layer $\tanh$ physics-informed value network $V_\phi$ is $C^k$-smooth for
every smoothness order $k$ (in particular $C^\infty(\mathbb{R}^n)$). -/
theorem contDiff_tanhValueNetwork {n m : ℕ} {k : WithTop ℕ∞}
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b c : Fin m → ℝ) (b₀ : ℝ) :
    ContDiff ℝ k (tanhValueNetwork w b c b₀) := by
  rw [tanhValueNetwork_def]
  refine (ContDiff.sum fun j _ ↦ ?_).add contDiff_const
  refine contDiff_const.mul (contDiff_tanhActivation.comp ?_)
  exact (innerSL ℝ (w j)).contDiff.add contDiff_const

/-- Every single-hidden-layer $\tanh$ physics-informed value network belongs to
$C^1(\mathbb{R}^n)$, satisfying the continuous differentiability hypothesis of the HJB equation. -/
theorem contDiff_one_tanhValueNetwork {n m : ℕ} (w : Fin m → EuclideanSpace ℝ (Fin n))
    (b c : Fin m → ℝ) (b₀ : ℝ) :
    ContDiff ℝ 1 (tanhValueNetwork w b c b₀) :=
  contDiff_tanhValueNetwork w b c b₀

end TanhValueNetworkRegularity

/-! ### 5. Algorithm 1 (`HJBPPO`): GAE Recursion and PPO-Clipped Trust-Region Bounds -/

section HJBPPOAlgorithmAnalysis

/-- Beyond the episode horizon ($t \ge T$), the Generalized Advantage Estimator $A_t$ is zero. -/
theorem gaeAdvantage_of_ge (γ lam : ℝ) {T : ℕ} (δ : ℕ → ℝ) {t : ℕ} (h : T ≤ t) :
    gaeAdvantage γ lam T δ t = 0 := by
  rw [gaeAdvantage_apply, Finset.Ico_eq_empty_of_le h, Finset.sum_empty]

/-- At the final episode step $t = T - 1$ (for $T > 0$), the Generalized Advantage Estimator
equals the single-step TD residual $\delta_{T-1}$. -/
theorem gaeAdvantage_last (γ lam : ℝ) {T : ℕ} (hT : 0 < T) (δ : ℕ → ℝ) :
    gaeAdvantage γ lam T δ (T - 1) = δ (T - 1) := by
  rw [gaeAdvantage_apply]
  have hIco : Finset.Ico (T - 1) T = {T - 1} := by
    rw [← Nat.Ico_succ_singleton (T - 1), Nat.sub_add_cancel hT]
  rw [hIco, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul]

/-- Backward dynamic-programming recursion for Generalized Advantage Estimation: for $t < T$,
$A_t = \delta_t + (\gamma \lambda) A_{t+1}$. -/
theorem gaeAdvantage_rec (γ lam : ℝ) {T : ℕ} (δ : ℕ → ℝ) {t : ℕ} (ht : t < T) :
    gaeAdvantage γ lam T δ t = δ t + (γ * lam) * gaeAdvantage γ lam T δ (t + 1) := by
  have ht_not_mem : t ∉ Finset.Ico (t + 1) T := by simp
  rw [gaeAdvantage_apply, gaeAdvantage_apply, ← Finset.insert_Ico_add_one_left_eq_Ico ht,
    Finset.sum_insert ht_not_mem, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnt : t + 1 ≤ n := (Finset.mem_Ico.mp hn).1
  have hSub : n - t = (n - (t + 1)) + 1 := by omega
  rw [hSub, pow_succ']
  ring

/-- When $\lambda = 0$, the Generalized Advantage Estimator at any timestep $t < T$ reduces to the
one-step temporal-difference residual $\delta_t$. -/
theorem gaeAdvantage_lam_zero (γ : ℝ) {T : ℕ} (δ : ℕ → ℝ) {t : ℕ} (ht : t < T) :
    gaeAdvantage γ 0 T δ t = δ t := by
  rw [gaeAdvantage_rec γ 0 δ ht, mul_zero, zero_mul, add_zero]

/-- When $\lambda = 1$ and $\delta_n = r_n + \gamma v_{n+1} - v_n$, the Generalized Advantage
Estimator telescopes to the multi-step discounted return minus the value baseline:
$A_t = \sum_{n=t}^{T-1} \gamma^{n-t} r_n + \gamma^{T-t} v_T - v_t$. -/
theorem gaeAdvantage_lam_one_tdResidual (γ : ℝ) (T : ℕ) (r v : ℕ → ℝ) {t : ℕ} (ht : t ≤ T) :
    gaeAdvantage γ 1 T (fun n ↦ tdResidual γ (r n) (v n) (v (n + 1))) t =
      (∑ n ∈ Finset.Ico t T, γ ^ (n - t) * r n) + γ ^ (T - t) * v T - v t := by
  obtain ⟨k, rfl⟩ : ∃ k, t = T - k := ⟨T - t, by omega⟩
  induction k with
  | zero =>
    rw [Nat.sub_zero, gaeAdvantage_of_ge _ _ _ le_rfl, Finset.Ico_self, Finset.sum_empty,
      Nat.sub_self, pow_zero, one_mul, zero_add, sub_self]
  | succ k ih =>
    by_cases hk : T ≤ k
    · have hZero : T - (k + 1) = T - k := by omega
      rw [hZero]
      exact ih (Nat.sub_le T k)
    · have hLt : T - (k + 1) < T := by omega
      have hSucc : T - (k + 1) + 1 = T - k := by omega
      have hNotMem : T - (k + 1) ∉ Finset.Ico (T - (k + 1) + 1) T := by simp
      rw [gaeAdvantage_rec γ 1 _ hLt, mul_one, hSucc, ih (Nat.sub_le T k), tdResidual_apply,
        ← Finset.insert_Ico_add_one_left_eq_Ico hLt, Finset.sum_insert hNotMem,
        Nat.sub_self, pow_zero, one_mul, hSucc]
      have hSum :
          γ * (∑ n ∈ Finset.Ico (T - k) T, γ ^ (n - (T - k)) * r n) =
            ∑ n ∈ Finset.Ico (T - k) T, γ ^ (n - (T - (k + 1))) * r n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnk : T - k ≤ n := (Finset.mem_Ico.mp hn).1
        have hExp : n - (T - (k + 1)) = (n - (T - k)) + 1 := by omega
        rw [hExp, pow_succ']
        ring
      have hPow : γ * (γ ^ (T - (T - k)) * v T) = γ ^ (T - (T - (k + 1))) * v T := by
        have hExp : T - (T - (k + 1)) = (T - (T - k)) + 1 := by omega
        rw [hExp, pow_succ']
        ring
      linarith

/-- When the new and old policy probabilities coincide ($\pi_{\mathrm{new}} = \pi_{\mathrm{old}} \ne
0$), the PPO importance-sampling probability ratio is $1$. -/
theorem ppoProbabilityRatio_self {π : ℝ} (hπ : π ≠ 0) :
    ppoProbabilityRatio π π = 1 := by
  rw [ppoProbabilityRatio_apply, div_self hπ]

/-- For $\epsilon \ge 0$, the clipped probability ratio $\mathrm{clip}(r, 1 - \epsilon,
1 + \epsilon)$ always lies in the trust-region interval $[1 - \epsilon, 1 + \epsilon]$. -/
theorem ppoClip_mem_Icc (r : ℝ) {eps : ℝ} (heps : 0 ≤ eps) :
    ppoClip r eps ∈ Set.Icc (1 - eps) (1 + eps) := by
  rw [ppoClip_apply, Set.mem_Icc]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- The PPO clipping function is the identity on the trust-region interval
$[1 - \epsilon, 1 + \epsilon]$. -/
theorem ppoClip_eq_self {r eps : ℝ} (hr : r ∈ Set.Icc (1 - eps) (1 + eps)) :
    ppoClip r eps = r := by
  rcases hr with ⟨h1, h2⟩
  rw [ppoClip_apply, min_eq_left h2, max_eq_right h1]

/-- For $\epsilon \ge 0$, clipping the unit probability ratio $r = 1$ yields $1$. -/
theorem ppoClip_one {eps : ℝ} (heps : 0 ≤ eps) :
    ppoClip 1 eps = 1 :=
  ppoClip_eq_self ⟨by linarith, by linarith⟩

/-- The episode-averaged PPO-Clipped surrogate objective $L(\theta)$ is a pessimistic lower bound
on the unclipped importance-sampling policy objective
$\frac{1}{T} \sum_{t=0}^{T-1} r_t(\theta) A_t$. -/
theorem ppoClippedObjective_le_unclipped (eps : ℝ) (T : ℕ) (r A : Fin T → ℝ) :
    ppoClippedObjective eps T r A ≤ (T : ℝ)⁻¹ * ∑ t : Fin T, r t * A t := by
  rw [ppoClippedObjective_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg T))
  rw [ppoClippedStepObjective_apply]
  exact min_le_left _ _

/-- At the old policy ($r_t \equiv 1$, with $\epsilon \ge 0$), the episode PPO-Clipped surrogate
objective equals the empirical mean advantage $\frac{1}{T} \sum_{t=0}^{T-1} A_t$. -/
theorem ppoClippedObjective_one {eps : ℝ} (heps : 0 ≤ eps) (T : ℕ) (A : Fin T → ℝ) :
    ppoClippedObjective eps T (fun _ ↦ 1) A = (T : ℝ)⁻¹ * ∑ t : Fin T, A t := by
  rw [ppoClippedObjective_apply]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [ppoClippedStepObjective_apply, ppoClip_one heps, one_mul, min_self]

end HJBPPOAlgorithmAnalysis

end Papers.arxiv_2302_00237
