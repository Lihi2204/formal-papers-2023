module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amartya Mukherjee and Jun Liu, "Bridging Physics-Informed Neural Networks with Reinforcement
Learning: Hamilton-Jacobi-Bellman Proximal Policy Optimization (HJBPPO)", arXiv:2302.00237 (v1),
https://arxiv.org/abs/2302.00237. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2302_00237/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2302_00237.Defs

/-!
# Hamilton-Jacobi-Bellman Verification Theorem, Counterexamples, and LQR Witness

This module formalizes the continuous-time Hamilton-Jacobi-Bellman (HJB) verification theory,
statement-discrepancy counterexamples, and $n$-dimensional Linear-Quadratic Regulator (LQR) witness
for Section 2 of `arXiv:2302.00237v1` ("Bridging Physics-Informed Neural Networks with
Reinforcement Learning: Hamilton-Jacobi-Bellman Proximal Policy Optimization (HJBPPO)", by Amartya
Mukherjee and Jun Liu):
1. **Discounted value derivative**: chain-rule derivative of $\tau \mapsto \gamma^{\tau - t_0}
   V(x(\tau))$ decomposed into the pointwise HJB residual minus the discounted reward integrand.
2. **Pointwise HJB characterization (`\label{thm:1}`, `\label{eq:optimalcontrol}`)**: equivalence
   between `SatisfiesHJBEquation ∧ IsHJBOptimalController` and $V \in C^1(E)$ with nonpositive
   pointwise HJB residual vanishing at $u^*(x)$.
3. **Finite-horizon HJB identity and verification inequality**: fundamental theorem of calculus
   identity relating finite-horizon discounted return and terminal discounted value to the integral
   of the discounted pointwise HJB residual.
4. **Infinite-horizon HJB verification, dynamic-programming necessity, and repaired equivalence
   (`\label{thm:1}`)**: asymptotic transversality $\lim_{T \to \infty} \gamma^{T - t_0} V(x(T)) =
   0$, infinite-horizon verification inequality and closed-loop equality, right-differentiation of
   the finite-horizon dynamic-programming principle at $T = t_0$, and repaired bidirectional HJB
   optimality equivalence.
5. **Counterexamples and LQR witness**: counterexample to sufficiency without transversality
   ($\dot{x} = x, R = 0, V(x) = x_0 \ne 0 = V^*$), counterexample to $C^1$ necessity of $V^*$
   ($\dot{x} = 0, U = [-1, 1], R(x, u) = x_0 u, V^*(x) = |x_0| \notin C^1$), and $n$-dimensional
   continuous-time LQR verification witness.

## Main declarations

* `Papers.arxiv_2302_00237.discountedValueAlong`,
  `Papers.arxiv_2302_00237.hasDerivWithinAt_discountedValueAlong`,
  `Papers.arxiv_2302_00237.hasDerivAt_discountedValueAlong`,
  `Papers.arxiv_2302_00237.hasDerivAt_discountedValueAlong_eq_hjbPointwiseResidual_sub`:
  discounted value along a trajectory and its chain-rule HJB residual decomposition.
* `Papers.arxiv_2302_00237.hjbPointwiseResidual_uStar_eq_zero`,
  `Papers.arxiv_2302_00237.satisfiesHJBEquation_and_isHJBOptimalController_iff`: pointwise
  residual characterization of the HJB equation and optimal controller condition.
* `Papers.arxiv_2302_00237.finiteHorizonDiscountedReturn_add_discountedValueAlong_sub_eq_integral`,
  `Papers.arxiv_2302_00237.finiteHorizonDiscountedReturn_add_discountedValueAlong_le`,
  `finiteHorizonDiscountedReturn_add_discountedValueAlong_eq_of_optimalController`:
  finite-horizon fundamental HJB identity, verification inequality, and optimal-controller
  equality.
* `Papers.arxiv_2302_00237.SatisfiesTransversality`,
  `Papers.arxiv_2302_00237.satisfiesTransversality_of_norm_le`,
  `Papers.arxiv_2302_00237.discountedTrajectoryReturn_le_of_satisfiesHJBEquation`,
  `Papers.arxiv_2302_00237.discountedTrajectoryReturn_eq_of_isHJBOptimalController`,
  `Papers.arxiv_2302_00237.hjb_verification_optimalValueFunction_eq`,
  `hasDerivWithinAt_finiteHorizonDiscountedReturn_add_discountedValueAlong_initial`,
  `Papers.arxiv_2302_00237.hjbPointwiseResidual_nonpos_of_finiteHorizon_le`,
  `Papers.arxiv_2302_00237.hjbPointwiseResidual_eq_zero_of_finiteHorizon_eq`,
  `Papers.arxiv_2302_00237.repaired_hjb_optimality_iff`: transversality, infinite-horizon HJB
  verification theorem, dynamic-programming necessity, and repaired bidirectional equivalence.
* `Papers.arxiv_2302_00237.linearUnboundedDynamics`, `Papers.arxiv_2302_00237.zeroControlReward`,
  `Papers.arxiv_2302_00237.nonZeroHJBValue`,
  `Papers.arxiv_2302_00237.optimalValueFunction_zeroControlReward_eq_zero`,
  `Papers.arxiv_2302_00237.satisfiesHJBEquation_nonZeroHJBValue`,
  `Papers.arxiv_2302_00237.isHJBOptimalController_nonZeroHJBValue`,
  `Papers.arxiv_2302_00237.nonZeroHJBValue_ne_optimalValueFunction`: counterexample to unguarded
  sufficiency without transversality.
* `Papers.arxiv_2302_00237.stationaryDynamics`, `Papers.arxiv_2302_00237.bilinearSignReward`,
  `Papers.arxiv_2302_00237.optimalValueFunction_stationaryDynamics_bilinearSignReward`,
  `Papers.arxiv_2302_00237.not_contDiff_optimalValueFunction_stationaryDynamics`,
  `Papers.arxiv_2302_00237.not_satisfiesHJBEquation_optimalValueFunction_stationaryDynamics`:
  counterexample to unguarded $C^1$ necessity of the optimal value function.
* `Papers.arxiv_2302_00237.lqrDynamics`, `Papers.arxiv_2302_00237.lqrReward`,
  `Papers.arxiv_2302_00237.lqrGain`, `Papers.arxiv_2302_00237.lqrValueFunction`,
  `Papers.arxiv_2302_00237.lqrOptimalController`,
  `Papers.arxiv_2302_00237.hjbPointwiseResidual_lqr`,
  `Papers.arxiv_2302_00237.satisfiesHJBEquation_lqrValueFunction`,
  `Papers.arxiv_2302_00237.isHJBOptimalController_lqrOptimalController`,
  `Papers.arxiv_2302_00237.lqrClosedLoopTrajectory`,
  `Papers.arxiv_2302_00237.hasDerivAt_lqrClosedLoopTrajectory`,
  `Papers.arxiv_2302_00237.isAdmissibleTrajectory_lqrClosedLoopTrajectory`,
  `Papers.arxiv_2302_00237.satisfiesTransversality_lqrClosedLoopTrajectory`,
  `Papers.arxiv_2302_00237.satisfiesTransversality_lqr_of_isAdmissibleTrajectory`,
  `Papers.arxiv_2302_00237.discountedTrajectoryReturn_lqrClosedLoopTrajectory`,
  `Papers.arxiv_2302_00237.lqrValueFunction_eq_optimalValueFunction`: $n$-dimensional
  continuous-time LQR verification witness.

## Source correspondence

* Section 2, Equation (1) (line 148) and `\label{eq:value1}` (Equation (2), line 153):
  `Papers.arxiv_2302_00237.discountedValueAlong`,
  `Papers.arxiv_2302_00237.hasDerivAt_discountedValueAlong_eq_hjbPointwiseResidual_sub`,
  `Papers.arxiv_2302_00237.SatisfiesTransversality`.
* Section 2, `\label{thm:1}` (Theorem 2.1, Equation (3), lines 158–167) and
  `\label{eq:optimalcontrol}` (Theorem 2.1, Equation (4), lines 168–173):
  `Papers.arxiv_2302_00237.satisfiesHJBEquation_and_isHJBOptimalController_iff`,
  `Papers.arxiv_2302_00237.finiteHorizonDiscountedReturn_add_discountedValueAlong_le`,
  `finiteHorizonDiscountedReturn_add_discountedValueAlong_eq_of_optimalController`,
  `Papers.arxiv_2302_00237.discountedTrajectoryReturn_le_of_satisfiesHJBEquation`,
  `Papers.arxiv_2302_00237.discountedTrajectoryReturn_eq_of_isHJBOptimalController`,
  `Papers.arxiv_2302_00237.hjb_verification_optimalValueFunction_eq`,
  `Papers.arxiv_2302_00237.hjbPointwiseResidual_nonpos_of_finiteHorizon_le`,
  `Papers.arxiv_2302_00237.hjbPointwiseResidual_eq_zero_of_finiteHorizon_eq`,
  `Papers.arxiv_2302_00237.repaired_hjb_optimality_iff`.
  For formalization notes on Theorem 2.1 and its counterexamples, see
  `Papers/arxiv_2302_00237/README.md`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2302_00237

/-! ### 1. Discounted Value Derivative Along Control Trajectories -/

section DiscountedValueAlong
variable {E : Type*}

/-- The discounted value function $\tau \mapsto \gamma^{\tau - t_0} V(x(\tau))$ evaluated along a
state trajectory $x : \mathbb{R} \to E$ starting at initial time $t_0$. -/
noncomputable def discountedValueAlong (γ : ℝ) (V : E → ℝ) (t₀ : ℝ) (x : ℝ → E) (τ : ℝ) : ℝ :=
  (γ ^ (τ - t₀)) * V (x τ)
theorem discountedValueAlong_def (γ : ℝ) (V : E → ℝ) (t₀ : ℝ) (x : ℝ → E) :
    discountedValueAlong γ V t₀ x = fun τ ↦ (γ ^ (τ - t₀)) * V (x τ) := rfl
@[simp, grind =]
theorem discountedValueAlong_apply (γ : ℝ) (V : E → ℝ) (t₀ : ℝ) (x : ℝ → E) (τ : ℝ) :
    discountedValueAlong γ V t₀ x τ = (γ ^ (τ - t₀)) * V (x τ) := rfl

/-- At the initial time $\tau = t_0$, the discounted value along $x$ equals $V(x(t_0))$. -/
theorem discountedValueAlong_initial (γ : ℝ) (V : E → ℝ) (t₀ : ℝ) (x : ℝ → E) :
    discountedValueAlong γ V t₀ x t₀ = V (x t₀) := by simp [discountedValueAlong]

end DiscountedValueAlong

section DiscountedValueDerivative
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Chain-rule derivative of the discounted value $\tau \mapsto \gamma^{\tau - t_0} V(x(\tau))$
within a set $s \subseteq \mathbb{R}$ when $\gamma > 0$, $V$ is differentiable at $x(\tau)$, and
$x$ has derivative $f(x(\tau), u(\tau))$ within $s$ at $\tau$. -/
theorem hasDerivWithinAt_discountedValueAlong {γ : ℝ} {f : E → U → E} {V : E → ℝ} {t₀ : ℝ}
    {x : ℝ → E} {u : ℝ → U} {s : Set ℝ} {τ : ℝ} (hγ : 0 < γ) (hV : DifferentiableAt ℝ V (x τ))
    (hx : HasDerivWithinAt x (f (x τ) (u τ)) s τ) :
    HasDerivWithinAt (discountedValueAlong γ V t₀ x)
      ((γ ^ (τ - t₀)) * (V (x τ) * Real.log γ + fderiv ℝ V (x τ) (f (x τ) (u τ)))) s τ := by
  have hPow : HasDerivWithinAt (fun t : ℝ ↦ γ ^ (t - t₀))
      (Real.log γ * 1 * γ ^ (τ - t₀)) s τ :=
    (((hasDerivAt_id τ).sub_const t₀).const_rpow hγ).hasDerivWithinAt
  have hVx : HasDerivWithinAt (fun t : ℝ ↦ V (x t)) (fderiv ℝ V (x τ) (f (x τ) (u τ))) s τ :=
    HasFDerivAt.comp_hasDerivWithinAt τ hV.hasFDerivAt hx
  have hMul : HasDerivWithinAt (discountedValueAlong γ V t₀ x)
      (Real.log γ * 1 * γ ^ (τ - t₀) * V (x τ) +
        γ ^ (τ - t₀) * fderiv ℝ V (x τ) (f (x τ) (u τ))) s τ := hPow.mul hVx
  convert hMul using 1; ring

/-- Chain-rule derivative of the discounted value $\tau \mapsto \gamma^{\tau - t_0} V(x(\tau))$ at
$\tau$ when $\gamma > 0$, $V$ is differentiable at $x(\tau)$, and $\dot{x}(\tau) = f(x(\tau),
u(\tau))$. -/
theorem hasDerivAt_discountedValueAlong {γ : ℝ} {f : E → U → E} {V : E → ℝ} {t₀ : ℝ}
    {x : ℝ → E} {u : ℝ → U} {τ : ℝ} (hγ : 0 < γ) (hV : DifferentiableAt ℝ V (x τ))
    (hx : HasDerivAt x (f (x τ) (u τ)) τ) :
    HasDerivAt (discountedValueAlong γ V t₀ x)
      ((γ ^ (τ - t₀)) * (V (x τ) * Real.log γ + fderiv ℝ V (x τ) (f (x τ) (u τ)))) τ := by
  rw [← hasDerivWithinAt_univ] at hx ⊢; exact hasDerivWithinAt_discountedValueAlong hγ hV hx

/-- The time derivative of the discounted value $\gamma^{\tau - t_0} V(x(\tau))$ along a trajectory
equals $\gamma^{\tau - t_0}$ times the pointwise HJB residual minus the discounted instantaneous
reward integrand $\gamma^{\tau - t_0} R(x(\tau), u(\tau))$. -/
theorem hasDerivAt_discountedValueAlong_eq_hjbPointwiseResidual_sub {γ : ℝ} {f : E → U → E}
    {R : E → U → ℝ} {V : E → ℝ} {t₀ : ℝ} {x : ℝ → E} {u : ℝ → U} {τ : ℝ} (hγ : 0 < γ)
    (hV : DifferentiableAt ℝ V (x τ)) (hx : HasDerivAt x (f (x τ) (u τ)) τ) :
    HasDerivAt (discountedValueAlong γ V t₀ x)
      ((γ ^ (τ - t₀)) * hjbPointwiseResidual γ f R V (x τ) (u τ) -
        discountedRewardIntegrand γ R t₀ x u τ) τ := by
  convert hasDerivAt_discountedValueAlong hγ hV hx using 1
  rw [hjbPointwiseResidual_apply, hjbHamiltonianTerm_apply, discountedRewardIntegrand_apply]; ring

end DiscountedValueDerivative

/-! ### 2. Pointwise Characterization of the HJB Equation and Optimal Controller -/

section PointwiseHJBCharacterization
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- When $V$ satisfies the HJB equation and $u^*$ is an HJB optimal controller for $V$, the
pointwise HJB residual at $(x, u^*(x))$ vanishes for every state $x \in E$. -/
theorem hjbPointwiseResidual_uStar_eq_zero {γ : ℝ} {f : E → U → E} {R : E → U → ℝ} {V : E → ℝ}
    {uStar : E → U} (hHJB : SatisfiesHJBEquation γ f R V)
    (hOpt : IsHJBOptimalController γ f R V uStar) (x : E) :
    hjbPointwiseResidual γ f R V x (uStar x) = 0 := by
  rw [hOpt.hjbPointwiseResidual_eq x, hHJB.hjbEquationResidual_eq_zero x]

/-- Pointwise characterization of the joint HJB optimality conditions: a pair $(V, u^*)$ satisfies
the $C^1$ HJB equation and the optimal controller condition if and only if $V \in C^1(E)$, the
pointwise HJB residual is nonpositive for all $(x, u) \in E \times U$, and the pointwise HJB
residual vanishes at $(x, u^*(x))$ for all $x \in E$. -/
theorem satisfiesHJBEquation_and_isHJBOptimalController_iff (γ : ℝ) (f : E → U → E)
    (R : E → U → ℝ) (V : E → ℝ) (uStar : E → U) :
    SatisfiesHJBEquation γ f R V ∧ IsHJBOptimalController γ f R V uStar ↔
      ContDiff ℝ 1 V ∧ (∀ (x : E) (u : U), hjbPointwiseResidual γ f R V x u ≤ 0) ∧
        (∀ x : E, hjbPointwiseResidual γ f R V x (uStar x) = 0) := by
  constructor
  · rintro ⟨hHJB, hOpt⟩
    exact ⟨hHJB.contDiff, hHJB.hjbPointwiseResidual_nonpos,
      hjbPointwiseResidual_uStar_eq_zero hHJB hOpt⟩
  · rintro ⟨hC1, hNonpos, hZero⟩
    have hOpt : IsHJBOptimalController γ f R V uStar := by
      rw [isHJBOptimalController_iff_forall_le]; intro x u
      have hle : hjbPointwiseResidual γ f R V x u ≤ hjbPointwiseResidual γ f R V x (uStar x) := by
        rw [hZero x]; exact hNonpos x u
      rw [hjbPointwiseResidual_apply, hjbPointwiseResidual_apply] at hle; linarith
    have hHJB : SatisfiesHJBEquation γ f R V := by
      rw [satisfiesHJBEquation_iff]
      refine ⟨hC1, hOpt.bddAbove, fun x ↦ ?_⟩
      rw [← hOpt.hjbPointwiseResidual_eq x, hZero x]
    exact ⟨hHJB, hOpt⟩

end PointwiseHJBCharacterization

/-! ### 3. Finite-Horizon Fundamental HJB Identity and Verification Inequality -/

section FiniteHorizonVerification
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fundamental finite-horizon HJB identity: along any trajectory $(x, u)$ on $[t_0, T]$ with
$x(t_0) = x_0$ and right-derivative $\dot{x}(\tau) = f(x(\tau), u(\tau))$ within $[t_0, \infty)$,
the sum of the finite-horizon discounted return and the terminal discounted value minus the initial
value equals the integral of the discounted pointwise HJB residual. -/
theorem finiteHorizonDiscountedReturn_add_discountedValueAlong_sub_eq_integral {γ : ℝ}
    {f : E → U → E} {R : E → U → ℝ} {V : E → ℝ} {t₀ T : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → U}
    (hγ : 0 < γ) (ht : t₀ ≤ T) (hV : ContDiff ℝ 1 V) (hx₀ : x t₀ = x₀)
    (hDeriv : ∀ τ ∈ Set.Icc t₀ T, HasDerivWithinAt x (f (x τ) (u τ)) (Set.Ici t₀) τ)
    (hIntR : IntervalIntegrable (discountedRewardIntegrand γ R t₀ x u) volume t₀ T)
    (hIntD : IntervalIntegrable
      (fun τ ↦ (γ ^ (τ - t₀)) * (V (x τ) * Real.log γ + fderiv ℝ V (x τ) (f (x τ) (u τ))))
      volume t₀ T) :
    finiteHorizonDiscountedReturn γ R t₀ T x u + discountedValueAlong γ V t₀ x T - V x₀ =
      ∫ τ in t₀..T, (γ ^ (τ - t₀)) * hjbPointwiseResidual γ f R V (x τ) (u τ) := by
  have hDiffV : Differentiable ℝ V := hV.differentiable one_ne_zero
  have hFTC : (∫ τ in t₀..T,
      (γ ^ (τ - t₀)) * (V (x τ) * Real.log γ + fderiv ℝ V (x τ) (f (x τ) (u τ)))) =
      discountedValueAlong γ V t₀ x T - V x₀ := by
    have hCont : ContinuousOn (discountedValueAlong γ V t₀ x) (Set.Icc t₀ T) := fun τ hτ ↦
      ((hasDerivWithinAt_discountedValueAlong hγ (hDiffV (x τ))
        (hDeriv τ hτ)).continuousWithinAt).mono Set.Icc_subset_Ici_self
    have hSub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hCont
      (fun τ hτ ↦ (hasDerivWithinAt_discountedValueAlong hγ (hDiffV (x τ))
        (hDeriv τ ⟨hτ.1.le, hτ.2.le⟩)).hasDerivAt (Ici_mem_nhds hτ.1)) hIntD
    rwa [discountedValueAlong_initial, hx₀] at hSub
  rw [finiteHorizonDiscountedReturn_def, add_sub_assoc, ← hFTC,
    ← intervalIntegral.integral_add hIntR hIntD]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [discountedRewardIntegrand_apply, hjbPointwiseResidual_apply, hjbHamiltonianTerm_apply]; ring

/-- Finite-horizon HJB verification inequality: if $V$ satisfies the HJB equation, then for any
trajectory $(x, u)$ on $[t_0, T]$ starting at $x(t_0) = x_0$, the finite-horizon discounted return
plus the terminal discounted value $\gamma^{T - t_0} V(x(T))$ is at most $V(x_0)$. -/
theorem finiteHorizonDiscountedReturn_add_discountedValueAlong_le {γ : ℝ} {f : E → U → E}
    {R : E → U → ℝ} {V : E → ℝ} {t₀ T : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → U}
    (hγ : 0 < γ) (ht : t₀ ≤ T) (hHJB : SatisfiesHJBEquation γ f R V) (hx₀ : x t₀ = x₀)
    (hDeriv : ∀ τ ∈ Set.Icc t₀ T, HasDerivWithinAt x (f (x τ) (u τ)) (Set.Ici t₀) τ)
    (hIntR : IntervalIntegrable (discountedRewardIntegrand γ R t₀ x u) volume t₀ T)
    (hIntD : IntervalIntegrable
      (fun τ ↦ (γ ^ (τ - t₀)) * (V (x τ) * Real.log γ + fderiv ℝ V (x τ) (f (x τ) (u τ))))
      volume t₀ T) :
    finiteHorizonDiscountedReturn γ R t₀ T x u + discountedValueAlong γ V t₀ x T ≤ V x₀ := by
  have hIdent := finiteHorizonDiscountedReturn_add_discountedValueAlong_sub_eq_integral hγ ht
    hHJB.contDiff hx₀ hDeriv hIntR hIntD
  have hNonpos :
      (∫ τ in t₀..T, (γ ^ (τ - t₀)) * hjbPointwiseResidual γ f R V (x τ) (u τ)) ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht]
    exact integral_nonpos fun τ ↦ mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hγ.le _)
      (hHJB.hjbPointwiseResidual_nonpos (x τ) (u τ))
  linarith

/-- Finite-horizon HJB verification equality for an optimal feedback controller: if $V$ satisfies
the HJB equation, $u^*$ is an HJB optimal controller for $V$, and $u(\tau) = u^*(x(\tau))$ on
$[t_0, T]$, then the finite-horizon discounted return plus the terminal discounted value equals
$V(x_0)$. -/
theorem finiteHorizonDiscountedReturn_add_discountedValueAlong_eq_of_optimalController {γ : ℝ}
    {f : E → U → E} {R : E → U → ℝ} {V : E → ℝ} {uStar : E → U} {t₀ T : ℝ} {x₀ : E}
    {x : ℝ → E} {u : ℝ → U} (hγ : 0 < γ) (ht : t₀ ≤ T) (hHJB : SatisfiesHJBEquation γ f R V)
    (hOpt : IsHJBOptimalController γ f R V uStar) (hx₀ : x t₀ = x₀)
    (hDeriv : ∀ τ ∈ Set.Icc t₀ T, HasDerivWithinAt x (f (x τ) (u τ)) (Set.Ici t₀) τ)
    (hu : ∀ τ ∈ Set.Icc t₀ T, u τ = uStar (x τ))
    (hIntR : IntervalIntegrable (discountedRewardIntegrand γ R t₀ x u) volume t₀ T)
    (hIntD : IntervalIntegrable
      (fun τ ↦ (γ ^ (τ - t₀)) * (V (x τ) * Real.log γ + fderiv ℝ V (x τ) (f (x τ) (u τ))))
      volume t₀ T) :
    finiteHorizonDiscountedReturn γ R t₀ T x u + discountedValueAlong γ V t₀ x T = V x₀ := by
  have hIdent := finiteHorizonDiscountedReturn_add_discountedValueAlong_sub_eq_integral hγ ht
    hHJB.contDiff hx₀ hDeriv hIntR hIntD
  have hZero :
      (∫ τ in t₀..T, (γ ^ (τ - t₀)) * hjbPointwiseResidual γ f R V (x τ) (u τ)) = 0 := by
    have hCongr : (∫ τ in t₀..T, (γ ^ (τ - t₀)) * hjbPointwiseResidual γ f R V (x τ) (u τ)) =
        ∫ _ in t₀..T, (0 : ℝ) := intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le ht] at hτ
      rw [hu τ hτ, hjbPointwiseResidual_uStar_eq_zero hHJB hOpt (x τ), mul_zero]
    rw [hCongr, intervalIntegral.integral_zero]
  linarith

end FiniteHorizonVerification

/-! ### 4. Infinite-Horizon HJB Verification Theorem and Repaired Equivalence -/

section Transversality
variable {E : Type*}

/-- A state trajectory $x : \mathbb{R} \to E$ satisfies the transversality condition for a value
function $V : E \to \mathbb{R}$ and discount factor $\gamma$ from initial time $t_0$ if
$\lim_{T \to \infty} \gamma^{T - t_0} V(x(T)) = 0$. -/
def SatisfiesTransversality (γ : ℝ) (V : E → ℝ) (t₀ : ℝ) (x : ℝ → E) : Prop :=
  Tendsto (discountedValueAlong γ V t₀ x) atTop (𝓝 0)
theorem satisfiesTransversality_def (γ : ℝ) (V : E → ℝ) (t₀ : ℝ) (x : ℝ → E) :
    SatisfiesTransversality γ V t₀ x = Tendsto (discountedValueAlong γ V t₀ x) atTop (𝓝 0) := rfl
@[simp, grind =]
theorem satisfiesTransversality_iff (γ : ℝ) (V : E → ℝ) (t₀ : ℝ) (x : ℝ → E) :
    SatisfiesTransversality γ V t₀ x ↔ Tendsto (discountedValueAlong γ V t₀ x) atTop (𝓝 0) :=
  Iff.rfl

/-- Automatic transversality for bounded value trajectories: if $0 < \gamma < 1$ and $V(x(\tau))$
is bounded in norm for $\tau \ge t_0$, then $\lim_{\tau \to \infty} \gamma^{\tau - t_0} V(x(\tau))
= 0$. -/
theorem satisfiesTransversality_of_norm_le {γ : ℝ} {V : E → ℝ} {t₀ : ℝ} {x : ℝ → E}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hBdd : ∃ M : ℝ, ∀ τ ≥ t₀, ‖V (x τ)‖ ≤ M) :
    SatisfiesTransversality γ V t₀ x := by
  rcases hBdd with ⟨M, hM⟩
  rw [satisfiesTransversality_iff, tendsto_zero_iff_norm_tendsto_zero]
  have hSub : Tendsto (fun τ : ℝ ↦ τ - t₀) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
  have hRpow : Tendsto (fun s : ℝ ↦ γ ^ s) atTop (𝓝 0) :=
    tendsto_rpow_atTop_of_base_lt_one γ (by linarith) hγ₁
  have hPowZero : Tendsto (fun τ : ℝ ↦ (γ ^ (τ - t₀)) * max M 0) atTop (𝓝 0) := by
    simpa using (hRpow.comp hSub).mul_const (max M 0)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hPowZero
  filter_upwards [eventually_ge_atTop t₀] with τ hτ
  rw [discountedValueAlong_apply, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hγ₀.le _)]
  exact mul_le_mul_of_nonneg_left ((hM τ hτ).trans (le_max_left M 0)) (Real.rpow_nonneg hγ₀.le _)

end Transversality

section InfiniteHorizonVerification
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma intervalIntegrable_discountedValueAlong_deriv {γ : ℝ} {f : E → U → E}
    {V : E → ℝ} {t₀ T : ℝ} {x : ℝ → E} {u : ℝ → U} (hγ : 0 < γ) (ht : t₀ ≤ T)
    (hC1 : ContDiff ℝ 1 V)
    (hDeriv : ∀ τ ≥ t₀, HasDerivWithinAt x (f (x τ) (u τ)) (Set.Ici t₀) τ)
    (hContF : ContinuousOn (fun τ ↦ f (x τ) (u τ)) (Set.Ici t₀)) :
    IntervalIntegrable
      (fun τ ↦ (γ ^ (τ - t₀)) * (V (x τ) * Real.log γ + fderiv ℝ V (x τ) (f (x τ) (u τ))))
      volume t₀ T := by
  have hxCont : ContinuousOn x (Set.Ici t₀) :=
    fun τ hτ ↦ (hDeriv τ hτ).continuousWithinAt
  have hPowCont : ContinuousOn (fun τ : ℝ ↦ γ ^ (τ - t₀)) (Set.Ici t₀) :=
    (continuous_const.rpow (continuous_id.sub continuous_const)
      fun _ ↦ Or.inl hγ.ne').continuousOn
  have hVxCont : ContinuousOn (fun τ : ℝ ↦ V (x τ) * Real.log γ) (Set.Ici t₀) :=
    (hC1.continuous.comp_continuousOn hxCont).mul continuousOn_const
  have hFderivCont : ContinuousOn (fun τ ↦ fderiv ℝ V (x τ) (f (x τ) (u τ))) (Set.Ici t₀) :=
    ((hC1.continuous_fderiv one_ne_zero).comp_continuousOn hxCont).clm_apply hContF
  have hTotalCont : ContinuousOn
      (fun τ ↦ (γ ^ (τ - t₀)) * (V (x τ) * Real.log γ + fderiv ℝ V (x τ) (f (x τ) (u τ))))
      (Set.uIcc t₀ T) := by
    rw [Set.uIcc_of_le ht]
    exact (hPowCont.mul (hVxCont.add hFderivCont)).mono Set.Icc_subset_Ici_self
  exact hTotalCont.intervalIntegrable

/-- Infinite-horizon HJB verification inequality: if $\gamma > 0$, $V$ satisfies the HJB equation,
and $(x, u)$ is an admissible trajectory from $(t_0, x_0)$ satisfying transversality
$\lim_{T \to \infty} \gamma^{T - t_0} V(x(T)) = 0$, then its infinite-horizon discounted return is
at most $V(x_0)$. -/
theorem discountedTrajectoryReturn_le_of_satisfiesHJBEquation {γ : ℝ} {f : E → U → E}
    {R : E → U → ℝ} {V : E → ℝ} {t₀ : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → U}
    (hγ : 0 < γ) (hHJB : SatisfiesHJBEquation γ f R V)
    (hAdm : IsAdmissibleTrajectory γ f R t₀ x₀ x u)
    (hTrans : SatisfiesTransversality γ V t₀ x) :
    discountedTrajectoryReturn γ R t₀ x u ≤ V x₀ := by
  have hLimRet : Tendsto (fun T ↦ finiteHorizonDiscountedReturn γ R t₀ T x u) atTop
      (𝓝 (discountedTrajectoryReturn γ R t₀ x u)) := by
    simpa [finiteHorizonDiscountedReturn_def, discountedTrajectoryReturn_def] using
      intervalIntegral_tendsto_integral_Ioi t₀ hAdm.integrableOn tendsto_id
  have hLimSum : Tendsto
      (fun T ↦ finiteHorizonDiscountedReturn γ R t₀ T x u + discountedValueAlong γ V t₀ x T)
      atTop (𝓝 (discountedTrajectoryReturn γ R t₀ x u)) := by
    simpa using hLimRet.add (satisfiesTransversality_iff γ V t₀ x |>.mp hTrans)
  refine le_of_tendsto hLimSum ?_
  filter_upwards [eventually_ge_atTop t₀] with T hT
  exact finiteHorizonDiscountedReturn_add_discountedValueAlong_le hγ hT hHJB
    hAdm.isControlTrajectory.initial (fun τ hτ ↦ hAdm.isControlTrajectory.hasDerivWithinAt hτ.1)
    (hAdm.intervalIntegrable hT)
    (intervalIntegrable_discountedValueAlong_deriv hγ hT hHJB.contDiff
      (fun τ hτ ↦ hAdm.isControlTrajectory.hasDerivWithinAt hτ) hAdm.continuousOn_velocity)

/-- Infinite-horizon HJB verification equality for an optimal feedback controller: if $\gamma > 0$,
$V$ satisfies the HJB equation, $u^*$ is an HJB optimal controller for $V$, and the closed-loop
trajectory $(x^*, u^* \circ x^*)$ is an admissible trajectory from $(t_0, x_0)$ satisfying
transversality, then the infinite-horizon discounted return of $(x^*, u^* \circ x^*)$ equals
$V(x_0)$. -/
theorem discountedTrajectoryReturn_eq_of_isHJBOptimalController {γ : ℝ} {f : E → U → E}
    {R : E → U → ℝ} {V : E → ℝ} {uStar : E → U} {t₀ : ℝ} {x₀ : E} {xStar : ℝ → E}
    (hγ : 0 < γ) (hHJB : SatisfiesHJBEquation γ f R V)
    (hOpt : IsHJBOptimalController γ f R V uStar)
    (hAdm : IsAdmissibleTrajectory γ f R t₀ x₀ xStar (uStar ∘ xStar))
    (hTrans : SatisfiesTransversality γ V t₀ xStar) :
    discountedTrajectoryReturn γ R t₀ xStar (uStar ∘ xStar) = V x₀ := by
  have hLimRet :
      Tendsto (fun T ↦ finiteHorizonDiscountedReturn γ R t₀ T xStar (uStar ∘ xStar)) atTop
        (𝓝 (discountedTrajectoryReturn γ R t₀ xStar (uStar ∘ xStar))) := by
    simpa [finiteHorizonDiscountedReturn_def, discountedTrajectoryReturn_def] using
      intervalIntegral_tendsto_integral_Ioi t₀ hAdm.integrableOn tendsto_id
  have hLimSum : Tendsto
      (fun T ↦ finiteHorizonDiscountedReturn γ R t₀ T xStar (uStar ∘ xStar) +
        discountedValueAlong γ V t₀ xStar T)
      atTop (𝓝 (discountedTrajectoryReturn γ R t₀ xStar (uStar ∘ xStar))) := by
    simpa using hLimRet.add (satisfiesTransversality_iff γ V t₀ xStar |>.mp hTrans)
  have hEvEq :
      (fun T ↦ finiteHorizonDiscountedReturn γ R t₀ T xStar (uStar ∘ xStar) +
        discountedValueAlong γ V t₀ xStar T) =ᶠ[atTop] fun _ ↦ V x₀ := by
    filter_upwards [eventually_ge_atTop t₀] with T hT
    exact finiteHorizonDiscountedReturn_add_discountedValueAlong_eq_of_optimalController
      hγ hT hHJB hOpt hAdm.isControlTrajectory.initial
      (fun τ hτ ↦ hAdm.isControlTrajectory.hasDerivWithinAt hτ.1)
      (fun _ _ ↦ rfl) (hAdm.intervalIntegrable hT)
      (intervalIntegrable_discountedValueAlong_deriv hγ hT hHJB.contDiff
        (fun τ hτ ↦ hAdm.isControlTrajectory.hasDerivWithinAt hτ) hAdm.continuousOn_velocity)
  exact tendsto_nhds_unique hLimSum (tendsto_const_nhds.congr' hEvEq.symm)

/-- Repaired infinite-horizon HJB verification theorem: when every admissible trajectory from
$(t_0, x_0)$ satisfies the transversality condition
$\lim_{T \to \infty} \gamma^{T - t_0} V(x(T)) = 0$ and the closed-loop trajectory
$(x^*, u^* \circ x^*)$ generated by an HJB optimal controller $u^*$ is admissible, any solution
$V$ of the HJB equation coincides with the optimal value function at $x_0$ and the closed-loop
trajectory attains the optimal return. -/
theorem hjb_verification_optimalValueFunction_eq {γ : ℝ} {f : E → U → E} {R : E → U → ℝ}
    {V : E → ℝ} {uStar : E → U} {t₀ : ℝ} {x₀ : E} {xStar : ℝ → E}
    (hγ : 0 < γ) (hHJB : SatisfiesHJBEquation γ f R V)
    (hOpt : IsHJBOptimalController γ f R V uStar)
    (hTrans : ∀ (x : ℝ → E) (u : ℝ → U), IsAdmissibleTrajectory γ f R t₀ x₀ x u →
      SatisfiesTransversality γ V t₀ x)
    (hAdmStar : IsAdmissibleTrajectory γ f R t₀ x₀ xStar (uStar ∘ xStar)) :
    V x₀ = optimalValueFunction γ f R t₀ x₀ ∧
      discountedTrajectoryReturn γ R t₀ xStar (uStar ∘ xStar) =
        optimalValueFunction γ f R t₀ x₀ := by
  have hBound : ∀ (x : ℝ → E) (u : ℝ → U), IsAdmissibleTrajectory γ f R t₀ x₀ x u →
      discountedTrajectoryReturn γ R t₀ x u ≤ V x₀ := fun x u hAdm ↦
    discountedTrajectoryReturn_le_of_satisfiesHJBEquation hγ hHJB hAdm (hTrans x u hAdm)
  have hOptLe : optimalValueFunction γ f R t₀ x₀ ≤ V x₀ :=
    optimalValueFunction_le_of_forall_isAdmissibleTrajectory
      ⟨xStar, uStar ∘ xStar, hAdmStar⟩ hBound
  have hBddAbove : BddAbove (admissibleReturnSet γ f R t₀ x₀) := by
    refine ⟨V x₀, ?_⟩; rintro J ⟨x, u, hAdm, rfl⟩; exact hBound x u hAdm
  have hStarEq : discountedTrajectoryReturn γ R t₀ xStar (uStar ∘ xStar) = V x₀ :=
    discountedTrajectoryReturn_eq_of_isHJBOptimalController hγ hHJB hOpt hAdmStar
      (hTrans xStar (uStar ∘ xStar) hAdmStar)
  have hLeOpt : V x₀ ≤ optimalValueFunction γ f R t₀ x₀ := by
    rw [← hStarEq]; exact le_optimalValueFunction_of_isAdmissibleTrajectory hAdmStar hBddAbove
  have hVEq : V x₀ = optimalValueFunction γ f R t₀ x₀ := le_antisymm hLeOpt hOptLe
  exact ⟨hVEq, hStarEq.trans hVEq⟩

/-- Right-derivative at $T = t_0$ of the finite-horizon dynamic-programming functional
$T \mapsto \int_{t_0}^T \gamma^{\tau - t_0} R(x(\tau), u(\tau))\,d\tau + \gamma^{T - t_0} V(x(T))$:
along any trajectory $(x, u)$ with $x(t_0) = x_0$, $u(t_0) = u_0$, right-derivative
$\dot{x}(t_0) = f(x_0, u_0)$ within $[t_0, \infty)$, and continuous discounted reward integrand on
$[t_0, \infty)$, the right-derivative at $T = t_0$ equals the pointwise HJB residual
$V(x_0) \ln \gamma + R(x_0, u_0) + D V(x_0)(f(x_0, u_0))$. -/
theorem hasDerivWithinAt_finiteHorizonDiscountedReturn_add_discountedValueAlong_initial
    {γ : ℝ} {f : E → U → E} {R : E → U → ℝ} {V : E → ℝ} {t₀ : ℝ} {x₀ : E} {u₀ : U}
    {x : ℝ → E} {u : ℝ → U} (hγ : 0 < γ) (hV : DifferentiableAt ℝ V x₀)
    (hx₀ : x t₀ = x₀) (hu₀ : u t₀ = u₀)
    (hx : HasDerivWithinAt x (f x₀ u₀) (Set.Ici t₀) t₀)
    (hContR : ContinuousOn (discountedRewardIntegrand γ R t₀ x u) (Set.Ici t₀)) :
    HasDerivWithinAt
      (fun T ↦ finiteHorizonDiscountedReturn γ R t₀ T x u + discountedValueAlong γ V t₀ x T)
      (hjbPointwiseResidual γ f R V x₀ u₀) (Set.Ici t₀) t₀ := by
  have hIntDeriv :
      HasDerivWithinAt (fun T ↦ finiteHorizonDiscountedReturn γ R t₀ T x u)
        (discountedRewardIntegrand γ R t₀ x u t₀) (Set.Ici t₀) t₀ :=
    intervalIntegral.integral_hasDerivWithinAt_right IntervalIntegrable.refl
      ((hContR.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi t₀)
      ((hContR t₀ self_mem_Ici).mono Set.Ioi_subset_Ici_self)
  have hV' : DifferentiableAt ℝ V (x t₀) := by rwa [hx₀]
  have hx' : HasDerivWithinAt x (f (x t₀) (u t₀)) (Set.Ici t₀) t₀ := by rwa [hx₀, hu₀]
  have hValDeriv := hasDerivWithinAt_discountedValueAlong (t₀ := t₀) hγ hV' hx'
  convert HasDerivWithinAt.add hIntDeriv hValDeriv using 1
  simp [discountedRewardIntegrand_apply, hx₀, hu₀, hjbPointwiseResidual_apply,
    hjbHamiltonianTerm_apply]
  ring

private lemma nonpos_of_hasDerivWithinAt_Ici_of_le {Φ : ℝ → ℝ} {t₀ d : ℝ}
    (hd : HasDerivWithinAt Φ d (Set.Ici t₀) t₀) (hle : ∀ T ≥ t₀, Φ T ≤ Φ t₀) :
    d ≤ 0 := by
  have hIoi : HasDerivWithinAt Φ d (Set.Ioi t₀) t₀ := hd.mono Set.Ioi_subset_Ici_self
  have hLim : Tendsto (slope Φ t₀) (𝓝[>] t₀) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hIoi
  refine le_of_tendsto hLim ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : t₀ < T)
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle T hT.le)) (sub_nonneg.mpr hT.le)

/-- Dynamic-programming necessity of the HJB inequality: if $V$ is differentiable at $x_0$ and
satisfies the finite-horizon dynamic-programming suboptimality inequality
$\int_{t_0}^T \gamma^{\tau - t_0} R(x(\tau), u(\tau))\,d\tau + \gamma^{T - t_0} V(x(T)) \le V(x_0)$
for all $T \ge t_0$ along a trajectory $(x, u)$ starting at $(x_0, u_0)$ with right-derivative
$\dot{x}(t_0) = f(x_0, u_0)$ and continuous discounted reward integrand on $[t_0, \infty)$, then
the pointwise HJB residual at $(x_0, u_0)$ is nonpositive. -/
theorem hjbPointwiseResidual_nonpos_of_finiteHorizon_le {γ : ℝ} {f : E → U → E}
    {R : E → U → ℝ} {V : E → ℝ} {t₀ : ℝ} {x₀ : E} {u₀ : U} {x : ℝ → E} {u : ℝ → U}
    (hγ : 0 < γ) (hV : DifferentiableAt ℝ V x₀) (hx₀ : x t₀ = x₀) (hu₀ : u t₀ = u₀)
    (hx : HasDerivWithinAt x (f x₀ u₀) (Set.Ici t₀) t₀)
    (hContR : ContinuousOn (discountedRewardIntegrand γ R t₀ x u) (Set.Ici t₀))
    (hDP : ∀ T ≥ t₀,
      finiteHorizonDiscountedReturn γ R t₀ T x u + discountedValueAlong γ V t₀ x T ≤ V x₀) :
    hjbPointwiseResidual γ f R V x₀ u₀ ≤ 0 := by
  have hd := hasDerivWithinAt_finiteHorizonDiscountedReturn_add_discountedValueAlong_initial
    hγ hV hx₀ hu₀ hx hContR
  refine nonpos_of_hasDerivWithinAt_Ici_of_le hd fun T hT ↦ ?_
  simpa [finiteHorizonDiscountedReturn_def, discountedValueAlong_initial, hx₀] using hDP T hT

/-- Dynamic-programming necessity of the HJB optimal-controller equation: if $V$ is differentiable
at $x_0$ and satisfies the finite-horizon dynamic-programming optimality equation
$\int_{t_0}^T \gamma^{\tau - t_0} R(x(\tau), u(\tau))\,d\tau + \gamma^{T - t_0} V(x(T)) = V(x_0)$
for all $T \ge t_0$ along a trajectory $(x, u)$ starting at $(x_0, u_0)$ with right-derivative
$\dot{x}(t_0) = f(x_0, u_0)$ and continuous discounted reward integrand on $[t_0, \infty)$, then
the pointwise HJB residual at $(x_0, u_0)$ vanishes. -/
theorem hjbPointwiseResidual_eq_zero_of_finiteHorizon_eq {γ : ℝ} {f : E → U → E}
    {R : E → U → ℝ} {V : E → ℝ} {t₀ : ℝ} {x₀ : E} {u₀ : U} {x : ℝ → E} {u : ℝ → U}
    (hγ : 0 < γ) (hV : DifferentiableAt ℝ V x₀) (hx₀ : x t₀ = x₀) (hu₀ : u t₀ = u₀)
    (hx : HasDerivWithinAt x (f x₀ u₀) (Set.Ici t₀) t₀)
    (hContR : ContinuousOn (discountedRewardIntegrand γ R t₀ x u) (Set.Ici t₀))
    (hDP : ∀ T ≥ t₀,
      finiteHorizonDiscountedReturn γ R t₀ T x u + discountedValueAlong γ V t₀ x T = V x₀) :
    hjbPointwiseResidual γ f R V x₀ u₀ = 0 := by
  have hd := hasDerivWithinAt_finiteHorizonDiscountedReturn_add_discountedValueAlong_initial
    hγ hV hx₀ hu₀ hx hContR
  apply le_antisymm
  · exact hjbPointwiseResidual_nonpos_of_finiteHorizon_le hγ hV hx₀ hu₀ hx hContR
      fun T hT ↦ (hDP T hT).le
  · have hNeg : HasDerivWithinAt
        (fun T ↦ -(finiteHorizonDiscountedReturn γ R t₀ T x u + discountedValueAlong γ V t₀ x T))
        (-hjbPointwiseResidual γ f R V x₀ u₀) (Set.Ici t₀) t₀ := hd.neg
    have hle : -hjbPointwiseResidual γ f R V x₀ u₀ ≤ 0 :=
      nonpos_of_hasDerivWithinAt_Ici_of_le hNeg fun T hT ↦ by
        rw [hDP T hT, hDP t₀ le_rfl]
    linarith

/-- Repaired bidirectional HJB optimality equivalence (`\label{thm:1}`): when admissible
trajectories from every initial state $x_0 \in E$ satisfy transversality for $V$, each initial
state-control pair $(x_0, u_0) \in E \times U$ admits an admissible probing trajectory
$(x_{\mathrm{probe}}(x_0, u_0), u_{\mathrm{probe}}(x_0, u_0))$ with initial control $u_0$ and
continuous discounted reward integrand on $[t_0, \infty)$, and the closed-loop trajectory
$(x^*(x_0), u^* \circ x^*(x_0))$ is admissible with continuous discounted reward integrand on
$[t_0, \infty)$, the pair $(V, u^*)$ satisfies the HJB equation and optimal controller condition if
and only if $V$ equals the optimal value function $V^*$, $V \in C^1(E)$, and $V^*$ satisfies the
finite-horizon dynamic-programming suboptimality inequality along probing trajectories and
dynamic-programming equality along the closed-loop trajectory. -/
theorem repaired_hjb_optimality_iff {γ : ℝ} {f : E → U → E} {R : E → U → ℝ} {V : E → ℝ}
    {uStar : E → U} {t₀ : ℝ} {xProbe : E → U → ℝ → E} {uProbe : E → U → ℝ → U}
    {xStar : E → ℝ → E} (hγ : 0 < γ)
    (hTrans : ∀ (x₀ : E) (x : ℝ → E) (u : ℝ → U), IsAdmissibleTrajectory γ f R t₀ x₀ x u →
      SatisfiesTransversality γ V t₀ x)
    (hAdmProbe : ∀ (x₀ : E) (u₀ : U),
      IsAdmissibleTrajectory γ f R t₀ x₀ (xProbe x₀ u₀) (uProbe x₀ u₀) ∧
        uProbe x₀ u₀ t₀ = u₀ ∧
        ContinuousOn (discountedRewardIntegrand γ R t₀ (xProbe x₀ u₀) (uProbe x₀ u₀))
          (Set.Ici t₀))
    (hAdmStar : ∀ x₀ : E,
      IsAdmissibleTrajectory γ f R t₀ x₀ (xStar x₀) (uStar ∘ xStar x₀) ∧
        ContinuousOn (discountedRewardIntegrand γ R t₀ (xStar x₀) (uStar ∘ xStar x₀))
          (Set.Ici t₀)) :
    SatisfiesHJBEquation γ f R V ∧ IsHJBOptimalController γ f R V uStar ↔
      V = optimalValueFunction γ f R t₀ ∧ ContDiff ℝ 1 V ∧
        (∀ (x₀ : E) (u₀ : U) (T : ℝ), t₀ ≤ T →
          finiteHorizonDiscountedReturn γ R t₀ T (xProbe x₀ u₀) (uProbe x₀ u₀) +
            discountedValueAlong γ (optimalValueFunction γ f R t₀) t₀ (xProbe x₀ u₀) T ≤
              optimalValueFunction γ f R t₀ x₀) ∧
        (∀ (x₀ : E) (T : ℝ), t₀ ≤ T →
          finiteHorizonDiscountedReturn γ R t₀ T (xStar x₀) (uStar ∘ xStar x₀) +
            discountedValueAlong γ (optimalValueFunction γ f R t₀) t₀ (xStar x₀) T =
              optimalValueFunction γ f R t₀ x₀) := by
  constructor
  · rintro ⟨hHJB, hOpt⟩
    have hVEq : V = optimalValueFunction γ f R t₀ := funext fun x₀ ↦
      (hjb_verification_optimalValueFunction_eq hγ hHJB hOpt (hTrans x₀) (hAdmStar x₀).1).1
    refine ⟨hVEq, hHJB.contDiff, fun x₀ u₀ T hT ↦ ?_, fun x₀ T hT ↦ ?_⟩
    · rw [← hVEq]
      have hAdm := (hAdmProbe x₀ u₀).1
      exact finiteHorizonDiscountedReturn_add_discountedValueAlong_le hγ hT hHJB
        hAdm.isControlTrajectory.initial (fun τ hτ ↦ hAdm.isControlTrajectory.hasDerivWithinAt hτ.1)
        (hAdm.intervalIntegrable hT)
        (intervalIntegrable_discountedValueAlong_deriv hγ hT hHJB.contDiff
          (fun τ hτ ↦ hAdm.isControlTrajectory.hasDerivWithinAt hτ) hAdm.continuousOn_velocity)
    · rw [← hVEq]
      have hAdm := (hAdmStar x₀).1
      exact finiteHorizonDiscountedReturn_add_discountedValueAlong_eq_of_optimalController hγ hT
        hHJB hOpt hAdm.isControlTrajectory.initial
        (fun τ hτ ↦ hAdm.isControlTrajectory.hasDerivWithinAt hτ.1) (fun _ _ ↦ rfl)
        (hAdm.intervalIntegrable hT)
        (intervalIntegrable_discountedValueAlong_deriv hγ hT hHJB.contDiff
          (fun τ hτ ↦ hAdm.isControlTrajectory.hasDerivWithinAt hτ) hAdm.continuousOn_velocity)
  · rintro ⟨hVEq, hC1, hDP_le, hDP_eq⟩
    rw [satisfiesHJBEquation_and_isHJBOptimalController_iff]
    have hDiffV : Differentiable ℝ V := hC1.differentiable one_ne_zero
    refine ⟨hC1, fun x₀ u₀ ↦ ?_, fun x₀ ↦ ?_⟩
    · obtain ⟨hAdm, hu₀, hContR⟩ := hAdmProbe x₀ u₀
      have hx₀ : xProbe x₀ u₀ t₀ = x₀ := hAdm.isControlTrajectory.initial
      have hxDeriv : HasDerivWithinAt (xProbe x₀ u₀) (f x₀ u₀) (Set.Ici t₀) t₀ := by
        simpa [hx₀, hu₀] using hAdm.isControlTrajectory.hasDerivWithinAt (le_refl t₀)
      refine hjbPointwiseResidual_nonpos_of_finiteHorizon_le hγ (hDiffV x₀) hx₀ hu₀ hxDeriv
        hContR fun T hT ↦ ?_
      rw [hVEq]
      exact hDP_le x₀ u₀ T hT
    · obtain ⟨hAdm, hContR⟩ := hAdmStar x₀
      have hx₀ : xStar x₀ t₀ = x₀ := hAdm.isControlTrajectory.initial
      have hu₀ : (uStar ∘ xStar x₀) t₀ = uStar x₀ := by simp [hx₀]
      have hxDeriv : HasDerivWithinAt (xStar x₀) (f x₀ (uStar x₀)) (Set.Ici t₀) t₀ := by
        simpa [hx₀] using hAdm.isControlTrajectory.hasDerivWithinAt (le_refl t₀)
      refine hjbPointwiseResidual_eq_zero_of_finiteHorizon_eq hγ (hDiffV x₀) hx₀ hu₀ hxDeriv
        hContR fun T hT ↦ ?_
      rw [hVEq]
      exact hDP_eq x₀ T hT

end InfiniteHorizonVerification

/-! ### 5. Counterexamples to Unguarded HJB Claims and Non-Degenerate LQR Witness -/

section CounterexampleWithoutTransversality

/-- One-dimensional unbounded linear drift $f(x, u) = x$ on $\mathbb{R}^1$ with trivial control
space $\mathrm{Unit}$. -/
def linearUnboundedDynamics (x : EuclideanSpace ℝ (Fin 1)) (_ : Unit) :
    EuclideanSpace ℝ (Fin 1) := x
theorem linearUnboundedDynamics_def : linearUnboundedDynamics = fun x _ ↦ x := rfl
@[simp, grind =]
theorem linearUnboundedDynamics_apply (x : EuclideanSpace ℝ (Fin 1)) (u : Unit) :
    linearUnboundedDynamics x u = x := rfl

/-- Identically zero reward $R(x, u) = 0$ on $\mathbb{R}^1 \times \mathrm{Unit}$. -/
def zeroControlReward (_ : EuclideanSpace ℝ (Fin 1)) (_ : Unit) : ℝ := 0
theorem zeroControlReward_def : zeroControlReward = fun _ _ ↦ 0 := rfl
@[simp, grind =]
theorem zeroControlReward_apply (x : EuclideanSpace ℝ (Fin 1)) (u : Unit) :
    zeroControlReward x u = 0 := rfl

/-- The coordinate linear functional $V(x) = x_0$ on $\mathbb{R}^1$, which satisfies the HJB
equation for $\dot{x} = x$, $R = 0$, and $\gamma = e^{-1}$ despite being nonzero. -/
def nonZeroHJBValue (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x.ofLp 0
theorem nonZeroHJBValue_def : nonZeroHJBValue = fun x ↦ x.ofLp 0 := rfl
@[simp, grind =]
theorem nonZeroHJBValue_apply (x : EuclideanSpace ℝ (Fin 1)) : nonZeroHJBValue x = x.ofLp 0 := rfl

/-- The exponential state trajectory $\tau \mapsto e^{\tau - t_0} x_0$ of $\dot{x} = x$. -/
noncomputable def linearUnboundedTrajectory (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 1) := Real.exp (τ - t₀) • x₀
theorem linearUnboundedTrajectory_def (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) :
    linearUnboundedTrajectory t₀ x₀ = fun τ ↦ Real.exp (τ - t₀) • x₀ := rfl
@[simp, grind =]
theorem linearUnboundedTrajectory_apply (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) (τ : ℝ) :
    linearUnboundedTrajectory t₀ x₀ τ = Real.exp (τ - t₀) • x₀ := rfl

/-- The exponential trajectory $\tau \mapsto e^{\tau - t_0} x_0$ is an admissible trajectory for
`linearUnboundedDynamics` and `zeroControlReward`. -/
theorem isAdmissibleTrajectory_linearUnboundedTrajectory (γ t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 1)) :
    IsAdmissibleTrajectory γ linearUnboundedDynamics zeroControlReward t₀ x₀
      (linearUnboundedTrajectory t₀ x₀) (fun _ ↦ ()) := by
  have hCtrl : IsControlTrajectory linearUnboundedDynamics t₀ x₀
      (linearUnboundedTrajectory t₀ x₀) (fun _ ↦ ()) := by
    refine isControlTrajectory_of_hasDerivAt (by simp [linearUnboundedTrajectory]) fun τ _ ↦ ?_
    have hExp : HasDerivAt (fun t : ℝ ↦ Real.exp (t - t₀)) (Real.exp (τ - t₀) * 1) τ :=
      ((hasDerivAt_id τ).sub_const t₀).exp
    rw [linearUnboundedDynamics_apply, linearUnboundedTrajectory_apply,
      linearUnboundedTrajectory_def]
    simpa using hExp.smul_const x₀
  have hZero : discountedRewardIntegrand γ zeroControlReward t₀
      (linearUnboundedTrajectory t₀ x₀) (fun _ ↦ ()) = fun _ ↦ 0 := by
    ext τ; simp [discountedRewardIntegrand_apply]
  rw [isAdmissibleTrajectory_iff]
  refine ⟨hCtrl, fun τ hτ ↦ (hCtrl.hasDerivWithinAt hτ).continuousWithinAt,
    fun T _ ↦ ?_, ?_⟩ <;> rw [hZero]
  · exact IntervalIntegrable.zero
  · exact integrableOn_zero

/-- For the zero reward function `zeroControlReward`, the optimal value function vanishes at every
initial pair $(t_0, x_0)$. -/
theorem optimalValueFunction_zeroControlReward_eq_zero (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 1)) :
    optimalValueFunction (Real.exp (-1)) linearUnboundedDynamics zeroControlReward t₀ x₀ = 0 := by
  have hAdm := isAdmissibleTrajectory_linearUnboundedTrajectory (Real.exp (-1)) t₀ x₀
  have hRetZero : ∀ (x : ℝ → EuclideanSpace ℝ (Fin 1)) (u : ℝ → Unit),
      discountedTrajectoryReturn (Real.exp (-1)) zeroControlReward t₀ x u = 0 := fun _ _ ↦ by
    simp [discountedTrajectoryReturn_apply]
  apply le_antisymm
  · refine optimalValueFunction_le_of_forall_isAdmissibleTrajectory
      ⟨linearUnboundedTrajectory t₀ x₀, fun _ ↦ (), hAdm⟩ fun x u _ ↦ by rw [hRetZero x u]
  · have hBdd : BddAbove
        (admissibleReturnSet (Real.exp (-1)) linearUnboundedDynamics zeroControlReward t₀ x₀) := by
      refine ⟨0, ?_⟩; rintro J ⟨x, u, _, rfl⟩; rw [hRetZero x u]
    have hLe := le_optimalValueFunction_of_isAdmissibleTrajectory hAdm hBdd
    rwa [hRetZero] at hLe

private lemma hjbPointwiseResidual_nonZeroHJBValue (x : EuclideanSpace ℝ (Fin 1)) (u : Unit) :
    hjbPointwiseResidual (Real.exp (-1)) linearUnboundedDynamics zeroControlReward
      nonZeroHJBValue x u = 0 := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hFderiv : fderiv ℝ nonZeroHJBValue x = L := L.fderiv
  rw [hjbPointwiseResidual_apply, hjbHamiltonianTerm_apply, hFderiv]
  change x.ofLp 0 * Real.log (Real.exp (-1)) + (0 + x.ofLp 0) = 0; rw [Real.log_exp]; ring

/-- The non-zero linear function $V(x) = x_0$ satisfies the $C^1$ HJB equation for $\dot{x} = x$,
$R = 0$, and $\gamma = e^{-1}$. -/
theorem satisfiesHJBEquation_nonZeroHJBValue :
    SatisfiesHJBEquation (Real.exp (-1)) linearUnboundedDynamics zeroControlReward
      nonZeroHJBValue :=
  ((satisfiesHJBEquation_and_isHJBOptimalController_iff (Real.exp (-1)) linearUnboundedDynamics
    zeroControlReward nonZeroHJBValue (fun _ ↦ ())).mpr
    ⟨(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff,
      fun x u ↦ (hjbPointwiseResidual_nonZeroHJBValue x u).le,
      fun x ↦ hjbPointwiseResidual_nonZeroHJBValue x ()⟩).1

/-- The unique feedback controller $u^*(x) = ()$ satisfies the HJB optimal controller condition for
`nonZeroHJBValue`. -/
theorem isHJBOptimalController_nonZeroHJBValue :
    IsHJBOptimalController (Real.exp (-1)) linearUnboundedDynamics zeroControlReward
      nonZeroHJBValue (fun _ ↦ ()) :=
  ((satisfiesHJBEquation_and_isHJBOptimalController_iff (Real.exp (-1)) linearUnboundedDynamics
    zeroControlReward nonZeroHJBValue (fun _ ↦ ())).mpr
    ⟨(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff,
      fun x u ↦ (hjbPointwiseResidual_nonZeroHJBValue x u).le,
      fun x ↦ hjbPointwiseResidual_nonZeroHJBValue x ()⟩).2

/-- Counterexample to unguarded HJB sufficiency without transversality: `nonZeroHJBValue` satisfies
both Conditions 1 and 2 of the unguarded HJB statement, yet at $x_0 = (1)$ it takes value $1 \ne 0
= V^*(x_0)$. -/
theorem nonZeroHJBValue_ne_optimalValueFunction :
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    nonZeroHJBValue x₀ ≠
      optimalValueFunction (Real.exp (-1)) linearUnboundedDynamics zeroControlReward 0 x₀ := by
  intro x₀; rw [optimalValueFunction_zeroControlReward_eq_zero]; simp [x₀, nonZeroHJBValue]

end CounterexampleWithoutTransversality

section CounterexampleNonsmoothOptimalValue
/-- Trivial zero drift $f(x, u) = 0$ on $\mathbb{R}^1$ with compact control space $U = [-1, 1]$. -/
def stationaryDynamics (_ : EuclideanSpace ℝ (Fin 1)) (_ : Set.Icc (-1 : ℝ) 1) :
    EuclideanSpace ℝ (Fin 1) := 0
theorem stationaryDynamics_def : stationaryDynamics = fun _ _ ↦ 0 := rfl
@[simp, grind =]
theorem stationaryDynamics_apply (x : EuclideanSpace ℝ (Fin 1)) (u : Set.Icc (-1 : ℝ) 1) :
    stationaryDynamics x u = 0 := rfl
/-- Bilinear reward $R(x, u) = x_0 u$ on $\mathbb{R}^1 \times [-1, 1]$. -/
def bilinearSignReward (x : EuclideanSpace ℝ (Fin 1)) (u : Set.Icc (-1 : ℝ) 1) : ℝ :=
  (x.ofLp 0) * (u : ℝ)
theorem bilinearSignReward_def :
    bilinearSignReward =
      fun (x : EuclideanSpace ℝ (Fin 1)) (u : Set.Icc (-1 : ℝ) 1) ↦ (x.ofLp 0) * (u : ℝ) := rfl
@[simp, grind =]
theorem bilinearSignReward_apply (x : EuclideanSpace ℝ (Fin 1)) (u : Set.Icc (-1 : ℝ) 1) :
    bilinearSignReward x u = (x.ofLp 0) * (u : ℝ) := rfl

/-- Any control trajectory of `stationaryDynamics` starting at $(t_0, x_0)$ remains constant at
$x_0$ for all $\tau \ge t_0$. -/
theorem eq_initial_of_isControlTrajectory_stationaryDynamics {t₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 1)} {x : ℝ → EuclideanSpace ℝ (Fin 1)}
    {u : ℝ → Set.Icc (-1 : ℝ) 1} (hTraj : IsControlTrajectory stationaryDynamics t₀ x₀ x u)
    {τ : ℝ} (hτ : τ ≥ t₀) : x τ = x₀ := by
  have hFDeriv : ∀ t ∈ Set.Ici t₀,
      HasFDerivWithinAt x (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) (Set.Ici t₀) t := fun t ht ↦ by
    have hD := hTraj.hasDerivWithinAt ht
    rw [stationaryDynamics_apply, hasDerivWithinAt_iff_hasFDerivWithinAt] at hD
    convert hD; ext; simp
  have hDiffOn : DifferentiableOn ℝ x (Set.Ici t₀) :=
    fun t ht ↦ (hFDeriv t ht).differentiableWithinAt
  have hZeroFderiv : ∀ t ∈ Set.Ici t₀, fderivWithin ℝ x (Set.Ici t₀) t = 0 :=
    fun t ht ↦ (hFDeriv t ht).fderivWithin (uniqueDiffOn_Ici t₀ t ht)
  exact ((convex_Ici t₀).is_const_of_fderivWithin_eq_zero hDiffOn hZeroFderiv hτ
    self_mem_Ici).trans hTraj.initial

private lemma exp_neg_one_rpow (τ : ℝ) : (Real.exp (-1)) ^ τ = Real.exp (-τ) := by
  rw [← Real.exp_mul, neg_one_mul]

private lemma integrableOn_exp_neg_one_rpow_Ioi :
    IntegrableOn (fun τ : ℝ ↦ (Real.exp (-1)) ^ τ) (Set.Ioi 0) volume := by
  convert exp_neg_integrableOn_Ioi 0 zero_lt_one using 1; ext τ; rw [exp_neg_one_rpow, neg_one_mul]

private lemma integral_exp_neg_one_rpow_Ioi :
    (∫ τ in Set.Ioi (0 : ℝ), (Real.exp (-1)) ^ τ) = 1 := by
  have hDeriv : ∀ τ ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) ((Real.exp (-1)) ^ τ) τ := fun τ _ ↦ by
    convert (hasDerivAt_neg τ).exp.neg using 1; rw [exp_neg_one_rpow]; ring
  have hTendsto : Tendsto (fun t : ℝ ↦ -Real.exp (-t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hDeriv integrableOn_exp_neg_one_rpow_Ioi
    hTendsto

/-- Sign feedback control $u^*(x) \in [-1, 1]$ taking value $1$ when $x_0 \ge 0$ and $-1$ when
$x_0 < 0$. -/
noncomputable def bilinearOptimalControl (x : EuclideanSpace ℝ (Fin 1)) : Set.Icc (-1 : ℝ) 1 :=
  if 0 ≤ x.ofLp 0 then ⟨1, by norm_num⟩ else ⟨-1, by norm_num⟩

/-- Evaluating `bilinearSignReward` at `bilinearOptimalControl x` yields $|x_0|$. -/
theorem bilinearSignReward_bilinearOptimalControl (x : EuclideanSpace ℝ (Fin 1)) :
    bilinearSignReward x (bilinearOptimalControl x) = |x.ofLp 0| := by
  rw [bilinearSignReward_apply, bilinearOptimalControl]
  split_ifs with h <;> simp [abs_of_nonneg, abs_of_neg, not_le.mp, h]

/-- For `stationaryDynamics` and `bilinearSignReward` with discount factor $\gamma = e^{-1}$ and
initial time $t_0 = 0$, the optimal value function equals $V^*(x_0) = |x_{0, 0}|$. -/
theorem optimalValueFunction_stationaryDynamics_bilinearSignReward
    (x₀ : EuclideanSpace ℝ (Fin 1)) :
    optimalValueFunction (Real.exp (-1)) stationaryDynamics bilinearSignReward 0 x₀ =
      |x₀.ofLp 0| := by
  have hConstAdm : IsAdmissibleTrajectory (Real.exp (-1)) stationaryDynamics bilinearSignReward
      0 x₀ (fun _ ↦ x₀) (fun _ ↦ bilinearOptimalControl x₀) := by
    rw [isAdmissibleTrajectory_iff]
    have hCtrl : IsControlTrajectory stationaryDynamics 0 x₀ (fun _ ↦ x₀)
        (fun _ ↦ bilinearOptimalControl x₀) :=
      isControlTrajectory_of_hasDerivAt rfl fun t _ ↦ by
        simpa [stationaryDynamics] using hasDerivAt_const t x₀
    have hEqInt : discountedRewardIntegrand (Real.exp (-1)) bilinearSignReward 0 (fun _ ↦ x₀)
        (fun _ ↦ bilinearOptimalControl x₀) =
        fun τ : ℝ ↦ ((Real.exp (-1)) ^ τ) * |x₀.ofLp 0| := by
      ext τ; rw [discountedRewardIntegrand_apply, sub_zero,
        bilinearSignReward_bilinearOptimalControl]
    refine ⟨hCtrl, continuousOn_const, fun T _ ↦ ?_, ?_⟩ <;> rw [hEqInt]
    · exact ((continuous_const.rpow continuous_id
        fun _ ↦ Or.inl (Real.exp_ne_zero _)).mul continuous_const).intervalIntegrable 0 T
    · exact integrableOn_exp_neg_one_rpow_Ioi.mul_const |x₀.ofLp 0|
  have hConstRet : discountedTrajectoryReturn (Real.exp (-1)) bilinearSignReward 0 (fun _ ↦ x₀)
      (fun _ ↦ bilinearOptimalControl x₀) = |x₀.ofLp 0| := by
    rw [discountedTrajectoryReturn_def]
    have hEq : (∫ τ in Set.Ioi (0 : ℝ),
        discountedRewardIntegrand (Real.exp (-1)) bilinearSignReward 0 (fun _ ↦ x₀)
          (fun _ ↦ bilinearOptimalControl x₀) τ) =
        ∫ τ in Set.Ioi (0 : ℝ), ((Real.exp (-1)) ^ τ) * |x₀.ofLp 0| :=
      setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
        rw [discountedRewardIntegrand_apply, sub_zero, bilinearSignReward_bilinearOptimalControl]
    rw [hEq, integral_mul_const, integral_exp_neg_one_rpow_Ioi, one_mul]
  have hUpper : ∀ (x : ℝ → EuclideanSpace ℝ (Fin 1)) (u : ℝ → Set.Icc (-1 : ℝ) 1),
      IsAdmissibleTrajectory (Real.exp (-1)) stationaryDynamics bilinearSignReward 0 x₀ x u →
      discountedTrajectoryReturn (Real.exp (-1)) bilinearSignReward 0 x u ≤ |x₀.ofLp 0| :=
    fun x u hAdm ↦ by
    rw [discountedTrajectoryReturn_def]
    have hMono : (∫ τ in Set.Ioi (0 : ℝ),
        discountedRewardIntegrand (Real.exp (-1)) bilinearSignReward 0 x u τ) ≤
        ∫ τ in Set.Ioi (0 : ℝ), ((Real.exp (-1)) ^ τ) * |x₀.ofLp 0| := by
      refine setIntegral_mono_on hAdm.integrableOn
        (integrableOn_exp_neg_one_rpow_Ioi.mul_const |x₀.ofLp 0|) measurableSet_Ioi fun τ hτ ↦ ?_
      have hxτ : x τ = x₀ :=
        eq_initial_of_isControlTrajectory_stationaryDynamics hAdm.isControlTrajectory hτ.out.le
      rw [discountedRewardIntegrand_apply, sub_zero, hxτ, bilinearSignReward_apply]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Real.exp_pos _).le _)
      have huAbs : |(u τ : ℝ)| ≤ 1 := abs_le.mpr (u τ).2
      calc
        x₀.ofLp 0 * (u τ : ℝ) ≤ |x₀.ofLp 0 * (u τ : ℝ)| := le_abs_self _
        _ = |x₀.ofLp 0| * |(u τ : ℝ)| := abs_mul _ _
        _ ≤ |x₀.ofLp 0| * 1 := mul_le_mul_of_nonneg_left huAbs (abs_nonneg _)
        _ = |x₀.ofLp 0| := mul_one _
    calc
      (∫ τ in Set.Ioi (0 : ℝ),
          discountedRewardIntegrand (Real.exp (-1)) bilinearSignReward 0 x u τ)
        ≤ ∫ τ in Set.Ioi (0 : ℝ), ((Real.exp (-1)) ^ τ) * |x₀.ofLp 0| := hMono
      _ = (∫ τ in Set.Ioi (0 : ℝ), (Real.exp (-1)) ^ τ) * |x₀.ofLp 0| := integral_mul_const _ _
      _ = |x₀.ofLp 0| := by rw [integral_exp_neg_one_rpow_Ioi, one_mul]
  apply le_antisymm
  · exact optimalValueFunction_le_of_forall_isAdmissibleTrajectory
      ⟨fun _ ↦ x₀, fun _ ↦ bilinearOptimalControl x₀, hConstAdm⟩ hUpper
  · have hBdd : BddAbove
        (admissibleReturnSet (Real.exp (-1)) stationaryDynamics bilinearSignReward 0 x₀) := by
      refine ⟨|x₀.ofLp 0|, ?_⟩; rintro J ⟨x, u, hAdm, rfl⟩; exact hUpper x u hAdm
    rw [← hConstRet]; exact le_optimalValueFunction_of_isAdmissibleTrajectory hConstAdm hBdd

private lemma not_differentiableAt_abs_zero : ¬ DifferentiableAt ℝ (fun s : ℝ ↦ |s|) 0 := by
  intro hDiff
  have hRight : HasDerivWithinAt (fun s : ℝ ↦ |s|) 1 (Set.Ici 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr (fun _ hs ↦ abs_of_nonneg hs) (by simp)
  have hLeft : HasDerivWithinAt (fun s : ℝ ↦ |s|) (-1) (Set.Iic 0) 0 :=
    (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt.congr (fun _ hs ↦ abs_of_nonpos hs) (by simp)
  have hEq1 : derivWithin (fun s : ℝ ↦ |s|) (Set.Ici 0) 0 = 1 :=
    hRight.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hEq1' : derivWithin (fun s : ℝ ↦ |s|) (Set.Ici 0) 0 = deriv (fun s : ℝ ↦ |s|) 0 :=
    hDiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hEq2 : derivWithin (fun s : ℝ ↦ |s|) (Set.Iic 0) 0 = -1 :=
    hLeft.derivWithin (uniqueDiffWithinAt_Iic 0)
  have hEq2' : derivWithin (fun s : ℝ ↦ |s|) (Set.Iic 0) 0 = deriv (fun s : ℝ ↦ |s|) 0 :=
    hDiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)
  linarith

/-- Counterexample to the necessity of $V^* \in C^1(\mathbb{R}^n)$: for the smooth controlled
system `stationaryDynamics` and smooth reward `bilinearSignReward` on the compact control set
$U = [-1, 1]$, the optimal value function $V^*(x) = |x_0|$ is not $C^1$ on $\mathbb{R}^1$. -/
theorem not_contDiff_optimalValueFunction_stationaryDynamics :
    ¬ ContDiff ℝ 1
      (optimalValueFunction (Real.exp (-1)) stationaryDynamics bilinearSignReward 0) := by
  intro hC1
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let ι : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₀
  have hCompC1 : ContDiff ℝ 1
      (optimalValueFunction (Real.exp (-1)) stationaryDynamics bilinearSignReward 0 ∘ ι) :=
    hC1.comp ι.contDiff
  have hCompEq :
      (optimalValueFunction (Real.exp (-1)) stationaryDynamics bilinearSignReward 0 ∘ ι) =
        fun s : ℝ ↦ |s| := by
    ext s
    rw [Function.comp_apply, optimalValueFunction_stationaryDynamics_bilinearSignReward]
    simp [ι, e₀]
  rw [hCompEq] at hCompC1
  exact not_differentiableAt_abs_zero (hCompC1.differentiable one_ne_zero 0)

/-- The optimal value function of `stationaryDynamics` and `bilinearSignReward` does not satisfy
the $C^1$ HJB equation predicate `SatisfiesHJBEquation`. -/
theorem not_satisfiesHJBEquation_optimalValueFunction_stationaryDynamics :
    ¬ SatisfiesHJBEquation (Real.exp (-1)) stationaryDynamics bilinearSignReward
      (optimalValueFunction (Real.exp (-1)) stationaryDynamics bilinearSignReward 0) :=
  fun h ↦ not_contDiff_optimalValueFunction_stationaryDynamics h.contDiff

end CounterexampleNonsmoothOptimalValue

section LQRIntendedDomainWitness
variable {n : ℕ}

/-- Direct velocity control dynamics $f(x, u) = u$ on $\mathbb{R}^n$. -/
def lqrDynamics (_ u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := u
theorem lqrDynamics_def :
    (lqrDynamics : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)) = fun _ u ↦ u := rfl
@[simp, grind =]
theorem lqrDynamics_apply (x u : EuclideanSpace ℝ (Fin n)) : lqrDynamics x u = u := rfl
/-- Quadratic LQR reward $R(x, u) = -\tfrac{1}{2} \|x\|^2 - \tfrac{1}{2} \|u\|^2$ on
$\mathbb{R}^n \times \mathbb{R}^n$. -/
noncomputable def lqrReward (x u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖u‖ ^ 2
theorem lqrReward_def :
    (lqrReward : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) =
      fun x u ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖u‖ ^ 2 := rfl
@[simp, grind =]
theorem lqrReward_apply (x u : EuclideanSpace ℝ (Fin n)) :
    lqrReward x u = -(1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖u‖ ^ 2 := rfl
/-- Positive algebraic Riccati feedback gain
$c(\gamma) = \tfrac{1}{2}\bigl(\ln \gamma + \sqrt{(\ln \gamma)^2 + 4}\bigr)$ for the discounted
continuous-time LQR problem. -/
noncomputable def lqrGain (γ : ℝ) : ℝ := (Real.log γ + Real.sqrt ((Real.log γ) ^ 2 + 4)) / 2
theorem lqrGain_def : lqrGain = fun γ ↦ (Real.log γ + Real.sqrt ((Real.log γ) ^ 2 + 4)) / 2 := rfl
@[simp, grind =]
theorem lqrGain_apply (γ : ℝ) :
    lqrGain γ = (Real.log γ + Real.sqrt ((Real.log γ) ^ 2 + 4)) / 2 := rfl
/-- The LQR Riccati gain $c(\gamma)$ is strictly positive for every $\gamma \in \mathbb{R}$. -/
theorem lqrGain_pos (γ : ℝ) : 0 < lqrGain γ := by
  rw [lqrGain_apply]
  have hLt : |Real.log γ| < Real.sqrt ((Real.log γ) ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hNegLe : -Real.log γ ≤ |Real.log γ| := by rw [← abs_neg]; exact le_abs_self _
  linarith
/-- The LQR Riccati gain $c(\gamma)$ satisfies the scalar algebraic Riccati equation
$c(\gamma)^2 - (\ln \gamma)\, c(\gamma) - 1 = 0$. -/
theorem lqrGain_sq_sub_log_mul_sub_one (γ : ℝ) :
    (lqrGain γ) ^ 2 - Real.log γ * lqrGain γ - 1 = 0 := by
  rw [lqrGain_apply]
  have hSq : Real.sqrt ((Real.log γ) ^ 2 + 4) ^ 2 = (Real.log γ) ^ 2 + 4 :=
    Real.sq_sqrt (by positivity)
  calc
    ((Real.log γ + Real.sqrt ((Real.log γ) ^ 2 + 4)) / 2) ^ 2 -
        Real.log γ * ((Real.log γ + Real.sqrt ((Real.log γ) ^ 2 + 4)) / 2) - 1
      = (Real.sqrt ((Real.log γ) ^ 2 + 4) ^ 2 - ((Real.log γ) ^ 2 + 4)) / 4 := by ring
    _ = 0 := by rw [hSq, sub_self, zero_div]
/-- Quadratic LQR value function $V(x) = -\tfrac{c(\gamma)}{2} \|x\|^2$ on $\mathbb{R}^n$. -/
noncomputable def lqrValueFunction (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(lqrGain γ / 2) * ‖x‖ ^ 2
theorem lqrValueFunction_def (γ : ℝ) :
    (lqrValueFunction γ : EuclideanSpace ℝ (Fin n) → ℝ) = fun x ↦ -(lqrGain γ / 2) * ‖x‖ ^ 2 := rfl
@[simp, grind =]
theorem lqrValueFunction_apply (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lqrValueFunction γ x = -(lqrGain γ / 2) * ‖x‖ ^ 2 := rfl
/-- Optimal linear state-feedback controller $u^*(x) = -c(\gamma) x$ on $\mathbb{R}^n$. -/
noncomputable def lqrOptimalController (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := (-lqrGain γ) • x
theorem lqrOptimalController_def (γ : ℝ) :
    (lqrOptimalController γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun x ↦ (-lqrGain γ) • x := rfl
@[simp, grind =]
theorem lqrOptimalController_apply (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lqrOptimalController γ x = (-lqrGain γ) • x := rfl
private lemma fderiv_lqrValueFunction_apply (γ : ℝ) (x u : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (lqrValueFunction γ) x u = -lqrGain γ * ⟪x, u⟫_ℝ := by
  have hFDeriv : HasFDerivAt (lqrValueFunction γ) (-(lqrGain γ / 2) • (2 • innerSL ℝ x)) x := by
    rw [lqrValueFunction_def]
    exact (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(lqrGain γ / 2))
  rw [hFDeriv.fderiv]; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
/-- Exact completion-of-squares formula for the pointwise HJB residual of the $n$-dimensional
continuous-time LQR problem:
$V(x) \ln \gamma + R(x, u) + D V(x)(f(x, u)) = -\tfrac{1}{2} \|u - u^*(x)\|^2$. -/
theorem hjbPointwiseResidual_lqr (γ : ℝ) (x u : EuclideanSpace ℝ (Fin n)) :
    hjbPointwiseResidual γ lqrDynamics lqrReward (lqrValueFunction γ) x u =
      -(1 / 2 : ℝ) * ‖u - lqrOptimalController γ x‖ ^ 2 := by
  rw [hjbPointwiseResidual_apply, hjbHamiltonianTerm_apply, lqrValueFunction_apply,
    lqrReward_apply, lqrDynamics_apply, fderiv_lqrValueFunction_apply, lqrOptimalController_apply]
  have hSub : u - (-lqrGain γ) • x = u + lqrGain γ • x := by rw [neg_smul, sub_neg_eq_add]
  have hNormSq : ‖u + lqrGain γ • x‖ ^ 2 =
      ‖u‖ ^ 2 + 2 * lqrGain γ * ⟪x, u⟫_ℝ + (lqrGain γ) ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]; ring
  rw [hSub, hNormSq]
  have hRiccati := lqrGain_sq_sub_log_mul_sub_one γ
  calc
    -(lqrGain γ / 2) * ‖x‖ ^ 2 * Real.log γ +
        (-(1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖u‖ ^ 2 + -lqrGain γ * ⟪x, u⟫_ℝ)
      = -(1 / 2 : ℝ) * (‖u‖ ^ 2 + 2 * lqrGain γ * ⟪x, u⟫_ℝ + (lqrGain γ) ^ 2 * ‖x‖ ^ 2) +
          (1 / 2 : ℝ) * ((lqrGain γ) ^ 2 - Real.log γ * lqrGain γ - 1) * ‖x‖ ^ 2 := by ring
    _ = -(1 / 2 : ℝ) * (‖u‖ ^ 2 + 2 * lqrGain γ * ⟪x, u⟫_ℝ + (lqrGain γ) ^ 2 * ‖x‖ ^ 2) := by
          rw [hRiccati, mul_zero, zero_mul, add_zero]
/-- The quadratic LQR value function `lqrValueFunction` satisfies the $C^1$ HJB equation on
$\mathbb{R}^n$. -/
theorem satisfiesHJBEquation_lqrValueFunction (γ : ℝ) :
    SatisfiesHJBEquation γ (lqrDynamics (n := n)) lqrReward (lqrValueFunction γ) := by
  have hC1 : ContDiff ℝ 1 (lqrValueFunction γ : EuclideanSpace ℝ (Fin n) → ℝ) := by
    rw [lqrValueFunction_def]; exact contDiff_const.mul (contDiff_norm_sq ℝ)
  exact ((satisfiesHJBEquation_and_isHJBOptimalController_iff γ (lqrDynamics (n := n)) lqrReward
    (lqrValueFunction γ) (lqrOptimalController γ)).mpr ⟨hC1, fun x u ↦ by
      rw [hjbPointwiseResidual_lqr]; linarith [sq_nonneg ‖u - lqrOptimalController γ x‖],
    fun x ↦ by rw [hjbPointwiseResidual_lqr, sub_self, norm_zero]; ring⟩).1
/-- The linear state-feedback law `lqrOptimalController` satisfies the HJB optimal controller
condition for `lqrValueFunction` on $\mathbb{R}^n$. -/
theorem isHJBOptimalController_lqrOptimalController (γ : ℝ) :
    IsHJBOptimalController γ (lqrDynamics (n := n)) lqrReward (lqrValueFunction γ)
      (lqrOptimalController γ) := by
  have hC1 : ContDiff ℝ 1 (lqrValueFunction γ : EuclideanSpace ℝ (Fin n) → ℝ) := by
    rw [lqrValueFunction_def]; exact contDiff_const.mul (contDiff_norm_sq ℝ)
  exact ((satisfiesHJBEquation_and_isHJBOptimalController_iff γ (lqrDynamics (n := n)) lqrReward
    (lqrValueFunction γ) (lqrOptimalController γ)).mpr ⟨hC1, fun x u ↦ by
      rw [hjbPointwiseResidual_lqr]; linarith [sq_nonneg ‖u - lqrOptimalController γ x‖],
    fun x ↦ by rw [hjbPointwiseResidual_lqr, sub_self, norm_zero]; ring⟩).2
/-- Closed-loop exponentially decaying state trajectory
$x^*(\tau) = e^{-c(\gamma)(\tau - t_0)} x_0$ generated by `lqrOptimalController` from $(t_0, x_0)$.
-/
noncomputable def lqrClosedLoopTrajectory (γ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin n) := Real.exp (-lqrGain γ * (τ - t₀)) • x₀
theorem lqrClosedLoopTrajectory_def (γ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    lqrClosedLoopTrajectory γ t₀ x₀ = fun τ ↦ Real.exp (-lqrGain γ * (τ - t₀)) • x₀ := rfl
@[simp, grind =]
theorem lqrClosedLoopTrajectory_apply (γ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    lqrClosedLoopTrajectory γ t₀ x₀ τ = Real.exp (-lqrGain γ * (τ - t₀)) • x₀ := rfl
/-- The LQR closed-loop trajectory $x^*(\tau) = e^{-c(\gamma)(\tau - t_0)} x_0$ satisfies the
closed-loop controlled ODE $\dot{x}^*(\tau) = f(x^*(\tau), u^*(x^*(\tau)))$ at every time
$\tau \in \mathbb{R}$. -/
theorem hasDerivAt_lqrClosedLoopTrajectory (γ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    HasDerivAt (lqrClosedLoopTrajectory γ t₀ x₀)
      (lqrDynamics (lqrClosedLoopTrajectory γ t₀ x₀ τ)
        (lqrOptimalController γ (lqrClosedLoopTrajectory γ t₀ x₀ τ))) τ := by
  have hLin : HasDerivAt (fun t : ℝ ↦ -lqrGain γ * (t - t₀)) (-lqrGain γ * 1) τ :=
    ((hasDerivAt_id τ).sub_const t₀).const_mul (-lqrGain γ)
  have hExp : HasDerivAt (fun t : ℝ ↦ Real.exp (-lqrGain γ * (t - t₀)))
      (Real.exp (-lqrGain γ * (τ - t₀)) * (-lqrGain γ * 1)) τ := hLin.exp
  have hSmul := hExp.smul_const x₀
  rw [lqrDynamics_apply, lqrOptimalController_apply, lqrClosedLoopTrajectory_apply,
    lqrClosedLoopTrajectory_def, smul_smul]
  convert hSmul using 2
  ring

private lemma lqrClosedLoopRewardIntegrand_eq {γ : ℝ} (hγ : 0 < γ) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    discountedRewardIntegrand γ lqrReward t₀ (lqrClosedLoopTrajectory γ t₀ x₀)
      (lqrOptimalController γ ∘ lqrClosedLoopTrajectory γ t₀ x₀) =
      fun τ ↦ (-(1 / 2 : ℝ) * (1 + (lqrGain γ) ^ 2) * ‖x₀‖ ^ 2 *
        Real.exp ((2 * lqrGain γ - Real.log γ) * t₀)) *
          Real.exp (-(2 * lqrGain γ - Real.log γ) * τ) := by
  ext τ
  rw [discountedRewardIntegrand_apply, Function.comp_apply, lqrReward_apply,
    lqrOptimalController_apply, lqrClosedLoopTrajectory_apply]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq, Real.rpow_def_of_pos hγ]
  have hExpSq : Real.exp (-lqrGain γ * (τ - t₀)) ^ 2 = Real.exp (-2 * lqrGain γ * (τ - t₀)) := by
    rw [sq, ← Real.exp_add]
    congr 1; ring
  rw [hExpSq]
  have hExpCombine :
      Real.exp (Real.log γ * (τ - t₀)) * Real.exp (-2 * lqrGain γ * (τ - t₀)) =
        Real.exp ((2 * lqrGain γ - Real.log γ) * t₀) *
          Real.exp (-(2 * lqrGain γ - Real.log γ) * τ) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  calc
    Real.exp (Real.log γ * (τ - t₀)) *
        (-(1 / 2 : ℝ) * (Real.exp (-2 * lqrGain γ * (τ - t₀)) * ‖x₀‖ ^ 2) -
          (1 / 2 : ℝ) * ((lqrGain γ) ^ 2 * (Real.exp (-2 * lqrGain γ * (τ - t₀)) * ‖x₀‖ ^ 2)))
      = (-(1 / 2 : ℝ) * (1 + (lqrGain γ) ^ 2) * ‖x₀‖ ^ 2) *
          (Real.exp (Real.log γ * (τ - t₀)) * Real.exp (-2 * lqrGain γ * (τ - t₀))) := by ring
    _ = (-(1 / 2 : ℝ) * (1 + (lqrGain γ) ^ 2) * ‖x₀‖ ^ 2 *
          Real.exp ((2 * lqrGain γ - Real.log γ) * t₀)) *
            Real.exp (-(2 * lqrGain γ - Real.log γ) * τ) := by
          rw [hExpCombine]; ring

private lemma two_mul_lqrGain_sub_log_pos (γ : ℝ) :
    0 < 2 * lqrGain γ - Real.log γ := by
  have hEq : 2 * lqrGain γ - Real.log γ = Real.sqrt ((Real.log γ) ^ 2 + 4) := by
    rw [lqrGain_apply]; ring
  rw [hEq]
  exact Real.sqrt_pos.mpr (by positivity)

/-- For $\gamma > 0$, the closed-loop LQR trajectory
$(x^*, u^* \circ x^*)$ generated by `lqrOptimalController` from $(t_0, x_0)$ is an admissible
trajectory on $\mathbb{R}^n$. -/
theorem isAdmissibleTrajectory_lqrClosedLoopTrajectory {γ : ℝ} (hγ : 0 < γ) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsAdmissibleTrajectory γ lqrDynamics lqrReward t₀ x₀
      (lqrClosedLoopTrajectory γ t₀ x₀)
      (lqrOptimalController γ ∘ lqrClosedLoopTrajectory γ t₀ x₀) := by
  rw [isAdmissibleTrajectory_iff]
  have hCtrl : IsControlTrajectory lqrDynamics t₀ x₀ (lqrClosedLoopTrajectory γ t₀ x₀)
      (lqrOptimalController γ ∘ lqrClosedLoopTrajectory γ t₀ x₀) :=
    isControlTrajectory_of_hasDerivAt (by simp [lqrClosedLoopTrajectory]) fun τ _ ↦
      hasDerivAt_lqrClosedLoopTrajectory γ t₀ x₀ τ
  have hContVel :
      ContinuousOn
        (fun τ ↦ lqrDynamics (lqrClosedLoopTrajectory γ t₀ x₀ τ)
          ((lqrOptimalController γ ∘ lqrClosedLoopTrajectory γ t₀ x₀) τ))
        (Set.Ici t₀) := by
    have hEqVel :
        (fun τ ↦ lqrDynamics (lqrClosedLoopTrajectory γ t₀ x₀ τ)
          ((lqrOptimalController γ ∘ lqrClosedLoopTrajectory γ t₀ x₀) τ)) =
        lqrClosedLoopTrajectory γ t₀ (-lqrGain γ • x₀) := by
      ext τ
      rw [Function.comp_apply, lqrDynamics_apply, lqrOptimalController_apply,
        lqrClosedLoopTrajectory_apply, lqrClosedLoopTrajectory_apply, smul_comm]
    rw [hEqVel]
    exact fun τ _ ↦
      (hasDerivAt_lqrClosedLoopTrajectory γ t₀ (-lqrGain γ • x₀) τ).continuousAt.continuousWithinAt
  refine ⟨hCtrl, hContVel, fun T _ ↦ ?_, ?_⟩
  · rw [lqrClosedLoopRewardIntegrand_eq hγ t₀ x₀]
    exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable t₀ T
  · rw [lqrClosedLoopRewardIntegrand_eq hγ t₀ x₀]
    exact (exp_neg_integrableOn_Ioi t₀ (two_mul_lqrGain_sub_log_pos γ)).const_mul _

/-- For $0 < \gamma < 1$, the LQR closed-loop trajectory satisfies the transversality condition
$\lim_{T \to \infty} \gamma^{T - t_0} V(x^*(T)) = 0$ from every initial pair $(t_0, x_0)$. -/
theorem satisfiesTransversality_lqrClosedLoopTrajectory {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    SatisfiesTransversality γ (lqrValueFunction γ) t₀ (lqrClosedLoopTrajectory γ t₀ x₀) := by
  refine satisfiesTransversality_of_norm_le hγ₀ hγ₁ ⟨(lqrGain γ / 2) * ‖x₀‖ ^ 2, fun τ hτ ↦ ?_⟩
  have hGainPos : 0 < lqrGain γ := lqrGain_pos γ
  have hExpLe : Real.exp (-lqrGain γ * (τ - t₀)) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
  have hNormTraj : ‖lqrClosedLoopTrajectory γ t₀ x₀ τ‖ ≤ ‖x₀‖ := by
    rw [lqrClosedLoopTrajectory_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg x₀) hExpLe
  have hSqLe : ‖lqrClosedLoopTrajectory γ t₀ x₀ τ‖ ^ 2 ≤ ‖x₀‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hNormTraj 2
  rw [lqrValueFunction_apply, norm_mul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (half_pos hGainPos), Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left hSqLe (half_pos hGainPos).le

/-- For $0 < \gamma < 1$, instantiating `discountedTrajectoryReturn_eq_of_isHJBOptimalController`
on the $n$-dimensional LQR problem proves that the infinite-horizon discounted return of the
closed-loop trajectory $(x^*, u^* \circ x^*)$ equals the quadratic value function
$V(x_0) = -\tfrac{c(\gamma)}{2} \|x_0\|^2$. -/
theorem discountedTrajectoryReturn_lqrClosedLoopTrajectory {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    discountedTrajectoryReturn γ lqrReward t₀ (lqrClosedLoopTrajectory γ t₀ x₀)
      (lqrOptimalController γ ∘ lqrClosedLoopTrajectory γ t₀ x₀) =
      lqrValueFunction γ x₀ :=
  discountedTrajectoryReturn_eq_of_isHJBOptimalController hγ₀
    (satisfiesHJBEquation_lqrValueFunction γ)
    (isHJBOptimalController_lqrOptimalController γ)
    (isAdmissibleTrajectory_lqrClosedLoopTrajectory hγ₀ t₀ x₀)
    (satisfiesTransversality_lqrClosedLoopTrajectory hγ₀ hγ₁ t₀ x₀)

/-- Every admissible trajectory of the $n$-dimensional continuous-time LQR problem automatically
satisfies the transversality condition $\lim_{T \to \infty} \gamma^{T - t_0} V(x(T)) = 0$ for all
$\gamma > 0$, because integrability of the discounted quadratic reward controls both
$\gamma^{\tau - t_0} \|x(\tau)\|^2$ and its time derivative on $(t_0, \infty)$. -/
theorem satisfiesTransversality_lqr_of_isAdmissibleTrajectory {γ : ℝ} (hγ : 0 < γ) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {x u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hAdm : IsAdmissibleTrajectory γ lqrDynamics lqrReward t₀ x₀ x u) :
    SatisfiesTransversality γ (lqrValueFunction γ) t₀ x := by
  let g : ℝ → ℝ := fun τ ↦ (γ ^ (τ - t₀)) * ‖x τ‖ ^ 2
  let g' : ℝ → ℝ := fun τ ↦ (γ ^ (τ - t₀)) * (‖x τ‖ ^ 2 * Real.log γ + 2 * ⟪x τ, u τ⟫_ℝ)
  let r : ℝ → ℝ := discountedRewardIntegrand γ lqrReward t₀ x u
  have hgDeriv : ∀ τ ≥ t₀, HasDerivWithinAt g (g' τ) (Set.Ici t₀) τ := by
    intro τ hτ
    have hPow : HasDerivWithinAt (fun t : ℝ ↦ γ ^ (t - t₀))
        (Real.log γ * 1 * γ ^ (τ - t₀)) (Set.Ici t₀) τ :=
      (((hasDerivAt_id τ).sub_const t₀).const_rpow hγ).hasDerivWithinAt
    have hNorm : HasDerivWithinAt (fun t ↦ ‖x t‖ ^ 2) ((2 • innerSL ℝ (x τ)) (u τ))
        (Set.Ici t₀) τ :=
      (hasStrictFDerivAt_norm_sq (x τ)).hasFDerivAt.comp_hasDerivWithinAt τ
        (by simpa [lqrDynamics_apply] using hAdm.isControlTrajectory.hasDerivWithinAt hτ)
    convert hPow.mul hNorm using 1
    simp only [g', smul_apply, innerSL_apply_apply]
    ring
  have hxCont : ContinuousOn x (Set.Ici t₀) :=
    fun τ hτ ↦ (hAdm.isControlTrajectory.hasDerivWithinAt hτ).continuousWithinAt
  have huCont : ContinuousOn u (Set.Ici t₀) := by
    simpa [lqrDynamics_apply] using hAdm.continuousOn_velocity
  have hPowCont : ContinuousOn (fun τ : ℝ ↦ γ ^ (τ - t₀)) (Set.Ici t₀) :=
    (continuous_const.rpow (continuous_id.sub continuous_const)
      fun _ ↦ Or.inl hγ.ne').continuousOn
  have hgCont : ContinuousOn g (Set.Ici t₀) := hPowCont.mul (hxCont.norm.pow 2)
  have hg'Cont : ContinuousOn g' (Set.Ici t₀) :=
    hPowCont.mul (((hxCont.norm.pow 2).mul continuousOn_const).add
      (continuousOn_const.mul (hxCont.inner huCont)))
  have hIntPos : IntegrableOn (fun τ ↦ -2 * r τ) (Set.Ioi t₀) volume :=
    hAdm.integrableOn.const_mul (-2)
  have hgInt : IntegrableOn g (Set.Ioi t₀) volume := by
    refine hIntPos.mono'
      ((hgCont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      (Eventually.of_forall fun τ ↦ ?_)
    have hrEq : -2 * r τ = (γ ^ (τ - t₀)) * (‖x τ‖ ^ 2 + ‖u τ‖ ^ 2) := by
      simp only [r, discountedRewardIntegrand_apply, lqrReward_apply]
      ring
    have hPowNonneg : 0 ≤ γ ^ (τ - t₀) := Real.rpow_nonneg hγ.le _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hPowNonneg (sq_nonneg _)), hrEq]
    nlinarith [sq_nonneg ‖u τ‖]
  have hg'Int : IntegrableOn g' (Set.Ioi t₀) volume := by
    refine (hIntPos.const_mul (|Real.log γ| + 1)).mono'
      ((hg'Cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      (Eventually.of_forall fun τ ↦ ?_)
    have hrEq : -2 * r τ = (γ ^ (τ - t₀)) * (‖x τ‖ ^ 2 + ‖u τ‖ ^ 2) := by
      simp only [r, discountedRewardIntegrand_apply, lqrReward_apply]
      ring
    have hPowNonneg : 0 ≤ γ ^ (τ - t₀) := Real.rpow_nonneg hγ.le _
    have hInner : |⟪x τ, u τ⟫_ℝ| ≤ ‖x τ‖ * ‖u τ‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_inner_le_norm (x τ) (u τ)
    have hAMGM : 2 * |⟪x τ, u τ⟫_ℝ| ≤ ‖x τ‖ ^ 2 + ‖u τ‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x τ‖ - ‖u τ‖), hInner]
    have hFac :
        |‖x τ‖ ^ 2 * Real.log γ + 2 * ⟪x τ, u τ⟫_ℝ| ≤
          (|Real.log γ| + 1) * (‖x τ‖ ^ 2 + ‖u τ‖ ^ 2) := by
      have hTri := abs_add_le (‖x τ‖ ^ 2 * Real.log γ) (2 * ⟪x τ, u τ⟫_ℝ)
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖x τ‖), abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hTri
      nlinarith [abs_nonneg (Real.log γ), sq_nonneg ‖u τ‖, hTri, hAMGM]
    rw [hrEq]
    calc
      ‖g' τ‖ = |(γ ^ (τ - t₀)) * (‖x τ‖ ^ 2 * Real.log γ + 2 * ⟪x τ, u τ⟫_ℝ)| :=
            Real.norm_eq_abs _
      _ = (γ ^ (τ - t₀)) * |‖x τ‖ ^ 2 * Real.log γ + 2 * ⟪x τ, u τ⟫_ℝ| := by
            rw [abs_mul, abs_of_nonneg hPowNonneg]
      _ ≤ (γ ^ (τ - t₀)) * ((|Real.log γ| + 1) * (‖x τ‖ ^ 2 + ‖u τ‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hFac hPowNonneg
      _ = (|Real.log γ| + 1) * ((γ ^ (τ - t₀)) * (‖x τ‖ ^ 2 + ‖u τ‖ ^ 2)) := by ring
  have hFTC : ∀ T ≥ t₀, g T = g t₀ + ∫ τ in t₀..T, g' τ := by
    intro T hT
    have hInt : IntervalIntegrable g' volume t₀ T :=
      (hg'Cont.mono (by rw [Set.uIcc_of_le hT]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
    have hSub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
      (hgCont.mono Set.Icc_subset_Ici_self)
      (fun τ hτ ↦ (hgDeriv τ hτ.1.le).hasDerivAt (Ici_mem_nhds hτ.1)) hInt
    linarith
  have hLimInt' : Tendsto (fun T ↦ ∫ τ in t₀..T, g' τ) atTop (𝓝 (∫ τ in Set.Ioi t₀, g' τ)) :=
    intervalIntegral_tendsto_integral_Ioi t₀ hg'Int tendsto_id
  let L : ℝ := g t₀ + ∫ τ in Set.Ioi t₀, g' τ
  have hgLim : Tendsto g atTop (𝓝 L) := by
    have hSum : Tendsto (fun T ↦ g t₀ + ∫ τ in t₀..T, g' τ) atTop (𝓝 L) :=
      tendsto_const_nhds.add hLimInt'
    refine hSum.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with T hT
    exact (hFTC T hT).symm
  have hL_nonneg : 0 ≤ L :=
    ge_of_tendsto hgLim (Eventually.of_forall fun τ ↦
      mul_nonneg (Real.rpow_nonneg hγ.le _) (sq_nonneg _))
  have hL_eq : L = 0 := by
    by_contra hL_ne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL_ne)
    obtain ⟨T₁, hT₁⟩ :=
      eventually_atTop.mp (hgLim.eventually (Ioi_mem_nhds (half_lt_self hL_pos)))
    let T₀ : ℝ := max t₀ T₁
    have ht₀T₀ : t₀ ≤ T₀ := le_max_left t₀ T₁
    have hLimIntG : Tendsto (fun T ↦ ∫ τ in t₀..T, g τ) atTop (𝓝 (∫ τ in Set.Ioi t₀, g τ)) :=
      intervalIntegral_tendsto_integral_Ioi t₀ hgInt tendsto_id
    let M : ℝ := (∫ τ in Set.Ioi t₀, g τ) + 1
    have hEvLt : ∀ᶠ T in atTop, (∫ τ in t₀..T, g τ) < M :=
      hLimIntG.eventually (Iio_mem_nhds (lt_add_one _))
    let T_req : ℝ := max T₀ (T₀ + 2 * (max M 0 + 1) / L)
    obtain ⟨T, hT_ge, hT_lt⟩ := ((eventually_ge_atTop T_req).and hEvLt).exists
    have hT₀T : T₀ ≤ T := (le_max_left _ _).trans hT_ge
    have hT_big : T₀ + 2 * (max M 0 + 1) / L ≤ T := (le_max_right _ _).trans hT_ge
    have hgInt1 : IntervalIntegrable g volume t₀ T₀ :=
      (hgCont.mono (by rw [Set.uIcc_of_le ht₀T₀]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
    have hgInt2 : IntervalIntegrable g volume T₀ T :=
      (hgCont.mono (by
        rw [Set.uIcc_of_le hT₀T]
        exact fun τ hτ ↦ ht₀T₀.trans hτ.1)).intervalIntegrable
    have hSplit : (∫ τ in t₀..T₀, g τ) + (∫ τ in T₀..T, g τ) = ∫ τ in t₀..T, g τ :=
      intervalIntegral.integral_add_adjacent_intervals hgInt1 hgInt2
    have hInt1_nonneg : 0 ≤ ∫ τ in t₀..T₀, g τ :=
      intervalIntegral.integral_nonneg ht₀T₀ fun τ _ ↦
        mul_nonneg (Real.rpow_nonneg hγ.le _) (sq_nonneg _)
    have hInt2_ge : (T - T₀) * (L / 2) ≤ ∫ τ in T₀..T, g τ := by
      have hMono : (∫ _ in T₀..T, (L / 2)) ≤ ∫ τ in T₀..T, g τ :=
        intervalIntegral.integral_mono_on hT₀T intervalIntegrable_const hgInt2 fun τ hτ ↦
          (hT₁ τ ((le_max_right t₀ T₁).trans hτ.1)).le
      rw [intervalIntegral.integral_const, smul_eq_mul] at hMono
      exact hMono
    have hProd_ge : max M 0 + 1 ≤ (T - T₀) * (L / 2) := by
      have hSub : 2 * (max M 0 + 1) / L ≤ T - T₀ := by linarith
      have hMul := mul_le_mul_of_nonneg_right hSub (half_pos hL_pos).le
      have hCancel : 2 * (max M 0 + 1) / L * (L / 2) = max M 0 + 1 := by
        calc
          2 * (max M 0 + 1) / L * (L / 2) = (max M 0 + 1) * (L / L) := by ring
          _ = max M 0 + 1 := by rw [div_self hL_pos.ne', mul_one]
      linarith
    linarith [le_max_left M 0]
  rw [hL_eq] at hgLim
  rw [satisfiesTransversality_iff]
  have hScaled : Tendsto (fun τ ↦ -(lqrGain γ / 2) * g τ) atTop (𝓝 (-(lqrGain γ / 2) * 0)) :=
    hgLim.const_mul (-(lqrGain γ / 2))
  rw [mul_zero] at hScaled
  refine hScaled.congr fun τ ↦ ?_
  rw [discountedValueAlong_apply, lqrValueFunction_apply]
  dsimp [g]
  ring

/-- For $0 < \gamma$, instantiating `hjb_verification_optimalValueFunction_eq` on the
$n$-dimensional LQR problem with `satisfiesTransversality_lqr_of_isAdmissibleTrajectory` shows
unconditionally that `lqrValueFunction` equals the optimal value function on $\mathbb{R}^n$ and
`lqrClosedLoopTrajectory` attains the optimal infinite-horizon return. -/
theorem lqrValueFunction_eq_optimalValueFunction {γ : ℝ} (hγ₀ : 0 < γ)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    lqrValueFunction γ x₀ = optimalValueFunction γ (lqrDynamics (n := n)) lqrReward t₀ x₀ ∧
      discountedTrajectoryReturn γ lqrReward t₀ (lqrClosedLoopTrajectory γ t₀ x₀)
        (lqrOptimalController γ ∘ lqrClosedLoopTrajectory γ t₀ x₀) =
        optimalValueFunction γ (lqrDynamics (n := n)) lqrReward t₀ x₀ :=
  hjb_verification_optimalValueFunction_eq hγ₀ (satisfiesHJBEquation_lqrValueFunction γ)
    (isHJBOptimalController_lqrOptimalController γ)
    (fun _ _ hAdm ↦ satisfiesTransversality_lqr_of_isAdmissibleTrajectory hγ₀ t₀ x₀ hAdm)
    (isAdmissibleTrajectory_lqrClosedLoopTrajectory hγ₀ t₀ x₀)

end LQRIntendedDomainWitness
end Papers.arxiv_2302_00237
