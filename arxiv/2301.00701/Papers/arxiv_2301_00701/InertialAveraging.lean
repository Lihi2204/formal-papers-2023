module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hedy Attouch, Radu Ioan Bot, and Dang-Khoa Nguyen, "Fast convex optimization via closed-loop time
scaling of gradient dynamics", arXiv:2301.00701 (v1), https://arxiv.org/abs/2301.00701. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2301_00701/README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2301_00701.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Papers.arxiv_2301_00701.NonlinearGronwall
import Papers.arxiv_2301_00701.SteepestDescent
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Time Scaling and Averaging for Damped Inertial Gradient Systems

Asymptotic convergence analysis of second-order damped inertial gradient systems with implicit
Hessian-driven damping obtained by time scaling and averaging of continuous steepest descent in a
real Hilbert space $H$, under the standing assumption $(\mathcal{A})$ (`IsAdmissibleObjective`).

Given a smooth increasing time scale $\tau : [t_0, +\infty) \to (0, +\infty)$ with
$\dot{\tau} > 0$ and $\tau(t) \to +\infty$, and an averaging parameter $\gamma > 0$, we define the
second-order system predicate `IsInertialTimeScaled` and the auxiliary trajectory
$y(t) := x(t) + \frac{1}{\gamma} \frac{\tau(t)}{\dot{\tau}(t)} \dot{x}(t)$. We show that $x$ solves
the second-order inertial system if and only if $y$ solves the time-rescaled steepest descent
system $\dot{y}(t) + \dot{\tau}(t) \nabla f(y(t)) = 0$, prove the integral averaging representation
for $x(t)$ in terms of $y$, establish a subgradient-based weighted interval-integral Jensen
inequality, and derive objective value convergence rates and weak convergence to a global
minimizer for both $\gamma > 1$ ($o(\tau(t)^{-1})$) and the limiting case $\gamma = 1$
($o(\ln(\tau(t)) / \tau(t))$ and $o(\ln t / t^\theta)$ under polynomial growth of $\tau$).
Open-loop Nesterov-type specializations for $\alpha > 3$ and quadratic intended-domain
witnesses are provided in `Papers/arxiv_2301_00701/InertialOpenLoop.lean`.

## Main declarations

- `Papers.arxiv_2301_00701.inertialAuxTraj`: auxiliary trajectory
  $y(t) = x(t) + \frac{1}{\gamma}\frac{\tau(t)}{\dot{\tau}(t)}\dot{x}(t)$, with unfolding
  `inertialAuxTraj_def`.
- `Papers.arxiv_2301_00701.IsInertialTimeScaled`: solution predicate for the second-order
  time-scaled inertial ODE with implicit Hessian-driven damping, with unfolding and equivalence
  APIs (`isInertialTimeScaled_def`, `isInertialTimeScaled_iff`) and calculus accessors.
- `Papers.arxiv_2301_00701.inertialAuxTraj_hasDerivWithinAt`,
  `Papers.arxiv_2301_00701.isInertialTimeScaled_iff_auxTraj`: exact equivalence between
  the second-order inertial ODE and the first-order time-rescaled steepest descent ODE for $y$.
- `Papers.arxiv_2301_00701.inertial_averaging_formula`: integral averaging representation
  of $x(t)$ in terms of $x(t_0)$ and $y$.
- `Papers.arxiv_2301_00701.IsAdmissibleObjective.jensen_weighted_intervalIntegral`:
  subgradient-based weighted interval-integral Jensen inequality for admissible objectives.
- `Papers.arxiv_2301_00701.inertialTimeScaled_convergence`: $o(\tau(t)^{-1})$ objective
  value decay and weak convergence to a minimizer when $\gamma > 1$.
- `Papers.arxiv_2301_00701.inertialTimeScaled_gamma_one_convergence`,
  `Papers.arxiv_2301_00701.inertialTimeScaled_gamma_one_poly_rate`: limiting case
  $\gamma = 1$ yielding $o(\ln(\tau(t)) / \tau(t))$ and $o(\ln t / t^\theta)$ value decay
  together with weak convergence to a minimizer.

## Source correspondence

Anchored to `ABN-closed-loop-january-2-2023.tex`
(`arXiv:2301.00701v1`):

- `\label{change var2540v}`, `\label{change var254}`: `IsInertialTimeScaled`.
- `\label{SD_rescale_basic_001}`, `\label{change var251-derivative}`:
  `inertialAuxTraj`, `inertialAuxTraj_hasDerivWithinAt`, `isInertialTimeScaled_iff_auxTraj`.
- `\label{change var247}`: `inertial_averaging_formula`.
- Section 3.1 (Jensen step): `IsAdmissibleObjective.jensen_weighted_intervalIntegral`.
- Theorem `\label{thm:basic_inertial_general}` (Eq. `\label{basic101}`):
  `inertialTimeScaled_convergence`.
- Theorem `\label{thm:basic_inertial_general_c}` (Eqs. `\label{basic101_c}`):
  `inertialTimeScaled_gamma_one_convergence`,
  `inertialTimeScaled_gamma_one_poly_rate`.

## Formalization Notes

- In Theorem `\label{thm:basic_inertial_general}` and `\label{thm:basic_inertial_general_c}`,
  the source preprint describes $\tau : [t_0, +\infty) \to \mathbb{R}_{++}$ as "increasing,
  continuously differentiable", while the ODE divides by $\dot{\tau}(t)$ and includes
  $\ddot{\tau}(t)$. Our formalization states `0 < τ t`, `0 < τ' t`, and first and second
  derivatives `τ'`, `τ''` explicitly on $[t_0, +\infty)$.
- In the proof of `\label{change var247}` inside `\label{thm:basic_inertial_general}`, the source
  preprint replaces $x(t_0)$ by $y(t_0)$ using "the choice of the Cauchy data $y(t_0) = x(t_0)$"
  (corresponding to $\dot{x}(t_0) = 0$), which is absent from the theorem statement. No initial
  condition $y(t_0) = x(t_0)$ is needed: keeping $x(t_0)$ in `inertial_averaging_formula`
  directly gives the required $o(\tau(t)^{-1})$ (for $\gamma > 1$) and $o(\ln(\tau(t))/\tau(t))$
  (for $\gamma = 1$) bounds.
- In the integration-by-parts step of `\label{thm:basic_inertial_general}`, the preprint prints
  $[\tau(t)]^{1-\gamma}$ instead of $[\tau(u)]^{1-\gamma}$ inside the $u$-derivative and writes
  $\eta \tau(t_0)$ instead of $\eta$ in the ergodic tail bound. Our proof avoids integration by
  parts by applying `tendsto_continuous_weighted_average_zero` directly with exponent $\gamma - 1$
  and $\gamma$.
- For the open-loop choice $p = 1, q = 2$, the preprint writes $\tau(t) = t^2 / 4$ in the
  introduction (giving gradient coefficient $(\alpha - 1)/2$) and $\tau(t) = t^2 / (2(\alpha - 1))$
  in the Section 3.1 remark (giving unit gradient coefficient); both satisfy `IsInertialTimeScaled`
  with $\gamma = (\alpha - 1)/2 > 1$ for $\alpha > 3$ and $t_0 > 0$ (formalized in
  `Papers/arxiv_2301_00701/InertialOpenLoop.lean`).
-/

public section

namespace Papers.arxiv_2301_00701

open Asymptotics Filter MeasureTheory Set Topology
open scoped InnerProductSpace

/-! ### Auxiliary trajectory and second-order inertial ODE predicate -/

section InertialAuxDef

variable {H : Type*} [Add H] [SMul ℝ H]

/-- Auxiliary trajectory
$y(t) := x(t) + \frac{1}{\gamma} \frac{\tau(t)}{\dot{\tau}(t)} \dot{x}(t)$
associated with a solution $x$ of the time-scaled damped inertial gradient system. -/
noncomputable def inertialAuxTraj (γ : ℝ) (τ τ' : ℝ → ℝ) (x x' : ℝ → H) (t : ℝ) : H :=
  x t + ((1 / γ) * (τ t / τ' t)) • x' t

/-- Definitional unfolding of `inertialAuxTraj`. -/
theorem inertialAuxTraj_def (γ : ℝ) (τ τ' : ℝ → ℝ) (x x' : ℝ → H) (t : ℝ) :
    inertialAuxTraj γ τ τ' x x' t = x t + ((1 / γ) * (τ t / τ' t)) • x' t := by
  rfl

end InertialAuxDef

section InertialDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Solution trajectory $x : [t_0, +\infty) \to H$ (with velocity $x'$ and acceleration $x''$)
of the damped inertial system with implicit Hessian-driven damping
$$\ddot{x}(t) + \frac{(1 + \gamma)\dot{\tau}(t)^2 - \tau(t)\ddot{\tau}(t)}
  {\tau(t)\dot{\tau}(t)}\dot{x}(t)
  + \gamma \frac{\dot{\tau}(t)^2}{\tau(t)}
  \nabla f\!\left(x(t) + \frac{1}{\gamma}\frac{\tau(t)}{\dot{\tau}(t)}\dot{x}(t)\right) = 0$$
on $[t_0, +\infty)$. -/
def IsInertialTimeScaled (f : H → ℝ) (γ : ℝ) (τ τ' τ'' : ℝ → ℝ) (t₀ : ℝ)
    (x x' x'' : ℝ → H) : Prop :=
  (∀ t ≥ t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t) ∧
  (∀ t ≥ t₀, HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t) ∧
  (∀ t ≥ t₀, x'' t +
    (((1 + γ) * (τ' t) ^ 2 - τ t * τ'' t) / (τ t * τ' t)) • x' t +
    (γ * (τ' t) ^ 2 / τ t) • gradient f (x t + ((1 / γ) * (τ t / τ' t)) • x' t) = 0)

/-- Definitional unfolding of `IsInertialTimeScaled`. -/
theorem isInertialTimeScaled_def (f : H → ℝ) (γ : ℝ) (τ τ' τ'' : ℝ → ℝ) (t₀ : ℝ)
    (x x' x'' : ℝ → H) :
    IsInertialTimeScaled f γ τ τ' τ'' t₀ x x' x'' =
      ((∀ t ≥ t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t) ∧
      (∀ t ≥ t₀, HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t) ∧
      (∀ t ≥ t₀, x'' t +
        (((1 + γ) * (τ' t) ^ 2 - τ t * τ'' t) / (τ t * τ' t)) • x' t +
        (γ * (τ' t) ^ 2 / τ t) • gradient f (x t + ((1 / γ) * (τ t / τ' t)) • x' t) = 0)) := by
  rfl

/-- Characterization of `IsInertialTimeScaled`. -/
@[simp, grind =]
theorem isInertialTimeScaled_iff {f : H → ℝ} {γ : ℝ} {τ τ' τ'' : ℝ → ℝ} {t₀ : ℝ}
    {x x' x'' : ℝ → H} :
    IsInertialTimeScaled f γ τ τ' τ'' t₀ x x' x'' ↔
      (∀ t ≥ t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t) ∧
      (∀ t ≥ t₀, HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t) ∧
      (∀ t ≥ t₀, x'' t +
        (((1 + γ) * (τ' t) ^ 2 - τ t * τ'' t) / (τ t * τ' t)) • x' t +
        (γ * (τ' t) ^ 2 / τ t) • gradient f (x t + ((1 / γ) * (τ t / τ' t)) • x' t) = 0) :=
  Iff.rfl

/-- Derivative within $[t_0, +\infty)$ of a trajectory solving `IsInertialTimeScaled`. -/
theorem IsInertialTimeScaled.hasDerivWithinAt {f : H → ℝ} {γ : ℝ} {τ τ' τ'' : ℝ → ℝ} {t₀ : ℝ}
    {x x' x'' : ℝ → H} (hx : IsInertialTimeScaled f γ τ τ' τ'' t₀ x x' x'')
    {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt x (x' t) (Set.Ici t₀) t :=
  hx.1 t ht

/-- Derivative within $[t_0, +\infty)$ of the velocity along a trajectory solving
`IsInertialTimeScaled`. -/
theorem IsInertialTimeScaled.hasDerivWithinAt_vel {f : H → ℝ} {γ : ℝ} {τ τ' τ'' : ℝ → ℝ} {t₀ : ℝ}
    {x x' x'' : ℝ → H} (hx : IsInertialTimeScaled f γ τ τ' τ'' t₀ x x' x'')
    {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t :=
  hx.2.1 t ht

/-- Second-order ODE identity satisfied at every $t \ge t_0$ by a solution of
`IsInertialTimeScaled`. -/
theorem IsInertialTimeScaled.eq {f : H → ℝ} {γ : ℝ} {τ τ' τ'' : ℝ → ℝ} {t₀ : ℝ}
    {x x' x'' : ℝ → H} (hx : IsInertialTimeScaled f γ τ τ' τ'' t₀ x x' x'')
    {t : ℝ} (ht : t₀ ≤ t) :
    x'' t +
      (((1 + γ) * (τ' t) ^ 2 - τ t * τ'' t) / (τ t * τ' t)) • x' t +
      (γ * (τ' t) ^ 2 / τ t) • gradient f (x t + ((1 / γ) * (τ t / τ' t)) • x' t) = 0 :=
  hx.2.2 t ht

/-- Continuity of a trajectory solving `IsInertialTimeScaled` on $[t_0, +\infty)$. -/
theorem IsInertialTimeScaled.continuousOn {f : H → ℝ} {γ : ℝ} {τ τ' τ'' : ℝ → ℝ} {t₀ : ℝ}
    {x x' x'' : ℝ → H} (hx : IsInertialTimeScaled f γ τ τ' τ'' t₀ x x' x'') :
    ContinuousOn x (Set.Ici t₀) :=
  fun t ht ↦ (hx.1 t ht).continuousWithinAt

/-- Continuity of the velocity along a trajectory solving `IsInertialTimeScaled` on
$[t_0, +\infty)$. -/
theorem IsInertialTimeScaled.continuousOn_vel {f : H → ℝ} {γ : ℝ} {τ τ' τ'' : ℝ → ℝ} {t₀ : ℝ}
    {x x' x'' : ℝ → H} (hx : IsInertialTimeScaled f γ τ τ' τ'' t₀ x x' x'') :
    ContinuousOn x' (Set.Ici t₀) :=
  fun t ht ↦ (hx.2.1 t ht).continuousWithinAt

end InertialDefs

/-! ### Equivalence with time-rescaled steepest descent, averaging, and Jensen's inequality -/

section InertialAuxDeriv

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private lemma inertialAuxTraj_hasDerivWithinAt_of_deriv (γ : ℝ) {t₀ : ℝ} {τ τ' τ'' : ℝ → ℝ}
    {x x' x'' : ℝ → H}
    (hτ'_pos : ∀ t ≥ t₀, 0 < τ' t)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ' (τ'' t) (Set.Ici t₀) t)
    (hx_deriv : ∀ t ≥ t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t)
    (hx'_deriv : ∀ t ≥ t₀, HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t)
    {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt (inertialAuxTraj γ τ τ' x x')
      ((1 + (1 / γ) * (((τ' t) ^ 2 - τ t * τ'' t) / (τ' t) ^ 2)) • x' t +
        ((1 / γ) * (τ t / τ' t)) • x'' t)
      (Set.Ici t₀) t := by
  have hdiv : HasDerivWithinAt (fun u ↦ τ u / τ' u)
      ((τ' t * τ' t - τ t * τ'' t) / (τ' t) ^ 2) (Set.Ici t₀) t :=
    (hτ_deriv t ht).div (hτ'_deriv t ht) (hτ'_pos t ht).ne'
  have hcoeff : HasDerivWithinAt (fun u ↦ (1 / γ) * (τ u / τ' u))
      ((1 / γ) * (((τ' t) ^ 2 - τ t * τ'' t) / (τ' t) ^ 2)) (Set.Ici t₀) t := by
    convert hdiv.const_mul (1 / γ) using 2
    ring
  have hterm : HasDerivWithinAt (fun u ↦ ((1 / γ) * (τ u / τ' u)) • x' u)
      (((1 / γ) * (τ t / τ' t)) • x'' t +
        ((1 / γ) * (((τ' t) ^ 2 - τ t * τ'' t) / (τ' t) ^ 2)) • x' t) (Set.Ici t₀) t :=
    hcoeff.fun_smul (hx'_deriv t ht)
  have hsum := (hx_deriv t ht).fun_add hterm
  refine hsum.congr_deriv ?_
  module

end InertialAuxDeriv

section EquivalenceAndAveraging

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- First-order reduction of `IsInertialTimeScaled`: if $x$ solves the second-order inertial system
on $[t_0, +\infty)$ with $\gamma > 0$, $\tau > 0$, and $\dot{\tau} > 0$, then the auxiliary
trajectory $y(t) := x(t) + \frac{1}{\gamma} \frac{\tau(t)}{\dot{\tau}(t)} \dot{x}(t)$ satisfies
$\dot{y}(t) + \dot{\tau}(t) \nabla f(y(t)) = 0$ on $[t_0, +\infty)$. -/
theorem inertialAuxTraj_hasDerivWithinAt {f : H → ℝ} {γ : ℝ} {τ τ' τ'' : ℝ → ℝ} {t₀ : ℝ}
    {x x' x'' : ℝ → H}
    (hγ : 0 < γ)
    (hτ_pos : ∀ t ≥ t₀, 0 < τ t)
    (hτ'_pos : ∀ t ≥ t₀, 0 < τ' t)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ' (τ'' t) (Set.Ici t₀) t)
    (hx : IsInertialTimeScaled f γ τ τ' τ'' t₀ x x' x'') :
    ∀ t ≥ t₀, HasDerivWithinAt (inertialAuxTraj γ τ τ' x x')
      (-(τ' t • gradient f (inertialAuxTraj γ τ τ' x x' t))) (Set.Ici t₀) t := by
  intro t ht
  have hd := inertialAuxTraj_hasDerivWithinAt_of_deriv γ hτ'_pos hτ_deriv hτ'_deriv
    hx.1 hx.2.1 ht
  have heq := congrArg (fun v : H ↦ ((1 / γ) * (τ t / τ' t)) • v) (hx.eq ht)
  simp only [smul_zero, smul_add, smul_smul] at heq
  have hτt : τ t ≠ 0 := (hτ_pos t ht).ne'
  have hτ't : τ' t ≠ 0 := (hτ'_pos t ht).ne'
  have hc1 : (1 / γ) * (τ t / τ' t) * (((1 + γ) * (τ' t) ^ 2 - τ t * τ'' t) / (τ t * τ' t)) =
      1 + (1 / γ) * (((τ' t) ^ 2 - τ t * τ'' t) / (τ' t) ^ 2) := by
    field_simp [hγ.ne', hτt, hτ't]
    ring
  have hc2 : (1 / γ) * (τ t / τ' t) * (γ * (τ' t) ^ 2 / τ t) = τ' t := by
    field_simp [hγ.ne', hτt, hτ't]
  rw [hc1, hc2, ← inertialAuxTraj_def γ τ τ' x x' t, add_comm (((1 / γ) * _) • x'' t)] at heq
  have hderiv_eq : (1 + (1 / γ) * (((τ' t) ^ 2 - τ t * τ'' t) / (τ' t) ^ 2)) • x' t +
      ((1 / γ) * (τ t / τ' t)) • x'' t =
      -(τ' t • gradient f (inertialAuxTraj γ τ τ' x x' t)) :=
    eq_neg_of_add_eq_zero_left heq
  rwa [← hderiv_eq]

/-- Exact equivalence between the second-order inertial system `IsInertialTimeScaled` and the
first-order time-rescaled steepest descent system for `inertialAuxTraj` on $[t_0, +\infty)$. -/
theorem isInertialTimeScaled_iff_auxTraj {f : H → ℝ} {γ : ℝ} {τ τ' τ'' : ℝ → ℝ} {t₀ : ℝ}
    {x x' x'' : ℝ → H}
    (hγ : 0 < γ)
    (hτ_pos : ∀ t ≥ t₀, 0 < τ t)
    (hτ'_pos : ∀ t ≥ t₀, 0 < τ' t)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ' (τ'' t) (Set.Ici t₀) t)
    (hx_deriv : ∀ t ≥ t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t)
    (hx'_deriv : ∀ t ≥ t₀, HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t) :
    IsInertialTimeScaled f γ τ τ' τ'' t₀ x x' x'' ↔
      ∀ t ≥ t₀, HasDerivWithinAt (inertialAuxTraj γ τ τ' x x')
        (-(τ' t • gradient f (inertialAuxTraj γ τ τ' x x' t))) (Set.Ici t₀) t := by
  constructor
  · exact fun hx ↦ inertialAuxTraj_hasDerivWithinAt hγ hτ_pos hτ'_pos hτ_deriv hτ'_deriv hx
  · intro hy
    refine ⟨hx_deriv, hx'_deriv, fun t ht ↦ ?_⟩
    have hd := inertialAuxTraj_hasDerivWithinAt_of_deriv γ hτ'_pos hτ_deriv hτ'_deriv
      hx_deriv hx'_deriv ht
    have huniq := uniqueDiffOn_Ici t₀ t ht
    have heq_deriv : (1 + (1 / γ) * (((τ' t) ^ 2 - τ t * τ'' t) / (τ' t) ^ 2)) • x' t +
        ((1 / γ) * (τ t / τ' t)) • x'' t =
        -(τ' t • gradient f (inertialAuxTraj γ τ τ' x x' t)) := by
      rw [← hd.derivWithin huniq, (hy t ht).derivWithin huniq]
    have hsum_zero : ((1 / γ) * (τ t / τ' t)) • x'' t +
        (1 + (1 / γ) * (((τ' t) ^ 2 - τ t * τ'' t) / (τ' t) ^ 2)) • x' t +
        τ' t • gradient f (inertialAuxTraj γ τ τ' x x' t) = 0 := by
      rw [add_comm (((1 / γ) * (τ t / τ' t)) • x'' t), heq_deriv, neg_add_cancel]
    have hscaled := congrArg (fun v : H ↦ (γ * (τ' t / τ t)) • v) hsum_zero
    simp only [smul_zero, smul_add, smul_smul] at hscaled
    have hτt : τ t ≠ 0 := (hτ_pos t ht).ne'
    have hτ't : τ' t ≠ 0 := (hτ'_pos t ht).ne'
    have h1 : γ * (τ' t / τ t) * ((1 / γ) * (τ t / τ' t)) = 1 := by
      field_simp [hγ.ne', hτt, hτ't]
    have h2 : γ * (τ' t / τ t) * (1 + (1 / γ) * (((τ' t) ^ 2 - τ t * τ'' t) / (τ' t) ^ 2)) =
        ((1 + γ) * (τ' t) ^ 2 - τ t * τ'' t) / (τ t * τ' t) := by
      field_simp [hγ.ne', hτt, hτ't]
      ring
    have h3 : γ * (τ' t / τ t) * τ' t = γ * (τ' t) ^ 2 / τ t := by ring
    rw [h1, one_smul, h2, h3, inertialAuxTraj_def] at hscaled
    exact hscaled

/-- Integral averaging representation for solutions of the time-scaled inertial system: for
$\gamma > 0$ and $t \ge t_0$,
$$x(t) = \left(\frac{\tau(t_0)}{\tau(t)}\right)^\gamma x(t_0) +
  \frac{\gamma}{\tau(t)^\gamma} \int_{t_0}^t \dot{\tau}(u) \tau(u)^{\gamma - 1} y(u)\,du,$$
where $y(u) = x(u) + \frac{1}{\gamma}\frac{\tau(u)}{\dot{\tau}(u)}\dot{x}(u)$. -/
theorem inertial_averaging_formula {γ t₀ t : ℝ} {τ τ' : ℝ → ℝ} {x x' : ℝ → H}
    (hγ : 0 < γ) (ht : t₀ ≤ t)
    (hτ_pos : ∀ u ≥ t₀, 0 < τ u)
    (hτ'_pos : ∀ u ≥ t₀, 0 < τ' u)
    (hτ_deriv : ∀ u ≥ t₀, HasDerivWithinAt τ (τ' u) (Set.Ici t₀) u)
    (hτ'_cont : ContinuousOn τ' (Set.Ici t₀))
    (hx_deriv : ∀ u ≥ t₀, HasDerivWithinAt x (x' u) (Set.Ici t₀) u)
    (hx'_cont : ContinuousOn x' (Set.Ici t₀)) :
    x t = ((τ t₀ / τ t) ^ γ) • x t₀ +
      (γ / (τ t) ^ γ) • ∫ u in t₀..t,
        (τ' u * (τ u) ^ (γ - 1)) • inertialAuxTraj γ τ τ' x x' u := by
  have hτ_cont : ContinuousOn τ (Set.Ici t₀) := fun u hu ↦ (hτ_deriv u hu).continuousWithinAt
  have hx_cont : ContinuousOn x (Set.Ici t₀) := fun u hu ↦ (hx_deriv u hu).continuousWithinAt
  have hIcc_sub : Set.Icc t₀ t ⊆ Set.Ici t₀ := Set.Icc_subset_Ici_self
  have hy_cont : ContinuousOn (inertialAuxTraj γ τ τ' x x') (Set.Ici t₀) := by
    refine hx_cont.add ?_
    refine (continuousOn_const.mul (hτ_cont.div hτ'_cont fun u hu ↦ (hτ'_pos u hu).ne')).smul
      hx'_cont
  have hint_cont : ContinuousOn
      (fun u ↦ (γ * (τ' u * (τ u) ^ (γ - 1))) • inertialAuxTraj γ τ τ' x x' u)
      (Set.Icc t₀ t) := by
    refine (continuousOn_const.mul ((hτ'_cont.mono hIcc_sub).mul
      ((hτ_cont.mono hIcc_sub).rpow_const fun u hu ↦ Or.inl (hτ_pos u hu.1).ne'))).smul
      (hy_cont.mono hIcc_sub)
  have hint_integrable : IntervalIntegrable
      (fun u ↦ (γ * (τ' u * (τ u) ^ (γ - 1))) • inertialAuxTraj γ τ τ' x x' u)
      volume t₀ t :=
    hint_cont.intervalIntegrable_of_Icc ht
  have hF_cont : ContinuousOn (fun u ↦ (τ u) ^ γ • x u) (Set.Icc t₀ t) :=
    ((hτ_cont.mono hIcc_sub).rpow_const fun u hu ↦ Or.inl (hτ_pos u hu.1).ne').smul
      (hx_cont.mono hIcc_sub)
  have hF_deriv : ∀ u ∈ Set.Ioo t₀ t,
      HasDerivAt (fun r ↦ (τ r) ^ γ • x r)
        ((γ * (τ' u * (τ u) ^ (γ - 1))) • inertialAuxTraj γ τ τ' x x' u) u := by
    intro u hu
    have hu_ge : t₀ ≤ u := hu.1.le
    have hτu := (hτ_deriv u hu_ge).hasDerivAt (Ici_mem_nhds hu.1)
    have hxu := (hx_deriv u hu_ge).hasDerivAt (Ici_mem_nhds hu.1)
    have hrpow : HasDerivAt (fun r ↦ (τ r) ^ γ) (τ' u * γ * (τ u) ^ (γ - 1)) u :=
      hτu.rpow_const (p := γ) (Or.inl (hτ_pos u hu_ge).ne')
    have hprod := hrpow.fun_smul hxu
    refine hprod.congr_deriv ?_
    rw [inertialAuxTraj_def, smul_add, smul_smul]
    have hc1 : γ * (τ' u * (τ u) ^ (γ - 1)) = τ' u * γ * (τ u) ^ (γ - 1) := by ring
    have hc2 : γ * (τ' u * (τ u) ^ (γ - 1)) * ((1 / γ) * (τ u / τ' u)) = (τ u) ^ γ := by
      have hτ'u : τ' u ≠ 0 := (hτ'_pos u hu_ge).ne'
      calc γ * (τ' u * (τ u) ^ (γ - 1)) * ((1 / γ) * (τ u / τ' u))
          = (γ * (1 / γ)) * (τ' u / τ' u) * ((τ u) ^ (γ - 1) * τ u) := by ring
        _ = 1 * 1 * ((τ u) ^ (γ - 1) * τ u) := by
            rw [one_div, mul_inv_cancel₀ hγ.ne', div_self hτ'u]
        _ = (τ u) ^ γ := by
            rw [one_mul, one_mul, ← Real.rpow_add_one (hτ_pos u hu_ge).ne', sub_add_cancel]
    rw [hc2, hc1, add_comm]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont hF_deriv
    hint_integrable
  have hinner_int : IntervalIntegrable
      (fun u ↦ (τ' u * (τ u) ^ (γ - 1)) • inertialAuxTraj γ τ τ' x x' u)
      volume t₀ t := by
    have hcont : ContinuousOn
        (fun u ↦ (τ' u * (τ u) ^ (γ - 1)) • inertialAuxTraj γ τ τ' x x' u)
        (Set.Icc t₀ t) :=
      ((hτ'_cont.mono hIcc_sub).mul
        ((hτ_cont.mono hIcc_sub).rpow_const fun u hu ↦ Or.inl (hτ_pos u hu.1).ne')).smul
        (hy_cont.mono hIcc_sub)
    exact hcont.intervalIntegrable_of_Icc ht
  have hsmul_int :
      ∫ u in t₀..t, (γ * (τ' u * (τ u) ^ (γ - 1))) • inertialAuxTraj γ τ τ' x x' u =
        γ • ∫ u in t₀..t, (τ' u * (τ u) ^ (γ - 1)) • inertialAuxTraj γ τ τ' x x' u := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [smul_smul]
  rw [hsmul_int] at hftc
  have hpow_eq : (τ t) ^ γ • x t =
      (τ t₀) ^ γ • x t₀ +
        γ • ∫ u in t₀..t, (τ' u * (τ u) ^ (γ - 1)) • inertialAuxTraj γ τ τ' x x' u := by
    rw [hftc]
    abel
  have hτt_pow_pos : 0 < (τ t) ^ γ := Real.rpow_pos_of_pos (hτ_pos t ht) γ
  have hscaled := congrArg (fun v : H ↦ ((τ t) ^ γ)⁻¹ • v) hpow_eq
  simp only [smul_add, smul_smul] at hscaled
  rw [inv_mul_cancel₀ hτt_pow_pos.ne', one_smul] at hscaled
  rw [hscaled]
  have h1 : ((τ t) ^ γ)⁻¹ * (τ t₀) ^ γ = (τ t₀ / τ t) ^ γ := by
    rw [Real.div_rpow (hτ_pos t₀ le_rfl).le (hτ_pos t ht).le, div_eq_inv_mul]
  have h2 : ((τ t) ^ γ)⁻¹ * γ = γ / (τ t) ^ γ := by ring
  rw [h1, h2]

/-- Weighted interval-integral Jensen inequality for an admissible objective $f$:
if $t_0 \le t$, $\alpha \ge 0$, $\rho$ is continuous and nonnegative on $[t_0, t]$ with
$\alpha + \int_{t_0}^t \rho(u)\,du = 1$, and $y$ is continuous on $[t_0, t]$, then
$$f\!\left(\alpha x_0 + \int_{t_0}^t \rho(u) y(u)\,du\right)
  \le \alpha f(x_0) + \int_{t_0}^t \rho(u) f(y(u))\,du.$$ -/
theorem IsAdmissibleObjective.jensen_weighted_intervalIntegral {f : H → ℝ}
    (hf : IsAdmissibleObjective f) {t₀ t α : ℝ} {ρ : ℝ → ℝ} {x₀ : H} {y : ℝ → H}
    (ht : t₀ ≤ t) (hα : 0 ≤ α) (hρ_cont : ContinuousOn ρ (Set.Icc t₀ t))
    (hρ_nonneg : ∀ u ∈ Set.Icc t₀ t, 0 ≤ ρ u) (hsum : α + ∫ u in t₀..t, ρ u = 1)
    (hy_cont : ContinuousOn y (Set.Icc t₀ t)) :
    f (α • x₀ + ∫ u in t₀..t, ρ u • y u) ≤ α * f x₀ + ∫ u in t₀..t, ρ u * f (y u) := by
  set m : H := α • x₀ + ∫ u in t₀..t, ρ u • y u
  set L : StrongDual ℝ H := innerSL ℝ (gradient f m)
  have hint_ry : IntervalIntegrable (fun u ↦ ρ u • y u) volume t₀ t :=
    (hρ_cont.smul hy_cont).intervalIntegrable_of_Icc ht
  have hint_rfy : IntervalIntegrable (fun u ↦ ρ u * f (y u)) volume t₀ t :=
    (hρ_cont.mul (hf.continuous.comp_continuousOn hy_cont)).intervalIntegrable_of_Icc ht
  have hint_r : IntervalIntegrable ρ volume t₀ t := hρ_cont.intervalIntegrable_of_Icc ht
  have hint_L : IntervalIntegrable (fun u ↦ L (ρ u • y u)) volume t₀ t :=
    (L.continuous.comp_continuousOn (hρ_cont.smul hy_cont)).intervalIntegrable_of_Icc ht
  have hint_lhs : IntervalIntegrable (fun u ↦ ρ u * (f m - L m) + L (ρ u • y u)) volume t₀ t :=
    (hint_r.mul_const (f m - L m)).add hint_L
  have hpoint : ∀ u ∈ Set.Icc t₀ t,
      ρ u * (f m - L m) + L (ρ u • y u) ≤ ρ u * f (y u) := by
    intro u hu
    have hsub := hf.subgradient_ineq m (y u)
    have hinner : ⟪gradient f m, y u - m⟫_ℝ = L (y u) - L m := by
      change L (y u - m) = L (y u) - L m
      exact map_sub L (y u) m
    rw [hinner] at hsub
    have hmul := mul_le_mul_of_nonneg_left hsub (hρ_nonneg u hu)
    have hLsmul : L (ρ u • y u) = ρ u * L (y u) := by
      rw [L.map_smul, smul_eq_mul]
    linarith
  have hint_le := intervalIntegral.integral_mono_on ht hint_lhs hint_rfy hpoint
  have hint_eval :
      ∫ u in t₀..t, (ρ u * (f m - L m) + L (ρ u • y u)) =
        (∫ u in t₀..t, ρ u) * (f m - L m) + L (∫ u in t₀..t, ρ u • y u) := by
    have hcomp : ∫ u in t₀..t, L (ρ u • y u) = L (∫ u in t₀..t, ρ u • y u) :=
      L.intervalIntegral_comp_comm hint_ry
    rw [intervalIntegral.integral_add (hint_r.mul_const _) hint_L,
      intervalIntegral.integral_mul_const, hcomp]
  have hsub0 := mul_le_mul_of_nonneg_left (hf.subgradient_ineq m x₀) hα
  have hinner0 : ⟪gradient f m, x₀ - m⟫_ℝ = L x₀ - L m := by
    change L (x₀ - m) = L x₀ - L m
    exact map_sub L x₀ m
  rw [hinner0] at hsub0
  have hLm : α * L x₀ + L (∫ u in t₀..t, ρ u • y u) = L m := by
    dsimp only [m]
    rw [map_add, L.map_smul, smul_eq_mul]
  rw [hint_eval] at hint_le
  have hcomb : α * (f m + (L x₀ - L m)) +
      ((∫ u in t₀..t, ρ u) * (f m - L m) + L (∫ u in t₀..t, ρ u • y u)) = f m := by
    calc α * (f m + (L x₀ - L m)) +
          ((∫ u in t₀..t, ρ u) * (f m - L m) + L (∫ u in t₀..t, ρ u • y u))
        = (α + ∫ u in t₀..t, ρ u) * (f m - L m) +
            (α * L x₀ + L (∫ u in t₀..t, ρ u • y u)) := by ring
      _ = 1 * (f m - L m) + L m := by rw [hsum, hLm]
      _ = f m := by ring
  linarith

end EquivalenceAndAveraging

/-! ### Private analytic helpers for time-rescaled steepest descent and averaging -/

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma isLittleO_inv_of_tendsto_mul_zero {u : ℝ → ℝ} {τ : ℝ → ℝ} {t₀ : ℝ}
    (hτ_pos : ∀ t ≥ t₀, 0 < τ t)
    (hu : Tendsto (fun t ↦ τ t * u t) atTop (𝓝 0)) :
    u =o[atTop] (fun t ↦ (τ t)⁻¹) := by
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [Filter.Ici_mem_atTop t₀] with t ht hinv
    exact False.elim ((inv_pos.mpr (hτ_pos t ht)).ne' hinv)
  · exact hu.congr fun t ↦ by rw [div_inv_eq_mul, mul_comm]

private lemma integral_mul_rpow_deriv_eq (γ : ℝ) {t₀ t : ℝ} {τ τ' : ℝ → ℝ}
    (ht : t₀ ≤ t)
    (hτ_pos : ∀ u ≥ t₀, 0 < τ u)
    (hτ_deriv : ∀ u ≥ t₀, HasDerivWithinAt τ (τ' u) (Set.Ici t₀) u)
    (hτ'_cont : ContinuousOn τ' (Set.Ici t₀)) :
    γ * ∫ u in t₀..t, τ' u * (τ u) ^ (γ - 1) = (τ t) ^ γ - (τ t₀) ^ γ := by
  have hτ_cont : ContinuousOn τ (Set.Ici t₀) := fun u hu ↦ (hτ_deriv u hu).continuousWithinAt
  have hIcc_sub : Set.Icc t₀ t ⊆ Set.Ici t₀ := Set.Icc_subset_Ici_self
  have hF_cont : ContinuousOn (fun u ↦ (τ u) ^ γ) (Set.Icc t₀ t) :=
    (hτ_cont.mono hIcc_sub).rpow_const fun u hu ↦ Or.inl (hτ_pos u hu.1).ne'
  have hF_deriv : ∀ u ∈ Set.Ioo t₀ t,
      HasDerivAt (fun r ↦ (τ r) ^ γ) (γ * (τ' u * (τ u) ^ (γ - 1))) u := by
    intro u hu
    have hτu := (hτ_deriv u hu.1.le).hasDerivAt (Ici_mem_nhds hu.1)
    exact (hτu.rpow_const (p := γ) (Or.inl (hτ_pos u hu.1.le).ne')).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun u ↦ γ * (τ' u * (τ u) ^ (γ - 1))) volume t₀ t :=
    (continuousOn_const.mul ((hτ'_cont.mono hIcc_sub).mul
      ((hτ_cont.mono hIcc_sub).rpow_const
        fun u hu ↦ Or.inl (hτ_pos u hu.1).ne'))).intervalIntegrable_of_Icc ht
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont hF_deriv hint

private lemma inertial_averaging_weights_sum_one (γ : ℝ) {t₀ t : ℝ} {τ τ' : ℝ → ℝ}
    (ht : t₀ ≤ t)
    (hτ_pos : ∀ u ≥ t₀, 0 < τ u)
    (hτ_deriv : ∀ u ≥ t₀, HasDerivWithinAt τ (τ' u) (Set.Ici t₀) u)
    (hτ'_cont : ContinuousOn τ' (Set.Ici t₀)) :
    (τ t₀ / τ t) ^ γ +
      ∫ u in t₀..t, (γ / (τ t) ^ γ) * (τ' u * (τ u) ^ (γ - 1)) = 1 := by
  have hτt_pow_pos : 0 < (τ t) ^ γ := Real.rpow_pos_of_pos (hτ_pos t ht) γ
  have h1 := integral_mul_rpow_deriv_eq γ ht hτ_pos hτ_deriv hτ'_cont
  rw [intervalIntegral.integral_const_mul,
    show γ / (τ t) ^ γ = ((τ t) ^ γ)⁻¹ * γ by ring, mul_assoc, h1,
    Real.div_rpow (hτ_pos t₀ le_rfl).le (hτ_pos t ht).le]
  field_simp [hτt_pow_pos.ne']
  ring

private lemma integral_log_deriv_eq {t₀ T t : ℝ} {τ τ' : ℝ → ℝ}
    (hT : t₀ ≤ T) (hTt : T ≤ t)
    (hτ_pos : ∀ u ≥ t₀, 0 < τ u)
    (hτ_deriv : ∀ u ≥ t₀, HasDerivWithinAt τ (τ' u) (Set.Ici t₀) u)
    (hτ'_cont : ContinuousOn τ' (Set.Ici t₀)) :
    ∫ u in T..t, τ' u / τ u = Real.log (τ t) - Real.log (τ T) := by
  have hτ_cont : ContinuousOn τ (Set.Ici t₀) := fun u hu ↦ (hτ_deriv u hu).continuousWithinAt
  have hIcc_sub : Set.Icc T t ⊆ Set.Ici t₀ := fun u hu ↦ hT.trans hu.1
  have hF_cont : ContinuousOn (fun u ↦ Real.log (τ u)) (Set.Icc T t) :=
    (hτ_cont.mono hIcc_sub).log fun u hu ↦ (hτ_pos u (hIcc_sub hu)).ne'
  have hF_deriv : ∀ u ∈ Set.Ioo T t,
      HasDerivAt (fun r ↦ Real.log (τ r)) (τ' u / τ u) u := by
    intro u hu
    have hu_ge : t₀ ≤ u := hT.trans hu.1.le
    exact ((hτ_deriv u hu_ge).hasDerivAt (Ici_mem_nhds (hT.trans_lt hu.1))).log
      (hτ_pos u hu_ge).ne'
  have hint : IntervalIntegrable (fun u ↦ τ' u / τ u) volume T t :=
    ((hτ'_cont.mono hIcc_sub).div (hτ_cont.mono hIcc_sub)
      fun u hu ↦ (hτ_pos u (hIcc_sub hu)).ne').intervalIntegrable_of_Icc hTt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hTt hF_cont hF_deriv hint

private lemma timeRescaledSteepestDescent_asymptotics {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {t₀ : ℝ} {τ τ' : ℝ → ℝ} {y : ℝ → H}
    (hτ'_pos : ∀ t ≥ t₀, 0 < τ' t)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ_div : Tendsto τ atTop atTop)
    (hy : ∀ t ≥ t₀, HasDerivWithinAt y (-(τ' t • gradient f (y t))) (Set.Ici t₀) t) :
    (fun t ↦ f (y t) - ⨅ z, f z) =o[atTop] (fun t ↦ (τ t)⁻¹) ∧
      ∃ yStar, IsMinOn f Set.univ yStar ∧
        Tendsto (fun t ↦ toWeakSpace ℝ H (y t)) atTop (𝓝 (toWeakSpace ℝ H yStar)) := by
  have hτ_cont : ContinuousOn τ (Set.Ici t₀) := fun t ht ↦ (hτ_deriv t ht).continuousWithinAt
  have hτ_smono : StrictMonoOn τ (Set.Ici t₀) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := τ') (convex_Ici t₀) hτ_cont ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact (hτ_deriv t ht.le).mono interior_subset
    · intro t ht
      rw [interior_Ici] at ht
      exact hτ'_pos t ht.le
  have himg : τ '' Set.Ici t₀ = Set.Ici (τ t₀) :=
    hτ_cont.image_Ici_of_monotoneOn hτ_smono.monotoneOn hτ_div
  let σ : ℝ → ℝ := Function.invFunOn τ (Set.Ici t₀)
  have hσ_mem : ∀ s ∈ Set.Ici (τ t₀), σ s ∈ Set.Ici t₀ := by
    intro s hs
    have hs_img : s ∈ τ '' Set.Ici t₀ := himg.symm ▸ hs
    exact Function.invFunOn_mem hs_img
  have hτσ : ∀ s ∈ Set.Ici (τ t₀), τ (σ s) = s := by
    intro s hs
    have hs_img : s ∈ τ '' Set.Ici t₀ := himg.symm ▸ hs
    exact Function.invFunOn_eq hs_img
  have hστ : ∀ t ∈ Set.Ici t₀, σ (τ t) = t := by
    intro t ht
    exact hτ_smono.injOn.leftInvOn_invFunOn ht
  have hσ_smono : StrictMonoOn σ (Set.Ici (τ t₀)) := by
    intro s₁ hs₁ s₂ hs₂ hlt
    have hτ_lt : τ (σ s₁) < τ (σ s₂) := by rw [hτσ s₁ hs₁, hτσ s₂ hs₂]; exact hlt
    exact (hτ_smono.lt_iff_lt (hσ_mem s₁ hs₁) (hσ_mem s₂ hs₂)).mp hτ_lt
  have hσ_img : σ '' Set.Ici (τ t₀) = Set.Ici t₀ := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hσ_mem s hs
    · intro ht
      exact ⟨τ t, himg ▸ Set.mem_image_of_mem τ ht, hστ t ht⟩
  have hσ_cont : ContinuousOn σ (Set.Ici (τ t₀)) := by
    intro s hs
    rcases eq_or_lt_of_le (hs : τ t₀ ≤ s) with rfl | hs_gt
    · refine hσ_smono.continuousWithinAt_right_of_surjOn self_mem_nhdsWithin fun t ht ↦ ?_
      rw [hστ t₀ le_rfl] at ht
      exact ⟨τ t, himg ▸ Set.mem_image_of_mem τ ht.le, hστ t ht.le⟩
    · have hσs_gt : t₀ < σ s := by
        rw [← hστ t₀ le_rfl]
        exact hσ_smono le_rfl hs hs_gt
      have hcat : ContinuousAt σ s := by
        refine hσ_smono.continuousAt_of_image_mem_nhds (Ici_mem_nhds hs_gt) ?_
        rw [hσ_img]
        exact Ici_mem_nhds hσs_gt
      exact hcat.continuousWithinAt
  have hσ_deriv : ∀ s ≥ τ t₀, HasDerivWithinAt σ ((τ' (σ s))⁻¹) (Set.Ici (τ t₀)) s := by
    intro s hs
    have hσs : t₀ ≤ σ s := hσ_mem s hs
    have hτ'ne : τ' (σ s) ≠ 0 := (hτ'_pos (σ s) hσs).ne'
    let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (τ' (σ s)) hτ'ne)
    have hf_deriv : HasFDerivWithinAt τ (f' : ℝ →L[ℝ] ℝ) (Set.Ici t₀) (σ s) :=
      (hτ_deriv (σ s) hσs).hasFDerivWithinAt
    have hg_tend : Tendsto σ (𝓝[Set.Ici (τ t₀)] s) (𝓝[Set.Ici t₀] (σ s)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hσ_cont s hs, eventually_of_mem self_mem_nhdsWithin fun x hx ↦ hσ_mem x hx⟩
    have hfg : ∀ᶠ x in 𝓝[Set.Ici (τ t₀)] s, τ (σ x) = x :=
      eventually_of_mem self_mem_nhdsWithin fun x hx ↦ hτσ x hx
    have hfderiv_symm := hf_deriv.of_local_left_inverse hg_tend hs hfg
    simpa [f', ContinuousLinearEquiv.unitsEquivAut] using hfderiv_symm.hasDerivWithinAt
  let z : ℝ → H := y ∘ σ
  have hz : IsSteepestDescent f (τ t₀) z := isSteepestDescent_iff.mpr fun s hs ↦ by
    have hσs : t₀ ≤ σ s := hσ_mem s hs
    have hcomp := (hy (σ s) hσs).scomp s (hσ_deriv s hs) fun x hx ↦ hσ_mem x hx
    refine hcomp.congr_deriv ?_
    rw [smul_neg, smul_smul, inv_mul_cancel₀ (hτ'_pos (σ s) hσs).ne', one_smul]
    rfl
  obtain ⟨-, -, -, hval, yStar, hyStar, hweak⟩ := steepestDescent_asymptotics hf hz
  refine ⟨?_, yStar, hyStar, ?_⟩
  · have hcomp := hval.comp_tendsto hτ_div
    refine hcomp.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [Filter.Ici_mem_atTop t₀] with t ht
    simp only [Function.comp_def, z, hστ t ht]
  · refine (hweak.comp hτ_div).congr' ?_
    filter_upwards [Filter.Ici_mem_atTop t₀] with t ht
    simp only [Function.comp_def, z, hστ t ht]

private lemma inertialTimeScaled_weak_converges {H' : Type*}
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {γ t₀ : ℝ} {τ τ' : ℝ → ℝ} {x x' : ℝ → H'} {yStar : H'}
    (hγ : 0 < γ)
    (hτ_pos : ∀ t ≥ t₀, 0 < τ t)
    (hτ'_pos : ∀ t ≥ t₀, 0 < τ' t)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_cont : ContinuousOn τ' (Set.Ici t₀))
    (hτ_div : Tendsto τ atTop atTop)
    (hx_deriv : ∀ t ≥ t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t)
    (hx'_cont : ContinuousOn x' (Set.Ici t₀))
    (hy_weak : Tendsto (fun t ↦ toWeakSpace ℝ H' (inertialAuxTraj γ τ τ' x x' t))
      atTop (𝓝 (toWeakSpace ℝ H' yStar))) :
    Tendsto (fun t ↦ toWeakSpace ℝ H' (x t)) atTop (𝓝 (toWeakSpace ℝ H' yStar)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro ℓ
  rw [← tendsto_sub_nhds_zero_iff]
  have hτ_cont : ContinuousOn τ (Set.Ici t₀) := fun t ht ↦ (hτ_deriv t ht).continuousWithinAt
  have hx_cont : ContinuousOn x (Set.Ici t₀) := fun t ht ↦ (hx_deriv t ht).continuousWithinAt
  have hy_cont : ContinuousOn (inertialAuxTraj γ τ τ' x x') (Set.Ici t₀) :=
    hx_cont.add ((continuousOn_const.mul
      (hτ_cont.div hτ'_cont fun u hu ↦ (hτ'_pos u hu).ne')).smul hx'_cont)
  have ha_cont : ContinuousOn (fun u ↦ ℓ (inertialAuxTraj γ τ τ' x x' u) - ℓ yStar)
      (Set.Ici t₀) :=
    (ℓ.continuous.comp_continuousOn hy_cont).sub continuousOn_const
  have ha_zero : Tendsto (fun u ↦ ℓ (inertialAuxTraj γ τ τ' x x' u) - ℓ yStar) atTop (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.mpr
      ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hy_weak) ℓ)
  have hterm1 : Tendsto (fun t ↦ ((τ t₀ / τ t) ^ γ) * (ℓ (x t₀) - ℓ yStar)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun t ↦ (τ t) ^ (-γ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hγ).comp hτ_div
    have hmul := (hpow.const_mul ((τ t₀) ^ γ * (ℓ (x t₀) - ℓ yStar)))
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop t₀] with t ht
    rw [Real.div_rpow (hτ_pos t₀ le_rfl).le (hτ_pos t ht).le, div_eq_mul_inv,
      ← Real.rpow_neg (hτ_pos t ht).le]
    ring
  have hterm2 : Tendsto (fun t ↦ (γ / (τ t) ^ γ) *
      ∫ u in t₀..t, τ' u * (τ u) ^ (γ - 1) * (ℓ (inertialAuxTraj γ τ τ' x x' u) - ℓ yStar))
      atTop (𝓝 0) :=
    tendsto_continuous_weighted_average_zero hγ hτ_pos (fun t ht ↦ (hτ'_pos t ht).le)
      hτ_deriv hτ'_cont hτ_div ha_cont ha_zero
  have hsum := hterm1.add hterm2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop t₀] with t ht
  have havg := inertial_averaging_formula hγ ht hτ_pos hτ'_pos hτ_deriv hτ'_cont hx_deriv hx'_cont
  have hIcc_sub : Set.Icc t₀ t ⊆ Set.Ici t₀ := Set.Icc_subset_Ici_self
  have hw_cont : ContinuousOn
      (fun u ↦ (τ' u * (τ u) ^ (γ - 1)) • inertialAuxTraj γ τ τ' x x' u) (Set.Icc t₀ t) :=
    ((hτ'_cont.mono hIcc_sub).mul
      ((hτ_cont.mono hIcc_sub).rpow_const fun u hu ↦ Or.inl (hτ_pos u hu.1).ne')).smul
      (hy_cont.mono hIcc_sub)
  have hw_int : IntervalIntegrable
      (fun u ↦ (τ' u * (τ u) ^ (γ - 1)) • inertialAuxTraj γ τ τ' x x' u) volume t₀ t :=
    hw_cont.intervalIntegrable_of_Icc ht
  have hw_real_cont : ContinuousOn (fun u ↦ τ' u * (τ u) ^ (γ - 1)) (Set.Icc t₀ t) :=
    (hτ'_cont.mono hIcc_sub).mul
      ((hτ_cont.mono hIcc_sub).rpow_const fun u hu ↦ Or.inl (hτ_pos u hu.1).ne')
  have hw_real_int : IntervalIntegrable (fun u ↦ τ' u * (τ u) ^ (γ - 1)) volume t₀ t :=
    hw_real_cont.intervalIntegrable_of_Icc ht
  have hw_ell_int : IntervalIntegrable
      (fun u ↦ τ' u * (τ u) ^ (γ - 1) * ℓ (inertialAuxTraj γ τ τ' x x' u)) volume t₀ t :=
    (hw_real_cont.mul (ℓ.continuous.comp_continuousOn
      (hy_cont.mono hIcc_sub))).intervalIntegrable_of_Icc ht
  have hℓx : ℓ (x t) = ((τ t₀ / τ t) ^ γ) * ℓ (x t₀) + (γ / (τ t) ^ γ) *
      ∫ u in t₀..t, τ' u * (τ u) ^ (γ - 1) * ℓ (inertialAuxTraj γ τ τ' x x' u) := by
    have h1 := congrArg ℓ havg
    have hcomp := ℓ.intervalIntegral_comp_comm hw_int
    rw [map_add, ℓ.map_smul, ℓ.map_smul, smul_eq_mul, smul_eq_mul, ← hcomp] at h1
    refine h1.trans ?_
    congr 2
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [ℓ.map_smul, smul_eq_mul]
  have hw_sum := inertial_averaging_weights_sum_one γ ht hτ_pos hτ_deriv hτ'_cont
  have hℓstar : ℓ yStar = ((τ t₀ / τ t) ^ γ) * ℓ yStar + (γ / (τ t) ^ γ) *
      ∫ u in t₀..t, τ' u * (τ u) ^ (γ - 1) * ℓ yStar := by
    have hmul := congrArg (fun c : ℝ ↦ c * ℓ yStar) hw_sum
    rw [one_mul, add_mul, intervalIntegral.integral_const_mul,
      mul_assoc (γ / (τ t) ^ γ), ← intervalIntegral.integral_mul_const] at hmul
    exact hmul.symm
  have hdiff : ∫ u in t₀..t, τ' u * (τ u) ^ (γ - 1) *
      (ℓ (inertialAuxTraj γ τ τ' x x' u) - ℓ yStar) =
      (∫ u in t₀..t, τ' u * (τ u) ^ (γ - 1) * ℓ (inertialAuxTraj γ τ τ' x x' u)) -
      (∫ u in t₀..t, τ' u * (τ u) ^ (γ - 1) * ℓ yStar) := by
    rw [← intervalIntegral.integral_sub hw_ell_int (hw_real_int.mul_const (ℓ yStar))]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    ring
  have hcomb : ℓ (x t) - ℓ yStar =
      (τ t₀ / τ t) ^ γ * (ℓ (x t₀) - ℓ yStar) + (γ / (τ t) ^ γ) *
        ∫ u in t₀..t, τ' u * (τ u) ^ (γ - 1) * (ℓ (inertialAuxTraj γ τ τ' x x' u) - ℓ yStar) := by
    rw [hdiff]
    nth_rw 1 [hℓx, hℓstar]
    ring
  exact hcomb.symm

private lemma antitoneOn_log_div_Ici_exp :
    AntitoneOn (fun u : ℝ ↦ Real.log u / u) (Set.Ici (Real.exp 1)) := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hcont : ContinuousOn (fun u : ℝ ↦ Real.log u / u) (Set.Ici (Real.exp 1)) := by
    refine ContinuousOn.div ?_ continuousOn_id fun u hu ↦ (hexp_pos.trans_le hu).ne'
    exact ContinuousOn.log continuousOn_id fun u hu ↦ (hexp_pos.trans_le hu).ne'
  have hderiv : ∀ u ∈ interior (Set.Ici (Real.exp 1)),
      HasDerivWithinAt (fun r : ℝ ↦ Real.log r / r) ((1 - Real.log u) / u ^ 2)
        (interior (Set.Ici (Real.exp 1))) u := by
    intro u hu
    rw [interior_Ici] at hu
    have hu_pos : 0 < u := hexp_pos.trans hu
    have hlog := Real.hasDerivAt_log hu_pos.ne'
    have hd := hlog.fun_div (hasDerivAt_id u) hu_pos.ne'
    dsimp only [id_eq] at hd
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    rw [inv_mul_cancel₀ hu_pos.ne', mul_one]
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (Real.exp 1)) hcont hderiv ?_
  intro u hu
  rw [interior_Ici] at hu
  have hu_pos : 0 < u := hexp_pos.trans hu
  have hlog_ge : 1 ≤ Real.log u := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log hexp_pos hu.le
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlog_ge) (sq_nonneg u)

private lemma isBigO_log_div_of_lower_bound {t₀ θ : ℝ} {τ : ℝ → ℝ}
    (hθ : 0 < θ) (hτ_lower : ∃ C₁ > 0, ∀ᶠ t in atTop, C₁ * (t - t₀) ^ θ ≤ τ t) :
    Tendsto τ atTop atTop ∧
      (fun t ↦ Real.log (τ t) / τ t) =O[atTop] (fun t ↦ Real.log t / t ^ θ) := by
  obtain ⟨C₁, hC₁, hτ_ev⟩ := hτ_lower
  have ht_sub_div : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
  have hpow_div : Tendsto (fun t : ℝ ↦ C₁ * (t - t₀) ^ θ) atTop atTop :=
    ((tendsto_rpow_atTop hθ).comp ht_sub_div).const_mul_atTop hC₁
  have hτ_div : Tendsto τ atTop atTop := tendsto_atTop_mono' atTop hτ_ev hpow_div
  refine ⟨hτ_div, ?_⟩
  let c : ℝ := C₁ * (1 / 2 : ℝ) ^ θ
  have hc : 0 < c := mul_pos hC₁ (Real.rpow_pos_of_pos (by norm_num) θ)
  let K : ℝ := (max (Real.log c) 0 + θ) / c
  have hK : 0 ≤ K := div_nonneg (add_nonneg (le_max_right _ _) hθ.le) hc.le
  have hc_pow_div : Tendsto (fun t : ℝ ↦ c * t ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).const_mul_atTop hc
  have h_exp : ∀ᶠ t in atTop, Real.exp 1 ≤ c * t ^ θ :=
    hc_pow_div.eventually_ge_atTop (Real.exp 1)
  have h_t_exp : ∀ᶠ t in atTop, Real.exp 1 ≤ t := eventually_ge_atTop (Real.exp 1)
  have h_t_half : ∀ᶠ t in atTop, 2 * |t₀| ≤ t := eventually_ge_atTop (2 * |t₀|)
  rw [isBigO_iff]
  refine ⟨K, ?_⟩
  filter_upwards [hτ_ev, h_exp, h_t_exp, h_t_half] with t hτt hc_exp ht_exp ht_half
  have ht_pos : 0 < t := (Real.exp_pos 1).trans_le ht_exp
  have hsub_ge : t / 2 ≤ t - t₀ := by
    have hle : t₀ ≤ |t₀| := le_abs_self t₀
    linarith
  have hpow_half : (1 / 2 : ℝ) ^ θ * t ^ θ ≤ (t - t₀) ^ θ := by
    rw [← Real.mul_rpow (by norm_num) ht_pos.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hθ.le
  have hc_le_τ : c * t ^ θ ≤ τ t := by
    calc c * t ^ θ = C₁ * ((1 / 2 : ℝ) ^ θ * t ^ θ) := by dsimp [c]; ring
      _ ≤ C₁ * (t - t₀) ^ θ := mul_le_mul_of_nonneg_left hpow_half hC₁.le
      _ ≤ τ t := hτt
  have hτ_exp : Real.exp 1 ≤ τ t := hc_exp.trans hc_le_τ
  have hτ_gt_one : 1 ≤ τ t := (le_of_lt (Real.one_lt_exp_iff.mpr zero_lt_one)).trans hτ_exp
  have ht_gt_one : 1 ≤ t := (le_of_lt (Real.one_lt_exp_iff.mpr zero_lt_one)).trans ht_exp
  have hτ_pos : 0 < τ t := zero_lt_one.trans_le hτ_gt_one
  have hlogτ_nn : 0 ≤ Real.log (τ t) := Real.log_nonneg hτ_gt_one
  have hlogt_ge : 1 ≤ Real.log t := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) ht_exp
  have hlogt_nn : 0 ≤ Real.log t := zero_le_one.trans hlogt_ge
  have hanti := antitoneOn_log_div_Ici_exp hc_exp hτ_exp hc_le_τ
  have hlog_prod : Real.log (c * t ^ θ) = Real.log c + θ * Real.log t := by
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos ht_pos θ).ne', Real.log_rpow ht_pos]
  have hnum_le : Real.log c + θ * Real.log t ≤ (max (Real.log c) 0 + θ) * Real.log t := by
    have h1 : Real.log c ≤ max (Real.log c) 0 * Real.log t := by
      calc Real.log c ≤ max (Real.log c) 0 := le_max_left _ _
        _ = max (Real.log c) 0 * 1 := (mul_one _).symm
        _ ≤ max (Real.log c) 0 * Real.log t :=
            mul_le_mul_of_nonneg_left hlogt_ge (le_max_right _ _)
    linarith
  have hdiv_le : Real.log (c * t ^ θ) / (c * t ^ θ) ≤ K * (Real.log t / t ^ θ) := by
    rw [hlog_prod]
    calc (Real.log c + θ * Real.log t) / (c * t ^ θ)
        ≤ ((max (Real.log c) 0 + θ) * Real.log t) / (c * t ^ θ) :=
          div_le_div_of_nonneg_right hnum_le (mul_pos hc (Real.rpow_pos_of_pos ht_pos θ)).le
      _ = K * (Real.log t / t ^ θ) := by dsimp [K]; ring
  have hnorm_lhs : ‖Real.log (τ t) / τ t‖ = Real.log (τ t) / τ t :=
    Real.norm_of_nonneg (div_nonneg hlogτ_nn hτ_pos.le)
  have hnorm_rhs : ‖Real.log t / t ^ θ‖ = Real.log t / t ^ θ :=
    Real.norm_of_nonneg (div_nonneg hlogt_nn (Real.rpow_pos_of_pos ht_pos θ).le)
  rw [hnorm_lhs, hnorm_rhs]
  exact hanti.trans hdiv_le

private lemma jensen_sub_iInf_le {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {γ t₀ t : ℝ} {τ τ' : ℝ → ℝ} {x x' : ℝ → H}
    (hγ : 0 < γ) (ht : t₀ ≤ t)
    (hτ_pos : ∀ u ≥ t₀, 0 < τ u) (hτ'_pos : ∀ u ≥ t₀, 0 < τ' u)
    (hτ_deriv : ∀ u ≥ t₀, HasDerivWithinAt τ (τ' u) (Set.Ici t₀) u)
    (hτ'_cont : ContinuousOn τ' (Set.Ici t₀))
    (hx_deriv : ∀ u ≥ t₀, HasDerivWithinAt x (x' u) (Set.Ici t₀) u)
    (hx'_cont : ContinuousOn x' (Set.Ici t₀))
    (hy_cont : ContinuousOn (inertialAuxTraj γ τ τ' x x') (Set.Ici t₀)) :
    f (x t) - ⨅ z, f z ≤
      (τ t₀ / τ t) ^ γ * (f (x t₀) - ⨅ z, f z) +
        ∫ u in t₀..t, ((γ / (τ t) ^ γ) * (τ' u * (τ u) ^ (γ - 1))) *
          (f (inertialAuxTraj γ τ τ' x x' u) - ⨅ z, f z) := by
  let y : ℝ → H := inertialAuxTraj γ τ τ' x x'
  let α : ℝ := (τ t₀ / τ t) ^ γ
  let ρ : ℝ → ℝ := fun u ↦ (γ / (τ t) ^ γ) * (τ' u * (τ u) ^ (γ - 1))
  have hτ_cont : ContinuousOn τ (Set.Ici t₀) := fun u hu ↦ (hτ_deriv u hu).continuousWithinAt
  have hIcc_sub : Set.Icc t₀ t ⊆ Set.Ici t₀ := Set.Icc_subset_Ici_self
  have hα_nn : 0 ≤ α := Real.rpow_nonneg (div_pos (hτ_pos t₀ le_rfl) (hτ_pos t ht)).le γ
  have hρ_cont : ContinuousOn ρ (Set.Icc t₀ t) :=
    continuousOn_const.mul ((hτ'_cont.mono hIcc_sub).mul
      ((hτ_cont.mono hIcc_sub).rpow_const fun u hu ↦ Or.inl (hτ_pos u hu.1).ne'))
  have hρ_nn : ∀ u ∈ Set.Icc t₀ t, 0 ≤ ρ u := fun u hu ↦
    mul_nonneg (div_pos hγ (Real.rpow_pos_of_pos (hτ_pos t ht) γ)).le
      (mul_nonneg (hτ'_pos u hu.1).le (Real.rpow_nonneg (hτ_pos u hu.1).le _))
  have hsum_one : α + ∫ u in t₀..t, ρ u = 1 :=
    inertial_averaging_weights_sum_one γ ht hτ_pos hτ_deriv hτ'_cont
  have havg := inertial_averaging_formula hγ ht hτ_pos hτ'_pos hτ_deriv hτ'_cont
    hx_deriv hx'_cont
  have havg' : x t = α • x t₀ + ∫ u in t₀..t, ρ u • y u := by
    rw [havg]
    congr 1
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [smul_smul]
  have hjensen := hf.jensen_weighted_intervalIntegral ht hα_nn hρ_cont hρ_nn hsum_one
    (x₀ := x t₀) (hy_cont.mono hIcc_sub)
  rw [← havg'] at hjensen
  have hint_ρ_fy : IntervalIntegrable (fun u ↦ ρ u * f (y u)) volume t₀ t :=
    (hρ_cont.mul
      (hf.continuous.comp_continuousOn (hy_cont.mono hIcc_sub))).intervalIntegrable_of_Icc ht
  have hint_ρ : IntervalIntegrable ρ volume t₀ t := hρ_cont.intervalIntegrable_of_Icc ht
  have hinf_eq : (⨅ z, f z) = α * (⨅ z, f z) + ∫ u in t₀..t, ρ u * (⨅ z, f z) := by
    have hmul := congrArg (fun c : ℝ ↦ c * ⨅ z, f z) hsum_one
    rw [one_mul, add_mul, ← intervalIntegral.integral_mul_const] at hmul
    exact hmul.symm
  have hsub_int : ∫ u in t₀..t, ρ u * (f (y u) - ⨅ z, f z) =
      (∫ u in t₀..t, ρ u * f (y u)) - ∫ u in t₀..t, ρ u * (⨅ z, f z) := by
    rw [← intervalIntegral.integral_sub hint_ρ_fy (hint_ρ.mul_const _)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    ring
  linarith

end Helpers

/-! ### Main convergence theorems for Section 3.1 and Section 3.5 -/

section MainTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Main convergence theorem for the time-scaled damped inertial gradient system with $\gamma > 1$:
for an admissible objective $f$, if $\tau : [t_0, +\infty) \to (0, +\infty)$ is twice
differentiable with $\dot{\tau} > 0$ and $\tau(t) \to +\infty$, and $x$ solves
`IsInertialTimeScaled f γ τ τ' τ'' t₀ x x' x''`, then
$$f(x(t)) - \inf_H f = o\!\left(\frac{1}{\tau(t)}\right)$$
and $x(t)$ converges weakly as $t \to +\infty$ to a global minimizer
$x^* \in \mathrm{argmin}_H f$. -/
theorem inertialTimeScaled_convergence {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {γ t₀ : ℝ} {τ τ' τ'' : ℝ → ℝ} {x x' x'' : ℝ → H}
    (hγ : 1 < γ)
    (hτ_pos : ∀ t ≥ t₀, 0 < τ t)
    (hτ'_pos : ∀ t ≥ t₀, 0 < τ' t)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ' (τ'' t) (Set.Ici t₀) t)
    (hτ_div : Tendsto τ atTop atTop)
    (hx : IsInertialTimeScaled f γ τ τ' τ'' t₀ x x' x'') :
    (fun t ↦ f (x t) - ⨅ z, f z) =o[atTop] (fun t ↦ (τ t)⁻¹) ∧
      ∃ xStar : H, IsMinOn f Set.univ xStar ∧
        Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ_sub_pos : 0 < γ - 1 := sub_pos.mpr hγ
  have hτ_cont : ContinuousOn τ (Set.Ici t₀) := fun t ht ↦ (hτ_deriv t ht).continuousWithinAt
  have hτ'_cont : ContinuousOn τ' (Set.Ici t₀) := fun t ht ↦ (hτ'_deriv t ht).continuousWithinAt
  let y : ℝ → H := inertialAuxTraj γ τ τ' x x'
  have hy_deriv : ∀ t ≥ t₀, HasDerivWithinAt y (-(τ' t • gradient f (y t))) (Set.Ici t₀) t :=
    inertialAuxTraj_hasDerivWithinAt hγ_pos hτ_pos hτ'_pos hτ_deriv hτ'_deriv hx
  have hy_cont : ContinuousOn y (Set.Ici t₀) := fun t ht ↦ (hy_deriv t ht).continuousWithinAt
  obtain ⟨hy_rate, yStar, hyStar, hy_weak⟩ :=
    timeRescaledSteepestDescent_asymptotics hf hτ'_pos hτ_deriv hτ_div hy_deriv
  let ε : ℝ → ℝ := fun u ↦ τ u * (f (y u) - ⨅ z, f z)
  have hε_cont : ContinuousOn ε (Set.Ici t₀) :=
    hτ_cont.mul ((hf.continuous.comp_continuousOn hy_cont).sub continuousOn_const)
  have hε_zero : Tendsto ε atTop (𝓝 0) := by
    have hdiv := hy_rate.tendsto_div_nhds_zero
    exact hdiv.congr fun u ↦ by dsimp only [ε]; rw [div_inv_eq_mul, mul_comm]
  have hterm1 :
      Tendsto (fun t ↦ (τ t₀) ^ γ * (f (x t₀) - ⨅ z, f z) * (τ t) ^ (1 - γ)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun t ↦ (τ t) ^ (1 - γ)) atTop (𝓝 0) := by
      have hneg : 1 - γ = -(γ - 1) := by ring
      rw [hneg]
      exact (tendsto_rpow_neg_atTop hγ_sub_pos).comp hτ_div
    simpa only [mul_zero] using hpow.const_mul ((τ t₀) ^ γ * (f (x t₀) - ⨅ z, f z))
  have hterm2 : Tendsto (fun t ↦ (γ / (γ - 1)) *
      (((γ - 1) / (τ t) ^ (γ - 1)) * ∫ u in t₀..t, τ' u * (τ u) ^ ((γ - 1) - 1) * ε u))
      atTop (𝓝 0) := by
    have havg := tendsto_continuous_weighted_average_zero hγ_sub_pos hτ_pos
      (fun t ht ↦ (hτ'_pos t ht).le) hτ_deriv hτ'_cont hτ_div hε_cont hε_zero
    simpa only [mul_zero] using havg.const_mul (γ / (γ - 1))
  have hrhs_zero : Tendsto (fun t ↦
      (τ t₀) ^ γ * (f (x t₀) - ⨅ z, f z) * (τ t) ^ (1 - γ) +
        (γ / (γ - 1)) * (((γ - 1) / (τ t) ^ (γ - 1)) *
          ∫ u in t₀..t, τ' u * (τ u) ^ ((γ - 1) - 1) * ε u)) atTop (𝓝 0) := by
    simpa only [add_zero] using hterm1.add hterm2
  have hbound : ∀ t ≥ t₀,
      0 ≤ τ t * (f (x t) - ⨅ z, f z) ∧
        τ t * (f (x t) - ⨅ z, f z) ≤
          (τ t₀) ^ γ * (f (x t₀) - ⨅ z, f z) * (τ t) ^ (1 - γ) +
            (γ / (γ - 1)) * (((γ - 1) / (τ t) ^ (γ - 1)) *
              ∫ u in t₀..t, τ' u * (τ u) ^ ((γ - 1) - 1) * ε u) := by
    intro t ht
    refine ⟨mul_nonneg (hτ_pos t ht).le (hf.apply_sub_iInf_nonneg (x t)), ?_⟩
    have hjensen_sub := jensen_sub_iInf_le hf hγ_pos ht hτ_pos hτ'_pos hτ_deriv hτ'_cont
      hx.1 hx.continuousOn_vel hy_cont
    have hmul_τ := mul_le_mul_of_nonneg_left hjensen_sub (hτ_pos t ht).le
    have hτt_pos : 0 < τ t := hτ_pos t ht
    have hpart1 : τ t * ((τ t₀ / τ t) ^ γ * (f (x t₀) - ⨅ z, f z)) =
        (τ t₀) ^ γ * (f (x t₀) - ⨅ z, f z) * (τ t) ^ (1 - γ) := by
      rw [Real.div_rpow (hτ_pos t₀ le_rfl).le hτt_pos.le, Real.rpow_sub hτt_pos, Real.rpow_one]
      ring
    have hpart2 :
        τ t * ∫ u in t₀..t, ((γ / (τ t) ^ γ) * (τ' u * (τ u) ^ (γ - 1))) *
            (f (y u) - ⨅ z, f z) =
          (γ / (γ - 1)) * (((γ - 1) / (τ t) ^ (γ - 1)) *
            ∫ u in t₀..t, τ' u * (τ u) ^ ((γ - 1) - 1) * ε u) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le ht] at hu
      have hu_ge : t₀ ≤ u := hu.1
      have hτu_pos : 0 < τ u := hτ_pos u hu_ge
      have hpow_t : τ t / (τ t) ^ γ = ((τ t) ^ (γ - 1))⁻¹ := by
        rw [Real.rpow_sub_one hτt_pos.ne']
        field_simp [hτt_pos.ne', (Real.rpow_pos_of_pos hτt_pos γ).ne']
      have hpow_u : (τ u) ^ (γ - 1) * (τ u)⁻¹ = (τ u) ^ ((γ - 1) - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hτu_pos]
        congr 1
      calc τ t * ((γ / (τ t) ^ γ) * (τ' u * (τ u) ^ (γ - 1)) * (f (y u) - ⨅ z, f z))
          = (τ t / (τ t) ^ γ) * γ * τ' u * ((τ u) ^ (γ - 1) * (τ u)⁻¹) * ε u := by
            dsimp only [y, ε]
            field_simp [hτu_pos.ne']
        _ = ((τ t) ^ (γ - 1))⁻¹ * γ * τ' u * (τ u) ^ ((γ - 1) - 1) * ε u := by
            rw [hpow_t, hpow_u]
        _ = (γ / (γ - 1)) *
              (((γ - 1) / (τ t) ^ (γ - 1)) * (τ' u * (τ u) ^ ((γ - 1) - 1) * ε u)) := by
            field_simp [hγ_sub_pos.ne']
    rw [mul_add, hpart1, hpart2] at hmul_τ
    exact hmul_τ
  have hmul_zero : Tendsto (fun t ↦ τ t * (f (x t) - ⨅ z, f z)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_zero
      (eventually_of_mem (Filter.Ici_mem_atTop t₀) fun t ht ↦ (hbound t ht).1)
      (eventually_of_mem (Filter.Ici_mem_atTop t₀) fun t ht ↦ (hbound t ht).2)
  refine ⟨isLittleO_inv_of_tendsto_mul_zero hτ_pos hmul_zero, yStar, hyStar, ?_⟩
  exact inertialTimeScaled_weak_converges hγ_pos hτ_pos hτ'_pos hτ_deriv hτ'_cont hτ_div
    hx.1 hx.continuousOn_vel hy_weak

/-- Limiting case $\gamma = 1$ of the time-scaled damped inertial gradient system: for an admissible
objective $f$, if $\tau : [t_0, +\infty) \to (0, +\infty)$ is twice differentiable with
$\dot{\tau} > 0$ and $\tau(t) \to +\infty$, and $x$ solves
`IsInertialTimeScaled f 1 τ τ' τ'' t₀ x x' x''`, then
$$f(x(t)) - \inf_H f = o\!\left(\frac{\ln(\tau(t))}{\tau(t)}\right)$$
and $x(t)$ converges weakly as $t \to +\infty$ to a global minimizer
$x^* \in \mathrm{argmin}_H f$. -/
theorem inertialTimeScaled_gamma_one_convergence {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {t₀ : ℝ} {τ τ' τ'' : ℝ → ℝ} {x x' x'' : ℝ → H}
    (hτ_pos : ∀ t ≥ t₀, 0 < τ t)
    (hτ'_pos : ∀ t ≥ t₀, 0 < τ' t)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ' (τ'' t) (Set.Ici t₀) t)
    (hτ_div : Tendsto τ atTop atTop)
    (hx : IsInertialTimeScaled f 1 τ τ' τ'' t₀ x x' x'') :
    (fun t ↦ f (x t) - ⨅ z, f z) =o[atTop] (fun t ↦ Real.log (τ t) / τ t) ∧
      ∃ xStar : H, IsMinOn f Set.univ xStar ∧
        Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hτ_cont : ContinuousOn τ (Set.Ici t₀) := fun t ht ↦ (hτ_deriv t ht).continuousWithinAt
  have hτ'_cont : ContinuousOn τ' (Set.Ici t₀) := fun t ht ↦ (hτ'_deriv t ht).continuousWithinAt
  let y : ℝ → H := inertialAuxTraj 1 τ τ' x x'
  have hy_deriv : ∀ t ≥ t₀, HasDerivWithinAt y (-(τ' t • gradient f (y t))) (Set.Ici t₀) t :=
    inertialAuxTraj_hasDerivWithinAt one_pos hτ_pos hτ'_pos hτ_deriv hτ'_deriv hx
  have hy_cont : ContinuousOn y (Set.Ici t₀) := fun t ht ↦ (hy_deriv t ht).continuousWithinAt
  obtain ⟨hy_rate, yStar, hyStar, hy_weak⟩ :=
    timeRescaledSteepestDescent_asymptotics hf hτ'_pos hτ_deriv hτ_div hy_deriv
  let ε : ℝ → ℝ := fun u ↦ τ u * (f (y u) - ⨅ z, f z)
  have hε_cont : ContinuousOn ε (Set.Ici t₀) :=
    hτ_cont.mul ((hf.continuous.comp_continuousOn hy_cont).sub continuousOn_const)
  have hε_zero : Tendsto ε atTop (𝓝 0) := by
    have hdiv := hy_rate.tendsto_div_nhds_zero
    exact hdiv.congr fun u ↦ by dsimp only [ε]; rw [div_inv_eq_mul, mul_comm]
  have hlog_div : Tendsto (fun t ↦ Real.log (τ t)) atTop atTop :=
    Real.tendsto_log_atTop.comp hτ_div
  have hratio_zero : Tendsto (fun t ↦ (τ t / Real.log (τ t)) * (f (x t) - ⨅ z, f z))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hε_zero) (η / 2) (half_pos hη)
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hτ_div.eventually_ge_atTop (1 : ℝ))
    let T : ℝ := max t₀ (max T₀ T₁)
    have ht₀T : t₀ ≤ T := le_max_left _ _
    have hT₀T : T₀ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
    have hT₁T : T₁ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
    have hτT_ge1 : 1 ≤ τ T := hT₁ T hT₁T
    have hlogT_nn : 0 ≤ Real.log (τ T) := Real.log_nonneg hτT_ge1
    let Chead : ℝ := τ t₀ * (f (x t₀) - ⨅ z, f z) + ∫ u in t₀..T, (τ' u / τ u) * ε u
    have hChead_zero : Tendsto (fun t ↦ Chead / Real.log (τ t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_div
    obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp hChead_zero) (η / 2) (half_pos hη)
    obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp (hτ_div.eventually_gt_atTop (1 : ℝ))
    refine ⟨max T (max T₂ T₃), fun t ht ↦ ?_⟩
    have hTt : T ≤ t := le_trans (le_max_left _ _) ht
    have hT₂t : T₂ ≤ t := le_trans ((le_max_left _ _).trans (le_max_right _ _)) ht
    have hT₃t : T₃ ≤ t := le_trans ((le_max_right _ _).trans (le_max_right _ _)) ht
    have ht₀t : t₀ ≤ t := ht₀T.trans hTt
    have hτt_gt1 : 1 < τ t := hT₃ t hT₃t
    have hτt_pos : 0 < τ t := zero_lt_one.trans hτt_gt1
    have hlogt_pos : 0 < Real.log (τ t) := Real.log_pos hτt_gt1
    let α : ℝ := τ t₀ / τ t
    let ρ : ℝ → ℝ := fun u ↦ τ' u / τ t
    have hjensen_sub : f (x t) - ⨅ z, f z ≤
        α * (f (x t₀) - ⨅ z, f z) + ∫ u in t₀..t, ρ u * (f (y u) - ⨅ z, f z) := by
      have h1 := jensen_sub_iInf_le hf one_pos ht₀t hτ_pos hτ'_pos hτ_deriv hτ'_cont
        hx.1 hx.continuousOn_vel hy_cont
      simpa only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one, one_div, inv_mul_eq_div]
        using h1
    have hint_logε_cont : ContinuousOn (fun u ↦ (τ' u / τ u) * ε u) (Set.Ici t₀) :=
      ((hτ'_cont.div hτ_cont fun u hu ↦ (hτ_pos u hu).ne').mul hε_cont)
    have hsub_T : Set.Icc T t ⊆ Set.Ici t₀ := fun u hu ↦ ht₀T.trans hu.1
    have hint_split : ∫ u in t₀..t, (τ' u / τ u) * ε u =
        (∫ u in t₀..T, (τ' u / τ u) * ε u) + ∫ u in T..t, (τ' u / τ u) * ε u :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hint_logε_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht₀T)
        ((hint_logε_cont.mono hsub_T).intervalIntegrable_of_Icc hTt)).symm
    have htail_le : ∫ u in T..t, (τ' u / τ u) * ε u ≤ (η / 2) * Real.log (τ t) := by
      have hρ_int : ContinuousOn (fun u ↦ (τ' u / τ u) * (η / 2)) (Set.Icc T t) :=
        ((hτ'_cont.mono hsub_T).div (hτ_cont.mono hsub_T)
          fun u hu ↦ (hτ_pos u (hsub_T hu)).ne').mul continuousOn_const
      have h1 : ∫ u in T..t, (τ' u / τ u) * ε u ≤ ∫ u in T..t, (τ' u / τ u) * (η / 2) := by
        refine intervalIntegral.integral_mono_on hTt
          ((hint_logε_cont.mono hsub_T).intervalIntegrable_of_Icc hTt)
          (hρ_int.intervalIntegrable_of_Icc hTt) fun u hu ↦ ?_
        have hεu_le : ε u ≤ η / 2 := by
          have hd := hT₀ u (hT₀T.trans hu.1)
          rw [Real.dist_eq, sub_zero] at hd
          exact (le_abs_self (ε u)).trans hd.le
        exact mul_le_mul_of_nonneg_left hεu_le
          (div_nonneg (hτ'_pos u (hsub_T hu)).le (hτ_pos u (hsub_T hu)).le)
      have hlog_eq := integral_log_deriv_eq ht₀T hTt hτ_pos hτ_deriv hτ'_cont
      rw [intervalIntegral.integral_mul_const, hlog_eq] at h1
      have h2 : (Real.log (τ t) - Real.log (τ T)) * (η / 2) ≤ (η / 2) * Real.log (τ t) := by
        nlinarith
      exact h1.trans h2
    have hscaled : (τ t / Real.log (τ t)) * (f (x t) - ⨅ z, f z) ≤
        Chead / Real.log (τ t) + η / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hjensen_sub (div_pos hτt_pos hlogt_pos).le
      have hrewrite : (τ t / Real.log (τ t)) *
          (α * (f (x t₀) - ⨅ z, f z) + ∫ u in t₀..t, ρ u * (f (y u) - ⨅ z, f z)) =
          (τ t₀ * (f (x t₀) - ⨅ z, f z) + ∫ u in t₀..t, (τ' u / τ u) * ε u) / Real.log (τ t) := by
        have hτt_ne : τ t ≠ 0 := hτt_pos.ne'
        have hint_rw : τ t * ∫ u in t₀..t, ρ u * (f (y u) - ⨅ z, f z) =
            ∫ u in t₀..t, (τ' u / τ u) * ε u := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [Set.uIcc_of_le ht₀t] at hu
          dsimp only [ρ, ε]
          have hτu_ne : τ u ≠ 0 := (hτ_pos u hu.1).ne'
          field_simp [hτt_ne, hτu_ne]
        calc (τ t / Real.log (τ t)) *
              (α * (f (x t₀) - ⨅ z, f z) + ∫ u in t₀..t, ρ u * (f (y u) - ⨅ z, f z))
            = (τ t * (α * (f (x t₀) - ⨅ z, f z)) +
                τ t * ∫ u in t₀..t, ρ u * (f (y u) - ⨅ z, f z)) / Real.log (τ t) := by ring
          _ = (τ t₀ * (f (x t₀) - ⨅ z, f z) + ∫ u in t₀..t, (τ' u / τ u) * ε u) /
                Real.log (τ t) := by
              rw [hint_rw]
              dsimp only [α]
              field_simp [hτt_ne]
      rw [hrewrite, hint_split] at hmul
      have hbound_num : τ t₀ * (f (x t₀) - ⨅ z, f z) +
          ((∫ u in t₀..T, (τ' u / τ u) * ε u) + ∫ u in T..t, (τ' u / τ u) * ε u) ≤
          Chead + (η / 2) * Real.log (τ t) := by
        dsimp only [Chead]
        linarith
      calc (τ t / Real.log (τ t)) * (f (x t) - ⨅ z, f z)
          ≤ (Chead + (η / 2) * Real.log (τ t)) / Real.log (τ t) :=
            hmul.trans (div_le_div_of_nonneg_right hbound_num hlogt_pos.le)
        _ = Chead / Real.log (τ t) + η / 2 := by
            field_simp [hlogt_pos.ne']
    have hhead_lt : |Chead / Real.log (τ t)| < η / 2 := by
      simpa only [Real.dist_eq, sub_zero] using hT₂ t hT₂t
    have hnn : 0 ≤ (τ t / Real.log (τ t)) * (f (x t) - ⨅ z, f z) :=
      mul_nonneg (div_pos hτt_pos hlogt_pos).le (hf.apply_sub_iInf_nonneg (x t))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith [(le_abs_self (Chead / Real.log (τ t))).trans_lt hhead_lt]
  have hrate : (fun t ↦ f (x t) - ⨅ z, f z) =o[atTop] (fun t ↦ Real.log (τ t) / τ t) := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [hτ_div.eventually_gt_atTop 1] with t ht hdiv0
      have hpos : 0 < Real.log (τ t) / τ t := div_pos (Real.log_pos ht) (zero_lt_one.trans ht)
      exact False.elim (hpos.ne' hdiv0)
    · exact hratio_zero.congr fun t ↦ by rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
  refine ⟨hrate, yStar, hyStar, ?_⟩
  exact inertialTimeScaled_weak_converges one_pos hτ_pos hτ'_pos hτ_deriv hτ'_cont hτ_div
    hx.1 hx.continuousOn_vel hy_weak

/-- Polynomial growth rate specialization for the limiting case $\gamma = 1$: under the assumptions
of `inertialTimeScaled_gamma_one_convergence` together with $\tau(t) \ge C_1 (t - t_0)^\theta$
for large $t$ and some $C_1 > 0$, $\theta > 0$, the objective suboptimality gap satisfies
$$f(x(t)) - \inf_H f = o\!\left(\frac{\ln t}{t^\theta}\right).$$ -/
theorem inertialTimeScaled_gamma_one_poly_rate {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {t₀ θ : ℝ} {τ τ' τ'' : ℝ → ℝ} {x x' x'' : ℝ → H}
    (hθ : 0 < θ)
    (hτ_pos : ∀ t ≥ t₀, 0 < τ t)
    (hτ'_pos : ∀ t ≥ t₀, 0 < τ' t)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ' (τ'' t) (Set.Ici t₀) t)
    (hτ_lower : ∃ C₁ > 0, ∀ᶠ t in atTop, C₁ * (t - t₀) ^ θ ≤ τ t)
    (hx : IsInertialTimeScaled f 1 τ τ' τ'' t₀ x x' x'') :
    (fun t ↦ f (x t) - ⨅ z, f z) =o[atTop] (fun t ↦ Real.log t / t ^ θ) := by
  obtain ⟨hτ_div, hbigO⟩ := isBigO_log_div_of_lower_bound hθ hτ_lower
  have hrate := (inertialTimeScaled_gamma_one_convergence hf hτ_pos hτ'_pos hτ_deriv hτ'_deriv
    hτ_div hx).1
  exact hrate.trans_isBigO hbigO

end MainTheorems

end Papers.arxiv_2301_00701
