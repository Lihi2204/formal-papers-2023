module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabien Le Floc'h,
"Instabilities of explicit finite difference schemes with ghost points on the diffusion equation",
arXiv:2308.04629 (v1), https://arxiv.org/abs/2308.04629v1. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Probability.Finance.BlackScholes.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Black–Scholes One-Touch Model and Spatial Finite-Difference Stencils

This module formalizes Section 1 and the spatial/stencil foundations of Section 2 of
Fabien Le Floc'h, *"Instabilities of explicit finite difference schemes with ghost points on the
diffusion equation"*, `arXiv:2308.04629v1`.

It develops three tightly connected components:

1. **Continuous Black–Scholes PDE operator and comparison with printed Equation (1)**:
   the time-dependent dividend-paying Black–Scholes operator `blackScholesPDEOp`,
   its zero-spot reduction, comparison with the literally printed Equation (1) operator
   `printedEq1PDEOp`, and the prepaid-forward asset profile
   $V(S, t) = S e^{-q(T - t)}$ witnessing the missing spot factor $S$ in the drift term of
   printed Equation (1).
2. **Closed-form Reiner–Rubinstein / Shreve one-touch option valuation**:
   the barrier payoff `oneTouchPayoff`, the sub-barrier analytical formula
   `oneTouchSubBarrierPrice`, and the full contract value
   `oneTouchPrice`, together with its zero-rates specialization in terms of
   `TauCeti.BlackScholes.dMinus` and `TauCeti.BlackScholes.dPlus`, exact satisfaction of the
   Black–Scholes PDE below the barrier, the Dirichlet condition $V(L^+, t) = 1$, the terminal
   payoff limit as $t \to T^-$, and strict $(0, 1)$ bounds at zero rates.
3. **Uniform spatial grid, barrier index, and explicit Euler stencils**:
   Wilmott's upper domain truncation `wilmottSmax`, uniform mesh step and nodes
   `uniformGridStep` and `uniformGridNode`, the ceiling barrier index
   `barrierGridIndex`, the explicit Euler stencil coefficients
   `explicitSubDiag`, `explicitDiag`, and
   `explicitSuperDiag`, equivalence of Equations (2) and (3), second-order spatial
   consistency with `blackScholesPDEOp` as $\delta S \to 0$, the linear zero-spot
   boundary update at $S_0 = 0$, and the exact Péclet condition $|r - q| \le \sigma^2 S / \delta S$
   for non-negative off-diagonal entries.

## Main declarations

* `blackScholesPDEOp`, `printedEq1PDEOp`,
  `blackScholesPDEOp_sub_printedEq1PDEOp`,
  `blackScholesPDEOp_eq_printedEq1PDEOp_iff`,
  `blackScholesPDEOp_zero_spot`.
* `prepaidForwardPrice`, `blackScholesPDEOp_prepaidForward`,
  `printedEq1PDEOp_prepaidForward_ne_zero`,
  `printedEq1PDEOp_prepaidForward_counterexample`.
* `oneTouchPayoff`, `oneTouchSubBarrierPrice`,
  `oneTouchPrice`, `oneTouchSubBarrierPrice_zero_rates`,
  `blackScholesPDEOp_oneTouchSubBarrierPrice`,
  `blackScholesPDEOp_oneTouchPrice`,
  `oneTouchSubBarrierPrice_barrier`, `oneTouchPrice_barrier`,
  `tendsto_oneTouchPrice_barrier_left`,
  `tendsto_oneTouchPrice_maturity_left_of_lt`,
  `tendsto_oneTouchPrice_maturity_left`,
  `oneTouchSubBarrierPrice_zero_rates_pos`,
  `oneTouchSubBarrierPrice_zero_rates_lt_one`.
* `wilmottSmax`, `uniformGridStep`, `uniformGridNode`,
  `barrierGridIndex`, `barrierGridIndex_mem_Ioc`,
  `eq_barrierGridIndex_of_mem_Ioc`, `barrierGridIndex_le`.
* `explicitSubDiag`, `explicitDiag`, `explicitSuperDiag`,
  `explicitSubDiag_add_explicitDiag_add_explicitSuperDiag`,
  `explicitSpatialDiffOp`, `explicitTridiagStep`,
  `explicitEulerEq2_iff_tridiagEq3`,
  `tendsto_explicitSpatialDiffOp`, `zeroSpotBoundaryEq_iff`,
  `explicitOffDiag_nonneg_iff`, `exists_dS_explicitOffDiag_nonneg`.

## Source correspondence

* Section 1, Equation (1) and boundary/terminal conditions (`explicit_ghost.tex`, lines 69–76):
  `blackScholesPDEOp`, `printedEq1PDEOp`, `blackScholesPDEOp_zero_spot`, `oneTouchPayoff`,
  `oneTouchSubBarrierPrice`, `oneTouchPrice`, `blackScholesPDEOp_oneTouchPrice`,
  `oneTouchPrice_barrier`, `tendsto_oneTouchPrice_maturity_left`.
* Section 2, spatial grid, Equations (2)–(3), $S_0 = 0$ boundary, and Péclet condition
  (`explicit_ghost.tex`, lines 83–103, 119): `wilmottSmax`, `uniformGridStep`, `uniformGridNode`,
  `barrierGridIndex`, `explicitSubDiag`, `explicitDiag`, `explicitSuperDiag`,
  `explicitEulerEq2_iff_tridiagEq3`, `tendsto_explicitSpatialDiffOp`, `zeroSpotBoundaryEq_iff`,
  `explicitOffDiag_nonneg_iff`, `exists_dS_explicitOffDiag_nonneg`.
* Section 3, analytical zero-rates one-touch benchmark formula (`explicit_ghost.tex`, line 154):
  `oneTouchSubBarrierPrice_zero_rates`, `oneTouchSubBarrierPrice_zero_rates_pos`,
  `oneTouchSubBarrierPrice_zero_rates_lt_one`.

## Formalization Notes

In Section 1, printed Equation (1) (`explicit_ghost.tex`, line 71) writes the first-order drift
term as $(r(t) - q(t)) \frac{\partial V}{\partial S}$ instead of the standard Black–Scholes drift
term $(r(t) - q(t)) S \frac{\partial V}{\partial S}$ (which is used throughout Section 2 in
Equations (2)–(3) and in the $S_0 = 0$ boundary equation). For the prepaid-forward asset profile
$V(S, t) = S e^{-q(T - t)}$, `blackScholesPDEOp` vanishes identically whereas `printedEq1PDEOp`
is non-zero whenever $r \ne q$ and $S \ne 1$.
-/

public section

open Filter ProbabilityTheory Real Set TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2308_04629

/-! ### 1. Continuous Black–Scholes PDE Operator and Printed Equation (1) Comparison -/

/-- The time-dependent dividend-paying Black–Scholes differential operator
$\frac{\partial V}{\partial t} + \frac{1}{2}\sigma(t)^2 S^2 \frac{\partial^2 V}{\partial S^2}
+ (r(t) - q(t)) S \frac{\partial V}{\partial S} - r(t) V(S, t)$ evaluated at $(S, t)$. -/
noncomputable def blackScholesPDEOp (r q σ : ℝ → ℝ) (V : ℝ → ℝ → ℝ) (S t : ℝ) : ℝ :=
  deriv (fun τ ↦ V S τ) t +
    (1 / 2) * (σ t) ^ 2 * S ^ 2 * deriv (deriv (fun x ↦ V x t)) S +
    (r t - q t) * S * deriv (fun x ↦ V x t) S - r t * V S t

/-- Unfolding identity for `blackScholesPDEOp`. -/
theorem blackScholesPDEOp_def (r q σ : ℝ → ℝ) (V : ℝ → ℝ → ℝ) (S t : ℝ) :
    blackScholesPDEOp r q σ V S t =
      deriv (fun τ ↦ V S τ) t +
        (1 / 2) * (σ t) ^ 2 * S ^ 2 * deriv (deriv (fun x ↦ V x t)) S +
        (r t - q t) * S * deriv (fun x ↦ V x t) S - r t * V S t :=
  (rfl)

/-- Variant Black–Scholes differential operator omitting the spot factor $S$ in the first-order
drift term $(r(t) - q(t)) \frac{\partial V}{\partial S}$. -/
noncomputable def printedEq1PDEOp (r q σ : ℝ → ℝ) (V : ℝ → ℝ → ℝ) (S t : ℝ) : ℝ :=
  deriv (fun τ ↦ V S τ) t +
    (1 / 2) * (σ t) ^ 2 * S ^ 2 * deriv (deriv (fun x ↦ V x t)) S +
    (r t - q t) * deriv (fun x ↦ V x t) S - r t * V S t

/-- Unfolding identity for `printedEq1PDEOp`. -/
theorem printedEq1PDEOp_def (r q σ : ℝ → ℝ) (V : ℝ → ℝ → ℝ) (S t : ℝ) :
    printedEq1PDEOp r q σ V S t =
      deriv (fun τ ↦ V S τ) t +
        (1 / 2) * (σ t) ^ 2 * S ^ 2 * deriv (deriv (fun x ↦ V x t)) S +
        (r t - q t) * deriv (fun x ↦ V x t) S - r t * V S t :=
  (rfl)

/-- Exact algebraic difference between `blackScholesPDEOp` and `printedEq1PDEOp`:
the two operators differ by $(r(t) - q(t))(S - 1) \frac{\partial V}{\partial S}(S, t)$. -/
theorem blackScholesPDEOp_sub_printedEq1PDEOp
    (r q σ : ℝ → ℝ) (V : ℝ → ℝ → ℝ) (S t : ℝ) :
    blackScholesPDEOp r q σ V S t - printedEq1PDEOp r q σ V S t =
      (r t - q t) * (S - 1) * deriv (fun x ↦ V x t) S := by
  rw [blackScholesPDEOp_def, printedEq1PDEOp_def]
  ring

/-- `blackScholesPDEOp` and `printedEq1PDEOp` agree at $(S, t)$ if and only if $r(t) = q(t)$,
$S = 1$, or $\frac{\partial V}{\partial S}(S, t) = 0$. -/
theorem blackScholesPDEOp_eq_printedEq1PDEOp_iff
    (r q σ : ℝ → ℝ) (V : ℝ → ℝ → ℝ) (S t : ℝ) :
    blackScholesPDEOp r q σ V S t = printedEq1PDEOp r q σ V S t ↔
      r t = q t ∨ S = 1 ∨ deriv (fun x ↦ V x t) S = 0 := by
  rw [← sub_eq_zero, blackScholesPDEOp_sub_printedEq1PDEOp, mul_eq_zero, mul_eq_zero,
    sub_eq_zero, sub_eq_zero]
  tauto

/-- At zero spot $S = 0$, both the diffusion and drift terms of `blackScholesPDEOp` vanish,
leaving the discounting ordinary differential operator $\frac{\partial V}{\partial t}(0, t)
- r(t) V(0, t)$. -/
@[simp, grind =]
theorem blackScholesPDEOp_zero_spot (r q σ : ℝ → ℝ) (V : ℝ → ℝ → ℝ) (t : ℝ) :
    blackScholesPDEOp r q σ V 0 t = deriv (fun τ ↦ V 0 τ) t - r t * V 0 t := by
  rw [blackScholesPDEOp_def]
  ring

/-- The prepaid-forward value $S e^{-q(T - t)}$ of one share of an asset with constant continuous
dividend yield $q$ delivering one share at maturity $T$. -/
noncomputable def prepaidForwardPrice (q T S t : ℝ) : ℝ :=
  S * exp (-q * (T - t))

/-- Unfolding identity for `prepaidForwardPrice`. -/
theorem prepaidForwardPrice_def (q T S t : ℝ) :
    prepaidForwardPrice q T S t = S * exp (-q * (T - t)) :=
  (rfl)

@[simp, grind =]
theorem prepaidForwardPrice_zero_spot (q T t : ℝ) :
    prepaidForwardPrice q T 0 t = 0 := by
  simp [prepaidForwardPrice_def]

/-- Additivity of the prepaid-forward profile in the spot variable $S$. -/
theorem prepaidForwardPrice_add_spot (q T S₁ S₂ t : ℝ) :
    prepaidForwardPrice q T (S₁ + S₂) t =
      prepaidForwardPrice q T S₁ t + prepaidForwardPrice q T S₂ t := by
  rw [prepaidForwardPrice_def, prepaidForwardPrice_def, prepaidForwardPrice_def, add_mul]

/-- Homogeneity of the prepaid-forward profile in the spot variable $S$. -/
theorem prepaidForwardPrice_mul_spot (q T c S t : ℝ) :
    prepaidForwardPrice q T (c * S) t = c * prepaidForwardPrice q T S t := by
  rw [prepaidForwardPrice_def, prepaidForwardPrice_def, mul_assoc]

private theorem deriv_prepaidForward_spot (q T t : ℝ) :
    deriv (fun x ↦ x * exp (-q * (T - t))) = fun _ ↦ exp (-q * (T - t)) := by
  ext x
  have h : HasDerivAt (fun y : ℝ ↦ y * exp (-q * (T - t))) (1 * exp (-q * (T - t))) x :=
    (hasDerivAt_id x).mul_const (exp (-q * (T - t)))
  rw [h.deriv, one_mul]

private theorem hasDerivAt_prepaidForward_time (q T S t : ℝ) :
    HasDerivAt (fun τ ↦ S * exp (-q * (T - τ))) (S * (exp (-q * (T - t)) * q)) t := by
  have hu : HasDerivAt (fun u ↦ S * exp (-q * u))
      (S * (exp (-q * (T - t)) * (-q * 1))) (T - t) :=
    (((hasDerivAt_id (T - t)).const_mul (-q)).exp).const_mul S
  exact (hu.comp_const_sub T t).congr_deriv (by ring)

/-- Under constant parameters $(r, q, \sigma)$, the linear prepaid-forward asset profile
$V(S, t) = S e^{-q(T - t)}$ solves `blackScholesPDEOp` identically at every
$(S, t) \in \mathbb{R}^2$. -/
theorem blackScholesPDEOp_prepaidForward (r q σ T S t : ℝ) :
    blackScholesPDEOp (fun _ ↦ r) (fun _ ↦ q) (fun _ ↦ σ)
      (fun x τ ↦ x * exp (-q * (T - τ))) S t = 0 := by
  rw [blackScholesPDEOp_def, (hasDerivAt_prepaidForward_time q T S t).deriv,
    deriv_prepaidForward_spot, deriv_const]
  ring

/-- `prepaidForwardPrice` satisfies `blackScholesPDEOp` identically for constant rates and
volatility. -/
theorem blackScholesPDEOp_prepaidForwardPrice (r q σ T S t : ℝ) :
    blackScholesPDEOp (fun _ ↦ r) (fun _ ↦ q) (fun _ ↦ σ)
      (prepaidForwardPrice q T) S t = 0 :=
  blackScholesPDEOp_prepaidForward r q σ T S t

/-- Explicit residual of `printedEq1PDEOp` on the prepaid-forward profile
$V(S, t) = S e^{-q(T - t)}$: it equals $-(r - q)(S - 1) e^{-q(T - t)}$. -/
theorem printedEq1PDEOp_prepaidForward_eq (r q σ T S t : ℝ) :
    printedEq1PDEOp (fun _ ↦ r) (fun _ ↦ q) (fun _ ↦ σ)
      (fun x τ ↦ x * exp (-q * (T - τ))) S t =
      -(r - q) * (S - 1) * exp (-q * (T - t)) := by
  have hsub := blackScholesPDEOp_sub_printedEq1PDEOp
    (fun _ ↦ r) (fun _ ↦ q) (fun _ ↦ σ) (fun x τ ↦ x * exp (-q * (T - τ))) S t
  rw [blackScholesPDEOp_prepaidForward, deriv_prepaidForward_spot] at hsub
  linarith

/-- Whenever $r \ne q$ and $S \ne 1$, the prepaid-forward profile $V(S, t) = S e^{-q(T - t)}$ does
not annihilate `printedEq1PDEOp`. -/
theorem printedEq1PDEOp_prepaidForward_ne_zero {r q S : ℝ} (hrq : r ≠ q) (hS : S ≠ 1)
    (σ T t : ℝ) :
    printedEq1PDEOp (fun _ ↦ r) (fun _ ↦ q) (fun _ ↦ σ)
      (fun x τ ↦ x * exp (-q * (T - τ))) S t ≠ 0 := by
  rw [printedEq1PDEOp_prepaidForward_eq]
  refine mul_ne_zero (mul_ne_zero ?_ (sub_ne_zero.mpr hS)) (exp_ne_zero _)
  exact neg_ne_zero.mpr (sub_ne_zero.mpr hrq)

/-- Concrete financial witness ($r = 1/20$, $q = 0$, $\sigma = 1/5$, $T = 1$, $S = 100$, $t = 0$)
on which `printedEq1PDEOp` evaluates to $-99/20 \ne 0$ for the non-dividend-paying underlying
spot asset $V(S, t) = S$. -/
theorem printedEq1PDEOp_prepaidForward_counterexample :
    printedEq1PDEOp (fun _ ↦ 1 / 20) (fun _ ↦ 0) (fun _ ↦ 1 / 5)
      (fun x τ ↦ x * exp (-(0 : ℝ) * (1 - τ))) 100 0 = -99 / 20 ∧
    printedEq1PDEOp (fun _ ↦ 1 / 20) (fun _ ↦ 0) (fun _ ↦ 1 / 5)
      (fun x τ ↦ x * exp (-(0 : ℝ) * (1 - τ))) 100 0 ≠ 0 := by
  rw [printedEq1PDEOp_prepaidForward_eq]
  norm_num

/-! ### 2. Closed-Form One-Touch Option Price Solving the Black–Scholes PDE -/

/-- Terminal payoff $1_{S \ge L^+}$ of an up-and-in cash-at-hit one-touch option with upper
barrier $L^+$. -/
noncomputable def oneTouchPayoff (LPlus S : ℝ) : ℝ :=
  if LPlus ≤ S then 1 else 0

/-- Unfolding identity for `oneTouchPayoff`. -/
theorem oneTouchPayoff_def (LPlus S : ℝ) :
    oneTouchPayoff LPlus S = if LPlus ≤ S then 1 else 0 :=
  (rfl)

@[simp, grind =]
theorem oneTouchPayoff_of_le {LPlus S : ℝ} (h : LPlus ≤ S) :
    oneTouchPayoff LPlus S = 1 := by
  simp [oneTouchPayoff_def, h]

@[simp, grind =]
theorem oneTouchPayoff_of_lt {LPlus S : ℝ} (h : S < LPlus) :
    oneTouchPayoff LPlus S = 0 := by
  simp [oneTouchPayoff_def, not_le.mpr h]

/-- `oneTouchPayoff` is everywhere non-negative. -/
theorem oneTouchPayoff_nonneg (LPlus S : ℝ) : 0 ≤ oneTouchPayoff LPlus S := by
  rw [oneTouchPayoff_def]
  split_ifs <;> norm_num

/-- `oneTouchPayoff` never exceeds $1$. -/
theorem oneTouchPayoff_le_one (LPlus S : ℝ) : oneTouchPayoff LPlus S ≤ 1 := by
  rw [oneTouchPayoff_def]
  split_ifs <;> norm_num

/-- Analytical Reiner–Rubinstein / Shreve price of a cash-at-hit one-touch option below the upper
barrier $L^+$ with constant rates $(r, q)$, volatility $\sigma$, and remaining maturity $\tau > 0$:
with $\mu = (r - q - \sigma^2 / 2) / \sigma^2$ and $\lambda = \sqrt{\mu^2 + 2 r / \sigma^2}$,
$$V(S, \tau) = \left(\frac{S}{L^+}\right)^{-\mu - \lambda}
  \Phi\!\left(\frac{\ln(S / L^+)}{\sigma\sqrt{\tau}} - \lambda\sigma\sqrt{\tau}\right)
  + \left(\frac{S}{L^+}\right)^{-\mu + \lambda}
  \Phi\!\left(\frac{\ln(S / L^+)}{\sigma\sqrt{\tau}} + \lambda\sigma\sqrt{\tau}\right).$$ -/
noncomputable def oneTouchSubBarrierPrice (S LPlus r q σ τ : ℝ) : ℝ :=
  let μ := (r - q - σ ^ 2 / 2) / σ ^ 2
  let lam := √(μ ^ 2 + 2 * r / σ ^ 2)
  (S / LPlus) ^ (-μ - lam) *
      cdf (gaussianReal 0 1) (log (S / LPlus) / (σ * √τ) - lam * σ * √τ) +
    (S / LPlus) ^ (-μ + lam) *
      cdf (gaussianReal 0 1) (log (S / LPlus) / (σ * √τ) + lam * σ * √τ)

/-- Unfolding identity for `oneTouchSubBarrierPrice`. -/
theorem oneTouchSubBarrierPrice_def (S LPlus r q σ τ : ℝ) :
    oneTouchSubBarrierPrice S LPlus r q σ τ =
      let μ := (r - q - σ ^ 2 / 2) / σ ^ 2
      let lam := √(μ ^ 2 + 2 * r / σ ^ 2)
      (S / LPlus) ^ (-μ - lam) *
          cdf (gaussianReal 0 1) (log (S / LPlus) / (σ * √τ) - lam * σ * √τ) +
        (S / LPlus) ^ (-μ + lam) *
          cdf (gaussianReal 0 1) (log (S / LPlus) / (σ * √τ) + lam * σ * √τ) :=
  (rfl)

/-- Full calendar-time value of an up-and-in one-touch option with upper barrier $L^+$ and
maturity $T$: equal to $1$ on $\{S \ge L^+\}$, $0$ at or after expiry when $S < L^+$, and
`oneTouchSubBarrierPrice S LPlus r q σ (T - t)` for $S < L^+$ and $t < T$. -/
noncomputable def oneTouchPrice (S LPlus r q σ T t : ℝ) : ℝ :=
  if LPlus ≤ S then 1
  else if T ≤ t then 0
  else oneTouchSubBarrierPrice S LPlus r q σ (T - t)

/-- Unfolding identity for `oneTouchPrice`. -/
theorem oneTouchPrice_def (S LPlus r q σ T t : ℝ) :
    oneTouchPrice S LPlus r q σ T t =
      if LPlus ≤ S then 1
      else if T ≤ t then 0
      else oneTouchSubBarrierPrice S LPlus r q σ (T - t) :=
  (rfl)

@[simp, grind =]
theorem oneTouchPrice_of_barrier_le {S LPlus : ℝ} (h : LPlus ≤ S) (r q σ T t : ℝ) :
    oneTouchPrice S LPlus r q σ T t = 1 := by
  simp [oneTouchPrice_def, h]

@[simp, grind =]
theorem oneTouchPrice_of_maturity_le {S LPlus T t : ℝ} (hS : S < LPlus) (ht : T ≤ t)
    (r q σ : ℝ) :
    oneTouchPrice S LPlus r q σ T t = 0 := by
  simp [oneTouchPrice_def, not_le.mpr hS, ht]

/-- Below the barrier and strictly before maturity, `oneTouchPrice` agrees with
`oneTouchSubBarrierPrice` at remaining maturity $T - t$. -/
theorem oneTouchPrice_of_lt_of_lt {S LPlus T t : ℝ} (hS : S < LPlus) (ht : t < T)
    (r q σ : ℝ) :
    oneTouchPrice S LPlus r q σ T t = oneTouchSubBarrierPrice S LPlus r q σ (T - t) := by
  simp [oneTouchPrice_def, not_le.mpr hS, not_le.mpr ht]

/-- At expiry $t = T$, `oneTouchPrice` equals `oneTouchPayoff LPlus S` for all $S$ and $L^+$. -/
@[simp, grind =]
theorem oneTouchPrice_at_maturity (S LPlus r q σ T : ℝ) :
    oneTouchPrice S LPlus r q σ T T = oneTouchPayoff LPlus S := by
  simp [oneTouchPrice_def, oneTouchPayoff_def]

/-- **Zero-rates specialization of the sub-barrier one-touch formula.** When $r = q = 0$,
$\sigma > 0$, $\tau > 0$, and $S, L^+ > 0$, `oneTouchSubBarrierPrice` reduces to
$\Phi(d_-) + (S / L^+) \Phi(d_+)$ with strike set to the barrier $L^+$. -/
theorem oneTouchSubBarrierPrice_zero_rates {S LPlus σ τ : ℝ}
    (hS : 0 < S) (hL : 0 < LPlus) (hσ : 0 < σ) (hτ : 0 < τ) :
    oneTouchSubBarrierPrice S LPlus 0 0 σ τ =
      cdf (gaussianReal 0 1) (TauCeti.BlackScholes.dMinus S 0 σ LPlus τ) +
        (S / LPlus) * cdf (gaussianReal 0 1) (TauCeti.BlackScholes.dPlus S 0 σ LPlus τ) := by
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hsqrt_ne : √τ ≠ 0 := (sqrt_pos.2 hτ).ne'
  have hsq : √τ ^ 2 = τ := sq_sqrt hτ.le
  have hμ : ((0 : ℝ) - 0 - σ ^ 2 / 2) / σ ^ 2 = -1 / 2 := by
    field_simp
    ring
  have hlam : √((-1 / 2 : ℝ) ^ 2 + 2 * 0 / σ ^ 2) = 1 / 2 := by
    have h1 : (-1 / 2 : ℝ) ^ 2 + 2 * 0 / σ ^ 2 = (1 / 2 : ℝ) ^ 2 := by ring
    rw [h1, sqrt_sq (by norm_num)]
  have hSL_nonneg : 0 ≤ S / LPlus := (div_pos hS hL).le
  have hdm : log (S / LPlus) / (σ * √τ) - (1 / 2 : ℝ) * σ * √τ =
      TauCeti.BlackScholes.dMinus S 0 σ LPlus τ := by
    rw [TauCeti.BlackScholes.dMinus_eq]
    field_simp
    linear_combination -(σ ^ 2) * hsq
  have hdp : log (S / LPlus) / (σ * √τ) + (1 / 2 : ℝ) * σ * √τ =
      TauCeti.BlackScholes.dPlus S 0 σ LPlus τ := by
    rw [TauCeti.BlackScholes.dPlus_def]
    field_simp
    linear_combination σ ^ 2 * hsq
  rw [oneTouchSubBarrierPrice_def]
  dsimp only
  rw [hμ, hlam]
  have hexp1 : -(-1 / 2 : ℝ) - 1 / 2 = 0 := by ring
  have hexp2 : -(-1 / 2 : ℝ) + 1 / 2 = 1 := by ring
  rw [hexp1, hexp2, rpow_zero, one_mul, rpow_one, hdm, hdp]

/-! #### Exact Black–Scholes PDE satisfaction for the one-touch formula -/

/-- Auxiliary single-branch power-Gaussian term $(S / L^+)^{-\mu + \beta}
\Phi(\ln(S / L^+) / (\sigma \sqrt{\tau}) + \beta (\sigma \sqrt{\tau}))$ used to factor the two
symmetric branches of `oneTouchSubBarrierPrice`. -/
private noncomputable def oneTouchBranch (S LPlus μ β σ τ : ℝ) : ℝ :=
  (S / LPlus) ^ (-μ + β) *
    cdf (gaussianReal 0 1) (log (S / LPlus) / (σ * √τ) + β * (σ * √τ))

private theorem oneTouchSubBarrierPrice_eq_branches (S LPlus r q σ τ : ℝ) :
    oneTouchSubBarrierPrice S LPlus r q σ τ =
      let μ := (r - q - σ ^ 2 / 2) / σ ^ 2
      let lam := √(μ ^ 2 + 2 * r / σ ^ 2)
      oneTouchBranch S LPlus μ (-lam) σ τ + oneTouchBranch S LPlus μ lam σ τ := by
  rw [oneTouchSubBarrierPrice_def]
  dsimp only [oneTouchBranch]
  simp only [sub_eq_add_neg, neg_mul, mul_assoc]

private theorem hasDerivAt_fun_add {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y + g y) (f' + g') x :=
  (hf.add hg).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private theorem hasDerivAt_gaussianPDFReal_zero_one (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / 2) (-x) x :=
    (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by ring)
  have h := (hlin.exp).const_mul ((√(2 * π))⁻¹)
  convert h using 1
  · ext y
    simp [gaussianPDFReal_def, div_eq_mul_inv]
  · simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    ring

private theorem hasDerivAt_rpow_div_spot {S LPlus : ℝ} (hS : 0 < S) (hL : 0 < LPlus) (a : ℝ) :
    HasDerivAt (fun x ↦ (x / LPlus) ^ a) (a * (S / LPlus) ^ a / S) S := by
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 S := hasDerivAt_id S
  have hlog : HasDerivAt (fun x ↦ a * log (x / LPlus)) (a / S) S := by
    refine (((hid.div_const LPlus).log (div_ne_zero hS.ne' hL.ne')).const_mul a).congr_deriv ?_
    have hS_ne := hS.ne'
    have hL_ne := hL.ne'
    field_simp
  refine (hlog.exp.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hS] with x hx
    rw [rpow_def_of_pos (div_pos hx hL), mul_comm]
  · rw [rpow_def_of_pos (div_pos hS hL), mul_comm a]
    ring

private theorem hasDerivAt_branchArg_spot {S LPlus : ℝ} (hS : 0 < S) (hL : 0 < LPlus)
    (β σ τ : ℝ) :
    HasDerivAt (fun x ↦ log (x / LPlus) / (σ * √τ) + β * (σ * √τ))
      (1 / (S * (σ * √τ))) S := by
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 S := hasDerivAt_id S
  refine ((((hid.div_const LPlus).log (div_ne_zero hS.ne' hL.ne')).div_const
    (σ * √τ)).add_const (β * (σ * √τ))).congr_deriv ?_
  have hS_ne := hS.ne'
  have hL_ne := hL.ne'
  field_simp

private theorem hasDerivAt_oneTouchBranch_spot {S LPlus : ℝ} (hS : 0 < S) (hL : 0 < LPlus)
    (μ β σ τ : ℝ) :
    let a := -μ + β
    let z := log (S / LPlus) / (σ * √τ) + β * (σ * √τ)
    HasDerivAt (fun x ↦ oneTouchBranch x LPlus μ β σ τ)
      (((S / LPlus) ^ a / S) *
        (a * cdf (gaussianReal 0 1) z + gaussianPDFReal 0 1 z / (σ * √τ))) S := by
  intro a z
  have hp := hasDerivAt_rpow_div_spot hS hL a
  have hz := hasDerivAt_branchArg_spot hS hL β σ τ
  have hcdf := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).comp S hz
  refine ((hp.mul hcdf).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  change a * (S / LPlus) ^ a / S * cdf (gaussianReal 0 1) z +
      (S / LPlus) ^ a * (gaussianPDFReal 0 1 z * (1 / (S * (σ * √τ)))) =
    ((S / LPlus) ^ a / S) *
      (a * cdf (gaussianReal 0 1) z + gaussianPDFReal 0 1 z / (σ * √τ))
  set Φz := cdf (gaussianReal 0 1) z
  set φz := gaussianPDFReal 0 1 z
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem hasDerivAt_deriv_oneTouchBranch_spot {S LPlus : ℝ} (hS : 0 < S) (hL : 0 < LPlus)
    (μ β σ τ : ℝ) :
    let a := -μ + β
    let c := σ * √τ
    let z := log (S / LPlus) / c + β * c
    HasDerivAt (deriv fun x ↦ oneTouchBranch x LPlus μ β σ τ)
      (((S / LPlus) ^ a / S ^ 2) *
        (a * (a - 1) * cdf (gaussianReal 0 1) z +
          ((2 * a - 1) / c - z / c ^ 2) * gaussianPDFReal 0 1 z)) S := by
  intro a c z
  have hS_ne := hS.ne'
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 S := hasDerivAt_id S
  have hp := hasDerivAt_rpow_div_spot hS hL a
  have hquot : HasDerivAt (fun x ↦ (x / LPlus) ^ a / x)
      ((a - 1) * (S / LPlus) ^ a / S ^ 2) S := by
    refine (hp.div hid hS_ne).congr_deriv ?_
    field_simp
  have hz : HasDerivAt (fun x ↦ log (x / LPlus) / c + β * c) (1 / (S * c)) S :=
    hasDerivAt_branchArg_spot hS hL β σ τ
  have hcdf := ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).comp S hz).const_mul a
  have hpdf := ((hasDerivAt_gaussianPDFReal_zero_one z).comp S hz).div_const c
  have hinner := hasDerivAt_fun_add hcdf hpdf
  have hprod := hquot.mul hinner
  refine (hprod.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hS] with x hx
    exact (hasDerivAt_oneTouchBranch_spot hx hL μ β σ τ).deriv
  · change ((a - 1) * (S / LPlus) ^ a / S ^ 2) *
        (a * cdf (gaussianReal 0 1) z + gaussianPDFReal 0 1 z / c) +
      ((S / LPlus) ^ a / S) *
        (a * (gaussianPDFReal 0 1 z * (1 / (S * c))) +
          -z * gaussianPDFReal 0 1 z * (1 / (S * c)) / c) =
      ((S / LPlus) ^ a / S ^ 2) *
        (a * (a - 1) * cdf (gaussianReal 0 1) z +
          ((2 * a - 1) / c - z / c ^ 2) * gaussianPDFReal 0 1 z)
    set Φz := cdf (gaussianReal 0 1) z
    set φz := gaussianPDFReal 0 1 z
    simp only [div_eq_mul_inv, mul_inv, sq]
    ring

private theorem hasDerivAt_oneTouchBranch_maturity {S LPlus σ τ : ℝ}
    (hσ : σ ≠ 0) (hτ : 0 < τ) (μ β : ℝ) :
    let a := -μ + β
    let c := σ * √τ
    let z := log (S / LPlus) / c + β * c
    HasDerivAt (fun u ↦ oneTouchBranch S LPlus μ β σ u)
      ((S / LPlus) ^ a * gaussianPDFReal 0 1 z *
        ((σ ^ 2 / 2) * (2 * β / c - z / c ^ 2))) τ := by
  intro a c z
  have hsqrt_ne : √τ ≠ 0 := (sqrt_pos.2 hτ).ne'
  have hc_ne : c ≠ 0 := mul_ne_zero hσ hsqrt_ne
  have hc_deriv : HasDerivAt (fun u ↦ σ * √u) (σ / (2 * √τ)) τ :=
    ((hasDerivAt_sqrt hτ.ne').const_mul σ).congr_deriv (by ring)
  have hz_deriv : HasDerivAt (fun u ↦ log (S / LPlus) / (σ * √u) + β * (σ * √u))
      ((σ ^ 2 / 2) * (2 * β / c - z / c ^ 2)) τ := by
    have h1 : HasDerivAt (fun u ↦ log (S / LPlus) / (σ * √u))
        (log (S / LPlus) * (-(σ / (2 * √τ)) / c ^ 2)) τ :=
      ((hc_deriv.inv hc_ne).const_mul (log (S / LPlus))).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ div_eq_mul_inv (log (S / LPlus)) (σ * √u))
    have h2 : HasDerivAt (fun u ↦ β * (σ * √u)) (β * (σ / (2 * √τ))) τ :=
      hc_deriv.const_mul β
    refine (hasDerivAt_fun_add h1 h2).congr_deriv ?_
    simp only [c, z]
    field_simp
    ring
  have hcdf := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).comp τ hz_deriv
  exact (hcdf.const_mul ((S / LPlus) ^ a)).congr_deriv (by ring)

private theorem blackScholesPDEOp_oneTouchBranch {S LPlus r q σ T t : ℝ}
    (hS : 0 < S) (hL : 0 < LPlus) (hσ : σ ≠ 0) (ht : t < T) (β : ℝ) :
    let μ := (r - q - σ ^ 2 / 2) / σ ^ 2
    blackScholesPDEOp (fun _ ↦ r) (fun _ ↦ q) (fun _ ↦ σ)
      (fun x u ↦ oneTouchBranch x LPlus μ β σ (T - u)) S t =
      ((1 / 2) * σ ^ 2 * (β ^ 2 - μ ^ 2) - r) *
        oneTouchBranch S LPlus μ β σ (T - t) := by
  intro μ
  have hτ : 0 < T - t := sub_pos.2 ht
  have hS_ne : S ≠ 0 := hS.ne'
  have ht_deriv :=
    (hasDerivAt_oneTouchBranch_maturity (S := S) (LPlus := LPlus) hσ hτ μ β).comp_const_sub T t
  rw [blackScholesPDEOp_def, ht_deriv.deriv,
    (hasDerivAt_deriv_oneTouchBranch_spot hS hL μ β σ (T - t)).deriv,
    (hasDerivAt_oneTouchBranch_spot hS hL μ β σ (T - t)).deriv]
  dsimp only [oneTouchBranch]
  set P := (S / LPlus) ^ (-μ + β)
  set c := σ * √(T - t)
  set z := log (S / LPlus) / c + β * c
  set Φz := cdf (gaussianReal 0 1) z
  set φz := gaussianPDFReal 0 1 z
  have hS2_cancel : ∀ X : ℝ, (1 / 2) * σ ^ 2 * S ^ 2 * (P / S ^ 2 * X) =
      (1 / 2) * σ ^ 2 * P * X := fun X ↦ by
    field_simp
  have hS1_cancel : ∀ Y : ℝ, (r - q) * S * (P / S * Y) = (r - q) * P * Y := fun Y ↦ by
    field_simp
  have hrq : r - q = μ * σ ^ 2 + σ ^ 2 / 2 := by
    have hμ : μ * σ ^ 2 = r - q - σ ^ 2 / 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hσ)
    linarith
  rw [hS2_cancel, hS1_cancel, hrq]
  simp only [div_eq_mul_inv, mul_inv, sq]
  ring

/-- **Exact Black–Scholes PDE satisfaction for `oneTouchSubBarrierPrice`.** For $S > 0$,
$L^+ > 0$, $\sigma > 0$, $t < T$, and non-negative discriminant $\mu^2 + 2 r / \sigma^2 \ge 0$,
the analytical sub-barrier formula `oneTouchSubBarrierPrice x LPlus r q σ (T - u)` satisfies the
constant-parameter Black–Scholes PDE at $(S, t)$. -/
theorem blackScholesPDEOp_oneTouchSubBarrierPrice {S LPlus r q σ T t : ℝ}
    (hS : 0 < S) (hL : 0 < LPlus) (hσ : 0 < σ) (ht : t < T)
    (hdisc : 0 ≤ ((r - q - σ ^ 2 / 2) / σ ^ 2) ^ 2 + 2 * r / σ ^ 2) :
    blackScholesPDEOp (fun _ ↦ r) (fun _ ↦ q) (fun _ ↦ σ)
      (fun x u ↦ oneTouchSubBarrierPrice x LPlus r q σ (T - u)) S t = 0 := by
  set μ := (r - q - σ ^ 2 / 2) / σ ^ 2
  set lam := √(μ ^ 2 + 2 * r / σ ^ 2)
  have hτ : 0 < T - t := sub_pos.2 ht
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hlam_sq : lam ^ 2 = μ ^ 2 + 2 * r / σ ^ 2 := sq_sqrt hdisc
  have hcoef_pos : (1 / 2) * σ ^ 2 * (lam ^ 2 - μ ^ 2) - r = 0 := by
    rw [hlam_sq]
    field_simp
    ring
  have hcoef_neg : (1 / 2) * σ ^ 2 * ((-lam) ^ 2 - μ ^ 2) - r = 0 := by
    rw [neg_sq, hcoef_pos]
  have ht1 :=
    (hasDerivAt_oneTouchBranch_maturity (S := S) (LPlus := LPlus) hσ_ne hτ μ (-lam)).comp_const_sub
      T t
  have ht2 :=
    (hasDerivAt_oneTouchBranch_maturity (S := S) (LPlus := LPlus) hσ_ne hτ μ lam).comp_const_sub
      T t
  have hs1 := hasDerivAt_oneTouchBranch_spot hS hL μ (-lam) σ (T - t)
  have hs2 := hasDerivAt_oneTouchBranch_spot hS hL μ lam σ (T - t)
  have hss1 := hasDerivAt_deriv_oneTouchBranch_spot hS hL μ (-lam) σ (T - t)
  have hss2 := hasDerivAt_deriv_oneTouchBranch_spot hS hL μ lam σ (T - t)
  have hsum_eq : (fun x u ↦ oneTouchSubBarrierPrice x LPlus r q σ (T - u)) =
      (fun x u ↦ oneTouchBranch x LPlus μ (-lam) σ (T - u) +
        oneTouchBranch x LPlus μ lam σ (T - u)) := by
    ext x u
    exact oneTouchSubBarrierPrice_eq_branches x LPlus r q σ (T - u)
  have hd_spot_ev :
      deriv (fun x ↦ oneTouchBranch x LPlus μ (-lam) σ (T - t) +
        oneTouchBranch x LPlus μ lam σ (T - t)) =ᶠ[𝓝 S]
      fun x ↦ deriv (fun y ↦ oneTouchBranch y LPlus μ (-lam) σ (T - t)) x +
        deriv (fun y ↦ oneTouchBranch y LPlus μ lam σ (T - t)) x := by
    filter_upwards [Ioi_mem_nhds hS] with x hx
    have hx1 := hasDerivAt_oneTouchBranch_spot hx hL μ (-lam) σ (T - t)
    have hx2 := hasDerivAt_oneTouchBranch_spot hx hL μ lam σ (T - t)
    rw [(hasDerivAt_fun_add hx1 hx2).deriv, hx1.deriv, hx2.deriv]
  have hd_time : deriv (fun u ↦ oneTouchBranch S LPlus μ (-lam) σ (T - u) +
        oneTouchBranch S LPlus μ lam σ (T - u)) t =
      deriv (fun u ↦ oneTouchBranch S LPlus μ (-lam) σ (T - u)) t +
        deriv (fun u ↦ oneTouchBranch S LPlus μ lam σ (T - u)) t := by
    rw [(hasDerivAt_fun_add ht1 ht2).deriv, ht1.deriv, ht2.deriv]
  have hd_spot : deriv (fun x ↦ oneTouchBranch x LPlus μ (-lam) σ (T - t) +
        oneTouchBranch x LPlus μ lam σ (T - t)) S =
      deriv (fun x ↦ oneTouchBranch x LPlus μ (-lam) σ (T - t)) S +
        deriv (fun x ↦ oneTouchBranch x LPlus μ lam σ (T - t)) S := by
    rw [(hasDerivAt_fun_add hs1 hs2).deriv, hs1.deriv, hs2.deriv]
  have hd_spot2 : deriv (deriv fun x ↦ oneTouchBranch x LPlus μ (-lam) σ (T - t) +
        oneTouchBranch x LPlus μ lam σ (T - t)) S =
      deriv (deriv fun x ↦ oneTouchBranch x LPlus μ (-lam) σ (T - t)) S +
        deriv (deriv fun x ↦ oneTouchBranch x LPlus μ lam σ (T - t)) S := by
    rw [hd_spot_ev.deriv_eq, (hasDerivAt_fun_add hss1 hss2).deriv, hss1.deriv, hss2.deriv]
  have hpde1 := blackScholesPDEOp_oneTouchBranch (r := r) (q := q) hS hL hσ_ne ht (-lam)
  have hpde2 := blackScholesPDEOp_oneTouchBranch (r := r) (q := q) hS hL hσ_ne ht lam
  dsimp only at hpde1 hpde2
  rw [hcoef_neg, zero_mul] at hpde1
  rw [hcoef_pos, zero_mul] at hpde2
  rw [hsum_eq, blackScholesPDEOp_def, hd_time, hd_spot2, hd_spot]
  rw [blackScholesPDEOp_def] at hpde1 hpde2
  linarith

/-- Non-negative interest-rate specialization: when $r \ge 0$, `oneTouchSubBarrierPrice` solves
the constant-parameter Black–Scholes PDE for all $S > 0$, $L^+ > 0$, $\sigma > 0$, and $t < T$. -/
theorem blackScholesPDEOp_oneTouchSubBarrierPrice_of_nonneg_rate {S LPlus r q σ T t : ℝ}
    (hS : 0 < S) (hL : 0 < LPlus) (hr : 0 ≤ r) (hσ : 0 < σ) (ht : t < T) :
    blackScholesPDEOp (fun _ ↦ r) (fun _ ↦ q) (fun _ ↦ σ)
      (fun x u ↦ oneTouchSubBarrierPrice x LPlus r q σ (T - u)) S t = 0 :=
  blackScholesPDEOp_oneTouchSubBarrierPrice hS hL hσ ht (by positivity)

/-- **Exact Black–Scholes PDE satisfaction for `oneTouchPrice` on the sub-barrier continuation
region.** For $0 < S < L^+$, $\sigma > 0$, $t < T$, and non-negative discriminant
$\mu^2 + 2 r / \sigma^2 \ge 0$, `oneTouchPrice` satisfies the Black–Scholes PDE at $(S, t)$. -/
theorem blackScholesPDEOp_oneTouchPrice {S LPlus r q σ T t : ℝ}
    (hS : 0 < S) (hSL : S < LPlus) (hσ : 0 < σ) (ht : t < T)
    (hdisc : 0 ≤ ((r - q - σ ^ 2 / 2) / σ ^ 2) ^ 2 + 2 * r / σ ^ 2) :
    blackScholesPDEOp (fun _ ↦ r) (fun _ ↦ q) (fun _ ↦ σ)
      (fun x u ↦ oneTouchPrice x LPlus r q σ T u) S t = 0 := by
  have hL : 0 < LPlus := hS.trans hSL
  have hev_time : (fun u ↦ oneTouchPrice S LPlus r q σ T u) =ᶠ[𝓝 t]
      (fun u ↦ oneTouchSubBarrierPrice S LPlus r q σ (T - u)) := by
    filter_upwards [Iio_mem_nhds ht] with u hu
    exact oneTouchPrice_of_lt_of_lt hSL hu r q σ
  have hev_spot : (fun x ↦ oneTouchPrice x LPlus r q σ T t) =ᶠ[𝓝 S]
      (fun x ↦ oneTouchSubBarrierPrice x LPlus r q σ (T - t)) := by
    filter_upwards [Iio_mem_nhds hSL] with x hx
    exact oneTouchPrice_of_lt_of_lt hx ht r q σ
  have hev_spot2 : (deriv fun x ↦ oneTouchPrice x LPlus r q σ T t) =ᶠ[𝓝 S]
      (deriv fun x ↦ oneTouchSubBarrierPrice x LPlus r q σ (T - t)) := by
    filter_upwards [Iio_mem_nhds hSL] with y hy
    have hy_ev : (fun x ↦ oneTouchPrice x LPlus r q σ T t) =ᶠ[𝓝 y]
        (fun x ↦ oneTouchSubBarrierPrice x LPlus r q σ (T - t)) := by
      filter_upwards [Iio_mem_nhds hy] with x hx
      exact oneTouchPrice_of_lt_of_lt hx ht r q σ
    exact hy_ev.deriv_eq
  have hpde := blackScholesPDEOp_oneTouchSubBarrierPrice hS hL hσ ht hdisc
  rw [blackScholesPDEOp_def] at hpde ⊢
  rw [hev_time.deriv_eq, hev_spot2.deriv_eq, hev_spot.deriv_eq, oneTouchPrice_of_lt_of_lt hSL ht]
  exact hpde

/-- When $r \ge 0$, `oneTouchPrice` satisfies the constant-parameter Black–Scholes PDE throughout
the sub-barrier continuation domain $0 < S < L^+$, $t < T$. -/
theorem blackScholesPDEOp_oneTouchPrice_of_nonneg_rate {S LPlus r q σ T t : ℝ}
    (hS : 0 < S) (hSL : S < LPlus) (hr : 0 ≤ r) (hσ : 0 < σ) (ht : t < T) :
    blackScholesPDEOp (fun _ ↦ r) (fun _ ↦ q) (fun _ ↦ σ)
      (fun x u ↦ oneTouchPrice x LPlus r q σ T u) S t = 0 :=
  blackScholesPDEOp_oneTouchPrice hS hSL hσ ht (by positivity)

/-! #### Dirichlet barrier condition, terminal payoff limit, and $(0, 1)$ bounds -/

/-- **Dirichlet barrier condition for `oneTouchSubBarrierPrice`.** At $S = L^+ \ne 0$, the two
Gaussian CDF terms sum to $\Phi(-x) + \Phi(x) = 1$. -/
@[simp, grind =]
theorem oneTouchSubBarrierPrice_barrier {LPlus : ℝ} (hL : LPlus ≠ 0) (r q σ τ : ℝ) :
    oneTouchSubBarrierPrice LPlus LPlus r q σ τ = 1 := by
  rw [oneTouchSubBarrierPrice_def]
  dsimp only
  rw [div_self hL, one_rpow, one_rpow, log_one, zero_div, one_mul, one_mul, zero_sub, zero_add,
    cdf_gaussianReal_zero_one_neg]
  ring

/-- **Dirichlet barrier condition for `oneTouchPrice`.** At the barrier $S = L^+$, the option
value is identically $1$. -/
@[grind =]
theorem oneTouchPrice_barrier (LPlus r q σ T t : ℝ) :
    oneTouchPrice LPlus LPlus r q σ T t = 1 :=
  oneTouchPrice_of_barrier_le le_rfl r q σ T t

/-- **Left-continuity of `oneTouchPrice` at the upper barrier before expiry.** For $L^+ > 0$ and
$t < T$, `oneTouchPrice S LPlus r q σ T t` converges to $1$ as $S \to (L^+)^-$. -/
theorem tendsto_oneTouchPrice_barrier_left {LPlus T t : ℝ} (hL : 0 < LPlus) (ht : t < T)
    (r q σ : ℝ) :
    Tendsto (fun S ↦ oneTouchPrice S LPlus r q σ T t) (𝓝[<] LPlus) (𝓝 1) := by
  set μ := (r - q - σ ^ 2 / 2) / σ ^ 2
  set lam := √(μ ^ 2 + 2 * r / σ ^ 2)
  have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have hdiv_pos : 0 < LPlus / LPlus := div_pos hL hL
  have hdiv : Tendsto (fun S ↦ S / LPlus) (𝓝 LPlus) (𝓝 (LPlus / LPlus)) :=
    tendsto_id.div_const LPlus
  have hlog : Tendsto (fun S ↦ log (S / LPlus)) (𝓝 LPlus) (𝓝 (log (LPlus / LPlus))) :=
    (continuousAt_log hdiv_pos.ne').tendsto.comp hdiv
  have hrpow1 : Tendsto (fun S ↦ (S / LPlus) ^ (-μ - lam)) (𝓝 LPlus)
      (𝓝 ((LPlus / LPlus) ^ (-μ - lam))) :=
    hdiv.rpow tendsto_const_nhds (Or.inl hdiv_pos.ne')
  have hrpow2 : Tendsto (fun S ↦ (S / LPlus) ^ (-μ + lam)) (𝓝 LPlus)
      (𝓝 ((LPlus / LPlus) ^ (-μ + lam))) :=
    hdiv.rpow tendsto_const_nhds (Or.inl hdiv_pos.ne')
  have harg1 : Tendsto
      (fun S ↦ log (S / LPlus) / (σ * √(T - t)) - lam * σ * √(T - t)) (𝓝 LPlus)
      (𝓝 (log (LPlus / LPlus) / (σ * √(T - t)) - lam * σ * √(T - t))) :=
    (hlog.div_const _).sub tendsto_const_nhds
  have harg2 : Tendsto
      (fun S ↦ log (S / LPlus) / (σ * √(T - t)) + lam * σ * √(T - t)) (𝓝 LPlus)
      (𝓝 (log (LPlus / LPlus) / (σ * √(T - t)) + lam * σ * √(T - t))) :=
    (hlog.div_const _).add tendsto_const_nhds
  have htot : Tendsto (fun S ↦ oneTouchSubBarrierPrice S LPlus r q σ (T - t)) (𝓝 LPlus)
      (𝓝 (oneTouchSubBarrierPrice LPlus LPlus r q σ (T - t))) := by
    have h := (hrpow1.mul ((hcdf_cont.tendsto _).comp harg1)).add
      (hrpow2.mul ((hcdf_cont.tendsto _).comp harg2))
    exact h.congr fun S ↦ (oneTouchSubBarrierPrice_def S LPlus r q σ (T - t)).symm
  rw [oneTouchSubBarrierPrice_barrier hL.ne'] at htot
  refine (htot.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with S hSL
  exact (oneTouchPrice_of_lt_of_lt hSL ht r q σ).symm

/-- **Zero-maturity limit of `oneTouchSubBarrierPrice` below the barrier.** For $0 < S < L^+$ and
$\sigma > 0$, `oneTouchSubBarrierPrice S LPlus r q σ τ` converges to $0$ as $\tau \to 0^+$. -/
theorem tendsto_oneTouchSubBarrierPrice_maturity_zero {S LPlus σ : ℝ}
    (hS : 0 < S) (hSL : S < LPlus) (hσ : 0 < σ) (r q : ℝ) :
    Tendsto (fun τ ↦ oneTouchSubBarrierPrice S LPlus r q σ τ) (𝓝[>] 0) (𝓝 0) := by
  have hL : 0 < LPlus := hS.trans hSL
  have hlog_neg : log (S / LPlus) < 0 :=
    log_neg (div_pos hS hL) ((div_lt_one hL).2 hSL)
  set μ := (r - q - σ ^ 2 / 2) / σ ^ 2
  set lam := √(μ ^ 2 + 2 * r / σ ^ 2)
  have hbranch : ∀ β : ℝ, Tendsto
      (fun τ ↦ oneTouchBranch S LPlus μ β σ τ) (𝓝[>] 0) (𝓝 0) := by
    intro β
    have hmain : Tendsto (fun τ ↦ log (S / LPlus) * (σ * √τ)⁻¹) (𝓝[>] 0) atBot :=
      (tendsto_inv_nhdsGT_zero.comp (tendsto_mul_sqrt_nhdsGT_zero hσ)).const_mul_atTop_of_neg
        hlog_neg
    have hrem : Tendsto (fun τ ↦ β * (σ * √τ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_mul_sqrt_nhds_zero σ).const_mul β).mono_left nhdsWithin_le_nhds
    have harg : Tendsto (fun τ ↦ log (S / LPlus) / (σ * √τ) + β * (σ * √τ)) (𝓝[>] 0) atBot :=
      (hmain.atBot_add hrem).congr fun τ ↦ by
        rw [div_eq_mul_inv (log (S / LPlus)) (σ * √τ)]
    have hcdf := ((tendsto_cdf_atBot (gaussianReal 0 1)).comp harg).const_mul
      ((S / LPlus) ^ (-μ + β))
    simpa [oneTouchBranch] using hcdf
  have hsum := (hbranch (-lam)).add (hbranch lam)
  rw [add_zero] at hsum
  exact hsum.congr fun τ ↦ (oneTouchSubBarrierPrice_eq_branches S LPlus r q σ τ).symm

/-- **Terminal payoff limit below the barrier as $t \to T^-$.** For $0 < S < L^+$ and $\sigma > 0$,
`oneTouchPrice S LPlus r q σ T t` converges to `oneTouchPayoff LPlus S = 0` as $t \to T^-$. -/
theorem tendsto_oneTouchPrice_maturity_left_of_lt {S LPlus σ : ℝ}
    (hS : 0 < S) (hSL : S < LPlus) (hσ : 0 < σ) (r q T : ℝ) :
    Tendsto (fun t ↦ oneTouchPrice S LPlus r q σ T t) (𝓝[<] T)
      (𝓝 (oneTouchPayoff LPlus S)) := by
  have hsub : Tendsto (fun t ↦ T - t) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun t : ℝ ↦ T - t) (𝓝 T) (𝓝 (T - T)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.2 ht
  rw [oneTouchPayoff_of_lt hSL]
  refine ((tendsto_oneTouchSubBarrierPrice_maturity_zero hS hSL hσ r q).comp hsub).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (oneTouchPrice_of_lt_of_lt hSL ht r q σ).symm

/-- **Unified terminal payoff limit as $t \to T^-$.** For every $S > 0$, $\sigma > 0$, and barrier
$L^+ \in \mathbb{R}$, `oneTouchPrice S LPlus r q σ T t` tends to `oneTouchPayoff LPlus S` as
$t \to T^-$. -/
theorem tendsto_oneTouchPrice_maturity_left {S σ : ℝ}
    (hS : 0 < S) (hσ : 0 < σ) (LPlus r q T : ℝ) :
    Tendsto (fun t ↦ oneTouchPrice S LPlus r q σ T t) (𝓝[<] T)
      (𝓝 (oneTouchPayoff LPlus S)) := by
  rcases le_or_gt LPlus S with hLS | hSL
  · rw [oneTouchPayoff_of_le hLS]
    exact tendsto_const_nhds.congr fun t ↦ (oneTouchPrice_of_barrier_le hLS r q σ T t).symm
  · exact tendsto_oneTouchPrice_maturity_left_of_lt hS hSL hσ r q T

/-- Strict positivity of `oneTouchSubBarrierPrice` for any $S > 0$ and $L^+ > 0$. -/
theorem oneTouchSubBarrierPrice_pos {S LPlus : ℝ} (hS : 0 < S) (hL : 0 < LPlus)
    (r q σ τ : ℝ) :
    0 < oneTouchSubBarrierPrice S LPlus r q σ τ := by
  rw [oneTouchSubBarrierPrice_def]
  dsimp only
  have hSL : 0 < S / LPlus := div_pos hS hL
  have h1 : 0 < cdf (gaussianReal 0 1)
      (log (S / LPlus) / (σ * √τ) -
        √(((r - q - σ ^ 2 / 2) / σ ^ 2) ^ 2 + 2 * r / σ ^ 2) * σ * √τ) :=
    cdf_gaussianReal_pos 0 one_ne_zero _
  have h2 : 0 < cdf (gaussianReal 0 1)
      (log (S / LPlus) / (σ * √τ) +
        √(((r - q - σ ^ 2 / 2) / σ ^ 2) ^ 2 + 2 * r / σ ^ 2) * σ * √τ) :=
    cdf_gaussianReal_pos 0 one_ne_zero _
  exact add_pos (mul_pos (rpow_pos_of_pos hSL _) h1) (mul_pos (rpow_pos_of_pos hSL _) h2)

/-- Strict positivity of `oneTouchSubBarrierPrice` at zero rates $r = q = 0$ for $0 < S$,
$0 < L^+$, $0 < \sigma$, and $0 < \tau$. -/
theorem oneTouchSubBarrierPrice_zero_rates_pos {S LPlus σ τ : ℝ}
    (hS : 0 < S) (hL : 0 < LPlus) (hσ : 0 < σ) (hτ : 0 < τ) :
    0 < oneTouchSubBarrierPrice S LPlus 0 0 σ τ := by
  rw [oneTouchSubBarrierPrice_zero_rates hS hL hσ hτ]
  have h1 := cdf_gaussianReal_pos 0 one_ne_zero (TauCeti.BlackScholes.dMinus S 0 σ LPlus τ)
  have h2 := cdf_gaussianReal_pos 0 one_ne_zero (TauCeti.BlackScholes.dPlus S 0 σ LPlus τ)
  positivity

/-- Sub-unit upper bound `oneTouchSubBarrierPrice S LPlus 0 0 σ τ < 1` at zero rates $r = q = 0$
strictly below the barrier ($0 < S < L^+$, $\sigma > 0$, $\tau > 0$). -/
theorem oneTouchSubBarrierPrice_zero_rates_lt_one {S LPlus σ τ : ℝ}
    (hS : 0 < S) (hSL : S < LPlus) (hσ : 0 < σ) (hτ : 0 < τ) :
    oneTouchSubBarrierPrice S LPlus 0 0 σ τ < 1 := by
  have hL : 0 < LPlus := hS.trans hSL
  rw [oneTouchSubBarrierPrice_zero_rates hS hL hσ hτ]
  have hc_pos : 0 < σ * √τ := mul_pos hσ (sqrt_pos.2 hτ)
  have hlog_neg : log (S / LPlus) < 0 :=
    log_neg (div_pos hS hL) ((div_lt_one hL).2 hSL)
  have hd_lt : TauCeti.BlackScholes.dPlus S 0 σ LPlus τ <
      -TauCeti.BlackScholes.dMinus S 0 σ LPlus τ := by
    rw [TauCeti.BlackScholes.dPlus_def, TauCeti.BlackScholes.dMinus_eq]
    have hnum : log (S / LPlus) + (0 + σ ^ 2 / 2) * τ <
        -(log (S / LPlus) + (0 - σ ^ 2 / 2) * τ) := by linarith
    calc
      (log (S / LPlus) + (0 + σ ^ 2 / 2) * τ) / (σ * √τ)
          < -(log (S / LPlus) + (0 - σ ^ 2 / 2) * τ) / (σ * √τ) :=
            div_lt_div_of_pos_right hnum hc_pos
      _ = -((log (S / LPlus) + (0 - σ ^ 2 / 2) * τ) / (σ * √τ)) := neg_div _ _
  have hcdf_lt : cdf (gaussianReal 0 1) (TauCeti.BlackScholes.dPlus S 0 σ LPlus τ) <
      1 - cdf (gaussianReal 0 1) (TauCeti.BlackScholes.dMinus S 0 σ LPlus τ) := by
    rw [← cdf_gaussianReal_zero_one_neg]
    exact strictMono_cdf_gaussianReal 0 one_ne_zero hd_lt
  have hSL_lt_one : S / LPlus < 1 := (div_lt_one hL).2 hSL
  have hcdf_pos : 0 < cdf (gaussianReal 0 1) (TauCeti.BlackScholes.dPlus S 0 σ LPlus τ) :=
    cdf_gaussianReal_pos 0 one_ne_zero _
  have hmul_lt : (S / LPlus) * cdf (gaussianReal 0 1) (TauCeti.BlackScholes.dPlus S 0 σ LPlus τ) <
      cdf (gaussianReal 0 1) (TauCeti.BlackScholes.dPlus S 0 σ LPlus τ) := by
    nlinarith
  linarith

/-- At zero rates $r = q = 0$, the sub-barrier one-touch option value lies strictly in $(0, 1)$
whenever $0 < S < L^+$, $\sigma > 0$, and $\tau > 0$. -/
theorem oneTouchSubBarrierPrice_zero_rates_mem_Ioo {S LPlus σ τ : ℝ}
    (hS : 0 < S) (hSL : S < LPlus) (hσ : 0 < σ) (hτ : 0 < τ) :
    oneTouchSubBarrierPrice S LPlus 0 0 σ τ ∈ Ioo 0 1 :=
  ⟨oneTouchSubBarrierPrice_zero_rates_pos hS (hS.trans hSL) hσ hτ,
    oneTouchSubBarrierPrice_zero_rates_lt_one hS hSL hσ hτ⟩

/-! ### 3. Uniform Spatial Grid, Barrier Index, and Explicit Euler Stencils (Section 2) -/

/-- Wilmott's upper spatial grid truncation
$S_{\max} = S_0 \exp((r(T) - q(T) - \frac{1}{2}\sigma(T)^2) T + 4\sigma(T)\sqrt{T})$. -/
noncomputable def wilmottSmax (S0 rT qT σT T : ℝ) : ℝ :=
  S0 * exp ((rT - qT - (1 / 2) * σT ^ 2) * T + 4 * σT * √T)

/-- Unfolding identity for `wilmottSmax`. -/
theorem wilmottSmax_def (S0 rT qT σT T : ℝ) :
    wilmottSmax S0 rT qT σT T =
      S0 * exp ((rT - qT - (1 / 2) * σT ^ 2) * T + 4 * σT * √T) :=
  (rfl)

/-- `wilmottSmax` is strictly positive whenever the initial spot $S_0$ is strictly positive. -/
theorem wilmottSmax_pos {S0 : ℝ} (hS0 : 0 < S0) (rT qT σT T : ℝ) :
    0 < wilmottSmax S0 rT qT σT T := by
  rw [wilmottSmax_def]
  positivity

@[simp, grind =]
theorem wilmottSmax_zero_maturity (S0 rT qT σT : ℝ) :
    wilmottSmax S0 rT qT σT 0 = S0 := by
  simp [wilmottSmax_def]

/-- Uniform spatial grid step $\delta S = S_{\max} / M$ for $M$ spatial subintervals on
$[0, S_{\max}]$. -/
noncomputable def uniformGridStep (Smax : ℝ) (M : ℕ) : ℝ :=
  Smax / (M : ℝ)

/-- Unfolding identity for `uniformGridStep`. -/
theorem uniformGridStep_def (Smax : ℝ) (M : ℕ) :
    uniformGridStep Smax M = Smax / (M : ℝ) :=
  (rfl)

/-- `uniformGridStep Smax M` is strictly positive for $S_{\max} > 0$ and $M > 0$. -/
theorem uniformGridStep_pos {Smax : ℝ} {M : ℕ} (hSmax : 0 < Smax) (hM : 0 < M) :
    0 < uniformGridStep Smax M := by
  rw [uniformGridStep_def]
  positivity

/-- The $i$-th uniform spatial grid node $S_i = i \delta S$. -/
noncomputable def uniformGridNode (dS : ℝ) (i : ℕ) : ℝ :=
  (i : ℝ) * dS

/-- Unfolding identity for `uniformGridNode`. -/
theorem uniformGridNode_def (dS : ℝ) (i : ℕ) :
    uniformGridNode dS i = (i : ℝ) * dS :=
  (rfl)

@[simp, grind =]
theorem uniformGridNode_zero (dS : ℝ) : uniformGridNode dS 0 = 0 := by
  simp [uniformGridNode_def]

/-- Evaluation of `uniformGridNode` at index $1$. -/
@[grind =]
theorem uniformGridNode_one (dS : ℝ) : uniformGridNode dS 1 = dS := by
  simp [uniformGridNode_def]

@[simp, grind =]
theorem uniformGridNode_succ (dS : ℝ) (i : ℕ) :
    uniformGridNode dS (i + 1) = uniformGridNode dS i + dS := by
  rw [uniformGridNode_def, uniformGridNode_def, Nat.cast_add, Nat.cast_one]
  ring

@[simp, grind =]
theorem uniformGridNode_step_top (Smax : ℝ) {M : ℕ} (hM : M ≠ 0) :
    uniformGridNode (uniformGridStep Smax M) M = Smax := by
  rw [uniformGridNode_def, uniformGridStep_def]
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  exact mul_div_cancel₀ Smax hM'

/-- For $\delta S > 0$, `uniformGridNode dS` is strictly increasing in the node index $i$. -/
theorem strictMono_uniformGridNode {dS : ℝ} (hdS : 0 < dS) :
    StrictMono (uniformGridNode dS) := by
  intro i j hij
  rw [uniformGridNode_def, uniformGridNode_def]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hdS

/-- Every positive grid node $S_i$ ($i > 0$) is strictly positive when $\delta S > 0$. -/
theorem uniformGridNode_pos {dS : ℝ} {i : ℕ} (hdS : 0 < dS) (hi : 0 < i) :
    0 < uniformGridNode dS i := by
  rw [← uniformGridNode_zero dS]
  exact strictMono_uniformGridNode hdS hi

/-- The ceiling grid index $u = \lceil L^+ / \delta S \rceil$ straddling the upper barrier $L^+$. -/
noncomputable def barrierGridIndex (dS LPlus : ℝ) : ℕ :=
  ⌈LPlus / dS⌉₊

/-- Unfolding identity for `barrierGridIndex`. -/
theorem barrierGridIndex_def (dS LPlus : ℝ) :
    barrierGridIndex dS LPlus = ⌈LPlus / dS⌉₊ :=
  (rfl)

/-- For $\delta S > 0$ and $L^+ > 0$, the barrier grid index satisfies $1 \le u$. -/
theorem one_le_barrierGridIndex {dS LPlus : ℝ} (hdS : 0 < dS) (hL : 0 < LPlus) :
    1 ≤ barrierGridIndex dS LPlus :=
  Nat.ceil_pos.mpr (div_pos hL hdS)

/-- **Straddling interval characterization of `barrierGridIndex`.** For $\delta S > 0$ and
$L^+ > 0$, the index `u = barrierGridIndex dS LPlus` satisfies $S_{u - 1} < L^+ \le S_u$. -/
theorem barrierGridIndex_mem_Ioc {dS LPlus : ℝ} (hdS : 0 < dS) (hL : 0 < LPlus) :
    uniformGridNode dS (barrierGridIndex dS LPlus - 1) < LPlus ∧
      LPlus ≤ uniformGridNode dS (barrierGridIndex dS LPlus) := by
  have hu : 1 ≤ barrierGridIndex dS LPlus := one_le_barrierGridIndex hdS hL
  rw [barrierGridIndex_def] at hu ⊢
  rw [uniformGridNode_def, uniformGridNode_def]
  constructor
  · rw [← lt_div_iff₀ hdS]
    have hlt : (⌈LPlus / dS⌉₊ : ℝ) < LPlus / dS + 1 := Nat.ceil_lt_add_one (div_pos hL hdS).le
    rw [Nat.cast_sub hu, Nat.cast_one]
    linarith
  · rw [← div_le_iff₀ hdS]
    exact Nat.le_ceil (LPlus / dS)

/-- Strictly sub-barrier node bound $S_{u - 1} < L^+$ for `u = barrierGridIndex dS LPlus`. -/
theorem uniformGridNode_pred_barrierGridIndex_lt {dS LPlus : ℝ}
    (hdS : 0 < dS) (hL : 0 < LPlus) :
    uniformGridNode dS (barrierGridIndex dS LPlus - 1) < LPlus :=
  (barrierGridIndex_mem_Ioc hdS hL).1

/-- Upper straddling bound $L^+ \le S_u$ for `u = barrierGridIndex dS LPlus`. -/
theorem le_uniformGridNode_barrierGridIndex {dS LPlus : ℝ}
    (hdS : 0 < dS) (hL : 0 < LPlus) :
    LPlus ≤ uniformGridNode dS (barrierGridIndex dS LPlus) :=
  (barrierGridIndex_mem_Ioc hdS hL).2

/-- **Uniqueness of the barrier grid index.** For $\delta S > 0$, any natural index $u$ satisfying
$S_{u - 1} < L^+ \le S_u$ equals `barrierGridIndex dS LPlus`. -/
theorem eq_barrierGridIndex_of_mem_Ioc {dS LPlus : ℝ} {u : ℕ} (hdS : 0 < dS)
    (hgt : uniformGridNode dS (u - 1) < LPlus) (hle : LPlus ≤ uniformGridNode dS u) :
    u = barrierGridIndex dS LPlus := by
  have hu_pos : 1 ≤ u := by
    by_contra h0
    have hu0 : u = 0 := by omega
    subst hu0
    simp only [Nat.zero_sub, uniformGridNode_zero] at hgt hle
    linarith
  rw [barrierGridIndex_def]
  rw [uniformGridNode_def] at hgt hle
  have hdiv_le : LPlus / dS ≤ (u : ℝ) := (div_le_iff₀ hdS).2 hle
  have hdiv_gt : ((u - 1 : ℕ) : ℝ) < LPlus / dS := (lt_div_iff₀ hdS).2 hgt
  have hceil_le : ⌈LPlus / dS⌉₊ ≤ u := Nat.ceil_le.2 hdiv_le
  have hnot_le : ¬ ⌈LPlus / dS⌉₊ ≤ u - 1 := by
    intro hbad
    have h1 : LPlus / dS ≤ ((u - 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 hbad)
    linarith
  omega

/-- Whenever $L^+ \le M \delta S$ with $\delta S > 0$, the barrier index satisfies $u \le M$. -/
theorem barrierGridIndex_le {dS LPlus : ℝ} {M : ℕ} (hdS : 0 < dS) (hLM : LPlus ≤ (M : ℝ) * dS) :
    barrierGridIndex dS LPlus ≤ M := by
  rw [barrierGridIndex_def, Nat.ceil_le, div_le_iff₀ hdS]
  exact hLM

/-! #### Explicit Euler tridiagonal stencil coefficients and Equations (2)–(3) -/

/-- Lower off-diagonal increment entry
$A_{i, i - 1}^k = \delta t \left(\frac{\sigma^2 S^2}{2 \delta S^2}
- \frac{(r - q) S}{2 \delta S}\right)$ of the explicit Euler Black–Scholes stencil. -/
noncomputable def explicitSubDiag (dt dS r q σ S : ℝ) : ℝ :=
  dt * (σ ^ 2 * S ^ 2 / (2 * dS ^ 2) - (r - q) * S / (2 * dS))

/-- Unfolding identity for `explicitSubDiag`. -/
theorem explicitSubDiag_def (dt dS r q σ S : ℝ) :
    explicitSubDiag dt dS r q σ S =
      dt * (σ ^ 2 * S ^ 2 / (2 * dS ^ 2) - (r - q) * S / (2 * dS)) :=
  (rfl)

/-- Diagonal increment entry
$A_{i, i}^k = \delta t \left(-r - \frac{\sigma^2 S^2}{\delta S^2}\right)$ of the explicit Euler
Black–Scholes stencil. -/
noncomputable def explicitDiag (dt dS r σ S : ℝ) : ℝ :=
  dt * (-r - σ ^ 2 * S ^ 2 / dS ^ 2)

/-- Unfolding identity for `explicitDiag`. -/
theorem explicitDiag_def (dt dS r σ S : ℝ) :
    explicitDiag dt dS r σ S = dt * (-r - σ ^ 2 * S ^ 2 / dS ^ 2) :=
  (rfl)

/-- Upper off-diagonal increment entry
$A_{i, i + 1}^k = \delta t \left(\frac{\sigma^2 S^2}{2 \delta S^2}
+ \frac{(r - q) S}{2 \delta S}\right)$ of the explicit Euler Black–Scholes stencil. -/
noncomputable def explicitSuperDiag (dt dS r q σ S : ℝ) : ℝ :=
  dt * (σ ^ 2 * S ^ 2 / (2 * dS ^ 2) + (r - q) * S / (2 * dS))

/-- Unfolding identity for `explicitSuperDiag`. -/
theorem explicitSuperDiag_def (dt dS r q σ S : ℝ) :
    explicitSuperDiag dt dS r q σ S =
      dt * (σ ^ 2 * S ^ 2 / (2 * dS ^ 2) + (r - q) * S / (2 * dS)) :=
  (rfl)

@[simp, grind =]
theorem explicitSubDiag_zero_spot (dt dS r q σ : ℝ) :
    explicitSubDiag dt dS r q σ 0 = 0 := by
  simp [explicitSubDiag_def]

@[simp, grind =]
theorem explicitDiag_zero_spot (dt dS r σ : ℝ) :
    explicitDiag dt dS r σ 0 = -dt * r := by
  rw [explicitDiag_def]
  ring

@[simp, grind =]
theorem explicitSuperDiag_zero_spot (dt dS r q σ : ℝ) :
    explicitSuperDiag dt dS r q σ 0 = 0 := by
  simp [explicitSuperDiag_def]

/-- On the uniform grid $S_i = i \delta S$ ($\delta S \ne 0$), `explicitSubDiag` simplifies to the
step-size-independent expression $\delta t (\sigma^2 i^2 / 2 - (r - q) i / 2)$. -/
theorem explicitSubDiag_uniformGridNode {dS : ℝ} (hdS : dS ≠ 0) (dt r q σ : ℝ) (i : ℕ) :
    explicitSubDiag dt dS r q σ (uniformGridNode dS i) =
      dt * (σ ^ 2 * (i : ℝ) ^ 2 / 2 - (r - q) * (i : ℝ) / 2) := by
  rw [explicitSubDiag_def, uniformGridNode_def]
  field_simp

/-- On the uniform grid $S_i = i \delta S$ ($\delta S \ne 0$), `explicitDiag` simplifies to
$\delta t (-r - \sigma^2 i^2)$. -/
theorem explicitDiag_uniformGridNode {dS : ℝ} (hdS : dS ≠ 0) (dt r σ : ℝ) (i : ℕ) :
    explicitDiag dt dS r σ (uniformGridNode dS i) =
      dt * (-r - σ ^ 2 * (i : ℝ) ^ 2) := by
  rw [explicitDiag_def, uniformGridNode_def]
  field_simp

/-- On the uniform grid $S_i = i \delta S$ ($\delta S \ne 0$), `explicitSuperDiag` simplifies to
$\delta t (\sigma^2 i^2 / 2 + (r - q) i / 2)$. -/
theorem explicitSuperDiag_uniformGridNode {dS : ℝ} (hdS : dS ≠ 0) (dt r q σ : ℝ) (i : ℕ) :
    explicitSuperDiag dt dS r q σ (uniformGridNode dS i) =
      dt * (σ ^ 2 * (i : ℝ) ^ 2 / 2 + (r - q) * (i : ℝ) / 2) := by
  rw [explicitSuperDiag_def, uniformGridNode_def]
  field_simp

/-- **Row-sum identity for the explicit Euler transition stencil $I + A$.** The three weights
$A_{i, i-1}^k$, $1 + A_{i, i}^k$, and $A_{i, i+1}^k$ sum to the single-step discount factor
$1 - \delta t \, r$. -/
theorem explicitSubDiag_add_explicitDiag_add_explicitSuperDiag
    (dt dS r q σ S : ℝ) :
    explicitSubDiag dt dS r q σ S + (1 + explicitDiag dt dS r σ S) +
      explicitSuperDiag dt dS r q σ S = 1 - dt * r := by
  rw [explicitSubDiag_def, explicitDiag_def, explicitSuperDiag_def]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Sum of the unshifted increment entries:
$A_{i, i-1}^k + A_{i, i}^k + A_{i, i+1}^k = -\delta t \, r$. -/
theorem explicitSubDiag_add_diag_add_superDiag_eq
    (dt dS r q σ S : ℝ) :
    explicitSubDiag dt dS r q σ S + explicitDiag dt dS r σ S +
      explicitSuperDiag dt dS r q σ S = -dt * r := by
  linarith [explicitSubDiag_add_explicitDiag_add_explicitSuperDiag dt dS r q σ S]

/-- Three-point centered spatial Black–Scholes finite-difference operator:
$$\frac{\sigma^2 S^2}{2 \delta S^2} (V_{i+1} - 2 V_i + V_{i-1})
  + (r - q) S \frac{V_{i+1} - V_{i-1}}{2 \delta S} - r V_i.$$ -/
noncomputable def explicitSpatialDiffOp (dS r q σ S VPrev VCurr VNext : ℝ) : ℝ :=
  σ ^ 2 * S ^ 2 / (2 * dS ^ 2) * (VNext - 2 * VCurr + VPrev) +
    (r - q) * S * ((VNext - VPrev) / (2 * dS)) - r * VCurr

/-- Unfolding identity for `explicitSpatialDiffOp`. -/
theorem explicitSpatialDiffOp_def (dS r q σ S VPrev VCurr VNext : ℝ) :
    explicitSpatialDiffOp dS r q σ S VPrev VCurr VNext =
      σ ^ 2 * S ^ 2 / (2 * dS ^ 2) * (VNext - 2 * VCurr + VPrev) +
        (r - q) * S * ((VNext - VPrev) / (2 * dS)) - r * VCurr :=
  (rfl)

/-- Single-row explicit Euler tridiagonal transition step:
$A_{i, i-1}^k V_{i-1}^k + (1 + A_{i, i}^k) V_i^k + A_{i, i+1}^k V_{i+1}^k$. -/
noncomputable def explicitTridiagStep (dt dS r q σ S VPrev VCurr VNext : ℝ) : ℝ :=
  explicitSubDiag dt dS r q σ S * VPrev +
    (1 + explicitDiag dt dS r σ S) * VCurr +
    explicitSuperDiag dt dS r q σ S * VNext

/-- Unfolding identity for `explicitTridiagStep`. -/
theorem explicitTridiagStep_def (dt dS r q σ S VPrev VCurr VNext : ℝ) :
    explicitTridiagStep dt dS r q σ S VPrev VCurr VNext =
      explicitSubDiag dt dS r q σ S * VPrev +
        (1 + explicitDiag dt dS r σ S) * VCurr +
        explicitSuperDiag dt dS r q σ S * VNext :=
  (rfl)

@[simp, grind =]
theorem explicitTridiagStep_zero_spot (dt dS r q σ VPrev VCurr VNext : ℝ) :
    explicitTridiagStep dt dS r q σ 0 VPrev VCurr VNext = (1 - dt * r) * VCurr := by
  rw [explicitTridiagStep_def, explicitSubDiag_zero_spot, explicitDiag_zero_spot,
    explicitSuperDiag_zero_spot]
  ring

/-- Exact algebraic rearrangement rewriting the tridiagonal update `explicitTridiagStep` as
`VCurr + dt * explicitSpatialDiffOp dS r q σ S VPrev VCurr VNext`. -/
theorem explicitTridiagStep_eq_add_mul_spatialDiffOp
    (dt dS r q σ S VPrev VCurr VNext : ℝ) :
    explicitTridiagStep dt dS r q σ S VPrev VCurr VNext =
      VCurr + dt * explicitSpatialDiffOp dS r q σ S VPrev VCurr VNext := by
  rw [explicitTridiagStep_def, explicitSubDiag_def, explicitDiag_def, explicitSuperDiag_def,
    explicitSpatialDiffOp_def]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **Equivalence of divided-difference and tridiagonal explicit Euler steps.** For any non-zero
time step $\delta t \ne 0$, the forward-Euler divided-difference relation holds if and only if the
tridiagonal three-point recurrence holds. -/
theorem explicitEulerEq2_iff_tridiagEq3 {dt : ℝ} (hdt : dt ≠ 0)
    (dS r q σ S VNextStep VPrev VCurr VNext : ℝ) :
    (VNextStep - VCurr) / dt =
        σ ^ 2 * S ^ 2 / (2 * dS ^ 2) * (VNext - 2 * VCurr + VPrev) +
          (r - q) * S * ((VNext - VPrev) / (2 * dS)) - r * VCurr ↔
      VNextStep =
        explicitSubDiag dt dS r q σ S * VPrev +
          (1 + explicitDiag dt dS r σ S) * VCurr +
          explicitSuperDiag dt dS r q σ S * VNext := by
  rw [← explicitSpatialDiffOp_def, ← explicitTridiagStep_def,
    explicitTridiagStep_eq_add_mul_spatialDiffOp, div_eq_iff hdt]
  constructor <;> intro h <;> linarith

/-- Grid-indexed equivalence between the divided-difference explicit Euler step and the
tridiagonal recurrence for discrete parameters `r q σ : ℕ → ℝ` and grid vectors `V VNext : ℕ → ℝ`
at node $i$. -/
theorem explicitEulerGridStep_iff_tridiag {dt : ℝ} (hdt : dt ≠ 0)
    (dS : ℝ) (r q σ : ℕ → ℝ) (V VNext : ℕ → ℝ) (k i : ℕ) :
    (VNext i - V i) / dt =
        explicitSpatialDiffOp dS (r k) (q k) (σ k) (uniformGridNode dS i)
          (V (i - 1)) (V i) (V (i + 1)) ↔
      VNext i =
        explicitTridiagStep dt dS (r k) (q k) (σ k) (uniformGridNode dS i)
          (V (i - 1)) (V i) (V (i + 1)) := by
  rw [explicitSpatialDiffOp_def, explicitTridiagStep_def]
  exact explicitEulerEq2_iff_tridiagEq3 hdt dS (r k) (q k) (σ k) (uniformGridNode dS i)
    (VNext i) (V (i - 1)) (V i) (V (i + 1))

/-! #### Spatial consistency of Equation (2) with `blackScholesPDEOp` -/

private theorem tendsto_centered_first_diff {W : ℝ → ℝ} {S : ℝ} (hW : DifferentiableAt ℝ W S) :
    Tendsto (fun h ↦ (W (S + h) - W (S - h)) / (2 * h)) (𝓝[≠] 0) (𝓝 (deriv W S)) := by
  have hpos : Tendsto (fun h ↦ h⁻¹ * (W (S + h) - W S)) (𝓝[≠] 0) (𝓝 (deriv W S)) :=
    hasDerivAt_iff_tendsto_slope_zero.mp hW.hasDerivAt
  have hneg_map : Tendsto (fun h : ℝ ↦ -h) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous (fun h : ℝ ↦ -h) := continuous_neg
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact neg_ne_zero.mpr hh
  have hneg : Tendsto (fun h ↦ (-h)⁻¹ * (W (S + -h) - W S)) (𝓝[≠] 0) (𝓝 (deriv W S)) :=
    hpos.comp hneg_map
  have havg := (hpos.add hneg).const_mul (1 / 2 : ℝ)
  have hlim : (1 / 2 : ℝ) * (deriv W S + deriv W S) = deriv W S := by ring
  rw [hlim] at havg
  refine havg.congr fun h ↦ ?_
  simp only [inv_neg, neg_mul, ← sub_eq_add_neg, div_eq_mul_inv, mul_inv]
  ring

private theorem tendsto_centered_second_diff {W : ℝ → ℝ} {S : ℝ} (hW : ContDiffAt ℝ 2 W S) :
    Tendsto (fun h ↦ (W (S + h) - 2 * W S + W (S - h)) / h ^ 2)
      (𝓝[≠] 0) (𝓝 (deriv (deriv W) S)) := by
  obtain ⟨u, hu_mem, hu_cd⟩ := hW.contDiffOn (n := 2) le_rfl (by simp)
  obtain ⟨ε, hε, hball_sub⟩ := Metric.mem_nhds_iff.mp hu_mem
  let B := Metric.ball S ε
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hS_mem : S ∈ B := Metric.mem_ball_self hε
  have hB_nhds : B ∈ 𝓝 S := Metric.ball_mem_nhds S hε
  have hWon : ContDiffOn ℝ 2 W B := hu_cd.mono hball_sub
  have htay : Tendsto (fun x ↦ (W x - taylorWithinEval W 2 B S x) / (x - S) ^ 2)
      (𝓝 S) (𝓝 0) := by
    rw [← nhdsWithin_eq_nhds.mpr hB_nhds]
    exact Real.taylor_tendsto (convex_ball S ε) hS_mem hWon
  have hd1 : iteratedDerivWithin 1 W B S = deriv W S := by
    rw [iteratedDerivWithin_of_isOpen hB_open hS_mem, iteratedDeriv_one]
  have hd2 : iteratedDerivWithin 2 W B S = deriv (deriv W) S := by
    rw [iteratedDerivWithin_of_isOpen hB_open hS_mem, iteratedDeriv_succ, iteratedDeriv_one]
  have htay_eval : ∀ x : ℝ, taylorWithinEval W 2 B S x =
      W S + (x - S) * deriv W S + (1 / 2) * (x - S) ^ 2 * deriv (deriv W) S := by
    intro x
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval, hd1, hd2]
    simp only [Nat.factorial, smul_eq_mul]
    norm_num
  have hc_pos : Continuous (fun h : ℝ ↦ S + h) := continuous_const.add continuous_id
  have hc_neg : Continuous (fun h : ℝ ↦ S - h) := continuous_const.sub continuous_id
  have hmap_pos : Tendsto (fun h : ℝ ↦ S + h) (𝓝[≠] 0) (𝓝 S) := by
    simpa using (hc_pos.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmap_neg : Tendsto (fun h : ℝ ↦ S - h) (𝓝[≠] 0) (𝓝 S) := by
    simpa using (hc_neg.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsum := (htay.comp hmap_pos).add (htay.comp hmap_neg)
  have hfinal := hsum.add_const (deriv (deriv W) S)
  simp only [add_zero, zero_add] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh_ne : h ≠ 0 := hh
  have hsub1 : S + h - S = h := by ring
  have hsub2 : S - h - S = -h := by ring
  simp only [Function.comp_apply, htay_eval, hsub1, hsub2, neg_sq]
  field_simp
  ring

/-- **Spatial consistency of the centered Black–Scholes finite-difference stencil.** For any twice
continuously differentiable profile $W$ at $S$ (`ContDiffAt ℝ 2 W S`), as $\delta S \to 0$
($\delta S \ne 0$), `explicitSpatialDiffOp` applied to $(W(S - \delta S), W(S), W(S + \delta S))$
converges to $\frac{1}{2}\sigma^2 S^2 W''(S) + (r - q) S W'(S) - r W(S)$, confirming the factor
$S$ in the drift term $(r - q) S W'(S)$. -/
theorem tendsto_explicitSpatialDiffOp {W : ℝ → ℝ} {S : ℝ} (hW : ContDiffAt ℝ 2 W S)
    (r q σ : ℝ) :
    Tendsto (fun dS ↦ explicitSpatialDiffOp dS r q σ S (W (S - dS)) (W S) (W (S + dS)))
      (𝓝[≠] 0)
      (𝓝 ((1 / 2) * σ ^ 2 * S ^ 2 * deriv (deriv W) S + (r - q) * S * deriv W S - r * W S)) := by
  have hW_diff : DifferentiableAt ℝ W S := hW.differentiableAt (by norm_num)
  have h2 : Tendsto
      (fun dS ↦ σ ^ 2 * S ^ 2 / (2 * dS ^ 2) * (W (S + dS) - 2 * W S + W (S - dS)))
      (𝓝[≠] 0) (𝓝 ((1 / 2) * σ ^ 2 * S ^ 2 * deriv (deriv W) S)) := by
    refine ((tendsto_centered_second_diff hW).const_mul ((1 / 2) * σ ^ 2 * S ^ 2)).congr fun dS ↦ ?_
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have h1 := (tendsto_centered_first_diff hW_diff).const_mul ((r - q) * S)
  exact ((h2.add h1).sub_const (r * W S)).congr fun dS ↦
    (explicitSpatialDiffOp_def dS r q σ S (W (S - dS)) (W S) (W (S + dS))).symm

/-- Spacetime corollary of `tendsto_explicitSpatialDiffOp`: adding
$\frac{\partial V}{\partial t}(S, t)$ to the centered spatial stencil converges as $\delta S \to 0$
($\delta S \ne 0$) to `blackScholesPDEOp r q σ V S t`. -/
theorem tendsto_explicitSpatialDiffOp_blackScholesPDEOp {V : ℝ → ℝ → ℝ} {S t : ℝ}
    (hV : ContDiffAt ℝ 2 (fun x ↦ V x t) S) (r q σ : ℝ → ℝ) :
    Tendsto (fun dS ↦ deriv (fun τ ↦ V S τ) t +
        explicitSpatialDiffOp dS (r t) (q t) (σ t) S
          (V (S - dS) t) (V S t) (V (S + dS) t))
      (𝓝[≠] 0) (𝓝 (blackScholesPDEOp r q σ V S t)) := by
  rw [blackScholesPDEOp_def]
  have h := (tendsto_explicitSpatialDiffOp hV (r t) (q t) (σ t)).const_add
    (deriv (fun τ ↦ V S τ) t)
  have heq : deriv (fun τ ↦ V S τ) t +
      ((1 / 2) * σ t ^ 2 * S ^ 2 * deriv (deriv fun x ↦ V x t) S +
        (r t - q t) * S * deriv (fun x ↦ V x t) S - r t * V S t) =
      deriv (fun τ ↦ V S τ) t +
        (1 / 2) * σ t ^ 2 * S ^ 2 * deriv (deriv fun x ↦ V x t) S +
        (r t - q t) * S * deriv (fun x ↦ V x t) S - r t * V S t := by ring
  rwa [heq] at h

/-! #### Zero-spot boundary condition at $S_0 = 0$ and non-negative off-diagonal condition -/

/-- **Equivalence of the $S_0 = 0$ boundary equation with pure discounting.** For $\delta t \ne 0$,
the boundary difference relation $\frac{V_0^{k+1} - V_0^k}{\delta t} = (r - q) \cdot 0 \cdot
\frac{V_1^k - V_0^k}{\delta S} - r V_0^k$ holds iff $V_0^{k+1} = (1 - \delta t \, r) V_0^k$,
matching the tridiagonal recurrence `explicitTridiagStep` evaluated at $S = 0$. -/
theorem zeroSpotBoundaryEq_iff {dt : ℝ} (hdt : dt ≠ 0) (dS r q VNext0 V0 V1 : ℝ) :
    ((VNext0 - V0) / dt = (r - q) * 0 * (V1 - V0) / dS - r * V0 ↔
      VNext0 = (1 - dt * r) * V0) ∧
    ∀ σ VPrev : ℝ, explicitTridiagStep dt dS r q σ 0 VPrev V0 V1 = (1 - dt * r) * V0 := by
  refine ⟨?_, fun σ VPrev ↦ explicitTridiagStep_zero_spot dt dS r q σ VPrev V0 V1⟩
  rw [div_eq_iff hdt]
  simp only [mul_zero, zero_mul, zero_div, zero_sub]
  constructor <;> intro h <;> linarith

/-- **Exact Péclet condition for non-negative off-diagonals.** For $\delta t > 0$, $\delta S > 0$,
and $S > 0$, both off-diagonal stencil entries `explicitSubDiag` and `explicitSuperDiag` are
non-negative if and only if $|r - q| \le \sigma^2 S / \delta S$. -/
theorem explicitOffDiag_nonneg_iff {dt dS S : ℝ} (hdt : 0 < dt) (hdS : 0 < dS) (hS : 0 < S)
    (r q σ : ℝ) :
    0 ≤ explicitSubDiag dt dS r q σ S ∧ 0 ≤ explicitSuperDiag dt dS r q σ S ↔
      |r - q| ≤ σ ^ 2 * S / dS := by
  have hdS_ne : dS ≠ 0 := hdS.ne'
  have hfac_pos : 0 < dt * S / (2 * dS) := by positivity
  have hsub_eq : explicitSubDiag dt dS r q σ S =
      (dt * S / (2 * dS)) * (σ ^ 2 * S / dS - (r - q)) := by
    rw [explicitSubDiag_def]
    field_simp
  have hsup_eq : explicitSuperDiag dt dS r q σ S =
      (dt * S / (2 * dS)) * (σ ^ 2 * S / dS + (r - q)) := by
    rw [explicitSuperDiag_def]
    field_simp
  rw [hsub_eq, hsup_eq, mul_nonneg_iff_of_pos_left hfac_pos, mul_nonneg_iff_of_pos_left hfac_pos,
    abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- **Existence of a spatial step enforcing non-negative off-diagonals at any positive spot.** For
any fixed spot $S > 0$ and non-zero volatility $\sigma \ne 0$, there exists $\delta S > 0$ such
that $|r - q| \le \sigma^2 S / \delta S'$ holds for every $0 < \delta S' \le \delta S$ (and in
particular at $\delta S$ itself). -/
theorem exists_dS_explicitOffDiag_nonneg {S σ : ℝ} (hS : 0 < S) (hσ : σ ≠ 0) (r q : ℝ) :
    ∃ dS > 0, |r - q| ≤ σ ^ 2 * S / dS ∧
      ∀ dS', 0 < dS' → dS' ≤ dS → |r - q| ≤ σ ^ 2 * S / dS' := by
  have hnum_pos : 0 < σ ^ 2 * S := mul_pos (sq_pos_of_ne_zero hσ) hS
  have hden_pos : 0 < |r - q| + 1 := by positivity
  refine ⟨σ ^ 2 * S / (|r - q| + 1), div_pos hnum_pos hden_pos, ?_, ?_⟩
  · rw [div_div_cancel₀ hnum_pos.ne']
    linarith
  · intro dS' hdS'_pos hdS'_le
    have h1 : |r - q| ≤ σ ^ 2 * S / (σ ^ 2 * S / (|r - q| + 1)) := by
      rw [div_div_cancel₀ hnum_pos.ne']
      linarith
    exact h1.trans (div_le_div_of_nonneg_left hnum_pos.le hdS'_pos hdS'_le)

end Papers.arxiv_2308_04629
