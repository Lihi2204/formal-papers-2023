module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, "Nonstandard finite
   difference methods preserving general quadratic Lyapunov functions", arXiv:2312.01471v1,
   https://arxiv.org/abs/2312.01471. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01471.Defs
public import PaperLib.Analysis.ODE.BarbashinKrasovskii
public import PaperLib.Dynamics.DifferenceEquation.DiscreteLyapunov
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadratic Lyapunov Preservation and Dynamic Consistency of NSFD Schemes

This module formalizes Sections 1–2 of Manh Tuan Hoang, "Nonstandard finite difference methods
preserving general quadratic Lyapunov functions" (`arXiv:2312.01471v1`,
`HoangMT_NSFD_LyapunovFunctions.tex`), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2312.01471».barbashinKrasovskii_zero`,
  `Papers.«arxiv-2312.01471».barbashinKrasovskii_eq`,
  `Papers.«arxiv-2312.01471».isGloballyAsymptoticallyStableIn_of_quadLyapunovDeriv_neg`:
  Barbashin–Krasovskii global asymptotic stability (Theorem 1.1) and its specialization to
  general diagonal-weighted quadratic Lyapunov functions.
- `Papers.«arxiv-2312.01471».discreteLyapunovDiff_nsfdStep_eq`,
  `Papers.«arxiv-2312.01471».discreteLyapunovDiff_nsfdStep_eq_div_sq`,
  `Papers.«arxiv-2312.01471».discreteLyapunovDiff_nsfdStep_neg_iff`:
  exact algebraic factorizations and sign equivalence for the one-step discrete quadratic
  Lyapunov variation of `nsfdStep`.
- `Papers.«arxiv-2312.01471».discreteLyapunovDiff_nsfdStep_lt_zero`,
  `Papers.«arxiv-2312.01471».preservesDiscreteLyapunov_nsfdStep`,
  `Papers.«arxiv-2312.01471».implicitNsfdStep_lyapunov_lt`,
  `Papers.«arxiv-2312.01471».continuous_nsfdStep`,
  `Papers.«arxiv-2312.01471».nsfd_discreteGAS_of_continuous`,
  `Papers.«arxiv-2312.01471».nsfd_discreteGAS_of_bddAbove_compact`:
  unconditional quadratic Lyapunov preservation for all step sizes $\Delta t > 0$ (Theorem 2.1)
  and dynamic consistency with respect to global asymptotic stability in both continuous-weight
  and compact-bounded-weight forms.
- `Papers.«arxiv-2312.01471».tauL_add_nonneg_ge`:
  additive construction $\tau(y) = \tau_L(y) + g(y)$ ($g \ge 0$) yielding Lyapunov preservation,
  off-equilibrium continuity, and discrete global asymptotic stability (Remark 2.1).
- `Papers.«arxiv-2312.01471».nsfd_wellDefined`,
  `Papers.«arxiv-2312.01471».nsfdStep_sub_euler_isBigO`,
  `Papers.«arxiv-2312.01471».nsfdStep_localTruncation_isBigO`,
  `Papers.«arxiv-2312.01471».nsfdTrajectory_global_convergence_order_one`,
  `Papers.«arxiv-2312.01471».nsfdTrajectory_flowOfLipschitz_convergence_order_one`:
  well-definedness, $O(h^2)$ one-step local truncation consistency, and finite-horizon $O(h)$
  first-order global convergence on compact Lyapunov-invariant sublevels (Remark 2.2).

## Source correspondence

- Theorem 1.1 (`\label{Lyapunov1}`, `\eqref{eq:2}`, L125–137):
  `barbashinKrasovskii_zero`, `barbashinKrasovskii_eq`,
  `isGloballyAsymptoticallyStableIn_of_quadLyapunovDeriv_neg`.
- Equations `\eqref{eq:12}`–`\eqref{eq:14}` (L221–247):
  `discreteLyapunovDiff_nsfdStep_eq`, `discreteLyapunovDiff_nsfdStep_eq_div_sq`,
  `discreteLyapunovDiff_nsfdStep_neg_iff`.
- Theorem 2.1 (`\label{MainTheorem1}`, L201–257) and Dynamic Consistency (L140–158):
  `discreteLyapunovDiff_nsfdStep_lt_zero`, `preservesDiscreteLyapunov_nsfdStep`,
  `implicitNsfdStep_lyapunov_lt`, `nsfd_discreteGAS_of_continuous`,
  `nsfd_discreteGAS_of_bddAbove_compact`.
- Remark 2.1 (L258–293): `tauL_add_nonneg_ge`.
- Remark 2.2 (`\label{remark2new}`, L296–298):
  `nsfd_wellDefined`, `nsfdStep_sub_euler_isBigO`, `nsfdStep_localTruncation_isBigO`,
  `nsfdTrajectory_global_convergence_order_one`.
-/

public section

namespace Papers.arxiv_2312_01471

open Asymptotics Bornology Filter Metric Set Topology
open scoped Interval NNReal

/-! ### 1. Barbashin–Krasovskii Global Asymptotic Stability (Theorem 1.1) -/

section Theorem1_1

/-- **Barbashin–Krasovskii global asymptotic stability theorem** (general center `yStar`,
norm-coercive `C¹` form): if $y^*$ is an equilibrium of continuous $f : \mathbb{R}^n \to
\mathbb{R}^n$ and $V \in C^1(\mathbb{R}^n, \mathbb{R})$ satisfies $V(y^*) = 0$, $V(y) > 0$ for
$y \neq y^*$, $\|V(y)\| \to \infty$ as $\|y\| \to \infty$, and $DV(y) f(y) < 0$ for all
$y \neq y^*$, then $y^*$ is globally asymptotically stable in `Set.univ`. -/
theorem barbashinKrasovskii_eq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {yStar : EuclideanSpace ℝ (Fin n)} (hf : Continuous f) (hf0 : IsEquilibrium f yStar)
    (hV_c1 : ContDiff ℝ 1 V) (hV0 : V yStar = 0) (hVpos : ∀ y ≠ yStar, 0 < V y)
    (hrad : Tendsto (fun y ↦ ‖V y‖) (cobounded (EuclideanSpace ℝ (Fin n))) atTop)
    (hdiss : ∀ y ≠ yStar, fderiv ℝ V y (f y) < 0) :
    ODE.IsGloballyAsymptoticallyStableIn f univ yStar :=
  ODE.isGloballyAsymptoticallyStableIn_univ_of_lyapunov hf (isEquilibrium_iff.mp hf0)
    (fun _ ↦ (hV_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt)
    (hV_c1.continuous_fderiv one_ne_zero) hV0 hVpos hrad hdiss

/-- **Barbashin–Krasovskii global asymptotic stability theorem** (general center `yStar`,
$V \to +\infty$ coercivity variant). -/
theorem barbashinKrasovskii_eq_of_tendsto_atTop {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {yStar : EuclideanSpace ℝ (Fin n)} (hf : Continuous f) (hf0 : IsEquilibrium f yStar)
    (hV_c1 : ContDiff ℝ 1 V) (hV0 : V yStar = 0) (hVpos : ∀ y ≠ yStar, 0 < V y)
    (hrad : Tendsto V (cobounded (EuclideanSpace ℝ (Fin n))) atTop)
    (hdiss : ∀ y ≠ yStar, fderiv ℝ V y (f y) < 0) :
    ODE.IsGloballyAsymptoticallyStableIn f univ yStar :=
  ODE.isGloballyAsymptoticallyStableIn_univ_of_contDiff_lyapunov hf (isEquilibrium_iff.mp hf0)
    hV_c1 hV0 hVpos hrad hdiss

/-- **Theorem 1.1 (`\label{Lyapunov1}`)**: Barbashin–Krasovskii global asymptotic stability at the
origin $y^* = 0$ under norm-coercive radial unboundedness $\|V(y)\| \to \infty$. -/
theorem barbashinKrasovskii_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous f) (hf0 : IsEquilibrium f 0) (hV_c1 : ContDiff ℝ 1 V) (hV0 : V 0 = 0)
    (hVpos : ∀ y ≠ 0, 0 < V y)
    (hrad : Tendsto (fun y ↦ ‖V y‖) (cobounded (EuclideanSpace ℝ (Fin n))) atTop)
    (hdiss : ∀ y ≠ 0, fderiv ℝ V y (f y) < 0) :
    ODE.IsGloballyAsymptoticallyStableIn f univ 0 :=
  barbashinKrasovskii_eq hf hf0 hV_c1 hV0 hVpos hrad hdiss

/-- **Theorem 1.1 (`\label{Lyapunov1}`)**: $V(y) \to +\infty$ radial unboundedness variant at the
origin $y^* = 0$. -/
theorem barbashinKrasovskii_zero_of_tendsto_atTop {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous f) (hf0 : IsEquilibrium f 0) (hV_c1 : ContDiff ℝ 1 V) (hV0 : V 0 = 0)
    (hVpos : ∀ y ≠ 0, 0 < V y)
    (hrad : Tendsto V (cobounded (EuclideanSpace ℝ (Fin n))) atTop)
    (hdiss : ∀ y ≠ 0, fderiv ℝ V y (f y) < 0) :
    ODE.IsGloballyAsymptoticallyStableIn f univ 0 :=
  barbashinKrasovskii_eq_of_tendsto_atTop hf hf0 hV_c1 hV0 hVpos hrad hdiss

/-- Specialization of Barbashin–Krasovskii global asymptotic stability to the general quadratic
Lyapunov function `quadLyapunov α yStar`: if $f$ is continuous with equilibrium $y^*$,
$\alpha_i > 0$ for all $i$, and $\dot{V}_{\mathrm{QLF}}(y) < 0$ for all $y \neq y^*$, then
$y^*$ is globally asymptotically stable in `Set.univ`. -/
theorem isGloballyAsymptoticallyStableIn_of_quadLyapunovDeriv_neg {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : Fin n → ℝ}
    {yStar : EuclideanSpace ℝ (Fin n)} (hf : Continuous f) (hf0 : IsEquilibrium f yStar)
    (hα : ∀ i : Fin n, 0 < α i)
    (hdiss : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → quadLyapunovDeriv α yStar f y < 0) :
    ODE.IsGloballyAsymptoticallyStableIn f univ yStar := by
  refine barbashinKrasovskii_eq hf hf0 (contDiff_one_quadLyapunov α yStar)
    (quadLyapunov_self α yStar) (fun _ hne ↦ quadLyapunov_pos_of_ne hα hne)
    (tendsto_norm_quadLyapunov_cobounded hα yStar) fun y hne ↦ ?_
  rw [fderiv_quadLyapunov_apply]
  exact hdiss y hne

end Theorem1_1

/-! ### 2. Discrete Lyapunov Variation Identities (`\eqref{eq:12}`–`\eqref{eq:14}`) -/

section DiscreteVariation

/-- Exact quadratic Lyapunov variation identity (`\eqref{eq:12}`–`\eqref{eq:13}`) for `nsfdStep`
when $1 + \phi(\Delta t)\tau(y) \neq 0$:
$$\Delta V_{\mathrm{QLF}}(y) = \frac{\phi(\Delta t)}{1 + \phi(\Delta t)\tau(y)}
  \left(\dot{V}_{\mathrm{QLF}}(y) + \frac{\phi(\Delta t)}{1 + \phi(\Delta t)\tau(y)}
  \sum_{i=1}^n \alpha_i f_i(y)^2\right).$$ -/
theorem discreteLyapunovDiff_nsfdStep_eq {n : ℕ} (α : Fin n → ℝ)
    (yStar : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → ℝ) (τ : EuclideanSpace ℝ (Fin n) → ℝ) (Δt : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (hden : 1 + φ Δt * τ y ≠ 0) :
    discreteLyapunovDiff (quadLyapunov α yStar) (nsfdStep f φ τ) Δt y =
      (φ Δt / (1 + φ Δt * τ y)) *
        (quadLyapunovDeriv α yStar f y +
          (φ Δt / (1 + φ Δt * τ y)) * ∑ i : Fin n, α i * (f y i) ^ 2) := by
  let c : ℝ := φ Δt / (1 + φ Δt * τ y)
  have hterm : ∀ i : Fin n,
      α i * (nsfdStep f φ τ Δt y i - yStar i) ^ 2 - α i * (y i - yStar i) ^ 2 =
        (2 * c) * (α i * (y i - yStar i) * f y i) + (c * c) * (α i * (f y i) ^ 2) := by
    intro i
    rw [nsfdStep_apply_eq_div f φ τ Δt y hden i]
    dsimp only [c]
    field_simp [hden]
    ring
  rw [discreteLyapunovDiff_apply, quadLyapunov_apply, quadLyapunov_apply,
    ← Finset.sum_sub_distrib]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [quadLyapunovDeriv_apply]
  ring

/-- Factored quadratic Lyapunov variation identity (`\eqref{eq:14}`) when
$1 + \phi(\Delta t)\tau(y) \neq 0$:
$$\Delta V_{\mathrm{QLF}}(y) = \frac{\phi(\Delta t)}{(1 + \phi(\Delta t)\tau(y))^2}
  \left(\dot{V}_{\mathrm{QLF}}(y) + \phi(\Delta t)\left(\tau(y)\dot{V}_{\mathrm{QLF}}(y)
  + \sum_{i=1}^n \alpha_i f_i(y)^2\right)\right).$$ -/
theorem discreteLyapunovDiff_nsfdStep_eq_div_sq {n : ℕ} (α : Fin n → ℝ)
    (yStar : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → ℝ) (τ : EuclideanSpace ℝ (Fin n) → ℝ) (Δt : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (hden : 1 + φ Δt * τ y ≠ 0) :
    discreteLyapunovDiff (quadLyapunov α yStar) (nsfdStep f φ τ) Δt y =
      (φ Δt / (1 + φ Δt * τ y) ^ 2) *
        (quadLyapunovDeriv α yStar f y +
          φ Δt * (τ y * quadLyapunovDeriv α yStar f y + ∑ i : Fin n, α i * (f y i) ^ 2)) := by
  rw [discreteLyapunovDiff_nsfdStep_eq α yStar f φ τ Δt y hden]
  field_simp [hden]
  ring

/-- Sign equivalence (`\eqref{eq:13}`–`\eqref{eq:14}`) for the one-step discrete quadratic
Lyapunov variation when $\phi(\Delta t) > 0$ and $\tau(y) \ge 0$. -/
theorem discreteLyapunovDiff_nsfdStep_neg_iff {n : ℕ} (α : Fin n → ℝ)
    (yStar : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → ℝ) (τ : EuclideanSpace ℝ (Fin n) → ℝ) {Δt : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hφ : 0 < φ Δt) (hτ : 0 ≤ τ y) :
    discreteLyapunovDiff (quadLyapunov α yStar) (nsfdStep f φ τ) Δt y < 0 ↔
      quadLyapunovDeriv α yStar f y +
        φ Δt * (τ y * quadLyapunovDeriv α yStar f y + ∑ i : Fin n, α i * (f y i) ^ 2) < 0 := by
  have hden_pos : 0 < 1 + φ Δt * τ y := one_add_mul_tau_pos hφ hτ
  have hpre_pos : 0 < φ Δt / (1 + φ Δt * τ y) ^ 2 := div_pos hφ (sq_pos_of_pos hden_pos)
  rw [discreteLyapunovDiff_nsfdStep_eq_div_sq α yStar f φ τ Δt y hden_pos.ne']
  constructor
  · intro h
    by_contra! hle
    exact h.not_ge (mul_nonneg hpre_pos.le hle)
  · intro h
    exact mul_neg_of_pos_of_neg hpre_pos h

end DiscreteVariation

/-! ### 3. Theorem 2.1 (`\label{MainTheorem1}`) and Dynamic Consistency -/

section Theorem2_1

private lemma tau_mul_deriv_add_sum_sq_nonpos {n : ℕ} {α : Fin n → ℝ}
    {yStar : EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {τ : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hderiv : quadLyapunovDeriv α yStar f y < 0)
    (hτ : tauL α yStar f y ≤ τ y) :
    τ y * quadLyapunovDeriv α yStar f y + ∑ i : Fin n, α i * (f y i) ^ 2 ≤ 0 := by
  have hmul : τ y * quadLyapunovDeriv α yStar f y ≤
      tauL α yStar f y * quadLyapunovDeriv α yStar f y :=
    mul_le_mul_of_nonpos_right hτ hderiv.le
  linarith [quadLyapunovDeriv_add_tauL_mul hderiv.ne]

/-- Pointwise strict decrease $\Delta V_{\mathrm{QLF}}(y) < 0$ for `nsfdStep` whenever
$\phi(\Delta t) > 0$, $\alpha_i \ge 0$, $\dot{V}_{\mathrm{QLF}}(y) < 0$, and
$\tau_L(y) \le \tau(y)$. -/
theorem discreteLyapunovDiff_nsfdStep_lt_zero {n : ℕ} {α : Fin n → ℝ}
    {yStar : EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → ℝ} {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hφ : 0 < φ Δt) (hα : ∀ i : Fin n, 0 ≤ α i)
    (hderiv : quadLyapunovDeriv α yStar f y < 0) (hτ : tauL α yStar f y ≤ τ y) :
    discreteLyapunovDiff (quadLyapunov α yStar) (nsfdStep f φ τ) Δt y < 0 := by
  have hτ_nn : 0 ≤ τ y := (tauL_nonneg_of_deriv_nonpos hα hderiv.le).trans hτ
  rw [discreteLyapunovDiff_nsfdStep_neg_iff α yStar f φ τ hφ hτ_nn]
  have hnonpos :
      φ Δt * (τ y * quadLyapunovDeriv α yStar f y + ∑ i : Fin n, α i * (f y i) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hφ.le (tau_mul_deriv_add_sum_sq_nonpos hderiv hτ)
  linarith

/-- **Theorem 2.1 (`\label{MainTheorem1}`)**: for any denominator $\phi$ positive on $(0, \infty)$
and any weight function $\tau$ satisfying $\tau(y) \ge \tau_L(y)$ for all $y \neq y^*$, the
explicit NSFD method `nsfdStep f φ τ` admits `quadLyapunov α yStar` as a discrete Lyapunov
function for all step sizes $\Delta t > 0$. -/
theorem preservesDiscreteLyapunov_nsfdStep {n : ℕ} {α : Fin n → ℝ}
    {yStar : EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → ℝ} {τ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_eq : IsEquilibrium f yStar) (hα : ∀ i : Fin n, 0 ≤ α i)
    (hderiv : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → quadLyapunovDeriv α yStar f y < 0)
    (hτ : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → tauL α yStar f y ≤ τ y)
    (hφ : ∀ Δt : ℝ, 0 < Δt → 0 < φ Δt) :
    PreservesDiscreteLyapunov (quadLyapunov α yStar) yStar (nsfdStep f φ τ) :=
  preservesDiscreteLyapunov_iff.mpr
    ⟨fun Δt _ ↦ nsfdStep_eq_self_of_isEquilibrium hf_eq φ τ Δt,
     fun Δt hΔt y hne ↦
       discreteLyapunovDiff_nsfdStep_lt_zero (hφ Δt hΔt) hα (hderiv y hne) (hτ y hne)⟩

/-- **Theorem 2.1 (`\label{MainTheorem1}`)** specialized to an admissible NSFD denominator
`NumericalAnalysis.IsNsfdDenominator φ`. -/
theorem preservesDiscreteLyapunov_nsfdStep_of_isNsfdDenominator {n : ℕ} {α : Fin n → ℝ}
    {yStar : EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → ℝ} {τ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_eq : IsEquilibrium f yStar) (hα : ∀ i : Fin n, 0 ≤ α i)
    (hderiv : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → quadLyapunovDeriv α yStar f y < 0)
    (hτ : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → tauL α yStar f y ≤ τ y)
    (hφ : NumericalAnalysis.IsNsfdDenominator φ) :
    PreservesDiscreteLyapunov (quadLyapunov α yStar) yStar (nsfdStep f φ τ) :=
  preservesDiscreteLyapunov_nsfdStep hf_eq hα hderiv hτ fun _ hΔt ↦ hφ.pos hΔt

/-- **Implicit NSFD Lyapunov decrease**: every state transition `IsNsfdImplicitStep f φ τ Δt y
yNext` satisfies $V_{\mathrm{QLF}}(y_{\mathrm{next}}) < V_{\mathrm{QLF}}(y)$ whenever
$\phi(\Delta t) > 0$, $\alpha_i \ge 0$, $\dot{V}_{\mathrm{QLF}}(y) < 0$, and
$\tau_L(y) \le \tau(y)$. -/
theorem implicitNsfdStep_lyapunov_lt {n : ℕ} {α : Fin n → ℝ}
    {yStar : EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → ℝ} {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ}
    {y yNext : EuclideanSpace ℝ (Fin n)} (hφ : 0 < φ Δt) (hα : ∀ i : Fin n, 0 ≤ α i)
    (hderiv : quadLyapunovDeriv α yStar f y < 0) (hτ : tauL α yStar f y ≤ τ y)
    (hstep : IsNsfdImplicitStep f φ τ Δt y yNext) :
    quadLyapunov α yStar yNext < quadLyapunov α yStar y := by
  have hτ_nn : 0 ≤ τ y := (tauL_nonneg_of_deriv_nonpos hα hderiv.le).trans hτ
  have heq : yNext = nsfdStep f φ τ Δt y :=
    (isNsfdImplicitStep_iff_eq_nsfdStep_of_pos hφ hτ_nn).mp hstep
  have hlt := discreteLyapunovDiff_nsfdStep_lt_zero hφ hα hderiv hτ
  rw [discreteLyapunovDiff_apply] at hlt
  rw [heq]
  exact sub_neg.mp hlt

/-- Global continuity of the explicit NSFD one-step map `nsfdStep f φ τ Δt` whenever $f$ is
continuous with equilibrium $y^*$, $\phi(\Delta t) \ge 0$, $\tau \ge 0$ everywhere, and $\tau$
is continuous away from $y^*$ (allowing $\tau$ to diverge near $y^*$). -/
theorem continuous_nsfdStep {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {yStar : EuclideanSpace ℝ (Fin n)} (hf_cont : Continuous f) (hf_eq : IsEquilibrium f yStar)
    {φ : ℝ → ℝ} {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ} (hφ : 0 ≤ φ Δt)
    (hτ_nn : ∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ τ y)
    (hτ_cont : ContinuousOn τ {y : EuclideanSpace ℝ (Fin n) | y ≠ yStar}) :
    Continuous (nsfdStep f φ τ Δt) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y = yStar
  · subst hy
    exact nsfdStep_continuousAt_of_isEquilibrium hf_cont.continuousAt hf_eq hφ hτ_nn
  · have hτ_at : ContinuousAt τ y := (hτ_cont y hy).continuousAt (isOpen_ne.mem_nhds hy)
    have hden_ne : 1 + φ Δt * τ y ≠ 0 := by
      have hτy : 0 ≤ τ y := hτ_nn y
      positivity
    have hstep_eq : nsfdStep f φ τ Δt =
        fun z ↦ z + (φ Δt / (1 + φ Δt * τ z)) • f z :=
      funext (nsfdStep_eq_add_smul f φ τ Δt)
    rw [hstep_eq]
    exact continuousAt_id.add
      ((continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul hτ_at))
        hden_ne).smul hf_cont.continuousAt)

/-- **Dynamic consistency with GAS (continuous-weight form, Eq. (1.3)–(1.5))**: when $f$ is
continuous with equilibrium $y^*$, $\alpha_i > 0$, $\dot{V}_{\mathrm{QLF}}(y) < 0$ for
$y \neq y^*$, $\tau \ge 0$ everywhere, $\tau \ge \tau_L$ away from $y^*$, $\tau$ is continuous on
$\{y \neq y^*\}$, and $\phi(\Delta t) > 0$, the equilibrium $y^*$ is globally asymptotically
stable in `Set.univ` for the discrete dynamical system `nsfdStep f φ τ Δt`. -/
theorem nsfd_discreteGAS_of_continuous {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : Fin n → ℝ}
    {yStar : EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ} {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ}
    (hf_cont : Continuous f) (hf_eq : IsEquilibrium f yStar) (hα : ∀ i : Fin n, 0 < α i)
    (hderiv : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → quadLyapunovDeriv α yStar f y < 0)
    (hτ_nn : ∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ τ y)
    (hτ_ge : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → tauL α yStar f y ≤ τ y)
    (hτ_cont : ContinuousOn τ {y : EuclideanSpace ℝ (Fin n) | y ≠ yStar})
    (hφ : 0 < φ Δt) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (nsfdStep f φ τ Δt) univ yStar := by
  refine Dynamics.isDiscreteGloballyAsymptoticallyStableIn_univ_of_continuous_lyapunov
    (continuous_nsfdStep hf_cont hf_eq hφ.le hτ_nn hτ_cont)
    (continuous_quadLyapunov α yStar) (quadLyapunov_self α yStar)
    (fun _ hne ↦ quadLyapunov_pos_of_ne hα hne) (tendsto_quadLyapunov_cobounded hα yStar)
    (nsfdStep_eq_self_of_isEquilibrium hf_eq φ τ Δt) fun y hne ↦ ?_
  have hlt := discreteLyapunovDiff_nsfdStep_lt_zero hφ
    (fun i ↦ (hα i).le) (hderiv y hne) (hτ_ge y hne)
  rw [discreteLyapunovDiff_apply] at hlt
  exact sub_neg.mp hlt

/-- **Dynamic consistency with GAS (continuous-weight form)** for an admissible NSFD denominator
`NumericalAnalysis.IsNsfdDenominator φ` and any step size $\Delta t > 0$. -/
theorem nsfd_discreteGAS_of_continuous_of_isNsfdDenominator {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : Fin n → ℝ}
    {yStar : EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ} {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ}
    (hf_cont : Continuous f) (hf_eq : IsEquilibrium f yStar) (hα : ∀ i : Fin n, 0 < α i)
    (hderiv : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → quadLyapunovDeriv α yStar f y < 0)
    (hτ_nn : ∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ τ y)
    (hτ_ge : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → tauL α yStar f y ≤ τ y)
    (hτ_cont : ContinuousOn τ {y : EuclideanSpace ℝ (Fin n) | y ≠ yStar})
    (hφ : NumericalAnalysis.IsNsfdDenominator φ) (hΔt : 0 < Δt) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (nsfdStep f φ τ Δt) univ yStar :=
  nsfd_discreteGAS_of_continuous hf_cont hf_eq hα hderiv hτ_nn hτ_ge hτ_cont (hφ.pos hΔt)

/-- Convergence `nsfdTrajectory f φ τ Δt y₀ k → yStar` along every discrete orbit under the
continuous-weight hypotheses of `nsfd_discreteGAS_of_continuous`. -/
theorem tendsto_nsfdTrajectory_of_continuous {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : Fin n → ℝ}
    {yStar : EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ} {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ}
    (hf_cont : Continuous f) (hf_eq : IsEquilibrium f yStar) (hα : ∀ i : Fin n, 0 < α i)
    (hderiv : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → quadLyapunovDeriv α yStar f y < 0)
    (hτ_nn : ∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ τ y)
    (hτ_ge : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → tauL α yStar f y ≤ τ y)
    (hτ_cont : ContinuousOn τ {y : EuclideanSpace ℝ (Fin n) | y ≠ yStar})
    (hφ : 0 < φ Δt) (y₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ ↦ nsfdTrajectory f φ τ Δt y₀ k) atTop (𝓝 yStar) := by
  simpa only [nsfdTrajectory_def] using
    (nsfd_discreteGAS_of_continuous hf_cont hf_eq hα hderiv hτ_nn hτ_ge hτ_cont hφ).tendsto
      (mem_univ y₀)

private lemma continuous_quadLyapunovDeriv {n : ℕ} (α : Fin n → ℝ)
    (yStar : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : Continuous f) :
    Continuous (quadLyapunovDeriv α yStar f) := by
  rw [quadLyapunovDeriv_def]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  have hyi : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous
  have hfyi : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ f y i) :=
    hyi.comp hf_cont
  exact (continuous_const.mul (hyi.sub continuous_const)).mul hfyi

/-- **Dynamic consistency with GAS (compact-dissipation form, without continuity of $\tau$)**:
when $f$ is continuous with equilibrium $y^*$, $\alpha_i > 0$, $\dot{V}_{\mathrm{QLF}}(y) < 0$
for $y \neq y^*$, $\tau(y) \ge \tau_L(y)$ for $y \neq y^*$, $\tau$ is bounded above on every
compact set, and $\phi(\Delta t) > 0$, `yStar` is globally asymptotically stable in `Set.univ`
under `nsfdStep f φ τ Δt`. -/
theorem nsfd_discreteGAS_of_bddAbove_compact {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : Fin n → ℝ}
    {yStar : EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ} {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ}
    (hf_cont : Continuous f) (hf_eq : IsEquilibrium f yStar) (hα : ∀ i : Fin n, 0 < α i)
    (hderiv : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → quadLyapunovDeriv α yStar f y < 0)
    (hτ_ge : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → tauL α yStar f y ≤ τ y)
    (hτ_bdd : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → BddAbove (τ '' K))
    (hφ : 0 < φ Δt) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (nsfdStep f φ τ Δt) univ yStar := by
  have hdec_all : ∀ y : EuclideanSpace ℝ (Fin n),
      quadLyapunov α yStar (nsfdStep f φ τ Δt y) ≤ quadLyapunov α yStar y := fun y ↦ by
    by_cases hy : y = yStar
    · rw [hy, nsfdStep_eq_self_of_isEquilibrium hf_eq]
    · have hlt := discreteLyapunovDiff_nsfdStep_lt_zero hφ
        (fun i ↦ (hα i).le) (hderiv y hy) (hτ_ge y hy)
      rw [discreteLyapunovDiff_apply] at hlt
      exact (sub_neg.mp hlt).le
  have hstab : Dynamics.IsDiscreteLyapunovStable (nsfdStep f φ τ Δt) yStar :=
    Dynamics.isDiscreteLyapunovStable_of_tendsto_cobounded (continuous_quadLyapunov α yStar)
      (quadLyapunov_self α yStar) (fun _ hne ↦ quadLyapunov_pos_of_ne hα hne)
      (tendsto_norm_quadLyapunov_cobounded hα yStar) hdec_all
  refine ⟨hstab.isDiscreteLyapunovStableIn univ, fun y₀ _ ↦ ?_⟩
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    {z : EuclideanSpace ℝ (Fin n) | quadLyapunov α yStar z ≤ quadLyapunov α yStar y₀}
  have hK : IsCompact K :=
    ODE.isCompact_sublevel_of_tendsto_atTop (continuous_quadLyapunov α yStar)
      (tendsto_quadLyapunov_cobounded hα yStar) (quadLyapunov α yStar y₀)
  have hy₀_mem : y₀ ∈ K := show quadLyapunov α yStar y₀ ≤ quadLyapunov α yStar y₀ from le_rfl
  have hK_maps : MapsTo (nsfdStep f φ τ Δt) K K := fun z hz ↦ (hdec_all z).trans hz
  obtain ⟨M₀, hM₀⟩ := hτ_bdd K hK
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hτ_le_M : ∀ z ∈ K, τ z ≤ M := fun z hz ↦
    (hM₀ ⟨z, hz, rfl⟩).trans (le_max_left M₀ 0)
  have hM_den_pos : 0 < 1 + φ Δt * M := by positivity
  let c : ℝ := φ Δt / (1 + φ Δt * M) ^ 2
  have hc_pos : 0 < c := div_pos hφ (sq_pos_of_pos hM_den_pos)
  let W : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ -(c * quadLyapunovDeriv α yStar f z)
  have hW_cont : ContinuousOn W K :=
    (continuous_const.mul (continuous_quadLyapunovDeriv α yStar hf_cont)).neg.continuousOn
  have hW_nn : ∀ z ∈ K, 0 ≤ W z := fun z _ ↦ by
    dsimp only [W]
    by_cases hz : z = yStar
    · rw [hz, quadLyapunovDeriv_self, mul_zero, neg_zero]
    · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hc_pos.le (hderiv z hz).le)
  have hW_pos : ∀ z ∈ K, z ≠ yStar → 0 < W z := fun z _ hz ↦ by
    dsimp only [W]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hc_pos (hderiv z hz))
  have hK_sub : {x ∈ K | quadLyapunov α yStar x ≤ quadLyapunov α yStar y₀} = K := by
    ext x
    simp [K]
  have hK_sub_compact : IsCompact {x ∈ K | quadLyapunov α yStar x ≤ quadLyapunov α yStar y₀} := by
    rw [hK_sub]
    exact hK
  refine Dynamics.tendsto_iterate_of_discrete_dissipation hy₀_mem hK_maps hK_sub_compact
    (continuous_quadLyapunov α yStar).continuousOn hW_cont hW_nn hW_pos fun z hz ↦ ?_
  by_cases hzeq : z = yStar
  · subst hzeq
    rw [nsfdStep_eq_self_of_isEquilibrium hf_eq]
    dsimp only [W]
    rw [quadLyapunovDeriv_self, mul_zero, neg_zero, sub_self, neg_zero]
  · have hτz_nn : 0 ≤ τ z :=
      (tauL_nonneg_of_deriv_nonpos (fun i ↦ (hα i).le) (hderiv z hzeq).le).trans (hτ_ge z hzeq)
    have hden_pos : 0 < 1 + φ Δt * τ z := one_add_mul_tau_pos hφ hτz_nn
    have hden_le : 1 + φ Δt * τ z ≤ 1 + φ Δt * M := by
      gcongr
      exact hτ_le_M z hz
    have hden_sq_le : (1 + φ Δt * τ z) ^ 2 ≤ (1 + φ Δt * M) ^ 2 := by
      nlinarith [hden_pos, hM_den_pos]
    have hpre_le : c ≤ φ Δt / (1 + φ Δt * τ z) ^ 2 :=
      div_le_div_of_nonneg_left hφ.le (sq_pos_of_pos hden_pos) hden_sq_le
    have hdiff_le :
        quadLyapunov α yStar (nsfdStep f φ τ Δt z) - quadLyapunov α yStar z ≤
          (φ Δt / (1 + φ Δt * τ z) ^ 2) * quadLyapunovDeriv α yStar f z := by
      rw [← discreteLyapunovDiff_apply (quadLyapunov α yStar) (nsfdStep f φ τ) Δt z,
        discreteLyapunovDiff_nsfdStep_eq_div_sq α yStar f φ τ Δt z hden_pos.ne']
      have hterm :
          φ Δt * (τ z * quadLyapunovDeriv α yStar f z + ∑ i : Fin n, α i * (f z i) ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hφ.le
          (tau_mul_deriv_add_sum_sq_nonpos (hderiv z hzeq) (hτ_ge z hzeq))
      have hmul :
          quadLyapunovDeriv α yStar f z +
              φ Δt * (τ z * quadLyapunovDeriv α yStar f z + ∑ i : Fin n, α i * (f z i) ^ 2) ≤
            quadLyapunovDeriv α yStar f z := by linarith
      exact mul_le_mul_of_nonneg_left hmul (div_nonneg hφ.le (sq_nonneg _))
    have hrate_le :
        (φ Δt / (1 + φ Δt * τ z) ^ 2) * quadLyapunovDeriv α yStar f z ≤
          c * quadLyapunovDeriv α yStar f z :=
      mul_le_mul_of_nonpos_right hpre_le (hderiv z hzeq).le
    calc
      quadLyapunov α yStar (nsfdStep f φ τ Δt z) - quadLyapunov α yStar z
          ≤ (φ Δt / (1 + φ Δt * τ z) ^ 2) * quadLyapunovDeriv α yStar f z := hdiff_le
      _ ≤ c * quadLyapunovDeriv α yStar f z := hrate_le
      _ = -W z := by dsimp only [W]; ring

/-- Compact-dissipation dynamic consistency with GAS for an admissible NSFD denominator
`NumericalAnalysis.IsNsfdDenominator φ` and any $\Delta t > 0$. -/
theorem nsfd_discreteGAS_of_bddAbove_compact_of_isNsfdDenominator {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : Fin n → ℝ}
    {yStar : EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ} {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ}
    (hf_cont : Continuous f) (hf_eq : IsEquilibrium f yStar) (hα : ∀ i : Fin n, 0 < α i)
    (hderiv : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → quadLyapunovDeriv α yStar f y < 0)
    (hτ_ge : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → tauL α yStar f y ≤ τ y)
    (hτ_bdd : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → BddAbove (τ '' K))
    (hφ : NumericalAnalysis.IsNsfdDenominator φ) (hΔt : 0 < Δt) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (nsfdStep f φ τ Δt) univ yStar :=
  nsfd_discreteGAS_of_bddAbove_compact hf_cont hf_eq hα hderiv hτ_ge hτ_bdd (hφ.pos hΔt)

/-- Convergence `nsfdTrajectory f φ τ Δt y₀ k → yStar` along every discrete orbit under the
compact-bounded-weight hypotheses of `nsfd_discreteGAS_of_bddAbove_compact`. -/
theorem tendsto_nsfdTrajectory_of_bddAbove_compact {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : Fin n → ℝ}
    {yStar : EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ} {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ}
    (hf_cont : Continuous f) (hf_eq : IsEquilibrium f yStar) (hα : ∀ i : Fin n, 0 < α i)
    (hderiv : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → quadLyapunovDeriv α yStar f y < 0)
    (hτ_ge : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → tauL α yStar f y ≤ τ y)
    (hτ_bdd : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → BddAbove (τ '' K))
    (hφ : 0 < φ Δt) (y₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ ↦ nsfdTrajectory f φ τ Δt y₀ k) atTop (𝓝 yStar) := by
  simpa only [nsfdTrajectory_def] using
    (nsfd_discreteGAS_of_bddAbove_compact hf_cont hf_eq hα hderiv hτ_ge hτ_bdd hφ).tendsto
      (mem_univ y₀)

end Theorem2_1

/-! ### 4. Remark 2.1: Additive Weight Construction $\tau(y) = \tau_L(y) + g(y)$ -/

section Remark2_1

/-- Nonnegativity of $\tau(y) = \tau_L(y) + g(y)$ whenever $\alpha_i \ge 0$,
$\dot{V}_{\mathrm{QLF}}(y) < 0$ for $y \neq y^*$, and $g \ge 0$. -/
theorem tauL_add_nonneg {n : ℕ} {α : Fin n → ℝ} {yStar : EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hα : ∀ i : Fin n, 0 ≤ α i)
    (hderiv : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → quadLyapunovDeriv α yStar f y < 0)
    (hg : ∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ g y) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ tauL α yStar f y + g y :=
  add_nonneg (tauL_nonneg hα hderiv y) (hg y)

/-- Domination $\tau_L(y) \le \tau_L(y) + g(y)$ whenever $g \ge 0$. -/
theorem tauL_le_tauL_add {n : ℕ} (α : Fin n → ℝ) (yStar : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ g y) (y : EuclideanSpace ℝ (Fin n)) :
    tauL α yStar f y ≤ tauL α yStar f y + g y :=
  le_add_of_nonneg_right (hg y)

/-- Continuity of the critical weight threshold `tauL α yStar f` away from $y^*$ whenever $f$ is
continuous and $\dot{V}_{\mathrm{QLF}}(y) < 0$ on $\{y \mid y \neq y^*\}$. -/
theorem continuousOn_tauL {n : ℕ} (α : Fin n → ℝ) (yStar : EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf_cont : Continuous f)
    (hderiv : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → quadLyapunovDeriv α yStar f y < 0) :
    ContinuousOn (tauL α yStar f) {y : EuclideanSpace ℝ (Fin n) | y ≠ yStar} := by
  have hnum : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
      -(∑ i : Fin n, α i * (f y i) ^ 2)) := by
    refine (continuous_finsetSum Finset.univ fun i _ ↦ ?_).neg
    have hfi : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ f y i) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp hf_cont
    exact continuous_const.mul (hfi.pow 2)
  have hden : Continuous (quadLyapunovDeriv α yStar f) :=
    continuous_quadLyapunovDeriv α yStar hf_cont
  have heq : tauL α yStar f =
      fun y ↦ -(∑ i : Fin n, α i * (f y i) ^ 2) / quadLyapunovDeriv α yStar f y :=
    tauL_def α yStar f
  rw [heq]
  exact hnum.continuousOn.div hden.continuousOn fun y hy ↦ (hderiv y hy).ne

/-- **Remark 2.1**: setting $\tau(y) = \tau_L(y) + g(y)$ with $g(y) \ge 0$ guarantees
$\tau \ge 0$, $\tau \ge \tau_L$, unconditional discrete quadratic Lyapunov preservation for all
$\Delta t > 0$, and—when $f$ is continuous and $g$ is continuous away from $y^*$—off-equilibrium
continuity of $\tau$ and global asymptotic stability of $y^*$ for `nsfdStep f φ τ Δt`. -/
theorem tauL_add_nonneg_ge {n : ℕ} {α : Fin n → ℝ} {yStar : EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ}
    (hf_cont : Continuous f) (hf_eq : IsEquilibrium f yStar) (hα : ∀ i : Fin n, 0 < α i)
    (hderiv : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → quadLyapunovDeriv α yStar f y < 0)
    (hg_nn : ∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ g y)
    (hg_cont : ContinuousOn g {y : EuclideanSpace ℝ (Fin n) | y ≠ yStar})
    (hφ : ∀ h : ℝ, 0 < h → 0 < φ h) (hΔt : 0 < Δt) :
    let τ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ tauL α yStar f y + g y
    (∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ τ y) ∧
      (∀ y : EuclideanSpace ℝ (Fin n), tauL α yStar f y ≤ τ y) ∧
      PreservesDiscreteLyapunov (quadLyapunov α yStar) yStar (nsfdStep f φ τ) ∧
      ContinuousOn τ {y : EuclideanSpace ℝ (Fin n) | y ≠ yStar} ∧
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (nsfdStep f φ τ Δt) univ yStar := by
  intro τ
  have hτ_nn : ∀ y, 0 ≤ τ y := tauL_add_nonneg (fun i ↦ (hα i).le) hderiv hg_nn
  have hτ_ge : ∀ y, tauL α yStar f y ≤ τ y := tauL_le_tauL_add α yStar f hg_nn
  have hpres : PreservesDiscreteLyapunov (quadLyapunov α yStar) yStar (nsfdStep f φ τ) :=
    preservesDiscreteLyapunov_nsfdStep hf_eq (fun i ↦ (hα i).le) hderiv (fun y _ ↦ hτ_ge y) hφ
  have hτ_cont : ContinuousOn τ {y : EuclideanSpace ℝ (Fin n) | y ≠ yStar} :=
    (continuousOn_tauL α yStar hf_cont hderiv).add hg_cont
  have hgas : Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (nsfdStep f φ τ Δt) univ yStar :=
    nsfd_discreteGAS_of_continuous hf_cont hf_eq hα hderiv hτ_nn (fun y _ ↦ hτ_ge y) hτ_cont
      (hφ Δt hΔt)
  exact ⟨hτ_nn, hτ_ge, hpres, hτ_cont, hgas⟩

end Remark2_1

/-! ### 5. Remark 2.2 (`\label{remark2new}`): Well-Definedness & Order-One Convergence -/

section Remark2_2

/-- **Well-definedness (Remark 2.2)**: for $\phi(\Delta t) > 0$ and $\tau(y) \ge 0$, the implicit
NSFD equation `IsNsfdImplicitStep f φ τ Δt y yNext` admits a unique solution `yNext` (namely
`nsfdStep f φ τ Δt y`). -/
theorem nsfd_wellDefined {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (φ : ℝ → ℝ)
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) {Δt : ℝ} (y : EuclideanSpace ℝ (Fin n))
    (hφ : 0 < φ Δt) (hτ : 0 ≤ τ y) :
    ∃! yNext : EuclideanSpace ℝ (Fin n), IsNsfdImplicitStep f φ τ Δt y yNext :=
  ⟨nsfdStep f φ τ Δt y,
    isNsfdImplicitStep_nsfdStep f φ τ hφ.ne' (one_add_mul_tau_pos hφ hτ).ne',
    fun _ hyNext ↦ (isNsfdImplicitStep_iff_eq_nsfdStep_of_pos hφ hτ).mp hyNext⟩

/-- Well-definedness of the implicit NSFD step for an admissible denominator
`NumericalAnalysis.IsNsfdDenominator φ` at any $\Delta t > 0$ and $\tau(y) \ge 0$. -/
theorem nsfd_wellDefined_of_isNsfdDenominator {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {φ : ℝ → ℝ}
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) {Δt : ℝ} (y : EuclideanSpace ℝ (Fin n))
    (hφ : NumericalAnalysis.IsNsfdDenominator φ) (hΔt : 0 < Δt) (hτ : 0 ≤ τ y) :
    ∃! yNext : EuclideanSpace ℝ (Fin n), IsNsfdImplicitStep f φ τ Δt y yNext :=
  nsfd_wellDefined f φ τ y (hφ.pos hΔt) hτ

private lemma norm_nsfdStep_sub_euler_le_of_pos {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (φ : ℝ → ℝ)
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) {h Cφ C₁ : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hh : 0 ≤ h) (hφ_pos : 0 < φ h) (hφ_diff : |φ h - h| ≤ Cφ * h ^ 2) (hφ_le : φ h ≤ C₁ * h)
    (hτ : 0 ≤ τ y) :
    ‖nsfdStep f φ τ h y - (y + h • f y)‖ ≤ (Cφ + C₁ * τ y) * ‖f y‖ * h ^ 2 := by
  have hden_ge : 1 ≤ 1 + φ h * τ y := by linarith [mul_nonneg hφ_pos.le hτ]
  have hden_pos : 0 < 1 + φ h * τ y := by linarith
  have hsplit : nsfdStep f φ τ h y - (y + h • f y) =
      ((φ h - h - h * φ h * τ y) / (1 + φ h * τ y)) • f y := by
    rw [nsfdStep_eq_add_smul, add_sub_add_left_eq_sub, ← sub_smul]
    congr 1
    field_simp [hden_pos.ne']
    ring
  rw [hsplit, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
  calc
    |φ h - h - h * φ h * τ y| / (1 + φ h * τ y) * ‖f y‖
        ≤ |φ h - h - h * φ h * τ y| * ‖f y‖ := by
          gcongr
          exact div_le_self (abs_nonneg _) hden_ge
    _ ≤ (|φ h - h| + |h * φ h * τ y|) * ‖f y‖ := by
          gcongr
          exact abs_sub _ _
    _ = (|φ h - h| + h * φ h * τ y) * ‖f y‖ := by
          rw [abs_mul, abs_mul, abs_of_nonneg hh, abs_of_pos hφ_pos, abs_of_nonneg hτ]
    _ ≤ (Cφ * h ^ 2 + h * (C₁ * h) * τ y) * ‖f y‖ := by
          gcongr
    _ = (Cφ + C₁ * τ y) * ‖f y‖ * h ^ 2 := by ring

/-- **Second-order agreement with forward Euler**: for any admissible NSFD denominator `φ` and
$\tau(y) \ge 0$, `nsfdStep f φ τ h y - (y + h • f y) = O(h^2)` as $h \to 0^+$. -/
theorem nsfdStep_sub_euler_isBigO {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {φ : ℝ → ℝ}
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) (hφ : NumericalAnalysis.IsNsfdDenominator φ)
    {y : EuclideanSpace ℝ (Fin n)} (hτ : 0 ≤ τ y) :
    (fun h : ℝ ↦ nsfdStep f φ τ h y - (y + h • f y)) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  obtain ⟨Cφ, hCφ⟩ := isBigO_iff.mp hφ.sub_self_isBigO
  obtain ⟨C₁, hC₁⟩ := isBigO_iff.mp hφ.isBigO_self
  rw [isBigO_iff]
  refine ⟨(max Cφ 0 + max C₁ 0 * τ y) * ‖f y‖, ?_⟩
  filter_upwards [hCφ, hC₁, self_mem_nhdsWithin] with h hh_diff hh_self (hh_pos : 0 < h)
  have hdiff' : |φ h - h| ≤ max Cφ 0 * h ^ 2 := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)] at hh_diff
    exact hh_diff.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg h))
  have hself' : φ h ≤ max C₁ 0 * h := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hφ.pos hh_pos),
      abs_of_pos hh_pos] at hh_self
    exact hh_self.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh_pos.le)
  have hbound :=
    norm_nsfdStep_sub_euler_le_of_pos f φ τ hh_pos.le (hφ.pos hh_pos) hdiff' hself' hτ
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)] using hbound

/-- **First-order increment consistency**: for any admissible NSFD denominator `φ` and
$\tau(y) \ge 0$, `oneStepIncrement (nsfdStep f φ τ) h y - f y = O(h)` as $h \to 0^+$. -/
theorem nsfdStep_oneStepIncrement_sub_isBigO {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {φ : ℝ → ℝ}
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) (hφ : NumericalAnalysis.IsNsfdDenominator φ)
    {y : EuclideanSpace ℝ (Fin n)} (hτ : 0 ≤ τ y) :
    (fun h : ℝ ↦ oneStepIncrement (nsfdStep f φ τ) h y - f y) =O[𝓝[>] (0 : ℝ)]
      (fun h : ℝ ↦ h) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp (nsfdStep_sub_euler_isBigO f τ hφ hτ)
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with h hh (hh_pos : 0 < h)
  have heq : oneStepIncrement (nsfdStep f φ τ) h y - f y =
      h⁻¹ • (nsfdStep f φ τ h y - (y + h • f y)) := by
    rw [oneStepIncrement_of_ne_zero _ hh_pos.ne']
    simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hh_pos.ne', one_smul]
    abel
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh_pos)]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)] at hh
  calc
    h⁻¹ * ‖nsfdStep f φ τ h y - (y + h • f y)‖ ≤ h⁻¹ * (C * h ^ 2) :=
      mul_le_mul_of_nonneg_left hh (inv_pos.mpr hh_pos).le
    _ = C * ‖h‖ := by
      rw [Real.norm_eq_abs, abs_of_pos hh_pos]
      field_simp [hh_pos.ne']

/-- **Local truncation error and increment consistency (Remark 2.2)**: along any $C^2$ solution
$x$ solving $\dot{x}(t) = f(x(t))$ at $t$ with $\tau(x(t)) \ge 0$ and admissible NSFD denominator
$\phi$, the one-step local truncation error is $O(h^2)$ and the one-step increment defect is
$O(h)$ as $h \to 0^+$. -/
theorem nsfdStep_localTruncation_isBigO {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hφ : NumericalAnalysis.IsNsfdDenominator φ) (hτ : 0 ≤ τ (x t))
    (hode : HasDerivAt x (f (x t)) t) (hc2 : ContDiffAt ℝ 2 x t) :
    (fun h : ℝ ↦ nsfdStep f φ τ h (x t) - x (t + h)) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) ∧
      (fun h : ℝ ↦ oneStepIncrement (nsfdStep f φ τ) h (x t) - f (x t)) =O[𝓝[>] (0 : ℝ)]
        (fun h : ℝ ↦ h) := by
  refine ⟨?_, nsfdStep_oneStepIncrement_sub_isBigO f τ hφ hτ⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hc2.eventually (by decide))
  let b : ℝ := t + δ / 2
  have htb : t < b := by dsimp [b]; linarith
  have hIcc_c2 : ContDiffOn ℝ 2 x (Icc t b) := fun s hs ↦ by
    have hs_ball : s ∈ ball t δ := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      have hs2 : s ≤ t + δ / 2 := hs.2
      constructor <;> linarith [hs.1, hs2]
    exact (hδ_sub hs_ball).contDiffWithinAt
  have hrem : (fun s : ℝ ↦ x s - taylorWithinEval x 2 (Icc t b) t s) =O[𝓝[Icc t b] t]
      (fun s : ℝ ↦ (s - t) ^ 2) :=
    (taylor_isLittleO (convex_Icc t b) (left_mem_Icc.mpr htb.le) hIcc_c2).isBigO
  have hmap : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] (0 : ℝ)) (𝓝[Icc t b] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousWithinAt (fun h : ℝ ↦ t + h) (Ioi 0) 0 :=
        (continuous_const.add continuous_id).continuousWithinAt
      rw [ContinuousWithinAt, add_zero] at hcont
      exact hcont
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hδ_pos)] with h hh
      exact ⟨by linarith [hh.1], by dsimp [b]; linarith [hh.2]⟩
  have hrem_h :
      (fun h : ℝ ↦ x (t + h) - taylorWithinEval x 2 (Icc t b) t (t + h)) =O[𝓝[>] (0 : ℝ)]
        (fun h : ℝ ↦ h ^ 2) :=
    (hrem.comp_tendsto hmap).congr' EventuallyEq.rfl (by filter_upwards with h; simp)
  have hderivWithin : derivWithin x (Icc t b) t = f (x t) :=
    hode.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc htb t (left_mem_Icc.mpr htb.le))
  let v₂ : EuclideanSpace ℝ (Fin n) := (2 : ℝ)⁻¹ • iteratedDerivWithin 2 x (Icc t b) t
  have hquad : (fun h : ℝ ↦ (h ^ 2) • v₂) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
    rw [isBigO_iff]
    refine ⟨‖v₂‖, Eventually.of_forall fun h ↦ ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h), mul_comm]
  have hx_taylor : (fun h : ℝ ↦ x (t + h) - (x t + h • f (x t))) =O[𝓝[>] (0 : ℝ)]
      (fun h : ℝ ↦ h ^ 2) := by
    have hsum := hrem_h.add hquad
    refine hsum.congr' ?_ EventuallyEq.rfl
    filter_upwards with h
    have h2 : (1 + 1 : ℕ) = 2 := rfl
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    simp only [h2, Nat.factorial_zero, Nat.factorial_one, Nat.cast_zero, Nat.cast_one, zero_add,
      mul_one, inv_one, one_mul, pow_one, iteratedDerivWithin_one, add_sub_cancel_left]
    have hv₂ : ((1 + 1 : ℝ)⁻¹ * h ^ 2) • iteratedDerivWithin 2 x (Icc t b) t =
        (h ^ 2) • v₂ := by
      dsimp only [v₂]
      rw [smul_smul]
      congr 1
      ring
    rw [hderivWithin, hv₂]
    module
  have hcomb := (nsfdStep_sub_euler_isBigO f τ hφ hτ).sub hx_taylor
  refine hcomb.congr' ?_ EventuallyEq.rfl
  filter_upwards with h
  abel

private lemma gronwallEnvelope_mono {Λ s t : ℝ} (hΛ : 0 ≤ Λ) (hst : s ≤ t) :
    gronwallEnvelope Λ s ≤ gronwallEnvelope Λ t := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos
  · simpa using hst
  · rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', gronwallEnvelope_of_ne_zero hΛ_pos.ne']
    have hexp : Real.exp (Λ * s) ≤ Real.exp (Λ * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst hΛ_pos.le)
    exact div_le_div_of_nonneg_right (sub_le_sub_right hexp 1) hΛ_pos.le

private lemma mul_geom_sum_le_gronwallEnvelope' {h Λ : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (m : ℕ) :
    h * ∑ j ∈ Finset.range m, (1 + h * Λ) ^ j ≤ gronwallEnvelope Λ ((m : ℝ) * h) := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos
  · simp [mul_comm]
  · rcases hh.eq_or_lt with rfl | hh_pos
    · simp
    · rw [geom_sum_eq (by linarith [mul_pos hh_pos hΛ_pos]),
        gronwallEnvelope_of_ne_zero hΛ_pos.ne']
      have hpow : (1 + h * Λ) ^ m ≤ Real.exp (Λ * ((m : ℝ) * h)) := calc
        (1 + h * Λ) ^ m ≤ (Real.exp (h * Λ)) ^ m :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * Λ)]) m
        _ = Real.exp (Λ * ((m : ℝ) * h)) := by rw [← Real.exp_nat_mul]; ring_nf
      have hident : h * (((1 + h * Λ) ^ m - 1) / (1 + h * Λ - 1)) =
          ((1 + h * Λ) ^ m - 1) / Λ := by
        have := hh_pos.ne'
        have := hΛ_pos.ne'
        field_simp
        ring
      rw [hident]
      exact div_le_div_of_nonneg_right (by linarith) hΛ_pos.le

private lemma quadLyapunov_along_ode_nonincreasing {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : Fin n → ℝ}
    {yStar x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hderiv : ∀ y ≠ yStar, quadLyapunovDeriv α yStar f y < 0)
    (hx_sol : ODE.IsLocalForwardODESol f univ x₀ T x) :
    ∀ t ∈ Icc 0 T, quadLyapunov α yStar (x t) ≤ quadLyapunov α yStar x₀ := by
  let V : EuclideanSpace ℝ (Fin n) → ℝ := quadLyapunov α yStar
  have hV_cont : ContinuousOn (V ∘ x) (Icc 0 T) :=
    (continuous_quadLyapunov α yStar).comp_continuousOn hx_sol.continuousOn
  have hV_deriv : ∀ t ∈ interior (Icc 0 T),
      HasDerivWithinAt (V ∘ x) (quadLyapunovDeriv α yStar f (x t)) (interior (Icc 0 T)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have hxd : HasDerivWithinAt x (f (x t)) (Ioo 0 T) t :=
      (hx_sol.hasDerivWithinAt (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self
    have hVd := (hasFDerivAt_quadLyapunov α yStar (x t)).comp_hasDerivWithinAt t hxd
    have hVal : (∑ i : Fin n, (2 * α i * (x t i - yStar i)) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) (f (x t)) =
        quadLyapunovDeriv α yStar f (x t) := by
      rw [← (hasFDerivAt_quadLyapunov α yStar (x t)).fderiv, fderiv_quadLyapunov_apply]
    simpa only [interior_Icc, hVal] using hVd
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hV_cont hV_deriv
    fun t _ ↦ by
      by_cases hzt : x t = yStar
      · rw [hzt, quadLyapunovDeriv_self]
      · exact (hderiv (x t) hzt).le
  intro t ht
  calc
    V (x t) ≤ V (x 0) := hanti ⟨le_rfl, hx_sol.nonneg⟩ ht ht.1
    _ = V x₀ := by rw [hx_sol.apply_zero]

private lemma norm_nsfdStep_sub_le_on_compact {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {Lf Lτ : ℝ≥0} {Mf C₁ h₀ h : ℝ}
    (hf_lip : LipschitzOnWith Lf f K) (hf_bdd : ∀ z ∈ K, ‖f z‖ ≤ Mf)
    (hτ_nn : ∀ z ∈ K, 0 ≤ τ z) (hτ_lip : LipschitzOnWith Lτ τ K)
    (hh_pos : 0 < h) (hh_le : h ≤ h₀) (hφ_pos : 0 < φ h) (hφ_le : φ h ≤ C₁ * h)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ K) (hv : v ∈ K) :
    ‖nsfdStep f φ τ h u - nsfdStep f φ τ h v‖ ≤
      (1 + h * (C₁ * (Lf : ℝ) + C₁ ^ 2 * h₀ * (Lτ : ℝ) * Mf)) * ‖u - v‖ := by
  let cu : ℝ := φ h / (1 + φ h * τ u)
  let cv : ℝ := φ h / (1 + φ h * τ v)
  have hdu_ge : 1 ≤ 1 + φ h * τ u := by linarith [mul_nonneg hφ_pos.le (hτ_nn u hu)]
  have hdv_ge : 1 ≤ 1 + φ h * τ v := by linarith [mul_nonneg hφ_pos.le (hτ_nn v hv)]
  have hcu_le : |cu| ≤ C₁ * h := by
    rw [abs_of_nonneg (div_nonneg hφ_pos.le (by linarith))]
    exact (div_le_self hφ_pos.le hdu_ge).trans hφ_le
  have hdiff_c : |cu - cv| ≤ C₁ ^ 2 * h₀ * (Lτ : ℝ) * h * ‖u - v‖ := by
    have heq : cu - cv = φ h ^ 2 * (τ v - τ u) / ((1 + φ h * τ u) * (1 + φ h * τ v)) := by
      dsimp only [cu, cv]
      field_simp [(by linarith : 1 + φ h * τ u ≠ 0), (by linarith : 1 + φ h * τ v ≠ 0)]
      ring
    have hden_pos : 0 < (1 + φ h * τ u) * (1 + φ h * τ v) := mul_pos (by linarith) (by linarith)
    rw [heq, abs_div, abs_of_pos hden_pos]
    have hden_prod : 1 ≤ (1 + φ h * τ u) * (1 + φ h * τ v) :=
      one_le_mul_of_one_le_of_one_le hdu_ge hdv_ge
    refine (div_le_self (abs_nonneg _) hden_prod).trans ?_
    rw [abs_mul, abs_sq]
    have hτ_dist : |τ v - τ u| ≤ (Lτ : ℝ) * ‖u - v‖ := by
      have h := hτ_lip.dist_le_mul v hv u hu
      rwa [Real.dist_eq, dist_eq_norm, norm_sub_rev v u] at h
    have hφ_sq : φ h ^ 2 ≤ (C₁ * h) ^ 2 := by
      nlinarith [hφ_pos.le, hφ_le]
    have hhh₀ : h ^ 2 ≤ h₀ * h := by nlinarith [hh_pos.le, hh_le]
    calc
      φ h ^ 2 * |τ v - τ u| ≤ (C₁ * h) ^ 2 * ((Lτ : ℝ) * ‖u - v‖) :=
        mul_le_mul hφ_sq hτ_dist (abs_nonneg _) (by positivity)
      _ = C₁ ^ 2 * h ^ 2 * (Lτ : ℝ) * ‖u - v‖ := by ring
      _ ≤ C₁ ^ 2 * (h₀ * h) * (Lτ : ℝ) * ‖u - v‖ := by
          gcongr
      _ = C₁ ^ 2 * h₀ * (Lτ : ℝ) * h * ‖u - v‖ := by ring
  have hsplit : nsfdStep f φ τ h u - nsfdStep f φ τ h v =
      (u - v) + cu • (f u - f v) + (cu - cv) • f v := by
    rw [nsfdStep_eq_add_smul, nsfdStep_eq_add_smul]
    dsimp only [cu, cv]
    rw [smul_sub, sub_smul]
    abel
  have hnorm := hsplit ▸ (norm_add_le ((u - v) + cu • (f u - f v)) ((cu - cv) • f v)).trans
    (add_le_add (norm_add_le (u - v) (cu • (f u - f v))) le_rfl)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
  have hC₁_nn : 0 ≤ C₁ := by nlinarith [hφ_pos, hh_pos, hφ_le]
  have hh₀_nn : 0 ≤ h₀ := hh_pos.le.trans hh_le
  have hterm1 : |cu| * ‖f u - f v‖ ≤ h * (C₁ * (Lf : ℝ)) * ‖u - v‖ := by
    have hfu : ‖f u - f v‖ ≤ (Lf : ℝ) * ‖u - v‖ := by
      simpa only [dist_eq_norm] using hf_lip.dist_le_mul u hu v hv
    calc
      |cu| * ‖f u - f v‖ ≤ (C₁ * h) * ((Lf : ℝ) * ‖u - v‖) :=
        mul_le_mul hcu_le hfu (norm_nonneg _) (mul_nonneg hC₁_nn hh_pos.le)
      _ = h * (C₁ * (Lf : ℝ)) * ‖u - v‖ := by ring
  have hterm2 : |cu - cv| * ‖f v‖ ≤ h * (C₁ ^ 2 * h₀ * (Lτ : ℝ) * Mf) * ‖u - v‖ := by
    have hfv_nn : 0 ≤ Mf := (norm_nonneg (f v)).trans (hf_bdd v hv)
    calc
      |cu - cv| * ‖f v‖ ≤ (C₁ ^ 2 * h₀ * (Lτ : ℝ) * h * ‖u - v‖) * Mf :=
        mul_le_mul hdiff_c (hf_bdd v hv) (norm_nonneg _) (by positivity)
      _ = h * (C₁ ^ 2 * h₀ * (Lτ : ℝ) * Mf) * ‖u - v‖ := by ring
  linarith

private lemma norm_ode_sub_euler_le_on_compact {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {K : Set (EuclideanSpace ℝ (Fin n))} {Lf : ℝ≥0} {Mf T a h : ℝ}
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (f (x t)) (Icc 0 T) t)
    (hx_K : ∀ t ∈ Icc 0 T, x t ∈ K)
    (hf_lip : LipschitzOnWith Lf f K) (hf_bdd : ∀ z ∈ K, ‖f z‖ ≤ Mf)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hab : a + h ≤ T) :
    ‖x (a + h) - (x a + h • f (x a))‖ ≤ ((Lf : ℝ) * Mf / 2) * h ^ 2 := by
  have haT : a ≤ T := by linarith
  have hsub : Icc a (a + h) ⊆ Icc 0 T := fun s hs ↦ ⟨ha.trans hs.1, hs.2.trans hab⟩
  have hf_cont_seg : ContinuousOn (fun s ↦ f (x s)) (Icc a (a + h)) :=
    hf_lip.continuousOn.comp (hx_cont.mono hsub) fun s hs ↦ hx_K s (hsub hs)
  have hint_seg : IntervalIntegrable (fun s ↦ f (x s)) MeasureTheory.volume a (a + h) :=
    hf_cont_seg.intervalIntegrable_of_Icc (by linarith)
  have hderiv_seg : ∀ s ∈ Ioo a (a + h), HasDerivAt x (f (x s)) s := fun s hs ↦
    (hx_deriv s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
      (Icc_mem_nhds (ha.trans_lt hs.1) (hs.2.trans_le hab))
  have hstep_int : ∀ s ∈ Icc a (a + h), ‖x s - x a‖ ≤ Mf * (s - a) := fun s hs ↦ by
    have hsub_s : Icc a s ⊆ Icc a (a + h) := Icc_subset_Icc_right hs.2
    have hftc : ∫ u in a..s, f (x u) = x s - x a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        (hx_cont.mono (hsub_s.trans hsub))
        (fun u hu ↦ hderiv_seg u (hsub_s (Ioo_subset_Icc_self hu) |>.imp
          (fun _ ↦ by linarith [hu.1]) (fun _ ↦ by linarith [hu.2, hs.2])))
        ((hf_cont_seg.mono hsub_s).intervalIntegrable_of_Icc hs.1)
    have hnorm_u : ∀ u ∈ Ι a s, ‖f (x u)‖ ≤ Mf := fun u hu ↦ by
      rw [Set.uIoc_of_le hs.1] at hu
      exact hf_bdd (x u) (hx_K u (hsub (hsub_s ⟨hu.1.le, hu.2⟩)))
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_u
    rw [hftc, abs_of_nonneg (sub_nonneg.mpr hs.1)] at hle
    exact hle
  have hftc_ab : ∫ s in a..(a + h), f (x s) = x (a + h) - x a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
      (hx_cont.mono hsub) hderiv_seg hint_seg
  have hconst_ab : ∫ s in a..(a + h), f (x a) = h • f (x a) := by
    rw [intervalIntegral.integral_const, add_sub_cancel_left]
  have hdiff_int : x (a + h) - (x a + h • f (x a)) =
      ∫ s in a..(a + h), (f (x s) - f (x a)) := by
    rw [intervalIntegral.integral_sub hint_seg intervalIntegrable_const, hftc_ab, hconst_ab]
    abel
  have hlin_int : IntervalIntegrable (fun s : ℝ ↦ (Lf : ℝ) * Mf * (s - a))
      MeasureTheory.volume a (a + h) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a (a + h)
  have hbound : ‖∫ s in a..(a + h), (f (x s) - f (x a))‖ ≤
      ∫ s in a..(a + h), (Lf : ℝ) * Mf * (s - a) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall fun s hs ↦ ?_) hlin_int
    have hs_mem : s ∈ Icc a (a + h) := ⟨hs.1.le, hs.2⟩
    have hfx : ‖f (x s) - f (x a)‖ ≤ (Lf : ℝ) * ‖x s - x a‖ := by
      simpa only [dist_eq_norm] using
        hf_lip.dist_le_mul (x s) (hx_K s (hsub hs_mem)) (x a) (hx_K a ⟨ha, haT⟩)
    exact hfx.trans
      ((mul_le_mul_of_nonneg_left (hstep_int s hs_mem) (NNReal.coe_nonneg Lf)).trans_eq (by ring))
  have heval : ∫ s in a..(a + h), (Lf : ℝ) * Mf * (s - a) = ((Lf : ℝ) * Mf / 2) * h ^ 2 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u), integral_id,
      sub_self, add_sub_cancel_left, zero_pow two_ne_zero, sub_zero]
    ring
  rw [hdiff_int]
  exact hbound.trans_eq heval

/-- **Sharp Grönwall-envelope finite-horizon order-one convergence (Remark 2.2)** on a compact
Lyapunov-invariant sublevel `K = {z | quadLyapunov α yStar z ≤ quadLyapunov α yStar x₀}`: without
requiring global Lipschitz continuity or global boundedness of $f$, for any locally Lipschitz
vector field $f$ (e.g. polynomial ODEs) and weight $\tau \ge \tau_L$ that is nonnegative and
Lipschitz on $K$, there exist $h_0 > 0$, $\Lambda \ge 0$, and $C_{\mathrm{loc}} \ge 0$ such that
for all $h \in (0, h_0]$ and $m h \le T$,
$$\|y^m - x(mh)\| \le C_{\mathrm{loc}}\, h\, \psi_\Lambda(m h).$$ -/
theorem norm_nsfdTrajectory_sub_le_gronwallEnvelope {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {α : Fin n → ℝ}
    {yStar x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : NumericalAnalysis.IsNsfdDenominator φ) (hf_eq : IsEquilibrium f yStar)
    (hα : ∀ i : Fin n, 0 < α i)
    (hderiv : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → quadLyapunovDeriv α yStar f y < 0)
    (hf_lip : LocallyLipschitzOn univ f)
    (hτ_ge : ∀ y ∈ {z : EuclideanSpace ℝ (Fin n) |
        quadLyapunov α yStar z ≤ quadLyapunov α yStar x₀},
      y ≠ yStar → tauL α yStar f y ≤ τ y)
    (hτ_nn : ∀ y ∈ {z : EuclideanSpace ℝ (Fin n) |
        quadLyapunov α yStar z ≤ quadLyapunov α yStar x₀}, 0 ≤ τ y)
    (hτ_lip : ∃ Lτ : ℝ≥0, LipschitzOnWith Lτ τ
      {z : EuclideanSpace ℝ (Fin n) | quadLyapunov α yStar z ≤ quadLyapunov α yStar x₀})
    (hx_sol : ODE.IsLocalForwardODESol f univ x₀ T x) :
    ∃ h₀ > 0, ∃ Λ ≥ 0, ∃ C_loc ≥ 0, ∀ h ∈ Ioc (0 : ℝ) h₀, ∀ m : ℕ, (m : ℝ) * h ≤ T →
      ‖nsfdTrajectory f φ τ h x₀ m - x ((m : ℝ) * h)‖ ≤
        C_loc * h * gronwallEnvelope Λ ((m : ℝ) * h) := by
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    {z : EuclideanSpace ℝ (Fin n) | quadLyapunov α yStar z ≤ quadLyapunov α yStar x₀}
  have hK : IsCompact K :=
    ODE.isCompact_sublevel_of_tendsto_atTop (continuous_quadLyapunov α yStar)
      (tendsto_quadLyapunov_cobounded hα yStar) (quadLyapunov α yStar x₀)
  have hx₀_K : x₀ ∈ K := show quadLyapunov α yStar x₀ ≤ quadLyapunov α yStar x₀ from le_rfl
  have hx_K : ∀ t ∈ Icc 0 T, x t ∈ K := quadLyapunov_along_ode_nonincreasing hderiv hx_sol
  obtain ⟨Lf, hfK_lip⟩ := (hf_lip.mono (subset_univ K)).exists_lipschitzOnWith_of_compact hK
  obtain ⟨Lτ, hτK_lip⟩ := hτ_lip
  obtain ⟨Mf₀, hMf₀⟩ := hK.exists_bound_of_continuousOn hfK_lip.continuousOn
  let Mf : ℝ := max Mf₀ 0
  have hMf_nn : 0 ≤ Mf := le_max_right Mf₀ 0
  have hfK_bdd : ∀ z ∈ K, ‖f z‖ ≤ Mf := fun z hz ↦ (hMf₀ z hz).trans (le_max_left Mf₀ 0)
  obtain ⟨Mτ₀, hMτ₀⟩ := hK.exists_bound_of_continuousOn hτK_lip.continuousOn
  let Mτ : ℝ := max Mτ₀ 0
  have hMτ_nn : 0 ≤ Mτ := le_max_right Mτ₀ 0
  have hτK_bdd : ∀ z ∈ K, τ z ≤ Mτ := fun z hz ↦
    (le_abs_self (τ z)).trans ((hMτ₀ z hz).trans (le_max_left Mτ₀ 0))
  obtain ⟨Cφ₀, hCφ₀⟩ := isBigO_iff.mp hφ.sub_self_isBigO
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.mem_nhdsWithin_iff.mp hCφ₀
  let Cφ : ℝ := max Cφ₀ 0
  have hCφ_nn : 0 ≤ Cφ := le_max_right Cφ₀ 0
  let C₁ : ℝ := 1 + Cφ
  have hC₁_nn : 0 ≤ C₁ := by positivity
  let h₀ : ℝ := min (δ₁ / 2) 1
  have hh₀_pos : 0 < h₀ := lt_min (half_pos hδ₁_pos) zero_lt_one
  have hφ_bounds : ∀ h ∈ Ioc (0 : ℝ) h₀,
      |φ h - h| ≤ Cφ * h ^ 2 ∧ φ h ≤ C₁ * h := fun h hh ↦ by
    have hh_mem : h ∈ ball (0 : ℝ) δ₁ ∩ Ioi (0 : ℝ) := by
      refine ⟨?_, hh.1⟩
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh.1]
      exact lt_of_le_of_lt (hh.2.trans (min_le_left _ _)) (half_lt_self hδ₁_pos)
    have hsub : ‖φ h - h‖ ≤ Cφ₀ * ‖h ^ 2‖ := hδ₁_ball hh_mem
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)] at hsub
    have hdiff : |φ h - h| ≤ Cφ * h ^ 2 :=
      hsub.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg h))
    have hh_le_one : h ≤ 1 := hh.2.trans (min_le_right _ _)
    have hφ_ub : φ h ≤ C₁ * h := by
      have h1 : φ h - h ≤ Cφ * h ^ 2 := (le_abs_self _).trans hdiff
      have hsq : h ^ 2 ≤ h := by nlinarith [hh.1.le, hh_le_one]
      have h2 : Cφ * h ^ 2 ≤ Cφ * h := mul_le_mul_of_nonneg_left hsq hCφ_nn
      dsimp only [C₁]
      linarith
    exact ⟨hdiff, hφ_ub⟩
  let Λ : ℝ := C₁ * (Lf : ℝ) + C₁ ^ 2 * h₀ * (Lτ : ℝ) * Mf
  have hΛ_nn : 0 ≤ Λ := by positivity
  let C_loc : ℝ := (Cφ + C₁ * Mτ) * Mf + (Lf : ℝ) * Mf / 2
  have hC_loc_nn : 0 ≤ C_loc := by positivity
  refine ⟨h₀, hh₀_pos, Λ, hΛ_nn, C_loc, hC_loc_nn, fun h hh m hmT ↦ ?_⟩
  have hh_nn : 0 ≤ h := hh.1.le
  have hK_inv : ∀ k : ℕ, nsfdTrajectory f φ τ h x₀ k ∈ K := by
    intro k
    induction k with
    | zero => simpa only [nsfdTrajectory_zero] using hx₀_K
    | succ k ih =>
      rw [nsfdTrajectory_succ]
      by_cases hzeq : nsfdTrajectory f φ τ h x₀ k = yStar
      · rw [hzeq, nsfdStep_eq_self_of_isEquilibrium hf_eq]
        dsimp only [K]
        rw [mem_ofPred_eq, quadLyapunov_self]
        exact quadLyapunov_nonneg (fun i ↦ (hα i).le) yStar x₀
      · have hlt := discreteLyapunovDiff_nsfdStep_lt_zero (hφ.pos hh.1)
          (fun i ↦ (hα i).le) (hderiv _ hzeq) (hτ_ge _ ih hzeq)
        rw [discreteLyapunovDiff_apply] at hlt
        exact (sub_neg.mp hlt).le.trans ih
  have hgeom : ∀ k : ℕ, (k : ℝ) * h ≤ T →
      ‖nsfdTrajectory f φ τ h x₀ k - x ((k : ℝ) * h)‖ ≤
        C_loc * h ^ 2 * ∑ j ∈ Finset.range k, (1 + h * Λ) ^ j := by
    intro k hkT
    induction k with
    | zero => simp [hx_sol.apply_zero]
    | succ k ih =>
      have hk_le : (k : ℝ) * h ≤ T := by
        have h1 : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by
          push_cast
          nlinarith [hh_nn]
        exact h1.trans hkT
      have hkh1 : (k : ℝ) * h + h ≤ T := by
        simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hkT
      have hih := ih hk_le
      have hx_kh_K : x ((k : ℝ) * h) ∈ K := hx_K _ ⟨mul_nonneg (Nat.cast_nonneg k) hh_nn, hk_le⟩
      have hstab :
          ‖nsfdStep f φ τ h (nsfdTrajectory f φ τ h x₀ k) - nsfdStep f φ τ h (x ((k : ℝ) * h))‖ ≤
            (1 + h * Λ) * ‖nsfdTrajectory f φ τ h x₀ k - x ((k : ℝ) * h)‖ :=
        norm_nsfdStep_sub_le_on_compact hfK_lip hfK_bdd hτ_nn hτK_lip hh.1 hh.2
          (hφ.pos hh.1) (hφ_bounds h hh).2 (hK_inv k) hx_kh_K
      have hloc_nsfd :
          ‖nsfdStep f φ τ h (x ((k : ℝ) * h)) - (x ((k : ℝ) * h) + h • f (x ((k : ℝ) * h)))‖ ≤
            (Cφ + C₁ * Mτ) * Mf * h ^ 2 := by
        have h1 := norm_nsfdStep_sub_euler_le_of_pos f φ τ hh_nn (hφ.pos hh.1)
          (hφ_bounds h hh).1 (hφ_bounds h hh).2 (hτ_nn _ hx_kh_K)
        refine h1.trans ?_
        have h2 : (Cφ + C₁ * τ (x ((k : ℝ) * h))) * ‖f (x ((k : ℝ) * h))‖ ≤
            (Cφ + C₁ * Mτ) * Mf :=
          mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hτK_bdd _ hx_kh_K) hC₁_nn))
            (hfK_bdd _ hx_kh_K) (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right h2 (sq_nonneg h)
      have hloc_ode :
          ‖x ((k : ℝ) * h + h) - (x ((k : ℝ) * h) + h • f (x ((k : ℝ) * h)))‖ ≤
            ((Lf : ℝ) * Mf / 2) * h ^ 2 :=
        norm_ode_sub_euler_le_on_compact hx_sol.continuousOn
          (fun t ht ↦ hx_sol.hasDerivWithinAt ht) hx_K hfK_lip hfK_bdd
          (mul_nonneg (Nat.cast_nonneg k) hh_nn) hh_nn hkh1
      have hloc : ‖nsfdStep f φ τ h (x ((k : ℝ) * h)) - x ((k : ℝ) * h + h)‖ ≤ C_loc * h ^ 2 := by
        have hsplit : nsfdStep f φ τ h (x ((k : ℝ) * h)) - x ((k : ℝ) * h + h) =
            (nsfdStep f φ τ h (x ((k : ℝ) * h)) - (x ((k : ℝ) * h) + h • f (x ((k : ℝ) * h)))) -
              (x ((k : ℝ) * h + h) - (x ((k : ℝ) * h) + h • f (x ((k : ℝ) * h)))) := by
          abel
        have htri := hsplit ▸ norm_sub_le
          (nsfdStep f φ τ h (x ((k : ℝ) * h)) - (x ((k : ℝ) * h) + h • f (x ((k : ℝ) * h))))
          (x ((k : ℝ) * h + h) - (x ((k : ℝ) * h) + h • f (x ((k : ℝ) * h))))
        dsimp only [C_loc]
        linarith
      have heq_next : ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
      rw [nsfdTrajectory_succ, heq_next]
      have hsplit_all :
          nsfdStep f φ τ h (nsfdTrajectory f φ τ h x₀ k) - x ((k : ℝ) * h + h) =
            (nsfdStep f φ τ h (nsfdTrajectory f φ τ h x₀ k) -
                nsfdStep f φ τ h (x ((k : ℝ) * h))) +
              (nsfdStep f φ τ h (x ((k : ℝ) * h)) - x ((k : ℝ) * h + h)) := by
        abel
      calc
        ‖nsfdStep f φ τ h (nsfdTrajectory f φ τ h x₀ k) - x ((k : ℝ) * h + h)‖
            ≤ ‖nsfdStep f φ τ h (nsfdTrajectory f φ τ h x₀ k) -
                  nsfdStep f φ τ h (x ((k : ℝ) * h))‖ +
                ‖nsfdStep f φ τ h (x ((k : ℝ) * h)) - x ((k : ℝ) * h + h)‖ :=
              hsplit_all ▸ norm_add_le _ _
        _ ≤ (1 + h * Λ) * ‖nsfdTrajectory f φ τ h x₀ k - x ((k : ℝ) * h)‖ + C_loc * h ^ 2 :=
              add_le_add hstab hloc
        _ ≤ (1 + h * Λ) * (C_loc * h ^ 2 * ∑ j ∈ Finset.range k, (1 + h * Λ) ^ j) +
              C_loc * h ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left hih (by positivity)) le_rfl
        _ = C_loc * h ^ 2 * ∑ j ∈ Finset.range (k + 1), (1 + h * Λ) ^ j := by
              rw [Finset.sum_range_succ']
              simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]
              ring
  calc
    ‖nsfdTrajectory f φ τ h x₀ m - x ((m : ℝ) * h)‖
        ≤ C_loc * h ^ 2 * ∑ j ∈ Finset.range m, (1 + h * Λ) ^ j := hgeom m hmT
    _ = C_loc * h * (h * ∑ j ∈ Finset.range m, (1 + h * Λ) ^ j) := by ring
    _ ≤ C_loc * h * gronwallEnvelope Λ ((m : ℝ) * h) :=
        mul_le_mul_of_nonneg_left (mul_geom_sum_le_gronwallEnvelope' hh.1.le hΛ_nn m)
          (mul_nonneg hC_loc_nn hh.1.le)

/-- **Finite-horizon order-one global convergence (Remark 2.2)** on `[0, T]` against an exact ODE
trajectory `x` on the compact Lyapunov-invariant sublevel `K`: there exist $h_0 > 0$ and
$C \ge 0$ such that $\|y^m - x(mh)\| \le C h$ for all $h \in (0, h_0]$ and $m h \le T$. -/
theorem nsfdTrajectory_global_convergence_order_one {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {α : Fin n → ℝ}
    {yStar x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : NumericalAnalysis.IsNsfdDenominator φ) (hf_eq : IsEquilibrium f yStar)
    (hα : ∀ i : Fin n, 0 < α i)
    (hderiv : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → quadLyapunovDeriv α yStar f y < 0)
    (hf_lip : LocallyLipschitzOn univ f)
    (hτ_ge : ∀ y ∈ {z : EuclideanSpace ℝ (Fin n) |
        quadLyapunov α yStar z ≤ quadLyapunov α yStar x₀},
      y ≠ yStar → tauL α yStar f y ≤ τ y)
    (hτ_nn : ∀ y ∈ {z : EuclideanSpace ℝ (Fin n) |
        quadLyapunov α yStar z ≤ quadLyapunov α yStar x₀}, 0 ≤ τ y)
    (hτ_lip : ∃ Lτ : ℝ≥0, LipschitzOnWith Lτ τ
      {z : EuclideanSpace ℝ (Fin n) | quadLyapunov α yStar z ≤ quadLyapunov α yStar x₀})
    (hx_sol : ODE.IsLocalForwardODESol f univ x₀ T x) :
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Ioc (0 : ℝ) h₀, ∀ m : ℕ, (m : ℝ) * h ≤ T →
      ‖nsfdTrajectory f φ τ h x₀ m - x ((m : ℝ) * h)‖ ≤ C * h := by
  obtain ⟨h₀, hh₀, Λ, hΛ, C_loc, hC_loc, hbound⟩ :=
    norm_nsfdTrajectory_sub_le_gronwallEnvelope hφ hf_eq hα hderiv hf_lip hτ_ge hτ_nn hτ_lip
      hx_sol
  refine ⟨h₀, hh₀, C_loc * gronwallEnvelope Λ T,
    mul_nonneg hC_loc (gronwallEnvelope_nonneg hΛ hx_sol.nonneg), fun h hh m hmT ↦ ?_⟩
  calc
    ‖nsfdTrajectory f φ τ h x₀ m - x ((m : ℝ) * h)‖
        ≤ C_loc * h * gronwallEnvelope Λ ((m : ℝ) * h) := hbound h hh m hmT
    _ ≤ C_loc * h * gronwallEnvelope Λ T :=
        mul_le_mul_of_nonneg_left (gronwallEnvelope_mono hΛ hmT) (mul_nonneg hC_loc hh.1.le)
    _ = C_loc * gronwallEnvelope Λ T * h := by ring

/-- Order-one global convergence specialization for $C^2$ vector fields `ContDiff ℝ 2 f`
(without global boundedness or global Lipschitz assumptions). -/
theorem nsfdTrajectory_global_convergence_order_one_of_contDiff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {α : Fin n → ℝ}
    {yStar x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : NumericalAnalysis.IsNsfdDenominator φ) (hf_eq : IsEquilibrium f yStar)
    (hα : ∀ i : Fin n, 0 < α i)
    (hderiv : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → quadLyapunovDeriv α yStar f y < 0)
    (hf_c2 : ContDiff ℝ 2 f)
    (hτ_ge : ∀ y ∈ {z : EuclideanSpace ℝ (Fin n) |
        quadLyapunov α yStar z ≤ quadLyapunov α yStar x₀},
      y ≠ yStar → tauL α yStar f y ≤ τ y)
    (hτ_nn : ∀ y ∈ {z : EuclideanSpace ℝ (Fin n) |
        quadLyapunov α yStar z ≤ quadLyapunov α yStar x₀}, 0 ≤ τ y)
    (hτ_lip : ∃ Lτ : ℝ≥0, LipschitzOnWith Lτ τ
      {z : EuclideanSpace ℝ (Fin n) | quadLyapunov α yStar z ≤ quadLyapunov α yStar x₀})
    (hx_sol : ODE.IsLocalForwardODESol f univ x₀ T x) :
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Ioc (0 : ℝ) h₀, ∀ m : ℕ, (m : ℝ) * h ≤ T →
      ‖nsfdTrajectory f φ τ h x₀ m - x ((m : ℝ) * h)‖ ≤ C * h :=
  nsfdTrajectory_global_convergence_order_one hφ hf_eq hα hderiv
    (hf_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).locallyLipschitz.locallyLipschitzOn
    hτ_ge hτ_nn hτ_lip hx_sol

/-- Order-one global convergence on `[0, T]` against the flow `TauCeti.flowOfLipschitz` of a
globally Lipschitz vector field. -/
theorem nsfdTrajectory_flowOfLipschitz_convergence_order_one {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Kf : ℝ≥0}
    (hf_lip : LipschitzWith Kf f) {φ : ℝ → ℝ} {τ : EuclideanSpace ℝ (Fin n) → ℝ} {α : Fin n → ℝ}
    {yStar x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    (hφ : NumericalAnalysis.IsNsfdDenominator φ) (hf_eq : IsEquilibrium f yStar)
    (hα : ∀ i : Fin n, 0 < α i)
    (hderiv : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → quadLyapunovDeriv α yStar f y < 0)
    (hτ_ge : ∀ y ∈ {z : EuclideanSpace ℝ (Fin n) |
        quadLyapunov α yStar z ≤ quadLyapunov α yStar x₀},
      y ≠ yStar → tauL α yStar f y ≤ τ y)
    (hτ_nn : ∀ y ∈ {z : EuclideanSpace ℝ (Fin n) |
        quadLyapunov α yStar z ≤ quadLyapunov α yStar x₀}, 0 ≤ τ y)
    (hτ_lip : ∃ Lτ : ℝ≥0, LipschitzOnWith Lτ τ
      {z : EuclideanSpace ℝ (Fin n) | quadLyapunov α yStar z ≤ quadLyapunov α yStar x₀}) :
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Ioc (0 : ℝ) h₀, ∀ m : ℕ, (m : ℝ) * h ≤ T →
      ‖nsfdTrajectory f φ τ h x₀ m - TauCeti.flowOfLipschitz f hf_lip ((m : ℝ) * h) x₀‖ ≤
        C * h := by
  have hx_sol : ODE.IsLocalForwardODESol f univ x₀ T
      (fun t ↦ TauCeti.flowOfLipschitz f hf_lip t x₀) :=
    ⟨hT, Flow.map_zero_apply (TauCeti.flowOfLipschitz f hf_lip) x₀, fun _ _ ↦ mem_univ _,
      fun t _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hf_lip x₀ t).hasDerivWithinAt⟩
  have hf_loc : LocallyLipschitzOn univ f := hf_lip.locallyLipschitz.locallyLipschitzOn
  have hconv := nsfdTrajectory_global_convergence_order_one hφ hf_eq hα hderiv hf_loc
    hτ_ge hτ_nn hτ_lip hx_sol
  exact hconv

end Remark2_2

end Papers.arxiv_2312_01471
