module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Henrik Nevermann, Claudius Gros,
   "Mapping dynamical systems with distributed time delays to sets of ordinary differential
   equations", arXiv:2303.14815 (v2), https://arxiv.org/abs/2303.14815, DOI:
   https://doi.org/10.1088/1751-8121/acea06. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DistributedDelay.ErlangChain
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2303_14815.HopfAsymptotics

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Integration

/-!
# Mackey–Glass Global Regime and Ensemble Zero-One Chaos Test (`arXiv:2303.14815v2`)

Formalization of the Mackey–Glass delay differential equation, its $(N + 1)$-dimensional
Erlang kernel-series ODE representation, equilibrium classification, exact Fréchet linearizations
at both equilibria $x_1^* = 0$ and $x_2^* = (\alpha / \beta - 1)^{1 / \gamma}$, universal
delay-independent instability of $x_1^* = 0$, primary Hopf stability and $1 / N$ bifurcation
scaling around $x_2^*$, global strict dissipativity for all orders $N \ge 1$, and the ensemble
cross-correlation / quadratic-distance theory of the Zero-One test for chaos from Sections 3.2 and
3.3 of Nevermann and Gros, *Mapping dynamical systems with distributed time delays to sets of
ordinary differential equations* (`arXiv:2303.14815v2`).

## Main declarations

- `Papers.arxiv_2303_14815.mackeyGlassFeedback`, `Papers.arxiv_2303_14815.mackeyGlassRHS`,
  `Papers.arxiv_2303_14815.IsMackeyGlassDDESolution`,
  `Papers.arxiv_2303_14815.mackeyGlassVectorField`,
  `Papers.arxiv_2303_14815.mackeyGlassVectorField_nonneg_of_eq_zero`,
  `Papers.arxiv_2303_14815.IsMackeyGlassKernelODESolution`,
  `Papers.arxiv_2303_14815.isMackeyGlassKernelODESolution_iff_distributedMemory`: Mackey–Glass
  feedback nonlinearity, single-delay DDE, $(N + 1)$-dimensional kernel-series vector field,
  orthant boundary nonnegativity, and bidirectional equivalence with the Erlang distributed-delay
  DDE.
- `Papers.arxiv_2303_14815.mackeyGlassPosEquilibrium`,
  `Papers.arxiv_2303_14815.mackeyGlassPosEquilibrium_benchmark`,
  `Papers.arxiv_2303_14815.mackeyGlassRHS_eq_zero_iff_of_lt`,
  `Papers.arxiv_2303_14815.mackeyGlassRHS_eq_zero_iff_of_le`,
  `Papers.arxiv_2303_14815.mackeyGlassVectorField_eq_zero_iff`: nontrivial positive fixpoint
  $x_2^* = (\alpha / \beta - 1)^{1 / \gamma}$ and complete equilibrium classification on
  $[0, \infty)$ and $[0, \infty)^{N + 1}$.
- `Papers.arxiv_2303_14815.hasDerivAt_mackeyGlassFeedback_zero`,
  `Papers.arxiv_2303_14815.hasFDerivAt_mackeyGlassVectorField_zero`,
  `Papers.arxiv_2303_14815.exists_pos_root_mackeyGlassZeroEquilibrium_dde`,
  `Papers.arxiv_2303_14815.exists_pos_eigenvalue_mackeyGlassZeroEquilibrium`: exact
  linearization at $x_1^* = 0$ and delay-independent instability across all $T \ge 0$ and all
  kernel orders $N \ge 1$.
- `Papers.arxiv_2303_14815.mackeyGlassLinearizedDelayCoeff`,
  `Papers.arxiv_2303_14815.mackeyGlassLinearizedDelayCoeff_benchmark`,
  `Papers.arxiv_2303_14815.lt_mackeyGlassLinearizedDelayCoeff_iff`,
  `Papers.arxiv_2303_14815.hasDerivAt_mackeyGlassFeedback_posEquilibrium`,
  `Papers.arxiv_2303_14815.hasFDerivAt_mackeyGlassVectorField_posEquilibrium`,
  `Papers.arxiv_2303_14815.re_neg_mackeyGlassPosEquilibrium_dde_of_lt`,
  `Papers.arxiv_2303_14815.hopfCrossing_mackeyGlassPosEquilibrium_dde`,
  `Papers.arxiv_2303_14815.abs_mackeyGlassHopfCriticalDelay_benchmark_sub_lt`,
  `Papers.arxiv_2303_14815.re_neg_mackeyGlassBenchmark_ode_of_le_two`,
  `Papers.arxiv_2303_14815.one_fourth_le_cos_pow_of_three_le`,
  `Papers.arxiv_2303_14815.re_neg_mackeyGlassBenchmark_ode_of_lt_hopfKernelDelay`,
  `Papers.arxiv_2303_14815.tendsto_mul_mackeyGlassBenchmark_hopfKernelDelay_sub`: linearization
  at $x_2^*$, Hopf threshold $\gamma > 2 \alpha / (\alpha - \beta)$, unconditional stability at
  $N = 1, 2$, and primary Hopf bifurcation and $1 / N$ asymptotics for all $N \ge 3$ at standard
  parameters $(\alpha, \beta, \gamma) = (0.2, 0.1, 10)$.
- `Papers.arxiv_2303_14815.sum_deriv_mackeyGlassVectorField`,
  `Papers.arxiv_2303_14815.trace_fderiv_mackeyGlassVectorField`,
  `Papers.arxiv_2303_14815.trace_fderiv_mackeyGlassVectorField_of_nonneg`,
  `Papers.arxiv_2303_14815.mackeyGlass_divergence_neg`,
  `Papers.arxiv_2303_14815.mackeyGlass_divergence_neg_of_nonneg`: coordinate-wise divergence
  and Fréchet trace equal to $-\beta - N^2 / T < 0$ for all $N \ge 1$ on $[0, \infty)^{N + 1}$
  (including the boundary $y_N = 0$).
- `Papers.arxiv_2303_14815.trajectoryQuadDist`,
  `Papers.arxiv_2303_14815.trajectoryCrossCorr`,
  `Papers.arxiv_2303_14815.trajectoryCrossCorr_eq_one_sub`,
  `Papers.arxiv_2303_14815.trajectoryCrossCorr_eq_one_sub_of_variance`,
  `Papers.arxiv_2303_14815.abs_trajectoryCrossCorr_le_one`,
  `Papers.arxiv_2303_14815.trajectoryQuadDist_le_four_mul_sq`,
  `Papers.arxiv_2303_14815.tendsto_trajectoryQuadDist_zero_of_fixpoint`,
  `Papers.arxiv_2303_14815.trajectoryQuadDist_limitCycle_le`,
  `Papers.arxiv_2303_14815.trajectoryCrossCorr_eq_zero_of_indepFun`,
  `Papers.arxiv_2303_14815.trajectoryQuadDist_lt_sq_iff`: ensemble quadratic distance
  $D_{12}(t)$ and cross-correlation $C_{12}(t) = 1 - D_{12}(t) / (2 s^2)$, Cauchy–Schwarz
  bounds, and the four qualitative long-term dynamical regimes.
- `Papers.arxiv_2303_14815.mackeyGlass_nonvacuity_witness`,
  `Papers.arxiv_2303_14815.trajectoryCrossCorr_nonvacuity_witness`: joint intended-domain
  non-vacuity witnesses for the Mackey–Glass benchmark parameter regime and ensemble
  cross-correlation identity.

## Source correspondence

`paper.tex` (`arXiv:2303.14815v2`):
- `\label{sec:global_regime}` (Section 3.2, lines 716–897): `\eqref{eq:mg}` and $(N + 1)$-ODE
  equivalence (`Papers.arxiv_2303_14815.mackeyGlassFeedback`,
  `Papers.arxiv_2303_14815.mackeyGlassRHS`, `Papers.arxiv_2303_14815.IsMackeyGlassDDESolution`,
  `Papers.arxiv_2303_14815.mackeyGlassVectorField`,
  `Papers.arxiv_2303_14815.IsMackeyGlassKernelODESolution`,
  `Papers.arxiv_2303_14815.isMackeyGlassKernelODESolution_iff_distributedMemory`); equilibria
  $x_1^* = 0$ and $x_2^* = (\alpha / \beta - 1)^{1 / \gamma}$
  (`Papers.arxiv_2303_14815.mackeyGlassPosEquilibrium`,
  `Papers.arxiv_2303_14815.mackeyGlassVectorField_eq_zero_iff`,
  `Papers.arxiv_2303_14815.exists_pos_root_mackeyGlassZeroEquilibrium_dde`,
  `Papers.arxiv_2303_14815.exists_pos_eigenvalue_mackeyGlassZeroEquilibrium`); linearization at
  $x_2^*$ ($b = 0.1, a = 0.4$, $T_{\mathrm{Hopf}} \approx 4.708$) and finite-$N$ Hopf / $1 / N$
  scaling (`Papers.arxiv_2303_14815.mackeyGlassLinearizedDelayCoeff`,
  `Papers.arxiv_2303_14815.hasFDerivAt_mackeyGlassVectorField_posEquilibrium`,
  `Papers.arxiv_2303_14815.abs_mackeyGlassHopfCriticalDelay_benchmark_sub_lt`,
  `Papers.arxiv_2303_14815.re_neg_mackeyGlassBenchmark_ode_of_le_two`,
  `Papers.arxiv_2303_14815.re_neg_mackeyGlassBenchmark_ode_of_lt_hopfKernelDelay`,
  `Papers.arxiv_2303_14815.tendsto_mul_mackeyGlassBenchmark_hopfKernelDelay_sub`); and strict
  dissipativity (`Papers.arxiv_2303_14815.sum_deriv_mackeyGlassVectorField`,
  `Papers.arxiv_2303_14815.trace_fderiv_mackeyGlassVectorField`,
  `Papers.arxiv_2303_14815.trace_fderiv_mackeyGlassVectorField_of_nonneg`,
  `Papers.arxiv_2303_14815.mackeyGlass_divergence_neg`,
  `Papers.arxiv_2303_14815.mackeyGlass_divergence_neg_of_nonneg`).
- Section 3.3 (`Zero-One test for chaos`, lines 899–997): `\eqref{eq:cross_correlation}`, quadratic
  distance $D_{12}(t)$, cross-correlation $C_{12}(t)$, and the four attractor regimes
  (`Papers.arxiv_2303_14815.trajectoryQuadDist`, `Papers.arxiv_2303_14815.trajectoryCrossCorr`,
  `Papers.arxiv_2303_14815.trajectoryCrossCorr_eq_one_sub`,
  `Papers.arxiv_2303_14815.abs_trajectoryCrossCorr_le_one`,
  `Papers.arxiv_2303_14815.tendsto_trajectoryQuadDist_zero_of_fixpoint`,
  `Papers.arxiv_2303_14815.trajectoryQuadDist_limitCycle_le`,
  `Papers.arxiv_2303_14815.trajectoryCrossCorr_eq_zero_of_indepFun`,
  `Papers.arxiv_2303_14815.trajectoryQuadDist_lt_sq_iff`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_14815

open Dynamics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Mackey–Glass DDE and $(N + 1)$-Dimensional Kernel-Series ODE System -/

/-- Delayed feedback nonlinearity $f(u) = \frac{\alpha u}{1 + u^\gamma}$ of the Mackey–Glass
system. -/
noncomputable def mackeyGlassFeedback (α γ u : ℝ) : ℝ := α * u / (1 + u ^ γ)

theorem mackeyGlassFeedback_def (α γ u : ℝ) :
    mackeyGlassFeedback α γ u = α * u / (1 + u ^ γ) := by rfl

/-- For $\gamma > 0$, the Mackey–Glass feedback vanishes at $u = 0$. -/
theorem mackeyGlassFeedback_zero (α : ℝ) {γ : ℝ} (hγ : 0 < γ) : mackeyGlassFeedback α γ 0 = 0 := by
  rw [mackeyGlassFeedback_def, Real.zero_rpow hγ.ne', mul_zero, add_zero, div_one]

/-- On $[0, \infty)$ with $\alpha \ge 0$, `mackeyGlassFeedback α γ u` is nonnegative. -/
theorem mackeyGlassFeedback_nonneg {α : ℝ} (hα : 0 ≤ α) (γ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ mackeyGlassFeedback α γ u := by
  rw [mackeyGlassFeedback_def]
  exact div_nonneg (mul_nonneg hα hu) (by linarith [Real.rpow_nonneg hu γ])

/-- On $(0, \infty)$ with $\alpha > 0$, `mackeyGlassFeedback α γ u` is strictly positive. -/
theorem mackeyGlassFeedback_pos {α : ℝ} (hα : 0 < α) (γ : ℝ) {u : ℝ} (hu : 0 < u) :
    0 < mackeyGlassFeedback α γ u := by
  rw [mackeyGlassFeedback_def]
  exact div_pos (mul_pos hα hu) (by linarith [Real.rpow_pos_of_pos hu γ])

/-- Instantaneous right-hand side $\frac{\alpha h}{1 + h^\gamma} - \beta x$ of the Mackey–Glass
equation with present state $x$ and delayed state $h$. -/
noncomputable def mackeyGlassRHS (α β γ x h : ℝ) : ℝ := mackeyGlassFeedback α γ h - β * x

theorem mackeyGlassRHS_def (α β γ x h : ℝ) :
    mackeyGlassRHS α β γ x h = mackeyGlassFeedback α γ h - β * x := by rfl

/-- A scalar trajectory `x : ℝ → ℝ` is a global classical solution of the single-delay
Mackey–Glass equation $\dot{x}(t) = \frac{\alpha x(t - T)}{1 + x(t - T)^\gamma} - \beta x(t)$. -/
def IsMackeyGlassDDESolution (α β γ T : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (mackeyGlassRHS α β γ (x t) (x (t - T))) t

theorem isMackeyGlassDDESolution_def (α β γ T : ℝ) (x : ℝ → ℝ) :
    IsMackeyGlassDDESolution α β γ T x =
      ∀ t : ℝ, HasDerivAt x (mackeyGlassRHS α β γ (x t) (x (t - T))) t := by rfl

@[simp, grind =] theorem isMackeyGlassDDESolution_iff {α β γ T : ℝ} {x : ℝ → ℝ} :
    IsMackeyGlassDDESolution α β γ T x ↔
      ∀ t : ℝ, HasDerivAt x (mackeyGlassRHS α β γ (x t) (x (t - T))) t := by rfl

/-- Vector field of the $(N + 1)$-dimensional Erlang kernel-series ODE approximation to the
Mackey–Glass system on $\mathbb{R}^{N + 1}$, coupling primary variable $y_0$ with auxiliary memory
stages $y_1, \dots, y_N$ at step delay $T / N$. -/
noncomputable def mackeyGlassVectorField (N : ℕ) (α β γ T : ℝ) (y : Fin (N + 1) → ℝ) :
    Fin (N + 1) → ℝ :=
  Fin.cases (mackeyGlassRHS α β γ (y 0) (y (Fin.last N)))
    (fun m ↦ (T / (N : ℝ))⁻¹ * (y m.castSucc - y m.succ))

theorem mackeyGlassVectorField_def (N : ℕ) (α β γ T : ℝ) (y : Fin (N + 1) → ℝ) :
    mackeyGlassVectorField N α β γ T y = Fin.cases (mackeyGlassRHS α β γ (y 0) (y (Fin.last N)))
      (fun m ↦ (T / (N : ℝ))⁻¹ * (y m.castSucc - y m.succ)) := by rfl

@[simp, grind =] theorem mackeyGlassVectorField_zero (N : ℕ) (α β γ T : ℝ) (y : Fin (N + 1) → ℝ) :
    mackeyGlassVectorField N α β γ T y 0 = mackeyGlassRHS α β γ (y 0) (y (Fin.last N)) := by rfl

@[simp, grind =] theorem mackeyGlassVectorField_succ (N : ℕ) (α β γ T : ℝ)
    (y : Fin (N + 1) → ℝ) (m : Fin N) :
    mackeyGlassVectorField N α β γ T y m.succ =
      (T / (N : ℝ))⁻¹ * (y m.castSucc - y m.succ) := by rfl

/-- Orthant boundary sign condition on $[0, \infty)^{N + 1}$: whenever $y \ge 0$ and $y_i = 0$,
`mackeyGlassVectorField N α β γ T y i` is nonnegative. -/
theorem mackeyGlassVectorField_nonneg_of_eq_zero {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 ≤ α)
    (β γ : ℝ) {T : ℝ} (hT : 0 < T) {y : Fin (N + 1) → ℝ} (hy : ∀ j, 0 ≤ y j)
    {i : Fin (N + 1)} (hyi : y i = 0) : 0 ≤ mackeyGlassVectorField N α β γ T y i := by
  have hτ : 0 < T / (N : ℝ) := div_pos hT (Nat.cast_pos.mpr hN)
  revert hyi; refine Fin.cases ?_ (fun m ↦ ?_) i <;> intro hi
  · rw [mackeyGlassVectorField_zero, mackeyGlassRHS_def, hi, mul_zero, sub_zero]
    exact mackeyGlassFeedback_nonneg hα γ (hy (Fin.last N))
  · rw [mackeyGlassVectorField_succ, hi, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr hτ.le) (hy m.castSucc)

/-- A family of scalar trajectories `y : Fin (N + 1) → ℝ → ℝ` is a classical global solution of
the $(N + 1)$-dimensional Mackey–Glass kernel-series ODE system. -/
def IsMackeyGlassKernelODESolution (N : ℕ) (α β γ T : ℝ) (y : Fin (N + 1) → ℝ → ℝ) : Prop :=
  ∀ j : Fin (N + 1), ∀ t : ℝ,
    HasDerivAt (y j) (mackeyGlassVectorField N α β γ T (fun k ↦ y k t) j) t

theorem isMackeyGlassKernelODESolution_def (N : ℕ) (α β γ T : ℝ) (y : Fin (N + 1) → ℝ → ℝ) :
    IsMackeyGlassKernelODESolution N α β γ T y = ∀ j : Fin (N + 1), ∀ t : ℝ,
      HasDerivAt (y j) (mackeyGlassVectorField N α β γ T (fun k ↦ y k t) j) t := by rfl

@[simp, grind =] theorem isMackeyGlassKernelODESolution_iff {N : ℕ} {α β γ T : ℝ}
    {y : Fin (N + 1) → ℝ → ℝ} : IsMackeyGlassKernelODESolution N α β γ T y ↔
      ∀ j : Fin (N + 1), ∀ t : ℝ,
        HasDerivAt (y j) (mackeyGlassVectorField N α β γ T (fun k ↦ y k t) j) t := by rfl

/-- Exact bidirectional equivalence (linear chain trick) between past-bounded solutions of the
$(N + 1)$-dimensional Mackey–Glass kernel-series ODE system and past-bounded solutions of the
distributed-delay Mackey–Glass DDE with terminal Erlang kernel $K_N^{(N, T)}$. -/
theorem isMackeyGlassKernelODESolution_iff_distributedMemory
    {N : ℕ} (hN : 1 ≤ N) {α β γ T : ℝ} (hT : 0 < T)
    {y : Fin (N + 1) → ℝ → ℝ} (hy_bdd : ∀ j : Fin (N + 1), IsBoundedOnPast (y j)) :
    IsMackeyGlassKernelODESolution N α β γ T y ↔
      (∀ t : ℝ, HasDerivAt (y 0)
        (mackeyGlassRHS α β γ (y 0 t) (distributedMemory (erlangKernel N T N) (y 0) t)) t) ∧
      ∀ m : Fin N, ∀ t : ℝ,
        y m.succ t = distributedMemory (erlangKernel N T (m.val + 1)) (y 0) t := by
  let mLast : Fin N := ⟨N - 1, by omega⟩
  have hmLast_succ : mLast.succ = Fin.last N := Fin.ext (by simp [mLast]; omega)
  have hmLast_val : mLast.val + 1 = N := by simp [mLast]; omega
  constructor
  · intro hode
    have hy0_cont : Continuous (y 0) :=
      Differentiable.continuous fun t ↦ (hode 0 t).differentiableAt
    have hmem := (forall_hasDerivAt_erlangChain_iff hN hT hy0_cont hy_bdd).mp
      fun m t ↦ by simpa [smul_eq_mul] using hode m.succ t
    refine ⟨fun t ↦ ?_, hmem⟩
    have hlast := hmem mLast t; rw [hmLast_succ, hmLast_val] at hlast
    simpa [hlast] using hode 0 t
  · rintro ⟨hd0, hmem⟩ j t
    have hy0_cont : Continuous (y 0) := Differentiable.continuous fun s ↦ (hd0 s).differentiableAt
    have hchain := (forall_hasDerivAt_erlangChain_iff hN hT hy0_cont hy_bdd).mpr hmem
    refine Fin.cases ?_ (fun m ↦ by simpa [smul_eq_mul] using hchain m t) j
    have hlast := hmem mLast t; rw [hmLast_succ, hmLast_val] at hlast
    simpa [hlast] using hd0 t

/-! ### 2. Equilibria $x_1^* = 0$ and $x_2^* = (\alpha / \beta - 1)^{1 / \gamma}$ -/

/-- Nontrivial positive equilibrium $x_2^* = (\alpha / \beta - 1)^{1 / \gamma}$ of the
Mackey–Glass system in the regime $0 < \beta < \alpha$ and $\gamma > 0$. -/
noncomputable def mackeyGlassPosEquilibrium (α β γ : ℝ) : ℝ := (α / β - 1) ^ (1 / γ)

theorem mackeyGlassPosEquilibrium_def (α β γ : ℝ) :
    mackeyGlassPosEquilibrium α β γ = (α / β - 1) ^ (1 / γ) := by rfl

/-- For $0 < \beta < \alpha$ and $\gamma > 0$, raising `mackeyGlassPosEquilibrium α β γ` to the
power $\gamma$ recovers $\alpha / \beta - 1$. -/
theorem rpow_mackeyGlassPosEquilibrium {α β γ : ℝ} (hβ : 0 < β) (hβα : β < α) (hγ : 0 < γ) :
    (mackeyGlassPosEquilibrium α β γ) ^ γ = α / β - 1 := by
  have hsub : 0 < α / β - 1 := sub_pos.mpr ((one_lt_div hβ).mpr hβα)
  rw [mackeyGlassPosEquilibrium_def, ← Real.rpow_mul hsub.le, one_div_mul_cancel hγ.ne',
    Real.rpow_one]

/-- For $0 < \beta < \alpha$ and $\gamma > 0$, the equilibrium $x_2^*$ is strictly positive. -/
theorem mackeyGlassPosEquilibrium_pos {α β γ : ℝ} (hβ : 0 < β) (hβα : β < α) (hγ : 0 < γ) :
    0 < mackeyGlassPosEquilibrium α β γ := by
  have hsub : 0 < α / β - 1 := sub_pos.mpr ((one_lt_div hβ).mpr hβα)
  refine lt_of_le_of_ne (Real.rpow_nonneg hsub.le (1 / γ)) fun hzero ↦ ?_
  have hrpow := rpow_mackeyGlassPosEquilibrium hβ hβα hγ
  rw [← hzero, Real.zero_rpow hγ.ne'] at hrpow; linarith

/-- At the standard Mackey–Glass parameters $\alpha = 0.2$, $\beta = 0.1$, $\gamma = 10$, the
positive fixpoint equals $x_2^* = 1$. -/
theorem mackeyGlassPosEquilibrium_benchmark :
    mackeyGlassPosEquilibrium (1 / 5) (1 / 10) 10 = 1 := by
  rw [mackeyGlassPosEquilibrium_def, show (1 / 5 : ℝ) / (1 / 10) - 1 = 1 by norm_num, Real.one_rpow]

/-- Equilibrium classification on $[0, \infty)$ for $0 < \beta < \alpha$ and $\gamma > 0$:
`mackeyGlassRHS α β γ x x = 0` holds if and only if $x = 0$ or $x = x_2^*$. -/
theorem mackeyGlassRHS_eq_zero_iff_of_lt {α β γ : ℝ} (hβ : 0 < β) (hβα : β < α) (hγ : 0 < γ)
    {x : ℝ} (hx : 0 ≤ x) :
    mackeyGlassRHS α β γ x x = 0 ↔ x = 0 ∨ x = mackeyGlassPosEquilibrium α β γ := by
  have hden : 0 < 1 + x ^ γ := by linarith [Real.rpow_nonneg hx γ]
  rw [mackeyGlassRHS_def, mackeyGlassFeedback_def, sub_eq_zero, div_eq_iff hden.ne']
  constructor
  · intro heq
    rcases mul_eq_zero.mp (show x * (α - β * (1 + x ^ γ)) = 0 by linarith) with rfl | hfac
    · exact Or.inl rfl
    · right
      have hpow : x ^ γ = α / β - 1 := by rw [eq_sub_iff_add_eq, eq_div_iff hβ.ne']; linarith
      calc x = x ^ (γ * (1 / γ)) := by rw [mul_one_div_cancel hγ.ne', Real.rpow_one]
        _ = (x ^ γ) ^ (1 / γ) := Real.rpow_mul hx γ (1 / γ)
        _ = mackeyGlassPosEquilibrium α β γ := by rw [hpow, mackeyGlassPosEquilibrium_def]
  · rintro (rfl | rfl)
    · ring
    · rw [rpow_mackeyGlassPosEquilibrium hβ hβα hγ]; field_simp [hβ.ne']; ring

/-- Equilibrium classification on $[0, \infty)$ for $0 < \alpha \le \beta$ and $\gamma > 0$:
the trivial equilibrium $x = 0$ is the unique nonnegative zero of `mackeyGlassRHS α β γ x x`. -/
theorem mackeyGlassRHS_eq_zero_iff_of_le {α β γ : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hγ : 0 < γ)
    {x : ℝ} (hx : 0 ≤ x) :
    mackeyGlassRHS α β γ x x = 0 ↔ x = 0 := by
  have hβ : 0 < β := hα.trans_le hαβ
  constructor
  · intro heq
    rcases hx.eq_or_lt with rfl | hx_pos
    · rfl
    · exfalso
      have hpow_pos : 0 < x ^ γ := Real.rpow_pos_of_pos hx_pos γ
      rw [mackeyGlassRHS_def, mackeyGlassFeedback_def, sub_eq_zero,
        div_eq_iff (by linarith : 1 + x ^ γ ≠ 0)] at heq
      nlinarith [show α < β * (1 + x ^ γ) by nlinarith]
  · rintro rfl
    rw [mackeyGlassRHS_def, mackeyGlassFeedback_zero α hγ, mul_zero, sub_self]

/-- Complete classification of nonnegative equilibria of the $(N + 1)$-dimensional kernel-series
vector field when $N \ge 1$, $T > 0$, $0 < \beta < \alpha$, and $\gamma > 0$. -/
theorem mackeyGlassVectorField_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) {α β γ T : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hβα : β < α) (hγ : 0 < γ)
    {y : Fin (N + 1) → ℝ} (hy : ∀ j, 0 ≤ y j) :
    mackeyGlassVectorField N α β γ T y = 0 ↔
      y = 0 ∨ y = fun _ ↦ mackeyGlassPosEquilibrium α β γ := by
  have hτ_ne : (T / (N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (div_pos hT (Nat.cast_pos.mpr hN)).ne'
  constructor
  · intro hz
    have hconst : ∀ j : Fin (N + 1), y j = y 0 := fun j ↦ by
      induction j using Fin.induction with
      | zero => rfl
      | succ m ih =>
        have hm := congrFun hz m.succ
        simp only [mackeyGlassVectorField_succ, Pi.zero_apply, mul_eq_zero] at hm
        linarith [hm.resolve_left hτ_ne]
    have h0 := congrFun hz 0
    simp only [mackeyGlassVectorField_zero, Pi.zero_apply, hconst (Fin.last N)] at h0
    rcases (mackeyGlassRHS_eq_zero_iff_of_lt hβ hβα hγ (hy 0)).mp h0 with hy0 | hy0
    · exact Or.inl (funext fun j ↦ by rw [hconst j, hy0, Pi.zero_apply])
    · exact Or.inr (funext fun j ↦ by rw [hconst j, hy0])
  · rintro (rfl | rfl) <;> ext j <;> refine Fin.cases ?_ (fun _ ↦ by simp) j
    · simp [mackeyGlassRHS_def, mackeyGlassFeedback_zero α hγ]
    · simp only [mackeyGlassVectorField_zero, Pi.zero_apply]
      exact (mackeyGlassRHS_eq_zero_iff_of_lt hβ hβα hγ
        (mackeyGlassPosEquilibrium_pos hβ hβα hγ).le).mpr (Or.inr rfl)

/-! ### 3. Linearization and Universal Instability of $x_1^* = 0$ -/

/-- Exact two-sided derivative of `mackeyGlassFeedback α γ` at $u = 0$ for every $\alpha \in
\mathbb{R}$ and every $\gamma > 0$ (including $0 < \gamma < 1$). -/
theorem hasDerivAt_mackeyGlassFeedback_zero (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (mackeyGlassFeedback α γ) α 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont : ContinuousAt (fun u : ℝ ↦ α / (1 + u ^ γ)) 0 :=
    continuousAt_const.div (continuousAt_const.add (Real.continuous_rpow_const hγ.le).continuousAt)
      (by rw [Real.zero_rpow hγ.ne']; norm_num)
  have h0 : α / (1 + (0 : ℝ) ^ γ) = α := by rw [Real.zero_rpow hγ.ne', add_zero, div_one]
  have hlim : Tendsto (fun u : ℝ ↦ α / (1 + u ^ γ)) (𝓝[≠] 0) (𝓝 α) := by
    simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
  rw [slope_def_field, mackeyGlassFeedback_zero α hγ, sub_zero, sub_zero, mackeyGlassFeedback_def]
  field_simp [hu]

private lemma hasFDerivAt_mackeyGlassVectorField_of_hasDerivAt
    {N : ℕ} (hN : 1 ≤ N) {α γ c : ℝ} (β T : ℝ) {y : Fin (N + 1) → ℝ}
    (hc : HasDerivAt (mackeyGlassFeedback α γ) c (y (Fin.last N))) :
    HasFDerivAt (mackeyGlassVectorField N α β γ T)
      (Matrix.toLin' (linearDelayJacobian N T (-c) β)).toContinuousLinearMap y := by
  let pr : Fin (N + 1) → (Fin (N + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
  have h0_ne_last : (0 : Fin (N + 1)) ≠ Fin.last N := ne_of_apply_ne Fin.val (by simp; omega)
  rw [hasFDerivAt_pi']
  refine fun i ↦ Fin.cases ?_ (fun m ↦ ?_) i
  · have hc' : HasDerivAt (mackeyGlassFeedback α γ) c (pr (Fin.last N) y) := hc
    have hcomp : HasFDerivAt (fun z : Fin (N + 1) → ℝ ↦ mackeyGlassFeedback α γ (z (Fin.last N)))
        (c • pr (Fin.last N)) y := hc'.comp_hasFDerivAt y (pr (Fin.last N)).hasFDerivAt
    have hlin0 : HasFDerivAt (fun z : Fin (N + 1) → ℝ ↦ β * z 0) (β • pr 0) y := by
      simpa [pr, smul_eq_mul] using ((pr 0).hasFDerivAt (x := y)).const_mul β
    refine (hcomp.sub hlin0).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [pr, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct]
    rw [Fintype.sum_eq_add 0 (Fin.last N) h0_ne_last fun j ⟨hj0, hjl⟩ ↦ by
      simp [linearDelayJacobian_zero_apply, hj0, hjl]]
    rw [linearDelayJacobian_zero_zero hN, linearDelayJacobian_zero_last hN]; ring
  · let L : (Fin (N + 1) → ℝ) →L[ℝ] ℝ := (T / (N : ℝ))⁻¹ • (pr m.castSucc - pr m.succ)
    refine L.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have hne : m.castSucc ≠ m.succ := ne_of_apply_ne Fin.val (by simp)
    simp only [L, pr, smul_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct]
    rw [Fintype.sum_eq_add m.castSucc m.succ hne fun j ⟨hjc, hjs⟩ ↦ by
      simp [linearDelayJacobian_succ_apply, hjc, hjs]]
    rw [linearDelayJacobian_succ_castSucc, linearDelayJacobian_succ_succ]; ring

/-- Exact Fréchet derivative of `mackeyGlassVectorField N α β γ T` at the trivial equilibrium
$0 \in \mathbb{R}^{N + 1}$: its Jacobian matrix is `linearDelayJacobian N T (-α) β`. -/
theorem hasFDerivAt_mackeyGlassVectorField_zero {N : ℕ} (hN : 1 ≤ N) (α β : ℝ)
    {γ : ℝ} (hγ : 0 < γ) (T : ℝ) :
    HasFDerivAt (mackeyGlassVectorField N α β γ T)
      (Matrix.toLin' (linearDelayJacobian N T (-α) β)).toContinuousLinearMap 0 := by
  exact hasFDerivAt_mackeyGlassVectorField_of_hasDerivAt hN β T
    (hasDerivAt_mackeyGlassFeedback_zero α hγ)

/-- Universal delay-independent instability of $x_1^* = 0$ for the single-delay Mackey–Glass DDE:
for $0 < \beta < \alpha$ and every delay $T \ge 0$, the characteristic equation at $x_1^* = 0$
admits a strictly positive real root $\mu > 0$. -/
theorem exists_pos_root_mackeyGlassZeroEquilibrium_dde {α β T : ℝ}
    (hβ : 0 < β) (hβα : β < α) (hT : 0 ≤ T) :
    ∃ μ : ℝ, 0 < μ ∧ linearDDECharFun (-α) β T (μ : ℂ) = 0 := by
  have hα : 0 < α := hβ.trans hβα
  let g : ℝ → ℝ := fun μ ↦ μ + β - α * Real.exp (-μ * T)
  have hg_cont : Continuous g := by fun_prop
  have hg0 : g 0 < 0 := by simp [g, hβα]
  have hg_end : 0 ≤ g (α - β) := by
    dsimp only [g]
    nlinarith [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith :
      -(α - β) ≤ 0) hT)]
  obtain ⟨μ, hμ_Icc, hμ_eq⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ α - β)
    hg_cont.continuousOn ⟨hg0.le, hg_end⟩
  have hμ_pos : 0 < μ :=
    lt_of_le_of_ne hμ_Icc.1 fun h0 ↦ by rw [← h0] at hμ_eq; linarith
  refine ⟨μ, hμ_pos, Complex.ext ?_ ?_⟩
  · rw [linearDDECharFun_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, Real.cos_zero, mul_one,
      Complex.zero_re]
    dsimp only [g] at hμ_eq; linarith
  · rw [linearDDECharFun_im]; simp

/-- Universal delay-independent and order-independent instability of $x_1^* = 0$ for the
$(N + 1)$-dimensional Mackey–Glass kernel-series ODE system: for $N \ge 1$, $0 < \beta < \alpha$,
and $T > 0$, the linearization at $0$ possesses a strictly positive real characteristic root
$\mu > 0$ and a nonzero real eigenvector $v \in \mathbb{R}^{N + 1}$. -/
theorem exists_pos_eigenvalue_mackeyGlassZeroEquilibrium {N : ℕ} (hN : 1 ≤ N)
    {α β T : ℝ} (hβ : 0 < β) (hβα : β < α) (hT : 0 < T) :
    ∃ μ : ℝ, 0 < μ ∧ odeCharPolyFun N T (-α) β (μ : ℂ) = 0 ∧
      ∃ v : Fin (N + 1) → ℝ, v ≠ 0 ∧ (linearDelayJacobian N T (-α) β).mulVec v = μ • v := by
  have hα : 0 < α := hβ.trans hβα
  have hτ_pos : 0 < T / (N : ℝ) := div_pos hT (Nat.cast_pos.mpr hN)
  let p : ℝ → ℝ := fun μ ↦ (β + μ) * (1 + (T / (N : ℝ)) * μ) ^ N - α
  have hp_cont : Continuous p := by fun_prop
  have hp0 : p 0 < 0 := by simp [p, hβα]
  have hp_end : 0 ≤ p (α - β) := by
    dsimp only [p]
    nlinarith [one_le_pow₀ (n := N) (show 1 ≤ 1 + (T / (N : ℝ)) * (α - β) by nlinarith)]
  obtain ⟨μ, hμ_Icc, hμ_eq⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ α - β)
    hp_cont.continuousOn ⟨hp0.le, hp_end⟩
  have hμ_pos : 0 < μ :=
    lt_of_le_of_ne hμ_Icc.1 fun h0 ↦ by rw [← h0] at hμ_eq; linarith
  have hroot : odeCharPolyFun N T (-α) β (μ : ℂ) = 0 := by
    rw [odeCharPolyFun_def]
    have hcast : ((β : ℂ) + (μ : ℂ)) * (1 + ((T / (N : ℝ) : ℝ) : ℂ) * (μ : ℂ)) ^ N +
        ((-α : ℝ) : ℂ) = ((p μ : ℝ) : ℂ) := by dsimp only [p]; push_cast; ring
    rw [hcast, hμ_eq, Complex.ofReal_zero]
  obtain ⟨w, hw_ne, hw_eig⟩ :=
    (exists_mulVec_linearDelayJacobian_eq_smul_iff hN hT (-α) β (μ : ℂ)).mpr hroot
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw_ne
  have hre_or_im : (w j₀).re ≠ 0 ∨ (w j₀).im ≠ 0 := by
    by_contra! hboth; exact hj₀ (Complex.ext hboth.1 hboth.2)
  refine ⟨μ, hμ_pos, hroot, ?_⟩
  rcases hre_or_im with hre_ne | him_ne
  · refine ⟨fun k ↦ (w k).re, fun hzero ↦ hre_ne (congrFun hzero j₀), funext fun i ↦ ?_⟩
    simpa [Matrix.mulVec, dotProduct] using congrArg Complex.re (congrFun hw_eig i)
  · refine ⟨fun k ↦ (w k).im, fun hzero ↦ him_ne (congrFun hzero j₀), funext fun i ↦ ?_⟩
    simpa [Matrix.mulVec, dotProduct] using congrArg Complex.im (congrFun hw_eig i)

/-! ### 4. Linearization Around $x_2^*$ and Hopf Bifurcation Connection -/

/-- Linearized delayed feedback coefficient $a = \beta \left(\frac{\gamma (\alpha - \beta)}{\alpha}
- 1\right)$ obtained by expanding the Mackey–Glass equation around the positive equilibrium
$x_2^*$. -/
noncomputable def mackeyGlassLinearizedDelayCoeff (α β γ : ℝ) : ℝ :=
  β * (γ * (α - β) / α - 1)

theorem mackeyGlassLinearizedDelayCoeff_def (α β γ : ℝ) :
    mackeyGlassLinearizedDelayCoeff α β γ = β * (γ * (α - β) / α - 1) := by rfl

/-- At the standard Mackey–Glass parameters $\alpha = 0.2$, $\beta = 0.1$, $\gamma = 10$, the
linearized delay coefficient equals $a = 0.4 = 2 / 5$. -/
theorem mackeyGlassLinearizedDelayCoeff_benchmark :
    mackeyGlassLinearizedDelayCoeff (1 / 5) (1 / 10) 10 = 2 / 5 := by
  rw [mackeyGlassLinearizedDelayCoeff_def]; norm_num

/-- For $0 < \beta < \alpha$, the Hopf instability regime $\beta < a$ at $x_2^*$ is equivalent to
$\gamma > \frac{2 \alpha}{\alpha - \beta}$. -/
theorem lt_mackeyGlassLinearizedDelayCoeff_iff {α β γ : ℝ} (hβ : 0 < β) (hβα : β < α) :
    β < mackeyGlassLinearizedDelayCoeff α β γ ↔ 2 * α / (α - β) < γ := by
  have hα : 0 < α := hβ.trans hβα
  have hsub : 0 < α - β := sub_pos.mpr hβα
  rw [mackeyGlassLinearizedDelayCoeff_def]
  constructor <;> intro h
  · rw [div_lt_iff₀ hsub]; exact (lt_div_iff₀ hα).mp (by nlinarith)
  · nlinarith [(lt_div_iff₀ hα).mpr ((div_lt_iff₀ hsub).mp h)]

/-- Derivative of `mackeyGlassFeedback α γ` at the positive equilibrium $x_2^*$:
$f'(x_2^*) = -\beta \left(\frac{\gamma (\alpha - \beta)}{\alpha} - 1\right)$. -/
theorem hasDerivAt_mackeyGlassFeedback_posEquilibrium {α β γ : ℝ}
    (hβ : 0 < β) (hβα : β < α) (hγ : 0 < γ) :
    HasDerivAt (mackeyGlassFeedback α γ) (-mackeyGlassLinearizedDelayCoeff α β γ)
      (mackeyGlassPosEquilibrium α β γ) := by
  have hα : 0 < α := hβ.trans hβα
  set u := mackeyGlassPosEquilibrium α β γ
  have hu_pos : 0 < u := mackeyGlassPosEquilibrium_pos hβ hβα hγ
  have hu_pow : u ^ γ = α / β - 1 := rpow_mackeyGlassPosEquilibrium hβ hβα hγ
  have h1_pow : 1 + u ^ γ = α / β := by linarith
  have hd_num : HasDerivAt (fun x : ℝ ↦ α * x) α u := by simpa using (hasDerivAt_id u).const_mul α
  have hd_den : HasDerivAt (fun x : ℝ ↦ 1 + x ^ γ) (γ * u ^ (γ - 1)) u := by
    simpa using (Real.hasDerivAt_rpow_const (x := u) (p := γ) (Or.inl hu_pos.ne')).const_add 1
  refine ((hd_num.div hd_den (by rw [h1_pow]; exact (div_pos hα hβ).ne')).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hmul_pow : u * u ^ (γ - 1) = u ^ γ := by
    rw [Real.rpow_sub_one hu_pos.ne' γ, mul_div_cancel₀ _ hu_pos.ne']
  calc (α * (1 + u ^ γ) - α * u * (γ * u ^ (γ - 1))) / (1 + u ^ γ) ^ 2
    _ = (α * (1 + u ^ γ) - α * γ * (u * u ^ (γ - 1))) / (1 + u ^ γ) ^ 2 := by ring
    _ = (α * (α / β) - α * γ * (α / β - 1)) / (α / β) ^ 2 := by rw [hmul_pow, h1_pow, hu_pow]
    _ = -mackeyGlassLinearizedDelayCoeff α β γ := by
        rw [mackeyGlassLinearizedDelayCoeff_def]; field_simp [hα.ne', hβ.ne']; ring

/-- Exact Fréchet derivative of `mackeyGlassVectorField N α β γ T` at the constant equilibrium
vector $(x_2^*, \dots, x_2^*) \in \mathbb{R}^{N + 1}$: its Jacobian is
`linearDelayJacobian N T (mackeyGlassLinearizedDelayCoeff α β γ) β`. -/
theorem hasFDerivAt_mackeyGlassVectorField_posEquilibrium {N : ℕ} (hN : 1 ≤ N)
    {α β γ : ℝ} (hβ : 0 < β) (hβα : β < α) (hγ : 0 < γ) (T : ℝ) :
    HasFDerivAt (mackeyGlassVectorField N α β γ T)
      (Matrix.toLin'
        (linearDelayJacobian N T (mackeyGlassLinearizedDelayCoeff α β γ) β)).toContinuousLinearMap
      (fun _ ↦ mackeyGlassPosEquilibrium α β γ) := by
  simpa using hasFDerivAt_mackeyGlassVectorField_of_hasDerivAt hN β T
    (y := fun _ ↦ mackeyGlassPosEquilibrium α β γ)
    (hasDerivAt_mackeyGlassFeedback_posEquilibrium hβ hβα hγ)

/-- Single-delay Hurwitz stability of $x_2^*$ in the Mackey–Glass DDE: when $0 < \beta < \alpha$,
$\gamma > \frac{2 \alpha}{\alpha - \beta}$, and $0 \le T < T_{\mathrm{Hopf}}$, every characteristic
root at $x_2^*$ has strictly negative real part. -/
theorem re_neg_mackeyGlassPosEquilibrium_dde_of_lt {α β γ T : ℝ}
    (hβ : 0 < β) (hβα : β < α) (hγ : 2 * α / (α - β) < γ)
    (hT₀ : 0 ≤ T) (hT : T < hopfCriticalDelay (mackeyGlassLinearizedDelayCoeff α β γ) β)
    {z : ℂ} (hz : linearDDECharFun (mackeyGlassLinearizedDelayCoeff α β γ) β T z = 0) :
    z.re < 0 :=
  re_neg_of_linearDDECharFun_eq_zero_of_lt_hopfCriticalDelay hβ.le
    ((lt_mackeyGlassLinearizedDelayCoeff_iff hβ hβα).mpr hγ) hT₀ hT hz

/-- Transversal primary Hopf crossing of $x_2^*$ in the single-delay Mackey–Glass DDE when
$0 < \beta < \alpha$ and $\gamma > \frac{2 \alpha}{\alpha - \beta}$. -/
theorem hopfCrossing_mackeyGlassPosEquilibrium_dde {α β γ : ℝ}
    (hβ : 0 < β) (hβα : β < α) (hγ : 2 * α / (α - β) < γ) :
    linearDDECharFun (mackeyGlassLinearizedDelayCoeff α β γ) β
        (hopfCriticalDelay (mackeyGlassLinearizedDelayCoeff α β γ) β)
        (Complex.I * (hopfCriticalFreq (mackeyGlassLinearizedDelayCoeff α β γ) β : ℂ)) = 0 ∧
      0 < (hopfCrossingVelocity (mackeyGlassLinearizedDelayCoeff α β γ) β).re := by
  have hba := (lt_mackeyGlassLinearizedDelayCoeff_iff hβ hβα).mpr hγ
  exact ⟨linearDDECharFun_hopfCriticalDelay hβ.le hba, hopfCrossingVelocity_re_pos hβ.le hba⟩

/-- Numerical benchmark for the single-delay Mackey–Glass primary Hopf delay at standard parameters
$(\alpha, \beta, \gamma) = (0.2, 0.1, 10)$: $|T_{\mathrm{Hopf}} - 4.708| < 5 \times 10^{-4}$. -/
theorem abs_mackeyGlassHopfCriticalDelay_benchmark_sub_lt :
    |hopfCriticalDelay (mackeyGlassLinearizedDelayCoeff (1 / 5) (1 / 10) 10) (1 / 10) -
        4708 / 1000| < 5 / 10000 := by
  rw [mackeyGlassLinearizedDelayCoeff_benchmark]; exact abs_hopfCriticalDelay_benchmark_sub_lt

/-- At the standard Mackey–Glass parameters $(\alpha, \beta, \gamma) = (0.2, 0.1, 10)$, for BOTH
low kernel orders $N = 1$ and $N = 2$, all eigenvalues of the linearization around $x_2^* = 1$ have
strictly negative real part for every delay $T > 0$ (no Hopf bifurcation occurs). -/
theorem re_neg_mackeyGlassBenchmark_ode_of_le_two {N : ℕ} (hN₁ : 1 ≤ N) (hN₂ : N ≤ 2)
    {T : ℝ} (hT : 0 < T) {z : ℂ}
    (hz : odeCharPolyFun N T (mackeyGlassLinearizedDelayCoeff (1 / 5) (1 / 10) 10) (1 / 10) z =
      0) :
    z.re < 0 := by
  rw [mackeyGlassLinearizedDelayCoeff_benchmark] at hz
  rcases (show N = 1 ∨ N = 2 by omega) with rfl | rfl
  · exact re_neg_of_odeCharPolyFun_one_eq_zero (by norm_num) (by norm_num) hT hz
  · refine re_neg_of_odeCharPolyFun_eq_zero_of_gt_cos_pow (by decide) (by norm_num) (by norm_num)
      hT ?_ hz
    rw [show Real.pi / (((2 : ℕ) : ℝ) + 1) = Real.pi / 3 by norm_num, Real.cos_pi_div_three]
    norm_num

private lemma bernoulli_one_sub_le_pow {y : ℝ} (hy1 : y ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * y ≤ (1 - y) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    calc 1 - ((k + 1 : ℕ) : ℝ) * y
      _ = 1 - ((k : ℝ) + 1) * y := by push_cast; rfl
      _ ≤ (1 - y) * (1 - (k : ℝ) * y) := by nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg y)]
      _ ≤ (1 - y) * (1 - y) ^ k := mul_le_mul_of_nonneg_left ih (by linarith)

/-- Sharp finite-$N$ Hopf threshold inequality for standard Mackey–Glass parameters ($b / a =
1 / 4$): for every kernel order $N \ge 3$, $\frac{1}{4} \le \cos^{N + 1}\!\left(\frac{\pi}{N +
1}\right)$. -/
theorem one_fourth_le_cos_pow_of_three_le {N : ℕ} (hN : 3 ≤ N) :
    1 / 4 ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1) := by
  have hpi : Real.pi < 315 / 100 := by have h := Real.pi_lt_d2; norm_num at h ⊢; exact h
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rcases eq_or_lt_of_le hN with rfl | hN4
  · rw [show Real.pi / (((3 : ℕ) : ℝ) + 1) = Real.pi / 4 by norm_num, Real.cos_pi_div_four,
      div_pow, show (Real.sqrt 2) ^ (3 + 1) = (Real.sqrt 2 ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by norm_num)]
    norm_num
  · rcases le_or_gt N 5 with hN5 | hN6
    · have hm5 : (5 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : 5 ≤ N + 1)
      set x : ℝ := Real.pi / ((N : ℝ) + 1)
      have hx_pos : 0 < x := div_pos hpi_pos (by linarith)
      have hx_lt : x < 315 / 500 := by
        rw [show x = Real.pi / ((N : ℝ) + 1) from rfl, div_lt_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
      have hcos : 4 / 5 ≤ Real.cos x := by
        linarith [Real.one_sub_sq_div_two_le_cos (x := x), show x ^ 2 / 2 ≤ 1 / 5 by nlinarith]
      exact (by norm_num : (1 / 4 : ℝ) ≤ (4 / 5) ^ 6).trans
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : N + 1 ≤ 6)).trans
          (pow_le_pow_left₀ (by norm_num) hcos (N + 1)))
    · have hm7 : (7 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : 7 ≤ N + 1)
      have hm_pos : 0 < (N : ℝ) + 1 := by linarith
      set x : ℝ := Real.pi / ((N : ℝ) + 1)
      have hx_pos : 0 < x := div_pos hpi_pos hm_pos
      have hx_lt : x < 315 / 700 := by
        rw [show x = Real.pi / ((N : ℝ) + 1) from rfl, div_lt_div_iff₀ hm_pos (by norm_num)]
        nlinarith
      have hy_le : x ^ 2 / 2 ≤ 1 := by nlinarith
      have hpow1 : (1 - x ^ 2 / 2) ^ (N + 1) ≤ (Real.cos x) ^ (N + 1) :=
        pow_le_pow_left₀ (by linarith) Real.one_sub_sq_div_two_le_cos (N + 1)
      have hpow2 : 1 - ((N + 1 : ℕ) : ℝ) * (x ^ 2 / 2) ≤ (1 - x ^ 2 / 2) ^ (N + 1) :=
        bernoulli_one_sub_le_pow hy_le (N + 1)
      have hval : 1 - ((N + 1 : ℕ) : ℝ) * (x ^ 2 / 2) = 1 - Real.pi ^ 2 / (2 * ((N : ℝ) + 1)) := by
        push_cast; rw [show x = Real.pi / ((N : ℝ) + 1) from rfl]; field_simp [hm_pos.ne']
      have hdiv : Real.pi ^ 2 / (2 * ((N : ℝ) + 1)) ≤ 3 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith

/-- For every kernel order $N \ge 3$ at the standard Mackey–Glass parameters $(\alpha, \beta,
\gamma) = (0.2, 0.1, 10)$, the positive equilibrium $x_2^* = 1$ is Hurwitz stable on $(0,
T_{\mathrm{Hopf}}^{(N)})$ and undergoes its primary Hopf crossing at $T_{\mathrm{Hopf}}^{(N)}$. -/
theorem re_neg_mackeyGlassBenchmark_ode_of_lt_hopfKernelDelay {N : ℕ} (hN : 3 ≤ N) :
    (∀ T : ℝ, 0 < T →
      T < hopfKernelDelay N (mackeyGlassLinearizedDelayCoeff (1 / 5) (1 / 10) 10) (1 / 10) →
      ∀ z : ℂ,
        odeCharPolyFun N T (mackeyGlassLinearizedDelayCoeff (1 / 5) (1 / 10) 10) (1 / 10) z = 0 →
        z.re < 0) ∧
    odeCharPolyFun N
      (hopfKernelDelay N (mackeyGlassLinearizedDelayCoeff (1 / 5) (1 / 10) 10) (1 / 10))
      (mackeyGlassLinearizedDelayCoeff (1 / 5) (1 / 10) 10) (1 / 10)
      (Complex.I *
        (hopfKernelFreq N (mackeyGlassLinearizedDelayCoeff (1 / 5) (1 / 10) 10) (1 / 10) : ℂ)) =
      0 := by
  rw [mackeyGlassLinearizedDelayCoeff_benchmark]
  have hle : (1 / 10 : ℝ) / (2 / 5) ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1) := by
    rw [show (1 / 10 : ℝ) / (2 / 5) = 1 / 4 by norm_num]
    exact one_fourth_le_cos_pow_of_three_le hN
  exact ⟨fun T hT₀ hT z hz ↦
    re_neg_of_odeCharPolyFun_eq_zero_of_lt_hopfKernelDelay (by omega) (by norm_num) (by norm_num)
      hle hT₀ hT hz,
    odeCharPolyFun_hopfKernelDelay (by omega) (by norm_num) (by norm_num) hle⟩

/-- Asymptotic $1 / N$ scaling of the finite-$N$ primary Hopf critical delay at the standard
Mackey–Glass parameters $(\alpha, \beta, \gamma) = (0.2, 0.1, 10)$, together with the $N = 3$
critical-delay benchmark $T_{\mathrm{Hopf}}^{(3)} = 30$ and shift bound $|k_1 - 9.458| < 5 \times
10^{-4}$. -/
theorem tendsto_mul_mackeyGlassBenchmark_hopfKernelDelay_sub :
    hopfKernelDelay 3 (mackeyGlassLinearizedDelayCoeff (1 / 5) (1 / 10) 10) (1 / 10) = 30 ∧
    Tendsto
      (fun N : ℕ ↦ (N : ℝ) *
        (hopfKernelDelay N (mackeyGlassLinearizedDelayCoeff (1 / 5) (1 / 10) 10) (1 / 10) -
          hopfCriticalDelay (mackeyGlassLinearizedDelayCoeff (1 / 5) (1 / 10) 10) (1 / 10)))
      atTop
      (nhds (hopfFirstOrderCoeff (mackeyGlassLinearizedDelayCoeff (1 / 5) (1 / 10) 10) (1 / 10))) ∧
    |hopfFirstOrderCoeff (mackeyGlassLinearizedDelayCoeff (1 / 5) (1 / 10) 10) (1 / 10) -
        9458 / 1000| < 5 / 10000 := by
  rw [mackeyGlassLinearizedDelayCoeff_benchmark]
  exact ⟨hopfKernelDelay_benchmark_three.2.2,
    tendsto_mul_hopfKernelDelay_sub (by norm_num) (by norm_num),
    abs_hopfFirstOrderCoeff_benchmark_sub_lt⟩

/-! ### 5. Strict Dissipativity for All Orders $N \ge 1$ -/

/-- Coordinate-wise divergence of `mackeyGlassVectorField N α β γ T` everywhere on
$\mathbb{R}^{N + 1}$: for $N \ge 1$ and $T \ne 0$, the sum of diagonal partial derivatives equals
$-\beta - N^2 / T$ at every point $y \in \mathbb{R}^{N + 1}$. -/
theorem sum_deriv_mackeyGlassVectorField {N : ℕ} (hN : 1 ≤ N) (α β γ : ℝ) {T : ℝ} (hT : T ≠ 0)
    (y : Fin (N + 1) → ℝ) :
    (∑ i : Fin (N + 1),
      deriv (fun u ↦ mackeyGlassVectorField N α β γ T (Function.update y i u) i) (y i)) =
      -β - (N : ℝ) ^ 2 / T := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hlast_ne : Fin.last N ≠ (0 : Fin (N + 1)) := ne_of_apply_ne Fin.val (by simp; omega)
  rw [Fin.sum_univ_succ]
  have hd0 : deriv (fun u ↦ mackeyGlassVectorField N α β γ T (Function.update y 0 u) 0) (y 0) =
      -β := by
    have hfun : (fun u ↦ mackeyGlassVectorField N α β γ T (Function.update y 0 u) 0) =
        fun u ↦ mackeyGlassFeedback α γ (y (Fin.last N)) - β * u := by
      ext u; simp [mackeyGlassRHS_def, Function.update_of_ne hlast_ne]
    rw [hfun]
    exact (show HasDerivAt (fun u : ℝ ↦ mackeyGlassFeedback α γ (y (Fin.last N)) - β * u) (-β)
      (y 0) by simpa using ((hasDerivAt_id (y 0)).const_mul β).const_sub _).deriv
  have hdm : ∀ m : Fin N,
      deriv (fun u ↦ mackeyGlassVectorField N α β γ T (Function.update y m.succ u) m.succ)
        (y m.succ) = -(T / (N : ℝ))⁻¹ := fun m ↦ by
    have hne : m.castSucc ≠ m.succ := ne_of_apply_ne Fin.val (by simp)
    have hfun : (fun u ↦ mackeyGlassVectorField N α β γ T (Function.update y m.succ u) m.succ) =
        fun u ↦ (T / (N : ℝ))⁻¹ * (y m.castSucc - u) := by
      ext u; simp [Function.update_of_ne hne]
    rw [hfun]
    exact (show HasDerivAt (fun u : ℝ ↦ (T / (N : ℝ))⁻¹ * (y m.castSucc - u))
      (-(T / (N : ℝ))⁻¹) (y m.succ) by
      simpa [mul_neg, mul_one] using
        (((hasDerivAt_id (y m.succ)).const_sub (y m.castSucc)).const_mul (T / (N : ℝ))⁻¹)).deriv
  rw [hd0, Finset.sum_congr rfl fun m _ ↦ hdm m, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hT, hN_ne]; ring

/-- Genuine Fréchet differentiability and exact trace of `fderiv ℝ (mackeyGlassVectorField N α β γ
T) y` on the open positive-delayed-coordinate domain $y_N > 0$: for $N \ge 1$ and $T \ne 0$,
$\mathrm{tr}\,(D V(y)) = -\beta - N^2 / T$. -/
theorem trace_fderiv_mackeyGlassVectorField {N : ℕ} (hN : 1 ≤ N) (α β γ : ℝ) {T : ℝ} (hT : T ≠ 0)
    {y : Fin (N + 1) → ℝ} (hy : 0 < y (Fin.last N)) :
    DifferentiableAt ℝ (mackeyGlassVectorField N α β γ T) y ∧
      LinearMap.trace ℝ (Fin (N + 1) → ℝ) (fderiv ℝ (mackeyGlassVectorField N α β γ T) y) =
        -β - (N : ℝ) ^ 2 / T := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  set u := y (Fin.last N)
  have hden_pos : 0 < 1 + u ^ γ := by linarith [Real.rpow_pos_of_pos hy γ]
  have hd_fb : DifferentiableAt ℝ (mackeyGlassFeedback α γ) u :=
    (differentiableAt_id.const_mul α).div
      ((Real.differentiableAt_rpow_const_of_ne γ hy.ne').const_add 1) hden_pos.ne'
  have hfderiv := hasFDerivAt_mackeyGlassVectorField_of_hasDerivAt hN β T hd_fb.hasDerivAt
  refine ⟨hfderiv.differentiableAt, ?_⟩
  rw [hfderiv.fderiv, LinearMap.coe_toContinuousLinearMap, Matrix.trace_toLin'_eq, Matrix.trace]
  simp only [Matrix.diag_apply]
  rw [Fin.sum_univ_succ, linearDelayJacobian_zero_zero hN,
    Finset.sum_congr rfl fun m _ ↦ linearDelayJacobian_succ_succ N T _ β m,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hT, hN_ne]; ring

/-- Strict dissipativity of the $(N + 1)$-dimensional Mackey–Glass kernel-series flow: for every
order $N \ge 1$, $\beta \ge 0$, $T > 0$, and $y_N > 0$, the divergence $\mathrm{tr}\,(D V(y))$ is
strictly negative. -/
theorem mackeyGlass_divergence_neg {N : ℕ} (hN : 1 ≤ N) (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) (γ : ℝ)
    {T : ℝ} (hT : 0 < T) {y : Fin (N + 1) → ℝ} (hy : 0 < y (Fin.last N)) :
    LinearMap.trace ℝ (Fin (N + 1) → ℝ) (fderiv ℝ (mackeyGlassVectorField N α β γ T) y) < 0 := by
  rw [(trace_fderiv_mackeyGlassVectorField hN α β γ hT.ne' hy).2]
  linarith [div_pos (sq_pos_of_pos (Nat.cast_pos.mpr hN : (0 : ℝ) < N)) hT]

/-- Boundary-inclusive Fréchet differentiability and exact trace of `fderiv ℝ
(mackeyGlassVectorField N α β γ T) y` on the closed half-space $y_N \ge 0$ (including the
orthant boundary $y_N = 0$ when $\gamma > 0$): for $N \ge 1$ and $T \ne 0$,
$\mathrm{tr}\,(D V(y)) = -\beta - N^2 / T$. -/
theorem trace_fderiv_mackeyGlassVectorField_of_nonneg {N : ℕ} (hN : 1 ≤ N) (α β : ℝ)
    {γ : ℝ} (hγ : 0 < γ) {T : ℝ} (hT : T ≠ 0) {y : Fin (N + 1) → ℝ}
    (hy : 0 ≤ y (Fin.last N)) :
    DifferentiableAt ℝ (mackeyGlassVectorField N α β γ T) y ∧
      LinearMap.trace ℝ (Fin (N + 1) → ℝ) (fderiv ℝ (mackeyGlassVectorField N α β γ T) y) =
        -β - (N : ℝ) ^ 2 / T := by
  rcases hy.eq_or_lt with hy0 | hy_pos
  · have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    have hc : HasDerivAt (mackeyGlassFeedback α γ) α (y (Fin.last N)) := by
      rw [← hy0]; exact hasDerivAt_mackeyGlassFeedback_zero α hγ
    have hfderiv := hasFDerivAt_mackeyGlassVectorField_of_hasDerivAt hN β T hc
    refine ⟨hfderiv.differentiableAt, ?_⟩
    rw [hfderiv.fderiv, LinearMap.coe_toContinuousLinearMap, Matrix.trace_toLin'_eq, Matrix.trace]
    simp only [Matrix.diag_apply]
    rw [Fin.sum_univ_succ, linearDelayJacobian_zero_zero hN,
      Finset.sum_congr rfl fun m _ ↦ linearDelayJacobian_succ_succ N T _ β m,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hT, hN_ne]; ring
  · exact trace_fderiv_mackeyGlassVectorField hN α β γ hT hy_pos

/-- Boundary-inclusive strict dissipativity of the $(N + 1)$-dimensional Mackey–Glass
kernel-series flow on $[0, \infty)^{N + 1}$: for every order $N \ge 1$, $\beta \ge 0$,
$\gamma > 0$, $T > 0$, and $y_N \ge 0$, the divergence $\mathrm{tr}\,(D V(y))$ is strictly
negative. -/
theorem mackeyGlass_divergence_neg_of_nonneg {N : ℕ} (hN : 1 ≤ N) (α : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    {γ : ℝ} (hγ : 0 < γ) {T : ℝ} (hT : 0 < T) {y : Fin (N + 1) → ℝ}
    (hy : 0 ≤ y (Fin.last N)) :
    LinearMap.trace ℝ (Fin (N + 1) → ℝ) (fderiv ℝ (mackeyGlassVectorField N α β γ T) y) < 0 := by
  rw [(trace_fderiv_mackeyGlassVectorField_of_nonneg hN α β hγ hT.ne' hy).2]
  linarith [div_pos (sq_pos_of_pos (Nat.cast_pos.mpr hN : (0 : ℝ) < N)) hT]

/-! ### 6. Ensemble Cross-Correlation and Zero-One Test for Chaos -/

section EnsembleCrossCorrelation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Ensemble quadratic trajectory distance $D_{12}(t) = \int_\Omega (x_1(t, \omega) -
x_2(t, \omega))^2 \,\mathrm{d}\mu(\omega)$ between two random trajectories on $(\Omega, \mu)$. -/
noncomputable def trajectoryQuadDist (μ : Measure Ω) (x₁ x₂ : ℝ → Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, (x₁ t ω - x₂ t ω) ^ 2 ∂μ

theorem trajectoryQuadDist_def (μ : Measure Ω) (x₁ x₂ : ℝ → Ω → ℝ) (t : ℝ) :
    trajectoryQuadDist μ x₁ x₂ t = ∫ ω, (x₁ t ω - x₂ t ω) ^ 2 ∂μ := by rfl

/-- `trajectoryQuadDist μ x₁ x₂ t` is always nonnegative. -/
theorem trajectoryQuadDist_nonneg (μ : Measure Ω) (x₁ x₂ : ℝ → Ω → ℝ) (t : ℝ) :
    0 ≤ trajectoryQuadDist μ x₁ x₂ t := by
  rw [trajectoryQuadDist_def]; exact integral_nonneg fun _ ↦ sq_nonneg _

@[simp, grind =] theorem trajectoryQuadDist_self (μ : Measure Ω) (x : ℝ → Ω → ℝ) (t : ℝ) :
    trajectoryQuadDist μ x x t = 0 := by simp [trajectoryQuadDist_def]

/-- `trajectoryQuadDist` is symmetric in the two trajectories $x_1$ and $x_2$. -/
theorem trajectoryQuadDist_comm (μ : Measure Ω) (x₁ x₂ : ℝ → Ω → ℝ) (t : ℝ) :
    trajectoryQuadDist μ x₁ x₂ t = trajectoryQuadDist μ x₂ x₁ t := by
  rw [trajectoryQuadDist_def, trajectoryQuadDist_def]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- Normalized ensemble cross-correlation
$C_{12}(t) = \frac{1}{s^2} \int_\Omega (x_1(t, \omega) - \bar{x})(x_2(t, \omega) - \bar{x})
\,\mathrm{d}\mu(\omega)$ around center of gravity $\bar{x}$ with standard deviation $s$. -/
noncomputable def trajectoryCrossCorr (μ : Measure Ω) (x₁ x₂ : ℝ → Ω → ℝ) (xBar s t : ℝ) : ℝ :=
  (∫ ω, (x₁ t ω - xBar) * (x₂ t ω - xBar) ∂μ) / s ^ 2

theorem trajectoryCrossCorr_def (μ : Measure Ω) (x₁ x₂ : ℝ → Ω → ℝ) (xBar s t : ℝ) :
    trajectoryCrossCorr μ x₁ x₂ xBar s t =
      (∫ ω, (x₁ t ω - xBar) * (x₂ t ω - xBar) ∂μ) / s ^ 2 := by rfl

/-- `trajectoryCrossCorr` is symmetric in $x_1$ and $x_2$. -/
theorem trajectoryCrossCorr_comm (μ : Measure Ω) (x₁ x₂ : ℝ → Ω → ℝ) (xBar s t : ℝ) :
    trajectoryCrossCorr μ x₁ x₂ xBar s t = trajectoryCrossCorr μ x₂ x₁ xBar s t := by
  rw [trajectoryCrossCorr_def, trajectoryCrossCorr_def]
  congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

private lemma centered_sq_int {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : MemLp f 2 μ) (xBar : ℝ) : Integrable (fun ω ↦ (f ω - xBar) ^ 2) μ :=
  (hf.sub (memLp_const xBar)).integrable_sq

private lemma integrable_centered_mul {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (xBar : ℝ) :
    Integrable (fun ω ↦ (f ω - xBar) * (g ω - xBar)) μ := by
  have hdiff : MemLp (fun ω ↦ (f ω - xBar) - (g ω - xBar)) 2 μ :=
    (hf.sub (memLp_const xBar)).sub (hg.sub (memLp_const xBar))
  exact ((((centered_sq_int hf xBar).add (centered_sq_int hg xBar)).sub
    hdiff.integrable_sq).div_const 2).congr
    (ae_of_all _ fun ω ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)

/-- Fundamental cross-correlation identity on any probability space: when both trajectories lie in
$L^2(\mu)$ and have second moment $s^2 > 0$ around $\bar{x}$,
$C_{12}(t) = 1 - \frac{D_{12}(t)}{2 s^2}$. -/
theorem trajectoryCrossCorr_eq_one_sub {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x₁ x₂ : ℝ → Ω → ℝ} {xBar s t : ℝ} (hs : s ≠ 0) (hx₁ : MemLp (x₁ t) 2 μ)
    (hx₂ : MemLp (x₂ t) 2 μ) (h₁ : (∫ ω, (x₁ t ω - xBar) ^ 2 ∂μ) = s ^ 2)
    (h₂ : (∫ ω, (x₂ t ω - xBar) ^ 2 ∂μ) = s ^ 2) :
    trajectoryCrossCorr μ x₁ x₂ xBar s t = 1 - trajectoryQuadDist μ x₁ x₂ t / (2 * s ^ 2) := by
  have hu := centered_sq_int hx₁ xBar; have hv := centered_sq_int hx₂ xBar
  have huv := integrable_centered_mul hx₁ hx₂ xBar
  have hsum : Integrable (fun ω ↦ (x₁ t ω - xBar) ^ 2 + (x₂ t ω - xBar) ^ 2) μ := hu.add hv
  have hD : trajectoryQuadDist μ x₁ x₂ t =
      2 * s ^ 2 - 2 * ∫ ω, (x₁ t ω - xBar) * (x₂ t ω - xBar) ∂μ := by
    rw [trajectoryQuadDist_def, show (fun ω ↦ (x₁ t ω - x₂ t ω) ^ 2) =
      fun ω ↦ ((x₁ t ω - xBar) ^ 2 + (x₂ t ω - xBar) ^ 2) -
        2 * ((x₁ t ω - xBar) * (x₂ t ω - xBar)) from funext fun _ ↦ by ring,
      integral_sub hsum (huv.const_mul 2), integral_add hu hv, integral_const_mul, h₁, h₂]; ring
  rw [trajectoryCrossCorr_def, hD]; field_simp [pow_ne_zero 2 hs]; ring

/-- Specialization of `trajectoryCrossCorr_eq_one_sub` in terms of `ProbabilityTheory.variance`
when both trajectories have mean $\bar{x}$ and variance $s^2$. -/
theorem trajectoryCrossCorr_eq_one_sub_of_variance {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x₁ x₂ : ℝ → Ω → ℝ} {xBar s t : ℝ} (hs : s ≠ 0) (hx₁ : MemLp (x₁ t) 2 μ)
    (hx₂ : MemLp (x₂ t) 2 μ) (hmean₁ : (∫ ω, x₁ t ω ∂μ) = xBar)
    (hmean₂ : (∫ ω, x₂ t ω ∂μ) = xBar) (hvar₁ : variance (x₁ t) μ = s ^ 2)
    (hvar₂ : variance (x₂ t) μ = s ^ 2) :
    trajectoryCrossCorr μ x₁ x₂ xBar s t = 1 - trajectoryQuadDist μ x₁ x₂ t / (2 * s ^ 2) := by
  have hm₁ : (∫ ω, (x₁ t ω - xBar) ^ 2 ∂μ) = s ^ 2 := by
    rw [← hmean₁, ← variance_eq_integral hx₁.aestronglyMeasurable.aemeasurable, hvar₁]
  have hm₂ : (∫ ω, (x₂ t ω - xBar) ^ 2 ∂μ) = s ^ 2 := by
    rw [← hmean₂, ← variance_eq_integral hx₂.aestronglyMeasurable.aemeasurable, hvar₂]
  exact trajectoryCrossCorr_eq_one_sub hs hx₁ hx₂ hm₁ hm₂

/-- Cauchy–Schwarz bound $|C_{12}(t)| \le 1$ on the ensemble cross-correlation. -/
theorem abs_trajectoryCrossCorr_le_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x₁ x₂ : ℝ → Ω → ℝ} {xBar s t : ℝ} (hs : 0 < s) (hx₁ : MemLp (x₁ t) 2 μ)
    (hx₂ : MemLp (x₂ t) 2 μ) (h₁ : (∫ ω, (x₁ t ω - xBar) ^ 2 ∂μ) = s ^ 2)
    (h₂ : (∫ ω, (x₂ t ω - xBar) ^ 2 ∂μ) = s ^ 2) :
    |trajectoryCrossCorr μ x₁ x₂ xBar s t| ≤ 1 := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hu := centered_sq_int hx₁ xBar; have hv := centered_sq_int hx₂ xBar
  have huv := integrable_centered_mul hx₁ hx₂ xBar
  have hsum : Integrable (fun ω ↦ (x₁ t ω - xBar) ^ 2 + (x₂ t ω - xBar) ^ 2) μ := hu.add hv
  rw [abs_le]; constructor
  · have hsum_nn : 0 ≤ ∫ ω, ((x₁ t ω - xBar) + (x₂ t ω - xBar)) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hsum_eq : (∫ ω, ((x₁ t ω - xBar) + (x₂ t ω - xBar)) ^ 2 ∂μ) =
        2 * s ^ 2 + 2 * ∫ ω, (x₁ t ω - xBar) * (x₂ t ω - xBar) ∂μ := by
      rw [show (fun ω ↦ ((x₁ t ω - xBar) + (x₂ t ω - xBar)) ^ 2) =
        fun ω ↦ ((x₁ t ω - xBar) ^ 2 + (x₂ t ω - xBar) ^ 2) +
          2 * ((x₁ t ω - xBar) * (x₂ t ω - xBar)) from funext fun _ ↦ by ring,
        integral_add hsum (huv.const_mul 2), integral_add hu hv, integral_const_mul, h₁, h₂]; ring
    rw [trajectoryCrossCorr_def, le_div_iff₀ hs2]; linarith
  · rw [trajectoryCrossCorr_eq_one_sub hs.ne' hx₁ hx₂ h₁ h₂]
    linarith [div_nonneg (trajectoryQuadDist_nonneg μ x₁ x₂ t) (by positivity : 0 ≤ 2 * s ^ 2)]

/-- Quadratic-distance upper bound $D_{12}(t) \le 4 s^2$ implied by Cauchy–Schwarz. -/
theorem trajectoryQuadDist_le_four_mul_sq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x₁ x₂ : ℝ → Ω → ℝ} {xBar s t : ℝ} (hs : 0 < s) (hx₁ : MemLp (x₁ t) 2 μ)
    (hx₂ : MemLp (x₂ t) 2 μ) (h₁ : (∫ ω, (x₁ t ω - xBar) ^ 2 ∂μ) = s ^ 2)
    (h₂ : (∫ ω, (x₂ t ω - xBar) ^ 2 ∂μ) = s ^ 2) :
    trajectoryQuadDist μ x₁ x₂ t ≤ 4 * s ^ 2 := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hge := (abs_le.mp (abs_trajectoryCrossCorr_le_one hs hx₁ hx₂ h₁ h₂)).1
  rw [trajectoryCrossCorr_eq_one_sub hs.ne' hx₁ hx₂ h₁ h₂] at hge
  linarith [(div_le_iff₀ (by positivity : 0 < 2 * s ^ 2)).mp (by linarith :
    trajectoryQuadDist μ x₁ x₂ t / (2 * s ^ 2) ≤ 2)]

/-- **Regime 1 (Attracting Fixpoint)**: if two trajectories both converge in $L^2(\mu)$ to a common
fixpoint $x^*$ as $t \to \infty$, then their quadratic distance $D_{12}(t)$ converges to $0$
independently of their initial separation. -/
theorem tendsto_trajectoryQuadDist_zero_of_fixpoint {μ : Measure Ω}
    {x₁ x₂ : ℝ → Ω → ℝ} {xStar : ℝ}
    (h₁ : Tendsto (fun t ↦ ∫ ω, (x₁ t ω - xStar) ^ 2 ∂μ) atTop (nhds 0))
    (h₂ : Tendsto (fun t ↦ ∫ ω, (x₂ t ω - xStar) ^ 2 ∂μ) atTop (nhds 0))
    (hint₁ : ∀ᶠ t in atTop, Integrable (fun ω ↦ (x₁ t ω - xStar) ^ 2) μ)
    (hint₂ : ∀ᶠ t in atTop, Integrable (fun ω ↦ (x₂ t ω - xStar) ^ 2) μ) :
    Tendsto (trajectoryQuadDist μ x₁ x₂) atTop (nhds 0) := by
  have hupper : Tendsto (fun t ↦ 2 * (∫ ω, (x₁ t ω - xStar) ^ 2 ∂μ) +
      2 * (∫ ω, (x₂ t ω - xStar) ^ 2 ∂μ)) atTop (nhds 0) := by
    simpa using (h₁.const_mul 2).add (h₂.const_mul 2)
  refine squeeze_zero' (Eventually.of_forall fun t ↦ trajectoryQuadDist_nonneg μ x₁ x₂ t) ?_ hupper
  filter_upwards [hint₁, hint₂] with t hi₁ hi₂
  have h2sum : Integrable (fun ω ↦ 2 * (x₁ t ω - xStar) ^ 2 + 2 * (x₂ t ω - xStar) ^ 2) μ :=
    (hi₁.const_mul 2).add (hi₂.const_mul 2)
  rw [trajectoryQuadDist_def, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi₁.const_mul 2) (hi₂.const_mul 2)]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) h2sum
    (ae_of_all _ fun ω ↦ by dsimp only; nlinarith [sq_nonneg ((x₁ t ω - xStar) + (x₂ t ω - xStar))])

/-- **Regime 2 (Limit Cycle)**: for two phase-shifted trajectories $x_i(t, \omega) = \gamma(t +
\theta_i(\omega))$ along an $L$-Lipschitz limit-cycle profile $\gamma : \mathbb{R} \to \mathbb{R}$
with initial phase separation $|\theta_1(\omega) - \theta_2(\omega)| \le \delta$ almost everywhere,
the quadratic distance remains uniformly bounded by $L^2 \delta^2$ for all $t \in \mathbb{R}$. -/
theorem trajectoryQuadDist_limitCycle_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : NNReal} {γ : ℝ → ℝ} (hγ : LipschitzWith L γ)
    {θ₁ θ₂ : Ω → ℝ} (hθ₁ : Measurable θ₁) (hθ₂ : Measurable θ₂)
    {δ : ℝ} (hθ : ∀ᵐ ω ∂μ, |θ₁ ω - θ₂ ω| ≤ δ) (t : ℝ) :
    trajectoryQuadDist μ (fun s ω ↦ γ (s + θ₁ ω)) (fun s ω ↦ γ (s + θ₂ ω)) t ≤
      (L : ℝ) ^ 2 * δ ^ 2 := by
  let f : Ω → ℝ := fun ω ↦ (γ (t + θ₁ ω) - γ (t + θ₂ ω)) ^ 2
  have hf_meas : AEStronglyMeasurable f μ :=
    (((hγ.continuous.measurable.comp (measurable_const.add hθ₁)).sub
      (hγ.continuous.measurable.comp (measurable_const.add hθ₂))).pow_const 2).aestronglyMeasurable
  have hf_le : ∀ᵐ ω ∂μ, f ω ≤ (L : ℝ) ^ 2 * δ ^ 2 := by
    filter_upwards [hθ] with ω hω
    dsimp only [f]
    have hlip := hγ.dist_le_mul (t + θ₁ ω) (t + θ₂ ω)
    rw [Real.dist_eq, Real.dist_eq, show (t + θ₁ ω) - (t + θ₂ ω) = θ₁ ω - θ₂ ω by ring] at hlip
    have habs : |γ (t + θ₁ ω) - γ (t + θ₂ ω)| ≤ (L : ℝ) * δ :=
      hlip.trans (mul_le_mul_of_nonneg_left hω (NNReal.coe_nonneg L))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rwa [sq_abs, mul_pow] at hsq
  have hf_int : Integrable f μ :=
    Integrable.mono' (integrable_const ((L : ℝ) ^ 2 * δ ^ 2)) hf_meas
      (hf_le.mono fun _ hω ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  rw [trajectoryQuadDist_def]
  calc (∫ ω, f ω ∂μ)
    _ ≤ ∫ _ω, (L : ℝ) ^ 2 * δ ^ 2 ∂μ := integral_mono_ae hf_int (integrable_const _) hf_le
    _ = (L : ℝ) ^ 2 * δ ^ 2 := by rw [integral_const, probReal_univ, one_smul]

/-- **Regime 3 (Chaotic Full Decorrelation)**: when $x_1(t)$ and $x_2(t)$ become statistically
independent on an attractor with common mean $\bar{x}$ and variance $s^2 > 0$, their
cross-correlation vanishes ($C_{12}(t) = 0$) and their quadratic distance equals $D_{12}(t) =
2 s^2$. -/
theorem trajectoryCrossCorr_eq_zero_of_indepFun {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x₁ x₂ : ℝ → Ω → ℝ} {xBar s t : ℝ} (hs : s ≠ 0)
    (hindep : IndepFun (x₁ t) (x₂ t) μ)
    (hx₁ : MemLp (x₁ t) 2 μ) (hx₂ : MemLp (x₂ t) 2 μ)
    (hmean₁ : (∫ ω, x₁ t ω ∂μ) = xBar) (hmean₂ : (∫ ω, x₂ t ω ∂μ) = xBar)
    (hvar₁ : variance (x₁ t) μ = s ^ 2) (hvar₂ : variance (x₂ t) μ = s ^ 2) :
    trajectoryCrossCorr μ x₁ x₂ xBar s t = 0 ∧
      trajectoryQuadDist μ x₁ x₂ t = 2 * s ^ 2 := by
  have hprod := hindep.integral_fun_comp_mul_comp
    hx₁.aestronglyMeasurable.aemeasurable hx₂.aestronglyMeasurable.aemeasurable
    (measurable_id.sub_const xBar).aestronglyMeasurable
    (measurable_id.sub_const xBar).aestronglyMeasurable
  dsimp only [id_eq] at hprod
  have hc0 : ∫ ω, (x₁ t ω - xBar) ∂μ = 0 := by
    rw [integral_sub (hx₁.integrable one_le_two) (integrable_const xBar), hmean₁,
      integral_const, probReal_univ, one_smul, sub_self]
  have hcorr : trajectoryCrossCorr μ x₁ x₂ xBar s t = 0 := by
    rw [trajectoryCrossCorr_def, hprod, hc0, zero_mul, zero_div]
  have hrel := trajectoryCrossCorr_eq_one_sub_of_variance hs hx₁ hx₂ hmean₁ hmean₂ hvar₁ hvar₂
  rw [hcorr] at hrel
  have hs2 : 2 * s ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hs)
  exact ⟨hcorr, (div_eq_one_iff_eq hs2).mp (by linarith)⟩

/-- **Regime 4 (Partially Predictable Chaos)**: under the second-moment hypotheses with $s > 0$,
the sub-diffusive bound $D_{12}(t) < s^2$ holds if and only if $C_{12}(t) > 1 / 2$. -/
theorem trajectoryQuadDist_lt_sq_iff {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x₁ x₂ : ℝ → Ω → ℝ} {xBar s t : ℝ} (hs : 0 < s)
    (hx₁ : MemLp (x₁ t) 2 μ) (hx₂ : MemLp (x₂ t) 2 μ)
    (h₁ : (∫ ω, (x₁ t ω - xBar) ^ 2 ∂μ) = s ^ 2)
    (h₂ : (∫ ω, (x₂ t ω - xBar) ^ 2 ∂μ) = s ^ 2) :
    trajectoryQuadDist μ x₁ x₂ t < s ^ 2 ↔ 1 / 2 < trajectoryCrossCorr μ x₁ x₂ xBar s t := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  rw [trajectoryCrossCorr_eq_one_sub hs.ne' hx₁ hx₂ h₁ h₂]
  constructor <;> intro h
  · have hdiv : trajectoryQuadDist μ x₁ x₂ t / (2 * s ^ 2) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  · have hdiv : trajectoryQuadDist μ x₁ x₂ t / (2 * s ^ 2) < 1 / 2 := by linarith
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at hdiv; linarith

end EnsembleCrossCorrelation

/-! ### 7. Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Joint intended-domain non-vacuity witness for the Mackey–Glass system at the paper's benchmark
parameters $(\alpha, \beta, \gamma) = (0.2, 0.1, 10)$ and kernel order $N = 3$: simultaneously
verifies $x_2^* = 1$, $a = 0.4$, strict dissipativity $\mathrm{tr}(D V) < 0$, instability of
$x_1^* = 0$, Hurwitz stability of $x_2^* = 1$ for $0 < T < 30$, and primary Hopf crossing at
$T_{\mathrm{Hopf}}^{(3)} = 30$. -/
theorem mackeyGlass_nonvacuity_witness :
    mackeyGlassPosEquilibrium (1 / 5) (1 / 10) 10 = 1 ∧
    mackeyGlassLinearizedDelayCoeff (1 / 5) (1 / 10) 10 = 2 / 5 ∧
    LinearMap.trace ℝ (Fin 4 → ℝ)
      (fderiv ℝ (mackeyGlassVectorField 3 (1 / 5) (1 / 10) 10 30) (fun _ ↦ 1)) < 0 ∧
    (∃ μ : ℝ, 0 < μ ∧ odeCharPolyFun 3 30 (-(1 / 5)) (1 / 10) (μ : ℂ) = 0) ∧
    (∀ T : ℝ, 0 < T → T < 30 → ∀ z : ℂ,
      odeCharPolyFun 3 T (mackeyGlassLinearizedDelayCoeff (1 / 5) (1 / 10) 10) (1 / 10) z = 0 →
      z.re < 0) ∧
    hopfKernelDelay 3 (mackeyGlassLinearizedDelayCoeff (1 / 5) (1 / 10) 10) (1 / 10) = 30 ∧
    odeCharPolyFun 3 30 (mackeyGlassLinearizedDelayCoeff (1 / 5) (1 / 10) 10) (1 / 10)
      (Complex.I *
        (hopfKernelFreq 3 (mackeyGlassLinearizedDelayCoeff (1 / 5) (1 / 10) 10) (1 / 10) : ℂ)) =
      0 := by
  have hdiv := mackeyGlass_divergence_neg (N := 3) (by decide) (1 / 5)
    (by norm_num : (0 : ℝ) ≤ 1 / 10) 10 (by norm_num : (0 : ℝ) < 30) (y := fun _ ↦ 1) (by norm_num)
  obtain ⟨μ, hμ_pos, hμ_root, _⟩ := exists_pos_eigenvalue_mackeyGlassZeroEquilibrium (N := 3)
    (by decide) (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1 / 5)
    (by norm_num : (0 : ℝ) < 30)
  have hhopf := re_neg_mackeyGlassBenchmark_ode_of_lt_hopfKernelDelay (N := 3) (by decide)
  have hT3 := tendsto_mul_mackeyGlassBenchmark_hopfKernelDelay_sub.1
  have hroot30 := hhopf.2; rw [hT3] at hroot30
  exact ⟨mackeyGlassPosEquilibrium_benchmark, mackeyGlassLinearizedDelayCoeff_benchmark, hdiv,
    ⟨μ, hμ_pos, hμ_root⟩, fun T hT₀ hT30 z hz ↦ hhopf.1 T hT₀ (hT3 ▸ hT30) z hz, hT3, hroot30⟩

/-- Non-constant two-point ensemble witness on `Bool` equipped with the uniform probability measure
$\frac{1}{2}(\delta_{\mathrm{true}} + \delta_{\mathrm{false}})$, jointly satisfying all hypotheses
of `trajectoryCrossCorr_eq_one_sub` with strictly positive standard deviation $s = 1$. -/
theorem trajectoryCrossCorr_nonvacuity_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (x₁ x₂ : ℝ → Bool → ℝ),
      MemLp (x₁ 0) 2 μ ∧ MemLp (x₂ 0) 2 μ ∧ (∫ ω, (x₁ 0 ω - 0) ^ 2 ∂μ) = (1 : ℝ) ^ 2 ∧
      (∫ ω, (x₂ 0 ω - 0) ^ 2 ∂μ) = (1 : ℝ) ^ 2 ∧ trajectoryCrossCorr μ x₁ x₂ 0 1 0 = -1 ∧
      trajectoryQuadDist μ x₁ x₂ 0 = 4 ∧
      trajectoryCrossCorr μ x₁ x₂ 0 1 0 = 1 - trajectoryQuadDist μ x₁ x₂ 0 / (2 * (1 : ℝ) ^ 2) := by
  let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)
  let hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  let x₁ : ℝ → Bool → ℝ := fun _ b ↦ if b then 1 else -1
  let x₂ : ℝ → Bool → ℝ := fun _ b ↦ if b then -1 else 1
  have hint_eval : ∀ f : Bool → ℝ, ∫ b, f b ∂μ = (f true + f false) / 2 := fun f ↦ by
    simp only [μ, integral_smul_measure, integral_add_measure
      (integrable_dirac (by simp : ‖f true‖ₑ < ⊤)) (integrable_dirac (by simp : ‖f false‖ₑ < ⊤)),
      integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; ring
  have hmem₁ : MemLp (x₁ 0) 2 μ := MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (ae_of_all _ fun b ↦ by cases b <;> simp [x₁])
  have hmem₂ : MemLp (x₂ 0) 2 μ := MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (ae_of_all _ fun b ↦ by cases b <;> simp [x₂])
  have hsq₁ : (∫ ω, (x₁ 0 ω - 0) ^ 2 ∂μ) = (1 : ℝ) ^ 2 := by rw [hint_eval]; norm_num [x₁]
  have hsq₂ : (∫ ω, (x₂ 0 ω - 0) ^ 2 ∂μ) = (1 : ℝ) ^ 2 := by rw [hint_eval]; norm_num [x₂]
  have hcorr : trajectoryCrossCorr μ x₁ x₂ 0 1 0 = -1 := by
    rw [trajectoryCrossCorr_def, hint_eval]; norm_num [x₁, x₂]
  have hdist : trajectoryQuadDist μ x₁ x₂ 0 = 4 := by
    rw [trajectoryQuadDist_def, hint_eval]; norm_num [x₁, x₂]
  exact ⟨μ, hprob, x₁, x₂, hmem₁, hmem₂, hsq₁, hsq₂, hcorr, hdist,
    trajectoryCrossCorr_eq_one_sub one_ne_zero hmem₁ hmem₂ hsq₁ hsq₂⟩

end Papers.arxiv_2303_14815
