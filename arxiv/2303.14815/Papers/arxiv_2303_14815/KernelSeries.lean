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
public import Papers.arxiv_2303_14815.HopfBifurcation

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Kernel Series Framework and Exact ODE Mapping (`arXiv:2303.14815v2`)

Formalization of the general distributed-delay and single-delay differential equations, the Erlang
kernel gamma-density identification, moments, and inverse parameter recovery ($T = (x + 1)/y$,
$N = x + 1$), the $(N + 1)$-dimensional Erlang kernel-series ordinary differential equation system,
its integration-by-parts derivation and exact bidirectional equivalence with gamma-distributed delay
differential equations (including sharpness of past boundedness), the $N \to \infty$ single-delay
recovery and $1/N$ residual asymptotics, and the contrast between the infinite-dimensional classical
state-history space and the $(N + 1)$-stage generalized state history from Section 2 of Nevermann
and Gros, *Mapping dynamical systems with distributed time delays to sets of ordinary differential
equations* (`arXiv:2303.14815v2`).

The underlying analytic properties of the Erlang kernels $K_m^{(N, T)}$ (gamma-distribution
identification, normalization, mean, variance, relative width, convolution semigroup, weak Dirac
delta concentration, and linear chain trick on real Banach spaces) are imported from
`PaperLib.Dynamics.DistributedDelay.ErlangChain`.

## Main declarations

- `Papers.arxiv_2303_14815.IsDistributedDelayDDESolution`,
  `Papers.arxiv_2303_14815.IsDistributedDelayDDESolution.continuous`,
  `Papers.arxiv_2303_14815.isDistributedDelayDDESolution_const_iff`,
  `Papers.arxiv_2303_14815.IsSingleDelayDDESolution`,
  `Papers.arxiv_2303_14815.IsSingleDelayDDESolution.continuous`,
  `Papers.arxiv_2303_14815.isSingleDelayDDESolution_zero_delay_iff`,
  `Papers.arxiv_2303_14815.isSingleDelayDDESolution_linear_iff`: general distributed-delay and
  single-delay DDE solutions on real normed spaces, automatic continuity, equilibrium
  characterization, zero-delay ODE reduction, and specialization to
  `Papers.arxiv_2303_14815.IsLinearDDESolution`.
- `Papers.arxiv_2303_14815.erlangKernel_eq_gammaPDFReal_recall`,
  `Papers.arxiv_2303_14815.isTimeDelayKernel_erlangKernel_recall`,
  `Papers.arxiv_2303_14815.erlangKernel_mean`, `Papers.arxiv_2303_14815.erlangKernel_variance`,
  `Papers.arxiv_2303_14815.erlangKernel_relativeWidth`,
  `Papers.arxiv_2303_14815.erlangKernel_self_relativeWidth`: Section 2 recalls of gamma PDF
  identification, time-delay kernel normalization, mean $\mu = m T / N$, variance
  $\sigma^2 = m T^2 / N^2$, and relative width $\sigma / \mu = 1 / \sqrt{m}$ for
  `Dynamics.erlangKernel`.
- `Papers.arxiv_2303_14815.erlangKernel_of_proportional_gamma`,
  `Papers.arxiv_2303_14815.gammaShape_inverse_relations`,
  `Papers.arxiv_2303_14815.not_isTimeDelayKernel_rpow_mul_exp_const`,
  `Papers.arxiv_2303_14815.not_isTimeDelayKernel_rpow_mul_exp_pos`: inverse parameter recovery
  $T = (x + 1) / y$, $N = x + 1$ from normalized gamma-shaped delay kernels
  $c \tau^n \mathrm{e}^{-y \tau}$, and Case-1 disproofs of the literal
  $\tau^x \mathrm{e}^y$ and $\tau^x \mathrm{e}^{y \tau}$ expressions.
- `Papers.arxiv_2303_14815.erlangKernelChain`, `Papers.arxiv_2303_14815.erlangKernelChain_last`,
  `Papers.arxiv_2303_14815.isBoundedOnPast_erlangKernelChain`,
  `Papers.arxiv_2303_14815.hasDerivAt_erlangKernelChain_succ`,
  `Papers.arxiv_2303_14815.integral_erlangKernelChain_deriv`,
  `Papers.arxiv_2303_14815.neg_integral_erlangKernelChain_deriv_tau`,
  `Papers.arxiv_2303_14815.integral_erlangKernelChain_deriv_eq`: the $(N + 1)$-stage auxiliary
  variable chain $x_0 = x$, $x_m = \mathcal{M}_{K_m^{(N, T)}} x$ ($1 \le m \le N$), recursive ODEs
  $\dot{x}_m = (x_{m - 1} - x_m) / (T / N)$, and integration-by-parts derivation.
- `Papers.arxiv_2303_14815.kernelSeriesVectorField`,
  `Papers.arxiv_2303_14815.IsKernelSeriesODESolution`,
  `Papers.arxiv_2303_14815.isKernelSeriesODESolution_iff_hasDerivAt_pi`,
  `Papers.arxiv_2303_14815.isKernelSeriesODESolution_erlangKernelChain`,
  `Papers.arxiv_2303_14815.eq_erlangKernelChain_of_isKernelSeriesODESolution`,
  `Papers.arxiv_2303_14815.isDistributedDelayDDESolution_of_isKernelSeriesODESolution`,
  `Papers.arxiv_2303_14815.isKernelSeriesODESolution_iff`,
  `Papers.arxiv_2303_14815.erlangChain_pastBoundedness_sharp`,
  `Papers.arxiv_2303_14815.kernelSeriesVectorField_linear_eq_mulVec`,
  `Papers.arxiv_2303_14815.isKernelSeriesODESolution_linear_iff`: the $(N + 1)$-dimensional
  kernel-series ODE system, exact bidirectional equivalence with the $K_N^{(N, T)}$
  distributed-delay DDE on past-bounded trajectories, past-boundedness sharpness witness, and
  exact matrix bridge to `Papers.arxiv_2303_14815.linearDelayJacobian`.
- `Papers.arxiv_2303_14815.tendsto_erlangKernel_ratio_smul`,
  `Papers.arxiv_2303_14815.tendsto_erlangKernelChain_last`,
  `Papers.arxiv_2303_14815.tendsto_erlangKernelChain_last_of_continuous`,
  `Papers.arxiv_2303_14815.tendsto_kernelSeriesRHS`,
  `Papers.arxiv_2303_14815.norm_kernelSeriesRHS_sub_le`,
  `Papers.arxiv_2303_14815.tendsto_mul_kernelSeriesRHS_sub`: fixed-ratio weak Dirac-delta
  concentration, single-delay recovery $x_N(t) \to x(t - T)$, vector-field convergence,
  quantitative $O(1/N)$ residual bound, and exact $1/N$ asymptotic coefficient.
- `Papers.arxiv_2303_14815.stateHistorySegment`,
  `Papers.arxiv_2303_14815.stateHistorySegment_zero`,
  `Papers.arxiv_2303_14815.range_stateHistorySegment`,
  `Papers.arxiv_2303_14815.not_finite_stateHistorySpace`,
  `Papers.arxiv_2303_14815.not_finite_continuousStateHistory`,
  `Papers.arxiv_2303_14815.finrank_kernelSeriesStateSpace`,
  `Papers.arxiv_2303_14815.distributedMemory_erlangKernel_one_sin`,
  `Papers.arxiv_2303_14815.kernelSeries_nonvacuity_witness`: classical state-history segments on
  $[-T, 0)$, infinite-dimensionality of classical history spaces versus
  $\dim_{\mathbb{R}} \mathbb{R}^{N + 1} = N + 1$, and non-constant oscillatory global solution
  witness.

## Source correspondence

`paper.tex` (`arXiv:2303.14815v2`):
- `\label{sec:theory}` (Section 2, lines 220–482; Introduction lines 165–181; Figure 1):
  - `\eqref{eq:general_dde}`, `\eqref{eq:timeDelayKernel}`:
    `Papers.arxiv_2303_14815.IsDistributedDelayDDESolution`,
    `Papers.arxiv_2303_14815.IsSingleDelayDDESolution`,
    `Papers.arxiv_2303_14815.IsDistributedDelayDDESolution.continuous`,
    `Papers.arxiv_2303_14815.IsSingleDelayDDESolution.continuous`,
    `Papers.arxiv_2303_14815.isDistributedDelayDDESolution_const_iff`,
    `Papers.arxiv_2303_14815.isSingleDelayDDESolution_zero_delay_iff`,
    `Papers.arxiv_2303_14815.isSingleDelayDDESolution_linear_iff` (with
    `Dynamics.IsTimeDelayKernel` and `Dynamics.distributedMemory` in
    `PaperLib.Dynamics.DistributedDelay.ErlangChain`).
  - `\eqref{eq:kernel_gamma}`, `\eqref{eq:kernel_def}`, `\eqref{eq_mean_variance}`:
    `Papers.arxiv_2303_14815.erlangKernel_eq_gammaPDFReal_recall`,
    `Papers.arxiv_2303_14815.isTimeDelayKernel_erlangKernel_recall`,
    `Papers.arxiv_2303_14815.erlangKernel_mean`,
    `Papers.arxiv_2303_14815.erlangKernel_variance`,
    `Papers.arxiv_2303_14815.erlangKernel_relativeWidth`,
    `Papers.arxiv_2303_14815.erlangKernel_self_relativeWidth` (recalling `Dynamics.erlangKernel`
    and its moment formulas from `PaperLib.Dynamics.DistributedDelay.ErlangChain`).
  - Inverse gamma-parameter passage (lines 318–324):
    `Papers.arxiv_2303_14815.erlangKernel_of_proportional_gamma`,
    `Papers.arxiv_2303_14815.gammaShape_inverse_relations`,
    `Papers.arxiv_2303_14815.not_isTimeDelayKernel_rpow_mul_exp_const`,
    `Papers.arxiv_2303_14815.not_isTimeDelayKernel_rpow_mul_exp_pos`.
  - `\eqref{eq_def_x_m}`, `\eqref{eq_dot_x_m}`, `\eqref{eq:dot_m_derivation}`:
    `Papers.arxiv_2303_14815.erlangKernelChain`,
    `Papers.arxiv_2303_14815.erlangKernelChain_last`,
    `Papers.arxiv_2303_14815.isBoundedOnPast_erlangKernelChain`,
    `Papers.arxiv_2303_14815.hasDerivAt_erlangKernelChain_succ`,
    `Papers.arxiv_2303_14815.integral_erlangKernelChain_deriv`,
    `Papers.arxiv_2303_14815.neg_integral_erlangKernelChain_deriv_tau`,
    `Papers.arxiv_2303_14815.integral_erlangKernelChain_deriv_eq`.
  - `\eqref{eq:kernel_approx}`: `Papers.arxiv_2303_14815.kernelSeriesVectorField`,
    `Papers.arxiv_2303_14815.IsKernelSeriesODESolution`,
    `Papers.arxiv_2303_14815.isKernelSeriesODESolution_iff_hasDerivAt_pi`,
    `Papers.arxiv_2303_14815.isKernelSeriesODESolution_erlangKernelChain`,
    `Papers.arxiv_2303_14815.eq_erlangKernelChain_of_isKernelSeriesODESolution`,
    `Papers.arxiv_2303_14815.isDistributedDelayDDESolution_of_isKernelSeriesODESolution`,
    `Papers.arxiv_2303_14815.isKernelSeriesODESolution_iff`,
    `Papers.arxiv_2303_14815.erlangChain_pastBoundedness_sharp`,
    `Papers.arxiv_2303_14815.kernelSeriesVectorField_linear_eq_mulVec`,
    `Papers.arxiv_2303_14815.isKernelSeriesODESolution_linear_iff`.
  - `\eqref{eq:N_infty_delta}`, `\eqref{eq:x_x_N}` (Introduction lines 168–171; Figure 1):
    `Papers.arxiv_2303_14815.tendsto_erlangKernel_ratio_smul`,
    `Papers.arxiv_2303_14815.tendsto_erlangKernelChain_last`,
    `Papers.arxiv_2303_14815.tendsto_erlangKernelChain_last_of_continuous`,
    `Papers.arxiv_2303_14815.tendsto_kernelSeriesRHS`,
    `Papers.arxiv_2303_14815.norm_kernelSeriesRHS_sub_le`,
    `Papers.arxiv_2303_14815.tendsto_mul_kernelSeriesRHS_sub`,
    `Papers.arxiv_2303_14815.distributedMemory_erlangKernel_one_sin`,
    `Papers.arxiv_2303_14815.kernelSeries_nonvacuity_witness`.
  - `\label{eq:state_history}` (lines 433–482): `Papers.arxiv_2303_14815.stateHistorySegment`,
    `Papers.arxiv_2303_14815.stateHistorySegment_zero`,
    `Papers.arxiv_2303_14815.range_stateHistorySegment`,
    `Papers.arxiv_2303_14815.not_finite_stateHistorySpace`,
    `Papers.arxiv_2303_14815.not_finite_continuousStateHistory`,
    `Papers.arxiv_2303_14815.finrank_kernelSeriesStateSpace`.

## Formalization notes

- **Minor Case-1 typographical note (`paper.tex:318–324`,
  `arXiv:2303.14815v2`, Section 2)**: the display text writes $K(\tau) \propto \tau^x \mathrm{e}^y$
  (omitting the $-\tau$ factor in the exponential), whereas the inverse relations
  $T = (x + 1) / y$ and $N = x + 1$ refer to the normalized gamma-shaped delay kernel
  $K(\tau) \propto \tau^x \mathrm{e}^{-y \tau}$ on $[0, \infty)$ ($x = N - 1 \in \mathbb{N}$,
  $y = N / T > 0$). Under literal readings without $-\tau$ in the exponent, neither
  $\tau \mapsto c \tau^x \mathrm{e}^y$ nor $\tau \mapsto c \tau^x \mathrm{e}^{y \tau}$
  ($c > 0$, $x \ge 0$, $y > 0$) is integrable on $(0, \infty)$, disproved in
  `Papers.arxiv_2303_14815.not_isTimeDelayKernel_rpow_mul_exp_const` and
  `Papers.arxiv_2303_14815.not_isTimeDelayKernel_rpow_mul_exp_pos`. The sharp parameter recovery
  for $K(\tau) = c \tau^n \mathrm{e}^{-y \tau}\mathbf{1}_{[0, \infty)}(\tau)$ and the inverse
  identities for `Dynamics.erlangKernel N T N` are proved in
  `Papers.arxiv_2303_14815.erlangKernel_of_proportional_gamma` and
  `Papers.arxiv_2303_14815.gammaShape_inverse_relations`.
-/

public section

namespace Papers.arxiv_2303_14815

open Dynamics Filter MeasureTheory Set
open scoped Polynomial Topology

/-! ### 1. General Distributed-Delay and Single-Delay Differential Equations -/

section GeneralDDE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A trajectory $x : \mathbb{R} \to E$ in a real normed space is a global classical solution of
the distributed-delay differential equation $\dot{x}(t) = F(t, x(t), h(t))$ with history functional
$h(t) = \int_0^\infty K(\tau)\, x(t - \tau)\,\mathrm{d}\tau$. -/
def IsDistributedDelayDDESolution (F : ℝ → E → E → E) (K : ℝ → ℝ) (x : ℝ → E) : Prop :=
  ∀ t : ℝ, HasDerivAt x (F t (x t) (distributedMemory K x t)) t

theorem isDistributedDelayDDESolution_def (F : ℝ → E → E → E) (K : ℝ → ℝ) (x : ℝ → E) :
    IsDistributedDelayDDESolution F K x =
      ∀ t : ℝ, HasDerivAt x (F t (x t) (distributedMemory K x t)) t := by
  rfl

@[simp, grind =]
theorem isDistributedDelayDDESolution_iff {F : ℝ → E → E → E} {K : ℝ → ℝ} {x : ℝ → E} :
    IsDistributedDelayDDESolution F K x ↔
      ∀ t : ℝ, HasDerivAt x (F t (x t) (distributedMemory K x t)) t := by
  rfl

/-- Every global classical solution of a distributed-delay differential equation is continuous on
$\mathbb{R}$. -/
theorem IsDistributedDelayDDESolution.continuous {F : ℝ → E → E → E} {K : ℝ → ℝ} {x : ℝ → E}
    (hx : IsDistributedDelayDDESolution F K x) : Continuous x :=
  Differentiable.continuous fun t ↦ (hx t).differentiableAt

/-- For any normalized time-delay kernel $K$ on a real Banach space $E$, a constant trajectory
$t \mapsto c$ solves the distributed-delay DDE if and only if $F(t, c, c) = 0$ for all
$t \in \mathbb{R}$. -/
theorem isDistributedDelayDDESolution_const_iff [CompleteSpace E] {F : ℝ → E → E → E}
    {K : ℝ → ℝ} [IsTimeDelayKernel K] {c : E} :
    IsDistributedDelayDDESolution F K (fun _ ↦ c) ↔ ∀ t : ℝ, F t c c = 0 := by
  rw [isDistributedDelayDDESolution_iff]
  constructor
  · intro h t
    have hd := h t
    rw [distributedMemory_const c t] at hd
    exact ((hasDerivAt_const t c).unique hd).symm
  · intro h t
    rw [distributedMemory_const c t, h t]
    exact hasDerivAt_const t c

/-- A trajectory $x : \mathbb{R} \to E$ in a real normed space is a global classical solution of
the single-delay differential equation $\dot{x}(t) = F(t, x(t), x(t - T))$ with delay $T$. -/
def IsSingleDelayDDESolution (F : ℝ → E → E → E) (T : ℝ) (x : ℝ → E) : Prop :=
  ∀ t : ℝ, HasDerivAt x (F t (x t) (x (t - T))) t

theorem isSingleDelayDDESolution_def (F : ℝ → E → E → E) (T : ℝ) (x : ℝ → E) :
    IsSingleDelayDDESolution F T x =
      ∀ t : ℝ, HasDerivAt x (F t (x t) (x (t - T))) t := by
  rfl

@[simp, grind =]
theorem isSingleDelayDDESolution_iff {F : ℝ → E → E → E} {T : ℝ} {x : ℝ → E} :
    IsSingleDelayDDESolution F T x ↔
      ∀ t : ℝ, HasDerivAt x (F t (x t) (x (t - T))) t := by
  rfl

/-- Every global classical solution of a single-delay differential equation is continuous on
$\mathbb{R}$. -/
theorem IsSingleDelayDDESolution.continuous {F : ℝ → E → E → E} {T : ℝ} {x : ℝ → E}
    (hx : IsSingleDelayDDESolution F T x) : Continuous x :=
  Differentiable.continuous fun t ↦ (hx t).differentiableAt

/-- At zero delay $T = 0$, a single-delay DDE reduces to the ordinary differential equation
$\dot{x}(t) = F(t, x(t), x(t))$. -/
theorem isSingleDelayDDESolution_zero_delay_iff {F : ℝ → E → E → E} {x : ℝ → E} :
    IsSingleDelayDDESolution F 0 x ↔ ∀ t : ℝ, HasDerivAt x (F t (x t) (x t)) t := by
  simp

end GeneralDDE

/-- Specialization of `IsSingleDelayDDESolution` to the scalar affine-linear delay vector field
$F(t, x_0, h) = -c - b x_0 - a h$ recovers `IsLinearDDESolution`. -/
theorem isSingleDelayDDESolution_linear_iff (a b c T : ℝ) (x : ℝ → ℝ) :
    IsSingleDelayDDESolution (fun _ x₀ h ↦ -c - b * x₀ - a * h) T x ↔
      IsLinearDDESolution a b c T x := by
  rw [isSingleDelayDDESolution_iff, isLinearDDESolution_iff]

/-! ### 2. Erlang Kernel Properties, Auxiliary Chain, and $(N + 1)$-Dimensional ODE System -/

/-- Gamma-density identification of the Erlang kernel $K_m^{(N, T)}(\tau)$ for $N, m \ge 1$ and
$T > 0$ (`\eqref{eq:kernel_gamma}`, `\eqref{eq:kernel_def}`). -/
theorem erlangKernel_eq_gammaPDFReal_recall {N : ℕ} {T : ℝ} {m : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T) (τ : ℝ) :
    erlangKernel N T m τ = ProbabilityTheory.gammaPDFReal (m : ℝ) ((N : ℝ) / T) τ :=
  Dynamics.erlangKernel_eq_gammaPDFReal hN hm hT τ

/-- Every Erlang kernel $K_m^{(N, T)}$ with $N, m \ge 1$ and $T > 0$ is a normalized time-delay
kernel (`\eqref{eq:timeDelayKernel}`, `\eqref{eq:kernel_def}`). -/
theorem isTimeDelayKernel_erlangKernel_recall {N : ℕ} {T : ℝ} {m : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T) :
    IsTimeDelayKernel (erlangKernel N T m) :=
  Dynamics.isTimeDelayKernel_erlangKernel hN hm hT

/-- Mean delay $\mu = m T / N$ of the Erlang kernel $K_m^{(N, T)}$ (`\eqref{eq_mean_variance}`). -/
theorem erlangKernel_mean {N : ℕ} {T : ℝ} {m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T) :
    delayKernelMean (erlangKernel N T m) = (m : ℝ) * T / (N : ℝ) :=
  Dynamics.delayKernelMean_erlangKernel hN hm hT

/-- Delay variance $\sigma^2 = m T^2 / N^2$ of the Erlang kernel $K_m^{(N, T)}$
(`\eqref{eq_mean_variance}`). -/
theorem erlangKernel_variance {N : ℕ} {T : ℝ} {m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T) :
    delayKernelVariance (erlangKernel N T m) = (m : ℝ) * T ^ 2 / (N : ℝ) ^ 2 :=
  Dynamics.delayKernelVariance_erlangKernel hN hm hT

/-- Relative width $\sigma / \mu = 1 / \sqrt{m}$ of the Erlang kernel $K_m^{(N, T)}$
(`\eqref{eq_mean_variance}`). -/
theorem erlangKernel_relativeWidth {N : ℕ} {T : ℝ} {m : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T) :
    delayKernelRelativeWidth (erlangKernel N T m) = 1 / Real.sqrt (m : ℝ) :=
  Dynamics.delayKernelRelativeWidth_erlangKernel hN hm hT

/-- Relative width $\sigma / \mu = 1 / \sqrt{N}$ of the terminal Erlang kernel $K_N^{(N, T)}$
(`\eqref{eq_mean_variance}`). -/
theorem erlangKernel_self_relativeWidth {N : ℕ} {T : ℝ} (hN : 1 ≤ N) (hT : 0 < T) :
    delayKernelRelativeWidth (erlangKernel N T N) = 1 / Real.sqrt (N : ℝ) :=
  Dynamics.delayKernelRelativeWidth_erlangKernel_self hN hT

/-- Normalization and inverse parameter recovery for an integer-exponent gamma-shaped delay kernel
$K(\tau) = c \tau^n \mathrm{e}^{-y \tau}\mathbf{1}_{[0, \infty)}(\tau)$ ($n \in \mathbb{N}$,
$y, c > 0$): if $\int_0^\infty K(\tau)\,\mathrm{d}\tau = 1$, then $K = K_N^{(N, T)}$ with
$N = n + 1$ and $T = N / y$, $c = y^N / n!$, mean $(n + 1) / y$, and variance $(n + 1) / y^2$
(sharp counterpart to `paper.tex:318–324`). -/
theorem erlangKernel_of_proportional_gamma {n : ℕ} {y c : ℝ} (hy : 0 < y) (hc : 0 < c)
    (hint : ∫ τ in Set.Ioi (0 : ℝ),
      (if 0 ≤ τ then c * τ ^ n * Real.exp (-y * τ) else 0) = 1) :
    let K : ℝ → ℝ := fun τ ↦ if 0 ≤ τ then c * τ ^ n * Real.exp (-y * τ) else 0
    let N : ℕ := n + 1
    let T : ℝ := (N : ℝ) / y
    K = erlangKernel N T N ∧
      c = y ^ N / (n.factorial : ℝ) ∧
      delayKernelMean K = (n + 1 : ℝ) / y ∧
      delayKernelVariance K = (n + 1 : ℝ) / y ^ 2 := by
  intro K N T
  have hN : 1 ≤ N := Nat.succ_pos n
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hT : 0 < T := div_pos hN_pos hy
  have hy_ne : y ≠ 0 := hy.ne'
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  let α : ℝ := c * (n.factorial : ℝ) / y ^ N
  have hK_mul : ∀ τ : ℝ, K τ = α * erlangKernel N T N τ := fun τ ↦ by
    rcases lt_or_ge τ 0 with hτ | hτ
    · rw [erlangKernel_of_neg hτ, mul_zero]
      dsimp only [K]
      exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hτ)
    · rw [erlangKernel_of_nonneg hτ]
      dsimp only [K, α, N, T]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hτ h]
      simp only [Nat.add_sub_cancel, div_pow, Nat.cast_add, Nat.cast_one]
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hexp : -((n : ℝ) + 1) * τ / (((n : ℝ) + 1) / y) = -y * τ := by field_simp
      rw [hexp]
      field_simp
  have hint_eq : ∫ τ in Set.Ioi (0 : ℝ), K τ = α := by
    calc
      ∫ τ in Set.Ioi (0 : ℝ), K τ =
          ∫ τ in Set.Ioi (0 : ℝ), α * erlangKernel N T N τ := by simp_rw [hK_mul]
      _ = α * ∫ τ in Set.Ioi (0 : ℝ), erlangKernel N T N τ := integral_const_mul α _
      _ = α := by rw [integral_Ioi_erlangKernel hN hN hT, mul_one]
  have hα : α = 1 := hint_eq.symm.trans hint
  have hK_eq : K = erlangKernel N T N := funext fun τ ↦ by rw [hK_mul τ, hα, one_mul]
  have hc_eq : c = y ^ N / (n.factorial : ℝ) := by
    dsimp only [α] at hα
    rw [div_eq_one_iff_eq (pow_ne_zero N hy_ne)] at hα
    exact eq_div_of_mul_eq hfac_ne hα
  refine ⟨hK_eq, hc_eq, ?_, ?_⟩
  · rw [hK_eq, delayKernelMean_erlangKernel_self hN hT]
    dsimp only [T, N]
    push_cast
    rfl
  · rw [hK_eq, delayKernelVariance_erlangKernel_self hN hT]
    dsimp only [T, N]
    push_cast
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-- Inverse parameter recovery for the terminal Erlang kernel $K_N^{(N, T)}$ ($N \ge 1$, $T > 0$):
setting $x = N - 1$ and $y = N / T$ yields $x + 1 = N$, $(x + 1) / y = T$, and
$K_N^{(N, T)}(\tau) = (y^N / (N - 1)!) \tau^{N - 1} \mathrm{e}^{-y \tau}$ for all $\tau \ge 0$
(`paper.tex:318–324`). -/
theorem gammaShape_inverse_relations {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 < T) :
    let x : ℝ := (N : ℝ) - 1
    let y : ℝ := (N : ℝ) / T
    x + 1 = (N : ℝ) ∧
      (x + 1) / y = T ∧
      ∀ τ : ℝ, 0 ≤ τ →
        erlangKernel N T N τ =
          (y ^ N / ((N - 1).factorial : ℝ)) * τ ^ (N - 1) * Real.exp (-y * τ) := by
  intro x y
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hT_ne : T ≠ 0 := hT.ne'
  have hfac_ne : ((N - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  refine ⟨by dsimp only [x]; ring, ?_, fun τ hτ ↦ ?_⟩
  · dsimp only [x, y]
    field_simp
    ring
  · rw [erlangKernel_of_nonneg hτ]
    dsimp only [y]
    rw [div_pow, show -(N : ℝ) * τ / T = -((N : ℝ) / T) * τ by ring]
    field_simp

private lemma not_isTimeDelayKernel_of_pos_le_Ioi_one {K : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hle : ∀ τ : ℝ, 1 < τ → C ≤ K τ) : ¬ IsTimeDelayKernel K := by
  intro hK
  have hK_Ioi1 : IntegrableOn K (Set.Ioi (1 : ℝ)) MeasureTheory.volume :=
    hK.integrableOn_Ioi.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hC_int : IntegrableOn (fun _ : ℝ ↦ C) (Set.Ioi (1 : ℝ)) MeasureTheory.volume := by
    refine Integrable.mono' hK_Ioi1 aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ1 : 1 < τ := Set.mem_Ioi.mp hτ
    rw [Real.norm_of_nonneg hC.le]
    exact hle τ hτ1
  rw [integrableOn_const_iff, Real.volume_Ioi, lt_self_iff_false, or_false, eNorm_eq_zero] at hC_int
  exact hC.ne' hC_int

/-- Case-1 typographical-note disproof for `paper.tex:319`
(`arXiv:2303.14815v2`, Section 2): when $K(\tau) \propto \tau^x \mathrm{e}^y$ is read literally
without $-\tau$ in the exponent, $K$ is bounded below by $c \mathrm{e}^y > 0$ on $(1, \infty)$
and hence fails Lebesgue integrability on $(0, \infty)$ for all $c > 0$, $x \ge 0$,
$y \in \mathbb{R}$. -/
theorem not_isTimeDelayKernel_rpow_mul_exp_const {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (y : ℝ) :
    ¬ IsTimeDelayKernel (fun τ ↦ if 0 ≤ τ then c * τ ^ x * Real.exp y else 0) := by
  refine not_isTimeDelayKernel_of_pos_le_Ioi_one (mul_pos hc (Real.exp_pos y)) fun τ hτ ↦ ?_
  have hτ0 : 0 ≤ τ := zero_le_one.trans hτ.le
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hτ0 h]
  have hpow : 1 ≤ τ ^ x := Real.one_le_rpow hτ.le hx
  calc
    c * Real.exp y = c * 1 * Real.exp y := by ring
    _ ≤ c * τ ^ x * Real.exp y := by gcongr

/-- Case-1 typographical-note disproof for `paper.tex:319`
(`arXiv:2303.14815v2`, Section 2): even when $\tau$ is restored in the exponent without the minus
sign ($K(\tau) \propto \tau^x \mathrm{e}^{y \tau}$ with $y > 0$), $K$ is bounded below by
$c > 0$ on $(1, \infty)$ and hence is not a time-delay kernel for any $c > 0$, $x \ge 0$,
$y > 0$. -/
theorem not_isTimeDelayKernel_rpow_mul_exp_pos {c x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x)
    (hy : 0 < y) :
    ¬ IsTimeDelayKernel (fun τ ↦ if 0 ≤ τ then c * τ ^ x * Real.exp (y * τ) else 0) := by
  refine not_isTimeDelayKernel_of_pos_le_Ioi_one hc fun τ hτ ↦ ?_
  have hτ0 : 0 ≤ τ := zero_le_one.trans hτ.le
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hτ0 h]
  have hpow : 1 ≤ τ ^ x := Real.one_le_rpow hτ.le hx
  have hexp : 1 ≤ Real.exp (y * τ) := Real.one_le_exp (mul_nonneg hy.le hτ0)
  calc
    c = c * 1 * 1 := by ring
    _ ≤ c * τ ^ x * Real.exp (y * τ) := by gcongr

section KernelSeriesNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $(N + 1)$-component Erlang memory chain associated with a trajectory $x : \mathbb{R} \to E$:
stage $0$ is the primary trajectory $x_0 = x$, and stage $m + 1$ ($0 \le m < N$) is the Erlang
distributed memory $x_{m + 1}(t) = \int_0^\infty K_{m + 1}^{(N, T)}(\tau)\, x(t - \tau)\,
\mathrm{d}\tau$. -/
noncomputable def erlangKernelChain (N : ℕ) (T : ℝ) (x : ℝ → E) : Fin (N + 1) → ℝ → E :=
  Fin.cases x (fun m ↦ distributedMemory (erlangKernel N T (m.val + 1)) x)

theorem erlangKernelChain_def (N : ℕ) (T : ℝ) (x : ℝ → E) :
    erlangKernelChain N T x =
      Fin.cases x (fun m ↦ distributedMemory (erlangKernel N T (m.val + 1)) x) := by
  rfl

@[simp, grind =]
theorem erlangKernelChain_zero (N : ℕ) (T : ℝ) (x : ℝ → E) :
    erlangKernelChain N T x 0 = x := by
  rfl

@[simp, grind =]
theorem erlangKernelChain_succ (N : ℕ) (T : ℝ) (x : ℝ → E) (m : Fin N) :
    erlangKernelChain N T x m.succ = distributedMemory (erlangKernel N T (m.val + 1)) x := by
  rfl

/-- For order $N \ge 1$, the terminal component of `erlangKernelChain N T x` at `Fin.last N` is the
$N$th Erlang distributed memory $\mathcal{M}_{K_N^{(N, T)}} x$. -/
theorem erlangKernelChain_last {N : ℕ} (hN : 1 ≤ N) (T : ℝ) (x : ℝ → E) :
    erlangKernelChain N T x (Fin.last N) = distributedMemory (erlangKernel N T N) x := by
  let m : Fin N := ⟨N - 1, by omega⟩
  have hlast : Fin.last N = m.succ := Fin.ext (by simp [m]; omega)
  rw [hlast, erlangKernelChain_succ]
  congr 2
  dsimp only [m]
  omega

/-- For $N \ge 1$ and $T > 0$, every component of `erlangKernelChain N T x` is bounded on the past
whenever $x$ is bounded on the past. -/
theorem isBoundedOnPast_erlangKernelChain {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 < T)
    {x : ℝ → E} (hx : IsBoundedOnPast x) (j : Fin (N + 1)) :
    IsBoundedOnPast (erlangKernelChain N T x j) := by
  refine Fin.cases ?_ (fun m ↦ ?_) j
  · simpa only [erlangKernelChain_zero] using hx
  · simpa only [erlangKernelChain_succ] using
      isBoundedOnPast_distributedMemory_erlangKernel hN (by omega : 1 ≤ m.val + 1) hT hx

/-- The $(N + 1)$-component time-dependent vector field of the $N$th-order kernel-series ODE system
with step scale $T_N = T / N$: component $0$ evaluates $F(t, y_0, y_N)$, and component $m + 1$
($0 \le m < N$) evaluates $(T / N)^{-1} \cdot (y_m - y_{m + 1})$. -/
noncomputable def kernelSeriesVectorField (N : ℕ) (T : ℝ) (F : ℝ → E → E → E)
    (t : ℝ) (y : Fin (N + 1) → E) : Fin (N + 1) → E :=
  Fin.cases (F t (y 0) (y (Fin.last N)))
    (fun m ↦ (T / (N : ℝ))⁻¹ • (y m.castSucc - y m.succ))

theorem kernelSeriesVectorField_def (N : ℕ) (T : ℝ) (F : ℝ → E → E → E)
    (t : ℝ) (y : Fin (N + 1) → E) :
    kernelSeriesVectorField N T F t y =
      Fin.cases (F t (y 0) (y (Fin.last N)))
        (fun m ↦ (T / (N : ℝ))⁻¹ • (y m.castSucc - y m.succ)) := by
  rfl

@[simp, grind =]
theorem kernelSeriesVectorField_zero (N : ℕ) (T : ℝ) (F : ℝ → E → E → E)
    (t : ℝ) (y : Fin (N + 1) → E) :
    kernelSeriesVectorField N T F t y 0 = F t (y 0) (y (Fin.last N)) := by
  rfl

@[simp, grind =]
theorem kernelSeriesVectorField_succ (N : ℕ) (T : ℝ) (F : ℝ → E → E → E)
    (t : ℝ) (y : Fin (N + 1) → E) (m : Fin N) :
    kernelSeriesVectorField N T F t y m.succ =
      (T / (N : ℝ))⁻¹ • (y m.castSucc - y m.succ) := by
  rfl

/-- An $(N + 1)$-tuple of trajectories $y : \mathrm{Fin}\,(N + 1) \to \mathbb{R} \to E$ is a global
classical solution of the $N$th-order kernel-series ODE system if each component $y_j$ has
derivative given by `kernelSeriesVectorField N T F t (fun k ↦ y k t) j` at every $t \in \mathbb{R}$.
-/
def IsKernelSeriesODESolution (N : ℕ) (T : ℝ) (F : ℝ → E → E → E)
    (y : Fin (N + 1) → ℝ → E) : Prop :=
  ∀ j : Fin (N + 1), ∀ t : ℝ,
    HasDerivAt (y j) (kernelSeriesVectorField N T F t (fun k ↦ y k t) j) t

theorem isKernelSeriesODESolution_def (N : ℕ) (T : ℝ) (F : ℝ → E → E → E)
    (y : Fin (N + 1) → ℝ → E) :
    IsKernelSeriesODESolution N T F y =
      ∀ j : Fin (N + 1), ∀ t : ℝ,
        HasDerivAt (y j) (kernelSeriesVectorField N T F t (fun k ↦ y k t) j) t := by
  rfl

@[simp, grind =]
theorem isKernelSeriesODESolution_iff_hasDerivAt {N : ℕ} {T : ℝ} {F : ℝ → E → E → E}
    {y : Fin (N + 1) → ℝ → E} :
    IsKernelSeriesODESolution N T F y ↔
      ∀ j : Fin (N + 1), ∀ t : ℝ,
        HasDerivAt (y j) (kernelSeriesVectorField N T F t (fun k ↦ y k t) j) t := by
  rfl

/-- Every component of a global classical solution of the kernel-series ODE system is continuous on
$\mathbb{R}$. -/
theorem IsKernelSeriesODESolution.continuous {N : ℕ} {T : ℝ} {F : ℝ → E → E → E}
    {y : Fin (N + 1) → ℝ → E} (hy : IsKernelSeriesODESolution N T F y) (j : Fin (N + 1)) :
    Continuous (y j) :=
  Differentiable.continuous fun t ↦ (hy j t).differentiableAt

/-- Componentwise `IsKernelSeriesODESolution` is equivalent to differentiability of the bundled
state-space curve $t \mapsto (j \mapsto y_j(t))$ in the product space $\mathrm{Fin}\,(N + 1) \to E$.
-/
theorem isKernelSeriesODESolution_iff_hasDerivAt_pi {N : ℕ} {T : ℝ} {F : ℝ → E → E → E}
    {y : Fin (N + 1) → ℝ → E} :
    IsKernelSeriesODESolution N T F y ↔
      ∀ t : ℝ, HasDerivAt (fun s j ↦ y j s)
        (kernelSeriesVectorField N T F t (fun j ↦ y j t)) t := by
  rw [isKernelSeriesODESolution_iff_hasDerivAt, forall_comm]
  exact forall_congr' fun _ ↦ hasDerivAt_pi.symm

/-- Change-of-differentiation-variable step $-\int_0^\infty K_{m + 1}^{(N, T)}(\tau)\,
\frac{\mathrm{d}}{\mathrm{d}\tau}[x(t - \tau)]\,\mathrm{d}\tau = \int_0^\infty
K_{m + 1}^{(N, T)}(\tau)\, x'(t - \tau)\,\mathrm{d}\tau$ in the integration-by-parts derivation. -/
theorem neg_integral_erlangKernelChain_deriv_tau {x : ℝ → E} (hx : ContDiff ℝ 1 x)
    (N : ℕ) (T : ℝ) (m : Fin N) (t : ℝ) :
    -(∫ τ in Set.Ioi (0 : ℝ), erlangKernel N T (m.val + 1) τ • deriv (fun s ↦ x (t - s)) τ) =
      ∫ τ in Set.Ioi (0 : ℝ), erlangKernel N T (m.val + 1) τ • deriv x (t - τ) := by
  have hd : ∀ τ : ℝ, deriv (fun s : ℝ ↦ x (t - s)) τ = -deriv x (t - τ) := fun τ ↦
    (((hx.differentiable_one.differentiableAt.hasDerivAt).scomp τ
      ((hasDerivAt_id' τ).const_sub t)).congr_deriv (by simp)).deriv
  simp_rw [hd, smul_neg, integral_neg, neg_neg]

end KernelSeriesNormed

section KernelSeriesBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Recursive ODE satisfied by the auxiliary memory variables $x_1, \dots, x_N$ on a real Banach
space: for $N \ge 1$, $T > 0$, and any continuous past-bounded trajectory $x : \mathbb{R} \to E$,
each stage $x_{m + 1}$ satisfies $\dot{x}_{m + 1}(t) = (T / N)^{-1} \cdot (x_m(t) - x_{m + 1}(t))$.
-/
theorem hasDerivAt_erlangKernelChain_succ {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 < T)
    {x : ℝ → E} (hx_cont : Continuous x) (hx_bdd : IsBoundedOnPast x) (m : Fin N) (t : ℝ) :
    HasDerivAt (erlangKernelChain N T x m.succ)
      ((T / (N : ℝ))⁻¹ •
        (erlangKernelChain N T x m.castSucc t - erlangKernelChain N T x m.succ t)) t := by
  have hchain := (forall_hasDerivAt_erlangChain_iff hN hT hx_cont
    (isBoundedOnPast_erlangKernelChain hN hT hx_bdd)).mpr
  exact hchain (fun _ _ ↦ rfl) m t

/-- Integration-by-parts evaluation of $\int_0^\infty K_{m + 1}^{(N, T)}(\tau)\, x'(t - \tau)\,
\mathrm{d}\tau$ as $(T / N)^{-1} \cdot (x_m(t) - x_{m + 1}(t))$ for $C^1$ trajectories $x$ with
past-bounded $x$ and $x'$. -/
theorem integral_erlangKernelChain_deriv {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 < T)
    {x : ℝ → E} (hx : ContDiff ℝ 1 x) (hx_bdd : IsBoundedOnPast x)
    (hdx_bdd : IsBoundedOnPast (deriv x)) (m : Fin N) (t : ℝ) :
    ∫ τ in Set.Ioi (0 : ℝ), erlangKernel N T (m.val + 1) τ • deriv x (t - τ) =
      (T / (N : ℝ))⁻¹ •
        (erlangKernelChain N T x m.castSucc t - erlangKernelChain N T x m.succ t) := by
  rcases m with ⟨k, hk⟩
  cases k with
  | zero =>
    have hcast : (⟨0, hk⟩ : Fin N).castSucc = 0 := Fin.ext rfl
    rw [hcast, erlangKernelChain_zero, erlangKernelChain_succ]
    exact integral_erlangKernel_smul_deriv_one hN hT hx hx_bdd hdx_bdd t
  | succ k =>
    let mprev : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    have hcast : (⟨k + 1, hk⟩ : Fin N).castSucc = mprev.succ := Fin.ext rfl
    rw [hcast, erlangKernelChain_succ, erlangKernelChain_succ]
    exact integral_erlangKernel_smul_deriv_succ hN (by omega : 1 ≤ k + 1) hT hx hx_bdd hdx_bdd t

/-- Full integration-by-parts identity equating $\int_0^\infty K_{m + 1}^{(N, T)}(\tau)\,
x'(t - \tau)\,\mathrm{d}\tau$ with $\dot{x}_{m + 1}(t)$ along `erlangKernelChain N T x`. -/
theorem integral_erlangKernelChain_deriv_eq {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 < T)
    {x : ℝ → E} (hx : ContDiff ℝ 1 x) (hx_bdd : IsBoundedOnPast x)
    (hdx_bdd : IsBoundedOnPast (deriv x)) (m : Fin N) (t : ℝ) :
    ∫ τ in Set.Ioi (0 : ℝ), erlangKernel N T (m.val + 1) τ • deriv x (t - τ) =
      deriv (erlangKernelChain N T x m.succ) t := by
  rw [integral_erlangKernelChain_deriv hN hT hx hx_bdd hdx_bdd m t,
    (hasDerivAt_erlangKernelChain_succ hN hT hx.continuous hx_bdd m t).deriv]

/-- **Forward DDE-to-ODE mapping**: if $N \ge 1$, $T > 0$, and $x : \mathbb{R} \to E$ is a
past-bounded global solution of the distributed-delay DDE with terminal Erlang kernel
$K_N^{(N, T)}$, then `erlangKernelChain N T x` is a global solution of the $(N + 1)$-component
kernel-series ODE system. -/
theorem isKernelSeriesODESolution_erlangKernelChain {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 < T)
    {F : ℝ → E → E → E} {x : ℝ → E} (hx_bdd : IsBoundedOnPast x)
    (hx_dde : IsDistributedDelayDDESolution F (erlangKernel N T N) x) :
    IsKernelSeriesODESolution N T F (erlangKernelChain N T x) := by
  intro j t
  refine Fin.cases ?_ (fun m ↦ ?_) j
  · rw [erlangKernelChain_zero, kernelSeriesVectorField_zero, erlangKernelChain_zero,
      erlangKernelChain_last hN]
    exact hx_dde t
  · rw [kernelSeriesVectorField_succ]
    exact hasDerivAt_erlangKernelChain_succ hN hT hx_dde.continuous hx_bdd m t

/-- **Unique past-bounded chain reconstruction**: if $N \ge 1$, $T > 0$, and $y$ is a global
solution of the kernel-series ODE system whose components are all bounded on the past, then
$y = \mathrm{erlangKernelChain}\,N\,T\,(y_0)$. -/
theorem eq_erlangKernelChain_of_isKernelSeriesODESolution {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 < T)
    {F : ℝ → E → E → E} {y : Fin (N + 1) → ℝ → E}
    (hy_bdd : ∀ j : Fin (N + 1), IsBoundedOnPast (y j))
    (hy : IsKernelSeriesODESolution N T F y) :
    y = erlangKernelChain N T (y 0) := by
  have hmem := (forall_hasDerivAt_erlangChain_iff hN hT (hy.continuous 0) hy_bdd).mp
    fun m t ↦ by simpa only [kernelSeriesVectorField_succ] using hy m.succ t
  ext j t
  refine Fin.cases rfl (fun m ↦ ?_) j
  rw [erlangKernelChain_succ]
  exact hmem m t

/-- **Converse ODE-to-DDE mapping**: if $N \ge 1$, $T > 0$, and $y$ is a global solution of the
kernel-series ODE system whose components are all bounded on the past, then $y_0$ solves the
distributed-delay DDE with terminal Erlang kernel $K_N^{(N, T)}$. -/
theorem isDistributedDelayDDESolution_of_isKernelSeriesODESolution {N : ℕ} (hN : 1 ≤ N)
    {T : ℝ} (hT : 0 < T) {F : ℝ → E → E → E} {y : Fin (N + 1) → ℝ → E}
    (hy_bdd : ∀ j : Fin (N + 1), IsBoundedOnPast (y j))
    (hy : IsKernelSeriesODESolution N T F y) :
    IsDistributedDelayDDESolution F (erlangKernel N T N) (y 0) := by
  have hy_eq := eq_erlangKernelChain_of_isKernelSeriesODESolution hN hT hy_bdd hy
  intro t
  have h0 := hy 0 t
  rw [kernelSeriesVectorField_zero, congrFun (congrFun hy_eq (Fin.last N)) t,
    erlangKernelChain_last hN] at h0
  exact h0

/-- **Exact bidirectional kernel-series equivalence**: for $N \ge 1$, $T > 0$, and past-bounded
component trajectories $y_0, \dots, y_N : \mathbb{R} \to E$ in a real Banach space, $y$ solves the
$(N + 1)$-component kernel-series ODE system if and only if $y_0$ solves the distributed-delay DDE
with kernel $K_N^{(N, T)}$ and $y = \mathrm{erlangKernelChain}\,N\,T\,(y_0)$. -/
theorem isKernelSeriesODESolution_iff {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 < T)
    {F : ℝ → E → E → E} {y : Fin (N + 1) → ℝ → E}
    (hy_bdd : ∀ j : Fin (N + 1), IsBoundedOnPast (y j)) :
    IsKernelSeriesODESolution N T F y ↔
      IsDistributedDelayDDESolution F (erlangKernel N T N) (y 0) ∧
        y = erlangKernelChain N T (y 0) := by
  constructor
  · exact fun hy ↦ ⟨isDistributedDelayDDESolution_of_isKernelSeriesODESolution hN hT hy_bdd hy,
      eq_erlangKernelChain_of_isKernelSeriesODESolution hN hT hy_bdd hy⟩
  · rintro ⟨hdde, hy_eq⟩
    rw [hy_eq]
    exact isKernelSeriesODESolution_erlangKernelChain hN hT (hy_bdd 0) hdde

end KernelSeriesBanach

/-- Sharpness of the past-boundedness hypothesis in `isKernelSeriesODESolution_iff`: for every
$N \ge 1$ and $T > 0$, the witness `Dynamics.unboundedPastChainWitness N T` satisfies the auxiliary
chain ODE $\dot{y}_1 = (T / N)^{-1} (y_0 - y_1)$ everywhere on $\mathbb{R}$, is not bounded on the
past, and fails the Erlang memory identity at $t = 0$. -/
theorem erlangChain_pastBoundedness_sharp {N : ℕ} {T : ℝ} (hN : 1 ≤ N) (hT : 0 < T) :
    (∀ t : ℝ, HasDerivAt (unboundedPastChainWitness N T 1)
      ((T / (N : ℝ))⁻¹ • (unboundedPastChainWitness N T 0 t -
        unboundedPastChainWitness N T 1 t)) t) ∧
    ¬ IsBoundedOnPast (unboundedPastChainWitness N T 1) ∧
    unboundedPastChainWitness N T 1 0 ≠
      distributedMemory (erlangKernel N T 1) (unboundedPastChainWitness N T 0) 0 :=
  ⟨Dynamics.hasDerivAt_unboundedPastChainWitness hN hT,
    Dynamics.not_isBoundedOnPast_unboundedPastChainWitness hN hT,
    Dynamics.unboundedPastChainWitness_one_zero_ne_distributedMemory N T⟩

/-- Exact matrix-vector bridge to the linear local-regime Jacobian: for the homogeneous linear delay
vector field $F(t, x_0, h) = -b x_0 - a h$, `kernelSeriesVectorField` coincides with multiplication
by `linearDelayJacobian N T a b`. -/
theorem kernelSeriesVectorField_linear_eq_mulVec (N : ℕ) (T a b t : ℝ) (y : Fin (N + 1) → ℝ) :
    kernelSeriesVectorField N T (fun _ x₀ h ↦ -b * x₀ - a * h) t y =
      (linearDelayJacobian N T a b).mulVec y := by
  ext j
  refine Fin.cases ?_ (fun m ↦ ?_) j
  · simp only [kernelSeriesVectorField_zero, Matrix.mulVec, dotProduct,
      linearDelayJacobian_zero_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · have hne : m.succ ≠ m.castSucc := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_succ, Fin.val_castSucc] at hv
      omega
    simp only [kernelSeriesVectorField_succ, smul_eq_mul, Matrix.mulVec, dotProduct,
      linearDelayJacobian_succ_apply]
    have hsplit : ∀ k : Fin (N + 1),
        (if k = m.castSucc then 1 / (T / (N : ℝ))
         else if k = m.succ then -(1 / (T / (N : ℝ)))
         else 0) * y k =
        (if k = m.castSucc then 1 / (T / (N : ℝ)) * y k else 0) +
          (if k = m.succ then -(1 / (T / (N : ℝ))) * y k else 0) := fun k ↦ by
      by_cases hk1 : k = m.castSucc
      · subst hk1
        simp [hne.symm]
      · by_cases hk2 : k = m.succ
        · subst hk2
          simp [hne]
        · simp [hk1, hk2]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
    ring

/-- Linear specialization of `IsKernelSeriesODESolution`: $y$ solves the homogeneous linear
kernel-series ODE system if and only if $\dot{y}(t) = \mathbf{J} y(t)$ with
$\mathbf{J} = \mathrm{linearDelayJacobian}\,N\,T\,a\,b$. -/
theorem isKernelSeriesODESolution_linear_iff (N : ℕ) (T a b : ℝ) (y : Fin (N + 1) → ℝ → ℝ) :
    IsKernelSeriesODESolution N T (fun _ x₀ h ↦ -b * x₀ - a * h) y ↔
      ∀ j : Fin (N + 1), ∀ t : ℝ,
        HasDerivAt (y j) ((linearDelayJacobian N T a b).mulVec (fun k ↦ y k t) j) t := by
  simp_rw [isKernelSeriesODESolution_iff_hasDerivAt, kernelSeriesVectorField_linear_eq_mulVec]

/-! ### 3. Single-Delay Recovery as $N \to \infty$ and Quantitative $1/N$ Scaling -/

section SingleDelayRecovery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Fixed-ratio weak Dirac-delta concentration $K_{m_N}^{(N, T)} \to \delta_{r T}$ as $N \to \infty$
with $m_N / N \to r$ (`\eqref{eq:N_infty_delta}`, Figure 1). -/
theorem tendsto_erlangKernel_ratio_smul {T r : ℝ} (hT : 0 < T) (hr : 0 ≤ r)
    {m : ℕ → ℕ} (hm : ∀ᶠ N in Filter.atTop, 1 ≤ m N)
    (hm_lim : Filter.Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) Filter.atTop (nhds r))
    {φ : ℝ → E} (hφ_meas : AEStronglyMeasurable φ (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (hφ_bdd : ∃ C, ∀ τ ≥ 0, ‖φ τ‖ ≤ C)
    (hφ_cont : ContinuousWithinAt φ (Set.Ici 0) (r * T)) :
    Filter.Tendsto (fun N : ℕ ↦ ∫ τ in Set.Ioi (0 : ℝ), erlangKernel N T (m N) τ • φ τ)
      Filter.atTop (nhds (φ (r * T))) :=
  Dynamics.tendsto_integral_erlangKernel_smul hT hr hm hm_lim hφ_meas hφ_bdd hφ_cont

/-- Terminal-stage single-delay recovery on real Banach spaces: as $N \to \infty$, the terminal
component `erlangKernelChain N T x (Fin.last N) t` converges to the discrete delayed state
$x(t - T)$. -/
theorem tendsto_erlangKernelChain_last {T : ℝ} (hT : 0 < T) {x : ℝ → E} {t : ℝ}
    (hx_meas : AEStronglyMeasurable (fun τ ↦ x (t - τ)) (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (hx_bdd : ∃ C, ∀ s ≤ t, ‖x s‖ ≤ C)
    (hx_cont : ContinuousWithinAt x (Set.Iic t) (t - T)) :
    Filter.Tendsto (fun N : ℕ ↦ erlangKernelChain N T x (Fin.last N) t)
      Filter.atTop (nhds (x (t - T))) :=
  (tendsto_distributedMemory_erlangKernel_self hT hx_meas hx_bdd hx_cont).congr'
    (by
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [erlangKernelChain_last hN])

/-- Ergonomic specialization of `tendsto_erlangKernelChain_last` to continuous past-bounded
trajectories $x : \mathbb{R} \to E$. -/
theorem tendsto_erlangKernelChain_last_of_continuous {T : ℝ} (hT : 0 < T) {x : ℝ → E}
    (hx_cont : Continuous x) (hx_bdd : IsBoundedOnPast x) (t : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ erlangKernelChain N T x (Fin.last N) t)
      Filter.atTop (nhds (x (t - T))) := by
  obtain ⟨C, _, hC⟩ := hx_bdd t
  exact tendsto_erlangKernelChain_last hT
    (hx_cont.comp (continuous_const.sub continuous_id')).aestronglyMeasurable
    ⟨C, hC⟩ hx_cont.continuousWithinAt

/-- Convergence of the kernel-series primary vector field $F(t, x(t), x_N(t))$ to the single-delay
right-hand side $F(t, x(t), x(t - T))$ as $N \to \infty$ whenever $z \mapsto F(t, x(t), z)$ is
continuous at $x(t - T)$. -/
theorem tendsto_kernelSeriesRHS {T : ℝ} (hT : 0 < T) {F : ℝ → E → E → E} {x : ℝ → E} {t : ℝ}
    (hx_meas : AEStronglyMeasurable (fun τ ↦ x (t - τ)) (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (hx_bdd : ∃ C, ∀ s ≤ t, ‖x s‖ ≤ C)
    (hx_cont : ContinuousWithinAt x (Set.Iic t) (t - T))
    (hF_cont : ContinuousAt (fun z ↦ F t (x t) z) (x (t - T))) :
    Filter.Tendsto (fun N : ℕ ↦ F t (x t) (erlangKernelChain N T x (Fin.last N) t))
      Filter.atTop (nhds (F t (x t) (x (t - T)))) :=
  hF_cont.tendsto.comp (tendsto_erlangKernelChain_last hT hx_meas hx_bdd hx_cont)

end SingleDelayRecovery

private lemma iteratedDeriv_two_eq_deriv_deriv (x : ℝ → ℝ) :
    iteratedDeriv 2 x = deriv (deriv x) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

/-- Quantitative $O(1/N)$ residual bound between the $N$th-order kernel-series right-hand side and
the single-delay DDE right-hand side: for $N \ge 1$, $T > 0$, scalar $x \in C^2(\mathbb{R},
\mathbb{R})$ bounded on $(-\infty, t]$ with $|x''(s)| \le M$ on $(-\infty, t]$ ($M \ge 0$), and
$L$-Lipschitz history dependence $h \mapsto F(t, x(t), h)$, the approximation error is bounded by
$L M T^2 / (2 N)$. -/
theorem norm_kernelSeriesRHS_sub_le {E : Type*} [NormedAddCommGroup E]
    {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ → ℝ → E} {x : ℝ → ℝ} {t M : ℝ}
    {L : NNReal} (hx_diff : ContDiff ℝ 2 x) (hx_bdd : ∃ C, ∀ s ≤ t, |x s| ≤ C)
    (hM_nonneg : 0 ≤ M) (hM : ∀ s ≤ t, |deriv (deriv x) s| ≤ M)
    (hLip : LipschitzWith L (fun h ↦ F t (x t) h)) :
    ‖F t (x t) (erlangKernelChain N T x (Fin.last N) t) - F t (x t) (x (t - T))‖ ≤
      (L : ℝ) * M * T ^ 2 / (2 * (N : ℝ)) := by
  have hM' : ∀ s ≤ t, |iteratedDeriv 2 x s| ≤ M := by
    rw [iteratedDeriv_two_eq_deriv_deriv]
    exact hM
  rw [← dist_eq_norm, erlangKernelChain_last hN]
  refine (hLip.dist_le_mul _ _).trans ?_
  rw [Real.dist_eq]
  exact (mul_le_mul_of_nonneg_left
    (abs_distributedMemory_erlangKernel_sub_le hN hT hx_diff hx_bdd hM_nonneg hM') L.coe_nonneg
    ).trans_eq (by ring)

/-- Exact leading $1/N$ asymptotic of the kernel-series right-hand side residual: for $T > 0$,
scalar $x \in C^2(\mathbb{R}, \mathbb{R})$ bounded on $(-\infty, t]$ with bounded second derivative
on $(-\infty, t]$, and $h \mapsto F(t, x(t), h)$ differentiable at $x(t - T)$ with derivative
$d_F$, we have
$N \bigl(F(t, x(t), x_N(t)) - F(t, x(t), x(t - T))\bigr) \to d_F \cdot \frac{T^2}{2} x''(t - T)$
as $N \to \infty$. -/
theorem tendsto_mul_kernelSeriesRHS_sub {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ → ℝ → ℝ}
    {x : ℝ → ℝ} {t M dF : ℝ} (hx_diff : ContDiff ℝ 2 x) (hx_bdd : ∃ C, ∀ s ≤ t, |x s| ≤ C)
    (hM_nonneg : 0 ≤ M) (hM : ∀ s ≤ t, |deriv (deriv x) s| ≤ M)
    (hdF : HasDerivAt (fun h ↦ F t (x t) h) dF (x (t - T))) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (N : ℝ) * (F t (x t) (erlangKernelChain N T x (Fin.last N) t) - F t (x t) (x (t - T))))
      Filter.atTop (nhds (dF * (T ^ 2 / 2 * deriv (deriv x) (t - T)))) := by
  let g : ℝ → ℝ := fun h ↦ F t (x t) h
  have hM' : ∀ s ≤ t, |iteratedDeriv 2 x s| ≤ M := by
    rw [iteratedDeriv_two_eq_deriv_deriv]
    exact hM
  obtain ⟨C, hC⟩ := hx_bdd
  have hlim_mem : Filter.Tendsto (fun N : ℕ ↦ erlangKernelChain N T x (Fin.last N) t)
      Filter.atTop (nhds (x (t - T))) :=
    tendsto_erlangKernelChain_last hT
      (hx_diff.continuous.comp (continuous_const.sub continuous_id')).aestronglyMeasurable
      ⟨C, fun s hs ↦ by simpa only [Real.norm_eq_abs] using hC s hs⟩
      hx_diff.continuous.continuousWithinAt
  have hlim_scaled : Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ) * (erlangKernelChain N T x (Fin.last N) t - x (t - T)))
      Filter.atTop (nhds (T ^ 2 / 2 * deriv (deriv x) (t - T))) := by
    have hbase := tendsto_mul_distributedMemory_erlangKernel_sub hT hx_diff ⟨C, hC⟩ hM_nonneg hM'
    rw [iteratedDeriv_two_eq_deriv_deriv] at hbase
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [erlangKernelChain_last hN]
  have hdslope_cont : ContinuousAt (dslope g (x (t - T))) (x (t - T)) :=
    continuousAt_dslope_same.mpr hdF.differentiableAt
  have hdslope_lim : Filter.Tendsto
      (fun N : ℕ ↦ dslope g (x (t - T)) (erlangKernelChain N T x (Fin.last N) t))
      Filter.atTop (nhds dF) := by
    have hsame : dslope g (x (t - T)) (x (t - T)) = dF := by rw [dslope_same, hdF.deriv]
    rw [← hsame]
    exact hdslope_cont.tendsto.comp hlim_mem
  refine (hdslope_lim.mul hlim_scaled).congr fun N ↦ ?_
  have hsub := sub_smul_dslope g (x (t - T)) (erlangKernelChain N T x (Fin.last N) t)
  simp only [smul_eq_mul, g] at hsub ⊢
  rw [← hsub]
  ring

/-! ### 4. Classical Infinite-Dimensional State History vs $(N + 1)$-Dimensional ODE State -/

section StateHistory

variable {E : Type*}

/-- Classical state-history segment $\theta \mapsto x(t + \theta)$ on $[-T, 0)$ parameterizing the
past trajectory $\{x(t') \mid t' \in [t - T, t)\}$ of a single-delay system at time $t$. -/
def stateHistorySegment (T : ℝ) (x : ℝ → E) (t : ℝ) : Set.Ico (-T) (0 : ℝ) → E :=
  fun θ ↦ x (t + θ.1)

theorem stateHistorySegment_def (T : ℝ) (x : ℝ → E) (t : ℝ) :
    stateHistorySegment T x t = fun θ ↦ x (t + θ.1) := by
  rfl

@[simp, grind =]
theorem stateHistorySegment_apply (T : ℝ) (x : ℝ → E) (t : ℝ) (θ : Set.Ico (-T) (0 : ℝ)) :
    stateHistorySegment T x t θ = x (t + θ.1) := by
  rfl

/-- At initial time $t = 0$, `stateHistorySegment T x 0` coincides with the initial history
function $\phi : [-T, 0) \to E$ obtained by restricting $x$ to $[-T, 0)$. -/
theorem stateHistorySegment_zero (T : ℝ) (x : ℝ → E) :
    stateHistorySegment T x 0 = fun θ ↦ x θ.1 := by
  ext θ
  simp

/-- The range of `stateHistorySegment T x t` equals the set $\{x(t') \mid t' \in [t - T, t)\}$ of
past states over $[t - T, t)$. -/
theorem range_stateHistorySegment (T : ℝ) (x : ℝ → E) (t : ℝ) :
    Set.range (stateHistorySegment T x t) = x '' Set.Ico (t - T) t := by
  ext y
  simp only [Set.mem_range, Subtype.exists, Set.mem_Ico, stateHistorySegment_apply, Set.mem_image]
  constructor
  · rintro ⟨θ, ⟨hθ1, hθ2⟩, rfl⟩
    exact ⟨t + θ, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
    exact ⟨s - t, ⟨by linarith, by linarith⟩, by ring_nf⟩

end StateHistory

private lemma monomialSum_injective_on_Ico {T : ℝ} (hT : 0 < T) (n : ℕ) :
    Function.Injective
      (fun (c : Fin n → ℝ) (θ : Set.Ico (-T) (0 : ℝ)) ↦ ∑ i : Fin n, c i * θ.1 ^ i.val) := by
  intro c₁ c₂ hsum
  let r : ℝ[X] := ∑ i : Fin n, Polynomial.C (c₁ i - c₂ i) * Polynomial.X ^ i.val
  have hr_zero : ∀ k : ℕ, Polynomial.IsRoot r (-T / ((k : ℝ) + 2)) := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hmem : -T / ((k : ℝ) + 2) ∈ Set.Ico (-T) (0 : ℝ) := by
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hk_pos]
        nlinarith
      · exact div_neg_of_neg_of_pos (neg_neg_of_pos hT) hk_pos
    have heq := congrFun hsum ⟨-T / ((k : ℝ) + 2), hmem⟩
    dsimp only at heq
    rw [Polynomial.IsRoot.def, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, sub_mul, Finset.sum_sub_distrib, heq, sub_self]
  have hinj_seq : Function.Injective (fun k : ℕ ↦ -T / ((k : ℝ) + 2)) := by
    intro i j hij
    have hi : ((i : ℝ) + 2) ≠ 0 := by positivity
    have hj : ((j : ℝ) + 2) ≠ 0 := by positivity
    have hT_ne : -T ≠ 0 := neg_ne_zero.mpr hT.ne'
    field_simp at hij
    have hcast : (i : ℝ) = (j : ℝ) := by linarith
    exact Nat.cast_injective hcast
  have hinf : Set.Infinite {x : ℝ | Polynomial.IsRoot r x} :=
    (Set.infinite_range_of_injective hinj_seq).mono (by
      rintro _ ⟨k, rfl⟩
      exact hr_zero k)
  have hr_eq : r = 0 := Polynomial.eq_zero_of_infinite_isRoot r hinf
  ext i
  have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff i.val) hr_eq
  simp only [r, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single i
    (fun j _ hji ↦ ite_eq_right (Fin.val_ne_of_ne hji.symm))
    (fun hi ↦ absurd (Finset.mem_univ i) hi), ite_eq_left rfl] at hcoeff
  exact sub_eq_zero.mp hcoeff

/-- For any positive delay $T > 0$, the classical state-history function space
$[-T, 0) \to \mathbb{R}$ is infinite-dimensional over $\mathbb{R}$. -/
theorem not_finite_stateHistorySpace {T : ℝ} (hT : 0 < T) :
    ¬ Module.Finite ℝ (Set.Ico (-T) (0 : ℝ) → ℝ) := by
  intro hfin
  set n : ℕ := Module.finrank ℝ (Set.Ico (-T) (0 : ℝ) → ℝ) + 1
  let L : (Fin n → ℝ) →ₗ[ℝ] (Set.Ico (-T) (0 : ℝ) → ℝ) :=
    { toFun := fun c θ ↦ ∑ i : Fin n, c i * θ.1 ^ i.val
      map_add' := fun c₁ c₂ ↦ by ext θ; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by ext θ; simp [mul_assoc, Finset.mul_sum] }
  have hle := LinearMap.finrank_le_finrank_of_injective (f := L) (monomialSum_injective_on_Ico hT n)
  rw [Module.finrank_fin_fun] at hle
  omega

/-- For any positive delay $T > 0$, the Banach space $C([-T, 0], \mathbb{R})$ of continuous
state-history functions is infinite-dimensional over $\mathbb{R}$. -/
theorem not_finite_continuousStateHistory {T : ℝ} (hT : 0 < T) :
    ¬ Module.Finite ℝ C(Set.Icc (-T) (0 : ℝ), ℝ) := by
  intro hfin
  set n : ℕ := Module.finrank ℝ C(Set.Icc (-T) (0 : ℝ), ℝ) + 1
  let L : (Fin n → ℝ) →ₗ[ℝ] C(Set.Icc (-T) (0 : ℝ), ℝ) :=
    { toFun := fun c ↦ ⟨fun θ ↦ ∑ i : Fin n, c i * θ.1 ^ i.val, by fun_prop⟩
      map_add' := fun c₁ c₂ ↦ by ext θ; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by ext θ; simp [mul_assoc, Finset.mul_sum] }
  have hL_inj : Function.Injective L := fun c₁ c₂ h ↦
    monomialSum_injective_on_Ico hT n
      (funext fun θ ↦ ContinuousMap.congr_fun h ⟨θ.1, Set.Ico_subset_Icc_self θ.2⟩)
  have hle := LinearMap.finrank_le_finrank_of_injective (f := L) hL_inj
  rw [Module.finrank_fin_fun] at hle
  omega

/-- In contrast to the infinite-dimensional classical state-history spaces, the state space
$\mathrm{Fin}\,(N + 1) \to \mathbb{R}$ of the $N$th-order scalar kernel-series ODE system is finite
dimensional of exact dimension $N + 1$. -/
theorem finrank_kernelSeriesStateSpace (N : ℕ) :
    Module.finrank ℝ (Fin (N + 1) → ℝ) = N + 1 :=
  Module.finrank_fin_fun ℝ

/-! ### 5. Non-Vacuity Witness: Non-Constant Oscillatory Global Solution -/

/-- Exact closed-form Erlang distributed memory of $\sin$ for $N = 1, T = 1$:
$\int_0^\infty \mathrm{e}^{-\tau} \sin(t - \tau)\,\mathrm{d}\tau = (\sin t - \cos t) / 2$. -/
theorem distributedMemory_erlangKernel_one_sin (t : ℝ) :
    distributedMemory (erlangKernel 1 1 1) Real.sin t = (Real.sin t - Real.cos t) / 2 := by
  let y : Fin 2 → ℝ → ℝ := Fin.cases Real.sin (fun _ s ↦ (Real.sin s - Real.cos s) / 2)
  have hy_bdd : ∀ j : Fin 2, IsBoundedOnPast (y j) := by
    refine Fin.cases ?_ (fun _ ↦ ?_)
    · refine IsBoundedOnPast.of_bounded ⟨1, fun s ↦ ?_⟩
      dsimp only [y]
      simp only [Fin.cases_zero, Real.norm_eq_abs]
      exact Real.abs_sin_le_one s
    · refine IsBoundedOnPast.of_bounded ⟨1, fun s ↦ ?_⟩
      dsimp only [y]
      simp only [Fin.cases_succ, Real.norm_eq_abs, abs_div, Nat.abs_ofNat]
      have htri := (abs_sub (Real.sin s) (Real.cos s)).trans
        (add_le_add (Real.abs_sin_le_one s) (Real.abs_cos_le_one s))
      linarith
  have hy_ode : ∀ m : Fin 1, ∀ s : ℝ,
      HasDerivAt (y m.succ) (((1 : ℝ) / ((1 : ℕ) : ℝ))⁻¹ • (y m.castSucc s - y m.succ s)) s := by
    intro m s
    rcases m with ⟨k, hk⟩
    obtain rfl : k = 0 := by omega
    have hcast : (⟨0, hk⟩ : Fin 1).castSucc = 0 := Fin.ext rfl
    rw [hcast]
    dsimp only [y]
    simp only [Fin.cases_succ, Fin.cases_zero, Nat.cast_one, div_one, inv_one, one_smul]
    exact (((Real.hasDerivAt_sin s).sub (Real.hasDerivAt_cos s)).div_const 2).congr_deriv (by ring)
  have hmem := (forall_hasDerivAt_erlangChain_iff (N := 1) (T := 1) le_rfl zero_lt_one
    Real.continuous_sin hy_bdd).mp hy_ode ⟨0, Nat.zero_lt_one⟩ t
  simpa only [y, Fin.cases_succ, Fin.cases_zero, zero_add] using hmem.symm

/-- Non-degenerate joint witness on the oscillatory trajectory $x(t) = \sin t$ and linear feedback
$F(t, x_0, h) = x_0 - 2 h$: $\sin$ is non-constant, bounded on the past, globally solves both the
distributed-delay DDE with kernel $K_1^{(1, 1)}$ and (via `erlangKernelChain 1 1 Real.sin`) the
$2$-component kernel-series ODE system, and at $t = 1 + \pi / 2$, $T = 1$ exhibits the exact
non-zero $1/N$ residual limit $1$. -/
theorem kernelSeries_nonvacuity_witness :
    Real.sin 0 ≠ Real.sin (Real.pi / 2) ∧
      IsBoundedOnPast Real.sin ∧
      IsDistributedDelayDDESolution (fun _ x₀ h ↦ x₀ - 2 * h) (erlangKernel 1 1 1) Real.sin ∧
      IsKernelSeriesODESolution 1 1 (fun _ x₀ h ↦ x₀ - 2 * h)
        (erlangKernelChain 1 1 Real.sin) ∧
      Filter.Tendsto
        (fun N : ℕ ↦
          (N : ℝ) *
            ((Real.sin (1 + Real.pi / 2) -
                2 * erlangKernelChain N 1 Real.sin (Fin.last N) (1 + Real.pi / 2)) -
              (Real.sin (1 + Real.pi / 2) - 2 * Real.sin (Real.pi / 2))))
        Filter.atTop (nhds 1) := by
  have hsin_bdd : IsBoundedOnPast Real.sin :=
    IsBoundedOnPast.of_bounded ⟨1, fun s ↦ by
      simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one s⟩
  have hsin_dde :
      IsDistributedDelayDDESolution (fun _ x₀ h ↦ x₀ - 2 * h) (erlangKernel 1 1 1) Real.sin := by
    intro t
    rw [distributedMemory_erlangKernel_one_sin t]
    exact (Real.hasDerivAt_sin t).congr_deriv (by ring)
  have hderiv2 : deriv (deriv Real.sin) = -Real.sin := by
    ext s
    rw [Real.deriv_sin, Real.deriv_cos, Pi.neg_apply]
  refine ⟨by simp, hsin_bdd, hsin_dde,
    isKernelSeriesODESolution_erlangKernelChain le_rfl zero_lt_one hsin_bdd hsin_dde, ?_⟩
  have hlim := tendsto_mul_kernelSeriesRHS_sub (T := 1) zero_lt_one
    (F := fun _ x₀ h ↦ x₀ - 2 * h) (x := Real.sin) (t := 1 + Real.pi / 2) (M := 1) (dF := -2)
    Real.contDiff_sin ⟨1, fun s _ ↦ Real.abs_sin_le_one s⟩ zero_le_one
    (fun s _ ↦ by rw [hderiv2, Pi.neg_apply, abs_neg]; exact Real.abs_sin_le_one s)
    (((hasDerivAt_id' (Real.sin (1 + Real.pi / 2 - 1))).const_mul 2).const_sub
      (Real.sin (1 + Real.pi / 2)) |>.congr_deriv (by ring))
  have hsub : 1 + Real.pi / 2 - 1 = Real.pi / 2 := by ring
  have htarget : (-2 : ℝ) * (1 ^ 2 / 2 * deriv (deriv Real.sin) (1 + Real.pi / 2 - 1)) = 1 := by
    rw [hsub, hderiv2, Pi.neg_apply, Real.sin_pi_div_two]
    norm_num
  rw [htarget] at hlim
  exact hlim.congr fun N ↦ by rw [hsub]

end Papers.arxiv_2303_14815
