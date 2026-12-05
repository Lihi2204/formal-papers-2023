module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Samuel C. Crew, S.
   Jonathan Chapman, "Exponential Asymptotics using Numerical Rational Approximation in Linear
   Differential Equations", arXiv:2312.07773, https://arxiv.org/abs/2312.07773, DOI:
   https://doi.org/10.1017/S1446181124000038. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definitions for Exponential Asymptotics with Rational Approximation

Core definitions and basic evaluation API for the singularly perturbed linear and nonlinear
ordinary differential equations, asymptotic power series, optimal truncation indices, barycentric
and partial-fraction AAA rational approximations, and exponentially small Stokes contributions
studied in Lustri, Crew, and Chapman (`arXiv:2312.07773`).

## Main declarations

* `Papers.arxiv_2312_07773.linearForcing`: leading-order inhomogeneous term
  $(z + \mathrm{i})^{-1/2} + (z - \mathrm{i})^{-1/2}$.
* `Papers.arxiv_2312_07773.IsLinearODE`, `Papers.arxiv_2312_07773.SatisfiesLeftBC`:
  singularly perturbed linear ODE $\epsilon^2 u'' + u = u_0$ and decay boundary conditions as
  $x \to -\infty$.
* `Papers.arxiv_2312_07773.exactSeriesTerm`, `Papers.arxiv_2312_07773.exactSeriesFormula`,
  `Papers.arxiv_2312_07773.exactSingTerm`, `Papers.arxiv_2312_07773.exactPartialSum`,
  `Papers.arxiv_2312_07773.optimalTruncation`: recursive asymptotic series terms $u_n$,
  closed-form factorial-power formula, singular component at $z = \mathrm{i}$, truncated sums,
  and optimal truncation index $N_{\mathrm{opt}} = \lceil \|z - \mathrm{i}\| / (2\epsilon) \rceil$.
* `Papers.arxiv_2312_07773.rationalPartialFraction`, `Papers.arxiv_2312_07773.IsRationalODE`,
  `Papers.arxiv_2312_07773.rationalSeriesTerm`, `Papers.arxiv_2312_07773.rationalSeriesFormula`:
  simple-pole partial-fraction expansion $\sum_r a_r / (z - p_r)$, rational-forcing ODE, and
  asymptotic series terms $\hat{u}_n$.
* `Papers.arxiv_2312_07773.exactExpOscillation`, `Papers.arxiv_2312_07773.exactExpContribution`,
  `Papers.arxiv_2312_07773.rationalPoleJump`, `Papers.arxiv_2312_07773.rationalExpContribution`:
  exact and rational-approximation exponentially small Stokes contributions.
* `Papers.arxiv_2312_07773.IsNonlinearODE`, `Papers.arxiv_2312_07773.nonlinLeadingOrder`,
  `Papers.arxiv_2312_07773.nonlinMappedLeadingOrder`: nonlinear ODE with quadratic nonlinearity
  and mapped square-root AAA leading-order approximation.

## Source correspondence

`main.tex` (`arXiv:2312.07773`):
* Equations `\eqref{eq.ode}`–`\eqref{eq.bc}` (`main.tex:121-125`): `linearForcing`,
  `IsLinearODE`, `SatisfiesLeftBC`.
* Equations `\eqref{e:intro_aaa}`, `\eqref{e.AAA}` (`main.tex:152-168`):
  `rationalPartialFraction`.
* Equations `\eqref{eq.LO}`–`\eqref{eq.seriesterms}` (`main.tex:186-194`): `exactSeriesTerm`,
  `exactSeriesFormula`, `exactSingTerm`.
* Equations `\eqref{eq.tseries}`, `\eqref{e.Nopt}` (`main.tex:254-263`): `exactPartialSum`,
  `optimalTruncation`, `optimalRemainder`.
* Equations `\eqref{e.uexp}`, `\eqref{eq.RNapp}`, `\eqref{e.AAAuexp}` (`main.tex:374,574,578`):
  `exactExpOscillation`, `exactExpContribution`, `rationalPoleJump`, `rationalExpContribution`.
* Equations `\eqref{eq.AAAode}`–`\eqref{e.uhatn}` (`main.tex:464-472`): `IsRationalODE`,
  `rationalSeriesTerm`, `rationalSeriesFormula`.
* Equations `\eqref{e.nonlinode}`–`\eqref{e.nonlinAAALO}` (`main.tex:749-763`): `IsNonlinearODE`,
  `nonlinLeadingOrder`, `nonlinMappedLeadingOrder`.

## Formalization Notes

See `README.md#formalization-notes` for compiled-source discrepancies documented with
counterexamples in `Papers/arxiv_2312_07773/ComparisonAndNonlinear.lean`.
-/

@[expose] public section

open Complex Filter Topology

namespace Papers.arxiv_2312_07773

/-! ### 1. Linear singularly perturbed ODE and asymptotic series definitions -/

/-- The inhomogeneous forcing and leading-order solution
$u_0(z) = (z + \mathrm{i})^{-1/2} + (z - \mathrm{i})^{-1/2}$ of `\eqref{eq.ode}`. -/
noncomputable def linearForcing (z : ℂ) : ℂ :=
  (z + I) ^ (-(1 / 2 : ℂ)) + (z - I) ^ (-(1 / 2 : ℂ))

theorem linearForcing_def (z : ℂ) :
    linearForcing z = (z + I) ^ (-(1 / 2 : ℂ)) + (z - I) ^ (-(1 / 2 : ℂ)) := rfl

/-- Pointwise satisfaction of the singularly perturbed linear ODE
$\epsilon^2 u''(z) + u(z) = (z + \mathrm{i})^{-1/2} + (z - \mathrm{i})^{-1/2}$ (`\eqref{eq.ode}`)
on `ℂ`. -/
def IsLinearODE (ε : ℝ) (u : ℂ → ℂ) (z : ℂ) : Prop :=
  (ε : ℂ) ^ 2 * deriv (deriv u) z + u z = linearForcing z

theorem isLinearODE_iff (ε : ℝ) (u : ℂ → ℂ) (z : ℂ) :
    IsLinearODE ε u z ↔ (ε : ℂ) ^ 2 * deriv (deriv u) z + u z = linearForcing z := Iff.rfl

/-- Pointwise satisfaction of `\eqref{eq.ode}` for a function `u : ℝ → ℂ` along the real axis. -/
def IsLinearODEReal (ε : ℝ) (u : ℝ → ℂ) (x : ℝ) : Prop :=
  (ε : ℂ) ^ 2 * deriv (deriv u) x + u x = linearForcing x

theorem isLinearODEReal_iff (ε : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    IsLinearODEReal ε u x ↔ (ε : ℂ) ^ 2 * deriv (deriv u) x + u x = linearForcing x := Iff.rfl

/-- Decay boundary conditions `\eqref{eq.bc}`: $\lim_{x \to -\infty} u(x) = 0$ and
$\lim_{x \to -\infty} u'(x) = 0$. -/
def SatisfiesLeftBC (u : ℝ → ℂ) : Prop :=
  Tendsto u atBot (𝓝 0) ∧ Tendsto (deriv u) atBot (𝓝 0)

theorem satisfiesLeftBC_iff (u : ℝ → ℂ) :
    SatisfiesLeftBC u ↔ Tendsto u atBot (𝓝 0) ∧ Tendsto (deriv u) atBot (𝓝 0) := Iff.rfl

/-- Recursive asymptotic series coefficients defined by $u_0 = u_0(z)$ (`\eqref{eq.LO}`) and
$u_{n+1}(z) = -u_n''(z)$ (`\eqref{eq.recur}`). -/
noncomputable def exactSeriesTerm : ℕ → ℂ → ℂ
  | 0, z => linearForcing z
  | n + 1, z => -deriv (deriv (exactSeriesTerm n)) z

@[simp] theorem exactSeriesTerm_zero (z : ℂ) :
    exactSeriesTerm 0 z = linearForcing z := rfl

@[simp] theorem exactSeriesTerm_succ (n : ℕ) (z : ℂ) :
    exactSeriesTerm (n + 1) z = -deriv (deriv (exactSeriesTerm n)) z := rfl

/-- Singular contribution at $z = \mathrm{i}$ in the closed-form series coefficient
`\eqref{eq.seriesterms}`:
$$u_n^{\mathrm{sing}}(z) = \frac{(4n)!(-1)^n}{2^{4n}(2n)!(z - \mathrm{i})^{2n + 1/2}}.$$ -/
noncomputable def exactSingTerm (n : ℕ) (z : ℂ) : ℂ :=
  ((Nat.factorial (4 * n) : ℂ) * (-1 : ℂ) ^ n /
    ((2 : ℂ) ^ (4 * n) * (Nat.factorial (2 * n) : ℂ))) *
      (z - I) ^ (-((2 * (n : ℂ) + 1 / 2)))

theorem exactSingTerm_def (n : ℕ) (z : ℂ) :
    exactSingTerm n z =
      ((Nat.factorial (4 * n) : ℂ) * (-1 : ℂ) ^ n /
        ((2 : ℂ) ^ (4 * n) * (Nat.factorial (2 * n) : ℂ))) *
          (z - I) ^ (-((2 * (n : ℂ) + 1 / 2))) := rfl

/-- Closed-form formula `\eqref{eq.seriesterms}` for the $n$-th asymptotic series term,
including both singular branches at $z = \pm\mathrm{i}$. -/
noncomputable def exactSeriesFormula (n : ℕ) (z : ℂ) : ℂ :=
  ((Nat.factorial (4 * n) : ℂ) * (-1 : ℂ) ^ n /
    ((2 : ℂ) ^ (4 * n) * (Nat.factorial (2 * n) : ℂ))) *
      ((z - I) ^ (-((2 * (n : ℂ) + 1 / 2))) + (z + I) ^ (-((2 * (n : ℂ) + 1 / 2))))

theorem exactSeriesFormula_def (n : ℕ) (z : ℂ) :
    exactSeriesFormula n z =
      ((Nat.factorial (4 * n) : ℂ) * (-1 : ℂ) ^ n /
        ((2 : ℂ) ^ (4 * n) * (Nat.factorial (2 * n) : ℂ))) *
          ((z - I) ^ (-((2 * (n : ℂ) + 1 / 2))) + (z + I) ^ (-((2 * (n : ℂ) + 1 / 2)))) := rfl

/-- Truncated $N$-term asymptotic partial sum $\sum_{n=0}^{N-1} \epsilon^{2n} u_n(z)$ of
`\eqref{eq.tseries}`. -/
noncomputable def exactPartialSum (N : ℕ) (ε : ℝ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, (ε : ℂ) ^ (2 * n) * exactSeriesTerm n z

theorem exactPartialSum_def (N : ℕ) (ε : ℝ) (z : ℂ) :
    exactPartialSum N ε z = ∑ n ∈ Finset.range N, (ε : ℂ) ^ (2 * n) * exactSeriesTerm n z := rfl

@[simp] theorem exactPartialSum_zero (ε : ℝ) (z : ℂ) :
    exactPartialSum 0 ε z = 0 := by simp [exactPartialSum_def]

theorem exactPartialSum_succ (N : ℕ) (ε : ℝ) (z : ℂ) :
    exactPartialSum (N + 1) ε z =
      exactPartialSum N ε z + (ε : ℂ) ^ (2 * N) * exactSeriesTerm N z := by
  simp [exactPartialSum_def, Finset.sum_range_succ]

/-- Optimal truncation index $N_{\mathrm{opt}} = \lceil \|z - \mathrm{i}\| / (2\epsilon) \rceil$
(`\eqref{e.Nopt}`). -/
noncomputable def optimalTruncation (z : ℂ) (ε : ℝ) : ℕ :=
  Nat.ceil (‖z - I‖ / (2 * ε))

theorem optimalTruncation_def (z : ℂ) (ε : ℝ) :
    optimalTruncation z ε = Nat.ceil (‖z - I‖ / (2 * ε)) := rfl

/-- Fractional offset $\omega = N_{\mathrm{opt}} - \|z - \mathrm{i}\| / (2\epsilon) \in [0, 1)$
in `\eqref{e.Nopt}`. -/
noncomputable def optimalRemainder (z : ℂ) (ε : ℝ) : ℝ :=
  (optimalTruncation z ε : ℝ) - ‖z - I‖ / (2 * ε)

theorem optimalTruncation_eq_add_remainder (z : ℂ) (ε : ℝ) :
    (optimalTruncation z ε : ℝ) = ‖z - I‖ / (2 * ε) + optimalRemainder z ε := by
  simp [optimalRemainder]

/-- For every `z : ℂ` and `ε > 0`, `optimalRemainder z ε` lies in `[0, 1)`. -/
theorem optimalRemainder_mem_Ico (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ optimalRemainder z ε ∧ optimalRemainder z ε < 1 := by
  have hnonneg : 0 ≤ ‖z - I‖ / (2 * ε) := div_nonneg (norm_nonneg _) (by positivity)
  unfold optimalRemainder optimalTruncation
  constructor
  · linarith [Nat.le_ceil (‖z - I‖ / (2 * ε))]
  · linarith [Nat.ceil_lt_add_one hnonneg]

/-! ### 2. Barycentric and partial-fraction AAA rational approximations -/

/-- Simple-pole partial-fraction expansion $\sum_{r \in \iota} \frac{a_r}{z - p_r}$
(`\eqref{e.AAA}`, `\eqref{e.LOapp}`). -/
noncomputable def rationalPartialFraction {ι : Type*} [Fintype ι] (a p : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ r : ι, a r / (z - p r)

theorem rationalPartialFraction_def {ι : Type*} [Fintype ι] (a p : ι → ℂ) (z : ℂ) :
    rationalPartialFraction a p z = ∑ r : ι, a r / (z - p r) := rfl

/-- Pointwise satisfaction of the rational-forcing singularly perturbed ODE `\eqref{eq.AAAode}`:
$\epsilon^2 \hat{u}''(z) + \hat{u}(z) = \sum_{r} \frac{a_r}{z - p_r}$. -/
def IsRationalODE {ι : Type*} [Fintype ι] (a p : ι → ℂ) (ε : ℝ) (u : ℂ → ℂ) (z : ℂ) : Prop :=
  (ε : ℂ) ^ 2 * deriv (deriv u) z + u z = rationalPartialFraction a p z

theorem isRationalODE_iff {ι : Type*} [Fintype ι] (a p : ι → ℂ) (ε : ℝ) (u : ℂ → ℂ) (z : ℂ) :
    IsRationalODE a p ε u z ↔
      (ε : ℂ) ^ 2 * deriv (deriv u) z + u z = rationalPartialFraction a p z := Iff.rfl

/-- Recursive rational asymptotic series coefficients `\eqref{e.AAAu0}` defined by
$\hat{u}_0(z) = \sum_r \frac{a_r}{z - p_r}$ and $\hat{u}_{n+1}(z) = -\hat{u}_n''(z)$. -/
noncomputable def rationalSeriesTerm {ι : Type*} [Fintype ι] (a p : ι → ℂ) : ℕ → ℂ → ℂ
  | 0, z => rationalPartialFraction a p z
  | n + 1, z => -deriv (deriv (rationalSeriesTerm a p n)) z

@[simp] theorem rationalSeriesTerm_zero {ι : Type*} [Fintype ι] (a p : ι → ℂ) (z : ℂ) :
    rationalSeriesTerm a p 0 z = rationalPartialFraction a p z := rfl

@[simp] theorem rationalSeriesTerm_succ {ι : Type*} [Fintype ι] (a p : ι → ℂ) (n : ℕ) (z : ℂ) :
    rationalSeriesTerm a p (n + 1) z = -deriv (deriv (rationalSeriesTerm a p n)) z := rfl

/-- Closed-form series formula `\eqref{e.uhatn}`:
$\hat{u}_n(z) = \sum_r \frac{a_r (2n)!}{(z - p_r)^{2n+1}}$. -/
noncomputable def rationalSeriesFormula {ι : Type*} [Fintype ι]
    (a p : ι → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ r : ι, a r * (Nat.factorial (2 * n) : ℂ) / (z - p r) ^ (2 * n + 1)

theorem rationalSeriesFormula_def {ι : Type*} [Fintype ι] (a p : ι → ℂ) (n : ℕ) (z : ℂ) :
    rationalSeriesFormula a p n z =
      ∑ r : ι, a r * (Nat.factorial (2 * n) : ℂ) / (z - p r) ^ (2 * n + 1) := rfl

/-- Truncated $N$-term rational asymptotic partial sum
$\sum_{n=0}^{N-1} \epsilon^{2n} \hat{u}_n(z)$. -/
noncomputable def rationalPartialSum {ι : Type*} [Fintype ι]
    (a p : ι → ℂ) (N : ℕ) (ε : ℝ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, (ε : ℂ) ^ (2 * n) * rationalSeriesTerm a p n z

theorem rationalPartialSum_def {ι : Type*} [Fintype ι]
    (a p : ι → ℂ) (N : ℕ) (ε : ℝ) (z : ℂ) :
    rationalPartialSum a p N ε z =
      ∑ n ∈ Finset.range N, (ε : ℂ) ^ (2 * n) * rationalSeriesTerm a p n z := rfl

@[simp] theorem rationalPartialSum_zero {ι : Type*} [Fintype ι] (a p : ι → ℂ) (ε : ℝ) (z : ℂ) :
    rationalPartialSum a p 0 ε z = 0 := by simp [rationalPartialSum_def]

theorem rationalPartialSum_succ {ι : Type*} [Fintype ι]
    (a p : ι → ℂ) (N : ℕ) (ε : ℝ) (z : ℂ) :
    rationalPartialSum a p (N + 1) ε z =
      rationalPartialSum a p N ε z + (ε : ℂ) ^ (2 * N) * rationalSeriesTerm a p N z := by
  simp [rationalPartialSum_def, Finset.sum_range_succ]

/-! ### 3. Exponentially small Stokes contributions and nonlinear problem -/

/-- Exact exponentially small oscillation on the right-hand side ($x > 0$) of the Stokes curve
(resolving the $-2$ sign/factor discrepancy in `\eqref{e.uexp}`, `main.tex:374`):
$$-2 \sqrt{\frac{\pi}{\epsilon}}\,\mathrm{e}^{-1/\epsilon} \cos\left(\frac{x}{\epsilon} +
\frac{\pi}{4}\right).$$ -/
noncomputable def exactExpOscillation (ε x : ℝ) : ℝ :=
  -2 * Real.sqrt (Real.pi / ε) * Real.exp (-1 / ε) * Real.cos (x / ε + Real.pi / 4)

theorem exactExpOscillation_def (ε x : ℝ) :
    exactExpOscillation ε x =
      -2 * Real.sqrt (Real.pi / ε) * Real.exp (-1 / ε) * Real.cos (x / ε + Real.pi / 4) := rfl

/-- Piecewise Stokes-switched exponentially small contribution $u_{\mathrm{exp}}(x)$ on
$\mathbb{R}$: $0$ for $x \le 0$ and `exactExpOscillation ε x` for $x > 0$. -/
noncomputable def exactExpContribution (ε x : ℝ) : ℝ :=
  if 0 < x then exactExpOscillation ε x else 0

theorem exactExpContribution_def (ε x : ℝ) :
    exactExpContribution ε x = if 0 < x then exactExpOscillation ε x else 0 := rfl

@[simp] theorem exactExpContribution_of_pos {ε x : ℝ} (hx : 0 < x) :
    exactExpContribution ε x = exactExpOscillation ε x := by
  simp [exactExpContribution_def, hx]

@[simp] theorem exactExpContribution_of_nonpos {ε x : ℝ} (hx : x ≤ 0) :
    exactExpContribution ε x = 0 := by
  simp [exactExpContribution_def, not_lt.mpr hx]

/-- Single upper-half-plane simple-pole Stokes jump (resolving the $-2$ sign/factor discrepancy
in `\eqref{eq.RNapp}`, `main.tex:574`):
$-\frac{\pi a}{\epsilon}\,\mathrm{e}^{-\mathrm{i}(x - p)/\epsilon}$. -/
noncomputable def rationalPoleJump (a p : ℂ) (ε x : ℝ) : ℂ :=
  -(↑Real.pi * a / (ε : ℂ)) * Complex.exp (-I * ((x : ℂ) - p) / (ε : ℂ))

theorem rationalPoleJump_def (a p : ℂ) (ε x : ℝ) :
    rationalPoleJump a p ε x =
      -(↑Real.pi * a / (ε : ℂ)) * Complex.exp (-I * ((x : ℂ) - p) / (ε : ℂ)) := rfl

/-- Total real exponentially small contribution $\hat{u}_{\mathrm{exp}}(x)$ obtained by summing
conjugate-pair simple-pole contributions $2 \mathrm{Re}\bigl(-\frac{\pi a_r}{\epsilon}
\mathrm{e}^{-\mathrm{i}(x - p_r)/\epsilon}\bigr)$ across all upper-half-plane Stokes curves
$\mathrm{Re}(p_r) < x$ (`\eqref{e.AAAuexp}`, `main.tex:578`). -/
noncomputable def rationalExpContribution {ι : Type*} [Fintype ι]
    (a p : ι → ℂ) (ε x : ℝ) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r ↦ 0 < (p r).im ∧ (p r).re < x),
    2 * (rationalPoleJump (a r) (p r) ε x).re

theorem rationalExpContribution_def {ι : Type*} [Fintype ι] (a p : ι → ℂ) (ε x : ℝ) :
    rationalExpContribution a p ε x =
      ∑ r ∈ Finset.univ.filter (fun r ↦ 0 < (p r).im ∧ (p r).re < x),
        2 * (rationalPoleJump (a r) (p r) ε x).re := rfl

/-- Pointwise satisfaction of the nonlinear singularly perturbed ODE `\eqref{e.nonlinode}`:
$$\epsilon^2 u''(z) + u(z)^2 = \frac{81}{1024}\left((z - \mathrm{i})^{-1/2} +
(z + \mathrm{i})^{-1/2}\right)^2.$$ -/
def IsNonlinearODE (ε : ℝ) (u : ℂ → ℂ) (z : ℂ) : Prop :=
  (ε : ℂ) ^ 2 * deriv (deriv u) z + (u z) ^ 2 =
    (81 / 1024 : ℂ) * ((z - I) ^ (-(1 / 2 : ℂ)) + (z + I) ^ (-(1 / 2 : ℂ))) ^ 2

theorem isNonlinearODE_iff (ε : ℝ) (u : ℂ → ℂ) (z : ℂ) :
    IsNonlinearODE ε u z ↔
      (ε : ℂ) ^ 2 * deriv (deriv u) z + (u z) ^ 2 =
        (81 / 1024 : ℂ) * ((z - I) ^ (-(1 / 2 : ℂ)) + (z + I) ^ (-(1 / 2 : ℂ))) ^ 2 := Iff.rfl

/-- True leading-order solution `\eqref{e.nonlinAAAu0}` of `\eqref{e.nonlinode}`:
$u_0(z) = \frac{9}{32}\left((z - \mathrm{i})^{-1/2} + (z + \mathrm{i})^{-1/2}\right)$. -/
noncomputable def nonlinLeadingOrder (z : ℂ) : ℂ :=
  (9 / 32 : ℂ) * ((z - I) ^ (-(1 / 2 : ℂ)) + (z + I) ^ (-(1 / 2 : ℂ)))

theorem nonlinLeadingOrder_def (z : ℂ) :
    nonlinLeadingOrder z =
      (9 / 32 : ℂ) * ((z - I) ^ (-(1 / 2 : ℂ)) + (z + I) ^ (-(1 / 2 : ℂ))) := rfl

/-- Mapped AAA leading-order approximation `\eqref{e.nonlinAAALO}`:
$\left(\sum_r \frac{a_r}{z - p_r}\right)^{1/2}$. -/
noncomputable def nonlinMappedLeadingOrder {ι : Type*} [Fintype ι]
    (a p : ι → ℂ) (z : ℂ) : ℂ :=
  (rationalPartialFraction a p z) ^ (1 / 2 : ℂ)

theorem nonlinMappedLeadingOrder_def {ι : Type*} [Fintype ι] (a p : ι → ℂ) (z : ℂ) :
    nonlinMappedLeadingOrder a p z = (rationalPartialFraction a p z) ^ (1 / 2 : ℂ) := rfl

end Papers.arxiv_2312_07773
