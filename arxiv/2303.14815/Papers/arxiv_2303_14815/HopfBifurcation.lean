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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology

import Aesop.BuiltinRules
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Lemma

/-!
# Local Regime and Linear Stability for Distributed Time-Delay Systems (`arXiv:2303.14815v2`)

Formalization of the linear local-regime DDE, single-delay Hopf bifurcation, $(N + 1) \times
(N + 1)$ kernel-series Jacobian and characteristic polynomial, $N \to \infty$ convergence of the
characteristic function, and unconditional $N = 1$ / $b \ge a$ stability from Section 3.1 of
Nevermann and Gros, *Mapping dynamical systems with distributed time delays to sets of ordinary
differential equations* (`arXiv:2303.14815v2`).

The finite-$N$ primary Hopf branch (`hopfKernelDelay`) and relative deviation
$\mu(T_{\mathrm{Hopf}})$ (`hopfRelDeviation`) are developed in
`Papers/arxiv_2303_14815/HopfKernelCurve.lean`, and the $1/N$ asymptotic shift coefficient $k_1$ is
established in `Papers/arxiv_2303_14815/HopfAsymptotics.lean`.

## Main declarations

- `Papers.arxiv_2303_14815.IsLinearDDESolution`,
  `Papers.arxiv_2303_14815.linearDDEEquilibrium`,
  `Papers.arxiv_2303_14815.linearDDECharFun`,
  `Papers.arxiv_2303_14815.re_neg_of_linearDDECharFun_eq_zero_of_le`: scalar linear DDE, constant
  fixpoint reduction, characteristic function, and unconditional stability for $b \ge a > 0$.
- `Papers.arxiv_2303_14815.hopfCriticalFreq`,
  `Papers.arxiv_2303_14815.hopfCriticalDelay`,
  `Papers.arxiv_2303_14815.hopfCrossingVelocity`,
  `Papers.arxiv_2303_14815.re_neg_of_linearDDECharFun_eq_zero_of_lt_hopfCriticalDelay`,
  `Papers.arxiv_2303_14815.hopfCrossingVelocity_re_pos`,
  `Papers.arxiv_2303_14815.abs_hopfCriticalDelay_benchmark_sub_lt`: single-delay primary Hopf
  frequency $q = \sqrt{a^2 - b^2}$, critical delay $T_{\mathrm{Hopf}}$, subcritical Hurwitz
  stability, positive crossing velocity, and benchmark $T_{\mathrm{Hopf}} \approx 4.708$ at
  $a = 0.4, b = 0.1$.
- `Papers.arxiv_2303_14815.linearDelayJacobian`,
  `Papers.arxiv_2303_14815.odeCharPolyFun`, `Papers.arxiv_2303_14815.odeCharPoly`,
  `Papers.arxiv_2303_14815.det_sub_linearDelayJacobian`,
  `Papers.arxiv_2303_14815.exists_mulVec_linearDelayJacobian_eq_smul_iff`,
  `Papers.arxiv_2303_14815.tendsto_exp_mul_odeCharPolyFun`,
  `Papers.arxiv_2303_14815.re_neg_of_odeCharPolyFun_one_eq_zero`,
  `Papers.arxiv_2303_14815.re_neg_of_odeCharPolyFun_eq_zero_of_le`: $(N + 1) \times (N + 1)$
  kernel-series Jacobian, exact determinant and eigenvalue characterization, $N \to \infty$ recovery
  of the DDE characteristic equation, and $N = 1$ / $b \ge a$ stability.
- `Papers.arxiv_2303_14815.hopfBifurcation_nonvacuity_witness`,
  `Papers.arxiv_2303_14815.not_tendsto_odeCharPolyFun_linearDDECharFun`: benchmark oscillatory
  solution witness at $a = 2/5, b = 1/10$ and disproof of the unrescaled $P_N(\lambda) \to
  P_\infty(\lambda)$ claim in the Section 6 Appendix.

## Source correspondence

`paper.tex` (`arXiv:2303.14815v2`):
- `\label{sec:local_regime}` (Section 3.1, lines 533–690): `\eqref{eq:linear_dde}`,
  `\eqref{eq:characteristic_eq}`, `\eqref{eq:hopf_T_c}`, `\eqref{eq:linear_Jacobian}`,
  `\eqref{eq:ode_characteristic_eq}`.
- `\label{sec:appendix}` (Section 6 Appendix, lines 1291–1295): unnumbered perturbation
  equation refuted in `Papers.arxiv_2303_14815.not_tendsto_odeCharPolyFun_linearDDECharFun`.

## Formalization notes

- **Minor Case-1 rescaling note (`paper.tex:1291–1295`,
  `arXiv:2303.14815v2`, Section 6 Appendix)**: in the unnumbered display equation following
  `\eqref{eq:exp_restglied}`, the left-hand side writes $P_N(\lambda)$ instead of
  $\mathrm{e}^{-\lambda T} P_N(\lambda)$ (omitting the non-vanishing factor
  $\mathrm{e}^{-\lambda T}$). Consequently, $P_N(\lambda)$ itself does not converge to
  $P_\infty(\lambda) = \lambda + b + a \mathrm{e}^{-\lambda T}$ as $N \to \infty$ (disproved at
  $a = 2/5, b = 1/10, T = 1, \lambda = 1$ in
  `Papers.arxiv_2303_14815.not_tendsto_odeCharPolyFun_linearDDECharFun`). The sharp repair
  multiplies $P_N(\lambda)$ by $\mathrm{e}^{-\lambda T}$, which converges to
  `linearDDECharFun a b T z` (`Papers.arxiv_2303_14815.tendsto_exp_mul_odeCharPolyFun`).
-/

public section

namespace Papers.arxiv_2303_14815

open scoped Polynomial Topology

/-! ### 1. Linear DDE and Single-Delay Characteristic Equation -/

/-- A real-valued trajectory `x : ℝ → ℝ` is a global classical solution of the scalar linear
delay differential equation $\dot{x}(t) = -c - b x(t) - a x(t - T)$. -/
def IsLinearDDESolution (a b c T : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (-c - b * x t - a * x (t - T)) t

theorem isLinearDDESolution_def (a b c T : ℝ) (x : ℝ → ℝ) :
    IsLinearDDESolution a b c T x =
      ∀ t : ℝ, HasDerivAt x (-c - b * x t - a * x (t - T)) t := by
  rfl

@[simp, grind =]
theorem isLinearDDESolution_iff {a b c T : ℝ} {x : ℝ → ℝ} :
    IsLinearDDESolution a b c T x ↔
      ∀ t : ℝ, HasDerivAt x (-c - b * x t - a * x (t - T)) t := by
  rfl

/-- Constant equilibrium fixpoint $x^* = -c / (a + b)$ of $\dot{x}(t) = -c - b x(t) - a x(t - T)$
when $a + b \ne 0$. -/
noncomputable def linearDDEEquilibrium (a b c : ℝ) : ℝ :=
  -c / (a + b)

theorem linearDDEEquilibrium_def (a b c : ℝ) :
    linearDDEEquilibrium a b c = -c / (a + b) := by
  rfl

@[simp, grind =]
theorem linearDDEEquilibrium_zero (a b : ℝ) :
    linearDDEEquilibrium a b 0 = 0 := by
  rw [linearDDEEquilibrium_def]
  simp

/-- For $a + b \ne 0$, a constant trajectory $t \mapsto x_0$ solves the linear DDE if and only if
$x_0 = -c / (a + b)$. -/
theorem isLinearDDESolution_const_iff {a b c T x₀ : ℝ} (hab : a + b ≠ 0) :
    IsLinearDDESolution a b c T (fun _ ↦ x₀) ↔ x₀ = linearDDEEquilibrium a b c := by
  rw [isLinearDDESolution_iff, linearDDEEquilibrium_def]
  constructor
  · intro h
    have h0 : 0 = -c - b * x₀ - a * x₀ := (hasDerivAt_const (0 : ℝ) x₀).unique (h 0)
    rw [eq_div_iff hab]
    linarith
  · rintro rfl t
    have hsum : -c - b * (-c / (a + b)) - a * (-c / (a + b)) = 0 := by
      have hmul : (a + b) * (-c / (a + b)) = -c := mul_div_cancel₀ (-c) hab
      linarith
    rw [hsum]
    exact hasDerivAt_const t (-c / (a + b))

/-- For $a + b \ne 0$, the constant function at `linearDDEEquilibrium a b c` solves the linear
DDE. -/
theorem isLinearDDESolution_const_equilibrium {a b c T : ℝ} (hab : a + b ≠ 0) :
    IsLinearDDESolution a b c T (fun _ ↦ linearDDEEquilibrium a b c) :=
  (isLinearDDESolution_const_iff hab).mpr rfl

/-- The zero trajectory solves the homogeneous ($c = 0$) linear DDE for all
$a, b, T \in \mathbb{R}$. -/
theorem isLinearDDESolution_zero (a b T : ℝ) :
    IsLinearDDESolution a b 0 T 0 := by
  intro t
  simp

/-- Shifting by the constant equilibrium $x^* = -c / (a + b)$ reduces the inhomogeneous linear DDE
to the homogeneous equation with $c = 0$. -/
theorem isLinearDDESolution_sub_equilibrium_iff {a b c T : ℝ} (hab : a + b ≠ 0) {x : ℝ → ℝ} :
    IsLinearDDESolution a b c T x ↔
      IsLinearDDESolution a b 0 T (fun t ↦ x t - linearDDEEquilibrium a b c) := by
  have hmul : (a + b) * linearDDEEquilibrium a b c = -c := by
    rw [linearDDEEquilibrium_def]
    exact mul_div_cancel₀ (-c) hab
  constructor <;> intro h t
  · have hderiv := (h t).sub_const (linearDDEEquilibrium a b c)
    convert hderiv using 1
    linarith
  · have hderiv := (h t).add_const (linearDDEEquilibrium a b c)
    convert hderiv using 1
    · ext s
      ring
    · linarith

/-- Characteristic function $\lambda + b + a e^{-\lambda T}$ of the homogeneous single-delay
linear DDE $\dot{x}(t) = -b x(t) - a x(t - T)$. -/
noncomputable def linearDDECharFun (a b T : ℝ) (z : ℂ) : ℂ :=
  z + (b : ℂ) + (a : ℂ) * Complex.exp (-z * (T : ℂ))

theorem linearDDECharFun_def (a b T : ℝ) (z : ℂ) :
    linearDDECharFun a b T z = z + (b : ℂ) + (a : ℂ) * Complex.exp (-z * (T : ℂ)) := by
  rfl

@[simp, grind =]
theorem linearDDECharFun_zero_delay (a b : ℝ) (z : ℂ) :
    linearDDECharFun a b 0 z = z + (b : ℂ) + (a : ℂ) := by
  rw [linearDDECharFun_def]
  simp

@[simp, grind =]
theorem linearDDECharFun_conj (a b T : ℝ) (z : ℂ) :
    linearDDECharFun a b T (starRingEnd ℂ z) = starRingEnd ℂ (linearDDECharFun a b T z) := by
  rw [linearDDECharFun_def, linearDDECharFun_def]
  simp [← Complex.exp_conj]

/-- Real part of `linearDDECharFun a b T z` in terms of $p = \mathrm{Re}(z)$ and
$q = \mathrm{Im}(z)$. -/
theorem linearDDECharFun_re (a b T : ℝ) (z : ℂ) :
    (linearDDECharFun a b T z).re =
      z.re + b + a * Real.exp (-z.re * T) * Real.cos (z.im * T) := by
  rw [linearDDECharFun_def]
  simp [Complex.exp_re, mul_assoc]

/-- Imaginary part of `linearDDECharFun a b T z` in terms of $p = \mathrm{Re}(z)$ and
$q = \mathrm{Im}(z)$. -/
theorem linearDDECharFun_im (a b T : ℝ) (z : ℂ) :
    (linearDDECharFun a b T z).im =
      z.im - a * Real.exp (-z.re * T) * Real.sin (z.im * T) := by
  rw [linearDDECharFun_def]
  simp [Complex.exp_im, sub_eq_add_neg, mul_assoc]

private lemma hasDerivAt_cexp_mul_ofReal (C z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ C * Complex.exp (z * (s : ℂ)))
      (C * (z * Complex.exp (z * (t : ℂ)))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) z t := by
    simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul z
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)))
      (Complex.exp (z * (t : ℂ)) * z) t :=
    (Complex.hasDerivAt_exp (z * (t : ℂ))).comp t hlin
  simpa [mul_comm, mul_left_comm, mul_assoc] using hexp.const_mul C

/-- For a nonzero amplitude $C \in \mathbb{C}$, the complex exponential ansatz
$t \mapsto C e^{z t}$ satisfies $\dot{w}(t) = -b w(t) - a w(t - T)$ for all $t \in \mathbb{R}$
if and only if `linearDDECharFun a b T z = 0`. -/
theorem hasDerivAt_exp_ansatz_iff_linearDDECharFun_eq_zero
    {a b T : ℝ} {C z : ℂ} (hC : C ≠ 0) :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ C * Complex.exp (z * (s : ℂ)))
      (-((b : ℂ) * (C * Complex.exp (z * (t : ℂ)))) -
        (a : ℂ) * (C * Complex.exp (z * ((t - T : ℝ) : ℂ)))) t) ↔
      linearDDECharFun a b T z = 0 := by
  have hrhs (t : ℝ) :
      C * (z * Complex.exp (z * (t : ℂ))) -
        (-((b : ℂ) * (C * Complex.exp (z * (t : ℂ)))) -
          (a : ℂ) * (C * Complex.exp (z * ((t - T : ℝ) : ℂ)))) =
      C * Complex.exp (z * (t : ℂ)) * linearDDECharFun a b T z := by
    have hsplit : z * ((t - T : ℝ) : ℂ) = z * (t : ℂ) + (-z * (T : ℂ)) := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add, linearDDECharFun_def]
    ring
  constructor
  · intro h
    have h0 := (hasDerivAt_cexp_mul_ofReal C z 0).unique (h 0)
    have hsub : C * Complex.exp (z * ((0 : ℝ) : ℂ)) * linearDDECharFun a b T z = 0 := by
      rw [← hrhs 0, sub_eq_zero]
      exact h0
    rcases mul_eq_zero.mp hsub with hce | hz
    · exfalso
      exact mul_ne_zero hC (Complex.exp_ne_zero _) hce
    · exact hz
  · intro hz t
    have heq : C * (z * Complex.exp (z * (t : ℂ))) =
        -((b : ℂ) * (C * Complex.exp (z * (t : ℂ)))) -
          (a : ℂ) * (C * Complex.exp (z * ((t - T : ℝ) : ℂ))) := by
      rw [← sub_eq_zero, hrhs t, hz, mul_zero]
    rw [← heq]
    exact hasDerivAt_cexp_mul_ofReal C z t

/-- If `linearDDECharFun a b T z = 0`, then for every complex amplitude $C \in \mathbb{C}$, the
real part $x(t) = \mathrm{Re}(C e^{z t})$ solves the homogeneous linear DDE
$\dot{x}(t) = -b x(t) - a x(t - T)$. -/
theorem isLinearDDESolution_re_exp_of_linearDDECharFun_eq_zero
    {a b T : ℝ} {z : ℂ} (hz : linearDDECharFun a b T z = 0) (C : ℂ) :
    IsLinearDDESolution a b 0 T (fun t ↦ (C * Complex.exp (z * (t : ℂ))).re) := by
  rcases eq_or_ne C 0 with rfl | hC
  · intro t
    simpa using hasDerivAt_const t (0 : ℝ)
  · intro t
    have hc := (hasDerivAt_exp_ansatz_iff_linearDDECharFun_eq_zero hC).mpr hz t
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
    simpa [Function.comp_def, Complex.reCLM_apply] using hre

/-- Unconditional delay-independent stability for $0 < a \le b$ and $0 \le T$: every root of
`linearDDECharFun a b T z = 0` has strictly negative real part. -/
theorem re_neg_of_linearDDECharFun_eq_zero_of_le
    {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b) (hT : 0 ≤ T) {z : ℂ}
    (hz : linearDDECharFun a b T z = 0) : z.re < 0 := by
  by_contra! hp
  have hre : z.re + b + a * Real.exp (-z.re * T) * Real.cos (z.im * T) = 0 := by
    simpa [linearDDECharFun_re] using congrArg Complex.re hz
  have him : z.im - a * Real.exp (-z.re * T) * Real.sin (z.im * T) = 0 := by
    simpa [linearDDECharFun_im] using congrArg Complex.im hz
  have hexp_le : Real.exp (-z.re * T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_pos : 0 < Real.exp (-z.re * T) := Real.exp_pos _
  have hcos_ge : -1 ≤ Real.cos (z.im * T) := Real.neg_one_le_cos _
  have hterm : -a ≤ a * Real.exp (-z.re * T) * Real.cos (z.im * T) := by
    have h1 : -1 ≤ Real.exp (-z.re * T) * Real.cos (z.im * T) := by nlinarith
    nlinarith
  rcases hp.eq_or_lt with hp0 | hp_pos
  · have hpz : z.re = 0 := hp0.symm
    rw [hpz] at hre him
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, zero_add] at hre him
    have hcos_eq : Real.cos (z.im * T) = -1 := by nlinarith
    have hsin_sq : Real.sin (z.im * T) ^ 2 = 0 := by
      have hsq := Real.sin_sq_add_cos_sq (z.im * T)
      rw [hcos_eq] at hsq
      linarith
    have hsin_eq : Real.sin (z.im * T) = 0 := sq_eq_zero_iff.mp hsin_sq
    have hzim : z.im = 0 := by linarith [show a * Real.sin (z.im * T) = 0 by rw [hsin_eq, mul_zero]]
    rw [hzim, zero_mul, Real.cos_zero] at hcos_eq
    norm_num at hcos_eq
  · linarith

/-! ### 2. Single-Delay Primary Hopf Bifurcation -/

/-- Critical Hopf angular frequency $q = \sqrt{a^2 - b^2}$ of the single-delay linear DDE. -/
noncomputable def hopfCriticalFreq (a b : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 - b ^ 2)

theorem hopfCriticalFreq_def (a b : ℝ) :
    hopfCriticalFreq a b = Real.sqrt (a ^ 2 - b ^ 2) := by
  rfl

@[simp, grind =]
theorem hopfCriticalFreq_self (a : ℝ) :
    hopfCriticalFreq a a = 0 := by
  rw [hopfCriticalFreq_def]
  simp

/-- When $b = 0$ and $a \ge 0$, `hopfCriticalFreq a 0` simplifies to $a$. -/
theorem hopfCriticalFreq_zero_right {a : ℝ} (ha : 0 ≤ a) :
    hopfCriticalFreq a 0 = a := by
  rw [hopfCriticalFreq_def]
  simp [Real.sqrt_sq ha]

/-- Primary Hopf critical delay $T_{\mathrm{Hopf}} = \arccos(-b / a) / \sqrt{a^2 - b^2}$ of the
single-delay linear DDE. -/
noncomputable def hopfCriticalDelay (a b : ℝ) : ℝ :=
  Real.arccos (-b / a) / Real.sqrt (a ^ 2 - b ^ 2)

theorem hopfCriticalDelay_def (a b : ℝ) :
    hopfCriticalDelay a b = Real.arccos (-b / a) / Real.sqrt (a ^ 2 - b ^ 2) := by
  rfl

/-- When $b = 0$ and $a > 0$, `hopfCriticalDelay a 0` simplifies to $\pi / (2 a)$. -/
theorem hopfCriticalDelay_zero_right {a : ℝ} (ha : 0 < a) :
    hopfCriticalDelay a 0 = Real.pi / (2 * a) := by
  rw [hopfCriticalDelay_def]
  simp [Real.arccos_zero, Real.sqrt_sq ha.le]
  ring

/-- For $0 \le b < a$, the critical Hopf frequency $q = \sqrt{a^2 - b^2}$ is strictly positive. -/
theorem hopfCriticalFreq_pos {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    0 < hopfCriticalFreq a b := by
  rw [hopfCriticalFreq_def]
  exact Real.sqrt_pos_of_pos (by nlinarith)

/-- For $0 \le b < a$, the square of `hopfCriticalFreq a b` equals $a^2 - b^2$. -/
theorem hopfCriticalFreq_sq {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    hopfCriticalFreq a b ^ 2 = a ^ 2 - b ^ 2 := by
  rw [hopfCriticalFreq_def]
  exact Real.sq_sqrt (by nlinarith)

/-- For $0 \le b < a$, the critical Hopf delay $T_{\mathrm{Hopf}}$ is strictly positive. -/
theorem hopfCriticalDelay_pos {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    0 < hopfCriticalDelay a b := by
  rw [hopfCriticalDelay_def]
  refine div_pos ?_ (hopfCriticalFreq_pos hb hba)
  rw [Real.arccos_pos]
  have ha : 0 < a := hb.trans_lt hba
  have hnonpos : -b / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) ha.le
  linarith

/-- For $0 \le b < a$, $q T_{\mathrm{Hopf}} = \arccos(-b / a)$. -/
theorem hopfCriticalFreq_mul_hopfCriticalDelay {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    hopfCriticalFreq a b * hopfCriticalDelay a b = Real.arccos (-b / a) := by
  rw [hopfCriticalFreq_def, hopfCriticalDelay_def]
  exact mul_div_cancel₀ _ (hopfCriticalFreq_pos hb hba).ne'

/-- Trigonometric balance $-a \cos(q T_{\mathrm{Hopf}}) = b$ at the primary Hopf point. -/
theorem neg_mul_cos_hopfCriticalFreq_mul_hopfCriticalDelay {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    -a * Real.cos (hopfCriticalFreq a b * hopfCriticalDelay a b) = b := by
  have ha : 0 < a := hb.trans_lt hba
  rw [hopfCriticalFreq_mul_hopfCriticalDelay hb hba, Real.cos_arccos]
  · field_simp [ha.ne']
  · rw [le_div_iff₀ ha]
    linarith
  · rw [div_le_iff₀ ha]
    linarith

/-- Trigonometric balance $a \sin(q T_{\mathrm{Hopf}}) = q$ at the primary Hopf point. -/
theorem mul_sin_hopfCriticalFreq_mul_hopfCriticalDelay {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    a * Real.sin (hopfCriticalFreq a b * hopfCriticalDelay a b) = hopfCriticalFreq a b := by
  have ha : 0 < a := hb.trans_lt hba
  rw [hopfCriticalFreq_mul_hopfCriticalDelay hb hba, Real.sin_arccos, hopfCriticalFreq_def]
  have h1 : 1 - (-b / a) ^ 2 = (a ^ 2 - b ^ 2) / a ^ 2 := by
    field_simp [ha.ne']
  rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq ha.le, mul_div_cancel₀ _ ha.ne']

/-- At $T = T_{\mathrm{Hopf}}$, $+i q$ is a purely imaginary root of the DDE characteristic
equation. -/
theorem linearDDECharFun_hopfCriticalDelay {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    linearDDECharFun a b (hopfCriticalDelay a b) (Complex.I * (hopfCriticalFreq a b : ℂ)) = 0 := by
  apply Complex.ext
  · rw [linearDDECharFun_re]
    simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.ofReal_re, Complex.I_im, one_mul,
      Complex.ofReal_im, mul_zero, sub_self, neg_zero, Real.exp_zero, Complex.mul_im,
      zero_add, Complex.zero_re]
    linarith [neg_mul_cos_hopfCriticalFreq_mul_hopfCriticalDelay hb hba]
  · rw [linearDDECharFun_im]
    simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.ofReal_im, Complex.I_im, one_mul,
      Complex.ofReal_re, Complex.mul_re, mul_zero, sub_self, neg_zero, Real.exp_zero,
      Complex.zero_im, mul_one, zero_add]
    have hsin := mul_sin_hopfCriticalFreq_mul_hopfCriticalDelay hb hba
    linarith

/-- At $T = T_{\mathrm{Hopf}}$, $-i q$ is also a purely imaginary root of the DDE characteristic
equation. -/
theorem linearDDECharFun_hopfCriticalDelay_neg {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    linearDDECharFun a b (hopfCriticalDelay a b)
      (-(Complex.I * (hopfCriticalFreq a b : ℂ))) = 0 := by
  have hconj : starRingEnd ℂ (Complex.I * (hopfCriticalFreq a b : ℂ)) =
      -(Complex.I * (hopfCriticalFreq a b : ℂ)) := by simp
  rw [← hconj, linearDDECharFun_conj, linearDDECharFun_hopfCriticalDelay hb hba, map_zero]

/-- Subcritical Hurwitz stability for the single-delay linear DDE: for $0 \le b < a$ and
$0 \le T < T_{\mathrm{Hopf}}$, every root of `linearDDECharFun a b T z = 0` satisfies
$\mathrm{Re}(z) < 0$. -/
theorem re_neg_of_linearDDECharFun_eq_zero_of_lt_hopfCriticalDelay
    {a b T : ℝ} (hb : 0 ≤ b) (hba : b < a) (hT₀ : 0 ≤ T) (hT : T < hopfCriticalDelay a b)
    {z : ℂ} (hz : linearDDECharFun a b T z = 0) : z.re < 0 := by
  have ha : 0 < a := hb.trans_lt hba
  suffices haux : ∀ w : ℂ, linearDDECharFun a b T w = 0 → 0 ≤ w.im → w.re < 0 by
    rcases le_or_gt 0 z.im with hzim | hzim
    · exact haux z hz hzim
    · have hz' : linearDDECharFun a b T (starRingEnd ℂ z) = 0 := by
        rw [linearDDECharFun_conj, hz, map_zero]
      simpa using haux (starRingEnd ℂ z) hz' (by simpa using hzim.le)
  intro w hw hwim
  by_contra! hp
  have hre : w.re + b = -a * Real.exp (-w.re * T) * Real.cos (w.im * T) := by
    have h0 := congrArg Complex.re hw
    rw [linearDDECharFun_re, Complex.zero_re] at h0
    linarith
  have him : w.im = a * Real.exp (-w.re * T) * Real.sin (w.im * T) := by
    have h0 := congrArg Complex.im hw
    rw [linearDDECharFun_im, Complex.zero_im] at h0
    linarith
  have hexp_pos : 0 < Real.exp (-w.re * T) := Real.exp_pos _
  have hexp_le : Real.exp (-w.re * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hsq : (w.re + b) ^ 2 + w.im ^ 2 = (a * Real.exp (-w.re * T)) ^ 2 := by
    calc (w.re + b) ^ 2 + w.im ^ 2
      _ = (-a * Real.exp (-w.re * T) * Real.cos (w.im * T)) ^ 2 +
            (a * Real.exp (-w.re * T) * Real.sin (w.im * T)) ^ 2 := by rw [hre, ← him]
      _ = (a * Real.exp (-w.re * T)) ^ 2 *
            (Real.cos (w.im * T) ^ 2 + Real.sin (w.im * T) ^ 2) := by ring
      _ = (a * Real.exp (-w.re * T)) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have haexp_le : (a * Real.exp (-w.re * T)) ^ 2 ≤ a ^ 2 := by
    have h1 : a * Real.exp (-w.re * T) ≤ a := by nlinarith
    have h0 : 0 ≤ a * Real.exp (-w.re * T) := by positivity
    nlinarith
  have hq_sq : w.im ^ 2 ≤ hopfCriticalFreq a b ^ 2 := by
    rw [hopfCriticalFreq_sq hb hba]
    have hb_sq : b ^ 2 ≤ (w.re + b) ^ 2 := by nlinarith
    linarith
  have hq_pos_freq : 0 < hopfCriticalFreq a b := hopfCriticalFreq_pos hb hba
  have hq_le : w.im ≤ hopfCriticalFreq a b := by
    nlinarith [sq_nonneg (w.im - hopfCriticalFreq a b)]
  have hprod_lt : w.im * T < Real.arccos (-b / a) := by
    calc w.im * T
      _ ≤ hopfCriticalFreq a b * T := mul_le_mul_of_nonneg_right hq_le hT₀
      _ < hopfCriticalFreq a b * hopfCriticalDelay a b :=
          mul_lt_mul_of_pos_left hT hq_pos_freq
      _ = Real.arccos (-b / a) := hopfCriticalFreq_mul_hopfCriticalDelay hb hba
  have harccos_le_pi : Real.arccos (-b / a) ≤ Real.pi := Real.arccos_le_pi _
  have hcos_lt : Real.cos (Real.arccos (-b / a)) < Real.cos (w.im * T) :=
    Real.strictAntiOn_cos ⟨by positivity, hprod_lt.le.trans harccos_le_pi⟩
      ⟨Real.arccos_nonneg _, harccos_le_pi⟩ hprod_lt
  rw [Real.cos_arccos (by rw [le_div_iff₀ ha]; linarith) (by rw [div_le_iff₀ ha]; linarith)]
    at hcos_lt
  have hmul : -b * Real.exp (-w.re * T) < a * Real.exp (-w.re * T) * Real.cos (w.im * T) := by
    have h1 : -b < Real.cos (w.im * T) * a := (div_lt_iff₀ ha).mp hcos_lt
    nlinarith
  linarith [show b * Real.exp (-w.re * T) ≤ b by nlinarith]

/-- Implicit eigenvalue velocity
$\frac{d\lambda}{dT}\big|_{T = T_{\mathrm{Hopf}},\, \lambda = i q}$ along the primary Hopf branch.
-/
noncomputable def hopfCrossingVelocity (a b : ℝ) : ℂ :=
  -(Complex.I * (hopfCriticalFreq a b : ℂ)) *
      ((b : ℂ) + Complex.I * (hopfCriticalFreq a b : ℂ)) /
    (1 + (hopfCriticalDelay a b : ℂ) * ((b : ℂ) + Complex.I * (hopfCriticalFreq a b : ℂ)))

theorem hopfCrossingVelocity_def (a b : ℝ) :
    hopfCrossingVelocity a b =
      -(Complex.I * (hopfCriticalFreq a b : ℂ)) *
          ((b : ℂ) + Complex.I * (hopfCriticalFreq a b : ℂ)) /
        (1 + (hopfCriticalDelay a b : ℂ) * ((b : ℂ) + Complex.I * (hopfCriticalFreq a b : ℂ))) := by
  rfl

/-- Complex derivative of `linearDDECharFun a b T` with respect to the spectral parameter $z$. -/
theorem hasDerivAt_linearDDECharFun_right (a b T : ℝ) (z : ℂ) :
    HasDerivAt (linearDDECharFun a b T)
      (1 - (a : ℂ) * (T : ℂ) * Complex.exp (-z * (T : ℂ))) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ -w * (T : ℂ)) (-(T : ℂ)) z := by
    simpa using (hasDerivAt_id z).neg.mul_const (T : ℂ)
  have hexp := ((Complex.hasDerivAt_exp (-z * (T : ℂ))).comp z hlin).const_mul (a : ℂ)
  have hfull := ((hasDerivAt_id z).add_const (b : ℂ)).add hexp
  refine (hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
  · rw [linearDDECharFun_def]
    simp
  · ring

/-- Derivative of $T \mapsto \text{linearDDECharFun } a\, b\, T\, z$ with respect to the delay
$T$. -/
theorem hasDerivAt_linearDDECharFun_delay (a b : ℝ) (z : ℂ) (T : ℝ) :
    HasDerivAt (fun s : ℝ ↦ linearDDECharFun a b s z)
      (-(a : ℂ) * z * Complex.exp (-z * (T : ℂ))) T := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -z * (s : ℂ)) (-z) T := by
    simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul (-z)
  have hexp := ((Complex.hasDerivAt_exp (-z * (T : ℂ))).comp T hlin).const_mul (a : ℂ)
  have hfull := hexp.const_add (z + (b : ℂ))
  refine (hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · rw [linearDDECharFun_def]
    rfl
  · ring

/-- At $(T_{\mathrm{Hopf}}, i q)$, `hopfCrossingVelocity a b` satisfies the implicit-differentiation
relation $(\partial_z F) v + \partial_T F = 0$ for
$F(T, z) = \text{linearDDECharFun } a\, b\, T\, z$. -/
theorem mul_hopfCrossingVelocity_eq {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    (1 - (a : ℂ) * (hopfCriticalDelay a b : ℂ) *
        Complex.exp (-(Complex.I * (hopfCriticalFreq a b : ℂ)) *
          (hopfCriticalDelay a b : ℂ))) *
      hopfCrossingVelocity a b =
    (a : ℂ) * (Complex.I * (hopfCriticalFreq a b : ℂ)) *
      Complex.exp (-(Complex.I * (hopfCriticalFreq a b : ℂ)) *
        (hopfCriticalDelay a b : ℂ)) := by
  have hroot := linearDDECharFun_hopfCriticalDelay hb hba
  rw [linearDDECharFun_def] at hroot
  have hexp : (a : ℂ) *
      Complex.exp (-(Complex.I * (hopfCriticalFreq a b : ℂ)) * (hopfCriticalDelay a b : ℂ)) =
      -((b : ℂ) + Complex.I * (hopfCriticalFreq a b : ℂ)) := by
    linear_combination hroot
  have h1 : 1 - (a : ℂ) * (hopfCriticalDelay a b : ℂ) *
      Complex.exp (-(Complex.I * (hopfCriticalFreq a b : ℂ)) * (hopfCriticalDelay a b : ℂ)) =
      1 + (hopfCriticalDelay a b : ℂ) * ((b : ℂ) + Complex.I * (hopfCriticalFreq a b : ℂ)) := by
    linear_combination -(hopfCriticalDelay a b : ℂ) * hexp
  have h2 : (a : ℂ) * (Complex.I * (hopfCriticalFreq a b : ℂ)) *
      Complex.exp (-(Complex.I * (hopfCriticalFreq a b : ℂ)) * (hopfCriticalDelay a b : ℂ)) =
      -(Complex.I * (hopfCriticalFreq a b : ℂ)) *
        ((b : ℂ) + Complex.I * (hopfCriticalFreq a b : ℂ)) := by
    linear_combination (Complex.I * (hopfCriticalFreq a b : ℂ)) * hexp
  have hT_pos : 0 < hopfCriticalDelay a b := hopfCriticalDelay_pos hb hba
  have hden_ne : (1 + (hopfCriticalDelay a b : ℂ) *
      ((b : ℂ) + Complex.I * (hopfCriticalFreq a b : ℂ))) ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re] at hre
    nlinarith
  rw [h1, h2, hopfCrossingVelocity_def]
  exact mul_div_cancel₀ _ hden_ne

/-- Closed-form expression for $\mathrm{Re}\!\left(\frac{d\lambda}{dT}\right)$ at the single-delay
primary Hopf bifurcation. -/
theorem hopfCrossingVelocity_re {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    (hopfCrossingVelocity a b).re =
      (a ^ 2 - b ^ 2) /
        ((1 + b * hopfCriticalDelay a b) ^ 2 + (a ^ 2 - b ^ 2) * hopfCriticalDelay a b ^ 2) := by
  set q := hopfCriticalFreq a b
  set Tc := hopfCriticalDelay a b
  have hq : q ^ 2 = a ^ 2 - b ^ 2 := hopfCriticalFreq_sq hb hba
  have hnum : -(Complex.I * (q : ℂ)) * ((b : ℂ) + Complex.I * (q : ℂ)) =
      ((q ^ 2 : ℝ) : ℂ) + Complex.I * ((-b * q : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hden : 1 + (Tc : ℂ) * ((b : ℂ) + Complex.I * (q : ℂ)) =
      ((1 + b * Tc : ℝ) : ℂ) + Complex.I * ((q * Tc : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hopfCrossingVelocity_def, hnum, hden, Complex.div_re]
  have hns : Complex.normSq (((1 + b * Tc : ℝ) : ℂ) + Complex.I * ((q * Tc : ℝ) : ℂ)) =
      (1 + b * Tc) ^ 2 + q ^ 2 * Tc ^ 2 := by
    rw [Complex.normSq_apply]
    simp
    ring
  rw [hns]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, Complex.ofReal_im, sub_self, add_zero, Complex.add_im,
    Complex.mul_im]
  rw [← hq]
  ring

/-- Transversality at the primary Hopf bifurcation: for $0 \le b < a$, the crossing velocity has
strictly positive real part. -/
theorem hopfCrossingVelocity_re_pos {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    0 < (hopfCrossingVelocity a b).re := by
  rw [hopfCrossingVelocity_re hb hba]
  have hT : 0 < hopfCriticalDelay a b := hopfCriticalDelay_pos hb hba
  refine div_pos (by nlinarith) ?_
  have h1 : 0 < (1 + b * hopfCriticalDelay a b) ^ 2 := sq_pos_of_pos (by nlinarith)
  have h2 : 0 ≤ (a ^ 2 - b ^ 2) * hopfCriticalDelay a b ^ 2 :=
    mul_nonneg (by nlinarith) (sq_nonneg _)
  linarith

/-- Rational enclosure $1.823474 < \arccos(-1 / 4) < 1.823499$. -/
theorem arccos_neg_one_fourth_bounds :
    1823474 / 1000000 < Real.arccos (-(1 / 4 : ℝ)) ∧
      Real.arccos (-(1 / 4 : ℝ)) < 1823499 / 1000000 := by
  have harccos : Real.arccos (-(1 / 4 : ℝ)) = Real.pi / 2 + Real.arcsin (1 / 4) := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_neg, sub_neg_eq_add]
  have hsin_lo : Real.sin (252678 / 1000000 : ℝ) < 1 / 4 := by
    have hb := Real.sin_bound (x := (252678 / 1000000 : ℝ)) (by norm_num)
    have hb' := (abs_le.mp hb).2
    rw [abs_of_nonneg (by norm_num)] at hb'
    norm_num at hb'
    linarith
  have hsin_hi : (1 / 4 : ℝ) < Real.sin (252702 / 1000000 : ℝ) := by
    have hb := Real.sin_bound (x := (252702 / 1000000 : ℝ)) (by norm_num)
    have hb' := (abs_le.mp hb).1
    rw [abs_of_nonneg (by norm_num)] at hb'
    norm_num at hb'
    linarith
  have hasin_lo : (252678 / 1000000 : ℝ) < Real.arcsin (1 / 4) := by
    rw [Real.lt_arcsin_iff_sin_lt' ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩]
    exact hsin_lo
  have hasin_hi : Real.arcsin (1 / 4) < (252702 / 1000000 : ℝ) := by
    rw [Real.arcsin_lt_iff_lt_sin' ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩]
    exact hsin_hi
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d6
    norm_num at h ⊢
    exact h
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by
    have h := Real.pi_lt_d6
    norm_num at h ⊢
    exact h
  rw [harccos]
  constructor <;> linarith

/-- Rational enclosure $0.387298 < \sqrt{3 / 20} < 0.387299$. -/
theorem sqrt_three_twentieths_bounds :
    387298 / 1000000 < Real.sqrt (3 / 20 : ℝ) ∧
      Real.sqrt (3 / 20 : ℝ) < 387299 / 1000000 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 387298 / 1000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 387299 / 1000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Numerical benchmark at the linearized Mackey–Glass parameters $a = 0.4$ and $b = 0.1$:
$|T_{\mathrm{Hopf}}(2/5, 1/10) - 4.708| < 5 \times 10^{-4}$. -/
theorem abs_hopfCriticalDelay_benchmark_sub_lt :
    |hopfCriticalDelay (2 / 5) (1 / 10) - 4708 / 1000| < 5 / 10000 := by
  rw [hopfCriticalDelay_def]
  have harg : (-(1 / 10 : ℝ)) / (2 / 5 : ℝ) = -(1 / 4 : ℝ) := by norm_num
  have hsq : (2 / 5 : ℝ) ^ 2 - (1 / 10 : ℝ) ^ 2 = 3 / 20 := by norm_num
  rw [harg, hsq]
  obtain ⟨ha_lo, ha_hi⟩ := arccos_neg_one_fourth_bounds
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_three_twentieths_bounds
  have hs_pos : 0 < Real.sqrt (3 / 20 : ℝ) := by linarith
  rw [abs_lt]
  constructor
  · have hdiv : (1823474 / 1000000 : ℝ) / (387299 / 1000000) <
        Real.arccos (-(1 / 4 : ℝ)) / Real.sqrt (3 / 20) := by
      rw [div_lt_div_iff₀ (by norm_num) hs_pos]
      nlinarith
    linarith
  · have hdiv : Real.arccos (-(1 / 4 : ℝ)) / Real.sqrt (3 / 20) <
        (1823499 / 1000000 : ℝ) / (387298 / 1000000) := by
      rw [div_lt_div_iff₀ hs_pos (by norm_num)]
      nlinarith
    linarith

/-! ### 3. Kernel-Series Jacobian and Characteristic Polynomial -/

/-- $(N + 1) \times (N + 1)$ Jacobian matrix $\mathbf{J}$ of the $N$th-order kernel-series ODE
system for the linear delay equation at the equilibrium $x_0 = \dots = x_N = 0$, with step delay
$T_N = T / N$. -/
noncomputable def linearDelayJacobian (N : ℕ) (T a b : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases
      ((if j = 0 then -b else 0) + (if j = Fin.last N then -a else 0))
      (fun m ↦
        if j = m.castSucc then 1 / (T / (N : ℝ))
        else if j = m.succ then -(1 / (T / (N : ℝ)))
        else 0)
      i

theorem linearDelayJacobian_def (N : ℕ) (T a b : ℝ) :
    linearDelayJacobian N T a b =
      Matrix.of fun i j ↦
        Fin.cases
          ((if j = 0 then -b else 0) + (if j = Fin.last N then -a else 0))
          (fun m ↦
            if j = m.castSucc then 1 / (T / (N : ℝ))
            else if j = m.succ then -(1 / (T / (N : ℝ)))
            else 0)
          i := by
  rfl

@[simp, grind =]
theorem linearDelayJacobian_zero_apply (N : ℕ) (T a b : ℝ) (j : Fin (N + 1)) :
    linearDelayJacobian N T a b 0 j =
      (if j = 0 then -b else 0) + (if j = Fin.last N then -a else 0) := by
  rw [linearDelayJacobian_def]
  rfl

/-- Top-left entry $\mathbf{J}_{0, 0} = -b$ of `linearDelayJacobian` for $N \ge 1$. -/
theorem linearDelayJacobian_zero_zero {N : ℕ} (hN : 1 ≤ N) (T a b : ℝ) :
    linearDelayJacobian N T a b 0 0 = -b := by
  have hne : (0 : Fin (N + 1)) ≠ Fin.last N := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  simp [hne]

/-- Top-right entry $\mathbf{J}_{0, N} = -a$ of `linearDelayJacobian` for $N \ge 1$. -/
theorem linearDelayJacobian_zero_last {N : ℕ} (hN : 1 ≤ N) (T a b : ℝ) :
    linearDelayJacobian N T a b 0 (Fin.last N) = -a := by
  have hne : Fin.last N ≠ (0 : Fin (N + 1)) := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  simp [hne]

@[simp, grind =]
theorem linearDelayJacobian_succ_apply (N : ℕ) (T a b : ℝ) (m : Fin N) (j : Fin (N + 1)) :
    linearDelayJacobian N T a b m.succ j =
      if j = m.castSucc then 1 / (T / (N : ℝ))
      else if j = m.succ then -(1 / (T / (N : ℝ)))
      else 0 := by
  rw [linearDelayJacobian_def]
  rfl

/-- Subdiagonal chain entry $\mathbf{J}_{m + 1, m} = (T / N)^{-1}$ of `linearDelayJacobian`. -/
theorem linearDelayJacobian_succ_castSucc (N : ℕ) (T a b : ℝ) (m : Fin N) :
    linearDelayJacobian N T a b m.succ m.castSucc = 1 / (T / (N : ℝ)) := by
  simp

/-- Diagonal chain entry $\mathbf{J}_{m + 1, m + 1} = -(T / N)^{-1}$ of `linearDelayJacobian`. -/
theorem linearDelayJacobian_succ_succ (N : ℕ) (T a b : ℝ) (m : Fin N) :
    linearDelayJacobian N T a b m.succ m.succ = -(1 / (T / (N : ℝ))) := by
  have hne : m.succ ≠ m.castSucc := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_castSucc] at hv
    omega
  simp [hne]

/-- Rescaled characteristic polynomial function
$P_N(z) = (b + z)\left(1 + \frac{T}{N} z\right)^N + a$ of the $N$th-order kernel-series ODE
approximation. -/
noncomputable def odeCharPolyFun (N : ℕ) (T a b : ℝ) (z : ℂ) : ℂ :=
  ((b : ℂ) + z) * (1 + ((T / (N : ℝ) : ℝ) : ℂ) * z) ^ N + (a : ℂ)

theorem odeCharPolyFun_def (N : ℕ) (T a b : ℝ) (z : ℂ) :
    odeCharPolyFun N T a b z =
      ((b : ℂ) + z) * (1 + ((T / (N : ℝ) : ℝ) : ℂ) * z) ^ N + (a : ℂ) := by
  rfl

@[simp, grind =]
theorem odeCharPolyFun_zero (T a b : ℝ) (z : ℂ) :
    odeCharPolyFun 0 T a b z = z + (b : ℂ) + (a : ℂ) := by
  rw [odeCharPolyFun_def]
  simp
  ring

@[simp, grind =]
theorem odeCharPolyFun_conj (N : ℕ) (T a b : ℝ) (z : ℂ) :
    odeCharPolyFun N T a b (starRingEnd ℂ z) = starRingEnd ℂ (odeCharPolyFun N T a b z) := by
  rw [odeCharPolyFun_def, odeCharPolyFun_def]
  simp

/-- Polynomial form $P_N(X) = (b + X)\left(1 + \frac{T}{N} X\right)^N + a \in \mathbb{C}[X]$ of
the kernel-series characteristic polynomial. -/
noncomputable def odeCharPoly (N : ℕ) (T a b : ℝ) : ℂ[X] :=
  (Polynomial.C (b : ℂ) + Polynomial.X) *
      (1 + Polynomial.C ((T / (N : ℝ) : ℝ) : ℂ) * Polynomial.X) ^ N +
    Polynomial.C (a : ℂ)

theorem odeCharPoly_def (N : ℕ) (T a b : ℝ) :
    odeCharPoly N T a b =
      (Polynomial.C (b : ℂ) + Polynomial.X) *
          (1 + Polynomial.C ((T / (N : ℝ) : ℝ) : ℂ) * Polynomial.X) ^ N +
        Polynomial.C (a : ℂ) := by
  rfl

@[simp, grind =]
theorem eval_odeCharPoly (N : ℕ) (T a b : ℝ) (z : ℂ) :
    (odeCharPoly N T a b).eval z = odeCharPolyFun N T a b z := by
  rw [odeCharPoly_def, odeCharPolyFun_def]
  simp

/-- Exact determinant identity $\det(z I - \mathbf{J}) = (T / N)^{-N} P_N(z)$ for the
$(N + 1) \times (N + 1)$ kernel-series Jacobian matrix (`1 ≤ N`, `0 < T`). -/
theorem det_sub_linearDelayJacobian
    {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 < T) (a b : ℝ) (z : ℂ) :
    (z • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) -
        (linearDelayJacobian N T a b).map Complex.ofReal).det =
      ((T / (N : ℝ) : ℂ))⁻¹ ^ N * odeCharPolyFun N T a b z := by
  let M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    z • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) -
      (linearDelayJacobian N T a b).map Complex.ofReal
  change M.det = _
  set τ : ℝ := T / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hτ_pos : 0 < τ := div_pos hT hN_pos
  have hτ_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_pos.ne'
  have h0_ne_last : (0 : Fin (N + 1)) ≠ Fin.last N := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  rw [Matrix.det_succ_row_zero]
  have hmid : ∀ j : Fin (N + 1), j ≠ 0 → j ≠ Fin.last N → M 0 j = 0 := by
    intro j hj0 hjl
    simp [M, hj0, hjl, Matrix.one_apply_ne hj0.symm]
  rw [Fintype.sum_eq_add 0 (Fin.last N) h0_ne_last fun j ⟨hj0, hjl⟩ ↦ by
    rw [hmid j hj0 hjl, mul_zero, zero_mul]]
  have hM00 : M 0 0 = z + (b : ℂ) := by
    simp [M, linearDelayJacobian_zero_zero hN]
  have hM0last : M 0 (Fin.last N) = (a : ℂ) := by
    simp [M, Matrix.one_apply_ne h0_ne_last, linearDelayJacobian_zero_last hN]
  have hsub0_lower : (M.submatrix Fin.succ (Fin.succAbove 0)).IsLowerTriangular := by
    intro i j hij
    have hij_val : i.val < j.val := hij
    have hne_succ : j.succ ≠ i.succ := fun h ↦ by
      have hv := congrArg Fin.val h
      simp only [Fin.val_succ] at hv
      omega
    have hne1 : i.succ ≠ j.succ := hne_succ.symm
    have hne2 : j.succ ≠ i.castSucc := fun h ↦ by
      have hv := congrArg Fin.val h
      simp only [Fin.val_succ, Fin.val_castSucc] at hv
      omega
    simp [M, Fin.succAbove_zero, Matrix.one_apply_ne hne1, hne_succ, hne2]
  have hsub0_det : (M.submatrix Fin.succ (Fin.succAbove 0)).det = (z + (τ : ℂ)⁻¹) ^ N := by
    rw [Matrix.det_of_isLowerTriangular _ hsub0_lower]
    have hdiag : ∀ i : Fin N, M.submatrix Fin.succ (Fin.succAbove 0) i i = z + (τ : ℂ)⁻¹ := by
      intro i
      have hne : i.succ ≠ i.castSucc := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_succ, Fin.val_castSucc] at hv
        omega
      simp [M, τ, Fin.succAbove_zero, hne]
    simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsubL_upper : (M.submatrix Fin.succ (Fin.succAbove (Fin.last N))).IsUpperTriangular := by
    intro i j hij
    have hij_val : j.val < i.val := hij
    have hne_cast : i.succ ≠ j.castSucc := fun h ↦ by
      have hv := congrArg Fin.val h
      simp only [Fin.val_succ, Fin.val_castSucc] at hv
      omega
    have hne1 : j.castSucc ≠ i.succ := hne_cast.symm
    have hne2 : j.castSucc ≠ i.castSucc := fun h ↦ by
      have hv := congrArg Fin.val h
      simp only [Fin.val_castSucc] at hv
      omega
    simp [M, Fin.succAbove_last, Matrix.one_apply_ne hne_cast, hne1, hne2]
  have hsubL_det :
      (M.submatrix Fin.succ (Fin.succAbove (Fin.last N))).det = (-(τ : ℂ)⁻¹) ^ N := by
    rw [Matrix.det_of_isUpperTriangular hsubL_upper]
    have hdiag : ∀ i : Fin N,
        M.submatrix Fin.succ (Fin.succAbove (Fin.last N)) i i = -(τ : ℂ)⁻¹ := by
      intro i
      have hne : i.succ ≠ i.castSucc := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_succ, Fin.val_castSucc] at hv
        omega
      simp [M, τ, Fin.succAbove_last, Matrix.one_apply_ne hne]
    simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hM00, hM0last, hsub0_det, hsubL_det]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_last]
  have hpow1 : (z + (τ : ℂ)⁻¹) ^ N = (τ : ℂ)⁻¹ ^ N * (1 + (τ : ℂ) * z) ^ N := by
    rw [← mul_pow]
    congr 1
    field_simp [hτ_ne]
    ring
  have hpow2 : (-1 : ℂ) ^ N * (a : ℂ) * (-(τ : ℂ)⁻¹) ^ N = (τ : ℂ)⁻¹ ^ N * (a : ℂ) := by
    have hneg : (-1 : ℂ) ^ N * (-(τ : ℂ)⁻¹) ^ N = (τ : ℂ)⁻¹ ^ N := by
      rw [← mul_pow]
      ring_nf
    linear_combination (a : ℂ) * hneg
  have hcast2 : ((T / (N : ℝ) : ℝ) : ℂ) = ((T : ℂ) / ((N : ℝ) : ℂ)) := by push_cast; rfl
  rw [odeCharPolyFun_def, hpow1, hpow2]
  simp only [τ, hcast2]
  ring

/-- Polynomial identity relating the matrix characteristic polynomial of `linearDelayJacobian`
to `odeCharPoly`. -/
theorem charpoly_linearDelayJacobian
    {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 < T) (a b : ℝ) :
    ((linearDelayJacobian N T a b).map Complex.ofReal).charpoly =
      Polynomial.C (((T / (N : ℝ) : ℂ))⁻¹ ^ N) * odeCharPoly N T a b := by
  apply Polynomial.funext
  intro z
  rw [Matrix.eval_charpoly, Polynomial.eval_mul, Polynomial.eval_C, eval_odeCharPoly]
  have hdiag : Matrix.scalar (Fin (N + 1)) z =
      z • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag]
  exact det_sub_linearDelayJacobian hN hT a b z

/-- A complex number $z \in \mathbb{C}$ is an eigenvalue of the $(N + 1) \times (N + 1)$
kernel-series Jacobian $\mathbf{J}$ if and only if $P_N(z) = 0$. -/
theorem exists_mulVec_linearDelayJacobian_eq_smul_iff
    {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 < T) (a b : ℝ) (z : ℂ) :
    (∃ v : Fin (N + 1) → ℂ, v ≠ 0 ∧
        ((linearDelayJacobian N T a b).map Complex.ofReal).mulVec v = z • v) ↔
      odeCharPolyFun N T a b z = 0 := by
  let J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    (linearDelayJacobian N T a b).map Complex.ofReal
  have hexists :
      (∃ v : Fin (N + 1) → ℂ, v ≠ 0 ∧
        (z • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) - J).mulVec v = 0) ↔
      (z • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) - J).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff
  have heq :
      (∃ v : Fin (N + 1) → ℂ, v ≠ 0 ∧ J.mulVec v = z • v) ↔
      (∃ v : Fin (N + 1) → ℂ, v ≠ 0 ∧
        (z • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) - J).mulVec v = 0) := by
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
  rw [heq, hexists, det_sub_linearDelayJacobian hN hT a b z, mul_eq_zero]
  have hτ_ne : ((T / (N : ℝ) : ℂ))⁻¹ ^ N ≠ 0 := by
    refine pow_ne_zero N (inv_ne_zero (div_ne_zero ?_ ?_))
    · exact Complex.ofReal_ne_zero.mpr hT.ne'
    · exact Nat.cast_ne_zero.mpr (by omega)
  exact or_iff_right hτ_ne

/-- As $N \to \infty$, multiplying the kernel-series characteristic polynomial $P_N(z)$ by
$e^{-z T}$ recovers the single-delay characteristic function `linearDDECharFun a b T z`. -/
theorem tendsto_exp_mul_odeCharPolyFun (a b T : ℝ) (z : ℂ) :
    Filter.Tendsto (fun N : ℕ ↦ Complex.exp (-z * (T : ℂ)) * odeCharPolyFun N T a b z)
      Filter.atTop (nhds (linearDDECharFun a b T z)) := by
  have hpow : Filter.Tendsto
      (fun N : ℕ ↦ (1 + ((T / (N : ℝ) : ℝ) : ℂ) * z) ^ N)
      Filter.atTop (nhds (Complex.exp (z * (T : ℂ)))) := by
    refine (Complex.tendsto_one_add_div_pow_exp (z * (T : ℂ))).congr fun N ↦ ?_
    congr 2
    push_cast
    ring
  have hlim : Filter.Tendsto
      (fun N : ℕ ↦ Complex.exp (-z * (T : ℂ)) * ((b : ℂ) + z) *
        (1 + ((T / (N : ℝ) : ℝ) : ℂ) * z) ^ N + (a : ℂ) * Complex.exp (-z * (T : ℂ)))
      Filter.atTop
      (nhds (Complex.exp (-z * (T : ℂ)) * ((b : ℂ) + z) * Complex.exp (z * (T : ℂ)) +
        (a : ℂ) * Complex.exp (-z * (T : ℂ)))) :=
    (hpow.const_mul (Complex.exp (-z * (T : ℂ)) * ((b : ℂ) + z))).add_const
      ((a : ℂ) * Complex.exp (-z * (T : ℂ)))
  have hlim_eq : Complex.exp (-z * (T : ℂ)) * ((b : ℂ) + z) * Complex.exp (z * (T : ℂ)) +
      (a : ℂ) * Complex.exp (-z * (T : ℂ)) = linearDDECharFun a b T z := by
    rw [linearDDECharFun_def]
    have hexp : Complex.exp (-z * (T : ℂ)) * Complex.exp (z * (T : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      ring_nf
      exact Complex.exp_zero
    linear_combination ((b : ℂ) + z) * hexp
  rw [hlim_eq] at hlim
  refine hlim.congr fun N ↦ ?_
  rw [odeCharPolyFun_def]
  ring

/-- Equivalently, dividing $P_N(z)$ by $(1 + (T / N) z)^N$ converges as $N \to \infty$ to
`linearDDECharFun a b T z`. -/
theorem tendsto_inv_pow_mul_odeCharPolyFun (a b T : ℝ) (z : ℂ) :
    Filter.Tendsto
      (fun N : ℕ ↦ ((1 + ((T / (N : ℝ) : ℝ) : ℂ) * z) ^ N)⁻¹ * odeCharPolyFun N T a b z)
      Filter.atTop (nhds (linearDDECharFun a b T z)) := by
  have hpow : Filter.Tendsto
      (fun N : ℕ ↦ (1 + ((T / (N : ℝ) : ℝ) : ℂ) * z) ^ N)
      Filter.atTop (nhds (Complex.exp (z * (T : ℂ)))) := by
    refine (Complex.tendsto_one_add_div_pow_exp (z * (T : ℂ))).congr fun N ↦ ?_
    congr 2
    push_cast
    ring
  have hinv : Filter.Tendsto
      (fun N : ℕ ↦ ((1 + ((T / (N : ℝ) : ℝ) : ℂ) * z) ^ N)⁻¹)
      Filter.atTop (nhds (Complex.exp (-z * (T : ℂ)))) := by
    rw [show Complex.exp (-z * (T : ℂ)) = (Complex.exp (z * (T : ℂ)))⁻¹ by
      rw [← Complex.exp_neg]; ring_nf]
    exact hpow.inv₀ (Complex.exp_ne_zero _)
  have hlim : Filter.Tendsto
      (fun N : ℕ ↦ ((b : ℂ) + z) + (a : ℂ) * ((1 + ((T / (N : ℝ) : ℝ) : ℂ) * z) ^ N)⁻¹)
      Filter.atTop (nhds (linearDDECharFun a b T z)) := by
    rw [linearDDECharFun_def, show z + (b : ℂ) = (b : ℂ) + z by ring]
    exact (hinv.const_mul (a : ℂ)).const_add ((b : ℂ) + z)
  refine hlim.congr' ?_
  filter_upwards [hpow.eventually_ne (Complex.exp_ne_zero _)] with N hne
  rw [odeCharPolyFun_def, mul_add, mul_left_comm ((1 + ((T / (N : ℝ) : ℝ) : ℂ) * z) ^ N)⁻¹
    ((b : ℂ) + z) _, inv_mul_cancel₀ hne, mul_one, mul_comm ((a : ℂ))]

/-! ### 4. Exponentially Distributed Delays ($N = 1$) and General $b \ge a$ Stability -/

/-- For exponentially distributed delays ($N = 1$) with $a > 0$, $b \ge 0$, and $T > 0$, every root
of $P_1(z) = 0$ has strictly negative real part; no Hopf bifurcation occurs for any $T > 0$. -/
theorem re_neg_of_odeCharPolyFun_one_eq_zero
    {a b T : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hT : 0 < T) {z : ℂ}
    (hz : odeCharPolyFun 1 T a b z = 0) : z.re < 0 := by
  by_contra! hp
  have him : z.im * (2 * T * z.re + 1 + b * T) = 0 := by
    have h0 := congrArg Complex.im hz
    simp only [odeCharPolyFun_def, Nat.cast_one, div_one, pow_one, Complex.add_im, Complex.mul_im,
      Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, zero_add, Complex.one_re,
      Complex.mul_re, Complex.one_im, Complex.zero_im] at h0
    linarith
  have hpos : 0 < 2 * T * z.re + 1 + b * T := by nlinarith
  have hzim : z.im = 0 := (mul_eq_zero.mp him).resolve_right hpos.ne'
  have hre : T * (z.re ^ 2 - z.im ^ 2) + (1 + b * T) * z.re + (a + b) = 0 := by
    have h0 := congrArg Complex.re hz
    simp only [odeCharPolyFun_def, Nat.cast_one, div_one, pow_one, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add, Complex.one_re,
      Complex.one_im, Complex.mul_im, Complex.zero_re] at h0
    linarith
  rw [hzim] at hre
  have hsq : 0 ≤ T * z.re ^ 2 := mul_nonneg hT.le (sq_nonneg z.re)
  have hlin : 0 ≤ (1 + b * T) * z.re := mul_nonneg (by positivity) hp
  linarith

/-- At $N = 1$, $P_1(i q) \ne 0$ for every $q \in \mathbb{R}$ and all $a, T > 0$ and $b \ge 0$. -/
theorem odeCharPolyFun_one_I_mul_ne_zero
    {a b T : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hT : 0 < T) (q : ℝ) :
    odeCharPolyFun 1 T a b (Complex.I * (q : ℂ)) ≠ 0 := by
  intro hz
  have hneg := re_neg_of_odeCharPolyFun_one_eq_zero ha hb hT hz
  simp at hneg

/-- For every order $N \ge 1$, $0 < a \le b$, and $T > 0$, every root of $P_N(z) = 0$ has strictly
negative real part. -/
theorem re_neg_of_odeCharPolyFun_eq_zero_of_le
    {N : ℕ} (hN : 1 ≤ N) {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b) (hT : 0 < T) {z : ℂ}
    (hz : odeCharPolyFun N T a b z = 0) : z.re < 0 := by
  by_contra! hp
  have hz_ne : z ≠ 0 := by
    rintro rfl
    have h0 := congrArg Complex.re hz
    simp only [odeCharPolyFun_def, mul_zero, add_zero, one_pow, mul_one, Complex.add_re,
      Complex.ofReal_re, Complex.zero_re] at h0
    linarith
  have hprod : ((b : ℂ) + z) * (1 + ((T / (N : ℝ) : ℝ) : ℂ) * z) ^ N = -(a : ℂ) := by
    rw [odeCharPolyFun_def] at hz
    linear_combination hz
  have hnorm_eq : ‖(b : ℂ) + z‖ * ‖1 + ((T / (N : ℝ) : ℝ) : ℂ) * z‖ ^ N = a := by
    have hn := congrArg norm hprod
    simpa [norm_mul, norm_pow, Complex.norm_real, abs_of_pos ha] using hn
  have hbz_ge : a ≤ ‖(b : ℂ) + z‖ := by
    have hre : a ≤ ((b : ℂ) + z).re := by
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith
    exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  set τ : ℝ := T / (N : ℝ)
  have hτ_pos : 0 < τ := div_pos hT (Nat.cast_pos.mpr (by omega))
  have hw_gt : 1 < ‖1 + (τ : ℂ) * z‖ := by
    have hsq : 1 < Complex.normSq (1 + (τ : ℂ) * z) := by
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
        add_zero]
      rcases hp.eq_or_lt with hp0 | hp_pos
      · have hzim_ne : z.im ≠ 0 := by
          intro hzim
          apply hz_ne
          exact Complex.ext hp0.symm hzim
        have hpos_im : 0 < (τ * z.im) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hτ_pos.ne' hzim_ne)
        rw [← hp0]
        linarith
      · have h1 : 1 < 1 + τ * z.re := by nlinarith
        nlinarith [sq_nonneg (τ * z.im)]
    rw [Complex.norm_def]
    exact Real.lt_sqrt_of_sq_lt (by simpa using hsq)
  have hpow_gt : 1 < ‖1 + (τ : ℂ) * z‖ ^ N := one_lt_pow₀ hw_gt (by omega)
  nlinarith

/-! ### 5. Non-Vacuity Witness and Appendix Rescaling Disproof -/

/-- Joint intended-domain non-vacuity witness at the benchmark parameters $a = 2/5, b = 1/10$:
exhibits the non-constant real oscillatory solution
$x(t) = \cos(q(2/5, 1/10) t)$ at the critical delay $T_{\mathrm{Hopf}}(2/5, 1/10) > 0$ together with
strictly positive crossing velocity $\mathrm{Re}(d\lambda / dT) > 0$. -/
theorem hopfBifurcation_nonvacuity_witness :
    let x : ℝ → ℝ := fun t ↦ Real.cos (hopfCriticalFreq (2 / 5) (1 / 10) * t)
    IsLinearDDESolution (2 / 5) (1 / 10) 0 (hopfCriticalDelay (2 / 5) (1 / 10)) x ∧
      x 0 ≠ x (Real.pi / hopfCriticalFreq (2 / 5) (1 / 10)) ∧
      0 < hopfCriticalDelay (2 / 5) (1 / 10) ∧
      0 < (hopfCrossingVelocity (2 / 5) (1 / 10)).re := by
  intro x
  have hb : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hba : (1 / 10 : ℝ) < 2 / 5 := by norm_num
  have hq_pos : 0 < hopfCriticalFreq (2 / 5) (1 / 10) := hopfCriticalFreq_pos hb hba
  have hroot := linearDDECharFun_hopfCriticalDelay hb hba
  have hsol_re := isLinearDDESolution_re_exp_of_linearDDECharFun_eq_zero hroot 1
  have hx_eq :
      (fun t : ℝ ↦
        ((1 : ℂ) * Complex.exp (Complex.I * (hopfCriticalFreq (2 / 5) (1 / 10) : ℂ) *
          (t : ℂ))).re) = x := by
    ext t
    have harg : Complex.I * (hopfCriticalFreq (2 / 5) (1 / 10) : ℂ) * (t : ℂ) =
        ((hopfCriticalFreq (2 / 5) (1 / 10) * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [one_mul, harg, Complex.exp_ofReal_mul_I_re]
  have hsol : IsLinearDDESolution (2 / 5) (1 / 10) 0 (hopfCriticalDelay (2 / 5) (1 / 10)) x :=
    hx_eq ▸ hsol_re
  have hnonconst : x 0 ≠ x (Real.pi / hopfCriticalFreq (2 / 5) (1 / 10)) := by
    dsimp only [x]
    rw [mul_zero, Real.cos_zero, mul_div_cancel₀ _ hq_pos.ne', Real.cos_pi]
    norm_num
  exact ⟨hsol, hnonconst, hopfCriticalDelay_pos hb hba, hopfCrossingVelocity_re_pos hb hba⟩

/-- Disproof (Case-1 rescaling note) for the unnumbered perturbation display in Section 6
Appendix (`paper.tex:1291–1295`, `arXiv:2303.14815v2`), which omits
the non-vanishing factor $e^{-\lambda T}$ on the left-hand side of
$P_N(\lambda) = \lambda + b + a e^{-\lambda T} - \epsilon [\dots]$: at the benchmark parameters
$a = 2/5$, $b = 1/10$, $T = 1$, $\lambda = 1$, $P_N(1)$ does not converge to
`linearDDECharFun (2 / 5) (1 / 10) 1 1` as $N \to \infty$ (the sharp repair is
`tendsto_exp_mul_odeCharPolyFun`). -/
theorem not_tendsto_odeCharPolyFun_linearDDECharFun :
    ¬ Filter.Tendsto (fun N : ℕ ↦ odeCharPolyFun N 1 (2 / 5) (1 / 10) 1) Filter.atTop
        (nhds (linearDDECharFun (2 / 5) (1 / 10) 1 1)) := by
  intro hlim
  have hexp_lim := tendsto_exp_mul_odeCharPolyFun (2 / 5) (1 / 10) 1 1
  have hconst_lim := hlim.const_mul (Complex.exp (-(1 : ℂ) * ((1 : ℝ) : ℂ)))
  have heq :
      Complex.exp (-(1 : ℂ) * ((1 : ℝ) : ℂ)) * linearDDECharFun (2 / 5) (1 / 10) 1 1 =
        linearDDECharFun (2 / 5) (1 / 10) 1 1 :=
    tendsto_nhds_unique hconst_lim hexp_lim
  have hprod :
      (Complex.exp (-(1 : ℂ) * ((1 : ℝ) : ℂ)) - 1) *
        linearDDECharFun (2 / 5) (1 / 10) 1 1 = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp hprod with hexp1 | hchar0
  · have hre : (Complex.exp (-(1 : ℂ) * ((1 : ℝ) : ℂ))).re = (1 : ℂ).re :=
      congrArg Complex.re (sub_eq_zero.mp hexp1)
    have harg : (-(1 : ℂ) * ((1 : ℝ) : ℂ)) = ((-1 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_re, Complex.one_re] at hre
    have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  · have hre := congrArg Complex.re hchar0
    rw [linearDDECharFun_re, Complex.zero_re] at hre
    simp only [Complex.one_re, Complex.one_im, Real.cos_zero, mul_one] at hre
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    linarith

end Papers.arxiv_2303_14815
