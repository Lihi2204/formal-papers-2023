module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajakta Rajmane, Jayvant Patade, M. T.
   Gophane, "Existence and Uniqueness Theorems for Differential Equations with Proportional
   Delay", arXiv:2303.09543, https://arxiv.org/abs/2303.09543. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.DelayDifferential.FractionalVolterra
public import Papers.arxiv_2303_09543.Preliminaries

/-!
# Fractional Proportional-Delay Differential Equations: Scalar Theory

Formalizes Section 7 and Subsections 7.1–7.2 of Rajmane, Patade, and Gophane, *Existence and
Uniqueness Theorems for Differential Equations with Proportional Delay* (`arXiv:2303.09543v1`):
1. Regularized Caputo fractional derivative of order $0 < \alpha \le 1$ (via
   `FractionalDelayDifferential.HasCaputoDerivAt`) and unconditional equivalence between the
   fractional proportional-delay initial value problem $D^\alpha y(t) = f(t, y(t), y(qt))$,
   $y(0) = y_0$ and the fractional Volterra integral equation
   $y(t) = y_0 + (I_{0^+}^\alpha (x \mapsto f(x, y(x), y(qx))))(t)$ on $[0, T]$, together with
   compatibility with the classical $C^1$ Caputo derivative `caputoOrderLeOne`.
2. Fractional successive approximations $\phi_k$, continuity and rectangle invariance on
   $[0, \zeta]$ with $\zeta = \min\{a, (\Gamma(\alpha + 1) b / M)^{1/\alpha}\}$, Mittag-Leffler
   factorial step estimates under a two-variable Lipschitz condition, uniform convergence, and
   unconditional Picard–Lindelöf existence and uniqueness for both the Volterra integral equation
   and the Caputo IVP.
3. Series solution of the fractional pantograph equation $D^\alpha y(t) = a y(t) + b y(qt)$,
   $y(0) = 1$, entire convergence for $t \ge 0$ when $0 < q < 1$, successive-approximation
   recurrence, Volterra integral and Caputo differential equation verification, and the
   Mittag-Leffler comparison sandwich
   $E_\alpha(a t^\alpha) \le y(t) \le E_\alpha((a + b) t^\alpha)$ for $a, b \ge 0$.
4. Series solution of the fractional Ambartsumian equation
   $D^\alpha y(t) = -y(t) + \frac{1}{q} y(t/q)$, $y(0) = 1$, reduction to the fractional
   pantograph coefficients, convergence for $t \ge 0$ when $q > 1$, and Volterra integral and
   Caputo differential equation verification.

## Main declarations

- `Papers.«arxiv-2303.09543».caputoOrderLeOne`,
  `Papers.«arxiv-2303.09543».IsFracPropDelayIVPSolOn`,
  `Papers.«arxiv-2303.09543».IsFracPropDelayIVPSolOn.caputoOrderLeOne_eq`,
  `Papers.«arxiv-2303.09543».IsFracPropDelayIntegralSolOn`,
  `Papers.«arxiv-2303.09543».isFracPropDelayIVPSolOn_iff_integral_Icc`,
  `Papers.«arxiv-2303.09543».isFracPropDelayIVPSolOn_iff_integral_Icc_of_continuous`: Caputo
  derivative of order $0 < \alpha \le 1$, regularized Caputo IVP predicate, $C^1$ compatibility
  bridge, and unconditional fractional Volterra integral equivalence.
- `Papers.«arxiv-2303.09543».fracPropDelayApprox`, `Papers.«arxiv-2303.09543».fracPropDelayRadius`,
  `Papers.«arxiv-2303.09543».fracPropDelayApprox_continuousOn_and_bounds`,
  `Papers.«arxiv-2303.09543».fracPropDelayApprox_step_bound`,
  `Papers.«arxiv-2303.09543».tendstoUniformlyOn_fracPropDelayApprox`,
  `Papers.«arxiv-2303.09543».existsUnique_fracPropDelayIntegralSolOn_of_lipschitz`,
  `Papers.«arxiv-2303.09543».isFracPropDelayIntegralSolOn_hasCaputoDerivAt`,
  `Papers.«arxiv-2303.09543».isFracPropDelayIntegralSolOn_riemannLiouvilleDeriv`,
  `Papers.«arxiv-2303.09543».existsUnique_fracPropDelayIVPSolOn_of_lipschitz`,
  `Papers.«arxiv-2303.09543».fracPropDelay_satisfies_thm15_hypotheses`: fractional successive
  approximations, unconditional Picard–Lindelöf existence/uniqueness for both Volterra and Caputo
  IVP solutions, and a non-$C^1$ nonlinear non-vacuity witness.
- `Papers.«arxiv-2303.09543».fracPantographCoeff`,
  `Papers.«arxiv-2303.09543».fracPantographPartialSum`,
  `Papers.«arxiv-2303.09543».fracPantographSeries`,
  `Papers.«arxiv-2303.09543».summable_norm_fracPantographTerm`,
  `Papers.«arxiv-2303.09543».summable_fracPantographSeries`,
  `Papers.«arxiv-2303.09543».fracPantographPartialSum_eq_approx`,
  `Papers.«arxiv-2303.09543».fracPantographSeries_integral_eq`,
  `Papers.«arxiv-2303.09543».fracPantographSeries_hasCaputoDerivAt`,
  `Papers.«arxiv-2303.09543».mittagLefflerOne_le_fracPantographSeries_le`: fractional pantograph
  power series, convergence, integral and Caputo equation verification, and Mittag-Leffler
  sandwich.
- `Papers.«arxiv-2303.09543».fracAmbartsumianCoeff`,
  `Papers.«arxiv-2303.09543».fracAmbartsumianPartialSum`,
  `Papers.«arxiv-2303.09543».fracAmbartsumianSeries`,
  `Papers.«arxiv-2303.09543».fracAmbartsumianCoeff_eq_fracPantographCoeff`,
  `Papers.«arxiv-2303.09543».summable_norm_fracAmbartsumianTerm`,
  `Papers.«arxiv-2303.09543».summable_fracAmbartsumianSeries`,
  `Papers.«arxiv-2303.09543».fracAmbartsumianPartialSum_eq_approx`,
  `Papers.«arxiv-2303.09543».fracAmbartsumianSeries_integral_eq`,
  `Papers.«arxiv-2303.09543».fracAmbartsumianSeries_hasCaputoDerivAt`: fractional Ambartsumian
  power series, pantograph bridge, convergence, and integral and Caputo equation verification.

## Source correspondence

* `Manuscript.tex`:
  - Section 7 (Eqs. (7.1)–(7.3) and fractional IVP–Volterra equivalence, Theorem 13):
    `caputoOrderLeOne`, `IsFracPropDelayIVPSolOn`, `IsFracPropDelayIVPSolOn.caputoOrderLeOne_eq`,
    `IsFracPropDelayIntegralSolOn`, `isFracPropDelayIVPSolOn_iff_integral_Icc`,
    `isFracPropDelayIVPSolOn_iff_integral_Icc_of_continuous`.
  - Section 7 (Theorem 14 and Picard–Lindelöf existence/uniqueness, Theorem 15):
    `fracPropDelayApprox`, `fracPropDelayRadius`, `fracPropDelayApprox_continuousOn_and_bounds`,
    `fracPropDelayApprox_step_bound`, `tendstoUniformlyOn_fracPropDelayApprox`,
    `fracPropDelayApprox_sub_sol_bound`,
    `existsUnique_fracPropDelayIntegralSolOn_of_lipschitz`,
    `isFracPropDelayIntegralSolOn_hasCaputoDerivAt`,
    `isFracPropDelayIntegralSolOn_riemannLiouvilleDeriv`,
    `existsUnique_fracPropDelayIVPSolOn_of_lipschitz`,
    `fracPropDelay_satisfies_thm15_hypotheses`.
  - Subsection 7.1 (Equations `(19)`–`(20)` and fractional pantograph theorems):
    `fracPantographCoeff`, `fracPantographPartialSum`, `fracPantographSeries`,
    `summable_norm_fracPantographTerm`, `summable_fracPantographSeries`,
    `tendstoUniformlyOn_fracPantographPartialSum`, `fracPantographPartialSum_eq_approx`,
    `fracPantographSeries_integral_eq`, `fracPantographSeries_hasCaputoDerivAt`,
    `mittagLefflerOne_le_fracPantographSeries_le`.
  - Subsection 7.2 (Equations `(24)`–`(25)` and fractional Ambartsumian theorem):
    `fracAmbartsumianCoeff`, `fracAmbartsumianPartialSum`, `fracAmbartsumianSeries`,
    `fracAmbartsumianCoeff_eq_fracPantographCoeff`, `summable_norm_fracAmbartsumianTerm`,
    `summable_fracAmbartsumianSeries`, `tendstoUniformlyOn_fracAmbartsumianPartialSum`,
    `fracAmbartsumianPartialSum_eq_approx`, `fracAmbartsumianSeries_integral_eq`,
    `fracAmbartsumianSeries_hasCaputoDerivAt`.
-/

public section

namespace Papers.arxiv_2303_09543

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### Section 7: Caputo Derivative of Order `0 < α ≤ 1` and Volterra Equivalence -/

/-- Left-sided Caputo fractional derivative of order $0 < \alpha \le 1$ anchored at $0$, unified
with the general $m$-th order Caputo derivative `caputoDerivGeneral 1`:
$D^1 f(t) = f'(t)$ for $\alpha = 1$, and $D^\alpha f(t) = (I_{0^+}^{1 - \alpha} f')(t)$ for
$\alpha \ne 1$. -/
@[nolint defsWithUnderscore]
noncomputable abbrev caputoOrderLeOne (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  caputoDerivGeneral 1 α f t

/-- Definitional unfolding of `caputoOrderLeOne` in terms of `caputoDerivGeneral 1`. -/
lemma caputoOrderLeOne_def (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    caputoOrderLeOne α f t = caputoDerivGeneral 1 α f t :=
  rfl

/-- At order $\alpha = 1$, `caputoOrderLeOne` reduces to the ordinary derivative. -/
@[simp] theorem caputoOrderLeOne_one (f : ℝ → ℝ) (t : ℝ) :
    caputoOrderLeOne 1 f t = deriv f t := by
  simpa [iteratedDeriv_one] using caputoDerivGeneral_self 1 f t

/-- When $\alpha \ne 1$, `caputoOrderLeOne` agrees with `MeasureTheory.caputoDeriv α 0`. -/
theorem caputoOrderLeOne_of_ne_one {α : ℝ} (hα : α ≠ 1) (f : ℝ → ℝ) (t : ℝ) :
    caputoOrderLeOne α f t = MeasureTheory.caputoDeriv α 0 f t :=
  caputoDerivGeneral_one_of_ne_one hα f t

/-- When $\alpha < 1$, `caputoOrderLeOne` agrees with `MeasureTheory.caputoDeriv α 0`. -/
theorem caputoOrderLeOne_of_lt_one {α : ℝ} (hα : α < 1) (f : ℝ → ℝ) (t : ℝ) :
    caputoOrderLeOne α f t = MeasureTheory.caputoDeriv α 0 f t :=
  caputoOrderLeOne_of_ne_one hα.ne f t

/-- Predicate asserting that $\phi : \mathbb{R} \to \mathbb{R}$ is a continuous solution of the
regularized Caputo fractional proportional-delay initial value problem
$D^\alpha y(t) = f(t, y(t), y(qt))$, $y(0) = y_0$ on $[0, T]$. -/
@[expose, nolint defsWithUnderscore]
def IsFracPropDelayIVPSolOn (α : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (q y₀ T : ℝ) (φ : ℝ → ℝ) : Prop :=
  φ 0 = y₀ ∧ ContinuousOn φ (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Ioo 0 T,
      FractionalDelayDifferential.HasCaputoDerivAt α 0 φ (f t (φ t) (φ (q * t))) t

/-- Unfolding equivalence for `IsFracPropDelayIVPSolOn`. -/
lemma isFracPropDelayIVPSolOn_iff {α : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {q y₀ T : ℝ} {φ : ℝ → ℝ} :
    IsFracPropDelayIVPSolOn α f q y₀ T φ ↔
      φ 0 = y₀ ∧ ContinuousOn φ (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Ioo 0 T,
          FractionalDelayDifferential.HasCaputoDerivAt α 0 φ (f t (φ t) (φ (q * t))) t :=
  Iff.rfl

/-- Bridge to the classical $C^1$ Caputo derivative: if $\phi \in C^1([0, T])$ solves the
regularized Caputo fractional proportional-delay IVP for $0 < \alpha \le 1$, then its classical
Caputo derivative `caputoOrderLeOne α φ t` equals $f(t, \phi(t), \phi(qt))$ on $(0, T)$. -/
theorem IsFracPropDelayIVPSolOn.caputoOrderLeOne_eq {α q y₀ T : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hφ_cd : ContDiffOn ℝ 1 φ (Set.Icc 0 T))
    (hsol : IsFracPropDelayIVPSolOn α f q y₀ T φ)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    caputoOrderLeOne α φ t = f t (φ t) (φ (q * t)) := by
  have h1 := FractionalDelayDifferential.hasCaputoDerivAt_of_contDiffOn hα0 hα1 hφ_cd ht
  have h2 := hsol.2.2 t ht
  have heq := h1.caputoDerivRL_eq.symm.trans h2.caputoDerivRL_eq
  by_cases hα : α = 1
  · subst hα
    simpa [caputoOrderLeOne_one] using heq
  · simpa [caputoOrderLeOne_of_ne_one hα, hα] using heq

/-- Predicate asserting that $\phi : \mathbb{R} \to \mathbb{R}$ is a continuous solution of the
fractional Volterra integral equation
$y(t) = y_0 + (I_{0^+}^\alpha (x \mapsto f(x, y(x), y(qx))))(t)$ on $[0, T]$. -/
@[expose, nolint defsWithUnderscore]
def IsFracPropDelayIntegralSolOn (α : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (q y₀ T : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T,
      φ t = y₀ + MeasureTheory.riemannLiouvilleIntegral α 0 (fun x ↦ f x (φ x) (φ (q * x))) t

/-- Unfolding equivalence for `IsFracPropDelayIntegralSolOn`. -/
lemma isFracPropDelayIntegralSolOn_iff {α : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {q y₀ T : ℝ} {φ : ℝ → ℝ} :
    IsFracPropDelayIntegralSolOn α f q y₀ T φ ↔
      ContinuousOn φ (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          φ t = y₀ +
            MeasureTheory.riemannLiouvilleIntegral α 0 (fun x ↦ f x (φ x) (φ (q * x))) t :=
  Iff.rfl

private lemma mul_mem_Icc_zero_self {T q t : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ht : t ∈ Set.Icc 0 T) : q * t ∈ Set.Icc 0 T :=
  ⟨mul_nonneg hq0 ht.1, (mul_le_of_le_one_left ht.1 hq1).trans ht.2⟩

private lemma continuousOn_fracPropDelay_rhs {a b T q y₀ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (propDelayRect a b y₀))
    (hφR : ∀ t ∈ Set.Icc 0 T, (t, φ t, φ (q * t)) ∈ propDelayRect a b y₀)
    (hφ : ContinuousOn φ (Set.Icc 0 T)) :
    ContinuousOn (fun x ↦ f x (φ x) (φ (q * x))) (Set.Icc 0 T) := by
  have hq_cont : ContinuousOn (fun x ↦ φ (q * x)) (Set.Icc 0 T) :=
    hφ.comp (continuous_const.mul continuous_id).continuousOn
      fun x hx ↦ mul_mem_Icc_zero_self hq0 hq1 hx
  exact hf.comp (continuousOn_id.prodMk (hφ.prodMk hq_cont)) hφR

/-- **Caputo–Volterra Equivalence for Fractional Proportional-Delay IVPs**: for
$0 < \alpha \le 1$, $0 < q < 1$, $0 \le T$, and $f$ continuous on `propDelayRect a b y₀` containing
$(t, \phi(t), \phi(qt))$ for all $t \in [0, T]$, $\phi$ solves the Caputo proportional-delay
initial value problem on $[0, T]$ if and only if $\phi$ solves the fractional Volterra integral
equation on $[0, T]$. -/
theorem isFracPropDelayIVPSolOn_iff_integral_Icc {a b T q y₀ α : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) (hT : 0 ≤ T)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (propDelayRect a b y₀))
    (hφR : ∀ t ∈ Set.Icc 0 T, (t, φ t, φ (q * t)) ∈ propDelayRect a b y₀) :
    IsFracPropDelayIVPSolOn α f q y₀ T φ ↔ IsFracPropDelayIntegralSolOn α f q y₀ T φ := by
  by_cases hφ : ContinuousOn φ (Set.Icc 0 T)
  · have hg_cont : ContinuousOn (fun x ↦ f x (φ x) (φ (q * x))) (Set.Icc 0 T) :=
      continuousOn_fracPropDelay_rhs hq0.le hq1.le hf hφR hφ
    have heq := FractionalDelayDifferential.hasCaputoDerivAt_iff_eq_add_riemannLiouvilleIntegral
      hα0 hα1 hT hφ hg_cont
    constructor
    · rintro ⟨hφ0, _, hode⟩
      exact ⟨hφ, fun t ht ↦ by simpa [hφ0] using heq.mp hode t ht⟩
    · rintro ⟨_, hint⟩
      have hφ0 : φ 0 = y₀ := by simpa using hint 0 ⟨le_rfl, hT⟩
      exact ⟨hφ0, hφ, heq.mpr fun t ht ↦ by simpa [hφ0] using hint t ht⟩
  · exact ⟨fun h ↦ (hφ h.2.1).elim, fun h ↦ (hφ h.1).elim⟩

/-- Caputo–Volterra equivalence on $[0, T]$ for globally continuous
$f : \mathbb{R}^3 \to \mathbb{R}$. -/
theorem isFracPropDelayIVPSolOn_iff_integral_Icc_of_continuous {T q y₀ α : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) (hT : 0 ≤ T)
    (hf : Continuous (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) :
    IsFracPropDelayIVPSolOn α f q y₀ T φ ↔ IsFracPropDelayIntegralSolOn α f q y₀ T φ := by
  by_cases hφ : ContinuousOn φ (Set.Icc 0 T)
  · have hq_cont : ContinuousOn (fun x ↦ φ (q * x)) (Set.Icc 0 T) :=
      hφ.comp (continuous_const.mul continuous_id).continuousOn
        fun x hx ↦ mul_mem_Icc_zero_self hq0.le hq1.le hx
    have hg_cont : ContinuousOn (fun x ↦ f x (φ x) (φ (q * x))) (Set.Icc 0 T) :=
      hf.comp_continuousOn (continuousOn_id.prodMk (hφ.prodMk hq_cont))
    have heq := FractionalDelayDifferential.hasCaputoDerivAt_iff_eq_add_riemannLiouvilleIntegral
      hα0 hα1 hT hφ hg_cont
    constructor
    · rintro ⟨hφ0, _, hode⟩
      exact ⟨hφ, fun t ht ↦ by simpa [hφ0] using heq.mp hode t ht⟩
    · rintro ⟨_, hint⟩
      have hφ0 : φ 0 = y₀ := by simpa using hint 0 ⟨le_rfl, hT⟩
      exact ⟨hφ0, hφ, heq.mpr fun t ht ↦ by simpa [hφ0] using hint t ht⟩
  · exact ⟨fun h ↦ (hφ h.2.1).elim, fun h ↦ (hφ h.1).elim⟩

/-! ### Section 7: Fractional Successive Approximations and Picard–Lindelöf Theorem -/

/-- Fractional successive approximation sequence $\phi_k$ defined by $\phi_0(t) = y_0$ and
$\phi_{k+1}(t) = y_0 + (I_{0^+}^\alpha (x \mapsto f(x, \phi_k(x), \phi_k(qx))))(t)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fracPropDelayApprox (α : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (q y₀ : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => y₀
  | k + 1, t =>
      y₀ + MeasureTheory.riemannLiouvilleIntegral α 0
        (fun x ↦ f x (fracPropDelayApprox α f q y₀ k x)
          (fracPropDelayApprox α f q y₀ k (q * x))) t

/-- Base step $\phi_0(t) = y_0$ of `fracPropDelayApprox`. -/
@[simp] theorem fracPropDelayApprox_zero (α : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (q y₀ t : ℝ) :
    fracPropDelayApprox α f q y₀ 0 t = y₀ :=
  rfl

/-- Recursive step
$\phi_{k+1}(t) = y_0 + (I_{0^+}^\alpha (x \mapsto f(x, \phi_k(x), \phi_k(qx))))(t)$
of `fracPropDelayApprox`. -/
theorem fracPropDelayApprox_succ (α : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (q y₀ : ℝ) (k : ℕ) (t : ℝ) :
    fracPropDelayApprox α f q y₀ (k + 1) t =
      y₀ + MeasureTheory.riemannLiouvilleIntegral α 0
        (fun x ↦ f x (fracPropDelayApprox α f q y₀ k x)
          (fracPropDelayApprox α f q y₀ k (q * x))) t :=
  rfl

/-- Every fractional successive approximation satisfies $\phi_k(0) = y_0$. -/
@[simp] theorem fracPropDelayApprox_at_zero (α : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (q y₀ : ℝ) (k : ℕ) :
    fracPropDelayApprox α f q y₀ k 0 = y₀ := by
  cases k with
  | zero => rfl
  | succ k => simp [fracPropDelayApprox_succ]

/-- Existence radius $\zeta = \min\{a, (\Gamma(\alpha + 1) b / M)^{1/\alpha}\}$ for the
fractional proportional-delay Picard–Lindelöf theorem. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fracPropDelayRadius (α a b M : ℝ) : ℝ :=
  min a ((Real.Gamma (α + 1) * b / M) ^ (1 / α))

/-- Definitional unfolding of `fracPropDelayRadius`. -/
lemma fracPropDelayRadius_def (α a b M : ℝ) :
    fracPropDelayRadius α a b M = min a ((Real.Gamma (α + 1) * b / M) ^ (1 / α)) :=
  rfl

private lemma fracPropDelayRadius_pos {α a b M : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) :
    0 < fracPropDelayRadius α a b M := by
  rw [fracPropDelayRadius_def]
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  exact lt_min ha (Real.rpow_pos_of_pos (by positivity) _)

private lemma mul_rpow_div_gamma_le_of_le_radius {α a b M t : ℝ}
    (hα : 0 < α) (hb : 0 < b) (hM : 0 < M) (ht0 : 0 ≤ t)
    (htζ : t ≤ fracPropDelayRadius α a b M) :
    M * t ^ α / Real.Gamma (α + 1) ≤ b := by
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have ht_rad : t ≤ (Real.Gamma (α + 1) * b / M) ^ (1 / α) :=
    htζ.trans (min_le_right _ _)
  have hrpow : t ^ α ≤ Real.Gamma (α + 1) * b / M := by
    calc t ^ α ≤ ((Real.Gamma (α + 1) * b / M) ^ (1 / α)) ^ α :=
          Real.rpow_le_rpow ht0 ht_rad hα.le
      _ = (Real.Gamma (α + 1) * b / M) ^ ((1 / α) * α) :=
          (Real.rpow_mul (by positivity) _ _).symm
      _ = Real.Gamma (α + 1) * b / M := by
          rw [one_div_mul_cancel hα.ne', Real.rpow_one]
  rw [div_le_iff₀ hG, mul_comm b]
  exact (le_div_iff₀' hM).mp hrpow

/-- Continuity, rectangle invariance, and Mittag-Leffler single-step bounds for the fractional
successive approximations $\phi_k$ on $[0, \zeta]$, where
$\zeta = \min\{a, (\Gamma(\alpha + 1) b / M)^{1/\alpha}\}$. -/
theorem fracPropDelayApprox_continuousOn_and_bounds {a b M q y₀ α : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hα : 0 < α) (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) (hq0 : 0 < q) (hq1 : q < 1)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (propDelayRect a b y₀))
    (hM_bound : ∀ p ∈ propDelayRect a b y₀, |f p.1 p.2.1 p.2.2| ≤ M) (k : ℕ) :
    let ζ := fracPropDelayRadius α a b M
    ContinuousOn (fracPropDelayApprox α f q y₀ k) (Set.Icc 0 ζ) ∧
      (∀ t ∈ Set.Icc 0 ζ,
        (t, fracPropDelayApprox α f q y₀ k t, fracPropDelayApprox α f q y₀ k (q * t)) ∈
          propDelayRect a b y₀) ∧
      (∀ t ∈ Set.Icc 0 ζ,
        |fracPropDelayApprox α f q y₀ k t - y₀| ≤ M * t ^ α / Real.Gamma (α + 1)) ∧
      (∀ t ∈ Set.Icc 0 ζ,
        |fracPropDelayApprox α f q y₀ k (q * t) - y₀| ≤ M * t ^ α / Real.Gamma (α + 1)) := by
  dsimp only
  set ζ := fracPropDelayRadius α a b M
  have hζ : 0 < ζ := fracPropDelayRadius_pos hα ha hb hM
  have hζ_a : ζ ≤ a := min_le_left _ _
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  induction k with
  | zero =>
    refine ⟨continuousOn_const, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [abs_of_nonneg ht.1]
        exact ht.2.trans hζ_a
      · simp [hb.le]
      · simp [hb.le]
    · simp only [fracPropDelayApprox_zero, sub_self, abs_zero]
      exact div_nonneg (mul_nonneg hM.le (Real.rpow_nonneg ht.1 _)) hG.le
    · simp only [fracPropDelayApprox_zero, sub_self, abs_zero]
      exact div_nonneg (mul_nonneg hM.le (Real.rpow_nonneg ht.1 _)) hG.le
  | succ k ih =>
    obtain ⟨hk_cont, hk_rect, _, _⟩ := ih
    let g : ℝ → ℝ := fun x ↦
      f x (fracPropDelayApprox α f q y₀ k x) (fracPropDelayApprox α f q y₀ k (q * x))
    have hg_cont : ContinuousOn g (Set.Icc 0 ζ) :=
      continuousOn_fracPropDelay_rhs hq0.le hq1.le hf hk_rect hk_cont
    have hint_cont : ContinuousOn (MeasureTheory.riemannLiouvilleIntegral α 0 g) (Set.Icc 0 ζ) :=
      MeasureTheory.continuousOn_riemannLiouvilleIntegral hα hζ.le hg_cont
    have h_bound1 : ∀ t ∈ Set.Icc 0 ζ,
        |fracPropDelayApprox α f q y₀ (k + 1) t - y₀| ≤ M * t ^ α / Real.Gamma (α + 1) := by
      intro t ht
      rw [fracPropDelayApprox_succ, add_sub_cancel_left]
      have hnorm := MeasureTheory.norm_riemannLiouvilleIntegral_le (f := g) (a := 0) (x := t)
        (M := M) hα ht.1 fun x hx ↦ ?_
      · simpa [Real.norm_eq_abs, sub_zero] using hnorm
      · have hxI : x ∈ Set.Icc 0 ζ := ⟨hx.1.le, hx.2.le.trans ht.2⟩
        simpa [Real.norm_eq_abs] using hM_bound _ (hk_rect x hxI)
    have h_bound2 : ∀ t ∈ Set.Icc 0 ζ,
        |fracPropDelayApprox α f q y₀ (k + 1) (q * t) - y₀| ≤
          M * t ^ α / Real.Gamma (α + 1) := by
      intro t ht
      have hqt : q * t ∈ Set.Icc 0 ζ := mul_mem_Icc_zero_self hq0.le hq1.le ht
      calc |fracPropDelayApprox α f q y₀ (k + 1) (q * t) - y₀|
          ≤ M * (q * t) ^ α / Real.Gamma (α + 1) := h_bound1 (q * t) hqt
        _ ≤ M * t ^ α / Real.Gamma (α + 1) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (mul_nonneg hq0.le ht.1)
                  (mul_le_of_le_one_left ht.1 hq1.le) hα.le) hM.le)
              hG.le
    refine ⟨continuousOn_const.add hint_cont, fun t ht ↦ ?_, h_bound1, h_bound2⟩
    have hMt_b : M * t ^ α / Real.Gamma (α + 1) ≤ b :=
      mul_rpow_div_gamma_le_of_le_radius hα hb hM ht.1 ht.2
    refine ⟨?_, (h_bound1 t ht).trans hMt_b, (h_bound2 t ht).trans hMt_b⟩
    rw [abs_of_nonneg ht.1]
    exact ht.2.trans hζ_a

private lemma summable_mittagLefflerOne_term {α : ℝ} (hα : 0 < α) (x : ℝ) :
    Summable fun n : ℕ ↦ x ^ n / Real.Gamma (α * (n : ℝ) + 1) :=
  (Real.hasSum_mittagLeffler hα 1 x).summable

private lemma abs_riemannLiouvilleIntegral_le_of_le_const_mul_rpow {α t C β : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (ht : 0 ≤ t)
    (hh_cont : ContinuousOn h (Set.Icc 0 t))
    (hh : ∀ x ∈ Set.Ioo 0 t, |h x| ≤ C * x ^ β) :
    |MeasureTheory.riemannLiouvilleIntegral α 0 h t| ≤
      C * Real.Gamma (β + 1) / Real.Gamma (β + α + 1) * t ^ (β + α) := by
  have h1 : |MeasureTheory.riemannLiouvilleIntegral α 0 h t| ≤
      MeasureTheory.riemannLiouvilleIntegral α 0 (fun x ↦ |h x|) t := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
      ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hxt : 0 < t - x := sub_pos.mpr hx.2
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    rw [smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (div_pos (Real.rpow_pos_of_pos hxt _) hG)]
  have h2 : MeasureTheory.riemannLiouvilleIntegral α 0 (fun x ↦ |h x|) t ≤
      MeasureTheory.riemannLiouvilleIntegral α 0 (fun x ↦ C * x ^ β) t := by
    have hrpow_cont : ContinuousOn (fun x : ℝ ↦ C * x ^ β) (Set.Icc 0 t) :=
      continuousOn_const.mul
        ((continuousOn_id (s := Set.Icc 0 t)).rpow_const fun _ _ ↦ Or.inr hβ)
    refine MeasureTheory.riemannLiouvilleIntegral_mono_on hα
      (hh_cont.norm.riemannLiouvilleIntegrable hα) (hrpow_cont.riemannLiouvilleIntegrable hα) hh
  have h3 : MeasureTheory.riemannLiouvilleIntegral α 0 (fun x ↦ C * x ^ β) t =
      C * Real.Gamma (β + 1) / Real.Gamma (β + α + 1) * t ^ (β + α) := by
    change MeasureTheory.riemannLiouvilleIntegral α 0 (C • fun x : ℝ ↦ x ^ β) t = _
    rw [MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      riemannLiouvilleIntegral_rpow_zero_of_nonneg hα hβ ht]
    ring
  exact h1.trans (h2.trans_eq h3)

/-- Fractional Gamma-factorial step bound for successive approximations under a two-variable
Lipschitz condition: for $n \ge 1$ and $t \in [0, \zeta]$,
$|\phi_n(t) - \phi_{n-1}(t)| \le M (L_1 + L_2)^{n-1} t^{\alpha n} / \Gamma(\alpha n + 1)$. -/
theorem fracPropDelayApprox_step_bound {a b M q y₀ L₁ L₂ α : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hα : 0 < α) (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) (hq0 : 0 < q) (hq1 : q < 1)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (propDelayRect a b y₀))
    (hM_bound : ∀ p ∈ propDelayRect a b y₀, |f p.1 p.2.1 p.2.2| ≤ M)
    (hLip : ∀ t u₁ v₁ u₂ v₂,
      (t, u₁, v₁) ∈ propDelayRect a b y₀ → (t, u₂, v₂) ∈ propDelayRect a b y₀ →
        |f t u₁ v₁ - f t u₂ v₂| ≤ L₁ * |u₁ - u₂| + L₂ * |v₁ - v₂|)
    {n : ℕ} (hn : 1 ≤ n) :
    let ζ := fracPropDelayRadius α a b M
    ∀ t ∈ Set.Icc 0 ζ,
      |fracPropDelayApprox α f q y₀ n t - fracPropDelayApprox α f q y₀ (n - 1) t| ≤
        M * (L₁ + L₂) ^ (n - 1) * t ^ (α * n) / Real.Gamma (α * n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  dsimp only
  set ζ := fracPropDelayRadius α a b M
  have h2 := fun k ↦ fracPropDelayApprox_continuousOn_and_bounds (f := f) (q := q) (y₀ := y₀)
    hα ha hb hM hq0 hq1 hf hM_bound k
  induction m with
  | zero =>
    intro t ht
    simpa using (h2 1).2.2.1 t ht
  | succ m ih =>
    intro t ht
    simp only [Nat.succ_sub_one] at ih ⊢
    rw [fracPropDelayApprox_succ, fracPropDelayApprox_succ, add_sub_add_left_eq_sub]
    let g₁ : ℝ → ℝ := fun x ↦
      f x (fracPropDelayApprox α f q y₀ (m + 1) x)
        (fracPropDelayApprox α f q y₀ (m + 1) (q * x))
    let g₀ : ℝ → ℝ := fun x ↦
      f x (fracPropDelayApprox α f q y₀ m x) (fracPropDelayApprox α f q y₀ m (q * x))
    have hg₁_cont : ContinuousOn g₁ (Set.Icc 0 t) :=
      (continuousOn_fracPropDelay_rhs hq0.le hq1.le hf (h2 (m + 1)).2.1
        (h2 (m + 1)).1).mono (Icc_subset_Icc_right ht.2)
    have hg₀_cont : ContinuousOn g₀ (Set.Icc 0 t) :=
      (continuousOn_fracPropDelay_rhs hq0.le hq1.le hf (h2 m).2.1
        (h2 m).1).mono (Icc_subset_Icc_right ht.2)
    rw [← MeasureTheory.riemannLiouvilleIntegral_sub
      (hg₁_cont.riemannLiouvilleIntegrable hα) (hg₀_cont.riemannLiouvilleIntegrable hα)]
    let β : ℝ := α * ((m + 1 : ℕ) : ℝ)
    let C : ℝ := M * (L₁ + L₂) ^ (m + 1) / Real.Gamma (β + 1)
    have hGβ : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hstep := abs_riemannLiouvilleIntegral_le_of_le_const_mul_rpow (h := g₁ - g₀)
      (C := C) (β := β) hα (by positivity) ht.1 (hg₁_cont.sub hg₀_cont) fun x hx ↦ ?_
    · refine hstep.trans_eq ?_
      dsimp only [C]
      have hα_eq : β + α = α * ((m + 1).succ : ℝ) := by
        change α * ((m + 1 : ℕ) : ℝ) + α = α * ((m + 1).succ : ℝ)
        push_cast; ring
      rw [hα_eq, div_mul_cancel₀ _ hGβ.ne']
      ring
    · have hxI : x ∈ Set.Icc 0 ζ := ⟨hx.1.le, hx.2.le.trans ht.2⟩
      have hqxI : q * x ∈ Set.Icc 0 ζ := mul_mem_Icc_zero_self hq0.le hq1.le hxI
      have hlip_x := hLip x _ _ _ _ ((h2 (m + 1)).2.1 x hxI) ((h2 m).2.1 x hxI)
      have ih_x := ih x hxI
      have ih_qx :
          |fracPropDelayApprox α f q y₀ (m + 1) (q * x) -
            fracPropDelayApprox α f q y₀ m (q * x)| ≤
              M * (L₁ + L₂) ^ m * x ^ β / Real.Gamma (β + 1) := by
        refine (ih (q * x) hqxI).trans ?_
        have hqx_pow : (q * x) ^ β ≤ x ^ β :=
          Real.rpow_le_rpow (mul_nonneg hq0.le hx.1.le)
            (mul_le_of_le_one_left hx.1.le hq1.le) (by positivity)
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hqx_pow (by positivity)) hGβ.le
      calc |g₁ x - g₀ x|
          ≤ L₁ * |fracPropDelayApprox α f q y₀ (m + 1) x - fracPropDelayApprox α f q y₀ m x| +
              L₂ * |fracPropDelayApprox α f q y₀ (m + 1) (q * x) -
                fracPropDelayApprox α f q y₀ m (q * x)| := hlip_x
        _ ≤ L₁ * (M * (L₁ + L₂) ^ m * x ^ β / Real.Gamma (β + 1)) +
              L₂ * (M * (L₁ + L₂) ^ m * x ^ β / Real.Gamma (β + 1)) := by gcongr
        _ = C * x ^ β := by
            dsimp only [C]
            rw [pow_succ]
            ring

/-- Uniform convergence of the fractional successive approximations $\phi_k$ on $[0, \zeta]$ via
the Weierstrass M-test and the Mittag-Leffler series. -/
theorem tendstoUniformlyOn_fracPropDelayApprox {a b M q y₀ L₁ L₂ α : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hα : 0 < α) (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) (hq0 : 0 < q) (hq1 : q < 1)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (propDelayRect a b y₀))
    (hM_bound : ∀ p ∈ propDelayRect a b y₀, |f p.1 p.2.1 p.2.2| ≤ M)
    (hLip : ∀ t u₁ v₁ u₂ v₂,
      (t, u₁, v₁) ∈ propDelayRect a b y₀ → (t, u₂, v₂) ∈ propDelayRect a b y₀ →
        |f t u₁ v₁ - f t u₂ v₂| ≤ L₁ * |u₁ - u₂| + L₂ * |v₁ - v₂|) :
    let ζ := fracPropDelayRadius α a b M
    ∃ φ : ℝ → ℝ, TendstoUniformlyOn (fracPropDelayApprox α f q y₀) φ atTop (Set.Icc 0 ζ) := by
  dsimp only
  set ζ := fracPropDelayRadius α a b M
  have hζ : 0 < ζ := fracPropDelayRadius_pos hα ha hb hM
  let L : ℝ := L₁ + L₂ + 1
  have hL : 0 < L := by positivity
  let u : ℕ → ℝ → ℝ := fun n t ↦
    fracPropDelayApprox α f q y₀ (n + 1) t - fracPropDelayApprox α f q y₀ n t
  let bound : ℕ → ℝ := fun n ↦
    (M / L) * ((L * ζ ^ α) ^ (n + 1) / Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + 1))
  have hbound_le : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 ζ, ‖u n t‖ ≤ bound n := by
    intro n t ht
    have hstep := fracPropDelayApprox_step_bound (f := f) (q := q) (y₀ := y₀)
      hα ha hb hM hq0 hq1 hL₁ hL₂ hf hM_bound hLip (Nat.succ_pos n) t ht
    simp only [Nat.succ_sub_one] at hstep
    rw [Real.norm_eq_abs]
    have hG : 0 < Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    have ht_nn : 0 ≤ t ^ (α * ((n + 1 : ℕ) : ℝ)) := Real.rpow_nonneg ht.1 _
    have hpow_t : t ^ (α * ((n + 1 : ℕ) : ℝ)) ≤ ζ ^ (α * ((n + 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow ht.1 ht.2 (by positivity)
    have hpow_L : (L₁ + L₂) ^ n ≤ L ^ n :=
      pow_le_pow_left₀ (by positivity) (by dsimp only [L]; linarith) n
    have hζ_rpow : ζ ^ (α * ((n + 1 : ℕ) : ℝ)) = (ζ ^ α) ^ (n + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hζ.le]
    calc |u n t|
        ≤ M * (L₁ + L₂) ^ n * t ^ (α * ((n + 1 : ℕ) : ℝ)) /
            Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + 1) := hstep
      _ ≤ M * L ^ n * ζ ^ (α * ((n + 1 : ℕ) : ℝ)) /
            Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + 1) := by gcongr
      _ = bound n := by
          dsimp only [bound]
          rw [hζ_rpow, mul_pow, pow_succ L n]
          field_simp [hL.ne']
  have hsum_bound : Summable bound :=
    ((summable_mittagLefflerOne_term hα (L * ζ ^ α)).comp_injective
      (add_left_injective 1)).mul_left (M / L)
  have hsum_u : ∀ t ∈ Set.Icc 0 ζ, Summable (fun n ↦ u n t) := fun t ht ↦
    Summable.of_norm_bounded hsum_bound fun n ↦ hbound_le n t ht
  refine ⟨fun t ↦ y₀ + ∑' n : ℕ, u n t, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htend : Tendsto (fun k : ℕ ↦ ∑' m : ℕ, bound (m + k)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k : ℕ ↦ (∑' n : ℕ, bound n) - ∑ n ∈ Finset.range k, bound n)
        atTop (𝓝 ((∑' n : ℕ, bound n) - ∑' n : ℕ, bound n)) :=
      tendsto_const_nhds.sub hsum_bound.hasSum.tendsto_sum_nat
    rw [sub_self] at hlim
    refine hlim.congr fun k ↦ ?_
    linarith [hsum_bound.sum_add_tsum_nat_add k]
  filter_upwards [(tendsto_order.mp htend).2 ε hε] with k hk t ht
  have htel : y₀ + ∑ n ∈ Finset.range k, u n t = fracPropDelayApprox α f q y₀ k t := by
    rw [Finset.sum_range_sub (fun n ↦ fracPropDelayApprox α f q y₀ n t) k, fracPropDelayApprox_zero]
    ring
  rw [← htel, Real.dist_eq, add_sub_add_left_eq_sub, ← (hsum_u t ht).sum_add_tsum_nat_add k,
    add_sub_cancel_left]
  calc |∑' m : ℕ, u (m + k) t|
      ≤ ∑' m : ℕ, bound (m + k) :=
        tsum_of_norm_bounded ((hsum_bound.comp_injective (add_left_injective k)).hasSum)
          fun m ↦ hbound_le (m + k) t ht
    _ < ε := hk

/-- Error bound between any continuous fractional Volterra solution $\psi$ staying in $R$ and
the $k$-th fractional successive approximation $\phi_k$ on $[0, \zeta]$. -/
theorem fracPropDelayApprox_sub_sol_bound {a b M q y₀ L₁ L₂ α : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) (hq0 : 0 < q) (hq1 : q < 1)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (propDelayRect a b y₀))
    (hM_bound : ∀ p ∈ propDelayRect a b y₀, |f p.1 p.2.1 p.2.2| ≤ M)
    (hLip : ∀ t u₁ v₁ u₂ v₂,
      (t, u₁, v₁) ∈ propDelayRect a b y₀ → (t, u₂, v₂) ∈ propDelayRect a b y₀ →
        |f t u₁ v₁ - f t u₂ v₂| ≤ L₁ * |u₁ - u₂| + L₂ * |v₁ - v₂|)
    (hψ : IsFracPropDelayIntegralSolOn α f q y₀ (fracPropDelayRadius α a b M) ψ)
    (hψR : ∀ t ∈ Set.Icc 0 (fracPropDelayRadius α a b M),
      (t, ψ t, ψ (q * t)) ∈ propDelayRect a b y₀) (k : ℕ) :
    let ζ := fracPropDelayRadius α a b M
    ∀ t ∈ Set.Icc 0 ζ,
      |ψ t - fracPropDelayApprox α f q y₀ k t| ≤
        b * (L₁ + L₂) ^ k * t ^ (α * k) / Real.Gamma (α * k + 1) := by
  dsimp only
  set ζ := fracPropDelayRadius α a b M
  have h2 := fun m ↦ fracPropDelayApprox_continuousOn_and_bounds (f := f) (q := q) (y₀ := y₀)
    hα ha hb hM hq0 hq1 hf hM_bound m
  induction k with
  | zero =>
    intro t ht
    simpa [fracPropDelayApprox_zero] using (hψR t ht).2.1
  | succ k ih =>
    intro t ht
    rw [hψ.2 t ht, fracPropDelayApprox_succ, add_sub_add_left_eq_sub]
    let gψ : ℝ → ℝ := fun x ↦ f x (ψ x) (ψ (q * x))
    let gk : ℝ → ℝ := fun x ↦
      f x (fracPropDelayApprox α f q y₀ k x) (fracPropDelayApprox α f q y₀ k (q * x))
    have hgψ_cont : ContinuousOn gψ (Set.Icc 0 t) :=
      (continuousOn_fracPropDelay_rhs hq0.le hq1.le hf hψR hψ.1).mono (Icc_subset_Icc_right ht.2)
    have hgk_cont : ContinuousOn gk (Set.Icc 0 t) :=
      (continuousOn_fracPropDelay_rhs hq0.le hq1.le hf (h2 k).2.1
        (h2 k).1).mono (Icc_subset_Icc_right ht.2)
    rw [← MeasureTheory.riemannLiouvilleIntegral_sub
      (hgψ_cont.riemannLiouvilleIntegrable hα) (hgk_cont.riemannLiouvilleIntegrable hα)]
    let β : ℝ := α * (k : ℝ)
    let C : ℝ := b * (L₁ + L₂) ^ (k + 1) / Real.Gamma (β + 1)
    have hGβ : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hstep := abs_riemannLiouvilleIntegral_le_of_le_const_mul_rpow (h := gψ - gk)
      (C := C) (β := β) hα (by positivity) ht.1 (hgψ_cont.sub hgk_cont) fun x hx ↦ ?_
    · refine hstep.trans_eq ?_
      dsimp only [C]
      have hα_eq : β + α = α * ((k + 1 : ℕ) : ℝ) := by
        change α * (k : ℝ) + α = α * ((k + 1 : ℕ) : ℝ)
        push_cast; ring
      rw [hα_eq, div_mul_cancel₀ _ hGβ.ne']
      ring
    · have hxI : x ∈ Set.Icc 0 ζ := ⟨hx.1.le, hx.2.le.trans ht.2⟩
      have hqxI : q * x ∈ Set.Icc 0 ζ := mul_mem_Icc_zero_self hq0.le hq1.le hxI
      have hlip_x := hLip x _ _ _ _ (hψR x hxI) ((h2 k).2.1 x hxI)
      have ih_x := ih x hxI
      have ih_qx :
          |ψ (q * x) - fracPropDelayApprox α f q y₀ k (q * x)| ≤
            b * (L₁ + L₂) ^ k * x ^ β / Real.Gamma (β + 1) := by
        refine (ih (q * x) hqxI).trans ?_
        have hqx_pow : (q * x) ^ β ≤ x ^ β :=
          Real.rpow_le_rpow (mul_nonneg hq0.le hx.1.le)
            (mul_le_of_le_one_left hx.1.le hq1.le) (by positivity)
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hqx_pow (by positivity)) hGβ.le
      calc |gψ x - gk x|
          ≤ L₁ * |ψ x - fracPropDelayApprox α f q y₀ k x| +
              L₂ * |ψ (q * x) - fracPropDelayApprox α f q y₀ k (q * x)| := hlip_x
        _ ≤ L₁ * (b * (L₁ + L₂) ^ k * x ^ β / Real.Gamma (β + 1)) +
              L₂ * (b * (L₁ + L₂) ^ k * x ^ β / Real.Gamma (β + 1)) := by gcongr
        _ = C * x ^ β := by
            dsimp only [C]
            rw [pow_succ]
            ring

/-- **Picard–Lindelöf Existence and Uniqueness Theorem for Fractional Proportional-Delay
Equations**: under continuity, boundedness by $M$, and Lipschitz continuity in the state and
delayed-state variables on $R = \{|t| \le a,\ |u - y_0| \le b,\ |v - y_0| \le b\}$, the fractional
successive approximations converge uniformly on $[0, \zeta]$
($\zeta = \min\{a, (\Gamma(\alpha + 1) b / M)^{1/\alpha}\}$) to a unique continuous solution $\phi$
of the fractional Volterra equation
$y(t) = y_0 + (I_{0^+}^\alpha (x \mapsto f(x, y(x), y(qx))))(t)$ on $[0, \zeta]$ whose graph
remains in $R$. -/
theorem existsUnique_fracPropDelayIntegralSolOn_of_lipschitz {a b M q y₀ L₁ L₂ α : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ}
    (hα : 0 < α) (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) (hq0 : 0 < q) (hq1 : q < 1)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (propDelayRect a b y₀))
    (hM_bound : ∀ p ∈ propDelayRect a b y₀, |f p.1 p.2.1 p.2.2| ≤ M)
    (hLip : ∀ t u₁ v₁ u₂ v₂,
      (t, u₁, v₁) ∈ propDelayRect a b y₀ → (t, u₂, v₂) ∈ propDelayRect a b y₀ →
        |f t u₁ v₁ - f t u₂ v₂| ≤ L₁ * |u₁ - u₂| + L₂ * |v₁ - v₂|) :
    let ζ := fracPropDelayRadius α a b M
    ∃ φ : ℝ → ℝ,
      TendstoUniformlyOn (fracPropDelayApprox α f q y₀) φ atTop (Set.Icc 0 ζ) ∧
      IsFracPropDelayIntegralSolOn α f q y₀ ζ φ ∧
      (∀ t ∈ Set.Icc 0 ζ, (t, φ t, φ (q * t)) ∈ propDelayRect a b y₀) ∧
      ∀ ψ : ℝ → ℝ,
        IsFracPropDelayIntegralSolOn α f q y₀ ζ ψ →
        (∀ t ∈ Set.Icc 0 ζ, (t, ψ t, ψ (q * t)) ∈ propDelayRect a b y₀) →
        Set.EqOn ψ φ (Set.Icc 0 ζ) := by
  dsimp only
  set ζ := fracPropDelayRadius α a b M
  have hζ : 0 < ζ := fracPropDelayRadius_pos hα ha hb hM
  obtain ⟨φ, h_unif⟩ := tendstoUniformlyOn_fracPropDelayApprox (f := f) (q := q) (y₀ := y₀)
    hα ha hb hM hq0 hq1 hL₁ hL₂ hf hM_bound hLip
  have h2 := fun k ↦ fracPropDelayApprox_continuousOn_and_bounds (f := f) (q := q) (y₀ := y₀)
    hα ha hb hM hq0 hq1 hf hM_bound k
  have hφ_cont : ContinuousOn φ (Set.Icc 0 ζ) :=
    h_unif.continuousOn (Eventually.of_forall fun k ↦ (h2 k).1).frequently
  have hφR : ∀ t ∈ Set.Icc 0 ζ, (t, φ t, φ (q * t)) ∈ propDelayRect a b y₀ := by
    intro t ht
    have hqt : q * t ∈ Set.Icc 0 ζ := mul_mem_Icc_zero_self hq0.le hq1.le ht
    have htend_triple : Tendsto
        (fun k ↦ (t, fracPropDelayApprox α f q y₀ k t, fracPropDelayApprox α f q y₀ k (q * t)))
        atTop (𝓝 (t, φ t, φ (q * t))) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact tendsto_const_nhds.prodMk ((h_unif.tendsto_at ht).prodMk (h_unif.tendsto_at hqt))
    exact (isClosed_propDelayRect a b y₀).mem_of_tendsto htend_triple
      (Eventually.of_forall fun k ↦ (h2 k).2.1 t ht)
  have hφ_int : IsFracPropDelayIntegralSolOn α f q y₀ ζ φ := by
    refine ⟨hφ_cont, fun t ht ↦ ?_⟩
    let g : ℝ → ℝ := fun x ↦ f x (φ x) (φ (q * x))
    let gk : ℕ → ℝ → ℝ := fun k x ↦
      f x (fracPropDelayApprox α f q y₀ k x) (fracPropDelayApprox α f q y₀ k (q * x))
    have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
      (continuousOn_fracPropDelay_rhs hq0.le hq1.le hf hφR hφ_cont).mono
        (Icc_subset_Icc_right ht.2)
    have hgk_cont : ∀ k, ContinuousOn (gk k) (Set.Icc 0 t) := fun k ↦
      (continuousOn_fracPropDelay_rhs hq0.le hq1.le hf (h2 k).2.1 (h2 k).1).mono
        (Icc_subset_Icc_right ht.2)
    have htend_lhs : Tendsto (fun k ↦ fracPropDelayApprox α f q y₀ (k + 1) t) atTop (𝓝 (φ t)) :=
      (h_unif.tendsto_at ht).comp (tendsto_add_atTop_nat 1)
    have htend_rhs : Tendsto (fun k ↦ y₀ + MeasureTheory.riemannLiouvilleIntegral α 0 (gk k) t)
        atTop (𝓝 (y₀ + MeasureTheory.riemannLiouvilleIntegral α 0 g t)) := by
      refine tendsto_const_nhds.add ?_
      rw [Metric.tendsto_nhds]
      intro ε hε
      have ht_rpow_nn : 0 ≤ t ^ α := Real.rpow_nonneg ht.1 _
      let K : ℝ := (L₁ + L₂) * t ^ α / Real.Gamma (α + 1) + 1
      have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hK : 0 < K := by positivity
      have hunif_m := Metric.tendstoUniformlyOn_iff.mp h_unif (ε / K) (div_pos hε hK)
      filter_upwards [hunif_m] with k hk
      rw [Real.dist_eq, ← MeasureTheory.riemannLiouvilleIntegral_sub
        ((hgk_cont k).riemannLiouvilleIntegrable hα) (hg_cont.riemannLiouvilleIntegrable hα)]
      have hnorm := MeasureTheory.norm_riemannLiouvilleIntegral_le (f := gk k - g)
        (a := 0) (x := t) (M := (L₁ + L₂) * (ε / K)) hα ht.1 fun x hx ↦ ?_
      · rw [Real.norm_eq_abs, sub_zero] at hnorm
        calc |MeasureTheory.riemannLiouvilleIntegral α 0 (gk k - g) t|
            ≤ ((L₁ + L₂) * (ε / K)) * t ^ α / Real.Gamma (α + 1) := hnorm
          _ = ((L₁ + L₂) * t ^ α / Real.Gamma (α + 1)) / K * ε := by ring
          _ < 1 * ε := by
              gcongr
              rw [div_lt_one hK]
              dsimp only [K]
              linarith
          _ = ε := one_mul ε
      · have hxI : x ∈ Set.Icc 0 ζ := ⟨hx.1.le, hx.2.le.trans ht.2⟩
        have hqxI : q * x ∈ Set.Icc 0 ζ := mul_mem_Icc_zero_self hq0.le hq1.le hxI
        rw [Real.norm_eq_abs]
        have hlip_x := hLip x _ _ _ _ ((h2 k).2.1 x hxI) (hφR x hxI)
        have hd1 : |fracPropDelayApprox α f q y₀ k x - φ x| ≤ ε / K := by
          rw [← Real.dist_eq, dist_comm]
          exact (hk x hxI).le
        have hd2 : |fracPropDelayApprox α f q y₀ k (q * x) - φ (q * x)| ≤ ε / K := by
          rw [← Real.dist_eq, dist_comm]
          exact (hk (q * x) hqxI).le
        calc |gk k x - g x|
            ≤ L₁ * |fracPropDelayApprox α f q y₀ k x - φ x| +
                L₂ * |fracPropDelayApprox α f q y₀ k (q * x) - φ (q * x)| := hlip_x
          _ ≤ L₁ * (ε / K) + L₂ * (ε / K) := by gcongr
          _ = (L₁ + L₂) * (ε / K) := by ring
    exact tendsto_nhds_unique htend_lhs htend_rhs
  refine ⟨φ, h_unif, hφ_int, hφR, fun ψ hψ hψR t ht ↦ ?_⟩
  let L : ℝ := L₁ + L₂ + 1
  have htend_φ : Tendsto (fun k ↦ fracPropDelayApprox α f q y₀ k t) atTop (𝓝 (φ t)) :=
    h_unif.tendsto_at ht
  have htend_bound :
      Tendsto (fun k : ℕ ↦ b * ((L * ζ ^ α) ^ k / Real.Gamma (α * (k : ℝ) + 1)))
        atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (summable_mittagLefflerOne_term hα (L * ζ ^ α)).tendsto_atTop_zero
  have htend_ψ : Tendsto (fun k ↦ fracPropDelayApprox α f q y₀ k t) atTop (𝓝 (ψ t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) htend_bound
    rw [Real.dist_eq, abs_sub_comm]
    have hb_k := fracPropDelayApprox_sub_sol_bound (f := f) (q := q) (y₀ := y₀)
      hα ha hb hM hq0 hq1 hL₁ hL₂ hf hM_bound hLip hψ hψR k t ht
    have hG : 0 < Real.Gamma (α * (k : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    have ht_nn : 0 ≤ t ^ (α * (k : ℝ)) := Real.rpow_nonneg ht.1 _
    have hpow_t : t ^ (α * (k : ℝ)) ≤ ζ ^ (α * (k : ℝ)) :=
      Real.rpow_le_rpow ht.1 ht.2 (by positivity)
    have hpow_L : (L₁ + L₂) ^ k ≤ L ^ k :=
      pow_le_pow_left₀ (by positivity) (by dsimp only [L]; linarith) k
    have hζ_rpow : ζ ^ (α * (k : ℝ)) = (ζ ^ α) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hζ.le]
    calc |ψ t - fracPropDelayApprox α f q y₀ k t|
        ≤ b * (L₁ + L₂) ^ k * t ^ (α * (k : ℝ)) / Real.Gamma (α * (k : ℝ) + 1) := hb_k
      _ ≤ b * L ^ k * ζ ^ (α * (k : ℝ)) / Real.Gamma (α * (k : ℝ) + 1) := by gcongr
      _ = b * ((L * ζ ^ α) ^ k / Real.Gamma (α * (k : ℝ) + 1)) := by
          rw [hζ_rpow, mul_pow]
          ring
  exact tendsto_nhds_unique htend_ψ htend_φ

/-- **Regularized Caputo Differential Equation Satisfaction**: for $0 < \alpha \le 1$,
$0 < q < 1$, and $f$ continuous on `propDelayRect a b y₀`, every continuous solution $\phi$ of the
fractional Volterra integral equation on $[0, T]$ whose graph remains in `propDelayRect a b y₀`
satisfies `FractionalDelayDifferential.HasCaputoDerivAt α 0 φ (f t (φ t) (φ (q * t))) t` for all
$t \in (0, T)$. -/
theorem isFracPropDelayIntegralSolOn_hasCaputoDerivAt {a b T q y₀ α : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (propDelayRect a b y₀))
    (hφR : ∀ t ∈ Set.Icc 0 T, (t, φ t, φ (q * t)) ∈ propDelayRect a b y₀)
    (hφ : IsFracPropDelayIntegralSolOn α f q y₀ T φ) :
    ∀ t ∈ Set.Ioo 0 T,
      FractionalDelayDifferential.HasCaputoDerivAt α 0 φ (f t (φ t) (φ (q * t))) t := by
  intro t ht
  exact ((isFracPropDelayIVPSolOn_iff_integral_Icc hα0 hα1 hq0 hq1 (ht.1.trans ht.2).le hf
    hφR).mpr hφ).2.2 t ht

/-- **Regularized Caputo Differential Equation Satisfaction** (Riemann–Liouville form): for
$0 < \alpha < 1$, $0 < q < 1$, and $f$ continuous on `propDelayRect a b y₀`, every continuous
solution $\phi$ of the fractional Volterra integral equation on $[0, T]$ whose graph remains in
`propDelayRect a b y₀` satisfies
$({}^R D_{0^+}^\alpha (\phi - y_0))(t) = f(t, \phi(t), \phi(qt))$ for all $t \in (0, T)$. -/
theorem isFracPropDelayIntegralSolOn_riemannLiouvilleDeriv {a b T q y₀ α : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (propDelayRect a b y₀))
    (hφR : ∀ t ∈ Set.Icc 0 T, (t, φ t, φ (q * t)) ∈ propDelayRect a b y₀)
    (hφ : IsFracPropDelayIntegralSolOn α f q y₀ T φ) :
    ∀ t ∈ Set.Ioo 0 T,
      MeasureTheory.riemannLiouvilleDeriv α 0 (fun s ↦ φ s - y₀) t = f t (φ t) (φ (q * t)) := by
  let g : ℝ → ℝ := fun x ↦ f x (φ x) (φ (q * x))
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    continuousOn_fracPropDelay_rhs hq0.le hq1.le hf hφR hφ.1
  intro t ht
  have hrl_eq : MeasureTheory.riemannLiouvilleDeriv α 0 (fun s ↦ φ s - y₀) t =
      MeasureTheory.riemannLiouvilleDeriv α 0 (MeasureTheory.riemannLiouvilleIntegral α 0 g) t := by
    rw [MeasureTheory.riemannLiouvilleDeriv_def, MeasureTheory.riemannLiouvilleDeriv_def]
    have hev : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ φ s - y₀) =ᶠ[𝓝 t]
        MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
          (MeasureTheory.riemannLiouvilleIntegral α 0 g) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans hy.2.le⟩
      rw [hφ.2 s hsT]
      ring
    exact hev.deriv_eq
  rw [hrl_eq, MeasureTheory.riemannLiouvilleDeriv_riemannLiouvilleIntegral hα0 hα1 hg_cont ht]

/-- **Picard–Lindelöf Existence and Uniqueness Theorem for Fractional Proportional-Delay IVPs**:
for $0 < \alpha \le 1$, under continuity, boundedness by $M$, and Lipschitz continuity in the state
and delayed-state variables on $R = \{|t| \le a,\ |u - y_0| \le b,\ |v - y_0| \le b\}$, the
fractional successive approximations converge uniformly on $[0, \zeta]$
($\zeta = \min\{a, (\Gamma(\alpha + 1) b / M)^{1/\alpha}\}$) to a unique continuous solution $\phi$
of the Caputo fractional proportional-delay initial value problem
$D^\alpha y(t) = f(t, y(t), y(qt))$, $y(0) = y_0$ (and of the equivalent fractional Volterra
integral equation) on $[0, \zeta]$ whose graph remains in $R$. -/
theorem existsUnique_fracPropDelayIVPSolOn_of_lipschitz {a b M q y₀ L₁ L₂ α : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ha : 0 < a) (hb : 0 < b) (hM : 0 < M)
    (hq0 : 0 < q) (hq1 : q < 1) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (propDelayRect a b y₀))
    (hM_bound : ∀ p ∈ propDelayRect a b y₀, |f p.1 p.2.1 p.2.2| ≤ M)
    (hLip : ∀ t u₁ v₁ u₂ v₂,
      (t, u₁, v₁) ∈ propDelayRect a b y₀ → (t, u₂, v₂) ∈ propDelayRect a b y₀ →
        |f t u₁ v₁ - f t u₂ v₂| ≤ L₁ * |u₁ - u₂| + L₂ * |v₁ - v₂|) :
    let ζ := fracPropDelayRadius α a b M
    ∃ φ : ℝ → ℝ,
      TendstoUniformlyOn (fracPropDelayApprox α f q y₀) φ atTop (Set.Icc 0 ζ) ∧
      IsFracPropDelayIVPSolOn α f q y₀ ζ φ ∧
      IsFracPropDelayIntegralSolOn α f q y₀ ζ φ ∧
      (∀ t ∈ Set.Icc 0 ζ, (t, φ t, φ (q * t)) ∈ propDelayRect a b y₀) ∧
      ∀ ψ : ℝ → ℝ,
        IsFracPropDelayIVPSolOn α f q y₀ ζ ψ →
        (∀ t ∈ Set.Icc 0 ζ, (t, ψ t, ψ (q * t)) ∈ propDelayRect a b y₀) →
        Set.EqOn ψ φ (Set.Icc 0 ζ) := by
  dsimp only
  set ζ := fracPropDelayRadius α a b M
  have hζ : 0 < ζ := fracPropDelayRadius_pos hα0 ha hb hM
  obtain ⟨φ, h_unif, hφ_int, hφR, huniq⟩ := existsUnique_fracPropDelayIntegralSolOn_of_lipschitz
    hα0 ha hb hM hq0 hq1 hL₁ hL₂ hf hM_bound hLip
  have hφ_ivp : IsFracPropDelayIVPSolOn α f q y₀ ζ φ :=
    (isFracPropDelayIVPSolOn_iff_integral_Icc hα0 hα1 hq0 hq1 hζ.le hf hφR).mpr hφ_int
  refine ⟨φ, h_unif, hφ_ivp, hφ_int, hφR, fun ψ hψ hψR ↦ ?_⟩
  exact huniq ψ
    ((isFracPropDelayIVPSolOn_iff_integral_Icc hα0 hα1 hq0 hq1 hζ.le hf hψR).mp hψ) hψR

/-- Non-vacuity witness for `existsUnique_fracPropDelayIVPSolOn_of_lipschitz`: the nonlinear
fractional proportional-delay equation $D^{1/2} y(t) = 1 - 2 (y(t/2))^2$, $y(0) = 0$ (whose
solution has $t^{1/2}$ regularity at $0$ and is not $C^1$) satisfies all rectangle continuity,
boundedness, and Lipschitz hypotheses on $R = \{|t| \le 1,\ |u| \le 1,\ |v| \le 1\}$ with
$\alpha = 1/2$, $q = 1/2$, $y_0 = 0$, $M = 3$, $L_1 = 0$, $L_2 = 4$, and
$\zeta = \min\{1, (\Gamma(3/2) / 3)^2\}$, and hence admits a unique Caputo IVP and Volterra
integral solution on $[0, \zeta]$ to which the successive approximations converge uniformly. -/
theorem fracPropDelay_satisfies_thm15_hypotheses :
    let f : ℝ → ℝ → ℝ → ℝ := fun _ _ v ↦ 1 - 2 * v ^ 2
    let ζ := fracPropDelayRadius (1 / 2) 1 1 3
    ∃ φ : ℝ → ℝ,
      TendstoUniformlyOn (fracPropDelayApprox (1 / 2) f (1 / 2) 0) φ atTop (Set.Icc 0 ζ) ∧
      IsFracPropDelayIVPSolOn (1 / 2) f (1 / 2) 0 ζ φ ∧
      IsFracPropDelayIntegralSolOn (1 / 2) f (1 / 2) 0 ζ φ ∧
      (∀ t ∈ Set.Icc 0 ζ, (t, φ t, φ ((1 / 2) * t)) ∈ propDelayRect 1 1 0) ∧
      ∀ ψ : ℝ → ℝ,
        IsFracPropDelayIVPSolOn (1 / 2) f (1 / 2) 0 ζ ψ →
        (∀ t ∈ Set.Icc 0 ζ, (t, ψ t, ψ ((1 / 2) * t)) ∈ propDelayRect 1 1 0) →
        Set.EqOn ψ φ (Set.Icc 0 ζ) := by
  refine existsUnique_fracPropDelayIVPSolOn_of_lipschitz (α := 1 / 2) (a := 1) (b := 1)
    (M := 3) (q := 1 / 2) (y₀ := 0) (L₁ := 0) (L₂ := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by norm_num)
    (continuous_const.sub
      (continuous_const.mul ((continuous_snd.comp continuous_snd).pow 2))).continuousOn
    (fun p hp ↦ ?_) (fun t u₁ v₁ u₂ v₂ hp₁ hp₂ ↦ ?_)
  · rw [mem_propDelayRect_iff, sub_zero, sub_zero] at hp
    have hv : p.2.2 ^ 2 ≤ 1 := by
      have h1 : |p.2.2| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hp.2.2 2
      simpa [sq_abs] using h1
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg p.2.2]
  · rw [mem_propDelayRect_iff, sub_zero, sub_zero] at hp₁ hp₂
    have hfactor : (1 - 2 * v₁ ^ 2) - (1 - 2 * v₂ ^ 2) = -2 * (v₁ + v₂) * (v₁ - v₂) := by ring
    have hsum_le : |v₁ + v₂| ≤ 2 := by
      calc |v₁ + v₂| ≤ |v₁| + |v₂| := abs_add_le v₁ v₂
        _ ≤ 1 + 1 := add_le_add hp₁.2.2 hp₂.2.2
        _ = 2 := by norm_num
    rw [hfactor, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), zero_mul,
      zero_add]
    calc 2 * |v₁ + v₂| * |v₁ - v₂|
        ≤ 2 * 2 * |v₁ - v₂| := by gcongr
      _ = 4 * |v₁ - v₂| := by ring

/-! ### Subsection 7.1: Fractional Pantograph Equation -/

/-- The $m$-th product coefficient $\prod_{j=0}^{m-1} (a + b q^{\alpha j})$ of the fractional
pantograph series. -/
@[nolint defsWithUnderscore]
noncomputable def fracPantographCoeff (α a b q : ℝ) (m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range m, (a + b * q ^ (α * (j : ℝ)))

/-- Base coefficient `fracPantographCoeff α a b q 0 = 1`. -/
@[simp] theorem fracPantographCoeff_zero (α a b q : ℝ) : fracPantographCoeff α a b q 0 = 1 := by
  simp [fracPantographCoeff]

/-- Inductive coefficient recurrence
`fracPantographCoeff α a b q (m + 1) = fracPantographCoeff α a b q m * (a + b * q ^ (α * m))`. -/
@[simp] theorem fracPantographCoeff_succ (α a b q : ℝ) (m : ℕ) :
    fracPantographCoeff α a b q (m + 1) =
      fracPantographCoeff α a b q m * (a + b * q ^ (α * (m : ℝ))) := by
  simp [fracPantographCoeff, Finset.prod_range_succ]

/-- The $k$-th partial sum
$\sum_{m=0}^{k} \frac{t^{\alpha m}}{\Gamma(\alpha m + 1)} \prod_{j=0}^{m-1} (a + b q^{\alpha j})$
of the fractional pantograph series. -/
@[nolint defsWithUnderscore]
noncomputable def fracPantographPartialSum (α a b q : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (k + 1),
    fracPantographCoeff α a b q m * t ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1)

/-- Base partial sum `fracPantographPartialSum α a b q 0 t = 1`. -/
@[simp] theorem fracPantographPartialSum_zero (α a b q t : ℝ) :
    fracPantographPartialSum α a b q 0 t = 1 := by simp [fracPantographPartialSum]

/-- Power-series solution
$\sum_{m=0}^{\infty} \frac{t^{\alpha m}}{\Gamma(\alpha m + 1)}
\prod_{j=0}^{m-1} (a + b q^{\alpha j})$
of the fractional pantograph equation $D^\alpha y(t) = a y(t) + b y(qt)$, $y(0) = 1$. -/
@[nolint defsWithUnderscore]
noncomputable def fracPantographSeries (α a b q t : ℝ) : ℝ :=
  ∑' m : ℕ, fracPantographCoeff α a b q m * t ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1)

private lemma fracPantographTerm_zero_at_zero {α : ℝ} (hα : 0 < α) (a b q : ℝ)
    (m : ℕ) (hm : m ≠ 0) :
    fracPantographCoeff α a b q m * (0 : ℝ) ^ (α * (m : ℝ)) /
      Real.Gamma (α * (m : ℝ) + 1) = 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  rw [Real.zero_rpow (mul_pos hα hm_pos).ne', mul_zero, zero_div]

/-- Evaluating the fractional pantograph series at $t = 0$ yields $1$ for $\alpha > 0$. -/
@[simp] theorem fracPantographSeries_zero {α : ℝ} (hα : 0 < α) (a b q : ℝ) :
    fracPantographSeries α a b q 0 = 1 := by
  unfold fracPantographSeries
  rw [tsum_eq_single 0 (fracPantographTerm_zero_at_zero hα a b q)]
  simp

private lemma abs_fracPantographCoeff_le {α a b q : ℝ}
    (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    |fracPantographCoeff α a b q m| ≤ (|a| + |b|) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [fracPantographCoeff_succ, abs_mul, pow_succ]
    refine mul_le_mul ih ?_ (abs_nonneg _) (pow_nonneg (by positivity) m)
    have hqpow : |q ^ (α * (m : ℝ))| ≤ 1 := by
      rw [abs_of_pos (Real.rpow_pos_of_pos hq0 _)]
      exact Real.rpow_le_one hq0.le hq1.le (by positivity)
    calc |a + b * q ^ (α * (m : ℝ))|
        ≤ |a| + |b * q ^ (α * (m : ℝ))| := abs_add_le _ _
      _ = |a| + |b| * |q ^ (α * (m : ℝ))| := by rw [abs_mul]
      _ ≤ |a| + |b| * 1 := by gcongr
      _ = |a| + |b| := by rw [mul_one (|b|)]

private lemma norm_fracPantographTerm_le {α a b q R t : ℝ}
    (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1) (ht0 : 0 ≤ t) (htR : t ≤ R) (m : ℕ) :
    ‖fracPantographCoeff α a b q m * t ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1)‖ ≤
      ((|a| + |b|) * R ^ α) ^ m / Real.Gamma (α * (m : ℝ) + 1) := by
  have hG : 0 < Real.Gamma (α * (m : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0 _), abs_of_pos hG]
  have hpow : t ^ (α * (m : ℝ)) ≤ (R ^ α) ^ m := by
    calc t ^ (α * (m : ℝ)) ≤ R ^ (α * (m : ℝ)) := Real.rpow_le_rpow ht0 htR (by positivity)
      _ = (R ^ α) ^ m := by rw [← Real.rpow_natCast, ← Real.rpow_mul (ht0.trans htR)]
  have h1 : |fracPantographCoeff α a b q m| * t ^ (α * (m : ℝ)) ≤
      (|a| + |b|) ^ m * (R ^ α) ^ m :=
    mul_le_mul (abs_fracPantographCoeff_le hα hq0 hq1 m) hpow
      (Real.rpow_nonneg ht0 _) (pow_nonneg (by positivity) m)
  rw [mul_pow]
  exact div_le_div_of_nonneg_right h1 hG.le

/-- For $\alpha > 0$ and $0 < q < 1$, the fractional pantograph series is absolutely convergent
for all $t \ge 0$. -/
theorem summable_norm_fracPantographTerm {α q t : ℝ}
    (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1) (a b : ℝ) (ht : 0 ≤ t) :
    Summable fun m : ℕ ↦
      ‖fracPantographCoeff α a b q m * t ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun m ↦ norm_fracPantographTerm_le hα hq0 hq1 ht le_rfl m)
    (summable_mittagLefflerOne_term hα ((|a| + |b|) * t ^ α))

/-- For $\alpha > 0$ and $0 < q < 1$, the fractional pantograph series converges for all
$t \ge 0$. -/
theorem summable_fracPantographSeries {α q t : ℝ}
    (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1) (a b : ℝ) (ht : 0 ≤ t) :
    Summable fun m : ℕ ↦
      fracPantographCoeff α a b q m * t ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1) :=
  (summable_norm_fracPantographTerm hα hq0 hq1 a b ht).of_norm

/-- For $\alpha > 0$ and $0 < q < 1$, the partial sums of the fractional pantograph series
converge uniformly on every compact interval $[0, T]$. -/
theorem tendstoUniformlyOn_fracPantographPartialSum {α q T : ℝ}
    (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1) (a b : ℝ) :
    TendstoUniformlyOn (fun k t ↦ fracPantographPartialSum α a b q k t)
      (fracPantographSeries α a b q) atTop (Set.Icc 0 T) := by
  have hunif := tendstoUniformlyOn_tsum_nat
    (summable_mittagLefflerOne_term hα ((|a| + |b|) * T ^ α))
    (fun m t (ht : t ∈ Set.Icc 0 T) ↦ norm_fracPantographTerm_le hα hq0 hq1 ht.1 ht.2 m)
  intro u hu
  exact (tendsto_add_atTop_nat 1).eventually (hunif u hu)

private noncomputable def fracPantographIntegrandTerm (α a b q : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  a * (fracPantographCoeff α a b q m * x ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1)) +
    b * (fracPantographCoeff α a b q m * (q * x) ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1))

private lemma integral_fracPantographTerm {α a b q t : ℝ}
    (hα : 0 < α) (hq0 : 0 < q) (ht : 0 ≤ t) (m : ℕ) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (fracPantographIntegrandTerm α a b q m) t =
      fracPantographCoeff α a b q (m + 1) * t ^ (α * ((m + 1 : ℕ) : ℝ)) /
        Real.Gamma (α * ((m + 1 : ℕ) : ℝ) + 1) := by
  let c : ℝ := fracPantographCoeff α a b q (m + 1) / Real.Gamma (α * (m : ℝ) + 1)
  have hcongr : MeasureTheory.riemannLiouvilleIntegral α 0
      (fracPantographIntegrandTerm α a b q m) t =
      MeasureTheory.riemannLiouvilleIntegral α 0 (c • fun x : ℝ ↦ x ^ (α * (m : ℝ))) t := by
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun x hx ↦ ?_
    dsimp only [fracPantographIntegrandTerm, Pi.smul_apply, smul_eq_mul, c]
    rw [Real.mul_rpow hq0.le hx.1.le, fracPantographCoeff_succ]; ring
  have hG : 0 < Real.Gamma (α * (m : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_rpow_zero_of_nonneg hα (by positivity) ht]
  dsimp only [c]
  have hα_eq : α * (m : ℝ) + α = α * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hα_eq]; field_simp [hG.ne']

private lemma continuousOn_sum_range {s : Set ℝ} (f : ℕ → ℝ → ℝ)
    (hf : ∀ m : ℕ, ContinuousOn (f m) s) (n : ℕ) :
    ContinuousOn (fun x ↦ ∑ m ∈ Finset.range n, f m x) s := by
  induction n with
  | zero => simp [continuousOn_const]
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hf n)

private lemma riemannLiouvilleIntegral_sum_range_continuous {α t : ℝ} (hα : 0 < α)
    (f : ℕ → ℝ → ℝ) (hf : ∀ m : ℕ, ContinuousOn (f m) (Set.Icc 0 t)) (n : ℕ) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (fun x ↦ ∑ m ∈ Finset.range n, f m x) t =
      ∑ m ∈ Finset.range n, MeasureTheory.riemannLiouvilleIntegral α 0 (f m) t := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact MeasureTheory.riemannLiouvilleIntegral_zero α 0 t
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    have hsum_cont := continuousOn_sum_range f hf n
    change MeasureTheory.riemannLiouvilleIntegral α 0
      ((fun x ↦ ∑ m ∈ Finset.range n, f m x) + f n) t = _
    rw [MeasureTheory.riemannLiouvilleIntegral_add
      (hsum_cont.riemannLiouvilleIntegrable hα) ((hf n).riemannLiouvilleIntegrable hα), ih]

/-- The partial sums `fracPantographPartialSum α a b q k` satisfy the exact fractional
successive-approximation recurrence on $t \ge 0$. -/
theorem fracPantographPartialSum_eq_approx {α a b q t : ℝ}
    (hα : 0 < α) (hq0 : 0 < q) (k : ℕ) (ht : 0 ≤ t) :
    fracPantographPartialSum α a b q (k + 1) t =
      1 + MeasureTheory.riemannLiouvilleIntegral α 0
        (fun x ↦ a * fracPantographPartialSum α a b q k x +
          b * fracPantographPartialSum α a b q k (q * x)) t := by
  have hsum :
      (fun x : ℝ ↦
        a * fracPantographPartialSum α a b q k x +
          b * fracPantographPartialSum α a b q k (q * x)) =
      fun x : ℝ ↦ ∑ m ∈ Finset.range (k + 1), fracPantographIntegrandTerm α a b q m x := by
    ext x
    simp only [fracPantographPartialSum, fracPantographIntegrandTerm, Finset.mul_sum,
      ← Finset.sum_add_distrib]
  have hcont : ∀ m : ℕ, ContinuousOn (fracPantographIntegrandTerm α a b q m) (Set.Icc 0 t) := by
    intro m
    have h1 : ContinuousOn (fun x : ℝ ↦ x ^ (α * (m : ℝ))) (Set.Icc 0 t) :=
      (continuousOn_id (s := Set.Icc 0 t)).rpow_const fun _ _ ↦ Or.inr (by positivity)
    have h2 : ContinuousOn (fun x : ℝ ↦ (q * x) ^ (α * (m : ℝ))) (Set.Icc 0 t) :=
      (continuousOn_const.mul (continuousOn_id (s := Set.Icc 0 t))).rpow_const
        fun _ _ ↦ Or.inr (by positivity)
    exact (continuousOn_const.mul ((continuousOn_const.mul h1).div_const _)).add
      (continuousOn_const.mul ((continuousOn_const.mul h2).div_const _))
  rw [hsum, riemannLiouvilleIntegral_sum_range_continuous hα _ hcont (k + 1)]
  simp_rw [integral_fracPantographTerm hα hq0 ht]
  unfold fracPantographPartialSum
  rw [Finset.sum_range_succ', fracPantographCoeff_zero]
  simp [add_comm]

/-- For $\alpha > 0$ and $0 < q < 1$, `fracPantographSeries α a b q` solves the fractional
pantograph Volterra integral equation
$y(t) = 1 + (I_{0^+}^\alpha (x \mapsto a y(x) + b y(qx)))(t)$ for all $t \ge 0$. -/
theorem fracPantographSeries_integral_eq {α q t : ℝ}
    (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1) (a b : ℝ) (ht : 0 ≤ t) :
    fracPantographSeries α a b q t =
      1 + MeasureTheory.riemannLiouvilleIntegral α 0
        (fun x ↦ a * fracPantographSeries α a b q x +
          b * fracPantographSeries α a b q (q * x)) t := by
  have hunif := tendstoUniformlyOn_fracPantographPartialSum (T := t) hα hq0 hq1 a b
  have hcont_k : ∀ k : ℕ, ContinuousOn (fracPantographPartialSum α a b q k) (Set.Icc 0 t) := fun k ↦
    continuousOn_sum_range _ (fun _ ↦ (continuousOn_const.mul
      ((continuousOn_id (s := Set.Icc 0 t)).rpow_const
        fun _ _ ↦ Or.inr (by positivity))).div_const _) (k + 1)
  have hcont_y : ContinuousOn (fracPantographSeries α a b q) (Set.Icc 0 t) :=
    hunif.continuousOn (Eventually.of_forall hcont_k).frequently
  let g : ℝ → ℝ :=
    fun x ↦ a * fracPantographSeries α a b q x + b * fracPantographSeries α a b q (q * x)
  let gk : ℕ → ℝ → ℝ :=
    fun k x ↦ a * fracPantographPartialSum α a b q k x +
      b * fracPantographPartialSum α a b q k (q * x)
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    (continuousOn_const.mul hcont_y).add
      (continuousOn_const.mul (hcont_y.comp (continuous_const.mul continuous_id).continuousOn
        fun x hx ↦ mul_mem_Icc_zero_self hq0.le hq1.le hx))
  have hgk_cont : ∀ k : ℕ, ContinuousOn (gk k) (Set.Icc 0 t) := fun k ↦
    (continuousOn_const.mul (hcont_k k)).add
      (continuousOn_const.mul ((hcont_k k).comp (continuous_const.mul continuous_id).continuousOn
        fun x hx ↦ mul_mem_Icc_zero_self hq0.le hq1.le hx))
  have htend_lhs : Tendsto (fun k ↦ fracPantographPartialSum α a b q (k + 1) t) atTop
      (𝓝 (fracPantographSeries α a b q t)) :=
    (hunif.tendsto_at ⟨ht, le_rfl⟩).comp (tendsto_add_atTop_nat 1)
  have htend_rhs : Tendsto (fun k ↦ 1 + MeasureTheory.riemannLiouvilleIntegral α 0 (gk k) t)
      atTop (𝓝 (1 + MeasureTheory.riemannLiouvilleIntegral α 0 g t)) := by
    refine tendsto_const_nhds.add ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    have ht_rpow_nn : 0 ≤ t ^ α := Real.rpow_nonneg ht _
    let K : ℝ := (|a| + |b|) * t ^ α / Real.Gamma (α + 1) + 1
    have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hK : 0 < K := by positivity
    have hunif_m := Metric.tendstoUniformlyOn_iff.mp hunif (ε / K) (div_pos hε hK)
    filter_upwards [hunif_m] with k hk
    rw [Real.dist_eq, ← MeasureTheory.riemannLiouvilleIntegral_sub
      ((hgk_cont k).riemannLiouvilleIntegrable hα) (hg_cont.riemannLiouvilleIntegrable hα)]
    have hnorm := MeasureTheory.norm_riemannLiouvilleIntegral_le (f := gk k - g)
      (a := 0) (x := t) (M := (|a| + |b|) * (ε / K)) hα ht fun x hx ↦ ?_
    · rw [Real.norm_eq_abs, sub_zero] at hnorm
      calc |MeasureTheory.riemannLiouvilleIntegral α 0 (gk k - g) t|
          ≤ ((|a| + |b|) * (ε / K)) * t ^ α / Real.Gamma (α + 1) := hnorm
        _ = ((|a| + |b|) * t ^ α / Real.Gamma (α + 1)) / K * ε := by ring
        _ < 1 * ε := by
            gcongr
            rw [div_lt_one hK]
            dsimp only [K]
            linarith
        _ = ε := one_mul ε
    · have hxI : x ∈ Set.Icc 0 t := ⟨hx.1.le, hx.2.le⟩
      have hqxI : q * x ∈ Set.Icc 0 t := mul_mem_Icc_zero_self hq0.le hq1.le hxI
      have hd1 : |fracPantographPartialSum α a b q k x - fracPantographSeries α a b q x| ≤
          ε / K := by
        rw [← Real.dist_eq, dist_comm]
        exact (hk x hxI).le
      have hd2 : |fracPantographPartialSum α a b q k (q * x) -
          fracPantographSeries α a b q (q * x)| ≤ ε / K := by
        rw [← Real.dist_eq, dist_comm]
        exact (hk (q * x) hqxI).le
      rw [Real.norm_eq_abs]
      dsimp only [Pi.sub_apply, gk, g]
      have hdiff : (a * fracPantographPartialSum α a b q k x +
          b * fracPantographPartialSum α a b q k (q * x)) -
        (a * fracPantographSeries α a b q x +
          b * fracPantographSeries α a b q (q * x)) =
        a * (fracPantographPartialSum α a b q k x - fracPantographSeries α a b q x) +
          b * (fracPantographPartialSum α a b q k (q * x) -
            fracPantographSeries α a b q (q * x)) := by ring
      rw [hdiff]
      calc |a * (fracPantographPartialSum α a b q k x - fracPantographSeries α a b q x) +
              b * (fracPantographPartialSum α a b q k (q * x) -
                fracPantographSeries α a b q (q * x))|
          ≤ |a * (fracPantographPartialSum α a b q k x - fracPantographSeries α a b q x)| +
              |b * (fracPantographPartialSum α a b q k (q * x) -
                fracPantographSeries α a b q (q * x))| := abs_add_le _ _
        _ = |a| * |fracPantographPartialSum α a b q k x - fracPantographSeries α a b q x| +
              |b| * |fracPantographPartialSum α a b q k (q * x) -
                fracPantographSeries α a b q (q * x)| := by rw [abs_mul, abs_mul]
        _ ≤ |a| * (ε / K) + |b| * (ε / K) := by gcongr
        _ = (|a| + |b|) * (ε / K) := by ring
  exact tendsto_nhds_unique htend_lhs
    (htend_rhs.congr fun k ↦ (fracPantographPartialSum_eq_approx hα hq0 k ht).symm)

/-- For $0 < \alpha \le 1$, $0 < q < 1$, and $t > 0$, `fracPantographSeries α a b q` satisfies the
regularized Caputo fractional pantograph equation
$D^\alpha y(t) = a y(t) + b y(qt)$. -/
theorem fracPantographSeries_hasCaputoDerivAt {α q t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) (a b : ℝ) (ht : 0 < t) :
    FractionalDelayDifferential.HasCaputoDerivAt α 0 (fracPantographSeries α a b q)
      (a * fracPantographSeries α a b q t + b * fracPantographSeries α a b q (q * t)) t := by
  have hunif := tendstoUniformlyOn_fracPantographPartialSum (T := t + 1) hα0 hq0 hq1 a b
  have hcont_y : ContinuousOn (fracPantographSeries α a b q) (Set.Icc 0 (t + 1)) :=
    hunif.continuousOn (Eventually.of_forall fun k ↦
      continuousOn_sum_range _ (fun _ ↦ (continuousOn_const.mul
        ((continuousOn_id (s := Set.Icc 0 (t + 1))).rpow_const
          fun _ _ ↦ Or.inr (by positivity))).div_const _) (k + 1)).frequently
  have hf_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ a * p.2.1 + b * p.2.2) :=
    (continuous_const.mul (continuous_fst.comp continuous_snd)).add
      (continuous_const.mul (continuous_snd.comp continuous_snd))
  have hint : IsFracPropDelayIntegralSolOn α (fun _ u v ↦ a * u + b * v) q 1 (t + 1)
      (fracPantographSeries α a b q) :=
    ⟨hcont_y, fun s hs ↦ fracPantographSeries_integral_eq hα0 hq0 hq1 a b hs.1⟩
  exact ((isFracPropDelayIVPSolOn_iff_integral_Icc_of_continuous hα0 hα1 hq0 hq1
    (by linarith) hf_cont).mpr hint).2.2 t ⟨ht, by linarith⟩

private lemma fracPantographCoeff_bounds_of_nonneg {α a b q : ℝ}
    (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    a ^ m ≤ fracPantographCoeff α a b q m ∧ fracPantographCoeff α a b q m ≤ (a + b) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [fracPantographCoeff_succ, pow_succ, pow_succ]
    have hq_nn : 0 ≤ q ^ (α * (m : ℝ)) := Real.rpow_nonneg hq0.le _
    have hq_le : q ^ (α * (m : ℝ)) ≤ 1 := Real.rpow_le_one hq0.le hq1.le (by positivity)
    refine ⟨mul_le_mul ih.1 (by linarith [mul_nonneg hb hq_nn]) ha ((pow_nonneg ha m).trans ih.1),
      mul_le_mul ih.2 (by nlinarith) (by positivity) (by positivity)⟩

/-- For $\alpha > 0$, $0 < q < 1$, $a, b \ge 0$, and $t \ge 0$, the fractional pantograph series
satisfies the Mittag-Leffler sandwich
$E_\alpha(a t^\alpha) \le y(t) \le E_\alpha((a + b) t^\alpha)$. -/
theorem mittagLefflerOne_le_fracPantographSeries_le {α q a b t : ℝ}
    (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    Real.mittagLefflerOne α (a * t ^ α) ≤ fracPantographSeries α a b q t ∧
      fracPantographSeries α a b q t ≤ Real.mittagLefflerOne α ((a + b) * t ^ α) := by
  rw [mittagLefflerOne_eq_tsum hα, mittagLefflerOne_eq_tsum hα]
  have hterm : ∀ m : ℕ,
      (a * t ^ α) ^ m / Real.Gamma (α * (m : ℝ) + 1) ≤
        fracPantographCoeff α a b q m * t ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1) ∧
      fracPantographCoeff α a b q m * t ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1) ≤
        ((a + b) * t ^ α) ^ m / Real.Gamma (α * (m : ℝ) + 1) := by
    intro m
    have hG : 0 < Real.Gamma (α * (m : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hrpow : (t ^ α) ^ m = t ^ (α * (m : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
    have hcb := fracPantographCoeff_bounds_of_nonneg hα hq0 hq1 ha hb m
    rw [mul_pow, hrpow, mul_pow, hrpow]
    exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcb.1 (Real.rpow_nonneg ht _))
      hG.le, div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcb.2 (Real.rpow_nonneg ht _))
      hG.le⟩
  exact ⟨Summable.tsum_le_tsum (fun m ↦ (hterm m).1)
      (summable_mittagLefflerOne_term hα (a * t ^ α))
      (summable_fracPantographSeries hα hq0 hq1 a b ht),
    Summable.tsum_le_tsum (fun m ↦ (hterm m).2)
      (summable_fracPantographSeries hα hq0 hq1 a b ht)
      (summable_mittagLefflerOne_term hα ((a + b) * t ^ α))⟩

/-! ### Subsection 7.2: Fractional Ambartsumian Equation -/

/-- The $m$-th product coefficient
$\prod_{j=0}^{m-1} \left(\frac{1}{q^{1 + \alpha j}} - 1\right)$
of the fractional Ambartsumian series. -/
@[nolint defsWithUnderscore]
noncomputable def fracAmbartsumianCoeff (α q : ℝ) (m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range m, (1 / q ^ (1 + α * (j : ℝ)) - 1)

/-- Base coefficient `fracAmbartsumianCoeff α q 0 = 1`. -/
@[simp] theorem fracAmbartsumianCoeff_zero (α q : ℝ) :
    fracAmbartsumianCoeff α q 0 = 1 := by
  simp [fracAmbartsumianCoeff]

/-- Inductive coefficient recurrence
`fracAmbartsumianCoeff α q (m + 1) = fracAmbartsumianCoeff α q m * (1 / q ^ (1 + α * m) - 1)`. -/
@[simp] theorem fracAmbartsumianCoeff_succ (α q : ℝ) (m : ℕ) :
    fracAmbartsumianCoeff α q (m + 1) =
      fracAmbartsumianCoeff α q m * (1 / q ^ (1 + α * (m : ℝ)) - 1) := by
  simp [fracAmbartsumianCoeff, Finset.prod_range_succ]

/-- Bridge identity identifying the fractional Ambartsumian coefficients with the fractional
pantograph coefficients at parameters $(a, b, \tilde{q}) = (-1, 1/q, 1/q)$ for $q > 0$. -/
theorem fracAmbartsumianCoeff_eq_fracPantographCoeff {q : ℝ} (hq : 0 < q) (α : ℝ) (m : ℕ) :
    fracAmbartsumianCoeff α q m = fracPantographCoeff α (-1) (1 / q) (1 / q) m := by
  unfold fracAmbartsumianCoeff fracPantographCoeff
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [one_div]
  rw [Real.inv_rpow hq.le, Real.rpow_add hq, Real.rpow_one]
  ring

/-- The $k$-th partial sum
$\sum_{m=0}^{k} \frac{t^{\alpha m}}{\Gamma(\alpha m + 1)}
\prod_{j=0}^{m-1} \left(\frac{1}{q^{1 + \alpha j}} - 1\right)$
of the fractional Ambartsumian series. -/
@[nolint defsWithUnderscore]
noncomputable def fracAmbartsumianPartialSum (α q : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (k + 1),
    fracAmbartsumianCoeff α q m * t ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1)

/-- Base partial sum `fracAmbartsumianPartialSum α q 0 t = 1`. -/
@[simp] theorem fracAmbartsumianPartialSum_zero (α q t : ℝ) :
    fracAmbartsumianPartialSum α q 0 t = 1 := by simp [fracAmbartsumianPartialSum]

/-- Power-series solution
$\sum_{m=0}^{\infty} \frac{t^{\alpha m}}{\Gamma(\alpha m + 1)}
\prod_{j=0}^{m-1} \left(\frac{1}{q^{1 + \alpha j}} - 1\right)$
of the fractional Ambartsumian equation $D^\alpha y(t) = -y(t) + \frac{1}{q} y(t/q)$,
$y(0) = 1$. -/
@[nolint defsWithUnderscore]
noncomputable def fracAmbartsumianSeries (α q t : ℝ) : ℝ :=
  ∑' m : ℕ, fracAmbartsumianCoeff α q m * t ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1)

private lemma fracAmbartsumianPartialSum_eq_pantograph {q : ℝ} (hq : 0 < q) (α : ℝ) (k : ℕ) (t : ℝ)
    :
    fracAmbartsumianPartialSum α q k t = fracPantographPartialSum α (-1) (1 / q) (1 / q) k t := by
  simp only [fracAmbartsumianPartialSum, fracPantographPartialSum,
    fracAmbartsumianCoeff_eq_fracPantographCoeff hq]

private lemma fracAmbartsumianSeries_eq_pantograph {q : ℝ} (hq : 0 < q) (α t : ℝ) :
    fracAmbartsumianSeries α q t = fracPantographSeries α (-1) (1 / q) (1 / q) t := by
  simp only [fracAmbartsumianSeries, fracPantographSeries,
    fracAmbartsumianCoeff_eq_fracPantographCoeff hq]

/-- Evaluating the fractional Ambartsumian series at $t = 0$ yields $1$ for $\alpha > 0$ and
$q > 0$. -/
@[simp] theorem fracAmbartsumianSeries_zero {α q : ℝ} (hα : 0 < α) (hq : 0 < q) :
    fracAmbartsumianSeries α q 0 = 1 := by
  rw [fracAmbartsumianSeries_eq_pantograph hq, fracPantographSeries_zero hα]

private lemma one_div_lt_one_of_one_lt {q : ℝ} (hq : 1 < q) : 1 / q < 1 :=
  (div_lt_one (zero_lt_one.trans hq)).mpr hq

/-- For $\alpha > 0$ and $q > 1$, the fractional Ambartsumian series is absolutely convergent for
all $t \ge 0$. -/
theorem summable_norm_fracAmbartsumianTerm {α q t : ℝ} (hα : 0 < α) (hq : 1 < q) (ht : 0 ≤ t) :
    Summable fun m : ℕ ↦
      ‖fracAmbartsumianCoeff α q m * t ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1)‖ := by
  refine (summable_norm_fracPantographTerm hα (one_div_pos.mpr (zero_lt_one.trans hq))
    (one_div_lt_one_of_one_lt hq) (-1) (1 / q) ht).congr fun m ↦ ?_
  rw [fracAmbartsumianCoeff_eq_fracPantographCoeff (zero_lt_one.trans hq)]

/-- For $\alpha > 0$ and $q > 1$, the fractional Ambartsumian series converges for all
$t \ge 0$. -/
theorem summable_fracAmbartsumianSeries {α q t : ℝ} (hα : 0 < α) (hq : 1 < q) (ht : 0 ≤ t) :
    Summable fun m : ℕ ↦
      fracAmbartsumianCoeff α q m * t ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1) :=
  (summable_norm_fracAmbartsumianTerm hα hq ht).of_norm

/-- For $\alpha > 0$ and $q > 1$, the partial sums of the fractional Ambartsumian series converge
uniformly on every compact interval $[0, T]$. -/
theorem tendstoUniformlyOn_fracAmbartsumianPartialSum {α q T : ℝ}
    (hα : 0 < α) (hq : 1 < q) :
    TendstoUniformlyOn (fun k t ↦ fracAmbartsumianPartialSum α q k t)
      (fracAmbartsumianSeries α q) atTop (Set.Icc 0 T) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hunif := tendstoUniformlyOn_fracPantographPartialSum (T := T) hα (one_div_pos.mpr hq_pos)
    (one_div_lt_one_of_one_lt hq) (-1) (1 / q)
  have h1 : (fun k t ↦ fracAmbartsumianPartialSum α q k t) =
      fun k t ↦ fracPantographPartialSum α (-1) (1 / q) (1 / q) k t :=
    funext fun k ↦ funext fun t ↦ fracAmbartsumianPartialSum_eq_pantograph hq_pos α k t
  have h2 : fracAmbartsumianSeries α q = fracPantographSeries α (-1) (1 / q) (1 / q) :=
    funext fun t ↦ fracAmbartsumianSeries_eq_pantograph hq_pos α t
  rwa [h1, h2]

/-- For $\alpha > 0$ and $q > 0$, the partial sums `fracAmbartsumianPartialSum α q k` satisfy
the exact fractional successive-approximation recurrence on $t \ge 0$. -/
theorem fracAmbartsumianPartialSum_eq_approx {α q t : ℝ}
    (hα : 0 < α) (hq : 0 < q) (k : ℕ) (ht : 0 ≤ t) :
    fracAmbartsumianPartialSum α q (k + 1) t =
      1 + MeasureTheory.riemannLiouvilleIntegral α 0
        (fun x ↦ (1 / q) * fracAmbartsumianPartialSum α q k (x / q) -
          fracAmbartsumianPartialSum α q k x) t := by
  simp_rw [fracAmbartsumianPartialSum_eq_pantograph hq]
  rw [fracPantographPartialSum_eq_approx hα (one_div_pos.mpr hq) k ht]
  congr 1
  refine MeasureTheory.riemannLiouvilleIntegral_congr fun x _ ↦ ?_
  simp only [one_div]; ring

/-- For $\alpha > 0$ and $q > 1$, `fracAmbartsumianSeries α q` solves the fractional Ambartsumian
Volterra integral equation
$y(t) = 1 + (I_{0^+}^\alpha (x \mapsto \frac{1}{q} y(x/q) - y(x)))(t)$ for all $t \ge 0$. -/
theorem fracAmbartsumianSeries_integral_eq {α q t : ℝ}
    (hα : 0 < α) (hq : 1 < q) (ht : 0 ≤ t) :
    fracAmbartsumianSeries α q t =
      1 + MeasureTheory.riemannLiouvilleIntegral α 0
        (fun x ↦ (1 / q) * fracAmbartsumianSeries α q (x / q) -
          fracAmbartsumianSeries α q x) t := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  simp_rw [fracAmbartsumianSeries_eq_pantograph hq_pos]
  rw [fracPantographSeries_integral_eq hα (one_div_pos.mpr hq_pos)
    (one_div_lt_one_of_one_lt hq) (-1) (1 / q) ht]
  congr 1
  refine MeasureTheory.riemannLiouvilleIntegral_congr fun x _ ↦ ?_
  simp only [one_div]; ring

/-- For $0 < \alpha \le 1$, $q > 1$, and $t > 0$, `fracAmbartsumianSeries α q` satisfies the
regularized Caputo fractional Ambartsumian equation
$D^\alpha y(t) = \frac{1}{q} y(t/q) - y(t)$. -/
theorem fracAmbartsumianSeries_hasCaputoDerivAt {α q t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hq : 1 < q) (ht : 0 < t) :
    FractionalDelayDifferential.HasCaputoDerivAt α 0 (fracAmbartsumianSeries α q)
      ((1 / q) * fracAmbartsumianSeries α q (t / q) - fracAmbartsumianSeries α q t) t := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hfun : fracAmbartsumianSeries α q = fracPantographSeries α (-1) (1 / q) (1 / q) :=
    funext fun s ↦ fracAmbartsumianSeries_eq_pantograph hq_pos α s
  have hcap := fracPantographSeries_hasCaputoDerivAt hα0 hα1 (one_div_pos.mpr hq_pos)
    (one_div_lt_one_of_one_lt hq) (-1) (1 / q) ht
  rw [hfun]
  have hrhs :
      (-1 : ℝ) * fracPantographSeries α (-1) (1 / q) (1 / q) t +
        (1 / q) * fracPantographSeries α (-1) (1 / q) (1 / q) ((1 / q) * t) =
      (1 / q) * fracPantographSeries α (-1) (1 / q) (1 / q) (t / q) -
        fracPantographSeries α (-1) (1 / q) (1 / q) t := by
    rw [one_div_mul_eq_div]; ring
  rwa [hrhs] at hcap

end Papers.arxiv_2303_09543
