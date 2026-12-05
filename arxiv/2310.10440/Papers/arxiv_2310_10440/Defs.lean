module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiyu Liu, Shasha Xu, "Monotonicity of
   positive solutions for an indefinite logarithmic Laplacian equation", arXiv:2310.10440,
   https://arxiv.org/abs/2310.10440. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.LogarithmicLaplacian.Defs
public import PaperLib.Analysis.PDE.LogarithmicLaplacian.Epigraph

import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Indefinite Logarithmic Laplacian Problem: Definitions and Reflection Calculus

This module defines the Dirichlet problem for the indefinite logarithmic Laplacian on a Lipschitz
coercive epigraph $\Omega \subset \mathbb{R}^n$ ($n \ge 1$), the structural hypotheses (i)–(iv) on
the indefinite weight $a(x_n)$ and nonlinearity $f(u)$, the reflected solution $u_\lambda$, the
antisymmetric difference $w_\lambda = u_\lambda - u$, and the nonlinear difference quotient
$M(\lambda, x)$.

It proves hyperplane reflection equivariance of $(-\Delta)^L$ and $L_\Delta$, sign and boundary
properties of $w_\lambda$ on $A_\lambda$ and $D_\lambda$, preservation of $L_0(\mathbb{R}^n)$,
$C^{1,1}_{\mathrm{loc}}(H_\lambda)$, and $C(\overline{H_\lambda})$ for $w_\lambda$,
nonnegativity and uniform boundedness of $M(\lambda, x)$, and the linear differential inequality
$L_\Delta w_\lambda(x) \ge a(x_n) M(\lambda, x) w_\lambda(x)$ on $H_\lambda$.

## Main declarations

- `Papers.arxiv_2310_10440.IsIndefLogLaplacianSol`: positive bounded solution predicate for the
  Dirichlet problem $L_\Delta u(x) = a(x_n) f(u(x))$ in $\Omega$, $u = 0$ in $\Omega^c$.
- `Papers.arxiv_2310_10440.HasMonotoneCoeff`, `Papers.arxiv_2310_10440.HasSublogBoundaryCoeff`,
  `Papers.arxiv_2310_10440.HasPosMonotoneNonlin`, `Papers.arxiv_2310_10440.HasCoerciveCoeff`:
  hypotheses (i)–(iv) on $a$ and $f$.
- `Papers.arxiv_2310_10440.reflectedFn`, `Papers.arxiv_2310_10440.reflectedDiff`,
  `Papers.arxiv_2310_10440.nonlinDiffQuot`: reflected solution $u_\lambda(x) = u(x^\lambda)$,
  antisymmetric difference $w_\lambda(x) = u_\lambda(x) - u(x)$, and nonlinear difference
  quotient $M(\lambda, x)$.
- `Papers.arxiv_2310_10440.logLaplacianPV_reflectedFn`,
  `Papers.arxiv_2310_10440.logLaplacian_reflectedFn`: reflection equivariance of $(-\Delta)^L$
  and $L_\Delta$.
- `Papers.arxiv_2310_10440.reflectedDiff_hyperplaneReflect`,
  `Papers.arxiv_2310_10440.reflectedDiff_pos_of_mem_reflectedGapSet`,
  `Papers.arxiv_2310_10440.reflectedDiff_eq_zero_of_mem_exteriorHalfSet`,
  `Papers.arxiv_2310_10440.inLogTailSpace_reflectedDiff`,
  `Papers.arxiv_2310_10440.isC11LocOn_reflectedDiff`,
  `Papers.arxiv_2310_10440.continuousOn_reflectedDiff_closure_epigraphSlice`: antisymmetry,
  sign, boundary, tail-integrability, and regularity properties of $w_\lambda$.
- `Papers.arxiv_2310_10440.nonlinDiffQuot_mul_reflectedDiff`,
  `Papers.arxiv_2310_10440.nonlinDiffQuot_nonneg`,
  `Papers.arxiv_2310_10440.exists_bound_nonlinDiffQuot`,
  `Papers.arxiv_2310_10440.exists_unbounded_nonlinDiffQuot_sqrt`,
  `Papers.arxiv_2310_10440.le_logLaplacian_reflectedDiff`: difference-quotient identity,
  nonnegativity, boundedness, $f(s) = \sqrt{s}$ counterexample, and the linear differential
  inequality for $w_\lambda$.

## Source correspondence

- Source preprint: `arXiv:2310.10440v1` (`ind-ellip-20230822.tex`):
  - Equation (1): `PaperLib.PDE.logLaplacianPV`, `PaperLib.PDE.logLaplacian`.
  - Equations (2)–(4): `Papers.arxiv_2310_10440.IsIndefLogLaplacianSol`.
  - Equation (7) and conditions (i)–(iv):
    `Papers.arxiv_2310_10440.HasMonotoneCoeff`,
    `Papers.arxiv_2310_10440.HasSublogBoundaryCoeff`,
    `Papers.arxiv_2310_10440.HasPosMonotoneNonlin`, `Papers.arxiv_2310_10440.HasCoerciveCoeff`.
  - Section 2 reflection definitions: `Papers.arxiv_2310_10440.reflectedFn`,
    `Papers.arxiv_2310_10440.reflectedDiff`.
  - Equation (8): `Papers.arxiv_2310_10440.logLaplacianPV_reflectedFn`,
    `Papers.arxiv_2310_10440.logLaplacian_reflectedFn`.
  - Equations (9)–(10):
    `Papers.arxiv_2310_10440.nonlinDiffQuot`,
    `Papers.arxiv_2310_10440.nonlinDiffQuot_mul_reflectedDiff`,
    `Papers.arxiv_2310_10440.nonlinDiffQuot_nonneg`,
    `Papers.arxiv_2310_10440.exists_bound_nonlinDiffQuot`,
    `Papers.arxiv_2310_10440.exists_unbounded_nonlinDiffQuot_sqrt`,
    `Papers.arxiv_2310_10440.le_logLaplacian_reflectedDiff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_10440

open Filter MeasureTheory Metric Set Topology PaperLib.PDE
open scoped ENNReal NNReal

local notation "ℝ^[" m "]" => EuclideanSpace ℝ (Fin m)

/-! ### Solution predicate and structural assumptions -/

section ProblemDefinitions

variable {n : ℕ}

/-- A function $u : \mathbb{R}^n \to \mathbb{R}$ ($n \ge 1$) is a positive bounded solution of the
indefinite logarithmic Laplacian Dirichlet problem on the epigraph $\Omega_\varphi$ if
$u \in L_0(\mathbb{R}^n) \cap C^{1,1}_{\mathrm{loc}}(\Omega_\varphi) \cap
C(\overline{\Omega_\varphi})$, $0 < u \le M$ on $\Omega_\varphi$,
$L_\Delta u(x) = a(x_n) f(u(x))$ for all $x \in \Omega_\varphi$, and $u(x) = 0$ outside
$\Omega_\varphi$. -/
def IsIndefLogLaplacianSol (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) (a f : ℝ → ℝ)
    (u : ℝ^[n] → ℝ) : Prop :=
  InLogTailSpace u ∧
    IsC11LocOn u (epigraphSet hn φ) ∧
    ContinuousOn u (closure (epigraphSet hn φ)) ∧
    (∀ x ∈ epigraphSet hn φ, 0 < u x) ∧
    (∃ M : ℝ, ∀ x ∈ epigraphSet hn φ, u x ≤ M) ∧
    (∀ x ∈ epigraphSet hn φ, logLaplacian u x = a (lastCoord hn x) * f (u x)) ∧
    (∀ x ∈ (epigraphSet hn φ)ᶜ, u x = 0)

/-- Definitional unfolding of `IsIndefLogLaplacianSol`. -/
theorem isIndefLogLaplacianSol_def (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) (a f : ℝ → ℝ)
    (u : ℝ^[n] → ℝ) :
    IsIndefLogLaplacianSol hn φ a f u ↔
      InLogTailSpace u ∧
        IsC11LocOn u (epigraphSet hn φ) ∧
        ContinuousOn u (closure (epigraphSet hn φ)) ∧
        (∀ x ∈ epigraphSet hn φ, 0 < u x) ∧
        (∃ M : ℝ, ∀ x ∈ epigraphSet hn φ, u x ≤ M) ∧
        (∀ x ∈ epigraphSet hn φ, logLaplacian u x = a (lastCoord hn x) * f (u x)) ∧
        (∀ x ∈ (epigraphSet hn φ)ᶜ, u x = 0) :=
  Iff.rfl

/-- Characterization of `IsIndefLogLaplacianSol`. -/
@[simp, grind =]
theorem isIndefLogLaplacianSol_iff (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) (a f : ℝ → ℝ)
    (u : ℝ^[n] → ℝ) :
    IsIndefLogLaplacianSol hn φ a f u ↔
      InLogTailSpace u ∧
        IsC11LocOn u (epigraphSet hn φ) ∧
        ContinuousOn u (closure (epigraphSet hn φ)) ∧
        (∀ x ∈ epigraphSet hn φ, 0 < u x) ∧
        (∃ M : ℝ, ∀ x ∈ epigraphSet hn φ, u x ≤ M) ∧
        (∀ x ∈ epigraphSet hn φ, logLaplacian u x = a (lastCoord hn x) * f (u x)) ∧
        (∀ x ∈ (epigraphSet hn φ)ᶜ, u x = 0) :=
  Iff.rfl

/-- A solution belongs to the logarithmic tail space $L_0(\mathbb{R}^n)$. -/
theorem IsIndefLogLaplacianSol.inLogTailSpace {hn : 1 ≤ n} {φ : ℝ^[n - 1] → ℝ} {a f : ℝ → ℝ}
    {u : ℝ^[n] → ℝ} (hu : IsIndefLogLaplacianSol hn φ a f u) :
    InLogTailSpace u :=
  hu.1

/-- A solution belongs to $C^{1,1}_{\mathrm{loc}}(\Omega_\varphi)$. -/
theorem IsIndefLogLaplacianSol.isC11LocOn {hn : 1 ≤ n} {φ : ℝ^[n - 1] → ℝ} {a f : ℝ → ℝ}
    {u : ℝ^[n] → ℝ} (hu : IsIndefLogLaplacianSol hn φ a f u) :
    IsC11LocOn u (epigraphSet hn φ) :=
  hu.2.1

/-- A solution is continuous on $\overline{\Omega_\varphi}$. -/
theorem IsIndefLogLaplacianSol.continuousOn_closure {hn : 1 ≤ n} {φ : ℝ^[n - 1] → ℝ}
    {a f : ℝ → ℝ} {u : ℝ^[n] → ℝ} (hu : IsIndefLogLaplacianSol hn φ a f u) :
    ContinuousOn u (closure (epigraphSet hn φ)) :=
  hu.2.2.1

/-- A solution is strictly positive at every point of $\Omega_\varphi$. -/
theorem IsIndefLogLaplacianSol.pos_of_mem {hn : 1 ≤ n} {φ : ℝ^[n - 1] → ℝ} {a f : ℝ → ℝ}
    {u : ℝ^[n] → ℝ} (hu : IsIndefLogLaplacianSol hn φ a f u) {x : ℝ^[n]}
    (hx : x ∈ epigraphSet hn φ) :
    0 < u x :=
  hu.2.2.2.1 x hx

/-- A solution is bounded from above on $\Omega_\varphi$. -/
theorem IsIndefLogLaplacianSol.exists_upperBound {hn : 1 ≤ n} {φ : ℝ^[n - 1] → ℝ} {a f : ℝ → ℝ}
    {u : ℝ^[n] → ℝ} (hu : IsIndefLogLaplacianSol hn φ a f u) :
    ∃ M : ℝ, ∀ x ∈ epigraphSet hn φ, u x ≤ M :=
  hu.2.2.2.2.1

/-- A solution satisfies $L_\Delta u(x) = a(x_n) f(u(x))$ at every $x \in \Omega_\varphi$. -/
theorem IsIndefLogLaplacianSol.eq_of_mem {hn : 1 ≤ n} {φ : ℝ^[n - 1] → ℝ} {a f : ℝ → ℝ}
    {u : ℝ^[n] → ℝ} (hu : IsIndefLogLaplacianSol hn φ a f u) {x : ℝ^[n]}
    (hx : x ∈ epigraphSet hn φ) :
    logLaplacian u x = a (lastCoord hn x) * f (u x) :=
  hu.2.2.2.2.2.1 x hx

/-- A solution vanishes identically outside $\Omega_\varphi$. -/
theorem IsIndefLogLaplacianSol.eq_zero_of_notMem {hn : 1 ≤ n} {φ : ℝ^[n - 1] → ℝ} {a f : ℝ → ℝ}
    {u : ℝ^[n] → ℝ} (hu : IsIndefLogLaplacianSol hn φ a f u) {x : ℝ^[n]}
    (hx : x ∉ epigraphSet hn φ) :
    u x = 0 :=
  hu.2.2.2.2.2.2 x hx

/-- A solution is nonnegative everywhere on $\mathbb{R}^n$. -/
theorem IsIndefLogLaplacianSol.u_nonneg {hn : 1 ≤ n} {φ : ℝ^[n - 1] → ℝ} {a f : ℝ → ℝ}
    {u : ℝ^[n] → ℝ} (hu : IsIndefLogLaplacianSol hn φ a f u) (x : ℝ^[n]) :
    0 ≤ u x := by
  by_cases hx : x ∈ epigraphSet hn φ
  · exact (hu.pos_of_mem hx).le
  · rw [hu.eq_zero_of_notMem hx]

/-- A solution admits a global nonnegative upper bound on all of $\mathbb{R}^n$. -/
theorem IsIndefLogLaplacianSol.u_le_bound {hn : 1 ≤ n} {φ : ℝ^[n - 1] → ℝ} {a f : ℝ → ℝ}
    {u : ℝ^[n] → ℝ} (hu : IsIndefLogLaplacianSol hn φ a f u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ^[n], u x ≤ M := by
  obtain ⟨M, hM⟩ := hu.exists_upperBound
  refine ⟨max M 0, le_max_right M 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ epigraphSet hn φ
  · exact le_trans (hM x hx) (le_max_left M 0)
  · rw [hu.eq_zero_of_notMem hx]
    exact le_max_right M 0

/-- Continuity and monotonicity of the weight $a$ on $(l, +\infty)$. -/
def HasMonotoneCoeff (l : ℝ) (a : ℝ → ℝ) : Prop :=
  ContinuousOn a (Set.Ioi l) ∧ MonotoneOn a (Set.Ioi l)

/-- Definitional unfolding of `HasMonotoneCoeff`. -/
theorem hasMonotoneCoeff_def (l : ℝ) (a : ℝ → ℝ) :
    HasMonotoneCoeff l a ↔ ContinuousOn a (Set.Ioi l) ∧ MonotoneOn a (Set.Ioi l) :=
  Iff.rfl

/-- Characterization of `HasMonotoneCoeff`. -/
@[simp, grind =]
theorem hasMonotoneCoeff_iff (l : ℝ) (a : ℝ → ℝ) :
    HasMonotoneCoeff l a ↔ ContinuousOn a (Set.Ioi l) ∧ MonotoneOn a (Set.Ioi l) :=
  Iff.rfl

/-- Continuity of $a$ on $(l, +\infty)$ under `HasMonotoneCoeff`. -/
theorem HasMonotoneCoeff.continuousOn {l : ℝ} {a : ℝ → ℝ} (ha : HasMonotoneCoeff l a) :
    ContinuousOn a (Set.Ioi l) :=
  ha.1

/-- Monotonicity of $a$ on $(l, +\infty)$ under `HasMonotoneCoeff`. -/
theorem HasMonotoneCoeff.monotoneOn {l : ℝ} {a : ℝ → ℝ} (ha : HasMonotoneCoeff l a) :
    MonotoneOn a (Set.Ioi l) :=
  ha.2

/-- Eventual positivity and sub-logarithmic boundary growth of $a(l + h)$ as $h \to 0^+$. -/
def HasSublogBoundaryCoeff (l : ℝ) (a : ℝ → ℝ) : Prop :=
  (∃ t ∈ Set.Ioi l, 0 < a t) ∧
    Filter.limsup (fun h : ℝ ↦ ((a (l + h) / (-Real.log h) : ℝ) : EReal)) (𝓝[>] 0) ≤ 0

/-- Definitional unfolding of `HasSublogBoundaryCoeff`. -/
theorem hasSublogBoundaryCoeff_def (l : ℝ) (a : ℝ → ℝ) :
    HasSublogBoundaryCoeff l a ↔
      (∃ t ∈ Set.Ioi l, 0 < a t) ∧
        Filter.limsup (fun h : ℝ ↦ ((a (l + h) / (-Real.log h) : ℝ) : EReal)) (𝓝[>] 0) ≤ 0 :=
  Iff.rfl

/-- Characterization of `HasSublogBoundaryCoeff`. -/
@[simp, grind =]
theorem hasSublogBoundaryCoeff_iff (l : ℝ) (a : ℝ → ℝ) :
    HasSublogBoundaryCoeff l a ↔
      (∃ t ∈ Set.Ioi l, 0 < a t) ∧
        Filter.limsup (fun h : ℝ ↦ ((a (l + h) / (-Real.log h) : ℝ) : EReal)) (𝓝[>] 0) ≤ 0 :=
  Iff.rfl

/-- Existence of a point $t > l$ where $a(t) > 0$. -/
theorem HasSublogBoundaryCoeff.exists_pos {l : ℝ} {a : ℝ → ℝ} (ha : HasSublogBoundaryCoeff l a) :
    ∃ t ∈ Set.Ioi l, 0 < a t :=
  ha.1

/-- For every $\varepsilon > 0$, $a(l + h) / (-\log h) < \varepsilon$ eventually as $h \to 0^+$. -/
theorem HasSublogBoundaryCoeff.eventually_div_lt {l : ℝ} {a : ℝ → ℝ}
    (ha : HasSublogBoundaryCoeff l a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), a (l + h) / (-Real.log h) < ε := by
  have hlt :
      Filter.limsup (fun h : ℝ ↦ ((a (l + h) / (-Real.log h) : ℝ) : EReal)) (𝓝[>] 0) <
        (ε : EReal) :=
    lt_of_le_of_lt ha.2 (EReal.coe_pos.mpr hε)
  refine (Filter.eventually_lt_of_limsup_lt hlt).mono fun h hh ↦ ?_
  exact EReal.coe_lt_coe_iff.mp hh

/-- Local Lipschitz continuity, monotonicity, and strict positivity of $f$ on $(0, +\infty)$. -/
def HasPosMonotoneNonlin (f : ℝ → ℝ) : Prop :=
  LocallyLipschitzOn (Set.Ioi (0 : ℝ)) f ∧
    MonotoneOn f (Set.Ioi (0 : ℝ)) ∧
    ∀ s ∈ Set.Ioi (0 : ℝ), 0 < f s

/-- Definitional unfolding of `HasPosMonotoneNonlin`. -/
theorem hasPosMonotoneNonlin_def (f : ℝ → ℝ) :
    HasPosMonotoneNonlin f ↔
      LocallyLipschitzOn (Set.Ioi (0 : ℝ)) f ∧
        MonotoneOn f (Set.Ioi (0 : ℝ)) ∧
        ∀ s ∈ Set.Ioi (0 : ℝ), 0 < f s :=
  Iff.rfl

/-- Characterization of `HasPosMonotoneNonlin`. -/
@[simp, grind =]
theorem hasPosMonotoneNonlin_iff (f : ℝ → ℝ) :
    HasPosMonotoneNonlin f ↔
      LocallyLipschitzOn (Set.Ioi (0 : ℝ)) f ∧
        MonotoneOn f (Set.Ioi (0 : ℝ)) ∧
        ∀ s ∈ Set.Ioi (0 : ℝ), 0 < f s :=
  Iff.rfl

/-- Local Lipschitz continuity of $f$ on $(0, +\infty)$. -/
theorem HasPosMonotoneNonlin.locallyLipschitzOn {f : ℝ → ℝ} (hf : HasPosMonotoneNonlin f) :
    LocallyLipschitzOn (Set.Ioi (0 : ℝ)) f :=
  hf.1

/-- Monotonicity of $f$ on $(0, +\infty)$. -/
theorem HasPosMonotoneNonlin.monotoneOn {f : ℝ → ℝ} (hf : HasPosMonotoneNonlin f) :
    MonotoneOn f (Set.Ioi (0 : ℝ)) :=
  hf.2.1

/-- Strict positivity of $f(s)$ for all $s > 0$. -/
theorem HasPosMonotoneNonlin.pos_of_pos {f : ℝ → ℝ} (hf : HasPosMonotoneNonlin f) {s : ℝ}
    (hs : 0 < s) :
    0 < f s :=
  hf.2.2 s hs

/-- Coercivity $a(t) \to +\infty$ as $t \to +\infty$. -/
def HasCoerciveCoeff (a : ℝ → ℝ) : Prop :=
  Filter.Tendsto a Filter.atTop Filter.atTop

/-- Definitional unfolding of `HasCoerciveCoeff`. -/
theorem hasCoerciveCoeff_def (a : ℝ → ℝ) :
    HasCoerciveCoeff a ↔ Filter.Tendsto a Filter.atTop Filter.atTop :=
  Iff.rfl

/-- Characterization of `HasCoerciveCoeff`. -/
@[simp, grind =]
theorem hasCoerciveCoeff_iff (a : ℝ → ℝ) :
    HasCoerciveCoeff a ↔ Filter.Tendsto a Filter.atTop Filter.atTop :=
  Iff.rfl

/-- Coercivity filter convergence $a(t) \to +\infty$ as $t \to +\infty$. -/
theorem HasCoerciveCoeff.tendsto {a : ℝ → ℝ} (ha : HasCoerciveCoeff a) :
    Filter.Tendsto a Filter.atTop Filter.atTop :=
  ha

end ProblemDefinitions

/-! ### Reflected functions, antisymmetric difference, and difference quotient -/

section ReflectionDefinitions

variable {n : ℕ}

/-- The reflected function $u_\lambda(x) = u(x^\lambda)$ across the hyperplane
$\{x \in \mathbb{R}^n \mid x_n = \lambda\}$. -/
def reflectedFn (hn : 1 ≤ n) (u : ℝ^[n] → ℝ) (lam : ℝ) (x : ℝ^[n]) : ℝ :=
  u (hyperplaneReflect hn lam x)

/-- Definitional unfolding of `reflectedFn`. -/
theorem reflectedFn_def (hn : 1 ≤ n) (u : ℝ^[n] → ℝ) (lam : ℝ) :
    reflectedFn hn u lam = fun x ↦ u (hyperplaneReflect hn lam x) := by
  rfl

/-- Pointwise evaluation of `reflectedFn`. -/
@[simp, grind =]
theorem reflectedFn_apply (hn : 1 ≤ n) (u : ℝ^[n] → ℝ) (lam : ℝ) (x : ℝ^[n]) :
    reflectedFn hn u lam x = u (hyperplaneReflect hn lam x) := by
  rfl

/-- The antisymmetric reflection difference $w_\lambda(x) = u_\lambda(x) - u(x)$. -/
def reflectedDiff (hn : 1 ≤ n) (u : ℝ^[n] → ℝ) (lam : ℝ) (x : ℝ^[n]) : ℝ :=
  reflectedFn hn u lam x - u x

/-- Definitional unfolding of `reflectedDiff`. -/
theorem reflectedDiff_def (hn : 1 ≤ n) (u : ℝ^[n] → ℝ) (lam : ℝ) :
    reflectedDiff hn u lam = fun x ↦ reflectedFn hn u lam x - u x := by
  rfl

/-- Pointwise evaluation of `reflectedDiff`. -/
@[simp, grind =]
theorem reflectedDiff_apply (hn : 1 ≤ n) (u : ℝ^[n] → ℝ) (lam : ℝ) (x : ℝ^[n]) :
    reflectedDiff hn u lam x = reflectedFn hn u lam x - u x := by
  rfl

/-- The nonlinear difference quotient
$M(\lambda, x) = \frac{f(u_\lambda(x)) - f(u(x))}{u_\lambda(x) - u(x)}$ when
$u_\lambda(x) \ne u(x)$, and $0$ otherwise. -/
def nonlinDiffQuot (hn : 1 ≤ n) (f : ℝ → ℝ) (u : ℝ^[n] → ℝ) (lam : ℝ) (x : ℝ^[n]) : ℝ :=
  if reflectedFn hn u lam x ≠ u x then
    (f (reflectedFn hn u lam x) - f (u x)) / (reflectedFn hn u lam x - u x)
  else
    0

/-- Definitional unfolding of `nonlinDiffQuot`. -/
theorem nonlinDiffQuot_def (hn : 1 ≤ n) (f : ℝ → ℝ) (u : ℝ^[n] → ℝ) (lam : ℝ) :
    nonlinDiffQuot hn f u lam = fun x ↦
      if reflectedFn hn u lam x ≠ u x then
        (f (reflectedFn hn u lam x) - f (u x)) / (reflectedFn hn u lam x - u x)
      else
        0 := by
  rfl

/-- Pointwise evaluation of `nonlinDiffQuot`. -/
@[simp, grind =]
theorem nonlinDiffQuot_apply (hn : 1 ≤ n) (f : ℝ → ℝ) (u : ℝ^[n] → ℝ) (lam : ℝ) (x : ℝ^[n]) :
    nonlinDiffQuot hn f u lam x =
      if reflectedFn hn u lam x ≠ u x then
        (f (reflectedFn hn u lam x) - f (u x)) / (reflectedFn hn u lam x - u x)
      else
        0 := by
  rfl

/-- Multiplication identity $M(\lambda, x) w_\lambda(x) = f(u_\lambda(x)) - f(u(x))$. -/
theorem nonlinDiffQuot_mul_reflectedDiff (hn : 1 ≤ n) (f : ℝ → ℝ) (u : ℝ^[n] → ℝ)
    (lam : ℝ) (x : ℝ^[n]) :
    nonlinDiffQuot hn f u lam x * reflectedDiff hn u lam x =
      f (reflectedFn hn u lam x) - f (u x) := by
  by_cases h : reflectedFn hn u lam x = u x
  · simp only [nonlinDiffQuot_apply, reflectedDiff_apply, h, ne_eq, not_true_eq_false, ↓reduceIte,
      sub_self, mul_zero]
  · have hsub : reflectedFn hn u lam x - u x ≠ 0 := sub_ne_zero.mpr h
    simp only [nonlinDiffQuot_apply, ne_eq, h, not_false_eq_true, ↓reduceIte, reflectedDiff_apply]
    exact div_mul_cancel₀ _ hsub

end ReflectionDefinitions

/-! ### Reflection equivariance and properties of $w_\lambda$ and $M(\lambda, x)$ -/

section ReflectionProperties

variable {n : ℕ}

/-- Reflection equivariance of the principal-value logarithmic Laplacian:
$(-\Delta)^L u_\lambda(x) = ((-\Delta)^L u)(x^\lambda)$. -/
theorem logLaplacianPV_reflectedFn (hn : 1 ≤ n) (u : ℝ^[n] → ℝ) (lam : ℝ) (x : ℝ^[n]) :
    logLaplacianPV (reflectedFn hn u lam) x =
      logLaplacianPV u (hyperplaneReflect hn lam x) :=
  logLaplacianPV_comp_affineIsometry u (hyperplaneReflect hn lam) x

/-- Reflection equivariance of the full logarithmic Laplacian:
$L_\Delta u_\lambda(x) = (L_\Delta u)(x^\lambda)$. -/
theorem logLaplacian_reflectedFn (hn : 1 ≤ n) (u : ℝ^[n] → ℝ) (lam : ℝ) (x : ℝ^[n]) :
    logLaplacian (reflectedFn hn u lam) x =
      logLaplacian u (hyperplaneReflect hn lam x) :=
  logLaplacian_comp_affineIsometry u (hyperplaneReflect hn lam) x

/-- Antisymmetry of $w_\lambda$ across the hyperplane $T_\lambda$:
$w_\lambda(x^\lambda) = -w_\lambda(x)$. -/
theorem reflectedDiff_hyperplaneReflect (hn : 1 ≤ n) (u : ℝ^[n] → ℝ) (lam : ℝ) (x : ℝ^[n]) :
    reflectedDiff hn u lam (hyperplaneReflect hn lam x) = -reflectedDiff hn u lam x := by
  simp only [reflectedDiff_apply, reflectedFn_apply, hyperplaneReflect_hyperplaneReflect]
  ring

/-- On the reflection gap set $A_\lambda = \widetilde{\Omega}_\lambda \setminus \Omega_\varphi$,
any positive solution satisfies $w_\lambda(x) > 0$. -/
theorem reflectedDiff_pos_of_mem_reflectedGapSet {hn : 1 ≤ n} {φ : ℝ^[n - 1] → ℝ} {a f : ℝ → ℝ}
    {u : ℝ^[n] → ℝ} (hu : IsIndefLogLaplacianSol hn φ a f u) {lam : ℝ} {x : ℝ^[n]}
    (hx : x ∈ reflectedGapSet hn φ lam) :
    0 < reflectedDiff hn u lam x := by
  rw [mem_reflectedGapSet_iff, mem_reflectedEpigraph_iff] at hx
  have hpos : 0 < u (hyperplaneReflect hn lam x) := hu.pos_of_mem hx.1
  have hzero : u x = 0 := hu.eq_zero_of_notMem hx.2
  simp [reflectedDiff_apply, reflectedFn_apply, hpos, hzero]

/-- On the exterior half-space set
$D_\lambda = \Sigma_\lambda \setminus \widetilde{\Omega}_\lambda$, any solution satisfies
$w_\lambda(x) = 0$. -/
theorem reflectedDiff_eq_zero_of_mem_exteriorHalfSet {hn : 1 ≤ n} {φ : ℝ^[n - 1] → ℝ}
    {a f : ℝ → ℝ} {u : ℝ^[n] → ℝ} (hu : IsIndefLogLaplacianSol hn φ a f u) {lam : ℝ}
    {x : ℝ^[n]} (hx : x ∈ exteriorHalfSet hn φ lam) :
    reflectedDiff hn u lam x = 0 := by
  rw [mem_exteriorHalfSet_iff, mem_reflectedEpigraph_iff] at hx
  have href_zero : u (hyperplaneReflect hn lam x) = 0 := hu.eq_zero_of_notMem hx.2
  have hx_notMem : x ∉ epigraphSet hn φ := by
    intro hx_mem
    have hslice : x ∈ epigraphSlice hn φ lam :=
      (mem_epigraphSlice_iff hn φ lam x).mpr
        ⟨(mem_epigraphSet_iff hn φ x).mp hx_mem, (mem_lowerHalfSpace_iff hn lam x).mp hx.1⟩
    exact hx.2 ((mem_reflectedEpigraph_iff hn φ lam x).mp
      (epigraphSlice_subset_reflectedEpigraph hn φ lam hslice))
  have hx_zero : u x = 0 := hu.eq_zero_of_notMem hx_notMem
  simp [reflectedDiff_apply, reflectedFn_apply, href_zero, hx_zero]

/-- If $u \in L_0(\mathbb{R}^n)$, then $w_\lambda \in L_0(\mathbb{R}^n)$. -/
theorem inLogTailSpace_reflectedDiff (hn : 1 ≤ n) {u : ℝ^[n] → ℝ}
    (hu : InLogTailSpace u) (lam : ℝ) :
    InLogTailSpace (reflectedDiff hn u lam) := by
  have href : InLogTailSpace (reflectedFn hn u lam) :=
    hu.comp_affineIsometry (hyperplaneReflect hn lam)
  rw [reflectedDiff_def]
  exact href.sub hu

/-- If $\varphi$ is a Lipschitz coercive epigraph function and
$u \in C^{1,1}_{\mathrm{loc}}(\Omega_\varphi)$, then
$w_\lambda \in C^{1,1}_{\mathrm{loc}}(H_\lambda)$. -/
theorem isC11LocOn_reflectedDiff {hn : 1 ≤ n} {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) {u : ℝ^[n] → ℝ}
    (hu : IsC11LocOn u (epigraphSet hn φ)) (lam : ℝ) :
    IsC11LocOn (reflectedDiff hn u lam) (epigraphSlice hn φ lam) := by
  have hopen_ep : IsOpen (epigraphSet hn φ) := hφ.isOpen_epigraphSet hn
  have hopen_sl : IsOpen (epigraphSlice hn φ lam) := isOpen_epigraphSlice hn hφ lam
  have href_pre :
      (hyperplaneReflect hn lam) ⁻¹' epigraphSet hn φ = reflectedEpigraph hn φ lam := by
    ext x
    simp [mem_reflectedEpigraph_iff]
  have href_c11 : IsC11LocOn (reflectedFn hn u lam) (epigraphSlice hn φ lam) := by
    have h1 : IsC11LocOn (u ∘ hyperplaneReflect hn lam)
        ((hyperplaneReflect hn lam) ⁻¹' epigraphSet hn φ) :=
      hu.comp_affineIsometry hopen_ep (hyperplaneReflect hn lam)
    rw [href_pre] at h1
    exact h1.mono (epigraphSlice_subset_reflectedEpigraph hn φ lam)
  have hu_c11 : IsC11LocOn u (epigraphSlice hn φ lam) :=
    hu.mono fun y hy ↦
      (mem_epigraphSet_iff hn φ y).mpr ((mem_epigraphSlice_iff hn φ lam y).mp hy).1
  rw [reflectedDiff_def]
  exact href_c11.sub hopen_sl hu_c11

/-- If $u \in C(\overline{\Omega_\varphi})$, then $w_\lambda \in C(\overline{H_\lambda})$. -/
theorem continuousOn_reflectedDiff_closure_epigraphSlice {hn : 1 ≤ n} {φ : ℝ^[n - 1] → ℝ}
    {u : ℝ^[n] → ℝ} (hu : ContinuousOn u (closure (epigraphSet hn φ))) (lam : ℝ) :
    ContinuousOn (reflectedDiff hn u lam) (closure (epigraphSlice hn φ lam)) := by
  have hsub_ep : closure (epigraphSlice hn φ lam) ⊆ closure (epigraphSet hn φ) :=
    closure_mono fun y hy ↦
      (mem_epigraphSet_iff hn φ y).mpr ((mem_epigraphSlice_iff hn φ lam y).mp hy).1
  have hsub_ref : closure (epigraphSlice hn φ lam) ⊆ closure (reflectedEpigraph hn φ lam) :=
    closure_mono (epigraphSlice_subset_reflectedEpigraph hn φ lam)
  have href_maps : MapsTo (hyperplaneReflect hn lam)
      (closure (epigraphSlice hn φ lam)) (closure (epigraphSet hn φ)) := by
    intro x hx
    have hx' : x ∈ hyperplaneReflect hn lam '' closure (epigraphSet hn φ) := by
      have hcl : closure (reflectedEpigraph hn φ lam) =
          hyperplaneReflect hn lam '' closure (epigraphSet hn φ) := by
        rw [reflectedEpigraph_def]
        exact ((hyperplaneReflect hn lam).toHomeomorph.image_closure (epigraphSet hn φ)).symm
      rw [← hcl]
      exact hsub_ref hx
    rcases hx' with ⟨y, hy, rfl⟩
    simpa [hyperplaneReflect_hyperplaneReflect] using hy
  have hcont_ref : ContinuousOn (reflectedFn hn u lam) (closure (epigraphSlice hn φ lam)) :=
    hu.comp (hyperplaneReflect hn lam).continuous.continuousOn href_maps
  have hcont_u : ContinuousOn u (closure (epigraphSlice hn φ lam)) :=
    hu.mono hsub_ep
  rw [reflectedDiff_def]
  exact hcont_ref.sub hcont_u

/-- Pointwise nonnegativity of $M(\lambda, x)$ whenever $f$ is nondecreasing on $(0, +\infty)$
and both $u(x) > 0$ and $u_\lambda(x) > 0$. -/
theorem nonlinDiffQuot_nonneg_of_pos {hn : 1 ≤ n} {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ioi (0 : ℝ)))
    {u : ℝ^[n] → ℝ} {lam : ℝ} {x : ℝ^[n]} (hu_pos : 0 < u x)
    (href_pos : 0 < reflectedFn hn u lam x) :
    0 ≤ nonlinDiffQuot hn f u lam x := by
  by_cases h : reflectedFn hn u lam x = u x
  · simp only [nonlinDiffQuot_apply, h, ne_eq, not_true_eq_false, ↓reduceIte, le_refl]
  · simp only [nonlinDiffQuot_apply, ne_eq, h, not_false_eq_true, ↓reduceIte]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hf href_pos hu_pos hlt.le))
        (sub_nonpos.mpr hlt.le)
    · exact div_nonneg (sub_nonneg.mpr (hf hu_pos href_pos hgt.le))
        (sub_nonneg.mpr hgt.le)

/-- Nonnegativity of $M(\lambda, x)$ for every $x \in H_\lambda$. -/
theorem nonlinDiffQuot_nonneg {hn : 1 ≤ n} {φ : ℝ^[n - 1] → ℝ} {a f : ℝ → ℝ}
    (hf : HasPosMonotoneNonlin f) {u : ℝ^[n] → ℝ} (hu : IsIndefLogLaplacianSol hn φ a f u)
    {lam : ℝ} {x : ℝ^[n]} (hx : x ∈ epigraphSlice hn φ lam) :
    0 ≤ nonlinDiffQuot hn f u lam x := by
  have hx_ep : x ∈ epigraphSet hn φ :=
    (mem_epigraphSet_iff hn φ x).mpr ((mem_epigraphSlice_iff hn φ lam x).mp hx).1
  have hu_pos : 0 < u x := hu.pos_of_mem hx_ep
  have href_mem : hyperplaneReflect hn lam x ∈ epigraphSet hn φ :=
    (mem_reflectedEpigraph_iff hn φ lam x).mp
      (epigraphSlice_subset_reflectedEpigraph hn φ lam hx)
  have href_pos : 0 < reflectedFn hn u lam x := hu.pos_of_mem href_mem
  exact nonlinDiffQuot_nonneg_of_pos hf.monotoneOn hu_pos href_pos

/-- Uniform boundedness and nonnegativity of $M(\lambda, x)$ across all $\lambda > l$ and
$x \in H_\lambda$ when $f$ is locally Lipschitz on $[0, +\infty)$. -/
theorem exists_bound_nonlinDiffQuot {hn : 1 ≤ n} {φ : ℝ^[n - 1] → ℝ} {a f : ℝ → ℝ}
    (hf : HasPosMonotoneNonlin f) (hf0 : LocallyLipschitzOn (Set.Ici (0 : ℝ)) f)
    {u : ℝ^[n] → ℝ} (hu : IsIndefLogLaplacianSol hn φ a f u) :
    ∃ C ≥ 0, ∀ lam > epigraphInf φ, ∀ x ∈ epigraphSlice hn φ lam,
      0 ≤ nonlinDiffQuot hn f u lam x ∧ nonlinDiffQuot hn f u lam x ≤ C := by
  obtain ⟨M, hM0, hM⟩ := hu.u_le_bound
  obtain ⟨K, hK⟩ :=
    (hf0.mono Set.Icc_subset_Ici_self).exists_lipschitzOnWith_of_compact isCompact_Icc
  refine ⟨(K : ℝ), K.coe_nonneg, fun lam _ x hx ↦ ?_⟩
  refine ⟨nonlinDiffQuot_nonneg hf hu hx, ?_⟩
  by_cases h : reflectedFn hn u lam x = u x
  · simp only [nonlinDiffQuot_apply, h, ne_eq, not_true_eq_false, ↓reduceIte, K.coe_nonneg]
  · have hx_ep : x ∈ epigraphSet hn φ :=
      (mem_epigraphSet_iff hn φ x).mpr ((mem_epigraphSlice_iff hn φ lam x).mp hx).1
    simp only [nonlinDiffQuot_apply, ne_eq, h, not_false_eq_true, ↓reduceIte]
    have hu_mem : u x ∈ Set.Icc 0 M := ⟨hu.u_nonneg x, hM x⟩
    have href_mem : reflectedFn hn u lam x ∈ Set.Icc 0 M := ⟨hu.u_nonneg _, hM _⟩
    have hdist : dist (f (reflectedFn hn u lam x)) (f (u x)) ≤
        (K : ℝ) * dist (reflectedFn hn u lam x) (u x) :=
      hK.dist_le_mul (reflectedFn hn u lam x) href_mem (u x) hu_mem
    rw [Real.dist_eq, Real.dist_eq] at hdist
    have hden_pos : 0 < |reflectedFn hn u lam x - u x| :=
      abs_pos.mpr (sub_ne_zero.mpr h)
    have href_ep : hyperplaneReflect hn lam x ∈ epigraphSet hn φ :=
      (mem_reflectedEpigraph_iff hn φ lam x).mp
        (epigraphSlice_subset_reflectedEpigraph hn φ lam hx)
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have hf_le : f (reflectedFn hn u lam x) ≤ f (u x) :=
        hf.monotoneOn (hu.pos_of_mem href_ep) (hu.pos_of_mem hx_ep) hlt.le
      have hquot_eq : (f (reflectedFn hn u lam x) - f (u x)) / (reflectedFn hn u lam x - u x) =
          |f (reflectedFn hn u lam x) - f (u x)| / |reflectedFn hn u lam x - u x| := by
        rw [abs_of_nonpos (sub_nonpos.mpr hf_le), abs_of_neg (sub_neg.mpr hlt), neg_div_neg_eq]
      rw [hquot_eq, div_le_iff₀ hden_pos]
      exact hdist
    · have hf_ge : f (u x) ≤ f (reflectedFn hn u lam x) :=
        hf.monotoneOn (hu.pos_of_mem hx_ep) (hu.pos_of_mem href_ep) hgt.le
      have hquot_eq : (f (reflectedFn hn u lam x) - f (u x)) / (reflectedFn hn u lam x - u x) =
          |f (reflectedFn hn u lam x) - f (u x)| / |reflectedFn hn u lam x - u x| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hf_ge), abs_of_pos (sub_pos.mpr hgt)]
      rw [hquot_eq, div_le_iff₀ hden_pos]
      exact hdist

/-- **Counterexample to unguarded boundedness of $M(\lambda, x)$ (`\label{pro:M}`)**: the function
$f(s) = \sqrt{s}$ satisfies `HasPosMonotoneNonlin f` (locally Lipschitz, positive, and increasing on
$(0, +\infty)$), yet on $\Omega = (0, +\infty) \subset \mathbb{R}^1$ with
$u(x) = \max(0, x) e^{-x}$, $M(\lambda, x)$ is unbounded as $\lambda \to 0^+$ and
$x = \lambda / 2 \to 0^+$. -/
theorem exists_unbounded_nonlinDiffQuot_sqrt :
    let φ : ℝ^[0] → ℝ := 0
    let u : ℝ^[1] → ℝ := fun x ↦ max 0 (lastCoord le_rfl x) * Real.exp (-lastCoord le_rfl x)
    HasPosMonotoneNonlin Real.sqrt ∧
      ¬ ∃ C ≥ 0, ∀ lam > epigraphInf (n := 1) φ, ∀ x ∈ epigraphSlice le_rfl φ lam,
        nonlinDiffQuot le_rfl Real.sqrt u lam x ≤ C := by
  dsimp only
  refine ⟨⟨?_, fun x hx y hy hxy ↦ Real.sqrt_le_sqrt hxy, fun s hs ↦ Real.sqrt_pos.mpr hs⟩, ?_⟩
  · intro x₀ hx₀
    have hx₀_pos : 0 < x₀ := hx₀
    let r : ℝ := x₀ / 2
    have hr_pos : 0 < r := half_pos hx₀_pos
    let K : NNReal := ⟨1 / (2 * Real.sqrt r), by positivity⟩
    refine ⟨K, Metric.ball x₀ r, nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hr_pos),
      fun a ha b hb ↦ ?_⟩
    have hr_def : r = x₀ / 2 := rfl
    have ha_gt : r < a := by
      have h := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using ha)
      linarith
    have hb_gt : r < b := by
      have h := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hb)
      linarith
    have hsum_ge : 2 * Real.sqrt r ≤ Real.sqrt a + Real.sqrt b := by
      have ha_le := Real.sqrt_le_sqrt ha_gt.le
      have hb_le := Real.sqrt_le_sqrt hb_gt.le
      linarith
    have hsum_pos : 0 < Real.sqrt a + Real.sqrt b := by
      have : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
      linarith
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    have hcoe : (K : ℝ≥0∞) = ENNReal.ofReal (K : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    rw [hcoe, ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff_id : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
      nlinarith [Real.sq_sqrt (le_trans hr_pos.le ha_gt.le),
        Real.sq_sqrt (le_trans hr_pos.le hb_gt.le)]
    have habs_id : |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) = |a - b| := by
      rw [← abs_of_pos hsum_pos, ← abs_mul, hdiff_id]
    have h1 : |Real.sqrt a - Real.sqrt b| ≤ |a - b| / (Real.sqrt a + Real.sqrt b) := by
      rw [le_div_iff₀ hsum_pos, habs_id]
    have h2 : |a - b| / (Real.sqrt a + Real.sqrt b) ≤ |a - b| / (2 * Real.sqrt r) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hsum_ge
    have hK_val : (K : ℝ) = 1 / (2 * Real.sqrt r) := rfl
    rw [hK_val]
    linarith [show |a - b| / (2 * Real.sqrt r) = 1 / (2 * Real.sqrt r) * |a - b| by ring]
  · rintro ⟨C, hC0, hC⟩
    have hinf_zero : epigraphInf (n := 1) (0 : ℝ^[0] → ℝ) = 0 := by
      rw [epigraphInf_def]
      simp
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * Real.sqrt 2 * (C + 1))
    let s : ℝ := 1 / ((k : ℝ) + 2) ^ 2
    have hs_pos : 0 < s := by positivity
    have hs_lt_one : s < 1 := by
      dsimp only [s]
      rw [div_lt_one (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    let lam : ℝ := s
    let x : ℝ^[1] := snocCoord le_rfl 0 (s / 2)
    have hx_sl : x ∈ epigraphSlice le_rfl (0 : ℝ^[0] → ℝ) lam := by
      rw [mem_epigraphSlice_iff]
      simp only [lastCoord_snocCoord, Pi.zero_apply, x, lam, s]
      refine ⟨by positivity, ?_⟩
      exact half_lt_self hs_pos
    have hux : (max 0 (lastCoord le_rfl x) * Real.exp (-lastCoord le_rfl x)) =
        (s / 2) * Real.exp (-(s / 2)) := by
      simp [x, max_eq_right (half_pos hs_pos).le]
    have href_x : hyperplaneReflect le_rfl lam x = snocCoord le_rfl 0 (3 * s / 2) := by
      apply (eq_iff_initCoords_and_lastCoord le_rfl).mpr
      refine ⟨?_, ?_⟩
      · simp [x]
      · simp only [hyperplaneReflect_lastCoord, x, lastCoord_snocCoord, lam]
        ring
    have huref : (max 0 (lastCoord le_rfl (hyperplaneReflect le_rfl lam x)) *
        Real.exp (-lastCoord le_rfl (hyperplaneReflect le_rfl lam x))) =
        (3 * s / 2) * Real.exp (-(3 * s / 2)) := by
      rw [href_x]
      simp [max_eq_right (by positivity : (0 : ℝ) ≤ 3 * s / 2)]
    have hux_pos : 0 < (s / 2) * Real.exp (-(s / 2)) := by positivity
    have huref_pos : 0 < (3 * s / 2) * Real.exp (-(3 * s / 2)) := by positivity
    have hne : (3 * s / 2) * Real.exp (-(3 * s / 2)) ≠ (s / 2) * Real.exp (-(s / 2)) := by
      have hs_le : s ≤ 1 / 4 := by
        dsimp only [s]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hexp_ge : Real.exp (-1) ≤ Real.exp (-(3 * s / 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hexp_le : Real.exp (-(s / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have he1 : (1 / 3 : ℝ) < Real.exp (-1) := by
        have h := Real.exp_one_lt_d9
        rw [Real.exp_neg, one_div]
        exact inv_strictAnti₀ (Real.exp_pos 1) (by norm_num at h ⊢; linarith)
      nlinarith
    have hbound := hC lam (by rw [hinf_zero]; exact hs_pos) x hx_sl
    simp only [nonlinDiffQuot_apply, reflectedFn_apply, hux, huref, ne_eq, hne, not_false_eq_true,
      ↓reduceIte] at hbound
    have hsq_id : (Real.sqrt ((3 * s / 2) * Real.exp (-(3 * s / 2))) -
        Real.sqrt ((s / 2) * Real.exp (-(s / 2)))) *
        (Real.sqrt ((3 * s / 2) * Real.exp (-(3 * s / 2))) +
        Real.sqrt ((s / 2) * Real.exp (-(s / 2)))) =
        (3 * s / 2) * Real.exp (-(3 * s / 2)) - (s / 2) * Real.exp (-(s / 2)) := by
      nlinarith [Real.sq_sqrt huref_pos.le, Real.sq_sqrt hux_pos.le]
    have hsum_pos : 0 < Real.sqrt ((3 * s / 2) * Real.exp (-(3 * s / 2))) +
        Real.sqrt ((s / 2) * Real.exp (-(s / 2))) := by positivity
    have hdiff_ne : Real.sqrt ((3 * s / 2) * Real.exp (-(3 * s / 2))) -
        Real.sqrt ((s / 2) * Real.exp (-(s / 2))) ≠ 0 := by
      intro hz
      apply hne
      apply sub_eq_zero.mp
      rw [← hsq_id, hz, zero_mul]
    have hquot_eq : (Real.sqrt ((3 * s / 2) * Real.exp (-(3 * s / 2))) -
        Real.sqrt ((s / 2) * Real.exp (-(s / 2)))) /
        ((3 * s / 2) * Real.exp (-(3 * s / 2)) - (s / 2) * Real.exp (-(s / 2))) =
        1 / (Real.sqrt ((3 * s / 2) * Real.exp (-(3 * s / 2))) +
          Real.sqrt ((s / 2) * Real.exp (-(s / 2)))) := by
      rw [← hsq_id, div_mul_cancel_left₀ hdiff_ne, one_div]
    rw [hquot_eq] at hbound
    have hterm1 : Real.sqrt ((3 * s / 2) * Real.exp (-(3 * s / 2))) ≤ Real.sqrt (2 * s) := by
      refine Real.sqrt_le_sqrt ?_
      have hexp1 : Real.exp (-(3 * s / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
    have hterm2 : Real.sqrt ((s / 2) * Real.exp (-(s / 2))) ≤ Real.sqrt (2 * s) := by
      refine Real.sqrt_le_sqrt ?_
      have hexp2 : Real.exp (-(s / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
    have hden_le : Real.sqrt ((3 * s / 2) * Real.exp (-(3 * s / 2))) +
        Real.sqrt ((s / 2) * Real.exp (-(s / 2))) ≤ 2 * Real.sqrt (2 * s) := by linarith
    have hsqrt_s : Real.sqrt (2 * s) = Real.sqrt 2 / ((k : ℝ) + 2) := by
      dsimp only [s]
      rw [mul_one_div, Real.sqrt_div (by norm_num), Real.sqrt_sq (by positivity)]
    have hlow : ((k : ℝ) + 2) / (2 * Real.sqrt 2) ≤
        1 / (Real.sqrt ((3 * s / 2) * Real.exp (-(3 * s / 2))) +
          Real.sqrt ((s / 2) * Real.exp (-(s / 2)))) := by
      calc ((k : ℝ) + 2) / (2 * Real.sqrt 2)
        _ = 1 / (2 * (Real.sqrt 2 / ((k : ℝ) + 2))) := by field_simp
        _ = 1 / (2 * Real.sqrt (2 * s)) := by rw [← hsqrt_s]
        _ ≤ 1 / (Real.sqrt ((3 * s / 2) * Real.exp (-(3 * s / 2))) +
              Real.sqrt ((s / 2) * Real.exp (-(s / 2)))) :=
          one_div_le_one_div_of_le hsum_pos hden_le
    have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hprod : ((k : ℝ) + 2) / (2 * Real.sqrt 2) ≤ C := hlow.trans hbound
    rw [div_le_iff₀ (by positivity)] at hprod
    nlinarith

/-- Differential inequality $a(x_n) M(\lambda, x) w_\lambda(x) \le L_\Delta w_\lambda(x)$ for
every $x \in H_\lambda$. -/
theorem le_logLaplacian_reflectedDiff {hn : 1 ≤ n} {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) {a f : ℝ → ℝ}
    (ha : HasMonotoneCoeff (epigraphInf φ) a) (hf : HasPosMonotoneNonlin f)
    {u : ℝ^[n] → ℝ} (hu : IsIndefLogLaplacianSol hn φ a f u)
    {lam : ℝ} {x : ℝ^[n]} (hx : x ∈ epigraphSlice hn φ lam) :
    a (lastCoord hn x) * nonlinDiffQuot hn f u lam x * reflectedDiff hn u lam x ≤
      logLaplacian (reflectedDiff hn u lam) x := by
  have hx' := (mem_epigraphSlice_iff hn φ lam x).mp hx
  have hx_ep : x ∈ epigraphSet hn φ := (mem_epigraphSet_iff hn φ x).mpr hx'.1
  have hopen_ep : IsOpen (epigraphSet hn φ) := hφ.isOpen_epigraphSet hn
  have hopen_sl : IsOpen (epigraphSlice hn φ lam) := isOpen_epigraphSlice hn hφ lam
  have href_pre :
      (hyperplaneReflect hn lam) ⁻¹' epigraphSet hn φ = reflectedEpigraph hn φ lam := by
    ext y
    simp [mem_reflectedEpigraph_iff]
  have href_c11 : IsC11LocOn (reflectedFn hn u lam) (epigraphSlice hn φ lam) := by
    have h1 : IsC11LocOn (u ∘ hyperplaneReflect hn lam)
        ((hyperplaneReflect hn lam) ⁻¹' epigraphSet hn φ) :=
      hu.isC11LocOn.comp_affineIsometry hopen_ep (hyperplaneReflect hn lam)
    rw [href_pre] at h1
    exact h1.mono (epigraphSlice_subset_reflectedEpigraph hn φ lam)
  have hu_c11 : IsC11LocOn u (epigraphSlice hn φ lam) :=
    hu.isC11LocOn.mono fun y hy ↦
      (mem_epigraphSet_iff hn φ y).mpr ((mem_epigraphSlice_iff hn φ lam y).mp hy).1
  have href_tail : InLogTailSpace (reflectedFn hn u lam) :=
    hu.inLogTailSpace.comp_affineIsometry (hyperplaneReflect hn lam)
  have hsub_op : logLaplacian (reflectedDiff hn u lam) x =
      logLaplacian (reflectedFn hn u lam) x - logLaplacian u x := by
    rw [reflectedDiff_def]
    exact logLaplacian_sub hn hopen_sl href_tail hu.inLogTailSpace href_c11 hu_c11 hx
  have href_mem : hyperplaneReflect hn lam x ∈ epigraphSet hn φ :=
    (mem_reflectedEpigraph_iff hn φ lam x).mp
      (epigraphSlice_subset_reflectedEpigraph hn φ lam hx)
  have heq_ref : logLaplacian (reflectedFn hn u lam) x =
      a (2 * lam - lastCoord hn x) * f (reflectedFn hn u lam x) := by
    rw [logLaplacian_reflectedFn, hu.eq_of_mem href_mem, hyperplaneReflect_lastCoord,
      reflectedFn_apply]
  have heq_u : logLaplacian u x = a (lastCoord hn x) * f (u x) :=
    hu.eq_of_mem hx_ep
  have hdecomp : logLaplacian (reflectedDiff hn u lam) x =
      (a (2 * lam - lastCoord hn x) - a (lastCoord hn x)) * f (reflectedFn hn u lam x) +
        a (lastCoord hn x) * nonlinDiffQuot hn f u lam x * reflectedDiff hn u lam x := by
    rw [hsub_op, heq_ref, heq_u, mul_assoc, nonlinDiffQuot_mul_reflectedDiff]
    ring
  have hxn_mem : lastCoord hn x ∈ Set.Ioi (epigraphInf φ) :=
    epigraphInf_lt_lastCoord_of_mem hn hφ hx_ep
  have hxn_le : lastCoord hn x ≤ 2 * lam - lastCoord hn x := by
    have hlt : lastCoord hn x < lam := hx'.2
    linarith
  have href_xn_mem : 2 * lam - lastCoord hn x ∈ Set.Ioi (epigraphInf φ) :=
    lt_of_lt_of_le hxn_mem hxn_le
  have ha_diff : 0 ≤ a (2 * lam - lastCoord hn x) - a (lastCoord hn x) :=
    sub_nonneg.mpr (ha.monotoneOn hxn_mem href_xn_mem hxn_le)
  have hf_pos : 0 ≤ f (reflectedFn hn u lam x) :=
    (hf.pos_of_pos (hu.pos_of_mem href_mem)).le
  have hterm : 0 ≤ (a (2 * lam - lastCoord hn x) - a (lastCoord hn x)) *
      f (reflectedFn hn u lam x) :=
    mul_nonneg ha_diff hf_pos
  linarith

end ReflectionProperties

end Papers.arxiv_2310_10440
