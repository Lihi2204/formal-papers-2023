module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Dattoli, R. Garra, "A note on
   differential equations of logistic type", arXiv:2308.06135 (v1),
   https://arxiv.org/abs/2308.06135. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06135.ClassicalLogistic
public import Papers.arxiv_2308_06135.GeneralizedLogistic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Riccati Linearization, Fisher Travelling Waves, and Free Electron Laser Logistic ODEs

This module formalizes Section 5 ("Final comments") of G. Dattoli and R. Garra,
*A note on differential equations of logistic type*, `arXiv:2308.06135v1`, under standard Lean
axioms.

## Main declarations

* **Riccati linearization and time-dependent logistic solutions**:
  * `Papers.arxiv_2308_06135.logisticRiccati_linearize_iff`,
    `Papers.arxiv_2308_06135.linear_to_logisticRiccati_iff`: equivalence between the classical
    logistic Riccati equation $F' = r (1 - F / K) F$ and the linear first-order equation
    $E' = -r E + k$ under $E = F^{-1}$, $k = r / K$.
  * `Papers.arxiv_2308_06135.timeDepLinearLogisticSol`,
    `Papers.arxiv_2308_06135.timeDepLogisticSol`: integrating-factor solution formulas for
    explicitly time-dependent rates $r(t)$ and $k(t)$, together with origin values, derivatives,
    `timeDepLogisticSol_eq_inv`, `deriv_timeDepLogisticSol_carrying`, `timeDepLogisticSol_const`,
    and positivity `timeDepLogisticSol_pos_of_nonneg`.
* **Richards' linearization**:
  * `Papers.arxiv_2308_06135.richardsLogistic_linearize`,
    `Papers.arxiv_2308_06135.richardsLogistic_of_linear`,
    `Papers.arxiv_2308_06135.richardsLogistic_linearize_iff`: repaired forward and converse
    linearization $Y = \tilde{F}^{-n} \iff Y' = -n r (Y - 1)$, plus counterexample
    `Papers.arxiv_2308_06135.not_eq_5_4_paper_formula`.
* **Fisher-type reaction-diffusion travelling waves**:
  * `Papers.arxiv_2308_06135.fisherTravellingWave`,
    `Papers.arxiv_2308_06135.fisherQuadWave`: squared Richards and quadratic travelling-wave
    ansätze.
  * `Papers.arxiv_2308_06135.fisherTravellingWave_pde`,
    `Papers.arxiv_2308_06135.fisherQuadWave_pde`,
    `Papers.arxiv_2308_06135.fisherQuadWave_pde_of_sqrt`: exact PDE solutions for general $n$ and
    for $G(u) = \mu u (1 - u)$, plus counterexample
    `Papers.arxiv_2308_06135.not_fisherQuadWave_paper_prefactor_or_sign`.
* **High-gain Free Electron Laser (FEL) third-order ODE and logistic reduction**:
  * `Papers.arxiv_2308_06135.felLinearOp`, `Papers.arxiv_2308_06135.felLogisticFn`,
    `Papers.arxiv_2308_06135.felNormLogisticFn`, `Papers.arxiv_2308_06135.felAmpConst`,
    `Papers.arxiv_2308_06135.felLogCoeff`: FEL third-order linear differential operator,
    logistic amplitude map, normalized amplitude, constant $A$, and logarithmic coefficient.
  * `Papers.arxiv_2308_06135.felAmpConst_mul_div_eq`,
    `Papers.arxiv_2308_06135.felLogCoeff_eq_neg_deriv_log`,
    `Papers.arxiv_2308_06135.felLogCoeff_eq_neg_deriv_log_one_sub`,
    `Papers.arxiv_2308_06135.felNormLogisticFn_ode`: algebraic inversion and third-order
    nonlinear FEL logistic ODE.
  * `Papers.arxiv_2308_06135.exists_felLinearOp_solution`,
    `Papers.arxiv_2308_06135.exists_felNormLogisticFn_ode_solution`: global smooth solution of
    the linear FEL ODE via the $3 \times 3$ companion matrix exponential and induced local
    solution of the nonlinear FEL logistic ODE around $\tau = 0$.

## Source correspondence

* `Logistic_Laguerre.tex`, Section 5 (lines 328–397):
  * Equation `(5.1)` (lines 330–334): `logisticRiccati_linearize_iff`,
    `linear_to_logisticRiccati_iff`.
  * Equation `(5.2)` (lines 335–338): `timeDepLinearLogisticSol`,
    `timeDepLinearLogisticSol_zero`, `hasDerivAt_timeDepLinearLogisticSol`,
    `deriv_timeDepLinearLogisticSol`.
  * Equation `(5.3)` (lines 339–343): `timeDepLogisticSol`, `timeDepLogisticSol_zero`,
    `timeDepLogisticSol_eq_inv`, `hasDerivAt_timeDepLogisticSol`, `deriv_timeDepLogisticSol`,
    `deriv_timeDepLogisticSol_carrying`, `timeDepLogisticSol_pos_of_nonneg`,
    `timeDepLogisticSol_const`.
  * Equation `(5.4)` (lines 345–348): `richardsLogistic_linearize`,
    `richardsLogistic_of_linear`, `richardsLogistic_linearize_iff`, `not_eq_5_4_paper_formula`.
  * Equations `(5.5)`–`(5.6)` (`\label{rea}`, lines 350–360): `fisherTravellingWave`,
    `fisherTravellingWave_pde`.
  * Equations `(5.7)`–`(5.8)` (lines 361–368): `fisherQuadWave`, `fisherQuadWave_pde`,
    `fisherQuadWave_pde_of_sqrt`, `not_fisherQuadWave_paper_prefactor_or_sign`.
  * Equations `(5.9)`–`(5.12)` (`\label{fel}`, lines 369–395):
    `felLinearOp`, `felLogisticFn`, `felNormLogisticFn`, `felAmpConst`, `felLogCoeff`,
    `felLogisticFn_zero`, `felAmpConst_mul_div_eq`, `felLogCoeff_eq_neg_deriv_log`,
    `felLogCoeff_eq_neg_deriv_log_one_sub`, `felNormLogisticFn_ode`,
    `exists_felLinearOp_solution`, `exists_felNormLogisticFn_ode_solution`. (Note that in the
    unnumbered initial-condition display at line 379, the repeated
    $\partial_\tau a|_{\tau=0} = \partial_\tau a|_{\tau=0} = 0$ is a typographical duplication for
    the second-derivative condition $\partial_\tau^2 a|_{\tau=0} = 0$; `exists_felLinearOp_solution`
    establishes all three conditions $a(0) = 1$, $a'(0) = 0$, $a''(0) = 0$.)

## Formalization Notes

1. In `arXiv:2308.06135v1`, Section 5, Equation `(5.4)` (lines 345–348), the source writes
   $\tilde{F} = 1 / E^n$, $Y = E^n$, and $Y' = -\frac{r}{n}(Y - 1)$. Under the intended
   linearization $Y = \tilde{F}^{-n}$ (i.e. $\tilde{F} = Y^{-1/n}$), differentiating via
   $\tilde{F}' = r(1 - \tilde{F}^n)\tilde{F}$ yields $Y' = -n r (Y - 1)$, with factor $-n r$
   rather than $-r / n$; under the literal pair $\tilde{F} = 1 / E^n$ and $Y = E^n$ (so
   $Y = \tilde{F}^{-1}$), $Y' = -r (Y - Y^{1-n})$ likewise differs from $-\frac{r}{n}(Y - 1)$
   for $n \ne 1$. Both are disproved on `richardsLogisticFn 2 1 1` in `not_eq_5_4_paper_formula`,
   and the repaired forward and converse statements are proved in `richardsLogistic_linearize` and
   `richardsLogistic_of_linear`.
2. In `arXiv:2308.06135v1`, Section 5, Equations `(5.7)`–`(5.8)` (lines 361–368), for the
   quadratic Fisher reaction term $G(u) = \mu u (1 - u)$ (diffusion PDE
   $\partial_t f - \alpha \partial_{xx} f = \mu f (1 - f)$), the source writes
   $f(x,t) = \frac{1}{k^2}(1 + e^{-\xi})^{-2}$ with $k = \pm \sqrt{\mu / (6\alpha)}$ and
   $V = \pm 5\alpha k$. Matching the $\tilde{F}^2$, $\tilde{F}^3$, and $\tilde{F}^4$ terms shows
   that the overall prefactor must be $1$ (not $1 / k^2$) and the velocity must be locked to
   $V = -5\alpha k$ (not $\pm 5\alpha k$). The repaired solution is proved in `fisherQuadWave_pde`
   and `fisherQuadWave_pde_of_sqrt`, and `not_fisherQuadWave_paper_prefactor_or_sign` disproves
   both the $1 / k^2$ prefactor (for both velocity signs) and the $+5\alpha k$ velocity sign (even
   with unit prefactor) at $\alpha = 1$, $\mu = 24$, $k = 2$.
-/

@[expose] public section

open Filter Set
open scoped Topology

noncomputable section

namespace Papers.arxiv_2308_06135

/-! ### 1. Riccati-to-linear reduction and time-dependent logistic solutions -/

/-- Constant-parameter equivalence between the classical logistic Riccati equation
$F'(x) = r \left(1 - \frac{F(x)}{K}\right) F(x)$ and the first-order linear equation
$E'(x) = -r E(x) + \frac{r}{K}$ via $E(y) = F(y)^{-1}$, for $F$ differentiable at $x$ with
$F(x) \ne 0$ and $K \ne 0$. -/
theorem logisticRiccati_linearize_iff {F : ℝ → ℝ} {r K x : ℝ}
    (hF : DifferentiableAt ℝ F x) (hFx : F x ≠ 0) (hK : K ≠ 0) :
    deriv F x = r * (1 - F x / K) * F x ↔
      deriv (fun y ↦ (F y)⁻¹) x = -r * (F x)⁻¹ + r / K := by
  have hE : HasDerivAt (fun y ↦ (F y)⁻¹) (-(deriv F x) / (F x) ^ 2) x :=
    hF.hasDerivAt.inv hFx
  rw [hE.deriv]
  constructor
  · intro hode
    rw [hode]
    field_simp
    ring
  · intro hlin
    have h1 : -(deriv F x) = (-r * (F x)⁻¹ + r / K) * (F x) ^ 2 := by
      calc
        -(deriv F x) = (-(deriv F x) / (F x) ^ 2) * (F x) ^ 2 := by field_simp
        _ = (-r * (F x)⁻¹ + r / K) * (F x) ^ 2 := by rw [hlin]
    have h2 : deriv F x = -((-r * (F x)⁻¹ + r / K) * (F x) ^ 2) := by linarith
    rw [h2]
    field_simp
    ring

/-- Forward Riccati-to-linear reduction from $F$ to $E = F^{-1}$. -/
theorem linearize_of_logisticRiccati {F : ℝ → ℝ} {r K x : ℝ}
    (hF : DifferentiableAt ℝ F x) (hFx : F x ≠ 0) (hK : K ≠ 0)
    (hode : deriv F x = r * (1 - F x / K) * F x) :
    deriv (fun y ↦ (F y)⁻¹) x = -r * (F x)⁻¹ + r / K :=
  (logisticRiccati_linearize_iff hF hFx hK).mp hode

/-- Converse linear-to-Riccati equivalence starting from $E$ differentiable at $x$ with
$E(x) \ne 0$ and $K \ne 0$, setting $F(y) = E(y)^{-1}$. -/
theorem linear_to_logisticRiccati_iff {E : ℝ → ℝ} {r K x : ℝ}
    (hE : DifferentiableAt ℝ E x) (hEx : E x ≠ 0) (hK : K ≠ 0) :
    deriv E x = -r * E x + r / K ↔
      deriv (fun y ↦ (E y)⁻¹) x = r * (1 - (E x)⁻¹ / K) * (E x)⁻¹ := by
  have hF : HasDerivAt (fun y ↦ (E y)⁻¹) (-(deriv E x) / (E x) ^ 2) x :=
    hE.hasDerivAt.inv hEx
  rw [hF.deriv]
  constructor
  · intro hlin
    rw [hlin]
    field_simp
    ring
  · intro hode
    have h1 : -(deriv E x) = (r * (1 - (E x)⁻¹ / K) * (E x)⁻¹) * (E x) ^ 2 := by
      calc
        -(deriv E x) = (-(deriv E x) / (E x) ^ 2) * (E x) ^ 2 := by field_simp
        _ = (r * (1 - (E x)⁻¹ / K) * (E x)⁻¹) * (E x) ^ 2 := by rw [hode]
    have h2 : deriv E x = -((r * (1 - (E x)⁻¹ / K) * (E x)⁻¹) * (E x) ^ 2) := by linarith
    rw [h2]
    field_simp
    ring

/-- Converse recovery of the logistic Riccati equation for $F = E^{-1}$ from $E' = -r E + r / K$. -/
theorem logisticRiccati_of_linear {E : ℝ → ℝ} {r K x : ℝ}
    (hE : DifferentiableAt ℝ E x) (hEx : E x ≠ 0) (hK : K ≠ 0)
    (hlin : deriv E x = -r * E x + r / K) :
    deriv (fun y ↦ (E y)⁻¹) x = r * (1 - (E x)⁻¹ / K) * (E x)⁻¹ :=
  (linear_to_logisticRiccati_iff hE hEx hK).mp hlin

/-- Explicit solution formula for the non-homogeneous time-dependent linear ODE
$E'(x) = -r(x) E(x) + k(x)$ with initial value $E(0) = E_0$:
$E(x) = e^{-\int_0^x r(t)\,dt} \left(E_0 + \int_0^x e^{\int_0^t r(s)\,ds} k(t)\,dt\right)$. -/
def timeDepLinearLogisticSol (r k : ℝ → ℝ) (E₀ x : ℝ) : ℝ :=
  Real.exp (-∫ t in (0 : ℝ)..x, r t) *
    (E₀ + ∫ t in (0 : ℝ)..x, Real.exp (∫ s in (0 : ℝ)..t, r s) * k t)

/-- Function-level unfolding of `timeDepLinearLogisticSol`. -/
theorem timeDepLinearLogisticSol_def (r k : ℝ → ℝ) (E₀ : ℝ) :
    timeDepLinearLogisticSol r k E₀ = fun x ↦
      Real.exp (-∫ t in (0 : ℝ)..x, r t) *
        (E₀ + ∫ t in (0 : ℝ)..x, Real.exp (∫ s in (0 : ℝ)..t, r s) * k t) :=
  rfl

@[simp, grind =]
theorem timeDepLinearLogisticSol_apply (r k : ℝ → ℝ) (E₀ x : ℝ) :
    timeDepLinearLogisticSol r k E₀ x =
      Real.exp (-∫ t in (0 : ℝ)..x, r t) *
        (E₀ + ∫ t in (0 : ℝ)..x, Real.exp (∫ s in (0 : ℝ)..t, r s) * k t) :=
  rfl

/-- Explicit solution formula for the time-dependent logistic Riccati equation
$F'(x) = r(x) F(x) - k(x) F(x)^2$ with initial value $F(0) = f_0$:
$F(x) = \frac{f_0 e^{\int_0^x r(t)\,dt}}{1 + f_0 \int_0^x e^{\int_0^t r(s)\,ds} k(t)\,dt}$. -/
def timeDepLogisticSol (r k : ℝ → ℝ) (f₀ x : ℝ) : ℝ :=
  f₀ * Real.exp (∫ t in (0 : ℝ)..x, r t) /
    (1 + f₀ * ∫ t in (0 : ℝ)..x, Real.exp (∫ s in (0 : ℝ)..t, r s) * k t)

/-- Function-level unfolding of `timeDepLogisticSol`. -/
theorem timeDepLogisticSol_def (r k : ℝ → ℝ) (f₀ : ℝ) :
    timeDepLogisticSol r k f₀ = fun x ↦
      f₀ * Real.exp (∫ t in (0 : ℝ)..x, r t) /
        (1 + f₀ * ∫ t in (0 : ℝ)..x, Real.exp (∫ s in (0 : ℝ)..t, r s) * k t) :=
  rfl

@[simp, grind =]
theorem timeDepLogisticSol_apply (r k : ℝ → ℝ) (f₀ x : ℝ) :
    timeDepLogisticSol r k f₀ x =
      f₀ * Real.exp (∫ t in (0 : ℝ)..x, r t) /
        (1 + f₀ * ∫ t in (0 : ℝ)..x, Real.exp (∫ s in (0 : ℝ)..t, r s) * k t) :=
  rfl

/-- At $x = 0$, `timeDepLinearLogisticSol r k E₀` equals its initial value $E_0$. -/
@[grind =]
theorem timeDepLinearLogisticSol_zero (r k : ℝ → ℝ) (E₀ : ℝ) :
    timeDepLinearLogisticSol r k E₀ 0 = E₀ := by
  simp [timeDepLinearLogisticSol_apply]

/-- At $x = 0$, `timeDepLogisticSol r k f₀` equals its initial value $f_0$. -/
@[grind =]
theorem timeDepLogisticSol_zero (r k : ℝ → ℝ) (f₀ : ℝ) :
    timeDepLogisticSol r k f₀ 0 = f₀ := by
  simp [timeDepLogisticSol_apply]

private lemma hasDerivAt_integral_r {r : ℝ → ℝ} (hr : Continuous r) (x : ℝ) :
    HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, r t) (r x) x :=
  (hr.integral_hasStrictDerivAt 0 x).hasDerivAt

private lemma continuous_integral_r {r : ℝ → ℝ} (hr : Continuous r) :
    Continuous (fun y ↦ ∫ t in (0 : ℝ)..y, r t) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_integral_r hr x).continuousAt

private lemma hasDerivAt_exp_integral_mul {r k : ℝ → ℝ} (hr : Continuous r) (hk : Continuous k)
    (x : ℝ) :
    HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, Real.exp (∫ s in (0 : ℝ)..t, r s) * k t)
      (Real.exp (∫ s in (0 : ℝ)..x, r s) * k x) x := by
  have hcont : Continuous (fun t ↦ Real.exp (∫ s in (0 : ℝ)..t, r s) * k t) :=
    (Real.continuous_exp.comp (continuous_integral_r hr)).mul hk
  exact (hcont.integral_hasStrictDerivAt 0 x).hasDerivAt

/-- Pointwise derivative of `timeDepLinearLogisticSol`: for continuous $r$ and $k$,
$E$ satisfies $E'(x) = -r(x) E(x) + k(x)$ for all $x \in \mathbb{R}$. -/
theorem hasDerivAt_timeDepLinearLogisticSol {r k : ℝ → ℝ} (hr : Continuous r) (hk : Continuous k)
    (E₀ x : ℝ) :
    HasDerivAt (timeDepLinearLogisticSol r k E₀)
      (-r x * timeDepLinearLogisticSol r k E₀ x + k x) x := by
  have hR : HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, r t) (r x) x :=
    hasDerivAt_integral_r hr x
  have hExp :
      HasDerivAt (fun y ↦ Real.exp (-∫ t in (0 : ℝ)..y, r t))
        (Real.exp (-∫ t in (0 : ℝ)..x, r t) * (-r x)) x :=
    hR.neg.exp
  have hI :
      HasDerivAt (fun y ↦ E₀ + ∫ t in (0 : ℝ)..y, Real.exp (∫ s in (0 : ℝ)..t, r s) * k t)
        (Real.exp (∫ s in (0 : ℝ)..x, r s) * k x) x :=
    (hasDerivAt_exp_integral_mul hr hk x).const_add E₀
  have hprod :
      HasDerivAt (timeDepLinearLogisticSol r k E₀)
        ((Real.exp (-∫ t in (0 : ℝ)..x, r t) * (-r x)) *
            (E₀ + ∫ t in (0 : ℝ)..x, Real.exp (∫ s in (0 : ℝ)..t, r s) * k t) +
          Real.exp (-∫ t in (0 : ℝ)..x, r t) *
            (Real.exp (∫ s in (0 : ℝ)..x, r s) * k x)) x := by
    simpa only [timeDepLinearLogisticSol_def] using hExp.fun_mul hI
  refine hprod.congr_deriv ?_
  rw [timeDepLinearLogisticSol_apply]
  have hexp_cancel :
      Real.exp (-∫ t in (0 : ℝ)..x, r t) * Real.exp (∫ s in (0 : ℝ)..x, r s) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    Real.exp (-∫ t in (0 : ℝ)..x, r t) * (-r x) *
          (E₀ + ∫ t in (0 : ℝ)..x, Real.exp (∫ s in (0 : ℝ)..t, r s) * k t) +
        Real.exp (-∫ t in (0 : ℝ)..x, r t) * (Real.exp (∫ s in (0 : ℝ)..x, r s) * k x)
      = -r x * (Real.exp (-∫ t in (0 : ℝ)..x, r t) *
            (E₀ + ∫ t in (0 : ℝ)..x, Real.exp (∫ s in (0 : ℝ)..t, r s) * k t)) +
          (Real.exp (-∫ t in (0 : ℝ)..x, r t) * Real.exp (∫ s in (0 : ℝ)..x, r s)) * k x := by
        ring
    _ = -r x * (Real.exp (-∫ t in (0 : ℝ)..x, r t) *
            (E₀ + ∫ t in (0 : ℝ)..x, Real.exp (∫ s in (0 : ℝ)..t, r s) * k t)) +
          k x := by
        rw [hexp_cancel, one_mul]

/-- Differential equation $E'(x) = -r(x) E(x) + k(x)$ for `timeDepLinearLogisticSol`. -/
theorem deriv_timeDepLinearLogisticSol {r k : ℝ → ℝ} (hr : Continuous r) (hk : Continuous k)
    (E₀ x : ℝ) :
    deriv (timeDepLinearLogisticSol r k E₀) x =
      -r x * timeDepLinearLogisticSol r k E₀ x + k x :=
  (hasDerivAt_timeDepLinearLogisticSol hr hk E₀ x).deriv

/-- When $f_0 \ne 0$ and the logistic denominator is nonzero, `timeDepLogisticSol r k f₀ x`
is the reciprocal of `timeDepLinearLogisticSol r k f₀⁻¹ x`. -/
theorem timeDepLogisticSol_eq_inv {r k : ℝ → ℝ} {f₀ x : ℝ} (hf₀ : f₀ ≠ 0)
    (hden : 1 + f₀ * ∫ t in (0 : ℝ)..x, Real.exp (∫ s in (0 : ℝ)..t, r s) * k t ≠ 0) :
    timeDepLogisticSol r k f₀ x = (timeDepLinearLogisticSol r k f₀⁻¹ x)⁻¹ := by
  rw [timeDepLogisticSol_apply, timeDepLinearLogisticSol_apply]
  set R := ∫ t in (0 : ℝ)..x, r t
  set I := ∫ t in (0 : ℝ)..x, Real.exp (∫ s in (0 : ℝ)..t, r s) * k t
  have hexp_inv : (Real.exp (-R))⁻¹ = Real.exp R := by
    rw [Real.exp_neg, inv_inv]
  have hlin_den : f₀⁻¹ + I ≠ 0 := by
    intro hzero
    apply hden
    have hmul : 1 + f₀ * I = f₀ * (f₀⁻¹ + I) := by
      field_simp
    rw [hmul, hzero, mul_zero]
  rw [mul_inv, hexp_inv]
  field_simp

/-- Pointwise derivative of `timeDepLogisticSol`: for continuous $r$ and $k$ and nonzero
denominator, $F$ satisfies $F'(x) = r(x) F(x) - k(x) F(x)^2$. -/
theorem hasDerivAt_timeDepLogisticSol {r k : ℝ → ℝ} (hr : Continuous r) (hk : Continuous k)
    {f₀ x : ℝ}
    (hden : 1 + f₀ * ∫ t in (0 : ℝ)..x, Real.exp (∫ s in (0 : ℝ)..t, r s) * k t ≠ 0) :
    HasDerivAt (timeDepLogisticSol r k f₀)
      (r x * timeDepLogisticSol r k f₀ x - k x * (timeDepLogisticSol r k f₀ x) ^ 2) x := by
  have hR : HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, r t) (r x) x :=
    hasDerivAt_integral_r hr x
  have hNum :
      HasDerivAt (fun y ↦ f₀ * Real.exp (∫ t in (0 : ℝ)..y, r t))
        (f₀ * (Real.exp (∫ t in (0 : ℝ)..x, r t) * r x)) x :=
    hR.exp.const_mul f₀
  have hDen :
      HasDerivAt
        (fun y ↦ 1 + f₀ * ∫ t in (0 : ℝ)..y, Real.exp (∫ s in (0 : ℝ)..t, r s) * k t)
        (f₀ * (Real.exp (∫ s in (0 : ℝ)..x, r s) * k x)) x :=
    ((hasDerivAt_exp_integral_mul hr hk x).const_mul f₀).const_add 1
  have hquot :
      HasDerivAt (timeDepLogisticSol r k f₀)
        ((f₀ * (Real.exp (∫ t in (0 : ℝ)..x, r t) * r x) *
              (1 + f₀ * ∫ t in (0 : ℝ)..x, Real.exp (∫ s in (0 : ℝ)..t, r s) * k t) -
            f₀ * Real.exp (∫ t in (0 : ℝ)..x, r t) *
              (f₀ * (Real.exp (∫ s in (0 : ℝ)..x, r s) * k x))) /
          (1 + f₀ * ∫ t in (0 : ℝ)..x, Real.exp (∫ s in (0 : ℝ)..t, r s) * k t) ^ 2) x := by
    simpa only [timeDepLogisticSol_def] using hNum.fun_div hDen hden
  refine hquot.congr_deriv ?_
  rw [timeDepLogisticSol_apply]
  set E := Real.exp (∫ t in (0 : ℝ)..x, r t)
  set D := 1 + f₀ * ∫ t in (0 : ℝ)..x, Real.exp (∫ s in (0 : ℝ)..t, r s) * k t
  have hD : D ≠ 0 := hden
  field_simp

/-- Time-dependent logistic differential equation $F'(x) = r(x) F(x) - k(x) F(x)^2$. -/
theorem deriv_timeDepLogisticSol {r k : ℝ → ℝ} (hr : Continuous r) (hk : Continuous k) {f₀ x : ℝ}
    (hden : 1 + f₀ * ∫ t in (0 : ℝ)..x, Real.exp (∫ s in (0 : ℝ)..t, r s) * k t ≠ 0) :
    deriv (timeDepLogisticSol r k f₀) x =
      r x * timeDepLogisticSol r k f₀ x - k x * (timeDepLogisticSol r k f₀ x) ^ 2 :=
  (hasDerivAt_timeDepLogisticSol hr hk hden).deriv

/-- Carrying-capacity form of the time-dependent logistic differential equation when
$k(t) = r(t) / K(t)$ and $K(x) \ne 0$:
$F'(x) = r(x)\left(1 - \frac{F(x)}{K(x)}\right) F(x)$. -/
theorem deriv_timeDepLogisticSol_carrying {r K : ℝ → ℝ} (hr : Continuous r)
    (hk : Continuous (fun t ↦ r t / K t)) {f₀ x : ℝ} (hKx : K x ≠ 0)
    (hden : 1 + f₀ * ∫ t in (0 : ℝ)..x, Real.exp (∫ s in (0 : ℝ)..t, r s) * (r t / K t) ≠ 0) :
    deriv (timeDepLogisticSol r (fun t ↦ r t / K t) f₀) x =
      r x * (1 - timeDepLogisticSol r (fun t ↦ r t / K t) f₀ x / K x) *
        timeDepLogisticSol r (fun t ↦ r t / K t) f₀ x := by
  rw [deriv_timeDepLogisticSol hr hk hden]
  field_simp

/-- On $[0, \infty)$, when $f_0 > 0$ and $k(t) \ge 0$ on $[0, x]$, the denominator of
`timeDepLogisticSol r k f₀ x` is at least $1$ and the solution is strictly positive. -/
theorem timeDepLogisticSol_pos_of_nonneg (r : ℝ → ℝ) {k : ℝ → ℝ} {f₀ x : ℝ} (hx : 0 ≤ x)
    (hf₀ : 0 < f₀) (hk : ∀ t ∈ Set.Icc 0 x, 0 ≤ k t) :
    0 < 1 + f₀ * ∫ t in (0 : ℝ)..x, Real.exp (∫ s in (0 : ℝ)..t, r s) * k t ∧
      0 < timeDepLogisticSol r k f₀ x := by
  have hint_nonneg :
      0 ≤ ∫ t in (0 : ℝ)..x, Real.exp (∫ s in (0 : ℝ)..t, r s) * k t := by
    refine intervalIntegral.integral_nonneg hx fun t ht ↦ ?_
    exact mul_nonneg (Real.exp_pos _).le (hk t ht)
  have hden :
      0 < 1 + f₀ * ∫ t in (0 : ℝ)..x, Real.exp (∫ s in (0 : ℝ)..t, r s) * k t := by
    nlinarith
  refine ⟨hden, ?_⟩
  rw [timeDepLogisticSol_apply]
  exact div_pos (mul_pos hf₀ (Real.exp_pos _)) hden

/-- For constant parameters $r$ and $k = r / K$ with $K \ne 0$, `timeDepLogisticSol` reduces to
the classical logistic function `logisticFn f₀ K r`. -/
theorem timeDepLogisticSol_const (f₀ K r x : ℝ) (hK : K ≠ 0) :
    timeDepLogisticSol (fun _ ↦ r) (fun _ ↦ r / K) f₀ x = logisticFn f₀ K r x := by
  rw [timeDepLogisticSol_apply, logisticFn_apply]
  have hR : ∀ y : ℝ, (∫ _ in (0 : ℝ)..y, r) = r * y := by
    intro y
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  simp_rw [hR]
  by_cases hr : r = 0
  · subst hr
    simp
  · have hI :
        (∫ t in (0 : ℝ)..x, Real.exp (r * t) * (r / K)) = (Real.exp (r * x) - 1) / K := by
      have hderiv :
          ∀ t ∈ Set.uIcc (0 : ℝ) x,
            HasDerivAt (fun u ↦ Real.exp (r * u) / K) (Real.exp (r * t) * (r / K)) t := by
        intro t _
        have h1 : HasDerivAt (fun u ↦ r * u) r t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul r
        refine (h1.exp.div_const K).congr_deriv ?_
        ring
      have hint :
          IntervalIntegrable (fun t ↦ Real.exp (r * t) * (r / K)) MeasureTheory.volume 0 x :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul
          continuous_const).intervalIntegrable 0 x
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [mul_zero, Real.exp_zero]
      field_simp
    rw [hI]
    have hmul : f₀ * ((Real.exp (r * x) - 1) / K) = f₀ / K * (Real.exp (r * x) - 1) := by
      ring
    rw [hmul]

/-! ### 2. Richards' linearization (repaired) and counterexample -/

/-- Repaired forward linearization of Richards' growth equation: if $\tilde{F}$ is
differentiable at $x$ with $\tilde{F}(x) > 0$ and satisfies
$\tilde{F}'(x) = r (1 - \tilde{F}(x)^n) \tilde{F}(x)$, then $Y(y) = \tilde{F}(y)^{-n}$ satisfies
$Y'(x) = -n r (Y(x) - 1)$. -/
theorem richardsLogistic_linearize {Ftilde : ℝ → ℝ} {n r x : ℝ}
    (hF : DifferentiableAt ℝ Ftilde x) (hpos : 0 < Ftilde x)
    (hode : deriv Ftilde x = r * (1 - Ftilde x ^ n) * Ftilde x) :
    HasDerivAt (fun y ↦ (Ftilde y) ^ (-n)) (-n * r * ((Ftilde x) ^ (-n) - 1)) x ∧
      deriv (fun y ↦ (Ftilde y) ^ (-n)) x = -n * r * ((Ftilde x) ^ (-n) - 1) := by
  have hY :
      HasDerivAt (fun y ↦ (Ftilde y) ^ (-n))
        (deriv Ftilde x * (-n) * Ftilde x ^ (-n - 1)) x :=
    hF.hasDerivAt.rpow_const (Or.inl hpos.ne')
  have hident :
      deriv Ftilde x * (-n) * Ftilde x ^ (-n - 1) = -n * r * ((Ftilde x) ^ (-n) - 1) := by
    rw [hode, Real.rpow_sub hpos, Real.rpow_one]
    have hFx : Ftilde x ≠ 0 := hpos.ne'
    have hpow : Ftilde x ^ (-n) * Ftilde x ^ n = 1 := by
      rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
    calc
      r * (1 - Ftilde x ^ n) * Ftilde x * (-n) * (Ftilde x ^ (-n) / Ftilde x)
        = -n * r * (Ftilde x ^ (-n) - Ftilde x ^ (-n) * Ftilde x ^ n) *
            (Ftilde x / Ftilde x) := by ring
      _ = -n * r * (Ftilde x ^ (-n) - 1) := by rw [hpow, div_self hFx, mul_one]
  have hY' := hY.congr_deriv hident
  exact ⟨hY', hY'.deriv⟩

/-- Converse recovery of Richards' growth equation from its linear counterpart: if $Y$ is
differentiable at $x$ with $Y(x) > 0$, $n \ne 0$, and $Y'(x) = -n r (Y(x) - 1)$, then
$\tilde{F}(y) = Y(y)^{-1/n}$ satisfies $\tilde{F}'(x) = r (1 - \tilde{F}(x)^n) \tilde{F}(x)$. -/
theorem richardsLogistic_of_linear {Y : ℝ → ℝ} {n r x : ℝ} (hY : DifferentiableAt ℝ Y x)
    (hpos : 0 < Y x) (hn : n ≠ 0) (hlin : deriv Y x = -n * r * (Y x - 1)) :
    HasDerivAt (fun y ↦ (Y y) ^ (-(1 / n)))
        (r * (1 - ((Y x) ^ (-(1 / n))) ^ n) * (Y x) ^ (-(1 / n))) x ∧
      deriv (fun y ↦ (Y y) ^ (-(1 / n))) x =
        r * (1 - ((Y x) ^ (-(1 / n))) ^ n) * (Y x) ^ (-(1 / n)) := by
  have hF :
      HasDerivAt (fun y ↦ (Y y) ^ (-(1 / n)))
        (deriv Y x * (-(1 / n)) * Y x ^ (-(1 / n) - 1)) x :=
    hY.hasDerivAt.rpow_const (Or.inl hpos.ne')
  have hFn : ((Y x) ^ (-(1 / n))) ^ n = (Y x)⁻¹ := by
    rw [← Real.rpow_mul hpos.le, neg_mul, one_div_mul_cancel hn, Real.rpow_neg_one]
  have hident :
      deriv Y x * (-(1 / n)) * Y x ^ (-(1 / n) - 1) =
        r * (1 - ((Y x) ^ (-(1 / n))) ^ n) * (Y x) ^ (-(1 / n)) := by
    rw [hlin, Real.rpow_sub hpos, Real.rpow_one, hFn]
    have hYx : Y x ≠ 0 := hpos.ne'
    field_simp
  have hF' := hF.congr_deriv hident
  exact ⟨hF', hF'.deriv⟩

/-- Equivalence between Richards' equation for $\tilde{F} > 0$ ($n \ne 0$) and the linear equation
for $Y = \tilde{F}^{-n}$. -/
theorem richardsLogistic_linearize_iff {Ftilde : ℝ → ℝ} {n r x : ℝ}
    (hF : DifferentiableAt ℝ Ftilde x) (hpos : 0 < Ftilde x) (hn : n ≠ 0) :
    deriv Ftilde x = r * (1 - Ftilde x ^ n) * Ftilde x ↔
      deriv (fun y ↦ (Ftilde y) ^ (-n)) x = -n * r * ((Ftilde x) ^ (-n) - 1) := by
  constructor
  · intro hode
    exact (richardsLogistic_linearize hF hpos hode).2
  · intro hlin
    have hY_has :
        HasDerivAt (fun y ↦ (Ftilde y) ^ (-n))
          (deriv Ftilde x * (-n) * Ftilde x ^ (-n - 1)) x :=
      hF.hasDerivAt.rpow_const (Or.inl hpos.ne')
    have heq : deriv Ftilde x * (-n) * Ftilde x ^ (-n - 1) = -n * r * ((Ftilde x) ^ (-n) - 1) :=
      hY_has.deriv.symm.trans hlin
    have hFx : Ftilde x ≠ 0 := hpos.ne'
    have hpow_ne : Ftilde x ^ (-n - 1) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
    have hpow_add : Ftilde x ^ (-n - 1) = Ftilde x ^ (-n) / Ftilde x := by
      rw [Real.rpow_sub hpos, Real.rpow_one]
    have hpow_cancel : Ftilde x ^ (-n) * Ftilde x ^ n = 1 := by
      rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
    rw [hpow_add] at heq
    have hcleared :
        deriv Ftilde x * (-n) * Ftilde x ^ (-n) =
          -n * r * ((Ftilde x) ^ (-n) - 1) * Ftilde x := by
      calc
        deriv Ftilde x * (-n) * Ftilde x ^ (-n)
          = (deriv Ftilde x * (-n) * (Ftilde x ^ (-n) / Ftilde x)) * Ftilde x := by field_simp
        _ = -n * r * ((Ftilde x) ^ (-n) - 1) * Ftilde x := by rw [heq]
    have hFpow_ne : Ftilde x ^ (-n) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
    have hneg_n : -n ≠ 0 := neg_ne_zero.mpr hn
    have hmul_ne : -n * Ftilde x ^ (-n) ≠ 0 := mul_ne_zero hneg_n hFpow_ne
    apply mul_right_cancel₀ hmul_ne
    calc
      deriv Ftilde x * (-n * Ftilde x ^ (-n))
        = deriv Ftilde x * (-n) * Ftilde x ^ (-n) := by ring
      _ = -n * r * ((Ftilde x) ^ (-n) - 1) * Ftilde x := hcleared
      _ = -n * r * (Ftilde x ^ (-n) - Ftilde x ^ (-n) * Ftilde x ^ n) * Ftilde x := by
          rw [hpow_cancel]
      _ = r * (1 - Ftilde x ^ n) * Ftilde x * (-n * Ftilde x ^ (-n)) := by ring

/-- Counterexample showing that for the smooth positive Richards solution
$\tilde{F}(x) = (1 + e^{-2 x})^{-1/2}$ ($n = 2$, $\mu = 1$, $r = 1$), both the intended power
$Y(y) = \tilde{F}(y)^{-2}$ and the literal ratio $Y'(y) = \tilde{F}(y)^{-1}$ fail the source's
coefficient $-r / n = -1 / 2$ at $x = 0$. -/
theorem not_eq_5_4_paper_formula :
    let Ftilde := richardsLogisticFn 2 1 1
    ContDiff ℝ ⊤ Ftilde ∧
      (∀ x, 0 < Ftilde x) ∧
      (∀ x, deriv Ftilde x = 1 * (1 - Ftilde x ^ (2 : ℝ)) * Ftilde x) ∧
      deriv (fun y ↦ (Ftilde y) ^ (-(2 : ℝ))) 0 ≠ -(1 / 2) * ((Ftilde 0) ^ (-(2 : ℝ)) - 1) ∧
      deriv (fun y ↦ (Ftilde y)⁻¹) 0 ≠ -(1 / 2) * ((Ftilde 0)⁻¹ - 1) := by
  let Ftilde := richardsLogisticFn 2 1 1
  have hden_pos : ∀ x : ℝ, 0 < 1 + 1 * Real.exp (-2 * 1 * x) := fun x ↦ by positivity
  have hsmooth : ContDiff ℝ ⊤ Ftilde := by
    have hden_smooth : ContDiff ℝ ⊤ (fun x : ℝ ↦ 1 + 1 * Real.exp (-2 * 1 * x)) := by fun_prop
    have hquot_smooth : ContDiff ℝ ⊤ (fun x : ℝ ↦ 1 / (1 + 1 * Real.exp (-2 * 1 * x))) :=
      contDiff_const.div hden_smooth fun x ↦ (hden_pos x).ne'
    have hne : ∀ x : ℝ, 1 / (1 + 1 * Real.exp (-2 * 1 * x)) ≠ 0 := fun x ↦
      (one_div_pos.mpr (hden_pos x)).ne'
    rw [show Ftilde = fun x ↦ (1 / (1 + 1 * Real.exp (-2 * 1 * x))) ^ (1 / (2 : ℝ)) from rfl]
    convert hquot_smooth.rpow_const_of_ne (p := 1 / 2) hne
  have hpos : ∀ x, 0 < Ftilde x := fun x ↦ richardsLogisticFn_pos (hden_pos x)
  have hode : ∀ x, deriv Ftilde x = 1 * (1 - Ftilde x ^ (2 : ℝ)) * Ftilde x := fun x ↦
    deriv_richardsLogisticFn_of_nonneg (by norm_num) (by norm_num)
  have hF0_sq : Ftilde 0 ^ (2 : ℝ) = 1 / 2 := by
    change richardsLogisticFn 2 1 1 0 ^ (2 : ℝ) = 1 / 2
    rw [richardsLogisticFn_rpow (by norm_num) (hden_pos 0)]
    norm_num
  have hY0 : (Ftilde 0) ^ (-(2 : ℝ)) = 2 := by
    rw [Real.rpow_neg (hpos 0).le, hF0_sq]
    norm_num
  have hdiff0 : DifferentiableAt ℝ Ftilde 0 := (hsmooth.differentiable (by simp)) 0
  have hY_deriv : deriv (fun y ↦ (Ftilde y) ^ (-(2 : ℝ))) 0 = -2 := by
    have hlin := (richardsLogistic_linearize hdiff0 (hpos 0) (hode 0)).2
    rw [hlin, hY0]
    norm_num
  have hY_ne :
      deriv (fun y ↦ (Ftilde y) ^ (-(2 : ℝ))) 0 ≠ -(1 / 2) * ((Ftilde 0) ^ (-(2 : ℝ)) - 1) := by
    rw [hY_deriv, hY0]
    norm_num
  have hY'_deriv : deriv (fun y ↦ (Ftilde y)⁻¹) 0 = -Ftilde 0 := by
    have hinv : HasDerivAt (fun y ↦ (Ftilde y)⁻¹) (-(deriv Ftilde 0) / (Ftilde 0) ^ 2) 0 :=
      hdiff0.hasDerivAt.inv (hpos 0).ne'
    rw [hinv.deriv, hode 0, hF0_sq]
    have hF0_nat_sq : Ftilde 0 ^ (2 : ℕ) = 1 / 2 := by
      simpa only [Real.rpow_two] using hF0_sq
    rw [hF0_nat_sq]
    ring
  have hY'_ne : deriv (fun y ↦ (Ftilde y)⁻¹) 0 ≠ -(1 / 2) * ((Ftilde 0)⁻¹ - 1) := by
    intro heq
    rw [hY'_deriv] at heq
    have hF0_ne : Ftilde 0 ≠ 0 := (hpos 0).ne'
    have hF0_nat_sq : Ftilde 0 ^ (2 : ℕ) = 1 / 2 := by
      simpa only [Real.rpow_two] using hF0_sq
    have hsq_eq : -(Ftilde 0) * (2 * Ftilde 0) = (-(1 / 2) * ((Ftilde 0)⁻¹ - 1)) * (2 * Ftilde 0) :=
      congrArg (· * (2 * Ftilde 0)) heq
    have hlin_rel : -2 * Ftilde 0 ^ (2 : ℕ) = -(1 - Ftilde 0) := by
      calc
        -2 * Ftilde 0 ^ (2 : ℕ) = -(Ftilde 0) * (2 * Ftilde 0) := by ring
        _ = -(1 / 2) * ((Ftilde 0)⁻¹ - 1) * (2 * Ftilde 0) := hsq_eq
        _ = -(1 - Ftilde 0) := by field_simp
    rw [hF0_nat_sq] at hlin_rel
    have hF0_val : Ftilde 0 = 0 := by linarith
    exact hF0_ne hF0_val
  exact ⟨hsmooth, hpos, hode, hY_ne, hY'_ne⟩

/-! ### 3. Fisher-type reaction-diffusion travelling waves -/

/-- Travelling-wave ansatz $f(x, t) = A \left(\tilde{F}(k(x - V t))\right)^2$ built from
Richards' higher-order generalized logistic function $\tilde{F} = \mathrm{richardsLogisticFn}$. -/
def fisherTravellingWave (A n μ r k V x t : ℝ) : ℝ :=
  A * (richardsLogisticFn n μ r (k * (x - V * t))) ^ 2

/-- Function-level unfolding of `fisherTravellingWave`. -/
theorem fisherTravellingWave_def (A n μ r k V : ℝ) :
    fisherTravellingWave A n μ r k V =
      fun x t ↦ A * (richardsLogisticFn n μ r (k * (x - V * t))) ^ 2 :=
  rfl

@[simp, grind =]
theorem fisherTravellingWave_apply (A n μ r k V x t : ℝ) :
    fisherTravellingWave A n μ r k V x t =
      A * (richardsLogisticFn n μ r (k * (x - V * t))) ^ 2 :=
  rfl

/-- Quadratic Fisher travelling-wave ansatz
$f(x, t) = A \left(\frac{1}{1 + e^{-k(x - V t)}}\right)^2$. -/
def fisherQuadWave (A k V x t : ℝ) : ℝ :=
  A * (1 / (1 + Real.exp (-k * (x - V * t)))) ^ 2

/-- Function-level unfolding of `fisherQuadWave`. -/
theorem fisherQuadWave_def (A k V : ℝ) :
    fisherQuadWave A k V = fun x t ↦ A * (1 / (1 + Real.exp (-k * (x - V * t)))) ^ 2 :=
  rfl

@[simp, grind =]
theorem fisherQuadWave_apply (A k V x t : ℝ) :
    fisherQuadWave A k V x t = A * (1 / (1 + Real.exp (-k * (x - V * t)))) ^ 2 :=
  rfl

/-- `fisherQuadWave A k V` coincides with `fisherTravellingWave A 1 1 1 k V`. -/
theorem fisherQuadWave_eq_fisherTravellingWave (A k V x t : ℝ) :
    fisherQuadWave A k V x t = fisherTravellingWave A 1 1 1 k V x t := by
  rw [fisherQuadWave_apply, fisherTravellingWave_apply, richardsLogisticFn_apply]
  have hexp : -1 * 1 * (k * (x - V * t)) = -k * (x - V * t) := by ring
  rw [hexp, one_div_one, Real.rpow_one, one_mul]

private lemma fisherTravellingWave_operator_eq {A n μ r k V lam x t : ℝ} (hμ : 0 ≤ μ)
    (hn : n ≠ 0) :
    let F := richardsLogisticFn n μ r
    let ξ := k * (x - V * t)
    let p := F ξ ^ n
    let q := F ξ
    deriv (fun s ↦ fisherTravellingWave A n μ r k V x s) t -
        lam * deriv (fun y ↦ deriv (fun z ↦ fisherTravellingWave A n μ r k V z t) y) x =
      A * q ^ 2 *
        ((-2 * r * k * V - 4 * lam * k ^ 2 * r ^ 2) +
          (2 * r * k * V + 2 * lam * k ^ 2 * r ^ 2 * (n + 4)) * p -
          (2 * lam * k ^ 2 * r ^ 2 * (n + 2)) * p ^ 2) := by
  have hden_pos : ∀ u : ℝ, 0 < 1 + μ * Real.exp (-n * r * u) := fun u ↦ by positivity
  have hF_pos : ∀ u : ℝ, 0 < richardsLogisticFn n μ r u := fun u ↦
    richardsLogisticFn_pos (hden_pos u)
  have hF_deriv :
      ∀ u : ℝ, HasDerivAt (richardsLogisticFn n μ r)
        (r * (1 - richardsLogisticFn n μ r u ^ n) * richardsLogisticFn n μ r u) u := fun u ↦
    hasDerivAt_richardsLogisticFn hn (hden_pos u)
  have hg_deriv :
      ∀ u : ℝ, HasDerivAt (fun v ↦ (richardsLogisticFn n μ r v) ^ 2)
        (2 * r * (1 - richardsLogisticFn n μ r u ^ n) * (richardsLogisticFn n μ r u) ^ 2) u := by
    intro u
    have hsq := (hF_deriv u).pow 2
    refine hsq.congr_deriv ?_
    ring
  have hp_deriv :
      ∀ u : ℝ, HasDerivAt (fun v ↦ richardsLogisticFn n μ r v ^ n)
        (n * r * (1 - richardsLogisticFn n μ r u ^ n) * richardsLogisticFn n μ r u ^ n) u := by
    intro u
    have hrp := (hF_deriv u).rpow_const (p := n) (Or.inl (hF_pos u).ne')
    refine hrp.congr_deriv ?_
    rw [Real.rpow_sub (hF_pos u), Real.rpow_one]
    have hFu : richardsLogisticFn n μ r u ≠ 0 := (hF_pos u).ne'
    field_simp
  have hg2_deriv :
      ∀ u : ℝ, HasDerivAt
        (fun v ↦ 2 * r * (1 - richardsLogisticFn n μ r v ^ n) * (richardsLogisticFn n μ r v) ^ 2)
        (2 * r ^ 2 * (1 - richardsLogisticFn n μ r u ^ n) *
            (2 - (n + 2) * richardsLogisticFn n μ r u ^ n) *
          (richardsLogisticFn n μ r u) ^ 2) u := by
    intro u
    have hfactor :
        HasDerivAt (fun v ↦ 2 * r * (1 - richardsLogisticFn n μ r v ^ n))
          (2 * r * -(n * r * (1 - richardsLogisticFn n μ r u ^ n) *
            richardsLogisticFn n μ r u ^ n)) u :=
      ((hp_deriv u).const_sub 1).const_mul (2 * r)
    refine (hfactor.mul (hg_deriv u)).congr_deriv ?_
    ring
  have ht_deriv :
      HasDerivAt (fun s ↦ fisherTravellingWave A n μ r k V x s)
        (A * (2 * r * (1 - richardsLogisticFn n μ r (k * (x - V * t)) ^ n) *
          (richardsLogisticFn n μ r (k * (x - V * t))) ^ 2 * (-k * V))) t := by
    have hlin : HasDerivAt (fun s ↦ k * (x - V * s)) (-k * V) t := by
      have h1 : HasDerivAt (fun s ↦ x - V * s) (-V) t := by
        simpa only [zero_sub, mul_one] using ((hasDerivAt_id' t).const_mul V).const_sub x
      simpa only [mul_neg, neg_mul] using h1.const_mul k
    have hcomp := ((hg_deriv (k * (x - V * t))).comp t hlin).const_mul A
    simpa only [fisherTravellingWave_def, Function.comp_def] using hcomp
  have hx1_deriv :
      ∀ y : ℝ, HasDerivAt (fun z ↦ fisherTravellingWave A n μ r k V z t)
        (A * (2 * r * (1 - richardsLogisticFn n μ r (k * (y - V * t)) ^ n) *
          (richardsLogisticFn n μ r (k * (y - V * t))) ^ 2 * k)) y := by
    intro y
    have hlin : HasDerivAt (fun z ↦ k * (z - V * t)) k y := by
      have h1 : HasDerivAt (fun z ↦ z - V * t) 1 y := (hasDerivAt_id' y).sub_const (V * t)
      simpa only [mul_one] using h1.const_mul k
    have hcomp := ((hg_deriv (k * (y - V * t))).comp y hlin).const_mul A
    simpa only [fisherTravellingWave_def, Function.comp_def] using hcomp
  have hx1_eq :
      (fun y ↦ deriv (fun z ↦ fisherTravellingWave A n μ r k V z t) y) =
        fun y ↦ A * (2 * r * (1 - richardsLogisticFn n μ r (k * (y - V * t)) ^ n) *
          (richardsLogisticFn n μ r (k * (y - V * t))) ^ 2 * k) := by
    ext y
    exact (hx1_deriv y).deriv
  have hx2_deriv :
      HasDerivAt (fun y ↦ deriv (fun z ↦ fisherTravellingWave A n μ r k V z t) y)
        (A * ((2 * r ^ 2 * (1 - richardsLogisticFn n μ r (k * (x - V * t)) ^ n) *
            (2 - (n + 2) * richardsLogisticFn n μ r (k * (x - V * t)) ^ n) *
          (richardsLogisticFn n μ r (k * (x - V * t))) ^ 2 * k) * k)) x := by
    rw [hx1_eq]
    have hlin : HasDerivAt (fun y ↦ k * (y - V * t)) k x := by
      have h1 : HasDerivAt (fun y ↦ y - V * t) 1 x := (hasDerivAt_id' x).sub_const (V * t)
      simpa only [mul_one] using h1.const_mul k
    exact (((hg2_deriv (k * (x - V * t))).comp x hlin).mul_const k).const_mul A
  rw [ht_deriv.deriv, hx2_deriv.deriv]
  dsimp only
  ring

/-- Travelling-wave solution of the generalized Fisher reaction-diffusion equation
$\frac{\partial f}{\partial t} - \lambda \frac{\partial^2 f}{\partial x^2} = f (1 - f^n)$
with $A = 1$, $k^2 = \frac{1}{2 \lambda r^2 (n + 2)}$, and $V = -\lambda r (n + 4) k$. -/
theorem fisherTravellingWave_pde {n μ r k V lam : ℝ} (hμ : 0 ≤ μ) (hn : n ≠ 0)
    (hn2 : n + 2 ≠ 0) (hlam : lam ≠ 0) (hr : r ≠ 0)
    (hk : k ^ 2 = 1 / (2 * lam * r ^ 2 * (n + 2))) (hV : V = -lam * r * (n + 4) * k)
    (x t : ℝ) :
    let f := fisherTravellingWave 1 n μ r k V
    deriv (fun s ↦ f x s) t - lam * deriv (fun y ↦ deriv (fun z ↦ f z t) y) x =
      f x t * (1 - f x t ^ n) := by
  intro f
  have h_op := fisherTravellingWave_operator_eq (A := 1) (n := n) (μ := μ) (r := r) (k := k)
    (V := V) (lam := lam) (x := x) (t := t) hμ hn
  change deriv (fun s ↦ f x s) t - lam * deriv (fun y ↦ deriv (fun z ↦ f z t) y) x = _ at h_op
  rw [h_op]
  set F := richardsLogisticFn n μ r
  set ξ := k * (x - V * t)
  have hden_pos : 0 < 1 + μ * Real.exp (-n * r * ξ) := by positivity
  have hF_pos : 0 < F ξ := richardsLogisticFn_pos hden_pos
  have hf_pow : f x t ^ n = (F ξ ^ n) ^ 2 := by
    change (1 * (F ξ) ^ 2) ^ n = (F ξ ^ n) ^ 2
    rw [one_mul, ← Real.rpow_natCast (F ξ) 2, ← Real.rpow_mul hF_pos.le,
      mul_comm ((2 : ℕ) : ℝ) n, Real.rpow_mul hF_pos.le, Real.rpow_natCast]
  have hf_val : f x t = 1 * (F ξ) ^ 2 := rfl
  rw [hf_pow, hf_val]
  have hdisp : 2 * lam * k ^ 2 * r ^ 2 * (n + 2) = 1 := by
    rw [hk]
    field_simp
  have hcoef1 : -2 * r * k * V - 4 * lam * k ^ 2 * r ^ 2 = 1 := by
    rw [hV]
    calc
      -2 * r * k * (-lam * r * (n + 4) * k) - 4 * lam * k ^ 2 * r ^ 2
        = 2 * lam * k ^ 2 * r ^ 2 * (n + 2) := by ring
      _ = 1 := hdisp
  have hcoef2 : 2 * r * k * V + 2 * lam * k ^ 2 * r ^ 2 * (n + 4) = 0 := by
    rw [hV]
    ring
  rw [hcoef1, hcoef2, hdisp]
  ring

/-- Repaired travelling-wave solution of the quadratic Fisher reaction-diffusion equation
$\frac{\partial f}{\partial t} - \alpha \frac{\partial^2 f}{\partial x^2} = \mu f (1 - f)$
with unit prefactor $A = 1$, $k^2 = \frac{\mu}{6 \alpha}$, and $V = -5 \alpha k$. -/
theorem fisherQuadWave_pde {α μ k V : ℝ} (hα : α ≠ 0) (hμ : μ ≠ 0)
    (hk : k ^ 2 = μ / (6 * α)) (hV : V = -5 * α * k) (x t : ℝ) :
    let f := fisherQuadWave 1 k V
    deriv (fun s ↦ f x s) t - α * deriv (fun y ↦ deriv (fun z ↦ f z t) y) x =
      μ * f x t * (1 - f x t) := by
  intro f
  have hf_eq : f = fisherTravellingWave 1 1 1 1 k V := by
    ext x' t'
    exact fisherQuadWave_eq_fisherTravellingWave 1 k V x' t'
  have h_op := fisherTravellingWave_operator_eq (A := 1) (n := 1) (μ := 1) (r := 1) (k := k)
    (V := V) (lam := α) (x := x) (t := t) zero_le_one one_ne_zero
  rw [← hf_eq] at h_op
  rw [h_op]
  set F := richardsLogisticFn 1 1 1
  set ξ := k * (x - V * t)
  have hf_val : f x t = 1 * (F ξ) ^ 2 := by
    rw [hf_eq, fisherTravellingWave_apply]
  rw [hf_val]
  have h6 : 6 * α * k ^ 2 = μ := by
    rw [hk]
    field_simp
  have hF_pow1 : F ξ ^ (1 : ℝ) = F ξ := Real.rpow_one _
  rw [hF_pow1, hV]
  calc
    1 * F ξ ^ 2 *
        ((-2 * 1 * k * (-5 * α * k) - 4 * α * k ^ 2 * 1 ^ 2) +
          (2 * 1 * k * (-5 * α * k) + 2 * α * k ^ 2 * 1 ^ 2 * (1 + 4)) * F ξ -
          2 * α * k ^ 2 * 1 ^ 2 * (1 + 2) * F ξ ^ 2)
      = (6 * α * k ^ 2) * F ξ ^ 2 * (1 - F ξ ^ 2) := by ring
    _ = μ * (1 * F ξ ^ 2) * (1 - 1 * F ξ ^ 2) := by rw [h6]; ring

/-- Explicit square-root dispersion-relation corollary for `fisherQuadWave_pde`: for $\alpha \ne 0$,
$\mu \ne 0$, $\mu / \alpha > 0$, $k = \pm \sqrt{\mu / (6\alpha)}$, and $V = -5 \alpha k$,
$f(x, t) = \left(1 + e^{-k(x - V t)}\right)^{-2}$ solves
$\partial_t f - \alpha \partial_{xx} f = \mu f (1 - f)$. -/
theorem fisherQuadWave_pde_of_sqrt {α μ k V : ℝ} (hα : α ≠ 0) (hμ : μ ≠ 0)
    (hpos : 0 < μ / α) (hk : k = Real.sqrt (μ / (6 * α)) ∨ k = -Real.sqrt (μ / (6 * α)))
    (hV : V = -5 * α * k) (x t : ℝ) :
    let f := fisherQuadWave 1 k V
    deriv (fun s ↦ f x s) t - α * deriv (fun y ↦ deriv (fun z ↦ f z t) y) x =
      μ * f x t * (1 - f x t) := by
  have hnonneg : 0 ≤ μ / (6 * α) := by
    have hdiv : μ / (6 * α) = (μ / α) / 6 := by ring
    rw [hdiv]
    positivity
  have hksq : k ^ 2 = μ / (6 * α) := by
    rcases hk with rfl | rfl
    · exact Real.sq_sqrt hnonneg
    · rw [neg_sq]
      exact Real.sq_sqrt hnonneg
  exact fisherQuadWave_pde hα hμ hksq hV x t

/-- Counterexample showing that for $\alpha = 1$, $\mu = 24$, and $k = 2 = \sqrt{\mu / (6\alpha)}$:
(i) with the source prefactor $A = 1 / k^2$, both velocity signs $V = -5 \alpha k$ and
$V = 5 \alpha k$ fail the quadratic Fisher PDE at $(0, 0)$; and
(ii) even with the corrected unit prefactor $A = 1$, the positive velocity branch $V = 5 \alpha k$
fails the quadratic Fisher PDE at $(0, 0)$. -/
theorem not_fisherQuadWave_paper_prefactor_or_sign :
    let α : ℝ := 1
    let μ : ℝ := 24
    let k : ℝ := 2
    k = Real.sqrt (μ / (6 * α)) ∧
      (let f₁ := fisherQuadWave (1 / k ^ 2) k (-5 * α * k)
       deriv (fun s ↦ f₁ 0 s) 0 - α * deriv (fun y ↦ deriv (fun z ↦ f₁ z 0) y) 0 ≠
         μ * f₁ 0 0 * (1 - f₁ 0 0)) ∧
      (let f₂ := fisherQuadWave (1 / k ^ 2) k (5 * α * k)
       deriv (fun s ↦ f₂ 0 s) 0 - α * deriv (fun y ↦ deriv (fun z ↦ f₂ z 0) y) 0 ≠
         μ * f₂ 0 0 * (1 - f₂ 0 0)) ∧
      (let f₃ := fisherQuadWave 1 k (5 * α * k)
       deriv (fun s ↦ f₃ 0 s) 0 - α * deriv (fun y ↦ deriv (fun z ↦ f₃ z 0) y) 0 ≠
         μ * f₃ 0 0 * (1 - f₃ 0 0)) := by
  have hk_eq : (2 : ℝ) = Real.sqrt (24 / (6 * 1)) := by
    have h4 : (24 : ℝ) / (6 * 1) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hF0 : richardsLogisticFn 1 1 1 (2 * (0 - (-5 * 1 * 2) * 0)) = 1 / 2 := by
    rw [richardsLogisticFn_apply]
    norm_num
  have hF0' : richardsLogisticFn 1 1 1 (2 * (0 - (5 * 1 * 2) * 0)) = 1 / 2 := by
    rw [richardsLogisticFn_apply]
    norm_num
  have eval_at_zero (A V : ℝ) :
      let f := fisherQuadWave A 2 V
      deriv (fun s ↦ f 0 s) 0 - 1 * deriv (fun y ↦ deriv (fun z ↦ f z 0) y) 0 -
          24 * f 0 0 * (1 - f 0 0) =
        A * (-V / 2 - 1 / 2 - 6 * (1 - A / 4)) := by
    intro f
    have hf_eq : f = fisherTravellingWave A 1 1 1 2 V := by
      ext x' t'
      exact fisherQuadWave_eq_fisherTravellingWave A 2 V x' t'
    have h_op := fisherTravellingWave_operator_eq (A := A) (n := 1) (μ := 1) (r := 1) (k := 2)
      (V := V) (lam := 1) (x := 0) (t := 0) zero_le_one one_ne_zero
    rw [← hf_eq] at h_op
    have hF_val : richardsLogisticFn 1 1 1 (2 * (0 - V * 0)) = 1 / 2 := by
      rw [richardsLogisticFn_apply]
      norm_num
    have hf00 : f 0 0 = A / 4 := by
      rw [hf_eq, fisherTravellingWave_apply, hF_val]
      ring
    rw [h_op, hF_val, Real.rpow_one, hf00]
    ring
  refine ⟨hk_eq, ?_, ?_, ?_⟩
  · intro f₁ heq
    have hdiff := eval_at_zero (1 / (2 : ℝ) ^ 2) (-5 * 1 * 2)
    have h0 :
        deriv (fun s ↦ f₁ 0 s) 0 - 1 * deriv (fun y ↦ deriv (fun z ↦ f₁ z 0) y) 0 -
            24 * f₁ 0 0 * (1 - f₁ 0 0) = 0 :=
      sub_eq_zero.mpr heq
    change
        deriv (fun s ↦ fisherQuadWave (1 / (2 : ℝ) ^ 2) 2 (-5 * 1 * 2) 0 s) 0 -
            1 * deriv (fun y ↦ deriv (fun z ↦
              fisherQuadWave (1 / (2 : ℝ) ^ 2) 2 (-5 * 1 * 2) z 0) y) 0 -
            24 * fisherQuadWave (1 / (2 : ℝ) ^ 2) 2 (-5 * 1 * 2) 0 0 *
              (1 - fisherQuadWave (1 / (2 : ℝ) ^ 2) 2 (-5 * 1 * 2) 0 0) = 0 at h0
    rw [hdiff] at h0
    norm_num at h0
  · intro f₂ heq
    have hdiff := eval_at_zero (1 / (2 : ℝ) ^ 2) (5 * 1 * 2)
    have h0 :
        deriv (fun s ↦ f₂ 0 s) 0 - 1 * deriv (fun y ↦ deriv (fun z ↦ f₂ z 0) y) 0 -
            24 * f₂ 0 0 * (1 - f₂ 0 0) = 0 :=
      sub_eq_zero.mpr heq
    change
        deriv (fun s ↦ fisherQuadWave (1 / (2 : ℝ) ^ 2) 2 (5 * 1 * 2) 0 s) 0 -
            1 * deriv (fun y ↦ deriv (fun z ↦
              fisherQuadWave (1 / (2 : ℝ) ^ 2) 2 (5 * 1 * 2) z 0) y) 0 -
            24 * fisherQuadWave (1 / (2 : ℝ) ^ 2) 2 (5 * 1 * 2) 0 0 *
              (1 - fisherQuadWave (1 / (2 : ℝ) ^ 2) 2 (5 * 1 * 2) 0 0) = 0 at h0
    rw [hdiff] at h0
    norm_num at h0
  · intro f₃ heq
    have hdiff := eval_at_zero 1 (5 * 1 * 2)
    have h0 :
        deriv (fun s ↦ f₃ 0 s) 0 - 1 * deriv (fun y ↦ deriv (fun z ↦ f₃ z 0) y) 0 -
            24 * f₃ 0 0 * (1 - f₃ 0 0) = 0 :=
      sub_eq_zero.mpr heq
    change
        deriv (fun s ↦ fisherQuadWave 1 2 (5 * 1 * 2) 0 s) 0 -
            1 * deriv (fun y ↦ deriv (fun z ↦ fisherQuadWave 1 2 (5 * 1 * 2) z 0) y) 0 -
            24 * fisherQuadWave 1 2 (5 * 1 * 2) 0 0 *
              (1 - fisherQuadWave 1 2 (5 * 1 * 2) 0 0) = 0 at h0
    rw [hdiff] at h0
    norm_num at h0

/-! ### 4. High-gain Free Electron Laser (FEL) third-order ODE and logistic reduction -/

/-- The third-order linear Free Electron Laser (FEL) differential operator
$\widehat{F}_L a(\tau) = (\partial_\tau^3 + 2 i \nu \partial_\tau^2 - \nu^2 \partial_\tau)
a(\tau)$ with detuning parameter $\nu \in \mathbb{R}$. -/
def felLinearOp (ν : ℝ) (a : ℝ → ℂ) (τ : ℝ) : ℂ :=
  iteratedDeriv 3 a τ + (2 * Complex.I * ν) * iteratedDeriv 2 a τ - ((ν : ℂ) ^ 2) * deriv a τ

/-- Pointwise unfolding of `felLinearOp`. -/
theorem felLinearOp_def (ν : ℝ) (a : ℝ → ℂ) (τ : ℝ) :
    felLinearOp ν a τ =
      iteratedDeriv 3 a τ + (2 * Complex.I * ν) * iteratedDeriv 2 a τ -
        ((ν : ℂ) ^ 2) * deriv a τ :=
  rfl

@[simp, grind =]
theorem felLinearOp_apply (ν : ℝ) (a : ℝ → ℂ) (τ : ℝ) :
    felLinearOp ν a τ =
      iteratedDeriv 3 a τ + (2 * Complex.I * ν) * iteratedDeriv 2 a τ -
        ((ν : ℂ) ^ 2) * deriv a τ :=
  rfl

/-- Logistic-type laser field complex amplitude
$l(\tau) = l_0 \frac{a(\tau)}{1 + \frac{l_0}{|l_F|}(a(\tau) - 1)}$. -/
def felLogisticFn (l₀ : ℂ) (lF : ℝ) (a : ℝ → ℂ) (τ : ℝ) : ℂ :=
  l₀ * a τ / (1 + (l₀ / |lF|) * (a τ - 1))

/-- Function-level unfolding of `felLogisticFn`. -/
theorem felLogisticFn_def (l₀ : ℂ) (lF : ℝ) (a : ℝ → ℂ) :
    felLogisticFn l₀ lF a = fun τ ↦ l₀ * a τ / (1 + (l₀ / |lF|) * (a τ - 1)) :=
  rfl

@[simp, grind =]
theorem felLogisticFn_apply (l₀ : ℂ) (lF : ℝ) (a : ℝ → ℂ) (τ : ℝ) :
    felLogisticFn l₀ lF a τ = l₀ * a τ / (1 + (l₀ / |lF|) * (a τ - 1)) :=
  rfl

/-- Normalized FEL logistic amplitude $\tilde{l}(\tau) = l(\tau) / l_F$. -/
def felNormLogisticFn (l₀ : ℂ) (lF : ℝ) (a : ℝ → ℂ) (τ : ℝ) : ℂ :=
  felLogisticFn l₀ lF a τ / lF

/-- Function-level unfolding of `felNormLogisticFn`. -/
theorem felNormLogisticFn_def (l₀ : ℂ) (lF : ℝ) (a : ℝ → ℂ) :
    felNormLogisticFn l₀ lF a = fun τ ↦ felLogisticFn l₀ lF a τ / lF :=
  rfl

@[simp, grind =]
theorem felNormLogisticFn_apply (l₀ : ℂ) (lF : ℝ) (a : ℝ → ℂ) (τ : ℝ) :
    felNormLogisticFn l₀ lF a τ = felLogisticFn l₀ lF a τ / lF :=
  rfl

/-- Auxiliary amplitude constant $A = \frac{1}{\tilde{l}_0} - 1 = (l_0 / l_F)^{-1} - 1$. -/
def felAmpConst (l₀ : ℂ) (lF : ℝ) : ℂ :=
  (l₀ / lF)⁻¹ - 1

/-- Explicit formula for `felAmpConst`. -/
theorem felAmpConst_def (l₀ : ℂ) (lF : ℝ) :
    felAmpConst l₀ lF = (l₀ / lF)⁻¹ - 1 :=
  rfl

@[simp, grind =]
theorem felAmpConst_apply (l₀ : ℂ) (lF : ℝ) :
    felAmpConst l₀ lF = (l₀ / lF)⁻¹ - 1 :=
  rfl

/-- Logarithmic-derivative coefficient $f(\tilde{l})(\tau) = \frac{\tilde{l}'(\tau)}
{1 - \tilde{l}(\tau)}$ appearing in the nonlinear third-order FEL logistic ODE. -/
def felLogCoeff (ltilde : ℝ → ℂ) (τ : ℝ) : ℂ :=
  deriv ltilde τ / (1 - ltilde τ)

/-- Function-level unfolding of `felLogCoeff`. -/
theorem felLogCoeff_def (ltilde : ℝ → ℂ) :
    felLogCoeff ltilde = fun τ ↦ deriv ltilde τ / (1 - ltilde τ) :=
  rfl

@[simp, grind =]
theorem felLogCoeff_apply (ltilde : ℝ → ℂ) (τ : ℝ) :
    felLogCoeff ltilde τ = deriv ltilde τ / (1 - ltilde τ) :=
  rfl

/-- At $\tau = 0$, when $a(0) = 1$, the FEL logistic amplitude equals $l_0$. -/
theorem felLogisticFn_zero (l₀ : ℂ) (lF : ℝ) {a : ℝ → ℂ} (ha : a 0 = 1) :
    felLogisticFn l₀ lF a 0 = l₀ := by
  simp [felLogisticFn_apply, ha]

/-- Algebraic inversion $a(\tau) = A \frac{\tilde{l}(\tau)}{1 - \tilde{l}(\tau)}$ with
$1 - \tilde{l}(\tau) \ne 0$, valid for $l_F > 0$, $l_0 \ne 0$, $l_0 \ne l_F$, and
$1 + \frac{l_0}{|l_F|}(a(\tau) - 1) \ne 0$. -/
theorem felAmpConst_mul_div_eq {l₀ : ℂ} {lF : ℝ} {a : ℝ → ℂ} {τ : ℝ} (hlF : 0 < lF)
    (hl₀ : l₀ ≠ 0) (hl₀F : l₀ ≠ (lF : ℂ))
    (hden : 1 + (l₀ / |lF|) * (a τ - 1) ≠ 0) :
    felNormLogisticFn l₀ lF a τ ≠ 1 ∧
      a τ =
        felAmpConst l₀ lF * (felNormLogisticFn l₀ lF a τ / (1 - felNormLogisticFn l₀ lF a τ)) := by
  have hlFc : (lF : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlF.ne'
  have habs : ((|lF| : ℝ) : ℂ) = (lF : ℂ) := by rw [abs_of_pos hlF]
  set q : ℂ := l₀ / lF
  set D : ℂ := 1 + q * (a τ - 1)
  have hq_ne : q ≠ 0 := div_ne_zero hl₀ hlFc
  have hq1_ne : 1 - q ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm ((div_eq_one_iff_eq hlFc).not.mpr hl₀F))
  have hD_ne : D ≠ 0 := by simpa only [D, q, habs] using hden
  have hl_eq : felNormLogisticFn l₀ lF a τ = q * a τ / D := by
    rw [felNormLogisticFn_apply, felLogisticFn_apply, habs]
    change l₀ * a τ / D / lF = q * a τ / D
    rw [div_right_comm, mul_div_right_comm]
  have h1sub : 1 - felNormLogisticFn l₀ lF a τ = (1 - q) / D := by
    rw [hl_eq]
    field_simp
    ring
  have hltilde_ne : felNormLogisticFn l₀ lF a τ ≠ 1 := by
    intro heq
    have hzero : 1 - felNormLogisticFn l₀ lF a τ = 0 := sub_eq_zero.mpr heq.symm
    rw [h1sub, div_eq_zero_iff] at hzero
    exact hzero.elim hq1_ne hD_ne
  refine ⟨hltilde_ne, ?_⟩
  rw [felAmpConst_apply, h1sub, hl_eq]
  change a τ = (q⁻¹ - 1) * (q * a τ / D / ((1 - q) / D))
  field_simp

/-- When $\tilde{l}$ is differentiable at $\tau$ and $\tilde{l}(\tau) - 1 \in \mathrm{slitPlane}$,
`felLogCoeff ltilde τ` agrees with $-\frac{d}{d\tau}\ln(\tilde{l}(\tau) - 1)$. -/
theorem felLogCoeff_eq_neg_deriv_log {ltilde : ℝ → ℂ} {τ : ℝ}
    (hdiff : DifferentiableAt ℝ ltilde τ) (hslit : ltilde τ - 1 ∈ Complex.slitPlane) :
    felLogCoeff ltilde τ = -deriv (fun t ↦ Complex.log (ltilde t - 1)) τ := by
  have hlog :
      HasDerivAt (fun t ↦ Complex.log (ltilde t - 1)) (deriv ltilde τ / (ltilde τ - 1)) τ :=
    (hdiff.hasDerivAt.sub_const 1).clog_real hslit
  rw [hlog.deriv, felLogCoeff_apply, ← div_neg, neg_sub]

/-- When $\tilde{l}$ is differentiable at $\tau$ and $1 - \tilde{l}(\tau) \in \mathrm{slitPlane}$,
`felLogCoeff ltilde τ` agrees with $-\frac{d}{d\tau}\ln(1 - \tilde{l}(\tau))$. -/
theorem felLogCoeff_eq_neg_deriv_log_one_sub {ltilde : ℝ → ℂ} {τ : ℝ}
    (hdiff : DifferentiableAt ℝ ltilde τ) (hslit : 1 - ltilde τ ∈ Complex.slitPlane) :
    felLogCoeff ltilde τ = -deriv (fun t ↦ Complex.log (1 - ltilde t)) τ := by
  have h1sub : HasDerivAt (fun t ↦ 1 - ltilde t) (-deriv ltilde τ) τ := by
    simpa only [zero_sub] using (hasDerivAt_const τ (1 : ℂ)).fun_sub hdiff.hasDerivAt
  have hlog :
      HasDerivAt (fun t ↦ Complex.log (1 - ltilde t)) (-deriv ltilde τ / (1 - ltilde τ)) τ :=
    h1sub.clog_real hslit
  rw [hlog.deriv, felLogCoeff_apply, neg_div, neg_neg]

private lemma felAmpConst_ne_zero {l₀ : ℂ} {lF : ℝ} (hlF : 0 < lF) (hl₀F : l₀ ≠ (lF : ℂ)) :
    felAmpConst l₀ lF ≠ 0 := by
  have hlFc : (lF : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlF.ne'
  have hdiv_ne : l₀ / (lF : ℂ) ≠ 1 := (div_eq_one_iff_eq hlFc).not.mpr hl₀F
  have hinv_ne : (l₀ / (lF : ℂ))⁻¹ ≠ 1 := by
    intro h
    apply hdiv_ne
    simpa only [inv_inv, inv_one] using congrArg Inv.inv h
  rw [felAmpConst_apply]
  exact sub_ne_zero.mpr hinv_ne

private lemma contDiffAt_felNormLogisticFn {l₀ : ℂ} {lF : ℝ} {a : ℝ → ℂ} {τ : ℝ}
    (ha : ContDiffAt ℝ 3 a τ) (hden : 1 + (l₀ / |lF|) * (a τ - 1) ≠ 0) :
    ContDiffAt ℝ 3 (felNormLogisticFn l₀ lF a) τ := by
  have hnum : ContDiffAt ℝ 3 (fun t ↦ l₀ * a t) τ := contDiffAt_const.mul ha
  have hden_smooth : ContDiffAt ℝ 3 (fun t ↦ 1 + (l₀ / |lF|) * (a t - 1)) τ :=
    contDiffAt_const.add (contDiffAt_const.mul (ha.sub contDiffAt_const))
  have h1 : ContDiffAt ℝ 3 (fun t ↦ l₀ * a t * (1 + (l₀ / |lF|) * (a t - 1))⁻¹) τ :=
    hnum.mul (hden_smooth.fun_inv hden)
  have h2 :
      ContDiffAt ℝ 3 (fun t ↦ l₀ * a t * (1 + (l₀ / |lF|) * (a t - 1))⁻¹ * (lF : ℂ)⁻¹) τ :=
    h1.mul contDiffAt_const
  simpa only [felNormLogisticFn_def, felLogisticFn_def, div_eq_mul_inv] using h2

private lemma iteratedDeriv_eq_of_eventuallyEq {f g : ℝ → ℂ} {τ : ℝ} (n : ℕ)
    (h : f =ᶠ[𝓝 τ] g) : iteratedDeriv n f τ = iteratedDeriv n g τ := by
  have h0 : f τ = g τ := h.self_of_nhds
  simp only [← iteratedDerivWithin_univ]
  rw [← nhdsWithin_univ] at h
  exact h.iteratedDerivWithin_eq h0

private lemma iteratedDeriv_const_mul_sub_const {A : ℂ} (w : ℝ → ℂ) (τ : ℝ) :
    deriv (fun t ↦ A * (w t - 1)) τ = A * deriv w τ ∧
      iteratedDeriv 2 (fun t ↦ A * (w t - 1)) τ = A * iteratedDeriv 2 w τ ∧
      iteratedDeriv 3 (fun t ↦ A * (w t - 1)) τ = A * iteratedDeriv 3 w τ := by
  have hderiv : deriv (fun t ↦ A * (w t - 1)) = fun t ↦ A * deriv w t := by
    ext t
    rw [deriv_const_mul_field, deriv_sub_const]
  have h2 : iteratedDeriv 2 (fun t ↦ A * (w t - 1)) = fun t ↦ A * iteratedDeriv 2 w t := by
    ext t
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv, deriv_const_mul_field,
      iteratedDeriv_succ, iteratedDeriv_one]
  refine ⟨congrFun hderiv τ, congrFun h2 τ, ?_⟩
  rw [iteratedDeriv_succ (n := 2), h2, deriv_const_mul_field, ← iteratedDeriv_succ]

/-- Nonlinear third-order FEL logistic differential equation: if $l_F > 0$, $l_0 \ne 0$,
$l_0 \ne l_F$, $a$ is $C^3$ at $\tau$ with nonzero logistic denominator, and
$\widehat{F}_L a(\tau) = i \pi g_0 a(\tau)$, then $\tilde{l} = l / l_F$ satisfies
$\tilde{l}''' + \tilde{l}''(6f + 2i\nu) + (1 - \tilde{l})(6f^3 + 4i\nu f^2 - \nu^2 f -
i \pi g_0 \tilde{l}) = 0$ at $\tau$, where $f = \tilde{l}' / (1 - \tilde{l})$. -/
theorem felNormLogisticFn_ode {l₀ : ℂ} {lF ν g₀ : ℝ} {a : ℝ → ℂ} {τ : ℝ}
    (hlF : 0 < lF) (hl₀ : l₀ ≠ 0) (hl₀F : l₀ ≠ (lF : ℂ))
    (ha : ContDiffAt ℝ 3 a τ) (hden : 1 + (l₀ / |lF|) * (a τ - 1) ≠ 0)
    (hode : felLinearOp ν a τ = Complex.I * Real.pi * g₀ * a τ) :
    let ltilde := felNormLogisticFn l₀ lF a
    iteratedDeriv 3 ltilde τ +
        iteratedDeriv 2 ltilde τ * (6 * felLogCoeff ltilde τ + 2 * Complex.I * ν) +
        (1 - ltilde τ) *
          (6 * felLogCoeff ltilde τ ^ 3 + 4 * Complex.I * ν * felLogCoeff ltilde τ ^ 2 -
            (ν : ℂ) ^ 2 * felLogCoeff ltilde τ - Complex.I * Real.pi * g₀ * ltilde τ) = 0 := by
  intro ltilde
  set A := felAmpConst l₀ lF
  let u : ℝ → ℂ := fun t ↦ 1 - ltilde t
  let w : ℝ → ℂ := fun t ↦ (u t)⁻¹
  let f : ℝ → ℂ := felLogCoeff ltilde
  have hden_cont : ContinuousAt (fun t ↦ 1 + (l₀ / |lF|) * (a t - 1)) τ :=
    continuousAt_const.add (continuousAt_const.mul (ha.continuousAt.sub continuousAt_const))
  have ha_eq : a =ᶠ[𝓝 τ] fun t ↦ A * (w t - 1) := by
    filter_upwards [hden_cont.eventually_ne hden] with t ht
    obtain ⟨_, hat⟩ := felAmpConst_mul_div_eq hlF hl₀ hl₀F ht
    rw [hat]
    change A * (ltilde t / (1 - ltilde t)) = A * ((1 - ltilde t)⁻¹ - 1)
    have hut : 1 - ltilde t ≠ 0 :=
      sub_ne_zero.mpr (felAmpConst_mul_div_eq hlF hl₀ hl₀F ht).1.symm
    field_simp
    ring
  have hltilde_smooth : ContDiffAt ℝ 3 ltilde τ := contDiffAt_felNormLogisticFn ha hden
  have hu_smooth : ContDiffAt ℝ 3 u τ := contDiffAt_const.sub hltilde_smooth
  have huτ_ne : u τ ≠ 0 := sub_ne_zero.mpr (felAmpConst_mul_div_eq hlF hl₀ hl₀F hden).1.symm
  have hltilde_ev : ∀ᶠ t in 𝓝 τ, ContDiffAt ℝ 3 ltilde t ∧ u t ≠ 0 :=
    (hltilde_smooth.eventually (by simp)).and (hu_smooth.continuousAt.eventually_ne huτ_ne)
  have hltilde_diff_ev : ∀ᶠ t in 𝓝 τ, DifferentiableAt ℝ ltilde t := by
    filter_upwards [hltilde_ev] with t ht
    exact ht.1.differentiableAt (by simp)
  have hdltilde_diff_ev : ∀ᶠ t in 𝓝 τ, DifferentiableAt ℝ (deriv ltilde) t := by
    filter_upwards [hltilde_ev] with t ht
    exact (ht.1.derivWithin (m := 2) (by norm_num)).differentiableAt (by simp)
  have hd2ltilde_diff : DifferentiableAt ℝ (iteratedDeriv 2 ltilde) τ := by
    have h2 : ContDiffAt ℝ 1 (deriv (deriv ltilde)) τ :=
      (hltilde_smooth.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1) (by norm_num)
    have h2eq : iteratedDeriv 2 ltilde = deriv (deriv ltilde) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2eq]
    exact h2.differentiableAt (by simp)
  have hu_deriv_ev : ∀ᶠ t in 𝓝 τ, HasDerivAt u (-deriv ltilde t) t := by
    filter_upwards [hltilde_diff_ev] with t ht
    simpa only [zero_sub] using (hasDerivAt_const t (1 : ℂ)).fun_sub ht.hasDerivAt
  have hw_deriv_ev : ∀ᶠ t in 𝓝 τ, HasDerivAt w (f t / u t) t := by
    filter_upwards [hltilde_ev, hu_deriv_ev] with t ht hdu
    have hinv := hdu.inv ht.2
    refine hinv.congr_deriv ?_
    change -(-deriv ltilde t) / (u t) ^ 2 = (deriv ltilde t / u t) / u t
    rw [neg_neg, div_div, sq]
  have hf_deriv_ev :
      ∀ᶠ t in 𝓝 τ, HasDerivAt f (iteratedDeriv 2 ltilde t / u t + (f t) ^ 2) t := by
    filter_upwards [hltilde_ev, hdltilde_diff_ev, hu_deriv_ev] with t ht hdd hdu
    have hquot := hdd.hasDerivAt.div hdu ht.2
    refine hquot.congr_deriv ?_
    change (deriv (deriv ltilde) t * u t - deriv ltilde t * (-deriv ltilde t)) / u t ^ 2 =
      iteratedDeriv 2 ltilde t / u t + (deriv ltilde t / u t) ^ 2
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hut : u t ≠ 0 := ht.2
    field_simp
    ring
  have hw1_eq : deriv w =ᶠ[𝓝 τ] fun t ↦ f t / u t :=
    hw_deriv_ev.mono fun _ h ↦ h.deriv
  have hw2_deriv_ev :
      ∀ᶠ t in 𝓝 τ,
        HasDerivAt (deriv w) (iteratedDeriv 2 ltilde t / u t ^ 2 + 2 * (f t) ^ 2 / u t) t := by
    have hev_nhds := hw1_eq.eventually_nhds
    filter_upwards [hev_nhds, hltilde_ev, hf_deriv_ev, hu_deriv_ev] with t heq ht hdf hdu
    have hquot := (hdf.fun_div hdu ht.2).congr_of_eventuallyEq heq
    refine hquot.congr_deriv ?_
    have hut : u t ≠ 0 := ht.2
    have hfu : f t = deriv ltilde t / u t := rfl
    rw [hfu]
    field_simp
    ring
  have hw2_eq : iteratedDeriv 2 w =ᶠ[𝓝 τ]
      fun t ↦ iteratedDeriv 2 ltilde t / u t ^ 2 + 2 * (f t) ^ 2 / u t := by
    filter_upwards [hw2_deriv_ev] with t h
    rw [iteratedDeriv_succ, iteratedDeriv_one, h.deriv]
  have hw3_val :
      iteratedDeriv 3 w τ =
        (iteratedDeriv 3 ltilde τ + 6 * f τ * iteratedDeriv 2 ltilde τ) / u τ ^ 2 +
          6 * f τ ^ 3 / u τ := by
    have h1 :
        HasDerivAt (fun t ↦ iteratedDeriv 2 ltilde t / u t ^ 2)
          ((iteratedDeriv 3 ltilde τ * u τ ^ 2 -
              iteratedDeriv 2 ltilde τ * (2 * u τ * (-deriv ltilde τ))) / (u τ ^ 2) ^ 2) τ := by
      have husq : HasDerivAt (fun t ↦ u t ^ 2) (2 * u τ * (-deriv ltilde τ)) τ := by
        simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
          (hu_deriv_ev.self_of_nhds.fun_pow 2)
      exact hd2ltilde_diff.hasDerivAt.div husq (pow_ne_zero 2 huτ_ne) |>.congr_deriv (by
        rw [iteratedDeriv_succ (n := 2)])
    have h2 :
        HasDerivAt (fun t ↦ 2 * f t ^ 2 / u t)
          ((2 * (2 * f τ * (iteratedDeriv 2 ltilde τ / u τ + f τ ^ 2)) * u τ -
              2 * f τ ^ 2 * (-deriv ltilde τ)) / u τ ^ 2) τ := by
      have hf2 :
          HasDerivAt (fun t ↦ 2 * f t ^ 2)
            (2 * (2 * f τ * (iteratedDeriv 2 ltilde τ / u τ + f τ ^ 2))) τ := by
        simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
          ((hf_deriv_ev.self_of_nhds.fun_pow 2).const_mul 2)
      exact hf2.div hu_deriv_ev.self_of_nhds huτ_ne
    have hsum := h1.fun_add h2
    rw [iteratedDeriv_succ, hw2_eq.deriv_eq, hsum.deriv]
    have hfu : f τ = deriv ltilde τ / u τ := rfl
    have hdl : deriv ltilde τ = f τ * u τ := by
      rw [hfu]
      field_simp
    rw [hdl]
    field_simp
    ring
  have hw1_val : deriv w τ = f τ / u τ := hw_deriv_ev.self_of_nhds.deriv
  have hw2_val :
      iteratedDeriv 2 w τ = iteratedDeriv 2 ltilde τ / u τ ^ 2 + 2 * f τ ^ 2 / u τ :=
    hw2_eq.self_of_nhds
  have ha1 : deriv a τ = A * deriv w τ := by
    rw [ha_eq.deriv_eq]
    exact (iteratedDeriv_const_mul_sub_const w τ).1
  have ha2 : iteratedDeriv 2 a τ = A * iteratedDeriv 2 w τ := by
    rw [iteratedDeriv_eq_of_eventuallyEq 2 ha_eq]
    exact (iteratedDeriv_const_mul_sub_const w τ).2.1
  have ha3 : iteratedDeriv 3 a τ = A * iteratedDeriv 3 w τ := by
    rw [iteratedDeriv_eq_of_eventuallyEq 3 ha_eq]
    exact (iteratedDeriv_const_mul_sub_const w τ).2.2
  have ha0 : a τ = A * (w τ - 1) := ha_eq.self_of_nhds
  have hrel : felLinearOp ν a τ - Complex.I * Real.pi * g₀ * a τ = 0 := sub_eq_zero.mpr hode
  rw [felLinearOp_apply, ha3, ha2, ha1, ha0, hw3_val, hw2_val, hw1_val] at hrel
  have hA_ne : A ≠ 0 := felAmpConst_ne_zero hlF hl₀F
  have hcore :
      ((iteratedDeriv 3 ltilde τ + 6 * f τ * iteratedDeriv 2 ltilde τ) / u τ ^ 2 +
            6 * f τ ^ 3 / u τ) +
          2 * Complex.I * ν * (iteratedDeriv 2 ltilde τ / u τ ^ 2 + 2 * f τ ^ 2 / u τ) -
          (ν : ℂ) ^ 2 * (f τ / u τ) - Complex.I * Real.pi * g₀ * (w τ - 1) = 0 := by
    apply mul_left_cancel₀ hA_ne
    calc
      A * (((iteratedDeriv 3 ltilde τ + 6 * f τ * iteratedDeriv 2 ltilde τ) / u τ ^ 2 +
            6 * f τ ^ 3 / u τ) +
          2 * Complex.I * ν * (iteratedDeriv 2 ltilde τ / u τ ^ 2 + 2 * f τ ^ 2 / u τ) -
          (ν : ℂ) ^ 2 * (f τ / u τ) - Complex.I * Real.pi * g₀ * (w τ - 1))
        = A * ((iteratedDeriv 3 ltilde τ + 6 * f τ * iteratedDeriv 2 ltilde τ) / u τ ^ 2 +
            6 * f τ ^ 3 / u τ) +
          2 * Complex.I * ν * (A * (iteratedDeriv 2 ltilde τ / u τ ^ 2 + 2 * f τ ^ 2 / u τ)) -
          (ν : ℂ) ^ 2 * (A * (f τ / u τ)) - Complex.I * Real.pi * g₀ * (A * (w τ - 1)) := by ring
      _ = 0 := hrel
      _ = A * 0 := (mul_zero A).symm
  have hw_sub : w τ - 1 = ltilde τ / u τ := by
    change (1 - ltilde τ)⁻¹ - 1 = ltilde τ / (1 - ltilde τ)
    have hu : 1 - ltilde τ ≠ 0 := huτ_ne
    field_simp
    ring
  rw [hw_sub] at hcore
  have hmul_u2 := congrArg (· * u τ ^ 2) hcore
  rw [zero_mul] at hmul_u2
  have hlhs_eq :
      iteratedDeriv 3 ltilde τ + iteratedDeriv 2 ltilde τ * (6 * f τ + 2 * Complex.I * ν) +
          (1 - ltilde τ) * (6 * f τ ^ 3 + 4 * Complex.I * ν * f τ ^ 2 -
            (ν : ℂ) ^ 2 * f τ - Complex.I * Real.pi * g₀ * ltilde τ) =
        (((iteratedDeriv 3 ltilde τ + 6 * f τ * iteratedDeriv 2 ltilde τ) / u τ ^ 2 +
            6 * f τ ^ 3 / u τ) +
          2 * Complex.I * ν * (iteratedDeriv 2 ltilde τ / u τ ^ 2 + 2 * f τ ^ 2 / u τ) -
          (ν : ℂ) ^ 2 * (f τ / u τ) - Complex.I * Real.pi * g₀ * (ltilde τ / u τ)) * u τ ^ 2 := by
    change iteratedDeriv 3 ltilde τ + iteratedDeriv 2 ltilde τ * (6 * f τ + 2 * Complex.I * ν) +
        u τ * (6 * f τ ^ 3 + 4 * Complex.I * ν * f τ ^ 2 -
          (ν : ℂ) ^ 2 * f τ - Complex.I * Real.pi * g₀ * ltilde τ) = _
    have hu : u τ ≠ 0 := huτ_ne
    field_simp
    ring
  rw [hlhs_eq]
  exact hmul_u2

/-- Existence of a global smooth solution $a : \mathbb{R} \to \mathbb{C}$ to the third-order
linear FEL equation $\widehat{F}_L a(\tau) = i \pi g_0 a(\tau)$ satisfying the initial
conditions $a(0) = 1$, $a'(0) = 0$, $a''(0) = 0$, constructed via the matrix exponential of the
$3 \times 3$ companion matrix over $\mathbb{C}$. -/
theorem exists_felLinearOp_solution (ν g₀ : ℝ) :
    ∃ a : ℝ → ℂ, ContDiff ℝ ⊤ a ∧ a 0 = 1 ∧ deriv a 0 = 0 ∧ iteratedDeriv 2 a 0 = 0 ∧
      ∀ τ, felLinearOp ν a τ = Complex.I * Real.pi * g₀ * a τ := by
  open scoped Matrix.Norms.Operator in
  let M : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 0, 2 => 0
    | 1, 0 => 0
    | 1, 1 => 0
    | 1, 2 => 1
    | 2, 0 => Complex.I * Real.pi * g₀
    | 2, 1 => (ν : ℂ) ^ 2
    | 2, 2 => -(2 * Complex.I * ν)
  let E : ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun τ ↦ NormedSpace.exp (τ • M)
  let entry (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ A i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      (fun A ↦ by
        rw [one_mul]
        exact Matrix.norm_apply_le_linfty_opNorm A i j)
  have hE_deriv : ∀ τ : ℝ, HasDerivAt E (M * E τ) τ := fun τ ↦
    hasDerivAt_exp_smul_const' M τ
  have hE_smooth : ContDiff ℝ ⊤ E := by
    rw [contDiff_iff_contDiffAt]
    intro τ
    have hexp_cd : ContDiffAt ℝ ⊤ (NormedSpace.exp : Matrix (Fin 3) (Fin 3) ℂ → _) (τ • M) :=
      (NormedSpace.exp_analytic (𝕂 := ℝ) (τ • M)).contDiffAt
    exact hexp_cd.comp τ (contDiffAt_id.smul contDiffAt_const)
  let a : ℝ → ℂ := fun τ ↦ entry 0 0 (E τ)
  have ha_smooth : ContDiff ℝ ⊤ a := (entry 0 0).contDiff.comp hE_smooth
  have ha_deriv : ∀ τ : ℝ, HasDerivAt a (entry 1 0 (E τ)) τ := by
    intro τ
    have hcomp := (entry 0 0).hasFDerivAt.comp_hasDerivAt τ (hE_deriv τ)
    refine hcomp.congr_deriv ?_
    change (M * E τ) 0 0 = (E τ) 1 0
    simp [M, Matrix.mul_apply, Fin.sum_univ_three]
  have ha_deriv_eq : deriv a = fun τ ↦ entry 1 0 (E τ) := funext fun τ ↦ (ha_deriv τ).deriv
  have ha2_deriv : ∀ τ : ℝ, HasDerivAt (deriv a) (entry 2 0 (E τ)) τ := by
    intro τ
    rw [ha_deriv_eq]
    have hcomp := (entry 1 0).hasFDerivAt.comp_hasDerivAt τ (hE_deriv τ)
    refine hcomp.congr_deriv ?_
    change (M * E τ) 1 0 = (E τ) 2 0
    simp [M, Matrix.mul_apply, Fin.sum_univ_three]
  have ha2_eq : iteratedDeriv 2 a = fun τ ↦ entry 2 0 (E τ) := by
    ext τ
    rw [iteratedDeriv_succ, iteratedDeriv_one, (ha2_deriv τ).deriv]
  have ha3_deriv :
      ∀ τ : ℝ,
        HasDerivAt (iteratedDeriv 2 a)
          (Complex.I * Real.pi * g₀ * entry 0 0 (E τ) + (ν : ℂ) ^ 2 * entry 1 0 (E τ) -
            2 * Complex.I * ν * entry 2 0 (E τ)) τ := by
    intro τ
    rw [ha2_eq]
    have hcomp := (entry 2 0).hasFDerivAt.comp_hasDerivAt τ (hE_deriv τ)
    refine hcomp.congr_deriv ?_
    change (M * E τ) 2 0 =
      Complex.I * Real.pi * g₀ * (E τ) 0 0 + (ν : ℂ) ^ 2 * (E τ) 1 0 -
        2 * Complex.I * ν * (E τ) 2 0
    simp [M, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hE0 : E 0 = 1 := by
    change NormedSpace.exp ((0 : ℝ) • M) = 1
    rw [zero_smul, NormedSpace.exp_zero]
  refine ⟨a, ha_smooth, ?_, ?_, ?_, ?_⟩
  · change (E 0) 0 0 = 1
    rw [hE0]
    simp
  · rw [ha_deriv_eq]
    change (E 0) 1 0 = 0
    rw [hE0]
    simp
  · rw [ha2_eq]
    change (E 0) 2 0 = 0
    rw [hE0]
    simp
  · intro τ
    rw [felLinearOp_apply, iteratedDeriv_succ, (ha3_deriv τ).deriv, ha2_eq, ha_deriv_eq]
    change (Complex.I * Real.pi * g₀ * a τ + (ν : ℂ) ^ 2 * (E τ) 1 0 -
        2 * Complex.I * ν * (E τ) 2 0) +
      2 * Complex.I * ν * (E τ) 2 0 - (ν : ℂ) ^ 2 * (E τ) 1 0 =
      Complex.I * Real.pi * g₀ * a τ
    ring

/-- Existence of an actual local solution $\tilde{l}$ to the nonlinear third-order FEL logistic
ODE in a neighborhood of $\tau = 0$, induced from `exists_felLinearOp_solution` whenever
$l_F > 0$, $l_0 \ne 0$, and $l_0 \ne l_F$. -/
theorem exists_felNormLogisticFn_ode_solution {l₀ : ℂ} {lF ν g₀ : ℝ}
    (hlF : 0 < lF) (hl₀ : l₀ ≠ 0) (hl₀F : l₀ ≠ (lF : ℂ)) :
    ∃ a : ℝ → ℂ, ContDiff ℝ ⊤ a ∧ a 0 = 1 ∧ deriv a 0 = 0 ∧ iteratedDeriv 2 a 0 = 0 ∧
      felNormLogisticFn l₀ lF a 0 = l₀ / lF ∧
      ∀ᶠ τ in 𝓝 (0 : ℝ),
        let ltilde := felNormLogisticFn l₀ lF a
        iteratedDeriv 3 ltilde τ +
            iteratedDeriv 2 ltilde τ * (6 * felLogCoeff ltilde τ + 2 * Complex.I * ν) +
            (1 - ltilde τ) *
              (6 * felLogCoeff ltilde τ ^ 3 + 4 * Complex.I * ν * felLogCoeff ltilde τ ^ 2 -
                (ν : ℂ) ^ 2 * felLogCoeff ltilde τ - Complex.I * Real.pi * g₀ * ltilde τ) =
          0 := by
  obtain ⟨a, ha_smooth, ha0, hda0, hd2a0, ha_ode⟩ := exists_felLinearOp_solution ν g₀
  have hden0 : 1 + (l₀ / |lF|) * (a 0 - 1) ≠ 0 := by
    rw [ha0]
    norm_num
  have hden_cont : Continuous (fun τ ↦ 1 + (l₀ / |lF|) * (a τ - 1)) :=
    continuous_const.add (continuous_const.mul (ha_smooth.continuous.sub continuous_const))
  have hden_ev : ∀ᶠ τ in 𝓝 (0 : ℝ), 1 + (l₀ / |lF|) * (a τ - 1) ≠ 0 :=
    hden_cont.continuousAt.eventually_ne hden0
  refine ⟨a, ha_smooth, ha0, hda0, hd2a0, ?_, ?_⟩
  · rw [felNormLogisticFn_apply, felLogisticFn_zero l₀ lF ha0]
  · filter_upwards [hden_ev] with τ hdenτ
    exact felNormLogisticFn_ode hlF hl₀ hl₀F (ha_smooth.contDiffAt.of_le le_top) hdenτ
      (ha_ode τ)

end Papers.arxiv_2308_06135

end
