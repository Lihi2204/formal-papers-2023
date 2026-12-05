module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
G. Dattoli and R. Garra, "A note on differential equations of logistic type",
arXiv:2308.06135 (v1), https://arxiv.org/abs/2308.06135.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Classical and Bi-Rate Logistic Differential Equations

This module formalizes Section 1 ("Introduction and preliminaries") of G. Dattoli and R. Garra,
*A note on differential equations of logistic type*, `arXiv:2308.06135v1`.

Starting from the closed-form Verhulst logistic function, the exponential factor is isolated
algebraically and differentiated to obtain the intermediate derivative identity and canonical
first-order nonlinear logistic differential equation. Normalizing by the carrying capacity yields
the single-parameter sigmoid form, which is then extended to a bi-rate sum of exponentials whose
governing differential equation features an exponentially modulated carrying capacity and exhibits
asymptotic decay when the two rates have opposite signs.

## Main declarations

* `Papers.arxiv_2308_06135.logisticFn`: classical logistic function
  $F(x) = \frac{f_0 e^{rx}}{1 + (f_0 / K)(e^{rx} - 1)}$, with origin value `logisticFn_zero` and
  intended-domain positivity and saturation bounds `one_add_div_mul_exp_sub_one_pos`,
  `logisticFn_pos`, `logisticFn_le`, and `logisticFn_pos_and_le`.
* `Papers.arxiv_2308_06135.logisticAlpha` and
  `Papers.arxiv_2308_06135.exp_mul_eq_logisticAlpha_mul_div`: auxiliary parameter
  $\alpha = \frac{1}{f_0}\left(\frac{f_0}{K} - 1\right)$ and exponential inversion
  $e^{rx} = \alpha \frac{F}{F / K - 1}$, guarded by `logisticFn_div_sub_one_ne_zero`.
* `Papers.arxiv_2308_06135.hasDerivAt_logisticFn`, `Papers.arxiv_2308_06135.deriv_logisticFn`,
  `Papers.arxiv_2308_06135.deriv_logisticFn_of_pos_le`, and
  `Papers.arxiv_2308_06135.neg_mul_div_eq_deriv_logisticFn_div_sq`: canonical logistic
  differential equation $F' = r(1 - F / K)F$ and intermediate derivative identity
  $-r \frac{F}{F / K - 1} = \frac{F'}{(F / K - 1)^2}$.
* `Papers.arxiv_2308_06135.logisticMu`, `Papers.arxiv_2308_06135.normLogisticFn`,
  `Papers.arxiv_2308_06135.logisticFn_div_eq_normLogisticFn`, and
  `Papers.arxiv_2308_06135.deriv_normLogisticFn`: normalized parameter $\mu = -\alpha K$,
  normalized logistic function $\tilde{F}(x) = \frac{1}{1 + \mu e^{-rx}}$, equivalence
  $F / K = \tilde{F}$, and normalized logistic differential equation
  $\tilde{F}' = r(1 - \tilde{F})\tilde{F}$.
* `Papers.arxiv_2308_06135.biRateLogisticFn`, `Papers.arxiv_2308_06135.biRateDelta`,
  `Papers.arxiv_2308_06135.hasDerivAt_biRateLogisticFn`,
  `Papers.arxiv_2308_06135.deriv_biRateLogisticFn`,
  `Papers.arxiv_2308_06135.deriv_biRateLogisticFn_of_nonneg`,
  `Papers.arxiv_2308_06135.tendsto_biRateLogisticFn_atTop_zero_of_mul_neg`, and
  `Papers.arxiv_2308_06135.tendsto_biRateLogisticFn_one_one_neg_one_atTop`: bi-rate generalized
  logistic function $\tilde{F}(x) = \frac{1}{1 + \mu(e^{-r_1 x} + e^{-r_2 x})}$, its
  modulated-capacity differential equation
  $\tilde{F}' = r_1 [1 - (1 + \Delta e^{-r_2 x})\tilde{F}]\tilde{F}$ with
  $\Delta = -\mu \frac{r_2 - r_1}{r_1}$, and competing-sign asymptotic decay as $x \to +\infty$.

## Source correspondence

* `Logistic_Laguerre.tex`, Section 1 (lines 51–107):
  * Equation `(1.1)` (line 55): `logisticFn`, `logisticFn_zero`,
    `logisticFn_pos_and_le`.
  * Equation `(1.2)` (lines 60–63): `logisticAlpha`,
    `logisticFn_div_sub_one_ne_zero`, `exp_mul_eq_logisticAlpha_mul_div`.
  * Equation `(1.3)` (line 67): `neg_mul_div_eq_deriv_logisticFn_div_sq`.
  * Equation `(1.4)` (line 71): `hasDerivAt_logisticFn`, `deriv_logisticFn`,
    `deriv_logisticFn_of_pos_le`.
  * Equation `(1.5)` (lines 80–83): `logisticMu`, `normLogisticFn`,
    `one_add_logisticMu_mul_exp_ne_zero`, `logisticFn_div_eq_normLogisticFn`,
    `deriv_normLogisticFn`, `deriv_normLogisticFn_of_nonneg`.
  * Equation `(1.6)` (line 89): `biRateLogisticFn`.
  * Equation `(1.7)` (lines 93–97): `biRateDelta`, `hasDerivAt_biRateLogisticFn`,
    `deriv_biRateLogisticFn`, `deriv_biRateLogisticFn_of_nonneg`,
    `tendsto_biRateLogisticFn_atTop_zero_of_mul_neg`,
    `tendsto_biRateLogisticFn_one_one_neg_one_atTop`,
    `tendsto_biRateLogisticFn_atTop_one_of_pos`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2308_06135

noncomputable section

private lemma hasDerivAt_exp_const_mul (c x : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (c * y)) (c * Real.exp (c * x)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ c * y) (c * 1) x := (hasDerivAt_id x).const_mul c
  simpa [mul_comm] using hlin.exp

/-! ### Classical logistic function -/

/-- The classical Verhulst logistic function
$F(x) = \frac{f_0 e^{rx}}{1 + (f_0 / K)(e^{rx} - 1)}$ with initial value $f_0$, carrying capacity
$K$, growth rate $r$, and independent variable $x$. -/
def logisticFn (f₀ K r x : ℝ) : ℝ :=
  f₀ * Real.exp (r * x) / (1 + f₀ / K * (Real.exp (r * x) - 1))

/-- Explicit formula for `logisticFn`. -/
theorem logisticFn_def (f₀ K r x : ℝ) :
    logisticFn f₀ K r x =
      f₀ * Real.exp (r * x) / (1 + f₀ / K * (Real.exp (r * x) - 1)) :=
  rfl

@[simp, grind =]
theorem logisticFn_apply (f₀ K r x : ℝ) :
    logisticFn f₀ K r x =
      f₀ * Real.exp (r * x) / (1 + f₀ / K * (Real.exp (r * x) - 1)) :=
  rfl

private lemma logisticFn_eq_div_add {f₀ K : ℝ} (hK : K ≠ 0) (r x : ℝ) :
    logisticFn f₀ K r x =
      K * f₀ * Real.exp (r * x) / (K + f₀ * (Real.exp (r * x) - 1)) := by
  rw [logisticFn_apply]
  have hdenom :
      1 + f₀ / K * (Real.exp (r * x) - 1) =
        (K + f₀ * (Real.exp (r * x) - 1)) / K := by
    field_simp
  rw [hdenom, div_div_eq_mul_div]
  ring

/-- At $x = 0$, the classical logistic function with nonzero carrying capacity $K$ takes its
initial value $f_0$. -/
theorem logisticFn_zero {f₀ K : ℝ} (hK : K ≠ 0) (r : ℝ) :
    logisticFn f₀ K r 0 = f₀ := by
  rw [logisticFn_eq_div_add hK]
  simp [mul_div_cancel_left₀ f₀ hK]

/-- For $0 < f_0 \le K$, the denominator $1 + \frac{f_0}{K}(e^{rx} - 1)$ of the classical logistic
function is strictly positive for all $r, x \in \mathbb{R}$. -/
theorem one_add_div_mul_exp_sub_one_pos {f₀ K : ℝ} (hf₀ : 0 < f₀) (hfK : f₀ ≤ K) (r x : ℝ) :
    0 < 1 + f₀ / K * (Real.exp (r * x) - 1) := by
  have hK : 0 < K := lt_of_lt_of_le hf₀ hfK
  have hle : f₀ / K ≤ 1 := (div_le_one hK).mpr hfK
  have hnonneg : 0 ≤ 1 - f₀ / K := sub_nonneg.mpr hle
  have hpos : 0 < f₀ / K * Real.exp (r * x) := mul_pos (div_pos hf₀ hK) (Real.exp_pos _)
  linarith

/-- For $0 < f_0 \le K$, the classical logistic function is strictly positive everywhere. -/
theorem logisticFn_pos {f₀ K : ℝ} (hf₀ : 0 < f₀) (hfK : f₀ ≤ K) (r x : ℝ) :
    0 < logisticFn f₀ K r x := by
  rw [logisticFn_apply]
  exact div_pos (mul_pos hf₀ (Real.exp_pos _)) (one_add_div_mul_exp_sub_one_pos hf₀ hfK r x)

/-- For $0 < f_0 \le K$, the classical logistic function is bounded above by the carrying capacity
$K$ everywhere. -/
theorem logisticFn_le {f₀ K : ℝ} (hf₀ : 0 < f₀) (hfK : f₀ ≤ K) (r x : ℝ) :
    logisticFn f₀ K r x ≤ K := by
  have hK : 0 < K := lt_of_lt_of_le hf₀ hfK
  have hD : 0 < 1 + f₀ / K * (Real.exp (r * x) - 1) :=
    one_add_div_mul_exp_sub_one_pos hf₀ hfK r x
  rw [logisticFn_apply, div_le_iff₀ hD]
  have hKD : K * (1 + f₀ / K * (Real.exp (r * x) - 1)) = K - f₀ + f₀ * Real.exp (r * x) := by
    have hK' : K ≠ 0 := hK.ne'
    field_simp
    ring
  linarith

/-- For $0 < f_0 < K$, the classical logistic function stays strictly below the carrying capacity
$K$ everywhere. -/
theorem logisticFn_lt_of_lt {f₀ K : ℝ} (hf₀ : 0 < f₀) (hfK : f₀ < K) (r x : ℝ) :
    logisticFn f₀ K r x < K := by
  have hK : 0 < K := lt_trans hf₀ hfK
  have hD : 0 < 1 + f₀ / K * (Real.exp (r * x) - 1) :=
    one_add_div_mul_exp_sub_one_pos hf₀ hfK.le r x
  rw [logisticFn_apply, div_lt_iff₀ hD]
  have hKD : K * (1 + f₀ / K * (Real.exp (r * x) - 1)) = K - f₀ + f₀ * Real.exp (r * x) := by
    have hK' : K ≠ 0 := hK.ne'
    field_simp
    ring
  linarith

/-- On the intended physical parameter regime $0 < f_0 \le K$, the classical logistic function
satisfies $0 < F(x) \le K$ for all $r, x \in \mathbb{R}$. -/
theorem logisticFn_pos_and_le {f₀ K : ℝ} (hf₀ : 0 < f₀) (hfK : f₀ ≤ K) (r x : ℝ) :
    0 < logisticFn f₀ K r x ∧ logisticFn f₀ K r x ≤ K :=
  ⟨logisticFn_pos hf₀ hfK r x, logisticFn_le hf₀ hfK r x⟩

/-! ### Exponential inversion -/

/-- The auxiliary logistic parameter $\alpha = \frac{1}{f_0}\left(\frac{f_0}{K} - 1\right)$
appearing in the algebraic inversion of $e^{rx}$ in terms of $F$. -/
def logisticAlpha (f₀ K : ℝ) : ℝ :=
  1 / f₀ * (f₀ / K - 1)

/-- Explicit formula for `logisticAlpha`. -/
theorem logisticAlpha_def (f₀ K : ℝ) :
    logisticAlpha f₀ K = 1 / f₀ * (f₀ / K - 1) :=
  rfl

@[simp, grind =]
theorem logisticAlpha_apply (f₀ K : ℝ) :
    logisticAlpha f₀ K = 1 / f₀ * (f₀ / K - 1) :=
  rfl

/-- When $f_0 \ne 0$, $K \ne 0$, and $f_0 \ne K$, the inversion parameter $\alpha$ is nonzero. -/
theorem logisticAlpha_ne_zero {f₀ K : ℝ} (hf₀ : f₀ ≠ 0) (hK : K ≠ 0) (hfK : f₀ ≠ K) :
    logisticAlpha f₀ K ≠ 0 := by
  rw [logisticAlpha_apply]
  have hsub : f₀ / K - 1 ≠ 0 := by
    rw [div_sub_one hK]
    exact div_ne_zero (sub_ne_zero.mpr hfK) hK
  exact mul_ne_zero (one_div_ne_zero hf₀) hsub

/-- Algebraic simplification of $\frac{F(x)}{K} - 1$ when $K \ne 0$ and the logistic denominator is
nonzero. -/
theorem logisticFn_div_sub_one_eq {f₀ K r x : ℝ} (hK : K ≠ 0)
    (hD : 1 + f₀ / K * (Real.exp (r * x) - 1) ≠ 0) :
    logisticFn f₀ K r x / K - 1 =
      (f₀ / K - 1) / (1 + f₀ / K * (Real.exp (r * x) - 1)) := by
  rw [logisticFn_apply]
  set D := 1 + f₀ / K * (Real.exp (r * x) - 1)
  field_simp
  dsimp only [D]
  field_simp
  ring

/-- When $f_0 \ne K$, $K \ne 0$, and $1 + \frac{f_0}{K}(e^{rx} - 1) \ne 0$, the quantity
$\frac{F(x)}{K} - 1$ is nonzero. -/
theorem logisticFn_div_sub_one_ne_zero {f₀ K r x : ℝ} (hfK : f₀ ≠ K) (hK : K ≠ 0)
    (hD : 1 + f₀ / K * (Real.exp (r * x) - 1) ≠ 0) :
    logisticFn f₀ K r x / K - 1 ≠ 0 := by
  rw [logisticFn_div_sub_one_eq hK hD, div_sub_one hK]
  exact div_ne_zero (div_ne_zero (sub_ne_zero.mpr hfK) hK) hD

/-- Exponential inversion of the classical logistic function: for $f_0 \ne 0$, $K \ne 0$,
$f_0 \ne K$, and $1 + \frac{f_0}{K}(e^{rx} - 1) \ne 0$, one has
$e^{rx} = \alpha \frac{F(x)}{F(x) / K - 1}$ with $\alpha = \frac{1}{f_0}(f_0 / K - 1)$. -/
theorem exp_mul_eq_logisticAlpha_mul_div {f₀ K r x : ℝ} (hf₀ : f₀ ≠ 0) (hK : K ≠ 0)
    (hfK : f₀ ≠ K) (hD : 1 + f₀ / K * (Real.exp (r * x) - 1) ≠ 0) :
    Real.exp (r * x) =
      logisticAlpha f₀ K * (logisticFn f₀ K r x / (logisticFn f₀ K r x / K - 1)) := by
  have hsub : f₀ / K - 1 ≠ 0 := by
    rw [div_sub_one hK]
    exact div_ne_zero (sub_ne_zero.mpr hfK) hK
  rw [logisticFn_div_sub_one_eq hK hD, logisticAlpha_apply, logisticFn_apply]
  set D := 1 + f₀ / K * (Real.exp (r * x) - 1)
  set S := f₀ / K - 1
  field_simp

/-! ### Canonical logistic differential equation -/

/-- Whenever $K \ne 0$ and $1 + \frac{f_0}{K}(e^{rx} - 1) \ne 0$, the classical logistic function
is differentiable at $x$ with derivative $r\left(1 - \frac{F(x)}{K}\right)F(x)$. -/
theorem hasDerivAt_logisticFn {f₀ K r x : ℝ} (hK : K ≠ 0)
    (hD : 1 + f₀ / K * (Real.exp (r * x) - 1) ≠ 0) :
    HasDerivAt (logisticFn f₀ K r)
      (r * (1 - logisticFn f₀ K r x / K) * logisticFn f₀ K r x) x := by
  have hE : HasDerivAt (fun y ↦ Real.exp (r * y)) (r * Real.exp (r * x)) x :=
    hasDerivAt_exp_const_mul r x
  have hNum : HasDerivAt (fun y ↦ f₀ * Real.exp (r * y)) (f₀ * (r * Real.exp (r * x))) x :=
    hE.const_mul f₀
  have hDen :
      HasDerivAt (fun y ↦ 1 + f₀ / K * (Real.exp (r * y) - 1))
        (f₀ / K * (r * Real.exp (r * x))) x := by
    simpa using ((hE.sub_const 1).const_mul (f₀ / K)).const_add 1
  refine (hNum.div hDen hD).congr_deriv ?_
  rw [logisticFn_apply]
  set D := 1 + f₀ / K * (Real.exp (r * x) - 1)
  field_simp

/-- Canonical Verhulst logistic differential equation $F'(x) = r\left(1 - \frac{F(x)}{K}\right)F(x)$
at any point $x$ where $K \ne 0$ and $1 + \frac{f_0}{K}(e^{rx} - 1) \ne 0$. -/
theorem deriv_logisticFn {f₀ K r x : ℝ} (hK : K ≠ 0)
    (hD : 1 + f₀ / K * (Real.exp (r * x) - 1) ≠ 0) :
    deriv (logisticFn f₀ K r) x =
      r * (1 - logisticFn f₀ K r x / K) * logisticFn f₀ K r x :=
  (hasDerivAt_logisticFn hK hD).deriv

/-- Global differentiability and derivative formula for the classical logistic function across all
$r, x \in \mathbb{R}$ when $0 < f_0 \le K$. -/
theorem hasDerivAt_logisticFn_of_pos_le {f₀ K : ℝ} (hf₀ : 0 < f₀) (hfK : f₀ ≤ K) (r x : ℝ) :
    HasDerivAt (logisticFn f₀ K r)
      (r * (1 - logisticFn f₀ K r x / K) * logisticFn f₀ K r x) x :=
  hasDerivAt_logisticFn (lt_of_lt_of_le hf₀ hfK).ne'
    (one_add_div_mul_exp_sub_one_pos hf₀ hfK r x).ne'

/-- Global canonical logistic differential equation $F'(x) = r\left(1 - \frac{F(x)}{K}\right)F(x)$
across all $r, x \in \mathbb{R}$ when $0 < f_0 \le K$. -/
theorem deriv_logisticFn_of_pos_le {f₀ K : ℝ} (hf₀ : 0 < f₀) (hfK : f₀ ≤ K) (r x : ℝ) :
    deriv (logisticFn f₀ K r) x =
      r * (1 - logisticFn f₀ K r x / K) * logisticFn f₀ K r x :=
  (hasDerivAt_logisticFn_of_pos_le hf₀ hfK r x).deriv

/-- Intermediate quotient-derivative identity
$-r \frac{F(x)}{F(x) / K - 1} = \frac{F'(x)}{(F(x) / K - 1)^2}$ obtained prior to clearing
$(F(x) / K - 1)$ in the derivation of the canonical logistic equation, valid whenever $K \ne 0$,
$f_0 \ne K$, and $1 + \frac{f_0}{K}(e^{rx} - 1) \ne 0$. -/
theorem neg_mul_div_eq_deriv_logisticFn_div_sq {f₀ K r x : ℝ} (hK : K ≠ 0) (hfK : f₀ ≠ K)
    (hD : 1 + f₀ / K * (Real.exp (r * x) - 1) ≠ 0) :
    -r * (logisticFn f₀ K r x / (logisticFn f₀ K r x / K - 1)) =
      deriv (logisticFn f₀ K r) x / (logisticFn f₀ K r x / K - 1) ^ 2 := by
  have hFsub : logisticFn f₀ K r x / K - 1 ≠ 0 := logisticFn_div_sub_one_ne_zero hfK hK hD
  rw [deriv_logisticFn hK hD]
  set F := logisticFn f₀ K r x
  set S := F / K - 1
  have h1 : 1 - F / K = -S := by
    dsimp only [S]
    ring
  rw [h1]
  field_simp

/-! ### Normalized logistic form -/

/-- The dimensionless logistic shape parameter $\mu = -\alpha K$. -/
def logisticMu (f₀ K : ℝ) : ℝ :=
  -logisticAlpha f₀ K * K

/-- Explicit formula for `logisticMu`. -/
theorem logisticMu_def (f₀ K : ℝ) :
    logisticMu f₀ K = -logisticAlpha f₀ K * K :=
  rfl

@[simp, grind =]
theorem logisticMu_apply (f₀ K : ℝ) :
    logisticMu f₀ K = -logisticAlpha f₀ K * K :=
  rfl

/-- For $f_0 \ne 0$ and $K \ne 0$, the normalized parameter $\mu = -\alpha K$ simplifies to
$\frac{K - f_0}{f_0}$. -/
theorem logisticMu_eq {f₀ K : ℝ} (hf₀ : f₀ ≠ 0) (hK : K ≠ 0) :
    logisticMu f₀ K = (K - f₀) / f₀ := by
  rw [logisticMu_apply, logisticAlpha_apply]
  field_simp
  ring

/-- For $0 < f_0 \le K$, the normalized parameter $\mu = -\alpha K$ is nonnegative. -/
theorem logisticMu_nonneg {f₀ K : ℝ} (hf₀ : 0 < f₀) (hfK : f₀ ≤ K) :
    0 ≤ logisticMu f₀ K := by
  rw [logisticMu_eq hf₀.ne' (lt_of_lt_of_le hf₀ hfK).ne']
  exact div_nonneg (sub_nonneg.mpr hfK) hf₀.le

/-- The normalized single-parameter logistic function
$\tilde{F}(x) = \frac{1}{1 + \mu e^{-rx}}$. -/
def normLogisticFn (μ r x : ℝ) : ℝ :=
  1 / (1 + μ * Real.exp (-r * x))

/-- Explicit formula for `normLogisticFn`. -/
theorem normLogisticFn_def (μ r x : ℝ) :
    normLogisticFn μ r x = 1 / (1 + μ * Real.exp (-r * x)) :=
  rfl

@[simp, grind =]
theorem normLogisticFn_apply (μ r x : ℝ) :
    normLogisticFn μ r x = 1 / (1 + μ * Real.exp (-r * x)) :=
  rfl

/-- When $f_0 \ne 0$, $K \ne 0$, and $1 + \frac{f_0}{K}(e^{rx} - 1) \ne 0$, the normalized
denominator $1 + \mu e^{-rx}$ with $\mu = -\alpha K$ is also nonzero. -/
theorem one_add_logisticMu_mul_exp_ne_zero {f₀ K r x : ℝ} (hf₀ : f₀ ≠ 0) (hK : K ≠ 0)
    (hD : 1 + f₀ / K * (Real.exp (r * x) - 1) ≠ 0) :
    1 + logisticMu f₀ K * Real.exp (-r * x) ≠ 0 := by
  have hexp : Real.exp (r * x) * Real.exp (-r * x) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hrel :
      f₀ * Real.exp (r * x) * (1 + logisticMu f₀ K * Real.exp (-r * x)) =
        K * (1 + f₀ / K * (Real.exp (r * x) - 1)) := by
    rw [logisticMu_eq hf₀ hK]
    calc
      f₀ * Real.exp (r * x) * (1 + (K - f₀) / f₀ * Real.exp (-r * x))
          = f₀ * Real.exp (r * x) +
              f₀ * ((K - f₀) / f₀) * (Real.exp (r * x) * Real.exp (-r * x)) := by ring
      _ = f₀ * Real.exp (r * x) + (K - f₀) * 1 := by
            rw [hexp, mul_div_cancel₀ _ hf₀]
      _ = K * (1 + f₀ / K * (Real.exp (r * x) - 1)) := by
            field_simp
            ring
  intro hzero
  rw [hzero, mul_zero] at hrel
  exact mul_ne_zero hK hD hrel.symm

/-- Equivalence between the carrying-capacity-rescaled classical logistic function $F(x) / K$ and
the normalized logistic function $\tilde{F}(x) = \frac{1}{1 + \mu e^{-rx}}$ with
$\mu = -\alpha K$, valid whenever $f_0 \ne 0$, $K \ne 0$, and
$1 + \frac{f_0}{K}(e^{rx} - 1) \ne 0$. -/
theorem logisticFn_div_eq_normLogisticFn {f₀ K r x : ℝ} (hf₀ : f₀ ≠ 0) (hK : K ≠ 0)
    (hD : 1 + f₀ / K * (Real.exp (r * x) - 1) ≠ 0) :
    logisticFn f₀ K r x / K = normLogisticFn (logisticMu f₀ K) r x := by
  have hD' : 1 + logisticMu f₀ K * Real.exp (-r * x) ≠ 0 :=
    one_add_logisticMu_mul_exp_ne_zero hf₀ hK hD
  have hexp : Real.exp (r * x) * Real.exp (-r * x) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [logisticFn_apply, normLogisticFn_apply, div_div, div_eq_div_iff (mul_ne_zero hD hK) hD']
  rw [logisticMu_eq hf₀ hK]
  calc
    f₀ * Real.exp (r * x) * (1 + (K - f₀) / f₀ * Real.exp (-r * x))
        = f₀ * Real.exp (r * x) +
            f₀ * ((K - f₀) / f₀) * (Real.exp (r * x) * Real.exp (-r * x)) := by ring
    _ = f₀ * Real.exp (r * x) + (K - f₀) * 1 := by
          rw [hexp, mul_div_cancel₀ _ hf₀]
    _ = 1 * ((1 + f₀ / K * (Real.exp (r * x) - 1)) * K) := by
          field_simp
          ring

/-- Global normalization identity $F(x) / K = \tilde{F}(x)$ across all $r, x \in \mathbb{R}$ when
$0 < f_0 \le K$. -/
theorem logisticFn_div_eq_normLogisticFn_of_pos_le {f₀ K : ℝ} (hf₀ : 0 < f₀) (hfK : f₀ ≤ K)
    (r x : ℝ) :
    logisticFn f₀ K r x / K = normLogisticFn (logisticMu f₀ K) r x :=
  logisticFn_div_eq_normLogisticFn hf₀.ne' (lt_of_lt_of_le hf₀ hfK).ne'
    (one_add_div_mul_exp_sub_one_pos hf₀ hfK r x).ne'

/-- For $\mu \ge 0$, the denominator $1 + \mu e^{-rx}$ of `normLogisticFn` is strictly positive
everywhere. -/
theorem one_add_mul_exp_pos_of_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (r x : ℝ) :
    0 < 1 + μ * Real.exp (-r * x) := by
  have hnonneg : 0 ≤ μ * Real.exp (-r * x) := mul_nonneg hμ (Real.exp_pos _).le
  linarith

/-- For $\mu \ge 0$, the normalized logistic function is strictly positive everywhere. -/
theorem normLogisticFn_pos_of_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (r x : ℝ) :
    0 < normLogisticFn μ r x := by
  rw [normLogisticFn_apply]
  exact one_div_pos.mpr (one_add_mul_exp_pos_of_nonneg hμ r x)

/-- For $\mu \ge 0$, the normalized logistic function is bounded above by $1$ everywhere. -/
theorem normLogisticFn_le_one_of_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (r x : ℝ) :
    normLogisticFn μ r x ≤ 1 := by
  rw [normLogisticFn_apply, div_le_one (one_add_mul_exp_pos_of_nonneg hμ r x)]
  have hnonneg : 0 ≤ μ * Real.exp (-r * x) := mul_nonneg hμ (Real.exp_pos _).le
  linarith

/-- Whenever $1 + \mu e^{-rx} \ne 0$, the normalized logistic function $\tilde{F}$ is
differentiable at $x$ with derivative $r(1 - \tilde{F}(x))\tilde{F}(x)$. -/
theorem hasDerivAt_normLogisticFn {μ r x : ℝ} (hD : 1 + μ * Real.exp (-r * x) ≠ 0) :
    HasDerivAt (normLogisticFn μ r)
      (r * (1 - normLogisticFn μ r x) * normLogisticFn μ r x) x := by
  have hE : HasDerivAt (fun y ↦ Real.exp (-r * y)) (-r * Real.exp (-r * x)) x :=
    hasDerivAt_exp_const_mul (-r) x
  have hDen :
      HasDerivAt (fun y ↦ 1 + μ * Real.exp (-r * y)) (μ * (-r * Real.exp (-r * x))) x := by
    simpa using (hE.const_mul μ).const_add 1
  refine ((hasDerivAt_const x (1 : ℝ)).div hDen hD).congr_deriv ?_
  rw [normLogisticFn_apply]
  set E := Real.exp (-r * x)
  set D := 1 + μ * E
  field_simp
  dsimp only [D]
  ring

/-- Normalized logistic differential equation $\tilde{F}'(x) = r(1 - \tilde{F}(x))\tilde{F}(x)$ at
any point $x$ where $1 + \mu e^{-rx} \ne 0$. -/
theorem deriv_normLogisticFn {μ r x : ℝ} (hD : 1 + μ * Real.exp (-r * x) ≠ 0) :
    deriv (normLogisticFn μ r) x =
      r * (1 - normLogisticFn μ r x) * normLogisticFn μ r x :=
  (hasDerivAt_normLogisticFn hD).deriv

/-- Global differentiability and derivative formula for `normLogisticFn` across all
$r, x \in \mathbb{R}$ when $\mu \ge 0$. -/
theorem hasDerivAt_normLogisticFn_of_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (r x : ℝ) :
    HasDerivAt (normLogisticFn μ r)
      (r * (1 - normLogisticFn μ r x) * normLogisticFn μ r x) x :=
  hasDerivAt_normLogisticFn (one_add_mul_exp_pos_of_nonneg hμ r x).ne'

/-- Global normalized logistic differential equation
$\tilde{F}'(x) = r(1 - \tilde{F}(x))\tilde{F}(x)$ across all $r, x \in \mathbb{R}$ when
$\mu \ge 0$. -/
theorem deriv_normLogisticFn_of_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (r x : ℝ) :
    deriv (normLogisticFn μ r) x =
      r * (1 - normLogisticFn μ r x) * normLogisticFn μ r x :=
  (hasDerivAt_normLogisticFn_of_nonneg hμ r x).deriv

/-! ### Bi-rate generalized logistic function and competing-sign decay -/

/-- The bi-rate generalized logistic function
$\tilde{F}(x) = \frac{1}{1 + \mu(e^{-r_1 x} + e^{-r_2 x})}$ driven by two exponential rate
parameters $r_1, r_2$. -/
def biRateLogisticFn (μ r₁ r₂ x : ℝ) : ℝ :=
  1 / (1 + μ * (Real.exp (-r₁ * x) + Real.exp (-r₂ * x)))

/-- Explicit formula for `biRateLogisticFn`. -/
theorem biRateLogisticFn_def (μ r₁ r₂ x : ℝ) :
    biRateLogisticFn μ r₁ r₂ x =
      1 / (1 + μ * (Real.exp (-r₁ * x) + Real.exp (-r₂ * x))) :=
  rfl

@[simp, grind =]
theorem biRateLogisticFn_apply (μ r₁ r₂ x : ℝ) :
    biRateLogisticFn μ r₁ r₂ x =
      1 / (1 + μ * (Real.exp (-r₁ * x) + Real.exp (-r₂ * x))) :=
  rfl

/-- Symmetry of the bi-rate logistic function in the two rate parameters $r_1$ and $r_2$. -/
theorem biRateLogisticFn_comm (μ r₁ r₂ x : ℝ) :
    biRateLogisticFn μ r₁ r₂ x = biRateLogisticFn μ r₂ r₁ x := by
  simp [add_comm]

/-- The modulation coefficient $\Delta = -\mu \frac{r_2 - r_1}{r_1}$ weighting $e^{-r_2 x}$ in the
effective carrying-capacity factor of the bi-rate logistic differential equation. -/
def biRateDelta (μ r₁ r₂ : ℝ) : ℝ :=
  -μ * ((r₂ - r₁) / r₁)

/-- Explicit formula for `biRateDelta`. -/
theorem biRateDelta_def (μ r₁ r₂ : ℝ) :
    biRateDelta μ r₁ r₂ = -μ * ((r₂ - r₁) / r₁) :=
  rfl

@[simp, grind =]
theorem biRateDelta_apply (μ r₁ r₂ : ℝ) :
    biRateDelta μ r₁ r₂ = -μ * ((r₂ - r₁) / r₁) :=
  rfl

/-- For $\mu \ge 0$, the denominator $1 + \mu(e^{-r_1 x} + e^{-r_2 x})$ of `biRateLogisticFn` is
strictly positive for all $r_1, r_2, x \in \mathbb{R}$. -/
theorem one_add_mul_exp_add_exp_pos_of_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (r₁ r₂ x : ℝ) :
    0 < 1 + μ * (Real.exp (-r₁ * x) + Real.exp (-r₂ * x)) := by
  have hexp : 0 < Real.exp (-r₁ * x) + Real.exp (-r₂ * x) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hnonneg : 0 ≤ μ * (Real.exp (-r₁ * x) + Real.exp (-r₂ * x)) :=
    mul_nonneg hμ hexp.le
  linarith

/-- For $\mu \ge 0$, the bi-rate logistic function is strictly positive everywhere. -/
theorem biRateLogisticFn_pos_of_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (r₁ r₂ x : ℝ) :
    0 < biRateLogisticFn μ r₁ r₂ x := by
  rw [biRateLogisticFn_apply]
  exact one_div_pos.mpr (one_add_mul_exp_add_exp_pos_of_nonneg hμ r₁ r₂ x)

/-- For $\mu \ge 0$, the bi-rate logistic function is bounded above by $1$ everywhere. -/
theorem biRateLogisticFn_le_one_of_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (r₁ r₂ x : ℝ) :
    biRateLogisticFn μ r₁ r₂ x ≤ 1 := by
  rw [biRateLogisticFn_apply, div_le_one (one_add_mul_exp_add_exp_pos_of_nonneg hμ r₁ r₂ x)]
  have hexp : 0 ≤ Real.exp (-r₁ * x) + Real.exp (-r₂ * x) :=
    add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hnonneg : 0 ≤ μ * (Real.exp (-r₁ * x) + Real.exp (-r₂ * x)) := mul_nonneg hμ hexp
  linarith

/-- Whenever $r_1 \ne 0$ and $1 + \mu(e^{-r_1 x} + e^{-r_2 x}) \ne 0$, the bi-rate logistic
function $\tilde{F}$ is differentiable at $x$ with derivative
$r_1 [1 - (1 + \Delta e^{-r_2 x})\tilde{F}(x)]\tilde{F}(x)$, where
$\Delta = -\mu \frac{r_2 - r_1}{r_1}$. -/
theorem hasDerivAt_biRateLogisticFn {μ r₁ r₂ x : ℝ} (hr₁ : r₁ ≠ 0)
    (hD : 1 + μ * (Real.exp (-r₁ * x) + Real.exp (-r₂ * x)) ≠ 0) :
    HasDerivAt (biRateLogisticFn μ r₁ r₂)
      (r₁ * (1 - (1 + biRateDelta μ r₁ r₂ * Real.exp (-r₂ * x)) * biRateLogisticFn μ r₁ r₂ x) *
        biRateLogisticFn μ r₁ r₂ x) x := by
  have hE₁ : HasDerivAt (fun y ↦ Real.exp (-r₁ * y)) (-r₁ * Real.exp (-r₁ * x)) x :=
    hasDerivAt_exp_const_mul (-r₁) x
  have hE₂ : HasDerivAt (fun y ↦ Real.exp (-r₂ * y)) (-r₂ * Real.exp (-r₂ * x)) x :=
    hasDerivAt_exp_const_mul (-r₂) x
  have hDen :
      HasDerivAt (fun y ↦ 1 + μ * (Real.exp (-r₁ * y) + Real.exp (-r₂ * y)))
        (μ * (-r₁ * Real.exp (-r₁ * x) + -r₂ * Real.exp (-r₂ * x))) x := by
    simpa using ((hE₁.add hE₂).const_mul μ).const_add 1
  refine ((hasDerivAt_const x (1 : ℝ)).div hDen hD).congr_deriv ?_
  rw [biRateLogisticFn_apply, biRateDelta_apply]
  set E₁ := Real.exp (-r₁ * x)
  set E₂ := Real.exp (-r₂ * x)
  set D := 1 + μ * (E₁ + E₂)
  field_simp
  dsimp only [D]
  ring

/-- Bi-rate logistic differential equation
$\tilde{F}'(x) = r_1 [1 - (1 + \Delta e^{-r_2 x})\tilde{F}(x)]\tilde{F}(x)$ at any point $x$ where
$r_1 \ne 0$ and $1 + \mu(e^{-r_1 x} + e^{-r_2 x}) \ne 0$. -/
theorem deriv_biRateLogisticFn {μ r₁ r₂ x : ℝ} (hr₁ : r₁ ≠ 0)
    (hD : 1 + μ * (Real.exp (-r₁ * x) + Real.exp (-r₂ * x)) ≠ 0) :
    deriv (biRateLogisticFn μ r₁ r₂) x =
      r₁ * (1 - (1 + biRateDelta μ r₁ r₂ * Real.exp (-r₂ * x)) * biRateLogisticFn μ r₁ r₂ x) *
        biRateLogisticFn μ r₁ r₂ x :=
  (hasDerivAt_biRateLogisticFn hr₁ hD).deriv

/-- Global differentiability and derivative formula for `biRateLogisticFn` across all
$r_2, x \in \mathbb{R}$ when $\mu \ge 0$ and $r_1 \ne 0$. -/
theorem hasDerivAt_biRateLogisticFn_of_nonneg {μ r₁ : ℝ} (hμ : 0 ≤ μ) (hr₁ : r₁ ≠ 0)
    (r₂ x : ℝ) :
    HasDerivAt (biRateLogisticFn μ r₁ r₂)
      (r₁ * (1 - (1 + biRateDelta μ r₁ r₂ * Real.exp (-r₂ * x)) * biRateLogisticFn μ r₁ r₂ x) *
        biRateLogisticFn μ r₁ r₂ x) x :=
  hasDerivAt_biRateLogisticFn hr₁ (one_add_mul_exp_add_exp_pos_of_nonneg hμ r₁ r₂ x).ne'

/-- Global bi-rate logistic differential equation
$\tilde{F}'(x) = r_1 [1 - (1 + \Delta e^{-r_2 x})\tilde{F}(x)]\tilde{F}(x)$ across all
$r_2, x \in \mathbb{R}$ when $\mu \ge 0$ and $r_1 \ne 0$. -/
theorem deriv_biRateLogisticFn_of_nonneg {μ r₁ : ℝ} (hμ : 0 ≤ μ) (hr₁ : r₁ ≠ 0) (r₂ x : ℝ) :
    deriv (biRateLogisticFn μ r₁ r₂) x =
      r₁ * (1 - (1 + biRateDelta μ r₁ r₂ * Real.exp (-r₂ * x)) * biRateLogisticFn μ r₁ r₂ x) *
        biRateLogisticFn μ r₁ r₂ x :=
  (hasDerivAt_biRateLogisticFn_of_nonneg hμ hr₁ r₂ x).deriv

private lemma tendsto_biRateLogisticFn_atTop_zero_of_neg_right {μ r₁ r₂ : ℝ} (hμ : 0 < μ)
    (hr₂ : r₂ < 0) :
    Tendsto (biRateLogisticFn μ r₁ r₂) atTop (𝓝 0) := by
  have hlin : Tendsto (fun x : ℝ ↦ -r₂ * x) atTop atTop :=
    Tendsto.const_mul_atTop (neg_pos.mpr hr₂) tendsto_id
  have hexp₂ : Tendsto (fun x : ℝ ↦ Real.exp (-r₂ * x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hlin
  have hsum : Tendsto (fun x : ℝ ↦ Real.exp (-r₁ * x) + Real.exp (-r₂ * x)) atTop atTop :=
    tendsto_atTop_mono (fun x ↦ le_add_of_nonneg_left (Real.exp_pos _).le) hexp₂
  have hden : Tendsto (fun x : ℝ ↦ 1 + μ * (Real.exp (-r₁ * x) + Real.exp (-r₂ * x))) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop hμ hsum)
  have hfun :
      biRateLogisticFn μ r₁ r₂ =
        fun x ↦ (1 + μ * (Real.exp (-r₁ * x) + Real.exp (-r₂ * x)))⁻¹ := by
    ext x
    simp [one_div]
  rw [hfun]
  exact tendsto_inv_atTop_zero.comp hden

/-- When $\mu > 0$ and the growth rates $r_1, r_2$ have opposite signs ($r_1 r_2 < 0$), competing
exponential effects drive the bi-rate logistic function to decay to $0$ as $x \to +\infty$. -/
theorem tendsto_biRateLogisticFn_atTop_zero_of_mul_neg {μ r₁ r₂ : ℝ} (hμ : 0 < μ)
    (hr : r₁ * r₂ < 0) :
    Tendsto (biRateLogisticFn μ r₁ r₂) atTop (𝓝 0) := by
  rcases mul_neg_iff.mp hr with ⟨_, hr₂⟩ | ⟨hr₁, _⟩
  · exact tendsto_biRateLogisticFn_atTop_zero_of_neg_right hμ hr₂
  · have hcomm : biRateLogisticFn μ r₁ r₂ = biRateLogisticFn μ r₂ r₁ :=
      funext (biRateLogisticFn_comm μ r₁ r₂)
    rw [hcomm]
    exact tendsto_biRateLogisticFn_atTop_zero_of_neg_right hμ hr₁

/-- Concrete competing-sign decay witness: for $\mu = 1$, $r_1 = 1$, and $r_2 = -1$, the bi-rate
logistic function decays to $0$ as $x \to +\infty$. -/
theorem tendsto_biRateLogisticFn_one_one_neg_one_atTop :
    Tendsto (biRateLogisticFn 1 1 (-1)) atTop (𝓝 0) :=
  tendsto_biRateLogisticFn_atTop_zero_of_mul_neg zero_lt_one (by norm_num)

/-- When both growth rates $r_1, r_2$ are strictly positive, the bi-rate logistic function
saturates to $1$ as $x \to +\infty$. -/
theorem tendsto_biRateLogisticFn_atTop_one_of_pos (μ : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) :
    Tendsto (biRateLogisticFn μ r₁ r₂) atTop (𝓝 1) := by
  have hexp₁ : Tendsto (fun x : ℝ ↦ Real.exp (-r₁ * x)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr₁)
  have hexp₂ : Tendsto (fun x : ℝ ↦ Real.exp (-r₂ * x)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr₂)
  have hden :
      Tendsto (fun x : ℝ ↦ 1 + μ * (Real.exp (-r₁ * x) + Real.exp (-r₂ * x))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add ((hexp₁.add hexp₂).const_mul μ)
  have hfun :
      biRateLogisticFn μ r₁ r₂ =
        fun x ↦ (1 + μ * (Real.exp (-r₁ * x) + Real.exp (-r₂ * x)))⁻¹ := by
    ext x
    simp [one_div]
  have hinv := hden.inv₀ one_ne_zero
  rwa [inv_one, ← hfun] at hinv

end

end Papers.arxiv_2308_06135
