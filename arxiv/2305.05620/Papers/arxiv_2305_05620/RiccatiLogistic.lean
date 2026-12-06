module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Rządkowski, "Normalized logistic
   wavelets: Applications to COVID-19 data in Italy", arXiv:2305.05620 (v1),
   https://arxiv.org/abs/2305.05620v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.EulerianNumber
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Riccati Differential Equation and Higher Derivatives of the Logistic Function

This module formalizes the foundational properties of the general logistic function and the
Eulerian-number polynomial expansion for the higher-order derivatives of solutions to the
constant-coefficient Riccati differential equation, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_05620.logisticFun`: the general logistic function
  $x(t) = x_{\max} / (1 + e^{-s(t - t_0)})$ with saturation level $x_{\max}$, steepness $s$, and
  inflection time $t_0$.
- `Papers.arxiv_2305_05620.logisticFun_def`, `Papers.arxiv_2305_05620.logisticFun_apply`,
  `Papers.arxiv_2305_05620.logisticFun_inflection`, `Papers.arxiv_2305_05620.logisticFun_zero`,
  `Papers.arxiv_2305_05620.logisticFun_pos`, `Papers.arxiv_2305_05620.logisticFun_lt`,
  `Papers.arxiv_2305_05620.contDiff_logisticFun`: defining equations, evaluation at $t = t_0$
  and $t = 0$, strict bounds $0 < x(t) < x_{\max}$ for $x_{\max} > 0$, and $C^\infty$ smoothness.
- `Papers.arxiv_2305_05620.logisticInflectionTime` and
  `Papers.arxiv_2305_05620.logisticFun_initial_value`: the inflection time
  $t_0 = s^{-1} \log((x_{\max} - x_0)/x_0)$ realizing the initial condition $x(0) = x_0$.
- `Papers.arxiv_2305_05620.hasDerivAt_logisticFun`, `Papers.arxiv_2305_05620.deriv_logisticFun`,
  and `Papers.arxiv_2305_05620.deriv_logisticFun_riccati`: the first-order logistic differential
  equation $x'(t) = (s / x_{\max}) x(t) (x_{\max} - x(t))$ and its Riccati factorization.
- `Papers.arxiv_2305_05620.iteratedDeriv_riccati_solution` and
  `Papers.arxiv_2305_05620.contDiff_riccati_solution`: for any differentiable solution $x$ of
  $x'(t) = r (x(t) - x_1)(x(t) - x_2)$ over any normed field `𝕜` (in particular `ℝ` or `ℂ`), the
  $n$-th derivative ($n \ge 1$) is
  $$x^{(n)}(t) = r^n \sum_{k=0}^{n-1} \left\langle \begin{matrix} n \\ k \end{matrix}
  \right\rangle (x(t) - x_1)^{k+1} (x(t) - x_2)^{n - k}.$$
- `Papers.arxiv_2305_05620.iteratedDeriv_logisticFun`: specialization of the Riccati higher
  derivative formula to the general logistic function with $r = -s / x_{\max}$, $x_1 = 0$, and
  $x_2 = x_{\max}$.

## Source correspondence

- Section 1 (`logist_norm_gr.tex:73-108`, `arXiv:2305.05620v1`):
  - Eq. (1) (`logist_norm_gr.tex:75-77`): `hasDerivAt_logisticFun`, `deriv_logisticFun`.
  - Eq. (2) (`logist_norm_gr.tex:84-87`): `logisticFun`, `logisticFun_inflection`,
    `logisticFun_zero`, `logisticInflectionTime`, `logisticFun_initial_value`.
  - Eqs. (3)–(4) (`logist_norm_gr.tex:89-99`): `iteratedDeriv_riccati_solution`,
    `contDiff_riccati_solution`.
  - Eq. (5) (`logist_norm_gr.tex:102-105`): `iteratedDeriv_logisticFun`.

## Formalization Notes

- `iteratedDeriv_riccati_solution` and `contDiff_riccati_solution` are stated over arbitrary
  normed fields `𝕜₀` and `𝕜` with `NormedAlgebra 𝕜₀ 𝕜` (covering both real and complex constants
  $r, x_1, x_2$ and real- or complex-variable solutions as in `logist_norm_gr.tex:92`), and hold
  for $n \ge 1$ without requiring $r \neq 0$.
-/

public section

open Finset
open scoped ContDiff

namespace Papers.arxiv_2305_05620

/-! ### General logistic function and inflection time -/

/-- The general logistic function $x(t) = \frac{x_{\max}}{1 + e^{-s(t - t_0)}}$ with saturation
level $x_{\max}$, steepness parameter $s$, and inflection time $t_0$. -/
@[expose] noncomputable def logisticFun (xMax s t₀ t : ℝ) : ℝ :=
  xMax / (1 + Real.exp (-s * (t - t₀)))

/-- Unapplied defining equation for `logisticFun`. -/
theorem logisticFun_def (xMax s t₀ : ℝ) :
    logisticFun xMax s t₀ = fun t ↦ xMax / (1 + Real.exp (-s * (t - t₀))) :=
  rfl

/-- Pointwise defining equation for `logisticFun`. -/
theorem logisticFun_apply (xMax s t₀ t : ℝ) :
    logisticFun xMax s t₀ t = xMax / (1 + Real.exp (-s * (t - t₀))) :=
  rfl

/-- At the inflection time $t = t_0$, the logistic function takes half its saturation value:
$x(t_0) = x_{\max} / 2$. -/
@[simp, grind =]
theorem logisticFun_inflection (xMax s t₀ : ℝ) :
    logisticFun xMax s t₀ t₀ = xMax / 2 := by
  rw [logisticFun_apply]
  norm_num

/-- At $t = 0$, the logistic function evaluates to $x_{\max} / (1 + e^{s t_0})$. -/
@[simp, grind =]
theorem logisticFun_zero (xMax s t₀ : ℝ) :
    logisticFun xMax s t₀ 0 = xMax / (1 + Real.exp (s * t₀)) := by
  rw [logisticFun_apply]
  ring_nf

/-- For positive saturation level $x_{\max} > 0$, the logistic function is strictly positive
everywhere on $\mathbb{R}$. -/
theorem logisticFun_pos {xMax : ℝ} (hxMax : 0 < xMax) (s t₀ t : ℝ) :
    0 < logisticFun xMax s t₀ t := by
  rw [logisticFun_apply]
  exact div_pos hxMax (by positivity)

/-- For positive saturation level $x_{\max} > 0$, the logistic function is strictly bounded above
by $x_{\max}$ everywhere on $\mathbb{R}$. -/
theorem logisticFun_lt {xMax : ℝ} (hxMax : 0 < xMax) (s t₀ t : ℝ) :
    logisticFun xMax s t₀ t < xMax := by
  rw [logisticFun_apply, div_lt_iff₀ (by positivity)]
  have hexp : 0 < Real.exp (-s * (t - t₀)) := Real.exp_pos _
  nlinarith

/-- The general logistic function is smooth ($C^\infty$ and analytic) on $\mathbb{R}$ for all
real parameters $x_{\max}, s, t_0$. -/
theorem contDiff_logisticFun (xMax s t₀ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (logisticFun xMax s t₀) := by
  rw [logisticFun_def]
  have hden : ContDiff ℝ n (fun t : ℝ ↦ 1 + Real.exp (-s * (t - t₀))) :=
    contDiff_const.add ((contDiff_const.mul (contDiff_id.sub contDiff_const)).exp)
  exact contDiff_const.div hden fun t ↦ by positivity

/-- The inflection time $t_0 = \frac{1}{s} \log\left(\frac{x_{\max} - x_0}{x_0}\right)$
associated with an initial value $x_0 \in (0, x_{\max})$ and nonzero steepness $s$. -/
@[expose] noncomputable def logisticInflectionTime (xMax x₀ s : ℝ) : ℝ :=
  Real.log ((xMax - x₀) / x₀) / s

/-- Unapplied defining equation for `logisticInflectionTime`. -/
theorem logisticInflectionTime_def (xMax x₀ : ℝ) :
    logisticInflectionTime xMax x₀ = fun s ↦ Real.log ((xMax - x₀) / x₀) / s :=
  rfl

/-- Pointwise defining equation for `logisticInflectionTime`. -/
theorem logisticInflectionTime_apply (xMax x₀ s : ℝ) :
    logisticInflectionTime xMax x₀ s = Real.log ((xMax - x₀) / x₀) / s :=
  rfl

/-- Choosing $t_0 = s^{-1} \log((x_{\max} - x_0) / x_0)$ realizes the initial condition
$x(0) = x_0$ whenever $s \neq 0$ and $0 < x_0 < x_{\max}$. -/
theorem logisticFun_initial_value {xMax x₀ s : ℝ}
    (hs : s ≠ 0) (hx₀ : 0 < x₀) (hxMax : x₀ < xMax) :
    logisticFun xMax s (logisticInflectionTime xMax x₀ s) 0 = x₀ := by
  rw [logisticFun_zero, logisticInflectionTime_apply]
  have hratio : 0 < (xMax - x₀) / x₀ := div_pos (sub_pos.mpr hxMax) hx₀
  have hmul : s * (Real.log ((xMax - x₀) / x₀) / s) = Real.log ((xMax - x₀) / x₀) :=
    mul_div_cancel₀ _ hs
  rw [hmul, Real.exp_log hratio]
  have hx₀_ne : x₀ ≠ 0 := hx₀.ne'
  have hxMax_ne : xMax ≠ 0 := (hx₀.trans hxMax).ne'
  field_simp [hx₀_ne, hxMax_ne]
  ring

/-! ### Logistic differential equation -/

/-- The general logistic function is differentiable at every $t \in \mathbb{R}$ and satisfies
$x'(t) = \frac{s}{x_{\max}} x(t) (x_{\max} - x(t))$ whenever $x_{\max} \neq 0$. -/
theorem hasDerivAt_logisticFun {xMax : ℝ} (hxMax : xMax ≠ 0) (s t₀ t : ℝ) :
    HasDerivAt (logisticFun xMax s t₀)
      ((s / xMax) * logisticFun xMax s t₀ t * (xMax - logisticFun xMax s t₀ t)) t := by
  simp only [logisticFun_def]
  have hlin : HasDerivAt (fun u : ℝ ↦ -s * (u - t₀)) (-s) t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-s)
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-s * (u - t₀)))
      (Real.exp (-s * (t - t₀)) * (-s)) t :=
    hlin.exp
  have hden : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp (-s * (u - t₀)))
      (Real.exp (-s * (t - t₀)) * (-s)) t :=
    hexp.const_add 1
  have hden_ne : 1 + Real.exp (-s * (t - t₀)) ≠ 0 := by positivity
  have hquot : HasDerivAt (fun u : ℝ ↦ xMax / (1 + Real.exp (-s * (u - t₀))))
      ((-xMax * (Real.exp (-s * (t - t₀)) * (-s))) /
        (1 + Real.exp (-s * (t - t₀))) ^ 2) t := by
    simpa [div_eq_mul_inv, mul_assoc] using (hden.inv hden_ne).const_mul xMax
  convert hquot using 1
  field_simp [hxMax, hden_ne]
  ring

/-- Pointwise derivative formula $x'(t) = \frac{s}{x_{\max}} x(t) (x_{\max} - x(t))$ for the
general logistic function when $x_{\max} \neq 0$. -/
theorem deriv_logisticFun {xMax : ℝ} (hxMax : xMax ≠ 0) (s t₀ t : ℝ) :
    deriv (logisticFun xMax s t₀) t =
      (s / xMax) * logisticFun xMax s t₀ t * (xMax - logisticFun xMax s t₀ t) :=
  (hasDerivAt_logisticFun hxMax s t₀ t).deriv

/-- Riccati factorization $x'(t) = (-s / x_{\max}) (x(t) - 0)(x(t) - x_{\max})$ of the logistic
differential equation when $x_{\max} \neq 0$. -/
theorem deriv_logisticFun_riccati {xMax : ℝ} (hxMax : xMax ≠ 0) (s t₀ t : ℝ) :
    deriv (logisticFun xMax s t₀) t =
      (-s / xMax) * (logisticFun xMax s t₀ t - 0) * (logisticFun xMax s t₀ t - xMax) := by
  rw [deriv_logisticFun hxMax s t₀ t]
  ring

/-! ### Higher derivatives of constant-coefficient Riccati solutions -/

private lemma hasDerivAt_riccati_monomial {𝕜₀ 𝕜 : Type*} [NontriviallyNormedField 𝕜₀]
    [NormedField 𝕜] [NormedAlgebra 𝕜₀ 𝕜] {x : 𝕜₀ → 𝕜} {r x₁ x₂ : 𝕜} {t : 𝕜₀}
    (hx : HasDerivAt x (r * (x t - x₁) * (x t - x₂)) t) {n k : ℕ} (hk : k < n) :
    HasDerivAt (fun s ↦ (x s - x₁) ^ (k + 1) * (x s - x₂) ^ (n - k))
      (r * ((k + 1 : 𝕜) * (x t - x₁) ^ (k + 1) * (x t - x₂) ^ (n + 1 - k) +
        ((n - k : ℕ) : 𝕜) * (x t - x₁) ^ (k + 2) * (x t - x₂) ^ (n - k))) t := by
  have hu : HasDerivAt (fun s ↦ x s - x₁) (r * (x t - x₁) * (x t - x₂)) t := hx.sub_const x₁
  have hv : HasDerivAt (fun s ↦ x s - x₂) (r * (x t - x₁) * (x t - x₂)) t := hx.sub_const x₂
  have hu_pow : HasDerivAt (fun s ↦ (x s - x₁) ^ (k + 1))
      (((k + 1 : ℕ) : 𝕜) * (x t - x₁) ^ k * (r * (x t - x₁) * (x t - x₂))) t :=
    hu.pow (k + 1)
  have hv_pow : HasDerivAt (fun s ↦ (x s - x₂) ^ (n - k))
      (((n - k : ℕ) : 𝕜) * (x t - x₂) ^ (n - k - 1) * (r * (x t - x₁) * (x t - x₂))) t :=
    hv.pow (n - k)
  convert hu_pow.mul hv_pow using 1
  have h1 : n + 1 - k = (n - k) + 1 := by omega
  have h2 : n - k = (n - k - 1) + 1 := by omega
  rw [h1, h2]
  push_cast
  simp only [pow_succ]
  ring

private lemma eulerian_riccati_poly_step {𝕜 : Type*} [CommRing 𝕜] (m : ℕ) (u v : 𝕜) :
    (∑ k ∈ Finset.range (m + 1),
      (Nat.eulerian (m + 1) k : 𝕜) *
        ((k + 1 : 𝕜) * u ^ (k + 1) * v ^ (m + 2 - k) +
          ((m + 1 - k : ℕ) : 𝕜) * u ^ (k + 2) * v ^ (m + 1 - k))) =
      ∑ k ∈ Finset.range (m + 2),
        (Nat.eulerian (m + 2) k : 𝕜) * u ^ (k + 1) * v ^ (m + 2 - k) := by
  have hsplit :
      (∑ k ∈ Finset.range (m + 1),
        (Nat.eulerian (m + 1) k : 𝕜) *
          ((k + 1 : 𝕜) * u ^ (k + 1) * v ^ (m + 2 - k) +
            ((m + 1 - k : ℕ) : 𝕜) * u ^ (k + 2) * v ^ (m + 1 - k))) =
      (∑ k ∈ Finset.range (m + 1),
        (Nat.eulerian (m + 1) k : 𝕜) * (k + 1 : 𝕜) * u ^ (k + 1) * v ^ (m + 2 - k)) +
      (∑ k ∈ Finset.range (m + 1),
        (Nat.eulerian (m + 1) k : 𝕜) * ((m + 1 - k : ℕ) : 𝕜) *
          u ^ (k + 2) * v ^ (m + 1 - k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsplit]
  have hfirst :
      (∑ k ∈ Finset.range (m + 1),
        (Nat.eulerian (m + 1) k : 𝕜) * (k + 1 : 𝕜) * u ^ (k + 1) * v ^ (m + 2 - k)) =
      (Nat.eulerian (m + 2) 0 : 𝕜) * u ^ 1 * v ^ (m + 2) +
        ∑ j ∈ Finset.range m,
          (Nat.eulerian (m + 1) (j + 1) : 𝕜) * (j + 2 : 𝕜) *
            u ^ (j + 2) * v ^ (m + 1 - j) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.eulerian_succ_zero, Nat.cast_one, Nat.cast_zero, zero_add, Nat.sub_zero,
      one_mul, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : m + 2 - (j + 1) = m + 1 - j := by omega
    rw [hj]
    push_cast
    ring
  have hsecond :
      (∑ k ∈ Finset.range (m + 1),
        (Nat.eulerian (m + 1) k : 𝕜) * ((m + 1 - k : ℕ) : 𝕜) *
          u ^ (k + 2) * v ^ (m + 1 - k)) =
      (∑ j ∈ Finset.range m,
        (Nat.eulerian (m + 1) j : 𝕜) * ((m + 1 - j : ℕ) : 𝕜) *
          u ^ (j + 2) * v ^ (m + 1 - j)) +
      (Nat.eulerian (m + 2) (m + 1) : 𝕜) * u ^ (m + 2) * v ^ 1 := by
    rw [Finset.sum_range_succ]
    congr 1
    have hd1 : Nat.eulerian (m + 1) m = 1 := by
      simpa using Nat.eulerian_diag (Nat.succ_pos m)
    have hd2 : Nat.eulerian (m + 2) (m + 1) = 1 := by
      simpa using Nat.eulerian_diag (Nat.succ_pos (m + 1))
    have hsub : m + 1 - m = 1 := by omega
    rw [hd1, hd2, hsub]
    simp only [Nat.cast_one, mul_one]
  rw [hfirst, hsecond]
  have hmid :
      (∑ j ∈ Finset.range m,
        (Nat.eulerian (m + 1) (j + 1) : 𝕜) * (j + 2 : 𝕜) *
          u ^ (j + 2) * v ^ (m + 1 - j)) +
      (∑ j ∈ Finset.range m,
        (Nat.eulerian (m + 1) j : 𝕜) * ((m + 1 - j : ℕ) : 𝕜) *
          u ^ (j + 2) * v ^ (m + 1 - j)) =
      ∑ j ∈ Finset.range m,
        (Nat.eulerian (m + 2) (j + 1) : 𝕜) * u ^ (j + 2) * v ^ (m + 1 - j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.eulerian_succ_succ (m + 1) j]
    push_cast
    ring
  have hcombine :
      (Nat.eulerian (m + 2) 0 : 𝕜) * u ^ 1 * v ^ (m + 2) +
        (∑ j ∈ Finset.range m,
          (Nat.eulerian (m + 1) (j + 1) : 𝕜) * (j + 2 : 𝕜) *
            u ^ (j + 2) * v ^ (m + 1 - j)) +
        ((∑ j ∈ Finset.range m,
          (Nat.eulerian (m + 1) j : 𝕜) * ((m + 1 - j : ℕ) : 𝕜) *
            u ^ (j + 2) * v ^ (m + 1 - j)) +
          (Nat.eulerian (m + 2) (m + 1) : 𝕜) * u ^ (m + 2) * v ^ 1) =
      (Nat.eulerian (m + 2) 0 : 𝕜) * u ^ 1 * v ^ (m + 2) +
        (∑ j ∈ Finset.range m,
          (Nat.eulerian (m + 2) (j + 1) : 𝕜) * u ^ (j + 2) * v ^ (m + 1 - j)) +
        (Nat.eulerian (m + 2) (m + 1) : 𝕜) * u ^ (m + 2) * v ^ 1 := by
    rw [← hmid]
    ring
  rw [hcombine]
  have hrhs :
      (∑ k ∈ Finset.range (m + 2),
        (Nat.eulerian (m + 2) k : 𝕜) * u ^ (k + 1) * v ^ (m + 2 - k)) =
      (Nat.eulerian (m + 2) 0 : 𝕜) * u ^ 1 * v ^ (m + 2) +
        (∑ j ∈ Finset.range m,
          (Nat.eulerian (m + 2) (j + 1) : 𝕜) * u ^ (j + 2) * v ^ (m + 1 - j)) +
        (Nat.eulerian (m + 2) (m + 1) : 𝕜) * u ^ (m + 2) * v ^ 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_zero, zero_add]
    have htop : m + 2 - (m + 1) = 1 := by omega
    rw [htop]
    have hshift :
        (∑ j ∈ Finset.range m,
          (Nat.eulerian (m + 2) (j + 1) : 𝕜) * u ^ (j + 1 + 1) * v ^ (m + 2 - (j + 1))) =
        ∑ j ∈ Finset.range m,
          (Nat.eulerian (m + 2) (j + 1) : 𝕜) * u ^ (j + 2) * v ^ (m + 1 - j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : m + 2 - (j + 1) = m + 1 - j := by omega
      rw [hj]
    rw [hshift]
    ring
  exact hrhs.symm

/-- For any differentiable function $x : \mathbb{k}_0 \to \mathbb{k}$ solving the
constant-coefficient Riccati equation $x'(t) = r (x(t) - x_1)(x(t) - x_2)$ (in particular, for
real or complex constants $r, x_1, x_2$ and real or complex solutions), every higher-order
derivative ($n \ge 1$) is given by the Eulerian-number polynomial
$$x^{(n)}(t) = r^n \sum_{k=0}^{n-1} \left\langle \begin{matrix} n \\ k \end{matrix}
\right\rangle (x(t) - x_1)^{k+1} (x(t) - x_2)^{n - k}.$$ -/
theorem iteratedDeriv_riccati_solution {𝕜₀ 𝕜 : Type*} [NontriviallyNormedField 𝕜₀]
    [NormedField 𝕜] [NormedAlgebra 𝕜₀ 𝕜] {x : 𝕜₀ → 𝕜} {r x₁ x₂ : 𝕜}
    (hx : Differentiable 𝕜₀ x)
    (hode : ∀ t : 𝕜₀, deriv x t = r * (x t - x₁) * (x t - x₂))
    {n : ℕ} (hn : 1 ≤ n) (t : 𝕜₀) :
    iteratedDeriv n x t =
      r ^ n * ∑ k ∈ Finset.range n,
        (Nat.eulerian n k : 𝕜) * (x t - x₁) ^ (k + 1) * (x t - x₂) ^ (n - k) := by
  induction n, hn using Nat.le_induction generalizing t with
  | base =>
    rw [iteratedDeriv_one, hode t, Finset.sum_range_one]
    simp only [Nat.eulerian_succ_zero, Nat.cast_one, zero_add, pow_one, Nat.sub_zero]
    ring
  | succ n hn ih =>
    have hfun : iteratedDeriv n x = fun s ↦
        r ^ n * ∑ k ∈ Finset.range n,
          (Nat.eulerian n k : 𝕜) * (x s - x₁) ^ (k + 1) * (x s - x₂) ^ (n - k) :=
      funext ih
    rw [iteratedDeriv_succ, hfun]
    have hxt : HasDerivAt x (r * (x t - x₁) * (x t - x₂)) t := by
      rw [← hode t]
      exact (hx t).hasDerivAt
    have hterm : ∀ k ∈ Finset.range n,
        HasDerivAt
          (fun s ↦ (Nat.eulerian n k : 𝕜) * (x s - x₁) ^ (k + 1) * (x s - x₂) ^ (n - k))
          ((Nat.eulerian n k : 𝕜) * (r *
            ((k + 1 : 𝕜) * (x t - x₁) ^ (k + 1) * (x t - x₂) ^ (n + 1 - k) +
              ((n - k : ℕ) : 𝕜) * (x t - x₁) ^ (k + 2) * (x t - x₂) ^ (n - k)))) t := by
      intro k hk
      have hk_lt : k < n := Finset.mem_range.mp hk
      simpa only [mul_assoc] using
        (hasDerivAt_riccati_monomial hxt hk_lt).const_mul (Nat.eulerian n k : 𝕜)
    have hsum : HasDerivAt
        (fun s ↦ ∑ k ∈ Finset.range n,
          (Nat.eulerian n k : 𝕜) * (x s - x₁) ^ (k + 1) * (x s - x₂) ^ (n - k))
        (∑ k ∈ Finset.range n,
          (Nat.eulerian n k : 𝕜) * (r *
            ((k + 1 : 𝕜) * (x t - x₁) ^ (k + 1) * (x t - x₂) ^ (n + 1 - k) +
              ((n - k : ℕ) : 𝕜) * (x t - x₁) ^ (k + 2) * (x t - x₂) ^ (n - k)))) t := by
      simpa only [Finset.sum_fn] using HasDerivAt.sum hterm
    rw [(hsum.const_mul (r ^ n)).deriv]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hfactor :
        (∑ k ∈ Finset.range (m + 1),
          (Nat.eulerian (m + 1) k : 𝕜) * (r *
            ((k + 1 : 𝕜) * (x t - x₁) ^ (k + 1) * (x t - x₂) ^ (m + 2 - k) +
              ((m + 1 - k : ℕ) : 𝕜) * (x t - x₁) ^ (k + 2) * (x t - x₂) ^ (m + 1 - k)))) =
        r * ∑ k ∈ Finset.range (m + 1),
          (Nat.eulerian (m + 1) k : 𝕜) *
            ((k + 1 : 𝕜) * (x t - x₁) ^ (k + 1) * (x t - x₂) ^ (m + 2 - k) +
              ((m + 1 - k : ℕ) : 𝕜) * (x t - x₁) ^ (k + 2) * (x t - x₂) ^ (m + 1 - k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hfactor, eulerian_riccati_poly_step m (x t - x₁) (x t - x₂)]
    ring

/-- Every differentiable solution $x : \mathbb{k}_0 \to \mathbb{k}$ of the constant-coefficient
Riccati equation $x'(t) = r (x(t) - x_1)(x(t) - x_2)$ is automatically $C^\infty$ smooth. -/
theorem contDiff_riccati_solution {𝕜₀ 𝕜 : Type*} [NontriviallyNormedField 𝕜₀]
    [NormedField 𝕜] [NormedAlgebra 𝕜₀ 𝕜] {x : 𝕜₀ → 𝕜} {r x₁ x₂ : 𝕜}
    (hx : Differentiable 𝕜₀ x)
    (hode : ∀ t : 𝕜₀, deriv x t = r * (x t - x₁) * (x t - x₂))
    {n : ℕ∞} : ContDiff 𝕜₀ n x := by
  suffices h : ContDiff 𝕜₀ ∞ x from h.of_le (WithTop.coe_le_coe.mpr le_top)
  refine contDiff_of_differentiable_iteratedDeriv fun m _ ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using hx
  · have heq : iteratedDeriv m x = fun t ↦
        r ^ m * ∑ k ∈ Finset.range m,
          (Nat.eulerian m k : 𝕜) * (x t - x₁) ^ (k + 1) * (x t - x₂) ^ (m - k) :=
      funext (iteratedDeriv_riccati_solution hx hode hm)
    rw [heq]
    refine Differentiable.const_mul ?_ _
    refine Differentiable.fun_sum fun k _ ↦ ?_
    exact (((hx.sub_const x₁).pow (k + 1)).const_mul _).mul ((hx.sub_const x₂).pow (m - k))

/-! ### Higher derivatives of the general logistic function -/

/-- For $x_{\max} \neq 0$ and every $n \ge 1$, the $n$-th derivative of the general logistic
function $x(t) = x_{\max} / (1 + e^{-s(t - t_0)})$ is given by
$$x^{(n)}(t) = \left(-\frac{s}{x_{\max}}\right)^n \sum_{k=0}^{n-1}
\left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle
x(t)^{k+1} (x(t) - x_{\max})^{n - k}.$$ -/
theorem iteratedDeriv_logisticFun {xMax : ℝ} (hxMax : xMax ≠ 0) (s t₀ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    iteratedDeriv n (logisticFun xMax s t₀) t =
      (-s / xMax) ^ n * ∑ k ∈ Finset.range n,
        (Nat.eulerian n k : ℝ) * logisticFun xMax s t₀ t ^ (k + 1) *
          (logisticFun xMax s t₀ t - xMax) ^ (n - k) := by
  have hcd : ContDiff ℝ 1 (logisticFun xMax s t₀) := contDiff_logisticFun xMax s t₀
  have hx : Differentiable ℝ (logisticFun xMax s t₀) := hcd.differentiable (by simp)
  simpa only [sub_zero] using
    iteratedDeriv_riccati_solution hx (deriv_logisticFun_riccati hxMax s t₀) hn t

end Papers.arxiv_2305_05620
