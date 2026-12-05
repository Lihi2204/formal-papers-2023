module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Marquette, Junze Zhang, Yao-Zhong
   Zhang, "Infinite dimensional representations of cubic and quintic algebras and special
   functions", arXiv:2302.11945 (v1), https://arxiv.org/abs/2302.11945, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04155-2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Whittaker Functions and Separated ODEs for $D_{\mathrm{III}}$ and $\mathfrak{Q}(5)$

This module defines the Whittaker functions `whittakerM` and `whittakerW` via Kummer's confluent
hypergeometric function `Complex.kummerM`
(`PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer`), proves Whittaker's second-order
linear ODE on `Complex.slitPlane`, and derives the exact coordinate-transformed ODEs used in
Sections 3.3 ($D_{\mathrm{III}}$) and 4 ($\mathfrak{Q}(5)$) of Marquette–Zhang–Zhang
(`arXiv:2302.11945v1`).

## Main declarations

* `whittakerM`, `whittakerW`: Whittaker functions $M_{\kappa,\mu}(z)$ and $W_{\kappa,\mu}(z)$ on
  `ℂ`.
* `whittakerM_ode`, `whittakerW_ode`: Whittaker's differential equation
  $z^2 W''(z) + (-z^2/4 + \kappa z + 1/4 - \mu^2) W(z) = 0$ on `Complex.slitPlane`.
* `whittaker_exp_ode`: exponential coordinate reduction for $D_{\mathrm{III}}$ (lines 599–602).
* `whittaker_linear_ode`: affine radial reduction $X''(x) + (-k^2 + (1/4 - \mu^2)/(x+u)^2) X(x) = 0$
  for $\mathfrak{Q}(5)$ (lines 766–769).

## Source correspondence

* Section 3.3 (lines 599–602) and Section 4 (lines 766–769) of `arXiv:2302.11945v1`.

## Formalization Notes

* In `arXiv:2302.11945v1` lines 601–602 ($D_{\mathrm{III}}$), the Whittaker argument and first
  index were misprinted; the exact separated ODE holds with `z(v) = 2 √(β E) exp(v)` and
  `κ_W = (2 α E + c₃) / (2 √(β E))`.
* In `arXiv:2302.11945v1` lines 768–769 ($\mathfrak{Q}(5)$), the Whittaker second index omitted
  `E` (`√(4 + c₀²) / (2 c₀)` vs the true `√(c₀² + 4 E) / (2 c₀)`) and `z(x)` misprinted
  `4 a₂ E √λ / c₁ + 2 x √λ` in place of `2 √(-λ) (x + c₂ / c₁)`.
-/

public section

noncomputable section

open scoped Topology
open Complex Filter

namespace Papers.arxiv_2302_11945

/-- Whittaker's first function $M_{\kappa,\mu}(z) = e^{-z/2} z^{\mu + 1/2} \,
{}_1F_1(\mu - \kappa + 1/2; 2\mu + 1; z)$. -/
@[expose] def whittakerM (κ μ z : ℂ) : ℂ :=
  exp (-z / 2) * z ^ (μ + 1 / 2) * kummerM (μ - κ + 1 / 2) (2 * μ + 1) z

/-- Unfolding lemma for `whittakerM`. -/
theorem whittakerM_def (κ μ z : ℂ) :
    whittakerM κ μ z =
      exp (-z / 2) * z ^ (μ + 1 / 2) * kummerM (μ - κ + 1 / 2) (2 * μ + 1) z :=
  rfl

/-- Whittaker's second function $W_{\kappa,\mu}(z)$, defined for non-half-integer `2 μ ∉ ℤ` by
the standard connection formula in terms of $M_{\kappa,\mu}$ and $M_{\kappa,-\mu}$ (and as `0`
on the removable integer locus). -/
@[expose] def whittakerW (κ μ z : ℂ) : ℂ :=
  (Gamma (-2 * μ) / Gamma (1 / 2 - μ - κ)) * whittakerM κ μ z +
    (Gamma (2 * μ) / Gamma (1 / 2 + μ - κ)) * whittakerM κ (-μ) z

/-- Unfolding lemma for `whittakerW`. -/
theorem whittakerW_def (κ μ z : ℂ) :
    whittakerW κ μ z =
      (Gamma (-2 * μ) / Gamma (1 / 2 - μ - κ)) * whittakerM κ μ z +
        (Gamma (2 * μ) / Gamma (1 / 2 + μ - κ)) * whittakerM κ (-μ) z :=
  rfl

private lemma hasDerivAt_slitPlane_cpow_const {z : ℂ} (hz : z ∈ slitPlane) (p : ℂ) :
    HasDerivAt (fun w : ℂ ↦ w ^ p) (p * z ^ (p - 1)) z := by
  simpa using (hasDerivAt_id z).cpow_const hz

private lemma differentiableAt_kummerM (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    DifferentiableAt ℂ (kummerM a b) z :=
  (hasDerivAt_kummerM a hb z).differentiableAt

private lemma differentiableAt_kummerM_deriv (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0)
    (z : ℂ) : DifferentiableAt ℂ (deriv (kummerM a b)) z := by
  have hb1 : ∀ n : ℕ, b + 1 + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hb (n + 1)
  have hfun : deriv (kummerM a b) = fun w ↦ a / b * kummerM (a + 1) (b + 1) w :=
    funext (deriv_kummerM a hb)
  rw [hfun]
  exact (differentiableAt_kummerM (a + 1) hb1 z).const_mul (a / b)

private lemma hasDerivAt_whittaker_factor {z : ℂ} (hz : z ∈ slitPlane) (r : ℂ) :
    HasDerivAt (fun w : ℂ ↦ exp (-w / 2) * w ^ r)
      ((-1 / 2 + r / z) * (exp (-z / 2) * z ^ r)) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hexp : HasDerivAt (fun w : ℂ ↦ exp (-w / 2)) ((-1 / 2) * exp (-z / 2)) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ -w / 2) (-1 / 2) z := by
      simpa using ((hasDerivAt_id z).neg.div_const (2 : ℂ))
    simpa [mul_comm] using hlin.cexp
  have hpow : HasDerivAt (fun w : ℂ ↦ w ^ r) (r * z ^ (r - 1)) z :=
    hasDerivAt_slitPlane_cpow_const hz r
  refine (hexp.mul hpow).congr_deriv ?_
  have hcpow : z ^ r = z * z ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by ring]
    rw [cpow_add _ _ hz0, cpow_one]
    ring
  rw [hcpow]
  field_simp [hz0]

/-- `whittakerM κ μ` is twice differentiable on `Complex.slitPlane` whenever `2 μ + 1 + n ≠ 0`
for all `n : ℕ`. -/
theorem whittakerM_deriv_eq (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℕ, 2 * μ + 1 + n ≠ 0)
    {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (whittakerM κ μ)
      (((-1 / 2 + (μ + 1 / 2) / z) * (exp (-z / 2) * z ^ (μ + 1 / 2)) *
          kummerM (μ - κ + 1 / 2) (2 * μ + 1) z) +
        (exp (-z / 2) * z ^ (μ + 1 / 2) *
          deriv (kummerM (μ - κ + 1 / 2) (2 * μ + 1)) z)) z := by
  have hf := hasDerivAt_whittaker_factor hz (μ + 1 / 2)
  have hk := (differentiableAt_kummerM (μ - κ + 1 / 2) hμ z).hasDerivAt
  refine ((hf.mul hk).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
  · simp [whittakerM_def, mul_assoc]
  · ring

/-- **Whittaker's differential equation** for `whittakerM κ μ` on `Complex.slitPlane` whenever
`2 μ + 1 ∉ ℤ_{≤ 0}`. -/
theorem whittakerM_ode (κ μ : ℂ) (hμ : ∀ n : ℕ, 2 * μ + 1 + n ≠ 0)
    {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (whittakerM κ μ)) z +
      (-z ^ 2 / 4 + κ * z + (1 / 4 - μ ^ 2)) * whittakerM κ μ z = 0 := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  let a : ℂ := μ - κ + 1 / 2
  let b : ℂ := 2 * μ + 1
  let M : ℂ → ℂ := kummerM a b
  let r : ℂ := μ + 1 / 2
  have hM_ev : ∀ w ∈ slitPlane,
      deriv (whittakerM κ μ) w =
        (-1 / 2 + r / w) * (exp (-w / 2) * w ^ r) * M w +
          (exp (-w / 2) * w ^ r) * deriv M w := by
    intro w hw
    exact (whittakerM_deriv_eq κ hμ hw).deriv
  have hev : deriv (whittakerM κ μ) =ᶠ[𝓝 z] fun w ↦
      (-1 / 2 + r / w) * (exp (-w / 2) * w ^ r) * M w +
        (exp (-w / 2) * w ^ r) * deriv M w := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw using hM_ev w hw
  have hcoeff : HasDerivAt (fun w : ℂ ↦ -1 / 2 + r / w) (-r / z ^ 2) z := by
    have hinv : HasDerivAt (fun w : ℂ ↦ r * w⁻¹) (r * (-(z ^ 2)⁻¹)) z :=
      (hasDerivAt_inv hz0).const_mul r
    refine ((hasDerivAt_const z (-1 / 2 : ℂ)).add hinv).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ ?_) |>.congr_deriv ?_
    · simp [div_eq_mul_inv]
    · field_simp [hz0]; ring
  have hfac := hasDerivAt_whittaker_factor hz r
  have hM1 := (differentiableAt_kummerM a hμ z).hasDerivAt
  have hM2 := (differentiableAt_kummerM_deriv a hμ z).hasDerivAt
  have hterm1 := (hcoeff.mul hfac).mul hM1
  have hterm2 := hfac.mul hM2
  have htot := (hterm1.add hterm2).congr_of_eventuallyEq hev
  rw [htot.deriv, whittakerM_def]
  simp only [Pi.mul_apply]
  have hode := kummerM_ode a hμ z
  dsimp only [a, b, M, r] at hode ⊢
  set E : ℂ := exp (-z / 2) * z ^ (μ + 1 / 2)
  have hdiff :
      z ^ 2 *
          (((-(μ + 1 / 2) / z ^ 2 * E +
              (-1 / 2 + (μ + 1 / 2) / z) * ((-1 / 2 + (μ + 1 / 2) / z) * E)) *
                kummerM (μ - κ + 1 / 2) (2 * μ + 1) z +
              (-1 / 2 + (μ + 1 / 2) / z) * E *
                deriv (kummerM (μ - κ + 1 / 2) (2 * μ + 1)) z) +
            ((-1 / 2 + (μ + 1 / 2) / z) * E *
                deriv (kummerM (μ - κ + 1 / 2) (2 * μ + 1)) z +
              E * deriv (deriv (kummerM (μ - κ + 1 / 2) (2 * μ + 1))) z)) +
        (-z ^ 2 / 4 + κ * z + (1 / 4 - μ ^ 2)) *
          (E * kummerM (μ - κ + 1 / 2) (2 * μ + 1) z) =
        E * z * (z * deriv (deriv (kummerM (μ - κ + 1 / 2) (2 * μ + 1))) z +
          (2 * μ + 1 - z) * deriv (kummerM (μ - κ + 1 / 2) (2 * μ + 1)) z -
          (μ - κ + 1 / 2) * kummerM (μ - κ + 1 / 2) (2 * μ + 1) z) := by
    field_simp [hz0]
    ring
  rw [hdiff, hode]
  ring

/-- If `2 * μ` avoids all integers, so does `2 * (-μ)`. -/
theorem two_mul_neg_ne_int {μ : ℂ} (hμ : ∀ k : ℤ, 2 * μ ≠ k) : ∀ k : ℤ, 2 * (-μ) ≠ k :=
  fun k h ↦ hμ (-k) (by push_cast; linear_combination -h)

/-- If `2 * μ` avoids all integers, `2 * μ + 1 + n ≠ 0` for all `n : ℕ`. -/
theorem two_mul_add_one_add_nat_ne_zero {μ : ℂ} (hμ : ∀ k : ℤ, 2 * μ ≠ k) (n : ℕ) :
    2 * μ + 1 + n ≠ 0 :=
  fun h ↦ hμ (-((n + 1 : ℕ) : ℤ)) (by push_cast; linear_combination h)

/-- **Whittaker's differential equation** for `whittakerW κ μ` on `Complex.slitPlane` whenever
`2 μ ∉ ℤ`. -/
theorem whittakerW_ode (κ μ : ℂ) (hμ : ∀ k : ℤ, 2 * μ ≠ k) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (whittakerW κ μ)) z +
      (-z ^ 2 / 4 + κ * z + (1 / 4 - μ ^ 2)) * whittakerW κ μ z = 0 := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hμ₁ : ∀ n : ℕ, 2 * μ + 1 + n ≠ 0 := two_mul_add_one_add_nat_ne_zero hμ
  have hμ₂ : ∀ n : ℕ, 2 * (-μ) + 1 + n ≠ 0 :=
    two_mul_add_one_add_nat_ne_zero (two_mul_neg_ne_int hμ)
  have h1 := whittakerM_ode κ μ hμ₁ hz
  have h2 := whittakerM_ode κ (-μ) hμ₂ hz
  let c₁ : ℂ := Gamma (-2 * μ) / Gamma (1 / 2 - μ - κ)
  let c₂ : ℂ := Gamma (2 * μ) / Gamma (1 / 2 + μ - κ)
  have hderiv1 : deriv (whittakerW κ μ) =ᶠ[𝓝 z] fun w ↦
      c₁ * deriv (whittakerM κ μ) w + c₂ * deriv (whittakerM κ (-μ)) w := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    have hw1 := (whittakerM_deriv_eq κ hμ₁ hw).differentiableAt.hasDerivAt.const_mul c₁
    have hw2 := (whittakerM_deriv_eq κ hμ₂ hw).differentiableAt.hasDerivAt.const_mul c₂
    exact (hw1.add hw2).deriv
  have hdd1 : DifferentiableAt ℂ (deriv (whittakerM κ μ)) z := by
    have hM_ev : deriv (whittakerM κ μ) =ᶠ[𝓝 z] fun w ↦
        (-1 / 2 + (μ + 1 / 2) / w) * (exp (-w / 2) * w ^ (μ + 1 / 2)) *
            kummerM (μ - κ + 1 / 2) (2 * μ + 1) w +
          (exp (-w / 2) * w ^ (μ + 1 / 2)) *
            deriv (kummerM (μ - κ + 1 / 2) (2 * μ + 1)) w := by
      filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
      exact (whittakerM_deriv_eq κ hμ₁ hw).deriv
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hM_ev
    have hc : DifferentiableAt ℂ (fun w : ℂ ↦ -1 / 2 + (μ + 1 / 2) / w) z :=
      (differentiableAt_const _).add ((differentiableAt_const _).div differentiableAt_id hz0)
    have hf := (hasDerivAt_whittaker_factor hz (μ + 1 / 2)).differentiableAt
    exact ((hc.mul hf).mul (differentiableAt_kummerM (μ - κ + 1 / 2) hμ₁ z)).add
      (hf.mul (differentiableAt_kummerM_deriv (μ - κ + 1 / 2) hμ₁ z))
  have hdd2 : DifferentiableAt ℂ (deriv (whittakerM κ (-μ))) z := by
    have hM_ev : deriv (whittakerM κ (-μ)) =ᶠ[𝓝 z] fun w ↦
        (-1 / 2 + (-μ + 1 / 2) / w) * (exp (-w / 2) * w ^ (-μ + 1 / 2)) *
            kummerM (-μ - κ + 1 / 2) (2 * (-μ) + 1) w +
          (exp (-w / 2) * w ^ (-μ + 1 / 2)) *
            deriv (kummerM (-μ - κ + 1 / 2) (2 * (-μ) + 1)) w := by
      filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
      exact (whittakerM_deriv_eq κ hμ₂ hw).deriv
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hM_ev
    have hc : DifferentiableAt ℂ (fun w : ℂ ↦ -1 / 2 + (-μ + 1 / 2) / w) z :=
      (differentiableAt_const _).add ((differentiableAt_const _).div differentiableAt_id hz0)
    have hf := (hasDerivAt_whittaker_factor hz (-μ + 1 / 2)).differentiableAt
    exact ((hc.mul hf).mul (differentiableAt_kummerM (-μ - κ + 1 / 2) hμ₂ z)).add
      (hf.mul (differentiableAt_kummerM_deriv (-μ - κ + 1 / 2) hμ₂ z))
  have hderiv2 : deriv (deriv (whittakerW κ μ)) z =
      c₁ * deriv (deriv (whittakerM κ μ)) z + c₂ * deriv (deriv (whittakerM κ (-μ))) z := by
    have hd := (hdd1.hasDerivAt.const_mul c₁).add (hdd2.hasDerivAt.const_mul c₂)
    exact (hd.congr_of_eventuallyEq hderiv1).deriv
  rw [hderiv2, whittakerW_def]
  have hneg : (-μ) ^ 2 = μ ^ 2 := by ring
  rw [hneg] at h2
  dsimp only [c₁, c₂]
  linear_combination (Gamma (-2 * μ) / Gamma (1 / 2 - μ - κ)) * h1 +
    (Gamma (2 * μ) / Gamma (1 / 2 + μ - κ)) * h2

/-- Non-vanishing of `whittakerW κ μ` on the positive real axis whenever `0 < μ.re`,
`-2 μ + 1 ∉ ℤ_{≤ 0}`, and `Gamma (1 / 2 + μ - κ) ≠ 0`. -/
theorem whittakerW_ne_zero_of_re_pos {κ μ : ℂ} (hμre : 0 < μ.re)
    (hμ₂ : ∀ n : ℕ, 2 * (-μ) + 1 + n ≠ 0) (hΓ : Gamma (1 / 2 + μ - κ) ≠ 0) :
    ∃ x : ℝ, 0 < x ∧ whittakerW κ μ (x : ℂ) ≠ 0 := by
  let c₁ : ℂ := Gamma (-2 * μ) / Gamma (1 / 2 - μ - κ)
  let c₂ : ℂ := Gamma (2 * μ) / Gamma (1 / 2 + μ - κ)
  have h2μ_re : 0 < (2 * μ).re := by simp; linarith
  have hc₂ : c₂ ≠ 0 := div_ne_zero (Gamma_ne_zero_of_re_pos h2μ_re) hΓ
  have hμ₁ : ∀ n : ℕ, 2 * μ + 1 + n ≠ 0 := fun n h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re,
      Complex.natCast_re, zero_mul, sub_zero, Complex.zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let g : ℝ → ℂ := fun t ↦
    c₁ * (t : ℂ) ^ (2 * μ) * kummerM (μ - κ + 1 / 2) (2 * μ + 1) (t : ℂ) +
      c₂ * kummerM (-μ - κ + 1 / 2) (-2 * μ + 1) (t : ℂ)
  have htend : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 c₂) := by
    have hofR : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.continuousWithinAt
    have hM1 : Tendsto (fun t : ℝ ↦ kummerM (μ - κ + 1 / 2) (2 * μ + 1) (t : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : Tendsto (fun t : ℝ ↦ kummerM (μ - κ + 1 / 2) (2 * μ + 1) (t : ℂ))
          (𝓝[>] (0 : ℝ)) (𝓝 (kummerM (μ - κ + 1 / 2) (2 * μ + 1) (0 : ℂ))) :=
        (analyticOnNhd_kummerM (μ - κ + 1 / 2) hμ₁ (0 : ℂ)
          (Set.mem_univ _)).continuousAt.tendsto.comp hofR
      rwa [kummerM_zero_right] at hc
    have hM2 : Tendsto (fun t : ℝ ↦ kummerM (-μ - κ + 1 / 2) (-2 * μ + 1) (t : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hμ₂' : ∀ n : ℕ, -2 * μ + 1 + n ≠ 0 := fun n ↦ by simpa [neg_mul] using hμ₂ n
      have hc : Tendsto (fun t : ℝ ↦ kummerM (-μ - κ + 1 / 2) (-2 * μ + 1) (t : ℂ))
          (𝓝[>] (0 : ℝ)) (𝓝 (kummerM (-μ - κ + 1 / 2) (-2 * μ + 1) (0 : ℂ))) :=
        (analyticOnNhd_kummerM (-μ - κ + 1 / 2) hμ₂' (0 : ℂ)
          (Set.mem_univ _)).continuousAt.tendsto.comp hofR
      rwa [kummerM_zero_right] at hc
    have hnorm : Tendsto (fun t : ℝ ↦ ‖(t : ℂ) ^ (2 * μ)‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hr : Tendsto (fun t : ℝ ↦ t ^ (2 * μ).re) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Tendsto (fun t : ℝ ↦ t ^ (2 * μ).re) (𝓝[>] (0 : ℝ))
            (𝓝 ((0 : ℝ) ^ (2 * μ).re)) :=
          (Real.continuousAt_rpow_const (0 : ℝ) (2 * μ).re
            (Or.inr h2μ_re.le)).tendsto.mono_left nhdsWithin_le_nhds
        rwa [Real.zero_rpow h2μ_re.ne'] at hc
      refine hr.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact (Complex.norm_cpow_eq_rpow_re_of_pos ht (2 * μ)).symm
    have hcpow : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (2 * μ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    have hcomb : Tendsto (fun t : ℝ ↦
        c₁ * (t : ℂ) ^ (2 * μ) * kummerM (μ - κ + 1 / 2) (2 * μ + 1) (t : ℂ) +
        c₂ * kummerM (-μ - κ + 1 / 2) (-2 * μ + 1) (t : ℂ)) (𝓝[>] (0 : ℝ))
        (𝓝 (c₁ * 0 * 1 + c₂ * 1)) :=
      ((tendsto_const_nhds.mul hcpow).mul hM1).add (tendsto_const_nhds.mul hM2)
    simpa [g] using hcomb
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ g t ≠ 0 :=
    eventually_mem_nhdsWithin.and (htend.eventually (eventually_ne_nhds hc₂))
  obtain ⟨t, ht, hgt⟩ := hev.exists
  refine ⟨t, ht, ?_⟩
  have hW : whittakerW κ μ (t : ℂ) = exp (-(t : ℂ) / 2) * (t : ℂ) ^ (1 / 2 - μ) * g t := by
    have hsplit : (t : ℂ) ^ (μ + 1 / 2) = (t : ℂ) ^ (1 / 2 - μ) * (t : ℂ) ^ (2 * μ) := by
      rw [← Complex.cpow_add _ _ (ofReal_ne_zero.mpr ht.ne')]
      congr 1; ring
    have h1 : (-μ + 1 / 2 : ℂ) = 1 / 2 - μ := by ring
    have h2 : (2 * -μ + 1 : ℂ) = -2 * μ + 1 := by ring
    simp only [whittakerW_def, whittakerM_def, g, c₁, c₂, hsplit, h1, h2]
    ring
  rw [hW]
  refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) ?_) hgt
  rw [Ne, Complex.cpow_eq_zero_iff]
  rintro ⟨h0, _⟩
  exact ht.ne' (ofReal_eq_zero.mp h0)

/-- Concrete non-vanishing witness for `whittakerW 0 (1 / 4)` on `(0, ∞)`. -/
theorem whittakerW_zero_quarter_nonvanishing :
    ∃ x : ℝ, 0 < x ∧ whittakerW (0 : ℂ) (1 / 4 : ℂ) (x : ℂ) ≠ 0 := by
  refine whittakerW_ne_zero_of_re_pos (by norm_num) (fun n h ↦ ?_) (Gamma_ne_zero_of_re_pos ?_)
  · have h' : (2 * (-(1 / 4 : ℂ)) + 1 + (n : ℂ)) = ((1 / 2 + (n : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h'] at h
    have hr := Complex.ofReal_eq_zero.mp h
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · norm_num

/-- Coordinate reduction for $D_{\mathrm{III}}$ (Section 3.3, lines 599–602):
if `w` solves Whittaker's ODE on `Complex.slitPlane`, then $V(v) = e^{-v/2} w(C e^v)$ solves
$V''(v) = (\frac{C^2}{4} e^{2v} - \kappa C e^v + \mu^2) V(v)$. -/
theorem whittaker_exp_ode {κ μ C : ℂ} {w : ℂ → ℂ}
    (hw1 : ∀ z ∈ slitPlane, DifferentiableAt ℂ w z)
    (hw2 : ∀ z ∈ slitPlane, DifferentiableAt ℂ (deriv w) z)
    (hode : ∀ z ∈ slitPlane,
      z ^ 2 * deriv (deriv w) z + (-z ^ 2 / 4 + κ * z + (1 / 4 - μ ^ 2)) * w z = 0)
    {v : ℂ} (hv : C * exp v ∈ slitPlane) :
    deriv (deriv (fun t : ℂ ↦ exp (-t / 2) * w (C * exp t))) v =
      (C ^ 2 / 4 * exp (2 * v) - κ * C * exp v + μ ^ 2) *
        (exp (-v / 2) * w (C * exp v)) := by
  have hnhd : ∀ᶠ t in 𝓝 v, C * exp t ∈ slitPlane :=
    (isOpen_slitPlane.preimage (continuous_const.mul continuous_exp)).mem_nhds hv
  have he : ∀ t : ℂ, HasDerivAt (fun s : ℂ ↦ exp (-s / 2)) ((-1 / 2) * exp (-t / 2)) t := fun t ↦ by
    simpa [mul_comm] using ((hasDerivAt_id t).neg.div_const (2 : ℂ)).cexp
  have harg : ∀ t : ℂ, HasDerivAt (fun s : ℂ ↦ C * exp s) (C * exp t) t := fun t ↦
    (hasDerivAt_exp t).const_mul C
  have hd1 : deriv (fun t : ℂ ↦ exp (-t / 2) * w (C * exp t)) =ᶠ[𝓝 v] fun t ↦
      (-1 / 2) * exp (-t / 2) * w (C * exp t) +
        exp (-t / 2) * (C * exp t) * deriv w (C * exp t) := by
    filter_upwards [hnhd] with t ht
    refine (((he t).mul ((hw1 _ ht).hasDerivAt.comp t (harg t))).congr_deriv ?_).deriv
    dsimp only [Function.comp_def]; ring
  have hderiv2 : HasDerivAt (fun t ↦ (-1 / 2) * exp (-t / 2) * w (C * exp t) +
        exp (-t / 2) * (C * exp t) * deriv w (C * exp t))
      ((1 / 4) * exp (-v / 2) * w (C * exp v) +
        (C * exp v) ^ 2 * exp (-v / 2) * deriv (deriv w) (C * exp v)) v := by
    have hcomp1 := (hw1 _ hv).hasDerivAt.comp v (harg v)
    have hcomp2 := HasDerivAt.comp (h₂ := deriv w) v (hw2 _ hv).hasDerivAt (harg v)
    refine (((he v).const_mul (-1 / 2 : ℂ)).mul hcomp1 |>.add
      (((he v).mul (harg v)).mul hcomp2)).congr_deriv ?_
    simp only [Pi.mul_apply, Function.comp_def]; ring
  rw [hd1.deriv_eq, hderiv2.deriv,
    show exp (2 * v) = exp v ^ 2 by rw [_root_.two_mul, exp_add, sq]]
  linear_combination exp (-v / 2) * hode (C * exp v) hv

/-- Affine radial coordinate reduction for $\mathfrak{Q}(5)$ (Section 4, lines 766–769):
if `w` solves Whittaker's ODE with `κ = 0` on `Complex.slitPlane`, then $X(x) = w(2 k (x + u))$
solves $X''(x) + (-k^2 + (1/4 - \mu^2)/(x + u)^2) X(x) = 0$. -/
theorem whittaker_linear_ode {μ k u : ℂ} {w : ℂ → ℂ}
    (hw1 : ∀ z ∈ slitPlane, DifferentiableAt ℂ w z)
    (hw2 : ∀ z ∈ slitPlane, DifferentiableAt ℂ (deriv w) z)
    (hode : ∀ z ∈ slitPlane,
      z ^ 2 * deriv (deriv w) z + (-z ^ 2 / 4 + (1 / 4 - μ ^ 2)) * w z = 0)
    {x : ℂ} (hx : 2 * k * (x + u) ∈ slitPlane) (hxu : x + u ≠ 0) :
    deriv (deriv (fun t : ℂ ↦ w (2 * k * (t + u)))) x +
      (-k ^ 2 + (1 / 4 - μ ^ 2) / (x + u) ^ 2) * w (2 * k * (x + u)) = 0 := by
  have hlin : ∀ t : ℂ, HasDerivAt (fun s : ℂ ↦ 2 * k * (s + u)) (2 * k) t := by
    intro t
    simpa using ((hasDerivAt_id t).add_const u).const_mul (2 * k)
  have harg : ∀ᶠ t in 𝓝 x, 2 * k * (t + u) ∈ slitPlane :=
    (isOpen_slitPlane.preimage (by fun_prop)).mem_nhds hx
  have hd1 : deriv (fun t : ℂ ↦ w (2 * k * (t + u))) =ᶠ[𝓝 x]
      fun t ↦ (2 * k) * deriv w (2 * k * (t + u)) := by
    filter_upwards [harg] with t ht
    have hc : HasDerivAt (fun s : ℂ ↦ w (2 * k * (s + u)))
        (deriv w (2 * k * (t + u)) * (2 * k)) t :=
      (hw1 _ ht).hasDerivAt.comp t (hlin t)
    rw [hc.deriv]
    ring
  have hd2 : HasDerivAt (fun t : ℂ ↦ (2 * k) * deriv w (2 * k * (t + u)))
      ((2 * k) ^ 2 * deriv (deriv w) (2 * k * (x + u))) x := by
    have hc : HasDerivAt (fun s : ℂ ↦ deriv w (2 * k * (s + u)))
        (deriv (deriv w) (2 * k * (x + u)) * (2 * k)) x :=
      HasDerivAt.comp (h₂ := deriv w) x (hw2 _ hx).hasDerivAt (hlin x)
    refine (hc.const_mul (2 * k)).congr_deriv ?_
    ring
  rw [hd1.deriv_eq, hd2.deriv]
  have hode_x := hode (2 * k * (x + u)) hx
  have h2k : (2 * k * (x + u)) ^ 2 = 4 * k ^ 2 * (x + u) ^ 2 := by ring
  rw [h2k] at hode_x
  have hne : (x + u) ^ 2 ≠ 0 := pow_ne_zero 2 hxu
  field_simp [hne]
  linear_combination 4 * hode_x

end Papers.arxiv_2302_11945
