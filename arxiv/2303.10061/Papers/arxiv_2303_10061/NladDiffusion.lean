module

public import PaperLib.Analysis.Semigroups.Constructions
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup

import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Nonlocal Advection Identity and One-Dimensional Diffusion Semigroup

This module formalizes the first part of Section 3 of Glenn Webb, *"The nonlocal advection
diffusion equation and the two-slit experiment in quantum mechanics"* (`arXiv:2303.10061v1`),
establishing:

1. **Nonlocal advection integral-to-difference identity**: for a continuous spatial profile
   $f : \mathbb{R} \to \mathbb{R}$ and sensing radius $L > 0$,
   $$\frac{\partial}{\partial x} \int_{-L}^L \beta\,f(x + \hat{x})
       \frac{\hat{x}}{|\hat{x}|}\,d\hat{x}
     = \beta\bigl(f(x + L) - 2 f(x) + f(x - L)\bigr),$$
   together with the three-level nonlocal advection operator at sensing radii $s$,
   $\frac{3s}{2b}$, and $\frac{5s}{2b}$.
2. **One-dimensional Gaussian diffusion kernel and contraction semigroup $T_\sigma(t)$ on
   $L^1(\mathbb{R})$**: the $\sqrt{\pi}$-normalized kernel
   $K_\sigma(t, x, y) = \frac{1}{2\sqrt{\pi\sigma t}} \exp(-(x - y)^2 / (4\sigma t))$ integrates
   to $1$ (whereas the literal kernel without $\sqrt{\pi}$ integrates to $\sqrt{\pi}$), satisfies
   $\partial_t K_\sigma = \sigma \partial_x^2 K_\sigma$, and generates the time-rescaled heat
   contraction semigroup $T_\sigma(t)$ on $L^1(\mathbb{R})$ with $\|T_\sigma(t)\| \le 1$,
   mass conservation $\int_{\mathbb{R}} (T_\sigma(t) f)(x)\,dx = \int_{\mathbb{R}} f(x)\,dx$,
   and positivity preservation.

## Main declarations

* `Papers.«arxiv-2303.10061».nonlocalAdvectionIntegral`,
  `Papers.«arxiv-2303.10061».nonlocalAdvectionIntegral_eq_sub`,
  `Papers.«arxiv-2303.10061».hasDerivAt_nonlocalAdvectionIntegral`,
  `Papers.«arxiv-2303.10061».hasDerivAt_nonlocalAdvectionIntegral_threeLevel`: nonlocal advection
  sign-kernel integrals and centered second-difference derivative identities.
* `Papers.«arxiv-2303.10061».nladDiffusionKernel`,
  `Papers.«arxiv-2303.10061».nladDiffusionKernelUnnormalized`,
  `Papers.«arxiv-2303.10061».integral_nladDiffusionKernelUnnormalized`,
  `Papers.«arxiv-2303.10061».deriv_nladDiffusionKernel_time_eq_mul_deriv_sq`: normalized and
  unnormalized Gaussian diffusion kernels and kernel PDE.
* `Papers.«arxiv-2303.10061».l1IntegralCLM`,
  `Papers.«arxiv-2303.10061».ae_nonneg_Lp_one_iff_norm_eq_integral`,
  `Papers.«arxiv-2303.10061».isClosed_ae_nonneg_Lp_one`: continuous $L^1(\mathbb{R})$ integral
  functional and closedness of the nonnegative $L^1(\mathbb{R})$ cone.
* `Papers.«arxiv-2303.10061».nladDiffusionSemigroup`,
  `Papers.«arxiv-2303.10061».integral_nladDiffusionSemigroup`,
  `Papers.«arxiv-2303.10061».ae_nonneg_nladDiffusionSemigroup`: diffusion contraction semigroup
  $T_\sigma(t)$ on $L^1(\mathbb{R})$, mass conservation, and positivity preservation.

## Source correspondence

* `QM-November21,2022.tex`:
  - Section 3 (`\label{s:NLAD}`), `\label{Eq3.1}`, `\label{Eq3.2}`:
    `nonlocalAdvectionIntegral`, `nonlocalAdvectionIntegral_eq_sub`,
    `hasDerivAt_sub_intervalIntegral_shift`, `hasDerivAt_nonlocalAdvectionIntegral`.
  - Section 3, `\label{Eq3.4}`: `hasDerivAt_nonlocalAdvectionIntegral_threeLevel`.
  - Section 3.1, `\label{Eq3.5}`: `nladDiffusionKernel`, `nladDiffusionKernel_eq_heatKernel`,
    `nladDiffusionKernelUnnormalized`, `integral_nladDiffusionKernelUnnormalized`,
    `nladDiffusionSemigroup`, `norm_nladDiffusionSemigroup_le`,
    `nladDiffusionSemigroup_ae_eq_integral`.
  - Section 3.1, `\label{Eq3.6}`: `hasDerivAt_nladDiffusionKernel_time`,
    `deriv_nladDiffusionKernel_time_eq_mul_deriv_sq`.
  - Section 3.1, `\label{Eq3.7}`: `integral_nladDiffusionSemigroup`,
    `ae_nonneg_nladDiffusionSemigroup`.
-/

public section

noncomputable section

open scoped Topology NNReal ENNReal Convolution
open Filter Set ContinuousLinearMap MeasureTheory TauCeti TauCeti.Semigroups

namespace Papers.arxiv_2303_10061

/-! ### 1. Nonlocal Advection Integral-to-Difference Identity -/

/-- Nonlocal advection integral of a spatial profile `f : ℝ → ℝ` with advection rate `β` and
sensing radius `L` against the sign kernel `u / |u|`. -/
def nonlocalAdvectionIntegral (β L : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in (-L)..L, β * f (x + u) * (u / |u|)

/-- Function-level unfolding of `nonlocalAdvectionIntegral`. -/
theorem nonlocalAdvectionIntegral_def (β L : ℝ) (f : ℝ → ℝ) :
    nonlocalAdvectionIntegral β L f = fun x ↦ ∫ u in (-L)..L, β * f (x + u) * (u / |u|) := by
  funext x; rw [nonlocalAdvectionIntegral]

/-- Pointwise evaluation of `nonlocalAdvectionIntegral`. -/
@[simp, grind =]
theorem nonlocalAdvectionIntegral_apply (β L : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    nonlocalAdvectionIntegral β L f x = ∫ u in (-L)..L, β * f (x + u) * (u / |u|) := by
  rw [nonlocalAdvectionIntegral]

private theorem intervalIntegrable_shift_const_mul {f : ℝ → ℝ} (hf : Continuous f)
    (β x a b : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ β * f (x + u)) volume a b :=
  (continuous_const.mul (hf.comp (continuous_const.add continuous_id'))).intervalIntegrable a b

private theorem ae_sign_eq_on_neg_to_zero (β x L : ℝ) (f : ℝ → ℝ) (hL : 0 ≤ L) :
    ∀ᵐ u : ℝ ∂volume, u ∈ Set.uIoc (-L) 0 →
      β * f (x + u) * (u / |u|) = -(β * f (x + u)) := by
  have h0 : ({(0 : ℝ)}ᶜ : Set ℝ) ∈ ae volume :=
    compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))
  filter_upwards [h0] with u hu0 hu
  rw [Set.uIoc_of_le (neg_nonpos.mpr hL)] at hu
  have hu_neg : u < 0 := lt_of_le_of_ne hu.2 hu0
  rw [abs_of_neg hu_neg, div_neg, div_self hu_neg.ne]
  ring

private theorem sign_eq_on_zero_to_pos (β x L : ℝ) (f : ℝ → ℝ) (hL : 0 ≤ L) :
    ∀ u ∈ Set.uIoc 0 L, β * f (x + u) * (u / |u|) = β * f (x + u) := by
  intro u hu
  rw [Set.uIoc_of_le hL] at hu
  have hu_pos : 0 < u := hu.1
  rw [abs_of_pos hu_pos, div_self hu_pos.ne', mul_one]

/-- For a continuous function `f : ℝ → ℝ` and `0 ≤ L`, the nonlocal advection integral with sign
kernel `u / |u|` splits into the difference of the forward and backward shift integrals on
`[0, L]` and `[-L, 0]`. -/
theorem nonlocalAdvectionIntegral_eq_sub {f : ℝ → ℝ} (hf : Continuous f) (β : ℝ)
    {L : ℝ} (hL : 0 ≤ L) (x : ℝ) :
    nonlocalAdvectionIntegral β L f x =
      (∫ u in (0 : ℝ)..L, β * f (x + u)) - ∫ u in (-L)..(0 : ℝ), β * f (x + u) := by
  rw [nonlocalAdvectionIntegral_apply]
  have hint_pos : IntervalIntegrable (fun u : ℝ ↦ β * f (x + u)) volume 0 L :=
    intervalIntegrable_shift_const_mul hf β x 0 L
  have hint_neg : IntervalIntegrable (fun u : ℝ ↦ β * f (x + u)) volume (-L) 0 :=
    intervalIntegrable_shift_const_mul hf β x (-L) 0
  have hae_pos : ∀ᵐ u : ℝ ∂volume, u ∈ Set.uIoc 0 L →
      β * f (x + u) = β * f (x + u) * (u / |u|) :=
    Eventually.of_forall fun u hu ↦ (sign_eq_on_zero_to_pos β x L f hL u hu).symm
  have hae_neg : ∀ᵐ u : ℝ ∂volume, u ∈ Set.uIoc (-L) 0 →
      -(β * f (x + u)) = β * f (x + u) * (u / |u|) :=
    (ae_sign_eq_on_neg_to_zero β x L f hL).mono fun u hu hmem ↦ (hu hmem).symm
  have hI_pos : IntervalIntegrable (fun u : ℝ ↦ β * f (x + u) * (u / |u|)) volume 0 L :=
    hint_pos.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae_pos)
  have hI_neg : IntervalIntegrable (fun u : ℝ ↦ β * f (x + u) * (u / |u|)) volume (-L) 0 :=
    hint_neg.neg.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae_neg)
  rw [← intervalIntegral.integral_add_adjacent_intervals hI_neg hI_pos,
    intervalIntegral.integral_congr_ae (ae_sign_eq_on_neg_to_zero β x L f hL),
    intervalIntegral.integral_congr_ae
      (Eventually.of_forall (sign_eq_on_zero_to_pos β x L f hL)),
    intervalIntegral.integral_neg]
  ring

private theorem hasDerivAt_intervalIntegral_shift {f : ℝ → ℝ} (hf : Continuous f)
    (a b x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ ∫ u in a..b, f (z + u)) (f (x + b) - f (x + a)) x := by
  have hprim (c : ℝ) : HasDerivAt (fun z : ℝ ↦ ∫ v in (0 : ℝ)..(z + c), f v) (f (x + c)) x := by
    have h1 : HasDerivAt (fun w : ℝ ↦ ∫ v in (0 : ℝ)..w, f v) (f (x + c)) (x + c) :=
      intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 (x + c))
        (hf.stronglyMeasurableAtFilter volume (𝓝 (x + c))) hf.continuousAt
    have h2 : HasDerivAt (fun z : ℝ ↦ z + c) 1 x := (hasDerivAt_id x).add_const c
    simpa only [Function.comp_def, smul_eq_mul, one_mul] using h1.scomp x h2
  have heq : (fun z : ℝ ↦ ∫ u in a..b, f (z + u)) =
      fun z : ℝ ↦ (∫ v in (0 : ℝ)..(z + b), f v) - ∫ v in (0 : ℝ)..(z + a), f v := by
    funext z
    rw [intervalIntegral.integral_comp_add_left f z, eq_sub_iff_add_eq',
      intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable 0 (z + a)) (hf.intervalIntegrable (z + a) (z + b))]
  rw [heq]
  exact (hprim b).sub (hprim a)

/-- The spatial derivative of the difference of shifted interval integrals
`(∫ u in 0..L, β * f (z + u)) - (∫ u in (-L)..0, β * f (z + u))` of a continuous function `f`
is the centered second difference `β * (f (x + L) - 2 * f x + f (x - L))`. -/
theorem hasDerivAt_sub_intervalIntegral_shift {f : ℝ → ℝ} (hf : Continuous f)
    (β L x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (∫ u in (0 : ℝ)..L, β * f (z + u)) -
        (∫ u in (-L)..(0 : ℝ), β * f (z + u)))
      (β * (f (x + L) - 2 * f x + f (x - L))) x := by
  have hpos : HasDerivAt (fun z : ℝ ↦ ∫ u in (0 : ℝ)..L, β * f (z + u))
      (β * f (x + L) - β * f (x + 0)) x :=
    hasDerivAt_intervalIntegral_shift (continuous_const.mul hf) 0 L x
  have hneg : HasDerivAt (fun z : ℝ ↦ ∫ u in (-L)..(0 : ℝ), β * f (z + u))
      (β * f (x + 0) - β * f (x + -L)) x :=
    hasDerivAt_intervalIntegral_shift (continuous_const.mul hf) (-L) 0 x
  refine (hpos.sub hneg).congr_deriv ?_
  rw [add_zero, ← sub_eq_add_neg]
  ring

/-- For a continuous function `f : ℝ → ℝ` and `0 < L`, the spatial derivative of the nonlocal
advection integral `nonlocalAdvectionIntegral β L f` at `x` is the centered second difference
`β * (f (x + L) - 2 * f x + f (x - L))`. -/
theorem hasDerivAt_nonlocalAdvectionIntegral {f : ℝ → ℝ} (hf : Continuous f)
    (β : ℝ) {L : ℝ} (hL : 0 < L) (x : ℝ) :
    HasDerivAt (nonlocalAdvectionIntegral β L f)
      (β * (f (x + L) - 2 * f x + f (x - L))) x := by
  have heq : nonlocalAdvectionIntegral β L f =
      fun z : ℝ ↦ (∫ u in (0 : ℝ)..L, β * f (z + u)) -
        (∫ u in (-L)..(0 : ℝ), β * f (z + u)) :=
    funext (nonlocalAdvectionIntegral_eq_sub hf β hL.le)
  rw [heq]
  exact hasDerivAt_sub_intervalIntegral_shift hf β L x

/-- Three-level nonlocal advection integral-to-difference derivative identity with sensing radii
`s`, `3 * s / (2 * b)`, and `5 * s / (2 * b)` for `0 < s` and `0 < b`. -/
theorem hasDerivAt_nonlocalAdvectionIntegral_threeLevel {f : ℝ → ℝ} (hf : Continuous f)
    (β₀ β₁ β₂ : ℝ) {s b : ℝ} (hs : 0 < s) (hb : 0 < b) (x : ℝ) :
    HasDerivAt
      (fun z : ℝ ↦ nonlocalAdvectionIntegral β₀ s f z +
        nonlocalAdvectionIntegral β₁ (3 * s / (2 * b)) f z +
        nonlocalAdvectionIntegral β₂ (5 * s / (2 * b)) f z)
      (β₀ * (f (x + s) - 2 * f x + f (x - s)) +
        β₁ * (f (x + 3 * s / (2 * b)) - 2 * f x + f (x - 3 * s / (2 * b))) +
        β₂ * (f (x + 5 * s / (2 * b)) - 2 * f x + f (x - 5 * s / (2 * b)))) x :=
  ((hasDerivAt_nonlocalAdvectionIntegral hf β₀ hs x).add
    (hasDerivAt_nonlocalAdvectionIntegral hf β₁ (by positivity) x)).add
    (hasDerivAt_nonlocalAdvectionIntegral hf β₂ (by positivity) x)

/-! ### 2. One-Dimensional Diffusion Kernel -/

/-- The normalized one-dimensional Gaussian diffusion kernel
`(1 / (2 * √(π * σ * t))) * exp (-(x - y)² / (4 * σ * t))`. -/
def nladDiffusionKernel (σ t x y : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt (Real.pi * σ * t))) * Real.exp (-(x - y) ^ 2 / (4 * σ * t))

/-- Function-level unfolding of `nladDiffusionKernel`. -/
theorem nladDiffusionKernel_def (σ t : ℝ) :
    nladDiffusionKernel σ t = fun x y ↦
      (1 / (2 * Real.sqrt (Real.pi * σ * t))) * Real.exp (-(x - y) ^ 2 / (4 * σ * t)) := by
  funext x y; rw [nladDiffusionKernel]

/-- Pointwise evaluation of `nladDiffusionKernel`. -/
@[simp, grind =]
theorem nladDiffusionKernel_apply (σ t x y : ℝ) :
    nladDiffusionKernel σ t x y =
      (1 / (2 * Real.sqrt (Real.pi * σ * t))) * Real.exp (-(x - y) ^ 2 / (4 * σ * t)) := by
  rw [nladDiffusionKernel]

/-- For `0 < σ` and `0 < t`, the one-dimensional diffusion kernel `nladDiffusionKernel σ t x y`
agrees with `TauCeti.heatKernel (σ * t) (x - y)`. -/
theorem nladDiffusionKernel_eq_heatKernel {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x y : ℝ) :
    nladDiffusionKernel σ t x y = TauCeti.heatKernel (σ * t) (x - y) := by
  rw [nladDiffusionKernel_apply, TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one,
    Real.norm_eq_abs, sq_abs]
  have hpos : 0 ≤ 4 * Real.pi * (σ * t) := by positivity
  have hsqrt : (4 * Real.pi * (σ * t)) ^ (-(1 : ℝ) / 2) =
      1 / (2 * Real.sqrt (Real.pi * σ * t)) := by
    rw [neg_div, Real.rpow_neg hpos, ← Real.sqrt_eq_rpow,
      show 4 * Real.pi * (σ * t) = 2 ^ 2 * (Real.pi * σ * t) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), one_div]
  rw [hsqrt, show 4 * (σ * t) = 4 * σ * t by ring]

/-- For `0 < σ` and `0 < t`, the normalized diffusion kernel is strictly positive. -/
theorem nladDiffusionKernel_pos {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x y : ℝ) :
    0 < nladDiffusionKernel σ t x y := by
  rw [nladDiffusionKernel_eq_heatKernel hσ ht]
  exact TauCeti.heatKernel_pos (mul_pos hσ ht) (x - y)

/-- For `0 < σ` and `0 < t`, the normalized diffusion kernel `x ↦ nladDiffusionKernel σ t x y`
is integrable over `ℝ`. -/
theorem integrable_nladDiffusionKernel {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (y : ℝ) :
    Integrable (fun x : ℝ ↦ nladDiffusionKernel σ t x y) volume := by
  have heq : (fun x : ℝ ↦ nladDiffusionKernel σ t x y) =
      fun x : ℝ ↦ TauCeti.heatKernel (σ * t) (x - y) :=
    funext fun x ↦ nladDiffusionKernel_eq_heatKernel hσ ht x y
  rw [heq]
  exact (TauCeti.integrable_heatKernel (mul_pos hσ ht)).comp_sub_right y

/-- For `0 < σ` and `0 < t`, the normalized diffusion kernel integrates to `1` over `ℝ`. -/
theorem integral_nladDiffusionKernel {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (y : ℝ) :
    ∫ x : ℝ, nladDiffusionKernel σ t x y = 1 := by
  have heq : (fun x : ℝ ↦ nladDiffusionKernel σ t x y) =
      fun x : ℝ ↦ TauCeti.heatKernel (σ * t) (x - y) :=
    funext fun x ↦ nladDiffusionKernel_eq_heatKernel hσ ht x y
  rw [heq, integral_sub_right_eq_self (TauCeti.heatKernel (σ * t)) y,
    TauCeti.integral_heatKernel (mul_pos hσ ht)]

/-- The unnormalized one-dimensional diffusion kernel
`(1 / (2 * √(σ * t))) * exp (-(x - y)² / (4 * σ * t))` lacking the `√π` factor in the
denominator. -/
def nladDiffusionKernelUnnormalized (σ t x y : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt (σ * t))) * Real.exp (-(x - y) ^ 2 / (4 * σ * t))

/-- Function-level unfolding of `nladDiffusionKernelUnnormalized`. -/
theorem nladDiffusionKernelUnnormalized_def (σ t : ℝ) :
    nladDiffusionKernelUnnormalized σ t = fun x y ↦
      (1 / (2 * Real.sqrt (σ * t))) * Real.exp (-(x - y) ^ 2 / (4 * σ * t)) := by
  funext x y; rw [nladDiffusionKernelUnnormalized]

/-- Pointwise evaluation of `nladDiffusionKernelUnnormalized`. -/
@[simp, grind =]
theorem nladDiffusionKernelUnnormalized_apply (σ t x y : ℝ) :
    nladDiffusionKernelUnnormalized σ t x y =
      (1 / (2 * Real.sqrt (σ * t))) * Real.exp (-(x - y) ^ 2 / (4 * σ * t)) := by
  rw [nladDiffusionKernelUnnormalized]

/-- The unnormalized diffusion kernel equals `√π` times the normalized diffusion kernel. -/
theorem nladDiffusionKernelUnnormalized_eq_sqrt_pi_mul (σ t x y : ℝ) :
    nladDiffusionKernelUnnormalized σ t x y =
      Real.sqrt Real.pi * nladDiffusionKernel σ t x y := by
  rw [nladDiffusionKernelUnnormalized_apply, nladDiffusionKernel_apply,
    show Real.pi * σ * t = Real.pi * (σ * t) by ring,
    Real.sqrt_mul Real.pi_nonneg]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]

/-- For `0 < σ` and `0 < t`, the unnormalized diffusion kernel integrates over `ℝ` to `√π`
(and in particular not to `1`). -/
theorem integral_nladDiffusionKernelUnnormalized {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (y : ℝ) :
    ∫ x : ℝ, nladDiffusionKernelUnnormalized σ t x y = Real.sqrt Real.pi := by
  simp_rw [nladDiffusionKernelUnnormalized_eq_sqrt_pi_mul, integral_const_mul,
    integral_nladDiffusionKernel hσ ht y, mul_one]

/-- First spatial derivative of the one-dimensional diffusion kernel `nladDiffusionKernel`. -/
theorem hasDerivAt_nladDiffusionKernel_space (σ t x y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ nladDiffusionKernel σ t z y)
      (-(x - y) / (2 * σ * t) * nladDiffusionKernel σ t x y) x := by
  set c : ℝ := 1 / (2 * Real.sqrt (Real.pi * σ * t))
  have hsub : HasDerivAt (fun z : ℝ ↦ z - y) 1 x := (hasDerivAt_id x).sub_const y
  have hsq : HasDerivAt (fun z : ℝ ↦ (z - y) ^ 2) (2 * (x - y)) x := by
    refine (hsub.fun_pow 2).congr_deriv ?_; ring
  have hquad : HasDerivAt (fun z : ℝ ↦ -(z - y) ^ 2 / (4 * σ * t))
      (-(2 * (x - y)) / (4 * σ * t)) x := hsq.neg.div_const (4 * σ * t)
  refine (hquad.exp.const_mul c).congr_deriv ?_
  rw [nladDiffusionKernel_apply]; ring

/-- First spatial `deriv` of `nladDiffusionKernel σ t · y`. -/
theorem deriv_nladDiffusionKernel_space (σ t x y : ℝ) :
    deriv (fun z : ℝ ↦ nladDiffusionKernel σ t z y) x =
      -(x - y) / (2 * σ * t) * nladDiffusionKernel σ t x y :=
  (hasDerivAt_nladDiffusionKernel_space σ t x y).deriv

/-- Second spatial derivative `HasDerivAt` of `nladDiffusionKernel σ t · y`. -/
theorem hasDerivAt_spatial_second_nladDiffusionKernel {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (x y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ deriv (fun w : ℝ ↦ nladDiffusionKernel σ t w y) z)
      (((x - y) ^ 2 / (4 * (σ * t) ^ 2) - 1 / (2 * (σ * t))) *
        nladDiffusionKernel σ t x y) x := by
  have hd1 : deriv (fun w : ℝ ↦ nladDiffusionKernel σ t w y) =
      fun w : ℝ ↦ -(w - y) / (2 * σ * t) * nladDiffusionKernel σ t w y :=
    funext fun w ↦ deriv_nladDiffusionKernel_space σ t w y
  rw [hd1]
  have hlin : HasDerivAt (fun w : ℝ ↦ -(w - y) / (2 * σ * t)) (-1 / (2 * σ * t)) x := by
    simpa using (((hasDerivAt_id x).sub_const y).neg).div_const (2 * σ * t)
  have hprod := hlin.fun_mul (hasDerivAt_nladDiffusionKernel_space σ t x y)
  refine hprod.congr_deriv ?_
  have hσne : σ ≠ 0 := hσ.ne'
  have htne : t ≠ 0 := ht.ne'
  field_simp [hσne, htne]; ring

/-- Second spatial derivative of the one-dimensional diffusion kernel `nladDiffusionKernel`. -/
theorem deriv_sq_nladDiffusionKernel_space {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x y : ℝ) :
    deriv (deriv (fun z : ℝ ↦ nladDiffusionKernel σ t z y)) x =
      ((x - y) ^ 2 / (4 * (σ * t) ^ 2) - 1 / (2 * (σ * t))) * nladDiffusionKernel σ t x y :=
  (hasDerivAt_spatial_second_nladDiffusionKernel hσ ht x y).deriv

/-- For `0 < σ` and `0 < t`, `nladDiffusionKernel σ t x y` satisfies the one-dimensional
diffusion equation `∂_t u(x, t) = σ ∂_x² u(x, t)`. -/
theorem hasDerivAt_nladDiffusionKernel_time {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ nladDiffusionKernel σ s x y)
      (σ * deriv (deriv (fun z : ℝ ↦ nladDiffusionKernel σ t z y)) x) t := by
  have hK := (TauCeti.hasDerivAt_heatKernel (mul_pos hσ ht) (x - y)).scomp t
    ((hasDerivAt_id t).const_mul σ)
  rw [TauCeti.laplacian_heatKernel, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs,
    ← nladDiffusionKernel_eq_heatKernel hσ ht x y,
    ← deriv_sq_nladDiffusionKernel_space hσ ht x y, smul_eq_mul, mul_one] at hK
  refine hK.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact nladDiffusionKernel_eq_heatKernel hσ hs x y

/-- Pointwise `deriv` form of the one-dimensional diffusion equation
`∂_t u(x, t) = σ ∂_x² u(x, t)` for `nladDiffusionKernel`. -/
theorem deriv_nladDiffusionKernel_time_eq_mul_deriv_sq {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (x y : ℝ) :
    deriv (fun s : ℝ ↦ nladDiffusionKernel σ s x y) t =
      σ * deriv (deriv (fun z : ℝ ↦ nladDiffusionKernel σ t z y)) x :=
  (hasDerivAt_nladDiffusionKernel_time hσ ht x y).deriv

/-! ### 3. `L¹(ℝ)` Integral Functional, Nonnegative Cone, and Diffusion Semigroup -/

/-- Continuous linear functional on `L¹(ℝ)` sending each equivalence class `f` to its Lebesgue
integral `∫ x : ℝ, f x`. -/
def l1IntegralCLM : Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun f := ∫ x : ℝ, f x
      map_add' f g := by
        refine (integral_congr_ae (Lp.coeFn_add f g)).trans ?_
        exact integral_add (L1.integrable_coeFn f) (L1.integrable_coeFn g)
      map_smul' c f := by
        rw [integral_congr_ae (Lp.coeFn_smul c f), RingHom.id_apply]
        exact integral_smul c (f : ℝ → ℝ) }
    1 fun f ↦ by
      rw [one_mul, L1.norm_eq_integral_norm]
      exact norm_integral_le_integral_norm (f : ℝ → ℝ)

/-- Function-level unfolding of `l1IntegralCLM`. -/
theorem l1IntegralCLM_def :
    ⇑l1IntegralCLM = fun f : Lp ℝ 1 (volume : Measure ℝ) ↦ ∫ x : ℝ, f x := by
  funext f; rw [l1IntegralCLM]; rfl

/-- Evaluation of `l1IntegralCLM` on `f : Lp ℝ 1 (volume : Measure ℝ)`. -/
@[simp, grind =]
theorem l1IntegralCLM_apply (f : Lp ℝ 1 (volume : Measure ℝ)) :
    l1IntegralCLM f = ∫ x : ℝ, f x := by
  rw [l1IntegralCLM]; rfl

/-- Translation on `L¹(ℝ)` preserves the total Lebesgue integral. -/
theorem l1IntegralCLM_translateLp (h : ℝ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    l1IntegralCLM (volume.translateLp 1 h f) = l1IntegralCLM f := by
  rw [l1IntegralCLM_apply, l1IntegralCLM_apply,
    integral_congr_ae (Measure.coeFn_translateLp h f)]
  exact integral_add_right_eq_self (f : ℝ → ℝ) h

/-- An `L¹(ℝ)` equivalence class `f` is almost everywhere nonnegative if and only if its
`L¹` norm equals its Lebesgue integral `∫ x : ℝ, f x`. -/
theorem ae_nonneg_Lp_one_iff_norm_eq_integral (f : Lp ℝ 1 (volume : Measure ℝ)) :
    (0 ≤ᵐ[volume] f) ↔ ‖f‖ = ∫ x : ℝ, f x := by
  constructor
  · intro hf
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae (hf.mono fun x hx ↦ Real.norm_of_nonneg hx)
  · intro hf
    have hsub : ∫ x : ℝ, (‖f x‖ - f x) = 0 := by
      rw [integral_sub (L1.integrable_coeFn f).norm (L1.integrable_coeFn f),
        ← L1.norm_eq_integral_norm, hf, sub_self]
    have hnonneg : 0 ≤ᵐ[volume] fun x : ℝ ↦ ‖f x‖ - f x :=
      Eventually.of_forall fun x ↦
        sub_nonneg.mpr ((le_abs_self _).trans (Real.norm_eq_abs _).symm.le)
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg
      ((L1.integrable_coeFn f).norm.sub (L1.integrable_coeFn f))).mp hsub
    refine hae.mono fun x hx ↦ ?_
    rw [← sub_eq_zero.mp hx]
    exact norm_nonneg _

/-- The cone `{f : Lp ℝ 1 (volume : Measure ℝ) | 0 ≤ᵐ[volume] f}` of almost everywhere
nonnegative `L¹(ℝ)` functions is closed in the `L¹` norm topology. -/
theorem isClosed_ae_nonneg_Lp_one :
    IsClosed {f : Lp ℝ 1 (volume : Measure ℝ) | 0 ≤ᵐ[volume] f} := by
  have heq : {f : Lp ℝ 1 (volume : Measure ℝ) | 0 ≤ᵐ[volume] f} =
      {f : Lp ℝ 1 (volume : Measure ℝ) | ‖f‖ = l1IntegralCLM f} :=
    Set.ext ae_nonneg_Lp_one_iff_norm_eq_integral
  rw [heq]
  exact isClosed_eq continuous_norm l1IntegralCLM.continuous

/-- An `L¹(ℝ)` element whose norm is bounded by that of an almost everywhere nonnegative element
with equal Lebesgue integral is itself almost everywhere nonnegative. -/
theorem ae_nonneg_of_norm_le_of_integral_eq
    {f g : Lp ℝ 1 (volume : Measure ℝ)} (hf : 0 ≤ᵐ[volume] f)
    (hnorm : ‖g‖ ≤ ‖f‖) (hint : ∫ x : ℝ, g x = ∫ x : ℝ, f x) :
    0 ≤ᵐ[volume] g := by
  rw [ae_nonneg_Lp_one_iff_norm_eq_integral] at hf ⊢
  have hle : ∫ x : ℝ, g x ≤ ‖g‖ := by
    rw [L1.norm_eq_integral_norm]
    exact (le_abs_self _).trans
      ((Real.norm_eq_abs _).symm.le.trans (norm_integral_le_integral_norm (g : ℝ → ℝ)))
  linarith

/-- Nonnegative scalar multiples preserve the almost everywhere nonnegative cone in `L¹(ℝ)`. -/
theorem ae_nonneg_smul_Lp_one {c : ℝ} (hc : 0 ≤ c)
    {f : Lp ℝ 1 (volume : Measure ℝ)} (hf : 0 ≤ᵐ[volume] f) :
    0 ≤ᵐ[volume] (c • f) := by
  rw [ae_nonneg_Lp_one_iff_norm_eq_integral] at hf ⊢
  rw [norm_smul, Real.norm_of_nonneg hc, ← l1IntegralCLM_apply, map_smul, smul_eq_mul,
    l1IntegralCLM_apply, hf]

/-- Addition preserves the almost everywhere nonnegative cone in `L¹(ℝ)`. -/
theorem ae_nonneg_add_Lp_one {f g : Lp ℝ 1 (volume : Measure ℝ)}
    (hf : 0 ≤ᵐ[volume] f) (hg : 0 ≤ᵐ[volume] g) :
    0 ≤ᵐ[volume] (f + g) := by
  rw [ae_nonneg_Lp_one_iff_norm_eq_integral] at hf hg ⊢
  have hle : ∫ x : ℝ, (f + g) x ≤ ‖f + g‖ := by
    rw [L1.norm_eq_integral_norm]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      (norm_integral_le_integral_norm ((f + g : Lp ℝ 1 _) : ℝ → ℝ)))
  have htri : ‖f + g‖ ≤ ‖f‖ + ‖g‖ := norm_add_le f g
  have hint : ∫ x : ℝ, (f + g) x = (∫ x : ℝ, f x) + ∫ x : ℝ, g x := by
    rw [← l1IntegralCLM_apply, map_add, l1IntegralCLM_apply, l1IntegralCLM_apply]
  linarith

/-- The one-dimensional diffusion contraction semigroup `T_σ(t)` on `L¹(ℝ)`, obtained by
rescaling the `L¹(ℝ)` heat semigroup by the diffusion parameter `σ : ℝ≥0`. -/
def nladDiffusionSemigroup (σ : ℝ≥0) :
    ContractionSemigroup (Lp ℝ 1 (volume : Measure ℝ)) :=
  (TauCeti.heatSemigroup (E := ℝ) (F := ℝ) (p := 1) ENNReal.one_ne_top).rescale σ

/-- Function-level unfolding of `nladDiffusionSemigroup`. -/
theorem nladDiffusionSemigroup_def (σ : ℝ≥0) :
    nladDiffusionSemigroup σ =
      (TauCeti.heatSemigroup (E := ℝ) (F := ℝ) (p := 1) ENNReal.one_ne_top).rescale σ := by
  rw [nladDiffusionSemigroup]

/-- Operator of `nladDiffusionSemigroup σ` at nonnegative time `t`. -/
@[simp, grind =]
theorem nladDiffusionSemigroup_apply (σ t : ℝ≥0) :
    nladDiffusionSemigroup σ t =
      TauCeti.heatSemigroup (E := ℝ) (F := ℝ) (p := 1) ENNReal.one_ne_top (σ * t) := by
  rw [nladDiffusionSemigroup, ContractionSemigroup.rescale_apply]

/-- At time `0`, `nladDiffusionSemigroup σ` is the identity operator on `L¹(ℝ)`. -/
theorem nladDiffusionSemigroup_zero (σ : ℝ≥0) :
    nladDiffusionSemigroup σ 0 = ContinuousLinearMap.id ℝ _ := by
  rw [nladDiffusionSemigroup_apply, mul_zero, TauCeti.heatSemigroup_zero]

/-- Contraction bound `‖T_σ(t)‖ ≤ 1` for the diffusion semigroup on `L¹(ℝ)`. -/
theorem norm_nladDiffusionSemigroup_le (σ t : ℝ≥0) :
    ‖nladDiffusionSemigroup σ t‖ ≤ 1 :=
  (nladDiffusionSemigroup σ).contracting t

/-- Mass conservation for the one-dimensional diffusion semigroup `T_σ(t)` on `L¹(ℝ)`:
`∫ x : ℝ, (T_σ(t) f) x = ∫ x : ℝ, f x`. -/
theorem integral_nladDiffusionSemigroup (σ t : ℝ≥0) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    ∫ x : ℝ, (nladDiffusionSemigroup σ t f) x = ∫ x : ℝ, f x := by
  rcases eq_or_ne (σ * t) 0 with h0 | hne
  · rw [nladDiffusionSemigroup_apply, h0, TauCeti.heatSemigroup_zero,
      ContinuousLinearMap.id_apply]
  · have hpos : 0 < ((σ * t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hne)
    change l1IntegralCLM (nladDiffusionSemigroup σ t f) = l1IntegralCLM f
    rw [nladDiffusionSemigroup_apply,
      TauCeti.heatSemigroup_apply_apply ENNReal.one_ne_top hne f,
      ← l1IntegralCLM.integral_comp_comm
        (TauCeti.integrable_smul_translateLp ENNReal.one_ne_top
          (TauCeti.integrable_heatKernel hpos) f)]
    simp only [map_smul, l1IntegralCLM_translateLp, smul_eq_mul,
      integral_mul_const, TauCeti.integral_heatKernel hpos, one_mul]

/-- Positivity preservation for the one-dimensional diffusion semigroup `T_σ(t)` on `L¹(ℝ)`:
if `0 ≤ᵐ[volume] f`, then `0 ≤ᵐ[volume] T_σ(t) f`. -/
theorem ae_nonneg_nladDiffusionSemigroup (σ t : ℝ≥0)
    {f : Lp ℝ 1 (volume : Measure ℝ)} (hf : 0 ≤ᵐ[volume] f) :
    0 ≤ᵐ[volume] nladDiffusionSemigroup σ t f :=
  ae_nonneg_of_norm_le_of_integral_eq hf
    (((nladDiffusionSemigroup σ t).le_opNorm f).trans
      (mul_le_of_le_one_left (norm_nonneg f) (norm_nladDiffusionSemigroup_le σ t)))
    (integral_nladDiffusionSemigroup σ t f)

end Papers.arxiv_2303_10061
