module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Moya, "Vertically invariant minimal
   surfaces in unimodular semidirect products", arXiv:2307.14716 (v1),
   https://arxiv.org/abs/2307.14716. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14716.Geometry
public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import PaperLib.MeasureTheory.Integral.IntegralGeometry.Kernels
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Vertically Invariant Surfaces of Zero Gaussian Curvature in `\widetilde{E}(2)`

This module formalizes Section 7 (`\label{sec7}`, lines 723–827) of David Moya, *Vertically
invariant minimal surfaces in unimodular semidirect products* (`arXiv:2307.14716v1`), studying
vertically invariant surfaces with zero extrinsic (equivalently intrinsic, as `\widetilde{E}(2)` is
flat) Gaussian curvature in `TauCeti.SemidirectR2R (e2Matrix 1)` (see `ZeroGaussianCompleteness`
for the metric completeness / incompleteness classification of Proposition 10).

## Main declarations

* `Papers.arxiv_2307_14716.IsFlatE2ConstGauss`,
  `Papers.arxiv_2307_14716.IsFlatE2ZeroGauss`: the constant and zero Gaussian curvature ODE
  systems `(sistemagauss)` and `(sistemagauss2)` for a horizontal arc-length generating curve
  `\gamma(t) = (x(t), y(t), 0)` in `\widetilde{E}(2)`.
* `Papers.arxiv_2307_14716.zeroGaussFirstIntegral`,
  `Papers.arxiv_2307_14716.zeroGaussDriftParam`: the first integral
  `J(t) = x(t)\cos\theta(t) + y(t)\sin\theta(t)` and constant `a = 2J(0)`, yielding the linear
  radius-squared law `x(t)^2 + y(t)^2 = a t + x_0^2 + y_0^2` (`(modulo)` / `(rt)`).
* `Papers.arxiv_2307_14716.zeroGaussOpenInterval`: the maximal open intervals `I_1`, `I_2`, and
  `\mathbb{R}` of smooth existence (repairing the closed endpoints printed at `main.tex:796`; see
  `Errata.lean`), showing that no solution with `a \ne 0` extends globally to `\mathbb{R}`.
* `Papers.arxiv_2307_14716.zeroGaussAnglePrimitive`,
  `Papers.arxiv_2307_14716.zeroGaussPolarAngle`: the explicit antiderivative `(at)` for the
  polar angle `\alpha(t)` and its derivative verification via `Real.hasDerivAt_arctan` (correcting
  the factor `1/(2a)` printed in `(at)` at line 820 of the source to `\varepsilon / a` and replacing
  `\arctan(y_0 / x_0)` by global `zeroGaussInitAngle`).
* `Papers.arxiv_2307_14716.zeroGaussSolX`, `Papers.arxiv_2307_14716.zeroGaussSolY`,
  `Papers.arxiv_2307_14716.zeroGaussSolTheta`,
  `Papers.arxiv_2307_14716.verticallyInvariantSurface_circle_eq_cylinder`: explicit existence on
  the maximal open interval and vertical right circular cylinder identity (`a = 0`).

## Source correspondence

* `main.tex` (`arXiv:2307.14716v1`), Section 7 (`\label{sec7}`,
  eqs. `(sistemagauss)`, `(sistemagauss2)`, `(modulo)`, `(rt)`, `(at)`, Proposition 10 at L825).
-/

public section

open PaperLib Real Set Filter Topology TauCeti
open scoped Topology

noncomputable section

namespace Papers.arxiv_2307_14716

private theorem radius_sq_pos_of_cross_ne {x y θ : ℝ}
    (hcross : y * Real.cos θ - x * Real.sin θ ≠ 0) : 0 < x ^ 2 + y ^ 2 := by
  have hsq : 0 < (y * Real.cos θ - x * Real.sin θ) ^ 2 := sq_pos_of_ne_zero hcross
  have hid :
      (x * Real.cos θ + y * Real.sin θ) ^ 2 + (y * Real.cos θ - x * Real.sin θ) ^ 2 =
        x ^ 2 + y ^ 2 := by
    have htrig := Real.cos_sq_add_sin_sq θ
    calc
      (x * Real.cos θ + y * Real.sin θ) ^ 2 + (y * Real.cos θ - x * Real.sin θ) ^ 2
        = (x ^ 2 + y ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = x ^ 2 + y ^ 2 := by rw [htrig, mul_one]
  nlinarith [sq_nonneg (x * Real.cos θ + y * Real.sin θ)]

private theorem hasDerivAt_linear (a b t : ℝ) : HasDerivAt (fun τ ↦ a * τ + b) a t := by
  have h1 := ((hasDerivAt_id t).const_mul a).add (hasDerivAt_const t b)
  change HasDerivAt (fun τ ↦ a * τ + b) (a * 1 + 0) t at h1
  simpa using h1

private theorem hasDerivAt_sq_of {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ ↦ f τ ^ 2) (2 * f t * f') t := by
  have hm := hf.mul hf
  change HasDerivAt (fun τ ↦ f τ * f τ) _ t at hm
  simp only [← pow_two] at hm
  convert hm using 1
  ring

section CurvatureSystems

/-- Constant Gaussian curvature `K` ODE system `(sistemagauss)` (`main.tex:745–752`) for an
arc-length horizontal curve `\gamma(t) = (x(t), y(t), 0)` in standard flat `\widetilde{E}(2)`. -/
def IsFlatE2ConstGauss (K : ℝ) (x y θ : ℝ → ℝ) (s : Set ℝ := Set.univ) : Prop :=
  ∀ t ∈ s, HasDerivAt x (Real.cos (θ t)) t ∧ HasDerivAt y (Real.sin (θ t)) t ∧
    ∃ θ', HasDerivAt θ θ' t ∧ gaussianCurvatureValue (e2Matrix 1) (x t) (y t) (θ t) θ' = K

@[simp] theorem isFlatE2ConstGauss_iff (K : ℝ) (x y θ : ℝ → ℝ) (s : Set ℝ) :
    IsFlatE2ConstGauss K x y θ s ↔
      ∀ t ∈ s, HasDerivAt x (Real.cos (θ t)) t ∧ HasDerivAt y (Real.sin (θ t)) t ∧
        ∃ θ', HasDerivAt θ θ' t ∧ gaussianCurvatureValue (e2Matrix 1) (x t) (y t) (θ t) θ' = K :=
  Iff.rfl

/-- Zero Gaussian curvature ODE system `(sistemagauss2)` (`main.tex:754–761`) in standard flat
`\widetilde{E}(2)`: `x' = \cos\theta`, `y' = \sin\theta`, `(y\cos\theta - x\sin\theta)\theta' = -1`.
-/
def IsFlatE2ZeroGauss (x y θ : ℝ → ℝ) (s : Set ℝ := Set.univ) : Prop :=
  ∀ t ∈ s, HasDerivAt x (Real.cos (θ t)) t ∧ HasDerivAt y (Real.sin (θ t)) t ∧
    ∃ θ', HasDerivAt θ θ' t ∧ (y t * Real.cos (θ t) - x t * Real.sin (θ t)) * θ' = -1

@[simp] theorem isFlatE2ZeroGauss_iff (x y θ : ℝ → ℝ) (s : Set ℝ) :
    IsFlatE2ZeroGauss x y θ s ↔
      ∀ t ∈ s, HasDerivAt x (Real.cos (θ t)) t ∧ HasDerivAt y (Real.sin (θ t)) t ∧
        ∃ θ', HasDerivAt θ θ' t ∧ (y t * Real.cos (θ t) - x t * Real.sin (θ t)) * θ' = -1 :=
  Iff.rfl

/-- Equivalence between `(sistemagauss2)` and vanishing Gaussian curvature `K = 0` in
`(sistemagauss)` (`main.tex:753–761`). -/
theorem isFlatE2ZeroGauss_iff_isFlatE2ConstGauss_zero (x y θ : ℝ → ℝ) (s : Set ℝ) :
    IsFlatE2ZeroGauss x y θ s ↔ IsFlatE2ConstGauss 0 x y θ s := by
  simp only [isFlatE2ZeroGauss_iff, isFlatE2ConstGauss_iff,
    gaussianCurvatureValue_e2Matrix_one_eq_zero_iff]

/-- Along any solution of `(sistemagauss2)`, `y(t)\cos\theta(t) - x(t)\sin\theta(t) \ne 0` at every
`t \in s`. -/
theorem isFlatE2ZeroGauss_cross_ne_zero {x y θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsFlatE2ZeroGauss x y θ s) {t : ℝ} (ht : t ∈ s) :
    y t * Real.cos (θ t) - x t * Real.sin (θ t) ≠ 0 := by
  obtain ⟨_, _, θ', _, hθ'⟩ := h t ht
  intro hzero
  rw [hzero, zero_mul] at hθ'
  norm_num at hθ'

/-- Along any solution of `(sistemagauss2)`, the angular velocity `\theta'(t)` is nonzero at every
`t \in s`. -/
theorem isFlatE2ZeroGauss_deriv_theta_ne_zero {x y θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsFlatE2ZeroGauss x y θ s) {t : ℝ} (ht : t ∈ s) {θ' : ℝ} (hθ' : HasDerivAt θ θ' t) :
    θ' ≠ 0 := by
  obtain ⟨_, _, θ₁', hθ₁', hrel⟩ := h t ht
  have heq : θ' = θ₁' := hθ'.unique hθ₁'
  rw [← heq] at hrel
  intro hzero
  rw [hzero, mul_zero] at hrel
  norm_num at hrel

/-- Along any solution of `(sistemagauss2)`, `x(t)^2 + y(t)^2 > 0` at every `t \in s`. -/
theorem isFlatE2ZeroGauss_radius_sq_pos {x y θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsFlatE2ZeroGauss x y θ s) {t : ℝ} (ht : t ∈ s) :
    0 < x t ^ 2 + y t ^ 2 :=
  radius_sq_pos_of_cross_ne (isFlatE2ZeroGauss_cross_ne_zero h ht)

/-- A solution curve of `(sistemagauss2)` never passes through the origin `(0, 0)`. -/
theorem isFlatE2ZeroGauss_ne_origin {x y θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsFlatE2ZeroGauss x y θ s) {t : ℝ} (ht : t ∈ s) :
    (x t, y t) ≠ (0, 0) := by
  have hpos := isFlatE2ZeroGauss_radius_sq_pos h ht
  intro horig
  rcases Prod.mk.inj horig with ⟨hx, hy⟩
  rw [hx, hy] at hpos
  norm_num at hpos

end CurvatureSystems

section FirstIntegralAndMaximalDomain

/-- First integral `J(x, y, \theta) = x\cos\theta + y\sin\theta` of `(sistemagauss2)`
(`main.tex:763–765`). -/
def zeroGaussFirstIntegral (x y θ : ℝ) : ℝ :=
  x * Real.cos θ + y * Real.sin θ

theorem zeroGaussFirstIntegral_def (x y θ : ℝ) :
    zeroGaussFirstIntegral x y θ = x * Real.cos θ + y * Real.sin θ := by
  unfold zeroGaussFirstIntegral; rfl

/-- Radial drift parameter `a = 2 J(x_0, y_0, \theta_0) = 2(x_0\cos\theta_0 + y_0\sin\theta_0)`
(`main.tex:774`). -/
def zeroGaussDriftParam (x₀ y₀ θ₀ : ℝ) : ℝ :=
  2 * zeroGaussFirstIntegral x₀ y₀ θ₀

theorem zeroGaussDriftParam_def (x₀ y₀ θ₀ : ℝ) :
    zeroGaussDriftParam x₀ y₀ θ₀ = 2 * (x₀ * Real.cos θ₀ + y₀ * Real.sin θ₀) := by
  unfold zeroGaussDriftParam zeroGaussFirstIntegral; rfl

/-- Radicand `-a^2 + 4 a t + 4 r_0^2` appearing in `\alpha'(t)` and `g(t)` (`main.tex:794, 814`).
-/
def zeroGaussRadicand (a r₀Sq t : ℝ) : ℝ :=
  -a ^ 2 + 4 * a * t + 4 * r₀Sq

theorem zeroGaussRadicand_def (a r₀Sq t : ℝ) :
    zeroGaussRadicand a r₀Sq t = -a ^ 2 + 4 * a * t + 4 * r₀Sq := by
  unfold zeroGaussRadicand; rfl

/-- Auxiliary radical `g(t) = \sqrt{-a^2 + 4 a t + 4 r_0^2}` (`main.tex:814`). -/
def zeroGaussG (a r₀Sq t : ℝ) : ℝ :=
  Real.sqrt (zeroGaussRadicand a r₀Sq t)

theorem zeroGaussG_def (a r₀Sq t : ℝ) :
    zeroGaussG a r₀Sq t = Real.sqrt (zeroGaussRadicand a r₀Sq t) := by
  unfold zeroGaussG; rfl

/-- Maximal open interval of smooth existence for `(sistemagauss2)` (`main.tex:796` interior):
`(a/4 - r_0^2/a, \infty)` if `a > 0`, `(-\infty, a/4 - r_0^2/a)` if `a < 0`, and `\mathbb{R}` if
`a = 0`. -/
def zeroGaussOpenInterval (a r₀Sq : ℝ) : Set ℝ :=
  if 0 < a then Set.Ioi (a / 4 - r₀Sq / a)
  else if a < 0 then Set.Iio (a / 4 - r₀Sq / a)
  else Set.univ

theorem zeroGaussOpenInterval_def (a r₀Sq : ℝ) :
    zeroGaussOpenInterval a r₀Sq =
      if 0 < a then Set.Ioi (a / 4 - r₀Sq / a)
      else if a < 0 then Set.Iio (a / 4 - r₀Sq / a)
      else Set.univ := by
  unfold zeroGaussOpenInterval; rfl

private theorem eq_of_hasDerivAt_zero_on_convex {f : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hf : ∀ t ∈ s, HasDerivAt f 0 t) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) : f t₁ = f t₂ := by
  suffices hle : ∀ u v, u ∈ s → v ∈ s → u ≤ v → f u = f v by
    rcases le_total t₁ t₂ with h | h
    · exact hle t₁ t₂ ht₁ ht₂ h
    · exact (hle t₂ t₁ ht₂ ht₁ h).symm
  intro u v hu hv huv
  rcases eq_or_lt_of_le huv with rfl | hlt
  · rfl
  · have hseg : Set.Icc u v ⊆ s := hs.ordConnected.out hu hv
    have hcont : ContinuousOn f (Set.Icc u v) := fun z hz ↦
      (hf z (hseg hz)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (Set.Ioo u v) := fun z hz ↦
      (hf z (hseg (Set.Ioo_subset_Icc_self hz))).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt hcont hdiff
    have hc0 : deriv f c = 0 := (hf c (hseg (Set.Ioo_subset_Icc_self hc))).deriv
    rw [hc0, eq_comm, div_eq_zero_iff] at hslope
    rcases hslope with hsub | hden
    · linarith
    · exfalso; linarith

private theorem eq_of_hasDerivAt_zero_on_connected {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsConnected s) (hf : ∀ t ∈ s, HasDerivAt f 0 t) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) : f t₁ = f t₂ :=
  eq_of_hasDerivAt_zero_on_convex hs.2.convex hf ht₁ ht₂

private theorem eq_sub_eq_of_hasDerivAt_eq_on_Icc {f g : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hf_cont : ContinuousOn f (Set.Icc u v)) (hg_cont : ContinuousOn g (Set.Icc u v))
    (hderiv : ∀ t ∈ Set.Ioo u v, ∃ d, HasDerivAt f d t ∧ HasDerivAt g d t) :
    f v - f u = g v - g u := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · have hdiff : DifferentiableOn ℝ (fun t ↦ f t - g t) (Set.Ioo u v) := fun t ht ↦ by
      obtain ⟨d, hft, hgt⟩ := hderiv t ht
      have hsub := hft.sub hgt
      change HasDerivAt (fun z ↦ f z - g z) (d - d) t at hsub
      exact hsub.differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t ↦ f t - g t) hlt
      (hf_cont.sub hg_cont) hdiff
    obtain ⟨d, hfc, hgc⟩ := hderiv c hc
    have hc0 : deriv (fun t ↦ f t - g t) c = 0 := by
      have hsub := hfc.sub hgc
      change HasDerivAt (fun z ↦ f z - g z) (d - d) c at hsub
      rw [sub_self] at hsub
      exact hsub.deriv
    rw [hc0, eq_comm, div_eq_zero_iff] at hslope
    rcases hslope with hsub | hden
    · linarith
    · exfalso; linarith

/-- Along any solution of `(sistemagauss2)`, `J(t) = x(t)\cos\theta(t) + y(t)\sin\theta(t)` has
derivative `0` (`main.tex:763–765`). -/
theorem hasDerivAt_zeroGaussFirstIntegral {x y θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsFlatE2ZeroGauss x y θ s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ zeroGaussFirstIntegral (x τ) (y τ) (θ τ)) 0 t := by
  obtain ⟨hx, hy, θ', hθ, hrel⟩ := h t ht
  have hcos : HasDerivAt (fun τ ↦ Real.cos (θ τ)) (-Real.sin (θ t) * θ') t :=
    (Real.hasDerivAt_cos (θ t)).comp t hθ
  have hsin : HasDerivAt (fun τ ↦ Real.sin (θ τ)) (Real.cos (θ t) * θ') t :=
    (Real.hasDerivAt_sin (θ t)).comp t hθ
  dsimp only [zeroGaussFirstIntegral]
  convert (hx.mul hcos).add (hy.mul hsin) using 1
  have htrig := Real.cos_sq_add_sin_sq (θ t)
  calc
    (0 : ℝ) = 1 + (-1) := by ring
    _ = (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) +
          (y t * Real.cos (θ t) - x t * Real.sin (θ t)) * θ' := by rw [htrig, hrel]
    _ = Real.cos (θ t) * Real.cos (θ t) + x t * (-Real.sin (θ t) * θ') +
          (Real.sin (θ t) * Real.sin (θ t) + y t * (Real.cos (θ t) * θ')) := by ring

/-- Conservation of `J(t)` on any connected domain `s` containing `0` (`main.tex:764`). -/
theorem zeroGaussFirstIntegral_eq_const {x y θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsFlatE2ZeroGauss x y θ s) (hs : IsConnected s) (h0 : (0 : ℝ) ∈ s)
    {t : ℝ} (ht : t ∈ s) :
    zeroGaussFirstIntegral (x t) (y t) (θ t) = zeroGaussFirstIntegral (x 0) (y 0) (θ 0) :=
  eq_of_hasDerivAt_zero_on_connected hs (fun _ hτ ↦ hasDerivAt_zeroGaussFirstIntegral h hτ) ht h0

/-- Derivative identity `\frac{d}{dt}(x(t)^2 + y(t)^2) = 2 J(t) = a` (`main.tex:768`). -/
theorem hasDerivAt_radius_sq_eq_driftParam {x y θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsFlatE2ZeroGauss x y θ s) (hs : IsConnected s) (h0 : (0 : ℝ) ∈ s)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ x τ ^ 2 + y τ ^ 2) (zeroGaussDriftParam (x 0) (y 0) (θ 0)) t := by
  obtain ⟨hx, hy, _⟩ := h t ht
  have hJ := zeroGaussFirstIntegral_eq_const h hs h0 ht
  have hsum := (hasDerivAt_sq_of hx).add (hasDerivAt_sq_of hy)
  change HasDerivAt (fun τ ↦ x τ ^ 2 + y τ ^ 2) _ t at hsum
  convert hsum using 1
  simp only [zeroGaussDriftParam, zeroGaussFirstIntegral] at hJ ⊢
  linarith

/-- Linear radius-squared law `(modulo)` (`main.tex:772`):
`x(t)^2 + y(t)^2 = a t + x_0^2 + y_0^2`. -/
theorem radius_sq_eq_linear {x y θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsFlatE2ZeroGauss x y θ s) (hs : IsConnected s) (h0 : (0 : ℝ) ∈ s)
    {t : ℝ} (ht : t ∈ s) :
    x t ^ 2 + y t ^ 2 = zeroGaussDriftParam (x 0) (y 0) (θ 0) * t + (x 0 ^ 2 + y 0 ^ 2) := by
  set a := zeroGaussDriftParam (x 0) (y 0) (θ 0)
  have hd : ∀ τ ∈ s, HasDerivAt (fun u ↦ x u ^ 2 + y u ^ 2 - a * u) 0 τ := by
    intro τ hτ
    have h1 := hasDerivAt_radius_sq_eq_driftParam h hs h0 hτ
    have h2 : HasDerivAt (fun u ↦ a * u) a τ := by
      simpa using (hasDerivAt_id τ).const_mul a
    have hsub := h1.sub h2
    change HasDerivAt (fun u ↦ x u ^ 2 + y u ^ 2 - a * u) (a - a) τ at hsub
    rwa [sub_self] at hsub
  have heq := eq_of_hasDerivAt_zero_on_connected hs hd ht h0
  simp only [mul_zero, sub_zero] at heq
  linarith

/-- Radial coordinate formula `(rt)` (`main.tex:781`):
`r(t) = \sqrt{a t + x_0^2 + y_0^2}`. -/
theorem radius_eq_sqrt_linear {x y θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsFlatE2ZeroGauss x y θ s) (hs : IsConnected s) (h0 : (0 : ℝ) ∈ s)
    {t : ℝ} (ht : t ∈ s) :
    Real.sqrt (x t ^ 2 + y t ^ 2) =
      Real.sqrt (zeroGaussDriftParam (x 0) (y 0) (θ 0) * t + (x 0 ^ 2 + y 0 ^ 2)) := by
  rw [radius_sq_eq_linear h hs h0 ht]

/-- Lagrange identity along any connected solution:
`-a^2 + 4 a t + 4 r_0^2 = 4(y(t)\cos\theta(t) - x(t)\sin\theta(t))^2`. -/
theorem zeroGaussRadicand_eq_four_cross_sq {x y θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsFlatE2ZeroGauss x y θ s) (hs : IsConnected s) (h0 : (0 : ℝ) ∈ s)
    {t : ℝ} (ht : t ∈ s) :
    zeroGaussRadicand (zeroGaussDriftParam (x 0) (y 0) (θ 0)) (x 0 ^ 2 + y 0 ^ 2) t =
      4 * (y t * Real.cos (θ t) - x t * Real.sin (θ t)) ^ 2 := by
  have hJ := zeroGaussFirstIntegral_eq_const h hs h0 ht
  have hr := radius_sq_eq_linear h hs h0 ht
  have htrig := Real.cos_sq_add_sin_sq (θ t)
  simp only [zeroGaussRadicand, zeroGaussDriftParam, zeroGaussFirstIntegral] at hJ hr ⊢
  calc
    -(2 * (x 0 * Real.cos (θ 0) + y 0 * Real.sin (θ 0))) ^ 2 +
        4 * (2 * (x 0 * Real.cos (θ 0) + y 0 * Real.sin (θ 0))) * t + 4 * (x 0 ^ 2 + y 0 ^ 2)
      = 4 * (2 * (x 0 * Real.cos (θ 0) + y 0 * Real.sin (θ 0)) * t + (x 0 ^ 2 + y 0 ^ 2)) -
          4 * (x 0 * Real.cos (θ 0) + y 0 * Real.sin (θ 0)) ^ 2 := by ring
    _ = 4 * (x t ^ 2 + y t ^ 2) * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) -
          4 * (x t * Real.cos (θ t) + y t * Real.sin (θ t)) ^ 2 := by
          rw [hr, htrig, mul_one, hJ]
    _ = 4 * (y t * Real.cos (θ t) - x t * Real.sin (θ t)) ^ 2 := by ring

/-- Strict positivity of `-a^2 + 4 a t + 4 r_0^2` at every point `t \in s` of a connected
solution (`main.tex:794–796`). -/
theorem zeroGaussRadicand_pos_of_mem {x y θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsFlatE2ZeroGauss x y θ s) (hs : IsConnected s) (h0 : (0 : ℝ) ∈ s)
    {t : ℝ} (ht : t ∈ s) :
    0 < zeroGaussRadicand (zeroGaussDriftParam (x 0) (y 0) (θ 0)) (x 0 ^ 2 + y 0 ^ 2) t := by
  rw [zeroGaussRadicand_eq_four_cross_sq h hs h0 ht]
  have hcross := isFlatE2ZeroGauss_cross_ne_zero h ht
  positivity

/-- Characterization of `zeroGaussOpenInterval a r₀Sq` by strict positivity of the radicand. -/
theorem mem_zeroGaussOpenInterval_iff_radicand_pos {a r₀Sq t : ℝ} (hr : 0 < r₀Sq) :
    t ∈ zeroGaussOpenInterval a r₀Sq ↔ 0 < zeroGaussRadicand a r₀Sq t := by
  simp only [zeroGaussOpenInterval, zeroGaussRadicand]
  split_ifs with ha_pos ha_neg
  · simp only [Set.mem_Ioi]
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have hlin : 4 * a * (a / 4 - r₀Sq / a) = a ^ 2 - 4 * r₀Sq := by
      field_simp [ha_ne]
    constructor
    · intro ht
      have hmul : 4 * a * (a / 4 - r₀Sq / a) < 4 * a * t :=
        mul_lt_mul_of_pos_left ht (by positivity)
      linarith
    · intro hrad
      have hmul : 4 * a * (a / 4 - r₀Sq / a) < 4 * a * t := by linarith
      exact lt_of_mul_lt_mul_left hmul (by positivity)
  · simp only [Set.mem_Iio]
    have ha_ne : a ≠ 0 := ha_neg.ne
    have hlin : 4 * a * (a / 4 - r₀Sq / a) = a ^ 2 - 4 * r₀Sq := by
      field_simp [ha_ne]
    constructor
    · intro ht
      have hmul : 4 * a * (a / 4 - r₀Sq / a) < 4 * a * t :=
        mul_lt_mul_of_neg_left ht (by linarith)
      linarith
    · intro hrad
      have hmul : 4 * a * (a / 4 - r₀Sq / a) < 4 * a * t := by linarith
      exact lt_of_mul_lt_mul_of_nonpos_left hmul (by linarith)
  · have ha0 : a = 0 := le_antisymm (not_lt.mp ha_pos) (not_lt.mp ha_neg)
    subst ha0
    simp [hr]

/-- On `zeroGaussOpenInterval a r₀Sq` (for `r₀Sq > 0`), the squared radius `a t + r_0^2` is
strictly positive. -/
theorem linear_radius_sq_pos_of_mem_openInterval {a r₀Sq t : ℝ} (hr : 0 < r₀Sq)
    (ht : t ∈ zeroGaussOpenInterval a r₀Sq) :
    0 < a * t + r₀Sq := by
  have hrad := (mem_zeroGaussOpenInterval_iff_radicand_pos hr).mp ht
  simp only [zeroGaussRadicand] at hrad
  nlinarith [sq_nonneg a]

theorem isOpen_zeroGaussOpenInterval (a r₀Sq : ℝ) : IsOpen (zeroGaussOpenInterval a r₀Sq) := by
  simp only [zeroGaussOpenInterval]; split_ifs
  · exact isOpen_Ioi
  · exact isOpen_Iio
  · exact isOpen_univ

theorem convex_zeroGaussOpenInterval (a r₀Sq : ℝ) : Convex ℝ (zeroGaussOpenInterval a r₀Sq) := by
  simp only [zeroGaussOpenInterval]; split_ifs
  · exact convex_Ioi _
  · exact convex_Iio _
  · exact convex_univ

theorem zeroGaussOpenInterval_ne_univ {a r₀Sq : ℝ} (ha : a ≠ 0) :
    zeroGaussOpenInterval a r₀Sq ≠ Set.univ := by
  simp only [zeroGaussOpenInterval]
  split_ifs with ha_pos ha_neg
  · intro huniv
    have hmem : a / 4 - r₀Sq / a ∈ Set.Ioi (a / 4 - r₀Sq / a) := by rw [huniv]; trivial
    exact lt_irrefl _ hmem
  · intro huniv
    have hmem : a / 4 - r₀Sq / a ∈ Set.Iio (a / 4 - r₀Sq / a) := by rw [huniv]; trivial
    exact lt_irrefl _ hmem
  · exfalso; exact ha (le_antisymm (not_lt.mp ha_pos) (not_lt.mp ha_neg))

/-- Maximal-interval containment (`main.tex:796`): every connected solution domain `s` containing
`0` is contained in the open interval `zeroGaussOpenInterval a r₀Sq`. -/
theorem solution_domain_subset_zeroGaussOpenInterval {x y θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsFlatE2ZeroGauss x y θ s) (hs : IsConnected s) (h0 : (0 : ℝ) ∈ s) :
    s ⊆ zeroGaussOpenInterval (zeroGaussDriftParam (x 0) (y 0) (θ 0)) (x 0 ^ 2 + y 0 ^ 2) := by
  intro t ht
  rw [mem_zeroGaussOpenInterval_iff_radicand_pos (isFlatE2ZeroGauss_radius_sq_pos h h0)]
  exact zeroGaussRadicand_pos_of_mem h hs h0 ht

/-- Non-completeness obstruction (`main.tex:774, 796`): when `a \ne 0`, no solution of
`(sistemagauss2)` can be defined on all of `\mathbb{R}`. -/
theorem no_global_solution_of_driftParam_ne_zero {x y θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsFlatE2ZeroGauss x y θ s) (hs : IsConnected s) (h0 : (0 : ℝ) ∈ s)
    (ha : zeroGaussDriftParam (x 0) (y 0) (θ 0) ≠ 0) :
    s ≠ Set.univ := by
  intro huniv
  have hsub := solution_domain_subset_zeroGaussOpenInterval h hs h0
  rw [huniv, Set.univ_subset_iff] at hsub
  exact zeroGaussOpenInterval_ne_univ ha hsub

end FirstIntegralAndMaximalDomain

section PolarAngleAndPrimitive

private theorem hasDerivAt_arccot (u : ℝ) :
    HasDerivAt Real.arccot (-(1 / (1 + u ^ 2))) u := by
  have h := (Real.hasDerivAt_arctan u).const_sub (Real.pi / 2)
  have hfun : (fun x : ℝ ↦ Real.pi / 2 - Real.arctan x) = Real.arccot :=
    funext fun x ↦ (Real.arccot_def x).symm
  rwa [hfun] at h

/-- Explicit antiderivative term for the polar angle `\alpha(t)` in eq. `(at)` (`main.tex:820`)
for `a \ne 0`:
`\frac{\mathrm{sgn}(a\tau + r_0^2)}{a} (g(\tau) - a\,\mathrm{arccot}(a / g(\tau)))`.
Note: this repairs the factor `1/(2a)` misprinted in `(at)` at line 820 of the source to `1/a`,
matching the derivative `\frac{g(\tau)}{2|a\tau + r_0^2|}`. -/
def zeroGaussAnglePrimitive (a r₀Sq τ : ℝ) : ℝ :=
  (TauCeti.realSign (a * τ + r₀Sq) / a) *
    (zeroGaussG a r₀Sq τ - a * Real.arccot (a / zeroGaussG a r₀Sq τ))

theorem zeroGaussAnglePrimitive_def (a r₀Sq τ : ℝ) :
    zeroGaussAnglePrimitive a r₀Sq τ =
      (TauCeti.realSign (a * τ + r₀Sq) / a) *
        (zeroGaussG a r₀Sq τ - a * Real.arccot (a / zeroGaussG a r₀Sq τ)) := by
  unfold zeroGaussAnglePrimitive; rfl

/-- Polar speed decomposition `1 = (x')^2 + (y')^2 = (r')^2 + r^2 (\alpha')^2` (`main.tex:785–790`).
-/
theorem polar_speed_sq_eq {r α x y : ℝ → ℝ} {t r' α' x' y' : ℝ}
    (hx : ∀ τ, x τ = r τ * Real.cos (α τ)) (hy : ∀ τ, y τ = r τ * Real.sin (α τ))
    (hr : HasDerivAt r r' t) (hα : HasDerivAt α α' t)
    (hx' : HasDerivAt x x' t) (hy' : HasDerivAt y y' t) :
    x' ^ 2 + y' ^ 2 = r' ^ 2 + r t ^ 2 * α' ^ 2 := by
  have hx_pol : HasDerivAt x (r' * Real.cos (α t) - r t * α' * Real.sin (α t)) t := by
    have hmul := hr.mul ((Real.hasDerivAt_cos (α t)).comp t hα)
    change HasDerivAt (fun τ ↦ r τ * Real.cos (α τ)) _ t at hmul
    have hfun : (fun τ ↦ r τ * Real.cos (α τ)) = x := funext fun τ ↦ (hx τ).symm
    rw [hfun] at hmul
    convert hmul using 1
    dsimp only [Function.comp_apply]; ring
  have hy_pol : HasDerivAt y (r' * Real.sin (α t) + r t * α' * Real.cos (α t)) t := by
    have hmul := hr.mul ((Real.hasDerivAt_sin (α t)).comp t hα)
    change HasDerivAt (fun τ ↦ r τ * Real.sin (α τ)) _ t at hmul
    have hfun : (fun τ ↦ r τ * Real.sin (α τ)) = y := funext fun τ ↦ (hy τ).symm
    rw [hfun] at hmul
    convert hmul using 1
    dsimp only [Function.comp_apply]; ring
  rw [hx'.unique hx_pol, hy'.unique hy_pol]
  have htrig := Real.cos_sq_add_sin_sq (α t)
  calc
    (r' * Real.cos (α t) - r t * α' * Real.sin (α t)) ^ 2 +
        (r' * Real.sin (α t) + r t * α' * Real.cos (α t)) ^ 2
      = (r' ^ 2 + r t ^ 2 * α' ^ 2) * (Real.cos (α t) ^ 2 + Real.sin (α t) ^ 2) := by ring
    _ = r' ^ 2 + r t ^ 2 * α' ^ 2 := by rw [htrig, mul_one]

/-- Squared polar angular speed formula (`main.tex:790–794`):
`(\alpha'(t))^2 = \frac{-a^2 + 4 a t + 4 r_0^2}{4 (a t + r_0^2)^2}`. -/
theorem polar_angle_deriv_sq_eq {a r₀Sq t α' : ℝ}
    (hlin : 0 < a * t + r₀Sq)
    (hunit : (a / (2 * Real.sqrt (a * t + r₀Sq))) ^ 2 +
        Real.sqrt (a * t + r₀Sq) ^ 2 * α' ^ 2 = 1) :
    α' ^ 2 = zeroGaussRadicand a r₀Sq t / (4 * (a * t + r₀Sq) ^ 2) := by
  have hsq : Real.sqrt (a * t + r₀Sq) ^ 2 = a * t + r₀Sq := Real.sq_sqrt hlin.le
  have hsqrt_ne : Real.sqrt (a * t + r₀Sq) ≠ 0 := (Real.sqrt_pos.mpr hlin).ne'
  have hlin_ne : a * t + r₀Sq ≠ 0 := hlin.ne'
  have hr'_sq : (a / (2 * Real.sqrt (a * t + r₀Sq))) ^ 2 = a ^ 2 / (4 * (a * t + r₀Sq)) := by
    field_simp [hsqrt_ne]; rw [hsq]; ring
  rw [hr'_sq, hsq] at hunit
  simp only [zeroGaussRadicand]
  field_simp [hlin_ne] at hunit ⊢
  linarith

/-- Magnitude of polar angular velocity (`main.tex:794`):
`|\alpha'(t)| = \frac{g(t)}{2 |a t + r_0^2|}`. -/
theorem polar_angle_abs_deriv_eq {a r₀Sq t α' : ℝ}
    (hlin : 0 < a * t + r₀Sq)
    (hsq : α' ^ 2 = zeroGaussRadicand a r₀Sq t / (4 * (a * t + r₀Sq) ^ 2)) :
    |α'| = zeroGaussG a r₀Sq t / (2 * |a * t + r₀Sq|) := by
  have habs : |a * t + r₀Sq| = a * t + r₀Sq := abs_of_pos hlin
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [habs, zeroGaussG, ← Real.sqrt_sq_eq_abs α', hsq, Real.sqrt_div',
    Real.sqrt_mul (by norm_num), h4, Real.sqrt_sq hlin.le]
  positivity

/-- Derivative of `zeroGaussAnglePrimitive a r₀Sq` on `zeroGaussOpenInterval a r₀Sq` for `a \ne 0`
(`main.tex:819–820`). -/
theorem hasDerivAt_zeroGaussAnglePrimitive {a r₀Sq t : ℝ}
    (ha : a ≠ 0) (hr : 0 < r₀Sq) (ht : t ∈ zeroGaussOpenInterval a r₀Sq) :
    HasDerivAt (zeroGaussAnglePrimitive a r₀Sq)
      (zeroGaussG a r₀Sq t / (2 * |a * t + r₀Sq|)) t := by
  have hrad : 0 < zeroGaussRadicand a r₀Sq t :=
    (mem_zeroGaussOpenInterval_iff_radicand_pos hr).mp ht
  have hlin : 0 < a * t + r₀Sq := linear_radius_sq_pos_of_mem_openInterval hr ht
  have hg_pos : 0 < zeroGaussG a r₀Sq t := Real.sqrt_pos.mpr hrad
  have hg_ne : zeroGaussG a r₀Sq t ≠ 0 := hg_pos.ne'
  have hg_sq : zeroGaussG a r₀Sq t ^ 2 = zeroGaussRadicand a r₀Sq t := Real.sq_sqrt hrad.le
  have hsum_eq : zeroGaussG a r₀Sq t ^ 2 + a ^ 2 = 4 * (a * t + r₀Sq) := by
    rw [hg_sq]; simp only [zeroGaussRadicand]; ring
  have hsum_ne : zeroGaussG a r₀Sq t ^ 2 + a ^ 2 ≠ 0 := by linarith
  have hrad_deriv : HasDerivAt (zeroGaussRadicand a r₀Sq) (4 * a) t := by
    have h1 := hasDerivAt_linear (4 * a) (-a ^ 2 + 4 * r₀Sq) t
    have hfun : (fun τ ↦ 4 * a * τ + (-a ^ 2 + 4 * r₀Sq)) = zeroGaussRadicand a r₀Sq := by
      ext τ; simp only [zeroGaussRadicand]; ring
    rwa [hfun] at h1
  have hg_deriv : HasDerivAt (zeroGaussG a r₀Sq) (2 * a / zeroGaussG a r₀Sq t) t := by
    have h := hrad_deriv.sqrt hrad.ne'
    have hfun : (fun τ ↦ Real.sqrt (zeroGaussRadicand a r₀Sq τ)) = zeroGaussG a r₀Sq :=
      funext fun _ ↦ rfl
    rw [hfun] at h
    convert h using 1
    dsimp only [zeroGaussG]; field_simp [hg_ne]; ring
  have hquot_deriv :
      HasDerivAt (fun τ ↦ a / zeroGaussG a r₀Sq τ) (-2 * a ^ 2 / zeroGaussG a r₀Sq t ^ 3) t := by
    have h := (hasDerivAt_const t a).div hg_deriv hg_ne
    convert h using 1
    field_simp [hg_ne]; ring
  have harccot_deriv :
      HasDerivAt (fun τ ↦ Real.arccot (a / zeroGaussG a r₀Sq τ))
        (2 * a ^ 2 / (zeroGaussG a r₀Sq t * (zeroGaussG a r₀Sq t ^ 2 + a ^ 2))) t := by
    have h := (hasDerivAt_arccot (a / zeroGaussG a r₀Sq t)).comp t hquot_deriv
    change HasDerivAt (fun τ ↦ Real.arccot (a / zeroGaussG a r₀Sq τ)) _ t at h
    convert h using 1
    field_simp [hg_ne, hsum_ne]
  let F : ℝ → ℝ := fun τ ↦
    (1 / a) * (zeroGaussG a r₀Sq τ - a * Real.arccot (a / zeroGaussG a r₀Sq τ))
  have hF_deriv : HasDerivAt F (zeroGaussG a r₀Sq t / (2 * |a * t + r₀Sq|)) t := by
    have hmul := (hg_deriv.sub (harccot_deriv.const_mul a)).const_mul (1 / a)
    convert hmul using 1
    rw [abs_of_pos hlin]
    have h4' : 2 * (a * t + r₀Sq) = (zeroGaussG a r₀Sq t ^ 2 + a ^ 2) / 2 := by linarith
    rw [h4']
    field_simp [ha, hg_ne, hsum_ne]; ring
  have hev : zeroGaussAnglePrimitive a r₀Sq =ᶠ[𝓝 t] F := by
    have hnhds : {τ | 0 < a * τ + r₀Sq} ∈ 𝓝 t :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds hlin
    filter_upwards [hnhds] with τ hτ
    simp only [zeroGaussAnglePrimitive, F, TauCeti.realSign_of_pos hτ]
  exact hF_deriv.congr_of_eventuallyEq hev

/-- Orientation sign `\varepsilon = \mathrm{sgn}(x_0\sin\theta_0 - y_0\cos\theta_0) \in \{-1, 1\}`
of the polar angular velocity along a solution of `(sistemagauss2)`. -/
def zeroGaussOrientationSign (x₀ y₀ θ₀ : ℝ) : ℝ :=
  TauCeti.realSign (x₀ * Real.sin θ₀ - y₀ * Real.cos θ₀)

theorem zeroGaussOrientationSign_def (x₀ y₀ θ₀ : ℝ) :
    zeroGaussOrientationSign x₀ y₀ θ₀ =
      TauCeti.realSign (x₀ * Real.sin θ₀ - y₀ * Real.cos θ₀) := by
  unfold zeroGaussOrientationSign; rfl

theorem zeroGaussOrientationSign_mem_pair {x₀ y₀ θ₀ : ℝ}
    (hcross : y₀ * Real.cos θ₀ - x₀ * Real.sin θ₀ ≠ 0) :
    zeroGaussOrientationSign x₀ y₀ θ₀ ∈ ({-1, 1} : Set ℝ) := by
  have hne : x₀ * Real.sin θ₀ - y₀ * Real.cos θ₀ ≠ 0 := fun h0 ↦ hcross (by linarith)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · simp [zeroGaussOrientationSign, TauCeti.realSign_of_neg hneg]
  · simp [zeroGaussOrientationSign, TauCeti.realSign_of_pos hpos]

theorem zeroGaussOrientationSign_sq {x₀ y₀ θ₀ : ℝ}
    (hcross : y₀ * Real.cos θ₀ - x₀ * Real.sin θ₀ ≠ 0) :
    zeroGaussOrientationSign x₀ y₀ θ₀ ^ 2 = 1 := by
  rcases zeroGaussOrientationSign_mem_pair hcross with h | h <;> rw [h] <;> norm_num

/-- Along any connected solution containing `0`, the signed angular momentum
`x(t)\sin\theta(t) - y(t)\cos\theta(t)` equals `\varepsilon g(t) / 2` with constant orientation
sign `\varepsilon \in \{-1, 1\}`. -/
theorem cross_eq_orientationSign_mul_half_g {x y θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsFlatE2ZeroGauss x y θ s) (hs : IsConnected s) (h0 : (0 : ℝ) ∈ s)
    {t : ℝ} (ht : t ∈ s) :
    x t * Real.sin (θ t) - y t * Real.cos (θ t) =
      zeroGaussOrientationSign (x 0) (y 0) (θ 0) *
        zeroGaussG (zeroGaussDriftParam (x 0) (y 0) (θ 0)) (x 0 ^ 2 + y 0 ^ 2) t / 2 := by
  set a := zeroGaussDriftParam (x 0) (y 0) (θ 0)
  set r₀Sq := x 0 ^ 2 + y 0 ^ 2
  set ε := zeroGaussOrientationSign (x 0) (y 0) (θ 0)
  let m : ℝ → ℝ := fun τ ↦ x τ * Real.sin (θ τ) - y τ * Real.cos (θ τ)
  have hm_cont : ContinuousOn m s := fun τ hτ ↦ by
    obtain ⟨hx, hy, θ', hθ, _⟩ := h τ hτ
    exact ((hx.continuousAt.mul (Real.continuous_sin.continuousAt.comp hθ.continuousAt)).sub
      (hy.continuousAt.mul
        (Real.continuous_cos.continuousAt.comp hθ.continuousAt))).continuousWithinAt
  have hm_ne : ∀ τ ∈ s, m τ ≠ 0 := fun τ hτ hm0 ↦
    isFlatE2ZeroGauss_cross_ne_zero h hτ (by dsimp only [m] at hm0; linarith)
  have hm_same_sign : (m 0 < 0 ∧ m t < 0) ∨ (0 < m 0 ∧ 0 < m t) := by
    rcases lt_or_gt_of_ne (hm_ne 0 h0) with hneg0 | hpos0
    · refine Or.inl ⟨hneg0, ?_⟩
      by_contra hnot; push Not at hnot
      obtain ⟨c, hc, hmc⟩ := (hs.isPreconnected.image m hm_cont).Icc_subset
        (Set.mem_image_of_mem m h0) (Set.mem_image_of_mem m ht)
        ⟨hneg0.le, (lt_of_le_of_ne hnot (hm_ne t ht).symm).le⟩
      exact hm_ne c hc hmc
    · refine Or.inr ⟨hpos0, ?_⟩
      by_contra hnot; push Not at hnot
      obtain ⟨c, hc, hmc⟩ := (hs.isPreconnected.image m hm_cont).Icc_subset
        (Set.mem_image_of_mem m ht) (Set.mem_image_of_mem m h0)
        ⟨(lt_of_le_of_ne hnot (hm_ne t ht)).le, hpos0.le⟩
      exact hm_ne c hc hmc
  have hrad := zeroGaussRadicand_pos_of_mem h hs h0 ht
  have hsq : m t ^ 2 = (zeroGaussG a r₀Sq t / 2) ^ 2 := by
    have h4 := zeroGaussRadicand_eq_four_cross_sq h hs h0 ht
    have hgsq : zeroGaussG a r₀Sq t ^ 2 = zeroGaussRadicand a r₀Sq t := Real.sq_sqrt hrad.le
    dsimp only [m]; nlinarith
  have hg_pos : 0 < zeroGaussG a r₀Sq t / 2 := half_pos (Real.sqrt_pos.mpr hrad)
  have habs : |m t| = zeroGaussG a r₀Sq t / 2 := by
    rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_sq hg_pos.le]
  rcases hm_same_sign with ⟨hneg0, hnegt⟩ | ⟨hpos0, hpost⟩
  · have hε : ε = -1 := by
      dsimp only [ε, zeroGaussOrientationSign]; exact realSign_of_neg hneg0
    rw [abs_of_neg hnegt] at habs
    change m t = ε * zeroGaussG a r₀Sq t / 2
    rw [hε]; linarith
  · have hε : ε = 1 := by
      dsimp only [ε, zeroGaussOrientationSign]; exact realSign_of_pos hpos0
    rw [abs_of_pos hpost] at habs
    change m t = ε * zeroGaussG a r₀Sq t / 2
    rw [hε]; linarith

/-- Explicit polar angle formula `(at)` (`main.tex:818–822`) for any polar representation
`x(t) = r(t)\cos\alpha(t)`, `y(t) = r(t)\sin\alpha(t)` along a connected solution on `s`
containing `0`. -/
theorem polar_angle_eq_primitive {x y θ α : ℝ → ℝ} {s : Set ℝ}
    (h : IsFlatE2ZeroGauss x y θ s) (hs : IsConnected s) (h0 : (0 : ℝ) ∈ s)
    (hpolar_x : ∀ t ∈ s, x t = Real.sqrt (x t ^ 2 + y t ^ 2) * Real.cos (α t))
    (hpolar_y : ∀ t ∈ s, y t = Real.sqrt (x t ^ 2 + y t ^ 2) * Real.sin (α t))
    (hα_diff : ∀ t ∈ s, DifferentiableAt ℝ α t) {t : ℝ} (ht : t ∈ s) :
    let a := zeroGaussDriftParam (x 0) (y 0) (θ 0)
    let r₀Sq := x 0 ^ 2 + y 0 ^ 2
    let ε := zeroGaussOrientationSign (x 0) (y 0) (θ 0)
    α t = if a = 0 then α 0 + ε * t / Real.sqrt r₀Sq
      else α 0 + ε * (zeroGaussAnglePrimitive a r₀Sq t - zeroGaussAnglePrimitive a r₀Sq 0) := by
  dsimp only
  set a := zeroGaussDriftParam (x 0) (y 0) (θ 0)
  set r₀Sq := x 0 ^ 2 + y 0 ^ 2
  set ε := zeroGaussOrientationSign (x 0) (y 0) (θ 0)
  have hr₀ : 0 < r₀Sq := isFlatE2ZeroGauss_radius_sq_pos h h0
  have hsub : s ⊆ zeroGaussOpenInterval a r₀Sq :=
    solution_domain_subset_zeroGaussOpenInterval h hs h0
  let r : ℝ → ℝ := fun τ ↦ Real.sqrt (a * τ + r₀Sq)
  have hα_deriv_ioo : ∀ u v, u ∈ s → v ∈ s → ∀ τ ∈ Set.Ioo u v,
      HasDerivAt α (ε * zeroGaussG a r₀Sq τ / (2 * (a * τ + r₀Sq))) τ := by
    intro u v hu hv τ hτ_ioo
    have hseg : Set.Icc u v ⊆ s := hs.2.convex.ordConnected.out hu hv
    have hτ : τ ∈ s := hseg (Set.Ioo_subset_Icc_self hτ_ioo)
    obtain ⟨hx, hy, _⟩ := h τ hτ
    have hατ := (hα_diff τ hτ).hasDerivAt
    have hlin : 0 < a * τ + r₀Sq := linear_radius_sq_pos_of_mem_openInterval hr₀ (hsub hτ)
    have hr_ne : r τ ≠ 0 := (Real.sqrt_pos.mpr hlin).ne'
    have hr_sq : r τ ^ 2 = a * τ + r₀Sq := Real.sq_sqrt hlin.le
    have hr_deriv : HasDerivAt r (a / (2 * r τ)) τ := by
      have h2 := (hasDerivAt_linear a r₀Sq τ).sqrt hlin.ne'
      convert h2 using 1
    have hnhds_s : s ∈ 𝓝 τ :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hτ_ioo) (Set.Ioo_subset_Icc_self.trans hseg)
    have hx_ev : x =ᶠ[𝓝 τ] fun z ↦ r z * Real.cos (α z) := by
      filter_upwards [hnhds_s] with z hz
      rw [hpolar_x z hz, radius_eq_sqrt_linear h hs h0 hz]
    have hy_ev : y =ᶠ[𝓝 τ] fun z ↦ r z * Real.sin (α z) := by
      filter_upwards [hnhds_s] with z hz
      rw [hpolar_y z hz, radius_eq_sqrt_linear h hs h0 hz]
    have hx_pol : HasDerivAt x
        ((a / (2 * r τ)) * Real.cos (α τ) - r τ * deriv α τ * Real.sin (α τ)) τ := by
      have hprod := hr_deriv.mul ((Real.hasDerivAt_cos (α τ)).comp τ hατ)
      change HasDerivAt (fun z ↦ r z * Real.cos (α z)) _ τ at hprod
      convert hprod.congr_of_eventuallyEq hx_ev using 1
      dsimp only [Function.comp_apply]; ring
    have hy_pol : HasDerivAt y
        ((a / (2 * r τ)) * Real.sin (α τ) + r τ * deriv α τ * Real.cos (α τ)) τ := by
      have hprod := hr_deriv.mul ((Real.hasDerivAt_sin (α τ)).comp τ hατ)
      change HasDerivAt (fun z ↦ r z * Real.sin (α z)) _ τ at hprod
      convert hprod.congr_of_eventuallyEq hy_ev using 1
      dsimp only [Function.comp_apply]; ring
    have hxt : x τ = r τ * Real.cos (α τ) := by
      rw [hpolar_x τ hτ, radius_eq_sqrt_linear h hs h0 hτ]
    have hyt : y τ = r τ * Real.sin (α τ) := by
      rw [hpolar_y τ hτ, radius_eq_sqrt_linear h hs h0 hτ]
    have htrig := Real.cos_sq_add_sin_sq (α τ)
    have hcross_eq : x τ * Real.sin (θ τ) - y τ * Real.cos (θ τ) = (a * τ + r₀Sq) * deriv α τ := by
      rw [hxt, hyt, hx.unique hx_pol, hy.unique hy_pol]
      calc
        r τ * Real.cos (α τ) * ((a / (2 * r τ)) * Real.sin (α τ) +
              r τ * deriv α τ * Real.cos (α τ)) -
            r τ * Real.sin (α τ) * ((a / (2 * r τ)) * Real.cos (α τ) -
              r τ * deriv α τ * Real.sin (α τ))
          = r τ ^ 2 * deriv α τ * (Real.cos (α τ) ^ 2 + Real.sin (α τ) ^ 2) := by ring
        _ = (a * τ + r₀Sq) * deriv α τ := by rw [htrig, mul_one, hr_sq]
    have hcross_g := cross_eq_orientationSign_mul_half_g h hs h0 hτ
    have hder_val : deriv α τ = ε * zeroGaussG a r₀Sq τ / (2 * (a * τ + r₀Sq)) := by
      have hlin_ne : a * τ + r₀Sq ≠ 0 := hlin.ne'
      rw [hcross_g] at hcross_eq
      field_simp [hlin_ne] at hcross_eq ⊢; linarith
    rwa [hder_val] at hατ
  let Ψ : ℝ → ℝ := fun τ ↦
    if a = 0 then α 0 + ε * τ / Real.sqrt r₀Sq
    else α 0 + ε * (zeroGaussAnglePrimitive a r₀Sq τ - zeroGaussAnglePrimitive a r₀Sq 0)
  have hΨ_deriv : ∀ τ ∈ zeroGaussOpenInterval a r₀Sq,
      HasDerivAt Ψ (ε * zeroGaussG a r₀Sq τ / (2 * (a * τ + r₀Sq))) τ := by
    intro τ hτ
    by_cases ha0 : a = 0
    · have hfun : Ψ = fun z ↦ (ε / Real.sqrt r₀Sq) * z + α 0 := by
        ext z; dsimp only [Ψ]; simp only [ha0, ↓reduceIte]; ring
      rw [hfun]
      have h1 := hasDerivAt_linear (ε / Real.sqrt r₀Sq) (α 0) τ
      have hg0 : zeroGaussG 0 r₀Sq τ = 2 * Real.sqrt r₀Sq := by
        simp only [zeroGaussG, zeroGaussRadicand]
        have h4 : -0 ^ 2 + 4 * 0 * τ + 4 * r₀Sq = (2 * Real.sqrt r₀Sq) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hr₀.le]; ring
        rw [h4, Real.sqrt_sq (by positivity)]
      have hr₀_ne : Real.sqrt r₀Sq ≠ 0 := (Real.sqrt_pos.mpr hr₀).ne'
      have hsq0 : Real.sqrt r₀Sq ^ 2 = r₀Sq := Real.sq_sqrt hr₀.le
      convert h1 using 1
      rw [ha0, hg0]; field_simp [hr₀.ne', hr₀_ne]; rw [hsq0]; ring
    · have hfun : Ψ = fun z ↦
          α 0 + ε * (zeroGaussAnglePrimitive a r₀Sq z - zeroGaussAnglePrimitive a r₀Sq 0) := by
        ext z; dsimp only [Ψ]; simp [ha0]
      rw [hfun]
      have hp := hasDerivAt_zeroGaussAnglePrimitive ha0 hr₀ hτ
      rw [abs_of_pos (linear_radius_sq_pos_of_mem_openInterval hr₀ hτ)] at hp
      have h2 := (hasDerivAt_const τ (α 0)).add
        ((hp.sub (hasDerivAt_const τ (zeroGaussAnglePrimitive a r₀Sq 0))).const_mul ε)
      convert h2 using 1; ring
  have hΨ0 : Ψ 0 = α 0 := by simp [Ψ]
  change α t = Ψ t
  rcases le_total 0 t with h0t | ht0
  · have hseg : Set.Icc 0 t ⊆ s := hs.2.convex.ordConnected.out h0 ht
    have hdiff_eq := eq_sub_eq_of_hasDerivAt_eq_on_Icc h0t
      (fun τ hτ ↦ (hα_diff τ (hseg hτ)).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hΨ_deriv τ (hsub (hseg hτ))).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ ⟨_, hα_deriv_ioo 0 t h0 ht τ hτ,
        hΨ_deriv τ (hsub (hseg (Set.Ioo_subset_Icc_self hτ)))⟩)
    linarith [hΨ0]
  · have hseg : Set.Icc t 0 ⊆ s := hs.2.convex.ordConnected.out ht h0
    have hdiff_eq := eq_sub_eq_of_hasDerivAt_eq_on_Icc ht0
      (fun τ hτ ↦ (hα_diff τ (hseg hτ)).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hΨ_deriv τ (hsub (hseg hτ))).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ ⟨_, hα_deriv_ioo t 0 ht h0 τ hτ,
        hΨ_deriv τ (hsub (hseg (Set.Ioo_subset_Icc_self hτ)))⟩)
    linarith [hΨ0]

end PolarAngleAndPrimitive

section ExplicitSolutionsAndClassification

/-- Explicit polar angle function `\alpha(t)` (`main.tex:818–822`) with initial angle `\alpha_0`
for initial data `(x_0, y_0, \theta_0)`. -/
def zeroGaussPolarAngle (x₀ y₀ θ₀ α₀ t : ℝ) : ℝ :=
  let a := zeroGaussDriftParam x₀ y₀ θ₀
  let r₀Sq := x₀ ^ 2 + y₀ ^ 2
  let ε := zeroGaussOrientationSign x₀ y₀ θ₀
  if a = 0 then α₀ + ε * t / Real.sqrt r₀Sq
  else α₀ + ε * (zeroGaussAnglePrimitive a r₀Sq t - zeroGaussAnglePrimitive a r₀Sq 0)

theorem zeroGaussPolarAngle_def (x₀ y₀ θ₀ α₀ t : ℝ) :
    zeroGaussPolarAngle x₀ y₀ θ₀ α₀ t =
      let a := zeroGaussDriftParam x₀ y₀ θ₀
      let r₀Sq := x₀ ^ 2 + y₀ ^ 2
      let ε := zeroGaussOrientationSign x₀ y₀ θ₀
      if a = 0 then α₀ + ε * t / Real.sqrt r₀Sq
      else α₀ + ε * (zeroGaussAnglePrimitive a r₀Sq t - zeroGaussAnglePrimitive a r₀Sq 0) := by
  unfold zeroGaussPolarAngle; rfl

@[simp] theorem zeroGaussPolarAngle_zero (x₀ y₀ θ₀ α₀ : ℝ) :
    zeroGaussPolarAngle x₀ y₀ θ₀ α₀ 0 = α₀ := by
  simp [zeroGaussPolarAngle]

/-- Canonical initial polar angle `\alpha_0 \in [-\pi, \pi]` with
`x_0 = \sqrt{x_0^2 + y_0^2}\cos\alpha_0` and `y_0 = \sqrt{x_0^2 + y_0^2}\sin\alpha_0`. -/
def zeroGaussInitAngle (x₀ y₀ : ℝ) : ℝ :=
  let r₀ := Real.sqrt (x₀ ^ 2 + y₀ ^ 2)
  if 0 ≤ y₀ then Real.arccos (x₀ / r₀) else -Real.arccos (x₀ / r₀)

theorem zeroGaussInitAngle_cos_sin {x₀ y₀ : ℝ} (hr : 0 < x₀ ^ 2 + y₀ ^ 2) :
    x₀ = Real.sqrt (x₀ ^ 2 + y₀ ^ 2) * Real.cos (zeroGaussInitAngle x₀ y₀) ∧
      y₀ = Real.sqrt (x₀ ^ 2 + y₀ ^ 2) * Real.sin (zeroGaussInitAngle x₀ y₀) := by
  set r₀ := Real.sqrt (x₀ ^ 2 + y₀ ^ 2)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hr
  have hr₀_ne : r₀ ≠ 0 := hr₀_pos.ne'
  have hr₀_sq : r₀ ^ 2 = x₀ ^ 2 + y₀ ^ 2 := Real.sq_sqrt hr.le
  have hunit : (x₀ / r₀) ^ 2 + (y₀ / r₀) ^ 2 = 1 := by field_simp [hr₀_ne]; linarith
  have hle1 : x₀ / r₀ ≤ 1 := by nlinarith [sq_nonneg (x₀ / r₀ - 1), sq_nonneg (y₀ / r₀)]
  have hge1 : -1 ≤ x₀ / r₀ := by nlinarith [sq_nonneg (x₀ / r₀ + 1), sq_nonneg (y₀ / r₀)]
  have hcos : Real.cos (zeroGaussInitAngle x₀ y₀) = x₀ / r₀ := by
    dsimp only [zeroGaussInitAngle]
    split_ifs
    · exact Real.cos_arccos hge1 hle1
    · rw [Real.cos_neg]
      exact Real.cos_arccos hge1 hle1
  have hsin_sq : Real.sqrt (1 - (x₀ / r₀) ^ 2) = |y₀ / r₀| := by
    have h1 : 1 - (x₀ / r₀) ^ 2 = (y₀ / r₀) ^ 2 := by linarith
    rw [h1, Real.sqrt_sq_eq_abs]
  have hsin : Real.sin (zeroGaussInitAngle x₀ y₀) = y₀ / r₀ := by
    dsimp only [zeroGaussInitAngle]
    split_ifs with hy
    · rw [Real.sin_arccos, hsin_sq, abs_of_nonneg (div_nonneg hy hr₀_pos.le)]
    · push Not at hy
      rw [Real.sin_neg, Real.sin_arccos, hsin_sq, abs_of_neg (div_neg_of_neg_of_pos hy hr₀_pos)]
      ring
  exact ⟨by rw [hcos]; field_simp [hr₀_ne], by rw [hsin]; field_simp [hr₀_ne]⟩

/-- When `x_0 > 0`, `zeroGaussInitAngle x₀ y₀ = \arctan(y_0 / x_0)` (`main.tex:819–820`). -/
theorem zeroGaussInitAngle_eq_arctan_of_pos {x₀ y₀ : ℝ} (hx : 0 < x₀) :
    zeroGaussInitAngle x₀ y₀ = Real.arctan (y₀ / x₀) := by
  have hr : 0 < x₀ ^ 2 + y₀ ^ 2 := by positivity
  obtain ⟨hcx, hcy⟩ := zeroGaussInitAngle_cos_sin hr
  set r₀ := Real.sqrt (x₀ ^ 2 + y₀ ^ 2)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hr
  have hcos_pos : 0 < Real.cos (zeroGaussInitAngle x₀ y₀) := by
    nlinarith [show r₀ * Real.cos (zeroGaussInitAngle x₀ y₀) = x₀ from hcx.symm]
  have htan : Real.tan (zeroGaussInitAngle x₀ y₀) = y₀ / x₀ := by
    rw [Real.tan_eq_sin_div_cos]
    have hcos_ne : Real.cos (zeroGaussInitAngle x₀ y₀) ≠ 0 := hcos_pos.ne'
    have hx_ne : x₀ ≠ 0 := hx.ne'
    field_simp [hcos_ne, hx_ne]
    calc
      Real.sin (zeroGaussInitAngle x₀ y₀) * x₀
        = (r₀ * Real.sin (zeroGaussInitAngle x₀ y₀)) *
            Real.cos (zeroGaussInitAngle x₀ y₀) := by
            nth_rw 2 [hcx]; ring
      _ = y₀ * Real.cos (zeroGaussInitAngle x₀ y₀) := by rw [← hcy]
      _ = Real.cos (zeroGaussInitAngle x₀ y₀) * y₀ := by ring
  have hmem : zeroGaussInitAngle x₀ y₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    dsimp only [zeroGaussInitAngle]
    split_ifs
    · refine ⟨by linarith [Real.arccos_nonneg (x₀ / r₀), Real.pi_pos], ?_⟩
      exact Real.arccos_lt_pi_div_two.mpr (div_pos hx hr₀_pos)
    · refine ⟨?_, by linarith [Real.arccos_nonneg (x₀ / r₀), Real.pi_pos]⟩
      linarith [Real.arccos_lt_pi_div_two.mpr (div_pos hx hr₀_pos)]
  exact (Real.arctan_eq_of_tan_eq htan hmem).symm

/-- Explicit horizontal `x`-coordinate of the solution of `(sistemagauss2)` with initial data
`(x_0, y_0, \theta_0)` (`main.tex:776, 781, 820`). -/
def zeroGaussSolX (x₀ y₀ θ₀ t : ℝ) : ℝ :=
  Real.sqrt (zeroGaussDriftParam x₀ y₀ θ₀ * t + (x₀ ^ 2 + y₀ ^ 2)) *
    Real.cos (zeroGaussPolarAngle x₀ y₀ θ₀ (zeroGaussInitAngle x₀ y₀) t)

/-- Explicit horizontal `y`-coordinate of the solution of `(sistemagauss2)` with initial data
`(x_0, y_0, \theta_0)` (`main.tex:777, 781, 820`). -/
def zeroGaussSolY (x₀ y₀ θ₀ t : ℝ) : ℝ :=
  Real.sqrt (zeroGaussDriftParam x₀ y₀ θ₀ * t + (x₀ ^ 2 + y₀ ^ 2)) *
    Real.sin (zeroGaussPolarAngle x₀ y₀ θ₀ (zeroGaussInitAngle x₀ y₀) t)

/-- Explicit tangent angle `\theta(t)` of the solution of `(sistemagauss2)` with initial data
`(x_0, y_0, \theta_0)`. -/
def zeroGaussSolTheta (x₀ y₀ θ₀ t : ℝ) : ℝ :=
  let a := zeroGaussDriftParam x₀ y₀ θ₀
  let r₀Sq := x₀ ^ 2 + y₀ ^ 2
  let ε := zeroGaussOrientationSign x₀ y₀ θ₀
  let α₀ := zeroGaussInitAngle x₀ y₀
  let φ : ℝ → ℝ := fun τ ↦ ε * Real.arccos (a / (2 * Real.sqrt (a * τ + r₀Sq)))
  zeroGaussPolarAngle x₀ y₀ θ₀ α₀ t + φ t + (θ₀ - (α₀ + φ 0))

/-- Initial conditions `(x(0), y(0), \theta(0)) = (x_0, y_0, \theta_0)` for the explicit solution
when `y_0\cos\theta_0 - x_0\sin\theta_0 \ne 0`. -/
theorem zeroGaussSol_init {x₀ y₀ θ₀ : ℝ}
    (hcross : y₀ * Real.cos θ₀ - x₀ * Real.sin θ₀ ≠ 0) :
    zeroGaussSolX x₀ y₀ θ₀ 0 = x₀ ∧
      zeroGaussSolY x₀ y₀ θ₀ 0 = y₀ ∧
      zeroGaussSolTheta x₀ y₀ θ₀ 0 = θ₀ := by
  obtain ⟨hx, hy⟩ := zeroGaussInitAngle_cos_sin (radius_sq_pos_of_cross_ne hcross)
  exact ⟨by simp [zeroGaussSolX, hx.symm], by simp [zeroGaussSolY, hy.symm],
    by simp [zeroGaussSolTheta]⟩

/-- Derivative of `zeroGaussPolarAngle x₀ y₀ θ₀ α₀` on `zeroGaussOpenInterval a r₀Sq`. -/
theorem hasDerivAt_zeroGaussPolarAngle {x₀ y₀ θ₀ α₀ t : ℝ}
    (hr : 0 < x₀ ^ 2 + y₀ ^ 2)
    (ht : t ∈ zeroGaussOpenInterval (zeroGaussDriftParam x₀ y₀ θ₀) (x₀ ^ 2 + y₀ ^ 2)) :
    HasDerivAt (zeroGaussPolarAngle x₀ y₀ θ₀ α₀)
      (zeroGaussOrientationSign x₀ y₀ θ₀ *
        zeroGaussG (zeroGaussDriftParam x₀ y₀ θ₀) (x₀ ^ 2 + y₀ ^ 2) t /
        (2 * (zeroGaussDriftParam x₀ y₀ θ₀ * t + (x₀ ^ 2 + y₀ ^ 2)))) t := by
  set a := zeroGaussDriftParam x₀ y₀ θ₀
  set r₀Sq := x₀ ^ 2 + y₀ ^ 2
  set ε := zeroGaussOrientationSign x₀ y₀ θ₀
  by_cases ha0 : a = 0
  · have hfun : zeroGaussPolarAngle x₀ y₀ θ₀ α₀ = fun τ ↦ α₀ + ε * τ / Real.sqrt r₀Sq := by
      ext τ; simp [zeroGaussPolarAngle, a, r₀Sq, ε, ha0]
    rw [hfun]
    have h1 := hasDerivAt_linear (ε / Real.sqrt r₀Sq) α₀ t
    have hfun2 : (fun τ ↦ (ε / Real.sqrt r₀Sq) * τ + α₀) = fun τ ↦ α₀ + ε * τ / Real.sqrt r₀Sq := by
      ext τ; ring
    rw [hfun2] at h1
    have hg0 : zeroGaussG a r₀Sq t = 2 * Real.sqrt r₀Sq := by
      simp only [zeroGaussG, zeroGaussRadicand, ha0]
      have h4 : -0 ^ 2 + 4 * 0 * t + 4 * r₀Sq = (2 * Real.sqrt r₀Sq) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hr.le]; ring
      rw [h4, Real.sqrt_sq (by positivity)]
    have hr₀_ne : Real.sqrt r₀Sq ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
    have hsq0 : Real.sqrt r₀Sq ^ 2 = r₀Sq := Real.sq_sqrt hr.le
    convert h1 using 1
    rw [hg0, ha0]
    field_simp [hr.ne', hr₀_ne]
    rw [hsq0]; ring
  · have hfun : zeroGaussPolarAngle x₀ y₀ θ₀ α₀ =
        fun τ ↦ α₀ + ε * (zeroGaussAnglePrimitive a r₀Sq τ - zeroGaussAnglePrimitive a r₀Sq 0) := by
      ext τ; simp [zeroGaussPolarAngle, a, r₀Sq, ε, ha0]
    rw [hfun]
    have hp := hasDerivAt_zeroGaussAnglePrimitive ha0 hr ht
    rw [abs_of_pos (linear_radius_sq_pos_of_mem_openInterval hr ht)] at hp
    have h2 := (hasDerivAt_const t α₀).add
      ((hp.sub (hasDerivAt_const t (zeroGaussAnglePrimitive a r₀Sq 0))).const_mul ε)
    convert h2 using 1; ring

/-- Explicit solution existence (`main.tex:796, 818–822`): for initial data `(x_0, y_0, \theta_0)`
with `y_0\cos\theta_0 - x_0\sin\theta_0 \ne 0`, `(zeroGaussSolX, zeroGaussSolY, zeroGaussSolTheta)`
solves `(sistemagauss2)` on the entire maximal open interval `zeroGaussOpenInterval a r₀Sq`. -/
theorem zeroGaussSol_isFlatE2ZeroGauss {x₀ y₀ θ₀ : ℝ}
    (hcross : y₀ * Real.cos θ₀ - x₀ * Real.sin θ₀ ≠ 0) :
    IsFlatE2ZeroGauss (zeroGaussSolX x₀ y₀ θ₀) (zeroGaussSolY x₀ y₀ θ₀)
      (zeroGaussSolTheta x₀ y₀ θ₀)
      (zeroGaussOpenInterval (zeroGaussDriftParam x₀ y₀ θ₀) (x₀ ^ 2 + y₀ ^ 2)) := by
  set a := zeroGaussDriftParam x₀ y₀ θ₀
  set r₀Sq := x₀ ^ 2 + y₀ ^ 2
  set ε := zeroGaussOrientationSign x₀ y₀ θ₀
  set α₀ := zeroGaussInitAngle x₀ y₀
  have hr₀ : 0 < r₀Sq := radius_sq_pos_of_cross_ne hcross
  have hε_pair : ε ∈ ({-1, 1} : Set ℝ) := zeroGaussOrientationSign_mem_pair hcross
  have hε_sq : ε ^ 2 = 1 := zeroGaussOrientationSign_sq hcross
  obtain ⟨hx0, hy0⟩ := zeroGaussInitAngle_cos_sin hr₀
  let r : ℝ → ℝ := fun τ ↦ Real.sqrt (a * τ + r₀Sq)
  let φ : ℝ → ℝ := fun τ ↦ ε * Real.arccos (a / (2 * r τ))
  let c₀ : ℝ := θ₀ - (α₀ + φ 0)
  have hφ_trig : ∀ τ ∈ zeroGaussOpenInterval a r₀Sq,
      Real.cos (φ τ) = a / (2 * r τ) ∧
        Real.sin (φ τ) = ε * zeroGaussG a r₀Sq τ / (2 * r τ) := by
    intro τ hτ
    have hlin := linear_radius_sq_pos_of_mem_openInterval hr₀ hτ
    have hrad := (mem_zeroGaussOpenInterval_iff_radicand_pos hr₀).mp hτ
    have hr_pos : 0 < r τ := Real.sqrt_pos.mpr hlin
    have hr_ne : r τ ≠ 0 := hr_pos.ne'
    have hr_sq : r τ ^ 2 = a * τ + r₀Sq := Real.sq_sqrt hlin.le
    have hg_sq : zeroGaussG a r₀Sq τ ^ 2 = zeroGaussRadicand a r₀Sq τ := Real.sq_sqrt hrad.le
    have hsum : a ^ 2 + zeroGaussG a r₀Sq τ ^ 2 = 4 * r τ ^ 2 := by
      rw [hg_sq, hr_sq]; simp only [zeroGaussRadicand]; ring
    have hbd1 : a / (2 * r τ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg (2 * r τ - a), sq_nonneg (zeroGaussG a r₀Sq τ)]
    have hbd2 : -1 ≤ a / (2 * r τ) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (2 * r τ + a), sq_nonneg (zeroGaussG a r₀Sq τ)]
    have hcos_arccos := Real.cos_arccos hbd2 hbd1
    have hsin_arccos : Real.sin (Real.arccos (a / (2 * r τ))) =
        zeroGaussG a r₀Sq τ / (2 * r τ) := by
      rw [Real.sin_arccos]
      have h1 : 1 - (a / (2 * r τ)) ^ 2 = (zeroGaussG a r₀Sq τ / (2 * r τ)) ^ 2 := by
        field_simp [hr_ne]; linarith
      have hg_nonneg : 0 ≤ zeroGaussG a r₀Sq τ := Real.sqrt_nonneg _
      rw [h1, Real.sqrt_sq (div_nonneg hg_nonneg (by positivity))]
    rcases hε_pair with hε | hε
    · dsimp only [φ]
      rw [hε, neg_one_mul, Real.cos_neg, Real.sin_neg, hcos_arccos, hsin_arccos]
      exact ⟨rfl, by ring⟩
    · dsimp only [φ]
      rw [hε, one_mul, hcos_arccos, hsin_arccos]
      exact ⟨rfl, by ring⟩
  have hc₀_trig : Real.cos c₀ = 1 ∧ Real.sin c₀ = 0 := by
    have h0_mem : (0 : ℝ) ∈ zeroGaussOpenInterval a r₀Sq := by
      rw [mem_zeroGaussOpenInterval_iff_radicand_pos hr₀]
      have htrig := Real.cos_sq_add_sin_sq θ₀
      have hsq : 0 < (y₀ * Real.cos θ₀ - x₀ * Real.sin θ₀) ^ 2 := sq_pos_of_ne_zero hcross
      have hid0 : (x₀ * Real.cos θ₀ + y₀ * Real.sin θ₀) ^ 2 +
          (y₀ * Real.cos θ₀ - x₀ * Real.sin θ₀) ^ 2 = x₀ ^ 2 + y₀ ^ 2 := by
        linear_combination (x₀ ^ 2 + y₀ ^ 2) * htrig
      dsimp only [zeroGaussRadicand, a, r₀Sq, zeroGaussDriftParam, zeroGaussFirstIntegral]
      nlinarith
    obtain ⟨hcosφ0, hsinφ0⟩ := hφ_trig 0 h0_mem
    have hr0_eq : r 0 = Real.sqrt r₀Sq := by simp [r]
    have hr0_pos : 0 < r 0 := by rw [hr0_eq]; exact Real.sqrt_pos.mpr hr₀
    have hr0_ne : r 0 ≠ 0 := hr0_pos.ne'
    have hcos_diff : Real.cos (θ₀ - α₀) = a / (2 * r 0) := by
      rw [Real.cos_sub]
      have hx0' : r 0 * Real.cos α₀ = x₀ := by rw [hr0_eq]; exact hx0.symm
      have hy0' : r 0 * Real.sin α₀ = y₀ := by rw [hr0_eq]; exact hy0.symm
      dsimp only [a, zeroGaussDriftParam, zeroGaussFirstIntegral]
      field_simp [hr0_ne]
      calc
        (Real.cos θ₀ * Real.cos α₀ + Real.sin θ₀ * Real.sin α₀) * r 0
          = (r 0 * Real.cos α₀) * Real.cos θ₀ + (r 0 * Real.sin α₀) * Real.sin θ₀ := by ring
        _ = x₀ * Real.cos θ₀ + y₀ * Real.sin θ₀ := by rw [hx0', hy0']
        _ = Real.cos θ₀ * x₀ + Real.sin θ₀ * y₀ := by ring
    have hsin_diff : Real.sin (θ₀ - α₀) = ε * zeroGaussG a r₀Sq 0 / (2 * r 0) := by
      rw [Real.sin_sub]
      have hx0' : r 0 * Real.cos α₀ = x₀ := by rw [hr0_eq]; exact hx0.symm
      have hy0' : r 0 * Real.sin α₀ = y₀ := by rw [hr0_eq]; exact hy0.symm
      have hcross_sign : x₀ * Real.sin θ₀ - y₀ * Real.cos θ₀ = ε * zeroGaussG a r₀Sq 0 / 2 := by
        have hrad0 : 0 < zeroGaussRadicand a r₀Sq 0 :=
          (mem_zeroGaussOpenInterval_iff_radicand_pos hr₀).mp h0_mem
        have hg0_pos : 0 < zeroGaussG a r₀Sq 0 / 2 := half_pos (Real.sqrt_pos.mpr hrad0)
        have hsq0 : (x₀ * Real.sin θ₀ - y₀ * Real.cos θ₀) ^ 2 = (zeroGaussG a r₀Sq 0 / 2) ^ 2 := by
          have hgsq0 : zeroGaussG a r₀Sq 0 ^ 2 = zeroGaussRadicand a r₀Sq 0 :=
            Real.sq_sqrt hrad0.le
          have htrig := Real.cos_sq_add_sin_sq θ₀
          have hid0 : (x₀ * Real.cos θ₀ + y₀ * Real.sin θ₀) ^ 2 +
              (y₀ * Real.cos θ₀ - x₀ * Real.sin θ₀) ^ 2 = r₀Sq := by
            dsimp only [r₀Sq]; linear_combination (x₀ ^ 2 + y₀ ^ 2) * htrig
          have ha_sq : a ^ 2 = 4 * (x₀ * Real.cos θ₀ + y₀ * Real.sin θ₀) ^ 2 := by
            dsimp only [a, zeroGaussDriftParam, zeroGaussFirstIntegral]; ring
          have hcsq : (x₀ * Real.sin θ₀ - y₀ * Real.cos θ₀) ^ 2 =
              (y₀ * Real.cos θ₀ - x₀ * Real.sin θ₀) ^ 2 := by ring
          dsimp only [zeroGaussRadicand] at hgsq0
          linarith
        have habs0 : |x₀ * Real.sin θ₀ - y₀ * Real.cos θ₀| = zeroGaussG a r₀Sq 0 / 2 := by
          rw [← Real.sqrt_sq_eq_abs, hsq0, Real.sqrt_sq hg0_pos.le]
        have hne0 : x₀ * Real.sin θ₀ - y₀ * Real.cos θ₀ ≠ 0 := fun hz ↦ hcross (by linarith)
        rcases lt_or_gt_of_ne hne0 with hneg0 | hpos0
        · have hε0 : ε = -1 := by
            dsimp only [ε, zeroGaussOrientationSign]; exact realSign_of_neg hneg0
          rw [abs_of_neg hneg0] at habs0; rw [hε0]; linarith
        · have hε0 : ε = 1 := by
            dsimp only [ε, zeroGaussOrientationSign]; exact realSign_of_pos hpos0
          rw [abs_of_pos hpos0] at habs0; rw [hε0]; linarith
      field_simp [hr0_ne]
      calc
        (Real.sin θ₀ * Real.cos α₀ - Real.cos θ₀ * Real.sin α₀) * 2 * r 0
          = 2 * ((r 0 * Real.cos α₀) * Real.sin θ₀ - (r 0 * Real.sin α₀) * Real.cos θ₀) := by ring
        _ = 2 * (x₀ * Real.sin θ₀ - y₀ * Real.cos θ₀) := by rw [hx0', hy0']
        _ = 2 * (ε * zeroGaussG a r₀Sq 0 / 2) := by rw [hcross_sign]
        _ = ε * zeroGaussG a r₀Sq 0 := by ring
    have hc₀_eq : c₀ = (θ₀ - α₀) - φ 0 := by dsimp only [c₀]; ring
    have htrig1 := Real.cos_sq_add_sin_sq (φ 0)
    refine ⟨?_, ?_⟩
    · rw [hc₀_eq, Real.cos_sub, hcos_diff, hsin_diff, ← hcosφ0, ← hsinφ0]; linarith
    · rw [hc₀_eq, Real.sin_sub, hsin_diff, hcos_diff, ← hcosφ0, ← hsinφ0]; ring
  intro t ht
  have hlin := linear_radius_sq_pos_of_mem_openInterval hr₀ ht
  have hrad := (mem_zeroGaussOpenInterval_iff_radicand_pos hr₀).mp ht
  have hr_pos : 0 < r t := Real.sqrt_pos.mpr hlin
  have hr_ne : r t ≠ 0 := hr_pos.ne'
  have hr_sq : r t ^ 2 = a * t + r₀Sq := Real.sq_sqrt hlin.le
  have hg_pos : 0 < zeroGaussG a r₀Sq t := Real.sqrt_pos.mpr hrad
  have hg_ne : zeroGaussG a r₀Sq t ≠ 0 := hg_pos.ne'
  have hg_sq : zeroGaussG a r₀Sq t ^ 2 = zeroGaussRadicand a r₀Sq t := Real.sq_sqrt hrad.le
  have hα_d := hasDerivAt_zeroGaussPolarAngle (α₀ := α₀) hr₀ ht
  set α := zeroGaussPolarAngle x₀ y₀ θ₀ α₀
  obtain ⟨hcosφ, hsinφ⟩ := hφ_trig t ht
  have hθ_trig : Real.cos (zeroGaussSolTheta x₀ y₀ θ₀ t) = Real.cos (α t + φ t) ∧
      Real.sin (zeroGaussSolTheta x₀ y₀ θ₀ t) = Real.sin (α t + φ t) := by
    have hsplit : zeroGaussSolTheta x₀ y₀ θ₀ t = (α t + φ t) + c₀ := by
      dsimp only [zeroGaussSolTheta, α, a, r₀Sq, ε, α₀, φ, c₀]
    rw [hsplit]
    exact ⟨by rw [Real.cos_add, hc₀_trig.1, hc₀_trig.2]; ring,
      by rw [Real.sin_add, hc₀_trig.1, hc₀_trig.2]; ring⟩
  have hr_d : HasDerivAt r (a / (2 * r t)) t := by
    have h2 := (hasDerivAt_linear a r₀Sq t).sqrt hlin.ne'
    convert h2 using 1
  have hx_d : HasDerivAt (zeroGaussSolX x₀ y₀ θ₀)
      (Real.cos (zeroGaussSolTheta x₀ y₀ θ₀ t)) t := by
    have hhmul := hr_d.mul ((Real.hasDerivAt_cos (α t)).comp t hα_d)
    change HasDerivAt (zeroGaussSolX x₀ y₀ θ₀) _ t at hhmul
    convert hhmul using 1
    dsimp only [Function.comp_apply]
    rw [hθ_trig.1, Real.cos_add, hcosφ, hsinφ]
    dsimp only [a, r₀Sq, ε]
    rw [← hr_sq]
    field_simp [hr_ne]; ring
  have hy_d : HasDerivAt (zeroGaussSolY x₀ y₀ θ₀)
      (Real.sin (zeroGaussSolTheta x₀ y₀ θ₀ t)) t := by
    have hhmul := hr_d.mul ((Real.hasDerivAt_sin (α t)).comp t hα_d)
    change HasDerivAt (zeroGaussSolY x₀ y₀ θ₀) _ t at hhmul
    convert hhmul using 1
    dsimp only [Function.comp_apply]
    rw [hθ_trig.2, Real.sin_add, hcosφ, hsinφ]
    dsimp only [a, r₀Sq, ε]
    rw [← hr_sq]
    field_simp [hr_ne]
  have harg_ne1 : a / (2 * r t) ≠ -1 := by
    intro heq
    have h1 : a = -2 * r t := by
      have := congrArg (fun z ↦ z * (2 * r t)) heq; field_simp [hr_ne] at this; linarith
    have h2 : a ^ 2 = 4 * r t ^ 2 := by rw [h1]; ring
    rw [hr_sq] at h2; simp only [zeroGaussRadicand] at hrad; linarith
  have harg_ne2 : a / (2 * r t) ≠ 1 := by
    intro heq
    have h1 : a = 2 * r t := by
      have := congrArg (fun z ↦ z * (2 * r t)) heq; field_simp [hr_ne] at this; linarith
    have h2 : a ^ 2 = 4 * r t ^ 2 := by rw [h1]; ring
    rw [hr_sq] at h2; simp only [zeroGaussRadicand] at hrad; linarith
  have harg_d : HasDerivAt (fun τ ↦ a / (2 * r τ)) (-a ^ 2 / (4 * r t ^ 3)) t := by
    have hden_d : HasDerivAt (fun τ ↦ 2 * r τ) (a / r t) t := by
      convert hr_d.const_mul 2 using 1; field_simp [hr_ne]
    convert (hasDerivAt_const t a).div hden_d (by positivity) using 1
    field_simp [hr_ne]; ring
  have hsqrt_arccos : Real.sqrt (1 - (a / (2 * r t)) ^ 2) = zeroGaussG a r₀Sq t / (2 * r t) := by
    have h1 : 1 - (a / (2 * r t)) ^ 2 = (zeroGaussG a r₀Sq t / (2 * r t)) ^ 2 := by
      have hsum : a ^ 2 + zeroGaussG a r₀Sq t ^ 2 = 4 * r t ^ 2 := by
        rw [hg_sq, hr_sq]; simp only [zeroGaussRadicand]; ring
      field_simp [hr_ne]; linarith
    rw [h1, Real.sqrt_sq (by positivity)]
  have hφ_d : HasDerivAt φ (ε * a ^ 2 / (2 * zeroGaussG a r₀Sq t * r t ^ 2)) t := by
    have harccos := (Real.hasDerivAt_arccos harg_ne1 harg_ne2).comp t harg_d
    have hmul := harccos.const_mul ε
    change HasDerivAt φ _ t at hmul
    convert hmul using 1
    rw [hsqrt_arccos]; field_simp [hr_ne, hg_ne]; ring
  have hθ_d : HasDerivAt (zeroGaussSolTheta x₀ y₀ θ₀) (2 * ε / zeroGaussG a r₀Sq t) t := by
    have h1 := (hα_d.add hφ_d).add (hasDerivAt_const t c₀)
    change HasDerivAt (zeroGaussSolTheta x₀ y₀ θ₀)
      (ε * zeroGaussG a r₀Sq t / (2 * (a * t + r₀Sq)) +
        ε * a ^ 2 / (2 * zeroGaussG a r₀Sq t * r t ^ 2) + 0) t at h1
    convert h1 using 1
    rw [← hr_sq]
    have hsum : a ^ 2 + zeroGaussG a r₀Sq t ^ 2 = 4 * r t ^ 2 := by
      rw [hg_sq, hr_sq]; simp only [zeroGaussRadicand]; ring
    have hsum' : ε * (a ^ 2 + zeroGaussG a r₀Sq t ^ 2) = ε * (4 * r t ^ 2) :=
      congrArg (ε * ·) hsum
    field_simp [hr_ne, hg_ne]
    linarith
  refine ⟨hx_d, hy_d, 2 * ε / zeroGaussG a r₀Sq t, hθ_d, ?_⟩
  have hcross_t :
      zeroGaussSolY x₀ y₀ θ₀ t * Real.cos (zeroGaussSolTheta x₀ y₀ θ₀ t) -
        zeroGaussSolX x₀ y₀ θ₀ t * Real.sin (zeroGaussSolTheta x₀ y₀ θ₀ t) =
      -ε * zeroGaussG a r₀Sq t / 2 := by
    dsimp only [zeroGaussSolX, zeroGaussSolY]
    change r t * Real.sin (α t) * Real.cos (zeroGaussSolTheta x₀ y₀ θ₀ t) -
      r t * Real.cos (α t) * Real.sin (zeroGaussSolTheta x₀ y₀ θ₀ t) = _
    rw [hθ_trig.1, hθ_trig.2, Real.cos_add, Real.sin_add, hcosφ, hsinφ]
    have htrig := Real.cos_sq_add_sin_sq (α t)
    calc
      r t * Real.sin (α t) * (Real.cos (α t) * (a / (2 * r t)) -
            Real.sin (α t) * (ε * zeroGaussG a r₀Sq t / (2 * r t))) -
          r t * Real.cos (α t) * (Real.sin (α t) * (a / (2 * r t)) +
            Real.cos (α t) * (ε * zeroGaussG a r₀Sq t / (2 * r t)))
        = -(r t * (ε * zeroGaussG a r₀Sq t / (2 * r t))) *
            (Real.cos (α t) ^ 2 + Real.sin (α t) ^ 2) := by ring
      _ = -(r t * (ε * zeroGaussG a r₀Sq t / (2 * r t))) := by rw [htrig, mul_one]
      _ = -ε * zeroGaussG a r₀Sq t / 2 := by field_simp [hr_ne]
  rw [hcross_t]
  field_simp [hg_ne]
  nlinarith [hε_sq]

/-- Explicit rotational exponential action `\exp(s A(1))(x, y)` in flat `\widetilde{E}(2)`. -/
theorem expOp_e2Matrix_one_eq_rot (s x y : ℝ) :
    SemidirectR2R.expOp (e2Matrix 1) s (WithLp.toLp 2 ![x, y]) =
      WithLp.toLp 2 ![x * Real.cos s - y * Real.sin s, x * Real.sin s + y * Real.cos s] := by
  let e₀ : E2 := WithLp.toLp 2 ![1, 0]
  let e₁ : E2 := WithLp.toLp 2 ![0, 1]
  have hdecomp : ∀ a b : ℝ, WithLp.toLp 2 ![a, b] = a • e₀ + b • e₁ := by
    intro a b; ext i; fin_cases i <;> simp [e₀, e₁]
  let w : ℝ → E2 := fun τ ↦
    (x * Real.cos τ - y * Real.sin τ) • e₀ + (x * Real.sin τ + y * Real.cos τ) • e₁
  let f : ℝ → E2 := fun τ ↦ SemidirectR2R.expOp (e2Matrix 1) (-τ) (w τ)
  have hw_deriv : ∀ τ : ℝ, HasDerivAt w (SemidirectR2R.Aop (e2Matrix 1) (w τ)) τ := by
    intro τ
    have h0 : HasDerivAt (fun z ↦ x * Real.cos z - y * Real.sin z)
        (-x * Real.sin τ - y * Real.cos τ) τ := by
      convert ((Real.hasDerivAt_cos τ).const_mul x).sub ((Real.hasDerivAt_sin τ).const_mul y)
        using 1; ring
    have h1 : HasDerivAt (fun z ↦ x * Real.sin z + y * Real.cos z)
        (x * Real.cos τ - y * Real.sin τ) τ := by
      convert ((Real.hasDerivAt_sin τ).const_mul x).add ((Real.hasDerivAt_cos τ).const_mul y)
        using 1; ring
    have hsum := (h0.smul_const e₀).add (h1.smul_const e₁)
    change HasDerivAt w _ τ at hsum
    convert hsum using 1
    ext i; fin_cases i
    · simp [w, e₀, e₁, SemidirectR2R.Aop_apply_zero, e2Matrix_zero_zero, e2Matrix_zero_one]; ring
    · simp [w, e₀, e₁, SemidirectR2R.Aop_apply_one, e2Matrix_one_zero, e2Matrix_one_one]
  have hf_deriv : ∀ τ : ℝ, HasDerivAt f 0 τ := by
    intro τ
    have hexp : HasDerivAt (fun z : ℝ ↦ SemidirectR2R.expOp (e2Matrix 1) (-z))
        (-(SemidirectR2R.expOp (e2Matrix 1) (-τ) * SemidirectR2R.Aop (e2Matrix 1))) τ := by
      have h := (SemidirectR2R.hasDerivAt_expOp (e2Matrix 1) (-τ)).scomp τ (hasDerivAt_id τ).neg
      change HasDerivAt (fun z : ℝ ↦ SemidirectR2R.expOp (e2Matrix 1) (-z)) _ τ at h
      convert h using 1
      rw [neg_one_smul]
    have hclm := hexp.clm_apply (hw_deriv τ)
    change HasDerivAt f _ τ at hclm
    convert hclm using 1
    simp
  have hf_const : f s = f 0 :=
    is_const_of_deriv_eq_zero (fun τ ↦ (hf_deriv τ).differentiableAt)
      (fun τ ↦ (hf_deriv τ).deriv) s 0
  have hf0 : f 0 = WithLp.toLp 2 ![x, y] := by simp [f, w, hdecomp]
  rw [hf0] at hf_const
  calc
    SemidirectR2R.expOp (e2Matrix 1) s (WithLp.toLp 2 ![x, y])
      = SemidirectR2R.expOp (e2Matrix 1) s (f s) := by rw [hf_const]
    _ = w s := by simp [f]
    _ = WithLp.toLp 2 ![x * Real.cos s - y * Real.sin s, x * Real.sin s + y * Real.cos s] := by
      rw [hdecomp]

/-- Vertical cylinder characterization (`main.tex:738, 825–827`): when `a = 0`, the horizontal
circle `(r_0\cos(\alpha_0 + \varepsilon t / r_0), r_0\sin(\alpha_0 + \varepsilon t / r_0))`
generates the vertical right circular cylinder
`\{p \in \widetilde{E}(2) \mid p.x^2 + p.y^2 = r_0^2\}`. -/
theorem verticallyInvariantSurface_circle_eq_cylinder {r₀ α₀ ε : ℝ}
    (hr₀ : 0 < r₀) (hε : ε ∈ ({-1, 1} : Set ℝ)) :
    verticallyInvariantSurface (e2Matrix 1)
        (fun t ↦ r₀ * Real.cos (α₀ + ε * t / r₀))
        (fun t ↦ r₀ * Real.sin (α₀ + ε * t / r₀)) =
      {p : SemidirectR2R (e2Matrix 1) | p.x ^ 2 + p.y ^ 2 = r₀ ^ 2} := by
  ext p
  rw [mem_verticallyInvariantSurface_iff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, s, rfl⟩
    rw [verticallyInvariantParam_apply, verticalTranslation_mk, expOp_e2Matrix_one_eq_rot,
      ← SemidirectR2R.horiz_apply_zero, ← SemidirectR2R.horiz_apply_one,
      SemidirectR2R.horiz_mkHorizVert]
    change (r₀ * Real.cos (α₀ + ε * t / r₀) * Real.cos s -
        r₀ * Real.sin (α₀ + ε * t / r₀) * Real.sin s) ^ 2 +
      (r₀ * Real.cos (α₀ + ε * t / r₀) * Real.sin s +
        r₀ * Real.sin (α₀ + ε * t / r₀) * Real.cos s) ^ 2 = r₀ ^ 2
    have htrig1 := Real.cos_sq_add_sin_sq (α₀ + ε * t / r₀)
    have htrig2 := Real.cos_sq_add_sin_sq s
    linear_combination r₀ ^ 2 * htrig1 + r₀ ^ 2 * (Real.cos s ^ 2 + Real.sin s ^ 2 - 1) * htrig1 +
      r₀ ^ 2 * htrig2
  · intro hp
    have htrig_nz := Real.cos_sq_add_sin_sq (-p.z)
    have hrot_sq : (p.x * Real.cos (-p.z) - p.y * Real.sin (-p.z)) ^ 2 +
        (p.x * Real.sin (-p.z) + p.y * Real.cos (-p.z)) ^ 2 = r₀ ^ 2 := by
      calc
        (p.x * Real.cos (-p.z) - p.y * Real.sin (-p.z)) ^ 2 +
            (p.x * Real.sin (-p.z) + p.y * Real.cos (-p.z)) ^ 2
          = (p.x ^ 2 + p.y ^ 2) * (Real.cos (-p.z) ^ 2 + Real.sin (-p.z) ^ 2) := by ring
        _ = r₀ ^ 2 := by rw [hp, htrig_nz, mul_one]
    have hrot_pos : 0 < (p.x * Real.cos (-p.z) - p.y * Real.sin (-p.z)) ^ 2 +
        (p.x * Real.sin (-p.z) + p.y * Real.cos (-p.z)) ^ 2 := by rw [hrot_sq]; positivity
    obtain ⟨hxq, hyq⟩ := zeroGaussInitAngle_cos_sin hrot_pos
    rw [hrot_sq, Real.sqrt_sq hr₀.le] at hxq hyq
    set β := zeroGaussInitAngle (p.x * Real.cos (-p.z) - p.y * Real.sin (-p.z))
      (p.x * Real.sin (-p.z) + p.y * Real.cos (-p.z))
    have hε_ne : ε ≠ 0 := by rcases hε with h | h <;> rw [h] <;> norm_num
    refine ⟨(β - α₀) * r₀ / ε, p.z, ?_⟩
    have hang : α₀ + ε * ((β - α₀) * r₀ / ε) / r₀ = β := by field_simp [hε_ne, hr₀.ne']; ring
    rw [verticallyInvariantParam_apply, verticalTranslation_mk, expOp_e2Matrix_one_eq_rot, hang]
    have htrig := Real.cos_sq_add_sin_sq p.z
    apply SemidirectR2R.ext
    · rw [← SemidirectR2R.horiz_apply_zero, SemidirectR2R.horiz_mkHorizVert]
      change r₀ * Real.cos β * Real.cos p.z - r₀ * Real.sin β * Real.sin p.z = p.x
      rw [← hxq, ← hyq]; simp only [Real.cos_neg, Real.sin_neg]
      linear_combination p.x * htrig
    · rw [← SemidirectR2R.horiz_apply_one, SemidirectR2R.horiz_mkHorizVert]
      change r₀ * Real.cos β * Real.sin p.z + r₀ * Real.sin β * Real.cos p.z = p.y
      rw [← hxq, ← hyq]; simp only [Real.cos_neg, Real.sin_neg]
      linear_combination p.y * htrig
    · rw [SemidirectR2R.z_mkHorizVert, add_zero]

end ExplicitSolutionsAndClassification

end Papers.arxiv_2307_14716
