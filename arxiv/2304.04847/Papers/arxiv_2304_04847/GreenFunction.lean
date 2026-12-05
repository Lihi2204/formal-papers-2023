module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Barker, "Existence of Traveling in
   a Nicholson Blowfies Model with Delayed Diffusion Term", arXiv:2304.04847,
   https://arxiv.org/abs/2304.04847v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04847.Defs
public import Papers.arxiv_2304_04847.CharacteristicRoots
public import Papers.arxiv_2304_04847.GreenZero
public import Papers.arxiv_2304_04847.GreenBounds
public import Papers.arxiv_2304_04847.GreenPositivity

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Smoothness Decomposition of the Delayed Green's Kernel Difference

Fourier representation, differentiability, continuity, exponential decay, and integrability of the
kernel difference `greenDiff c d r₁ t = G(t, r₁) - G₀(t)` and the regularized remainder
`greenRem c d r₁ t = greenDiffDeriv c d r₁ t - c (G₀(t + r₁) - G₀(t))`, providing the exact
cancelation of jump singularities used in `PerronInversion.lean` (`arXiv:2304.04847`).

## Main declarations

- `greenDiff`, `greenDiffDerivHat`, `greenDiffDeriv`, `greenRem`, `greenRemDeriv`: kernel
  difference, Fourier derivative symbol, and regularized remainder with its derivative.
- `hasDerivAt_greenDiff`, `hasDerivAt_greenRem`: exact parametric-integral differentiation.
- `greenDiff_exp_decay`, `greenDiffDeriv_exp_decay`, `greenRem_exp_decay`,
  `greenRemDeriv_exp_decay`: uniform exponential decay rates.
- `greenDiff_integrable`, `greenDiffDeriv_integrable`, `greenRem_integrable`,
  `greenRemDeriv_integrable`: global integrability for small `r₁ ≥ 0`.
-/

namespace Papers.arxiv_2304_04847

open Complex Filter MeasureTheory Metric Set
open scoped Topology

public section

/-- Kernel difference `G(t, r₁) - G₀(t)`. -/
noncomputable def greenDiff (c d r₁ t : ℝ) : ℝ :=
  greenKernel c d r₁ t - greenZeroKernel c d t

theorem greenDiff_def (c d r₁ : ℝ) :
    greenDiff c d r₁ = fun t : ℝ ↦ greenKernel c d r₁ t - greenZeroKernel c d t := by rfl

@[simp]
theorem greenDiff_apply (c d r₁ t : ℝ) :
    greenDiff c d r₁ t = greenKernel c d r₁ t - greenZeroKernel c d t := by rfl

/-- Fourier symbol `(i ξ) ((greenDenom r₁ ξ)⁻¹ - (greenDenom 0 ξ)⁻¹)` of `(greenDiff)'`. -/
noncomputable def greenDiffDerivHat (c d r₁ : ℝ) (ξ : ℝ) : ℂ :=
  (Complex.I * (ξ : ℂ)) * ((greenDenom c d r₁ (ξ : ℂ))⁻¹ - (greenDenom c d 0 (ξ : ℂ))⁻¹)

theorem greenDiffDerivHat_def (c d r₁ : ℝ) :
    greenDiffDerivHat c d r₁ = fun ξ : ℝ ↦ (Complex.I * (ξ : ℂ)) *
      ((greenDenom c d r₁ (ξ : ℂ))⁻¹ - (greenDenom c d 0 (ξ : ℂ))⁻¹) := by rfl

@[simp]
theorem greenDiffDerivHat_apply (c d r₁ ξ : ℝ) :
    greenDiffDerivHat c d r₁ ξ = (Complex.I * (ξ : ℂ)) *
      ((greenDenom c d r₁ (ξ : ℂ))⁻¹ - (greenDenom c d 0 (ξ : ℂ))⁻¹) := by rfl

private noncomputable def greenDiffDerivHatC (c d r₁ : ℝ) (ζ : ℂ) : ℂ :=
  (Complex.I * ζ) * ((greenDenom c d r₁ ζ)⁻¹ - (greenDenom c d 0 ζ)⁻¹)

/-- Derivative `(greenDiff)'(t)` via inverse Fourier integral. -/
noncomputable def greenDiffDeriv (c d r₁ t : ℝ) : ℝ :=
  ((2 * Real.pi : ℂ)⁻¹ *
    ∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
      greenDiffDerivHat c d r₁ ξ).re

theorem greenDiffDeriv_def (c d r₁ : ℝ) :
    greenDiffDeriv c d r₁ = fun t : ℝ ↦ ((2 * Real.pi : ℂ)⁻¹ *
      ∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
        greenDiffDerivHat c d r₁ ξ).re := by rfl

@[simp]
theorem greenDiffDeriv_apply (c d r₁ t : ℝ) :
    greenDiffDeriv c d r₁ t = ((2 * Real.pi : ℂ)⁻¹ *
      ∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
        greenDiffDerivHat c d r₁ ξ).re := by rfl

/-- Regularized remainder `(greenDiff)'(t) - c (G₀(t + r₁) - G₀(t))` removing both jumps. -/
noncomputable def greenRem (c d r₁ t : ℝ) : ℝ :=
  greenDiffDeriv c d r₁ t - c * (greenZeroKernel c d (t + r₁) - greenZeroKernel c d t)

theorem greenRem_def (c d r₁ : ℝ) :
    greenRem c d r₁ = fun t : ℝ ↦ greenDiffDeriv c d r₁ t -
      c * (greenZeroKernel c d (t + r₁) - greenZeroKernel c d t) := by rfl

@[simp]
theorem greenRem_apply (c d r₁ t : ℝ) :
    greenRem c d r₁ t = greenDiffDeriv c d r₁ t -
      c * (greenZeroKernel c d (t + r₁) - greenZeroKernel c d t) := by rfl

/-- Derivative `c (greenDiff)'(t + r₁) + d G(t + r₁, r₁) - d G₀(t)` of `greenRem`. -/
noncomputable def greenRemDeriv (c d r₁ t : ℝ) : ℝ :=
  c * greenDiffDeriv c d r₁ (t + r₁) + d * greenKernel c d r₁ (t + r₁) -
    d * greenZeroKernel c d t

theorem greenRemDeriv_def (c d r₁ : ℝ) :
    greenRemDeriv c d r₁ = fun t : ℝ ↦ c * greenDiffDeriv c d r₁ (t + r₁) +
      d * greenKernel c d r₁ (t + r₁) - d * greenZeroKernel c d t := by rfl

@[simp]
theorem greenRemDeriv_apply (c d r₁ t : ℝ) :
    greenRemDeriv c d r₁ t = c * greenDiffDeriv c d r₁ (t + r₁) +
      d * greenKernel c d r₁ (t + r₁) - d * greenZeroKernel c d t := by rfl

private lemma greenDiffDerivHatC_strip_bound {c d R₀ σ₀ C₁ C₀ : ℝ}
    (hR₀ : 0 ≤ R₀) (hσ₀ : 0 ≤ σ₀) (_hC₁ : 0 ≤ C₁) (_hC₀ : 0 ≤ C₀)
    (r₁ : ℝ) (hr₁ : |r₁| ≤ R₀)
    (hne₁ : ∀ ζ : ℂ, |ζ.im| ≤ σ₀ → greenDenom c d r₁ ζ ≠ 0)
    (hne₀ : ∀ ζ : ℂ, |ζ.im| ≤ σ₀ → greenDenom c d 0 ζ ≠ 0)
    (hbd₁ : ∀ ζ : ℂ, |ζ.im| ≤ σ₀ → ‖(greenDenom c d r₁ ζ)⁻¹‖ ≤ C₁ / (1 + ζ.re ^ 2))
    (hbd₀ : ∀ ζ : ℂ, |ζ.im| ≤ σ₀ → ‖(greenDenom c d 0 ζ)⁻¹‖ ≤ C₀ / (1 + ζ.re ^ 2)) :
    let C_hat : ℝ := (|c| + |d|) * (2 * (1 + (σ₀ + 1) ^ 2)) *
      (1 + Real.exp (R₀ * σ₀)) * C₁ * C₀ + 1
    0 < C_hat ∧ ∀ ζ : ℂ, |ζ.im| ≤ σ₀ →
      ‖greenDiffDerivHatC c d r₁ ζ‖ ≤ C_hat / (1 + ζ.re ^ 2) := by
  intro C_hat
  refine ⟨by positivity, fun ζ hζ ↦ ?_⟩
  have hsplit : greenDiffDerivHatC c d r₁ ζ =
      (Complex.I * ζ) * ((greenDenom c d 0 ζ - greenDenom c d r₁ ζ) *
        (greenDenom c d r₁ ζ)⁻¹ * (greenDenom c d 0 ζ)⁻¹) := by
    simp only [greenDiffDerivHatC]; rw [inv_sub_inv_eq (hne₁ ζ hζ) (hne₀ ζ hζ)]
  have hIz : ‖Complex.I * ζ‖ ≤ |ζ.re| + σ₀ := by
    rw [norm_mul, Complex.norm_I, one_mul]
    calc ‖ζ‖ = ‖(ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(ζ.re : ℂ)‖ + ‖(ζ.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |ζ.re| + |ζ.im| := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |ζ.re| + σ₀ := by linarith
  have hlin : ‖(c : ℂ) * Complex.I * ζ + (d : ℂ)‖ ≤ |c| * (|ζ.re| + σ₀) + |d| := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    have : ‖ζ‖ ≤ |ζ.re| + σ₀ := by rwa [norm_mul, Complex.norm_I, one_mul] at hIz
    nlinarith [abs_nonneg c]
  have hexp_re : (Complex.I * (r₁ : ℂ) * ζ).re = -(r₁ * ζ.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  have hexp_le : ‖1 - Complex.exp (Complex.I * (r₁ : ℂ) * ζ)‖ ≤ 1 + Real.exp (R₀ * σ₀) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Complex.norm_exp, hexp_re]
    exact add_le_add_right (Real.exp_le_exp.mpr ((neg_le_abs _).trans
      (by rw [abs_mul]; exact mul_le_mul hr₁ hζ (abs_nonneg _) hR₀))) 1
  have hpoly : (|ζ.re| + σ₀) * (|c| * (|ζ.re| + σ₀) + |d|) ≤
      (|c| + |d|) * (2 * (1 + (σ₀ + 1) ^ 2)) * (1 + ζ.re ^ 2) := by
    set s := σ₀ + 1
    have hB : |c| * (|ζ.re| + σ₀) + |d| ≤ (|c| + |d|) * (|ζ.re| + s) := by
      have h1 : 1 ≤ |ζ.re| + s := by linarith [abs_nonneg ζ.re, hσ₀]
      nlinarith [abs_nonneg c, abs_nonneg d]
    have hsq : (|ζ.re| + s) ^ 2 ≤ 2 * (1 + s ^ 2) * (1 + ζ.re ^ 2) := by
      have h1 : (|ζ.re| + s) ^ 2 ≤ 2 * ζ.re ^ 2 + 2 * s ^ 2 := by
        rw [← sq_abs ζ.re]; nlinarith [sq_nonneg (|ζ.re| - s)]
      nlinarith [sq_nonneg ζ.re, sq_nonneg s]
    calc (|ζ.re| + σ₀) * (|c| * (|ζ.re| + σ₀) + |d|)
        ≤ (|ζ.re| + s) * ((|c| + |d|) * (|ζ.re| + s)) :=
          mul_le_mul (by linarith) hB (by positivity) (by positivity)
      _ = (|c| + |d|) * (|ζ.re| + s) ^ 2 := by ring
      _ ≤ (|c| + |d|) * (2 * (1 + (σ₀ + 1) ^ 2)) * (1 + ζ.re ^ 2) := by
          have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ |c| + |d|); linarith
  have hpos : 0 < 1 + ζ.re ^ 2 := by positivity
  have hnorm_eq : ‖greenDiffDerivHatC c d r₁ ζ‖ =
      ‖Complex.I * ζ‖ * (‖(c : ℂ) * Complex.I * ζ + (d : ℂ)‖ *
        ‖1 - Complex.exp (Complex.I * (r₁ : ℂ) * ζ)‖ *
        ‖(greenDenom c d r₁ ζ)⁻¹‖ * ‖(greenDenom c d 0 ζ)⁻¹‖) := by
    rw [hsplit, greenDenom_zero_sub]; simp only [norm_mul]
  rw [hnorm_eq]
  calc ‖Complex.I * ζ‖ * (‖(c : ℂ) * Complex.I * ζ + (d : ℂ)‖ *
        ‖1 - Complex.exp (Complex.I * (r₁ : ℂ) * ζ)‖ *
        ‖(greenDenom c d r₁ ζ)⁻¹‖ * ‖(greenDenom c d 0 ζ)⁻¹‖)
      ≤ (|ζ.re| + σ₀) * ((|c| * (|ζ.re| + σ₀) + |d|) * (1 + Real.exp (R₀ * σ₀)) *
          (C₁ / (1 + ζ.re ^ 2)) * (C₀ / (1 + ζ.re ^ 2))) := by
        have h1 := hbd₁ ζ hζ; have h0 := hbd₀ ζ hζ
        have hnn1 : 0 ≤ |ζ.re| + σ₀ := by positivity
        have hnn2 : 0 ≤ |c| * (|ζ.re| + σ₀) + |d| := by positivity
        have hnn3 : 0 ≤ 1 + Real.exp (R₀ * σ₀) := by positivity
        gcongr
    _ = ((|ζ.re| + σ₀) * (|c| * (|ζ.re| + σ₀) + |d|)) * (1 + Real.exp (R₀ * σ₀)) *
          C₁ * C₀ / ((1 + ζ.re ^ 2) * (1 + ζ.re ^ 2)) := by field_simp [hpos.ne']
    _ ≤ ((|c| + |d|) * (2 * (1 + (σ₀ + 1) ^ 2)) * (1 + ζ.re ^ 2)) *
          (1 + Real.exp (R₀ * σ₀)) * C₁ * C₀ / ((1 + ζ.re ^ 2) * (1 + ζ.re ^ 2)) := by
        have hnn : 0 ≤ 1 + Real.exp (R₀ * σ₀) := by positivity
        gcongr
    _ = ((|c| + |d|) * (2 * (1 + (σ₀ + 1) ^ 2)) * (1 + Real.exp (R₀ * σ₀)) *
          C₁ * C₀) / (1 + ζ.re ^ 2) := by field_simp [hpos.ne']
    _ ≤ C_hat / (1 + ζ.re ^ 2) := by dsimp [C_hat]; gcongr; linarith

private lemma greenDiffDerivHat_real_bound {c d r₁ : ℝ} (hd : 0 < d)
    (hne : ∀ ξ : ℝ, greenDenom c d r₁ (ξ : ℂ) ≠ 0) :
    ∃ C_hat : ℝ, 0 < C_hat ∧ ∀ ξ : ℝ,
      ‖greenDiffDerivHat c d r₁ ξ‖ ≤ C_hat / (1 + ξ ^ 2) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := greenDenom_strip_lower_bound_single (c := c) (d := d) (r₁ := r₁)
    (y₁ := 0) (y₂ := 0) le_rfl fun ζ h1 h2 ↦ by
      have hζeq : ζ = (ζ.re : ℂ) := Complex.ext rfl (le_antisymm h2 h1)
      rw [hζeq]; exact hne ζ.re
  obtain ⟨hChat_pos, hChat⟩ := greenDiffDerivHatC_strip_bound (c := c) (d := d)
    (R₀ := |r₁|) (σ₀ := 0) (C₁ := C₁) (C₀ := max 1 d⁻¹) (abs_nonneg r₁) le_rfl hC₁_pos.le
    (by positivity) r₁ le_rfl
    (fun ζ hζ ↦ by
      have hζeq : ζ = (ζ.re : ℂ) := Complex.ext rfl (abs_nonpos_iff.mp hζ)
      rw [hζeq]; exact hne ζ.re)
    (fun ζ hζ ↦ by
      have hζeq : ζ = (ζ.re : ℂ) := Complex.ext rfl (abs_nonpos_iff.mp hζ)
      rw [hζeq]; exact greenDenom_zero_ne_zero c d hd ζ.re)
    (fun ζ hζ ↦ by
      have him : ζ.im = 0 := abs_nonpos_iff.mp hζ
      exact hC₁ ζ him.ge him.le)
    (fun ζ hζ ↦ by
      have hζeq : ζ = (ζ.re : ℂ) := Complex.ext rfl (abs_nonpos_iff.mp hζ)
      rw [hζeq]; simpa using norm_greenDenom_zero_inv_le c d hd ζ.re)
  exact ⟨_, hChat_pos, fun ξ ↦ hChat (ξ : ℂ) (by simp)⟩

private lemma continuous_greenDiffDerivHat {c d r₁ : ℝ} (hd : 0 < d)
    (hne : ∀ ξ : ℝ, greenDenom c d r₁ (ξ : ℂ) ≠ 0) :
    Continuous (greenDiffDerivHat c d r₁) := by
  have hden₁ : Continuous (fun ξ : ℝ ↦ greenDenom c d r₁ (ξ : ℂ)) :=
    (continuous_greenDenom c d r₁).comp Complex.continuous_ofReal
  have hden₀ : Continuous (fun ξ : ℝ ↦ greenDenom c d 0 (ξ : ℂ)) :=
    (continuous_greenDenom c d 0).comp Complex.continuous_ofReal
  rw [greenDiffDerivHat_def]
  exact (continuous_const.mul Complex.continuous_ofReal).mul
    ((hden₁.inv₀ hne).sub (hden₀.inv₀ (greenDenom_zero_ne_zero c d hd)))

private lemma integrable_fourier_greenDiffDerivHat {c d r₁ : ℝ} (hd : 0 < d)
    (hne : ∀ ξ : ℝ, greenDenom c d r₁ (ξ : ℂ) ≠ 0) (x : ℝ) :
    Integrable (fun ξ : ℝ ↦
      Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * greenDiffDerivHat c d r₁ ξ) volume := by
  obtain ⟨C_hat, _, hChat⟩ := greenDiffDerivHat_real_bound hd hne
  have hc : Continuous (fun ξ : ℝ ↦
      Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * greenDiffDerivHat c d r₁ ξ) :=
    (by fun_prop : Continuous fun ξ : ℝ ↦
      Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))).mul (continuous_greenDiffDerivHat hd hne)
  refine (integrable_inv_one_add_sq.const_mul C_hat).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_mul, norm_exp_I_mul_ofReal, one_mul]; simpa [div_eq_mul_inv] using hChat ξ

/-- Fourier integral representation of `greenDiff c d r₁ t`. -/
theorem greenDiff_eq_fourier {c d r₁ : ℝ} (hd : 0 < d)
    (hne : ∀ ξ : ℝ, greenDenom c d r₁ (ξ : ℂ) ≠ 0) (t : ℝ) :
    greenDiff c d r₁ t =
      ((2 * Real.pi : ℂ)⁻¹ *
        ∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
          ((greenDenom c d r₁ (ξ : ℂ))⁻¹ - (greenDenom c d 0 (ξ : ℂ))⁻¹)).re := by
  have hint₁ := integrable_greenIntegrand_of_ne_zero hne t
  have hint₀ := integrable_greenIntegrand_zero c d hd t
  have h2pi : ((2 * Real.pi : ℂ)⁻¹) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [greenDiff_apply, greenZeroKernel_eq_greenKernel_zero c d hd t, greenKernel_apply,
    greenKernel_apply, ← mul_sub, ← Complex.sub_re, ← integral_sub hint₁ hint₀, h2pi,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [greenIntegrand_apply, div_eq_mul_inv]; ring

/-- Differentiability of `greenDiff c d r₁`: `(greenDiff)' = greenDiffDeriv`. -/
theorem hasDerivAt_greenDiff {c d r₁ : ℝ} (hd : 0 < d)
    (hne : ∀ ξ : ℝ, greenDenom c d r₁ (ξ : ℂ) ≠ 0) (t : ℝ) :
    HasDerivAt (greenDiff c d r₁) (greenDiffDeriv c d r₁ t) t := by
  obtain ⟨C_hat, _, hChat⟩ := greenDiffDerivHat_real_bound hd hne
  set F : ℝ → ℝ → ℂ := fun x ξ ↦
    Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
      ((greenDenom c d r₁ (ξ : ℂ))⁻¹ - (greenDenom c d 0 (ξ : ℂ))⁻¹)
  set F' : ℝ → ℝ → ℂ := fun x ξ ↦
    Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * greenDiffDerivHat c d r₁ ξ
  have hden₁ : Continuous (fun ξ : ℝ ↦ greenDenom c d r₁ (ξ : ℂ)) :=
    (continuous_greenDenom c d r₁).comp Complex.continuous_ofReal
  have hden₀ : Continuous (fun ξ : ℝ ↦ greenDenom c d 0 (ξ : ℂ)) :=
    (continuous_greenDenom c d 0).comp Complex.continuous_ofReal
  have hdiff_inv : Continuous (fun ξ : ℝ ↦
      (greenDenom c d r₁ (ξ : ℂ))⁻¹ - (greenDenom c d 0 (ξ : ℂ))⁻¹) :=
    (hden₁.inv₀ hne).sub (hden₀.inv₀ (greenDenom_zero_ne_zero c d hd))
  have hF_meas : ∀ᶠ x in 𝓝 t, AEStronglyMeasurable (F x) volume :=
    Eventually.of_forall fun x ↦ ((by fun_prop : Continuous fun ξ : ℝ ↦
      Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))).mul hdiff_inv).aestronglyMeasurable
  have hF_int : Integrable (F t) volume := by
    have heq : F t = fun ξ : ℝ ↦ greenIntegrand c d r₁ t ξ - greenIntegrand c d 0 t ξ := by
      ext ξ; simp only [F, greenIntegrand_apply, div_eq_mul_inv]; ring
    rw [heq]
    exact (integrable_greenIntegrand_of_ne_zero hne t).sub
      (integrable_greenIntegrand_zero c d hd t)
  have hF'_meas : AEStronglyMeasurable (F' t) volume :=
    ((by fun_prop : Continuous fun ξ : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))).mul
      (continuous_greenDiffDerivHat hd hne)).aestronglyMeasurable
  have h_bound : ∀ᵐ ξ ∂volume, ∀ x ∈ (univ : Set ℝ), ‖F' x ξ‖ ≤ C_hat * (1 + ξ ^ 2)⁻¹ :=
    Eventually.of_forall fun ξ x _ ↦ by
      dsimp [F']; rw [norm_mul, norm_exp_I_mul_ofReal, one_mul]
      simpa [div_eq_mul_inv] using hChat ξ
  have h_diff : ∀ᵐ ξ ∂volume, ∀ x ∈ (univ : Set ℝ), HasDerivAt (F · ξ) (F' x ξ) x :=
    Eventually.of_forall fun ξ x _ ↦ by
      have hmul : HasDerivAt (fun y : ℝ ↦ Complex.I * (ξ : ℂ) * (y : ℂ))
          (Complex.I * (ξ : ℂ)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (ξ : ℂ)))
      exact (hmul.cexp.mul_const _).congr_deriv (by simp only [F', greenDiffDerivHat_apply]; ring)
  obtain ⟨_, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
    hF_meas hF_int hF'_meas h_bound (integrable_inv_one_add_sq.const_mul C_hat) h_diff
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hderiv_int.const_mul ((2 * Real.pi : ℂ)⁻¹))).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ greenDiff_eq_fourier hd hne x)

private noncomputable def greenRemHat (c d r₁ : ℝ) (ξ : ℝ) : ℂ :=
  greenDiffDerivHat c d r₁ ξ -
    (c : ℂ) * (Complex.exp (Complex.I * (r₁ : ℂ) * (ξ : ℂ)) - 1) *
      (greenDenom c d 0 (ξ : ℂ))⁻¹

private lemma greenRemHat_mul_I_eq {c d r₁ : ℝ} (hd : 0 < d)
    (hne : ∀ ξ : ℝ, greenDenom c d r₁ (ξ : ℂ) ≠ 0) (ξ : ℝ) :
    (Complex.I * (ξ : ℂ)) * greenRemHat c d r₁ ξ =
      (c : ℂ) * Complex.exp (Complex.I * (r₁ : ℂ) * (ξ : ℂ)) * greenDiffDerivHat c d r₁ ξ +
        (d : ℂ) * Complex.exp (Complex.I * (r₁ : ℂ) * (ξ : ℂ)) *
          (greenDenom c d r₁ (ξ : ℂ))⁻¹ -
        (d : ℂ) * (greenDenom c d 0 (ξ : ℂ))⁻¹ := by
  set E : ℂ := Complex.exp (Complex.I * (r₁ : ℂ) * (ξ : ℂ))
  set w : ℂ := Complex.I * (ξ : ℂ)
  set D₁ : ℂ := greenDenom c d r₁ (ξ : ℂ)
  set D₀ : ℂ := greenDenom c d 0 (ξ : ℂ)
  have hd1 : D₁ ≠ 0 := hne ξ
  have hd0 : D₀ ≠ 0 := greenDenom_zero_ne_zero c d hd ξ
  have hI2 : w ^ 2 = -((ξ : ℂ) ^ 2) := by
    calc w ^ 2 = Complex.I ^ 2 * (ξ : ℂ) ^ 2 := by dsimp [w]; ring
      _ = -((ξ : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
  have hD1 : (ξ : ℂ) ^ 2 = D₁ - ((c : ℂ) * w + (d : ℂ)) * E := by
    dsimp [D₁, w, E]; rw [greenDenom_apply]; ring
  have hD0 : (ξ : ℂ) ^ 2 = D₀ - ((c : ℂ) * w + (d : ℂ)) := by
    dsimp [D₀, w]; rw [greenDenom_apply]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]; ring
  have hw2_1 : w ^ 2 = ((c : ℂ) * w + (d : ℂ)) * E - D₁ := by linear_combination hI2 - hD1
  have hw2_0 : w ^ 2 = (c : ℂ) * w + (d : ℂ) - D₀ := by linear_combination hI2 - hD0
  change w * (w * (D₁⁻¹ - D₀⁻¹) - (c : ℂ) * (E - 1) * D₀⁻¹) =
    (c : ℂ) * E * (w * (D₁⁻¹ - D₀⁻¹)) + (d : ℂ) * E * D₁⁻¹ - (d : ℂ) * D₀⁻¹
  field_simp [hd1, hd0]
  linear_combination D₀ * hw2_1 - D₁ * hw2_0

/-- Differentiability of `greenRem c d r₁`: `(greenRem)' = greenRemDeriv`. -/
theorem hasDerivAt_greenRem {c d r₁ : ℝ} (hd : 0 < d)
    (hne : ∀ ξ : ℝ, greenDenom c d r₁ (ξ : ℂ) ≠ 0) (t : ℝ) :
    HasDerivAt (greenRem c d r₁) (greenRemDeriv c d r₁ t) t := by
  obtain ⟨C₁, _, hC₁⟩ := greenDenom_strip_lower_bound_single (c := c) (d := d) (r₁ := r₁)
    (y₁ := 0) (y₂ := 0) le_rfl fun ζ h1 h2 ↦ by
      have hζeq : ζ = (ζ.re : ℂ) := Complex.ext rfl (le_antisymm h2 h1)
      rw [hζeq]; exact hne ζ.re
  obtain ⟨C_hat, _, hChat⟩ := greenDiffDerivHat_real_bound hd hne
  set C₀ : ℝ := max 1 d⁻¹
  set C_rem' : ℝ := |c| * C_hat + d * C₁ + d * C₀
  set F : ℝ → ℝ → ℂ := fun x ξ ↦
    Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * greenRemHat c d r₁ ξ
  set F' : ℝ → ℝ → ℂ := fun x ξ ↦
    Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * ((Complex.I * (ξ : ℂ)) * greenRemHat c d r₁ ξ)
  have hden₀ : Continuous (fun ξ : ℝ ↦ greenDenom c d 0 (ξ : ℂ)) :=
    (continuous_greenDenom c d 0).comp Complex.continuous_ofReal
  have hremHat_cont : Continuous (greenRemHat c d r₁) :=
    (continuous_greenDiffDerivHat hd hne).sub (((continuous_const.mul ((by fun_prop :
      Continuous fun ξ : ℝ ↦ Complex.exp (Complex.I * (r₁ : ℂ) * (ξ : ℂ))).sub
      continuous_const))).mul (hden₀.inv₀ (greenDenom_zero_ne_zero c d hd)))
  have hF_meas : ∀ᶠ x in 𝓝 t, AEStronglyMeasurable (F x) volume :=
    Eventually.of_forall fun x ↦ ((by fun_prop : Continuous fun ξ : ℝ ↦
      Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))).mul hremHat_cont).aestronglyMeasurable
  have h_hat_int := integrable_fourier_greenDiffDerivHat hd hne
  have hF_split : ∀ x ξ : ℝ, F x ξ =
      Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * greenDiffDerivHat c d r₁ ξ -
        ((c : ℂ) * greenIntegrand c d 0 (x + r₁) ξ - (c : ℂ) * greenIntegrand c d 0 x ξ) := by
    intro x ξ; simp only [F, greenRemHat, greenIntegrand_apply, div_eq_mul_inv]
    rw [show Complex.I * (ξ : ℂ) * ((x + r₁ : ℝ) : ℂ) =
        Complex.I * (ξ : ℂ) * (x : ℂ) + Complex.I * (r₁ : ℂ) * (ξ : ℂ) by push_cast; ring,
      Complex.exp_add]
    ring
  have hF_int : Integrable (F t) volume := by
    have heq : F t = fun ξ : ℝ ↦
        Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * greenDiffDerivHat c d r₁ ξ -
          ((c : ℂ) * greenIntegrand c d 0 (t + r₁) ξ - (c : ℂ) * greenIntegrand c d 0 t ξ) :=
      funext (hF_split t)
    rw [heq]
    exact (h_hat_int t).sub (((integrable_greenIntegrand_zero c d hd (t + r₁)).const_mul _).sub
      ((integrable_greenIntegrand_zero c d hd t).const_mul _))
  have hF'_meas : AEStronglyMeasurable (F' t) volume :=
    ((by fun_prop : Continuous fun ξ : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))).mul
      ((continuous_const.mul Complex.continuous_ofReal).mul hremHat_cont)).aestronglyMeasurable
  have h_bound : ∀ᵐ ξ ∂volume, ∀ x ∈ (univ : Set ℝ), ‖F' x ξ‖ ≤ C_rem' * (1 + ξ ^ 2)⁻¹ :=
    Eventually.of_forall fun ξ x _ ↦ by
      dsimp [F']; rw [norm_mul, norm_exp_I_mul_ofReal, one_mul, greenRemHat_mul_I_eq hd hne ξ]
      have hexp_r : ‖Complex.exp (Complex.I * (r₁ : ℂ) * (ξ : ℂ))‖ = 1 := by
        rw [show Complex.I * (r₁ : ℂ) * (ξ : ℂ) = Complex.I * (ξ : ℂ) * (r₁ : ℂ) by ring]
        exact norm_exp_I_mul_ofReal ξ r₁
      have h1 : ‖(c : ℂ) * Complex.exp (Complex.I * (r₁ : ℂ) * (ξ : ℂ)) *
          greenDiffDerivHat c d r₁ ξ‖ ≤ |c| * C_hat * (1 + ξ ^ 2)⁻¹ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp_r, mul_one]
        simpa [div_eq_mul_inv, mul_assoc] using mul_le_mul_of_nonneg_left (hChat ξ) (abs_nonneg c)
      have h2 : ‖(d : ℂ) * Complex.exp (Complex.I * (r₁ : ℂ) * (ξ : ℂ)) *
          (greenDenom c d r₁ (ξ : ℂ))⁻¹‖ ≤ d * C₁ * (1 + ξ ^ 2)⁻¹ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, hexp_r,
          mul_one]
        simpa [div_eq_mul_inv, mul_assoc] using
          mul_le_mul_of_nonneg_left (hC₁ (ξ : ℂ) (by simp) (by simp)) hd.le
      have h3 : ‖(d : ℂ) * (greenDenom c d 0 (ξ : ℂ))⁻¹‖ ≤ d * C₀ * (1 + ξ ^ 2)⁻¹ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
        simpa [div_eq_mul_inv, mul_assoc] using
          mul_le_mul_of_nonneg_left (norm_greenDenom_zero_inv_le c d hd ξ) hd.le
      exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
        (by dsimp [C_rem']; linarith)
  have h_diff : ∀ᵐ ξ ∂volume, ∀ x ∈ (univ : Set ℝ), HasDerivAt (F · ξ) (F' x ξ) x :=
    Eventually.of_forall fun ξ x _ ↦ by
      have hmul : HasDerivAt (fun y : ℝ ↦ Complex.I * (ξ : ℂ) * (y : ℂ))
          (Complex.I * (ξ : ℂ)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (ξ : ℂ)))
      exact (hmul.cexp.mul_const (greenRemHat c d r₁ ξ)).congr_deriv (by simp [F']; ring)
  obtain ⟨_, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
    hF_meas hF_int hF'_meas h_bound (integrable_inv_one_add_sq.const_mul C_rem') h_diff
  have hderiv_re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hderiv_int.const_mul ((2 * Real.pi : ℂ)⁻¹))
  simp only [Function.comp_def, Complex.reCLM_apply] at hderiv_re
  have hker_int : ∀ s a x : ℝ, (2 * Real.pi : ℂ)⁻¹ *
      ((a : ℂ) * ∫ ξ : ℝ, greenIntegrand c d s x ξ) = ((a * greenKernel c d s x : ℝ) : ℂ) :=
    fun s a x ↦ by rw [mul_left_comm, ← greenKernel_ofReal_eq]; push_cast; rfl
  have hcongr_val : ∀ x : ℝ,
      greenRem c d r₁ x = ((2 * Real.pi : ℂ)⁻¹ * ∫ ξ : ℝ, F x ξ).re := fun x ↦ by
    have hi1 : Integrable (fun ξ : ℝ ↦ (c : ℂ) * greenIntegrand c d 0 (x + r₁) ξ) volume :=
      (integrable_greenIntegrand_zero c d hd (x + r₁)).const_mul _
    have hi2 : Integrable (fun ξ : ℝ ↦ (c : ℂ) * greenIntegrand c d 0 x ξ) volume :=
      (integrable_greenIntegrand_zero c d hd x).const_mul _
    have hi12 : Integrable (fun ξ : ℝ ↦ (c : ℂ) * greenIntegrand c d 0 (x + r₁) ξ -
        (c : ℂ) * greenIntegrand c d 0 x ξ) volume := hi1.sub hi2
    have hint_eq : ∫ ξ : ℝ, F x ξ =
        (∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * greenDiffDerivHat c d r₁ ξ) -
          ((c : ℂ) * (∫ ξ : ℝ, greenIntegrand c d 0 (x + r₁) ξ) -
            (c : ℂ) * (∫ ξ : ℝ, greenIntegrand c d 0 x ξ)) := by
      rw [integral_congr_ae (Eventually.of_forall (hF_split x)),
        integral_sub (h_hat_int x) hi12, integral_sub hi1 hi2,
        integral_const_mul, integral_const_mul]
    rw [hint_eq, mul_sub, mul_sub, hker_int 0 c (x + r₁), hker_int 0 c x,
      ← greenZeroKernel_eq_greenKernel_zero c d hd (x + r₁),
      ← greenZeroKernel_eq_greenKernel_zero c d hd x,
      Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re,
      ← greenDiffDeriv_apply, greenRem_apply]
    ring
  have hderiv_val : ((2 * Real.pi : ℂ)⁻¹ * ∫ ξ : ℝ, F' t ξ).re = greenRemDeriv c d r₁ t := by
    have ha : Integrable (fun ξ : ℝ ↦ (c : ℂ) * (Complex.exp (Complex.I * (ξ : ℂ) *
        ((t + r₁ : ℝ) : ℂ)) * greenDiffDerivHat c d r₁ ξ)) volume :=
      (h_hat_int (t + r₁)).const_mul _
    have hb : Integrable (fun ξ : ℝ ↦ (d : ℂ) * greenIntegrand c d r₁ (t + r₁) ξ) volume :=
      (integrable_greenIntegrand_of_ne_zero hne (t + r₁)).const_mul _
    have hc : Integrable (fun ξ : ℝ ↦ (d : ℂ) * greenIntegrand c d 0 t ξ) volume :=
      (integrable_greenIntegrand_zero c d hd t).const_mul _
    have hab : Integrable (fun ξ : ℝ ↦ (c : ℂ) * (Complex.exp (Complex.I * (ξ : ℂ) *
        ((t + r₁ : ℝ) : ℂ)) * greenDiffDerivHat c d r₁ ξ) +
        (d : ℂ) * greenIntegrand c d r₁ (t + r₁) ξ) volume := ha.add hb
    have h1 : ∀ ξ : ℝ, F' t ξ =
        ((c : ℂ) * (Complex.exp (Complex.I * (ξ : ℂ) * ((t + r₁ : ℝ) : ℂ)) *
          greenDiffDerivHat c d r₁ ξ) + (d : ℂ) * greenIntegrand c d r₁ (t + r₁) ξ) -
          (d : ℂ) * greenIntegrand c d 0 t ξ := fun ξ ↦ by
      dsimp [F']
      rw [greenRemHat_mul_I_eq hd hne ξ, greenIntegrand_apply, greenIntegrand_apply,
        div_eq_mul_inv, div_eq_mul_inv, show Complex.I * (ξ : ℂ) * ((t + r₁ : ℝ) : ℂ) =
          Complex.I * (ξ : ℂ) * (t : ℂ) + Complex.I * (r₁ : ℂ) * (ξ : ℂ) by push_cast; ring,
        Complex.exp_add]
      ring
    have hint_eq : ∫ ξ : ℝ, F' t ξ =
        (c : ℂ) * (∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * ((t + r₁ : ℝ) : ℂ)) *
          greenDiffDerivHat c d r₁ ξ) +
          (d : ℂ) * (∫ ξ : ℝ, greenIntegrand c d r₁ (t + r₁) ξ) -
          (d : ℂ) * (∫ ξ : ℝ, greenIntegrand c d 0 t ξ) := by
      rw [integral_congr_ae (Eventually.of_forall h1), integral_sub hab hc, integral_add ha hb,
        integral_const_mul, integral_const_mul, integral_const_mul]
    have h_a : ((2 * Real.pi : ℂ)⁻¹ * ((c : ℂ) * ∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) *
        ((t + r₁ : ℝ) : ℂ)) * greenDiffDerivHat c d r₁ ξ)).re =
        c * greenDiffDeriv c d r₁ (t + r₁) := by
      rw [mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        greenDiffDeriv_apply]
    rw [hint_eq, mul_sub, mul_add, Complex.sub_re, Complex.add_re, h_a,
      hker_int r₁ d (t + r₁), hker_int 0 d t, ← greenZeroKernel_eq_greenKernel_zero c d hd t,
      Complex.ofReal_re, Complex.ofReal_re, greenRemDeriv_apply]
  rw [hderiv_val] at hderiv_re
  exact hderiv_re.congr_of_eventuallyEq (Eventually.of_forall hcongr_val)

/-- Continuity of `greenDiff c d r₁` when `greenDenom c d r₁` has no real zeros. -/
theorem greenDiff_continuous_of_ne_zero {c d r₁ : ℝ} (hd : 0 < d)
    (hne : ∀ ξ : ℝ, greenDenom c d r₁ (ξ : ℂ) ≠ 0) : Continuous (greenDiff c d r₁) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_greenDiff hd hne t).continuousAt

/-- Continuity of `greenDiffDeriv c d r₁` when `greenDenom c d r₁` has no real zeros. -/
theorem greenDiffDeriv_continuous_of_ne_zero {c d r₁ : ℝ} (hd : 0 < d)
    (hne : ∀ ξ : ℝ, greenDenom c d r₁ (ξ : ℂ) ≠ 0) : Continuous (greenDiffDeriv c d r₁) := by
  obtain ⟨C_hat, _, hChat⟩ := greenDiffDerivHat_real_bound hd hne
  simpa [greenDiffDeriv_def] using
    continuous_fourier_re_of_bound (continuous_greenDiffDerivHat hd hne) hChat

/-- Continuity of `greenRem c d r₁` when `greenDenom c d r₁` has no real zeros. -/
theorem greenRem_continuous_of_ne_zero {c d r₁ : ℝ} (hd : 0 < d)
    (hne : ∀ ξ : ℝ, greenDenom c d r₁ (ξ : ℂ) ≠ 0) : Continuous (greenRem c d r₁) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_greenRem hd hne t).continuousAt

/-- Continuity of `greenRemDeriv c d r₁` when `greenDenom c d r₁` has no real zeros. -/
theorem greenRemDeriv_continuous_of_ne_zero {c d r₁ : ℝ} (hd : 0 < d)
    (hne : ∀ ξ : ℝ, greenDenom c d r₁ (ξ : ℂ) ≠ 0) : Continuous (greenRemDeriv c d r₁) := by
  rw [greenRemDeriv_def]
  have hshift : Continuous (fun t : ℝ ↦ t + r₁) := by fun_prop
  exact ((continuous_const.mul ((greenDiffDeriv_continuous_of_ne_zero hd hne).comp hshift)).add
    (continuous_const.mul ((greenKernel_continuous_of_ne_zero hne).comp hshift))).sub
    (continuous_const.mul (greenZeroKernel_continuous c d))

/-- Continuity of `greenDiff c d r₁` for `d > 0` and small `r₁ ≥ 0`. -/
theorem greenDiff_continuous (c d : ℝ) (hd : 0 < d) :
    ∃ R₀ > 0, ∀ r₁ ∈ Ico 0 R₀, Continuous (greenDiff c d r₁) := by
  obtain ⟨R₀, hR₀, hne⟩ := greenDenom_real_ne_zero c d hd
  exact ⟨R₀, hR₀, fun r₁ hr₁ ↦ greenDiff_continuous_of_ne_zero hd (hne r₁ hr₁)⟩

/-- Continuity of `greenDiffDeriv c d r₁` for `d > 0` and small `r₁ ≥ 0`. -/
theorem greenDiffDeriv_continuous (c d : ℝ) (hd : 0 < d) :
    ∃ R₀ > 0, ∀ r₁ ∈ Ico 0 R₀, Continuous (greenDiffDeriv c d r₁) := by
  obtain ⟨R₀, hR₀, hne⟩ := greenDenom_real_ne_zero c d hd
  exact ⟨R₀, hR₀, fun r₁ hr₁ ↦ greenDiffDeriv_continuous_of_ne_zero hd (hne r₁ hr₁)⟩

/-- Continuity of `greenRem c d r₁` for `d > 0` and small `r₁ ≥ 0`. -/
theorem greenRem_continuous (c d : ℝ) (hd : 0 < d) :
    ∃ R₀ > 0, ∀ r₁ ∈ Ico 0 R₀, Continuous (greenRem c d r₁) := by
  obtain ⟨R₀, hR₀, hne⟩ := greenDenom_real_ne_zero c d hd
  exact ⟨R₀, hR₀, fun r₁ hr₁ ↦ greenRem_continuous_of_ne_zero hd (hne r₁ hr₁)⟩

/-- Continuity of `greenRemDeriv c d r₁` for `d > 0` and small `r₁ ≥ 0`. -/
theorem greenRemDeriv_continuous (c d : ℝ) (hd : 0 < d) :
    ∃ R₀ > 0, ∀ r₁ ∈ Ico 0 R₀, Continuous (greenRemDeriv c d r₁) := by
  obtain ⟨R₀, hR₀, hne⟩ := greenDenom_real_ne_zero c d hd
  exact ⟨R₀, hR₀, fun r₁ hr₁ ↦ greenRemDeriv_continuous_of_ne_zero hd (hne r₁ hr₁)⟩

private lemma exp_neg_min_le {a b t : ℝ} (ha : a ≤ b) :
    Real.exp (-b * |t|) ≤ Real.exp (-a * |t|) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) (abs_nonneg t))

private lemma exp_neg_mul_abs_shift_le {σ R₀ r₁ t : ℝ} (hσ : 0 ≤ σ) (hr₁ : |r₁| ≤ R₀) :
    Real.exp (-σ * |t + r₁|) ≤ Real.exp (σ * R₀) * Real.exp (-σ * |t|) := by
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have htri : |t| ≤ |t + r₁| + |r₁| := by simpa [abs_neg] using abs_add_le (t + r₁) (-r₁)
  nlinarith

/-- Uniform exponential decay of `greenDiff c d r₁ t` for `0 < c`, `0 < d`, and small `r₁ ≥ 0`. -/
theorem greenDiff_exp_decay (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ R₀ > 0, ∃ σ₁ > 0, ∃ K > 0, ∀ r₁ ∈ Ico 0 R₀, ∀ t : ℝ,
      |greenDiff c d r₁ t| ≤ K * Real.exp (-σ₁ * |t|) := by
  obtain ⟨R₀, hR₀, σ₁, hσ₁, K₁, hK₁, hdecay₁⟩ := greenKernel_exp_decay c d hc hd
  obtain ⟨σ₀, hσ₀, hdecay₀⟩ := greenZeroKernel_exp_bound c d hd
  set K₀ := (g0Lambda2 c d - g0Lambda1 c d)⁻¹
  have hK₀ : 0 < K₀ := inv_pos.mpr (g0Lambda2_sub_g0Lambda1_pos c d hd)
  refine ⟨R₀, hR₀, min σ₁ σ₀, lt_min hσ₁ hσ₀, K₁ + K₀, add_pos hK₁ hK₀, fun r₁ hr₁ t ↦ ?_⟩
  have he1 := exp_neg_min_le (t := t) (min_le_left σ₁ σ₀)
  have he0 := exp_neg_min_le (t := t) (min_le_right σ₁ σ₀)
  rw [greenDiff_apply]
  calc |greenKernel c d r₁ t - greenZeroKernel c d t|
      ≤ |greenKernel c d r₁ t| + |greenZeroKernel c d t| := abs_sub _ _
    _ = |greenKernel c d r₁ t| + greenZeroKernel c d t := by
        rw [abs_of_nonneg (greenZeroKernel_nonneg c d t)]
    _ ≤ K₁ * Real.exp (-σ₁ * |t|) + K₀ * Real.exp (-σ₀ * |t|) :=
        add_le_add (hdecay₁ r₁ hr₁ t) (hdecay₀ t)
    _ ≤ (K₁ + K₀) * Real.exp (-(min σ₁ σ₀) * |t|) := by
        nlinarith [mul_le_mul_of_nonneg_left he1 hK₁.le, mul_le_mul_of_nonneg_left he0 hK₀.le]

/-- Uniform exponential decay of `greenDiffDeriv c d r₁ t` via horizontal contour shifting on
`|Im ζ| ≤ σ₀`. -/
theorem greenDiffDeriv_exp_decay (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ R₀ > 0, ∃ σ₁ > 0, ∃ K > 0, ∀ r₁ ∈ Ico 0 R₀, ∀ t : ℝ,
      |greenDiffDeriv c d r₁ t| ≤ K * Real.exp (-σ₁ * |t|) := by
  obtain ⟨hσ₀, R_ce, hR_ce, hne⟩ := greenDenom_band_nonvanishing c d hc hd
  set σ₀ := min (|quadRootMinus c d| / 2) (quadRootPlus c d / 2)
  set R₀ := R_ce / 2
  have hR₀ : 0 < R₀ := half_pos hR_ce
  have hIcc_ce : ∀ r₁ ∈ Icc 0 R₀, r₁ ∈ Ico 0 R_ce :=
    fun r₁ hr₁ ↦ ⟨hr₁.1, lt_of_le_of_lt hr₁.2 (half_lt_self hR_ce)⟩
  obtain ⟨C_band, hC_pos, hC⟩ := greenDenom_band_lower_bound hR₀.le (y₁ := -σ₀) (y₂ := σ₀)
    (by linarith) fun r₁ hr₁ ζ h1 h2 ↦ hne r₁ (hIcc_ce r₁ hr₁) ζ (abs_le.mpr ⟨h1, h2⟩)
  have h0_mem : (0 : ℝ) ∈ Icc 0 R₀ := ⟨le_rfl, hR₀.le⟩
  set C_hat := (|c| + |d|) * (2 * (1 + (σ₀ + 1) ^ 2)) *
    (1 + Real.exp (R₀ * σ₀)) * C_band * C_band + 1
  have hChat_pos : 0 < C_hat := by positivity
  refine ⟨R₀, hR₀, σ₀, hσ₀, C_hat / 2, half_pos hChat_pos, fun r₁ hr₁ t ↦ ?_⟩
  have hr₁_Icc : r₁ ∈ Icc 0 R₀ := Ico_subset_Icc_self hr₁
  have hr₁_abs : |r₁| ≤ R₀ := abs_le.mpr ⟨by linarith [hr₁.1], hr₁.2.le⟩
  obtain ⟨_, hChat⟩ := greenDiffDerivHatC_strip_bound (c := c) (d := d)
    (R₀ := R₀) (σ₀ := σ₀) (C₁ := C_band) (C₀ := C_band)
    hR₀.le hσ₀.le hC_pos.le hC_pos.le r₁ hr₁_abs
    (fun ζ hζ ↦ hne r₁ (hIcc_ce r₁ hr₁_Icc) ζ hζ)
    (fun ζ hζ ↦ hne 0 (hIcc_ce 0 h0_mem) ζ hζ)
    (fun ζ hζ ↦ hC r₁ hr₁_Icc ζ (abs_le.mp hζ).1 (abs_le.mp hζ).2)
    (fun ζ hζ ↦ hC 0 h0_mem ζ (abs_le.mp hζ).1 (abs_le.mp hζ).2)
  have hdiff_C : ∀ ζ : ℂ, |ζ.im| ≤ σ₀ → DifferentiableAt ℂ (greenDiffDerivHatC c d r₁) ζ :=
    fun ζ hζ ↦ (differentiableAt_id.const_mul Complex.I).mul
      (((differentiable_greenDenom c d r₁ ζ).inv (hne r₁ (hIcc_ce r₁ hr₁_Icc) ζ hζ)).sub
        ((differentiable_greenDenom c d 0 ζ).inv (hne 0 (hIcc_ce 0 h0_mem) ζ hζ)))
  exact fourier_strip_exp_decay (G := greenDiffDerivHatC c d r₁) hσ₀ hdiff_C hChat t

/-- Uniform exponential decay of `greenRem c d r₁ t` for `0 < c`, `0 < d`, and small `r₁ ≥ 0`. -/
theorem greenRem_exp_decay (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ R₀ > 0, ∃ σ₁ > 0, ∃ K > 0, ∀ r₁ ∈ Ico 0 R₀, ∀ t : ℝ,
      |greenRem c d r₁ t| ≤ K * Real.exp (-σ₁ * |t|) := by
  obtain ⟨R₀, hR₀, σ₁, hσ₁, K₁, hK₁, hdecay₁⟩ := greenDiffDeriv_exp_decay c d hc hd
  obtain ⟨σ₀, hσ₀, hdecay₀⟩ := greenZeroKernel_exp_bound c d hd
  set K₀ := (g0Lambda2 c d - g0Lambda1 c d)⁻¹
  have hK₀ : 0 < K₀ := inv_pos.mpr (g0Lambda2_sub_g0Lambda1_pos c d hd)
  set σ := min σ₁ σ₀
  have hσ : 0 < σ := lt_min hσ₁ hσ₀
  set K := K₁ + |c| * K₀ * (Real.exp (σ * R₀) + 1)
  refine ⟨R₀, hR₀, σ, hσ, K, by positivity, fun r₁ hr₁ t ↦ ?_⟩
  have hr₁_abs : |r₁| ≤ R₀ := abs_le.mpr ⟨by linarith [hr₁.1], hr₁.2.le⟩
  have h0_s : greenZeroKernel c d (t + r₁) ≤ K₀ * Real.exp (σ * R₀) * Real.exp (-σ * |t|) :=
    (hdecay₀ (t + r₁)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
        ((exp_neg_min_le (min_le_right σ₁ σ₀)).trans (exp_neg_mul_abs_shift_le hσ.le hr₁_abs))
        hK₀.le)
  have h0_t : greenZeroKernel c d t ≤ K₀ * Real.exp (-σ * |t|) :=
    (hdecay₀ t).trans (mul_le_mul_of_nonneg_left (exp_neg_min_le (min_le_right σ₁ σ₀)) hK₀.le)
  have h1_t : |greenDiffDeriv c d r₁ t| ≤ K₁ * Real.exp (-σ * |t|) := (hdecay₁ r₁ hr₁ t).trans
    (mul_le_mul_of_nonneg_left (exp_neg_min_le (min_le_left σ₁ σ₀)) hK₁.le)
  have hsub_0 : |greenZeroKernel c d (t + r₁) - greenZeroKernel c d t| ≤
      greenZeroKernel c d (t + r₁) + greenZeroKernel c d t :=
    (abs_sub _ _).trans (by
      rw [abs_of_nonneg (greenZeroKernel_nonneg c d (t + r₁)),
        abs_of_nonneg (greenZeroKernel_nonneg c d t)])
  rw [greenRem_apply]
  calc |greenDiffDeriv c d r₁ t - c * (greenZeroKernel c d (t + r₁) - greenZeroKernel c d t)|
      ≤ |greenDiffDeriv c d r₁ t| +
          |c * (greenZeroKernel c d (t + r₁) - greenZeroKernel c d t)| := abs_sub _ _
    _ ≤ K₁ * Real.exp (-σ * |t|) +
          |c| * (K₀ * Real.exp (σ * R₀) * Real.exp (-σ * |t|) + K₀ * Real.exp (-σ * |t|)) := by
        rw [abs_mul]; exact add_le_add h1_t
          (mul_le_mul_of_nonneg_left (hsub_0.trans (add_le_add h0_s h0_t)) (abs_nonneg c))
    _ = K * Real.exp (-σ * |t|) := by dsimp [K]; ring

/-- Uniform exponential decay of `greenRemDeriv c d r₁ t` for `0 < c`, `0 < d`, and small
`r₁ ≥ 0`. -/
theorem greenRemDeriv_exp_decay (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ R₀ > 0, ∃ σ₁ > 0, ∃ K > 0, ∀ r₁ ∈ Ico 0 R₀, ∀ t : ℝ,
      |greenRemDeriv c d r₁ t| ≤ K * Real.exp (-σ₁ * |t|) := by
  obtain ⟨R₁, hR₁, σ₁, hσ₁, K₁, hK₁, hdecay₁⟩ := greenDiffDeriv_exp_decay c d hc hd
  obtain ⟨R₂, hR₂, σ₂, hσ₂, K₂, hK₂, hdecay₂⟩ := greenKernel_exp_decay c d hc hd
  obtain ⟨σ₀, hσ₀, hdecay₀⟩ := greenZeroKernel_exp_bound c d hd
  set K₀ := (g0Lambda2 c d - g0Lambda1 c d)⁻¹
  have hK₀ : 0 < K₀ := inv_pos.mpr (g0Lambda2_sub_g0Lambda1_pos c d hd)
  set R₀ := min R₁ R₂
  have hR₀ : 0 < R₀ := lt_min hR₁ hR₂
  set σ := min σ₁ (min σ₂ σ₀)
  have hσ : 0 < σ := lt_min hσ₁ (lt_min hσ₂ hσ₀)
  set K := (|c| * K₁ + d * K₂) * Real.exp (σ * R₀) + d * K₀
  refine ⟨R₀, hR₀, σ, hσ, K, by positivity, fun r₁ hr₁ t ↦ ?_⟩
  have hr₁_1 : r₁ ∈ Ico 0 R₁ := ⟨hr₁.1, lt_of_lt_of_le hr₁.2 (min_le_left _ _)⟩
  have hr₁_2 : r₁ ∈ Ico 0 R₂ := ⟨hr₁.1, lt_of_lt_of_le hr₁.2 (min_le_right _ _)⟩
  have hr₁_abs : |r₁| ≤ R₀ := abs_le.mpr ⟨by linarith [hr₁.1], hr₁.2.le⟩
  have h1 : |greenDiffDeriv c d r₁ (t + r₁)| ≤ K₁ * Real.exp (σ * R₀) * Real.exp (-σ * |t|) :=
    (hdecay₁ r₁ hr₁_1 (t + r₁)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
        ((exp_neg_min_le (min_le_left σ₁ _)).trans (exp_neg_mul_abs_shift_le hσ.le hr₁_abs))
        hK₁.le)
  have h2 : |greenKernel c d r₁ (t + r₁)| ≤ K₂ * Real.exp (σ * R₀) * Real.exp (-σ * |t|) :=
    (hdecay₂ r₁ hr₁_2 (t + r₁)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
        ((exp_neg_min_le ((min_le_right _ _).trans (min_le_left _ _))).trans
          (exp_neg_mul_abs_shift_le hσ.le hr₁_abs)) hK₂.le)
  have h0 : |greenZeroKernel c d t| ≤ K₀ * Real.exp (-σ * |t|) := by
    rw [abs_of_nonneg (greenZeroKernel_nonneg c d t)]
    exact (hdecay₀ t).trans (mul_le_mul_of_nonneg_left
      (exp_neg_min_le ((min_le_right _ _).trans (min_le_right _ _))) hK₀.le)
  rw [greenRemDeriv_apply]
  calc |c * greenDiffDeriv c d r₁ (t + r₁) + d * greenKernel c d r₁ (t + r₁) -
        d * greenZeroKernel c d t|
      ≤ |c * greenDiffDeriv c d r₁ (t + r₁)| + |d * greenKernel c d r₁ (t + r₁)| +
          |d * greenZeroKernel c d t| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ |c| * (K₁ * Real.exp (σ * R₀) * Real.exp (-σ * |t|)) +
          d * (K₂ * Real.exp (σ * R₀) * Real.exp (-σ * |t|)) +
          d * (K₀ * Real.exp (-σ * |t|)) := by
        simp only [abs_mul, abs_of_pos hd]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg c))
          (mul_le_mul_of_nonneg_left h2 hd.le)) (mul_le_mul_of_nonneg_left h0 hd.le)
    _ = K * Real.exp (-σ * |t|) := by dsimp [K]; ring

/-- Integrability of `greenDiff c d r₁` for `c > 0`, `d > 0`, and small `r₁ ≥ 0`. -/
theorem greenDiff_integrable (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ R₀ > 0, ∀ r₁ ∈ Ico 0 R₀, Integrable (greenDiff c d r₁) volume :=
  exists_integrable_of_cont_decay (greenDiff_continuous c d hd) (greenDiff_exp_decay c d hc hd)

/-- Integrability of `greenDiffDeriv c d r₁` for `c > 0`, `d > 0`, and small `r₁ ≥ 0`. -/
theorem greenDiffDeriv_integrable (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ R₀ > 0, ∀ r₁ ∈ Ico 0 R₀, Integrable (greenDiffDeriv c d r₁) volume :=
  exists_integrable_of_cont_decay (greenDiffDeriv_continuous c d hd)
    (greenDiffDeriv_exp_decay c d hc hd)

/-- Integrability of `greenRem c d r₁` for `c > 0`, `d > 0`, and small `r₁ ≥ 0`. -/
theorem greenRem_integrable (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ R₀ > 0, ∀ r₁ ∈ Ico 0 R₀, Integrable (greenRem c d r₁) volume :=
  exists_integrable_of_cont_decay (greenRem_continuous c d hd) (greenRem_exp_decay c d hc hd)

/-- Integrability of `greenRemDeriv c d r₁` for `c > 0`, `d > 0`, and small `r₁ ≥ 0`. -/
theorem greenRemDeriv_integrable (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ R₀ > 0, ∀ r₁ ∈ Ico 0 R₀, Integrable (greenRemDeriv c d r₁) volume :=
  exists_integrable_of_cont_decay (greenRemDeriv_continuous c d hd)
    (greenRemDeriv_exp_decay c d hc hd)

end

end Papers.arxiv_2304_04847
