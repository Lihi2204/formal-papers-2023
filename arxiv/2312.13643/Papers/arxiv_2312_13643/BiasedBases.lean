module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lachlan C. Astfalck, Adam M. Sykulski,
   Edward J. Cripps, "Debiasing Welch's Method for Spectral Density Estimation",
   arXiv:2312.13643 (v1), https://arxiv.org/abs/2312.13643. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13643.DebiasedWhittle
public import PaperLib.NumericalAnalysis.Approximation.DeSinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Biased Bases, Rectangular Partitions, Midpoint Riemann Convergence, and Sinc Kernel

Biased spectral bases, spectral-window integral and convolution identities, rectangular bases,
frequency partitions, uniform and $L^1$ midpoint Riemann convergence, and the normalized sinc
kernel (`Approximation.normSinc` from `PaperLib.NumericalAnalysis.Approximation.DeSinc`) from
Sections 3.1, 3.2, and 6 of `arXiv:2312.13643v1`, proved under standard Lean axioms. See
`README.md#formalization-notes` for Equation (14).
-/

public section

open Filter Finset MeasureTheory

namespace Papers.arxiv_2312_13643

/-! ### Section 3.1: Constructing biased bases and Equation (11) -/

section BiasedBases
/-- Basis expansion $f(\omega; \vartheta) = \sum_{k=1}^K a_k B_k(\omega)$. -/
def basisSpectralExpansion {K : ℕ} (B : Fin K → ℝ → ℝ) (a : Fin K → ℝ) (ω : ℝ) : ℝ :=
  ∑ k : Fin K, a k * B k ω
/-- Function-level definitional equality for `basisSpectralExpansion`. -/
lemma basisSpectralExpansion_def {K : ℕ} (B : Fin K → ℝ → ℝ) (a : Fin K → ℝ) :
    basisSpectralExpansion B a = fun ω : ℝ ↦ ∑ k : Fin K, a k * B k ω := by rfl
/-- Pointwise evaluation of `basisSpectralExpansion` at frequency $\omega$. -/
@[simp, grind =] lemma basisSpectralExpansion_apply {K : ℕ} (B : Fin K → ℝ → ℝ)
    (a : Fin K → ℝ) (ω : ℝ) : basisSpectralExpansion B a ω = ∑ k : Fin K, a k * B k ω := by rfl
/-- Additivity of `basisSpectralExpansion` in the parameter vector $a$. -/
theorem basisSpectralExpansion_add {K : ℕ} (B : Fin K → ℝ → ℝ) (a₁ a₂ : Fin K → ℝ) (ω : ℝ) :
    basisSpectralExpansion B (a₁ + a₂) ω =
      basisSpectralExpansion B a₁ ω + basisSpectralExpansion B a₂ ω := by
  simp only [basisSpectralExpansion_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
/-- Scalar multiplication linearity of `basisSpectralExpansion` in the parameter vector $a$. -/
theorem basisSpectralExpansion_smul {K : ℕ} (B : Fin K → ℝ → ℝ) (c : ℝ) (a : Fin K → ℝ)
    (ω : ℝ) : basisSpectralExpansion B (c • a) ω = c * basisSpectralExpansion B a ω := by
  simp only [basisSpectralExpansion_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum]
/-- Evenness of `basisSpectralExpansion` when every basis function $B_k$ is even. -/
@[grind =] theorem basisSpectralExpansion_neg {K : ℕ} {B : Fin K → ℝ → ℝ}
    (hB : ∀ k : Fin K, ∀ ω : ℝ, B k (-ω) = B k ω) (a : Fin K → ℝ) (ω : ℝ) :
    basisSpectralExpansion B a (-ω) = basisSpectralExpansion B a ω := by
  simp only [basisSpectralExpansion_apply]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hB k ω]
/-- Nonnegativity of `basisSpectralExpansion` for nonnegative coefficients and basis functions. -/
theorem basisSpectralExpansion_nonneg {K : ℕ} {B : Fin K → ℝ → ℝ} {a : Fin K → ℝ} {ω : ℝ}
    (ha : ∀ k : Fin K, 0 ≤ a k) (hB : ∀ k : Fin K, 0 ≤ B k ω) :
    0 ≤ basisSpectralExpansion B a ω := Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha k) (hB k)
/-- Basis autocorrelation $\rho(\tau) = \frac{1}{2\pi} \int_{-\pi/\Delta}^{\pi/\Delta}
B(\omega) \cos(\omega \tau \Delta) \, \mathrm{d}\omega$. -/
noncomputable def basisAutocorr (Δ : ℝ) (B : ℝ → ℝ) (τ : ℤ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi / Δ)..(Real.pi / Δ), B ω * Real.cos (ω * (τ : ℝ) * Δ)
/-- Function-level definitional equality for `basisAutocorr`. -/
lemma basisAutocorr_def (Δ : ℝ) (B : ℝ → ℝ) : basisAutocorr Δ B = fun τ : ℤ ↦ (2 * Real.pi)⁻¹ *
    ∫ ω in (-Real.pi / Δ)..(Real.pi / Δ), B ω * Real.cos (ω * (τ : ℝ) * Δ) := by rfl
/-- Pointwise evaluation of `basisAutocorr` at lag $\tau$. -/
@[simp, grind =] lemma basisAutocorr_apply (Δ : ℝ) (B : ℝ → ℝ) (τ : ℤ) : basisAutocorr Δ B τ =
    (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi / Δ)..(Real.pi / Δ), B ω * Real.cos (ω * (τ : ℝ) * Δ) :=
  by rfl
/-- Evenness of `basisAutocorr`: $\rho(-\tau) = \rho(\tau)$. -/
@[grind =] theorem basisAutocorr_neg (Δ : ℝ) (B : ℝ → ℝ) (τ : ℤ) :
    basisAutocorr Δ B (-τ) = basisAutocorr Δ B τ := by
  simp only [basisAutocorr_apply, Int.cast_neg]; congr 1
  exact intervalIntegral.integral_congr fun ω _ ↦ by
    rw [show ω * -(τ : ℝ) * Δ = -(ω * (τ : ℝ) * Δ) by ring, Real.cos_neg]
/-- Evaluation of `basisAutocorr` at lag $\tau = 0$. -/
@[grind =] theorem basisAutocorr_zero (Δ : ℝ) (B : ℝ → ℝ) :
    basisAutocorr Δ B 0 = (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi / Δ)..(Real.pi / Δ), B ω := by
  simp [basisAutocorr_apply]
private lemma intervalIntegral_even_mul_sin (Δ : ℝ) {B : ℝ → ℝ}
    (hB_even : ∀ ω : ℝ, B (-ω) = B ω) (τ : ℤ) :
    (∫ ω in (-Real.pi / Δ)..(Real.pi / Δ), B ω * Real.sin (ω * (τ : ℝ) * Δ)) = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi / Δ) (b := Real.pi / Δ)
    (fun ω : ℝ ↦ B ω * Real.sin (ω * (τ : ℝ) * Δ))
  rw [neg_div, neg_neg, ← neg_div] at hcomp
  simp only [hB_even, neg_mul, Real.sin_neg, mul_neg, intervalIntegral.integral_neg] at hcomp
  linarith
/-- **Complex exponential Fourier representation of `basisAutocorr`** for even integrable $B$. -/
theorem ofReal_basisAutocorr_eq_integral_exp (Δ : ℝ) {B : ℝ → ℝ} (hB_even : ∀ ω : ℝ, B (-ω) = B ω)
    (hB_int : IntervalIntegrable B volume (-Real.pi / Δ) (Real.pi / Δ)) (τ : ℤ) :
    (basisAutocorr Δ B τ : ℂ) = (2 * Real.pi : ℂ)⁻¹ *
      ∫ ω in (-Real.pi / Δ)..(Real.pi / Δ),
        (B ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ) * (Δ : ℂ)) := by
  have hcs (g : ℝ → ℝ) (hg : Continuous g) : IntervalIntegrable
      (fun ω : ℝ ↦ ((B ω * g ω : ℝ) : ℂ)) volume (-Real.pi / Δ) (Real.pi / Δ) :=
    have hi := hB_int.mul_continuousOn hg.continuousOn
    ⟨Complex.ofRealCLM.integrable_comp hi.1, Complex.ofRealCLM.integrable_comp hi.2⟩
  rw [show (fun ω : ℝ ↦ (B ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ) * (Δ : ℂ))) =
      fun ω : ℝ ↦ ((B ω * Real.cos (ω * (τ : ℝ) * Δ) : ℝ) : ℂ) +
        Complex.I * ((B ω * Real.sin (ω * (τ : ℝ) * Δ) : ℝ) : ℂ) from funext fun ω ↦ by
      rw [show Complex.I * (ω : ℂ) * (τ : ℂ) * (Δ : ℂ) =
        ((ω * (τ : ℝ) * Δ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
      push_cast; ring, intervalIntegral.integral_add (hcs _ (by fun_prop))
      ((hcs _ (by fun_prop)).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    intervalIntegral_even_mul_sin Δ hB_even τ]; simp [basisAutocorr_apply]
/-- **Linearity of `basisAutocorr` over `basisSpectralExpansion`.** -/
theorem basisAutocorr_basisSpectralExpansion {K : ℕ} (Δ : ℝ) {B : Fin K → ℝ → ℝ}
    (hB_int : ∀ k : Fin K, IntervalIntegrable (B k) volume (-Real.pi / Δ) (Real.pi / Δ))
    (a : Fin K → ℝ) (τ : ℤ) :
    basisAutocorr Δ (basisSpectralExpansion B a) τ =
      ∑ k : Fin K, a k * basisAutocorr Δ (B k) τ := by
  simp only [basisAutocorr_apply, basisSpectralExpansion_apply]
  have hsum (ω : ℝ) : (∑ k : Fin K, a k * B k ω) * Real.cos (ω * (τ : ℝ) * Δ) =
      ∑ k : Fin K, a k * (B k ω * Real.cos (ω * (τ : ℝ) * Δ)) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hsum]; rw [intervalIntegral.integral_finsetSum fun k _ ↦ ((hB_int k).mul_continuousOn
    (Continuous.continuousOn (by fun_prop))).const_mul (a k), Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const_mul]; ring
/-- Biased basis function $\check{B}_k(\omega; h)$ computed via the fast Fourier lag sum. -/
noncomputable def biasedBasisFFT (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (B : ℝ → ℝ) (ω : ℝ) : ℝ :=
  expectedTaperedPeriodogramFFT Δ n h (basisAutocorr Δ B) ω
/-- Function-level definitional equality for `biasedBasisFFT`. -/
lemma biasedBasisFFT_def (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (B : ℝ → ℝ) : biasedBasisFFT Δ n h B =
    fun ω : ℝ ↦ expectedTaperedPeriodogramFFT Δ n h (basisAutocorr Δ B) ω := by rfl
/-- Pointwise evaluation of `biasedBasisFFT` at frequency $\omega$. -/
@[simp, grind =] lemma biasedBasisFFT_apply (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (B : ℝ → ℝ) (ω : ℝ) :
    biasedBasisFFT Δ n h B ω = expectedTaperedPeriodogramFFT Δ n h (basisAutocorr Δ B) ω := by rfl
/-- Evenness of the biased basis function: $\check{B}(-\omega; h) = \check{B}(\omega; h)$. -/
@[grind =] theorem biasedBasisFFT_neg (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (B : ℝ → ℝ) (ω : ℝ) :
    biasedBasisFFT Δ n h B (-ω) = biasedBasisFFT Δ n h B ω := by
  simp only [biasedBasisFFT_apply, expectedTaperedPeriodogramFFT_apply]; congr 2
  exact Finset.sum_congr rfl fun τ _ ↦ by
    rw [show -ω * (τ : ℝ) * Δ = -(ω * (τ : ℝ) * Δ) by ring, Real.cos_neg]
/-- **Distributivity of `expectedTaperedPeriodogramFFT` over basis autocorrelations.** -/
theorem expectedTaperedPeriodogramFFT_sum_basisAutocorr {K : ℕ} (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ)
    (B : Fin K → ℝ → ℝ) (a : Fin K → ℝ) (ω : ℝ) :
    expectedTaperedPeriodogramFFT Δ n h
        (fun τ : ℤ ↦ ∑ k : Fin K, a k * basisAutocorr Δ (B k) τ) ω =
      ∑ k : Fin K, a k * biasedBasisFFT Δ n h (B k) ω := by
  simp only [biasedBasisFFT_apply, expectedTaperedPeriodogramFFT_apply, Finset.mul_sum,
    Finset.sum_mul]; rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_sub, Finset.mul_sum]
  exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun τ _ ↦ by ring) (by ring)
/-- **Linearity of `biasedBasisFFT` over `basisSpectralExpansion`.** -/
theorem biasedBasisFFT_basisSpectralExpansion {K : ℕ} (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ)
    {B : Fin K → ℝ → ℝ}
    (hB_int : ∀ k : Fin K, IntervalIntegrable (B k) volume (-Real.pi / Δ) (Real.pi / Δ))
    (a : Fin K → ℝ) (ω : ℝ) :
    biasedBasisFFT Δ n h (basisSpectralExpansion B a) ω =
      ∑ k : Fin K, a k * biasedBasisFFT Δ n h (B k) ω := by
  rw [biasedBasisFFT_apply, show basisAutocorr Δ (basisSpectralExpansion B a) = fun τ : ℤ ↦
      ∑ k : Fin K, a k * basisAutocorr Δ (B k) τ from
    funext fun τ ↦ basisAutocorr_basisSpectralExpansion Δ hB_int a τ,
    expectedTaperedPeriodogramFFT_sum_basisAutocorr]
/-- **Spectral-window integral representation of `biasedBasisFFT`.** -/
theorem biasedBasisFFT_eq_integral_mul_spectralWindow {Δ : ℝ} (hΔ : 0 < Δ) {n : ℕ}
    {h : ℕ → ℝ} (hh : IsUnitTaper n h) {B : ℝ → ℝ} (hB_even : ∀ ω : ℝ, B (-ω) = B ω)
    (hB_int : IntervalIntegrable B volume (-Real.pi / Δ) (Real.pi / Δ)) (ω : ℝ) :
    biasedBasisFFT Δ n h B ω =
      ∫ v in (-Real.pi / Δ)..(Real.pi / Δ), B v * spectralWindow Δ n h (ω - v) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hbc (g : ℝ → ℝ) (hg : Continuous g) : IntervalIntegrable (fun v : ℝ ↦ B v * g v)
      volume (-Real.pi / Δ) (Real.pi / Δ) := hB_int.mul_continuousOn hg.continuousOn
  have hterm (τ : ℕ) := (hbc (fun v ↦ Real.cos ((ω - v) * (τ : ℝ) * Δ)) (by fun_prop)).const_mul
    (taperAutocorrLag n h τ)
  have hcos_sub (τ : ℕ) : (∫ v in (-Real.pi / Δ)..(Real.pi / Δ),
      B v * Real.cos ((ω - v) * (τ : ℝ) * Δ)) =
      2 * Real.pi * basisAutocorr Δ B (τ : ℤ) * Real.cos (ω * (τ : ℝ) * Δ) := by
    have hsin0 : (∫ v in (-Real.pi / Δ)..(Real.pi / Δ), B v * Real.sin (v * (τ : ℝ) * Δ)) = 0 :=
      by simpa using intervalIntegral_even_mul_sin Δ hB_even τ
    rw [show (fun v : ℝ ↦ B v * Real.cos ((ω - v) * (τ : ℝ) * Δ)) = fun v : ℝ ↦
        Real.cos (ω * (τ : ℝ) * Δ) * (B v * Real.cos (v * (τ : ℝ) * Δ)) +
          Real.sin (ω * (τ : ℝ) * Δ) * (B v * Real.sin (v * (τ : ℝ) * Δ)) from funext fun v ↦ by
        rw [show (ω - v) * (τ : ℝ) * Δ = ω * (τ : ℝ) * Δ - v * (τ : ℝ) * Δ by ring,
          Real.cos_sub]; ring, intervalIntegral.integral_add ((hbc _ (by fun_prop)).const_mul _)
        ((hbc _ (by fun_prop)).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hsin0, mul_zero, add_zero, basisAutocorr_apply]
    simp only [Int.cast_natCast]; field_simp [hpi]
  rw [show (fun v : ℝ ↦ B v * spectralWindow Δ n h (ω - v)) = fun v : ℝ ↦ (Δ / (2 * Real.pi)) *
      (2 * (∑ τ ∈ Finset.range n, taperAutocorrLag n h τ *
        (B v * Real.cos ((ω - v) * (τ : ℝ) * Δ))) - B v) from funext fun v ↦ by
        rw [spectralWindow_eq_sum_taperAutocorrLag, taperAutocorrLag_zero_of_isUnitTaper hh,
          ← mul_assoc, mul_comm (B v), mul_assoc]
        congr 1; rw [mul_sub, mul_one, mul_left_comm (B v) 2, Finset.mul_sum]
        exact congrArg₂ (· - ·) (congrArg (2 * ·) (Finset.sum_congr rfl fun τ _ ↦ by ring)) rfl,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by
      simpa only [Finset.sum_apply] using
        (IntervalIntegrable.sum (Finset.range n) fun τ _ ↦ hterm τ).const_mul 2) hB_int,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun τ _ ↦ hterm τ,
    show (∑ τ ∈ Finset.range n, ∫ v in (-Real.pi / Δ)..(Real.pi / Δ), taperAutocorrLag n h τ *
        (B v * Real.cos ((ω - v) * (τ : ℝ) * Δ))) = (2 * Real.pi) * ∑ τ ∈ Finset.range n,
        taperAutocorrLag n h τ * basisAutocorr Δ B (τ : ℤ) * Real.cos (ω * (τ : ℝ) * Δ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ ↦ by
        rw [intervalIntegral.integral_const_mul, hcos_sub τ]; ring,
    show (∫ v in (-Real.pi / Δ)..(Real.pi / Δ), B v) =
      2 * Real.pi * basisAutocorr Δ B 0 by rw [basisAutocorr_zero]; field_simp [hpi],
    biasedBasisFFT_apply, expectedTaperedPeriodogramFFT_apply]
  field_simp [hpi]
private lemma spectralWindow_periodic {Δ : ℝ} (hΔ : Δ ≠ 0) (n : ℕ) (h : ℕ → ℝ) :
    Function.Periodic (spectralWindow Δ n h) (2 * Real.pi / Δ) := fun ω ↦ by
  simp only [spectralWindow_eq_sum_taperAutocorrLag]; congr 3
  exact Finset.sum_congr rfl fun τ _ ↦ by
    rw [show (ω + 2 * Real.pi / Δ) * (τ : ℝ) * Δ =
      ω * (τ : ℝ) * Δ + (τ : ℕ) * (2 * Real.pi) by field_simp [hΔ], Real.cos_add_nat_mul_two_pi]
/-- **Periodic convolution representation of `biasedBasisFFT`** for periodic $B$. -/
theorem biasedBasisFFT_eq_conv_spectralWindow_of_periodic {Δ : ℝ} (hΔ : 0 < Δ) {n : ℕ}
    {h : ℕ → ℝ} (hh : IsUnitTaper n h) {B : ℝ → ℝ} (hB_even : ∀ ω : ℝ, B (-ω) = B ω)
    (hB_per : Function.Periodic B (2 * Real.pi / Δ))
    (hB_int : IntervalIntegrable B volume (-Real.pi / Δ) (Real.pi / Δ)) (ω : ℝ) :
    biasedBasisFFT Δ n h B ω =
      ∫ u in (-Real.pi / Δ)..(Real.pi / Δ), B (ω - u) * spectralWindow Δ n h u := by
  let g : ℝ → ℝ := fun u ↦ B (ω - u) * spectralWindow Δ n h u
  have hg_per : Function.Periodic g (2 * Real.pi / Δ) := fun u ↦ by
    have h1 := hB_per (ω - (u + 2 * Real.pi / Δ))
    rw [show ω - (u + 2 * Real.pi / Δ) + 2 * Real.pi / Δ = ω - u by ring] at h1
    dsimp only [g]; rw [h1, spectralWindow_periodic hΔ.ne' n h u]
  rw [biasedBasisFFT_eq_integral_mul_spectralWindow hΔ hh hB_even hB_int ω,
    show (fun v : ℝ ↦ B v * spectralWindow Δ n h (ω - v)) = fun v : ℝ ↦ g (ω - v) from
      funext fun v ↦ by dsimp only [g]; rw [sub_sub_cancel],
    intervalIntegral.integral_comp_sub_left g ω,
    show ω - (-Real.pi / Δ) = (ω - Real.pi / Δ) + 2 * Real.pi / Δ by ring,
    hg_per.intervalIntegral_add_eq (ω - Real.pi / Δ) (-Real.pi / Δ),
    show -Real.pi / Δ + 2 * Real.pi / Δ = Real.pi / Δ by ring]
end BiasedBases

/-! ### Section 3.2 & Section 6: Rectangular basis, frequency partitions, and sinc kernel -/

section RiemannAndSinc
/-- Unit rectangular function $\mathrm{rect}(\omega)$. -/
noncomputable def rectFun (ω : ℝ) : ℝ :=
  if |ω| < 1 / 2 then 1 else if |ω| = 1 / 2 then 1 / 2 else 0
/-- Function-level definitional equality for `rectFun`. -/
lemma rectFun_def :
    rectFun = fun ω : ℝ ↦ if |ω| < 1 / 2 then 1 else if |ω| = 1 / 2 then 1 / 2 else 0 := by rfl
/-- Pointwise evaluation of `rectFun` at frequency $\omega$. -/
lemma rectFun_apply (ω : ℝ) :
    rectFun ω = if |ω| < 1 / 2 then 1 else if |ω| = 1 / 2 then 1 / 2 else 0 := by rfl
/-- Evenness of `rectFun`: $\mathrm{rect}(-\omega) = \mathrm{rect}(\omega)$. -/
@[grind =] theorem rectFun_neg (ω : ℝ) : rectFun (-ω) = rectFun ω := by
  simp only [rectFun_apply, abs_neg]
/-- Nonnegativity of `rectFun`: $0 \le \mathrm{rect}(\omega)$. -/
theorem rectFun_nonneg (ω : ℝ) : 0 ≤ rectFun ω := by rw [rectFun_apply]; split_ifs <;> norm_num
/-- Upper bound on `rectFun`: $\mathrm{rect}(\omega) \le 1$. -/
theorem rectFun_le_one (ω : ℝ) : rectFun ω ≤ 1 := by rw [rectFun_apply]; split_ifs <;> norm_num
/-- Evaluation of `rectFun` at $\omega = 0$: $\mathrm{rect}(0) = 1$. -/
@[grind =] theorem rectFun_zero : rectFun 0 = 1 := by rw [rectFun_apply]; norm_num
/-- Inside the open interval $|\omega| < 1/2$, $\mathrm{rect}(\omega) = 1$. -/
theorem rectFun_of_abs_lt {ω : ℝ} (h : |ω| < 1 / 2) : rectFun ω = 1 := by
  rw [rectFun_apply, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
/-- At the boundary $|\omega| = 1/2$, $\mathrm{rect}(\omega) = 1/2$. -/
theorem rectFun_of_abs_eq {ω : ℝ} (h : |ω| = 1 / 2) : rectFun ω = 1 / 2 := by
  rw [rectFun_apply, ite_eq_right_iff.mpr fun _ ↦ by linarith,
    ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
/-- Outside the closed interval ($|\omega| > 1/2$), $\mathrm{rect}(\omega) = 0$. -/
theorem rectFun_of_gt {ω : ℝ} (h : 1 / 2 < |ω|) : rectFun ω = 0 := by
  rw [rectFun_apply, ite_eq_right_iff.mpr fun _ ↦ by linarith,
    ite_eq_right_iff.mpr fun _ ↦ by linarith]
private lemma rectFun_div_eq_zero {y δ : ℝ} (hδ : 0 < δ) (hy : δ / 2 < |y|) :
    rectFun (y / δ) = 0 :=
  rectFun_of_gt (by rw [abs_div, abs_of_pos hδ, lt_div_iff₀ hδ]; linarith)
private lemma rectFun_div_eq_one {y δ : ℝ} (hδ : 0 < δ) (hy : |y| < δ / 2) :
    rectFun (y / δ) = 1 :=
  rectFun_of_abs_lt (by rw [abs_div, abs_of_pos hδ, div_lt_iff₀ hδ]; linarith)
/-- Symmetric rectangular function $\mathrm{symrect}(\omega; \omega^{\mathrm{c}}, \delta)$. -/
noncomputable def symrect (ω ωc δ : ℝ) : ℝ := rectFun ((ω - ωc) / δ) + rectFun ((ω + ωc) / δ)
/-- Function-level definitional equality for `symrect`. -/
lemma symrect_def :
    symrect = fun ω ωc δ : ℝ ↦ rectFun ((ω - ωc) / δ) + rectFun ((ω + ωc) / δ) := by rfl
/-- Pointwise evaluation of `symrect`. -/
@[simp, grind =] lemma symrect_apply (ω ωc δ : ℝ) :
    symrect ω ωc δ = rectFun ((ω - ωc) / δ) + rectFun ((ω + ωc) / δ) := by rfl
/-- Evenness of `symrect` in $\omega$. -/
@[grind =] theorem symrect_neg (ω ωc δ : ℝ) : symrect (-ω) ωc δ = symrect ω ωc δ := by
  rw [symrect_apply, symrect_apply, show (-ω - ωc) / δ = -((ω + ωc) / δ) by ring,
    show (-ω + ωc) / δ = -((ω - ωc) / δ) by ring, rectFun_neg, rectFun_neg, add_comm]
/-- Nonnegativity of `symrect`: $0 \le \mathrm{symrect}(\omega; \omega^{\mathrm{c}}, \delta)$. -/
theorem symrect_nonneg (ω ωc δ : ℝ) : 0 ≤ symrect ω ωc δ :=
  add_nonneg (rectFun_nonneg _) (rectFun_nonneg _)
/-- Evaluation of `symrect` at bin center $\omega = \omega^{\mathrm{c}}$ ($\delta > 0$). -/
@[grind =] theorem symrect_center {ωc δ : ℝ} (hδ : 0 < δ) (hωc : δ / 2 ≤ ωc) :
    symrect ωc ωc δ = 1 := by
  rw [symrect_apply, sub_self, zero_div, rectFun_zero,
    rectFun_div_eq_zero hδ (by rw [abs_of_pos (by linarith)]; linarith), add_zero]
/-- Evaluation of `symrect` at $\omega = \omega^{\mathrm{c}} = \delta / 2$ ($\delta > 0$). -/
theorem symrect_half_width {δ : ℝ} (hδ : 0 < δ) : symrect (δ / 2) (δ / 2) δ = 1 :=
  symrect_center hδ le_rfl
private lemma ae_ne_singleton (v : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ v := by
  rw [ae_iff]; simp only [Classical.not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
private lemma intervalIntegrable_and_integral_eq_of_eq_on_Ioo {u v : ℝ} (huv : u ≤ v)
    {f₁ f₂ : ℝ → ℝ} (hf₂ : Continuous f₂) (heq : ∀ x ∈ Set.Ioo u v, f₁ x = f₂ x) :
    IntervalIntegrable f₁ volume u v ∧ (∫ x in u..v, f₁ x) = ∫ x in u..v, f₂ x := by
  have h1 : ∀ᵐ x : ℝ ∂volume, x ∈ Set.uIoc u v → f₁ x = f₂ x := by
    filter_upwards [ae_ne_singleton v] with x hxv hx
    rw [Set.uIoc_of_le huv] at hx; exact heq x ⟨hx.1, lt_of_le_of_ne hx.2 hxv⟩
  have h2 : f₂ =ᵐ[volume.restrict (Set.Ioc u v)] f₁ :=
    (ae_restrict_iff' measurableSet_Ioc).mpr <| by
      filter_upwards [ae_ne_singleton v] with x hxv hx
      exact (heq x ⟨hx.1, lt_of_le_of_ne hx.2 hxv⟩).symm
  exact ⟨⟨(hf₂.intervalIntegrable u v).1.congr_fun_ae h2, Set.Ioc_eq_empty (not_lt.mpr huv) ▸
    integrableOn_empty⟩, intervalIntegral.integral_congr_ae h1⟩
private lemma intervalIntegrable_and_integral_rectFun_shift_mul {a b x₀ δ : ℝ} (hδ : 0 < δ)
    (ha : a ≤ x₀ - δ / 2) (hb : x₀ + δ / 2 ≤ b) {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun ω : ℝ ↦ rectFun ((ω - x₀) / δ) * g ω) volume a b ∧
      (∫ ω in a..b, rectFun ((ω - x₀) / δ) * g ω) = ∫ ω in (x₀ - δ / 2)..(x₀ + δ / 2), g ω := by
  have hout {u v : ℝ} (huv : u ≤ v) (hgt : ∀ ω ∈ Set.Ioo u v, δ / 2 < |ω - x₀|) :
      IntervalIntegrable (fun ω : ℝ ↦ rectFun ((ω - x₀) / δ) * g ω) volume u v ∧
        (∫ ω in u..v, rectFun ((ω - x₀) / δ) * g ω) = 0 :=
    have h := intervalIntegrable_and_integral_eq_of_eq_on_Ioo huv
      (continuous_const (y := (0 : ℝ))) fun ω hω ↦ by
      rw [rectFun_div_eq_zero hδ (hgt ω hω), zero_mul]
    ⟨h.1, h.2.trans intervalIntegral.integral_zero⟩
  have h1 := hout ha fun ω hω ↦ lt_abs.mpr (Or.inr <| by linarith [hω.2])
  have h2 := intervalIntegrable_and_integral_eq_of_eq_on_Ioo (u := x₀ - δ / 2) (v := x₀ + δ / 2)
    (f₁ := fun ω : ℝ ↦ rectFun ((ω - x₀) / δ) * g ω) (by linarith) hg fun ω hω ↦ by
    rw [rectFun_div_eq_one hδ (abs_lt.mpr ⟨by linarith [hω.1], by linarith [hω.2]⟩), one_mul]
  have h3 := hout hb fun ω hω ↦ lt_abs.mpr (Or.inl <| by linarith [hω.1])
  exact ⟨(h1.1.trans h2.1).trans h3.1, by
    rw [← intervalIntegral.integral_add_adjacent_intervals (h1.1.trans h2.1) h3.1,
      ← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1, h1.2, h2.2, h3.2, zero_add,
      add_zero]⟩
private lemma intervalIntegrable_and_integral_symrect_mul {Δ ωc δ : ℝ}
    (hδ : 0 < δ) (hωc : δ / 2 ≤ ωc) (hub : ωc + δ / 2 ≤ Real.pi / Δ)
    {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun ω : ℝ ↦ symrect ω ωc δ * g ω) volume (-Real.pi / Δ) (Real.pi / Δ) ∧
      (∫ ω in (-Real.pi / Δ)..(Real.pi / Δ), symrect ω ωc δ * g ω) =
        (∫ ω in (ωc - δ / 2)..(ωc + δ / 2), g ω) + ∫ ω in (-ωc - δ / 2)..(-ωc + δ / 2), g ω := by
  have hneg_pi : -Real.pi / Δ = -(Real.pi / Δ) := neg_div _ _
  have h_pos := intervalIntegrable_and_integral_rectFun_shift_mul (a := -Real.pi / Δ)
    (b := Real.pi / Δ) (x₀ := ωc) hδ (by linarith) hub hg
  have h_neg := intervalIntegrable_and_integral_rectFun_shift_mul (a := -Real.pi / Δ)
    (b := Real.pi / Δ) (x₀ := -ωc) hδ (by linarith) (by linarith) hg
  rw [show (fun ω : ℝ ↦ symrect ω ωc δ * g ω) = fun ω : ℝ ↦
      rectFun ((ω - ωc) / δ) * g ω + rectFun ((ω - (-ωc)) / δ) * g ω from funext fun ω ↦ by
    rw [symrect_apply, sub_neg_eq_add, add_mul]]
  exact ⟨h_pos.1.add h_neg.1, (intervalIntegral.integral_add h_pos.1 h_neg.1).trans
    (by rw [h_pos.2, h_neg.2])⟩
/-- `symrect` is interval-integrable on $[-\pi/\Delta, \pi/\Delta]$ when supported inside it. -/
theorem intervalIntegrable_symrect {Δ ωc δ : ℝ} (hδ : 0 < δ) (hωc : δ / 2 ≤ ωc)
    (hub : ωc + δ / 2 ≤ Real.pi / Δ) :
    IntervalIntegrable (fun ω : ℝ ↦ symrect ω ωc δ) volume (-Real.pi / Δ) (Real.pi / Δ) := by
  simpa only [mul_one] using
    (intervalIntegrable_and_integral_symrect_mul hδ hωc hub continuous_const (g := fun _ ↦ 1)).1
/-- **Total integral of `symrect`** over $[-\pi/\Delta, \pi/\Delta]$. -/
theorem integral_symrect {Δ ωc δ : ℝ} (hδ : 0 < δ) (hωc : δ / 2 ≤ ωc)
    (hub : ωc + δ / 2 ≤ Real.pi / Δ) :
    (∫ ω in (-Real.pi / Δ)..(Real.pi / Δ), symrect ω ωc δ) = 2 * δ := by
  have h := (intervalIntegrable_and_integral_symrect_mul hδ hωc hub continuous_const
    (g := fun _ ↦ (1 : ℝ))).2
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at h; linarith
/-- A general partition $(\omega_0, \omega_1, \dots, \omega_K)$ of $[0, \pi / \Delta]$. -/
@[ext] structure FreqPartition (Δ : ℝ) (K : ℕ) where
  /-- The grid endpoints $0 = \omega_0 < \omega_1 < \dots < \omega_K = \pi / \Delta$. -/
  grid : Fin (K + 1) → ℝ
  /-- The left endpoint is $\omega_0 = 0$. -/
  grid_zero : grid 0 = 0
  /-- The right endpoint is the Nyquist frequency $\omega_K = \pi / \Delta$. -/
  grid_last : grid (Fin.last K) = Real.pi / Δ
  /-- The grid points are strictly increasing. -/
  strictMono : StrictMono grid
namespace FreqPartition
variable {Δ : ℝ} {K : ℕ}
/-- The $k$-th bin width $\delta_k = \omega_{k+1} - \omega_k$ of a frequency partition. -/
def width (P : FreqPartition Δ K) (k : Fin K) : ℝ := P.grid k.succ - P.grid k.castSucc
/-- The $k$-th bin center $\omega_k^{\mathrm{c}} = \omega_k + \delta_k / 2$. -/
noncomputable def center (P : FreqPartition Δ K) (k : Fin K) : ℝ :=
  P.grid k.castSucc + P.width k / 2
/-- Pointwise formula for `FreqPartition.width`. -/
@[simp, grind =] lemma width_apply (P : FreqPartition Δ K) (k : Fin K) :
    P.width k = P.grid k.succ - P.grid k.castSucc := by rfl
/-- Pointwise formula for `FreqPartition.center`. -/
@[simp, grind =] lemma center_apply (P : FreqPartition Δ K) (k : Fin K) :
    P.center k = P.grid k.castSucc + (P.grid k.succ - P.grid k.castSucc) / 2 := by rfl
/-- The $k$-th bin center equals the midpoint $(\omega_k + \omega_{k+1}) / 2$. -/
theorem center_eq_midpoint (P : FreqPartition Δ K) (k : Fin K) :
    P.center k = (P.grid k.castSucc + P.grid k.succ) / 2 := by rw [center_apply]; ring
/-- The left bin endpoint equals $\omega_k^{\mathrm{c}} - \delta_k / 2$. -/
theorem center_sub_half_width (P : FreqPartition Δ K) (k : Fin K) :
    P.center k - P.width k / 2 = P.grid k.castSucc := by rw [center_apply, width_apply]; ring
/-- The right bin endpoint equals $\omega_k^{\mathrm{c}} + \delta_k / 2$. -/
theorem center_add_half_width (P : FreqPartition Δ K) (k : Fin K) :
    P.center k + P.width k / 2 = P.grid k.succ := by rw [center_apply, width_apply]; ring
/-- Every bin point $\omega_i$ is nonnegative. -/
theorem grid_nonneg (P : FreqPartition Δ K) (i : Fin (K + 1)) : 0 ≤ P.grid i :=
  P.grid_zero ▸ P.strictMono.monotone (Fin.zero_le i)
/-- Every bin point $\omega_i$ is at most $\pi / \Delta$. -/
theorem grid_le_nyquist (P : FreqPartition Δ K) (i : Fin (K + 1)) :
    P.grid i ≤ Real.pi / Δ := P.grid_last ▸ P.strictMono.monotone (Fin.le_last i)
/-- Every bin width $\delta_k$ is strictly positive. -/
theorem width_pos (P : FreqPartition Δ K) (k : Fin K) : 0 < P.width k :=
  sub_pos.mpr (P.strictMono Fin.castSucc_lt_succ)
/-- Every bin center satisfies $\delta_k / 2 \le \omega_k^{\mathrm{c}}$. -/
theorem half_width_le_center (P : FreqPartition Δ K) (k : Fin K) : P.width k / 2 ≤ P.center k :=
  by rw [center_apply, width_apply]; linarith [P.grid_nonneg k.castSucc]
/-- Every bin satisfies $\omega_k^{\mathrm{c}} + \delta_k / 2 \le \pi / \Delta$. -/
theorem center_add_half_width_le (P : FreqPartition Δ K) (k : Fin K) :
    P.center k + P.width k / 2 ≤ Real.pi / Δ :=
  P.center_add_half_width k ▸ P.grid_le_nyquist k.succ
private lemma sum_fin_sub : ∀ (m : ℕ) (g : Fin (m + 1) → ℝ),
    ∑ k : Fin m, (g k.succ - g k.castSucc) = g (Fin.last m) - g 0
  | 0, _ => by simp
  | m + 1, g => by
    rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
    rw [sum_fin_sub m fun i ↦ g i.castSucc]; simp only [Fin.castSucc_zero, Fin.succ_last]; ring
/-- The sum of all bin widths $\sum_{k=1}^K \delta_k$ equals $\pi / \Delta$. -/
theorem sum_width (P : FreqPartition Δ K) : ∑ k : Fin K, P.width k = Real.pi / Δ := by
  simp only [width_apply]; rw [sum_fin_sub K P.grid, P.grid_last, P.grid_zero, sub_zero]
/-- The mesh size $\max_k \delta_k$ of a frequency partition ($0$ when $K = 0$). -/
noncomputable def partitionMesh (P : FreqPartition Δ K) : ℝ := Finset.univ.fold max 0 P.width
/-- Definitional equality for `FreqPartition.partitionMesh`. -/
lemma partitionMesh_def (P : FreqPartition Δ K) :
    P.partitionMesh = Finset.univ.fold max 0 P.width := by rfl
/-- Nonnegativity of the partition mesh size. -/
theorem partitionMesh_nonneg (P : FreqPartition Δ K) : 0 ≤ P.partitionMesh := by
  rw [partitionMesh_def, Finset.le_fold_max]; exact Or.inl le_rfl
/-- Every bin width is bounded above by the partition mesh size. -/
theorem width_le_partitionMesh (P : FreqPartition Δ K) (k : Fin K) :
    P.width k ≤ P.partitionMesh := by
  rw [partitionMesh_def, Finset.le_fold_max]; exact Or.inr ⟨k, Finset.mem_univ k, le_rfl⟩
end FreqPartition
/-- Regular (equally spaced) frequency partition of $[0, \pi / \Delta]$ into $K > 0$ bins. -/
noncomputable def evenFreqPartition {Δ : ℝ} (hΔ : 0 < Δ) {K : ℕ} (hK : 0 < K) :
    FreqPartition Δ K where
  grid i := (i : ℝ) * (Real.pi / (Δ * (K : ℝ)))
  grid_zero := by simp
  grid_last := by simp only [Fin.val_last]; field_simp [Nat.cast_ne_zero.mpr hK.ne', hΔ.ne']
  strictMono := fun _ _ hij ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)
/-- Pointwise evaluation of the grid points of `evenFreqPartition`. -/
@[simp, grind =] theorem evenFreqPartition_grid {Δ : ℝ} (hΔ : 0 < Δ) {K : ℕ} (hK : 0 < K)
    (i : Fin (K + 1)) :
    (evenFreqPartition hΔ hK).grid i = (i : ℝ) * (Real.pi / (Δ * (K : ℝ))) := by rfl
/-- Every bin of `evenFreqPartition` has uniform width $\delta = \frac{\pi}{\Delta K}$. -/
@[grind =] theorem evenFreqPartition_width {Δ : ℝ} (hΔ : 0 < Δ) {K : ℕ} (hK : 0 < K)
    (k : Fin K) : (evenFreqPartition hΔ hK).width k = Real.pi / (Δ * (K : ℝ)) := by
  simp only [FreqPartition.width_apply, evenFreqPartition_grid, Fin.val_succ, Fin.val_castSucc,
    Nat.cast_add, Nat.cast_one]; ring
/-- The $k$-th bin center of `evenFreqPartition` equals $((k + 1) - 1/2) \delta$. -/
theorem evenFreqPartition_center {Δ : ℝ} (hΔ : 0 < Δ) {K : ℕ} (hK : 0 < K) (k : Fin K) :
    (evenFreqPartition hΔ hK).center k =
      (((k : ℕ) + 1 : ℝ) * (Real.pi / (Δ * (K : ℝ)))) - (Real.pi / (Δ * (K : ℝ))) / 2 := by
  rw [FreqPartition.center_apply, evenFreqPartition_grid, evenFreqPartition_grid,
    Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
/-- The mesh size of `evenFreqPartition` equals the uniform bin width $\frac{\pi}{\Delta K}$. -/
theorem partitionMesh_evenFreqPartition {Δ : ℝ} (hΔ : 0 < Δ) {K : ℕ} (hK : 0 < K) :
    (evenFreqPartition hΔ hK).partitionMesh = Real.pi / (Δ * (K : ℝ)) := by
  refine le_antisymm ?_ (evenFreqPartition_width hΔ hK ⟨0, hK⟩ ▸
    (evenFreqPartition hΔ hK).width_le_partitionMesh ⟨0, hK⟩)
  rw [FreqPartition.partitionMesh_def, Finset.fold_max_le]
  exact ⟨by positivity, fun k _ ↦ by rw [evenFreqPartition_width]⟩
/-- Log-spaced frequency partition of $[0, \pi / \Delta]$ with $K \ge 2$ bins. -/
noncomputable def logSpacedFreqPartition {Δ ω₁ : ℝ} (hΔ : 0 < Δ) (hω₁_pos : 0 < ω₁)
    (hω₁_lt : ω₁ < Real.pi / Δ) {K : ℕ} (hK : 2 ≤ K) : FreqPartition Δ K where
  grid i := if i = 0 then 0
    else ω₁ * ((Real.pi / Δ) / ω₁) ^ ((((i : ℕ) - 1 : ℕ) : ℝ) / ((K : ℝ) - 1))
  grid_zero := by simp
  grid_last := by
    have hK1 : (0 : ℝ) < (K : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hK)
    rw [ite_eq_right_iff.mpr fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega,
      Fin.val_last, Nat.cast_sub (by omega), Nat.cast_one, div_self hK1.ne', Real.rpow_one,
      mul_div_cancel₀ _ hω₁_pos.ne']
  strictMono := by
    intro i j hij; dsimp only
    have hbase : 1 < (Real.pi / Δ) / ω₁ := (one_lt_div hω₁_pos).mpr hω₁_lt
    have hj0 : j ≠ 0 := fun h ↦ by have : (i : ℕ) < (j : ℕ) := hij; simp [h] at this
    rw [ite_eq_right_iff.mpr fun h ↦ (hj0 h).elim]
    by_cases hi0 : i = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hi0).elim]
      exact mul_pos hω₁_pos (Real.rpow_pos_of_pos (div_pos (div_pos Real.pi_pos hΔ) hω₁_pos) _)
    · rw [ite_eq_right_iff.mpr fun h ↦ (hi0 h).elim]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt hbase
        (div_lt_div_of_pos_right (Nat.cast_lt.mpr
          (Nat.sub_lt_sub_right (Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)) hij))
          (sub_pos.mpr (Nat.one_lt_cast.mpr hK)))) hω₁_pos
/-- Pointwise evaluation of the grid points of `logSpacedFreqPartition`. -/
@[simp, grind =] theorem logSpacedFreqPartition_grid {Δ ω₁ : ℝ} (hΔ : 0 < Δ) (hω₁_pos : 0 < ω₁)
    (hω₁_lt : ω₁ < Real.pi / Δ) {K : ℕ} (hK : 2 ≤ K) (i : Fin (K + 1)) :
    (logSpacedFreqPartition hΔ hω₁_pos hω₁_lt hK).grid i =
      if i = 0 then 0
      else ω₁ * ((Real.pi / Δ) / ω₁) ^ ((((i : ℕ) - 1 : ℕ) : ℝ) / ((K : ℝ) - 1)) := by rfl
/-- Equal logarithmic spacing of the positive grid points of `logSpacedFreqPartition`. -/
theorem logSpacedFreqPartition_log_eq {Δ ω₁ : ℝ} (hΔ : 0 < Δ) (hω₁_pos : 0 < ω₁)
    (hω₁_lt : ω₁ < Real.pi / Δ) {K : ℕ} (hK : 2 ≤ K) {k : Fin K} (hk : 0 < (k : ℕ)) :
    Real.log ((logSpacedFreqPartition hΔ hω₁_pos hω₁_lt hK).grid k.succ) -
      Real.log ((logSpacedFreqPartition hΔ hω₁_pos hω₁_lt hK).grid k.castSucc) =
      (Real.log (Real.pi / Δ) - Real.log ω₁) / ((K : ℝ) - 1) := by
  have hpi : 0 < Real.pi / Δ := div_pos Real.pi_pos hΔ
  have hlog (e : ℝ) : Real.log (ω₁ * ((Real.pi / Δ) / ω₁) ^ e) =
      Real.log ω₁ + e * (Real.log (Real.pi / Δ) - Real.log ω₁) := by
    rw [Real.log_mul hω₁_pos.ne' (Real.rpow_pos_of_pos (div_pos hpi hω₁_pos) e).ne',
      Real.log_rpow (div_pos hpi hω₁_pos) e, Real.log_div hpi.ne' hω₁_pos.ne']
  rw [logSpacedFreqPartition_grid, ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero k),
    logSpacedFreqPartition_grid, ite_eq_right_iff.mpr fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega, hlog, hlog]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel, Nat.cast_sub hk, Nat.cast_one]
  ring
/-- Indicator behavior of `symrect` on the open $k$-th bin $(\omega_k, \omega_{k+1})$. -/
theorem symrect_eq_ite_on_bin {Δ : ℝ} {K : ℕ} (P : FreqPartition Δ K) (k j : Fin K)
    {ω : ℝ} (hω : ω ∈ Set.Ioo (P.grid k.castSucc) (P.grid k.succ)) :
    symrect ω (P.center j) (P.width j) = if j = k then 1 else 0 := by
  have hδj := P.width_pos j
  have h_pos : rectFun ((ω + P.center j) / P.width j) = 0 := rectFun_div_eq_zero hδj (lt_abs.mpr
    (Or.inl <| by linarith [hω.1, P.grid_nonneg k.castSucc, P.half_width_le_center j]))
  by_cases hjk : j = k
  · subst hjk; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, symrect_apply, h_pos, add_zero]
    exact rectFun_div_eq_one hδj (abs_lt.mpr ⟨by linarith [hω.1, P.center_sub_half_width j],
      by linarith [hω.2, P.center_add_half_width j]⟩)
  · rw [ite_eq_right_iff.mpr fun h ↦ (hjk h).elim, symrect_apply, h_pos, add_zero]
    refine rectFun_div_eq_zero hδj (lt_abs.mpr ?_)
    rcases lt_or_gt_of_ne hjk with h | h
    · have := P.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr h)
      exact Or.inl <| by linarith [hω.1, P.center_add_half_width j]
    · have := P.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr h)
      exact Or.inr <| by linarith [hω.2, P.center_sub_half_width j]
/-- Midpoint Riemann approximation $\sum_{k=1}^K f(\omega_k^{\mathrm{c}}) \,
\mathrm{symrect}(\omega; \omega_k^{\mathrm{c}}, \delta_k)$. -/
noncomputable def midpointRiemannApprox {Δ : ℝ} {K : ℕ} (P : FreqPartition Δ K) (f : ℝ → ℝ)
    (ω : ℝ) : ℝ := ∑ k : Fin K, f (P.center k) * symrect ω (P.center k) (P.width k)
/-- Function-level definitional equality for `midpointRiemannApprox`. -/
lemma midpointRiemannApprox_def {Δ : ℝ} {K : ℕ} (P : FreqPartition Δ K) (f : ℝ → ℝ) :
    midpointRiemannApprox P f = fun ω : ℝ ↦
      ∑ k : Fin K, f (P.center k) * symrect ω (P.center k) (P.width k) := by rfl
/-- Pointwise evaluation of `midpointRiemannApprox` at frequency $\omega$. -/
@[simp, grind =] lemma midpointRiemannApprox_apply {Δ : ℝ} {K : ℕ} (P : FreqPartition Δ K)
    (f : ℝ → ℝ) (ω : ℝ) : midpointRiemannApprox P f ω =
      ∑ k : Fin K, f (P.center k) * symrect ω (P.center k) (P.width k) := by rfl
/-- Evenness of `midpointRiemannApprox`. -/
@[grind =] theorem midpointRiemannApprox_neg {Δ : ℝ} {K : ℕ} (P : FreqPartition Δ K) (f : ℝ → ℝ)
    (ω : ℝ) : midpointRiemannApprox P f (-ω) = midpointRiemannApprox P f ω := by
  simp only [midpointRiemannApprox_apply, symrect_neg]
/-- **Exact evaluation of `midpointRiemannApprox` inside the $k$-th frequency bin.** -/
theorem midpointRiemannApprox_eq_on_bin {Δ : ℝ} {K : ℕ} (P : FreqPartition Δ K) (f : ℝ → ℝ)
    (k : Fin K) {ω : ℝ} (hω : ω ∈ Set.Ioo (P.grid k.castSucc) (P.grid k.succ)) :
    midpointRiemannApprox P f ω = f (P.center k) := by
  rw [midpointRiemannApprox_apply]
  simp_rw [symrect_eq_ite_on_bin P k _ hω, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ]; simp
/-- Evaluation of `midpointRiemannApprox` at the $k$-th bin center $\omega_k^{\mathrm{c}}$. -/
@[grind =] theorem midpointRiemannApprox_center {Δ : ℝ} {K : ℕ} (P : FreqPartition Δ K)
    (f : ℝ → ℝ) (k : Fin K) : midpointRiemannApprox P f (P.center k) = f (P.center k) :=
  midpointRiemannApprox_eq_on_bin P f k
    ⟨by linarith [P.center_sub_half_width k, P.width_pos k],
     by linarith [P.center_add_half_width k, P.width_pos k]⟩
/-- Partition-of-unity property of `symrect` on $(-\pi/\Delta, \pi/\Delta)$ for $K > 0$. -/
theorem midpointRiemannApprox_one {Δ : ℝ} {K : ℕ} (hΔ : 0 < Δ) (hK : 0 < K)
    (P : FreqPartition Δ K) {ω : ℝ} (hω : ω ∈ Set.Ioo (-Real.pi / Δ) (Real.pi / Δ)) :
    ∑ k : Fin K, symrect ω (P.center k) (P.width k) = 1 := by
  have hpi : 0 < Real.pi / Δ := div_pos Real.pi_pos hΔ
  have hneg_pi : -Real.pi / Δ = -(Real.pi / Δ) := neg_div _ _
  have hhalf (j : Fin K) : |(P.width j / 2) / P.width j| = 1 / 2 := by
    rw [div_right_comm, div_self (P.width_pos j).ne', one_div, abs_of_pos (by norm_num)]
  have hred : ∀ x : ℝ, 0 ≤ x → x < Real.pi / Δ →
      ∑ k : Fin K, symrect x (P.center k) (P.width k) = 1 := by
    intro x hx0 hx_lt; rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · let k₀ : Fin K := ⟨0, hK⟩
      rw [Finset.sum_eq_single k₀ (fun j _ hj ↦ by
        have hgp : 0 < P.grid j.castSucc := P.grid_zero ▸
          P.strictMono (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)))
        rw [symrect_apply, zero_sub, zero_add, neg_div, rectFun_neg, rectFun_div_eq_zero
          (P.width_pos j) (lt_abs.mpr (Or.inl <| by linarith [P.center_sub_half_width j])),
          add_zero]) (fun hk ↦ (hk (Finset.mem_univ k₀)).elim)]
      have hc₀ : P.center k₀ = P.width k₀ / 2 := by
        linarith [P.center_sub_half_width k₀, show P.grid k₀.castSucc = 0 from P.grid_zero]
      rw [symrect_apply, zero_sub, zero_add, hc₀, neg_div, rectFun_neg,
        rectFun_of_abs_eq (hhalf k₀)]; norm_num
    · let S : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ P.grid k.castSucc ≤ x
      have h0_mem : (⟨0, hK⟩ : Fin K) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [show (⟨0, hK⟩ : Fin K).castSucc = 0 from rfl, P.grid_zero]; exact hx_pos.le⟩
      let k : Fin K := S.max' ⟨⟨0, hK⟩, h0_mem⟩
      have hk_le : P.grid k.castSucc ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S _)).2
      have hk_lt_succ : x < P.grid k.succ := by_contra fun hnot ↦ by
        have hle := not_lt.mp hnot
        by_cases hk_last : (k : ℕ) + 1 < K
        · have hmax : (⟨(k : ℕ) + 1, hk_last⟩ : Fin K) ≤ k :=
            Finset.le_max' S ⟨(k : ℕ) + 1, hk_last⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
          exact absurd (Fin.le_def.mp hmax) (by simp)
        · rw [show k.succ = Fin.last K from Fin.ext (by simp; omega), P.grid_last] at hle
          linarith
      rcases eq_or_lt_of_le hk_le with hk_eq | hk_lt
      · have hk_pos : 0 < (k : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [show k.castSucc = 0 from Fin.ext h0, P.grid_zero] at hk_eq; linarith
        let k₁ : Fin K := ⟨(k : ℕ) - 1, by omega⟩
        have hk₁_succ : k₁.succ = k.castSucc := Fin.ext (by simp [k₁]; omega)
        have hk₁_ne : k₁ ≠ k := fun h ↦ by have := congrArg Fin.val h; simp [k₁] at this; omega
        have hp (j : Fin K) : rectFun ((x + P.center j) / P.width j) = 0 := rectFun_div_eq_zero
          (P.width_pos j) (lt_abs.mpr (Or.inl <| by linarith [P.half_width_le_center j]))
        have h1 : symrect x (P.center k₁) (P.width k₁) = 1 / 2 := by
          rw [symrect_apply, hp, add_zero, show (x - P.center k₁) / P.width k₁ =
              (P.width k₁ / 2) / P.width k₁ by
            rw [← hk_eq, ← hk₁_succ, ← P.center_add_half_width]; ring,
            rectFun_of_abs_eq (hhalf k₁)]
        have h2 : symrect x (P.center k) (P.width k) = 1 / 2 := by
          rw [symrect_apply, hp, add_zero, show (x - P.center k) / P.width k =
              -((P.width k / 2) / P.width k) by rw [← hk_eq, ← P.center_sub_half_width]; ring,
            rectFun_neg, rectFun_of_abs_eq (hhalf k)]
        have h0 (j : Fin K) (hj1 : j ≠ k₁) (hj2 : j ≠ k) :
            symrect x (P.center j) (P.width j) = 0 := by
          rw [symrect_apply, hp, add_zero]
          refine rectFun_div_eq_zero (P.width_pos j) (lt_abs.mpr ?_)
          rcases lt_or_gt_of_ne hj2 with hlt | hgt
          · have hne : (j : ℕ) ≠ (k : ℕ) - 1 := fun h ↦ hj1 (Fin.ext (by simp [k₁, h]))
            have hlt' : P.grid j.succ < P.grid k.castSucc :=
              P.strictMono (Fin.mk_lt_mk.mpr (by have : (j : ℕ) < (k : ℕ) := hlt; omega))
            exact Or.inl <| by linarith [P.center_add_half_width j]
          · have hlt' : P.grid k.castSucc < P.grid j.castSucc :=
              P.strictMono (Fin.mk_lt_mk.mpr hgt)
            exact Or.inr <| by linarith [P.center_sub_half_width j]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), h2, ← Finset.add_sum_erase _ _
            (Finset.mem_erase.mpr ⟨hk₁_ne, Finset.mem_univ _⟩), h1, Finset.sum_eq_zero fun j hj ↦
              h0 j (Finset.ne_of_mem_erase hj)
                (Finset.ne_of_mem_erase (Finset.mem_erase.mp hj).2)]
        norm_num
      · simp_rw [symrect_eq_ite_on_bin P k _ ⟨hk_lt, hk_lt_succ⟩, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
  rcases le_total 0 ω with h0 | h0
  · exact hred ω h0 (by linarith [hω.2, hpi])
  · rw [Finset.sum_congr rfl fun k _ ↦ (symrect_neg ω (P.center k) (P.width k)).symm]
    exact hred (-ω) (neg_nonneg.mpr h0) (by linarith [hω.1, hpi])
private lemma abs_sub_center_le_width_of_symrect_ne_zero {Δ : ℝ} {K : ℕ} (P : FreqPartition Δ K)
    (k : Fin K) {ω : ℝ} (hω0 : 0 ≤ ω) (hsym : symrect ω (P.center k) (P.width k) ≠ 0) :
    |ω - P.center k| ≤ P.width k / 2 := by
  have hδ := P.width_pos k
  by_cases h1 : rectFun ((ω - P.center k) / P.width k) = 0
  · have hle : |(ω + P.center k) / P.width k| ≤ 1 / 2 := by_contra fun hgt ↦
      hsym (by rw [symrect_apply, h1, rectFun_of_gt (not_le.mp hgt), add_zero])
    rw [abs_div, abs_of_pos hδ, div_le_div_iff₀ hδ (by norm_num),
      abs_of_nonneg (by linarith [P.half_width_le_center k])] at hle
    rw [show ω = 0 by linarith [P.half_width_le_center k], zero_sub, abs_neg]
    linarith [abs_of_nonneg (show 0 ≤ P.center k by linarith [P.half_width_le_center k]),
      P.half_width_le_center k]
  · have hle : |(ω - P.center k) / P.width k| ≤ 1 / 2 :=
      by_contra fun hgt ↦ h1 (rectFun_of_gt (not_le.mp hgt))
    rw [abs_div, abs_of_pos hδ, div_le_div_iff₀ hδ (by norm_num)] at hle; linarith
/-- **Uniform and $L^1$ convergence of `midpointRiemannApprox`.** -/
theorem tendsto_midpointRiemannApprox_of_continuous {Δ : ℝ} (hΔ : 0 < Δ) {f : ℝ → ℝ}
    (hf_even : ∀ ω : ℝ, f (-ω) = f ω)
    (hf_cont : ContinuousOn f (Set.Icc (-Real.pi / Δ) (Real.pi / Δ)))
    {K : ℕ → ℕ} {P : ∀ m : ℕ, FreqPartition Δ (K m)} (hK : ∀ m : ℕ, 0 < K m)
    (hmesh : Tendsto (fun m : ℕ ↦ (P m).partitionMesh) atTop (nhds 0)) :
    (∀ ε > 0, ∀ᶠ m in atTop, ∀ ω ∈ Set.Ioo (-Real.pi / Δ) (Real.pi / Δ),
        |midpointRiemannApprox (P m) f ω - f ω| < ε) ∧
      Tendsto (fun m : ℕ ↦
          ∫ ω in (-Real.pi / Δ)..(Real.pi / Δ), |midpointRiemannApprox (P m) f ω - f ω|)
        atTop (nhds 0) := by
  have hneg_pi : -Real.pi / Δ = -(Real.pi / Δ) := neg_div _ _
  have hpi_pos : 0 < Real.pi / Δ := div_pos Real.pi_pos hΔ
  have huc := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf_cont)
  have hunif : ∀ ε > 0, ∀ᶠ m in atTop, ∀ ω ∈ Set.Ioo (-Real.pi / Δ) (Real.pi / Δ),
      |midpointRiemannApprox (P m) f ω - f ω| < ε := fun ε hε ↦ by
    rcases huc (ε / 2) (half_pos hε) with ⟨δ, hδ_pos, hδ⟩
    refine (hmesh.eventually (gt_mem_nhds hδ_pos)).mono fun m hm ω hω ↦ ?_
    have hnonneg : ∀ x : ℝ, 0 ≤ x → x < Real.pi / Δ →
        |midpointRiemannApprox (P m) f x - f x| < ε := fun x hx0 hx_lt ↦ by
      have hone := midpointRiemannApprox_one hΔ (hK m) (P m) ⟨by linarith, hx_lt⟩
      have hdiff : midpointRiemannApprox (P m) f x - f x = ∑ k : Fin (K m),
          (f ((P m).center k) - f x) * symrect x ((P m).center k) ((P m).width k) := by
        symm; simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hone, mul_one,
          midpointRiemannApprox_apply]
      refine lt_of_le_of_lt ((hdiff ▸ Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (by rw [← Finset.mul_sum, hone, mul_one])))
        (half_lt_self hε)
      rw [abs_mul, abs_of_nonneg (symrect_nonneg _ _ _)]
      by_cases hs : symrect x ((P m).center k) ((P m).width k) = 0
      · rw [hs, mul_zero, mul_zero]
      · refine mul_le_mul_of_nonneg_right (hδ _ ⟨(by
            linarith [(P m).half_width_le_center k, (P m).width_pos k]), (by
            linarith [(P m).center_add_half_width_le k, (P m).width_pos k])⟩ _
            ⟨by linarith, hx_lt.le⟩ ?_).le (symrect_nonneg _ _ _)
        rw [Real.dist_eq, abs_sub_comm]
        exact (abs_sub_center_le_width_of_symrect_ne_zero (P m) k hx0 hs).trans_lt
          ((half_le_self ((P m).width_pos k).le).trans_lt
            (((P m).width_le_partitionMesh k).trans_lt hm))
    rcases le_total 0 ω with h0 | h0
    · exact hnonneg ω h0 hω.2
    · rw [← midpointRiemannApprox_neg, ← hf_even ω]
      exact hnonneg (-ω) (neg_nonneg.mpr h0) (by linarith [hω.1])
  refine ⟨hunif, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hle_nyq : -Real.pi / Δ ≤ Real.pi / Δ := by linarith
  let ε' := ε / (2 * (Real.pi / Δ - (-Real.pi / Δ)))
  have hint_f : IntervalIntegrable f volume (-Real.pi / Δ) (Real.pi / Δ) :=
    (Set.uIcc_of_le hle_nyq ▸ hf_cont).intervalIntegrable
  filter_upwards [hunif ε' (div_pos hε (by linarith))] with m hm
  have hint_ap : IntervalIntegrable (midpointRiemannApprox (P m) f) volume
      (-Real.pi / Δ) (Real.pi / Δ) :=
    (show midpointRiemannApprox (P m) f = ∑ k : Fin (K m), fun ω ↦ f ((P m).center k) *
        symrect ω ((P m).center k) ((P m).width k) from funext fun ω ↦ by
      simp [Finset.sum_apply]) ▸ IntervalIntegrable.sum Finset.univ fun k _ ↦
      (intervalIntegrable_symrect ((P m).width_pos k) ((P m).half_width_le_center k)
        ((P m).center_add_half_width_le k)).const_mul _
  have h_le : (∫ ω in (-Real.pi / Δ)..(Real.pi / Δ),
      |midpointRiemannApprox (P m) f ω - f ω|) ≤ (Real.pi / Δ - (-Real.pi / Δ)) * ε' := by
    rw [intervalIntegral.integral_of_le hle_nyq, show (Real.pi / Δ - (-Real.pi / Δ)) * ε' =
        ∫ _ in (-Real.pi / Δ)..(Real.pi / Δ), ε' by simp [smul_eq_mul],
      intervalIntegral.integral_of_le hle_nyq]
    refine MeasureTheory.setIntegral_mono_ae_restrict (hint_ap.sub hint_f).abs.1
      (intervalIntegrable_const (c := ε')).1 ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_ne_singleton (Real.pi / Δ)] with ω hne hmem
    exact (hm ω ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩).le
  rw [show (Real.pi / Δ - (-Real.pi / Δ)) * ε' = ε / 2 by
    dsimp only [ε']; field_simp [show Real.pi / Δ - (-Real.pi / Δ) ≠ 0 by linarith]] at h_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg hle_nyq fun _ _ ↦
    abs_nonneg _)]; linarith
private lemma intervalIntegral_cos_centered (x₀ δ α : ℝ) :
    (∫ ω in (x₀ - δ / 2)..(x₀ + δ / 2), Real.cos (ω * α)) =
      δ * Approximation.normSinc (α * δ / (2 * Real.pi)) * Real.cos (x₀ * α) := by
  by_cases hα : α = 0
  · subst hα; simp [Approximation.normSinc_zero]
  · have hderiv : ∀ ω ∈ Set.uIcc (x₀ - δ / 2) (x₀ + δ / 2),
        HasDerivAt (fun ω : ℝ ↦ Real.sin (ω * α) / α) (Real.cos (ω * α)) ω := fun ω _ ↦ by
      have h_lin : HasDerivAt (fun x : ℝ ↦ x * α) α ω := by
        simpa using (hasDerivAt_id ω).mul_const α
      convert h_lin.sin.div_const α using 1; field_simp [hα]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _), ← sub_div,
      show Real.sin ((x₀ + δ / 2) * α) - Real.sin ((x₀ - δ / 2) * α) =
        2 * Real.sin (α * δ / 2) * Real.cos (x₀ * α) by
        rw [show (x₀ + δ / 2) * α = x₀ * α + α * δ / 2 by ring,
          show (x₀ - δ / 2) * α = x₀ * α - α * δ / 2 by ring, Real.sin_add, Real.sin_sub]; ring]
    by_cases hδ : δ = 0
    · subst hδ; simp [Approximation.normSinc_zero]
    · rw [Approximation.normSinc_of_ne_zero (div_ne_zero (mul_ne_zero hα hδ) (by positivity)),
        show Real.pi * (α * δ / (2 * Real.pi)) = α * δ / 2 by field_simp [Real.pi_ne_zero]]
      field_simp [hα, hδ]
/-- **Exact Closed-Form Basis Autocorrelation of `symrect`.** -/
theorem basisAutocorr_symrect {Δ ωc δ : ℝ} (hδ : 0 < δ) (hωc : δ / 2 ≤ ωc)
    (hub : ωc + δ / 2 ≤ Real.pi / Δ) (τ : ℤ) :
    basisAutocorr Δ (fun ω : ℝ ↦ symrect ω ωc δ) τ =
      (δ / Real.pi) * Approximation.normSinc ((τ : ℝ) * Δ * δ / (2 * Real.pi)) *
        Real.cos (ωc * (τ : ℝ) * Δ) := by
  rw [basisAutocorr_apply, (intervalIntegrable_and_integral_symrect_mul hδ hωc hub
    (g := fun ω : ℝ ↦ Real.cos (ω * (τ : ℝ) * Δ)) (by fun_prop)).2]
  simp_rw [mul_assoc _ (τ : ℝ) Δ]
  rw [intervalIntegral_cos_centered ωc δ ((τ : ℝ) * Δ),
    intervalIntegral_cos_centered (-ωc) δ ((τ : ℝ) * Δ),
    show -ωc * ((τ : ℝ) * Δ) = -(ωc * ((τ : ℝ) * Δ)) by ring, Real.cos_neg]
  field_simp [Real.pi_ne_zero]; ring
/-- Printed formula $\delta^{-1} \mathrm{sinc}(\tau \delta) \cos(\omega^{\mathrm{c}} \tau)$. -/
noncomputable def printedSincAutocorr (ωc δ : ℝ) (τ : ℤ) : ℝ :=
  δ⁻¹ * Approximation.normSinc ((τ : ℝ) * δ) * Real.cos (ωc * (τ : ℝ))
/-- Function-level definitional equality for `printedSincAutocorr`. -/
lemma printedSincAutocorr_def (ωc δ : ℝ) : printedSincAutocorr ωc δ =
    fun τ : ℤ ↦ δ⁻¹ * Approximation.normSinc ((τ : ℝ) * δ) * Real.cos (ωc * (τ : ℝ)) := by rfl
/-- Pointwise evaluation of `printedSincAutocorr`. -/
@[simp, grind =] lemma printedSincAutocorr_apply (ωc δ : ℝ) (τ : ℤ) :
    printedSincAutocorr ωc δ τ =
      δ⁻¹ * Approximation.normSinc ((τ : ℝ) * δ) * Real.cos (ωc * (τ : ℝ)) := by rfl
/-- **Concrete Discrepancy Witness for the Printed Sinc Autocorrelation Formula.** -/
theorem basisAutocorr_symrect_ne_printedSincAutocorr :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) / 2 ≤ 1 ∧ (1 : ℝ) + 1 / 2 ≤ Real.pi / 1 ∧
      basisAutocorr 1 (fun ω : ℝ ↦ symrect ω 1 1) 0 = 1 / Real.pi ∧
      printedSincAutocorr 1 1 0 = 1 ∧
      basisAutocorr 1 (fun ω : ℝ ↦ symrect ω 1 1) 0 ≠ printedSincAutocorr 1 1 0 := by
  have hub : (1 : ℝ) + 1 / 2 ≤ Real.pi / 1 := by linarith [Real.two_le_pi]
  have htrue : basisAutocorr 1 (fun ω : ℝ ↦ symrect ω 1 1) 0 = 1 / Real.pi := by
    rw [basisAutocorr_symrect zero_lt_one (by norm_num) hub 0]; simp
  have hprint : printedSincAutocorr 1 1 0 = 1 := by
    simp [printedSincAutocorr_apply]
  exact ⟨zero_lt_one, zero_lt_one, by norm_num, hub, htrue, hprint, by
    rw [htrue, hprint]; exact ne_of_lt ((div_lt_one (by positivity)).mpr
      (by linarith [Real.two_le_pi]))⟩
end RiemannAndSinc

end Papers.arxiv_2312_13643
