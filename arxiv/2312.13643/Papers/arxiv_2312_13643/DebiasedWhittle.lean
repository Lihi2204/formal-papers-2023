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

public import Papers.arxiv_2312_13643.Periodogram

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Expected Tapered Periodograms, Asymptotic Unbiasedness, and Debiased Whittle Likelihood

Expected tapered periodogram FFT lag-sum formulas, spectral-window convolution, asymptotic
unbiasedness of the untapered periodogram (`tendsto_integral_rawPeriodogram`), nonnegativity of
the power spectral density (`spectralDensity_nonneg`), and the discretized Whittle and debiased
Whittle pseudolikelihoods (Sections 2.1–2.2, Equations (5)–(7)) from Lachlan C. Astfalck, Adam M.
Sykulski, and Edward J. Cripps, *Debiasing Welch's Method for Spectral Density Estimation*
(`arXiv:2312.13643v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2312.13643».expectedTaperedPeriodogramFFT`,
  `Papers.«arxiv-2312.13643».expectedTaperedPeriodogramFFT_eq_re`,
  `Papers.«arxiv-2312.13643».IsFourthOrderStationary.integrable_taperedPeriodogram`,
  `Papers.«arxiv-2312.13643».integral_taperedPeriodogram_eq_expectedTaperedPeriodogramFFT`,
  `Papers.«arxiv-2312.13643».expectedTaperedPeriodogramFFT_eq_conv_spectralWindow`,
  `Papers.«arxiv-2312.13643».integral_taperedPeriodogram_eq_conv_spectralWindow`,
  `Papers.«arxiv-2312.13643».integral_rawPeriodogram_eq_conv_fejerKernel`.
- `Papers.«arxiv-2312.13643».expectedTaperedPeriodogramFFT_uniformTaper_eq_tsum`,
  `Papers.«arxiv-2312.13643».tendsto_expectedTaperedPeriodogramFFT_uniformTaper`,
  `Papers.«arxiv-2312.13643».tendsto_integral_rawPeriodogram`,
  `Papers.«arxiv-2312.13643».spectralDensity_nonneg`.
- `Papers.«arxiv-2312.13643».fourierFreqIndexSet`,
  `Papers.«arxiv-2312.13643».fourierFreq`,
  `Papers.«arxiv-2312.13643».whittleLogLikelihood`,
  `Papers.«arxiv-2312.13643».debiasedWhittleLogLikelihood`,
  `Papers.«arxiv-2312.13643».integral_debiasedWhittleLogLikelihood_eq`,
  `Papers.«arxiv-2312.13643».integral_debiasedWhittleLogLikelihood_le_true`.

## Source correspondence

Corresponds to `arxiv.tex`, Section 2.1 (lines 92–97, asymptotic
unbiasedness of the periodogram) and Section 2.2 (lines 108–123, Equations (5)–(7):
`\label{eqn:whittle}`, `\label{eqn:debiased_whittle}`, `\label{eqn:debiased_fft}`).
-/

public section

open ComplexConjugate Filter Finset MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2312_13643

/-! ### Section 2.2 & 2.1: Expected tapered periodogram FFT, convolution, and Fejér limits -/

section ExpectedPeriodogramAndLimits

/-- The fast Fourier lag-sum representation
$\check{f}_n(\omega; \vartheta)
= 2\Delta \sum_{\tau=0}^{n-1} c_h(\tau) \gamma(\tau) \cos(\omega \tau \Delta)
- \Delta \gamma(0)$ of the expected tapered periodogram. -/
noncomputable def expectedTaperedPeriodogramFFT (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (γ : ℤ → ℝ)
    (ω : ℝ) : ℝ :=
  2 * Δ * (∑ τ ∈ Finset.range n,
    taperAutocorrLag n h τ * γ (τ : ℤ) * Real.cos (ω * (τ : ℝ) * Δ)) - Δ * γ 0

/-- Function-level definitional equality for `expectedTaperedPeriodogramFFT`. -/
lemma expectedTaperedPeriodogramFFT_def (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (γ : ℤ → ℝ) :
    expectedTaperedPeriodogramFFT Δ n h γ = fun ω : ℝ ↦
      2 * Δ * (∑ τ ∈ Finset.range n,
        taperAutocorrLag n h τ * γ (τ : ℤ) * Real.cos (ω * (τ : ℝ) * Δ)) - Δ * γ 0 := by rfl

/-- Pointwise evaluation of `expectedTaperedPeriodogramFFT` at frequency $\omega$. -/
@[simp, grind =]
lemma expectedTaperedPeriodogramFFT_apply (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (γ : ℤ → ℝ) (ω : ℝ) :
    expectedTaperedPeriodogramFFT Δ n h γ ω =
      2 * Δ * (∑ τ ∈ Finset.range n,
        taperAutocorrLag n h τ * γ (τ : ℤ) * Real.cos (ω * (τ : ℝ) * Δ)) - Δ * γ 0 := by rfl

/-- Equivalence of `expectedTaperedPeriodogramFFT` with the complex real-part formula. -/
theorem expectedTaperedPeriodogramFFT_eq_re (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (γ : ℤ → ℝ) (ω : ℝ) :
    expectedTaperedPeriodogramFFT Δ n h γ ω = 2 * Δ *
      (∑ τ ∈ Finset.range n, (taperAutocorrLag n h τ : ℂ) * (γ (τ : ℤ) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ) * (Δ : ℂ))).re - Δ * γ 0 := by
  rw [expectedTaperedPeriodogramFFT_apply, Complex.re_sum]; congr 2
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [show (taperAutocorrLag n h τ : ℂ) * (γ (τ : ℤ) : ℂ) *
      Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ) * (Δ : ℂ)) =
    ((taperAutocorrLag n h τ * γ (τ : ℤ) : ℝ) : ℂ) *
      Complex.exp (((-(ω * (τ : ℝ) * Δ) : ℝ) : ℂ) * Complex.I) by push_cast; ring_nf,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- For a fourth-order stationary process on a finite measure space and $\Delta \ge 0$, the random
variable $\omega' \mapsto I_n(\omega; h)(X(\omega'))$ is $P$-integrable. -/
theorem IsFourthOrderStationary.integrable_taperedPeriodogram {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P] (hX : IsFourthOrderStationary X P)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : ℕ) (h : ℕ → ℝ) (ω : ℝ) :
    Integrable (fun ω' ↦ taperedPeriodogram Δ n h (fun t ↦ X t ω') ω) P := by
  simp_rw [taperedPeriodogram_eq_double_sum hΔ n h _ ω]
  refine Integrable.const_mul (integrable_finsetSum _ fun t₁ _ ↦
    integrable_finsetSum _ fun t₂ _ ↦ ?_) Δ
  exact ((hX.integrable_mul (t₁ : ℤ) (t₂ : ℤ)).const_mul
    (h t₁ * h t₂ * Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ))).congr
    (Eventually.of_forall fun ω' ↦ by ring)

/-- **Double-sum expectation expansion of the tapered periodogram.** -/
theorem integral_taperedPeriodogram_eq_double_sum {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P] (hX : IsFourthOrderStationary X P)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : ℕ) (h : ℕ → ℝ) (ω : ℝ) :
    (∫ ω', taperedPeriodogram Δ n h (fun t ↦ X t ω') ω ∂P) =
      Δ * ∑ t₁ ∈ Finset.range n, ∑ t₂ ∈ Finset.range n,
        h t₁ * h t₂ * processAutocov X P ((t₁ : ℤ) - (t₂ : ℤ)) *
          Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ) := by
  simp_rw [taperedPeriodogram_eq_double_sum hΔ n h _ ω]; rw [integral_const_mul]; congr 1
  have hint_term (t₁ t₂ : ℕ) :
      Integrable (fun ω' ↦ h t₁ * h t₂ * (X (t₁ : ℤ) ω' * X (t₂ : ℤ) ω') *
        Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ)) P :=
    ((hX.integrable_mul (t₁ : ℤ) (t₂ : ℤ)).const_mul
      (h t₁ * h t₂ * Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ))).congr
      (Eventually.of_forall fun ω' ↦ by ring)
  rw [integral_finsetSum _ fun t₁ _ ↦ integrable_finsetSum _ fun t₂ _ ↦ hint_term t₁ t₂]
  refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
  rw [integral_finsetSum _ fun t₂ _ ↦ hint_term t₁ t₂]
  refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
  have hpull : (∫ ω', h t₁ * h t₂ * (X (t₁ : ℤ) ω' * X (t₂ : ℤ) ω') *
      Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ) ∂P) =
    h t₁ * h t₂ * (∫ ω', X (t₁ : ℤ) ω' * X (t₂ : ℤ) ω' ∂P) *
      Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ) := by
    calc (∫ ω', h t₁ * h t₂ * (X (t₁ : ℤ) ω' * X (t₂ : ℤ) ω') *
            Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ) ∂P)
        = ∫ ω', (h t₁ * h t₂ * Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ)) *
            (X (t₁ : ℤ) ω' * X (t₂ : ℤ) ω') ∂P :=
          integral_congr_ae (Eventually.of_forall fun ω' ↦ by ring)
      _ = (h t₁ * h t₂ * Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ)) *
            ∫ ω', X (t₁ : ℤ) ω' * X (t₂ : ℤ) ω' ∂P := integral_const_mul _ _
      _ = h t₁ * h t₂ * (∫ ω', X (t₁ : ℤ) ω' * X (t₂ : ℤ) ω' ∂P) *
            Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ) := by ring
  rw [hpull, hX.integral_mul_eq_processAutocov (t₁ : ℤ) (t₂ : ℤ)]

/-- **Debiased Whittle FFT Identity.** -/
theorem integral_taperedPeriodogram_eq_expectedTaperedPeriodogramFFT {Ω : Type*}
    [MeasurableSpace Ω] {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ) {n : ℕ} {h : ℕ → ℝ}
    (hh : IsUnitTaper n h) (ω : ℝ) :
    (∫ ω', taperedPeriodogram Δ n h (fun t ↦ X t ω') ω ∂P) =
      expectedTaperedPeriodogramFFT Δ n h (processAutocov X P) ω := by
  rw [integral_taperedPeriodogram_eq_double_sum hX hΔ n h ω, expectedTaperedPeriodogramFFT_apply]
  have hcast :
      ∑ t₁ ∈ Finset.range n, ∑ t₂ ∈ Finset.range n,
          h t₁ * h t₂ * processAutocov X P ((t₁ : ℤ) - (t₂ : ℤ)) *
            Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ) =
        ∑ t₁ ∈ Finset.range n, ∑ t₂ ∈ Finset.range n,
          h t₁ * h t₂ * (processAutocov X P ((t₁ : ℤ) - (t₂ : ℤ)) *
            Real.cos (ω * (((t₁ : ℤ) - (t₂ : ℤ) : ℤ) : ℝ) * Δ)) :=
    Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ by push_cast; ring
  rw [hcast, sum_range_mul_range_eq_two_mul_sum_range_sub n h
    (g := fun τ : ℤ ↦ processAutocov X P τ * Real.cos (ω * (τ : ℝ) * Δ)) (fun τ ↦ by
      rw [hX.processAutocov_neg, show ω * ((-τ : ℤ) : ℝ) * Δ = -(ω * (τ : ℝ) * Δ) by
        push_cast; ring, Real.cos_neg]),
    show ∑ t ∈ Finset.range n, h t * h t = 1 by simpa only [← sq] using isUnitTaper_iff.mp hh]
  simp only [← taperAutocorrLag_apply, Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one,
    one_mul, Int.cast_natCast, ← mul_assoc]; ring

/-- **Spectral Window Convolution Identity.** -/
theorem expectedTaperedPeriodogramFFT_eq_conv_spectralWindow {Δ : ℝ} (hΔ : 0 < Δ)
    {n : ℕ} {h : ℕ → ℝ} (hh : IsUnitTaper n h) {γ : ℤ → ℝ}
    (hsym : ∀ τ : ℤ, γ (-τ) = γ τ) (hsum : Summable (fun τ : ℤ ↦ |γ τ|)) (ω : ℝ) :
    expectedTaperedPeriodogramFFT Δ n h γ ω =
      ∫ u in (-Real.pi / Δ)..(Real.pi / Δ),
        spectralDensity Δ γ (ω - u) * spectralWindow Δ n h u := by
  have hf_cont : Continuous (spectralDensity Δ γ) := continuous_spectralDensity Δ hsum
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hcont_term (τ : ℤ) :
      Continuous (fun u : ℝ ↦ spectralDensity Δ γ (ω - u) * Real.cos (u * (τ : ℝ) * Δ)) :=
    (hf_cont.comp (continuous_const.sub continuous_id)).mul
      (Real.continuous_cos.comp ((continuous_id.mul continuous_const).mul continuous_const))
  have hexp : (fun u : ℝ ↦ spectralDensity Δ γ (ω - u) * spectralWindow Δ n h u) =
      fun u : ℝ ↦ (Δ / (2 * Real.pi)) *
        (2 * (∑ τ ∈ Finset.range n, taperAutocorrLag n h τ *
            (spectralDensity Δ γ (ω - u) * Real.cos (u * ((τ : ℤ) : ℝ) * Δ))) -
          taperAutocorrLag n h 0 *
            (spectralDensity Δ γ (ω - u) * Real.cos (u * ((0 : ℤ) : ℝ) * Δ))) := by
    ext u; rw [spectralWindow_eq_sum_taperAutocorrLag]
    simp only [Int.cast_natCast, Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one]
    have hsum_mul : spectralDensity Δ γ (ω - u) *
        ∑ τ ∈ Finset.range n, taperAutocorrLag n h τ * Real.cos (u * (τ : ℝ) * Δ) =
      ∑ τ ∈ Finset.range n, taperAutocorrLag n h τ *
        (spectralDensity Δ γ (ω - u) * Real.cos (u * (τ : ℝ) * Δ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ ↦ by ring
    calc spectralDensity Δ γ (ω - u) * ((Δ / (2 * Real.pi)) *
            (2 * ∑ τ ∈ Finset.range n, taperAutocorrLag n h τ * Real.cos (u * (τ : ℝ) * Δ) -
              taperAutocorrLag n h 0))
        = (Δ / (2 * Real.pi)) *
            (2 * (spectralDensity Δ γ (ω - u) *
                ∑ τ ∈ Finset.range n, taperAutocorrLag n h τ * Real.cos (u * (τ : ℝ) * Δ)) -
              taperAutocorrLag n h 0 * spectralDensity Δ γ (ω - u)) := by ring
      _ = _ := by rw [hsum_mul]
  have hint_term (τ : ℕ) : IntervalIntegrable
      (fun u : ℝ ↦ taperAutocorrLag n h τ *
        (spectralDensity Δ γ (ω - u) * Real.cos (u * ((τ : ℤ) : ℝ) * Δ)))
      volume (-Real.pi / Δ) (Real.pi / Δ) :=
    (continuous_const.mul (hcont_term (τ : ℤ))).intervalIntegrable _ _
  have hint_sum : IntervalIntegrable
      (fun u : ℝ ↦ 2 * ∑ τ ∈ Finset.range n, taperAutocorrLag n h τ *
        (spectralDensity Δ γ (ω - u) * Real.cos (u * ((τ : ℤ) : ℝ) * Δ)))
      volume (-Real.pi / Δ) (Real.pi / Δ) := by
    simpa only [Finset.sum_apply] using
      (IntervalIntegrable.sum (Finset.range n) fun τ _ ↦ hint_term τ).const_mul 2
  have hint_zero : IntervalIntegrable
      (fun u : ℝ ↦ taperAutocorrLag n h 0 *
        (spectralDensity Δ γ (ω - u) * Real.cos (u * ((0 : ℤ) : ℝ) * Δ)))
      volume (-Real.pi / Δ) (Real.pi / Δ) :=
    (continuous_const.mul (hcont_term 0)).intervalIntegrable _ _
  rw [hexp, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hint_sum hint_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun τ _ ↦ hint_term τ,
    intervalIntegral.integral_const_mul, integral_spectralDensity_sub_mul_cos hΔ hsym hsum ω 0,
    taperAutocorrLag_zero_of_isUnitTaper hh]
  have hsum_eq :
      ∑ τ ∈ Finset.range n, (∫ u in (-Real.pi / Δ)..(Real.pi / Δ), taperAutocorrLag n h τ *
        (spectralDensity Δ γ (ω - u) * Real.cos (u * ((τ : ℤ) : ℝ) * Δ))) =
      (2 * Real.pi) * ∑ τ ∈ Finset.range n,
        taperAutocorrLag n h τ * γ (τ : ℤ) * Real.cos (ω * (τ : ℝ) * Δ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      integral_spectralDensity_sub_mul_cos hΔ hsym hsum ω (τ : ℤ), Int.cast_natCast]; ring
  rw [hsum_eq, expectedTaperedPeriodogramFFT_apply]
  simp only [Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one, one_mul]; field_simp [hpi]

/-- **Expected Tapered Periodogram as Spectral Window Convolution.** -/
theorem integral_taperedPeriodogram_eq_conv_spectralWindow {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P] (hX : IsFourthOrderStationary X P)
    {Δ : ℝ} (hΔ : 0 < Δ) {n : ℕ} {h : ℕ → ℝ} (hh : IsUnitTaper n h)
    (hsum : Summable (fun τ : ℤ ↦ |processAutocov X P τ|)) (ω : ℝ) :
    (∫ ω', taperedPeriodogram Δ n h (fun t ↦ X t ω') ω ∂P) =
      ∫ u in (-Real.pi / Δ)..(Real.pi / Δ),
        spectralDensity Δ (processAutocov X P) (ω - u) * spectralWindow Δ n h u := by
  rw [integral_taperedPeriodogram_eq_expectedTaperedPeriodogramFFT hX hΔ.le hh ω,
    expectedTaperedPeriodogramFFT_eq_conv_spectralWindow hΔ hh hX.processAutocov_neg hsum ω]

/-- **Expected Untapered Periodogram as Fejér Kernel Convolution.** -/
theorem integral_rawPeriodogram_eq_conv_fejerKernel {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P] (hX : IsFourthOrderStationary X P)
    {Δ : ℝ} (hΔ : 0 < Δ) {n : ℕ} (hn : 0 < n)
    (hsum : Summable (fun τ : ℤ ↦ |processAutocov X P τ|)) (ω : ℝ) :
    (∫ ω', rawPeriodogram Δ n (fun t ↦ X t ω') ω ∂P) =
      ∫ u in (-Real.pi / Δ)..(Real.pi / Δ),
        spectralDensity Δ (processAutocov X P) (ω - u) * fejerKernel Δ n u := by
  simp_rw [← taperedPeriodogram_uniformTaper, ← spectralWindow_uniformTaper]
  exact integral_taperedPeriodogram_eq_conv_spectralWindow hX hΔ (isUnitTaper_uniformTaper hn)
    hsum ω

/-- **Two-sided Bartlett-weighted lag-series identity for the untapered expected periodogram.**
For $n > 0$ and an even autocovariance sequence $\gamma(-\tau) = \gamma(\tau)$,
$\check{f}_n(\omega; h^{\mathrm{unif}}) = \Delta \sum_{\tau \in \mathbb{Z}} \max(0, 1 -
|\tau| / n) \gamma(\tau) \cos(\omega \tau \Delta)$. -/
theorem expectedTaperedPeriodogramFFT_uniformTaper_eq_tsum (Δ : ℝ) {n : ℕ} (hn : 0 < n)
    {γ : ℤ → ℝ} (hsym : ∀ τ : ℤ, γ (-τ) = γ τ) (ω : ℝ) :
    expectedTaperedPeriodogramFFT Δ n (uniformTaper n) γ ω =
      Δ * ∑' τ : ℤ,
        max 0 (1 - |(τ : ℝ)| / (n : ℝ)) * γ τ * Real.cos (ω * (τ : ℝ) * Δ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let S : Finset ℤ := Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1)
  let φ : ℤ → ℝ := fun τ ↦
    max 0 (1 - |(τ : ℝ)| / (n : ℝ)) * γ τ * Real.cos (ω * (τ : ℝ) * Δ)
  have htsum : (∑' τ : ℤ, φ τ) = ∑ τ ∈ S, φ τ := by
    refine tsum_eq_sum fun τ hτ ↦ ?_
    simp only [S, mem_Icc, not_and, not_le] at hτ
    have hge_int : (n : ℤ) ≤ |τ| := by rw [le_abs]; omega
    have hge : (n : ℝ) ≤ |(τ : ℝ)| := by exact_mod_cast hge_int
    have hle0 : 1 - |(τ : ℝ)| / (n : ℝ) ≤ 0 := sub_nonpos.mpr ((one_le_div hn_pos).mpr hge)
    dsimp only [φ]; rw [max_eq_left hle0, zero_mul, zero_mul]
  have hφ_eq (τ : ℤ) (hτ : τ ∈ S) :
      φ τ = taperAutocorrLag n (uniformTaper n) τ.natAbs * γ τ *
        Real.cos (ω * (τ : ℝ) * Δ) := by
    simp only [S, mem_Icc] at hτ
    have hle_n : τ.natAbs ≤ n := by omega
    have hle_real : |(τ : ℝ)| ≤ (n : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast hle_n
    have hw_nn : 0 ≤ 1 - |(τ : ℝ)| / (n : ℝ) :=
      sub_nonneg.mpr ((div_le_one hn_pos).mpr hle_real)
    have habs_cast : |(τ : ℝ)| = (τ.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    dsimp only [φ]
    rw [max_eq_right hw_nn, habs_cast, taperAutocorrLag_uniformTaper hn hle_n]
  have hφ_even (τ : ℤ) : φ (-τ) = φ τ := by
    dsimp only [φ]
    rw [Int.cast_neg, abs_neg, hsym τ,
      show ω * -(τ : ℝ) * Δ = -(ω * (τ : ℝ) * Δ) by ring, Real.cos_neg]
  have hdisj :
      Disjoint (Finset.Icc (-((n : ℤ) - 1)) (-1)) (Finset.Icc (0 : ℤ) ((n : ℤ) - 1)) := by
    simp only [Finset.disjoint_left, mem_Icc]; omega
  have hunion : S = Finset.Icc (-((n : ℤ) - 1)) (-1) ∪ Finset.Icc (0 : ℤ) ((n : ℤ) - 1) := by
    ext τ; simp only [S, mem_Icc, mem_union]; omega
  let F : ℕ → ℝ := fun k ↦
    taperAutocorrLag n (uniformTaper n) k * γ (k : ℤ) * Real.cos (ω * (k : ℝ) * Δ)
  have hpos : ∑ τ ∈ Finset.Icc (0 : ℤ) ((n : ℤ) - 1), φ τ = ∑ k ∈ Finset.range n, F k := by
    symm
    refine Finset.sum_bij (fun k _ ↦ (k : ℤ)) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun τ hτ ↦ ⟨τ.natAbs, ?_, by simp only [mem_Icc] at hτ; omega⟩) (fun k hk ↦ ?_)
    · simp only [mem_range, mem_Icc] at hk ⊢; omega
    · simp only [mem_Icc, mem_range] at hτ ⊢; omega
    · have hkS : (k : ℤ) ∈ S := by simp only [S, mem_Icc, mem_range] at hk ⊢; omega
      rw [hφ_eq (k : ℤ) hkS, Int.natAbs_natCast]; dsimp only [F]; simp
  have hneg : ∑ τ ∈ Finset.Icc (-((n : ℤ) - 1)) (-1), φ τ =
      (∑ k ∈ Finset.range n, F k) - F 0 := by
    have hbij : ∑ τ ∈ Finset.Icc (-((n : ℤ) - 1)) (-1), φ τ =
        ∑ k ∈ Finset.Ico 1 n, F k := by
      symm
      refine Finset.sum_bij (fun k _ ↦ -(k : ℤ)) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun τ hτ ↦ ⟨τ.natAbs, ?_, by simp only [mem_Icc] at hτ; omega⟩) (fun k hk ↦ ?_)
      · simp only [mem_Ico, mem_Icc] at hk ⊢; omega
      · simp only [mem_Icc, mem_Ico] at hτ ⊢; omega
      · have hkS : (k : ℤ) ∈ S := by simp only [S, mem_Icc, mem_Ico] at hk ⊢; omega
        rw [hφ_even (k : ℤ), hφ_eq (k : ℤ) hkS, Int.natAbs_natCast]; dsimp only [F]; simp
    rw [hbij]
    rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ' F m, Nat.succ_sub_one,
      add_sub_cancel_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [add_comm 1 k]
  have hF0 : F 0 = γ 0 := by
    dsimp only [F]
    rw [taperAutocorrLag_zero_of_isUnitTaper (isUnitTaper_uniformTaper hn)]
    simp
  rw [htsum, hunion, Finset.sum_union hdisj, hneg, hpos, hF0, expectedTaperedPeriodogramFFT_apply]
  dsimp only [F]; ring

/-- **Asymptotic Unbiasedness of the Expected Untapered Periodogram.** For an even absolutely
summable autocovariance $\gamma$ and any frequency $\omega \in \mathbb{R}$,
$\check{f}_n(\omega; h^{\mathrm{unif}}) \to f(\omega)$ as $n \to \infty$. -/
theorem tendsto_expectedTaperedPeriodogramFFT_uniformTaper (Δ : ℝ) {γ : ℤ → ℝ}
    (hsym : ∀ τ : ℤ, γ (-τ) = γ τ) (hγ : Summable (fun τ : ℤ ↦ |γ τ|)) (ω : ℝ) :
    Tendsto (fun n : ℕ ↦ expectedTaperedPeriodogramFFT Δ n (uniformTaper n) γ ω)
      atTop (nhds (spectralDensity Δ γ ω)) := by
  let F : ℕ → ℤ → ℝ := fun n τ ↦
    if 0 < n then max 0 (1 - |(τ : ℝ)| / (n : ℝ)) * γ τ * Real.cos (ω * (τ : ℝ) * Δ) else 0
  have hF_lim (τ : ℤ) :
      Tendsto (fun n : ℕ ↦ F n τ) atTop (nhds (γ τ * Real.cos (ω * (τ : ℝ) * Δ))) := by
    have hw_lim : Tendsto (fun n : ℕ ↦ max (0 : ℝ) (1 - |(τ : ℝ)| / (n : ℝ))) atTop (nhds 1) := by
      have hsub : Tendsto (fun n : ℕ ↦ 1 - |(τ : ℝ)| * (n : ℝ)⁻¹) atTop
          (nhds (1 - |(τ : ℝ)| * 0)) :=
        tendsto_const_nhds.sub
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul |(τ : ℝ)|)
      have hmax := (tendsto_const_nhds (x := (0 : ℝ))).max hsub
      simpa only [mul_zero, sub_zero, max_eq_right zero_le_one, div_eq_mul_inv] using hmax
    have hterm := (hw_lim.mul_const (γ τ)).mul_const (Real.cos (ω * (τ : ℝ) * Δ))
    simp only [one_mul] at hterm
    refine hterm.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    dsimp only [F]; simp [hn]
  have hF_bound : ∀ᶠ n : ℕ in atTop, ∀ τ : ℤ, ‖F n τ‖ ≤ |γ τ| := by
    refine Eventually.of_forall fun n τ ↦ ?_
    dsimp only [F]
    split_ifs with hn
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_max_left 0 _)]
      have hw : max (0 : ℝ) (1 - |(τ : ℝ)| / (n : ℝ)) ≤ 1 :=
        max_le zero_le_one (sub_le_self 1 (by positivity))
      have h1 : max (0 : ℝ) (1 - |(τ : ℝ)| / (n : ℝ)) * |γ τ| ≤ |γ τ| :=
        (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans_eq (one_mul _)
      exact (mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) (abs_nonneg _)).trans_eq
        (mul_one _)
    · rw [norm_zero]; exact abs_nonneg _
  have htannery := (tendsto_tsum_of_dominated_convergence hγ hF_lim hF_bound).const_mul Δ
  rw [← spectralDensity_apply] at htannery
  refine htannery.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  dsimp only
  rw [expectedTaperedPeriodogramFFT_uniformTaper_eq_tsum Δ hn hsym ω]
  congr 1; exact tsum_congr fun τ ↦ by dsimp only [F]; simp [hn]

/-- **Asymptotic Unbiasedness of the Untapered Periodogram.** For a fourth-order stationary
process on a finite measure space with $\Delta \ge 0$ and absolutely summable autocovariance,
$\mathbb{E}[I_n(\omega)] \to f(\omega)$ as $n \to \infty$. -/
theorem tendsto_integral_rawPeriodogram {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    {P : Measure Ω} [IsFiniteMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|)) (ω : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ ω', rawPeriodogram Δ n (fun t ↦ X t ω') ω ∂P)
      atTop (nhds (spectralDensity Δ (processAutocov X P) ω)) := by
  refine (tendsto_expectedTaperedPeriodogramFFT_uniformTaper Δ hX.processAutocov_neg hγ ω).congr'
    ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  simp_rw [← taperedPeriodogram_uniformTaper]
  exact (integral_taperedPeriodogram_eq_expectedTaperedPeriodogramFFT hX hΔ
    (isUnitTaper_uniformTaper hn) ω).symm

/-- **Nonnegativity of the Power Spectral Density.** For any fourth-order stationary process on a
finite measure space with $\Delta \ge 0$ and absolutely summable autocovariance, $0 \le f(\omega)$
for every $\omega \in \mathbb{R}$. -/
theorem spectralDensity_nonneg {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|)) (ω : ℝ) :
    0 ≤ spectralDensity Δ (processAutocov X P) ω := by
  refine ge_of_tendsto (tendsto_integral_rawPeriodogram hX hΔ hγ ω) ?_
  exact Eventually.of_forall fun n ↦
    integral_nonneg fun ω' ↦ rawPeriodogram_nonneg Δ n (fun t ↦ X t ω') ω

end ExpectedPeriodogramAndLimits

/-! ### Section 2.2: Whittle and debiased Whittle pseudolikelihoods (Equations (5)–(6)) -/

section WhittleLikelihood

/-- The integer index set $\{-\lfloor n / 2 \rfloor, \dots, \lceil n / 2 \rceil - 1\}$ of Fourier
frequencies for a sample of length $n$. -/
def fourierFreqIndexSet (n : ℕ) : Finset ℤ := Finset.Ico (-((n : ℤ) / 2)) (((n : ℤ) + 1) / 2)

/-- Definitional equality for `fourierFreqIndexSet`. -/
lemma fourierFreqIndexSet_def (n : ℕ) :
    fourierFreqIndexSet n = Finset.Ico (-((n : ℤ) / 2)) (((n : ℤ) + 1) / 2) := by rfl

/-- The $k$-th Fourier angular frequency $\omega_k = \frac{2\pi k}{\Delta n}$. -/
noncomputable def fourierFreq (Δ : ℝ) (n : ℕ) (k : ℤ) : ℝ :=
  2 * Real.pi * (k : ℝ) / (Δ * (n : ℝ))

/-- Function-level definitional equality for `fourierFreq`. -/
lemma fourierFreq_def (Δ : ℝ) (n : ℕ) :
    fourierFreq Δ n = fun k : ℤ ↦ 2 * Real.pi * (k : ℝ) / (Δ * (n : ℝ)) := by rfl

/-- Pointwise evaluation of `fourierFreq` at index $k$. -/
@[simp, grind =]
lemma fourierFreq_apply (Δ : ℝ) (n : ℕ) (k : ℤ) :
    fourierFreq Δ n k = 2 * Real.pi * (k : ℝ) / (Δ * (n : ℝ)) := by rfl

/-- The discretized Whittle log-likelihood. -/
noncomputable def whittleLogLikelihood (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ)
    (f_param : ℝ → ℝ) : ℝ :=
  -∑ k ∈ fourierFreqIndexSet n,
    (Real.log (f_param (fourierFreq Δ n k)) +
      taperedPeriodogram Δ n h x (fourierFreq Δ n k) / f_param (fourierFreq Δ n k))

/-- Function-level definitional equality for `whittleLogLikelihood`. -/
lemma whittleLogLikelihood_def (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ) :
    whittleLogLikelihood Δ n h x = fun f_param : ℝ → ℝ ↦ -∑ k ∈ fourierFreqIndexSet n,
      (Real.log (f_param (fourierFreq Δ n k)) +
        taperedPeriodogram Δ n h x (fourierFreq Δ n k) / f_param (fourierFreq Δ n k)) := by rfl

/-- Pointwise evaluation of `whittleLogLikelihood`. -/
@[simp, grind =]
lemma whittleLogLikelihood_apply (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ) (f_param : ℝ → ℝ) :
    whittleLogLikelihood Δ n h x f_param = -∑ k ∈ fourierFreqIndexSet n,
      (Real.log (f_param (fourierFreq Δ n k)) +
        taperedPeriodogram Δ n h x (fourierFreq Δ n k) / f_param (fourierFreq Δ n k)) := by rfl

/-- The debiased Whittle pseudolikelihood. -/
noncomputable def debiasedWhittleLogLikelihood (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ)
    (γ_param : ℤ → ℝ) : ℝ :=
  whittleLogLikelihood Δ n h x (expectedTaperedPeriodogramFFT Δ n h γ_param)

/-- Function-level definitional equality for `debiasedWhittleLogLikelihood`. -/
lemma debiasedWhittleLogLikelihood_def (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ) :
    debiasedWhittleLogLikelihood Δ n h x = fun γ_param : ℤ → ℝ ↦
      whittleLogLikelihood Δ n h x (expectedTaperedPeriodogramFFT Δ n h γ_param) := by rfl

/-- Pointwise evaluation of `debiasedWhittleLogLikelihood`. -/
@[simp, grind =]
lemma debiasedWhittleLogLikelihood_apply (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ)
    (γ_param : ℤ → ℝ) :
    debiasedWhittleLogLikelihood Δ n h x γ_param =
      whittleLogLikelihood Δ n h x (expectedTaperedPeriodogramFFT Δ n h γ_param) := by rfl

/-- Population expectation of the debiased Whittle pseudolikelihood. -/
theorem integral_debiasedWhittleLogLikelihood_eq {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) {n : ℕ} {h : ℕ → ℝ} (hh : IsUnitTaper n h) (γ_param : ℤ → ℝ) :
    (∫ ω', debiasedWhittleLogLikelihood Δ n h (fun t ↦ X t ω') γ_param ∂P) =
      -∑ k ∈ fourierFreqIndexSet n,
        (Real.log (expectedTaperedPeriodogramFFT Δ n h γ_param (fourierFreq Δ n k)) +
          expectedTaperedPeriodogramFFT Δ n h (processAutocov X P) (fourierFreq Δ n k) /
            expectedTaperedPeriodogramFFT Δ n h γ_param (fourierFreq Δ n k)) := by
  simp_rw [debiasedWhittleLogLikelihood_apply, whittleLogLikelihood_apply]
  rw [integral_neg]; congr 1
  have hint (k : ℤ) : Integrable
      (fun ω' ↦ Real.log (expectedTaperedPeriodogramFFT Δ n h γ_param (fourierFreq Δ n k)) +
        taperedPeriodogram Δ n h (fun t ↦ X t ω') (fourierFreq Δ n k) /
          expectedTaperedPeriodogramFFT Δ n h γ_param (fourierFreq Δ n k)) P :=
    (integrable_const _).add
      ((hX.integrable_taperedPeriodogram hΔ n h (fourierFreq Δ n k)).div_const _)
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_add (integrable_const _)
    ((hX.integrable_taperedPeriodogram hΔ n h (fourierFreq Δ n k)).div_const _),
    integral_const, probReal_univ, one_smul, integral_div,
    integral_taperedPeriodogram_eq_expectedTaperedPeriodogramFFT hX hΔ hh (fourierFreq Δ n k)]

/-- **Population optimality of the debiased Whittle pseudolikelihood.** -/
theorem integral_debiasedWhittleLogLikelihood_le_true {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) {n : ℕ} {h : ℕ → ℝ} (hh : IsUnitTaper n h) {γ_param : ℤ → ℝ}
    (hpos_true : ∀ k ∈ fourierFreqIndexSet n,
      0 < expectedTaperedPeriodogramFFT Δ n h (processAutocov X P) (fourierFreq Δ n k))
    (hpos_param : ∀ k ∈ fourierFreqIndexSet n,
      0 < expectedTaperedPeriodogramFFT Δ n h γ_param (fourierFreq Δ n k)) :
    (∫ ω', debiasedWhittleLogLikelihood Δ n h (fun t ↦ X t ω') γ_param ∂P) ≤
      ∫ ω', debiasedWhittleLogLikelihood Δ n h (fun t ↦ X t ω') (processAutocov X P) ∂P := by
  rw [integral_debiasedWhittleLogLikelihood_eq hX hΔ hh γ_param,
    integral_debiasedWhittleLogLikelihood_eq hX hΔ hh (processAutocov X P), neg_le_neg_iff]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  let f₀ := expectedTaperedPeriodogramFFT Δ n h (processAutocov X P) (fourierFreq Δ n k)
  let f₁ := expectedTaperedPeriodogramFFT Δ n h γ_param (fourierFreq Δ n k)
  change Real.log f₀ + f₀ / f₀ ≤ Real.log f₁ + f₀ / f₁
  have hf₀ : 0 < f₀ := hpos_true k hk
  have hf₁ : 0 < f₁ := hpos_param k hk
  have hlog_div : Real.log f₀ - Real.log f₁ ≤ f₀ / f₁ - 1 := by
    rw [← Real.log_div hf₀.ne' hf₁.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hf₀ hf₁)
  rw [div_self hf₀.ne']; linarith

end WhittleLikelihood

end Papers.arxiv_2312_13643
