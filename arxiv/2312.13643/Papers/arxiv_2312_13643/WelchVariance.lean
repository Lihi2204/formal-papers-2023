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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Welch's Spectral Density Estimator: Finite-Sample Variance and Taper Families

Welch's overlapping block periodogram estimator, finite-sample moments, `IsBigOInProb`,
`IsBoundedVarTaperFamily` (uniform and Hann tapers), and uniform $O(1/M)$ variance bounds from
Astfalck, Sykulski, and Cripps (`arXiv:2312.13643v1`), under standard Lean axioms.
-/

public section
open ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace Papers.arxiv_2312_13643

/-! ### Shifted blocks, overlap fraction, and Welch's estimator -/
section WelchDefinitions
/-- Time-shifted sample sequence $x^{(m, S)}_t = x_{t + m S}$ for the $m$-th block. -/
def shiftSample (S m : ℕ) (x : ℤ → ℝ) : ℤ → ℝ := fun t ↦ x (t + ((m * S : ℕ) : ℤ))
/-- Definitional equality for `shiftSample`. -/
lemma shiftSample_def (S m : ℕ) (x : ℤ → ℝ) :
    shiftSample S m x = fun t : ℤ ↦ x (t + ((m * S : ℕ) : ℤ)) := by rfl
/-- Pointwise evaluation of `shiftSample`. -/
@[simp, grind =] lemma shiftSample_apply (S m : ℕ) (x : ℤ → ℝ) (t : ℤ) :
    shiftSample S m x t = x (t + ((m * S : ℕ) : ℤ)) := by rfl
/-- At block index $m = 0$, `shiftSample` is the identity. -/
@[grind =] lemma shiftSample_zero (S : ℕ) (x : ℤ → ℝ) : shiftSample S 0 x = x := by ext t; simp
/-- Tapered discrete Fourier transform $J_L^m(\omega; h)$ of the $m$-th block. -/
noncomputable def blockDFT (Δ : ℝ) (L S m : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ) (ω : ℝ) : ℂ :=
  taperedDFT Δ L h (shiftSample S m x) ω
/-- Definitional equality for `blockDFT`. -/
lemma blockDFT_def (Δ : ℝ) (L S m : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ) :
    blockDFT Δ L S m h x = fun ω : ℝ ↦ taperedDFT Δ L h (shiftSample S m x) ω := by rfl
/-- Pointwise evaluation of `blockDFT`. -/
@[simp, grind =] lemma blockDFT_apply (Δ : ℝ) (L S m : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ) (ω : ℝ) :
    blockDFT Δ L S m h x ω = taperedDFT Δ L h (shiftSample S m x) ω := by rfl
/-- Tapered periodogram $I_L^m(\omega; h)$ of the $m$-th block of length $L$ with shift $S$. -/
noncomputable def blockPeriodogram (Δ : ℝ) (L S m : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ) (ω : ℝ) : ℝ :=
  taperedPeriodogram Δ L h (shiftSample S m x) ω
/-- Definitional equality for `blockPeriodogram`. -/
lemma blockPeriodogram_def (Δ : ℝ) (L S m : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ) : blockPeriodogram Δ L S m
    h x = fun ω : ℝ ↦ taperedPeriodogram Δ L h (shiftSample S m x) ω := by rfl
/-- Pointwise evaluation of `blockPeriodogram`. -/
@[simp, grind =] lemma blockPeriodogram_apply (Δ : ℝ) (L S m : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ)
    (ω : ℝ) : blockPeriodogram Δ L S m h x ω = taperedPeriodogram Δ L h (shiftSample S m x) ω :=
  by rfl
/-- At block index $m = 0$, `blockPeriodogram` coincides with `taperedPeriodogram`. -/
@[grind =] theorem blockPeriodogram_zero (Δ : ℝ) (L S : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ) (ω : ℝ) :
    blockPeriodogram Δ L S 0 h x ω = taperedPeriodogram Δ L h x ω := by
  rw [blockPeriodogram_apply, shiftSample_zero]
/-- Nonnegativity of `blockPeriodogram`. -/
theorem blockPeriodogram_nonneg (Δ : ℝ) (L S m : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ) (ω : ℝ) :
    0 ≤ blockPeriodogram Δ L S m h x ω := by
  rw [blockPeriodogram_apply]; exact taperedPeriodogram_nonneg _ _ _ _ _
/-- Double-sum cosine expansion of `blockPeriodogram` for $\Delta \ge 0$. -/
theorem blockPeriodogram_eq_double_sum {Δ : ℝ} (hΔ : 0 ≤ Δ) (L S m : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ)
    (ω : ℝ) : blockPeriodogram Δ L S m h x ω = Δ * ∑ t₁ ∈ range L, ∑ t₂ ∈ range L, h t₁ * h t₂ *
    (x ((t₁ : ℤ) + ((m * S : ℕ) : ℤ)) * x ((t₂ : ℤ) + ((m * S : ℕ) : ℤ))) * Real.cos (ω * ((t₁ :
    ℝ) - (t₂ : ℝ)) * Δ) := by
  rw [blockPeriodogram_apply, taperedPeriodogram_eq_double_sum hΔ L h _ ω]
  simp_rw [shiftSample_apply]
/-- Percentage overlap fraction $p = (L - S) / L$ between consecutive blocks. -/
noncomputable def overlapFraction (L S : ℕ) : ℝ := ((L : ℝ) - (S : ℝ)) / (L : ℝ)
/-- Definitional equality for `overlapFraction`. -/
lemma overlapFraction_def (L : ℕ) :
    overlapFraction L = fun S : ℕ ↦ ((L : ℝ) - (S : ℝ)) / (L : ℝ) := by rfl
/-- Pointwise evaluation of `overlapFraction`. -/
@[simp, grind =] lemma overlapFraction_apply (L S : ℕ) :
    overlapFraction L S = ((L : ℝ) - (S : ℝ)) / (L : ℝ) := by rfl
/-- Block–overlap–sample-length tradeoff identity $L (M (1 - p) + p) = n$. -/
theorem welchSampleLength_eq_overlap_formula {M L S n : ℕ} (hM : 0 < M) (hL : 0 < L)
    (hn : (M - 1) * S + L = n) :
    (L : ℝ) * ((M : ℝ) * (1 - overlapFraction L S) + overlapFraction L S) = (n : ℝ) := by
  have hc : (((M - 1 : ℕ) : ℝ) * (S : ℝ) + (L : ℝ)) = (n : ℝ) := by exact_mod_cast hn
  rw [Nat.cast_sub hM, Nat.cast_one] at hc; rw [overlapFraction_apply]
  field_simp [Nat.cast_ne_zero.mpr hL.ne']; linarith
/-- Welch's spectral density estimator $\frac{1}{M} \sum_{m=0}^{M-1} I_L^m(\omega; h)$. -/
noncomputable def welchEstimator (Δ : ℝ) (M L S : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ) (ω : ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m ∈ range M, blockPeriodogram Δ L S m h x ω
/-- Definitional equality for `welchEstimator`. -/
lemma welchEstimator_def (Δ : ℝ) (M L S : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ) : welchEstimator Δ M L S h x
    = fun ω : ℝ ↦ (M : ℝ)⁻¹ * ∑ m ∈ range M, blockPeriodogram Δ L S m h x ω := by rfl
/-- Pointwise evaluation of `welchEstimator`. -/
@[simp, grind =] lemma welchEstimator_apply (Δ : ℝ) (M L S : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ) (ω : ℝ) :
    welchEstimator Δ M L S h x ω = (M : ℝ)⁻¹ * ∑ m ∈ range M, blockPeriodogram Δ L S m h x ω := by
  rfl
/-- Nonnegativity of `welchEstimator`. -/
theorem welchEstimator_nonneg (Δ : ℝ) (M L S : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ) (ω : ℝ) :
    0 ≤ welchEstimator Δ M L S h x ω := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
  (sum_nonneg fun m _ ↦ blockPeriodogram_nonneg Δ L S m h x ω)
/-- For $M = 1$, `welchEstimator` reduces to `taperedPeriodogram`. -/
@[grind =] theorem welchEstimator_one (Δ : ℝ) (L S : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ) (ω : ℝ) :
    welchEstimator Δ 1 L S h x ω = taperedPeriodogram Δ L h x ω := by
  rw [welchEstimator_apply]; simp
end WelchDefinitions

/-! ### Shift invariance, expectation, and finite-sample variance decomposition -/
section WelchMomentsAndVariance
variable {Ω : Type*} [MeasurableSpace Ω]
/-- Time-shifting by $k \in \mathbb{Z}$ preserves `IsFourthOrderStationary`. -/
theorem IsFourthOrderStationary.shift {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsFourthOrderStationary X P) (k : ℤ) :
    IsFourthOrderStationary (fun t ω' ↦ X (t + k) ω') P := by
  refine isFourthOrderStationary_iff.mpr ⟨fun _ ↦ hX.memLp_four _, fun _ ↦ hX.integral_eq_zero _,
    fun t s ↦ ?_, fun t a b c ↦ ?_⟩
  · rw [hX.integral_mul_eq (t + k) (s + k), hX.integral_mul_eq (t - s + k) (0 + k),
      show (t + k) - (s + k) = (t - s + k) - (0 + k) by omega]
  · rw [show (fun ω' ↦ X (t + k) ω' * X (t + a + k) ω' * X (t + b + k) ω' * X (t + c + k) ω') =
        fun ω' ↦ X (k + t) ω' * X (k + t + a) ω' * X (k + t + b) ω' * X (k + t + c) ω' by
        ext ω'; simp only [add_comm _ k, ← add_assoc],
      show (fun ω' ↦ X (0 + k) ω' * X (a + k) ω' * X (b + k) ω' * X (c + k) ω') =
        fun ω' ↦ X k ω' * X (k + a) ω' * X (k + b) ω' * X (k + c) ω' by
        ext ω'; rw [zero_add, add_comm a k, add_comm b k, add_comm c k],
      hX.integral_mul_four_shift (k + t) a b c, hX.integral_mul_four_shift k a b c]
/-- Time-shifting by $k \in \mathbb{Z}$ preserves `processAutocov`. -/
theorem IsFourthOrderStationary.processAutocov_shift {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsFourthOrderStationary X P) (k τ : ℤ) : processAutocov (fun t ω' ↦ X (t + k) ω') P τ =
    processAutocov X P τ := by
  rw [processAutocov_apply, hX.integral_mul_eq_processAutocov (τ + k) (0 + k)]; congr 1; omega
/-- Time-shifting by $k \in \mathbb{Z}$ preserves `fourthCumulant`. -/
theorem IsFourthOrderStationary.fourthCumulant_shift {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsFourthOrderStationary X P) (k τ₁ τ₂ τ₃ : ℤ) : fourthCumulant (fun t ω' ↦ X (t + k) ω')
    P τ₁ τ₂ τ₃ = fourthCumulant X P τ₁ τ₂ τ₃ := by
  rw [fourthCumulant_apply, fourthCumulant_apply]; simp_rw [hX.processAutocov_shift k]
  rw [show (fun ω' ↦ X (0 + k) ω' * X (τ₁ + k) ω' * X (τ₂ + k) ω' * X (τ₃ + k) ω') = fun ω' ↦ X k
      ω' * X (k + τ₁) ω' * X (k + τ₂) ω' * X (k + τ₃) ω' by
    ext ω'; rw [zero_add, add_comm τ₁ k, add_comm τ₂ k, add_comm τ₃ k],
    hX.integral_mul_four_shift k τ₁ τ₂ τ₃]
/-- Every block periodogram is $P$-integrable on a finite measure space for $\Delta \ge 0$. -/
theorem IsFourthOrderStationary.integrable_blockPeriodogram {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ) (L S m : ℕ)
    (h : ℕ → ℝ) (ω : ℝ) : Integrable (fun ω' ↦ blockPeriodogram Δ L S m h (fun t ↦ X t ω') ω)
    P := by
  simp_rw [blockPeriodogram_apply, shiftSample_def]
  exact (hX.shift ((m * S : ℕ) : ℤ)).integrable_taperedPeriodogram hΔ L h ω
/-- Shift invariance of expected block periodograms. -/
theorem IsFourthOrderStationary.integral_blockPeriodogram_eq {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ) (L S m : ℕ)
    (h : ℕ → ℝ) (ω : ℝ) : (∫ ω', blockPeriodogram Δ L S m h (fun t ↦ X t ω') ω ∂P) = ∫ ω',
    taperedPeriodogram Δ L h (fun t ↦ X t ω') ω ∂P := by
  simp_rw [blockPeriodogram_apply, shiftSample_def, integral_taperedPeriodogram_eq_double_sum
    (hX.shift ((m * S : ℕ) : ℤ)) hΔ L h ω, integral_taperedPeriodogram_eq_double_sum hX hΔ L h ω,
    hX.processAutocov_shift ((m * S : ℕ) : ℤ)]
/-- For $M > 0$, $\mathbb{E}[\bar{I}_L(\omega; h)] = \mathbb{E}[I_L(\omega; h)]$. -/
theorem integral_welchEstimator_eq_integral_taperedPeriodogram {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ) {M : ℕ}
    (hM : 0 < M) (L S : ℕ) (h : ℕ → ℝ) (ω : ℝ) : (∫ ω', welchEstimator Δ M L S h (fun t ↦ X t ω')
    ω ∂P) = ∫ ω', taperedPeriodogram Δ L h (fun t ↦ X t ω') ω ∂P := by
  simp_rw [welchEstimator_apply]; rw [integral_const_mul, integral_finsetSum _ fun m _ ↦
    hX.integrable_blockPeriodogram hΔ L S m h ω]; simp_rw [hX.integral_blockPeriodogram_eq hΔ L S]
  rw [sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hM.ne')]
/-- Expected Welch estimator FFT formula. -/
theorem integral_welchEstimator_eq_expectedTaperedPeriodogramFFT {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ) {M : ℕ}
    (hM : 0 < M) {L : ℕ} (S : ℕ) {h : ℕ → ℝ} (hh : IsUnitTaper L h) (ω : ℝ) : (∫ ω',
    welchEstimator Δ M L S h (fun t ↦ X t ω') ω ∂P) = expectedTaperedPeriodogramFFT Δ L h
    (processAutocov X P) ω := by
  rw [integral_welchEstimator_eq_integral_taperedPeriodogram hX hΔ hM L S h ω,
    integral_taperedPeriodogram_eq_expectedTaperedPeriodogramFFT hX hΔ hh ω]
/-- Expected Welch estimator as spectral-window convolution. -/
theorem integral_welchEstimator_eq_conv_spectralWindow {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 < Δ) {M : ℕ}
    (hM : 0 < M) {L : ℕ} (S : ℕ) {h : ℕ → ℝ} (hh : IsUnitTaper L h) (hsum : Summable (fun τ : ℤ
    ↦ |processAutocov X P τ|)) (ω : ℝ) : (∫ ω', welchEstimator Δ M L S h (fun t ↦ X t ω') ω ∂P) =
    ∫ u in (-Real.pi / Δ)..(Real.pi / Δ), spectralDensity Δ (processAutocov X P) (ω - u) *
    spectralWindow Δ L h u := by
  rw [integral_welchEstimator_eq_integral_taperedPeriodogram hX hΔ.le hM L S h ω,
    integral_taperedPeriodogram_eq_conv_spectralWindow hX hΔ hh hsum ω]
/-- Every tapered periodogram of a fourth-order stationary process belongs to $L^2(P)$. -/
theorem IsFourthOrderStationary.memLp_two_taperedPeriodogram {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ) (L : ℕ) (h : ℕ → ℝ) (ω : ℝ) :
    MemLp (fun ω' ↦ taperedPeriodogram Δ L h (fun t ↦ X t ω') ω) 2 P := by
  simp_rw [taperedPeriodogram_eq_double_sum hΔ L h _ ω, show ∀ (t₁ t₂ : ℕ) (ω' : Ω), h t₁ * h t₂ *
    (X (t₁ : ℤ) ω' * X (t₂ : ℤ) ω') * Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ) = (h t₁ * h t₂ *
    Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ)) * (X (t₁ : ℤ) ω' * X (t₂ : ℤ) ω') by intros; ring]
  exact (memLp_finsetSum (range L) fun t₁ _ ↦ memLp_finsetSum (range L) fun t₂ _ ↦
    (hX.memLp_two_mul (t₁ : ℤ) (t₂ : ℤ)).const_mul _).const_mul Δ
/-- Every block periodogram of a fourth-order stationary process belongs to $L^2(P)$. -/
theorem IsFourthOrderStationary.memLp_two_blockPeriodogram {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ) (L S m : ℕ) (h : ℕ → ℝ) (ω : ℝ) :
    MemLp (fun ω' ↦ blockPeriodogram Δ L S m h (fun t ↦ X t ω') ω) 2 P := by
  simp_rw [blockPeriodogram_apply, shiftSample_def]
  exact (hX.shift ((m * S : ℕ) : ℤ)).memLp_two_taperedPeriodogram hΔ L h ω
/-- Welch's estimator belongs to $L^2(P)$ for a fourth-order stationary process. -/
theorem IsFourthOrderStationary.memLp_two_welchEstimator {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ) (M L S : ℕ) (h : ℕ → ℝ) (ω : ℝ) :
    MemLp (fun ω' ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω) 2 P := by
  simp_rw [welchEstimator_apply]; exact (memLp_finsetSum (range M) fun m _ ↦
    hX.memLp_two_blockPeriodogram hΔ L S m h ω).const_mul (M : ℝ)⁻¹
/-- Cross-block DFT covariance sum at block lag $d = m' - m$. -/
noncomputable def blockCrossCovDFT (Δ : ℝ) (L S : ℕ) (d : ℤ) (h : ℕ → ℝ) (γ : ℤ → ℝ) (ω : ℝ) : ℂ
    := (Δ : ℂ) * ∑ t₁ ∈ range L, ∑ t₂ ∈ range L, (h t₁ : ℂ) * (h t₂ : ℂ) * (γ ((t₁ : ℤ) - (t₂ : ℤ)
  - d * (S : ℤ)) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (((t₁ : ℤ) - (t₂ : ℤ) : ℤ) : ℂ) * (Δ :
  ℂ))
/-- Definitional equality for `blockCrossCovDFT`. -/
lemma blockCrossCovDFT_def (Δ : ℝ) (L S : ℕ) (d : ℤ) (h : ℕ → ℝ) (γ : ℤ → ℝ) : blockCrossCovDFT
    Δ L S d h γ = fun ω : ℝ ↦ (Δ : ℂ) * ∑ t₁ ∈ range L, ∑ t₂ ∈ range L, (h t₁ : ℂ) * (h t₂ : ℂ) *
    (γ ((t₁ : ℤ) - (t₂ : ℤ) - d * (S : ℤ)) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (((t₁ : ℤ)
    - (t₂ : ℤ) : ℤ) : ℂ) * (Δ : ℂ)) := by rfl
/-- Pointwise evaluation of `blockCrossCovDFT`. -/
@[simp, grind =] lemma blockCrossCovDFT_apply (Δ : ℝ) (L S : ℕ) (d : ℤ) (h : ℕ → ℝ) (γ : ℤ → ℝ)
    (ω : ℝ) : blockCrossCovDFT Δ L S d h γ ω = (Δ : ℂ) * ∑ t₁ ∈ range L, ∑ t₂ ∈ range L, (h t₁ :
    ℂ) * (h t₂ : ℂ) * (γ ((t₁ : ℤ) - (t₂ : ℤ) - d * (S : ℤ)) : ℂ) * Complex.exp (-Complex.I * (ω :
    ℂ) * (((t₁ : ℤ) - (t₂ : ℤ) : ℤ) : ℂ) * (Δ : ℂ)) := by rfl
/-- Complementary cross-block DFT covariance sum at block lag $d = m' - m$. -/
noncomputable def blockCompCovDFT (Δ : ℝ) (L S : ℕ) (d : ℤ) (h : ℕ → ℝ) (γ : ℤ → ℝ) (ω : ℝ) : ℂ :=
  (Δ : ℂ) * ∑ t₁ ∈ range L, ∑ t₂ ∈ range L, (h t₁ : ℂ) * (h t₂ : ℂ) * (γ ((t₁ : ℤ) - (t₂ : ℤ) - d
    * (S : ℤ)) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (((t₁ : ℤ) + (t₂ : ℤ) : ℤ) : ℂ) * (Δ :
    ℂ))
/-- Definitional equality for `blockCompCovDFT`. -/
lemma blockCompCovDFT_def (Δ : ℝ) (L S : ℕ) (d : ℤ) (h : ℕ → ℝ) (γ : ℤ → ℝ) : blockCompCovDFT Δ
    L S d h γ = fun ω : ℝ ↦ (Δ : ℂ) * ∑ t₁ ∈ range L, ∑ t₂ ∈ range L, (h t₁ : ℂ) * (h t₂ : ℂ) * (γ
    ((t₁ : ℤ) - (t₂ : ℤ) - d * (S : ℤ)) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (((t₁ : ℤ) +
    (t₂ : ℤ) : ℤ) : ℂ) * (Δ : ℂ)) := by rfl
/-- Pointwise evaluation of `blockCompCovDFT`. -/
@[simp, grind =] lemma blockCompCovDFT_apply (Δ : ℝ) (L S : ℕ) (d : ℤ) (h : ℕ → ℝ) (γ : ℤ → ℝ)
    (ω : ℝ) : blockCompCovDFT Δ L S d h γ ω = (Δ : ℂ) * ∑ t₁ ∈ range L, ∑ t₂ ∈ range L, (h t₁ : ℂ)
    * (h t₂ : ℂ) * (γ ((t₁ : ℤ) - (t₂ : ℤ) - d * (S : ℤ)) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ)
    * (((t₁ : ℤ) + (t₂ : ℤ) : ℤ) : ℂ) * (Δ : ℂ)) := by rfl
/-- Fourth-order cumulant contribution to the cross-block periodogram covariance at lag $d$. -/
noncomputable def blockCumulantCov (Δ : ℝ) (L S : ℕ) (d : ℤ) (h : ℕ → ℝ) (K : ℤ → ℤ → ℤ → ℝ)
    (ω : ℝ) : ℝ := Δ ^ 2 * ∑ t₁ ∈ range L, ∑ t₂ ∈ range L, ∑ t₃ ∈ range L, ∑ t₄ ∈ range L, h t₁ *
  h t₂ * h t₃ * h t₄ * Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ) * Real.cos (ω * ((t₃ : ℝ) - (t₄ :
  ℝ)) * Δ) * K ((t₂ : ℤ) - (t₁ : ℤ)) ((t₃ : ℤ) - (t₁ : ℤ) + d * (S : ℤ)) ((t₄ : ℤ) - (t₁ : ℤ) + d
  * (S : ℤ))
/-- Definitional equality for `blockCumulantCov`. -/
lemma blockCumulantCov_def (Δ : ℝ) (L S : ℕ) (d : ℤ) (h : ℕ → ℝ) (K : ℤ → ℤ → ℤ → ℝ) :
    blockCumulantCov Δ L S d h K = fun ω : ℝ ↦ Δ ^ 2 * ∑ t₁ ∈ range L, ∑ t₂ ∈ range L, ∑ t₃ ∈
    range L, ∑ t₄ ∈ range L, h t₁ * h t₂ * h t₃ * h t₄ * Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ)
    * Real.cos (ω * ((t₃ : ℝ) - (t₄ : ℝ)) * Δ) * K ((t₂ : ℤ) - (t₁ : ℤ)) ((t₃ : ℤ) - (t₁ : ℤ) + d
    * (S : ℤ)) ((t₄ : ℤ) - (t₁ : ℤ) + d * (S : ℤ)) := by rfl
/-- Pointwise evaluation of `blockCumulantCov`. -/
@[simp, grind =] lemma blockCumulantCov_apply (Δ : ℝ) (L S : ℕ) (d : ℤ) (h : ℕ → ℝ) (K : ℤ → ℤ → ℤ
    → ℝ) (ω : ℝ) : blockCumulantCov Δ L S d h K ω = Δ ^ 2 * ∑ t₁ ∈ range L, ∑ t₂ ∈ range L, ∑ t₃ ∈
    range L, ∑ t₄ ∈ range L, h t₁ * h t₂ * h t₃ * h t₄ * Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ)
    * Real.cos (ω * ((t₃ : ℝ) - (t₄ : ℝ)) * Δ) * K ((t₂ : ℤ) - (t₁ : ℤ)) ((t₃ : ℤ) - (t₁ : ℤ) + d
    * (S : ℤ)) ((t₄ : ℤ) - (t₁ : ℤ) + d * (S : ℤ)) := by rfl
/-- Pairwise product covariance decomposition for a fourth-order stationary process. -/
theorem IsFourthOrderStationary.cov_mul_mul_eq {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) (a b c e : ℤ) : cov[fun ω' ↦ X a
    ω' * X b ω', fun ω' ↦ X c ω' * X e ω'; P] = processAutocov X P (a - c) * processAutocov X P (b
    - e) + processAutocov X P (a - e) * processAutocov X P (b - c) + fourthCumulant X P (b - a) (c
    - a) (e - a) := by
  rw [covariance_eq_sub (hX.memLp_two_mul a b) (hX.memLp_two_mul c e)]
  simp only [Pi.mul_apply, ← mul_assoc, hX.integral_mul_four_eq,
    hX.integral_mul_eq_processAutocov]; ring

private lemma norm_sq_double_sum_ofReal_mul_exp (Δ ω : ℝ) (L : ℕ) (w : ℕ → ℕ → ℝ)
    (θ : ℕ → ℕ → ℤ) : ‖(Δ : ℂ) * ∑ a ∈ range L, ∑ c ∈ range L, (w a c : ℂ) * Complex.exp
    (-Complex.I * (ω : ℂ) * ((θ a c : ℤ) : ℂ) * (Δ : ℂ))‖ ^ 2 = Δ ^ 2 * ∑ t₁ ∈ range L, ∑ t₂ ∈
    range L, ∑ t₃ ∈ range L, ∑ t₄ ∈ range L, w t₁ t₃ * w t₂ t₄ * Real.cos (ω * ((θ t₁ t₃ : ℝ) -
    (θ t₂ t₄ : ℝ)) * Δ) := by
  have hsq (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj, Complex.ofReal_re]
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hsq]; congr 1
  simp_rw [map_sum, sum_mul_sum, Complex.re_sum]
  refine sum_congr rfl fun t₁ _ ↦ sum_congr rfl fun t₂ _ ↦ sum_congr rfl fun t₃ _ ↦
    sum_congr rfl fun t₄ _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, show conj (-Complex.I * (ω : ℂ) *
    ((θ t₂ t₄ : ℤ) : ℂ) * (Δ : ℂ)) = Complex.I * (ω : ℂ) * ((θ t₂ t₄ : ℤ) : ℂ) * (Δ : ℂ) by simp,
    mul_mul_mul_comm, ← Complex.exp_add, ← Complex.ofReal_mul, show -Complex.I * (ω : ℂ) *
    ((θ t₁ t₃ : ℤ) : ℂ) * (Δ : ℂ) + Complex.I * (ω : ℂ) * ((θ t₂ t₄ : ℤ) : ℂ) * (Δ : ℂ) =
    ((-(ω * ((θ t₁ t₃ : ℝ) - (θ t₂ t₄ : ℝ)) * Δ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private lemma norm_sq_blockCrossCovDFT_add_norm_sq_blockCompCovDFT (Δ : ℝ) (L S : ℕ) (d : ℤ)
    (h : ℕ → ℝ) (γ : ℤ → ℝ) (ω : ℝ) : ‖blockCrossCovDFT Δ L S d h γ ω‖ ^ 2 +
    ‖blockCompCovDFT Δ L S d h γ ω‖ ^ 2 = Δ ^ 2 * ∑ t₁ ∈ range L, ∑ t₂ ∈ range L, ∑ t₃ ∈ range L,
    ∑ t₄ ∈ range L, h t₁ * h t₂ * h t₃ * h t₄ * Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ) *
    Real.cos (ω * ((t₃ : ℝ) - (t₄ : ℝ)) * Δ) * (γ ((t₁ : ℤ) - (t₃ : ℤ) - d * (S : ℤ)) * γ ((t₂ :
    ℤ) - (t₄ : ℤ) - d * (S : ℤ)) + γ ((t₁ : ℤ) - (t₄ : ℤ) - d * (S : ℤ)) * γ ((t₂ : ℤ) - (t₃ : ℤ)
    - d * (S : ℤ))) := by
  let w (a c : ℕ) := h a * h c * γ ((a : ℤ) - (c : ℤ) - d * (S : ℤ))
  rw [blockCrossCovDFT_apply, blockCompCovDFT_apply]; simp_rw [← Complex.ofReal_mul]
  rw [norm_sq_double_sum_ofReal_mul_exp Δ ω L w (fun a c ↦ (a : ℤ) - c),
    norm_sq_double_sum_ofReal_mul_exp Δ ω L w (fun a c ↦ (a : ℤ) + c), ← mul_add]
  congr 1; simp_rw [← sum_add_distrib]
  refine sum_congr rfl fun t₁ _ ↦ sum_congr rfl fun t₂ _ ↦ ?_
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast]
  have htrig (t₃ t₄ : ℕ) : Real.cos (ω * ((t₁ : ℝ) - t₃ - (t₂ - t₄)) * Δ) + Real.cos (ω * ((t₁ :
      ℝ) + t₃ - (t₂ + t₄)) * Δ) = Real.cos (ω * ((t₁ : ℝ) - t₂) * Δ) * Real.cos (ω * ((t₃ : ℝ) -
      t₄) * Δ) + Real.cos (ω * ((t₁ : ℝ) - t₂) * Δ) * Real.cos (ω * ((t₄ : ℝ) - t₃) * Δ) := by
    rw [show ω * ((t₁ : ℝ) - t₃ - (t₂ - t₄)) * Δ = ω * ((t₁ : ℝ) - t₂) * Δ - ω * ((t₃ : ℝ) - t₄)
        * Δ by ring, show ω * ((t₁ : ℝ) + t₃ - (t₂ + t₄)) * Δ = ω * ((t₁ : ℝ) - t₂) * Δ + ω *
        ((t₃ : ℝ) - t₄) * Δ by ring, Real.cos_sub, Real.cos_add, show ω * ((t₄ : ℝ) - t₃) * Δ =
        -(ω * ((t₃ : ℝ) - t₄) * Δ) by ring, Real.cos_neg]; ring
  simp_rw [← mul_add, htrig, mul_add, sum_add_distrib]
  rw [sum_comm (s := range L) (t := range L) (f := fun t₃ t₄ ↦ w t₁ t₃ * w t₂ t₄ *
    (Real.cos (ω * ((t₁ : ℝ) - t₂) * Δ) * Real.cos (ω * ((t₄ : ℝ) - t₃) * Δ)))]
  simp_rw [← sum_add_distrib]
  exact sum_congr rfl fun t₃ _ ↦ sum_congr rfl fun t₄ _ ↦ by dsimp [w]; ring

/-- Exact fourth-moment Wick–cumulant decomposition of cross-block periodogram covariance. -/
theorem IsFourthOrderStationary.covariance_blockPeriodogram_eq {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ) (L S m m' :
    ℕ) (h : ℕ → ℝ) (ω : ℝ) : cov[fun ω' ↦ blockPeriodogram Δ L S m h (fun t ↦ X t ω') ω, fun ω' ↦
    blockPeriodogram Δ L S m' h (fun t ↦ X t ω') ω; P] = ‖blockCrossCovDFT Δ L S ((m' : ℤ) - (m :
    ℤ)) h (processAutocov X P) ω‖ ^ 2 + ‖blockCompCovDFT Δ L S ((m' : ℤ) - (m : ℤ)) h
    (processAutocov X P) ω‖ ^ 2 + blockCumulantCov Δ L S ((m' : ℤ) - (m : ℤ)) h (fourthCumulant X
    P) ω := by
  rw [norm_sq_blockCrossCovDFT_add_norm_sq_blockCompCovDFT, blockCumulantCov_apply, ← mul_add]
  simp_rw [blockPeriodogram_eq_double_sum hΔ, ← sum_add_distrib]; rw [covariance_const_mul_left,
    covariance_const_mul_right, ← mul_assoc, ← sq]; congr 1
  let c (t₁ t₂ : ℕ) := h t₁ * h t₂ * Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ)
  simp_rw [show ∀ (k t₁ t₂ : ℕ) (ω' : Ω), h t₁ * h t₂ * (X ((t₁ : ℤ) + ((k * S : ℕ) : ℤ)) ω' *
    X ((t₂ : ℤ) + ((k * S : ℕ) : ℤ)) ω') * Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ) = c t₁ t₂ *
    (X ((t₁ : ℤ) + ((k * S : ℕ) : ℤ)) ω' * X ((t₂ : ℤ) + ((k * S : ℕ) : ℤ)) ω') by
    intros; dsimp [c]; ring]
  have hmem (k t₁ t₂ : ℕ) : MemLp (fun ω' ↦ c t₁ t₂ * (X ((t₁ : ℤ) + ((k * S : ℕ) : ℤ)) ω' * X
      ((t₂ : ℤ) + ((k * S : ℕ) : ℤ)) ω')) 2 P := (hX.memLp_two_mul _ _).const_mul _
  have hrow (k t₁ : ℕ) : MemLp (fun ω' ↦ ∑ t₂ ∈ range L, c t₁ t₂ * (X ((t₁ : ℤ) + ((k * S : ℕ) :
      ℤ)) ω' * X ((t₂ : ℤ) + ((k * S : ℕ) : ℤ)) ω')) 2 P := memLp_finsetSum _ fun t₂ _ ↦ hmem ..
  rw [covariance_fun_sum_fun_sum' (fun t₁ _ ↦ hrow m t₁) (fun t₃ _ ↦ hrow m' t₃)]
  refine sum_congr rfl fun t₁ _ ↦ ?_
  rw [sum_congr rfl fun t₃ _ ↦ covariance_fun_sum_left' (fun t₂ _ ↦ hmem m t₁ t₂) (hrow m' t₃),
    sum_comm]
  refine sum_congr rfl fun t₂ _ ↦ sum_congr rfl fun t₃ _ ↦ ?_
  rw [covariance_fun_sum_right' (fun t₄ _ ↦ hmem m' t₃ t₄) (hmem m t₁ t₂)]
  refine sum_congr rfl fun t₄ _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, hX.cov_mul_mul_eq]
  simp only [show ∀ a b : ℕ, ((a : ℤ) + ((m * S : ℕ) : ℤ)) - ((b : ℤ) + ((m' * S : ℕ) : ℤ)) =
      (a : ℤ) - b - ((m' : ℤ) - m) * S by intros; push_cast; ring,
    show ∀ a : ℕ, ((a : ℤ) + ((m' * S : ℕ) : ℤ)) - ((t₁ : ℤ) + ((m * S : ℕ) : ℤ)) = (a : ℤ) - t₁
      + ((m' : ℤ) - m) * S by intros; push_cast; ring,
    show ((t₂ : ℤ) + ((m * S : ℕ) : ℤ)) - ((t₁ : ℤ) + ((m * S : ℕ) : ℤ)) = (t₂ : ℤ) - t₁ by omega]
  dsimp [c]; ring
/-- Lag invariance of cross-block periodogram covariance for $m \le m'$. -/
theorem IsFourthOrderStationary.covariance_blockPeriodogram_eq_of_le {X : ℤ → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤
    Δ) (L S : ℕ) {m m' : ℕ} (hmm' : m ≤ m') (h : ℕ → ℝ) (ω : ℝ) : cov[fun ω' ↦ blockPeriodogram Δ
    L S m h (fun t ↦ X t ω') ω, fun ω' ↦ blockPeriodogram Δ L S m' h (fun t ↦ X t ω') ω; P] =
    cov[fun ω' ↦ blockPeriodogram Δ L S 0 h (fun t ↦ X t ω') ω, fun ω' ↦ blockPeriodogram Δ L S
    (m' - m) h (fun t ↦ X t ω') ω; P] := by
  rw [hX.covariance_blockPeriodogram_eq hΔ L S m m' h ω, hX.covariance_blockPeriodogram_eq hΔ L S
    0 (m' - m) h ω, show ((m' - m : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = (m' : ℤ) - (m : ℤ) by omega]
/-- All block periodograms have identical variance. -/
theorem IsFourthOrderStationary.variance_blockPeriodogram_eq {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ) (L S m : ℕ)
    (h : ℕ → ℝ) (ω : ℝ) : Var[fun ω' ↦ blockPeriodogram Δ L S m h (fun t ↦ X t ω') ω; P] =
    Var[fun ω' ↦ taperedPeriodogram Δ L h (fun t ↦ X t ω') ω; P] := by
  rw [← covariance_self (hX.memLp_two_blockPeriodogram hΔ L S m h ω).aemeasurable,
    hX.covariance_blockPeriodogram_eq_of_le hΔ L S (le_refl m) h ω, Nat.sub_self, covariance_self
    (hX.memLp_two_blockPeriodogram hΔ L S 0 h ω).aemeasurable]; simp_rw [blockPeriodogram_zero]
/-- At lag $d = 0$, `blockCrossCovDFT` for an even autocovariance is real. -/
theorem blockCrossCovDFT_zero_eq_ofReal (Δ : ℝ) (L S : ℕ) (h : ℕ → ℝ) {γ : ℤ → ℝ}
    (hsym : ∀ τ : ℤ, γ (-τ) = γ τ) (ω : ℝ) : blockCrossCovDFT Δ L S 0 h γ ω = ((Δ * ∑ t₁ ∈ range
    L, ∑ t₂ ∈ range L, h t₁ * h t₂ * γ ((t₁ : ℤ) - (t₂ : ℤ)) * Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ))
    * Δ) : ℝ) : ℂ) := by
  rw [blockCrossCovDFT_apply, Complex.ofReal_mul]; congr 1; simp only [zero_mul, sub_zero]
  simp_rw [show ∀ t₁ t₂ : ℕ, (h t₁ : ℂ) * (h t₂ : ℂ) * (γ ((t₁ : ℤ) - (t₂ : ℤ)) : ℂ) * Complex.exp
    (-Complex.I * (ω : ℂ) * (((t₁ : ℤ) - (t₂ : ℤ) : ℤ) : ℂ) * (Δ : ℂ)) = ((h t₁ * h t₂ * γ ((t₁ :
    ℤ) - (t₂ : ℤ)) : ℝ) : ℂ) * Complex.exp (((-(ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ) : ℝ) : ℂ) *
    Complex.I) by intro t₁ t₂; push_cast; ring_nf]
  refine Complex.ext (by simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
    Complex.ofReal_sum]) ?_
  simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.ofReal_sum, mul_neg,
    sum_neg_distrib, sum_const_zero, neg_eq_zero]
  refine eq_zero_of_neg_eq ?_; simp_rw [← sum_neg_distrib]; conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t₁ _ ↦ sum_congr rfl fun t₂ _ ↦ ?_
  rw [← hsym ((t₂ : ℤ) - t₁), neg_sub, show ω * ((t₂ : ℝ) - t₁) * Δ =
    -(ω * ((t₁ : ℝ) - t₂) * Δ) by ring, Real.sin_neg]; ring
/-- Exact single-block tapered periodogram variance identity. -/
theorem IsFourthOrderStationary.variance_taperedPeriodogram_eq {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ) (L S : ℕ)
    (h : ℕ → ℝ) (ω : ℝ) : Var[fun ω' ↦ taperedPeriodogram Δ L h (fun t ↦ X t ω') ω; P] = (∫ ω',
    taperedPeriodogram Δ L h (fun t ↦ X t ω') ω ∂P) ^ 2 + ‖blockCompCovDFT Δ L S 0 h
    (processAutocov X P) ω‖ ^ 2 + blockCumulantCov Δ L S 0 h (fourthCumulant X P) ω := by
  have hcov := hX.covariance_blockPeriodogram_eq hΔ L S 0 0 h ω
  simp only [blockPeriodogram_zero, sub_self, covariance_self (hX.memLp_two_taperedPeriodogram hΔ
    L h ω).aemeasurable] at hcov
  rw [hcov, blockCrossCovDFT_zero_eq_ofReal Δ L S h hX.processAutocov_neg ω, Complex.norm_real,
    ← integral_taperedPeriodogram_eq_double_sum hX hΔ L h ω, Real.norm_eq_abs, sq_abs]

private lemma variance_fun_sum_range_eq_sum_add_two_sum_Ioo {Y : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (M : ℕ) (hY : ∀ m < M, MemLp (Y m) 2 P) : Var[fun ω' ↦ ∑ m ∈ range M,
    Y m ω'; P] = (∑ m ∈ range M, Var[Y m; P]) + 2 * ∑ m ∈ range M, ∑ m' ∈ Ioo m M, cov[Y m, Y m';
    P] := by
  induction M with
  | zero => simp only [range_zero, sum_empty, mul_zero, add_zero]; exact variance_zero P
  | succ M ih =>
    have hYp : ∀ m < M, MemLp (Y m) 2 P := fun m hm ↦ hY m (Nat.lt_succ_of_lt hm)
    have hIoo : ∑ m ∈ range M, ∑ m' ∈ Ioo m (M + 1), cov[Y m, Y m'; P] = (∑ m ∈ range M,
        ∑ m' ∈ Ioo m M, cov[Y m, Y m'; P]) + ∑ m ∈ range M, cov[Y m, Y M; P] := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun m hm ↦ ?_; have := mem_range.mp hm
      rw [show Ioo m (M + 1) = insert M (Ioo m M) by ext; simp; omega, sum_insert (by simp),
        add_comm]
    rw [show (fun ω' ↦ ∑ m ∈ range (M + 1), Y m ω') = (fun ω' ↦ ∑ m ∈ range M, Y m ω') + Y M by
        ext ω'; simp [sum_range_succ],
      variance_add (memLp_finsetSum _ fun m hm ↦ hYp m (mem_range.mp hm)) (hY M (by omega)),
      ih hYp, covariance_fun_sum_left' (fun m hm ↦ hYp m (mem_range.mp hm)) (hY M (by omega)),
      sum_range_succ, sum_range_succ, show Ioo M (M + 1) = ∅ by ext; simp, sum_empty, add_zero,
      hIoo]; ring

/-- Welch estimator variance decomposition into block variances and cross-block covariances. -/
theorem variance_welchEstimator_eq_sum_add_two_sum_cov {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ) (M L S : ℕ)
    (h : ℕ → ℝ) (ω : ℝ) : Var[fun ω' ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω; P] = (1 / (M
    : ℝ) ^ 2) * (∑ m ∈ range M, Var[fun ω' ↦ blockPeriodogram Δ L S m h (fun t ↦ X t ω') ω; P]) +
    (2 / (M : ℝ) ^ 2) * (∑ m ∈ range M, ∑ m' ∈ Ioo m M, cov[fun ω' ↦ blockPeriodogram Δ L S m h
    (fun t ↦ X t ω') ω, fun ω' ↦ blockPeriodogram Δ L S m' h (fun t ↦ X t ω') ω; P]) := by
  simp_rw [welchEstimator_apply]; rw [variance_const_mul,
    variance_fun_sum_range_eq_sum_add_two_sum_Ioo M
      (fun m _ ↦ hX.memLp_two_blockPeriodogram hΔ L S m h ω)]; ring
/-- Cross-block periodogram correlation $\rho(\omega; d, h)$ at block lag $d \in \mathbb{N}$. -/
noncomputable def blockPeriodogramCorr (P : Measure Ω) (Δ : ℝ) (L S : ℕ) (h : ℕ → ℝ) (X : ℤ → Ω →
    ℝ) (ω : ℝ) (d : ℕ) : ℝ := cov[fun ω' ↦ blockPeriodogram Δ L S 0 h (fun t ↦ X t ω') ω, fun ω'
  ↦ blockPeriodogram Δ L S d h (fun t ↦ X t ω') ω; P] / Var[fun ω' ↦ taperedPeriodogram Δ L h (fun
  t ↦ X t ω') ω; P]
/-- Definitional equality for `blockPeriodogramCorr`. -/
lemma blockPeriodogramCorr_def (P : Measure Ω) (Δ : ℝ) (L S : ℕ) (h : ℕ → ℝ) (X : ℤ → Ω → ℝ) (ω :
    ℝ) : blockPeriodogramCorr P Δ L S h X ω = fun d : ℕ ↦ cov[fun ω' ↦ blockPeriodogram Δ L S 0 h
    (fun t ↦ X t ω') ω, fun ω' ↦ blockPeriodogram Δ L S d h (fun t ↦ X t ω') ω; P] / Var[fun ω' ↦
    taperedPeriodogram Δ L h (fun t ↦ X t ω') ω; P] := by rfl
/-- Pointwise evaluation of `blockPeriodogramCorr`. -/
@[simp, grind =] lemma blockPeriodogramCorr_apply (P : Measure Ω) (Δ : ℝ) (L S : ℕ) (h : ℕ → ℝ) (X
    : ℤ → Ω → ℝ) (ω : ℝ) (d : ℕ) : blockPeriodogramCorr P Δ L S h X ω d = cov[fun ω' ↦
    blockPeriodogram Δ L S 0 h (fun t ↦ X t ω') ω, fun ω' ↦ blockPeriodogram Δ L S d h (fun t ↦ X
    t ω') ω; P] / Var[fun ω' ↦ taperedPeriodogram Δ L h (fun t ↦ X t ω') ω; P] := by rfl
/-- Welch estimator variance decomposition in terms of cross-block correlations. -/
theorem variance_welchEstimator_eq_mul_one_add_corr {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ) {M : ℕ}
    (hM : 0 < M) (L S : ℕ) (h : ℕ → ℝ) (ω : ℝ) (hvar : Var[fun ω' ↦ taperedPeriodogram Δ L h
    (fun t ↦ X t ω') ω; P] ≠ 0) : Var[fun ω' ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω; P] =
    (Var[fun ω' ↦ taperedPeriodogram Δ L h (fun t ↦ X t ω') ω; P] / (M : ℝ)) * (1 + (2 / (M : ℝ))
    * ∑ m ∈ range M, ∑ m' ∈ Ioo m M, blockPeriodogramCorr P Δ L S h X ω (m' - m)) := by
  rw [variance_welchEstimator_eq_sum_add_two_sum_cov hX hΔ M L S h ω]
  simp_rw [hX.variance_blockPeriodogram_eq hΔ L S _ h ω, sum_const, card_range, nsmul_eq_mul]
  have hc (d : ℕ) : cov[fun ω' ↦ blockPeriodogram Δ L S 0 h (fun t ↦ X t ω') ω, fun ω' ↦
      blockPeriodogram Δ L S d h (fun t ↦ X t ω') ω; P] = Var[fun ω' ↦ taperedPeriodogram Δ L h
      (fun t ↦ X t ω') ω; P] * blockPeriodogramCorr P Δ L S h X ω d := by
    rw [blockPeriodogramCorr_apply, mul_div_cancel₀ _ hvar]
  rw [sum_congr rfl fun m _ ↦ sum_congr rfl fun m' hm' ↦ by
    rw [hX.covariance_blockPeriodogram_eq_of_le hΔ L S (mem_Ioo.mp hm').1.le h ω, hc]]
  simp_rw [← mul_sum]; field_simp [Nat.cast_ne_zero.mpr hM.ne']
end WelchMomentsAndVariance

/-! ### Stochastic big-O in probability -/
section BigOInProb
variable {Ω : Type*} [MeasurableSpace Ω]
/-- Stochastic big-O in probability $Y_i = \mathcal{O}_p(r_i)$ along a filter $l$. -/
def IsBigOInProb {ι : Type*} (P : Measure Ω) (l : Filter ι) (Y : ι → Ω → ℝ) (r : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, P.real {ω | C * |r i| ≤ |Y i ω|} < ε
/-- Definitional equality for `IsBigOInProb`. -/
lemma isBigOInProb_def {ι : Type*} (P : Measure Ω) (l : Filter ι) (Y : ι → Ω → ℝ) (r : ι → ℝ) :
    IsBigOInProb P l Y r = (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, P.real {ω | C * |r i| ≤
    |Y i ω|} < ε) := by rfl
/-- Unfolding equivalence characterizing `IsBigOInProb`. -/
@[simp, grind =] lemma isBigOInProb_iff {ι : Type*} {P : Measure Ω} {l : Filter ι} {Y : ι → Ω → ℝ}
    {r : ι → ℝ} : IsBigOInProb P l Y r ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, P.real {ω |
    C * |r i| ≤ |Y i ω|} < ε := by rfl
private lemma measureReal_abs_ge_le_integral_sq {P : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable (fun ω ↦ (f ω) ^ 2) P) {a : ℝ} (ha : 0 < a) :
    P.real {ω | a ≤ |f ω|} ≤ (∫ ω, (f ω) ^ 2 ∂P) / a ^ 2 := by
  have hsub : {ω | a ≤ |f ω|} ⊆ {x | ENNReal.ofReal (a ^ 2) ≤ ENNReal.ofReal (f x ^ 2)} :=
    fun ω (hω : a ≤ |f ω|) ↦ ENNReal.ofReal_le_ofReal (by
      rw [← sq_abs (f ω)]; exact pow_le_pow_left₀ ha.le hω 2)
  have hmk := (mul_le_mul_of_nonneg_left (measure_mono hsub) (by positivity)).trans
    (mul_meas_ge_le_lintegral₀ hf.aemeasurable.ennreal_ofReal (ENNReal.ofReal (a ^ 2)))
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hmk
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmk
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg a), ← measureReal_def,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hr
  exact (le_div_iff₀' (sq_pos_of_pos ha)).mpr hr
/-- Chebyshev–Markov $L^2$ criterion for $\mathcal{O}_p$. -/
theorem isBigOInProb_of_L2_bound {ι : Type*} {P : Measure Ω} {l : Filter ι} {Y : ι → Ω → ℝ}
    {r : ι → ℝ} (hint : ∀ᶠ i in l, Integrable (fun ω ↦ (Y i ω) ^ 2) P) (hr : ∀ᶠ i in l, r i ≠ 0)
    (hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in l, (∫ ω, (Y i ω) ^ 2 ∂P) ≤ K * (r i) ^ 2) :
    IsBigOInProb P l Y r := by
  rw [isBigOInProb_iff]; rcases hbound with ⟨K, hK_nn, hK⟩; intro ε hε
  let C := Real.sqrt (K / ε) + 1; have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩; filter_upwards [hint, hr, hK] with i hi_int hi_r hi_K
  have hKC2 : K / C ^ 2 < ε := (div_lt_iff₀ (sq_pos_of_pos hC_pos)).mpr ((div_lt_iff₀ hε).mp
    ((Real.sq_sqrt (div_nonneg hK_nn hε.le)).symm ▸ pow_lt_pow_left₀ (by dsimp [C]; linarith)
      (Real.sqrt_nonneg _) two_ne_zero) |>.trans_eq (mul_comm _ _))
  exact ((measureReal_abs_ge_le_integral_sq hi_int (mul_pos hC_pos (abs_pos.mpr hi_r))).trans
    ((div_le_div_of_nonneg_right hi_K (by positivity)).trans_eq
      (by rw [mul_pow, sq_abs, mul_div_mul_right K (C ^ 2) (pow_ne_zero 2 hi_r)]))).trans_lt hKC2
/-- Deterministic bound criterion for $\mathcal{O}_p$. -/
theorem isBigOInProb_of_deterministic_le {ι : Type*} {P : Measure Ω} {l : Filter ι} {d r : ι → ℝ}
    (hr : ∀ᶠ i in l, r i ≠ 0) (hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in l, |d i| ≤ K * |r i|) :
    IsBigOInProb P l (fun i _ ↦ d i) r := by
  rw [isBigOInProb_iff]; rcases hbound with ⟨K, _, hK⟩; intro ε hε
  refine ⟨K + 1, by linarith, ?_⟩; filter_upwards [hr, hK] with i hi_r hi_K
  rw [show {ω : Ω | (K + 1) * |r i| ≤ |d i|} = ∅ by
    ext; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    nlinarith [abs_pos.mpr hi_r]]
  rw [measureReal_empty]; exact hε
/-- Congruence invariance of `IsBigOInProb`. -/
theorem IsBigOInProb.congr {ι : Type*} {P : Measure Ω} {l : Filter ι} {Y₁ Y₂ : ι → Ω → ℝ}
    {r₁ r₂ : ι → ℝ} (hY : IsBigOInProb P l Y₁ r₁) (hY_eq : ∀ i ω, Y₁ i ω = Y₂ i ω) (hr_eq : ∀ i,
    r₁ i = r₂ i) : IsBigOInProb P l Y₂ r₂ := by
  simpa only [isBigOInProb_iff, hY_eq, hr_eq] using hY
/-- Negation invariance of `IsBigOInProb`. -/
theorem IsBigOInProb.neg {ι : Type*} {P : Measure Ω} {l : Filter ι} {Y : ι → Ω → ℝ} {r : ι → ℝ}
    (hY : IsBigOInProb P l Y r) : IsBigOInProb P l (fun i ω ↦ -Y i ω) r := by
  simpa only [isBigOInProb_iff, abs_neg] using hY
/-- Rate monotonicity of `IsBigOInProb`. -/
theorem IsBigOInProb.of_le {ι : Type*} {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι}
    {Y : ι → Ω → ℝ} {r₁ r₂ : ι → ℝ} (hY : IsBigOInProb P l Y r₁)
    (hr : ∀ᶠ i in l, |r₁ i| ≤ |r₂ i|) : IsBigOInProb P l Y r₂ := by
  rw [isBigOInProb_iff] at hY ⊢; intro ε hε; rcases hY ε hε with ⟨C, hC, hev⟩; exact ⟨C, hC,
    (hev.and hr).mono fun i ⟨hi, hri⟩ ↦ (measureReal_mono fun ω hω ↦ (mul_le_mul_of_nonneg_left
      hri hC.le).trans hω).trans_lt hi⟩
/-- Additivity of `IsBigOInProb`. -/
theorem IsBigOInProb.add {ι : Type*} {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι}
    {Y₁ Y₂ : ι → Ω → ℝ} {r₁ r₂ : ι → ℝ} (hY₁ : IsBigOInProb P l Y₁ r₁)
    (hY₂ : IsBigOInProb P l Y₂ r₂) :
    IsBigOInProb P l (fun i ω ↦ Y₁ i ω + Y₂ i ω) (fun i ↦ |r₁ i| + |r₂ i|) := by
  rw [isBigOInProb_iff] at hY₁ hY₂ ⊢; intro ε hε
  rcases hY₁ (ε / 2) (half_pos hε) with ⟨C₁, hC₁, hev₁⟩
  rcases hY₂ (ε / 2) (half_pos hε) with ⟨C₂, hC₂, hev₂⟩
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, (hev₁.and hev₂).mono fun i ⟨hi₁, hi₂⟩ ↦ ?_⟩
  have hsub : {ω | max C₁ C₂ * |(|r₁ i| + |r₂ i|)| ≤ |Y₁ i ω + Y₂ i ω|} ⊆
      {ω | C₁ * |r₁ i| ≤ |Y₁ i ω|} ∪ {ω | C₂ * |r₂ i| ≤ |Y₂ i ω|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢; rw [abs_of_nonneg (by positivity)] at hω
    by_contra!; linarith [abs_add_le (Y₁ i ω) (Y₂ i ω), mul_le_mul_of_nonneg_right
      (le_max_left C₁ C₂) (abs_nonneg (r₁ i)), mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
      (abs_nonneg (r₂ i))]
  exact (measureReal_mono hsub).trans_lt ((measureReal_union_le _ _).trans_lt (by linarith))
/-- Squaring preservation for `IsBigOInProb` around bounded deterministic centers. -/
theorem IsBigOInProb.sq_sub_sq {ι : Type*} {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι}
    {Y : ι → Ω → ℝ} {c r : ι → ℝ} (hY : IsBigOInProb P l (fun i ω ↦ Y i ω - c i) r)
    (hc : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in l, |c i| ≤ B) (hr : ∃ B' : ℝ, 0 ≤ B' ∧ ∀ᶠ i in l, |r i| ≤ B')
    : IsBigOInProb P l (fun i ω ↦ (Y i ω) ^ 2 - (c i) ^ 2) r := by
  rw [isBigOInProb_iff] at hY ⊢; rcases hc with ⟨B, _, hB⟩; rcases hr with ⟨B', _, hB'⟩
  intro ε hε; rcases hY ε hε with ⟨C₀, hC₀, hev⟩; let C := C₀ * (2 * B + C₀ * B' + 1)
  refine ⟨C, mul_pos hC₀ (by positivity), (hev.and (hB.and hB')).mono fun i ⟨hi, hci, hri⟩ ↦ ?_⟩
  refine (measureReal_mono fun ω hω ↦ ?_).trans_lt hi; simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  have h2c : |2 * c i| = 2 * |c i| := by rw [abs_mul, abs_of_pos two_pos]
  have habs : |2 * c i + (Y i ω - c i)| ≤ 2 * B + C₀ * B' + 1 := by
    linarith [abs_add_le (2 * c i) (Y i ω - c i), mul_le_mul_of_nonneg_left hri hC₀.le]
  have hprod : |Y i ω - c i| * |2 * c i + (Y i ω - c i)| < C * |r i| :=
    ((mul_le_mul_of_nonneg_left habs (abs_nonneg _)).trans_lt (mul_lt_mul_of_pos_right hlt
      (by positivity))).trans_eq (by dsimp [C]; ring)
  rw [← abs_mul, show (Y i ω - c i) * (2 * c i + (Y i ω - c i)) = (Y i ω) ^ 2 - (c i) ^ 2 by ring]
    at hprod; linarith
end BigOInProb

/-! ### Bounded-variation taper families and the Hann taper witness -/
section TaperFamilies
/-- Bounded-variation unit taper family with supremum and total-variation constants. -/
def IsBoundedVarTaperFamily (h : ℕ → ℕ → ℝ) (C_sup C_tv : ℝ) : Prop := 0 ≤ C_sup ∧ 0 ≤ C_tv ∧
  (∀ L, 0 < L → IsUnitTaper L (h L)) ∧ (∀ L t, t < L → |h L t| ≤ C_sup / Real.sqrt (L : ℝ)) ∧
  (∀ L, ∑ t ∈ range (L - 1), |h L (t + 1) - h L t| ≤ C_tv / Real.sqrt (L : ℝ))
/-- Definitional equality for `IsBoundedVarTaperFamily`. -/
lemma isBoundedVarTaperFamily_def (h : ℕ → ℕ → ℝ) (C_sup C_tv : ℝ) : IsBoundedVarTaperFamily h
    C_sup C_tv = (0 ≤ C_sup ∧ 0 ≤ C_tv ∧ (∀ L, 0 < L → IsUnitTaper L (h L)) ∧ (∀ L t, t < L →
    |h L t| ≤ C_sup / Real.sqrt (L : ℝ)) ∧ (∀ L, ∑ t ∈ range (L - 1), |h L (t + 1) - h L t| ≤
    C_tv / Real.sqrt (L : ℝ))) := by rfl
/-- Unfolding equivalence characterizing `IsBoundedVarTaperFamily`. -/
@[simp, grind =] lemma isBoundedVarTaperFamily_iff {h : ℕ → ℕ → ℝ} {C_sup C_tv : ℝ} :
    IsBoundedVarTaperFamily h C_sup C_tv ↔ 0 ≤ C_sup ∧ 0 ≤ C_tv ∧ (∀ L, 0 < L → IsUnitTaper L
      (h L)) ∧ (∀ L t, t < L → |h L t| ≤ C_sup / Real.sqrt (L : ℝ)) ∧
      (∀ L, ∑ t ∈ range (L - 1), |h L (t + 1) - h L t| ≤ C_tv / Real.sqrt (L : ℝ)) := by rfl
/-- The uniform taper family satisfies `IsBoundedVarTaperFamily` with constants $(1, 0)$. -/
theorem isBoundedVarTaperFamily_uniformTaper : IsBoundedVarTaperFamily uniformTaper 1 0 := by
  refine isBoundedVarTaperFamily_iff.mpr ⟨zero_le_one, le_refl 0, fun L hL ↦
    isUnitTaper_uniformTaper hL, fun L t _ ↦ ?_, fun L ↦ by simp [uniformTaper_apply]⟩
  rw [uniformTaper_apply, one_div, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
/-- Unnormalized raised-cosine Hann taper weight $\sin^2(\pi (t + 1/2) / L)$. -/
noncomputable def hannTaperRaw (L t : ℕ) : ℝ :=
  Real.sin (Real.pi * ((t : ℝ) + 1 / 2) / (L : ℝ)) ^ 2
/-- Definitional equality for `hannTaperRaw`. -/
lemma hannTaperRaw_def (L : ℕ) : hannTaperRaw L = fun t : ℕ ↦ Real.sin (Real.pi * ((t : ℝ) + 1 /
    2) / (L : ℝ)) ^ 2 := by rfl
/-- Pointwise evaluation of `hannTaperRaw`. -/
@[simp, grind =] lemma hannTaperRaw_apply (L t : ℕ) : hannTaperRaw L t = Real.sin (Real.pi * ((t :
    ℝ) + 1 / 2) / (L : ℝ)) ^ 2 := by rfl
/-- Normalized raised-cosine Hann unit data taper. -/
noncomputable def hannTaper (L t : ℕ) : ℝ :=
  hannTaperRaw L t / Real.sqrt (∑ s ∈ range L, hannTaperRaw L s ^ 2)
/-- Definitional equality for `hannTaper`. -/
lemma hannTaper_def (L : ℕ) : hannTaper L = fun t : ℕ ↦ hannTaperRaw L t / Real.sqrt (∑ s ∈ range
    L, hannTaperRaw L s ^ 2) := by rfl
/-- Pointwise evaluation of `hannTaper`. -/
@[simp, grind =] lemma hannTaper_apply (L t : ℕ) : hannTaper L t = hannTaperRaw L t / Real.sqrt (∑
    s ∈ range L, hannTaperRaw L s ^ 2) := by rfl

private lemma hannEnergy_ge (L : ℕ) : (L : ℝ) / 16 ≤ ∑ s ∈ range L, hannTaperRaw L s ^ 2 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL; · simp
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  let p := (L + 1) / 4; let q := (3 * L + 2) / 4
  have hterm (s : ℕ) (hs : s ∈ Ico p q) : (1 / 4 : ℝ) ≤ hannTaperRaw L s ^ 2 := by
    have hs' : L ≤ 4 * s + 2 ∧ 4 * s + 2 ≤ 3 * L := by simp [p, q] at hs; omega
    have hcos : Real.cos (2 * (Real.pi * ((s : ℝ) + 1 / 2) / L)) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le
        (by rw [mul_div_assoc', le_div_iff₀ hL_pos]
            linarith [mul_le_mul_of_nonneg_left (by exact_mod_cast hs'.1 : (L : ℝ) ≤ 4 * s + 2)
              Real.pi_pos.le])
        (by rw [mul_div_assoc', div_le_iff₀ hL_pos]
            linarith [mul_le_mul_of_nonneg_left
              (by exact_mod_cast hs'.2 : 4 * (s : ℝ) + 2 ≤ 3 * L) Real.pi_pos.le])
    rw [hannTaperRaw_apply, Real.sin_sq_eq_half_sub]; nlinarith
  have hqp : (L : ℝ) ≤ 4 * ((q - p : ℕ) : ℝ) := by exact_mod_cast (by omega : L ≤ 4 * (q - p))
  exact (by linarith : (L : ℝ) / 16 ≤ ((q - p : ℕ) : ℝ) * (1 / 4 : ℝ)).trans
    ((by simpa [Nat.card_Ico] using sum_le_sum hterm :
      ((q - p : ℕ) : ℝ) * (1 / 4 : ℝ) ≤ ∑ s ∈ Ico p q, hannTaperRaw L s ^ 2).trans
      (sum_le_sum_of_subset_of_nonneg (fun s hs ↦ mem_range.mpr
        ((mem_Ico.mp hs).2.trans_le (by omega : q ≤ L))) fun _ _ _ ↦ sq_nonneg _))

/-- For $L > 0$, `hannTaper L` is a unit data taper. -/
theorem isUnitTaper_hannTaper {L : ℕ} (hL : 0 < L) : IsUnitTaper L (hannTaper L) := by
  rw [isUnitTaper_iff]
  have hE : 0 < ∑ s ∈ range L, hannTaperRaw L s ^ 2 :=
    lt_of_lt_of_le (by positivity) (hannEnergy_ge L)
  simp_rw [hannTaper_apply, div_pow, Real.sq_sqrt hE.le, ← sum_div]; exact div_self hE.ne'
/-- The Hann taper family satisfies `IsBoundedVarTaperFamily` with constants $(4, 4\pi)$. -/
theorem isBoundedVarTaperFamily_hannTaper :
    IsBoundedVarTaperFamily hannTaper 4 (4 * Real.pi) := by
  rw [isBoundedVarTaperFamily_iff]
  have hsqrt_ge (L : ℕ) : Real.sqrt L / 4 ≤ Real.sqrt (∑ s ∈ range L, hannTaperRaw L s ^ 2) :=
    (by rw [Real.sqrt_div (Nat.cast_nonneg L), show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)] : Real.sqrt L / 4 = Real.sqrt (L / 16)).trans_le
      (Real.sqrt_le_sqrt (hannEnergy_ge L))
  refine ⟨by positivity, by positivity, fun L hL ↦ isUnitTaper_hannTaper hL, ?_, ?_⟩
  · intro L t ht; have hsp : 0 < Real.sqrt L / 4 :=
      div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.zero_lt_of_lt ht))) (by norm_num)
    have hraw : hannTaperRaw L t ≤ 1 := by
      rw [hannTaperRaw_apply, ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
    rw [hannTaper_apply, abs_of_nonneg (div_nonneg (by rw [hannTaperRaw_apply]; positivity)
      (Real.sqrt_nonneg _))]
    exact ((div_le_div_of_nonneg_right hraw (hsp.le.trans (hsqrt_ge L))).trans
      (div_le_div_of_nonneg_left zero_le_one hsp (hsqrt_ge L))).trans_eq (by ring)
  · intro L; rcases le_or_gt L 1 with hL1 | hL2
    · rw [Nat.sub_eq_zero_of_le hL1, range_zero, sum_empty]; positivity
    · have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
      have hsp : 0 < Real.sqrt L / 4 := div_pos (Real.sqrt_pos.mpr hL_pos) (by norm_num)
      have hE : 0 < Real.sqrt (∑ s ∈ range L, hannTaperRaw L s ^ 2) := hsp.trans_le (hsqrt_ge L)
      have hstep (t : ℕ) : |hannTaperRaw L (t + 1) - hannTaperRaw L t| ≤ Real.pi / L := by
        have hsq (x y : ℝ) : Real.sin x ^ 2 - Real.sin y ^ 2 =
            Real.sin (x + y) * Real.sin (x - y) := by
          rw [Real.sin_add, Real.sin_sub]; ring_nf; simp only [Real.cos_sq']; ring
        rw [hannTaperRaw_apply, hannTaperRaw_apply, hsq, abs_mul, show Real.pi * (((t + 1 : ℕ) :
          ℝ) + 1 / 2) / L - Real.pi * ((t : ℝ) + 1 / 2) / L = Real.pi / L by push_cast; ring]
        exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_abs.trans_eq
          (abs_of_pos (div_pos Real.pi_pos hL_pos))) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      have hsum : ∑ t ∈ range (L - 1), |hannTaperRaw L (t + 1) - hannTaperRaw L t| ≤ Real.pi :=
        ((sum_le_sum fun t _ ↦ hstep t).trans (by
          rw [sum_const, card_range, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le L 1))
            (by positivity))).trans_eq (mul_div_cancel₀ _ hL_pos.ne')
      simp_rw [hannTaper_apply, ← sub_div, abs_div, abs_of_pos hE, ← sum_div]
      exact ((div_le_div_of_nonneg_right hsum hE.le).trans
        (div_le_div_of_nonneg_left Real.pi_pos.le hsp (hsqrt_ge L))).trans_eq (by ring)
end TaperFamilies

/-! ### Finite-sample $O(1/M)$ variance bounds for Welch's estimator -/
section FiniteSampleVarianceBounds
variable {Ω : Type*} [MeasurableSpace Ω]
private lemma sum_le_tsum_of_injOn {α β : Type*} (s : Finset α) (f : α → β) (g : β → ℝ)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) (hnn : ∀ b, 0 ≤ g b) (hg : Summable g) :
    ∑ a ∈ s, g (f a) ≤ ∑' b : β, g b := by
  classical
  exact (sum_image hinj).symm.trans_le (hg.sum_le_tsum (s.image f) fun b _ ↦ hnn b)
private lemma norm_double_sum_taper_exp_le {Δ : ℝ} (hΔ : 0 ≤ Δ) {L : ℕ} (S : ℕ) (d : ℤ)
    {h : ℕ → ℝ} {B_h : ℝ} (hB_nn : 0 ≤ B_h) (hh : ∀ t ∈ range L, |h t| ≤ B_h) (γ : ℤ → ℝ)
    (ω : ℝ) (θ : ℕ → ℕ → ℤ) : ‖(Δ : ℂ) * ∑ t₁ ∈ range L, ∑ t₂ ∈ range L, (h t₁ : ℂ) * (h t₂ :
    ℂ) * (γ ((t₁ : ℤ) - (t₂ : ℤ) - d * (S : ℤ)) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * ((θ t₁
    t₂ : ℤ) : ℂ) * (Δ : ℂ))‖ ≤ (Δ * B_h ^ 2) * ∑ t₁ ∈ range L, ∑ t₂ ∈ range L, |γ ((t₁ : ℤ) -
    (t₂ : ℤ) - d * (S : ℤ))| := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΔ, mul_assoc, mul_sum]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun t₁ ht₁ ↦ ?_)) hΔ
  rw [mul_sum]; refine (norm_sum_le _ _).trans (sum_le_sum fun t₂ ht₂ ↦ ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, show -Complex.I * (ω : ℂ) *
    ((θ t₁ t₂ : ℤ) : ℂ) * (Δ : ℂ) = ((-(ω * ((θ t₁ t₂ : ℤ) : ℝ) * Δ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, sq]
  gcongr <;> [exact hh t₁ ht₁; exact hh t₂ ht₂]
private lemma double_sum_abs_le {γ : ℤ → ℝ} (hγ : Summable (fun τ : ℤ ↦ |γ τ|)) (L S : ℕ)
    (d : ℤ) : ∑ t₁ ∈ range L, ∑ t₂ ∈ range L, |γ ((t₁ : ℤ) - (t₂ : ℤ) - d * (S : ℤ))| ≤
      (L : ℝ) * ∑' τ : ℤ, |γ τ| :=
  (sum_le_sum fun (t₁ : ℕ) _ ↦ sum_le_tsum_of_injOn (range L) (fun t₂ : ℕ ↦ (t₁ : ℤ) - t₂ - d *
    S) (fun τ : ℤ ↦ |γ τ|) (fun _ _ _ _ h ↦ by omega) (fun _ ↦ abs_nonneg _) hγ).trans_eq
    (by simp only [sum_const, card_range, nsmul_eq_mul])
private lemma triple_sum_abs_le_of_le_mul {γ : ℤ → ℝ} (hγ : Summable (fun τ : ℤ ↦ |γ τ|))
    {M L S κ : ℕ} (hS : 0 < S) (hLS : L ≤ κ * S) (m : ℕ) : ∑ m' ∈ range M, ∑ t₁ ∈ range L,
      ∑ t₂ ∈ range L, |γ ((t₁ : ℤ) - (t₂ : ℤ) - ((m' : ℤ) - (m : ℤ)) * (S : ℤ))| ≤ (L : ℝ) *
      (κ : ℝ) * ∑' τ : ℤ, |γ τ| := by
  have ht₁ (t₁ : ℕ) : (∑ m' ∈ range M, ∑ t₂ ∈ range L, |γ ((t₁ : ℤ) - t₂ - ((m' : ℤ) - m) * S)|)
      ≤ (κ : ℝ) * ∑' τ : ℤ, |γ τ| := by
    rw [sum_congr rfl fun m' _ ↦ (sum_fiberwise_of_maps_to (fun t₂ ht₂ ↦ mem_range.mpr
      (Nat.div_lt_of_lt_mul ((mem_range.mp ht₂).trans_le (hLS.trans_eq (mul_comm κ S)))))
      _).symm, sum_comm]
    have hq (q : ℕ) : (∑ m' ∈ range M, ∑ t₂ ∈ (range L).filter (fun t₂ ↦ t₂ / S = q),
        |γ ((t₁ : ℤ) - t₂ - ((m' : ℤ) - m) * S)|) ≤ ∑' τ : ℤ, |γ τ| := by
      rw [← sum_product']; refine sum_le_tsum_of_injOn (range M ×ˢ (range L).filter (· / S = q))
        (fun p : ℕ × ℕ ↦ (t₁ : ℤ) - p.2 - ((p.1 : ℤ) - m) * S) _ (fun x hx y hy heq ↦ ?_)
        (fun _ ↦ abs_nonneg _) hγ
      simp only [mem_product, mem_filter] at hx hy
      have hxy : x.2 + x.1 * S = y.2 + y.1 * S := by exact_mod_cast
        (by push_cast; linarith : ((x.2 + x.1 * S : ℕ) : ℤ) = (y.2 + y.1 * S : ℕ))
      have hdiv := congrArg (· / S) hxy
      rw [Nat.add_mul_div_right _ _ hS, Nat.add_mul_div_right _ _ hS, hx.2.2, hy.2.2] at hdiv
      have hx1 : x.1 = y.1 := by omega
      rw [hx1] at hxy; exact Prod.ext hx1 (by omega)
    exact (sum_le_sum fun q _ ↦ hq q).trans_eq
      (by simp only [sum_const, card_range, nsmul_eq_mul])
  rw [sum_comm]; exact (sum_le_sum fun t₁ _ ↦ ht₁ t₁).trans_eq
    (by simp only [sum_const, card_range, nsmul_eq_mul]; ring)
private lemma sum_abs_blockCumulantCov_le_of_bound (Δ : ℝ) (M : ℕ) {L S : ℕ} (hS : 0 < S)
    (m : ℕ) {h : ℕ → ℝ} {B_h : ℝ} (hB_nn : 0 ≤ B_h) (hh : ∀ t ∈ range L, |h t| ≤ B_h)
    {K : ℤ → ℤ → ℤ → ℝ} (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |K q.1 q.2.1 q.2.2|)) (ω : ℝ) :
    ∑ m' ∈ range M, |blockCumulantCov Δ L S ((m' : ℤ) - (m : ℤ)) h K ω| ≤
      Δ ^ 2 * (L : ℝ) ^ 2 * B_h ^ 4 * ∑' q : ℤ × ℤ × ℤ, |K q.1 q.2.1 q.2.2| := by
  let ak (q : ℤ × ℤ × ℤ) := |K q.1 q.2.1 q.2.2|
  let idx (t₁ t₃ : ℕ) (p : ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ := ((p.2.1 : ℤ) - t₁, (t₃ : ℤ) - t₁ +
    ((p.1 : ℤ) - m) * S, (p.2.2 : ℤ) - t₁ + ((p.1 : ℤ) - m) * S)
  have hterm (m' : ℕ) : |blockCumulantCov Δ L S ((m' : ℤ) - m) h K ω| ≤ Δ ^ 2 * ∑ t₁ ∈ range L,
      ∑ t₂ ∈ range L, ∑ t₃ ∈ range L, ∑ t₄ ∈ range L, B_h ^ 4 * ak (idx t₁ t₃ (m', t₂, t₄)) := by
    rw [blockCumulantCov_apply, abs_mul, abs_of_nonneg (sq_nonneg Δ)]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t₁ ht₁ ↦
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t₂ ht₂ ↦ (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun t₃ ht₃ ↦ (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t₄ ht₄ ↦ ?_)))))
      (sq_nonneg Δ)
    rw [show B_h ^ 4 * ak (idx t₁ t₃ (m', t₂, t₄)) = B_h * B_h * B_h * B_h * 1 * 1 * ak _ by ring]
    simp only [abs_mul]; gcongr <;> [exact hh t₁ ht₁; exact hh t₂ ht₂; exact hh t₃ ht₃;
      exact hh t₄ ht₄; exact Real.abs_cos_le_one _; exact Real.abs_cos_le_one _]
  have hfive : (∑ m' ∈ range M, ∑ t₁ ∈ range L, ∑ t₂ ∈ range L, ∑ t₃ ∈ range L, ∑ t₄ ∈ range L,
      B_h ^ 4 * ak (idx t₁ t₃ (m', t₂, t₄))) = ∑ t₁ ∈ range L, ∑ t₃ ∈ range L,
      ∑ p ∈ range M ×ˢ (range L ×ˢ range L), B_h ^ 4 * ak (idx t₁ t₃ p) := by
    rw [sum_comm]; refine sum_congr rfl fun t₁ _ ↦ ?_; rw [sum_congr rfl fun m' _ ↦ sum_comm,
      sum_comm]; refine sum_congr rfl fun t₃ _ ↦ ?_; simp_rw [← sum_product']
  have hinner (t₁ t₃ : ℕ) : (∑ p ∈ range M ×ˢ (range L ×ˢ range L), B_h ^ 4 * ak (idx t₁ t₃ p)) ≤
      B_h ^ 4 * ∑' q : ℤ × ℤ × ℤ, ak q := by
    rw [← mul_sum]; refine mul_le_mul_of_nonneg_left (sum_le_tsum_of_injOn _ (idx t₁ t₃) ak
      (fun x _ y _ heq ↦ ?_) (fun _ ↦ abs_nonneg _) hK) (by positivity)
    simp only [idx, Prod.mk.injEq] at heq
    have := mul_right_cancel₀ (Nat.cast_pos.mpr hS).ne'
      (show ((x.1 : ℤ) - m) * S = ((y.1 : ℤ) - m) * S by linarith)
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  refine ((sum_le_sum fun m' _ ↦ hterm m').trans_eq (mul_sum _ _ _).symm).trans ?_
  rw [hfive]
  exact (mul_le_mul_of_nonneg_left (sum_le_sum fun t₁ _ ↦ sum_le_sum fun t₃ _ ↦ hinner t₁ t₃)
    (sq_nonneg Δ)).trans_eq (by simp only [sum_const, card_range, nsmul_eq_mul]; ring)
private lemma variance_welchEstimator_le_of_sup_bound {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ) {M L S κ : ℕ}
    (hM : 0 < M) (hS : 0 < S) (hLS : L ≤ κ * S) (h : ℕ → ℝ) {B_h : ℝ} (hBh_nn : 0 ≤ B_h)
    (hh : ∀ t ∈ range L, |h t| ≤ B_h) (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|)) (ω : ℝ) :
    Var[fun ω' ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω; P] ≤ (2 * (κ : ℝ) * (Δ * (L : ℝ) *
      B_h ^ 2 * ∑' τ : ℤ, |processAutocov X P τ|) ^ 2 + Δ ^ 2 * (L : ℝ) ^ 2 * B_h ^ 4 * ∑' q : ℤ ×
      ℤ × ℤ, |fourthCumulant X P q.1 q.2.1 q.2.2|) / (M : ℝ) := by
  let Sγ := ∑' τ : ℤ, |processAutocov X P τ|; let B := Δ * (L : ℝ) * B_h ^ 2 * Sγ
  let C_bound := 2 * (κ : ℝ) * B ^ 2 + Δ ^ 2 * (L : ℝ) ^ 2 * B_h ^ 4 *
    ∑' q : ℤ × ℤ × ℤ, |fourthCumulant X P q.1 q.2.1 q.2.2|
  have hSγ : 0 ≤ Sγ := tsum_nonneg fun _ ↦ abs_nonneg _; have hB_nn : 0 ≤ B := by positivity
  let Y (k : ℕ) (ω' : Ω) := blockPeriodogram Δ L S k h (fun t ↦ X t ω') ω
  simp_rw [welchEstimator_apply]; rw [variance_const_mul, variance_fun_sum' (fun m _ ↦
    hX.memLp_two_blockPeriodogram hΔ L S m h ω)]
  have hrow (m : ℕ) : (∑ m' ∈ range M, cov[Y m, Y m'; P]) ≤ C_bound := by
    let G (m' : ℕ) := (Δ * B_h ^ 2) * ∑ t₁ ∈ range L, ∑ t₂ ∈ range L,
      |processAutocov X P ((t₁ : ℤ) - (t₂ : ℤ) - ((m' : ℤ) - m) * S)|
    have hsq (θ : ℕ → ℕ → ℤ) : ∑ m' ∈ range M, ‖(Δ : ℂ) * ∑ t₁ ∈ range L, ∑ t₂ ∈ range L, (h t₁ :
        ℂ) * (h t₂ : ℂ) * (processAutocov X P ((t₁ : ℤ) - t₂ - ((m' : ℤ) - m) * S) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * ((θ t₁ t₂ : ℤ) : ℂ) * (Δ : ℂ))‖ ^ 2 ≤ (κ : ℝ) *
        B ^ 2 := by
      have hG_sum : ∑ m' ∈ range M, G m' ≤ (κ : ℝ) * B := by
        dsimp [G]; rw [← mul_sum]; exact (mul_le_mul_of_nonneg_left
          (triple_sum_abs_le_of_le_mul hγ hS hLS m) (by positivity)).trans_eq
          (by dsimp [B, Sγ]; ring)
      refine ((sum_le_sum fun m' _ ↦ ?_).trans_eq (sum_mul (range M) G B).symm).trans
        ((mul_le_mul_of_nonneg_right hG_sum hB_nn).trans_eq (by ring))
      have hGm : G m' ≤ B := (mul_le_mul_of_nonneg_left (double_sum_abs_le hγ L S ((m' : ℤ) - m))
        (by positivity)).trans_eq (by dsimp [B, Sγ]; ring)
      have hF :=
        norm_double_sum_taper_exp_le hΔ S ((m' : ℤ) - m) hBh_nn hh (processAutocov X P) ω θ
      rw [sq]; exact mul_le_mul hF (hF.trans hGm) (norm_nonneg _) ((norm_nonneg _).trans hF)
    have hcov_le : (∑ m' ∈ range M, cov[Y m, Y m'; P]) ≤ ∑ m' ∈ range M,
        (‖blockCrossCovDFT Δ L S ((m' : ℤ) - m) h (processAutocov X P) ω‖ ^ 2 +
         ‖blockCompCovDFT Δ L S ((m' : ℤ) - m) h (processAutocov X P) ω‖ ^ 2 +
         |blockCumulantCov Δ L S ((m' : ℤ) - m) h (fourthCumulant X P) ω|) :=
      sum_le_sum fun m' _ ↦ (hX.covariance_blockPeriodogram_eq hΔ L S m m' h ω).trans_le
        (add_le_add (le_refl _) (le_abs_self _))
    simp only [sum_add_distrib, blockCrossCovDFT_apply, blockCompCovDFT_apply] at hcov_le
    linarith [hsq fun t₁ t₂ ↦ (t₁ : ℤ) - t₂, hsq fun t₁ t₂ ↦ (t₁ : ℤ) + t₂,
      sum_abs_blockCumulantCov_le_of_bound Δ M hS m hBh_nn hh hK ω]
  have htot : (∑ m ∈ range M, ∑ m' ∈ range M, cov[Y m, Y m'; P]) ≤ (M : ℝ) * C_bound :=
    (sum_le_sum fun m _ ↦ hrow m).trans_eq (by simp only [sum_const, card_range, nsmul_eq_mul])
  exact (mul_le_mul_of_nonneg_left htot (sq_nonneg _)).trans_eq
    (by dsimp [C_bound, B, Sγ]; field_simp [(Nat.cast_pos.mpr hM).ne'])
/-- Finite-sample $O(1/M)$ variance bound for Welch's estimator for any unit taper. -/
theorem variance_welchEstimator_le_div_M {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ) (L : ℕ) {S : ℕ} (hS : 0 < S)
    {h : ℕ → ℝ} (hh : IsUnitTaper L h) (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|)) (ω : ℝ) :
    ∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ M : ℕ, 0 < M →
      Var[fun ω' ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω; P] ≤ C_L / (M : ℝ) := by
  have hSK : 0 ≤ ∑' q : ℤ × ℤ × ℤ, |fourthCumulant X P q.1 q.2.1 q.2.2| :=
    tsum_nonneg fun _ ↦ abs_nonneg _
  refine ⟨2 * (L : ℝ) * (Δ * (L : ℝ) * 1 ^ 2 * ∑' τ : ℤ, |processAutocov X P τ|) ^ 2 + Δ ^ 2 *
    (L : ℝ) ^ 2 * 1 ^ 4 * ∑' q : ℤ × ℤ × ℤ, |fourthCumulant X P q.1 q.2.1 q.2.2|, by positivity,
    fun M hM ↦ ?_⟩
  exact variance_welchEstimator_le_of_sup_bound hX hΔ hM hS (Nat.le_mul_of_pos_right L hS) h
    zero_le_one (fun t ht ↦ abs_le_one_iff_mul_self_le_one.mpr (by
      simpa only [sq] using (show h t ^ 2 ≤ 1 from (single_le_sum (fun i _ ↦ sq_nonneg (h i))
        ht).trans_eq (isUnitTaper_iff.mp hh)))) hγ hK ω
/-- Uniform $O(1/M)$ Welch variance bound for bounded-variation tapers when $L \le \kappa S$. -/
theorem variance_welchEstimator_le_div_M_of_boundedVar {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ) {M L S κ : ℕ}
    (hM : 0 < M) (hL : 0 < L) (hS : 0 < S) (hLS : L ≤ κ * S) {h : ℕ → ℕ → ℝ} {C_sup C_tv : ℝ}
    (hh : IsBoundedVarTaperFamily h C_sup C_tv) (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P
    τ|)) (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|)) (ω : ℝ) :
    Var[fun ω' ↦ welchEstimator Δ M L S (h L) (fun t ↦ X t ω') ω; P] ≤ (2 * (κ : ℝ) * C_sup ^ 4 *
      (Δ * ∑' τ : ℤ, |processAutocov X P τ|) ^ 2 + Δ ^ 2 * C_sup ^ 4 * ∑' q : ℤ × ℤ × ℤ,
      |fourthCumulant X P q.1 q.2.1 q.2.2|) / (M : ℝ) := by
  rw [isBoundedVarTaperFamily_iff] at hh; rcases hh with ⟨hC_nn, _, _, hh_sup, _⟩
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hsq : (C_sup / Real.sqrt L) ^ 2 = C_sup ^ 2 / L := by rw [div_pow, Real.sq_sqrt hL_pos.le]
  exact (variance_welchEstimator_le_of_sup_bound hX hΔ hM hS hLS (h L) (by positivity)
    (fun t ht ↦ hh_sup L t (mem_range.mp ht)) hγ hK ω).trans_eq (by
      rw [show (C_sup / Real.sqrt L) ^ 4 = ((C_sup / Real.sqrt L) ^ 2) ^ 2 by ring, hsq]
      field_simp [hL_pos.ne'])
/-- Uniform $O(1/M)$ Welch variance bound for `uniformTaper` when $L \le \kappa S$. -/
theorem variance_welchEstimator_uniformTaper_le {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ) {M L S κ : ℕ}
    (hM : 0 < M) (hL : 0 < L) (hS : 0 < S) (hLS : L ≤ κ * S) (hγ : Summable (fun τ : ℤ ↦
    |processAutocov X P τ|)) (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1
    q.2.2|)) (ω : ℝ) : Var[fun ω' ↦ welchEstimator Δ M L S (uniformTaper L) (fun t ↦ X t ω') ω; P]
    ≤ (2 * (κ : ℝ) * (Δ * ∑' τ : ℤ, |processAutocov X P τ|) ^ 2 + Δ ^ 2 * ∑' q : ℤ × ℤ × ℤ,
      |fourthCumulant X P q.1 q.2.1 q.2.2|) / (M : ℝ) := by
  simpa only [one_pow, mul_one] using variance_welchEstimator_le_div_M_of_boundedVar hX hΔ hM hL
    hS hLS isBoundedVarTaperFamily_uniformTaper hγ hK ω
end FiniteSampleVarianceBounds
end Papers.arxiv_2312_13643
