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

public import PaperLib.Statistics.TimeSeries.Autocovariance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fourth-Order Stationary Processes, Autocovariance, and Power Spectral Density

Foundational definitions and Fourier-pair theorems from Section 2.1 (Equations (1)–(2)) of
Lachlan C. Astfalck, Adam M. Sykulski, and Edward J. Cripps, *Debiasing Welch's Method for
Spectral Density Estimation* (`arXiv:2312.13643v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2312.13643».nyquistFreq`,
  `Papers.«arxiv-2312.13643».sin_mul_ne_zero_iff_of_mem_Icc`,
  `Papers.«arxiv-2312.13643».sin_mul_ne_zero_iff_of_mem_symm_Icc`.
- `Papers.«arxiv-2312.13643».IsFourthOrderStationary`,
  `Papers.«arxiv-2312.13643».processAutocov`,
  `Papers.«arxiv-2312.13643».fourthCumulant`,
  `Papers.«arxiv-2312.13643».IsFourthOrderStationary.exists_spectral_measure`,
  `Papers.«arxiv-2312.13643».IsFourthOrderStationary.integral_mul_four_eq`,
  `Papers.«arxiv-2312.13643».summable_abs_mul_self_iff_summable_abs`.
- `Papers.«arxiv-2312.13643».spectralDensity`,
  `Papers.«arxiv-2312.13643».ofReal_spectralDensity_eq_tsum`,
  `Papers.«arxiv-2312.13643».fourierInversion_spectralDensity_cos`,
  `Papers.«arxiv-2312.13643».fourierInversion_spectralDensity_exp`,
  `Papers.«arxiv-2312.13643».spectralDistribution`,
  `Papers.«arxiv-2312.13643».hasDerivAt_spectralDistribution`.

## Source correspondence

Corresponds to `arxiv.tex`, Section 2.1 (`\label{sec:spec_anal}`,
lines 67–83, Equations (1)–(2): `\label{eqn:riemann-stieltjes}`, `\label{eqn:fourier}`).

## Formalization notes

In Section 2.1 (line 76), absolute convergence of $\mathcal{K}(\tau_1, \tau_2, \tau_3)$ alone does
not imply absolute summability of $\gamma(\tau)$ (counterexample `constGaussianProcess` in
`Papers/arxiv-2312.13643/PeriodogramVariance.lean`, where $\mathcal{K} \equiv 0$ and
$\gamma \equiv 1$); downstream Fourier-series and asymptotic theorems therefore assume
`Summable (fun τ : ℤ ↦ |processAutocov X P τ|)` explicitly. See
`README.md#formalization-notes`.
-/

public section

open ComplexConjugate Filter Finset MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2312_13643

/-! ### Nyquist angular frequency and non-boundary characterization -/

section NyquistFrequency

/-- The Nyquist angular frequency $\omega_{\mathcal{N}} = \pi / \Delta$ in radians per unit time
for sampling interval $\Delta$. -/
noncomputable def nyquistFreq (Δ : ℝ) : ℝ := Real.pi / Δ

/-- Function-level definitional equality for `nyquistFreq`. -/
lemma nyquistFreq_def : nyquistFreq = fun Δ : ℝ ↦ Real.pi / Δ := by rfl

/-- Pointwise evaluation of `nyquistFreq`. -/
@[simp, grind =]
lemma nyquistFreq_apply (Δ : ℝ) : nyquistFreq Δ = Real.pi / Δ := by rfl

/-- Strict positivity of the Nyquist frequency when $\Delta > 0$. -/
theorem nyquistFreq_pos {Δ : ℝ} (hΔ : 0 < Δ) : 0 < nyquistFreq Δ :=
  div_pos Real.pi_pos hΔ

/-- On $[0, \omega_{\mathcal{N}}]$ with $\Delta > 0$, $\sin(\omega \Delta) \ne 0$ holds if and
only if $\omega \ne 0$ and $\omega \ne \omega_{\mathcal{N}}$. -/
theorem sin_mul_ne_zero_iff_of_mem_Icc {Δ : ℝ} (hΔ : 0 < Δ) {ω : ℝ}
    (hω : ω ∈ Set.Icc 0 (nyquistFreq Δ)) :
    Real.sin (ω * Δ) ≠ 0 ↔ ω ≠ 0 ∧ ω ≠ nyquistFreq Δ := by
  have hΔ0 : Δ ≠ 0 := hΔ.ne'
  constructor
  · intro hsin
    refine ⟨fun h0 ↦ hsin (by rw [h0, zero_mul, Real.sin_zero]), fun hN ↦ hsin ?_⟩
    rw [hN, nyquistFreq_apply, div_mul_cancel₀ _ hΔ0, Real.sin_pi]
  · rintro ⟨hne0, hneN⟩
    have hgt : 0 < ω := lt_of_le_of_ne hω.1 hne0.symm
    have hlt : ω < Real.pi / Δ := lt_of_le_of_ne hω.2 hneN
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos hgt hΔ) ((lt_div_iff₀ hΔ).mp hlt)).ne'

/-- On $[-\omega_{\mathcal{N}}, \omega_{\mathcal{N}}]$ with $\Delta > 0$, $\sin(\omega \Delta) \ne
0$ holds if and only if $\omega \ne 0$ and $|\omega| \ne \omega_{\mathcal{N}}$. -/
theorem sin_mul_ne_zero_iff_of_mem_symm_Icc {Δ : ℝ} (hΔ : 0 < Δ) {ω : ℝ}
    (hω : ω ∈ Set.Icc (-nyquistFreq Δ) (nyquistFreq Δ)) :
    Real.sin (ω * Δ) ≠ 0 ↔ ω ≠ 0 ∧ |ω| ≠ nyquistFreq Δ := by
  have h_abs_mem : |ω| ∈ Set.Icc 0 (nyquistFreq Δ) :=
    ⟨abs_nonneg ω, abs_le.mpr hω⟩
  have h_abs_iff := sin_mul_ne_zero_iff_of_mem_Icc hΔ h_abs_mem
  have hsin_abs : Real.sin (|ω| * Δ) ≠ 0 ↔ Real.sin (ω * Δ) ≠ 0 := by
    rcases le_total 0 ω with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, neg_mul, Real.sin_neg, neg_ne_zero]
  rw [← hsin_abs, h_abs_iff, abs_ne_zero]

end NyquistFrequency

/-! ### Section 2.1: Fourth-order stationary processes, autocovariance, and fourth cumulants -/

section FourthOrderStationary

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A discrete-time real-valued stochastic process $X : \mathbb{Z} \to \Omega \to \mathbb{R}$ is
fourth-order stationary with respect to $P$ if every coordinate belongs to $L^4(P)$, has zero
mean, and has shift-invariant second and fourth moments. -/
def IsFourthOrderStationary (X : ℤ → Ω → ℝ) (P : Measure Ω) : Prop :=
  (∀ t : ℤ, MemLp (X t) 4 P) ∧ (∀ t : ℤ, ∫ ω, X t ω ∂P = 0) ∧
    (∀ t s : ℤ, ∫ ω, X t ω * X s ω ∂P = ∫ ω, X (t - s) ω * X 0 ω ∂P) ∧
    (∀ t a b c : ℤ, ∫ ω, X t ω * X (t + a) ω * X (t + b) ω * X (t + c) ω ∂P =
      ∫ ω, X 0 ω * X a ω * X b ω * X c ω ∂P)

/-- Definitional equality for `IsFourthOrderStationary`. -/
lemma isFourthOrderStationary_def (X : ℤ → Ω → ℝ) (P : Measure Ω) :
    IsFourthOrderStationary X P = ((∀ t : ℤ, MemLp (X t) 4 P) ∧ (∀ t : ℤ, ∫ ω, X t ω ∂P = 0) ∧
      (∀ t s : ℤ, ∫ ω, X t ω * X s ω ∂P = ∫ ω, X (t - s) ω * X 0 ω ∂P) ∧
      (∀ t a b c : ℤ, ∫ ω, X t ω * X (t + a) ω * X (t + b) ω * X (t + c) ω ∂P =
        ∫ ω, X 0 ω * X a ω * X b ω * X c ω ∂P)) := by rfl

/-- Unfolding equivalence characterizing `IsFourthOrderStationary`. -/
@[simp, grind =]
lemma isFourthOrderStationary_iff {X : ℤ → Ω → ℝ} {P : Measure Ω} :
    IsFourthOrderStationary X P ↔ (∀ t : ℤ, MemLp (X t) 4 P) ∧ (∀ t : ℤ, ∫ ω, X t ω ∂P = 0) ∧
      (∀ t s : ℤ, ∫ ω, X t ω * X s ω ∂P = ∫ ω, X (t - s) ω * X 0 ω ∂P) ∧
      (∀ t a b c : ℤ, ∫ ω, X t ω * X (t + a) ω * X (t + b) ω * X (t + c) ω ∂P =
        ∫ ω, X 0 ω * X a ω * X b ω * X c ω ∂P) := by rfl

/-- Every coordinate of a fourth-order stationary process belongs to $L^4(P)$. -/
lemma IsFourthOrderStationary.memLp_four {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsFourthOrderStationary X P) (t : ℤ) : MemLp (X t) 4 P := hX.1 t

/-- On a finite measure space, every coordinate belongs to $L^2(P)$. -/
lemma IsFourthOrderStationary.memLp_two {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : IsFourthOrderStationary X P) (t : ℤ) : MemLp (X t) 2 P :=
  (hX.memLp_four t).mono_exponent (by norm_num)

/-- On a finite measure space, every coordinate is $P$-integrable. -/
lemma IsFourthOrderStationary.integrable {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : IsFourthOrderStationary X P) (t : ℤ) : Integrable (X t) P :=
  (hX.memLp_four t).integrable (by norm_num)

/-- Any pairwise product $X_{t_1} X_{t_2}$ belongs to $L^2(P)$. -/
lemma IsFourthOrderStationary.memLp_two_mul {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsFourthOrderStationary X P) (t₁ t₂ : ℤ) :
    MemLp (fun ω ↦ X t₁ ω * X t₂ ω) 2 P :=
  (hX.memLp_four t₁).mul (hX.memLp_four t₂) (r := 2)
    (hpqr := ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩)

/-- On a finite measure space, any pairwise product $X_{t_1} X_{t_2}$ is $P$-integrable. -/
lemma IsFourthOrderStationary.integrable_mul {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : IsFourthOrderStationary X P) (t₁ t₂ : ℤ) :
    Integrable (fun ω ↦ X t₁ ω * X t₂ ω) P := (hX.memLp_two_mul t₁ t₂).integrable one_le_two

/-- Any four-fold product $X_{t_1} X_{t_2} X_{t_3} X_{t_4}$ is $P$-integrable. -/
lemma IsFourthOrderStationary.integrable_mul_four {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsFourthOrderStationary X P) (t₁ t₂ t₃ t₄ : ℤ) :
    Integrable (fun ω ↦ X t₁ ω * X t₂ ω * X t₃ ω * X t₄ ω) P := by
  have htriple : ENNReal.HolderTriple 2 2 1 := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  exact ((hX.memLp_two_mul t₁ t₂).integrable_mul (hX.memLp_two_mul t₃ t₄)).congr
    (Eventually.of_forall fun ω ↦ by dsimp only [Pi.mul_apply]; ring)

/-- Every coordinate of a fourth-order stationary process has zero mean: $\int X_t \, dP = 0$. -/
lemma IsFourthOrderStationary.integral_eq_zero {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsFourthOrderStationary X P) (t : ℤ) : ∫ ω, X t ω ∂P = 0 := hX.2.1 t

/-- Second-order shift invariance: $\int X_t X_s \, dP = \int X_{t - s} X_0 \, dP$. -/
lemma IsFourthOrderStationary.integral_mul_eq {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsFourthOrderStationary X P) (t s : ℤ) :
    ∫ ω, X t ω * X s ω ∂P = ∫ ω, X (t - s) ω * X 0 ω ∂P := hX.2.2.1 t s

/-- Fourth-order shift invariance:
$\int X_t X_{t + a} X_{t + b} X_{t + c} \, dP = \int X_0 X_a X_b X_c \, dP$. -/
lemma IsFourthOrderStationary.integral_mul_four_shift {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsFourthOrderStationary X P) (t a b c : ℤ) :
    ∫ ω, X t ω * X (t + a) ω * X (t + b) ω * X (t + c) ω ∂P =
      ∫ ω, X 0 ω * X a ω * X b ω * X c ω ∂P := hX.2.2.2 t a b c

/-- The lag-$\tau$ autocovariance $\gamma(\tau) = \int X_\tau X_0 \, dP$. -/
noncomputable def processAutocov (X : ℤ → Ω → ℝ) (P : Measure Ω) (τ : ℤ) : ℝ :=
  ∫ ω, X τ ω * X 0 ω ∂P

/-- Function-level definitional equality for `processAutocov`. -/
lemma processAutocov_def (X : ℤ → Ω → ℝ) (P : Measure Ω) :
    processAutocov X P = fun τ : ℤ ↦ ∫ ω, X τ ω * X 0 ω ∂P := by rfl

/-- Pointwise evaluation of `processAutocov` at lag $\tau$. -/
@[simp, grind =]
lemma processAutocov_apply (X : ℤ → Ω → ℝ) (P : Measure Ω) (τ : ℤ) :
    processAutocov X P τ = ∫ ω, X τ ω * X 0 ω ∂P := by rfl

/-- For a fourth-order stationary process, $\int X_t X_s \, dP = \gamma(t - s)$. -/
theorem IsFourthOrderStationary.integral_mul_eq_processAutocov {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsFourthOrderStationary X P) (t s : ℤ) :
    ∫ ω, X t ω * X s ω ∂P = processAutocov X P (t - s) := hX.integral_mul_eq t s

/-- For a fourth-order stationary process, $\int X_t X_{t - \tau} \, dP = \gamma(\tau)$. -/
theorem IsFourthOrderStationary.integral_mul_sub_eq_processAutocov {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsFourthOrderStationary X P) (t τ : ℤ) :
    ∫ ω, X t ω * X (t - τ) ω ∂P = processAutocov X P τ := by
  rw [hX.integral_mul_eq_processAutocov t (t - τ), sub_sub_cancel]

/-- Evenness of the autocovariance sequence: $\gamma(-\tau) = \gamma(\tau)$. -/
@[grind =]
theorem IsFourthOrderStationary.processAutocov_neg {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsFourthOrderStationary X P) (τ : ℤ) :
    processAutocov X P (-τ) = processAutocov X P τ := by
  calc processAutocov X P (-τ) = processAutocov X P (0 - τ) := by rw [zero_sub]
    _ = ∫ ω, X 0 ω * X τ ω ∂P := (hX.integral_mul_eq_processAutocov 0 τ).symm
    _ = ∫ ω, X τ ω * X 0 ω ∂P := integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
    _ = processAutocov X P τ := by rfl

/-- The lag-$0$ autocovariance $\gamma(0) = \int X_0^2 \, dP$ is always nonnegative. -/
theorem processAutocov_zero_nonneg (X : ℤ → Ω → ℝ) (P : Measure Ω) :
    0 ≤ processAutocov X P 0 := integral_nonneg fun ω ↦ mul_self_nonneg (X 0 ω)

/-- For a fourth-order stationary process, $\mathrm{Cov}_P(X_t, X_s) = \gamma(t - s)$. -/
theorem IsFourthOrderStationary.cov_eq_processAutocov {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsFourthOrderStationary X P) (t s : ℤ) :
    cov[X t, X s; P] = processAutocov X P (t - s) := by
  rw [ProbabilityTheory.covariance, hX.integral_eq_zero t, hX.integral_eq_zero s]
  simp only [sub_zero]; exact hX.integral_mul_eq_processAutocov t s

/-- `ProbabilityTheory.autocovariance` coincides with `processAutocov`. -/
theorem IsFourthOrderStationary.autocovariance_eq_processAutocov {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsFourthOrderStationary X P) (τ : ℤ) :
    ProbabilityTheory.autocovariance X P τ = processAutocov X P τ := by
  simpa using hX.cov_eq_processAutocov τ 0

/-- Every fourth-order stationary process on a finite measure space is weakly stationary. -/
theorem IsFourthOrderStationary.isWeaklyStationary {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : IsFourthOrderStationary X P) :
    ProbabilityTheory.IsWeaklyStationary X P := by
  refine ⟨hX.memLp_two, fun t ↦ ?_, fun t s ↦ ?_⟩
  · rw [hX.integral_eq_zero t, hX.integral_eq_zero 0]
  · rw [hX.cov_eq_processAutocov t s, hX.cov_eq_processAutocov (t - s) 0, sub_zero]

/-- **Wiener–Khinchin spectral measure representation.** Every fourth-order stationary process on
a finite measure space admits a finite nonnegative spectral measure $\nu$ on the unit circle
representing its autocovariance sequence $\gamma(\tau) = \int_{S^1} z^\tau \, \mathrm{d}\nu(z)$.
-/
theorem IsFourthOrderStationary.exists_spectral_measure {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : IsFourthOrderStationary X P) :
    ∃ ν : Measure Circle, IsFiniteMeasure ν ∧
      ∀ τ : ℤ, (processAutocov X P τ : ℂ) = ∫ z : Circle, (z : ℂ) ^ τ ∂ν := by
  rcases hX.isWeaklyStationary.exists_spectral_measure with ⟨ν, hν, hrep⟩
  refine ⟨ν, hν, fun τ ↦ ?_⟩
  rw [← hX.autocovariance_eq_processAutocov τ, hrep τ]

/-- The fourth-order cumulant function $\mathcal{K}(\tau_1, \tau_2, \tau_3)$. -/
noncomputable def fourthCumulant (X : ℤ → Ω → ℝ) (P : Measure Ω) (τ₁ τ₂ τ₃ : ℤ) : ℝ :=
  (∫ ω, X 0 ω * X τ₁ ω * X τ₂ ω * X τ₃ ω ∂P) -
    processAutocov X P τ₁ * processAutocov X P (τ₂ - τ₃) -
    processAutocov X P τ₂ * processAutocov X P (τ₁ - τ₃) -
    processAutocov X P τ₃ * processAutocov X P (τ₁ - τ₂)

/-- Function-level definitional equality for `fourthCumulant`. -/
lemma fourthCumulant_def (X : ℤ → Ω → ℝ) (P : Measure Ω) :
    fourthCumulant X P = fun τ₁ τ₂ τ₃ : ℤ ↦ (∫ ω, X 0 ω * X τ₁ ω * X τ₂ ω * X τ₃ ω ∂P) -
      processAutocov X P τ₁ * processAutocov X P (τ₂ - τ₃) -
      processAutocov X P τ₂ * processAutocov X P (τ₁ - τ₃) -
      processAutocov X P τ₃ * processAutocov X P (τ₁ - τ₂) := by rfl

/-- Pointwise evaluation of `fourthCumulant` at lags $(\tau_1, \tau_2, \tau_3)$. -/
@[simp, grind =]
lemma fourthCumulant_apply (X : ℤ → Ω → ℝ) (P : Measure Ω) (τ₁ τ₂ τ₃ : ℤ) :
    fourthCumulant X P τ₁ τ₂ τ₃ = (∫ ω, X 0 ω * X τ₁ ω * X τ₂ ω * X τ₃ ω ∂P) -
      processAutocov X P τ₁ * processAutocov X P (τ₂ - τ₃) -
      processAutocov X P τ₂ * processAutocov X P (τ₁ - τ₃) -
      processAutocov X P τ₃ * processAutocov X P (τ₁ - τ₂) := by rfl

/-- **General four-index moment-cumulant expansion.** -/
theorem IsFourthOrderStationary.integral_mul_four_eq {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsFourthOrderStationary X P) (t₁ t₂ t₃ t₄ : ℤ) :
    ∫ ω, X t₁ ω * X t₂ ω * X t₃ ω * X t₄ ω ∂P =
      processAutocov X P (t₁ - t₂) * processAutocov X P (t₃ - t₄) +
        processAutocov X P (t₁ - t₃) * processAutocov X P (t₂ - t₄) +
        processAutocov X P (t₁ - t₄) * processAutocov X P (t₂ - t₃) +
        fourthCumulant X P (t₂ - t₁) (t₃ - t₁) (t₄ - t₁) := by
  have hshift : ∫ ω, X t₁ ω * X t₂ ω * X t₃ ω * X t₄ ω ∂P =
      ∫ ω, X 0 ω * X (t₂ - t₁) ω * X (t₃ - t₁) ω * X (t₄ - t₁) ω ∂P := by
    simpa only [add_sub_cancel] using hX.integral_mul_four_shift t₁ (t₂ - t₁) (t₃ - t₁) (t₄ - t₁)
  have h12 : processAutocov X P (t₂ - t₁) = processAutocov X P (t₁ - t₂) := by
    rw [← hX.processAutocov_neg (t₂ - t₁), neg_sub]
  have h13 : processAutocov X P (t₃ - t₁) = processAutocov X P (t₁ - t₃) := by
    rw [← hX.processAutocov_neg (t₃ - t₁), neg_sub]
  have h14 : processAutocov X P (t₄ - t₁) = processAutocov X P (t₁ - t₄) := by
    rw [← hX.processAutocov_neg (t₄ - t₁), neg_sub]
  rw [fourthCumulant_apply, hshift, h12, h13, h14, show (t₃ - t₁) - (t₄ - t₁) = t₃ - t₄ by ring,
    show (t₂ - t₁) - (t₄ - t₁) = t₂ - t₄ by ring, show (t₂ - t₁) - (t₃ - t₁) = t₂ - t₃ by ring]
  ring

/-- **Double-sum absolute summability equivalence.** -/
theorem summable_abs_mul_self_iff_summable_abs {γ : ℤ → ℝ} :
    Summable (fun p : ℤ × ℤ ↦ |γ p.1 * γ p.2|) ↔ Summable (fun τ : ℤ ↦ |γ τ|) := by
  constructor
  · intro hprod
    by_cases hzero : ∀ τ : ℤ, γ τ = 0
    · simp only [hzero, abs_zero]; exact summable_zero
    · push Not at hzero; rcases hzero with ⟨τ₀, hτ₀⟩
      have hslice : Summable (fun τ : ℤ ↦ |γ τ * γ τ₀|) :=
        hprod.comp_injective fun a b hab ↦ (Prod.mk.inj hab).1
      have hslice' : Summable (fun τ : ℤ ↦ |γ τ₀| * |γ τ|) :=
        hslice.congr fun τ ↦ by rw [abs_mul, mul_comm]
      simpa [inv_mul_cancel_left₀ (abs_ne_zero.mpr hτ₀)] using hslice'.mul_left |γ τ₀|⁻¹
  · intro hsum
    exact (Summable.mul_of_nonneg hsum hsum (fun _ ↦ abs_nonneg _)
      (fun _ ↦ abs_nonneg _)).congr fun p ↦ (abs_mul (γ p.1) (γ p.2)).symm

end FourthOrderStationary

/-! ### Section 2.1: Power spectral density, Fourier pair, and spectral distribution function -/

section SpectralDensity

/-- The power spectral density
$f(\omega) = \Delta \sum_{\tau \in \mathbb{Z}} \gamma(\tau) \cos(\omega \tau \Delta)$. -/
noncomputable def spectralDensity (Δ : ℝ) (γ : ℤ → ℝ) (ω : ℝ) : ℝ :=
  Δ * ∑' τ : ℤ, γ τ * Real.cos (ω * (τ : ℝ) * Δ)

/-- Function-level definitional equality for `spectralDensity`. -/
lemma spectralDensity_def (Δ : ℝ) (γ : ℤ → ℝ) :
    spectralDensity Δ γ = fun ω : ℝ ↦ Δ * ∑' τ : ℤ, γ τ * Real.cos (ω * (τ : ℝ) * Δ) := by rfl

/-- Pointwise evaluation of `spectralDensity` at angular frequency $\omega$. -/
@[simp, grind =]
lemma spectralDensity_apply (Δ : ℝ) (γ : ℤ → ℝ) (ω : ℝ) :
    spectralDensity Δ γ ω = Δ * ∑' τ : ℤ, γ τ * Real.cos (ω * (τ : ℝ) * Δ) := by rfl

/-- Evenness of the power spectral density: $f(-\omega) = f(\omega)$. -/
@[grind =]
theorem spectralDensity_neg (Δ : ℝ) (γ : ℤ → ℝ) (ω : ℝ) :
    spectralDensity Δ γ (-ω) = spectralDensity Δ γ ω := by
  simp only [spectralDensity_apply]; congr 1; refine tsum_congr fun τ ↦ ?_
  rw [show -ω * (τ : ℝ) * Δ = -(ω * (τ : ℝ) * Δ) by ring, Real.cos_neg]

/-- Periodicity of the power spectral density with period $2\pi / \Delta$ when $\Delta \ne 0$. -/
theorem spectralDensity_periodic {Δ : ℝ} (hΔ : Δ ≠ 0) (γ : ℤ → ℝ) (ω : ℝ) :
    spectralDensity Δ γ (ω + 2 * Real.pi / Δ) = spectralDensity Δ γ ω := by
  simp only [spectralDensity_apply]; congr 1; refine tsum_congr fun τ ↦ ?_
  rw [show (ω + 2 * Real.pi / Δ) * (τ : ℝ) * Δ =
    ω * (τ : ℝ) * Δ + (τ : ℝ) * (2 * Real.pi) by field_simp [hΔ], Real.cos_add_int_mul_two_pi]

private lemma summable_mul_cos {γ : ℤ → ℝ} (hsum : Summable (fun τ : ℤ ↦ |γ τ|))
    (Δ ω : ℝ) : Summable (fun τ : ℤ ↦ γ τ * Real.cos (ω * (τ : ℝ) * Δ)) :=
  Summable.of_norm_bounded hsum fun τ ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private lemma exp_neg_I_add_exp_I (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) + Complex.exp (Complex.I * (θ : ℂ)) =
      2 * (Real.cos θ : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos, show -Complex.I * (θ : ℂ) = -(θ : ℂ) * Complex.I by ring,
    show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring]; ring

/-- **Complex two-sided Fourier series representation of the power spectral density.** -/
theorem ofReal_spectralDensity_eq_tsum (Δ : ℝ) {γ : ℤ → ℝ}
    (hsym : ∀ τ : ℤ, γ (-τ) = γ τ) (hsum : Summable (fun τ : ℤ ↦ |γ τ|)) (ω : ℝ) :
    (spectralDensity Δ γ ω : ℂ) =
      (Δ : ℂ) * ∑' τ : ℤ,
        (γ τ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ) * (Δ : ℂ)) := by
  let g : ℤ → ℂ := fun τ ↦ (γ τ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ) * (Δ : ℂ))
  have hg_sum : Summable g := Summable.of_norm_bounded hsum fun τ ↦ by
    dsimp only [g]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show -Complex.I * (ω : ℂ) * (τ : ℂ) * (Δ : ℂ) =
        ((-(ω * (τ : ℝ) * Δ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hg_neg_sum : Summable (fun τ : ℤ ↦ g (-τ)) := (Equiv.neg ℤ).summable_iff.mpr hg_sum
  have hg_neg : (∑' τ : ℤ, g (-τ)) = ∑' τ : ℤ, g τ := (Equiv.neg ℤ).tsum_eq g
  have hpair (τ : ℤ) :
      g τ + g (-τ) = 2 * ((γ τ * Real.cos (ω * (τ : ℝ) * Δ) : ℝ) : ℂ) := by
    dsimp only [g]; rw [hsym τ, Int.cast_neg,
      show -Complex.I * (ω : ℂ) * -(τ : ℂ) * (Δ : ℂ) =
        Complex.I * ((ω * (τ : ℝ) * Δ : ℝ) : ℂ) by push_cast; ring,
      show -Complex.I * (ω : ℂ) * (τ : ℂ) * (Δ : ℂ) =
        -Complex.I * ((ω * (τ : ℝ) * Δ : ℝ) : ℂ) by push_cast; ring,
      ← mul_add, exp_neg_I_add_exp_I, Complex.ofReal_mul]; ring
  have htwo : 2 * (∑' τ : ℤ, g τ) =
      2 * ∑' τ : ℤ, ((γ τ * Real.cos (ω * (τ : ℝ) * Δ) : ℝ) : ℂ) := by
    calc 2 * (∑' τ : ℤ, g τ) = (∑' τ : ℤ, g τ) + (∑' τ : ℤ, g (-τ)) := by rw [hg_neg, two_mul]
      _ = ∑' τ : ℤ, (g τ + g (-τ)) := (hg_sum.tsum_add hg_neg_sum).symm
      _ = ∑' τ : ℤ, 2 * ((γ τ * Real.cos (ω * (τ : ℝ) * Δ) : ℝ) : ℂ) := tsum_congr hpair
      _ = 2 * ∑' τ : ℤ, ((γ τ * Real.cos (ω * (τ : ℝ) * Δ) : ℝ) : ℂ) := tsum_mul_left
  rw [spectralDensity_apply, Complex.ofReal_mul, Complex.ofReal_tsum,
    ← mul_left_cancel₀ two_ne_zero htwo]

/-- Uniform bound on the power spectral density:
$|f(\omega)| \le \Delta \sum_{\tau \in \mathbb{Z}} |\gamma(\tau)|$ for $\Delta \ge 0$. -/
theorem abs_spectralDensity_le {Δ : ℝ} (hΔ : 0 ≤ Δ) {γ : ℤ → ℝ}
    (hsum : Summable (fun τ : ℤ ↦ |γ τ|)) (ω : ℝ) :
    |spectralDensity Δ γ ω| ≤ Δ * ∑' τ : ℤ, |γ τ| := by
  rw [spectralDensity_apply, abs_mul, abs_of_nonneg hΔ]
  refine mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm
    (summable_mul_cos hsum Δ ω).norm).trans ?_) hΔ
  refine Summable.tsum_le_tsum (fun τ ↦ ?_) (summable_mul_cos hsum Δ ω).norm hsum
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- Under absolute summability of $\gamma$, $f(\omega)$ is continuous on $\mathbb{R}$. -/
theorem continuous_spectralDensity (Δ : ℝ) {γ : ℤ → ℝ}
    (hsum : Summable (fun τ : ℤ ↦ |γ τ|)) : Continuous (spectralDensity Δ γ) := by
  rw [spectralDensity_def]
  refine continuous_const.mul (continuous_tsum (fun τ ↦ by fun_prop) hsum fun τ ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- Under absolute summability of $\gamma$, $f(\omega)$ is uniformly continuous on
$[-\pi/\Delta, \pi/\Delta]$. -/
theorem uniformContinuousOn_spectralDensity (Δ : ℝ) {γ : ℤ → ℝ}
    (hsum : Summable (fun τ : ℤ ↦ |γ τ|)) :
    UniformContinuousOn (spectralDensity Δ γ) (Set.Icc (-Real.pi / Δ) (Real.pi / Δ)) :=
  isCompact_Icc.uniformContinuousOn_of_continuous (continuous_spectralDensity Δ hsum).continuousOn

/-- Under absolute summability of $\gamma$, $f(\omega)$ is interval-integrable on $[a, b]$. -/
theorem intervalIntegrable_spectralDensity (Δ : ℝ) {γ : ℤ → ℝ}
    (hsum : Summable (fun τ : ℤ ↦ |γ τ|)) (a b : ℝ) :
    IntervalIntegrable (spectralDensity Δ γ) volume a b :=
  (continuous_spectralDensity Δ hsum).intervalIntegrable a b

private lemma intervalIntegral_tsum_of_norm_bounded {F : ℤ → ℝ → ℝ} {bound : ℤ → ℝ}
    (a b : ℝ) (hF_cont : ∀ k : ℤ, Continuous (F k))
    (h_bound : ∀ k : ℤ, ∀ t : ℝ, |F k t| ≤ bound k) (hsum : Summable bound) :
    (∫ t in a..b, ∑' k : ℤ, F k t) = ∑' k : ℤ, ∫ t in a..b, F k t := by
  symm; refine HasSum.tsum_eq ?_
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ ↦ bound k) (fun k ↦ (hF_cont k).aestronglyMeasurable)
    (fun k ↦ Eventually.of_forall fun t _ ↦ by simpa [Real.norm_eq_abs] using h_bound k t)
    (Eventually.of_forall fun _ _ ↦ hsum) intervalIntegrable_const
    (Eventually.of_forall fun t _ ↦ (Summable.of_norm_bounded hsum fun k ↦ by
      simpa [Real.norm_eq_abs] using h_bound k t).hasSum)

/-- Orthogonality integral of $\cos(\varphi - u m \Delta)$ over $[-\pi/\Delta, \pi/\Delta]$. -/
theorem intervalIntegral_cos_phase_sub (φ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (m : ℤ) :
    (∫ u in (-Real.pi / Δ)..(Real.pi / Δ), Real.cos (φ - u * (m : ℝ) * Δ)) =
      if m = 0 then (2 * Real.pi / Δ) * Real.cos φ else 0 := by
  have hΔ0 : Δ ≠ 0 := hΔ.ne'
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, sub_zero, ↓reduceIte,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  · rw [ite_eq_right hm]
    have hm0 : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    let G : ℝ → ℝ := fun u ↦ -Real.sin (φ - u * (m : ℝ) * Δ) / ((m : ℝ) * Δ)
    have hderiv : ∀ u ∈ Set.uIcc (-Real.pi / Δ) (Real.pi / Δ),
        HasDerivAt G (Real.cos (φ - u * (m : ℝ) * Δ)) u := by
      intro u _
      have h_lin : HasDerivAt (fun x : ℝ ↦ x * ((m : ℝ) * Δ)) ((m : ℝ) * Δ) u := by
        simpa using (hasDerivAt_id u).mul_const ((m : ℝ) * Δ)
      have h_inner : HasDerivAt (fun x : ℝ ↦ φ - x * (m : ℝ) * Δ) (-((m : ℝ) * Δ)) u := by
        simpa only [mul_assoc] using h_lin.const_sub φ
      have h_sin : HasDerivAt (fun x : ℝ ↦ -Real.sin (φ - x * (m : ℝ) * Δ))
          (Real.cos (φ - u * (m : ℝ) * Δ) * ((m : ℝ) * Δ)) u := by
        convert (h_inner.sin).neg using 1; ring
      convert h_sin.div_const ((m : ℝ) * Δ) using 1; field_simp [hm0, hΔ0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Continuous.intervalIntegrable (by fun_prop)) _ _)]; dsimp only [G]
    rw [show φ - (-Real.pi / Δ) * (m : ℝ) * Δ =
      (φ - (Real.pi / Δ) * (m : ℝ) * Δ) + (m : ℝ) * (2 * Real.pi) by field_simp [hΔ0]; ring,
      Real.sin_add_int_mul_two_pi, sub_self]

private lemma intervalIntegral_cos_sub_mul_cos (ω : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (k τ : ℤ) :
    (∫ u in (-Real.pi / Δ)..(Real.pi / Δ),
        Real.cos ((ω - u) * (k : ℝ) * Δ) * Real.cos (u * (τ : ℝ) * Δ)) =
      (Real.pi / Δ) *
        ((if k = τ then Real.cos (ω * (τ : ℝ) * Δ) else 0) +
          (if k = -τ then Real.cos (ω * (τ : ℝ) * Δ) else 0)) := by
  have htrig : (fun u : ℝ ↦ Real.cos ((ω - u) * (k : ℝ) * Δ) * Real.cos (u * (τ : ℝ) * Δ)) =
      fun u : ℝ ↦ 2⁻¹ * (Real.cos (ω * (k : ℝ) * Δ - u * ((k - τ : ℤ) : ℝ) * Δ) +
        Real.cos (ω * (k : ℝ) * Δ - u * ((k + τ : ℤ) : ℝ) * Δ)) := by
    ext u
    rw [show ω * (k : ℝ) * Δ - u * ((k - τ : ℤ) : ℝ) * Δ =
        (ω - u) * (k : ℝ) * Δ + u * (τ : ℝ) * Δ by push_cast; ring,
      show ω * (k : ℝ) * Δ - u * ((k + τ : ℤ) : ℝ) * Δ =
        (ω - u) * (k : ℝ) * Δ - u * (τ : ℝ) * Δ by push_cast; ring,
      Real.cos_add, Real.cos_sub]; ring
  rw [htrig, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral_cos_phase_sub (ω * (k : ℝ) * Δ) hΔ (k - τ),
    intervalIntegral_cos_phase_sub (ω * (k : ℝ) * Δ) hΔ (k + τ)]
  have hsub : (if k - τ = 0 then (2 * Real.pi / Δ) * Real.cos (ω * (k : ℝ) * Δ) else 0) =
      (2 * Real.pi / Δ) * (if k = τ then Real.cos (ω * (τ : ℝ) * Δ) else 0) := by
    by_cases hkt : k = τ
    · subst hkt; simp
    · simp [hkt, sub_ne_zero.mpr hkt]
  have hadd : (if k + τ = 0 then (2 * Real.pi / Δ) * Real.cos (ω * (k : ℝ) * Δ) else 0) =
      (2 * Real.pi / Δ) * (if k = -τ then Real.cos (ω * (τ : ℝ) * Δ) else 0) := by
    by_cases hkt : k = -τ
    · subst hkt; simp [Real.cos_neg]
    · simp [hkt, show k + τ ≠ 0 by omega]
  rw [hsub, hadd]; ring

/-- **Shifted Fourier cosine integral of the power spectral density.** -/
theorem integral_spectralDensity_sub_mul_cos {Δ : ℝ} (hΔ : 0 < Δ) {γ : ℤ → ℝ}
    (hsym : ∀ τ : ℤ, γ (-τ) = γ τ) (hsum : Summable (fun τ : ℤ ↦ |γ τ|)) (ω : ℝ) (τ : ℤ) :
    (∫ u in (-Real.pi / Δ)..(Real.pi / Δ),
        spectralDensity Δ γ (ω - u) * Real.cos (u * (τ : ℝ) * Δ)) =
      2 * Real.pi * γ τ * Real.cos (ω * (τ : ℝ) * Δ) := by
  have hΔ0 : Δ ≠ 0 := hΔ.ne'
  have h_integrand :
      (fun u : ℝ ↦ spectralDensity Δ γ (ω - u) * Real.cos (u * (τ : ℝ) * Δ)) =
        fun u : ℝ ↦ Δ * ∑' k : ℤ,
          γ k * (Real.cos ((ω - u) * (k : ℝ) * Δ) * Real.cos (u * (τ : ℝ) * Δ)) := by
    ext u; rw [spectralDensity_apply, mul_assoc, ← tsum_mul_right]; simp only [mul_assoc]
  rw [h_integrand, intervalIntegral.integral_const_mul,
    intervalIntegral_tsum_of_norm_bounded (-Real.pi / Δ) (Real.pi / Δ) (fun k ↦ by fun_prop)
      (fun k u ↦ by
        rw [← mul_assoc, abs_mul, abs_mul]
        exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (Real.abs_cos_le_one _)).trans
          (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))) hsum]
  have hterm (k : ℤ) :
      (∫ u in (-Real.pi / Δ)..(Real.pi / Δ),
          γ k * (Real.cos ((ω - u) * (k : ℝ) * Δ) * Real.cos (u * (τ : ℝ) * Δ))) =
        (Real.pi / Δ) * ((if k = τ then γ τ * Real.cos (ω * (τ : ℝ) * Δ) else 0) +
          (if k = -τ then γ (-τ) * Real.cos (ω * (τ : ℝ) * Δ) else 0)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral_cos_sub_mul_cos ω hΔ k τ]
    split_ifs with h1 h2 h2
    · rw [h1, ← h2, ← h1]; ring
    · rw [h1]; ring
    · rw [h2]; ring
    · ring
  simp_rw [hterm, tsum_mul_left]
  have hsum1 : Summable (fun k : ℤ ↦ if k = τ then γ τ * Real.cos (ω * (τ : ℝ) * Δ) else 0) :=
    summable_of_ne_finset_zero (s := {τ}) fun k hk ↦ ite_eq_right (Finset.notMem_singleton.mp hk)
  have hsum2 : Summable (fun k : ℤ ↦ if k = -τ then γ (-τ) * Real.cos (ω * (τ : ℝ) * Δ) else 0) :=
    summable_of_ne_finset_zero (s := {-τ}) fun k hk ↦ ite_eq_right (Finset.notMem_singleton.mp hk)
  rw [hsum1.tsum_add hsum2, tsum_ite_eq, tsum_ite_eq, hsym τ]; field_simp [hΔ0]; ring

/-- **Fourier Pair Inversion Theorem (cosine form).** -/
theorem fourierInversion_spectralDensity_cos {Δ : ℝ} (hΔ : 0 < Δ) {γ : ℤ → ℝ}
    (hsym : ∀ τ : ℤ, γ (-τ) = γ τ) (hsum : Summable (fun τ : ℤ ↦ |γ τ|)) (τ : ℤ) :
    (2 * Real.pi)⁻¹ *
        (∫ ω in (-Real.pi / Δ)..(Real.pi / Δ),
          spectralDensity Δ γ ω * Real.cos (ω * (τ : ℝ) * Δ)) = γ τ := by
  have h0 := integral_spectralDensity_sub_mul_cos hΔ hsym hsum 0 τ
  simp only [zero_sub, spectralDensity_neg, zero_mul, Real.cos_zero, mul_one] at h0
  rw [h0, inv_mul_cancel_left₀ (by positivity) (γ τ)]

private lemma intervalIntegral_spectralDensity_mul_sin (Δ : ℝ) (γ : ℤ → ℝ) (τ : ℤ) :
    (∫ ω in (-Real.pi / Δ)..(Real.pi / Δ),
        spectralDensity Δ γ ω * Real.sin (ω * (τ : ℝ) * Δ)) = 0 := by
  let g : ℝ → ℝ := fun ω ↦ spectralDensity Δ γ ω * Real.sin (ω * (τ : ℝ) * Δ)
  have hodd (ω : ℝ) : g (-ω) = -g ω := by
    dsimp only [g]
    rw [spectralDensity_neg, show -ω * (τ : ℝ) * Δ = -(ω * (τ : ℝ) * Δ) by ring,
      Real.sin_neg, mul_neg]
  have hcomp : (∫ ω in (-Real.pi / Δ)..(Real.pi / Δ), g (-ω)) =
      ∫ ω in (-Real.pi / Δ)..(Real.pi / Δ), g ω := by
    rw [intervalIntegral.integral_comp_neg]; simp [neg_div]
  have hneg : (∫ ω in (-Real.pi / Δ)..(Real.pi / Δ), g (-ω)) =
      -(∫ ω in (-Real.pi / Δ)..(Real.pi / Δ), g ω) := by
    simp_rw [hodd, intervalIntegral.integral_neg]
  linarith

/-- **Fourier Pair Inversion Theorem (complex exponential form).** -/
theorem fourierInversion_spectralDensity_exp {Δ : ℝ} (hΔ : 0 < Δ) {γ : ℤ → ℝ}
    (hsym : ∀ τ : ℤ, γ (-τ) = γ τ) (hsum : Summable (fun τ : ℤ ↦ |γ τ|)) (τ : ℤ) :
    (2 * Real.pi : ℂ)⁻¹ *
        (∫ ω in (-Real.pi / Δ)..(Real.pi / Δ),
          (spectralDensity Δ γ ω : ℂ) *
            Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ) * (Δ : ℂ))) = (γ τ : ℂ) := by
  have hf_cont : Continuous (spectralDensity Δ γ) := continuous_spectralDensity Δ hsum
  have h_euler :
      (fun ω : ℝ ↦ (spectralDensity Δ γ ω : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ) * (Δ : ℂ))) =
        fun ω : ℝ ↦ ((spectralDensity Δ γ ω * Real.cos (ω * (τ : ℝ) * Δ) : ℝ) : ℂ) +
          Complex.I * ((spectralDensity Δ γ ω * Real.sin (ω * (τ : ℝ) * Δ) : ℝ) : ℂ) := by
    ext ω
    rw [show Complex.I * (ω : ℂ) * (τ : ℂ) * (Δ : ℂ) =
      ((ω * (τ : ℝ) * Δ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    push_cast; ring
  have hint_cos : IntervalIntegrable
      (fun ω : ℝ ↦ ((spectralDensity Δ γ ω * Real.cos (ω * (τ : ℝ) * Δ) : ℝ) : ℂ))
      volume (-Real.pi / Δ) (Real.pi / Δ) := (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hint_sin : IntervalIntegrable
      (fun ω : ℝ ↦ Complex.I * ((spectralDensity Δ γ ω * Real.sin (ω * (τ : ℝ) * Δ) : ℝ) : ℂ))
      volume (-Real.pi / Δ) (Real.pi / Δ) := (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [h_euler, intervalIntegral.integral_add hint_cos hint_sin,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, intervalIntegral_spectralDensity_mul_sin]
  simp only [Complex.ofReal_zero, mul_zero, add_zero]
  exact_mod_cast fourierInversion_spectralDensity_cos hΔ hsym hsum τ

/-- The cumulative power spectral distribution function
$F(\omega) = \int_{-\pi/\Delta}^{\omega} f(u) \, du$. -/
noncomputable def spectralDistribution (Δ : ℝ) (γ : ℤ → ℝ) (ω : ℝ) : ℝ :=
  ∫ u in (-Real.pi / Δ)..ω, spectralDensity Δ γ u

/-- Function-level definitional equality for `spectralDistribution`. -/
lemma spectralDistribution_def (Δ : ℝ) (γ : ℤ → ℝ) :
    spectralDistribution Δ γ = fun ω : ℝ ↦ ∫ u in (-Real.pi / Δ)..ω, spectralDensity Δ γ u := by
  rfl

/-- Pointwise evaluation of `spectralDistribution` at frequency $\omega$. -/
@[simp, grind =]
lemma spectralDistribution_apply (Δ : ℝ) (γ : ℤ → ℝ) (ω : ℝ) :
    spectralDistribution Δ γ ω = ∫ u in (-Real.pi / Δ)..ω, spectralDensity Δ γ u := by rfl

/-- **Fundamental Theorem of Calculus for the spectral distribution function ($\mathrm{d}F(\omega)
= f(\omega)\mathrm{d}\omega$).** -/
theorem hasDerivAt_spectralDistribution (Δ : ℝ) {γ : ℤ → ℝ}
    (hsum : Summable (fun τ : ℤ ↦ |γ τ|)) (ω : ℝ) :
    HasDerivAt (spectralDistribution Δ γ) (spectralDensity Δ γ ω) ω :=
  intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_spectralDensity Δ hsum (-Real.pi / Δ) ω)
    ((continuous_spectralDensity Δ hsum).stronglyMeasurableAtFilter volume (nhds ω))
    (continuous_spectralDensity Δ hsum).continuousAt

end SpectralDensity

end Papers.arxiv_2312_13643
