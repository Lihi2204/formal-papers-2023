module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Loskot, "A Pulse-Shape Binary
   Multiplex Modulation", arXiv:2301.01492 (v1), https://arxiv.org/abs/2301.01492. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2301_01492.PulseAndFourier
public import Papers.arxiv_2301_01492.SequenceDesigns

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

/-!
# Received Signal Structure, Noise Correlation, and Binary Multiplexing

Formalization of Section 3 (multipath received signal decomposition, effective channel tap
responses, and threshold ISI counting), Section 4 (exact two-component PSBM ISI structure, PSBM
matched-filter AWGN output, two-tap FIR and general stationary correlated-noise variance formulas,
and two-stream binary multiplexing), Section 4.1 (sequential interference cancellation), and
Section 4.2–4.3 stride-2 correlator noise variances (including the Section 4.3 spreading SNR
variance discrepancy) of Pavel Loskot, "A Pulse-Shape Binary Multiplex Modulation"
(`arXiv:2301.01492v1`).

## Main declarations

* `Papers.«arxiv-2301.01492».multipathTapResponse`: Effective discrete-time multipath channel tap
  response combining path attenuations, delays, pulse shape, symbol period, and timing offset,
  with `multipathTapResponse_def` and `multipathTapResponse_apply`.
* `Papers.«arxiv-2301.01492».multipath_matched_filter_decomposition` and
  `Papers.«arxiv-2301.01492».multipath_matched_filter_isi_decomposition`: Decomposition of the
  synchronous multipath matched-filter output into symbol-spaced tap convolutions and desired
  signal plus intersymbol interference plus additive noise.
* `Papers.«arxiv-2301.01492».multipathTapResponse_single_path_symm`: Tap norm symmetry under lag
  negation for a zero-delay single-path channel with zero timing offset and even pulse shape.
* `Papers.«arxiv-2301.01492».isiCountFin`,
  `Papers.«arxiv-2301.01492».isiCountFin_even_of_symm`, and
  `Papers.«arxiv-2301.01492».multipath_isiCountFin_even`: Threshold ISI component count on a
  finite index set and parity results under symmetry.
* `Papers.«arxiv-2301.01492».psbm_multipathTapResponse_eq`,
  `Papers.«arxiv-2301.01492».psbm_isi_set_eq`, and
  `Papers.«arxiv-2301.01492».psbm_isiCountFin_eq_two`: Exact PSBM single-path tap response
  (`1` at lag `0`, `1 / 2` at lags `±1`, `0` elsewhere), exact nonzero threshold ISI support
  `{-1, 1}` for `0 ≤ μ < 1 / 2`, and exact threshold ISI count `2`.
* `Papers.«arxiv-2301.01492».psbm_awgn_matched_filter`: Bridge from the continuous-time PSBM
  matched-filter integral `psbm_matched_filter_sum` to the discrete AWGN sample `psbmSample`.
* `Papers.«arxiv-2301.01492».firNoise`, `Papers.«arxiv-2301.01492».firNoise_mean_zero`,
  `Papers.«arxiv-2301.01492».firNoise_autocorr`, and
  `Papers.«arxiv-2301.01492».firNoise_uncorrelated_of_two_le_abs_sub`: Two-tap moving-average FIR
  noise model, zero-mean preservation, exact stationary autocorrelation (`σw ^ 2` at lag `0`,
  `σw ^ 2 / 2` at lag `±1`, and `0` for `|n - m| ≥ 2`), and vanishing correlation at lag
  separation `≥ 2`.
* `Papers.«arxiv-2301.01492».firNoise_sum_telescope`,
  `Papers.«arxiv-2301.01492».firNoise_sum_variance`,
  `Papers.«arxiv-2301.01492».firNoise_sum_variance_real`,
  `Papers.«arxiv-2301.01492».firNoise_sum_variance_gt_uncorrelated`, and
  `Papers.«arxiv-2301.01492».twoPilot_noise_sum_variance`: Telescoping identity for consecutive FIR
  noise sums, `(2 * N - 1) * σw ^ 2` sum-variance formula, strict excess over uncorrelated noise
  variance `N * σw ^ 2` for `N ≥ 2` and `σw ≠ 0`, and the `3 * σw ^ 2` two-pilot noise variance.
* `Papers.«arxiv-2301.01492».correlated_noise_sum_variance`,
  `Papers.«arxiv-2301.01492».correlated_noise_stride2_weighted_variance`,
  `Papers.«arxiv-2301.01492».alternatingPilotData_noise_variance`,
  `Papers.«arxiv-2301.01492».nyquist_repetition_noise_variance`,
  `Papers.«arxiv-2301.01492».psbm_repetition_noise_variance`, and
  `Papers.«arxiv-2301.01492».spreading_correlator_noise_variance`: General Eq. (20) correlated-noise
  contiguous sum variance `(2 * N - 1) * σw ^ 2`, general stride-2 weighted noise variance
  `(∑ n < N, ‖c n‖ ^ 2) * σw ^ 2`, and exact noise variances for alternating pilot-data combining
  (`(N + 1) * σw ^ 2`), Nyquist repetition combining (`N * σw ^ 2`), PSBM repetition combining
  (`(2 * N₁ - 1) * σw ^ 2`), and orthogonal spreading correlators (`N * σw ^ 2`).
* `Papers.«arxiv-2301.01492».erratum_spreading_snr_variance_discrepancy` and
  `Papers.«arxiv-2301.01492».erratum_spreading_snr_variance_witness`: General proof and concrete
  probability-space witness refuting the Section 4.3 claim that the spreading correlator noise
  variance grows as `(2 * N - 1) * σw ^ 2` with SNR proportional to `N ^ 2 / (2 * N - 1)`.
* `Papers.«arxiv-2301.01492».multiplexStreams`, `Papers.«arxiv-2301.01492».multiplexStreams_odd`,
  `Papers.«arxiv-2301.01492».multiplexStreams_even`,
  `Papers.«arxiv-2301.01492».psbm_multiplex_odd`,
  `Papers.«arxiv-2301.01492».psbm_multiplex_even`,
  `Papers.«arxiv-2301.01492».sic_odd_recovery`, and
  `Papers.«arxiv-2301.01492».sic_even_recovery`: Interleaved two-stream multiplexing (`2 * k - 1`
  for stream `a` and `2 * k` for stream `b`), PSBM sample expansions, and symbol-by-symbol
  sequential interference cancellation identities.

## Source correspondence

From `main3.tex` (`arXiv:2301.01492v1`):

* Section 3, Eqs. (13)–(14) (`main3.tex:278–296`): `multipathTapResponse`,
  `multipath_matched_filter_decomposition`, `multipath_matched_filter_isi_decomposition`.
* Section 3, threshold ISI count `ISI(μ)` (Eq. (15), `main3.tex:305–320`):
  `multipathTapResponse_single_path_symm`, `isiCountFin`, `isiCountFin_even_of_symm`,
  `multipath_isiCountFin_even`, `psbm_multipathTapResponse_eq`, `psbm_isi_set_eq`,
  `psbm_isiCountFin_eq_two`.
* Section 4, Eq. (19) (`main3.tex:381–389`): `psbm_awgn_matched_filter`.
* Section 4, Eqs. (20)–(22) and FIR noise displays (`main3.tex:394–410`): `firNoise`,
  `firNoise_mean_zero`, `firNoise_autocorr`, `firNoise_uncorrelated_of_two_le_abs_sub`,
  `firNoise_sum_telescope`, `firNoise_sum_variance`, `firNoise_sum_variance_real`,
  `firNoise_sum_variance_gt_uncorrelated`, `twoPilot_noise_sum_variance`, and
  `correlated_noise_sum_variance`.
* Section 4.2–4.3 (`main3.tex:515–539`, `564–577`): `correlated_noise_stride2_weighted_variance`,
  `alternatingPilotData_noise_variance`, `nyquist_repetition_noise_variance`,
  `psbm_repetition_noise_variance`, and `spreading_correlator_noise_variance`.
* Section 4, Eq. (23) (`main3.tex:417–421`, with `2 * k - 1` / `2 * k` substream indexing
  matching Fig. 3) and Section 4.1: `multiplexStreams`, `multiplexStreams_odd`,
  `multiplexStreams_even`, `psbm_multiplex_odd`, `psbm_multiplex_even`, `sic_odd_recovery`,
  `sic_even_recovery`.

## Source statement notes

In `arXiv:2301.01492v1` (Section 4.3, `main3.tex:576`), the spreading correlator SNR is
claimed to scale as $\gamma \propto N^2 / (2N - 1)$ on the ground that the combined noise variance
grows as $2N - 1$. However, the stream-1 and stream-2 correlators sample the received sequence at
stride $2$ (`2 * n` and `2 * n + 1`), so adjacent correlator noise samples are separated by $2$
symbol periods and are uncorrelated under Eq. (20). Consequently, for unit-energy spreading codes
($\sum_{n < N} |c_1(n)|^2 = N$), the exact correlator noise variance is $N \sigma_w^2$ and the SNR
scales as $N^2 / N = N$ (`spreading_correlator_noise_variance`,
`erratum_spreading_snr_variance_discrepancy`, and concrete probability-space witness
`erratum_spreading_snr_variance_witness`).
-/

public section

namespace Papers.arxiv_2301_01492

/-! ### Multipath Matched-Filter Decomposition and Threshold ISI Count -/

/-- Effective discrete-time multipath channel tap response at symbol lag `m`, combining path
attenuations `h`, path delays `τ`, pulse shape `p`, symbol period `Ts`, and receiver sampling
timing offset `τ₀`. -/
noncomputable def multipathTapResponse {L : ℕ} (h : Fin L → ℂ) (τ : Fin L → ℝ) (p : ℝ → ℝ)
    (Ts τ₀ : ℝ) (m : ℤ) : ℂ :=
  ∑ l : Fin L, h l * ((∫ ζ : ℝ, p (ζ + (m : ℝ) * Ts - τ l) * p (ζ - τ₀) : ℝ) : ℂ)

/-- Definitional equation for `multipathTapResponse`. -/
theorem multipathTapResponse_def {L : ℕ} (h : Fin L → ℂ) (τ : Fin L → ℝ) (p : ℝ → ℝ)
    (Ts τ₀ : ℝ) :
    multipathTapResponse h τ p Ts τ₀ = fun m : ℤ ↦
      ∑ l : Fin L, h l * ((∫ ζ : ℝ, p (ζ + (m : ℝ) * Ts - τ l) * p (ζ - τ₀) : ℝ) : ℂ) := by
  rfl

/-- Unfolding equation for `multipathTapResponse` at lag `m`. -/
@[simp, grind =]
theorem multipathTapResponse_apply {L : ℕ} (h : Fin L → ℂ) (τ : Fin L → ℝ) (p : ℝ → ℝ)
    (Ts τ₀ : ℝ) (m : ℤ) :
    multipathTapResponse h τ p Ts τ₀ m =
      ∑ l : Fin L, h l * ((∫ ζ : ℝ, p (ζ + (m : ℝ) * Ts - τ l) * p (ζ - τ₀) : ℝ) : ℂ) := by
  rfl

private lemma multipath_single_tap_integral (p : ℝ → ℝ) (hp_even : ∀ x, p (-x) = p x)
    (τl Ts τ₀ : ℝ) (n k : ℤ) :
    (∫ u : ℝ, p (u - τl - (k : ℝ) * Ts) * p ((n : ℝ) * Ts + τ₀ - u)) =
      ∫ ζ : ℝ, p (ζ + ((n - k : ℤ) : ℝ) * Ts - τl) * p (ζ - τ₀) := by
  have hshift := (MeasureTheory.integral_add_right_eq_self (μ := MeasureTheory.volume)
    (fun u : ℝ ↦ p (u - τl - (k : ℝ) * Ts) * p ((n : ℝ) * Ts + τ₀ - u))
    ((n : ℝ) * Ts)).symm
  rw [hshift]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
  dsimp only
  have h1 : ζ + (n : ℝ) * Ts - τl - (k : ℝ) * Ts = ζ + ((n - k : ℤ) : ℝ) * Ts - τl := by
    push_cast
    ring
  have h2 : (n : ℝ) * Ts + τ₀ - (ζ + (n : ℝ) * Ts) = -(ζ - τ₀) := by ring
  rw [h1, h2, hp_even (ζ - τ₀)]

/-- Multipath matched-filter output decomposition: for an even real pulse `p` satisfying the
pairwise overlap integrability condition `hp_int`, the synchronous matched-filter output across
`L` paths reduces to the symbol-spaced convolution with `multipathTapResponse`. -/
theorem multipath_matched_filter_decomposition (a b : ℤ) (s : ℤ → ℂ) (L : ℕ)
    (h : Fin L → ℂ) (τ : Fin L → ℝ) (p : ℝ → ℝ) (hp_even : ∀ x, p (-x) = p x)
    (Ts τ₀ : ℝ) (n : ℤ) (wₙ : ℂ)
    (hp_int : ∀ l : Fin L, ∀ k : ℤ,
      MeasureTheory.Integrable
        (fun u : ℝ ↦ p (u - τ l - (k : ℝ) * Ts) * p ((n : ℝ) * Ts + τ₀ - u))) :
    ∑ l : Fin L, h l *
        (∫ u : ℝ,
          (∑ k ∈ Finset.Icc a b, s k * (p (u - τ l - (k : ℝ) * Ts) : ℂ)) *
            (p ((n : ℝ) * Ts + τ₀ - u) : ℂ)) + wₙ =
      ∑ k ∈ Finset.Icc a b, s k * multipathTapResponse h τ p Ts τ₀ (n - k) + wₙ := by
  have hpath : ∀ l : Fin L,
      h l *
        (∫ u : ℝ,
          (∑ k ∈ Finset.Icc a b, s k * (p (u - τ l - (k : ℝ) * Ts) : ℂ)) *
            (p ((n : ℝ) * Ts + τ₀ - u) : ℂ)) =
        ∑ k ∈ Finset.Icc a b,
          s k * (h l *
            ((∫ ζ : ℝ, p (ζ + ((n - k : ℤ) : ℝ) * Ts - τ l) * p (ζ - τ₀) : ℝ) : ℂ)) := by
    intro l
    have hint_eq :
        (fun u : ℝ ↦
          (∑ k ∈ Finset.Icc a b, s k * (p (u - τ l - (k : ℝ) * Ts) : ℂ)) *
            (p ((n : ℝ) * Ts + τ₀ - u) : ℂ)) =
          fun u : ℝ ↦ ∑ k ∈ Finset.Icc a b,
            s k * ((p (u - τ l - (k : ℝ) * Ts) * p ((n : ℝ) * Ts + τ₀ - u) : ℝ) : ℂ) := by
      ext u
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    have hint_sum : ∀ k ∈ Finset.Icc a b,
        MeasureTheory.Integrable
          (fun u : ℝ ↦
            s k * ((p (u - τ l - (k : ℝ) * Ts) * p ((n : ℝ) * Ts + τ₀ - u) : ℝ) : ℂ)) :=
      fun k _ ↦ (hp_int l k).ofReal.const_mul (s k)
    rw [hint_eq, MeasureTheory.integral_finsetSum (Finset.Icc a b) hint_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, integral_complex_ofReal,
      multipath_single_tap_integral p hp_even (τ l) Ts τ₀ n k]
    ring
  simp_rw [hpath]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, multipathTapResponse_apply]

/-- Signal, intersymbol interference, and noise decomposition of the multipath matched-filter
output when the sample index `n` lies in the transmitted symbol window `Finset.Icc a b`. -/
theorem multipath_matched_filter_isi_decomposition (a b : ℤ) (s : ℤ → ℂ) (L : ℕ)
    (h : Fin L → ℂ) (τ : Fin L → ℝ) (p : ℝ → ℝ) (hp_even : ∀ x, p (-x) = p x)
    (Ts τ₀ : ℝ) (n : ℤ) (wₙ : ℂ) (hn : n ∈ Finset.Icc a b)
    (hp_int : ∀ l : Fin L, ∀ k : ℤ,
      MeasureTheory.Integrable
        (fun u : ℝ ↦ p (u - τ l - (k : ℝ) * Ts) * p ((n : ℝ) * Ts + τ₀ - u))) :
    ∑ l : Fin L, h l *
        (∫ u : ℝ,
          (∑ k ∈ Finset.Icc a b, s k * (p (u - τ l - (k : ℝ) * Ts) : ℂ)) *
            (p ((n : ℝ) * Ts + τ₀ - u) : ℂ)) + wₙ =
      s n * multipathTapResponse h τ p Ts τ₀ 0 +
        (∑ k ∈ (Finset.Icc a b).erase n,
          s k * multipathTapResponse h τ p Ts τ₀ (n - k)) + wₙ := by
  rw [multipath_matched_filter_decomposition a b s L h τ p hp_even Ts τ₀ n wₙ hp_int,
    ← Finset.add_sum_erase (Finset.Icc a b)
      (fun k ↦ s k * multipathTapResponse h τ p Ts τ₀ (n - k)) hn,
    sub_self]

/-- For a single-path channel with zero delay (`τ 0 = 0`), zero receiver timing offset (`τ₀ = 0`),
and an even real pulse `p`, the effective tap norm is symmetric under lag negation. -/
theorem multipathTapResponse_single_path_symm (h : Fin 1 → ℂ) (τ : Fin 1 → ℝ)
    (hτ : τ 0 = 0) (p : ℝ → ℝ) (hp_even : ∀ x, p (-x) = p x) (Ts : ℝ) (m : ℤ) :
    ‖multipathTapResponse h τ p Ts 0 (-m)‖ = ‖multipathTapResponse h τ p Ts 0 m‖ := by
  have htap : multipathTapResponse h τ p Ts 0 (-m) = multipathTapResponse h τ p Ts 0 m := by
    simp only [multipathTapResponse_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hτ, sub_zero]
    congr 2
    have hneg := (MeasureTheory.integral_neg_eq_self (μ := MeasureTheory.volume)
      (fun ζ : ℝ ↦ p (ζ + (m : ℝ) * Ts) * p ζ)).symm
    rw [hneg]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
    dsimp only
    have harg : -ζ + (m : ℝ) * Ts = -(ζ + ((-m : ℤ) : ℝ) * Ts) := by
      push_cast
      ring
    rw [harg, hp_even, hp_even ζ]
  rw [htap]

/-- Number of nonzero intersymbol interference taps in a finite index set `S` whose magnitude
strictly exceeds the threshold `μ`. -/
noncomputable def isiCountFin (pTilde : ℤ → ℂ) (μ : ℝ) (S : Finset ℤ) : ℕ :=
  (S.filter fun k ↦ k ≠ 0 ∧ μ < ‖pTilde k‖).card

/-- Unfolding equation for `isiCountFin`. -/
theorem isiCountFin_def (pTilde : ℤ → ℂ) (μ : ℝ) (S : Finset ℤ) :
    isiCountFin pTilde μ S = (S.filter fun k ↦ k ≠ 0 ∧ μ < ‖pTilde k‖).card := by
  rfl

/-- Whenever the finite index set `S` and tap magnitudes `‖pTilde k‖` are symmetric under negation,
the threshold ISI count `isiCountFin pTilde μ S` is even. -/
theorem isiCountFin_even_of_symm (pTilde : ℤ → ℂ) (μ : ℝ) (S : Finset ℤ)
    (hS : ∀ k, -k ∈ S ↔ k ∈ S) (hp : ∀ k, ‖pTilde (-k)‖ = ‖pTilde k‖) :
    Even (isiCountFin pTilde μ S) := by
  rw [isiCountFin_def]
  let A : Finset ℤ := S.filter fun k ↦ k ≠ 0 ∧ μ < ‖pTilde k‖
  have hA_symm : ∀ k, -k ∈ A ↔ k ∈ A := by
    intro k
    simp only [A, Finset.mem_filter, hS k, ne_eq, neg_eq_zero, hp k]
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) (p := fun k : ℤ ↦ 0 < k)
  have hneg_eq :
      (A.filter (fun k : ℤ ↦ ¬(0 < k))).card = (A.filter (fun k : ℤ ↦ 0 < k)).card := by
    refine Finset.card_bij (fun k _ ↦ -k) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      have hk_ne : k ≠ 0 := (Finset.mem_filter.mp hk.1).2.1
      exact ⟨(hA_symm k).mpr hk.1, by omega⟩
    · intro k₁ _ k₂ _ h
      exact neg_injective h
    · intro m hm
      rw [Finset.mem_filter] at hm
      have hm_mem : -m ∈ A := (hA_symm m).mpr hm.1
      refine ⟨-m, Finset.mem_filter.mpr ⟨hm_mem, by omega⟩, neg_neg m⟩
  rw [hneg_eq] at hsplit
  exact ⟨(A.filter (fun k : ℤ ↦ 0 < k)).card, hsplit.symm⟩

/-- For a zero-delay single-path channel with zero timing offset and an even real pulse `p`,
the threshold ISI count on any symmetric finite index set `S` is even. -/
theorem multipath_isiCountFin_even (h : Fin 1 → ℂ) (τ : Fin 1 → ℝ)
    (hτ : τ 0 = 0) (p : ℝ → ℝ) (hp_even : ∀ x, p (-x) = p x) (Ts μ : ℝ)
    (S : Finset ℤ) (hS : ∀ k, -k ∈ S ↔ k ∈ S) :
    Even (isiCountFin (multipathTapResponse h τ p Ts 0) μ S) :=
  isiCountFin_even_of_symm _ μ S hS (multipathTapResponse_single_path_symm h τ hτ p hp_even Ts)

/-- Exact discrete-time channel tap response of a synchronous single-path unit-gain PSBM link
with `0 < Ts`: equals `1` at lag `0`, `1 / 2` at adjacent lags `±1`, and `0` elsewhere. -/
theorem psbm_multipathTapResponse_eq (Ts : ℝ) (hTs : 0 < Ts) (m : ℤ) :
    multipathTapResponse (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ (0 : ℝ))
      (unitEnergyPulse rrc1Pulse (2 * Ts)) Ts 0 m =
      if m = 0 then (1 : ℂ) else if |m| = 1 then (1 / 2 : ℂ) else 0 := by
  simp only [multipathTapResponse_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, sub_zero, one_mul]
  have hshift :
      (∫ ζ : ℝ,
        unitEnergyPulse rrc1Pulse (2 * Ts) (ζ + (m : ℝ) * Ts) *
          unitEnergyPulse rrc1Pulse (2 * Ts) ζ) =
        ∫ u : ℝ,
          unitEnergyPulse rrc1Pulse (2 * Ts) u *
            unitEnergyPulse rrc1Pulse (2 * Ts) (u - (m : ℝ) * Ts) := by
    have hadd := (MeasureTheory.integral_add_right_eq_self (μ := MeasureTheory.volume)
      (fun ζ : ℝ ↦
        unitEnergyPulse rrc1Pulse (2 * Ts) (ζ + (m : ℝ) * Ts) *
          unitEnergyPulse rrc1Pulse (2 * Ts) ζ)
      (-(m : ℝ) * Ts)).symm
    rw [hadd]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    have h1 : u + -(m : ℝ) * Ts + (m : ℝ) * Ts = u := by ring
    have h2 : u + -(m : ℝ) * Ts = u - (m : ℝ) * Ts := by ring
    rw [h1, h2]
  rw [hshift, integral_unitEnergyPulse_rrc1 Ts hTs m]
  by_cases hm0 : m = 0
  · subst hm0
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hm0)]
    by_cases hm1 : |m| = 1
    · simp [hm1]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hm1), Complex.ofReal_zero]

/-- For any threshold `0 ≤ μ < 1 / 2`, the set of nonzero lags where the PSBM effective tap
magnitude strictly exceeds `μ` is `{ -1, 1 }`. -/
theorem psbm_isi_set_eq (Ts : ℝ) (hTs : 0 < Ts) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ < 1 / 2) :
    {k : ℤ | k ≠ 0 ∧
      μ < ‖multipathTapResponse (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ (0 : ℝ))
        (unitEnergyPulse rrc1Pulse (2 * Ts)) Ts 0 k‖} = {-1, 1} := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    psbm_multipathTapResponse_eq Ts hTs]
  constructor
  · rintro ⟨hk0, hlt⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)] at hlt
    by_cases hk1 : |k| = 1
    · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hk1 with rfl | rfl
      · right
        rfl
      · left
        rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1), norm_zero] at hlt
      linarith
  · rintro (rfl | rfl)
    · refine ⟨by decide, ?_⟩
      norm_num
      linarith
    · refine ⟨by decide, ?_⟩
      norm_num
      linarith

/-- For any threshold `0 ≤ μ < 1 / 2` and any finite index set `S` containing `-1` and `1`, the
PSBM threshold ISI count `isiCountFin` equals `2`. -/
theorem psbm_isiCountFin_eq_two (Ts : ℝ) (hTs : 0 < Ts) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ < 1 / 2)
    (S : Finset ℤ) (hm1 : (-1 : ℤ) ∈ S) (h1 : (1 : ℤ) ∈ S) :
    isiCountFin (multipathTapResponse (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ (0 : ℝ))
      (unitEnergyPulse rrc1Pulse (2 * Ts)) Ts 0) μ S = 2 := by
  rw [isiCountFin_def]
  have hfilter :
      (S.filter fun k ↦
        k ≠ 0 ∧
          μ < ‖multipathTapResponse (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ (0 : ℝ))
            (unitEnergyPulse rrc1Pulse (2 * Ts)) Ts 0 k‖) = {-1, 1} := by
    have hset := psbm_isi_set_eq Ts hTs hμ0 hμ
    ext k
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    have hk :
        (k ≠ 0 ∧
          μ < ‖multipathTapResponse (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ (0 : ℝ))
            (unitEnergyPulse rrc1Pulse (2 * Ts)) Ts 0 k‖) ↔
          k = -1 ∨ k = 1 := by
      simpa using Set.ext_iff.mp hset k
    rw [hk]
    constructor
    · exact fun h ↦ h.2
    · rintro (rfl | rfl)
      · exact ⟨hm1, Or.inl rfl⟩
      · exact ⟨h1, Or.inr rfl⟩
  rw [hfilter, Finset.card_pair (by decide : (-1 : ℤ) ≠ 1)]

/-! ### PSBM AWGN Matched Filter and Correlated Filtered Noise -/

/-- Matched-filter output of a finite-window PSBM waveform in additive noise equals `psbmSample`
whenever `0 < Ts` and `s` is supported on `Finset.Icc a b`. -/
theorem psbm_awgn_matched_filter (a b : ℤ) (s : ℤ → ℂ)
    (hs : ∀ k, k ∉ Finset.Icc a b → s k = 0)
    (Ts : ℝ) (hTs : 0 < Ts) (w : ℤ → ℂ) (n : ℤ) :
    (∫ t : ℝ,
      psbmFinSignal a b s Ts t * (unitEnergyPulse rrc1Pulse (2 * Ts) (t - n * Ts) : ℂ)) +
      w n =
      psbmSample s w n := by
  rw [psbm_matched_filter_sum a b s hs Ts hTs n, psbmSample_apply, psbmNoiselessSample_apply]

/-- Two-tap moving-average FIR filter representation of PSBM matched-filter noise samples driven
by an uncorrelated sequence `u`. -/
noncomputable def firNoise {Ω : Type*} (u : ℤ → Ω → ℂ) (n : ℤ) (ω : Ω) : ℂ :=
  (u n ω + u (n - 1) ω) / Real.sqrt 2

/-- Definitional equation for `firNoise`. -/
theorem firNoise_def {Ω : Type*} (u : ℤ → Ω → ℂ) :
    firNoise u = fun n ω ↦ (u n ω + u (n - 1) ω) / Real.sqrt 2 := by
  rfl

/-- Unfolding equation for `firNoise` at index `n` and sample `ω`. -/
@[simp, grind =]
theorem firNoise_apply {Ω : Type*} (u : ℤ → Ω → ℂ) (n : ℤ) (ω : Ω) :
    firNoise u n ω = (u n ω + u (n - 1) ω) / Real.sqrt 2 := by
  rfl

/-- Zero-mean preservation for the two-tap FIR filtered noise sequence: if every driving sample
`u i` is integrable with zero expectation, then `firNoise u n` also has zero expectation. -/
theorem firNoise_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (u : ℤ → Ω → ℂ)
    (hu_int : ∀ i, MeasureTheory.Integrable (u i) μ)
    (hu_mean : ∀ i, ∫ ω, u i ω ∂μ = 0) (n : ℤ) :
    ∫ ω, firNoise u n ω ∂μ = 0 := by
  simp_rw [firNoise_apply, div_eq_inv_mul]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add (hu_int n) (hu_int (n - 1)),
    hu_mean n, hu_mean (n - 1), add_zero, mul_zero]

private lemma firNoise_mul_star_eq {Ω : Type*} (u : ℤ → Ω → ℂ) (n m : ℤ) (ω : Ω) :
    firNoise u n ω * star (firNoise u m ω) =
      (1 / 2 : ℂ) * (u n ω * star (u m ω) + u n ω * star (u (m - 1) ω) +
        u (n - 1) ω * star (u m ω) + u (n - 1) ω * star (u (m - 1) ω)) := by
  rw [firNoise_apply, firNoise_apply, star_div₀, star_add, Complex.star_def, Complex.conj_ofReal]
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [div_mul_div_comm, hsq]
  ring

/-- Autocorrelation of the two-tap FIR filtered noise sequence: when `u` has orthogonal samples
of variance `σw ^ 2`, `firNoise u` has variance `σw ^ 2` at lag `0`, covariance `σw ^ 2 / 2` at
lag `±1`, and zero correlation at all larger lags. -/
theorem firNoise_autocorr {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (u : ℤ → Ω → ℂ) (σw : ℝ)
    (hu_int : ∀ i j, MeasureTheory.Integrable (fun ω ↦ u i ω * star (u j ω)) μ)
    (hu_orth : ∀ i j, (∫ ω, u i ω * star (u j ω) ∂μ) =
      if i = j then ((σw ^ 2 : ℝ) : ℂ) else 0)
    (n m : ℤ) :
    ∫ ω, firNoise u n ω * star (firNoise u m ω) ∂μ =
      if n = m then ((σw ^ 2 : ℝ) : ℂ)
      else if |n - m| = 1 then ((σw ^ 2 / 2 : ℝ) : ℂ) else 0 := by
  simp_rw [firNoise_mul_star_eq]
  have ha1 := MeasureTheory.integral_add (hu_int n m) (hu_int n (m - 1))
  have ha2 := MeasureTheory.integral_add ((hu_int n m).add (hu_int n (m - 1))) (hu_int (n - 1) m)
  have ha3 := MeasureTheory.integral_add
    (((hu_int n m).add (hu_int n (m - 1))).add (hu_int (n - 1) m)) (hu_int (n - 1) (m - 1))
  simp only [Pi.add_apply] at ha1 ha2 ha3
  rw [MeasureTheory.integral_const_mul, ha3, ha2, ha1,
    hu_orth n m, hu_orth n (m - 1), hu_orth (n - 1) m, hu_orth (n - 1) (m - 1)]
  rcases eq_or_ne n m with rfl | hnm
  · have h1 : n ≠ n - 1 := by omega
    have h2 : n - 1 ≠ n := by omega
    simp only [h1, h2, ↓reduceIte]
    ring
  · by_cases h1 : n = m - 1
    · subst h1
      have habs : |(m - 1 : ℤ) - m| = 1 := by
        rw [show (m - 1 : ℤ) - m = -1 by ring]
        norm_num
      have h0 : m - 1 ≠ m := by omega
      have hb : m - 1 - 1 ≠ m := by omega
      have hc : m - 1 - 1 ≠ m - 1 := by omega
      simp only [h0, hb, hc, habs, ↓reduceIte]
      push_cast
      ring
    · by_cases h2 : n - 1 = m
      · have hn : n = m + 1 := by omega
        subst hn
        have habs : |(m + 1 : ℤ) - m| = 1 := by
          rw [show (m + 1 : ℤ) - m = 1 by ring]
          norm_num
        have h0 : m + 1 ≠ m := by omega
        have hc : m ≠ m - 1 := by omega
        simp only [h0, h1, h2, hc, habs, ↓reduceIte]
        push_cast
        ring
      · have habs : |n - m| ≠ 1 := by
          rw [ne_eq, abs_eq (by norm_num)]
          push Not
          omega
        have h3 : n - 1 ≠ m - 1 := by omega
        simp only [hnm, h1, h2, h3, habs, ↓reduceIte]
        ring

/-- Filtered noise samples separated by at least two symbol intervals (`2 ≤ |n - m|`) are
uncorrelated. -/
theorem firNoise_uncorrelated_of_two_le_abs_sub {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (u : ℤ → Ω → ℂ) (σw : ℝ)
    (hu_int : ∀ i j, MeasureTheory.Integrable (fun ω ↦ u i ω * star (u j ω)) μ)
    (hu_orth : ∀ i j, (∫ ω, u i ω * star (u j ω) ∂μ) =
      if i = j then ((σw ^ 2 : ℝ) : ℂ) else 0)
    {n m : ℤ} (hnm : 2 ≤ |n - m|) :
    ∫ ω, firNoise u n ω * star (firNoise u m ω) ∂μ = 0 := by
  rw [firNoise_autocorr μ u σw hu_int hu_orth n m]
  have hne : n ≠ m := by
    rintro rfl
    simp at hnm
  have habs : |n - m| ≠ 1 := by omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    ite_eq_right_iff.mpr (fun h ↦ absurd h habs)]

private lemma icc_one_succ_eq_insert (k : ℕ) :
    Finset.Icc (1 : ℤ) ((k + 1 : ℕ) : ℤ) =
      insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) (k : ℤ)) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

/-- Telescoping summation identity for consecutive pairs `u n ω + u (n - 1) ω` over `1 ≤ n ≤ N`. -/
theorem firNoise_sum_telescope {Ω : Type*} (u : ℤ → Ω → ℂ) {N : ℕ} (hN : 1 ≤ N) (ω : Ω) :
    ∑ n ∈ Finset.Icc (1 : ℤ) N, (u n ω + u (n - 1) ω) =
      u 0 ω + 2 * (∑ n ∈ Finset.Icc (1 : ℤ) (N - 1 : ℕ), u n ω) + u N ω := by
  induction N, hN using Nat.le_induction with
  | base =>
    norm_num
    ring
  | succ k hk ih =>
    have hmem : ((k + 1 : ℕ) : ℤ) ∉ Finset.Icc (1 : ℤ) (k : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [icc_one_succ_eq_insert k, Finset.sum_insert hmem, ih]
    have hkm1 : k = (k - 1) + 1 := by omega
    have hsplit : ∑ n ∈ Finset.Icc (1 : ℤ) (k : ℤ), u n ω =
        u (k : ℤ) ω + ∑ n ∈ Finset.Icc (1 : ℤ) ((k - 1 : ℕ) : ℤ), u n ω := by
      conv_lhs => rw [hkm1, icc_one_succ_eq_insert (k - 1)]
      rw [Finset.sum_insert]
      · congr 2
        omega
      · simp only [Finset.mem_Icc]
        omega
    have hsub : ((k + 1 - 1 : ℕ) : ℤ) = (k : ℤ) := by omega
    rw [hsub, hsplit]
    have hcast : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by
      push_cast
      ring
    rw [hcast]
    ring

private def firSumCoeff (N : ℕ) (k : ℤ) : ℂ :=
  if k = 0 ∨ k = (N : ℤ) then 1 else if 1 ≤ k ∧ k ≤ ((N - 1 : ℕ) : ℤ) then 2 else 0

private lemma icc_zero_erase_zero_erase {N : ℕ} (hN : 1 ≤ N) :
    ((Finset.Icc (0 : ℤ) N).erase 0).erase (N : ℤ) =
      Finset.Icc (1 : ℤ) ((N - 1 : ℕ) : ℤ) := by
  ext k
  simp only [Finset.mem_erase, Finset.mem_Icc]
  have hcast : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
  rw [hcast]
  omega

private lemma sum_firSumCoeff_mul {Ω : Type*} (u : ℤ → Ω → ℂ) {N : ℕ} (hN : 1 ≤ N)
    (ω : Ω) :
    ∑ k ∈ Finset.Icc (0 : ℤ) N, firSumCoeff N k * u k ω =
      u 0 ω + 2 * (∑ n ∈ Finset.Icc (1 : ℤ) (N - 1 : ℕ), u n ω) + u N ω := by
  have h0 : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) N := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hNmem : (N : ℤ) ∈ (Finset.Icc (0 : ℤ) N).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  rw [← Finset.add_sum_erase (Finset.Icc (0 : ℤ) N)
      (fun k ↦ firSumCoeff N k * u k ω) h0,
    ← Finset.add_sum_erase ((Finset.Icc (0 : ℤ) N).erase 0)
      (fun k ↦ firSumCoeff N k * u k ω) hNmem,
    icc_zero_erase_zero_erase hN]
  have hc0 : firSumCoeff N 0 = 1 := by simp [firSumCoeff]
  have hcN : firSumCoeff N N = 1 := by simp [firSumCoeff]
  have hcmid :
      ∑ k ∈ Finset.Icc (1 : ℤ) ((N - 1 : ℕ) : ℤ), firSumCoeff N k * u k ω =
        2 * ∑ k ∈ Finset.Icc (1 : ℤ) ((N - 1 : ℕ) : ℤ), u k ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hcast : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
    have hk0 : k ≠ 0 := by omega
    have hkN : k ≠ (N : ℤ) := by omega
    have hnot : ¬(k = 0 ∨ k = (N : ℤ)) := by
      push Not
      exact ⟨hk0, hkN⟩
    have hck : firSumCoeff N k = 2 := by
      rw [firSumCoeff, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
        ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    rw [hck]
  rw [hc0, hcN, one_mul, one_mul, hcmid]
  ring

private lemma sum_firNoise_eq {Ω : Type*} (u : ℤ → Ω → ℂ) {N : ℕ} (hN : 1 ≤ N) (ω : Ω) :
    ∑ n ∈ Finset.Icc (1 : ℤ) N, firNoise u n ω =
      (∑ k ∈ Finset.Icc (0 : ℤ) N, firSumCoeff N k * u k ω) / Real.sqrt 2 := by
  simp_rw [firNoise_apply, ← Finset.sum_div, firNoise_sum_telescope u hN ω,
    sum_firSumCoeff_mul u hN ω]

private lemma norm_sq_sum_firNoise_eq {Ω : Type*} (u : ℤ → Ω → ℂ) {N : ℕ} (hN : 1 ≤ N)
    (ω : Ω) :
    ((‖∑ n ∈ Finset.Icc (1 : ℤ) N, firNoise u n ω‖ ^ 2 : ℝ) : ℂ) =
      (1 / 2 : ℂ) * ∑ i ∈ Finset.Icc (0 : ℤ) N, ∑ j ∈ Finset.Icc (0 : ℤ) N,
        (firSumCoeff N i * star (firSumCoeff N j)) * (u i ω * star (u j ω)) := by
  let S := ∑ n ∈ Finset.Icc (1 : ℤ) N, firNoise u n ω
  have hnorm : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * star S := by
    change ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm]
  dsimp only [S]
  rw [sum_firNoise_eq u hN ω, star_div₀, star_sum, Complex.star_def, Complex.conj_ofReal,
    div_mul_div_comm]
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hsq, Finset.sum_mul, div_eq_inv_mul, one_div]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul]
  ring

private lemma sum_firSumCoeff_mul_star {N : ℕ} (hN : 1 ≤ N) :
    ∑ i ∈ Finset.Icc (0 : ℤ) N, firSumCoeff N i * star (firSumCoeff N i) =
      2 * ((2 * N - 1 : ℕ) : ℂ) := by
  have h0 : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) N := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hNmem : (N : ℤ) ∈ (Finset.Icc (0 : ℤ) N).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  rw [← Finset.add_sum_erase (Finset.Icc (0 : ℤ) N)
      (fun i ↦ firSumCoeff N i * star (firSumCoeff N i)) h0,
    ← Finset.add_sum_erase ((Finset.Icc (0 : ℤ) N).erase 0)
      (fun i ↦ firSumCoeff N i * star (firSumCoeff N i)) hNmem,
    icc_zero_erase_zero_erase hN]
  have hc0 : firSumCoeff N 0 = 1 := by simp [firSumCoeff]
  have hcN : firSumCoeff N N = 1 := by simp [firSumCoeff]
  have hcmid :
      ∑ i ∈ Finset.Icc (1 : ℤ) ((N - 1 : ℕ) : ℤ),
        firSumCoeff N i * star (firSumCoeff N i) =
        ((N - 1 : ℕ) : ℂ) * 4 := by
    have hterm :
        ∀ i ∈ Finset.Icc (1 : ℤ) ((N - 1 : ℕ) : ℤ),
          firSumCoeff N i * star (firSumCoeff N i) = 4 := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hcast : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
      have hi0 : i ≠ 0 := by omega
      have hiN : i ≠ (N : ℤ) := by omega
      have hnot : ¬(i = 0 ∨ i = (N : ℤ)) := by
        push Not
        exact ⟨hi0, hiN⟩
      have hci : firSumCoeff N i = 2 := by
        rw [firSumCoeff, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
          ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
      rw [hci]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Int.card_Icc]
    have hcard : (((N - 1 : ℕ) : ℤ) + 1 - 1).toNat = N - 1 := by omega
    rw [hcard, nsmul_eq_mul]
  rw [hc0, hcN, hcmid]
  have h1 : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  have h2 : ((2 * N - 1 : ℕ) : ℂ) = 2 * (N : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [h1, h2]
  norm_num
  ring

/-- Complex-valued variance of the sum of `N` consecutive FIR filtered noise samples (`1 ≤ N`),
showing that correlated noise accumulates variance `(2 * N - 1) * σw ^ 2`. -/
theorem firNoise_sum_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (u : ℤ → Ω → ℂ) (σw : ℝ)
    (hu_int : ∀ i j, MeasureTheory.Integrable (fun ω ↦ u i ω * star (u j ω)) μ)
    (hu_orth : ∀ i j, (∫ ω, u i ω * star (u j ω) ∂μ) =
      if i = j then ((σw ^ 2 : ℝ) : ℂ) else 0)
    {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, ((‖∑ n ∈ Finset.Icc (1 : ℤ) N, firNoise u n ω‖ ^ 2 : ℝ) : ℂ) ∂μ =
      (((2 * N - 1 : ℕ) : ℝ) * σw ^ 2 : ℝ) := by
  simp_rw [norm_sq_sum_firNoise_eq u hN]
  rw [MeasureTheory.integral_const_mul]
  have hint_outer : ∀ i ∈ Finset.Icc (0 : ℤ) N,
      MeasureTheory.Integrable
        (fun ω ↦ ∑ j ∈ Finset.Icc (0 : ℤ) N,
          (firSumCoeff N i * star (firSumCoeff N j)) * (u i ω * star (u j ω))) μ :=
    fun i _ ↦ MeasureTheory.integrable_finsetSum (Finset.Icc (0 : ℤ) N) fun j _ ↦
      (hu_int i j).const_mul (firSumCoeff N i * star (firSumCoeff N j))
  rw [MeasureTheory.integral_finsetSum (Finset.Icc (0 : ℤ) N) hint_outer]
  have hinner : ∀ i ∈ Finset.Icc (0 : ℤ) N,
      (∫ ω, ∑ j ∈ Finset.Icc (0 : ℤ) N,
        (firSumCoeff N i * star (firSumCoeff N j)) * (u i ω * star (u j ω)) ∂μ) =
        (firSumCoeff N i * star (firSumCoeff N i)) * ((σw ^ 2 : ℝ) : ℂ) := by
    intro i hi
    have hint_j : ∀ j ∈ Finset.Icc (0 : ℤ) N,
        MeasureTheory.Integrable
          (fun ω ↦ (firSumCoeff N i * star (firSumCoeff N j)) * (u i ω * star (u j ω))) μ :=
      fun j _ ↦ (hu_int i j).const_mul (firSumCoeff N i * star (firSumCoeff N j))
    rw [MeasureTheory.integral_finsetSum (Finset.Icc (0 : ℤ) N) hint_j]
    have hterm : ∀ j ∈ Finset.Icc (0 : ℤ) N,
        (∫ ω, (firSumCoeff N i * star (firSumCoeff N j)) * (u i ω * star (u j ω)) ∂μ) =
          if i = j then (firSumCoeff N i * star (firSumCoeff N i)) * ((σw ^ 2 : ℝ) : ℂ)
          else 0 := by
      intro j _
      rw [MeasureTheory.integral_const_mul, hu_orth i j]
      by_cases hij : i = j
      · subst hij
        simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hij), mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq (Finset.Icc (0 : ℤ) N) i,
      ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, sum_firSumCoeff_mul_star hN]
  push_cast
  ring

/-- Real-valued variance of the sum of `N` consecutive FIR filtered noise samples (`1 ≤ N`),
equaling `(2 * N - 1) * σw ^ 2`. -/
theorem firNoise_sum_variance_real {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (u : ℤ → Ω → ℂ) (σw : ℝ)
    (hu_int : ∀ i j, MeasureTheory.Integrable (fun ω ↦ u i ω * star (u j ω)) μ)
    (hu_orth : ∀ i j, (∫ ω, u i ω * star (u j ω) ∂μ) =
      if i = j then ((σw ^ 2 : ℝ) : ℂ) else 0)
    {N : ℕ} (hN : 1 ≤ N) :
    (∫ ω, ‖∑ n ∈ Finset.Icc (1 : ℤ) N, firNoise u n ω‖ ^ 2 ∂μ) =
      ((2 * N - 1 : ℕ) : ℝ) * σw ^ 2 := by
  have h := firNoise_sum_variance μ u σw hu_int hu_orth hN
  rw [integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

/-- For `2 ≤ N` and `σw ≠ 0`, the variance `(2 * N - 1) * σw ^ 2` of the sum of `N` consecutive
FIR filtered noise samples strictly exceeds the variance `N * σw ^ 2` of `N` uncorrelated noise
samples. -/
theorem firNoise_sum_variance_gt_uncorrelated {N : ℕ} (hN : 2 ≤ N) {σw : ℝ}
    (hσ : σw ≠ 0) :
    (N : ℝ) * σw ^ 2 < ((2 * N - 1 : ℕ) : ℝ) * σw ^ 2 := by
  have hpos : 0 < σw ^ 2 := sq_pos_of_ne_zero hσ
  have hlt : (N : ℝ) < ((2 * N - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N < 2 * N - 1)
  exact mul_lt_mul_of_pos_right hlt hpos

/-- Total noise variance `3 * σw ^ 2` when coherently combining two adjacent PSBM matched-filter
noise samples `firNoise u 1 + firNoise u 2`. -/
theorem twoPilot_noise_sum_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (u : ℤ → Ω → ℂ) (σw : ℝ)
    (hu_int : ∀ i j, MeasureTheory.Integrable (fun ω ↦ u i ω * star (u j ω)) μ)
    (hu_orth : ∀ i j, (∫ ω, u i ω * star (u j ω) ∂μ) =
      if i = j then ((σw ^ 2 : ℝ) : ℂ) else 0) :
    (∫ ω, ‖firNoise u 1 ω + firNoise u 2 ω‖ ^ 2 ∂μ) = 3 * σw ^ 2 := by
  have hsum : ∀ ω : Ω,
      firNoise u 1 ω + firNoise u 2 ω = ∑ n ∈ Finset.Icc (1 : ℤ) 2, firNoise u n ω := by
    intro ω
    have hicc : Finset.Icc (1 : ℤ) 2 = {1, 2} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hmem : (1 : ℤ) ∉ ({2} : Finset ℤ) := by decide
    rw [hicc, Finset.sum_insert hmem, Finset.sum_singleton]
  simp_rw [hsum]
  have h := firNoise_sum_variance_real μ u σw hu_int hu_orth (by decide : 1 ≤ 2)
  norm_num at h
  exact h

private noncomputable def tridiagCorrEntry (σw : ℝ) (i j : ℕ) : ℂ :=
  if i = j then ((σw ^ 2 : ℝ) : ℂ)
  else if |(i : ℤ) - (j : ℤ)| = 1 then ((σw ^ 2 / 2 : ℝ) : ℂ) else 0

private lemma sum_tridiagCorrEntry (σw : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, tridiagCorrEntry σw i j =
      (((2 * N - 1 : ℕ) : ℝ) * σw ^ 2 : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [tridiagCorrEntry]
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have hsplit_inner :
        (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (k + 1), tridiagCorrEntry σw i j) =
          (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, tridiagCorrEntry σw i j) +
            ∑ i ∈ Finset.range k, tridiagCorrEntry σw i k := by
      simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]
    rw [hsplit_inner, Finset.sum_range_succ, ih]
    have hrow :
        ∑ j ∈ Finset.range k, tridiagCorrEntry σw k j = ((σw ^ 2 / 2 : ℝ) : ℂ) := by
      have hterm :
          ∀ j ∈ Finset.range k,
            tridiagCorrEntry σw k j = if j = k - 1 then ((σw ^ 2 / 2 : ℝ) : ℂ) else 0 := by
        intro j hj
        have hjlt : j < k := Finset.mem_range.mp hj
        by_cases hjk : j = k - 1
        · subst hjk
          have hne : k ≠ k - 1 := by omega
          have habs : |(k : ℤ) - ((k - 1 : ℕ) : ℤ)| = 1 := by
            rw [abs_of_nonneg (by omega)]
            omega
          simp [tridiagCorrEntry, hne, habs]
        · have hne : k ≠ j := by omega
          have habs : |(k : ℤ) - (j : ℤ)| ≠ 1 := by
            rw [abs_of_nonneg (by omega)]
            omega
          simp [tridiagCorrEntry, hjk, hne, habs]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr (by omega : k - 1 < k)) h)]
    have hcol :
        ∑ i ∈ Finset.range k, tridiagCorrEntry σw i k = ((σw ^ 2 / 2 : ℝ) : ℂ) := by
      have hterm :
          ∀ i ∈ Finset.range k,
            tridiagCorrEntry σw i k = if i = k - 1 then ((σw ^ 2 / 2 : ℝ) : ℂ) else 0 := by
        intro i hi
        have hilt : i < k := Finset.mem_range.mp hi
        by_cases hik : i = k - 1
        · subst hik
          have hne : k - 1 ≠ k := by omega
          have habs : |((k - 1 : ℕ) : ℤ) - (k : ℤ)| = 1 := by
            rw [abs_of_neg (by omega)]
            omega
          simp [tridiagCorrEntry, hne, habs]
        · have hne : i ≠ k := by omega
          have habs : |(i : ℤ) - (k : ℤ)| ≠ 1 := by
            rw [abs_of_neg (by omega)]
            omega
          simp [tridiagCorrEntry, hik, hne, habs]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr (by omega : k - 1 < k)) h)]
    have hdiag : tridiagCorrEntry σw k k = ((σw ^ 2 : ℝ) : ℂ) := by
      simp [tridiagCorrEntry]
    rw [hrow, hcol, hdiag]
    have h1 : ((2 * k - 1 : ℕ) : ℂ) = 2 * (k : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h2 : ((2 * (k + 1) - 1 : ℕ) : ℂ) = 2 * ((k : ℂ) + 1) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    push_cast
    rw [h1, h2]
    ring

/-- Variance of the sum of `N` consecutive samples (`1 ≤ N`) of any stationary noise sequence `w`
whose autocorrelation has variance `σw ^ 2` at lag `0`, covariance `σw ^ 2 / 2` at lag `±1`, and
zero correlation at lag separation `≥ 2`, equaling `(2 * N - 1) * σw ^ 2`. -/
theorem correlated_noise_sum_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (w : ℤ → Ω → ℂ) (σw : ℝ)
    (hw_int : ∀ i j, MeasureTheory.Integrable (fun ω ↦ w i ω * star (w j ω)) μ)
    (hw_corr : ∀ i j, (∫ ω, w i ω * star (w j ω) ∂μ) =
      if i = j then ((σw ^ 2 : ℝ) : ℂ)
      else if |i - j| = 1 then ((σw ^ 2 / 2 : ℝ) : ℂ) else 0)
    (a : ℤ) {N : ℕ} (hN : 1 ≤ N) :
    (∫ ω, ‖∑ k ∈ Finset.range N, w (a + k) ω‖ ^ 2 ∂μ) =
      ((2 * N - 1 : ℕ) : ℝ) * σw ^ 2 := by
  have hpoint :
      ∀ ω : Ω,
        ((‖∑ k ∈ Finset.range N, w (a + k) ω‖ ^ 2 : ℝ) : ℂ) =
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, w (a + i) ω * star (w (a + j) ω) := by
    intro ω
    let S := ∑ k ∈ Finset.range N, w (a + k) ω
    have hnorm : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * star S := by
      change ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm]
    dsimp only [S]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  have hint_outer :
      ∀ i ∈ Finset.range N,
        MeasureTheory.Integrable
          (fun ω ↦ ∑ j ∈ Finset.range N, w (a + i) ω * star (w (a + j) ω)) μ :=
    fun i _ ↦ MeasureTheory.integrable_finsetSum (Finset.range N) fun j _ ↦
      hw_int (a + i) (a + j)
  have hcomplex :
      ((∫ ω, ‖∑ k ∈ Finset.range N, w (a + k) ω‖ ^ 2 ∂μ : ℝ) : ℂ) =
        (((2 * N - 1 : ℕ) : ℝ) * σw ^ 2 : ℝ) := by
    rw [← integral_complex_ofReal]
    simp_rw [hpoint]
    rw [MeasureTheory.integral_finsetSum (Finset.range N) hint_outer]
    have hinner :
        ∀ i ∈ Finset.range N,
          (∫ ω, ∑ j ∈ Finset.range N, w (a + i) ω * star (w (a + j) ω) ∂μ) =
            ∑ j ∈ Finset.range N, tridiagCorrEntry σw i j := by
      intro i _
      rw [MeasureTheory.integral_finsetSum (Finset.range N) fun j _ ↦ hw_int (a + i) (a + j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hw_corr (a + i) (a + j)]
      have heq_iff : a + (i : ℤ) = a + (j : ℤ) ↔ i = j := by omega
      have habs_eq : |(a + (i : ℤ)) - (a + (j : ℤ))| = |(i : ℤ) - (j : ℤ)| := by
        congr 1
        ring
      simp only [tridiagCorrEntry, heq_iff, habs_eq]
    rw [Finset.sum_congr rfl hinner, sum_tridiagCorrEntry σw hN]
  exact Complex.ofReal_injective hcomplex

/-- Variance of any stride-2 weighted linear combination `∑ n < N, c n * w (2 * n + r)` under
nearest-neighbor correlated noise: since samples at indices `2 * n + r` are separated by multiples
of `2` symbol intervals, they are mutually uncorrelated and the variance equals
`(∑ n ∈ Finset.range N, ‖c n‖ ^ 2) * σw ^ 2`. -/
theorem correlated_noise_stride2_weighted_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (w : ℤ → Ω → ℂ) (σw : ℝ)
    (hw_int : ∀ i j, MeasureTheory.Integrable (fun ω ↦ w i ω * star (w j ω)) μ)
    (hw_corr : ∀ i j, (∫ ω, w i ω * star (w j ω) ∂μ) =
      if i = j then ((σw ^ 2 : ℝ) : ℂ)
      else if |i - j| = 1 then ((σw ^ 2 / 2 : ℝ) : ℂ) else 0)
    (N : ℕ) (c : ℕ → ℂ) (r : ℤ) :
    (∫ ω, ‖∑ n ∈ Finset.range N, c n * w (2 * (n : ℤ) + r) ω‖ ^ 2 ∂μ) =
      (∑ n ∈ Finset.range N, ‖c n‖ ^ 2) * σw ^ 2 := by
  have hpoint :
      ∀ ω : Ω,
        ((‖∑ n ∈ Finset.range N, c n * w (2 * (n : ℤ) + r) ω‖ ^ 2 : ℝ) : ℂ) =
          ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
            (c n * star (c m)) * (w (2 * (n : ℤ) + r) ω * star (w (2 * (m : ℤ) + r) ω)) := by
    intro ω
    let S := ∑ n ∈ Finset.range N, c n * w (2 * (n : ℤ) + r) ω
    have hnorm : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * star S := by
      change ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm]
    dsimp only [S]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [star_mul]
    ring
  have hint_outer :
      ∀ n ∈ Finset.range N,
        MeasureTheory.Integrable
          (fun ω ↦ ∑ m ∈ Finset.range N,
            (c n * star (c m)) * (w (2 * (n : ℤ) + r) ω * star (w (2 * (m : ℤ) + r) ω))) μ :=
    fun n _ ↦ MeasureTheory.integrable_finsetSum (Finset.range N) fun m _ ↦
      (hw_int (2 * (n : ℤ) + r) (2 * (m : ℤ) + r)).const_mul (c n * star (c m))
  have hcomplex :
      ((∫ ω, ‖∑ n ∈ Finset.range N, c n * w (2 * (n : ℤ) + r) ω‖ ^ 2 ∂μ : ℝ) : ℂ) =
        (((∑ n ∈ Finset.range N, ‖c n‖ ^ 2) * σw ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [hpoint]
    rw [MeasureTheory.integral_finsetSum (Finset.range N) hint_outer]
    have hinner :
        ∀ n ∈ Finset.range N,
          (∫ ω, ∑ m ∈ Finset.range N,
            (c n * star (c m)) * (w (2 * (n : ℤ) + r) ω * star (w (2 * (m : ℤ) + r) ω)) ∂μ) =
            ((‖c n‖ ^ 2 : ℝ) : ℂ) * ((σw ^ 2 : ℝ) : ℂ) := by
      intro n hn
      have hint_m :
          ∀ m ∈ Finset.range N,
            MeasureTheory.Integrable
              (fun ω ↦ (c n * star (c m)) *
                (w (2 * (n : ℤ) + r) ω * star (w (2 * (m : ℤ) + r) ω))) μ :=
        fun m _ ↦ (hw_int (2 * (n : ℤ) + r) (2 * (m : ℤ) + r)).const_mul (c n * star (c m))
      rw [MeasureTheory.integral_finsetSum (Finset.range N) hint_m]
      have hterm :
          ∀ m ∈ Finset.range N,
            (∫ ω, (c n * star (c m)) *
              (w (2 * (n : ℤ) + r) ω * star (w (2 * (m : ℤ) + r) ω)) ∂μ) =
              if n = m then ((‖c n‖ ^ 2 : ℝ) : ℂ) * ((σw ^ 2 : ℝ) : ℂ) else 0 := by
        intro m _
        rw [MeasureTheory.integral_const_mul, hw_corr (2 * (n : ℤ) + r) (2 * (m : ℤ) + r)]
        by_cases hnm : n = m
        · subst hnm
          have hnorm_n : c n * star (c n) = ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
            change c n * starRingEnd ℂ (c n) = ((‖c n‖ ^ 2 : ℝ) : ℂ)
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          simp only [↓reduceIte, hnorm_n]
        · have hidx_ne : 2 * (n : ℤ) + r ≠ 2 * (m : ℤ) + r := by omega
          have habs_ne : |(2 * (n : ℤ) + r) - (2 * (m : ℤ) + r)| ≠ 1 := by
            rw [ne_eq, abs_eq (by norm_num)]
            push Not
            omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnm),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hidx_ne),
            ite_eq_right_iff.mpr (fun h ↦ absurd h habs_ne), mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq (Finset.range N) n,
        ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
    push_cast
    rfl
  exact Complex.ofReal_injective hcomplex

/-- Noise variance of the coherent alternating pilot sum across all `N + 1` pilot positions
`2 * n` (`n ≤ N`), equaling `((N + 1 : ℕ) : ℝ) * σw ^ 2`. -/
theorem alternatingPilotData_noise_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (w : ℤ → Ω → ℂ) (σw : ℝ)
    (hw_int : ∀ i j, MeasureTheory.Integrable (fun ω ↦ w i ω * star (w j ω)) μ)
    (hw_corr : ∀ i j, (∫ ω, w i ω * star (w j ω) ∂μ) =
      if i = j then ((σw ^ 2 : ℝ) : ℂ)
      else if |i - j| = 1 then ((σw ^ 2 / 2 : ℝ) : ℂ) else 0)
    (N : ℕ) :
    (∫ ω, ‖∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ (n + 1) * w (2 * (n : ℤ)) ω‖ ^ 2 ∂μ) =
      ((N + 1 : ℕ) : ℝ) * σw ^ 2 := by
  have h := correlated_noise_stride2_weighted_variance μ w σw hw_int hw_corr
    (N + 1) (fun n ↦ (-1 : ℂ) ^ (n + 1)) 0
  simp only [add_zero, norm_pow, norm_neg, norm_one, one_pow, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] at h
  exact h

/-- Noise variance of the coherent `N`-fold Nyquist repetition combiner over even indices `2 * n`,
equaling `(N : ℝ) * σw ^ 2`. -/
theorem nyquist_repetition_noise_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (w : ℤ → Ω → ℂ) (σw : ℝ)
    (hw_int : ∀ i j, MeasureTheory.Integrable (fun ω ↦ w i ω * star (w j ω)) μ)
    (hw_corr : ∀ i j, (∫ ω, w i ω * star (w j ω) ∂μ) =
      if i = j then ((σw ^ 2 : ℝ) : ℂ)
      else if |i - j| = 1 then ((σw ^ 2 / 2 : ℝ) : ℂ) else 0)
    (N : ℕ) :
    (∫ ω, ‖∑ n ∈ Finset.range N, w (2 * (n : ℤ)) ω‖ ^ 2 ∂μ) =
      (N : ℝ) * σw ^ 2 := by
  have h := correlated_noise_stride2_weighted_variance μ w σw hw_int hw_corr
    N (fun _ ↦ (1 : ℂ)) 0
  simp only [add_zero, one_mul, norm_one, one_pow, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] at h
  exact h

/-- Noise variance of the coherent `N₁`-fold PSBM repetition combiner over consecutive indices
`0, 1, ..., N₁ - 1`, equaling `((2 * N₁ - 1 : ℕ) : ℝ) * σw ^ 2`. -/
theorem psbm_repetition_noise_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (w : ℤ → Ω → ℂ) (σw : ℝ)
    (hw_int : ∀ i j, MeasureTheory.Integrable (fun ω ↦ w i ω * star (w j ω)) μ)
    (hw_corr : ∀ i j, (∫ ω, w i ω * star (w j ω) ∂μ) =
      if i = j then ((σw ^ 2 : ℝ) : ℂ)
      else if |i - j| = 1 then ((σw ^ 2 / 2 : ℝ) : ℂ) else 0)
    {N₁ : ℕ} (hN₁ : 1 ≤ N₁) :
    (∫ ω, ‖∑ k ∈ Finset.range N₁, w (k : ℤ) ω‖ ^ 2 ∂μ) =
      ((2 * N₁ - 1 : ℕ) : ℝ) * σw ^ 2 := by
  simpa using correlated_noise_sum_variance μ w σw hw_int hw_corr 0 hN₁

/-- Noise variance of the two-stream orthogonal spreading correlator output for either stream
(`r = 0` for stream 1 and `r = 1` for stream 2) when the spreading sequence has total energy
`∑ n ∈ Finset.range N, c₁ n * star (c₁ n) = N`, equaling `(N : ℝ) * σw ^ 2`. -/
theorem spreading_correlator_noise_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (w : ℤ → Ω → ℂ) (σw : ℝ)
    (hw_int : ∀ i j, MeasureTheory.Integrable (fun ω ↦ w i ω * star (w j ω)) μ)
    (hw_corr : ∀ i j, (∫ ω, w i ω * star (w j ω) ∂μ) =
      if i = j then ((σw ^ 2 : ℝ) : ℂ)
      else if |i - j| = 1 then ((σw ^ 2 / 2 : ℝ) : ℂ) else 0)
    (N : ℕ) (c₁ : ℕ → ℂ)
    (hnorm : ∑ n ∈ Finset.range N, c₁ n * star (c₁ n) = (N : ℂ)) (r : ℤ) :
    (∫ ω, ‖∑ n ∈ Finset.range N, w (2 * (n : ℤ) + r) ω * star (c₁ n)‖ ^ 2 ∂μ) =
      (N : ℝ) * σw ^ 2 := by
  have hcomm :
      ∀ ω : Ω,
        (∑ n ∈ Finset.range N, w (2 * (n : ℤ) + r) ω * star (c₁ n)) =
          ∑ n ∈ Finset.range N, star (c₁ n) * w (2 * (n : ℤ) + r) ω :=
    fun ω ↦ Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
  simp_rw [hcomm]
  rw [correlated_noise_stride2_weighted_variance μ w σw hw_int hw_corr N (fun n ↦ star (c₁ n)) r]
  simp_rw [norm_star]
  have hsum_real : ∑ n ∈ Finset.range N, ‖c₁ n‖ ^ 2 = (N : ℝ) := by
    have hcomplex : ((∑ n ∈ Finset.range N, ‖c₁ n‖ ^ 2 : ℝ) : ℂ) = ((N : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      have hterm :
          ∀ n ∈ Finset.range N, ((‖c₁ n‖ ^ 2 : ℝ) : ℂ) = c₁ n * star (c₁ n) := by
        intro n _
        change ((‖c₁ n‖ ^ 2 : ℝ) : ℂ) = c₁ n * starRingEnd ℂ (c₁ n)
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Finset.sum_congr rfl hterm, hnorm]
      simp
    exact Complex.ofReal_injective hcomplex
  rw [hsum_real]

/-- General discrepancy theorem for the Section 4.3 spreading correlator SNR: for any `2 ≤ N`,
`σw ≠ 0`, and unit-energy spreading sequence `c₁`, the true correlator noise variance is
`N * σw ^ 2` (strictly smaller than `(2 * N - 1) * σw ^ 2`), so the true SNR `N ^ 2 / N` strictly
exceeds `N ^ 2 / (2 * N - 1)`. -/
theorem erratum_spreading_snr_variance_discrepancy {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (w : ℤ → Ω → ℂ) (σw : ℝ) (hσ : σw ≠ 0)
    (hw_int : ∀ i j, MeasureTheory.Integrable (fun ω ↦ w i ω * star (w j ω)) μ)
    (hw_corr : ∀ i j, (∫ ω, w i ω * star (w j ω) ∂μ) =
      if i = j then ((σw ^ 2 : ℝ) : ℂ)
      else if |i - j| = 1 then ((σw ^ 2 / 2 : ℝ) : ℂ) else 0)
    (N : ℕ) (hN : 2 ≤ N) (c₁ : ℕ → ℂ)
    (hnorm : ∑ n ∈ Finset.range N, c₁ n * star (c₁ n) = (N : ℂ)) (r : ℤ) :
    (∫ ω, ‖∑ n ∈ Finset.range N, w (2 * (n : ℤ) + r) ω * star (c₁ n)‖ ^ 2 ∂μ) =
      (N : ℝ) * σw ^ 2 ∧
    (∫ ω, ‖∑ n ∈ Finset.range N, w (2 * (n : ℤ) + r) ω * star (c₁ n)‖ ^ 2 ∂μ) <
      ((2 * N - 1 : ℕ) : ℝ) * σw ^ 2 ∧
    (N : ℝ) ^ 2 / ((2 * N - 1 : ℕ) : ℝ) < (N : ℝ) ^ 2 / (N : ℝ) := by
  have hvar := spreading_correlator_noise_variance μ w σw hw_int hw_corr N c₁ hnorm r
  refine ⟨hvar, ?_, ?_⟩
  · rw [hvar]
    exact firNoise_sum_variance_gt_uncorrelated hN hσ
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlt : (N : ℝ) < ((2 * N - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N < 2 * N - 1)
    exact div_lt_div_of_pos_left (sq_pos_of_pos hNpos) hNpos hlt

private lemma firNoise_mul_star_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (u : ℤ → Ω → ℂ)
    (hu_int : ∀ i j, MeasureTheory.Integrable (fun ω ↦ u i ω * star (u j ω)) μ)
    (n m : ℤ) :
    MeasureTheory.Integrable (fun ω ↦ firNoise u n ω * star (firNoise u m ω)) μ := by
  simp_rw [firNoise_mul_star_eq]
  exact (((hu_int n m).add (hu_int n (m - 1))).add
    (hu_int (n - 1) m)).add (hu_int (n - 1) (m - 1)) |>.const_mul (1 / 2 : ℂ)

/-- Concrete probability-space counterexample witness for the Section 4.3 spreading SNR variance
formula: on the unit circle `AddCircle (1 : ℝ)` equipped with normalized Haar probability measure
and two-tap FIR noise driven by the strictly non-constant, zero-mean orthonormal Fourier modes
`u i ω = fourier (if 0 ≤ i then i + 1 else i) ω` (`σw = 1`), at `N = 2` and `c₁ = (1, 1)` the
exact stride-2 correlator noise variance is `2` (`SNR = 4 / 2 = 2`), whereas the `(2 * N - 1)`
variance formula yields `3` (`SNR = 4 / 3 ≠ 2`). -/
theorem erratum_spreading_snr_variance_witness :
    let μ : MeasureTheory.Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
    let u : ℤ → AddCircle (1 : ℝ) → ℂ := fun i ω ↦ fourier (if 0 ≤ i then i + 1 else i) ω
    let c₁ : ℕ → ℂ := fun _ ↦ 1
    MeasureTheory.IsProbabilityMeasure μ ∧
      (∀ i, ∫ ω, u i ω ∂μ = 0) ∧
      (∀ n, ∫ ω, firNoise u n ω ∂μ = 0) ∧
      (∫ ω, ‖∑ n ∈ Finset.range 2, firNoise u (2 * (n : ℤ)) ω * star (c₁ n)‖ ^ 2 ∂μ) = 2 ∧
      ((2 : ℝ) ^ 2 /
        (∫ ω, ‖∑ n ∈ Finset.range 2, firNoise u (2 * (n : ℤ)) ω * star (c₁ n)‖ ^ 2 ∂μ) = 2) ∧
      ((2 : ℝ) ^ 2 / ((2 * 2 - 1 : ℕ) : ℝ) = 4 / 3) ∧
      ((2 : ℝ) ^ 2 / ((2 * 2 - 1 : ℕ) : ℝ) ≠
        (2 : ℝ) ^ 2 /
          (∫ ω, ‖∑ n ∈ Finset.range 2, firNoise u (2 * (n : ℤ)) ω * star (c₁ n)‖ ^ 2 ∂μ)) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let μ : MeasureTheory.Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
  let u : ℤ → AddCircle (1 : ℝ) → ℂ := fun i ω ↦ fourier (if 0 ≤ i then i + 1 else i) ω
  let c₁ : ℕ → ℂ := fun _ ↦ 1
  have hu_ne_zero : ∀ i : ℤ, (if 0 ≤ i then i + 1 else i) ≠ 0 := by
    intro i
    split_ifs <;> omega
  have hu_inj : ∀ i j : ℤ,
      (if 0 ≤ i then i + 1 else i) = (if 0 ≤ j then j + 1 else j) → i = j := by
    intro i j h
    split_ifs at h <;> omega
  have hu_int1 : ∀ i, MeasureTheory.Integrable (u i) μ := fun i ↦
    (fourier (if 0 ≤ i then i + 1 else i)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hu_mean : ∀ i, ∫ ω, u i ω ∂μ = 0 := fun i ↦
    MeasureTheory.integral_eq_zero_of_add_right_eq_neg (μ := μ)
      (fourier_add_half_inv_index (hu_ne_zero i) zero_lt_one)
  have hfir_mean : ∀ n, ∫ ω, firNoise u n ω ∂μ = 0 :=
    firNoise_mean_zero μ u hu_int1 hu_mean
  have hu_prod : ∀ i j : ℤ,
      (fun ω : AddCircle (1 : ℝ) ↦ u i ω * star (u j ω)) =
        fun ω ↦ fourier ((if 0 ≤ i then i + 1 else i) + -(if 0 ≤ j then j + 1 else j)) ω := by
    intro i j
    ext ω
    change fourier _ ω * star (fourier _ ω) = fourier _ ω
    rw [Complex.star_def, ← fourier_neg, ← fourier_add]
  have hu_int : ∀ i j, MeasureTheory.Integrable (fun ω ↦ u i ω * star (u j ω)) μ := by
    intro i j
    rw [hu_prod i j]
    exact (fourier _).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hu_orth : ∀ i j, (∫ ω, u i ω * star (u j ω) ∂μ) =
      if i = j then ((1 ^ 2 : ℝ) : ℂ) else 0 := by
    intro i j
    rw [hu_prod i j]
    by_cases hij : i = j
    · subst hij
      simp [μ]
    · have hij0 : (if 0 ≤ i then i + 1 else i) + -(if 0 ≤ j then j + 1 else j) ≠ 0 :=
        fun h ↦ hij (hu_inj i j (by omega))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      exact MeasureTheory.integral_eq_zero_of_add_right_eq_neg (μ := μ)
        (fourier_add_half_inv_index hij0 zero_lt_one)
  have hnorm : ∑ n ∈ Finset.range 2, c₁ n * star (c₁ n) = (2 : ℂ) := by
    simp [c₁]
  have hdisc := erratum_spreading_snr_variance_discrepancy μ (firNoise u) 1 one_ne_zero
    (firNoise_mul_star_integrable μ u hu_int) (firNoise_autocorr μ u 1 hu_int hu_orth)
    2 (by decide : 2 ≤ 2) c₁ hnorm 0
  simp only [add_zero, one_pow, mul_one] at hdisc
  rcases hdisc with ⟨hvar, _, _⟩
  refine ⟨inferInstance, hu_mean, hfir_mean, hvar, ?_, ?_, ?_⟩
  · rw [hvar]
    norm_num
  · norm_num
  · rw [hvar]
    norm_num

/-! ### Two-Stream Binary Multiplexing and Sequential Interference Cancellation -/

/-- Interleaved multiplexing of two symbol streams `a` (at odd indices `2 * k - 1`) and `b`
(at even indices `2 * k`). -/
def multiplexStreams (a b : ℤ → ℂ) (n : ℤ) : ℂ :=
  if Odd n then a ((n + 1) / 2) else b (n / 2)

/-- Definitional equation for `multiplexStreams`. -/
theorem multiplexStreams_def (a b : ℤ → ℂ) :
    multiplexStreams a b = fun n ↦ if Odd n then a ((n + 1) / 2) else b (n / 2) := by
  rfl

/-- Unfolding equation for `multiplexStreams` at index `n`. -/
theorem multiplexStreams_apply (a b : ℤ → ℂ) (n : ℤ) :
    multiplexStreams a b n = if Odd n then a ((n + 1) / 2) else b (n / 2) := by
  rfl

/-- Value of `multiplexStreams a b` at odd index `2 * k - 1` equals `a k`. -/
@[simp]
theorem multiplexStreams_odd (a b : ℤ → ℂ) (k : ℤ) :
    multiplexStreams a b (2 * k - 1) = a k := by
  have hodd : Odd (2 * k - 1) := ⟨k - 1, by ring⟩
  rw [multiplexStreams_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hodd h)]
  congr 1
  omega

/-- Value of `multiplexStreams a b` at even index `2 * k` equals `b k`. -/
@[simp]
theorem multiplexStreams_even (a b : ℤ → ℂ) (k : ℤ) :
    multiplexStreams a b (2 * k) = b k := by
  have hnot : ¬Odd (2 * k) := Int.not_odd_iff_even.mpr ⟨k, by ring⟩
  rw [multiplexStreams_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  congr 1
  omega

/-- Received PSBM matched-filter sample at odd index `2 * k - 1` for two multiplexed streams `a`
and `b`, exhibiting desired symbol `a k` plus symmetric interference `(b (k - 1) + b k) / 2`. -/
theorem psbm_multiplex_odd (a b w : ℤ → ℂ) (k : ℤ) :
    psbmSample (multiplexStreams a b) w (2 * k - 1) =
      a k + (b (k - 1) + b k) / 2 + w (2 * k - 1) := by
  rw [psbmSample_apply, psbmNoiselessSample_apply]
  have hleft : (2 * k - 1) - 1 = 2 * (k - 1) := by ring
  have hright : (2 * k - 1) + 1 = 2 * k := by ring
  rw [hleft, hright, multiplexStreams_even, multiplexStreams_odd, multiplexStreams_even]
  ring

/-- Received PSBM matched-filter sample at even index `2 * k` for two multiplexed streams `a` and
`b`, exhibiting desired symbol `b k` plus symmetric interference `(a k + a (k + 1)) / 2`. -/
theorem psbm_multiplex_even (a b w : ℤ → ℂ) (k : ℤ) :
    psbmSample (multiplexStreams a b) w (2 * k) =
      b k + (a k + a (k + 1)) / 2 + w (2 * k) := by
  rw [psbmSample_apply, psbmNoiselessSample_apply]
  have hright : 2 * k + 1 = 2 * (k + 1) - 1 := by ring
  rw [hright, multiplexStreams_odd, multiplexStreams_even, multiplexStreams_odd]
  ring

/-- Sequential interference cancellation (SIC) recovery at odd index `2 * k - 1`: subtracting
`(b (k - 1) + b k) / 2` cancels inter-stream interference and leaves `a k + w (2 * k - 1)`. -/
theorem sic_odd_recovery (a b w : ℤ → ℂ) (k : ℤ) :
    psbmSample (multiplexStreams a b) w (2 * k - 1) - (b (k - 1) + b k) / 2 =
      a k + w (2 * k - 1) := by
  rw [psbm_multiplex_odd]
  ring

/-- Sequential interference cancellation (SIC) recovery at even index `2 * k`: subtracting
`(a k + a (k + 1)) / 2` cancels inter-stream interference and leaves `b k + w (2 * k)`. -/
theorem sic_even_recovery (a b w : ℤ → ℂ) (k : ℤ) :
    psbmSample (multiplexStreams a b) w (2 * k) - (a k + a (k + 1)) / 2 =
      b k + w (2 * k) := by
  rw [psbm_multiplex_even]
  ring

end Papers.arxiv_2301_01492

end
