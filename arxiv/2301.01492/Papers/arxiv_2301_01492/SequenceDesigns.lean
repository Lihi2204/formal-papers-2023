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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Transmission Sequence Designs for Pulse-Shape Binary Multiplex Modulation

Formalization of Sections 4.2–4.3 (deterministic sequence designs) of Pavel Loskot, "A Pulse-Shape
Binary Multiplex Modulation" (`arXiv:2301.01492v1`), developing discrete channel sample operators,
interleaved pilot-data sequences for channel estimation, symbol repetition diversity, and
two-stream orthogonal spreading correlators over pulse-shape binary multiplex (PSBM) modulation.
Random Rademacher spreading probabilities (Section 4.3) and differential PSK (Section 4.4) are
formalized in `Papers.«arxiv-2301.01492».RademacherAndDPSK`.

## Main declarations

- `Papers.«arxiv-2301.01492».psbmNoiselessSample`, `Papers.«arxiv-2301.01492».psbmSample`,
  `Papers.«arxiv-2301.01492».fadingPsbmSample`: discrete matched-filter sample operators over AWGN
  and frequency non-selective slow-fading channels.
- `Papers.«arxiv-2301.01492».zero_separator_decouples_blocks`,
  `Papers.«arxiv-2301.01492».zero_separator_right_block_independent`,
  `Papers.«arxiv-2301.01492».zero_separator_left_block_independent`: single zero-symbol separator
  block decoupling and block-independence corollaries.
- `Papers.«arxiv-2301.01492».seqZeroPilotZero`,
  `Papers.«arxiv-2301.01492».seqDataPilotNegData`,
  `Papers.«arxiv-2301.01492».seqFivePilotData`,
  `Papers.«arxiv-2301.01492».seqSevenPilotData`,
  `Papers.«arxiv-2301.01492».seqTwoPilotBlock`: finite zero-padded pilot-data sub-sequences and
  their sample evaluations (for `seqSevenPilotData`, samples at indices `1, 2, 4, 5` are ISI-free
  while the transition index `3` between `-d₁` and `d₂` carries residual differential ISI
  `(1 / 2) * h * (d₂ - d₁)`, matching the paper's "with reduced or no ISI" description).
- `Papers.«arxiv-2301.01492».alternatingPilotDataSeq`,
  `Papers.«arxiv-2301.01492».alternatingPilotData_data_isi_free`,
  `Papers.«arxiv-2301.01492».alternatingPilotData_pilot_sum`,
  `Papers.«arxiv-2301.01492».alternatingPilotData_pilot_sum_truncated`,
  `Papers.«arxiv-2301.01492».alternatingPilotData_literal_N_pilot_sum_false`: alternating
  pilot-data frame of length $2N + 1$, ISI-free data recovery, repaired $(N + 1)$-pilot coherent
  combining, truncated $N$-pilot residual interference identity, and refutation of the literal
  $N$-pilot sum identity.
- `Papers.«arxiv-2301.01492».nyquistRepetitionSeq`,
  `Papers.«arxiv-2301.01492».psbmRepetitionSeq`,
  `Papers.«arxiv-2301.01492».nyquist_repetition_combined`,
  `Papers.«arxiv-2301.01492».psbm_repetition_combined`,
  `Papers.«arxiv-2301.01492».psbm_repetition_snr_factor`,
  `Papers.«arxiv-2301.01492».psbm_repetition_snr_gain_tendsto`: symbol repetition diversity and
  asymptotic $3\,\mathrm{dB}$ SNR gain over Nyquist signaling.
- `Papers.«arxiv-2301.01492».interleavedSpreadingSeq`,
  `Papers.«arxiv-2301.01492».spreading_correlator_stream1`,
  `Papers.«arxiv-2301.01492».spreading_correlator_stream2`,
  `Papers.«arxiv-2301.01492».spreading_correlator_exact_of_lag0_lag1`,
  `Papers.«arxiv-2301.01492».rademacher_lag0_lag1_parity`,
  `Papers.«arxiv-2301.01492».complex_spreading_lag0_lag1_witness`: two-stream orthogonal spreading
  correlator expansions, lag-$0$/lag-$1$ decoupling, parity obstruction for binary $\{\pm 1\}$
  codes, and constant-envelope complex spreading witness.

## Source correspondence

From `main3.tex` (`arXiv:2301.01492v1`):

- Section 4, Eq. (19) (`main3.tex:381–389`), Eq. (23) (`main3.tex:417–421`), and Section 4.2:
  `psbmNoiselessSample`, `psbmSample`, `fadingPsbmSample`, zero-symbol separator decoupling,
  pilot-data sub-sequences, `alternatingPilotDataSeq`, and repetition diversity.
- Section 4.3 (deterministic spreading):
  `interleavedSpreadingSeq`, correlator identities, `rademacher_lag0_lag1_parity`, and
  `complex_spreading_lag0_lag1_witness` (Rademacher orthogonality probabilities and Section 4.4
  differential PSK are in `Papers/arxiv-2301.01492/RademacherAndDPSK.lean`).

## Source statement notes

1. **Section 4.2 (Alternating pilot-data frame combining, lines 508–516)**: The frame
   $(-p, d_1, p, d_2, \ldots, d_N, \pm p)$ of length $2N + 1$ contains $N + 1$ pilot symbols (at
   even $0$-based indices $0, 2, \ldots, 2N$), not $N$. Summing only the first $N$ pilot samples
   leaves an uncanceled data interference term $\frac{1}{2} (-1)^N h d_{N-1}$
   (`alternatingPilotData_pilot_sum_truncated`, `alternatingPilotData_literal_N_pilot_sum_false`),
   whereas summing all $N + 1$ pilot samples cancels all data symbols and yields $(N + 1) h p$
   (`alternatingPilotData_pilot_sum`).
2. **Section 4.3 (Orthogonal spreading cross-stream ISI, lines 562–572)**: Decoupling the two
   interleaved streams requires both the zero-lag cross-correlation and the truncated unit-shift
   cross-correlation to vanish (`spreading_correlator_stream1`, `spreading_correlator_stream2`);
   for real $\{\pm 1\}$ sequences of length $N \ge 1$, both sums cannot vanish simultaneously by
   parity of $N$ and $N - 1$ (`rademacher_lag0_lag1_parity`), whereas constant-envelope complex
   spreading pairs satisfying both conditions exist (`complex_spreading_lag0_lag1_witness`).
-/

public section

namespace Papers.arxiv_2301_01492

/-! ### PSBM Discrete Channel and Slow-Fading Sample Operators -/

/-- Noiseless discrete-time matched-filter sample at index `n` for a symbol sequence `s : ℤ → ℂ`
under pulse-shape binary multiplex modulation. -/
noncomputable def psbmNoiselessSample (s : ℤ → ℂ) (n : ℤ) : ℂ :=
  (1 / 2 : ℂ) * s (n - 1) + s n + (1 / 2 : ℂ) * s (n + 1)

/-- Definitional equation for `psbmNoiselessSample`. -/
theorem psbmNoiselessSample_def (s : ℤ → ℂ) :
    psbmNoiselessSample s = fun n ↦ (1 / 2 : ℂ) * s (n - 1) + s n + (1 / 2 : ℂ) * s (n + 1) := by
  rfl

/-- Unfolding equation for `psbmNoiselessSample` at index `n`. -/
@[simp, grind =]
theorem psbmNoiselessSample_apply (s : ℤ → ℂ) (n : ℤ) :
    psbmNoiselessSample s n = (1 / 2 : ℂ) * s (n - 1) + s n + (1 / 2 : ℂ) * s (n + 1) := by
  rfl

/-- AWGN discrete-time matched-filter sample at index `n` for transmitted sequence `s` and noise
sequence `w`. -/
noncomputable def psbmSample (s w : ℤ → ℂ) (n : ℤ) : ℂ :=
  psbmNoiselessSample s n + w n

/-- Definitional equation for `psbmSample`. -/
theorem psbmSample_def (s w : ℤ → ℂ) :
    psbmSample s w = fun n ↦ psbmNoiselessSample s n + w n := by
  rfl

/-- Unfolding equation for `psbmSample` at index `n`. -/
@[simp, grind =]
theorem psbmSample_apply (s w : ℤ → ℂ) (n : ℤ) :
    psbmSample s w n = psbmNoiselessSample s n + w n := by
  rfl

/-- Frequency non-selective slow-fading matched-filter sample at index `n` with complex channel
attenuation `h`, transmitted sequence `s`, and additive noise `w`. -/
noncomputable def fadingPsbmSample (h : ℂ) (s w : ℤ → ℂ) (n : ℤ) : ℂ :=
  h * psbmNoiselessSample s n + w n

/-- Definitional equation for `fadingPsbmSample`. -/
theorem fadingPsbmSample_def (h : ℂ) (s w : ℤ → ℂ) :
    fadingPsbmSample h s w = fun n ↦ h * psbmNoiselessSample s n + w n := by
  rfl

/-- Unfolding equation for `fadingPsbmSample` at index `n`. -/
@[simp, grind =]
theorem fadingPsbmSample_apply (h : ℂ) (s w : ℤ → ℂ) (n : ℤ) :
    fadingPsbmSample h s w n = h * psbmNoiselessSample s n + w n := by
  rfl

/-- Unit-gain slow-fading sample coincides with the AWGN sample. -/
theorem fadingPsbmSample_one (s w : ℤ → ℂ) (n : ℤ) :
    fadingPsbmSample 1 s w n = psbmSample s w n := by
  simp

/-- A single zero symbol at index `m` eliminates intersymbol interference across `m`, decoupling
the adjacent matched-filter samples at `m - 1` and `m + 1`. -/
theorem zero_separator_decouples_blocks (h : ℂ) (s w : ℤ → ℂ) (m : ℤ) (hm : s m = 0) :
    fadingPsbmSample h s w (m - 1) = h * ((1 / 2 : ℂ) * s (m - 2) + s (m - 1)) + w (m - 1) ∧
    fadingPsbmSample h s w (m + 1) = h * (s (m + 1) + (1 / 2 : ℂ) * s (m + 2)) + w (m + 1) := by
  have h1 : m - 1 - 1 = m - 2 := by ring
  have h2 : m - 1 + 1 = m := by ring
  have h3 : m + 1 - 1 = m := by ring
  have h4 : m + 1 + 1 = m + 2 := by ring
  refine ⟨?_, ?_⟩
  · simp only [fadingPsbmSample_apply, psbmNoiselessSample_apply, h1, h2, hm, mul_zero, add_zero]
  · simp only [fadingPsbmSample_apply, psbmNoiselessSample_apply, h3, h4, hm, mul_zero, zero_add]

/-- When two transmitted sequences both place a zero separator at index `m` and agree strictly to
the right of `m`, their slow-fading matched-filter samples agree strictly to the right of `m`. -/
theorem zero_separator_right_block_independent (h : ℂ) (s₁ s₂ w : ℤ → ℂ) (m : ℤ)
    (hm₁ : s₁ m = 0) (hm₂ : s₂ m = 0) (hr : ∀ k, m < k → s₁ k = s₂ k) :
    ∀ k, m < k → fadingPsbmSample h s₁ w k = fadingPsbmSample h s₂ w k := by
  intro k hk
  simp only [fadingPsbmSample_apply, psbmNoiselessSample_apply]
  have hk0 : s₁ k = s₂ k := hr k hk
  have hk_add : s₁ (k + 1) = s₂ (k + 1) := hr (k + 1) (by omega)
  have hk_sub : s₁ (k - 1) = s₂ (k - 1) := by
    by_cases hkm : k - 1 = m
    · rw [hkm, hm₁, hm₂]
    · exact hr (k - 1) (by omega)
  rw [hk_sub, hk0, hk_add]

/-- When two transmitted sequences both place a zero separator at index `m` and agree strictly to
the left of `m`, their slow-fading matched-filter samples agree strictly to the left of `m`. -/
theorem zero_separator_left_block_independent (h : ℂ) (s₁ s₂ w : ℤ → ℂ) (m : ℤ)
    (hm₁ : s₁ m = 0) (hm₂ : s₂ m = 0) (hl : ∀ k, k < m → s₁ k = s₂ k) :
    ∀ k, k < m → fadingPsbmSample h s₁ w k = fadingPsbmSample h s₂ w k := by
  intro k hk
  simp only [fadingPsbmSample_apply, psbmNoiselessSample_apply]
  have hk0 : s₁ k = s₂ k := hl k hk
  have hk_sub : s₁ (k - 1) = s₂ (k - 1) := hl (k - 1) (by omega)
  have hk_add : s₁ (k + 1) = s₂ (k + 1) := by
    by_cases hkm : k + 1 = m
    · rw [hkm, hm₁, hm₂]
    · exact hl (k + 1) (by omega)
  rw [hk_sub, hk0, hk_add]

/-! ### Finite Interleaved Pilot-Data Sub-Sequences -/

/-- Zero-padded three-symbol pilot sequence `(0, p, 0)` supported on `{0, 1, 2}`. -/
def seqZeroPilotZero (p : ℂ) (k : ℤ) : ℂ :=
  if k = 1 then p else 0

/-- Unfolding equation for `seqZeroPilotZero`. -/
@[simp]
theorem seqZeroPilotZero_apply (p : ℂ) (k : ℤ) :
    seqZeroPilotZero p k = if k = 1 then p else 0 := by
  rfl

/-- The `(0, p, 0)` sub-sequence produces an ISI-free pilot sample at index `1`. -/
theorem fadingPsbmSample_seqZeroPilotZero (h p : ℂ) (w : ℤ → ℂ) :
    fadingPsbmSample h (seqZeroPilotZero p) w 1 = h * p + w 1 := by
  simp only [fadingPsbmSample_apply, psbmNoiselessSample_apply, seqZeroPilotZero_apply]
  norm_num

/-- Zero-padded three-symbol sub-sequence `(d₁, p, -d₁)` supported on `{0, 1, 2}`. -/
def seqDataPilotNegData (d₁ p : ℂ) (k : ℤ) : ℂ :=
  if k = 0 then d₁ else if k = 1 then p else if k = 2 then -d₁ else 0

/-- Unfolding equation for `seqDataPilotNegData`. -/
@[simp]
theorem seqDataPilotNegData_apply (d₁ p : ℂ) (k : ℤ) :
    seqDataPilotNegData d₁ p k =
      if k = 0 then d₁ else if k = 1 then p else if k = 2 then -d₁ else 0 := by
  rfl

/-- The `(d₁, p, -d₁)` sub-sequence cancels data ISI at the middle pilot index `1`. -/
theorem fadingPsbmSample_seqDataPilotNegData (h d₁ p : ℂ) (w : ℤ → ℂ) :
    fadingPsbmSample h (seqDataPilotNegData d₁ p) w 1 = h * p + w 1 := by
  simp only [fadingPsbmSample_apply, psbmNoiselessSample_apply, seqDataPilotNegData_apply]
  norm_num

/-- Zero-padded five-symbol sub-sequence `(d₁, p, -d₁, -p, d₁)` supported on `{0, 1, 2, 3, 4}`. -/
def seqFivePilotData (d₁ p : ℂ) (k : ℤ) : ℂ :=
  if k = 0 then d₁
  else if k = 1 then p
  else if k = 2 then -d₁
  else if k = 3 then -p
  else if k = 4 then d₁
  else 0

/-- Unfolding equation for `seqFivePilotData`. -/
@[simp]
theorem seqFivePilotData_apply (d₁ p : ℂ) (k : ℤ) :
    seqFivePilotData d₁ p k =
      if k = 0 then d₁
      else if k = 1 then p
      else if k = 2 then -d₁
      else if k = 3 then -p
      else if k = 4 then d₁
      else 0 := by
  rfl

/-- Interior sample at index `1` of `(d₁, p, -d₁, -p, d₁)` is ISI-free. -/
theorem fadingPsbmSample_seqFivePilotData_one (h d₁ p : ℂ) (w : ℤ → ℂ) :
    fadingPsbmSample h (seqFivePilotData d₁ p) w 1 = h * p + w 1 := by
  simp only [fadingPsbmSample_apply, psbmNoiselessSample_apply, seqFivePilotData_apply]
  norm_num

/-- Interior sample at index `2` of `(d₁, p, -d₁, -p, d₁)` is ISI-free. -/
theorem fadingPsbmSample_seqFivePilotData_two (h d₁ p : ℂ) (w : ℤ → ℂ) :
    fadingPsbmSample h (seqFivePilotData d₁ p) w 2 = -h * d₁ + w 2 := by
  simp only [fadingPsbmSample_apply, psbmNoiselessSample_apply, seqFivePilotData_apply]
  norm_num

/-- Interior sample at index `3` of `(d₁, p, -d₁, -p, d₁)` is ISI-free. -/
theorem fadingPsbmSample_seqFivePilotData_three (h d₁ p : ℂ) (w : ℤ → ℂ) :
    fadingPsbmSample h (seqFivePilotData d₁ p) w 3 = -h * p + w 3 := by
  simp only [fadingPsbmSample_apply, psbmNoiselessSample_apply, seqFivePilotData_apply]
  norm_num

/-- Zero-padded seven-symbol sub-sequence `(d₁, p, -d₁, -p, d₂, p, -d₂)` supported on
`{0, ..., 6}`. -/
def seqSevenPilotData (d₁ d₂ p : ℂ) (k : ℤ) : ℂ :=
  if k = 0 then d₁
  else if k = 1 then p
  else if k = 2 then -d₁
  else if k = 3 then -p
  else if k = 4 then d₂
  else if k = 5 then p
  else if k = 6 then -d₂
  else 0

/-- Unfolding equation for `seqSevenPilotData`. -/
@[simp]
theorem seqSevenPilotData_apply (d₁ d₂ p : ℂ) (k : ℤ) :
    seqSevenPilotData d₁ d₂ p k =
      if k = 0 then d₁
      else if k = 1 then p
      else if k = 2 then -d₁
      else if k = 3 then -p
      else if k = 4 then d₂
      else if k = 5 then p
      else if k = 6 then -d₂
      else 0 := by
  rfl

/-- Sample at index `1` of `(d₁, p, -d₁, -p, d₂, p, -d₂)` is ISI-free. -/
theorem fadingPsbmSample_seqSevenPilotData_one (h d₁ d₂ p : ℂ) (w : ℤ → ℂ) :
    fadingPsbmSample h (seqSevenPilotData d₁ d₂ p) w 1 = h * p + w 1 := by
  simp only [fadingPsbmSample_apply, psbmNoiselessSample_apply, seqSevenPilotData_apply]
  norm_num

/-- Sample at index `2` of `(d₁, p, -d₁, -p, d₂, p, -d₂)` is ISI-free. -/
theorem fadingPsbmSample_seqSevenPilotData_two (h d₁ d₂ p : ℂ) (w : ℤ → ℂ) :
    fadingPsbmSample h (seqSevenPilotData d₁ d₂ p) w 2 = -h * d₁ + w 2 := by
  simp only [fadingPsbmSample_apply, psbmNoiselessSample_apply, seqSevenPilotData_apply]
  norm_num

/-- Transition sample at index `3` of `(d₁, p, -d₁, -p, d₂, p, -d₂)` carries residual differential
ISI `(1 / 2) * h * (d₂ - d₁)`. -/
theorem fadingPsbmSample_seqSevenPilotData_three (h d₁ d₂ p : ℂ) (w : ℤ → ℂ) :
    fadingPsbmSample h (seqSevenPilotData d₁ d₂ p) w 3 =
      -h * p + (1 / 2 : ℂ) * h * (d₂ - d₁) + w 3 := by
  simp only [fadingPsbmSample_apply, psbmNoiselessSample_apply, seqSevenPilotData_apply]
  norm_num
  ring

/-- Sample at index `4` of `(d₁, p, -d₁, -p, d₂, p, -d₂)` is ISI-free. -/
theorem fadingPsbmSample_seqSevenPilotData_four (h d₁ d₂ p : ℂ) (w : ℤ → ℂ) :
    fadingPsbmSample h (seqSevenPilotData d₁ d₂ p) w 4 = h * d₂ + w 4 := by
  simp only [fadingPsbmSample_apply, psbmNoiselessSample_apply, seqSevenPilotData_apply]
  norm_num

/-- Sample at index `5` of `(d₁, p, -d₁, -p, d₂, p, -d₂)` is ISI-free. -/
theorem fadingPsbmSample_seqSevenPilotData_five (h d₁ d₂ p : ℂ) (w : ℤ → ℂ) :
    fadingPsbmSample h (seqSevenPilotData d₁ d₂ p) w 5 = h * p + w 5 := by
  simp only [fadingPsbmSample_apply, psbmNoiselessSample_apply, seqSevenPilotData_apply]
  norm_num

/-- Zero-padded two-pilot block `(d₁, p, p, -d₁)` supported on `{0, 1, 2, 3}`. -/
def seqTwoPilotBlock (d₁ p : ℂ) (k : ℤ) : ℂ :=
  if k = 0 then d₁ else if k = 1 then p else if k = 2 then p else if k = 3 then -d₁ else 0

/-- Unfolding equation for `seqTwoPilotBlock`. -/
@[simp]
theorem seqTwoPilotBlock_apply (d₁ p : ℂ) (k : ℤ) :
    seqTwoPilotBlock d₁ p k =
      if k = 0 then d₁ else if k = 1 then p else if k = 2 then p else if k = 3 then -d₁ else 0 := by
  rfl

/-- Left middle pilot sample at index `1` of `(d₁, p, p, -d₁)`. -/
theorem twoPilot_middle_left (h d₁ p : ℂ) (w : ℤ → ℂ) :
    fadingPsbmSample h (seqTwoPilotBlock d₁ p) w 1 =
      h * (3 / 2 : ℂ) * p + h * (1 / 2 : ℂ) * d₁ + w 1 := by
  simp only [fadingPsbmSample_apply, psbmNoiselessSample_apply, seqTwoPilotBlock_apply]
  norm_num
  ring

/-- Right middle pilot sample at index `2` of `(d₁, p, p, -d₁)`. -/
theorem twoPilot_middle_right (h d₁ p : ℂ) (w : ℤ → ℂ) :
    fadingPsbmSample h (seqTwoPilotBlock d₁ p) w 2 =
      h * (3 / 2 : ℂ) * p - h * (1 / 2 : ℂ) * d₁ + w 2 := by
  simp only [fadingPsbmSample_apply, psbmNoiselessSample_apply, seqTwoPilotBlock_apply]
  norm_num
  ring

/-- Combining the two middle pilot samples of `(d₁, p, p, -d₁)` cancels `d₁` and yields
`3 * h * p + (w 1 + w 2)`. -/
theorem twoPilot_combined (h d₁ p : ℂ) (w : ℤ → ℂ) :
    fadingPsbmSample h (seqTwoPilotBlock d₁ p) w 1 +
      fadingPsbmSample h (seqTwoPilotBlock d₁ p) w 2 =
      3 * h * p + (w 1 + w 2) := by
  rw [twoPilot_middle_left, twoPilot_middle_right]
  ring

/-! ### Alternating Pilot-Data Frame -/

/-- Zero-padded alternating pilot-data frame `(-p, d 0, p, d 1, ..., d (N - 1), (-1)^(N+1) * p)`
of length `2 * N + 1` supported on `{0, ..., 2 * N}`. -/
def alternatingPilotDataSeq (N : ℕ) (p : ℂ) (d : ℕ → ℂ) (k : ℤ) : ℂ :=
  if 0 ≤ k ∧ k ≤ 2 * N then
    if Even k.toNat then (-1 : ℂ) ^ (k.toNat / 2 + 1) * p else d (k.toNat / 2)
  else 0

/-- Definitional equation for `alternatingPilotDataSeq`. -/
theorem alternatingPilotDataSeq_def (N : ℕ) (p : ℂ) (d : ℕ → ℂ) :
    alternatingPilotDataSeq N p d = fun k : ℤ ↦
      if 0 ≤ k ∧ k ≤ 2 * N then
        if Even k.toNat then (-1 : ℂ) ^ (k.toNat / 2 + 1) * p else d (k.toNat / 2)
      else 0 := by
  rfl

/-- Unfolding equation for `alternatingPilotDataSeq`. -/
@[simp]
theorem alternatingPilotDataSeq_apply (N : ℕ) (p : ℂ) (d : ℕ → ℂ) (k : ℤ) :
    alternatingPilotDataSeq N p d k =
      if 0 ≤ k ∧ k ≤ 2 * N then
        if Even k.toNat then (-1 : ℂ) ^ (k.toNat / 2 + 1) * p else d (k.toNat / 2)
      else 0 := by
  rfl

private lemma alternatingPilotDataSeq_even {N : ℕ} (p : ℂ) (d : ℕ → ℂ) {n : ℕ} (hn : n ≤ N) :
    alternatingPilotDataSeq N p d (2 * n) = (-1 : ℂ) ^ (n + 1) * p := by
  have hbound : 0 ≤ (2 * (n : ℤ)) ∧ (2 * (n : ℤ)) ≤ 2 * (N : ℤ) := by omega
  have htoNat : (2 * (n : ℤ)).toNat = 2 * n := by omega
  have heven : Even (2 * n) := ⟨n, by ring⟩
  rw [alternatingPilotDataSeq_apply]
  split_ifs <;> [rw [htoNat, Nat.mul_div_cancel_left n zero_lt_two]; contradiction]

private lemma alternatingPilotDataSeq_odd {N : ℕ} (p : ℂ) (d : ℕ → ℂ) {n : ℕ} (hn : n < N) :
    alternatingPilotDataSeq N p d (2 * n + 1) = d n := by
  have hbound : 0 ≤ (2 * (n : ℤ) + 1) ∧ (2 * (n : ℤ) + 1) ≤ 2 * (N : ℤ) := by omega
  have htoNat : (2 * (n : ℤ) + 1).toNat = 2 * n + 1 := by omega
  have hodd : ¬ Even (2 * n + 1) := Nat.not_even_two_mul_add_one n
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [alternatingPilotDataSeq_apply]
  split_ifs <;> [contradiction; rw [htoNat, hdiv]]

private lemma alternatingPilotDataSeq_neg {N : ℕ} (p : ℂ) (d : ℕ → ℂ) {k : ℤ} (hk : k < 0) :
    alternatingPilotDataSeq N p d k = 0 := by
  rw [alternatingPilotDataSeq_apply]
  split_ifs <;> [omega; omega; rfl]

private lemma alternatingPilotDataSeq_gt {N : ℕ} (p : ℂ) (d : ℕ → ℂ) {k : ℤ}
    (hk : 2 * (N : ℤ) < k) : alternatingPilotDataSeq N p d k = 0 := by
  rw [alternatingPilotDataSeq_apply]
  split_ifs <;> [omega; omega; rfl]

/-- Every data symbol `d n` (`n < N`) in the alternating pilot-data frame is received completely
free of intersymbol interference. -/
theorem alternatingPilotData_data_isi_free (N : ℕ) (h p : ℂ) (d : ℕ → ℂ) (w : ℤ → ℂ)
    {n : ℕ} (hn : n < N) :
    fadingPsbmSample h (alternatingPilotDataSeq N p d) w (2 * n + 1) =
      h * d n + w (2 * n + 1) := by
  rw [fadingPsbmSample_apply, psbmNoiselessSample_apply]
  have hleft : (2 * (n : ℤ) + 1) - 1 = 2 * (n : ℤ) := by ring
  have hright : (2 * (n : ℤ) + 1) + 1 = 2 * ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hleft, hright, alternatingPilotDataSeq_even p d (by omega),
    alternatingPilotDataSeq_odd p d hn, alternatingPilotDataSeq_even p d (by omega)]
  ring

/-- Coherent alternating sum over all `N + 1` pilot positions cancels all data symbols and yields
`((N + 1 : ℂ)) * h * p` plus weighted noise. -/
theorem alternatingPilotData_pilot_sum (N : ℕ) (h p : ℂ) (d : ℕ → ℂ) (w : ℤ → ℂ) :
    ∑ n ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ (n + 1) * fadingPsbmSample h (alternatingPilotDataSeq N p d) w (2 * n) =
      ((N + 1 : ℂ)) * h * p + ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ (n + 1) * w (2 * n) := by
  let s := alternatingPilotDataSeq N p d
  have hterm : ∀ n ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ (n + 1) * fadingPsbmSample h s w (2 * n) =
        h * p + h * ((1 / 2 : ℂ) * ((-1 : ℂ) ^ (n + 1) * s (2 * n - 1)) +
          (1 / 2 : ℂ) * ((-1 : ℂ) ^ (n + 1) * s (2 * n + 1))) +
        (-1 : ℂ) ^ (n + 1) * w (2 * n) := by
    intro n hn
    have hnle : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [fadingPsbmSample_apply, psbmNoiselessSample_apply]
    dsimp only [s]
    rw [alternatingPilotDataSeq_even p d hnle]
    have hsq : (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      (-1 : ℂ) ^ (n + 1) *
          (h * ((1 / 2 : ℂ) * alternatingPilotDataSeq N p d (2 * n - 1) +
            (-1 : ℂ) ^ (n + 1) * p +
            (1 / 2 : ℂ) * alternatingPilotDataSeq N p d (2 * n + 1)) + w (2 * n))
        = h * p * ((-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n + 1)) +
            h * ((1 / 2 : ℂ) * ((-1 : ℂ) ^ (n + 1) * alternatingPilotDataSeq N p d (2 * n - 1)) +
              (1 / 2 : ℂ) * ((-1 : ℂ) ^ (n + 1) * alternatingPilotDataSeq N p d (2 * n + 1))) +
            (-1 : ℂ) ^ (n + 1) * w (2 * n) := by ring
      _ = h * p +
            h * ((1 / 2 : ℂ) * ((-1 : ℂ) ^ (n + 1) * alternatingPilotDataSeq N p d (2 * n - 1)) +
              (1 / 2 : ℂ) * ((-1 : ℂ) ^ (n + 1) * alternatingPilotDataSeq N p d (2 * n + 1))) +
            (-1 : ℂ) ^ (n + 1) * w (2 * n) := by rw [hsq, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hleft :
      ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ (n + 1) * s (2 * n - 1) =
        - ∑ n ∈ Finset.range N, (-1 : ℂ) ^ (n + 1) * d n := by
    rw [Finset.sum_range_succ']
    have hneg : s (2 * ((0 : ℕ) : ℤ) - 1) = 0 :=
      alternatingPilotDataSeq_neg p d (by omega)
    rw [hneg, mul_zero, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnlt : n < N := Finset.mem_range.mp hn
    have hidx : 2 * ((n + 1 : ℕ) : ℤ) - 1 = 2 * (n : ℤ) + 1 := by push_cast; ring
    dsimp only [s]
    rw [hidx, alternatingPilotDataSeq_odd p d hnlt]
    ring
  have hright :
      ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ (n + 1) * s (2 * n + 1) =
        ∑ n ∈ Finset.range N, (-1 : ℂ) ^ (n + 1) * d n := by
    rw [Finset.sum_range_succ]
    have hgt : s (2 * (N : ℤ) + 1) = 0 :=
      alternatingPilotDataSeq_gt p d (by omega)
    rw [hgt, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    dsimp only [s]
    rw [alternatingPilotDataSeq_odd p d (Finset.mem_range.mp hn)]
  have hcancel :
      ∑ n ∈ Finset.range (N + 1),
          ((1 / 2 : ℂ) * ((-1 : ℂ) ^ (n + 1) * s (2 * n - 1)) +
            (1 / 2 : ℂ) * ((-1 : ℂ) ^ (n + 1) * s (2 * n + 1))) = 0 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hleft, hright]
    ring
  rw [← Finset.mul_sum, hcancel, mul_zero, add_zero]
  push_cast
  ring

/-- Summing only the first `N` pilot samples (`1 ≤ N`) leaves the final data interference term
`(1 / 2 : ℂ) * (-1 : ℂ) ^ N * h * d (N - 1)` uncanceled. -/
theorem alternatingPilotData_pilot_sum_truncated (N : ℕ) (hN : 1 ≤ N) (h p : ℂ)
    (d : ℕ → ℂ) (w : ℤ → ℂ) :
    ∑ n ∈ Finset.range N,
      (-1 : ℂ) ^ (n + 1) * fadingPsbmSample h (alternatingPilotDataSeq N p d) w (2 * n) =
      (N : ℂ) * h * p + (1 / 2 : ℂ) * (-1 : ℂ) ^ N * h * d (N - 1) +
        ∑ n ∈ Finset.range N, (-1 : ℂ) ^ (n + 1) * w (2 * n) := by
  have hfull := alternatingPilotData_pilot_sum N h p d w
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at hfull
  have hlast :
      (-1 : ℂ) ^ (N + 1) * fadingPsbmSample h (alternatingPilotDataSeq N p d) w (2 * N) =
        h * p - (1 / 2 : ℂ) * (-1 : ℂ) ^ N * h * d (N - 1) + (-1 : ℂ) ^ (N + 1) * w (2 * N) := by
    rw [fadingPsbmSample_apply, psbmNoiselessSample_apply]
    have hidx1 : 2 * (N : ℤ) - 1 = 2 * ((N - 1 : ℕ) : ℤ) + 1 := by omega
    have hidx2 : 2 * (N : ℤ) + 1 > 2 * (N : ℤ) := by omega
    rw [hidx1, alternatingPilotDataSeq_odd p d (by omega),
      alternatingPilotDataSeq_even p d le_rfl, alternatingPilotDataSeq_gt p d hidx2]
    have hsq : (-1 : ℂ) ^ (N + 1) * (-1 : ℂ) ^ (N + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      (-1 : ℂ) ^ (N + 1) *
          (h * ((1 / 2 : ℂ) * d (N - 1) + (-1 : ℂ) ^ (N + 1) * p + (1 / 2 : ℂ) * 0) +
            w (2 * N))
        = h * p * ((-1 : ℂ) ^ (N + 1) * (-1 : ℂ) ^ (N + 1)) -
            (1 / 2 : ℂ) * (-1 : ℂ) ^ N * h * d (N - 1) +
            (-1 : ℂ) ^ (N + 1) * w (2 * N) := by ring
      _ = h * p - (1 / 2 : ℂ) * (-1 : ℂ) ^ N * h * d (N - 1) +
            (-1 : ℂ) ^ (N + 1) * w (2 * N) := by rw [hsq, mul_one]
  rw [hlast] at hfull
  linear_combination hfull

/-- When `N` is odd, the uncanceled data term in the `N`-pilot truncated sum simplifies to
`- (1 / 2 : ℂ) * h * d (N - 1)`. -/
theorem alternatingPilotData_pilot_sum_truncated_odd (N : ℕ) (hN : Odd N) (h p : ℂ)
    (d : ℕ → ℂ) (w : ℤ → ℂ) :
    ∑ n ∈ Finset.range N,
      (-1 : ℂ) ^ (n + 1) * fadingPsbmSample h (alternatingPilotDataSeq N p d) w (2 * n) =
      (N : ℂ) * h * p - (1 / 2 : ℂ) * h * d (N - 1) +
        ∑ n ∈ Finset.range N, (-1 : ℂ) ^ (n + 1) * w (2 * n) := by
  have hpos : 1 ≤ N := by
    rcases hN with ⟨k, rfl⟩
    omega
  rw [alternatingPilotData_pilot_sum_truncated N hpos h p d w, hN.neg_one_pow]
  ring

/-- The literal truncated `N`-pilot alternating sum identity does not hold universally across all
frame lengths `N`, channel gains `h`, pilot symbols `p`, data sequences `d`, and noise sequences
`w`. -/
theorem alternatingPilotData_literal_N_pilot_sum_false :
    ¬ (∀ (N : ℕ) (h p : ℂ) (d : ℕ → ℂ) (w : ℤ → ℂ),
      ∑ n ∈ Finset.range N,
        (-1 : ℂ) ^ (n + 1) * fadingPsbmSample h (alternatingPilotDataSeq N p d) w (2 * n) =
        (N : ℂ) * h * p + ∑ n ∈ Finset.range N, (-1 : ℂ) ^ (n + 1) * w (2 * n)) := by
  intro hall
  have h1 := hall 2 1 1 (fun _ ↦ 2) (fun _ ↦ 0)
  have h2 := alternatingPilotData_pilot_sum_truncated 2 (by omega) 1 1 (fun _ ↦ 2) (fun _ ↦ 0)
  rw [h2] at h1
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at h1
  norm_num at h1

/-! ### Symbol Repetition Diversity -/

/-- Zero-padded Nyquist repetition sequence transmitting `d` at even indices `2 * n` for
`n < N`. -/
def nyquistRepetitionSeq (N : ℕ) (d : ℂ) (k : ℤ) : ℂ :=
  if 0 ≤ k ∧ k < 2 * N ∧ Even k.toNat then d else 0

/-- Unfolding equation for `nyquistRepetitionSeq`. -/
@[simp]
theorem nyquistRepetitionSeq_apply (N : ℕ) (d : ℂ) (k : ℤ) :
    nyquistRepetitionSeq N d k = if 0 ≤ k ∧ k < 2 * N ∧ Even k.toNat then d else 0 := by
  rfl

/-- Zero-padded PSBM repetition sequence transmitting `d` at `N₁` consecutive indices
`0 ≤ k < N₁`. -/
def psbmRepetitionSeq (N₁ : ℕ) (d : ℂ) (k : ℤ) : ℂ :=
  if 0 ≤ k ∧ k < N₁ then d else 0

/-- Unfolding equation for `psbmRepetitionSeq`. -/
@[simp]
theorem psbmRepetitionSeq_apply (N₁ : ℕ) (d : ℂ) (k : ℤ) :
    psbmRepetitionSeq N₁ d k = if 0 ≤ k ∧ k < N₁ then d else 0 := by
  rfl

/-- Coherent combining of the `N` Nyquist repetition samples recovers `N * h * d` with zero
ISI. -/
theorem nyquist_repetition_combined (N : ℕ) (h d : ℂ) (w : ℤ → ℂ) :
    ∑ n ∈ Finset.range N, fadingPsbmSample h (nyquistRepetitionSeq N d) w (2 * n) =
      (N : ℂ) * h * d + ∑ n ∈ Finset.range N, w (2 * n) := by
  have hterm : ∀ n ∈ Finset.range N,
      fadingPsbmSample h (nyquistRepetitionSeq N d) w (2 * n) = h * d + w (2 * n) := by
    intro n hn
    have hnlt : n < N := Finset.mem_range.mp hn
    rw [fadingPsbmSample_apply, psbmNoiselessSample_apply]
    have hleft : nyquistRepetitionSeq N d (2 * (n : ℤ) - 1) = 0 := by
      rw [nyquistRepetitionSeq_apply]
      split_ifs with hcond
      · exfalso
        rcases hcond with ⟨h0, _, hev⟩
        have htoNat : (2 * (n : ℤ) - 1).toNat = 2 * (n - 1) + 1 := by omega
        rw [htoNat] at hev
        exact Nat.not_even_two_mul_add_one (n - 1) hev
      · rfl
    have hmid : nyquistRepetitionSeq N d (2 * (n : ℤ)) = d := by
      rw [nyquistRepetitionSeq_apply]
      split_ifs with hcond
      · rfl
      · exfalso
        apply hcond
        refine ⟨by omega, by omega, ?_⟩
        have htoNat : (2 * (n : ℤ)).toNat = 2 * n := by omega
        rw [htoNat]
        exact ⟨n, by ring⟩
    have hright : nyquistRepetitionSeq N d (2 * (n : ℤ) + 1) = 0 := by
      rw [nyquistRepetitionSeq_apply]
      split_ifs with hcond
      · exfalso
        rcases hcond with ⟨_, _, hev⟩
        have htoNat : (2 * (n : ℤ) + 1).toNat = 2 * n + 1 := by omega
        rw [htoNat] at hev
        exact Nat.not_even_two_mul_add_one n hev
      · rfl
    rw [hleft, hmid, hright]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  ring

private lemma sum_psbmRepetitionSeq_noiseless {N₁ : ℕ} (hN₁ : 2 ≤ N₁) (x : ℂ) :
    ∑ k ∈ Finset.range N₁, psbmNoiselessSample (psbmRepetitionSeq N₁ x) k =
      (2 * (N₁ : ℂ) - 1) * x := by
  let s := psbmRepetitionSeq N₁ x
  have hterm : ∀ k ∈ Finset.range N₁,
      psbmNoiselessSample s k = (1 / 2 : ℂ) * s (k - 1) + s k + (1 / 2 : ℂ) * s (k + 1) :=
    fun k _ ↦ psbmNoiselessSample_apply s k
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hmid : ∑ k ∈ Finset.range N₁, s k = (N₁ : ℂ) * x := by
    have h1 : ∀ k ∈ Finset.range N₁, s k = x := fun k hk ↦ by
      have hklt : k < N₁ := Finset.mem_range.mp hk
      dsimp only [s]
      rw [psbmRepetitionSeq_apply]
      split_ifs <;> [rfl; omega]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hN1_eq : N₁ = (N₁ - 1) + 1 := by omega
  have hcast : ((N₁ - 1 : ℕ) : ℂ) = (N₁ : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hleft : ∑ k ∈ Finset.range N₁, s (k - 1) = ((N₁ : ℂ) - 1) * x := by
    conv_lhs => rw [hN1_eq, Finset.sum_range_succ']
    have h0 : s ((0 : ℕ) - 1) = 0 := by
      dsimp only [s]
      rw [psbmRepetitionSeq_apply]
      split_ifs <;> [omega; rfl]
    have hrest : ∀ k ∈ Finset.range (N₁ - 1), s (((k + 1 : ℕ) : ℤ) - 1) = x := fun k hk ↦ by
      have hklt : k < N₁ - 1 := Finset.mem_range.mp hk
      dsimp only [s]
      rw [psbmRepetitionSeq_apply]
      split_ifs <;> [rfl; omega]
    rw [h0, add_zero, Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, hcast]
  have hright : ∑ k ∈ Finset.range N₁, s (k + 1) = ((N₁ : ℂ) - 1) * x := by
    conv_lhs => rw [hN1_eq, Finset.sum_range_succ]
    have hlast : s ((N₁ - 1 : ℕ) + 1) = 0 := by
      dsimp only [s]
      rw [psbmRepetitionSeq_apply]
      split_ifs <;> [omega; rfl]
    have hrest : ∀ k ∈ Finset.range (N₁ - 1), s ((k : ℤ) + 1) = x := fun k hk ↦ by
      have hklt : k < N₁ - 1 := Finset.mem_range.mp hk
      dsimp only [s]
      rw [psbmRepetitionSeq_apply]
      split_ifs <;> [rfl; omega]
    rw [hlast, add_zero, Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, hcast]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hleft, hmid, hright]
  ring

/-- Coherent combining of the `N₁` PSBM repetition samples (`2 ≤ N₁`) with energy normalization
`1 / Real.sqrt 2`. -/
theorem psbm_repetition_combined {N₁ : ℕ} (hN₁ : 2 ≤ N₁) (h d : ℂ) (w : ℤ → ℂ) :
    ∑ k ∈ Finset.range N₁,
      fadingPsbmSample h (psbmRepetitionSeq N₁ (d / Real.sqrt 2)) w k =
      (2 * (3 / 2 : ℂ) + 2 * ((N₁ : ℂ) - 2)) * h * (d / Real.sqrt 2) +
        ∑ k ∈ Finset.range N₁, w k := by
  have hterm : ∀ k ∈ Finset.range N₁,
      fadingPsbmSample h (psbmRepetitionSeq N₁ (d / Real.sqrt 2)) w k =
        h * psbmNoiselessSample (psbmRepetitionSeq N₁ (d / Real.sqrt 2)) k + w k :=
    fun k _ ↦ fadingPsbmSample_apply h _ w k
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_psbmRepetitionSeq_noiseless hN₁]
  ring

/-- Simplified form of `psbm_repetition_combined`. -/
theorem psbm_repetition_combined_eq {N₁ : ℕ} (hN₁ : 2 ≤ N₁) (h d : ℂ) (w : ℤ → ℂ) :
    ∑ k ∈ Finset.range N₁,
      fadingPsbmSample h (psbmRepetitionSeq N₁ (d / Real.sqrt 2)) w k =
      ((2 * (N₁ : ℂ) - 1) / Real.sqrt 2) * h * d + ∑ k ∈ Finset.range N₁, w k := by
  rw [psbm_repetition_combined hN₁]
  ring

/-- For sequence length `N₁ = 2 * N - 1` (`2 ≤ N`), the PSBM repetition SNR factor equals
`2 * N - 3 / 2`, which strictly exceeds the Nyquist repetition SNR factor `N`. -/
theorem psbm_repetition_snr_factor (N : ℕ) (hN : 2 ≤ N) :
    let N₁ := 2 * N - 1
    ((2 * (N₁ : ℝ) - 1) ^ 2 / 2) / (2 * (N₁ : ℝ) - 1) = 2 * (N : ℝ) - 3 / 2 ∧
      (N : ℝ) < 2 * (N : ℝ) - 3 / 2 := by
  intro N₁
  have hN1_cast : (N₁ : ℝ) = 2 * (N : ℝ) - 1 := by
    dsimp [N₁]
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hne : 2 * (N₁ : ℝ) - 1 ≠ 0 := by linarith
  constructor
  · field_simp
    rw [hN1_cast]
    ring
  · linarith

/-- The relative SNR gain `(2 * N - 3 / 2) / N` of PSBM symbol repetition over Nyquist signaling
converges to `2` (approximately `3.01 dB`) as `N → ∞`. -/
theorem psbm_repetition_snr_gain_tendsto :
    Filter.Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) - 3 / 2) / (N : ℝ)) Filter.atTop (nhds 2) := by
  have hlim : Filter.Tendsto (fun N : ℕ ↦ (2 : ℝ) - (3 / 2 : ℝ) * (N : ℝ)⁻¹)
      Filter.atTop (nhds 2) := by
    have hinv : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h0 : Filter.Tendsto (fun N : ℕ ↦ (2 : ℝ) - (3 / 2 : ℝ) * (N : ℝ)⁻¹)
        Filter.atTop (nhds (2 - (3 / 2 : ℝ) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
    simpa using h0
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-! ### Orthogonal Spreading Correlator and Rademacher Probabilities -/

/-- Interleaved two-stream spreading sequence placing `a n` at even index `2 * n` and `b n` at
odd index `2 * n + 1` for `n < N`. -/
def interleavedSpreadingSeq (N : ℕ) (a b : ℕ → ℂ) (k : ℤ) : ℂ :=
  if 0 ≤ k ∧ k < 2 * N then
    if Even k.toNat then a (k.toNat / 2) else b (k.toNat / 2)
  else 0

/-- Definitional equation for `interleavedSpreadingSeq`. -/
theorem interleavedSpreadingSeq_def (N : ℕ) (a b : ℕ → ℂ) :
    interleavedSpreadingSeq N a b = fun k : ℤ ↦
      if 0 ≤ k ∧ k < 2 * N then
        if Even k.toNat then a (k.toNat / 2) else b (k.toNat / 2)
      else 0 := by
  rfl

/-- Unfolding equation for `interleavedSpreadingSeq`. -/
@[simp]
theorem interleavedSpreadingSeq_apply (N : ℕ) (a b : ℕ → ℂ) (k : ℤ) :
    interleavedSpreadingSeq N a b k =
      if 0 ≤ k ∧ k < 2 * N then
        if Even k.toNat then a (k.toNat / 2) else b (k.toNat / 2)
      else 0 := by
  rfl

private lemma interleavedSpreadingSeq_even {N : ℕ} (a b : ℕ → ℂ) {n : ℕ} (hn : n < N) :
    interleavedSpreadingSeq N a b (2 * n) = a n := by
  have hbound : 0 ≤ (2 * (n : ℤ)) ∧ (2 * (n : ℤ)) < 2 * (N : ℤ) := by omega
  have htoNat : (2 * (n : ℤ)).toNat = 2 * n := by omega
  have heven : Even (2 * n) := ⟨n, by ring⟩
  rw [interleavedSpreadingSeq_apply]
  split_ifs <;> [rw [htoNat, Nat.mul_div_cancel_left n zero_lt_two]; contradiction]

private lemma interleavedSpreadingSeq_odd {N : ℕ} (a b : ℕ → ℂ) {n : ℕ} (hn : n < N) :
    interleavedSpreadingSeq N a b (2 * n + 1) = b n := by
  have hbound : 0 ≤ (2 * (n : ℤ) + 1) ∧ (2 * (n : ℤ) + 1) < 2 * (N : ℤ) := by omega
  have htoNat : (2 * (n : ℤ) + 1).toNat = 2 * n + 1 := by omega
  have hodd : ¬ Even (2 * n + 1) := Nat.not_even_two_mul_add_one n
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [interleavedSpreadingSeq_apply]
  split_ifs <;> [contradiction; rw [htoNat, hdiv]]

private lemma interleavedSpreadingSeq_neg {N : ℕ} (a b : ℕ → ℂ) {k : ℤ} (hk : k < 0) :
    interleavedSpreadingSeq N a b k = 0 := by
  rw [interleavedSpreadingSeq_apply]
  split_ifs <;> [omega; omega; rfl]

private lemma interleavedSpreadingSeq_ge {N : ℕ} (a b : ℕ → ℂ) {k : ℤ}
    (hk : 2 * (N : ℤ) ≤ k) : interleavedSpreadingSeq N a b k = 0 := by
  rw [interleavedSpreadingSeq_apply]
  split_ifs <;> [omega; omega; rfl]

/-- Exact correlator expansion for stream 1 (`c₁`), displaying the desired signal auto-correlation
and the zero-lag and unit-shift cross-correlations with stream 2 (`c₂`). -/
theorem spreading_correlator_stream1 (N : ℕ) (d₁ d₂ : ℂ) (c₁ c₂ : ℕ → ℂ) (w : ℤ → ℂ) :
    ∑ n ∈ Finset.range N,
      psbmSample (interleavedSpreadingSeq N (fun n ↦ d₁ * c₁ n) (fun n ↦ d₂ * c₂ n)) w (2 * n) *
        star (c₁ n) =
      d₁ * (∑ n ∈ Finset.range N, c₁ n * star (c₁ n)) +
        (1 / 2 : ℂ) * d₂ *
          ((∑ n ∈ Finset.range N, c₂ n * star (c₁ n)) +
            (∑ n ∈ Finset.range (N - 1), c₂ n * star (c₁ (n + 1)))) +
        ∑ n ∈ Finset.range N, w (2 * n) * star (c₁ n) := by
  let a : ℕ → ℂ := fun n ↦ d₁ * c₁ n
  let b : ℕ → ℂ := fun n ↦ d₂ * c₂ n
  let s := interleavedSpreadingSeq N a b
  have hterm : ∀ n ∈ Finset.range N,
      psbmSample s w (2 * n) * star (c₁ n) =
        d₁ * (c₁ n * star (c₁ n)) + (1 / 2 : ℂ) * d₂ * (c₂ n * star (c₁ n)) +
          (1 / 2 : ℂ) * (s (2 * n - 1) * star (c₁ n)) + w (2 * n) * star (c₁ n) := by
    intro n hn
    have hnlt : n < N := Finset.mem_range.mp hn
    rw [psbmSample_apply, psbmNoiselessSample_apply]
    dsimp only [s]
    rw [interleavedSpreadingSeq_even a b hnlt, interleavedSpreadingSeq_odd a b hnlt]
    dsimp [a, b]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have hshift :
      ∑ n ∈ Finset.range N, s (2 * n - 1) * star (c₁ n) =
        d₂ * ∑ n ∈ Finset.range (N - 1), c₂ n * star (c₁ (n + 1)) := by
    rcases N with _ | M
    · simp
    · rw [Finset.sum_range_succ']
      have h0 : s (2 * ((0 : ℕ) : ℤ) - 1) = 0 :=
        interleavedSpreadingSeq_neg a b (by omega)
      rw [h0, zero_mul, add_zero, Nat.add_sub_cancel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnlt : n < M := Finset.mem_range.mp hn
      have hidx : 2 * ((n + 1 : ℕ) : ℤ) - 1 = 2 * (n : ℤ) + 1 := by push_cast; ring
      dsimp only [s]
      rw [hidx, interleavedSpreadingSeq_odd a b (by omega)]
      dsimp [b]
      ring
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hshift]
  ring

/-- Exact correlator expansion for stream 2 (`c₂`), displaying the desired signal auto-correlation
and the zero-lag and unit-shift cross-correlations with stream 1 (`c₁`). -/
theorem spreading_correlator_stream2 (N : ℕ) (d₁ d₂ : ℂ) (c₁ c₂ : ℕ → ℂ) (w : ℤ → ℂ) :
    ∑ n ∈ Finset.range N,
      psbmSample
        (interleavedSpreadingSeq N (fun n ↦ d₁ * c₁ n) (fun n ↦ d₂ * c₂ n)) w (2 * n + 1) *
        star (c₂ n) =
      d₂ * (∑ n ∈ Finset.range N, c₂ n * star (c₂ n)) +
        (1 / 2 : ℂ) * d₁ *
          ((∑ n ∈ Finset.range N, c₁ n * star (c₂ n)) +
            (∑ n ∈ Finset.range (N - 1), c₁ (n + 1) * star (c₂ n))) +
        ∑ n ∈ Finset.range N, w (2 * n + 1) * star (c₂ n) := by
  let a : ℕ → ℂ := fun n ↦ d₁ * c₁ n
  let b : ℕ → ℂ := fun n ↦ d₂ * c₂ n
  let s := interleavedSpreadingSeq N a b
  have hterm : ∀ n ∈ Finset.range N,
      psbmSample s w (2 * n + 1) * star (c₂ n) =
        d₂ * (c₂ n * star (c₂ n)) + (1 / 2 : ℂ) * d₁ * (c₁ n * star (c₂ n)) +
          (1 / 2 : ℂ) * (s (2 * n + 2) * star (c₂ n)) + w (2 * n + 1) * star (c₂ n) := by
    intro n hn
    have hnlt : n < N := Finset.mem_range.mp hn
    rw [psbmSample_apply, psbmNoiselessSample_apply]
    have hleft : (2 * (n : ℤ) + 1) - 1 = 2 * (n : ℤ) := by ring
    have hright : (2 * (n : ℤ) + 1) + 1 = 2 * (n : ℤ) + 2 := by ring
    dsimp only [s]
    rw [hleft, hright, interleavedSpreadingSeq_even a b hnlt,
      interleavedSpreadingSeq_odd a b hnlt]
    dsimp [a, b]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have hshift :
      ∑ n ∈ Finset.range N, s (2 * n + 2) * star (c₂ n) =
        d₁ * ∑ n ∈ Finset.range (N - 1), c₁ (n + 1) * star (c₂ n) := by
    rcases N with _ | M
    · simp
    · rw [Finset.sum_range_succ]
      have hlast : s (2 * (M : ℤ) + 2) = 0 :=
        interleavedSpreadingSeq_ge a b (by omega)
      rw [hlast, zero_mul, add_zero, Nat.add_sub_cancel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnlt : n < M := Finset.mem_range.mp hn
      have hidx : 2 * (n : ℤ) + 2 = 2 * ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      dsimp only [s]
      rw [hidx, interleavedSpreadingSeq_even a b (by omega)]
      dsimp [a]
      ring
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hshift]
  ring

/-- When both zero-lag and unit-shift cross-correlations vanish and each sequence has energy `N`,
both correlators recover `N * d₁` and `N * d₂` free of inter-stream interference. -/
theorem spreading_correlator_exact_of_lag0_lag1 (N : ℕ) (d₁ d₂ : ℂ)
    (c₁ c₂ : ℕ → ℂ) (w : ℤ → ℂ)
    (hnorm₁ : ∑ n ∈ Finset.range N, c₁ n * star (c₁ n) = N)
    (hnorm₂ : ∑ n ∈ Finset.range N, c₂ n * star (c₂ n) = N)
    (hlag₀ : ∑ n ∈ Finset.range N, c₁ n * star (c₂ n) = 0)
    (hlag₁ : ∑ n ∈ Finset.range (N - 1), c₁ (n + 1) * star (c₂ n) = 0) :
    (∑ n ∈ Finset.range N,
      psbmSample
        (interleavedSpreadingSeq N (fun n ↦ d₁ * c₁ n) (fun n ↦ d₂ * c₂ n)) w (2 * n) *
        star (c₁ n) =
      (N : ℂ) * d₁ + ∑ n ∈ Finset.range N, w (2 * n) * star (c₁ n)) ∧
    (∑ n ∈ Finset.range N,
      psbmSample
        (interleavedSpreadingSeq N (fun n ↦ d₁ * c₁ n) (fun n ↦ d₂ * c₂ n)) w (2 * n + 1) *
        star (c₂ n) =
      (N : ℂ) * d₂ + ∑ n ∈ Finset.range N, w (2 * n + 1) * star (c₂ n)) := by
  have hlag₀' : ∑ n ∈ Finset.range N, c₂ n * star (c₁ n) = 0 := by
    have h := congrArg star hlag₀
    rw [star_sum, star_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [star_mul, star_star, mul_comm]
  have hlag₁' : ∑ n ∈ Finset.range (N - 1), c₂ n * star (c₁ (n + 1)) = 0 := by
    have h := congrArg star hlag₁
    rw [star_sum, star_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [star_mul, star_star, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [spreading_correlator_stream1, hnorm₁, hlag₀', hlag₁']
    ring
  · rw [spreading_correlator_stream2, hnorm₂, hlag₀, hlag₁]
    ring

private lemma sum_pm_one_mod_two (M : ℕ) (f : ℕ → ℤ) (hf : ∀ n, f n = 1 ∨ f n = -1) :
    (∑ n ∈ Finset.range M, f n) % 2 = (M : ℤ) % 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Int.add_emod, ih]
    rcases hf M with h1 | hm1
    · rw [h1]
      omega
    · rw [hm1]
      omega

/-- For any binary `±1` sequences `c₁, c₂ : ℕ → ℤ` and length `N ≥ 1`, the zero-lag sum of length
`N` and the truncated unit-shift sum of length `N - 1` cannot vanish simultaneously, because `N`
and `N - 1` have opposite parities. -/
theorem rademacher_lag0_lag1_parity (N : ℕ) (hN : 1 ≤ N) (c₁ c₂ : ℕ → ℤ)
    (hc₁ : ∀ n, c₁ n = 1 ∨ c₁ n = -1) (hc₂ : ∀ n, c₂ n = 1 ∨ c₂ n = -1) :
    ¬ (∑ n ∈ Finset.range N, c₁ n * c₂ n = 0 ∧
      ∑ n ∈ Finset.range (N - 1), c₁ (n + 1) * c₂ n = 0) := by
  rintro ⟨h0, h1⟩
  have hprod : ∀ a b : ℕ, c₁ a * c₂ b = 1 ∨ c₁ a * c₂ b = -1 := by
    intro a b
    rcases hc₁ a with ha | ha <;> rcases hc₂ b with hb | hb <;> rw [ha, hb] <;> simp
  have hm0 := sum_pm_one_mod_two N (fun n ↦ c₁ n * c₂ n) (fun n ↦ hprod n n)
  have hm1 := sum_pm_one_mod_two (N - 1) (fun n ↦ c₁ (n + 1) * c₂ n) (fun n ↦ hprod (n + 1) n)
  rw [h0] at hm0
  rw [h1] at hm1
  omega

/-- Explicit constant-envelope complex spreading pair of length four satisfying simultaneous
zero-lag and unit-shift orthogonality, witnessing non-vacuity of
`spreading_correlator_exact_of_lag0_lag1`. -/
theorem complex_spreading_lag0_lag1_witness :
    ∃ c₁ c₂ : ℕ → ℂ,
      (∀ n < 4, ‖c₁ n‖ = 1 ∧ ‖c₂ n‖ = 1) ∧
      (∑ n ∈ Finset.range 4, c₁ n * star (c₁ n) = 4) ∧
      (∑ n ∈ Finset.range 4, c₂ n * star (c₂ n) = 4) ∧
      (∑ n ∈ Finset.range 4, c₁ n * star (c₂ n) = 0) ∧
      (∑ n ∈ Finset.range (4 - 1), c₁ (n + 1) * star (c₂ n) = 0) ∧
      ∀ (d₁ d₂ : ℂ) (w : ℤ → ℂ),
        (∑ n ∈ Finset.range 4,
          psbmSample
            (interleavedSpreadingSeq 4 (fun n ↦ d₁ * c₁ n) (fun n ↦ d₂ * c₂ n)) w (2 * n) *
            star (c₁ n) =
          (4 : ℂ) * d₁ + ∑ n ∈ Finset.range 4, w (2 * n) * star (c₁ n)) ∧
        (∑ n ∈ Finset.range 4,
          psbmSample
            (interleavedSpreadingSeq 4 (fun n ↦ d₁ * c₁ n) (fun n ↦ d₂ * c₂ n)) w (2 * n + 1) *
            star (c₂ n) =
          (4 : ℂ) * d₂ + ∑ n ∈ Finset.range 4, w (2 * n + 1) * star (c₂ n)) := by
  let c₁ : ℕ → ℂ := fun n ↦
    if n = 0 then 1
    else if n = 1 then 1
    else if n = 2 then (1 + Complex.I * Real.sqrt 3) / 2
    else if n = 3 then Complex.I
    else 0
  let c₂ : ℕ → ℂ := fun n ↦
    if n = 0 then 1
    else if n = 1 then -1
    else if n = 2 then (Real.sqrt 3 - Complex.I) / 2
    else if n = 3 then -1
    else 0
  have hsq3 : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm_c₁₂ : ‖(1 + Complex.I * (Real.sqrt 3 : ℝ)) / 2‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hre : ((1 + Complex.I * (Real.sqrt 3 : ℝ)) / 2).re = 1 / 2 := by
      simp [Complex.div_ofNat_re, Complex.add_re, Complex.mul_re]
    have him : ((1 + Complex.I * (Real.sqrt 3 : ℝ)) / 2).im = Real.sqrt 3 / 2 := by
      simp [Complex.div_ofNat_im, Complex.add_im, Complex.mul_im]
    rw [hre, him]
    have hval : (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
      ring_nf
      rw [hsq3]
      norm_num
    rw [hval, Real.sqrt_one]
  have hnorm_c₂₂ : ‖((Real.sqrt 3 : ℝ) - Complex.I) / 2‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hre : (((Real.sqrt 3 : ℝ) - Complex.I) / 2).re = Real.sqrt 3 / 2 := by
      simp [Complex.div_ofNat_re, Complex.sub_re]
    have him : (((Real.sqrt 3 : ℝ) - Complex.I) / 2).im = -(1 / 2) := by
      simp [Complex.div_ofNat_im, Complex.sub_im]
      ring
    rw [hre, him]
    have hval : (Real.sqrt 3 / 2) ^ 2 + (-(1 / 2 : ℝ)) ^ 2 = 1 := by
      ring_nf
      rw [hsq3]
      norm_num
    rw [hval, Real.sqrt_one]
  have hunit : ∀ n < 4, ‖c₁ n‖ = 1 ∧ ‖c₂ n‖ = 1 := by
    intro n hn
    interval_cases n
    · simp [c₁, c₂]
    · simp [c₁, c₂]
    · simp only [c₁, c₂, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      exact ⟨hnorm_c₁₂, hnorm_c₂₂⟩
    · simp [c₁, c₂]
  have hnorm₁ : ∑ n ∈ Finset.range 4, c₁ n * star (c₁ n) = 4 := by
    apply Complex.ext <;>
      simp [Finset.sum_range_succ, c₁, map_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im] <;>
      nlinarith [hsq3]
  have hnorm₂ : ∑ n ∈ Finset.range 4, c₂ n * star (c₂ n) = 4 := by
    apply Complex.ext <;>
      simp [Finset.sum_range_succ, c₂, map_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im] <;>
      nlinarith [hsq3]
  have hlag₀ : ∑ n ∈ Finset.range 4, c₁ n * star (c₂ n) = 0 := by
    apply Complex.ext <;>
      simp [Finset.sum_range_succ, c₁, c₂, map_ofNat, Complex.div_ofNat_re,
        Complex.div_ofNat_im] <;>
      nlinarith [hsq3]
  have hlag₁ : ∑ n ∈ Finset.range (4 - 1), c₁ (n + 1) * star (c₂ n) = 0 := by
    apply Complex.ext <;>
      simp [Finset.sum_range_succ, c₁, c₂, map_ofNat, Complex.div_ofNat_re,
        Complex.div_ofNat_im]
    nlinarith [hsq3]
  refine ⟨c₁, c₂, hunit, hnorm₁, hnorm₂, hlag₀, hlag₁, fun d₁ d₂ w ↦ ?_⟩
  simpa using spreading_correlator_exact_of_lag0_lag1 4 d₁ d₂ c₁ c₂ w
    (by simpa using hnorm₁) (by simpa using hnorm₂) hlag₀ hlag₁

end Papers.arxiv_2301_01492

