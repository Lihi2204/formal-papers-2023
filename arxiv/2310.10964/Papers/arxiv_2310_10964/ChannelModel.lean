module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahui Feng, Zheng Shi, Yaru Fu, Hong Wang,
   Guanghua Yang, Shaodan Ma, "Spectral-Efficiency and Energy-Efficiency of Variable-Length
   XP-HARQ", arXiv:2310.10964 (v1), https://arxiv.org/abs/2310.10964. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Density
public import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Channel Model, Joint-Typicality Rate Region, and Outage Formulation for VL-XP-HARQ

This module formalizes the Rayleigh block-fading transmission model, per-round received SNR
distribution, per-round and accumulated mutual information, multi-round outage event and exact
outage probability, joint-typicality achievable rate region and packing-lemma error bound, and
high-SNR outage volume functional for variable-length cross-packet hybrid automatic repeat request
(VL-XP-HARQ) from `arXiv:2310.10964v1`.

HARQ transmission rounds $1, \dots, K$ are indexed `0`-based in Lean by `k : ℕ`, so round $k + 1$
delivers `b k` new information bits encoded into `N k` symbols at transmit power `P k`. The
cumulative outage probability `pOut b N P σ_sq k` satisfies `pOut b N P σ_sq 0 = 1` on the empty
product space `Fin 0 → ℝ`.

## Main Declarations

* `receivedSignal`, `receivedCodeword`, `channelGain`, `roundSNR`, `roundSNR_of_channel`,
  `expMeasure_map_roundSNR`, `exponentialPDFReal_roundSNR`: Rayleigh block-fading signal model
  and per-round exponential SNR distribution.
* `roundMutualInfo`, `accumMutualInfo`, `accumBits`: per-round and accumulated mutual information
  and information bit counts.
* `outageEvent`, `pOut`, `pOut_zero`, `pOut_nonneg`, `pOut_le_one`, `pOut_succ_le`,
  `pOut_antitone`, `pOut_eq_setIntegral_exp`, `pOut_one_eq`, `pOut_two_eq`: exact $k$-round outage
  event and outage probability under i.i.d. unit-rate exponential channel gains.
* `IsTwoRoundAchievableRate`, `twoRoundPackingErrorBound`, `twoRoundPackingErrorBound_le_four_mul`,
  `exists_blocklength_scale_twoRoundPackingErrorBound_lt`, `twoRoundOutage_iff`,
  `twoRoundOutage_printed_or_counterexample`, `multiRoundOutage_iff_prefixSums`: two-round
  achievable rate region, packing-bound exponent scaling, and multi-round decoding failure
  equivalence (see `HarqAchievability.lean` for the Gaussian codebook and typical-set proof of
  Lemma 1).
* `snrOutageSet`, `outageVol`, `outageVol_eq_setIntegral`, `outageVol_one`,
  `outageVol_pos_of_b_zero_pos`, `asympOutageProb`, `asympOutageProb_one`: high-SNR outage domain,
  volume functional $f_k$, and asymptotic outage probability $\tilde{p}_{\mathrm{out}, k}$.

## Source Correspondence

* Section II (`\label{sec:sys}`): Eqs. `\eqref{eqn:yk}`, `\eqref{snr}`.
* Section III intro: Eq. `\eqref{eqn:out_for}`.
* Appendix A (`\label{app_out_for}`): Lemma 1 (`\label{the:num_bits}`), Eqs.
  `\eqref{eqn:inf_theory}`, `\eqref{ineqn:dep}`, `\eqref{eqn:ach_rate}`.
* Appendix D (`\label{outage_convex_proof}`): Eqs. `\eqref{eqn:p_out_tilde}`,
  `\eqref{out_convex1}`, `\eqref{out_convex4}`.

## Formalization Notes

* In Appendix A, Eq. `\eqref{eqn:ach_rate}` (line 1), the negated second-round success condition
  is printed with $\vee$ instead of the conjunction $\wedge$ required by Lemma 1
  (`\eqref{eqn:inf_theory}`). With $\vee$, the equality between lines 1 and 2 fails whenever
  $I_1 < b_1$, $I_2 \ge b_2$, and $I_1 + I_2 < b_1 + b_2$
  (`twoRoundOutage_printed_or_counterexample`); with $\wedge$, the equivalence holds identically
  (`twoRoundOutage_iff`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_10964

/-! ### Section II: Transmission Model, Received SNR, and Mutual Information -/

@[local fun_prop]
private theorem measurable_logb (b : ℝ) : Measurable (Real.logb b) := by
  unfold Real.logb; fun_prop

/-- Complex baseband received signal in a single symbol interval of an HARQ round. -/
def receivedSignal (P_k : ℝ) (h_k x_k z_k : ℂ) : ℂ := (Real.sqrt P_k : ℂ) * h_k * x_k + z_k

theorem receivedSignal_def (P_k : ℝ) (h_k x_k z_k : ℂ) :
    receivedSignal P_k h_k x_k z_k = (Real.sqrt P_k : ℂ) * h_k * x_k + z_k := by rfl

/-- Vector received codeword across `N_k` symbol intervals in a block-fading HARQ round. -/
def receivedCodeword {N_k : ℕ} (P_k : ℝ) (h_k : ℂ) (x_k z_k : Fin N_k → ℂ) : Fin N_k → ℂ :=
  fun i ↦ receivedSignal P_k h_k (x_k i) (z_k i)

@[simp, grind =]
theorem receivedCodeword_apply {N_k : ℕ} (P_k : ℝ) (h_k : ℂ) (x_k z_k : Fin N_k → ℂ)
    (i : Fin N_k) :
    receivedCodeword P_k h_k x_k z_k i = (Real.sqrt P_k : ℂ) * h_k * x_k i + z_k i := by rfl

/-- Channel power gain `‖h_k‖ ^ 2` of a complex fading coefficient `h_k`. -/
def channelGain (h_k : ℂ) : ℝ := ‖h_k‖ ^ 2

theorem channelGain_def (h_k : ℂ) : channelGain h_k = ‖h_k‖ ^ 2 := by rfl

/-- Channel power gain is non-negative. -/
theorem channelGain_nonneg (h_k : ℂ) : 0 ≤ channelGain h_k := sq_nonneg ‖h_k‖

/-- Received signal-to-noise ratio `gain * P_k / σ_sq` in an HARQ round. -/
def roundSNR (P_k σ_sq gain : ℝ) : ℝ := gain * P_k / σ_sq

theorem roundSNR_def (P_k σ_sq gain : ℝ) : roundSNR P_k σ_sq gain = gain * P_k / σ_sq := by rfl

@[fun_prop]
theorem measurable_roundSNR (P_k σ_sq : ℝ) : Measurable (roundSNR P_k σ_sq) := by
  unfold roundSNR; fun_prop

/-- Multiplicative-factor form `(P_k / σ_sq) * gain` of `roundSNR`. -/
theorem roundSNR_eq_const_mul (P_k σ_sq gain : ℝ) :
    roundSNR P_k σ_sq gain = (P_k / σ_sq) * gain := by rw [roundSNR]; ring

@[simp]
theorem roundSNR_zero (P_k σ_sq : ℝ) : roundSNR P_k σ_sq 0 = 0 := by simp [roundSNR]

@[simp]
theorem roundSNR_zero_left (σ_sq gain : ℝ) : roundSNR 0 σ_sq gain = 0 := by simp [roundSNR]

/-- Non-negativity of `roundSNR` for non-negative transmit power, noise variance, and gain. -/
theorem roundSNR_nonneg {P_k σ_sq gain : ℝ} (hP : 0 ≤ P_k) (hσ : 0 ≤ σ_sq) (hg : 0 ≤ gain) :
    0 ≤ roundSNR P_k σ_sq gain := div_nonneg (mul_nonneg hg hP) hσ

/-- Strict positivity of `roundSNR` for positive transmit power, noise variance, and gain. -/
theorem roundSNR_pos {P_k σ_sq gain : ℝ} (hP : 0 < P_k) (hσ : 0 < σ_sq) (hg : 0 < gain) :
    0 < roundSNR P_k σ_sq gain := div_pos (mul_pos hg hP) hσ

/-- For `0 < P_k` and `0 < σ_sq`, `0 ≤ roundSNR P_k σ_sq gain` iff `0 ≤ gain`. -/
theorem roundSNR_nonneg_iff {P_k σ_sq gain : ℝ} (hP : 0 < P_k) (hσ : 0 < σ_sq) :
    0 ≤ roundSNR P_k σ_sq gain ↔ 0 ≤ gain := by
  rw [roundSNR_eq_const_mul, mul_nonneg_iff_of_pos_left (div_pos hP hσ)]

/-- Received signal-to-noise ratio expressed in terms of the complex channel coefficient `h_k`. -/
def roundSNR_of_channel (P_k σ_sq : ℝ) (h_k : ℂ) : ℝ := roundSNR P_k σ_sq (channelGain h_k)

theorem roundSNR_of_channel_def (P_k σ_sq : ℝ) (h_k : ℂ) :
    roundSNR_of_channel P_k σ_sq h_k = ‖h_k‖ ^ 2 * P_k / σ_sq := by rfl

/-- Under normalized Rayleigh fading (`expMeasure 1`), the received SNR `roundSNR P_k σ_sq`
follows `expMeasure (σ_sq / P_k)`. -/
theorem expMeasure_map_roundSNR {P_k σ_sq : ℝ} (hP : 0 < P_k) (hσ : 0 < σ_sq) :
    (expMeasure 1).map (roundSNR P_k σ_sq) = expMeasure (σ_sq / P_k) := by
  have hfun : roundSNR P_k σ_sq = ((P_k / σ_sq) * ·) := by
    ext g; exact roundSNR_eq_const_mul P_k σ_sq g
  rw [hfun, TauCeti.Probability.expMeasure_map_const_mul (div_pos hP hσ), one_div_div]

/-- The real PDF of the received SNR on `[0, ∞)` is `(σ_sq / P_k) * exp (-(σ_sq / P_k * x))`. -/
theorem exponentialPDFReal_roundSNR (P_k σ_sq : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    exponentialPDFReal (σ_sq / P_k) x = (σ_sq / P_k) * Real.exp (-(σ_sq / P_k * x)) := by
  rw [exponentialPDFReal, gammaPDFReal]
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one,
    ite_eq_left hx]

/-- Mutual information `N_k * logb 2 (1 + γ_k)` (in bits) accumulated in an HARQ round. -/
def roundMutualInfo (N_k γ_k : ℝ) : ℝ := N_k * Real.logb 2 (1 + γ_k)

theorem roundMutualInfo_def (N_k γ_k : ℝ) :
    roundMutualInfo N_k γ_k = N_k * Real.logb 2 (1 + γ_k) := by rfl

@[fun_prop]
theorem measurable_roundMutualInfo (N_k : ℝ) : Measurable (roundMutualInfo N_k) := by
  unfold roundMutualInfo; fun_prop

@[simp]
theorem roundMutualInfo_zero_left (γ_k : ℝ) : roundMutualInfo 0 γ_k = 0 := by
  simp [roundMutualInfo]

@[simp]
theorem roundMutualInfo_zero_right (N_k : ℝ) : roundMutualInfo N_k 0 = 0 := by
  simp [roundMutualInfo]

/-- Non-negativity of `roundMutualInfo` for `0 ≤ N_k` and `0 ≤ γ_k`. -/
theorem roundMutualInfo_nonneg {N_k γ_k : ℝ} (hN : 0 ≤ N_k) (hγ : 0 ≤ γ_k) :
    0 ≤ roundMutualInfo N_k γ_k :=
  mul_nonneg hN (Real.logb_nonneg (by norm_num) (by linarith))

/-- Strict positivity of `roundMutualInfo` for `0 < N_k` and `0 < γ_k`. -/
theorem roundMutualInfo_pos {N_k γ_k : ℝ} (hN : 0 < N_k) (hγ : 0 < γ_k) :
    0 < roundMutualInfo N_k γ_k :=
  mul_pos hN (Real.logb_pos (by norm_num) (by linarith))

/-- Accumulated information bits `∑ l ∈ Finset.range k, b l` across the first `k` HARQ rounds. -/
def accumBits (b : ℕ → ℝ) (k : ℕ) : ℝ := ∑ l ∈ Finset.range k, b l

theorem accumBits_def (b : ℕ → ℝ) (k : ℕ) : accumBits b k = ∑ l ∈ Finset.range k, b l := by rfl

@[simp]
theorem accumBits_zero (b : ℕ → ℝ) : accumBits b 0 = 0 := by simp [accumBits]

@[simp]
theorem accumBits_one (b : ℕ → ℝ) : accumBits b 1 = b 0 := by simp [accumBits]

/-- Stepwise recurrence `accumBits b (k + 1) = accumBits b k + b k`. -/
theorem accumBits_succ (b : ℕ → ℝ) (k : ℕ) : accumBits b (k + 1) = accumBits b k + b k :=
  Finset.sum_range_succ b k

/-- Non-negativity of `accumBits` when per-round bit counts are non-negative. -/
theorem accumBits_nonneg {b : ℕ → ℝ} {k : ℕ} (hb : ∀ l < k, 0 ≤ b l) : 0 ≤ accumBits b k :=
  Finset.sum_nonneg fun l hl ↦ hb l (Finset.mem_range.mp hl)

/-- Monotonicity of `accumBits` across `m ≤ k` under non-negative bit counts. -/
theorem accumBits_le_accumBits {b : ℕ → ℝ} {m k : ℕ} (hmk : m ≤ k)
    (hb : ∀ l < k, 0 ≤ b l) : accumBits b m ≤ accumBits b k :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmk) fun l hl _ ↦
    hb l (Finset.mem_range.mp hl)

/-- Global monotonicity of `accumBits` when all per-round bit counts are non-negative. -/
theorem accumBits_mono {b : ℕ → ℝ} (hb : ∀ l, 0 ≤ b l) : Monotone (accumBits b) :=
  fun _ _ hmk ↦ accumBits_le_accumBits hmk fun l _ ↦ hb l

/-- Accumulated mutual information across the first `k` HARQ rounds. -/
def accumMutualInfo (N γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ l ∈ Finset.range k, roundMutualInfo (N l) (γ l)

theorem accumMutualInfo_def (N γ : ℕ → ℝ) (k : ℕ) :
    accumMutualInfo N γ k = ∑ l ∈ Finset.range k, roundMutualInfo (N l) (γ l) := by rfl

@[simp]
theorem accumMutualInfo_zero (N γ : ℕ → ℝ) : accumMutualInfo N γ 0 = 0 := by simp [accumMutualInfo]

@[simp]
theorem accumMutualInfo_one (N γ : ℕ → ℝ) :
    accumMutualInfo N γ 1 = roundMutualInfo (N 0) (γ 0) := by simp [accumMutualInfo]

/-- Stepwise recurrence for `accumMutualInfo`. -/
theorem accumMutualInfo_succ (N γ : ℕ → ℝ) (k : ℕ) :
    accumMutualInfo N γ (k + 1) = accumMutualInfo N γ k + roundMutualInfo (N k) (γ k) :=
  Finset.sum_range_succ (fun l ↦ roundMutualInfo (N l) (γ l)) k

/-- Non-negativity of `accumMutualInfo` for non-negative blocklengths and SNRs. -/
theorem accumMutualInfo_nonneg {N γ : ℕ → ℝ} {k : ℕ}
    (hN : ∀ l < k, 0 ≤ N l) (hγ : ∀ l < k, 0 ≤ γ l) : 0 ≤ accumMutualInfo N γ k :=
  Finset.sum_nonneg fun l hl ↦
    roundMutualInfo_nonneg (hN l (Finset.mem_range.mp hl)) (hγ l (Finset.mem_range.mp hl))

/-- Monotonicity of `accumMutualInfo` for non-negative blocklengths and SNRs. -/
theorem accumMutualInfo_mono {N γ : ℕ → ℝ} (hN : ∀ l, 0 ≤ N l) (hγ : ∀ l, 0 ≤ γ l) :
    Monotone (accumMutualInfo N γ) :=
  fun _ _ hmk ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmk) fun l _ _ ↦
    roundMutualInfo_nonneg (hN l) (hγ l)

/-! ### Section III: Outage Event and Exact Multi-Round Outage Probability -/

/-- The `k`-round outage event in channel-gain space `Fin k → ℝ`. -/
def outageEvent (b N P : ℕ → ℝ) (σ_sq : ℝ) (k : ℕ) : Set (Fin k → ℝ) :=
  {g | (∀ l : Fin k, 0 ≤ g l) ∧
    ∀ m : Fin k,
      (∑ l : Fin k,
        if (l : ℕ) ≤ (m : ℕ) then
          roundMutualInfo (N l) (roundSNR (P l) σ_sq (g l))
        else 0) < accumBits b ((m : ℕ) + 1)}

@[simp, grind =]
theorem mem_outageEvent_iff (b N P : ℕ → ℝ) (σ_sq : ℝ) (k : ℕ) (g : Fin k → ℝ) :
    g ∈ outageEvent b N P σ_sq k ↔
      (∀ l : Fin k, 0 ≤ g l) ∧
        ∀ m : Fin k,
          (∑ l : Fin k,
            if (l : ℕ) ≤ (m : ℕ) then
              roundMutualInfo (N l) (roundSNR (P l) σ_sq (g l))
            else 0) < accumBits b ((m : ℕ) + 1) := Iff.rfl

/-- Characterization of `outageEvent` indexed by `1 ≤ m ≤ k` with strict index bound
`(l : ℕ) < m`. -/
theorem mem_outageEvent_iff_Icc (b N P : ℕ → ℝ) (σ_sq : ℝ) (k : ℕ) (g : Fin k → ℝ) :
    g ∈ outageEvent b N P σ_sq k ↔
      (∀ l : Fin k, 0 ≤ g l) ∧
        ∀ m ≤ k, 1 ≤ m →
          (∑ l : Fin k,
            if (l : ℕ) < m then
              roundMutualInfo (N l) (roundSNR (P l) σ_sq (g l))
            else 0) < accumBits b m := by
  rw [mem_outageEvent_iff]
  refine and_congr_right' ⟨fun h m hmk hm1 ↦ ?_, fun h m ↦ ?_⟩
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_add_of_le' hm1
    simpa only [Nat.lt_succ_iff] using h ⟨m', Nat.lt_of_succ_le hmk⟩
  · simpa only [Nat.lt_succ_iff] using
      h ((m : ℕ) + 1) (Nat.succ_le_of_lt m.isLt) (Nat.le_add_left 1 _)

@[simp]
theorem outageEvent_zero (b N P : ℕ → ℝ) (σ_sq : ℝ) :
    outageEvent b N P σ_sq 0 = Set.univ := by ext g; simp [outageEvent]

/-- Measurability of the `k`-round outage event `outageEvent b N P σ_sq k`. -/
theorem measurableSet_outageEvent (b N P : ℕ → ℝ) (σ_sq : ℝ) (k : ℕ) :
    MeasurableSet (outageEvent b N P σ_sq k) := by
  have h_eq : outageEvent b N P σ_sq k =
      (⋂ l : Fin k, {g : Fin k → ℝ | 0 ≤ g l}) ∩
      (⋂ m : Fin k, {g : Fin k → ℝ |
        (∑ l : Fin k,
          if (l : ℕ) ≤ (m : ℕ) then
            roundMutualInfo (N l) (roundSNR (P l) σ_sq (g l))
          else 0) < accumBits b ((m : ℕ) + 1)}) := by ext g; simp [outageEvent]
  rw [h_eq]
  refine MeasurableSet.inter (MeasurableSet.iInter fun l ↦ ?_) (MeasurableSet.iInter fun m ↦ ?_)
  · exact measurableSet_le measurable_const (measurable_pi_apply l)
  · refine measurableSet_lt
      (Finset.measurable_sum (Finset.univ : Finset (Fin k)) fun l _ ↦ ?_) measurable_const
    by_cases hlm : (l : ℕ) ≤ (m : ℕ)
    · simp only [ite_eq_left hlm]; fun_prop
    · simp only [ite_eq_right hlm]; exact measurable_const

/-- Exact outage probability after `k` HARQ rounds under i.i.d. unit-rate exponential channel
gains `expMeasure 1`. -/
def pOut (b N P : ℕ → ℝ) (σ_sq : ℝ) (k : ℕ) : ℝ :=
  (Measure.pi (fun _ : Fin k ↦ expMeasure 1)).real (outageEvent b N P σ_sq k)

theorem pOut_def (b N P : ℕ → ℝ) (σ_sq : ℝ) (k : ℕ) :
    pOut b N P σ_sq k =
      (Measure.pi (fun _ : Fin k ↦ expMeasure 1)).real (outageEvent b N P σ_sq k) := by rfl

@[simp]
theorem pOut_zero (b N P : ℕ → ℝ) (σ_sq : ℝ) : pOut b N P σ_sq 0 = 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  simp [pOut]

/-- Outage probabilities are non-negative. -/
theorem pOut_nonneg (b N P : ℕ → ℝ) (σ_sq : ℝ) (k : ℕ) : 0 ≤ pOut b N P σ_sq k :=
  measureReal_nonneg

/-- Outage probabilities are at most `1`. -/
theorem pOut_le_one (b N P : ℕ → ℝ) (σ_sq : ℝ) (k : ℕ) : pOut b N P σ_sq k ≤ 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact measureReal_le_one

private theorem measurePreserving_init_expMeasure (k : ℕ) :
    MeasurePreserving (fun (g : Fin (k + 1) → ℝ) (j : Fin k) ↦ g (Fin.castSucc j))
      (Measure.pi (fun _ : Fin (k + 1) ↦ expMeasure 1))
      (Measure.pi (fun _ : Fin k ↦ expMeasure 1)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ expMeasure 1) (Fin.last k)
  have h2 := MeasureTheory.measurePreserving_snd
    (μ := expMeasure 1) (ν := Measure.pi (fun _ : Fin k ↦ expMeasure 1))
  convert h2.comp h1 using 1
  ext g j; simp [MeasurableEquiv.piFinSuccAbove, Fin.init]

/-- The outage probability is non-increasing with the number of HARQ rounds. -/
theorem pOut_succ_le (b N P : ℕ → ℝ) (σ_sq : ℝ) (k : ℕ) :
    pOut b N P σ_sq (k + 1) ≤ pOut b N P σ_sq k := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let proj : (Fin (k + 1) → ℝ) → (Fin k → ℝ) := fun g j ↦ g (Fin.castSucc j)
  have hmp : MeasurePreserving proj
      (Measure.pi (fun _ : Fin (k + 1) ↦ expMeasure 1))
      (Measure.pi (fun _ : Fin k ↦ expMeasure 1)) := measurePreserving_init_expMeasure k
  have hsub : outageEvent b N P σ_sq (k + 1) ⊆ proj ⁻¹' outageEvent b N P σ_sq k := by
    intro g hg
    rw [mem_outageEvent_iff] at hg
    rw [mem_preimage, mem_outageEvent_iff]
    refine ⟨fun l ↦ hg.1 (Fin.castSucc l), fun m ↦ ?_⟩
    have hm := hg.2 (Fin.castSucc m)
    rw [Fin.sum_univ_castSucc] at hm
    have hlast : ¬((Fin.last k : ℕ) ≤ (m : ℕ)) := not_le.mpr m.isLt
    simp only [Fin.val_castSucc, ite_eq_right hlast, add_zero] at hm
    exact hm
  calc
    pOut b N P σ_sq (k + 1)
      ≤ (Measure.pi (fun _ : Fin (k + 1) ↦ expMeasure 1)).real
          (proj ⁻¹' outageEvent b N P σ_sq k) := measureReal_mono hsub
    _ = pOut b N P σ_sq k := by
        rw [pOut, ← hmp.map_eq,
          map_measureReal_apply hmp.measurable (measurableSet_outageEvent b N P σ_sq k)]

/-- The multi-round outage probability sequence `k ↦ pOut b N P σ_sq k` is antitone. -/
theorem pOut_antitone (b N P : ℕ → ℝ) (σ_sq : ℝ) : Antitone (pOut b N P σ_sq) :=
  antitone_nat_of_succ_le (pOut_succ_le b N P σ_sq)

/-- The product of `k` unit-rate exponential measures is Lebesgue measure on `Fin k → ℝ` weighted
by the product of the marginal densities `∏ l : Fin k, exponentialPDFReal 1 (g l)`. -/
theorem pi_expMeasure_one_eq_withDensity (k : ℕ) :
    Measure.pi (fun _ : Fin k ↦ expMeasure 1) =
      (volume : Measure (Fin k → ℝ)).withDensity
        (fun g ↦ ENNReal.ofReal (∏ l : Fin k, exponentialPDFReal 1 (g l))) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hint1 : Integrable (exponentialPDFReal 1) volume :=
    TauCeti.Probability.integrable_of_eq_withDensity (ν := expMeasure 1) rfl
      (measurable_exponentialPDFReal 1).aemeasurable
      (ae_of_all _ (exponentialPDFReal_nonneg zero_lt_one))
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  let f : Fin k → ℝ → ℝ := fun l x ↦ (s l).indicator (exponentialPDFReal 1) x
  have hf_nonneg : ∀ l (x : ℝ), 0 ≤ f l x := fun l x ↦
    Set.indicator_nonneg (fun y _ ↦ exponentialPDFReal_nonneg zero_lt_one y) x
  have hf_int : ∀ l, Integrable (f l) volume := fun l ↦ hint1.indicator (hs l)
  have hprod_int : Integrable (fun g : Fin k → ℝ ↦ ∏ l : Fin k, f l (g l)) volume :=
    Integrable.fin_nat_prod hf_int
  have hprod_nonneg : 0 ≤ᵐ[volume] (fun g : Fin k → ℝ ↦ ∏ l : Fin k, f l (g l)) :=
    ae_of_all _ fun g ↦ Finset.prod_nonneg fun l _ ↦ hf_nonneg l (g l)
  have hind_eq : ∀ g : Fin k → ℝ,
      (Set.pi Set.univ s).indicator
        (fun g ↦ ENNReal.ofReal (∏ l : Fin k, exponentialPDFReal 1 (g l))) g =
      ENNReal.ofReal (∏ l : Fin k, f l (g l)) := by
    intro g
    by_cases hg : g ∈ Set.pi Set.univ s
    · rw [Set.indicator_of_mem hg]; congr 1
      exact Finset.prod_congr rfl fun l _ ↦
        (Set.indicator_of_mem (hg l (Set.mem_univ l)) _).symm
    · rw [Set.indicator_of_notMem hg]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hg
      obtain ⟨l, hl⟩ := hg
      rw [Finset.prod_eq_zero (Finset.mem_univ l) (Set.indicator_of_notMem hl _),
        ENNReal.ofReal_zero]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hind_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nonneg,
    integral_fin_nat_prod_volume_eq_prod]
  have h_each : ∀ l : Fin k, ENNReal.ofReal (∫ x, f l x) = expMeasure 1 (s l) := by
    intro l
    rw [ofReal_integral_eq_lintegral_ofReal (hf_int l) (ae_of_all _ (hf_nonneg l)),
      TauCeti.Probability.expMeasure_eq_withDensity, withDensity_apply _ (hs l),
      ← lintegral_indicator (hs l)]
    congr 1; ext x
    by_cases hx : x ∈ s l <;> simp [f, hx, exponentialPDF]
  rw [ENNReal.ofReal_prod_of_nonneg (fun l _ ↦ integral_nonneg (hf_nonneg l))]
  exact Finset.prod_congr rfl fun l _ ↦ h_each l

/-- Explicit Lebesgue integral representation of the `k`-round outage probability. -/
theorem pOut_eq_setIntegral_exp (b N P : ℕ → ℝ) (σ_sq : ℝ) (k : ℕ) :
    pOut b N P σ_sq k =
      ∫ g in outageEvent b N P σ_sq k, ∏ l : Fin k, Real.exp (-g l) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hint1 : Integrable (exponentialPDFReal 1) volume :=
    TauCeti.Probability.integrable_of_eq_withDensity (ν := expMeasure 1) rfl
      (measurable_exponentialPDFReal 1).aemeasurable
      (ae_of_all _ (exponentialPDFReal_nonneg zero_lt_one))
  have hprod_int :
      Integrable (fun g : Fin k → ℝ ↦ ∏ l : Fin k, exponentialPDFReal 1 (g l)) volume :=
    Integrable.fin_nat_prod fun _ ↦ hint1
  rw [pOut, pi_expMeasure_one_eq_withDensity k, measureReal_def,
    withDensity_apply _ (measurableSet_outageEvent b N P σ_sq k),
    ← ofReal_integral_eq_lintegral_ofReal hprod_int.integrableOn
      (ae_of_all _ fun g ↦ Finset.prod_nonneg fun l _ ↦
        exponentialPDFReal_nonneg zero_lt_one (g l)),
    ENNReal.toReal_ofReal (integral_nonneg fun g ↦
      Finset.prod_nonneg fun l _ ↦ exponentialPDFReal_nonneg zero_lt_one (g l))]
  refine setIntegral_congr_fun (measurableSet_outageEvent b N P σ_sq k) fun g hg ↦ ?_
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have hgl : 0 ≤ g l := hg.1 l
  rw [exponentialPDFReal, gammaPDFReal]; simp [hgl]

/-- Single-round (`k = 1`) outage probability expressed via `expMeasure 1` on `ℝ`. -/
theorem pOut_one_eq (b N P : ℕ → ℝ) (σ_sq : ℝ) :
    pOut b N P σ_sq 1 =
      (expMeasure 1).real
        {x : ℝ | 0 ≤ x ∧ roundMutualInfo (N 0) (roundSNR (P 0) σ_sq x) < b 0} := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hmp := measurePreserving_funUnique (expMeasure 1) (Fin 1)
  let S : Set ℝ := {x : ℝ | 0 ≤ x ∧ roundMutualInfo (N 0) (roundSNR (P 0) σ_sq x) < b 0}
  have hset : outageEvent b N P σ_sq 1 = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' S := by
    ext g; simp [outageEvent, S, Fin.forall_fin_one]
  have hmeas : MeasurableSet S := by
    dsimp only [S]
    refine (measurableSet_le (measurable_const : Measurable fun _ : ℝ ↦ (0 : ℝ))
      measurable_id).inter
      (measurableSet_lt ?_ (measurable_const : Measurable fun _ : ℝ ↦ b 0))
    fun_prop
  rw [pOut, hset]
  exact congrArg ENNReal.toReal (hmp.measure_preimage hmeas.nullMeasurableSet)

/-- Two-round (`k = 2`) outage probability expressed via `(expMeasure 1).prod (expMeasure 1)`. -/
theorem pOut_two_eq (b N P : ℕ → ℝ) (σ_sq : ℝ) :
    pOut b N P σ_sq 2 =
      ((expMeasure 1).prod (expMeasure 1)).real
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
          roundMutualInfo (N 0) (roundSNR (P 0) σ_sq p.1) < b 0 ∧
          roundMutualInfo (N 0) (roundSNR (P 0) σ_sq p.1) +
            roundMutualInfo (N 1) (roundSNR (P 1) σ_sq p.2) < b 0 + b 1} := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hmp := measurePreserving_finTwoArrow (expMeasure 1)
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
      roundMutualInfo (N 0) (roundSNR (P 0) σ_sq p.1) < b 0 ∧
      roundMutualInfo (N 0) (roundSNR (P 0) σ_sq p.1) +
        roundMutualInfo (N 1) (roundSNR (P 1) σ_sq p.2) < b 0 + b 1}
  have hb2 : accumBits b 2 = b 0 + b 1 := by rw [accumBits_succ, accumBits_one]
  have hset : outageEvent b N P σ_sq 2 = MeasurableEquiv.finTwoArrow ⁻¹' S := by
    ext g; simp [outageEvent, S, Fin.forall_fin_two, Fin.sum_univ_two, hb2, and_assoc]
  have hmeas : MeasurableSet S := by
    dsimp only [S]
    refine (measurableSet_le (measurable_const : Measurable fun _ : ℝ × ℝ ↦ (0 : ℝ))
      measurable_fst).inter
      ((measurableSet_le (measurable_const : Measurable fun _ : ℝ × ℝ ↦ (0 : ℝ))
        measurable_snd).inter
        (MeasurableSet.inter
          (measurableSet_lt ?_ (measurable_const : Measurable fun _ : ℝ × ℝ ↦ b 0))
          (measurableSet_lt ?_ (measurable_const : Measurable fun _ : ℝ × ℝ ↦ b 0 + b 1)))) <;>
      fun_prop
  rw [pOut, hset]
  exact congrArg ENNReal.toReal (hmp.measure_preimage hmeas.nullMeasurableSet)

/-! ### Appendix A: Joint-Typicality Achievable Rate Region and Outage Equivalence -/

/-- Two-round joint-typicality achievable rate region for VL-XP-HARQ (Lemma 1). -/
def IsTwoRoundAchievableRate (b₁ b₂ I₁ I₂ : ℝ) : Prop :=
  b₁ + b₂ ≤ I₁ + I₂ ∧ b₂ ≤ I₂ ∧ b₁ ≤ I₁ + I₂

@[simp, grind =]
theorem isTwoRoundAchievableRate_iff (b₁ b₂ I₁ I₂ : ℝ) :
    IsTwoRoundAchievableRate b₁ b₂ I₁ I₂ ↔ b₁ + b₂ ≤ I₁ + I₂ ∧ b₂ ≤ I₂ ∧ b₁ ≤ I₁ + I₂ :=
  Iff.rfl

/-- When `0 ≤ b₂`, the third condition `b₁ ≤ I₁ + I₂` in `IsTwoRoundAchievableRate` is redundant. -/
theorem isTwoRoundAchievableRate_iff_of_nonneg {b₁ b₂ I₁ I₂ : ℝ} (hb₂ : 0 ≤ b₂) :
    IsTwoRoundAchievableRate b₁ b₂ I₁ I₂ ↔ b₁ + b₂ ≤ I₁ + I₂ ∧ b₂ ≤ I₂ := by
  rw [isTwoRoundAchievableRate_iff]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, by linarith⟩⟩

/-- Upper bound on the two-round joint-typicality decoding error probability `P_e`. -/
def twoRoundPackingErrorBound (b₁ b₂ I₁ I₂ N₁ N₂ ε : ℝ) : ℝ :=
  ε + (2 : ℝ) ^ (3 * (N₁ + N₂) * ε) * (2 : ℝ) ^ (b₁ + b₂ - (I₁ + I₂)) +
    (2 : ℝ) ^ (3 * (N₁ + N₂) * ε) * (2 : ℝ) ^ (b₁ - (I₁ + I₂)) +
    (2 : ℝ) ^ (3 * N₂ * ε) * (2 : ℝ) ^ (b₂ - I₂)

theorem twoRoundPackingErrorBound_def (b₁ b₂ I₁ I₂ N₁ N₂ ε : ℝ) :
    twoRoundPackingErrorBound b₁ b₂ I₁ I₂ N₁ N₂ ε =
      ε + (2 : ℝ) ^ (3 * (N₁ + N₂) * ε) * (2 : ℝ) ^ (b₁ + b₂ - (I₁ + I₂)) +
        (2 : ℝ) ^ (3 * (N₁ + N₂) * ε) * (2 : ℝ) ^ (b₁ - (I₁ + I₂)) +
        (2 : ℝ) ^ (3 * N₂ * ε) * (2 : ℝ) ^ (b₂ - I₂) := by rfl

/-- When each packing-lemma exponent is at most `logb 2 ε` (`0 < ε`), the bound is `≤ 4 * ε`. -/
theorem twoRoundPackingErrorBound_le_four_mul
    {b₁ b₂ I₁ I₂ N₁ N₂ ε : ℝ} (hε : 0 < ε)
    (hc₁ : 3 * (N₁ + N₂) * ε + (b₁ + b₂ - (I₁ + I₂)) ≤ Real.logb 2 ε)
    (hc₂ : 3 * (N₁ + N₂) * ε + (b₁ - (I₁ + I₂)) ≤ Real.logb 2 ε)
    (hc₃ : 3 * N₂ * ε + (b₂ - I₂) ≤ Real.logb 2 ε) :
    twoRoundPackingErrorBound b₁ b₂ I₁ I₂ N₁ N₂ ε ≤ 4 * ε := by
  have h2 : (1 : ℝ) ≤ 2 := by norm_num
  have hpow : (2 : ℝ) ^ Real.logb 2 ε = ε := Real.rpow_logb (by norm_num) (by norm_num) hε
  have h_exp {a b : ℝ} (hab : a + b ≤ Real.logb 2 ε) : (2 : ℝ) ^ a * (2 : ℝ) ^ b ≤ ε := by
    rw [← Real.rpow_add (by norm_num), ← hpow]
    exact Real.rpow_le_rpow_of_exponent_le h2 hab
  have ht₁ := h_exp hc₁
  have ht₂ := h_exp hc₂
  have ht₃ := h_exp hc₃
  rw [twoRoundPackingErrorBound]; linarith

/-- Asymptotic vanishing of the two-round joint-typicality error bound (Lemma 1): under strict
interior rate conditions `b₁ + b₂ < I₁ + I₂`, `b₂ < I₂`, and `b₁ < I₁ + I₂` with `0 ≤ N₁`,
`0 ≤ N₂`, for every error tolerance `δ > 0` there exist `ε > 0` and a blocklength scale `L₀ > 0`
such that for all `L ≥ L₀`, scaling `(b₁, b₂, I₁, I₂, N₁, N₂)` by `L` makes
`twoRoundPackingErrorBound ≤ 4 * ε < δ`. -/
theorem exists_blocklength_scale_twoRoundPackingErrorBound_lt
    {b₁ b₂ I₁ I₂ N₁ N₂ δ : ℝ}
    (h₁₂ : b₁ + b₂ < I₁ + I₂) (h₂ : b₂ < I₂) (h₁ : b₁ < I₁ + I₂)
    (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) (hδ : 0 < δ) :
    ∃ ε > 0, 4 * ε < δ ∧ ∃ L₀ > 0, ∀ L ≥ L₀,
      twoRoundPackingErrorBound (L * b₁) (L * b₂) (L * I₁) (L * I₂) (L * N₁) (L * N₂) ε ≤
        4 * ε := by
  let Δ := min (I₁ + I₂ - (b₁ + b₂)) (min (I₁ + I₂ - b₁) (I₂ - b₂))
  have hΔ : 0 < Δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  let M := 3 * (N₁ + N₂) + 1
  have hM : 0 < M := by dsimp [M]; linarith
  let ε := min (δ / 8) (Δ / (2 * M))
  have hε : 0 < ε := lt_min (by linarith) (div_pos hΔ (by linarith))
  have h4ε : 4 * ε < δ := by
    have : ε ≤ δ / 8 := min_le_left _ _
    linarith
  have hMε : M * ε ≤ Δ / 2 := by
    have hle : ε ≤ Δ / (2 * M) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle hM.le
    have hsimp : M * (Δ / (2 * M)) = Δ / 2 := by field_simp [hM.ne']
    linarith
  have hc₁_neg : 3 * (N₁ + N₂) * ε + (b₁ + b₂ - (I₁ + I₂)) ≤ -(Δ / 2) := by
    have h1 : Δ ≤ I₁ + I₂ - (b₁ + b₂) := min_le_left _ _
    have h2 : 3 * (N₁ + N₂) * ε ≤ M * ε := by dsimp [M]; nlinarith
    linarith
  have hc₂_neg : 3 * (N₁ + N₂) * ε + (b₁ - (I₁ + I₂)) ≤ -(Δ / 2) := by
    have h1 : Δ ≤ I₁ + I₂ - b₁ := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 3 * (N₁ + N₂) * ε ≤ M * ε := by dsimp [M]; nlinarith
    linarith
  have hc₃_neg : 3 * N₂ * ε + (b₂ - I₂) ≤ -(Δ / 2) := by
    have h1 : Δ ≤ I₂ - b₂ := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 3 * N₂ * ε ≤ M * ε := by dsimp [M]; nlinarith
    linarith
  let L₀ := max 1 ((2 / Δ) * max 0 (-Real.logb 2 ε))
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨ε, hε, h4ε, L₀, hL₀_pos, fun L hL ↦ ?_⟩
  have hL_nonneg : 0 ≤ L := hL₀_pos.le.trans hL
  have hL_bound : -(Δ / 2) * L ≤ Real.logb 2 ε := by
    have hge : (2 / Δ) * max 0 (-Real.logb 2 ε) ≤ L := (le_max_right _ _).trans hL
    have hmul := mul_le_mul_of_nonneg_left hge (half_pos hΔ).le
    have hcancel : (Δ / 2) * ((2 / Δ) * max 0 (-Real.logb 2 ε)) = max 0 (-Real.logb 2 ε) := by
      field_simp [hΔ.ne']
    have hmax : -Real.logb 2 ε ≤ max 0 (-Real.logb 2 ε) := le_max_right _ _
    linarith
  refine twoRoundPackingErrorBound_le_four_mul hε ?_ ?_ ?_
  · calc
      3 * (L * N₁ + L * N₂) * ε + (L * b₁ + L * b₂ - (L * I₁ + L * I₂))
        = (3 * (N₁ + N₂) * ε + (b₁ + b₂ - (I₁ + I₂))) * L := by ring
      _ ≤ -(Δ / 2) * L := mul_le_mul_of_nonneg_right hc₁_neg hL_nonneg
      _ ≤ Real.logb 2 ε := hL_bound
  · calc
      3 * (L * N₁ + L * N₂) * ε + (L * b₁ - (L * I₁ + L * I₂))
        = (3 * (N₁ + N₂) * ε + (b₁ - (I₁ + I₂))) * L := by ring
      _ ≤ -(Δ / 2) * L := mul_le_mul_of_nonneg_right hc₂_neg hL_nonneg
      _ ≤ Real.logb 2 ε := hL_bound
  · calc
      3 * (L * N₂) * ε + (L * b₂ - L * I₂)
        = (3 * N₂ * ε + (b₂ - I₂)) * L := by ring
      _ ≤ -(Δ / 2) * L := mul_le_mul_of_nonneg_right hc₃_neg hL_nonneg
      _ ≤ Real.logb 2 ε := hL_bound

private lemma roundMutualInfo_sub_scale_lt {N_k P_k σ_sq t η : ℝ} (h_k : ℂ)
    (hN : 0 < N_k) (hP : 0 < P_k) (hσ : 0 < σ_sq) (ht : 0 < t) (hη : 0 < η)
    (h1t : (1 - t) * roundSNR P_k σ_sq (‖h_k‖ ^ 2) < (2 : ℝ) ^ η - 1) :
    roundMutualInfo N_k (roundSNR P_k σ_sq (‖h_k‖ ^ 2)) -
      roundMutualInfo N_k (roundSNR (t * P_k) σ_sq (‖h_k‖ ^ 2)) < N_k * η := by
  let γ := roundSNR P_k σ_sq (‖h_k‖ ^ 2)
  have hγ : 0 ≤ γ := roundSNR_nonneg hP.le hσ.le (sq_nonneg _)
  have htγ : roundSNR (t * P_k) σ_sq (‖h_k‖ ^ 2) = t * γ := by
    dsimp [γ]; rw [roundSNR_def, roundSNR_def]; ring
  have hc : 0 < (2 : ℝ) ^ η - 1 := by
    rw [Real.rpow_def_of_pos zero_lt_two, sub_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (mul_pos (Real.log_pos one_lt_two) hη)
  have hlt_arg : 1 + γ < (2 : ℝ) ^ η * (1 + t * γ) := by
    have hmul : (2 : ℝ) ^ η - 1 ≤ ((2 : ℝ) ^ η - 1) * (1 + t * γ) :=
      le_mul_of_one_le_right hc.le (by linarith [mul_nonneg ht.le hγ])
    linarith
  have hlog : Real.logb 2 (1 + γ) < η + Real.logb 2 (1 + t * γ) := by
    have h1 := (Real.logb_lt_logb_iff one_lt_two (by positivity : 0 < 1 + γ)
      (by positivity)).mpr hlt_arg
    rwa [Real.logb_mul (Real.rpow_pos_of_pos zero_lt_two η).ne' (by positivity),
      Real.logb_rpow zero_lt_two (by norm_num)] at h1
  rw [htγ, roundMutualInfo_def, roundMutualInfo_def]; nlinarith

/-- Continuity slack in transmit power for the strict interior two-round rate region: if
`(b₁, b₂)` lies strictly inside the two-round mutual-information region at `(P₁, P₂)` with
`0 < N₁, N₂, P₁, P₂, σ_sq`, there exists a power scale `t ∈ (0, 1)` such that `(b₁, b₂)` remains
strictly inside the region at `(t * P₁, t * P₂)`. -/
theorem exists_power_scale_lt_one_twoRoundRate
    {b₁ b₂ N₁ N₂ P₁ P₂ σ_sq : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hσ : 0 < σ_sq) (h₁ h₂ : ℂ)
    (h₁₂ : b₁ + b₂ < roundMutualInfo N₁ (roundSNR P₁ σ_sq (‖h₁‖ ^ 2)) +
      roundMutualInfo N₂ (roundSNR P₂ σ_sq (‖h₂‖ ^ 2)))
    (h₂_lt : b₂ < roundMutualInfo N₂ (roundSNR P₂ σ_sq (‖h₂‖ ^ 2)))
    (h₁_lt : b₁ < roundMutualInfo N₁ (roundSNR P₁ σ_sq (‖h₁‖ ^ 2)) +
      roundMutualInfo N₂ (roundSNR P₂ σ_sq (‖h₂‖ ^ 2))) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      b₁ + b₂ < roundMutualInfo N₁ (roundSNR (t * P₁) σ_sq (‖h₁‖ ^ 2)) +
        roundMutualInfo N₂ (roundSNR (t * P₂) σ_sq (‖h₂‖ ^ 2)) ∧
      b₂ < roundMutualInfo N₂ (roundSNR (t * P₂) σ_sq (‖h₂‖ ^ 2)) ∧
      b₁ < roundMutualInfo N₁ (roundSNR (t * P₁) σ_sq (‖h₁‖ ^ 2)) +
        roundMutualInfo N₂ (roundSNR (t * P₂) σ_sq (‖h₂‖ ^ 2)) := by
  let I₁₀ := roundMutualInfo N₁ (roundSNR P₁ σ_sq (‖h₁‖ ^ 2))
  let I₂₀ := roundMutualInfo N₂ (roundSNR P₂ σ_sq (‖h₂‖ ^ 2))
  let Δ := min (I₁₀ + I₂₀ - (b₁ + b₂)) (min (I₁₀ + I₂₀ - b₁) (I₂₀ - b₂))
  have hΔ : 0 < Δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  let η := Δ / (4 * (N₁ + N₂))
  have hη : 0 < η := div_pos hΔ (by positivity)
  have hc_η : 0 < (2 : ℝ) ^ η - 1 := by
    rw [Real.rpow_def_of_pos zero_lt_two, sub_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (mul_pos (Real.log_pos one_lt_two) hη)
  let γ₁ := roundSNR P₁ σ_sq (‖h₁‖ ^ 2); let γ₂ := roundSNR P₂ σ_sq (‖h₂‖ ^ 2)
  have hγ₁ : 0 ≤ γ₁ := roundSNR_nonneg hP₁.le hσ.le (sq_nonneg _)
  have hγ₂ : 0 ≤ γ₂ := roundSNR_nonneg hP₂.le hσ.le (sq_nonneg _)
  let s := min (1 / 2) (((2 : ℝ) ^ η - 1) / (2 * (γ₁ + γ₂ + 1)))
  have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hc_η (by positivity))
  have hs_le : s ≤ 1 / 2 := min_le_left _ _
  let t : ℝ := 1 - s
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have ht_lt : t < 1 := by dsimp [t]; linarith
  have hs_γ : ∀ γ : ℝ, 0 ≤ γ → γ ≤ γ₁ + γ₂ → (1 - t) * γ < (2 : ℝ) ^ η - 1 := fun γ h0 hle ↦ by
    have hden : 0 < 2 * (γ₁ + γ₂ + 1) := by positivity
    have hs_r : 1 - t ≤ ((2 : ℝ) ^ η - 1) / (2 * (γ₁ + γ₂ + 1)) := by
      dsimp [t, s]; linarith [min_le_right (1 / 2) (((2 : ℝ) ^ η - 1) / (2 * (γ₁ + γ₂ + 1)))]
    have h1 : (1 - t) * γ ≤ (((2 : ℝ) ^ η - 1) / (2 * (γ₁ + γ₂ + 1))) * (γ₁ + γ₂) :=
      mul_le_mul hs_r hle h0 (div_nonneg hc_η.le hden.le)
    have h2 : (((2 : ℝ) ^ η - 1) / (2 * (γ₁ + γ₂ + 1))) * (γ₁ + γ₂) < (2 : ℝ) ^ η - 1 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith
    exact h1.trans_lt h2
  have hcan : (N₁ + N₂) * η = Δ / 4 := by dsimp [η]; field_simp [(add_pos hN₁ hN₂).ne']
  have hI₁_diff : I₁₀ - roundMutualInfo N₁ (roundSNR (t * P₁) σ_sq (‖h₁‖ ^ 2)) < Δ / 4 :=
    (roundMutualInfo_sub_scale_lt h₁ hN₁ hP₁ hσ ht_pos hη (hs_γ γ₁ hγ₁ (by linarith))).trans_le
      (by nlinarith)
  have hI₂_diff : I₂₀ - roundMutualInfo N₂ (roundSNR (t * P₂) σ_sq (‖h₂‖ ^ 2)) < Δ / 4 :=
    (roundMutualInfo_sub_scale_lt h₂ hN₂ hP₂ hσ ht_pos hη (hs_γ γ₂ hγ₂ (by linarith))).trans_le
      (by nlinarith)
  have h1 : Δ ≤ I₁₀ + I₂₀ - (b₁ + b₂) := min_le_left _ _
  have h2 : Δ ≤ I₂₀ - b₂ := (min_le_right _ _).trans (min_le_right _ _)
  have h3 : Δ ≤ I₁₀ + I₂₀ - b₁ := (min_le_right _ _).trans (min_le_left _ _)
  exact ⟨t, ht_pos, ht_lt, by linarith, by linarith, by linarith⟩

/-- Two-round achievable rate characterization as the limit of strict rate margins `δ → 0⁺`. -/
theorem isTwoRoundAchievableRate_iff_forall_pos_margin (b₁ b₂ I₁ I₂ : ℝ) :
    (∀ δ > 0, b₁ + b₂ - δ ≤ I₁ + I₂ ∧ b₂ - δ ≤ I₂ ∧ b₁ - δ ≤ I₁ + I₂) ↔
      IsTwoRoundAchievableRate b₁ b₂ I₁ I₂ := by
  rw [isTwoRoundAchievableRate_iff]
  refine ⟨fun h ↦ ⟨le_of_forall_pos_le_add fun δ hδ ↦ by linarith [(h δ hδ).1],
    le_of_forall_pos_le_add fun δ hδ ↦ by linarith [(h δ hδ).2.1],
    le_of_forall_pos_le_add fun δ hδ ↦ by linarith [(h δ hδ).2.2]⟩,
    fun ⟨h1, h2, h3⟩ δ hδ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- Repaired two-round decoding failure equivalence. -/
theorem twoRoundOutage_iff (b₁ b₂ I₁ I₂ : ℝ) :
    (I₁ < b₁ ∧ ¬(b₂ ≤ I₂ ∧ b₁ + b₂ ≤ I₁ + I₂)) ↔ (I₁ < b₁ ∧ I₁ + I₂ < b₁ + b₂) := by
  refine and_congr_right fun h1 ↦ ?_
  rw [not_and_or, not_le, not_le]
  exact ⟨fun h ↦ h.elim (fun h2 ↦ by linarith) id, Or.inr⟩

/-- Two-round decoding failure equivalence phrased via `IsTwoRoundAchievableRate` for `0 ≤ b₂`. -/
theorem twoRoundOutage_iff_not_achievableRate {b₁ b₂ I₁ I₂ : ℝ} (hb₂ : 0 ≤ b₂) :
    (I₁ < b₁ ∧ ¬IsTwoRoundAchievableRate b₁ b₂ I₁ I₂) ↔ (I₁ < b₁ ∧ I₁ + I₂ < b₁ + b₂) := by
  rw [isTwoRoundAchievableRate_iff_of_nonneg hb₂, ← twoRoundOutage_iff]; tauto

/-- Counterexample to the printed `\vee` in line 1 of the two-round outage equation on positive
bit counts `b₁ = 4, b₂ = 1` and mutual informations `I₁ = 1, I₂ = 2` (`N₁ = N₂ = 1`,
`γ₁ = 1, γ₂ = 3`). -/
theorem twoRoundOutage_printed_or_counterexample :
    ∃ b₁ b₂ I₁ I₂ : ℝ,
      0 < b₁ ∧ 0 < b₂ ∧ 0 < I₁ ∧ 0 < I₂ ∧
      I₁ = roundMutualInfo 1 1 ∧ I₂ = roundMutualInfo 1 3 ∧
      ¬((I₁ < b₁ ∧ ¬(b₂ ≤ I₂ ∨ b₁ + b₂ ≤ I₁ + I₂)) ↔ (I₁ < b₁ ∧ I₁ + I₂ < b₁ + b₂)) := by
  refine ⟨4, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  · have h1 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [roundMutualInfo, h1, Real.logb, div_self (Real.log_pos (by norm_num)).ne', mul_one]
  · have h3 : (1 : ℝ) + 3 = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [roundMutualInfo, h3, Real.logb_rpow (by norm_num) (by norm_num), one_mul]

/-- Multi-round joint-typicality decoding success condition at round `k` (0-indexed). -/
def roundSuccess (b I : ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ j ≤ k, ∑ l ∈ Finset.Ico j (k + 1), b l ≤ ∑ l ∈ Finset.Ico j (k + 1), I l

@[simp]
theorem roundSuccess_zero (b I : ℕ → ℝ) : roundSuccess b I 0 ↔ b 0 ≤ I 0 := by simp [roundSuccess]

/-- Explicit two-inequality characterization of second-round decoding success (`k = 1`). -/
theorem roundSuccess_one (b I : ℕ → ℝ) :
    roundSuccess b I 1 ↔ b 0 + b 1 ≤ I 0 + I 1 ∧ b 1 ≤ I 1 := by
  constructor
  · intro h
    have h0 := h 0 (Nat.zero_le 1); have h1 := h 1 le_rfl
    simp only [Nat.Ico_zero_eq_range, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.Ico_succ_singleton, Finset.sum_singleton] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ j hj; interval_cases j
    · simpa only [Nat.Ico_zero_eq_range, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    · simpa only [Nat.Ico_succ_singleton, Finset.sum_singleton]

/-- General-`K` outage characterization: decoding fails in every round `k < K` iff every prefix
sum of mutual informations is strictly less than `accumBits b (k + 1)`. -/
theorem multiRoundOutage_iff_prefixSums (b I : ℕ → ℝ) (K : ℕ) :
    (∀ k < K, ¬roundSuccess b I k) ↔
      (∀ k < K, ∑ l ∈ Finset.range (k + 1), I l < accumBits b (k + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    constructor
    · intro hfail k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkK | hk_eq
      · exact ih.mp (fun m hm ↦ hfail m (Nat.lt_succ_of_lt hm)) k hkK
      · subst hk_eq
        have hK := hfail k (Nat.lt_succ_self k)
        rw [roundSuccess] at hK; push Not at hK
        obtain ⟨j, hj, hlt⟩ := hK
        rcases eq_zero_or_pos j with rfl | hj_pos
        · simpa only [Nat.Ico_zero_eq_range, accumBits] using hlt
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
          have hpref := ih.mp (fun r hr ↦ hfail r (Nat.lt_succ_of_lt hr)) m (Nat.lt_of_succ_le hj)
          rw [accumBits] at hpref ⊢
          have hsplit_I := Finset.sum_range_add_sum_Ico I (Nat.le_succ_of_le hj)
          have hsplit_b := Finset.sum_range_add_sum_Ico b (Nat.le_succ_of_le hj)
          linarith
    · intro hpref k hk hsucc
      have h0 := hsucc 0 (Nat.zero_le k)
      simp only [Nat.Ico_zero_eq_range] at h0
      have hlt := hpref k hk; rw [accumBits] at hlt; linarith

/-! ### High-SNR Outage Volume Functional $f_K$ and Asymptotic Outage Probability -/

/-- Normalized SNR outage domain in `Fin k → ℝ` defining the multi-round volume functional
$f_k(b_1, \dots, b_k)$. -/
def snrOutageSet (b N : ℕ → ℝ) (k : ℕ) : Set (Fin k → ℝ) :=
  {x | (∀ l : Fin k, 0 < x l) ∧
    ∀ m : Fin k,
      (∑ l : Fin k, if (l : ℕ) ≤ (m : ℕ) then N l * Real.logb 2 (1 + x l) else 0) <
        accumBits b ((m : ℕ) + 1)}

@[simp, grind =]
theorem mem_snrOutageSet_iff (b N : ℕ → ℝ) (k : ℕ) (x : Fin k → ℝ) :
    x ∈ snrOutageSet b N k ↔
      (∀ l : Fin k, 0 < x l) ∧
        ∀ m : Fin k,
          (∑ l : Fin k, if (l : ℕ) ≤ (m : ℕ) then N l * Real.logb 2 (1 + x l) else 0) <
            accumBits b ((m : ℕ) + 1) := Iff.rfl

@[simp]
theorem snrOutageSet_zero (b N : ℕ → ℝ) : snrOutageSet b N 0 = Set.univ := by
  ext x; simp [snrOutageSet]

/-- Measurability of `snrOutageSet b N k`. -/
theorem measurableSet_snrOutageSet (b N : ℕ → ℝ) (k : ℕ) :
    MeasurableSet (snrOutageSet b N k) := by
  have h_eq : snrOutageSet b N k =
      (⋂ l : Fin k, {x : Fin k → ℝ | 0 < x l}) ∩
      (⋂ m : Fin k, {x : Fin k → ℝ |
        (∑ l : Fin k,
          if (l : ℕ) ≤ (m : ℕ) then
            N l * Real.logb 2 (1 + x l)
          else 0) < accumBits b ((m : ℕ) + 1)}) := by ext x; simp [snrOutageSet]
  rw [h_eq]
  refine MeasurableSet.inter (MeasurableSet.iInter fun l ↦ ?_) (MeasurableSet.iInter fun m ↦ ?_)
  · exact measurableSet_lt measurable_const (measurable_pi_apply l)
  · refine measurableSet_lt
      (Finset.measurable_sum (Finset.univ : Finset (Fin k)) fun l _ ↦ ?_) measurable_const
    by_cases hlm : (l : ℕ) ≤ (m : ℕ)
    · simp only [ite_eq_left hlm]; fun_prop
    · simp only [ite_eq_right hlm]; exact measurable_const

/-- Monotonicity of `snrOutageSet` with respect to per-round bit counts. -/
theorem snrOutageSet_mono_b {b₁ b₂ : ℕ → ℝ} (N : ℕ → ℝ) {k : ℕ}
    (hb : ∀ l < k, b₁ l ≤ b₂ l) : snrOutageSet b₁ N k ⊆ snrOutageSet b₂ N k :=
  fun _ hx ↦ ⟨hx.1, fun m ↦ (hx.2 m).trans_le (Finset.sum_le_sum fun l hl ↦
    hb l ((Finset.mem_range.mp hl).trans_le (Nat.succ_le_of_lt m.isLt)))⟩

/-- Every point of `snrOutageSet b N k` lies inside the bounded open coordinate box
`∏ l : Fin k, (0, 2 ^ (accumBits b k / N l) - 1)` when `0 < N l` and `0 ≤ b l`. -/
theorem snrOutageSet_subset_pi_Ioo {b N : ℕ → ℝ} {k : ℕ}
    (hN : ∀ l < k, 0 < N l) (hb : ∀ l < k, 0 ≤ b l) :
    snrOutageSet b N k ⊆
      Set.pi Set.univ (fun l : Fin k ↦ Set.Ioo 0 ((2 : ℝ) ^ (accumBits b k / N l) - 1)) := by
  intro x hx l _
  refine ⟨hx.1 l, ?_⟩
  have hNl : 0 < N l := hN l l.isLt
  have hterm_le :
      N l * Real.logb 2 (1 + x l) ≤
        ∑ i : Fin k, if (i : ℕ) ≤ (l : ℕ) then N i * Real.logb 2 (1 + x i) else 0 := by
    have hsingle := Finset.single_le_sum
      (f := fun i : Fin k ↦ if (i : ℕ) ≤ (l : ℕ) then N i * Real.logb 2 (1 + x i) else 0)
      (fun i _ ↦ by
        split_ifs
        · exact mul_nonneg (hN i i.isLt).le (Real.logb_nonneg (by norm_num) (by linarith [hx.1 i]))
        · exact le_rfl)
      (Finset.mem_univ l)
    simpa using hsingle
  have hsum_lt :
      (∑ i : Fin k, if (i : ℕ) ≤ (l : ℕ) then N i * Real.logb 2 (1 + x i) else 0) <
        accumBits b k :=
    (hx.2 l).trans_le (accumBits_le_accumBits (Nat.succ_le_of_lt l.isLt) hb)
  have hlog_lt : Real.logb 2 (1 + x l) < accumBits b k / N l :=
    (lt_div_iff₀' hNl).mpr (hterm_le.trans_lt hsum_lt)
  have h1x : 1 + x l < (2 : ℝ) ^ (accumBits b k / N l) := by
    have h_eq : 1 + x l = (2 : ℝ) ^ Real.logb 2 (1 + x l) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by linarith [hx.1 l])).symm
    rw [h_eq]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlog_lt
  linarith

/-- The SNR outage set `snrOutageSet b N k` has finite Lebesgue measure whenever `0 < N l` and
`0 ≤ b l`. -/
theorem snrOutageSet_volume_lt_top {b N : ℕ → ℝ} {k : ℕ}
    (hN : ∀ l < k, 0 < N l) (hb : ∀ l < k, 0 ≤ b l) :
    volume (snrOutageSet b N k) < ⊤ := by
  refine (measure_mono (snrOutageSet_subset_pi_Ioo hN hb)).trans_lt ?_
  rw [volume_pi_pi]; exact ENNReal.prod_lt_top fun l _ ↦ by simp [Real.volume_Ioo]

/-- High-SNR multi-round outage volume functional $f_k(b_1, \dots, b_k)$. -/
def outageVol (b N : ℕ → ℝ) (k : ℕ) : ℝ := (volume (snrOutageSet b N k)).toReal

theorem outageVol_def (b N : ℕ → ℝ) (k : ℕ) :
    outageVol b N k = (volume (snrOutageSet b N k)).toReal := by rfl

@[simp]
theorem outageVol_zero (b N : ℕ → ℝ) : outageVol b N 0 = 1 := by
  rw [outageVol, snrOutageSet_zero, volume_pi, Measure.pi_empty_univ, ENNReal.toReal_one]

/-- Non-negativity of `outageVol`. -/
theorem outageVol_nonneg (b N : ℕ → ℝ) (k : ℕ) : 0 ≤ outageVol b N k := ENNReal.toReal_nonneg

/-- Lebesgue set-integral representation of the outage volume functional. -/
theorem outageVol_eq_setIntegral (b N : ℕ → ℝ) (k : ℕ) :
    outageVol b N k = ∫ _ in snrOutageSet b N k, (1 : ℝ) := by
  rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one, outageVol]

/-- Monotonicity of `outageVol` with respect to per-round bit counts. -/
theorem outageVol_mono_b {b₁ b₂ N : ℕ → ℝ} {k : ℕ}
    (hb : ∀ l < k, b₁ l ≤ b₂ l) (hN : ∀ l < k, 0 < N l) (hb₂ : ∀ l < k, 0 ≤ b₂ l) :
    outageVol b₁ N k ≤ outageVol b₂ N k :=
  ENNReal.toReal_mono (snrOutageSet_volume_lt_top hN hb₂).ne
    (measure_mono (snrOutageSet_mono_b N hb))

/-- Closed-form evaluation of the single-round (`k = 1`) outage volume functional. -/
theorem outageVol_one {b N : ℕ → ℝ} (hN0 : 0 < N 0) (hb0 : 0 ≤ b 0) :
    outageVol b N 1 = (2 : ℝ) ^ (b 0 / N 0) - 1 := by
  have hmp := volume_preserving_funUnique (Fin 1) ℝ
  have hset : snrOutageSet b N 1 =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioo 0 ((2 : ℝ) ^ (b 0 / N 0) - 1) := by
    ext x
    simp only [snrOutageSet, Fin.forall_fin_one, Finset.univ_unique, Fin.default_eq_zero,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, le_refl, ite_true, Finset.sum_singleton, zero_add,
      accumBits_one, Set.mem_ofPred_eq, Set.mem_preimage, MeasurableEquiv.funUnique_apply,
      Set.mem_Ioo]
    refine and_congr_right fun hx ↦ ?_
    rw [← lt_div_iff₀' hN0, lt_sub_iff_add_lt']
    constructor
    · intro h
      have h_eq : 1 + x 0 = (2 : ℝ) ^ Real.logb 2 (1 + x 0) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
      rw [h_eq]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h
    · intro h
      rw [← Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (x := b 0 / N 0)]
      exact Real.logb_lt_logb (by norm_num) (by linarith) h
  have hvol : volume ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹'
      Set.Ioo 0 ((2 : ℝ) ^ (b 0 / N 0) - 1)) =
      volume (Set.Ioo 0 ((2 : ℝ) ^ (b 0 / N 0) - 1)) :=
    hmp.measure_preimage measurableSet_Ioo.nullMeasurableSet
  rw [outageVol, hset, hvol, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal]
  linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (div_nonneg hb0 hN0.le)]

/-- Strict positivity of `outageVol b N K` whenever `1 ≤ K`, `0 < N l`, `0 ≤ b l`, and `0 < b 0`
(including VL-IR-HARQ where `b 1 = ⋯ = b (K - 1) = 0`). -/
theorem outageVol_pos_of_b_zero_pos {b N : ℕ → ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, 0 ≤ b l) (hb0 : 0 < b 0) :
    0 < outageVol b N K := by
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast hK
  let B : Fin K → Set ℝ := fun l ↦ Set.Ioo 0 ((2 : ℝ) ^ (b 0 / ((K : ℝ) * N l)) - 1)
  have hB_pos : ∀ l : Fin K, 0 < (2 : ℝ) ^ (b 0 / ((K : ℝ) * N l)) - 1 := fun l ↦
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) (div_pos hb0 (mul_pos hK_pos (hN l l.isLt))))
  have hsub : Set.pi Set.univ B ⊆ snrOutageSet b N K := by
    intro x hx
    refine ⟨fun l ↦ (hx l (Set.mem_univ l)).1, fun m ↦ ?_⟩
    have hpt : ∀ i : Fin K, N i * Real.logb 2 (1 + x i) < b 0 / (K : ℝ) := fun i ↦ by
      obtain ⟨hxi_pos, hxi_lt⟩ := hx i (Set.mem_univ i)
      have h1x : 1 + x i < (2 : ℝ) ^ (b 0 / ((K : ℝ) * N i)) := by linarith
      have hlog : Real.logb 2 (1 + x i) < b 0 / ((K : ℝ) * N i) := by
        rw [← Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
          (x := b 0 / ((K : ℝ) * N i))]
        exact Real.logb_lt_logb (by norm_num) (by linarith) h1x
      have hmul := mul_lt_mul_of_pos_left hlog (hN i i.isLt)
      rwa [show N i * (b 0 / ((K : ℝ) * N i)) = b 0 / (K : ℝ) by
        field_simp [(hN i i.isLt).ne', hK_pos.ne']] at hmul
    have hsum_lt :
        (∑ i : Fin K, if (i : ℕ) ≤ (m : ℕ) then N i * Real.logb 2 (1 + x i) else 0) <
          ∑ _i : Fin K, b 0 / (K : ℝ) := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨m, Finset.mem_univ m, by simp [hpt m]⟩
      split_ifs
      · exact (hpt i).le
      · exact (div_pos hb0 hK_pos).le
    have hsum_eq : (∑ _i : Fin K, b 0 / (K : ℝ)) = b 0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hK_pos.ne']
    have hb0_le : b 0 ≤ accumBits b ((m : ℕ) + 1) := by
      simpa only [accumBits_one] using
        accumBits_le_accumBits (Nat.succ_pos m) (fun l hl ↦ hb l (hl.trans_le m.isLt))
    linarith
  have hbox_pos : 0 < (volume (Set.pi Set.univ B)).toReal := by
    rw [volume_pi_pi]
    have hprod_eq : (∏ l : Fin K, volume (B l)) =
        ∏ l : Fin K, ENNReal.ofReal ((2 : ℝ) ^ (b 0 / ((K : ℝ) * N l)) - 1) :=
      Finset.prod_congr rfl fun l _ ↦ by dsimp [B]; rw [Real.volume_Ioo, sub_zero]
    rw [hprod_eq, ← ENNReal.ofReal_prod_of_nonneg (fun l _ ↦ (hB_pos l).le),
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun l _ ↦ (hB_pos l).le)]
    exact Finset.prod_pos fun l _ ↦ hB_pos l
  exact hbox_pos.trans_le
    (ENNReal.toReal_mono (snrOutageSet_volume_lt_top hN hb).ne (measure_mono hsub))

/-- High-SNR asymptotic outage probability $\tilde{p}_{\mathrm{out}, k} =
(\prod_{l=0}^{k-1} \frac{\sigma^2}{P_l}) f_k(b_1, \dots, b_k)$. -/
def asympOutageProb (b N P : ℕ → ℝ) (σ_sq : ℝ) (k : ℕ) : ℝ :=
  (∏ l ∈ Finset.range k, (σ_sq / P l)) * outageVol b N k

theorem asympOutageProb_def (b N P : ℕ → ℝ) (σ_sq : ℝ) (k : ℕ) :
    asympOutageProb b N P σ_sq k =
      (∏ l ∈ Finset.range k, (σ_sq / P l)) * outageVol b N k := by rfl

@[simp]
theorem asympOutageProb_zero (b N P : ℕ → ℝ) (σ_sq : ℝ) :
    asympOutageProb b N P σ_sq 0 = 1 := by simp [asympOutageProb]

/-- Non-negativity of `asympOutageProb` for non-negative `σ_sq / P l`. -/
theorem asympOutageProb_nonneg {b N P : ℕ → ℝ} {σ_sq : ℝ} {k : ℕ}
    (hP : ∀ l < k, 0 ≤ σ_sq / P l) :
    0 ≤ asympOutageProb b N P σ_sq k :=
  mul_nonneg (Finset.prod_nonneg fun l hl ↦ hP l (Finset.mem_range.mp hl))
    (outageVol_nonneg b N k)

/-- Closed-form single-round (`k = 1`) high-SNR asymptotic outage probability. -/
theorem asympOutageProb_one {b N P : ℕ → ℝ} (σ_sq : ℝ) (hN0 : 0 < N 0) (hb0 : 0 ≤ b 0) :
    asympOutageProb b N P σ_sq 1 = (σ_sq / P 0) * ((2 : ℝ) ^ (b 0 / N 0) - 1) := by
  rw [asympOutageProb, Finset.prod_range_one, outageVol_one hN0 hb0]

end Papers.arxiv_2310_10964
