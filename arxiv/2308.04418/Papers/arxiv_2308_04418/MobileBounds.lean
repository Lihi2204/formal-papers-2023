module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Petrov, Josep Miquel Jornet, Arjun
   Singh, "Near-field 6G Networks: Why Mobile Terahertz Communications MUST Operate in the Near
   Field", arXiv:2308.04418 (v1), https://arxiv.org/abs/2308.04418v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04418.SystemModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Far-Field Bandwidth Bounds and Transmit-Power Laws for Mobile Terahertz Links

Formalizes Section 3.2 (`sec:general`, eqs. (13)–(16)), Section 4 link-budget inequalities, and
concrete intended-domain joint non-vacuity witnesses for exclusively far-field mobile THz links.

## Main results

- Fixed-`D₂`: `fixedRx_feasibility_iff`, `fixedRx_infeasible_of_ge_half`,
  `fixedRxMaxBandwidth_le_general`, `fixedRxMaxBandwidth_eq_general_iff`.
- Mobile `(M, L)`: `mobile_ratio_feasibility_iff`, `mobileMaxBandwidth_eq_stationary_div`,
  `mobilityPenalty_ge_one`, `mobilityPenalty_gt_one`, `antennaAsymmetryPenalty_ge_one`,
  `antennaAsymmetryPenalty_gt_one`, `mobileMaxBandwidth_le_stationary`,
  `mobileMaxBandwidth_lt_stationary`.
- Inversion & constant: `mobileMaxBandwidth_le_iff_requiredTxPowerDBm_le`,
  `mobileMaxBandwidth_eq_iff_requiredTxPowerDBm_eq`, `requiredTxPowerDBm_constant_bounds`.
- Section 4 & non-vacuity: `stationaryMaxBandwidth_strictMono_power`,
  `stationaryMaxBandwidth_strictAnti_snr`, `stationaryMaxBandwidth_strictAnti_nf`,
  `optimalAperture_strictAnti_freq`, `optimalAperture_strictMono_dist`,
  `stationary_200m_300GHz_aperture_bounds`, `stationary_50mW_multi_THz`,
  `mobileMaxBandwidth_strictAnti_mobility`, `mobileMaxBandwidth_strictAnti_asymmetry`,
  `requiredTxPowerDBm_strictMono_bandwidth`, `requiredTxPowerDBm_strictMono_asymmetry`,
  `xr_mobile_farField_requires_gt_30_dBm`, `stationary_100GHz_txPower_lt_neg9_dBm`,
  `thzLink_nonvacuity`, `mobileLink_nonvacuity`.

## Source correspondence

- `mobile_near_field_theory_43_arxiv.tex` (`arXiv:2308.04418v1`):
  Section 3.2 (`\ref{sec:general}`, eqs. `\eqref{eq:bw_final_mobile_fixed_D2}`,
  `\eqref{eq:bw_final_mobile_ineq}`, `\eqref{eq:bw_final_mobile}`, `\eqref{eq:p_Tx_final_mobile}`)
  and Section 4 (`\ref{sec:numerical_results}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_04418

open PaperLib

private theorem dBmToWatts_div_fromDecibel (P_Tx_dBm S_L_dB N_F_dB : ℝ) :
    RadioPropagation.fromDecibel (P_Tx_dBm - S_L_dB - N_F_dB - 30) =
      RadioPropagation.dBmToWatts P_Tx_dBm /
        (RadioPropagation.fromDecibel S_L_dB * RadioPropagation.fromDecibel N_F_dB) := by
  rw [show P_Tx_dBm - S_L_dB - N_F_dB - 30 = (P_Tx_dBm - 30) - (S_L_dB + N_F_dB) by ring,
    RadioPropagation.fromDecibel_sub, RadioPropagation.fromDecibel_add,
    RadioPropagation.dBmToWatts_eq_fromDecibel_sub]

private theorem snrCondition_iff_bandwidth_le {c fc P_Tx D₁ D₂ B N_F k T dMax S_L : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hB : 0 < B) (hNF : 0 < N_F)
    (hk : 0 < k) (hT : 0 < T) (hdMax : 0 < dMax) (hS : 0 < S_L) :
    snrCondition c fc P_Tx D₁ D₂ B N_F k T dMax S_L ↔
      B ≤ P_Tx * D₁ ^ 2 * D₂ ^ 2 /
        (RadioPropagation.wavelength c fc ^ 2 * dMax ^ 2 * S_L * N_F * k * T) := by
  have hlam := RadioPropagation.wavelength_pos hc hfc
  rw [snrCondition_def, farFieldSNR_eq_wavelength hc.ne' hfc.ne' hdMax.ne',
    le_div_iff₀ (by positivity), le_div_iff₀ (by positivity),
    show S_L * (RadioPropagation.wavelength c fc ^ 2 * dMax ^ 2 * B * N_F * k * T) =
      B * (RadioPropagation.wavelength c fc ^ 2 * dMax ^ 2 * S_L * N_F * k * T) by ring]

private theorem fixedRx_general_factor {lam dMin dMax k T D₂Max P_Tx_dBm S_L_dB N_F_dB : ℝ}
    (hlam : 0 < lam) (hdMax : 0 < dMax) (hk : 0 < k) (hT : 0 < T) :
    ∃ c > 0,
      fixedRxMaxBandwidth D₂Max lam dMin dMax P_Tx_dBm S_L_dB N_F_dB k T =
        (64 * fixedRxQ D₂Max lam dMin ^ 2) * c ∧
      generalMaxBandwidth (RadioPropagation.dBmToWatts P_Tx_dBm) dMin dMax
        (RadioPropagation.fromDecibel S_L_dB) (RadioPropagation.fromDecibel N_F_dB) k T =
        (lam * dMin) ^ 2 * c := by
  have hP := RadioPropagation.dBmToWatts_pos P_Tx_dBm
  have hS := RadioPropagation.fromDecibel_pos S_L_dB
  have hNF := RadioPropagation.fromDecibel_pos N_F_dB
  refine ⟨RadioPropagation.dBmToWatts P_Tx_dBm /
      (256 * lam ^ 2 * dMax ^ 2 * RadioPropagation.fromDecibel S_L_dB *
        RadioPropagation.fromDecibel N_F_dB * k * T), by positivity, ?_, ?_⟩
  · rw [fixedRxMaxBandwidth_def, dBmToWatts_div_fromDecibel]; field_simp; ring
  · rw [generalMaxBandwidth_def]; field_simp

/-! ### Fixed Receive-Array Regime -/

/-- Under `0 < D₂Max < √(λ dMin) / 2`, there exists `D₁ > 0` satisfying both `farFieldCondition`
and `snrCondition` if and only if `B ≤ fixedRxMaxBandwidth ...`. -/
theorem fixedRx_feasibility_iff {c fc dMin dMax B k T D₂Max P_Tx_dBm S_L_dB N_F_dB : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hdMin : 0 < dMin) (hdMax : 0 < dMax)
    (hB : 0 < B) (hk : 0 < k) (hT : 0 < T) (hD₂_pos : 0 < D₂Max)
    (hD₂_lt : D₂Max < Real.sqrt (RadioPropagation.wavelength c fc * dMin) / 2) :
    (∃ D₁ > 0, farFieldCondition D₁ D₂Max (RadioPropagation.wavelength c fc) dMin ∧
      snrCondition c fc (RadioPropagation.dBmToWatts P_Tx_dBm) D₁ D₂Max B
        (RadioPropagation.fromDecibel N_F_dB) k T dMax
        (RadioPropagation.fromDecibel S_L_dB)) ↔
    B ≤ fixedRxMaxBandwidth D₂Max (RadioPropagation.wavelength c fc) dMin dMax
      P_Tx_dBm S_L_dB N_F_dB k T := by
  set lam := RadioPropagation.wavelength c fc
  have hlam : 0 < lam := RadioPropagation.wavelength_pos hc hfc
  have hS := RadioPropagation.fromDecibel_pos S_L_dB
  have hNF := RadioPropagation.fromDecibel_pos N_F_dB
  have hP := RadioPropagation.dBmToWatts_pos P_Tx_dBm
  set denom := lam ^ 2 * dMax ^ 2 * RadioPropagation.fromDecibel S_L_dB *
    RadioPropagation.fromDecibel N_F_dB * k * T
  have hdenom : 0 < denom := by positivity
  rw [show fixedRxMaxBandwidth D₂Max lam dMin dMax P_Tx_dBm S_L_dB N_F_dB k T =
      RadioPropagation.dBmToWatts P_Tx_dBm * (fixedRxQ D₂Max lam dMin ^ 2 / 4) / denom by
    rw [fixedRxMaxBandwidth_def, dBmToWatts_div_fromDecibel]; dsimp only [denom]; field_simp]
  constructor
  · rintro ⟨D₁, hD₁_pos, hff, hsnr⟩
    rw [farFieldCondition_iff_sum_le (by linarith) hlam hdMin.le] at hff
    rw [snrCondition_iff_bandwidth_le hc hfc hB hNF hk hT hdMax hS] at hsnr
    have h4D₁ : 4 * D₁ ^ 2 ≤ (Real.sqrt (lam * dMin) - 2 * D₂Max) ^ 2 := by
      have hsq := sq_le_sq' (by linarith : -(Real.sqrt (lam * dMin) - 2 * D₂Max) ≤ 2 * D₁)
        (by linarith)
      linarith
    have hprod : D₁ ^ 2 * D₂Max ^ 2 ≤ fixedRxQ D₂Max lam dMin ^ 2 / 4 := by
      rw [fixedRxQ_def]; nlinarith [sq_nonneg D₂Max]
    refine hsnr.trans (div_le_div_of_nonneg_right ?_ hdenom.le)
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod hP.le
  · intro hle
    refine ⟨Real.sqrt (lam * dMin) / 2 - D₂Max, by linarith, ?_, ?_⟩
    · rw [farFieldCondition_iff_sum_le (by linarith) hlam hdMin.le]; linarith
    · rw [snrCondition_iff_bandwidth_le hc hfc hB hNF hk hT hdMax hS]
      have hQ : (Real.sqrt (lam * dMin) / 2 - D₂Max) ^ 2 * D₂Max ^ 2 =
          fixedRxQ D₂Max lam dMin ^ 2 / 4 := by rw [fixedRxQ_def]; ring
      rwa [mul_assoc (RadioPropagation.dBmToWatts P_Tx_dBm), hQ]

/-- If `D₂Max ≥ √(λ dMin) / 2`, no `D₁ > 0` can satisfy `farFieldCondition D₁ D₂Max lam dMin`. -/
theorem fixedRx_infeasible_of_ge_half {lam dMin D₂Max : ℝ}
    (hlam : 0 < lam) (hdMin : 0 ≤ dMin) (hD₂ : Real.sqrt (lam * dMin) / 2 ≤ D₂Max) :
    ∀ D₁ > 0, ¬ farFieldCondition D₁ D₂Max lam dMin := by
  intro D₁ hD₁ hff
  have := Real.sqrt_nonneg (lam * dMin)
  rw [farFieldCondition_iff_sum_le (by linarith) hlam hdMin] at hff; linarith

/-- Within `0 < D₂Max ≤ √(λ dMin) / 2`, `fixedRxMaxBandwidth ≤ generalMaxBandwidth`. -/
theorem fixedRxMaxBandwidth_le_general {lam dMin dMax k T D₂Max P_Tx_dBm S_L_dB N_F_dB : ℝ}
    (hlam : 0 < lam) (hdMin : 0 < dMin) (hdMax : 0 < dMax)
    (hk : 0 < k) (hT : 0 < T) (hD₂_pos : 0 < D₂Max)
    (hD₂_le : D₂Max ≤ Real.sqrt (lam * dMin) / 2) :
    fixedRxMaxBandwidth D₂Max lam dMin dMax P_Tx_dBm S_L_dB N_F_dB k T ≤
      generalMaxBandwidth (RadioPropagation.dBmToWatts P_Tx_dBm) dMin dMax
        (RadioPropagation.fromDecibel S_L_dB) (RadioPropagation.fromDecibel N_F_dB) k T := by
  rcases fixedRx_general_factor (D₂Max := D₂Max) (dMin := dMin) (P_Tx_dBm := P_Tx_dBm)
    (S_L_dB := S_L_dB) (N_F_dB := N_F_dB) hlam hdMax hk hT with ⟨c, hc_pos, hl, hr⟩
  set S := Real.sqrt (lam * dMin)
  have hQ_nonneg : 0 ≤ fixedRxQ D₂Max lam dMin := by
    rw [fixedRxQ_def]; exact mul_nonneg hD₂_pos.le (by linarith)
  have hQ_le : 8 * fixedRxQ D₂Max lam dMin ≤ S ^ 2 := by
    rw [fixedRxQ_def]; nlinarith [sq_nonneg (S - 4 * D₂Max)]
  have hQ_sq : 64 * fixedRxQ D₂Max lam dMin ^ 2 ≤ (lam * dMin) ^ 2 := by
    have hsq := sq_le_sq' (by linarith) hQ_le
    rw [Real.sq_sqrt (mul_pos hlam hdMin).le] at hsq; linarith
  rw [hl, hr]; exact mul_le_mul_of_nonneg_right hQ_sq hc_pos.le

/-- Within `0 < D₂Max ≤ √(λ dMin) / 2`, `fixedRxMaxBandwidth = generalMaxBandwidth` iff
`D₂Max = √(λ dMin) / 4`. -/
theorem fixedRxMaxBandwidth_eq_general_iff
    {lam dMin dMax k T D₂Max P_Tx_dBm S_L_dB N_F_dB : ℝ}
    (hlam : 0 < lam) (hdMin : 0 < dMin) (hdMax : 0 < dMax)
    (hk : 0 < k) (hT : 0 < T) (hD₂_pos : 0 < D₂Max)
    (hD₂_le : D₂Max ≤ Real.sqrt (lam * dMin) / 2) :
    fixedRxMaxBandwidth D₂Max lam dMin dMax P_Tx_dBm S_L_dB N_F_dB k T =
        generalMaxBandwidth (RadioPropagation.dBmToWatts P_Tx_dBm) dMin dMax
          (RadioPropagation.fromDecibel S_L_dB) (RadioPropagation.fromDecibel N_F_dB) k T ↔
      D₂Max = Real.sqrt (lam * dMin) / 4 := by
  rcases fixedRx_general_factor (D₂Max := D₂Max) (dMin := dMin) (P_Tx_dBm := P_Tx_dBm)
    (S_L_dB := S_L_dB) (N_F_dB := N_F_dB) hlam hdMax hk hT with ⟨c, hc_pos, hl, hr⟩
  set S := Real.sqrt (lam * dMin)
  have hS_sq : S ^ 2 = lam * dMin := Real.sq_sqrt (mul_pos hlam hdMin).le
  have hQ_nonneg : 0 ≤ fixedRxQ D₂Max lam dMin := by
    rw [fixedRxQ_def]; exact mul_nonneg hD₂_pos.le (by linarith)
  rw [hl, hr, mul_left_inj' hc_pos.ne']
  have hsq_eq : 64 * fixedRxQ D₂Max lam dMin ^ 2 = (lam * dMin) ^ 2 ↔
      8 * fixedRxQ D₂Max lam dMin = S ^ 2 := by
    rw [← hS_sq]
    refine ⟨fun h => ?_, fun h => by have := congrArg (· ^ 2) h; linarith⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : (8 * fixedRxQ D₂Max lam dMin) ^ 2 =
        (S ^ 2) ^ 2) with heq | hneg
    · exact heq
    · have hS0 : 0 < S ^ 2 := sq_pos_of_pos (Real.sqrt_pos.mpr (mul_pos hlam hdMin)); linarith
  rw [hsq_eq, fixedRxQ_def]
  constructor
  · intro h
    have hlin : S - 4 * D₂Max = 0 := sq_eq_zero_iff.mp (by linarith : (S - 4 * D₂Max) ^ 2 = 0)
    linarith
  · intro h; rw [h]; change 8 * (S / 4 * (S - 2 * (S / 4))) = S ^ 2; ring

/-! ### Mobile `(M, L)` Regime and Penalty Factors -/

/-- Exact feasibility equivalence for the mobile `(M, L)` model (`dMax = M * dMin`,
`D₁ / D₂ = L`): joint feasibility holds iff `B ≤ mobileMaxBandwidth ...`. -/
theorem mobile_ratio_feasibility_iff {c fc dMin dMax M B k T L P_Tx_dBm S_L_dB N_F_dB : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hdMin : 0 < dMin) (hM : 0 < M)
    (hB : 0 < B) (hk : 0 < k) (hT : 0 < T) (hL : 0 < L) (hdMax : dMax = M * dMin) :
    (∃ D₁ > 0, ∃ D₂ > 0, D₁ / D₂ = L ∧
      farFieldCondition D₁ D₂ (RadioPropagation.wavelength c fc) dMin ∧
      snrCondition c fc (RadioPropagation.dBmToWatts P_Tx_dBm) D₁ D₂ B
        (RadioPropagation.fromDecibel N_F_dB) k T dMax
        (RadioPropagation.fromDecibel S_L_dB)) ↔
    B ≤ mobileMaxBandwidth P_Tx_dBm S_L_dB N_F_dB k T M L := by
  set lam := RadioPropagation.wavelength c fc
  have hlam : 0 < lam := RadioPropagation.wavelength_pos hc hfc
  have hdMax_pos : 0 < dMax := by rw [hdMax]; exact mul_pos hM hdMin
  have hS := RadioPropagation.fromDecibel_pos S_L_dB
  have hNF := RadioPropagation.fromDecibel_pos N_F_dB
  have hP := RadioPropagation.dBmToWatts_pos P_Tx_dBm
  set denom := lam ^ 2 * dMax ^ 2 * RadioPropagation.fromDecibel S_L_dB *
    RadioPropagation.fromDecibel N_F_dB * k * T
  have hdenom : 0 < denom := by positivity
  rw [show mobileMaxBandwidth P_Tx_dBm S_L_dB N_F_dB k T M L =
      RadioPropagation.dBmToWatts P_Tx_dBm * (L ^ 2 * lam ^ 2 * dMin ^ 2 / (16 * (L + 1) ^ 4)) /
        denom by
    rw [mobileMaxBandwidth_def, dBmToWatts_div_fromDecibel]; dsimp only [denom]; rw [hdMax]
    field_simp]
  constructor
  · rintro ⟨D₁, hD₁_pos, D₂, hD₂_pos, hratio, hff, hsnr⟩
    have hD₁_eq : D₁ = L * D₂ := (div_eq_iff hD₂_pos.ne').mp hratio
    rw [farFieldCondition_iff_sum_le (by linarith) hlam hdMin.le] at hff
    rw [snrCondition_iff_bandwidth_le hc hfc hB hNF hk hT hdMax_pos hS] at hsnr
    have h4 : 4 * (L + 1) ^ 2 * D₂ ^ 2 ≤ lam * dMin := by
      have h2nonneg : 0 ≤ 2 * (L + 1) * D₂ := by positivity
      have h2le : 2 * (L + 1) * D₂ ≤ Real.sqrt (lam * dMin) := by linarith
      have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (lam * dMin)]) h2le
      rw [Real.sq_sqrt (mul_pos hlam hdMin).le] at hsq
      linarith
    have h16 : 16 * (L + 1) ^ 4 * D₂ ^ 4 ≤ (lam * dMin) ^ 2 := by
      have hsq := sq_le_sq' (by linarith [show 0 ≤ 4 * (L + 1) ^ 2 * D₂ ^ 2 by positivity]) h4
      linarith
    have hD_prod : D₁ ^ 2 * D₂ ^ 2 ≤ L ^ 2 * lam ^ 2 * dMin ^ 2 / (16 * (L + 1) ^ 4) := by
      rw [le_div_iff₀ (by positivity), hD₁_eq]; nlinarith [sq_nonneg L]
    refine hsnr.trans (div_le_div_of_nonneg_right ?_ hdenom.le)
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD_prod hP.le
  · intro hle
    set D₂ := Real.sqrt (lam * dMin) / (2 * (L + 1))
    set D₁ := L * D₂
    have hD₂_pos : 0 < D₂ := by positivity
    refine ⟨D₁, mul_pos hL hD₂_pos, D₂, hD₂_pos, mul_div_cancel_right₀ L hD₂_pos.ne', ?_, ?_⟩
    · rw [farFieldCondition_iff_sum_le (by positivity) hlam hdMin.le]
      have hsum : D₁ + D₂ = Real.sqrt (lam * dMin) / 2 := by
        dsimp only [D₁, D₂]; field_simp
      linarith
    · rw [snrCondition_iff_bandwidth_le hc hfc hB hNF hk hT hdMax_pos hS]
      have hD₂sq : D₂ ^ 2 = lam * dMin / (4 * (L + 1) ^ 2) := by
        dsimp only [D₂]; rw [div_pow, Real.sq_sqrt (mul_pos hlam hdMin).le]; ring
      have hD_prod : D₁ ^ 2 * D₂ ^ 2 = L ^ 2 * lam ^ 2 * dMin ^ 2 / (16 * (L + 1) ^ 4) := by
        have hid : D₁ ^ 2 * D₂ ^ 2 = L ^ 2 * (D₂ ^ 2) ^ 2 := by dsimp only [D₁]; ring
        rw [hid, hD₂sq, div_pow, mul_pow, mul_pow]
        ring
      rwa [mul_assoc (RadioPropagation.dBmToWatts P_Tx_dBm), hD_prod]

/-- Factoring `mobileMaxBandwidth` as `stationaryMaxBandwidth / (mobilityPenalty M *
antennaAsymmetryPenalty L)`. -/
theorem mobileMaxBandwidth_eq_stationary_div {P_Tx_dBm S_L_dB N_F_dB k T M L : ℝ}
    (hM : M ≠ 0) (hL : L ≠ 0) (hL1 : L + 1 ≠ 0) :
    mobileMaxBandwidth P_Tx_dBm S_L_dB N_F_dB k T M L =
      stationaryMaxBandwidth P_Tx_dBm S_L_dB N_F_dB k T /
        (mobilityPenalty M * antennaAsymmetryPenalty L) := by
  rw [mobileMaxBandwidth_def, stationaryMaxBandwidth_def, mobilityPenalty_def,
    antennaAsymmetryPenalty_def]
  by_cases hk : k = 0; · simp [hk]
  by_cases hT : T = 0; · simp [hT]
  field_simp; ring

/-- Non-strict lower bound `1 ≤ mobilityPenalty M` for `1 ≤ M`. -/
theorem mobilityPenalty_ge_one {M : ℝ} (hM : 1 ≤ M) : 1 ≤ mobilityPenalty M := by
  rw [mobilityPenalty_def]; nlinarith

/-- Strict lower bound `1 < mobilityPenalty M` for `1 < M`. -/
theorem mobilityPenalty_gt_one {M : ℝ} (hM : 1 < M) : 1 < mobilityPenalty M := by
  rw [mobilityPenalty_def]; nlinarith

/-- Non-strict lower bound `1 ≤ antennaAsymmetryPenalty L` for `0 < L`. -/
theorem antennaAsymmetryPenalty_ge_one {L : ℝ} (hL : 0 < L) :
    1 ≤ antennaAsymmetryPenalty L := by
  rw [antennaAsymmetryPenalty_def, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (L - 1)]

/-- Strict lower bound `1 < antennaAsymmetryPenalty L` for `0 < L` and `L ≠ 1`. -/
theorem antennaAsymmetryPenalty_gt_one {L : ℝ} (hL : 0 < L) (hL1 : L ≠ 1) :
    1 < antennaAsymmetryPenalty L := by
  rw [antennaAsymmetryPenalty_def, lt_div_iff₀ (by positivity)]
  have hsq : 0 < (L - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hL1)
  nlinarith [show (L + 1) ^ 4 - 16 * L ^ 2 = (L - 1) ^ 2 * (L ^ 2 + 6 * L + 1) by ring]

/-- Under `1 ≤ M` and `0 < L`, `mobileMaxBandwidth ≤ stationaryMaxBandwidth`. -/
theorem mobileMaxBandwidth_le_stationary {P_Tx_dBm S_L_dB N_F_dB k T M L : ℝ}
    (hM : 1 ≤ M) (hL : 0 < L) (hk : 0 < k) (hT : 0 < T) :
    mobileMaxBandwidth P_Tx_dBm S_L_dB N_F_dB k T M L ≤
      stationaryMaxBandwidth P_Tx_dBm S_L_dB N_F_dB k T := by
  rw [mobileMaxBandwidth_eq_stationary_div (by linarith) hL.ne' (by linarith)]
  have hstat : 0 ≤ stationaryMaxBandwidth P_Tx_dBm S_L_dB N_F_dB k T := by
    rw [stationaryMaxBandwidth_def]
    have := RadioPropagation.fromDecibel_pos (P_Tx_dBm - S_L_dB - N_F_dB - 30); positivity
  have h1 := mobilityPenalty_ge_one hM; have h2 := antennaAsymmetryPenalty_ge_one hL
  exact div_le_self hstat (by nlinarith)

/-- Whenever `1 < M ∨ L ≠ 1` (with `1 ≤ M`, `0 < L`, `0 < k`, `0 < T`),
`mobileMaxBandwidth < stationaryMaxBandwidth`. -/
theorem mobileMaxBandwidth_lt_stationary {P_Tx_dBm S_L_dB N_F_dB k T M L : ℝ}
    (hM : 1 ≤ M) (hL : 0 < L) (hk : 0 < k) (hT : 0 < T) (hstrict : 1 < M ∨ L ≠ 1) :
    mobileMaxBandwidth P_Tx_dBm S_L_dB N_F_dB k T M L <
      stationaryMaxBandwidth P_Tx_dBm S_L_dB N_F_dB k T := by
  rw [mobileMaxBandwidth_eq_stationary_div (by linarith) hL.ne' (by linarith)]
  have hstat : 0 < stationaryMaxBandwidth P_Tx_dBm S_L_dB N_F_dB k T := by
    rw [stationaryMaxBandwidth_def]
    have := RadioPropagation.fromDecibel_pos (P_Tx_dBm - S_L_dB - N_F_dB - 30); positivity
  have hpen : 1 < mobilityPenalty M * antennaAsymmetryPenalty L := by
    rcases hstrict with hMgt | hLne
    · have := mobilityPenalty_gt_one hMgt; have := antennaAsymmetryPenalty_ge_one hL; nlinarith
    · have := mobilityPenalty_ge_one hM; have := antennaAsymmetryPenalty_gt_one hL hLne; nlinarith
  exact div_lt_self hstat hpen

/-! ### Transmit-Power Inversion and Numeric Constant Bounds -/

private theorem requiredTxPowerDBm_eq_add_toDecibel {S_L_dB N_F_dB k T B M L : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hB : 0 < B) (hM : 0 < M) (hL : 0 < L) :
    requiredTxPowerDBm S_L_dB N_F_dB k T B M L =
      30 + S_L_dB + N_F_dB +
        RadioPropagation.toDecibel (16 * k * T * M ^ 2 * (L + 1) ^ 4 / L ^ 2 * B) := by
  rw [requiredTxPowerDBm_def, RadioPropagation.amplitudeToDecibel_eq_toDecibel_sq hM,
    RadioPropagation.amplitudeToDecibel_eq_toDecibel_sq (by positivity : 0 < (L + 1) ^ 2 / (4 * L))]
  have hsum :
      RadioPropagation.toDecibel 256 + RadioPropagation.toDecibel (k * T) +
          RadioPropagation.toDecibel B + RadioPropagation.toDecibel (M ^ 2) +
          RadioPropagation.toDecibel ((L + 1) ^ 4 / (16 * L ^ 2)) =
        RadioPropagation.toDecibel (16 * k * T * M ^ 2 * (L + 1) ^ 4 / L ^ 2 * B) := by
    rw [← RadioPropagation.toDecibel_mul (by norm_num) (mul_pos hk hT),
      ← RadioPropagation.toDecibel_mul (by positivity) hB,
      ← RadioPropagation.toDecibel_mul (by positivity) (sq_pos_of_pos hM),
      ← RadioPropagation.toDecibel_mul (by positivity) (by positivity)]
    congr 1; field_simp; ring
  rw [show ((L + 1) ^ 2 / (4 * L)) ^ 2 = (L + 1) ^ 4 / (16 * L ^ 2) by ring]
  linarith [hsum]

/-- Non-strict equivalence `B ≤ mobileMaxBandwidth ... ↔ requiredTxPowerDBm ... ≤ P_Tx_dBm`. -/
theorem mobileMaxBandwidth_le_iff_requiredTxPowerDBm_le
    {P_Tx_dBm S_L_dB N_F_dB k T B M L : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hB : 0 < B) (hM : 0 < M) (hL : 0 < L) :
    B ≤ mobileMaxBandwidth P_Tx_dBm S_L_dB N_F_dB k T M L ↔
      requiredTxPowerDBm S_L_dB N_F_dB k T B M L ≤ P_Tx_dBm := by
  set C : ℝ := 16 * k * T * M ^ 2 * (L + 1) ^ 4 / L ^ 2
  have hC : 0 < C := by positivity
  rw [show mobileMaxBandwidth P_Tx_dBm S_L_dB N_F_dB k T M L =
      RadioPropagation.fromDecibel (P_Tx_dBm - S_L_dB - N_F_dB - 30) / C by
    rw [mobileMaxBandwidth_def]; dsimp only [C]; field_simp]
  rw [le_div_iff₀ hC, mul_comm B C,
    ← RadioPropagation.toDecibel_le_iff_le_fromDecibel (mul_pos hC hB),
    requiredTxPowerDBm_eq_add_toDecibel hk hT hB hM hL]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- Equality equivalence `B = mobileMaxBandwidth ... ↔ requiredTxPowerDBm ... = P_Tx_dBm`. -/
theorem mobileMaxBandwidth_eq_iff_requiredTxPowerDBm_eq
    {P_Tx_dBm S_L_dB N_F_dB k T B M L : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hB : 0 < B) (hM : 0 < M) (hL : 0 < L) :
    B = mobileMaxBandwidth P_Tx_dBm S_L_dB N_F_dB k T M L ↔
      requiredTxPowerDBm S_L_dB N_F_dB k T B M L = P_Tx_dBm := by
  set C : ℝ := 16 * k * T * M ^ 2 * (L + 1) ^ 4 / L ^ 2
  have hC : 0 < C := by positivity
  rw [show mobileMaxBandwidth P_Tx_dBm S_L_dB N_F_dB k T M L =
      RadioPropagation.fromDecibel (P_Tx_dBm - S_L_dB - N_F_dB - 30) / C by
    rw [mobileMaxBandwidth_def]; dsimp only [C]; field_simp]
  rw [eq_div_iff hC.ne', mul_comm B C, requiredTxPowerDBm_eq_add_toDecibel hk hT hB hM hL]
  constructor
  · intro h
    have hlog := congrArg RadioPropagation.toDecibel h
    rw [RadioPropagation.toDecibel_fromDecibel] at hlog; linarith
  · intro h
    have hexp := congrArg RadioPropagation.fromDecibel
      (by linarith : RadioPropagation.toDecibel (C * B) = P_Tx_dBm - S_L_dB - N_F_dB - 30)
    rwa [RadioPropagation.fromDecibel_toDecibel (mul_pos hC hB)] at hexp

/-- Certification of `54.08 < 30 + 10 * log₁₀(256) < 54.083` for the logarithmic offset constant
in `requiredTxPowerDBm`. -/
theorem requiredTxPowerDBm_constant_bounds :
    (54.08 : ℝ) < 30 + RadioPropagation.toDecibel 256 ∧
      30 + RadioPropagation.toDecibel 256 < 54.083 := by
  constructor
  · have h1 : (126765 : ℝ) * (10 : ℝ) ^ 25 < (2 : ℝ) ^ 100 := by norm_num
    have h2 : (10 : ℝ) ^ 51 < (126765 : ℝ) ^ 10 := by norm_num
    have h3 : (10 : ℝ) ^ 301 < (2 : ℝ) ^ 1000 := calc
      (10 : ℝ) ^ 301 = (10 : ℝ) ^ 51 * ((10 : ℝ) ^ 25) ^ 10 := by rw [← pow_mul, ← pow_add]
      _ < (126765 : ℝ) ^ 10 * ((10 : ℝ) ^ 25) ^ 10 := mul_lt_mul_of_pos_right h2 (by positivity)
      _ = ((126765 : ℝ) * (10 : ℝ) ^ 25) ^ 10 := by rw [mul_pow]
      _ < ((2 : ℝ) ^ 100) ^ 10 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
      _ = (2 : ℝ) ^ 1000 := by rw [← pow_mul]
    have hpow : (10 : ℝ) ^ (602 : ℤ) < (256 : ℝ) ^ (10 * 25) := by
      have hL : (10 : ℝ) ^ (602 : ℤ) = ((10 : ℝ) ^ 301) ^ 2 := by
        rw [← pow_mul, show (602 : ℤ) = (602 : ℕ) by rfl, zpow_natCast]
      have hR : (256 : ℝ) ^ (10 * 25) = ((2 : ℝ) ^ 1000) ^ 2 := by
        rw [show (256 : ℝ) = (2 : ℝ) ^ 8 by norm_num, ← pow_mul, ← pow_mul]
      rw [hL, hR]; exact pow_lt_pow_left₀ h3 (by positivity) (by norm_num)
    linarith [RadioPropagation.div_lt_toDecibel_of_lt_pow (by norm_num : (0 : ℝ) < 256)
      (by norm_num : 0 < 25) hpow]
  · have h1 : (2 : ℝ) ^ 100 < (126766 : ℝ) * (10 : ℝ) ^ 25 := by norm_num
    have h2 : (126766 : ℝ) ^ 10 < (10716 : ℝ) * (10 : ℝ) ^ 47 := by norm_num
    have h3 : (2 : ℝ) ^ 1000 < (10716 : ℝ) * (10 : ℝ) ^ 297 := calc
      (2 : ℝ) ^ 1000 = ((2 : ℝ) ^ 100) ^ 10 := by rw [← pow_mul]
      _ < ((126766 : ℝ) * (10 : ℝ) ^ 25) ^ 10 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
      _ = (126766 : ℝ) ^ 10 * ((10 : ℝ) ^ 25) ^ 10 := by rw [mul_pow]
      _ < ((10716 : ℝ) * (10 : ℝ) ^ 47) * ((10 : ℝ) ^ 25) ^ 10 :=
        mul_lt_mul_of_pos_right h2 (by positivity)
      _ = (10716 : ℝ) * (10 : ℝ) ^ 297 := by rw [mul_assoc, ← pow_mul, ← pow_add]
    have h4 : (10716 : ℝ) ^ 80 < (10 : ℝ) ^ 200 * (10 : ℝ) ^ 123 := by norm_num
    have hpow : (256 : ℝ) ^ (10 * 1000) < (10 : ℝ) ^ (24083 : ℤ) := by
      have hL : (256 : ℝ) ^ (10 * 1000) = ((2 : ℝ) ^ 1000) ^ 80 := by
        rw [show (256 : ℝ) = (2 : ℝ) ^ 8 by norm_num, ← pow_mul, ← pow_mul]
      have hR : ((10 : ℝ) ^ 200 * (10 : ℝ) ^ 123) * ((10 : ℝ) ^ 297) ^ 80 =
          (10 : ℝ) ^ (24083 : ℤ) := by
        rw [← pow_add, ← pow_mul, ← pow_add, show (24083 : ℤ) = (24083 : ℕ) by rfl, zpow_natCast]
      calc
        (256 : ℝ) ^ (10 * 1000) = ((2 : ℝ) ^ 1000) ^ 80 := hL
        _ < ((10716 : ℝ) * (10 : ℝ) ^ 297) ^ 80 := pow_lt_pow_left₀ h3 (by positivity) (by norm_num)
        _ = (10716 : ℝ) ^ 80 * ((10 : ℝ) ^ 297) ^ 80 := by rw [mul_pow]
        _ < ((10 : ℝ) ^ 200 * (10 : ℝ) ^ 123) * ((10 : ℝ) ^ 297) ^ 80 :=
          mul_lt_mul_of_pos_right h4 (by positivity)
        _ = (10 : ℝ) ^ (24083 : ℤ) := hR
    linarith [RadioPropagation.toDecibel_lt_div_of_pow_lt (by norm_num : (0 : ℝ) < 256)
      (by norm_num : 0 < 1000) hpow]

/-! ### Section 4 Analytical Link-Budget Bounds and Non-Vacuity -/

/-- Analytical XR mobile link-budget bound: with `k = 1.380649e-23`, `T = 290`, `B = 10^10` Hz,
`M = 40`, `L = 30`, `S_L_dB = 20`, `N_F_dB = 10`, far-field operation requires `> 30` dBm and
`mobileMaxBandwidth` at `30` dBm is `< 10` GHz. -/
theorem xr_mobile_farField_requires_gt_30_dBm :
    30 < requiredTxPowerDBm 20 10 1.380649e-23 290 (10 ^ 10) 40 30 ∧
      mobileMaxBandwidth 30 20 10 1.380649e-23 290 40 30 < 10 ^ 10 := by
  have hP : 30 < requiredTxPowerDBm 20 10 1.380649e-23 290 (10 ^ 10) 40 30 := by
    rw [requiredTxPowerDBm_eq_add_toDecibel (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    have hpow : (10 : ℝ) ^ (-30 : ℤ) <
        (16 * 1.380649e-23 * 290 * 40 ^ 2 * (30 + 1) ^ 4 / 30 ^ 2 * 10 ^ 10) ^ (10 * 1) := by
      norm_num
    linarith [RadioPropagation.div_lt_toDecibel_of_lt_pow (by positivity)
      (by norm_num : 0 < 1) hpow]
  refine ⟨hP, ?_⟩
  by_contra hle; push Not at hle
  linarith [(mobileMaxBandwidth_le_iff_requiredTxPowerDBm_le
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp hle]

/-- Analytical stationary link-budget bound: with `k = 1.380649e-23`, `T = 290`, `B = 10^11` Hz
(`100` GHz), `M = 1`, `L = 1`, `S_L_dB = 20`, `N_F_dB = 10`, far-field operation requires `< -9.8`
dBm. -/
theorem stationary_100GHz_txPower_lt_neg9_dBm :
    requiredTxPowerDBm 20 10 1.380649e-23 290 (10 ^ 11) 1 1 < -9.8 := by
  rw [requiredTxPowerDBm_eq_add_toDecibel (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  set X : ℝ := 16 * 1.380649e-23 * 290 * 1 ^ 2 * (1 + 1) ^ 4 / 1 ^ 2 * 10 ^ 11
  have hX_pos : 0 < X := by positivity
  have hX_lt : X < (41 / 40 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) := by dsimp only [X]; norm_num
  have h41 : (41 / 40 : ℝ) ^ 50 < 10 := by norm_num
  have hbound : ((41 / 40 : ℝ) * (10 : ℝ) ^ (-7 : ℤ)) ^ (10 * 5) < (10 : ℝ) ^ (-349 : ℤ) := by
    have hexp : 10 * ((10 : ℝ) ^ (-7 : ℤ)) ^ (50 : ℕ) = (10 : ℝ) ^ (-349 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm (10 : ℝ), ← zpow_add_one₀ (by norm_num)]
      norm_num
    rw [mul_pow, ← hexp]; exact mul_lt_mul_of_pos_right h41 (by positivity)
  have hpow : X ^ (10 * 5) < (10 : ℝ) ^ (-349 : ℤ) :=
    (pow_lt_pow_left₀ hX_lt hX_pos.le (by norm_num)).trans hbound
  linarith [RadioPropagation.toDecibel_lt_div_of_pow_lt hX_pos (by norm_num : 0 < 5) hpow]

/-- Monotonicity in transmit power: `stationaryMaxBandwidth` strictly increases with `P_Tx_dBm`
when `k > 0` and `T > 0`. -/
theorem stationaryMaxBandwidth_strictMono_power {P₁ P₂ S_L_dB N_F_dB k T : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hP : P₁ < P₂) :
    stationaryMaxBandwidth P₁ S_L_dB N_F_dB k T <
      stationaryMaxBandwidth P₂ S_L_dB N_F_dB k T := by
  rw [stationaryMaxBandwidth_def, stationaryMaxBandwidth_def]
  exact mul_lt_mul_of_pos_left
    (RadioPropagation.fromDecibel_strictMono (by linarith)) (by positivity)

/-- Antitonicity in threshold SNR: `stationaryMaxBandwidth` strictly decreases with `S_L_dB` when
`k > 0` and `T > 0`. -/
theorem stationaryMaxBandwidth_strictAnti_snr {P_Tx_dBm S₁ S₂ N_F_dB k T : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hS : S₁ < S₂) :
    stationaryMaxBandwidth P_Tx_dBm S₂ N_F_dB k T <
      stationaryMaxBandwidth P_Tx_dBm S₁ N_F_dB k T := by
  rw [stationaryMaxBandwidth_def, stationaryMaxBandwidth_def]
  exact mul_lt_mul_of_pos_left
    (RadioPropagation.fromDecibel_strictMono (by linarith)) (by positivity)

/-- Antitonicity in receiver noise figure: `stationaryMaxBandwidth` strictly decreases with
`N_F_dB` when `k > 0` and `T > 0`. -/
theorem stationaryMaxBandwidth_strictAnti_nf {P_Tx_dBm S_L_dB N₁ N₂ k T : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hN : N₁ < N₂) :
    stationaryMaxBandwidth P_Tx_dBm S_L_dB N₂ k T <
      stationaryMaxBandwidth P_Tx_dBm S_L_dB N₁ k T := by
  rw [stationaryMaxBandwidth_def, stationaryMaxBandwidth_def]
  exact mul_lt_mul_of_pos_left
    (RadioPropagation.fromDecibel_strictMono (by linarith)) (by positivity)

/-- Frequency scaling: optimal symmetric array size `√(λ d) / 4` strictly decreases with carrier
frequency `fc`. -/
theorem optimalAperture_strictAnti_freq {c d f₁ f₂ : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hf₁ : 0 < f₁) (hfl : f₁ < f₂) :
    Real.sqrt (RadioPropagation.wavelength c f₂ * d) / 4 <
      Real.sqrt (RadioPropagation.wavelength c f₁ * d) / 4 := by
  rw [RadioPropagation.wavelength_def, RadioPropagation.wavelength_def]
  have hf₂ : 0 < f₂ := lt_trans hf₁ hfl
  have hlt : c / f₂ * d < c / f₁ * d :=
    mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hc hf₁ hfl) hd
  exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by positivity) hlt) (by norm_num)

/-- Distance scaling: optimal symmetric array size `√(λ d) / 4` strictly increases with
communication distance `d`. -/
theorem optimalAperture_strictMono_dist {c fc d₁ d₂ : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hd₁ : 0 ≤ d₁) (hdl : d₁ < d₂) :
    Real.sqrt (RadioPropagation.wavelength c fc * d₁) / 4 <
      Real.sqrt (RadioPropagation.wavelength c fc * d₂) / 4 := by
  have hlam := RadioPropagation.wavelength_pos hc hfc
  have hlt : RadioPropagation.wavelength c fc * d₁ < RadioPropagation.wavelength c fc * d₂ :=
    mul_lt_mul_of_pos_left hdl hlam
  exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (mul_nonneg hlam.le hd₁) hlt) (by norm_num)

/-- Mobility antitonicity: `mobileMaxBandwidth` strictly decreases as the mobility coefficient
`M > 0` increases. -/
theorem mobileMaxBandwidth_strictAnti_mobility {P_Tx_dBm S_L_dB N_F_dB k T M₁ M₂ L : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hM₁ : 0 < M₁) (hM : M₁ < M₂) (hL : 0 < L) :
    mobileMaxBandwidth P_Tx_dBm S_L_dB N_F_dB k T M₂ L <
      mobileMaxBandwidth P_Tx_dBm S_L_dB N_F_dB k T M₁ L := by
  have hM₂ : 0 < M₂ := lt_trans hM₁ hM
  rw [mobileMaxBandwidth_def, mobileMaxBandwidth_def]
  have hf := RadioPropagation.fromDecibel_pos (P_Tx_dBm - S_L_dB - N_F_dB - 30)
  have hden : 16 * k * T * M₁ ^ 2 * (L + 1) ^ 4 < 16 * k * T * M₂ ^ 2 * (L + 1) ^ 4 := by
    have hsq : M₁ ^ 2 < M₂ ^ 2 := sq_lt_sq' (by linarith) hM
    have hpos : 0 < 16 * k * T := by positivity
    have hL4 : 0 < (L + 1) ^ 4 := by positivity
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsq hpos) hL4
  have hdiv := div_lt_div_of_pos_left (sq_pos_of_pos hL) (by positivity) hden
  exact mul_lt_mul_of_pos_right hdiv hf

/-- Asymmetry antitonicity: `mobileMaxBandwidth` strictly decreases as the antenna inequality
ratio `L ≥ 1` increases. -/
theorem mobileMaxBandwidth_strictAnti_asymmetry {P_Tx_dBm S_L_dB N_F_dB k T M L₁ L₂ : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hM : 0 < M) (hL₁ : 1 ≤ L₁) (hL : L₁ < L₂) :
    mobileMaxBandwidth P_Tx_dBm S_L_dB N_F_dB k T M L₂ <
      mobileMaxBandwidth P_Tx_dBm S_L_dB N_F_dB k T M L₁ := by
  have hL₂ : 0 < L₂ := by linarith
  rw [mobileMaxBandwidth_def, mobileMaxBandwidth_def]
  have hf := RadioPropagation.fromDecibel_pos (P_Tx_dBm - S_L_dB - N_F_dB - 30)
  have hprod : 1 < L₁ * L₂ := one_lt_mul_of_le_of_lt hL₁ (lt_of_le_of_lt hL₁ hL)
  have hpos : 0 < (L₂ - L₁) * (L₁ * L₂ - 1) := mul_pos (sub_pos.mpr hL) (sub_pos.mpr hprod)
  have hbase : L₂ * (L₁ + 1) ^ 2 < L₁ * (L₂ + 1) ^ 2 := by linarith
  have hsq : L₂ ^ 2 * (L₁ + 1) ^ 4 < L₁ ^ 2 * (L₂ + 1) ^ 4 := by
    have hp := pow_lt_pow_left₀ hbase (by positivity) (by norm_num : 2 ≠ 0)
    linarith [show (L₂ * (L₁ + 1) ^ 2) ^ 2 = L₂ ^ 2 * (L₁ + 1) ^ 4 by ring,
      show (L₁ * (L₂ + 1) ^ 2) ^ 2 = L₁ ^ 2 * (L₂ + 1) ^ 4 by ring]
  have hcoeff : 0 < 16 * k * T * M ^ 2 := by positivity
  have hfrac : L₂ ^ 2 / (16 * k * T * M ^ 2 * (L₂ + 1) ^ 4) <
      L₁ ^ 2 / (16 * k * T * M ^ 2 * (L₁ + 1) ^ 4) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact mul_lt_mul_of_pos_right hfrac hf

/-- Bandwidth monotonicity: `requiredTxPowerDBm` strictly increases with target bandwidth
`B > 0`. -/
theorem requiredTxPowerDBm_strictMono_bandwidth {S_L_dB N_F_dB k T B₁ B₂ M L : ℝ}
    (hB₁ : 0 < B₁) (hB : B₁ < B₂) :
    requiredTxPowerDBm S_L_dB N_F_dB k T B₁ M L <
      requiredTxPowerDBm S_L_dB N_F_dB k T B₂ M L := by
  rw [requiredTxPowerDBm_def, requiredTxPowerDBm_def]
  have hlog := (RadioPropagation.toDecibel_lt_iff hB₁ (lt_trans hB₁ hB)).mpr hB
  linarith

/-- Asymmetry monotonicity: `requiredTxPowerDBm` strictly increases with antenna asymmetry
`L ≥ 1` (smaller receive array requires higher Tx power). -/
theorem requiredTxPowerDBm_strictMono_asymmetry {S_L_dB N_F_dB k T B M L₁ L₂ : ℝ}
    (hL₁ : 1 ≤ L₁) (hL : L₁ < L₂) :
    requiredTxPowerDBm S_L_dB N_F_dB k T B M L₁ <
      requiredTxPowerDBm S_L_dB N_F_dB k T B M L₂ := by
  have hL₂ : 0 < L₂ := by linarith
  rw [requiredTxPowerDBm_def, requiredTxPowerDBm_def]
  have hprod : 1 < L₁ * L₂ := one_lt_mul_of_le_of_lt hL₁ (lt_of_le_of_lt hL₁ hL)
  have hpos : 0 < (L₂ - L₁) * (L₁ * L₂ - 1) := mul_pos (sub_pos.mpr hL) (sub_pos.mpr hprod)
  have hbase : L₂ * (L₁ + 1) ^ 2 < L₁ * (L₂ + 1) ^ 2 := by linarith
  have hfrac : (L₁ + 1) ^ 2 / (4 * L₁) < (L₂ + 1) ^ 2 / (4 * L₂) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hamp := (RadioPropagation.amplitudeToDecibel_lt_iff
    (by positivity : 0 < (L₁ + 1) ^ 2 / (4 * L₁))
    (by positivity : 0 < (L₂ + 1) ^ 2 / (4 * L₂))).mpr hfrac
  linarith

private theorem thz_ref_vals :
    RadioPropagation.wavelength 3e8 3e11 = 1e-3 ∧ RadioPropagation.fromDecibel 20 = 100 := by
  constructor
  · rw [RadioPropagation.wavelength_def]; norm_num
  · rw [RadioPropagation.fromDecibel_def, show (20 : ℝ) / 10 = (2 : ℕ) by norm_num,
      Real.rpow_natCast]; norm_num

/-- Backhaul aperture check: at `200` m and `300` GHz, the optimal symmetric array side length lies
in `(0.11, 0.12)` m (roughly `10` cm $\times$ `10` cm). -/
theorem stationary_200m_300GHz_aperture_bounds :
    (0.11 : ℝ) < Real.sqrt (RadioPropagation.wavelength 3e8 3e11 * 200) / 4 ∧
      Real.sqrt (RadioPropagation.wavelength 3e8 3e11 * 200) / 4 < 0.12 := by
  rw [thz_ref_vals.1]
  constructor
  · rw [lt_div_iff₀ (by norm_num), Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Multi-THz stationary bandwidth check: at `50` mW (`0.05` W), `30` dB SNR, ideal `0` dB noise
figure, `k = 1.380649e-23`, `T = 290`, stationary far-field bandwidth exceeds `10` THz
(`10^13` Hz). -/
theorem stationary_50mW_multi_THz :
    1e13 < stationaryMaxBandwidth (RadioPropagation.wattsToDBm 0.05) 30 0 1.380649e-23 290 := by
  rw [stationaryMaxBandwidth_def, dBmToWatts_div_fromDecibel,
    RadioPropagation.dBmToWatts_wattsToDBm (by norm_num), RadioPropagation.fromDecibel_zero,
    show (30 : ℝ) = 20 + 10 by norm_num, RadioPropagation.fromDecibel_add, thz_ref_vals.2,
    RadioPropagation.fromDecibel_ten]
  norm_num

/-- Concrete intended-domain joint non-vacuity witness for a `200` m stationary `300` GHz link at
`-10` dBm supporting `50` GHz bandwidth simultaneously in the far field and above `20` dB SNR. -/
theorem thzLink_nonvacuity :
    let c : ℝ := 3e8
    let fc : ℝ := 3e11
    let dMin : ℝ := 200
    let dMax : ℝ := 200
    let D₁ : ℝ := Real.sqrt (RadioPropagation.wavelength c fc * dMin) / 4
    let D₂ : ℝ := Real.sqrt (RadioPropagation.wavelength c fc * dMin) / 4
    0 < D₁ ∧ 0 < D₂ ∧
      farFieldCondition D₁ D₂ (RadioPropagation.wavelength c fc) dMin ∧
      snrCondition c fc (RadioPropagation.dBmToWatts (-10)) D₁ D₂ 5e10
        (RadioPropagation.fromDecibel 10) 1.380649e-23 290 dMax
        (RadioPropagation.fromDecibel 20) := by
  intro c fc dMin dMax D₁ D₂
  have hlam := RadioPropagation.wavelength_pos (by norm_num : 0 < c) (by norm_num : 0 < fc)
  refine ⟨by dsimp only [D₁]; positivity, by dsimp only [D₂]; positivity, ?_, ?_⟩
  · rw [farFieldCondition_iff_sum_le (by dsimp only [D₁, D₂]; positivity) hlam (by norm_num)]
    dsimp only [D₁, D₂]; linarith
  · rw [snrCondition_def, farFieldSNR_eq_wavelength (by norm_num) (by norm_num) (by norm_num)]
    have hDsq : D₁ ^ 2 = RadioPropagation.wavelength c fc * dMin / 16 := by
      dsimp only [D₁]; rw [div_pow, Real.sq_sqrt (mul_pos hlam (by norm_num)).le]; ring
    have hDsq_prod : D₁ ^ 2 * D₂ ^ 2 = (D₁ ^ 2) ^ 2 := by
      dsimp only [D₁, D₂]; ring
    have hP : RadioPropagation.dBmToWatts (-10) = (10 : ℝ) ^ (-4 : ℤ) := by
      rw [RadioPropagation.dBmToWatts_def, show ((-10 : ℝ) - 30) / 10 = (-4 : ℤ) by norm_num,
        Real.rpow_intCast]
    rw [mul_assoc _ (D₁ ^ 2) (D₂ ^ 2), hDsq_prod, hDsq, hP,
      RadioPropagation.fromDecibel_ten, thz_ref_vals.1, thz_ref_vals.2]
    dsimp only [dMin, dMax]; norm_num

/-- Concrete intended-domain joint non-vacuity witness for a mobile (`M = 40 > 1`, `L = 30 > 1`)
`300` GHz link at `40` dBm supporting `10` GHz bandwidth simultaneously in the far field and above
`20` dB SNR. -/
theorem mobileLink_nonvacuity :
    let c : ℝ := 3e8
    let fc : ℝ := 3e11
    let dMin : ℝ := 5
    let dMax : ℝ := 200
    let M : ℝ := 40
    let L : ℝ := 30
    let D₂ : ℝ := Real.sqrt (RadioPropagation.wavelength c fc * dMin) / (2 * (L + 1))
    let D₁ : ℝ := L * D₂
    1 < M ∧ 1 < L ∧ dMax = M * dMin ∧ D₁ / D₂ = L ∧ 0 < D₁ ∧ 0 < D₂ ∧
      farFieldCondition D₁ D₂ (RadioPropagation.wavelength c fc) dMin ∧
      snrCondition c fc (RadioPropagation.dBmToWatts 40) D₁ D₂ 1e10
        (RadioPropagation.fromDecibel 10) 1.380649e-23 290 dMax
        (RadioPropagation.fromDecibel 20) := by
  intro c fc dMin dMax M L D₂ D₁
  have hlam := RadioPropagation.wavelength_pos (by norm_num : 0 < c) (by norm_num : 0 < fc)
  have hD₂ : 0 < D₂ := by dsimp only [D₂, L]; positivity
  refine ⟨by norm_num, by norm_num, by norm_num, mul_div_cancel_right₀ L hD₂.ne',
    by dsimp only [D₁, L]; positivity, hD₂, ?_, ?_⟩
  · rw [farFieldCondition_iff_sum_le (by positivity) hlam (by norm_num)]
    have hsum : D₁ + D₂ = Real.sqrt (RadioPropagation.wavelength c fc * dMin) / 2 := by
      dsimp only [D₁, D₂, L]; field_simp
    linarith
  · rw [snrCondition_def, farFieldSNR_eq_wavelength (by norm_num) (by norm_num) (by norm_num)]
    have hD₂sq : D₂ ^ 2 = RadioPropagation.wavelength c fc * dMin / (4 * (L + 1) ^ 2) := by
      dsimp only [D₂]; rw [div_pow, Real.sq_sqrt (mul_pos hlam (by norm_num)).le]; ring
    have hDsq : D₁ ^ 2 * D₂ ^ 2 = L ^ 2 * (D₂ ^ 2) ^ 2 := by dsimp only [D₁]; ring
    have hP : RadioPropagation.dBmToWatts 40 = 10 := by
      rw [RadioPropagation.dBmToWatts_def, show ((40 : ℝ) - 30) / 10 = (1 : ℕ) by norm_num,
        Real.rpow_natCast, pow_one]
    rw [mul_assoc _ (D₁ ^ 2) (D₂ ^ 2), hDsq, hD₂sq, hP, RadioPropagation.fromDecibel_ten,
      thz_ref_vals.1, thz_ref_vals.2]
    dsimp only [dMin, dMax, L]; norm_num

end Papers.arxiv_2308_04418
