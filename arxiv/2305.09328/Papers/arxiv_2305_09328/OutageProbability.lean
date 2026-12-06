module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tianwei Hou and Anna Li,
"Performance Analysis of NOMA-RIS aided Integrated Navigation and Communication (INAC) Networks",
arXiv:2305.09328 (v1), https://arxiv.org/abs/2305.09328.
Original paper copyright (c) 2023 Tianwei Hou and Anna Li, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_09328.ChannelStatistics
public import Papers.arxiv_2305_09328.RicianEnvelope
public import Papers.arxiv_2305_09328.SystemModel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Outage Probability and Diversity Order of NOMA-RIS INAC Networks

This module formalizes the signal-to-interference-plus-noise ratios (SINRs), outage thresholds,
exact closed-form outage probabilities, convergent power-series expansions, high-SNR diversity
orders, and strong-LoS asymptotic limits for communication-oriented (CO-INAC) and
navigation-oriented (NO-INAC) NOMA-RIS-aided integrated navigation and communication networks.

## Main declarations

- Outage thresholds and rate-to-gain equivalences: `outageThresholdCoNav`,
  `outageThresholdCoComm`, `outageThresholdNoComm`, `outageThresholdNoNav`,
  `logb_one_add_sinrCoNav_lt_iff`, `logb_one_add_sinrCoNav_gt_iff`,
  `logb_one_add_sinrCoComm_lt_iff`, `logb_one_add_sinrNoComm_lt_iff`,
  `logb_one_add_sinrNoComm_gt_iff`, `logb_one_add_sinrNoNav_lt_iff`.
- Closed-form outage probabilities: `outageProbCoNav_eq_cdf`, `outageProbCoNav_eq_erf`,
  `outageProbCoComm_eq_cdf`, `outageProbCoComm_union_eq_cdf`, `outageProbCoComm_eq_erf`,
  `outageProbNoComm_eq_cdf`, `outageProbNoComm_eq_erf`, `outageProbNoNav_eq_cdf`,
  `outageProbNoNav_union_eq_cdf`, `outageProbNoNav_eq_erf`.
- Binomial series & finite truncation: `hasSum_outageProbCoNav`, `hasSum_outageProbCoComm`,
  `hasSum_outageProbNoComm`, `hasSum_outageProbNoNav`, `abs_erf_sub_sum_le`,
  `abs_erf_sub_sum_le_const`.
- High-SNR diversity order & strong-LoS limits: `tendsto_neg_log_channelGainSqCdf_div_log`,
  `tendsto_diversityOrder_coNav`, `tendsto_diversityOrder_coComm`,
  `tendsto_diversityOrder_noComm`, `tendsto_diversityOrder_noNav`,
  `tendsto_risEffectiveMean_strongLoS`, `tendsto_risEffectiveMean_strongLoS_unit`,
  `tendsto_risEffectiveVar_strongLoS`, `tendsto_channelGainSqCdf_strongLoS`,
  `eventually_diversityOrder_strongLoS`.

## Source correspondence

Formalizes `arXiv:2305.09328v1` (`NOMA_RIS_INAC_Arxiv.tex`):
- Section III-C, Eqs. (17)–(23) (`NOMA_RIS_INAC_Arxiv.tex:366–461`): Theorems 1–2,
  Corollaries 1–2, Proposition 1, and Remarks 2–4.
- Section IV-B, Eqs. (40)–(46) (`NOMA_RIS_INAC_Arxiv.tex:634–713`): Theorems 3–4,
  Corollaries 3–4, and Proposition 3.
- Appendix B, Eqs. (B.1)–(B.3) (`NOMA_RIS_INAC_Arxiv.tex:1035–1047`): SINR-to-gain threshold
  equivalence.
- Appendix C, Eqs. (C.1)–(C.3) (`NOMA_RIS_INAC_Arxiv.tex:1060–1084`): binomial outage series
  expansions.

## Formalization Notes

1. Theorem 3 Eq. (42) (`NOMA_RIS_INAC_Arxiv.tex:649–654`): second `erf` argument is printed with
   `+ √ω_{NO,C}` instead of `- √ω_{NO,C}`.
2. Theorem 4 Eq. (43) (`NOMA_RIS_INAC_Arxiv.tex:663–668`): first `erf` numerator is printed as
   `√(m₃ + ω_{NO,N})` instead of `m₃ + √ω_{NO,N}`, and second `erf` numerator has `+ √ω_{NO,N}`
   instead of `- √ω_{NO,N}`.
3. Corollaries 1–4 Eqs. (21)–(22), (44)–(45) (`NOMA_RIS_INAC_Arxiv.tex:412, 431, 679, 695`) &
   Appendix C Eq. (C.3) (`NOMA_RIS_INAC_Arxiv.tex:1076–1084`): series prefactor is printed as
   `4 / √π` instead of `2 / √π`.
4. Remark 2 (`NOMA_RIS_INAC_Arxiv.tex:443–445`): the Taylor series of `erf z` converges for all
   `z ∈ ℝ` (`hasSum_erf`); on `0 ≤ z ≤ 1`, term magnitudes decrease monotonically from `n = 0`,
   yielding an explicit finite-truncation error bound.
5. Propositions 1 & 3 Eqs. (23), (46) & Remark 4 (`NOMA_RIS_INAC_Arxiv.tex:448–461, 708–713`):
   diversity order `- lim log P / log SNR` is approximated as `m₃` (and `L m₂` as `K_r → ∞`),
   whereas under the Gaussian CLT channel model the leading term `ω ^ (1 / 2)` yields exact
   diversity order `1 / 2` for all finite `K_r`; `L m₂` is the strong-LoS limit `K_r → ∞` of the
   mean amplitude `m₃` for unit amplitudes (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators Nat NNReal Topology

namespace Papers.arxiv_2305_09328

/-! ### Outage Thresholds and Algebraic SINR-to-Gain Equivalences -/

/-- Squared-channel-gain outage threshold `ω_{CO,N}` for CO-INAC multi-cast decoding. -/
def outageThresholdCoNav (αM αU RM γ ρSq : ℝ) : ℝ :=
  ((2 ^ RM - 1) * ρSq) / ((αM ^ 2 - αU ^ 2 * (2 ^ RM - 1)) * γ)

/-- Defining formula for `outageThresholdCoNav`. -/
theorem outageThresholdCoNav_def (αM αU RM γ ρSq : ℝ) :
    outageThresholdCoNav αM αU RM γ ρSq =
      ((2 ^ RM - 1) * ρSq) / ((αM ^ 2 - αU ^ 2 * (2 ^ RM - 1)) * γ) := by rfl

/-- Squared-channel-gain outage threshold `ω_{CO,C}` for CO-INAC uni-cast decoding. -/
def outageThresholdCoComm (αM αU RM RU γ ρSq : ℝ) : ℝ :=
  max (outageThresholdCoNav αM αU RM γ ρSq) (((2 ^ RU - 1) * ρSq) / (αU ^ 2 * γ))

/-- Defining formula for `outageThresholdCoComm`. -/
theorem outageThresholdCoComm_def (αM αU RM RU γ ρSq : ℝ) :
    outageThresholdCoComm αM αU RM RU γ ρSq =
      max (outageThresholdCoNav αM αU RM γ ρSq) (((2 ^ RU - 1) * ρSq) / (αU ^ 2 * γ)) := by rfl

/-- Squared-channel-gain outage threshold `ω_{NO,C}` for NO-INAC uni-cast decoding. -/
def outageThresholdNoComm (αM αU RU γ ρSq : ℝ) : ℝ :=
  ((2 ^ RU - 1) * ρSq) / ((αU ^ 2 - αM ^ 2 * (2 ^ RU - 1)) * γ)

/-- Defining formula for `outageThresholdNoComm`. -/
theorem outageThresholdNoComm_def (αM αU RU γ ρSq : ℝ) :
    outageThresholdNoComm αM αU RU γ ρSq =
      ((2 ^ RU - 1) * ρSq) / ((αU ^ 2 - αM ^ 2 * (2 ^ RU - 1)) * γ) := by rfl

/-- Squared-channel-gain outage threshold `ω_{NO,N}` for NO-INAC multi-cast decoding. -/
def outageThresholdNoNav (αM αU RM RU γ ρSq : ℝ) : ℝ :=
  max (((2 ^ RM - 1) * ρSq) / (αM ^ 2 * γ)) (outageThresholdNoComm αM αU RU γ ρSq)

/-- Defining formula for `outageThresholdNoNav`. -/
theorem outageThresholdNoNav_def (αM αU RM RU γ ρSq : ℝ) :
    outageThresholdNoNav αM αU RM RU γ ρSq =
      max (((2 ^ RM - 1) * ρSq) / (αM ^ 2 * γ)) (outageThresholdNoComm αM αU RU γ ρSq) := by rfl

/-- CO/NO duality for single-stage outage thresholds. -/
theorem outageThresholdNoComm_eq_outageThresholdCoNav (αM αU RU γ ρSq : ℝ) :
    outageThresholdNoComm αM αU RU γ ρSq = outageThresholdCoNav αU αM RU γ ρSq := by rfl

/-- CO/NO duality for two-stage SIC outage thresholds. -/
theorem outageThresholdNoNav_eq_outageThresholdCoComm (αM αU RM RU γ ρSq : ℝ) :
    outageThresholdNoNav αM αU RM RU γ ρSq = outageThresholdCoComm αU αM RU RM γ ρSq := by
  rw [outageThresholdNoNav_def, outageThresholdCoComm_def,
    outageThresholdNoComm_eq_outageThresholdCoNav, max_comm]

private lemma rpow_two_sub_one_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ (2 : ℝ) ^ R - 1 := by
  have h : (1 : ℝ) ≤ (2 : ℝ) ^ R := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hR
  linarith

private lemma rpow_two_sub_one_pos {R : ℝ} (hR : 0 < R) : 0 < (2 : ℝ) ^ R - 1 := by
  have h : (1 : ℝ) < (2 : ℝ) ^ R := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hR
  linarith

/-- Nonnegativity of `outageThresholdCoNav` under `RM ≥ 0`. -/
theorem outageThresholdCoNav_nonneg {αM αU RM γ ρSq : ℝ}
    (hRM : 0 ≤ RM) (hγ : 0 < γ) (hρ : 0 ≤ ρSq)
    (hcond : 0 < αM ^ 2 - αU ^ 2 * (2 ^ RM - 1)) :
    0 ≤ outageThresholdCoNav αM αU RM γ ρSq := by
  rw [outageThresholdCoNav_def]
  have hε : 0 ≤ (2 : ℝ) ^ RM - 1 := rpow_two_sub_one_nonneg hRM
  positivity

/-- Nonnegativity of `outageThresholdCoComm` under `RM ≥ 0`. -/
theorem outageThresholdCoComm_nonneg {αM αU RM RU γ ρSq : ℝ}
    (hRM : 0 ≤ RM) (hγ : 0 < γ) (hρ : 0 ≤ ρSq)
    (hcond : 0 < αM ^ 2 - αU ^ 2 * (2 ^ RM - 1)) :
    0 ≤ outageThresholdCoComm αM αU RM RU γ ρSq := by
  rw [outageThresholdCoComm_def]
  exact le_max_of_le_left (outageThresholdCoNav_nonneg hRM hγ hρ hcond)

/-- Nonnegativity of `outageThresholdNoComm` under `RU ≥ 0`. -/
theorem outageThresholdNoComm_nonneg {αM αU RU γ ρSq : ℝ}
    (hRU : 0 ≤ RU) (hγ : 0 < γ) (hρ : 0 ≤ ρSq)
    (hcond : 0 < αU ^ 2 - αM ^ 2 * (2 ^ RU - 1)) :
    0 ≤ outageThresholdNoComm αM αU RU γ ρSq := by
  rw [outageThresholdNoComm_eq_outageThresholdCoNav]
  exact outageThresholdCoNav_nonneg hRU hγ hρ hcond

/-- Nonnegativity of `outageThresholdNoNav` under `RU ≥ 0`. -/
theorem outageThresholdNoNav_nonneg {αM αU RM RU γ ρSq : ℝ}
    (hRU : 0 ≤ RU) (hγ : 0 < γ) (hρ : 0 ≤ ρSq)
    (hcond : 0 < αU ^ 2 - αM ^ 2 * (2 ^ RU - 1)) :
    0 ≤ outageThresholdNoNav αM αU RM RU γ ρSq := by
  rw [outageThresholdNoNav_eq_outageThresholdCoComm]
  exact outageThresholdCoComm_nonneg hRU hγ hρ hcond

/-- Equivalence `logb 2 (1 + SINR_{CO,N}) < RM ↔ hSq < ω_{CO,N}` for CO-INAC multi-cast. -/
theorem logb_one_add_sinrCoNav_lt_iff {αM αU hSq γ ρSq RM : ℝ}
    (hh : 0 ≤ hSq) (hγ : 0 < γ) (hρ : 0 < ρSq)
    (hcond : 0 < αM ^ 2 - αU ^ 2 * (2 ^ RM - 1)) :
    Real.logb 2 (1 + sinrCoNav αM αU hSq γ ρSq) < RM ↔
      hSq < outageThresholdCoNav αM αU RM γ ρSq := by
  have hsinr : 0 ≤ sinrCoNav αM αU hSq γ ρSq := sinrCoNav_nonneg αM αU hh hγ.le hρ.le
  have hpos : 0 < 1 + sinrCoNav αM αU hSq γ ρSq := by linarith
  have hden : 0 < αU ^ 2 * hSq * γ + ρSq := by positivity
  have hcoef : 0 < (αM ^ 2 - αU ^ 2 * (2 ^ RM - 1)) * γ := mul_pos hcond hγ
  rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hpos, sinrCoNav_def,
    outageThresholdCoNav_def, ← lt_sub_iff_add_lt', div_lt_iff₀ hden, lt_div_iff₀ hcoef]
  have halg : αM ^ 2 * hSq * γ - (2 ^ RM - 1) * (αU ^ 2 * hSq * γ + ρSq) =
      (αM ^ 2 - αU ^ 2 * (2 ^ RM - 1)) * γ * hSq - (2 ^ RM - 1) * ρSq := by ring
  constructor <;> intro h <;> linarith

/-- Equivalence `RM < logb 2 (1 + SINR_{CO,N}) ↔ ω_{CO,N} < hSq` for CO-INAC multi-cast. -/
theorem logb_one_add_sinrCoNav_gt_iff {αM αU hSq γ ρSq RM : ℝ}
    (hh : 0 ≤ hSq) (hγ : 0 < γ) (hρ : 0 < ρSq)
    (hcond : 0 < αM ^ 2 - αU ^ 2 * (2 ^ RM - 1)) :
    RM < Real.logb 2 (1 + sinrCoNav αM αU hSq γ ρSq) ↔
      outageThresholdCoNav αM αU RM γ ρSq < hSq := by
  have hsinr : 0 ≤ sinrCoNav αM αU hSq γ ρSq := sinrCoNav_nonneg αM αU hh hγ.le hρ.le
  have hpos : 0 < 1 + sinrCoNav αM αU hSq γ ρSq := by linarith
  have hden : 0 < αU ^ 2 * hSq * γ + ρSq := by positivity
  have hcoef : 0 < (αM ^ 2 - αU ^ 2 * (2 ^ RM - 1)) * γ := mul_pos hcond hγ
  rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) hpos, sinrCoNav_def,
    outageThresholdCoNav_def, ← sub_lt_iff_lt_add', lt_div_iff₀ hden, div_lt_iff₀ hcoef]
  have halg : αM ^ 2 * hSq * γ - (2 ^ RM - 1) * (αU ^ 2 * hSq * γ + ρSq) =
      (αM ^ 2 - αU ^ 2 * (2 ^ RM - 1)) * γ * hSq - (2 ^ RM - 1) * ρSq := by ring
  constructor <;> intro h <;> linarith

/-- Equivalence `logb 2 (1 + SINR_{CO,C}) < RU ↔ hSq < ((2 ^ RU - 1) * ρSq) / (αU ^ 2 * γ)`. -/
theorem logb_one_add_sinrCoComm_lt_iff {αU hSq γ ρSq RU : ℝ}
    (hαU : αU ≠ 0) (hh : 0 ≤ hSq) (hγ : 0 < γ) (hρ : 0 < ρSq) :
    Real.logb 2 (1 + sinrCoComm αU hSq γ ρSq) < RU ↔
      hSq < ((2 ^ RU - 1) * ρSq) / (αU ^ 2 * γ) := by
  have hsinr : 0 ≤ sinrCoComm αU hSq γ ρSq := sinrCoComm_nonneg αU hh hγ.le hρ.le
  have hpos : 0 < 1 + sinrCoComm αU hSq γ ρSq := by linarith
  have hcoef : 0 < αU ^ 2 * γ := mul_pos (sq_pos_of_ne_zero hαU) hγ
  rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hpos, sinrCoComm_def,
    ← lt_sub_iff_add_lt', div_lt_iff₀ hρ,
    show αU ^ 2 * hSq * γ = hSq * (αU ^ 2 * γ) by ring, lt_div_iff₀ hcoef]

/-- Equivalence `logb 2 (1 + SINR_{NO,C}) < RU ↔ hSq < ω_{NO,C}` for NO-INAC uni-cast. -/
theorem logb_one_add_sinrNoComm_lt_iff {αM αU hSq γ ρSq RU : ℝ}
    (hh : 0 ≤ hSq) (hγ : 0 < γ) (hρ : 0 < ρSq)
    (hcond : 0 < αU ^ 2 - αM ^ 2 * (2 ^ RU - 1)) :
    Real.logb 2 (1 + sinrNoComm αM αU hSq γ ρSq) < RU ↔
      hSq < outageThresholdNoComm αM αU RU γ ρSq := by
  rw [sinrNoComm_eq_sinrCoNav, outageThresholdNoComm_eq_outageThresholdCoNav]
  exact logb_one_add_sinrCoNav_lt_iff hh hγ hρ hcond

/-- Equivalence `RU < logb 2 (1 + SINR_{NO,C}) ↔ ω_{NO,C} < hSq` for NO-INAC uni-cast. -/
theorem logb_one_add_sinrNoComm_gt_iff {αM αU hSq γ ρSq RU : ℝ}
    (hh : 0 ≤ hSq) (hγ : 0 < γ) (hρ : 0 < ρSq)
    (hcond : 0 < αU ^ 2 - αM ^ 2 * (2 ^ RU - 1)) :
    RU < Real.logb 2 (1 + sinrNoComm αM αU hSq γ ρSq) ↔
      outageThresholdNoComm αM αU RU γ ρSq < hSq := by
  rw [sinrNoComm_eq_sinrCoNav, outageThresholdNoComm_eq_outageThresholdCoNav]
  exact logb_one_add_sinrCoNav_gt_iff hh hγ hρ hcond

/-- Equivalence `logb 2 (1 + SINR_{NO,N}) < RM ↔ hSq < ((2 ^ RM - 1) * ρSq) / (αM ^ 2 * γ)`. -/
theorem logb_one_add_sinrNoNav_lt_iff {αM hSq γ ρSq RM : ℝ}
    (hαM : αM ≠ 0) (hh : 0 ≤ hSq) (hγ : 0 < γ) (hρ : 0 < ρSq) :
    Real.logb 2 (1 + sinrNoNav αM hSq γ ρSq) < RM ↔
      hSq < ((2 ^ RM - 1) * ρSq) / (αM ^ 2 * γ) := by
  rw [sinrNoNav_eq_sinrCoComm]
  exact logb_one_add_sinrCoComm_lt_iff hαM hh hγ hρ

/-! ### Closed-Form Outage Probabilities -/

private lemma measureReal_gaussianReal_singleton_eq_zero (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃)
    (y : ℝ) : (gaussianReal m₃ v₃.toNNReal).real {y} = 0 := by
  have hv_nn : v₃.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hv).ne'
  simpa using measureReal_gaussianReal_eq_cdf_zero_one m₃ hv_nn (le_rfl : y ≤ y)
    Set.Ioo_subset_Icc_self Subset.rfl

private lemma measureReal_gaussianReal_sq_eq_zero (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃) (ω : ℝ) :
    (gaussianReal m₃ v₃.toNNReal).real ((fun x : ℝ => x ^ 2) ⁻¹' {ω}) = 0 := by
  by_cases hω : ω < 0
  · have hemp : ((fun x : ℝ => x ^ 2) ⁻¹' ({ω} : Set ℝ)) = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      linarith [sq_nonneg x]
    rw [hemp, measureReal_empty]
  · push Not at hω
    have hsub : ((fun x : ℝ => x ^ 2) ⁻¹' ({ω} : Set ℝ)) ⊆ ({√ω} : Set ℝ) ∪ {-√ω} := by
      intro x hx; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union] at hx ⊢
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans (Real.sq_sqrt hω).symm)
    have hle := (measureReal_mono (μ := gaussianReal m₃ v₃.toNNReal) hsub).trans
      (measureReal_union_le (μ := gaussianReal m₃ v₃.toNNReal) {√ω} {-√ω})
    rw [measureReal_gaussianReal_singleton_eq_zero m₃ hv (√ω),
      measureReal_gaussianReal_singleton_eq_zero m₃ hv (-√ω), add_zero] at hle
    exact le_antisymm hle measureReal_nonneg

private lemma measureReal_twoStage_eq_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → ℝ} (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃)
    (hH : HasLaw H (gaussianReal m₃ v₃.toNNReal) P) (ω₁ ω₂ : ℝ) :
    P.real {a | H a ^ 2 < ω₁} + P.real {a | ω₁ < H a ^ 2 ∧ H a ^ 2 < ω₂} =
      channelGainSqCdf m₃ v₃ (max ω₁ ω₂) := by
  let μ : Measure ℝ := gaussianReal m₃ v₃.toNNReal
  let S₁ : Set ℝ := (fun x : ℝ => x ^ 2) ⁻¹' Set.Iio ω₁
  let S₂lt : Set ℝ := (fun x : ℝ => x ^ 2) ⁻¹' Set.Ioo ω₁ ω₂
  let S₂le : Set ℝ := (fun x : ℝ => x ^ 2) ⁻¹' Set.Ico ω₁ ω₂
  let Smax : Set ℝ := (fun x : ℝ => x ^ 2) ⁻¹' Set.Iio (max ω₁ ω₂)
  have hmS₁ : MeasurableSet S₁ := measurableSet_Iio.preimage (by fun_prop)
  have hmS₂lt : MeasurableSet S₂lt := measurableSet_Ioo.preimage (by fun_prop)
  have hmS₂le : MeasurableSet S₂le := measurableSet_Ico.preimage (by fun_prop)
  have hp1 : P.real {a | H a ^ 2 < ω₁} = μ.real S₁ := by
    rw [show {a | H a ^ 2 < ω₁} = H ⁻¹' S₁ from rfl, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hH.aemeasurable hmS₁, hH.map_eq, ← measureReal_def]
  have hp2 : P.real {a | ω₁ < H a ^ 2 ∧ H a ^ 2 < ω₂} = μ.real S₂lt := by
    rw [show {a | ω₁ < H a ^ 2 ∧ H a ^ 2 < ω₂} = H ⁻¹' S₂lt from rfl, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hH.aemeasurable hmS₂lt, hH.map_eq, ← measureReal_def]
  have hdisj : Disjoint S₁ S₂le :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ => not_lt.mpr hx₂.1 hx₁
  have hunion : S₁ ∪ S₂le = Smax := by
    ext x; simp only [Set.mem_union, Set.mem_preimage, Set.mem_Iio, Set.mem_Ico, S₁, S₂le, Smax,
      lt_max_iff]
    constructor
    · rintro (h | ⟨_, h⟩) <;> [exact Or.inl h; exact Or.inr h]
    · rintro (h | h)
      · exact Or.inl h
      · by_cases h₁ : x ^ 2 < ω₁ <;> [exact Or.inl h₁; exact Or.inr ⟨not_lt.mp h₁, h⟩]
  have hadd : μ.real S₁ + μ.real S₂le = μ.real Smax := by
    rw [← measureReal_union hdisj hmS₂le, hunion]
  have hS₂_eq : μ.real S₂le = μ.real S₂lt := by
    have hsub : S₂le ⊆ S₂lt ∪ ((fun x : ℝ => x ^ 2) ⁻¹' {ω₁}) := by
      intro x hx; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioo, Set.mem_union,
        Set.mem_singleton_iff, S₂le, S₂lt] at hx ⊢
      rcases eq_or_lt_of_le hx.1 with heq | hlt
      · exact Or.inr heq.symm
      · exact Or.inl ⟨hlt, hx.2⟩
    have hle1 : μ.real S₂le ≤ μ.real S₂lt := by
      have hu := (measureReal_mono (μ := μ) hsub).trans
        (measureReal_union_le (μ := μ) S₂lt ((fun x : ℝ => x ^ 2) ⁻¹' {ω₁}))
      rwa [measureReal_gaussianReal_sq_eq_zero m₃ hv ω₁, add_zero] at hu
    exact le_antisymm hle1 (measureReal_mono fun x hx => ⟨hx.1.le, hx.2⟩)
  rw [hp1, hp2, ← hS₂_eq, hadd]
  exact measureReal_sq_lt_of_hasLaw_gaussianReal m₃ hv
    (⟨aemeasurable_id, Measure.map_id⟩ : HasLaw id μ μ) (max ω₁ ω₂)

/-- Exact closed-form outage probability for CO-INAC multi-cast decoding in terms of
`channelGainSqCdf`. -/
theorem outageProbCoNav_eq_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → ℝ} (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃)
    (hH : HasLaw H (gaussianReal m₃ v₃.toNNReal) P)
    {αM αU RM γ ρSq : ℝ} (hγ : 0 < γ) (hρ : 0 < ρSq)
    (hcond : 0 < αM ^ 2 - αU ^ 2 * (2 ^ RM - 1)) :
    P.real {a | Real.logb 2 (1 + sinrCoNav αM αU (H a ^ 2) γ ρSq) < RM} =
      channelGainSqCdf m₃ v₃ (outageThresholdCoNav αM αU RM γ ρSq) := by
  have heq : {a | Real.logb 2 (1 + sinrCoNav αM αU (H a ^ 2) γ ρSq) < RM} =
      {a | H a ^ 2 < outageThresholdCoNav αM αU RM γ ρSq} := by
    ext a
    exact logb_one_add_sinrCoNav_lt_iff (sq_nonneg (H a)) hγ hρ hcond
  rw [heq]
  exact measureReal_sq_lt_of_hasLaw_gaussianReal m₃ hv hH _

/-- Exact closed-form outage probability for CO-INAC multi-cast decoding in terms of
`TauCeti.Real.erf`. -/
theorem outageProbCoNav_eq_erf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → ℝ} (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃)
    (hH : HasLaw H (gaussianReal m₃ v₃.toNNReal) P)
    {αM αU RM γ ρSq : ℝ} (hγ : 0 < γ) (hρ : 0 < ρSq)
    (hcond : 0 < αM ^ 2 - αU ^ 2 * (2 ^ RM - 1)) :
    P.real {a | Real.logb 2 (1 + sinrCoNav αM αU (H a ^ 2) γ ρSq) < RM} =
      (1 / 2) *
        (TauCeti.Real.erf ((√(outageThresholdCoNav αM αU RM γ ρSq) + m₃) / √(2 * v₃)) -
         TauCeti.Real.erf ((m₃ - √(outageThresholdCoNav αM αU RM γ ρSq)) / √(2 * v₃))) := by
  rw [outageProbCoNav_eq_cdf m₃ hv hH hγ hρ hcond, channelGainSqCdf_def]

/-- Exact closed-form outage probability for CO-INAC uni-cast decoding expressed as the sum of
the multi-cast SIC outage probability and the conditional post-SIC uni-cast outage probability. -/
theorem outageProbCoComm_eq_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → ℝ} (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃)
    (hH : HasLaw H (gaussianReal m₃ v₃.toNNReal) P)
    {αM αU RM RU γ ρSq : ℝ} (hαU : αU ≠ 0) (hγ : 0 < γ) (hρ : 0 < ρSq)
    (hcond : 0 < αM ^ 2 - αU ^ 2 * (2 ^ RM - 1)) :
    P.real {a | Real.logb 2 (1 + sinrCoNav αM αU (H a ^ 2) γ ρSq) < RM} +
      P.real {a | RM < Real.logb 2 (1 + sinrCoNav αM αU (H a ^ 2) γ ρSq) ∧
        Real.logb 2 (1 + sinrCoComm αU (H a ^ 2) γ ρSq) < RU} =
      channelGainSqCdf m₃ v₃ (outageThresholdCoComm αM αU RM RU γ ρSq) := by
  have h1 : {a | Real.logb 2 (1 + sinrCoNav αM αU (H a ^ 2) γ ρSq) < RM} =
      {a | H a ^ 2 < outageThresholdCoNav αM αU RM γ ρSq} := by
    ext a
    exact logb_one_add_sinrCoNav_lt_iff (sq_nonneg (H a)) hγ hρ hcond
  have h2 : {a | RM < Real.logb 2 (1 + sinrCoNav αM αU (H a ^ 2) γ ρSq) ∧
        Real.logb 2 (1 + sinrCoComm αU (H a ^ 2) γ ρSq) < RU} =
      {a | outageThresholdCoNav αM αU RM γ ρSq < H a ^ 2 ∧
        H a ^ 2 < ((2 ^ RU - 1) * ρSq) / (αU ^ 2 * γ)} := by
    ext a
    exact and_congr (logb_one_add_sinrCoNav_gt_iff (sq_nonneg (H a)) hγ hρ hcond)
      (logb_one_add_sinrCoComm_lt_iff hαU (sq_nonneg (H a)) hγ hρ)
  rw [h1, h2, outageThresholdCoComm_def]
  exact measureReal_twoStage_eq_cdf m₃ hv hH _ _

/-- Exact closed-form outage probability for CO-INAC uni-cast decoding expressed as the union of
the first-stage multi-cast outage event and the second-stage uni-cast outage event. -/
theorem outageProbCoComm_union_eq_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → ℝ} (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃)
    (hH : HasLaw H (gaussianReal m₃ v₃.toNNReal) P)
    {αM αU RM RU γ ρSq : ℝ} (hαU : αU ≠ 0) (hγ : 0 < γ) (hρ : 0 < ρSq)
    (hcond : 0 < αM ^ 2 - αU ^ 2 * (2 ^ RM - 1)) :
    P.real ({a | Real.logb 2 (1 + sinrCoNav αM αU (H a ^ 2) γ ρSq) < RM} ∪
      {a | RM ≤ Real.logb 2 (1 + sinrCoNav αM αU (H a ^ 2) γ ρSq) ∧
        Real.logb 2 (1 + sinrCoComm αU (H a ^ 2) γ ρSq) < RU}) =
      channelGainSqCdf m₃ v₃ (outageThresholdCoComm αM αU RM RU γ ρSq) := by
  have heq : ({a | Real.logb 2 (1 + sinrCoNav αM αU (H a ^ 2) γ ρSq) < RM} ∪
      {a | RM ≤ Real.logb 2 (1 + sinrCoNav αM αU (H a ^ 2) γ ρSq) ∧
        Real.logb 2 (1 + sinrCoComm αU (H a ^ 2) γ ρSq) < RU}) =
      {a | H a ^ 2 < outageThresholdCoComm αM αU RM RU γ ρSq} := by
    ext a
    have hlt1 := logb_one_add_sinrCoNav_lt_iff (sq_nonneg (H a)) hγ hρ hcond
    have hlt2 := logb_one_add_sinrCoComm_lt_iff (RU := RU) hαU (sq_nonneg (H a)) hγ hρ
    rw [outageThresholdCoComm_def]
    simp only [Set.mem_union, Set.mem_ofPred_eq, lt_max_iff]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact Or.inl (hlt1.mp h)
      · exact Or.inr (hlt2.mp h)
    · rintro (h | h)
      · exact Or.inl (hlt1.mpr h)
      · by_cases hm : Real.logb 2 (1 + sinrCoNav αM αU (H a ^ 2) γ ρSq) < RM
        · exact Or.inl hm
        · exact Or.inr ⟨not_lt.mp hm, hlt2.mpr h⟩
  rw [heq]
  exact measureReal_sq_lt_of_hasLaw_gaussianReal m₃ hv hH _

/-- Exact `erf` closed-form outage probability for CO-INAC uni-cast decoding. -/
theorem outageProbCoComm_eq_erf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → ℝ} (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃)
    (hH : HasLaw H (gaussianReal m₃ v₃.toNNReal) P)
    {αM αU RM RU γ ρSq : ℝ} (hαU : αU ≠ 0) (hγ : 0 < γ) (hρ : 0 < ρSq)
    (hcond : 0 < αM ^ 2 - αU ^ 2 * (2 ^ RM - 1)) :
    P.real {a | Real.logb 2 (1 + sinrCoNav αM αU (H a ^ 2) γ ρSq) < RM} +
      P.real {a | RM < Real.logb 2 (1 + sinrCoNav αM αU (H a ^ 2) γ ρSq) ∧
        Real.logb 2 (1 + sinrCoComm αU (H a ^ 2) γ ρSq) < RU} =
      (1 / 2) *
        (TauCeti.Real.erf ((m₃ + √(outageThresholdCoComm αM αU RM RU γ ρSq)) / √(2 * v₃)) -
         TauCeti.Real.erf ((m₃ - √(outageThresholdCoComm αM αU RM RU γ ρSq)) / √(2 * v₃))) := by
  rw [outageProbCoComm_eq_cdf m₃ hv hH hαU hγ hρ hcond, channelGainSqCdf_def, add_comm m₃]

/-- Exact closed-form outage probability for NO-INAC uni-cast decoding (repaired with
`m₃ - √ω_{NO,C}` in the second `erf` argument). -/
theorem outageProbNoComm_eq_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → ℝ} (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃)
    (hH : HasLaw H (gaussianReal m₃ v₃.toNNReal) P)
    {αM αU RU γ ρSq : ℝ} (hγ : 0 < γ) (hρ : 0 < ρSq)
    (hcond : 0 < αU ^ 2 - αM ^ 2 * (2 ^ RU - 1)) :
    P.real {a | Real.logb 2 (1 + sinrNoComm αM αU (H a ^ 2) γ ρSq) < RU} =
      channelGainSqCdf m₃ v₃ (outageThresholdNoComm αM αU RU γ ρSq) := by
  simp_rw [sinrNoComm_eq_sinrCoNav, outageThresholdNoComm_eq_outageThresholdCoNav]
  exact outageProbCoNav_eq_cdf m₃ hv hH hγ hρ hcond

/-- Exact `erf` formula for NO-INAC uni-cast outage probability (with `- √ω_{NO,C}`). -/
theorem outageProbNoComm_eq_erf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → ℝ} (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃)
    (hH : HasLaw H (gaussianReal m₃ v₃.toNNReal) P)
    {αM αU RU γ ρSq : ℝ} (hγ : 0 < γ) (hρ : 0 < ρSq)
    (hcond : 0 < αU ^ 2 - αM ^ 2 * (2 ^ RU - 1)) :
    P.real {a | Real.logb 2 (1 + sinrNoComm αM αU (H a ^ 2) γ ρSq) < RU} =
      (1 / 2) *
        (TauCeti.Real.erf ((m₃ + √(outageThresholdNoComm αM αU RU γ ρSq)) / √(2 * v₃)) -
         TauCeti.Real.erf ((m₃ - √(outageThresholdNoComm αM αU RU γ ρSq)) / √(2 * v₃))) := by
  rw [outageProbNoComm_eq_cdf m₃ hv hH hγ hρ hcond, channelGainSqCdf_def, add_comm m₃]

/-- Exact closed-form outage probability for NO-INAC multi-cast decoding in terms of
`channelGainSqCdf`. -/
theorem outageProbNoNav_eq_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → ℝ} (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃)
    (hH : HasLaw H (gaussianReal m₃ v₃.toNNReal) P)
    {αM αU RM RU γ ρSq : ℝ} (hαM : αM ≠ 0) (hγ : 0 < γ) (hρ : 0 < ρSq)
    (hcond : 0 < αU ^ 2 - αM ^ 2 * (2 ^ RU - 1)) :
    P.real {a | Real.logb 2 (1 + sinrNoComm αM αU (H a ^ 2) γ ρSq) < RU} +
      P.real {a | RU < Real.logb 2 (1 + sinrNoComm αM αU (H a ^ 2) γ ρSq) ∧
        Real.logb 2 (1 + sinrNoNav αM (H a ^ 2) γ ρSq) < RM} =
      channelGainSqCdf m₃ v₃ (outageThresholdNoNav αM αU RM RU γ ρSq) := by
  simp_rw [sinrNoComm_eq_sinrCoNav, sinrNoNav_eq_sinrCoComm,
    outageThresholdNoNav_eq_outageThresholdCoComm]
  exact outageProbCoComm_eq_cdf m₃ hv hH hαM hγ hρ hcond

/-- Exact closed-form outage probability for NO-INAC multi-cast decoding expressed as the union
of the first-stage uni-cast outage event and the second-stage multi-cast outage event. -/
theorem outageProbNoNav_union_eq_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → ℝ} (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃)
    (hH : HasLaw H (gaussianReal m₃ v₃.toNNReal) P)
    {αM αU RM RU γ ρSq : ℝ} (hαM : αM ≠ 0) (hγ : 0 < γ) (hρ : 0 < ρSq)
    (hcond : 0 < αU ^ 2 - αM ^ 2 * (2 ^ RU - 1)) :
    P.real ({a | Real.logb 2 (1 + sinrNoComm αM αU (H a ^ 2) γ ρSq) < RU} ∪
      {a | RU ≤ Real.logb 2 (1 + sinrNoComm αM αU (H a ^ 2) γ ρSq) ∧
        Real.logb 2 (1 + sinrNoNav αM (H a ^ 2) γ ρSq) < RM}) =
      channelGainSqCdf m₃ v₃ (outageThresholdNoNav αM αU RM RU γ ρSq) := by
  simp_rw [sinrNoComm_eq_sinrCoNav, sinrNoNav_eq_sinrCoComm,
    outageThresholdNoNav_eq_outageThresholdCoComm]
  exact outageProbCoComm_union_eq_cdf m₃ hv hH hαM hγ hρ hcond

/-- Exact `erf` formula for NO-INAC multi-cast outage probability. -/
theorem outageProbNoNav_eq_erf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → ℝ} (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃)
    (hH : HasLaw H (gaussianReal m₃ v₃.toNNReal) P)
    {αM αU RM RU γ ρSq : ℝ} (hαM : αM ≠ 0) (hγ : 0 < γ) (hρ : 0 < ρSq)
    (hcond : 0 < αU ^ 2 - αM ^ 2 * (2 ^ RU - 1)) :
    P.real {a | Real.logb 2 (1 + sinrNoComm αM αU (H a ^ 2) γ ρSq) < RU} +
      P.real {a | RU < Real.logb 2 (1 + sinrNoComm αM αU (H a ^ 2) γ ρSq) ∧
        Real.logb 2 (1 + sinrNoNav αM (H a ^ 2) γ ρSq) < RM} =
      (1 / 2) *
        (TauCeti.Real.erf ((m₃ + √(outageThresholdNoNav αM αU RM RU γ ρSq)) / √(2 * v₃)) -
         TauCeti.Real.erf ((m₃ - √(outageThresholdNoNav αM αU RM RU γ ρSq)) / √(2 * v₃))) := by
  rw [outageProbNoNav_eq_cdf m₃ hv hH hαM hγ hρ hcond, channelGainSqCdf_def, add_comm m₃]

/-! ### Convergent Binomial Outage Series and Finite-Truncation Bound -/

/-- Convergent infinite binomial series for the CO-INAC multi-cast outage probability. -/
theorem hasSum_outageProbCoNav {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → ℝ} (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃)
    (hH : HasLaw H (gaussianReal m₃ v₃.toNNReal) P)
    {αM αU RM γ ρSq : ℝ} (hRM : 0 ≤ RM) (hγ : 0 < γ) (hρ : 0 < ρSq)
    (hcond : 0 < αM ^ 2 - αU ^ 2 * (2 ^ RM - 1)) :
    HasSum (outageSeriesTerm m₃ v₃ (outageThresholdCoNav αM αU RM γ ρSq))
      (P.real {a | Real.logb 2 (1 + sinrCoNav αM αU (H a ^ 2) γ ρSq) < RM}) := by
  rw [outageProbCoNav_eq_cdf m₃ hv hH hγ hρ hcond]
  exact hasSum_channelGainSqCdf m₃ hv (outageThresholdCoNav_nonneg hRM hγ hρ.le hcond)

/-- Convergent infinite binomial series for the CO-INAC uni-cast outage probability. -/
theorem hasSum_outageProbCoComm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → ℝ} (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃)
    (hH : HasLaw H (gaussianReal m₃ v₃.toNNReal) P)
    {αM αU RM RU γ ρSq : ℝ} (hαU : αU ≠ 0) (hRM : 0 ≤ RM)
    (hγ : 0 < γ) (hρ : 0 < ρSq) (hcond : 0 < αM ^ 2 - αU ^ 2 * (2 ^ RM - 1)) :
    HasSum (outageSeriesTerm m₃ v₃ (outageThresholdCoComm αM αU RM RU γ ρSq))
      (P.real {a | Real.logb 2 (1 + sinrCoNav αM αU (H a ^ 2) γ ρSq) < RM} +
        P.real {a | RM < Real.logb 2 (1 + sinrCoNav αM αU (H a ^ 2) γ ρSq) ∧
          Real.logb 2 (1 + sinrCoComm αU (H a ^ 2) γ ρSq) < RU}) := by
  rw [outageProbCoComm_eq_cdf m₃ hv hH hαU hγ hρ hcond]
  exact hasSum_channelGainSqCdf m₃ hv (outageThresholdCoComm_nonneg hRM hγ hρ.le hcond)

/-- Convergent infinite binomial series for the NO-INAC uni-cast outage probability. -/
theorem hasSum_outageProbNoComm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → ℝ} (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃)
    (hH : HasLaw H (gaussianReal m₃ v₃.toNNReal) P)
    {αM αU RU γ ρSq : ℝ} (hRU : 0 ≤ RU) (hγ : 0 < γ) (hρ : 0 < ρSq)
    (hcond : 0 < αU ^ 2 - αM ^ 2 * (2 ^ RU - 1)) :
    HasSum (outageSeriesTerm m₃ v₃ (outageThresholdNoComm αM αU RU γ ρSq))
      (P.real {a | Real.logb 2 (1 + sinrNoComm αM αU (H a ^ 2) γ ρSq) < RU}) := by
  rw [outageProbNoComm_eq_cdf m₃ hv hH hγ hρ hcond]
  exact hasSum_channelGainSqCdf m₃ hv (outageThresholdNoComm_nonneg hRU hγ hρ.le hcond)

/-- Convergent infinite binomial series for the NO-INAC multi-cast outage probability. -/
theorem hasSum_outageProbNoNav {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → ℝ} (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃)
    (hH : HasLaw H (gaussianReal m₃ v₃.toNNReal) P)
    {αM αU RM RU γ ρSq : ℝ} (hαM : αM ≠ 0) (hRU : 0 ≤ RU)
    (hγ : 0 < γ) (hρ : 0 < ρSq) (hcond : 0 < αU ^ 2 - αM ^ 2 * (2 ^ RU - 1)) :
    HasSum (outageSeriesTerm m₃ v₃ (outageThresholdNoNav αM αU RM RU γ ρSq))
      (P.real {a | Real.logb 2 (1 + sinrNoComm αM αU (H a ^ 2) γ ρSq) < RU} +
        P.real {a | RU < Real.logb 2 (1 + sinrNoComm αM αU (H a ^ 2) γ ρSq) ∧
          Real.logb 2 (1 + sinrNoNav αM (H a ^ 2) γ ρSq) < RM}) := by
  rw [outageProbNoNav_eq_cdf m₃ hv hH hαM hγ hρ hcond]
  exact hasSum_channelGainSqCdf m₃ hv (outageThresholdNoNav_nonneg hRU hγ hρ.le hcond)

/-- Finite-truncation error bound for the alternating Maclaurin series of `TauCeti.Real.erf z`
on `0 ≤ z ≤ 1`. -/
theorem abs_erf_sub_sum_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (N : ℕ) :
    |TauCeti.Real.erf z -
        (2 / √Real.pi) * ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * z ^ (2 * n + 1) /
          ((n ! : ℝ) * (2 * n + 1))| ≤
      (2 / √Real.pi) * (z ^ (2 * N + 1) / ((N ! : ℝ) * (2 * N + 1))) := by
  let f : ℕ → ℝ := fun n => z ^ (2 * n + 1) / ((n ! : ℝ) * (2 * n + 1))
  have hfa : Antitone f := by
    refine antitone_nat_of_succ_le fun n => ?_
    have hz2 : z ^ 2 ≤ 1 := by nlinarith
    have hnum : z ^ (2 * (n + 1) + 1) ≤ z ^ (2 * n + 1) := by
      calc z ^ (2 * (n + 1) + 1) = z ^ (2 * n + 1) * z ^ 2 := by ring
        _ ≤ z ^ (2 * n + 1) * 1 := by gcongr
        _ = z ^ (2 * n + 1) := mul_one _
    have hfac : (n ! : ℝ) ≤ ((n + 1)! : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ n))
    have hden : (n ! : ℝ) * (2 * n + 1) ≤ ((n + 1)! : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) + 1) := by
      have h1 : (2 * (n : ℝ) + 1) ≤ 2 * ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      exact mul_le_mul hfac h1 (by positivity) (by positivity)
    exact div_le_div₀ (pow_nonneg hz0 _) hnum (by positivity) hden
  have hfs : Summable f := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (Real.summable_pow_div_factorial 1)
    have hz_le : z ^ (2 * n + 1) ≤ (1 : ℝ) ^ n := by rw [one_pow]; exact pow_le_one₀ hz0 hz1
    have hden : (n ! : ℝ) * 1 ≤ (n ! : ℝ) * (2 * n + 1) := by
      gcongr; linarith [n.cast_nonneg (α := ℝ)]
    rw [mul_one] at hden
    exact div_le_div₀ (by positivity) hz_le (by positivity) hden
  have hbnd := alternating_series_error_bound f hfa hfs N
  have herf : TauCeti.Real.erf z = (2 / √Real.pi) * ∑' n : ℕ, (-1 : ℝ) ^ n * f n := by
    rw [← (hasSum_erf z).tsum_eq, ← tsum_mul_left]
    exact tsum_congr fun n => by simp only [f]; ring
  have hsum : (2 / √Real.pi) * ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * z ^ (2 * n + 1) /
      ((n ! : ℝ) * (2 * n + 1)) =
      (2 / √Real.pi) * ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * f n := by
    congr 1; exact Finset.sum_congr rfl fun n _ => by simp only [f]; ring
  rw [herf, hsum, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / √Real.pi)]
  exact mul_le_mul_of_nonneg_left hbnd (by positivity)

/-- Uniform `z`-independent finite-truncation bound for `TauCeti.Real.erf z` on `0 ≤ z ≤ 1`. -/
theorem abs_erf_sub_sum_le_const {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (N : ℕ) :
    |TauCeti.Real.erf z -
        (2 / √Real.pi) * ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * z ^ (2 * n + 1) /
          ((n ! : ℝ) * (2 * n + 1))| ≤
      (2 / √Real.pi) / ((N ! : ℝ) * (2 * N + 1)) := by
  refine (abs_erf_sub_sum_le hz0 hz1 N).trans ?_
  have hzN : z ^ (2 * N + 1) ≤ 1 := pow_le_one₀ hz0 hz1
  calc (2 / √Real.pi) * (z ^ (2 * N + 1) / ((N ! : ℝ) * (2 * N + 1)))
      ≤ (2 / √Real.pi) * (1 / ((N ! : ℝ) * (2 * N + 1))) := by gcongr
    _ = (2 / √Real.pi) / ((N ! : ℝ) * (2 * N + 1)) := by ring

/-! ### High-SNR Diversity Order and Strong-LoS Asymptotic Behavior -/

/-- Exact high-SNR diversity order limit for `channelGainSqCdf`:
`- lim_{snr → ∞} log(channelGainSqCdf m₃ v₃ (c / snr)) / log snr = 1 / 2`. -/
theorem tendsto_neg_log_channelGainSqCdf_div_log (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun snr : ℝ => -Real.log (channelGainSqCdf m₃ v₃ (c / snr)) / Real.log snr)
      atTop (𝓝 (1 / 2)) := by
  set L : ℝ := √(2 / (Real.pi * v₃)) * Real.exp (-m₃ ^ 2 / (2 * v₃))
  have hL : 0 < L := by positivity
  have hdiv : Tendsto (fun snr : ℝ => c / snr) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop tendsto_id)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr; exact div_pos hc hsnr)
  have hq := (tendsto_channelGainSqCdf_div_sqrt_nhdsWithin_zero m₃ hv).comp hdiv
  have hlogq := (Real.continuousAt_log hL.ne').tendsto.comp hq
  have hfrac :=
    (hlogq.add (tendsto_const_nhds (x := Real.log (√c)))).div_atTop Real.tendsto_log_atTop
  have hmain : Tendsto (fun snr : ℝ =>
      1 / 2 - (Real.log (channelGainSqCdf m₃ v₃ (c / snr) / √(c / snr)) + Real.log (√c)) /
        Real.log snr) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.sub hfrac
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with snr hsnr1
  have hsnr : 0 < snr := lt_trans zero_lt_one hsnr1
  have hcsnr : 0 < c / snr := div_pos hc hsnr
  have hcdf_pos : 0 < channelGainSqCdf m₃ v₃ (c / snr) := channelGainSqCdf_pos m₃ hv hcsnr
  have hsqrt_csnr : 0 < √(c / snr) := Real.sqrt_pos.2 hcsnr
  have hsqrt_c : 0 < √c := Real.sqrt_pos.2 hc
  have hsqrt_snr : 0 < √snr := Real.sqrt_pos.2 hsnr
  set q : ℝ := channelGainSqCdf m₃ v₃ (c / snr) / √(c / snr)
  have hq_pos : 0 < q := div_pos hcdf_pos hsqrt_csnr
  have hcdf_eq : channelGainSqCdf m₃ v₃ (c / snr) = (q * √c) / √snr := by
    dsimp only [q]; rw [Real.sqrt_div hc.le snr]; field_simp
  rw [hcdf_eq, Real.log_div (by positivity) hsqrt_snr.ne',
    Real.log_mul hq_pos.ne' hsqrt_c.ne', Real.log_sqrt hsnr.le]
  have hlog_ne : Real.log snr ≠ 0 := (Real.log_pos hsnr1).ne'
  field_simp; ring

/-- High-SNR diversity order of CO-INAC multi-cast decoding equals `1 / 2`. -/
theorem tendsto_diversityOrder_coNav {m₃ v₃ αM αU RM γ₀ : ℝ}
    (hv : 0 < v₃) (hRM : 0 < RM) (hγ₀ : 0 < γ₀)
    (hcond : 0 < αM ^ 2 - αU ^ 2 * (2 ^ RM - 1)) :
    Tendsto (fun snr : ℝ =>
        -Real.log (channelGainSqCdf m₃ v₃ (outageThresholdCoNav αM αU RM (γ₀ * snr) 1)) /
          Real.log snr)
      atTop (𝓝 (1 / 2)) := by
  set c : ℝ := (2 ^ RM - 1) / ((αM ^ 2 - αU ^ 2 * (2 ^ RM - 1)) * γ₀)
  have hε : 0 < (2 : ℝ) ^ RM - 1 := rpow_two_sub_one_pos hRM
  have hc : 0 < c := by positivity
  refine (tendsto_neg_log_channelGainSqCdf_div_log m₃ hv hc).congr fun snr => ?_
  rw [show outageThresholdCoNav αM αU RM (γ₀ * snr) 1 = c / snr by
    rw [outageThresholdCoNav_def, mul_one, ← mul_assoc, ← div_div]]

/-- High-SNR diversity order of CO-INAC uni-cast decoding equals `1 / 2`. -/
theorem tendsto_diversityOrder_coComm {m₃ v₃ αM αU RM RU γ₀ : ℝ}
    (hv : 0 < v₃) (hαU : αU ≠ 0) (hRM : 0 < RM) (hγ₀ : 0 < γ₀)
    (hcond : 0 < αM ^ 2 - αU ^ 2 * (2 ^ RM - 1)) :
    Tendsto (fun snr : ℝ =>
        -Real.log (channelGainSqCdf m₃ v₃ (outageThresholdCoComm αM αU RM RU (γ₀ * snr) 1)) /
          Real.log snr)
      atTop (𝓝 (1 / 2)) := by
  set c₁ : ℝ := (2 ^ RM - 1) / ((αM ^ 2 - αU ^ 2 * (2 ^ RM - 1)) * γ₀)
  set c₂ : ℝ := (2 ^ RU - 1) / (αU ^ 2 * γ₀)
  have hεM : 0 < (2 : ℝ) ^ RM - 1 := rpow_two_sub_one_pos hRM
  have hαU2 : 0 < αU ^ 2 := sq_pos_of_ne_zero hαU
  have hc : 0 < max c₁ c₂ := lt_max_of_lt_left (by positivity)
  refine (tendsto_neg_log_channelGainSqCdf_div_log m₃ hv hc).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
  have hrew : outageThresholdCoComm αM αU RM RU (γ₀ * snr) 1 = max c₁ c₂ / snr := by
    rw [outageThresholdCoComm_def, outageThresholdCoNav_def,
      div_eq_mul_inv (max c₁ c₂) snr, max_mul_of_nonneg _ _ (inv_nonneg.mpr hsnr.le)]
    congr 1 <;> rw [mul_one, ← mul_assoc, ← div_div, div_eq_mul_inv]
  rw [hrew]

/-- High-SNR diversity order of NO-INAC uni-cast decoding equals `1 / 2`. -/
theorem tendsto_diversityOrder_noComm {m₃ v₃ αM αU RU γ₀ : ℝ}
    (hv : 0 < v₃) (hRU : 0 < RU) (hγ₀ : 0 < γ₀)
    (hcond : 0 < αU ^ 2 - αM ^ 2 * (2 ^ RU - 1)) :
    Tendsto (fun snr : ℝ =>
        -Real.log (channelGainSqCdf m₃ v₃ (outageThresholdNoComm αM αU RU (γ₀ * snr) 1)) /
          Real.log snr)
      atTop (𝓝 (1 / 2)) := by
  simp_rw [outageThresholdNoComm_eq_outageThresholdCoNav]
  exact tendsto_diversityOrder_coNav hv hRU hγ₀ hcond

/-- High-SNR diversity order of NO-INAC multi-cast decoding equals `1 / 2`. -/
theorem tendsto_diversityOrder_noNav {m₃ v₃ αM αU RM RU γ₀ : ℝ}
    (hv : 0 < v₃) (hαM : αM ≠ 0) (hRU : 0 < RU) (hγ₀ : 0 < γ₀)
    (hcond : 0 < αU ^ 2 - αM ^ 2 * (2 ^ RU - 1)) :
    Tendsto (fun snr : ℝ =>
        -Real.log (channelGainSqCdf m₃ v₃ (outageThresholdNoNav αM αU RM RU (γ₀ * snr) 1)) /
          Real.log snr)
      atTop (𝓝 (1 / 2)) := by
  simp_rw [outageThresholdNoNav_eq_outageThresholdCoComm]
  exact tendsto_diversityOrder_coComm hv hαM hRU hγ₀ hcond

private lemma risEffectiveMean_eq_sum_mul {L : ℕ} (β : Fin L → ℝ) (m₁ m₂ : ℝ) :
    risEffectiveMean β m₁ m₂ = (∑ l : Fin L, β l) * m₁ * m₂ := by
  rw [risEffectiveMean_def, Finset.sum_mul, Finset.sum_mul]

private lemma risEffectiveVar_eq_sum_mul {L : ℕ} (β : Fin L → ℝ) (m₁ m₂ v₁ v₂ : ℝ) :
    risEffectiveVar β m₁ m₂ v₁ v₂ =
      (∑ l : Fin L, β l ^ 2) * (m₁ ^ 2 * v₂ + m₂ ^ 2 * v₁ + v₁ * v₂) := by
  rw [risEffectiveVar_def, Finset.sum_mul]

/-- Strong-LoS limit (`K_r → ∞`) of the cascaded RIS effective amplitude mean `m₃`:
`risEffectiveMean β (ricianEnvelopeMean Kr) m₂ → risEffectiveMean β 1 m₂`. -/
theorem tendsto_risEffectiveMean_strongLoS {L : ℕ} (β : Fin L → ℝ) (m₂ : ℝ) :
    Tendsto (fun Kr : ℝ => risEffectiveMean β (ricianEnvelopeMean Kr) m₂)
      atTop (𝓝 (risEffectiveMean β 1 m₂)) := by
  simp_rw [risEffectiveMean_eq_sum_mul]
  exact (tendsto_const_nhds.mul tendsto_ricianEnvelopeMean_atTop).mul tendsto_const_nhds

/-- Uniform-amplitude strong-LoS specialization: for `β = fun _ : Fin L => 1`,
`risEffectiveMean (fun _ => 1) (ricianEnvelopeMean Kr) m₂ → (L : ℝ) * m₂` as `K_r → ∞`. -/
theorem tendsto_risEffectiveMean_strongLoS_unit (L : ℕ) (m₂ : ℝ) :
    Tendsto (fun Kr : ℝ => risEffectiveMean (fun _ : Fin L => 1) (ricianEnvelopeMean Kr) m₂)
      atTop (𝓝 ((L : ℝ) * m₂)) := by
  simpa using tendsto_risEffectiveMean_strongLoS (fun _ : Fin L => (1 : ℝ)) m₂

/-- Strong-LoS limit (`K_r → ∞`) of the cascaded RIS effective amplitude variance `v₃`. -/
theorem tendsto_risEffectiveVar_strongLoS {L : ℕ} (β : Fin L → ℝ) (m₂ v₂ : ℝ) :
    Tendsto (fun Kr : ℝ =>
        risEffectiveVar β (ricianEnvelopeMean Kr) m₂ (ricianEnvelopeVar Kr) v₂)
      atTop (𝓝 (risEffectiveVar β 1 m₂ 0 v₂)) := by
  simp_rw [risEffectiveVar_eq_sum_mul]
  have h1 := (tendsto_ricianEnvelopeMean_atTop.pow 2).mul (tendsto_const_nhds (x := v₂))
  have h2 := (tendsto_const_nhds (x := m₂ ^ 2)).mul tendsto_ricianEnvelopeVar_atTop
  have h3 := tendsto_ricianEnvelopeVar_atTop.mul (tendsto_const_nhds (x := v₂))
  simpa using tendsto_const_nhds.mul ((h1.add h2).add h3)

/-- Strong-LoS limit (`K_r → ∞`) of `channelGainSqCdf` at threshold `ω` whenever the limiting
RIS-user variance `risEffectiveVar β 1 m₂ 0 v₂` is strictly positive. -/
theorem tendsto_channelGainSqCdf_strongLoS {L : ℕ} (β : Fin L → ℝ) {m₂ v₂ : ℝ}
    (hv₂ : 0 < risEffectiveVar β 1 m₂ 0 v₂) (ω : ℝ) :
    Tendsto (fun Kr : ℝ =>
        channelGainSqCdf (risEffectiveMean β (ricianEnvelopeMean Kr) m₂)
          (risEffectiveVar β (ricianEnvelopeMean Kr) m₂ (ricianEnvelopeVar Kr) v₂) ω)
      atTop (𝓝 (channelGainSqCdf (risEffectiveMean β 1 m₂) (risEffectiveVar β 1 m₂ 0 v₂) ω)) := by
  simp_rw [channelGainSqCdf_def]
  have hm := tendsto_risEffectiveMean_strongLoS β m₂
  have hv := tendsto_risEffectiveVar_strongLoS β m₂ v₂
  have hden := ((tendsto_const_nhds (x := (2 : ℝ))).mul hv).sqrt
  have hden_ne : √(2 * risEffectiveVar β 1 m₂ 0 v₂) ≠ 0 := by positivity
  have herf1 := TauCeti.Real.continuous_erf.continuousAt.tendsto.comp
    (((tendsto_const_nhds (x := √ω)).add hm).div hden hden_ne)
  have herf2 := TauCeti.Real.continuous_erf.continuousAt.tendsto.comp
    ((hm.sub (tendsto_const_nhds (x := √ω))).div hden hden_ne)
  exact tendsto_const_nhds.mul (herf1.sub herf2)

/-- Strong-LoS diversity order persistence: when `0 < risEffectiveVar β 1 m₂ 0 v₂`, for
sufficiently large `K_r`, the effective variance remains strictly positive and the high-SNR
diversity order remains `1 / 2`. -/
theorem eventually_diversityOrder_strongLoS {L : ℕ} (β : Fin L → ℝ) {m₂ v₂ c : ℝ}
    (hv₂ : 0 < risEffectiveVar β 1 m₂ 0 v₂) (hc : 0 < c) :
    ∀ᶠ Kr : ℝ in atTop,
      Tendsto (fun snr : ℝ =>
          -Real.log (channelGainSqCdf (risEffectiveMean β (ricianEnvelopeMean Kr) m₂)
            (risEffectiveVar β (ricianEnvelopeMean Kr) m₂ (ricianEnvelopeVar Kr) v₂)
            (c / snr)) / Real.log snr)
        atTop (𝓝 (1 / 2)) := by
  filter_upwards [(tendsto_risEffectiveVar_strongLoS β m₂ v₂).eventually (lt_mem_nhds hv₂)]
    with Kr hKr
  exact tendsto_neg_log_channelGainSqCdf_div_log _ hKr hc

end Papers.arxiv_2305_09328
