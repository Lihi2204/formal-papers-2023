module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longfei Gao, Kevin Harms, "Half precision
   wave simulation", arXiv:2310.00236, https://arxiv.org/abs/2310.00236. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.IEEEFormat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# IEEE-754 Floating-Point Formats, Normal Rounding, and Dynamic Range

This module formalizes the IEEE-754 binary floating-point background and dynamic-range analysis
from Section 2 and Section 5 of *Half precision wave simulation* (Longfei Gao and Kevin Harms,
`arXiv:2310.00236`), built directly on `PaperLib.NumericalAnalysis.FloatingPoint.IEEEFormat`.
All theorems are proved under standard Lean axioms.

## Main declarations

- **Format table parameters and 5-significant-figure bounds**:
  `Papers.arxiv_2310_00236.tblFormats_bitWidths`,
  `Papers.arxiv_2310_00236.fp16_unitRoundoff_eq`,
  `Papers.arxiv_2310_00236.fp16_largestFinite_eq`,
  `Papers.arxiv_2310_00236.fp16_smallestNormal_eq`,
  `Papers.arxiv_2310_00236.fp16_smallestSubnormal_eq`,
  `Papers.arxiv_2310_00236.fp16_unitRoundoff_table_bound`,
  `Papers.arxiv_2310_00236.fp16_smallestNormal_table_bound`,
  `Papers.arxiv_2310_00236.fp16_smallestSubnormal_table_bound`,
  `Papers.arxiv_2310_00236.fp32_unitRoundoff_table_bound`,
  `Papers.arxiv_2310_00236.fp32_largestFinite_table_bound`,
  `Papers.arxiv_2310_00236.fp32_smallestNormal_table_bound`,
  `Papers.arxiv_2310_00236.fp32_smallestSubnormal_table_bound`,
  `Papers.arxiv_2310_00236.fp64_unitRoundoff_table_bound`,
  `Papers.arxiv_2310_00236.fp64_largestFinite_table_bound`,
  `Papers.arxiv_2310_00236.fp64_smallestNormal_table_bound`,
  `Papers.arxiv_2310_00236.fp64_smallestSubnormal_table_bound`,
  `Papers.arxiv_2310_00236.tblFormats_bounds`.
- **IEEE-754 normal rounding and binary16 dynamic range**:
  `Papers.arxiv_2310_00236.ieee_normal_round_relError`,
  `Papers.arxiv_2310_00236.exists_ieee_normal_round_witness`,
  `Papers.arxiv_2310_00236.ieee_normal_add_relError`,
  `Papers.arxiv_2310_00236.ieee_normal_sub_relError`,
  `Papers.arxiv_2310_00236.ieee_normal_mul_relError`,
  `Papers.arxiv_2310_00236.div_ne_zero_of_smallestNormal_le`,
  `Papers.arxiv_2310_00236.ieee_normal_div_relError`,
  `Papers.arxiv_2310_00236.exists_ieee_normal_ops_witness`,
  `Papers.arxiv_2310_00236.binary16_nonzero_range_bounds`,
  `Papers.arxiv_2310_00236.binary16_rnBinade_isFiniteBinaryFloat`,
  `Papers.arxiv_2310_00236.binary16_rnBinade_eleven_isFiniteBinaryFloat`,
  `Papers.arxiv_2310_00236.binary16_max_isFiniteBinaryFloat`,
  `Papers.arxiv_2310_00236.binary16_max_add_one_not_isFiniteBinaryFloat`,
  `Papers.arxiv_2310_00236.binary16_half_smallestSubnormal_not_isFiniteBinaryFloat`.
- **SI water overflow and unit-scaled acoustic baseline parameters**:
  `Papers.arxiv_2310_00236.siWaterDensity`,
  `Papers.arxiv_2310_00236.siWaterWaveSpeed`,
  `Papers.arxiv_2310_00236.siWaterBulkModulus`,
  `Papers.arxiv_2310_00236.siWaterBulkModulus_eq`,
  `Papers.arxiv_2310_00236.siWaterDensity_isFiniteBinaryFloat`,
  `Papers.arxiv_2310_00236.siWaterWaveSpeed_isFiniteBinaryFloat`,
  `Papers.arxiv_2310_00236.largestFinite_lt_siWaterBulkModulus`,
  `Papers.arxiv_2310_00236.not_isFiniteBinaryFloat_siWaterBulkModulus`,
  `Papers.arxiv_2310_00236.baselineDensity`,
  `Papers.arxiv_2310_00236.baselineWaveSpeed`,
  `Papers.arxiv_2310_00236.baselineDx`,
  `Papers.arxiv_2310_00236.baselineDt`,
  `Papers.arxiv_2310_00236.baselineParameters_in_normal_range`,
  `Papers.arxiv_2310_00236.baselineParameters_rnBinade_normal`,
  `Papers.arxiv_2310_00236.baselineParameters_rnBinade_relError`.

## Source correspondence

- `main.tex`:
  - Section 2, Table 1 (`tbl_formats`, lines 337-370): `tblFormats_bitWidths`, `tblFormats_bounds`,
    and format-specific exact and 5-significant-figure enclosure theorems.
  - Section 2, IEEE-754 normal rounding property (lines 329-335): `ieee_normal_round_relError`
    and its `+`, `-`, `*`, `/` specializations; `binary16_nonzero_range_bounds`,
    `binary16_rnBinade_isFiniteBinaryFloat`, and tightness witnesses.
  - Section 3, baseline acoustic configuration (lines 443-447): `baselineDensity`,
    `baselineWaveSpeed`, `baselineDx`, `baselineDt`, `baselineParameters_in_normal_range`,
    `baselineParameters_rnBinade_normal`.
  - Section 5, Range discussion (lines 994-1000): `siWaterDensity`, `siWaterWaveSpeed`,
    `siWaterBulkModulus`, `siWaterBulkModulus_eq`, representability of density and wave speed in
    `fp16`, and overflow of the SI bulk modulus.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_00236

open FloatingPoint

/-! ### Section 2, Table 1: Bit widths and 5-significant-figure bounds -/

section TableFormats

/-- Bit widths for `binary64Format` (`fp64`), `binary32Format` (`fp32`), and `binary16Format`
(`fp16`): exponent bits `(11, 8, 5)`, trailing fraction bits `(52, 23, 10)`, and total significand
precision `(53, 24, 11)` including the implicit leading bit. -/
theorem tblFormats_bitWidths :
    (binary64Format.expBits = 11 ∧ binary32Format.expBits = 8 ∧
      binary16Format.expBits = 5) ∧
    (binary64Format.fracBits = 52 ∧ binary32Format.fracBits = 23 ∧
      binary16Format.fracBits = 10) ∧
    (binary64Format.precision = 53 ∧ binary32Format.precision = 24 ∧
      binary16Format.precision = 11) := by
  simp [binary64Format_def, binary32Format_def, binary16Format_def, BinaryFormat.precision_def]

/-! #### IEEE-754 binary16 (fp16) exact values and 5-significant-figure bounds -/

/-- Exact value of the IEEE-754 binary16 unit roundoff: `2 ^ (-11) = 1 / 2048`. -/
theorem fp16_unitRoundoff_eq : formatUnitRoundoff binary16Format = 1 / 2048 := by
  rw [formatUnitRoundoff_def, unitRoundoff_def, binary16Format_def, BinaryFormat.precision_def]
  norm_num

/-- Exact value of the largest finite IEEE-754 binary16 number: `65504`. -/
theorem fp16_largestFinite_eq : largestFinite binary16Format = 65504 :=
  binary16_largestFinite_eq

/-- Exact value of the smallest positive normal IEEE-754 binary16 number: `2 ^ (-14) = 1 / 16384`.
-/
theorem fp16_smallestNormal_eq : smallestNormal binary16Format = 1 / 16384 := by
  rw [smallestNormal_def, binary16Format_def, BinaryFormat.minNormalExponent_def]
  norm_num

/-- Exact value of the smallest positive subnormal IEEE-754 binary16 number:
`2 ^ (-24) = 1 / 16777216`. -/
theorem fp16_smallestSubnormal_eq : smallestSubnormal binary16Format = 1 / 16777216 := by
  rw [smallestSubnormal_def, binary16Format_def, BinaryFormat.minNormalExponent_def]
  norm_num

/-- Five-significant-figure bound for the binary16 unit roundoff around `4.8828 * 10 ^ (-4)`. -/
theorem fp16_unitRoundoff_table_bound :
    |formatUnitRoundoff binary16Format - (4.8828 : ℝ) * 10 ^ (-4 : ℤ)| ≤
      (0.5 : ℝ) * 10 ^ (-7 : ℤ) := by
  rw [fp16_unitRoundoff_eq]
  norm_num

/-- Exact match of the largest finite binary16 value with `6.5504 * 10 ^ 4`. -/
theorem fp16_largestFinite_table_eq :
    largestFinite binary16Format = (6.5504 : ℝ) * 10 ^ (4 : ℤ) := by
  rw [fp16_largestFinite_eq]
  norm_num

/-- Five-significant-figure bound for the binary16 smallest normal around `6.1035 * 10 ^ (-5)`.
-/
theorem fp16_smallestNormal_table_bound :
    |smallestNormal binary16Format - (6.1035 : ℝ) * 10 ^ (-5 : ℤ)| ≤
      (0.5 : ℝ) * 10 ^ (-8 : ℤ) := by
  rw [fp16_smallestNormal_eq]
  norm_num

/-- Five-significant-figure bound for the binary16 smallest subnormal around
`5.9605 * 10 ^ (-8)`. -/
theorem fp16_smallestSubnormal_table_bound :
    |smallestSubnormal binary16Format - (5.9605 : ℝ) * 10 ^ (-8 : ℤ)| ≤
      (0.5 : ℝ) * 10 ^ (-11 : ℤ) := by
  rw [fp16_smallestSubnormal_eq]
  norm_num

/-- Strict orientation of the binary16 smallest subnormal below its 5-significant-figure rounded
value `5.9605 * 10 ^ (-8)`. -/
theorem fp16_smallestSubnormal_lt_table :
    smallestSubnormal binary16Format < (5.9605 : ℝ) * 10 ^ (-8 : ℤ) := by
  rw [fp16_smallestSubnormal_eq]
  norm_num

/-! #### IEEE-754 binary32 (fp32) 5-significant-figure bounds -/

/-- Five-significant-figure bound for the binary32 unit roundoff around `5.9605 * 10 ^ (-8)`. -/
theorem fp32_unitRoundoff_table_bound :
    |formatUnitRoundoff binary32Format - (5.9605 : ℝ) * 10 ^ (-8 : ℤ)| ≤
      (0.5 : ℝ) * 10 ^ (-11 : ℤ) := by
  rw [formatUnitRoundoff_def, unitRoundoff_def, binary32Format_def, BinaryFormat.precision_def]
  norm_num

/-- Five-significant-figure bound for the binary32 largest finite value around
`3.4028 * 10 ^ 38`. -/
theorem fp32_largestFinite_table_bound :
    |largestFinite binary32Format - (3.4028 : ℝ) * 10 ^ (38 : ℤ)| ≤
      (0.5 : ℝ) * 10 ^ (34 : ℤ) := by
  rw [largestFinite_def, binary32Format_def, BinaryFormat.maxNormalExponent_def]
  norm_num

/-- Five-significant-figure bound for the binary32 smallest normal around `1.1755 * 10 ^ (-38)`.
-/
theorem fp32_smallestNormal_table_bound :
    |smallestNormal binary32Format - (1.1755 : ℝ) * 10 ^ (-38 : ℤ)| ≤
      (0.5 : ℝ) * 10 ^ (-42 : ℤ) := by
  rw [smallestNormal_def, binary32Format_def, BinaryFormat.minNormalExponent_def]
  norm_num

/-- Five-significant-figure bound for the binary32 smallest subnormal around
`1.4013 * 10 ^ (-45)`. -/
theorem fp32_smallestSubnormal_table_bound :
    |smallestSubnormal binary32Format - (1.4013 : ℝ) * 10 ^ (-45 : ℤ)| ≤
      (0.5 : ℝ) * 10 ^ (-49 : ℤ) := by
  rw [smallestSubnormal_def, binary32Format_def, BinaryFormat.minNormalExponent_def]
  norm_num

/-! #### IEEE-754 binary64 (fp64) 5-significant-figure bounds -/

private lemma two_pow_hundred_tight_bounds :
    ((126765060 : ℝ) / 10 ^ 8) * (10 : ℝ) ^ 30 < (2 : ℝ) ^ 100 ∧
      (2 : ℝ) ^ 100 < ((126765061 : ℝ) / 10 ^ 8) * (10 : ℝ) ^ 30 := by
  norm_num

private lemma two_pow_thousand_tight_bounds :
    (((126765060 : ℝ) / 10 ^ 8) ^ 10) * (10 : ℝ) ^ 300 < (2 : ℝ) ^ 1000 ∧
      (2 : ℝ) ^ 1000 < (((126765061 : ℝ) / 10 ^ 8) ^ 10) * (10 : ℝ) ^ 300 := by
  obtain ⟨hlo, hhi⟩ := two_pow_hundred_tight_bounds
  have h2pow : (2 : ℝ) ^ 1000 = ((2 : ℝ) ^ 100) ^ 10 := by rw [← pow_mul]
  have h10pow : (10 : ℝ) ^ 300 = ((10 : ℝ) ^ 30) ^ 10 := by rw [← pow_mul]
  rw [h2pow, h10pow]
  refine ⟨?_, ?_⟩
  · rw [← mul_pow]
    exact pow_lt_pow_left₀ hlo (by positivity) (by norm_num)
  · rw [← mul_pow]
    exact pow_lt_pow_left₀ hhi (by positivity) (by norm_num)

/-- Five-significant-figure bound for the binary64 unit roundoff around `1.1102 * 10 ^ (-16)`.
-/
theorem fp64_unitRoundoff_table_bound :
    |formatUnitRoundoff binary64Format - (1.1102 : ℝ) * 10 ^ (-16 : ℤ)| ≤
      (0.5 : ℝ) * 10 ^ (-20 : ℤ) := by
  rw [formatUnitRoundoff_def, unitRoundoff_def, binary64Format_def, BinaryFormat.precision_def]
  norm_num

private lemma fp64_largestFinite_tight_aux {P2 P10 : ℝ} (hP10_pos : 0 < P10)
    (hlo : (((126765060 : ℝ) / 10 ^ 8) ^ 10) * P10 < P2)
    (hhi : P2 < (((126765061 : ℝ) / 10 ^ 8) ^ 10) * P10) :
    (1.79765 : ℝ) * (P10 * (10 : ℝ) ^ 8) < (2 - (2 : ℝ) ^ (-52 : ℤ)) * (P2 * (2 : ℝ) ^ 23) ∧
      (2 - (2 : ℝ) ^ (-52 : ℤ)) * (P2 * (2 : ℝ) ^ 23) < (1.79775 : ℝ) * (P10 * (10 : ℝ) ^ 8) := by
  have hc_lo : (1.79765 : ℝ) * 10 ^ 8 <
      (2 - (2 : ℝ) ^ (-52 : ℤ)) * (((126765060 : ℝ) / 10 ^ 8) ^ 10 * (2 : ℝ) ^ 23) := by
    norm_num
  have hc_hi : (2 - (2 : ℝ) ^ (-52 : ℤ)) * (((126765061 : ℝ) / 10 ^ 8) ^ 10 * (2 : ℝ) ^ 23) <
      (1.79775 : ℝ) * 10 ^ 8 := by
    norm_num
  have hcoeff_pos : 0 < 2 - (2 : ℝ) ^ (-52 : ℤ) := by norm_num
  have h2_23_pos : (0 : ℝ) < (2 : ℝ) ^ 23 := by positivity
  refine ⟨?_, ?_⟩
  · calc (1.79765 : ℝ) * (P10 * (10 : ℝ) ^ 8)
        = ((1.79765 : ℝ) * 10 ^ 8) * P10 := by ring
      _ < ((2 - (2 : ℝ) ^ (-52 : ℤ)) * (((126765060 : ℝ) / 10 ^ 8) ^ 10 * (2 : ℝ) ^ 23)) *
            P10 := mul_lt_mul_of_pos_right hc_lo hP10_pos
      _ = (2 - (2 : ℝ) ^ (-52 : ℤ)) *
            ((((126765060 : ℝ) / 10 ^ 8) ^ 10 * P10) * (2 : ℝ) ^ 23) := by ring
      _ < (2 - (2 : ℝ) ^ (-52 : ℤ)) * (P2 * (2 : ℝ) ^ 23) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlo h2_23_pos) hcoeff_pos
  · calc (2 - (2 : ℝ) ^ (-52 : ℤ)) * (P2 * (2 : ℝ) ^ 23)
        < (2 - (2 : ℝ) ^ (-52 : ℤ)) *
            ((((126765061 : ℝ) / 10 ^ 8) ^ 10 * P10) * (2 : ℝ) ^ 23) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hhi h2_23_pos) hcoeff_pos
      _ = ((2 - (2 : ℝ) ^ (-52 : ℤ)) * (((126765061 : ℝ) / 10 ^ 8) ^ 10 * (2 : ℝ) ^ 23)) *
            P10 := by ring
      _ < ((1.79775 : ℝ) * 10 ^ 8) * P10 := mul_lt_mul_of_pos_right hc_hi hP10_pos
      _ = (1.79775 : ℝ) * (P10 * (10 : ℝ) ^ 8) := by ring

/-- Five-significant-figure bound for the binary64 largest finite value around
`1.7977 * 10 ^ 308`. -/
theorem fp64_largestFinite_table_bound :
    |largestFinite binary64Format - (1.7977 : ℝ) * 10 ^ (308 : ℤ)| ≤
      (0.5 : ℝ) * 10 ^ (304 : ℤ) := by
  obtain ⟨hlo, hhi⟩ := two_pow_thousand_tight_bounds
  have h2_split : (2 : ℝ) ^ (1023 : ℤ) = (2 : ℝ) ^ 1000 * (2 : ℝ) ^ 23 := by
    rw [← zpow_natCast (2 : ℝ) 1000, ← zpow_natCast (2 : ℝ) 23,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rfl
  have h10_split : (10 : ℝ) ^ (308 : ℤ) = (10 : ℝ) ^ 300 * (10 : ℝ) ^ 8 := by
    rw [← zpow_natCast (10 : ℝ) 300, ← zpow_natCast (10 : ℝ) 8,
      ← zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0)]
    rfl
  have h10_4 : (10 : ℝ) ^ (308 : ℤ) = (10 : ℝ) ^ 4 * (10 : ℝ) ^ (304 : ℤ) := by
    rw [← zpow_natCast (10 : ℝ) 4, ← zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0)]
    rfl
  have hfmt : largestFinite binary64Format =
      (2 - (2 : ℝ) ^ (-52 : ℤ)) * ((2 : ℝ) ^ 1000 * (2 : ℝ) ^ 23) := by
    rw [largestFinite_def, binary64Format_def, BinaryFormat.maxNormalExponent_def]
    have hexp : (2 ^ (11 - 1) : ℤ) - 1 = 1023 := by norm_num
    rw [hexp, ← h2_split]
    rfl
  have hbounds := fp64_largestFinite_tight_aux (pow_pos (by norm_num) 300) hlo hhi
  rw [← h10_split, ← hfmt] at hbounds
  have hstep : (10 : ℝ) ^ 4 = 10000 := by norm_num
  rw [h10_4, hstep] at hbounds ⊢
  rw [abs_le]
  constructor <;> linarith [hbounds.1, hbounds.2]

private lemma fp64_smallestNormal_tight_aux {P2 P10 : ℝ} (hP2_pos : 0 < P2) (hP10_pos : 0 < P10)
    (hlo : (((126765060 : ℝ) / 10 ^ 8) ^ 10) * P10 < P2)
    (hhi : P2 < (((126765061 : ℝ) / 10 ^ 8) ^ 10) * P10) :
    (2.22505 : ℝ) * (1 / (P10 * (10 : ℝ) ^ 8)) < 1 / (P2 * (2 : ℝ) ^ 22) ∧
      1 / (P2 * (2 : ℝ) ^ 22) < (2.22515 : ℝ) * (1 / (P10 * (10 : ℝ) ^ 8)) := by
  have hc_lo : (((126765061 : ℝ) / 10 ^ 8) ^ 10 * (2 : ℝ) ^ 22) * (2.22505 : ℝ) <
      (10 : ℝ) ^ 8 := by
    norm_num
  have hc_hi : (10 : ℝ) ^ 8 <
      (((126765060 : ℝ) / 10 ^ 8) ^ 10 * (2 : ℝ) ^ 22) * (2.22515 : ℝ) := by
    norm_num
  have h2_22_pos : (0 : ℝ) < (2 : ℝ) ^ 22 := by positivity
  have h2_pos : 0 < P2 * (2 : ℝ) ^ 22 := mul_pos hP2_pos h2_22_pos
  have h10_pos : 0 < P10 * (10 : ℝ) ^ 8 := mul_pos hP10_pos (pow_pos (by norm_num) 8)
  refine ⟨?_, ?_⟩
  · have hmul : (2.22505 : ℝ) * (P2 * (2 : ℝ) ^ 22) < P10 * (10 : ℝ) ^ 8 := by
      calc (2.22505 : ℝ) * (P2 * (2 : ℝ) ^ 22)
          < (2.22505 : ℝ) * ((((126765061 : ℝ) / 10 ^ 8) ^ 10 * P10) * (2 : ℝ) ^ 22) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hhi h2_22_pos) (by norm_num)
        _ = ((((126765061 : ℝ) / 10 ^ 8) ^ 10 * (2 : ℝ) ^ 22) * (2.22505 : ℝ)) * P10 := by ring
        _ < (10 : ℝ) ^ 8 * P10 := mul_lt_mul_of_pos_right hc_lo hP10_pos
        _ = P10 * (10 : ℝ) ^ 8 := by ring
    rw [mul_one_div, div_lt_div_iff₀ h10_pos h2_pos, one_mul]
    exact hmul
  · have hmul : P10 * (10 : ℝ) ^ 8 < (2.22515 : ℝ) * (P2 * (2 : ℝ) ^ 22) := by
      calc P10 * (10 : ℝ) ^ 8
          = (10 : ℝ) ^ 8 * P10 := by ring
        _ < ((((126765060 : ℝ) / 10 ^ 8) ^ 10 * (2 : ℝ) ^ 22) * (2.22515 : ℝ)) * P10 :=
            mul_lt_mul_of_pos_right hc_hi hP10_pos
        _ = (2.22515 : ℝ) * ((((126765060 : ℝ) / 10 ^ 8) ^ 10 * P10) * (2 : ℝ) ^ 22) := by ring
        _ < (2.22515 : ℝ) * (P2 * (2 : ℝ) ^ 22) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlo h2_22_pos) (by norm_num)
    rw [mul_one_div, div_lt_div_iff₀ h2_pos h10_pos, one_mul]
    exact hmul

/-- Five-significant-figure bound for the binary64 smallest normal around
`2.2251 * 10 ^ (-308)`. -/
theorem fp64_smallestNormal_table_bound :
    |smallestNormal binary64Format - (2.2251 : ℝ) * 10 ^ (-308 : ℤ)| ≤
      (0.5 : ℝ) * 10 ^ (-312 : ℤ) := by
  obtain ⟨hlo, hhi⟩ := two_pow_thousand_tight_bounds
  have h2_inv : smallestNormal binary64Format = 1 / ((2 : ℝ) ^ 1000 * (2 : ℝ) ^ 22) := by
    rw [smallestNormal_def, binary64Format_def, BinaryFormat.minNormalExponent_def]
    have hexp : (2 : ℤ) - 2 ^ (11 - 1) = -(1022 : ℕ) := by norm_num
    rw [hexp, zpow_neg, zpow_natCast, one_div, ← pow_add]
  have h10_inv : (10 : ℝ) ^ (-308 : ℤ) = 1 / ((10 : ℝ) ^ 300 * (10 : ℝ) ^ 8) := by
    rw [show (-308 : ℤ) = -(308 : ℕ) by rfl, zpow_neg, zpow_natCast, one_div, ← pow_add]
  have h10_4 : (10 : ℝ) ^ (-308 : ℤ) = (10 : ℝ) ^ 4 * (10 : ℝ) ^ (-312 : ℤ) := by
    rw [← zpow_natCast (10 : ℝ) 4, ← zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0)]
    rfl
  have hbounds := fp64_smallestNormal_tight_aux
    (pow_pos (by norm_num) 1000) (pow_pos (by norm_num) 300) hlo hhi
  rw [← h10_inv, ← h2_inv] at hbounds
  have hstep : (10 : ℝ) ^ 4 = 10000 := by norm_num
  rw [h10_4, hstep] at hbounds ⊢
  rw [abs_le]
  constructor <;> linarith [hbounds.1, hbounds.2]

private lemma fp64_smallestSubnormal_tight_aux {P2 P10 : ℝ} (hP2_pos : 0 < P2)
    (hP10_pos : 0 < P10)
    (hlo : (((126765060 : ℝ) / 10 ^ 8) ^ 10) * P10 < P2)
    (hhi : P2 < (((126765061 : ℝ) / 10 ^ 8) ^ 10) * P10) :
    (4.94065 : ℝ) * (1 / (P10 * (10 : ℝ) ^ 24)) < 1 / (P2 * (2 : ℝ) ^ 74) ∧
      1 / (P2 * (2 : ℝ) ^ 74) < (4.94075 : ℝ) * (1 / (P10 * (10 : ℝ) ^ 24)) := by
  have h74 : ((18889465 : ℝ) / 10 ^ 7) * (10 : ℝ) ^ 22 < (2 : ℝ) ^ 74 ∧
      (2 : ℝ) ^ 74 < ((18889466 : ℝ) / 10 ^ 7) * (10 : ℝ) ^ 22 := by
    norm_num
  have hc_lo : (((126765061 : ℝ) / 10 ^ 8) ^ 10 * ((18889466 : ℝ) / 10 ^ 7)) *
      (4.94065 : ℝ) < (10 : ℝ) ^ 2 := by
    norm_num
  have hc_hi : (10 : ℝ) ^ 2 <
      (((126765060 : ℝ) / 10 ^ 8) ^ 10 * ((18889465 : ℝ) / 10 ^ 7)) * (4.94075 : ℝ) := by
    norm_num
  have h10_22_pos : (0 : ℝ) < (10 : ℝ) ^ 22 := pow_pos (by norm_num) 22
  have h2_pos : 0 < P2 * (2 : ℝ) ^ 74 := mul_pos hP2_pos (pow_pos (by norm_num) 74)
  have h10_pos : 0 < P10 * (10 : ℝ) ^ 24 := mul_pos hP10_pos (pow_pos (by norm_num) 24)
  refine ⟨?_, ?_⟩
  · have hmul : (4.94065 : ℝ) * (P2 * (2 : ℝ) ^ 74) < P10 * (10 : ℝ) ^ 24 := by
      have hprod : P2 * (2 : ℝ) ^ 74 <
          (((126765061 : ℝ) / 10 ^ 8) ^ 10 * P10) *
            (((18889466 : ℝ) / 10 ^ 7) * (10 : ℝ) ^ 22) :=
        mul_lt_mul'' hhi h74.2 hP2_pos.le (by positivity)
      calc (4.94065 : ℝ) * (P2 * (2 : ℝ) ^ 74)
          < (4.94065 : ℝ) * ((((126765061 : ℝ) / 10 ^ 8) ^ 10 * P10) *
              (((18889466 : ℝ) / 10 ^ 7) * (10 : ℝ) ^ 22)) :=
            mul_lt_mul_of_pos_left hprod (by norm_num)
        _ = ((((126765061 : ℝ) / 10 ^ 8) ^ 10 * ((18889466 : ℝ) / 10 ^ 7)) *
              (4.94065 : ℝ)) * (P10 * (10 : ℝ) ^ 22) := by ring
        _ < (10 : ℝ) ^ 2 * (P10 * (10 : ℝ) ^ 22) :=
            mul_lt_mul_of_pos_right hc_lo (mul_pos hP10_pos h10_22_pos)
        _ = P10 * (10 : ℝ) ^ 24 := by
            rw [show (10 : ℝ) ^ 24 = (10 : ℝ) ^ 2 * (10 : ℝ) ^ 22 by rw [← pow_add]]; ring
    rw [mul_one_div, div_lt_div_iff₀ h10_pos h2_pos, one_mul]
    exact hmul
  · have hmul : P10 * (10 : ℝ) ^ 24 < (4.94075 : ℝ) * (P2 * (2 : ℝ) ^ 74) := by
      have hprod : (((126765060 : ℝ) / 10 ^ 8) ^ 10 * P10) *
          (((18889465 : ℝ) / 10 ^ 7) * (10 : ℝ) ^ 22) < P2 * (2 : ℝ) ^ 74 :=
        mul_lt_mul'' hlo h74.1 (mul_nonneg (by positivity) hP10_pos.le) (by positivity)
      calc P10 * (10 : ℝ) ^ 24
          = (10 : ℝ) ^ 2 * (P10 * (10 : ℝ) ^ 22) := by
            rw [show (10 : ℝ) ^ 24 = (10 : ℝ) ^ 2 * (10 : ℝ) ^ 22 by rw [← pow_add]]; ring
        _ < ((((126765060 : ℝ) / 10 ^ 8) ^ 10 * ((18889465 : ℝ) / 10 ^ 7)) *
              (4.94075 : ℝ)) * (P10 * (10 : ℝ) ^ 22) :=
            mul_lt_mul_of_pos_right hc_hi (mul_pos hP10_pos h10_22_pos)
        _ = (4.94075 : ℝ) * ((((126765060 : ℝ) / 10 ^ 8) ^ 10 * P10) *
              (((18889465 : ℝ) / 10 ^ 7) * (10 : ℝ) ^ 22)) := by ring
        _ < (4.94075 : ℝ) * (P2 * (2 : ℝ) ^ 74) :=
            mul_lt_mul_of_pos_left hprod (by norm_num)
    rw [mul_one_div, div_lt_div_iff₀ h2_pos h10_pos, one_mul]
    exact hmul

/-- Five-significant-figure bound for the binary64 smallest subnormal around
`4.9407 * 10 ^ (-324)`. -/
theorem fp64_smallestSubnormal_table_bound :
    |smallestSubnormal binary64Format - (4.9407 : ℝ) * 10 ^ (-324 : ℤ)| ≤
      (0.5 : ℝ) * 10 ^ (-328 : ℤ) := by
  obtain ⟨hlo, hhi⟩ := two_pow_thousand_tight_bounds
  have h2_inv : smallestSubnormal binary64Format = 1 / ((2 : ℝ) ^ 1000 * (2 : ℝ) ^ 74) := by
    rw [smallestSubnormal_def, binary64Format_def, BinaryFormat.minNormalExponent_def]
    have hexp : (2 : ℤ) - 2 ^ (11 - 1) - (52 : ℕ) = -(1074 : ℕ) := by norm_num
    rw [hexp, zpow_neg, zpow_natCast, one_div, ← pow_add]
  have h10_inv : (10 : ℝ) ^ (-324 : ℤ) = 1 / ((10 : ℝ) ^ 300 * (10 : ℝ) ^ 24) := by
    rw [show (-324 : ℤ) = -(324 : ℕ) by rfl, zpow_neg, zpow_natCast, one_div, ← pow_add]
  have h10_4 : (10 : ℝ) ^ (-324 : ℤ) = (10 : ℝ) ^ 4 * (10 : ℝ) ^ (-328 : ℤ) := by
    rw [← zpow_natCast (10 : ℝ) 4, ← zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0)]
    rfl
  have hbounds := fp64_smallestSubnormal_tight_aux
    (pow_pos (by norm_num) 1000) (pow_pos (by norm_num) 300) hlo hhi
  rw [← h10_inv, ← h2_inv] at hbounds
  have hstep : (10 : ℝ) ^ 4 = 10000 := by norm_num
  rw [h10_4, hstep] at hbounds ⊢
  rw [abs_le]
  constructor <;> linarith [hbounds.1, hbounds.2]

/-- Summary of all 12 real entries for `binary64Format`, `binary32Format`, and `binary16Format`
verified to 5 significant figures. -/
theorem tblFormats_bounds :
    (|formatUnitRoundoff binary64Format - (1.1102 : ℝ) * 10 ^ (-16 : ℤ)| ≤
        (0.5 : ℝ) * 10 ^ (-20 : ℤ) ∧
      |largestFinite binary64Format - (1.7977 : ℝ) * 10 ^ (308 : ℤ)| ≤
        (0.5 : ℝ) * 10 ^ (304 : ℤ) ∧
      |smallestNormal binary64Format - (2.2251 : ℝ) * 10 ^ (-308 : ℤ)| ≤
        (0.5 : ℝ) * 10 ^ (-312 : ℤ) ∧
      |smallestSubnormal binary64Format - (4.9407 : ℝ) * 10 ^ (-324 : ℤ)| ≤
        (0.5 : ℝ) * 10 ^ (-328 : ℤ)) ∧
    (|formatUnitRoundoff binary32Format - (5.9605 : ℝ) * 10 ^ (-8 : ℤ)| ≤
        (0.5 : ℝ) * 10 ^ (-11 : ℤ) ∧
      |largestFinite binary32Format - (3.4028 : ℝ) * 10 ^ (38 : ℤ)| ≤
        (0.5 : ℝ) * 10 ^ (34 : ℤ) ∧
      |smallestNormal binary32Format - (1.1755 : ℝ) * 10 ^ (-38 : ℤ)| ≤
        (0.5 : ℝ) * 10 ^ (-42 : ℤ) ∧
      |smallestSubnormal binary32Format - (1.4013 : ℝ) * 10 ^ (-45 : ℤ)| ≤
        (0.5 : ℝ) * 10 ^ (-49 : ℤ)) ∧
    (|formatUnitRoundoff binary16Format - (4.8828 : ℝ) * 10 ^ (-4 : ℤ)| ≤
        (0.5 : ℝ) * 10 ^ (-7 : ℤ) ∧
      largestFinite binary16Format = 65504 ∧
      |smallestNormal binary16Format - (6.1035 : ℝ) * 10 ^ (-5 : ℤ)| ≤
        (0.5 : ℝ) * 10 ^ (-8 : ℤ) ∧
      |smallestSubnormal binary16Format - (5.9605 : ℝ) * 10 ^ (-8 : ℤ)| ≤
        (0.5 : ℝ) * 10 ^ (-11 : ℤ)) :=
  ⟨⟨fp64_unitRoundoff_table_bound, fp64_largestFinite_table_bound,
      fp64_smallestNormal_table_bound, fp64_smallestSubnormal_table_bound⟩,
   ⟨fp32_unitRoundoff_table_bound, fp32_largestFinite_table_bound,
      fp32_smallestNormal_table_bound, fp32_smallestSubnormal_table_bound⟩,
   ⟨fp16_unitRoundoff_table_bound, fp16_largestFinite_eq,
      fp16_smallestNormal_table_bound, fp16_smallestSubnormal_table_bound⟩⟩

end TableFormats

/-! ### Section 2: IEEE-754 normal rounding and binary16 dynamic range -/

section NormalRounding

/-- IEEE-754 normal rounding property: for any format `fmt` with `2 ≤ fmt.expBits`, if an exact
value `z` satisfies `smallestNormal fmt ≤ |z| ≤ largestFinite fmt`, then round-to-nearest-even
`rnBinade fmt.precision z` is a finite IEEE-754 float in `fmt` satisfying `IsFloatRound` with
relative error at most `formatUnitRoundoff fmt`. -/
theorem ieee_normal_round_relError {fmt : BinaryFormat} :
    2 ≤ fmt.expBits →
    ∀ {z : ℝ}, smallestNormal fmt ≤ |z| → |z| ≤ largestFinite fmt →
      IsFiniteBinaryFloat fmt (rnBinade fmt.precision z) ∧
        IsFloatRound (formatUnitRoundoff fmt) z (rnBinade fmt.precision z) ∧
        |rnBinade fmt.precision z - z| ≤ formatUnitRoundoff fmt * |z| := by
  intro _ z hlo hhi
  have hfin : IsFiniteBinaryFloat fmt (rnBinade fmt.precision z) :=
    isFiniteBinaryFloat_rnBinade hlo hhi
  have hround : IsFloatRound (formatUnitRoundoff fmt) z (rnBinade fmt.precision z) := by
    rw [formatUnitRoundoff_def]
    exact isFloatRound_rnBinade fmt.precision z
  exact ⟨hfin, hround, hround.abs_sub_le⟩

/-- Non-vacuity witness for `ieee_normal_round_relError`: whenever `2 ≤ fmt.expBits`, `1` is a
finite IEEE-754 float whose magnitude lies in `[smallestNormal fmt, largestFinite fmt]`. -/
theorem exists_ieee_normal_round_witness {fmt : BinaryFormat} (hfmt : 2 ≤ fmt.expBits) :
    IsFiniteBinaryFloat fmt 1 ∧ smallestNormal fmt ≤ |(1 : ℝ)| ∧
      |(1 : ℝ)| ≤ largestFinite fmt := by
  refine ⟨isFiniteBinaryFloat_one hfmt, ?_, ?_⟩
  · rw [abs_one, smallestNormal_def]
    exact zpow_le_one_of_nonpos₀ (by norm_num) (fmt.minNormalExponent_nonpos hfmt)
  · rw [abs_one]
    exact one_le_largestFinite hfmt

/-- IEEE-754 normal rounding property specialized to floating-point addition `x + y`. -/
theorem ieee_normal_add_relError {fmt : BinaryFormat} {x y : ℝ} :
    2 ≤ fmt.expBits → IsFiniteBinaryFloat fmt x → IsFiniteBinaryFloat fmt y →
    smallestNormal fmt ≤ |x + y| → |x + y| ≤ largestFinite fmt →
    IsFiniteBinaryFloat fmt (rnBinade fmt.precision (x + y)) ∧
      IsFloatRound (formatUnitRoundoff fmt) (x + y) (rnBinade fmt.precision (x + y)) ∧
      |rnBinade fmt.precision (x + y) - (x + y)| ≤ formatUnitRoundoff fmt * |x + y| := by
  intro hfmt _ _ hlo hhi
  exact ieee_normal_round_relError hfmt hlo hhi

/-- IEEE-754 normal rounding property specialized to floating-point subtraction `x - y`. -/
theorem ieee_normal_sub_relError {fmt : BinaryFormat} {x y : ℝ} :
    2 ≤ fmt.expBits → IsFiniteBinaryFloat fmt x → IsFiniteBinaryFloat fmt y →
    smallestNormal fmt ≤ |x - y| → |x - y| ≤ largestFinite fmt →
    IsFiniteBinaryFloat fmt (rnBinade fmt.precision (x - y)) ∧
      IsFloatRound (formatUnitRoundoff fmt) (x - y) (rnBinade fmt.precision (x - y)) ∧
      |rnBinade fmt.precision (x - y) - (x - y)| ≤ formatUnitRoundoff fmt * |x - y| := by
  intro hfmt _ _ hlo hhi
  exact ieee_normal_round_relError hfmt hlo hhi

/-- IEEE-754 normal rounding property specialized to floating-point multiplication `x * y`. -/
theorem ieee_normal_mul_relError {fmt : BinaryFormat} {x y : ℝ} :
    2 ≤ fmt.expBits → IsFiniteBinaryFloat fmt x → IsFiniteBinaryFloat fmt y →
    smallestNormal fmt ≤ |x * y| → |x * y| ≤ largestFinite fmt →
    IsFiniteBinaryFloat fmt (rnBinade fmt.precision (x * y)) ∧
      IsFloatRound (formatUnitRoundoff fmt) (x * y) (rnBinade fmt.precision (x * y)) ∧
      |rnBinade fmt.precision (x * y) - (x * y)| ≤ formatUnitRoundoff fmt * |x * y| := by
  intro hfmt _ _ hlo hhi
  exact ieee_normal_round_relError hfmt hlo hhi

/-- Any quotient `x / y` satisfying `smallestNormal fmt ≤ |x / y|` automatically has nonzero
divisor `y ≠ 0`. -/
theorem div_ne_zero_of_smallestNormal_le {fmt : BinaryFormat} {x y : ℝ}
    (hlo : smallestNormal fmt ≤ |x / y|) : y ≠ 0 := by
  intro hy0
  subst hy0
  rw [div_zero, abs_zero] at hlo
  linarith [smallestNormal_pos fmt]

/-- IEEE-754 normal rounding property specialized to floating-point division `x / y`. -/
theorem ieee_normal_div_relError {fmt : BinaryFormat} {x y : ℝ} :
    2 ≤ fmt.expBits → IsFiniteBinaryFloat fmt x → IsFiniteBinaryFloat fmt y →
    smallestNormal fmt ≤ |x / y| → |x / y| ≤ largestFinite fmt →
    IsFiniteBinaryFloat fmt (rnBinade fmt.precision (x / y)) ∧
      IsFloatRound (formatUnitRoundoff fmt) (x / y) (rnBinade fmt.precision (x / y)) ∧
      |rnBinade fmt.precision (x / y) - (x / y)| ≤ formatUnitRoundoff fmt * |x / y| := by
  intro hfmt _ _ hlo hhi
  exact ieee_normal_round_relError hfmt hlo hhi

/-- Non-vacuity witness for the normal arithmetic operation specializations in IEEE-754 binary16:
finite binary16 operands `3` and `2` yield `+`, `-`, `*`, `/` outcomes inside the normal
binary16 range. -/
theorem exists_ieee_normal_ops_witness :
    ∃ x y : ℝ, IsFiniteBinaryFloat binary16Format x ∧ IsFiniteBinaryFloat binary16Format y ∧
      (smallestNormal binary16Format ≤ |x + y| ∧ |x + y| ≤ largestFinite binary16Format) ∧
      (smallestNormal binary16Format ≤ |x - y| ∧ |x - y| ≤ largestFinite binary16Format) ∧
      (smallestNormal binary16Format ≤ |x * y| ∧ |x * y| ≤ largestFinite binary16Format) ∧
      (smallestNormal binary16Format ≤ |x / y| ∧ |x / y| ≤ largestFinite binary16Format) := by
  refine ⟨3, 2, ?_, ?_, ?_⟩
  · refine Or.inr (Or.inl ⟨1, 1536, ?_, ?_, ?_, ?_, ?_⟩) <;>
      simp [binary16Format_def, BinaryFormat.minNormalExponent_def,
        BinaryFormat.maxNormalExponent_def]
    norm_num
  · refine Or.inr (Or.inl ⟨1, 1024, ?_, ?_, ?_, ?_, ?_⟩) <;>
      simp [binary16Format_def, BinaryFormat.minNormalExponent_def,
        BinaryFormat.maxNormalExponent_def]
    norm_num
  · rw [fp16_smallestNormal_eq, fp16_largestFinite_eq]
    norm_num

/-- Non-zero IEEE-754 binary16 dynamic-range characterization: every nonzero finite binary16 float
satisfies `smallestSubnormal binary16Format ≤ |x| ≤ 65504`. -/
theorem binary16_nonzero_range_bounds {x : ℝ}
    (hx : IsFiniteBinaryFloat binary16Format x) (hne : x ≠ 0) :
    smallestSubnormal binary16Format ≤ |x| ∧ |x| ≤ 65504 := by
  refine ⟨smallestSubnormal_le_abs_of_isFiniteBinaryFloat hx hne, ?_⟩
  rw [← fp16_largestFinite_eq]
  exact abs_le_largestFinite_of_isFiniteBinaryFloat hx

/-- Closure of `IsFiniteBinaryFloat binary16Format` under round-to-nearest-even
`rnBinade binary16Format.precision` on `[smallestNormal binary16Format, 65504]`. -/
theorem binary16_rnBinade_isFiniteBinaryFloat {x : ℝ}
    (hlo : smallestNormal binary16Format ≤ |x|) (hhi : |x| ≤ 65504) :
    IsFiniteBinaryFloat binary16Format (rnBinade binary16Format.precision x) := by
  apply isFiniteBinaryFloat_rnBinade hlo
  rwa [fp16_largestFinite_eq]

/-- Closure of `IsFiniteBinaryFloat binary16Format` under round-to-nearest-even `rnBinade 11` on
`[smallestNormal binary16Format, 65504]`. -/
theorem binary16_rnBinade_eleven_isFiniteBinaryFloat {x : ℝ}
    (hlo : smallestNormal binary16Format ≤ |x|) (hhi : |x| ≤ 65504) :
    IsFiniteBinaryFloat binary16Format (rnBinade 11 x) := by
  have hp : binary16Format.precision = 11 := by
    simp [binary16Format_def, BinaryFormat.precision_def]
  rw [← hp]
  exact binary16_rnBinade_isFiniteBinaryFloat hlo hhi

private lemma abs_rnBinade_mem_normal_range {fmt : BinaryFormat} {x : ℝ}
    (hlo : smallestNormal fmt ≤ |x|) (hhi : |x| ≤ largestFinite fmt) :
    smallestNormal fmt ≤ |rnBinade fmt.precision x| ∧
      |rnBinade fmt.precision x| ≤ largestFinite fmt := by
  have hp : 1 ≤ fmt.precision := fmt.one_le_precision
  have habs : |rnBinade fmt.precision x| = rnBinade fmt.precision |x| := by
    rcases le_total 0 x with hx | hx
    · have hnn : 0 ≤ rnBinade fmt.precision x := by
        simpa [rnBinade_zero] using rnBinade_mono hp hx
      rw [abs_of_nonneg hx, abs_of_nonneg hnn]
    · have hnp : rnBinade fmt.precision x ≤ 0 := by
        simpa [rnBinade_zero] using rnBinade_mono hp hx
      rw [abs_of_nonpos hx, abs_of_nonpos hnp, rnBinade_neg]
  refine ⟨?_, ?_⟩
  · rw [habs, ← rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_smallestNormal fmt)]
    exact rnBinade_mono hp hlo
  · rw [habs, ← rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_largestFinite fmt)]
    exact rnBinade_mono hp hhi

/-- Tightness witness: `65504` is a finite IEEE-754 binary16 float. -/
theorem binary16_max_isFiniteBinaryFloat : IsFiniteBinaryFloat binary16Format 65504 := by
  rw [← fp16_largestFinite_eq]
  exact isFiniteBinaryFloat_largestFinite (by simp [binary16Format_def])

/-- Tightness witness: `65504 + 1` overflows and is not a finite IEEE-754 binary16 float. -/
theorem binary16_max_add_one_not_isFiniteBinaryFloat :
    ¬ IsFiniteBinaryFloat binary16Format (65504 + 1) := by
  intro h
  have hle := abs_le_largestFinite_of_isFiniteBinaryFloat h
  rw [fp16_largestFinite_eq] at hle
  norm_num at hle

/-- Tightness witness: `smallestSubnormal binary16Format / 2` underflows the finite binary16
value set. -/
theorem binary16_half_smallestSubnormal_not_isFiniteBinaryFloat :
    ¬ IsFiniteBinaryFloat binary16Format (smallestSubnormal binary16Format / 2) := by
  intro h
  have hne : smallestSubnormal binary16Format / 2 ≠ 0 := by
    have hpos := smallestSubnormal_pos binary16Format
    linarith
  have hge := smallestSubnormal_le_abs_of_isFiniteBinaryFloat h hne
  have hpos := smallestSubnormal_pos binary16Format
  rw [abs_of_pos (by linarith)] at hge
  linarith

end NormalRounding

/-! ### Section 5 (Range) and Section 3 (Unit-scaled acoustic baseline parameters) -/

section RangeAndBaseline

/-- Water mass density in SI units (`1000 kg / m^3`). -/
def siWaterDensity : ℝ := 1000

/-- Definitional expansion of `siWaterDensity`. -/
theorem siWaterDensity_def : siWaterDensity = 1000 := by rfl

/-- Acoustic wave speed in water in SI units (`1500 m / s`). -/
def siWaterWaveSpeed : ℝ := 1500

/-- Definitional expansion of `siWaterWaveSpeed`. -/
theorem siWaterWaveSpeed_def : siWaterWaveSpeed = 1500 := by rfl

/-- Water bulk modulus in SI units (`rho * c^2`, in `kg / (m * s^2)`). -/
def siWaterBulkModulus : ℝ := siWaterDensity * siWaterWaveSpeed ^ 2

/-- Definitional expansion of `siWaterBulkModulus`. -/
theorem siWaterBulkModulus_def : siWaterBulkModulus = siWaterDensity * siWaterWaveSpeed ^ 2 := by
  rfl

/-- Exact value of the SI water bulk modulus: `2.25 * 10 ^ 9`. -/
theorem siWaterBulkModulus_eq : siWaterBulkModulus = (2.25 : ℝ) * 10 ^ (9 : ℤ) := by
  rw [siWaterBulkModulus_def, siWaterDensity_def, siWaterWaveSpeed_def]
  norm_num

/-- `siWaterDensity = 1000` is an exact normal finite IEEE-754 binary16 float. -/
theorem siWaterDensity_isFiniteBinaryFloat :
    IsFiniteBinaryFloat binary16Format siWaterDensity := by
  refine Or.inr (Or.inl ⟨9, 2000, ?_, ?_, ?_, ?_, ?_⟩)
  · simp [binary16Format_def, BinaryFormat.minNormalExponent_def]
  · simp [binary16Format_def, BinaryFormat.maxNormalExponent_def]
  · simp [binary16Format_def]
  · simp [binary16Format_def]
  · rw [siWaterDensity_def, binary16Format_def]
    norm_num

/-- `siWaterDensity` lies within the normal binary16 magnitude range
`[smallestNormal binary16Format, largestFinite binary16Format]`. -/
theorem siWaterDensity_in_normal_range :
    smallestNormal binary16Format ≤ |siWaterDensity| ∧
      |siWaterDensity| ≤ largestFinite binary16Format := by
  rw [siWaterDensity_def, fp16_smallestNormal_eq, fp16_largestFinite_eq]
  norm_num

/-- `siWaterWaveSpeed = 1500` is an exact normal finite IEEE-754 binary16 float. -/
theorem siWaterWaveSpeed_isFiniteBinaryFloat :
    IsFiniteBinaryFloat binary16Format siWaterWaveSpeed := by
  refine Or.inr (Or.inl ⟨10, 1500, ?_, ?_, ?_, ?_, ?_⟩)
  · simp [binary16Format_def, BinaryFormat.minNormalExponent_def]
  · simp [binary16Format_def, BinaryFormat.maxNormalExponent_def]
  · simp [binary16Format_def]
  · simp [binary16Format_def]
  · rw [siWaterWaveSpeed_def, binary16Format_def]
    norm_num

/-- `siWaterWaveSpeed` lies within the normal binary16 magnitude range
`[smallestNormal binary16Format, largestFinite binary16Format]`. -/
theorem siWaterWaveSpeed_in_normal_range :
    smallestNormal binary16Format ≤ |siWaterWaveSpeed| ∧
      |siWaterWaveSpeed| ≤ largestFinite binary16Format := by
  rw [siWaterWaveSpeed_def, fp16_smallestNormal_eq, fp16_largestFinite_eq]
  norm_num

/-- `siWaterBulkModulus` exceeds `largestFinite binary16Format`. -/
theorem largestFinite_lt_siWaterBulkModulus :
    largestFinite binary16Format < siWaterBulkModulus := by
  rw [siWaterBulkModulus_eq]
  exact binary16_largestFinite_lt_overflow_witness

/-- `siWaterBulkModulus` overflows IEEE-754 binary16 and is not a finite binary16 float. -/
theorem not_isFiniteBinaryFloat_siWaterBulkModulus :
    ¬ IsFiniteBinaryFloat binary16Format siWaterBulkModulus := by
  rw [siWaterBulkModulus_eq]
  exact not_isFiniteBinaryFloat_binary16_overflow

/-- Unit-scaled baseline acoustic density (`1 kg / m^3`). -/
def baselineDensity : ℝ := 1

/-- Definitional expansion of `baselineDensity`. -/
theorem baselineDensity_def : baselineDensity = 1 := by rfl

/-- Unit-scaled baseline acoustic wave speed (`1 m / s`). -/
def baselineWaveSpeed : ℝ := 1

/-- Definitional expansion of `baselineWaveSpeed`. -/
theorem baselineWaveSpeed_def : baselineWaveSpeed = 1 := by rfl

/-- Unit-scaled baseline grid spacing (`1 / 125 m`). -/
noncomputable def baselineDx : ℝ := 1 / 125

/-- Definitional expansion of `baselineDx`. -/
theorem baselineDx_def : baselineDx = 1 / 125 := by rfl

/-- Unit-scaled baseline time step (`1e-4 s`). -/
noncomputable def baselineDt : ℝ := 1e-4

/-- Definitional expansion of `baselineDt`. -/
theorem baselineDt_def : baselineDt = 1e-4 := by rfl

/-- All four unit-scaled baseline acoustic parameters lie inside the normal binary16 range
`[smallestNormal binary16Format, largestFinite binary16Format]`. -/
theorem baselineParameters_in_normal_range :
    (smallestNormal binary16Format ≤ |baselineDensity| ∧
      |baselineDensity| ≤ largestFinite binary16Format) ∧
    (smallestNormal binary16Format ≤ |baselineWaveSpeed| ∧
      |baselineWaveSpeed| ≤ largestFinite binary16Format) ∧
    (smallestNormal binary16Format ≤ |baselineDx| ∧
      |baselineDx| ≤ largestFinite binary16Format) ∧
    (smallestNormal binary16Format ≤ |baselineDt| ∧
      |baselineDt| ≤ largestFinite binary16Format) := by
  rw [baselineDensity_def, baselineWaveSpeed_def, baselineDx_def, baselineDt_def,
    fp16_smallestNormal_eq, fp16_largestFinite_eq]
  norm_num

/-- Rounding each baseline acoustic parameter with `rnBinade 11` yields a normal finite binary16
float within `[smallestNormal binary16Format, largestFinite binary16Format]`. -/
theorem baselineParameters_rnBinade_normal :
    (IsFiniteBinaryFloat binary16Format (rnBinade 11 baselineDensity) ∧
      smallestNormal binary16Format ≤ |rnBinade 11 baselineDensity| ∧
      |rnBinade 11 baselineDensity| ≤ largestFinite binary16Format) ∧
    (IsFiniteBinaryFloat binary16Format (rnBinade 11 baselineWaveSpeed) ∧
      smallestNormal binary16Format ≤ |rnBinade 11 baselineWaveSpeed| ∧
      |rnBinade 11 baselineWaveSpeed| ≤ largestFinite binary16Format) ∧
    (IsFiniteBinaryFloat binary16Format (rnBinade 11 baselineDx) ∧
      smallestNormal binary16Format ≤ |rnBinade 11 baselineDx| ∧
      |rnBinade 11 baselineDx| ≤ largestFinite binary16Format) ∧
    (IsFiniteBinaryFloat binary16Format (rnBinade 11 baselineDt) ∧
      smallestNormal binary16Format ≤ |rnBinade 11 baselineDt| ∧
      |rnBinade 11 baselineDt| ≤ largestFinite binary16Format) := by
  have hp : binary16Format.precision = 11 := by
    simp [binary16Format_def, BinaryFormat.precision_def]
  obtain ⟨hd_range, hc_range, hdx_range, hdt_range⟩ := baselineParameters_in_normal_range
  rw [← hp]
  refine ⟨⟨isFiniteBinaryFloat_rnBinade hd_range.1 hd_range.2,
      abs_rnBinade_mem_normal_range hd_range.1 hd_range.2⟩,
    ⟨isFiniteBinaryFloat_rnBinade hc_range.1 hc_range.2,
      abs_rnBinade_mem_normal_range hc_range.1 hc_range.2⟩,
    ⟨isFiniteBinaryFloat_rnBinade hdx_range.1 hdx_range.2,
      abs_rnBinade_mem_normal_range hdx_range.1 hdx_range.2⟩,
    ⟨isFiniteBinaryFloat_rnBinade hdt_range.1 hdt_range.2,
      abs_rnBinade_mem_normal_range hdt_range.1 hdt_range.2⟩⟩

/-- Rounding each baseline acoustic parameter with `rnBinade 11` incurs relative error at most
`formatUnitRoundoff binary16Format`. -/
theorem baselineParameters_rnBinade_relError :
    IsFloatRound (formatUnitRoundoff binary16Format) baselineDensity
        (rnBinade 11 baselineDensity) ∧
      IsFloatRound (formatUnitRoundoff binary16Format) baselineWaveSpeed
        (rnBinade 11 baselineWaveSpeed) ∧
      IsFloatRound (formatUnitRoundoff binary16Format) baselineDx (rnBinade 11 baselineDx) ∧
      IsFloatRound (formatUnitRoundoff binary16Format) baselineDt (rnBinade 11 baselineDt) := by
  have hp : binary16Format.precision = 11 := by
    simp [binary16Format_def, BinaryFormat.precision_def]
  obtain ⟨hd_range, hc_range, hdx_range, hdt_range⟩ := baselineParameters_in_normal_range
  have hfmt : 2 ≤ binary16Format.expBits := by simp [binary16Format_def]
  rw [← hp]
  exact ⟨(ieee_normal_round_relError hfmt hd_range.1 hd_range.2).2.1,
    (ieee_normal_round_relError hfmt hc_range.1 hc_range.2).2.1,
    (ieee_normal_round_relError hfmt hdx_range.1 hdx_range.2).2.1,
    (ieee_normal_round_relError hfmt hdt_range.1 hdt_range.2).2.1⟩

end RangeAndBaseline

end Papers.arxiv_2310_00236
