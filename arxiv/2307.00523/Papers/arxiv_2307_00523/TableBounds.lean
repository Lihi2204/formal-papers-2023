module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torsten Hoefler, Thomas Haener, Matthias
   Troyer, "Disentangling Hype from Practicality: On Realistically Achieving Quantum Advantage",
   arXiv:2307.00523, https://arxiv.org/abs/2307.00523. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00523.HardwareModels

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Table 2 Crossover Operation Budgets, Parallelism Analysis, and Consistency Checks

Formalizes the concrete crossover operation counts in Table 2, the impracticality conclusions
for quadratic speedups, the serial-oracle parallelism bound (`main.tex:346-365, 428-436`), and
verified numerical consistency theorems comparing Table 1, Table 2, and the *Methods* section
of Hoefler, Häner, and Troyer (`arXiv:2307.00523`).

## Main definitions

- `Papers.arxiv_2307_00523.twoWeekBudget`: the `10 ^ 6`-second (roughly two-week) target
  wall-clock budget (`main.tex:346, 433`).

## Main results

- `asic_quantum_gap_gt_ten_pow_ten`: the ASIC-to-quantum performance gap exceeds `10 ^ 10`
  across fp16, int32, and binary (`main.tex:346`).
- `table2_fp16_quadratic_bounds`, `table2_fp16_cubic_bounds`, `table2_fp16_quartic_bounds`:
  rigorous interval verification of the fp16 row of Table 2 (`0.2`, `45,800`, `2,800,000`).
- `table2_int32_quadratic_bounds`, `table2_int32_cubic_bounds`, `table2_int32_quartic_bounds`:
  rigorous interval verification of the int32 row of Table 2 (`0.003`, `1,630`, `130,000`).
- `table2_binary_quadratic_bounds`, `table2_binary_quadratic_nat_le_68`,
  `table2_binary_quadratic_nat_68_achievable`, `table2_binary_cubic_bounds`,
  `table2_binary_quartic_bounds`: rigorous interval verification of the binary row of Table 2
  (`68`, `12,500,000`, `712,000,000`) under the Methods-derived 23-unit quantum throughput.
- `table2_fp16_quadratic_impractical`, `table2_int32_quadratic_impractical`: no oracle with
  `M ≥ 1` fp16 or int32 operations achieves quadratic speedup within `10 ^ 6` seconds against
  either the ASIC or the A100 GPU (`main.tex:363`).
- `serial_gpu_fp16_slowdown_and_budget`: exact `97,500x` slowdown and `55,125`-op quadratic
  budget for a 2 GHz serial classical processor (`main.tex:430`).
- `binary_table1_literal_discrepancy`, `methods_total_ops_1e6_discrepancy`: formal verification
  of the internal arithmetic discrepancies between Table 1 (`235 kop/s`), `main.tex:435`
  (`7, 4, 2,350 Gop`), and Table 2 (`68, 12,500,000, 712,000,000`).
-/

public section

namespace Papers.arxiv_2307_00523

/-- Target wall-clock runtime budget `10 ^ 6` seconds (roughly two weeks, `main.tex:346, 433`). -/
def twoWeekBudget : ℝ :=
  10 ^ 6

/-- Exact value of `twoWeekBudget`. -/
theorem twoWeekBudget_eq : twoWeekBudget = 10 ^ 6 := by
  unfold twoWeekBudget
  rfl

/-- Positivity of `twoWeekBudget`. -/
theorem twoWeekBudget_pos : 0 < twoWeekBudget := by
  unfold twoWeekBudget
  norm_num

private lemma lt_of_sq_lt_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  nlinarith

private lemma lt_of_cube_lt_cube {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 3 < b ^ 3) :
    a < b := by
  have hfac : b ^ 3 - a ^ 3 = (b - a) * (b ^ 2 + a * b + a ^ 2) := by ring
  have hpos : 0 < b ^ 3 - a ^ 3 := sub_pos.mpr h
  have hnonneg : 0 ≤ b ^ 2 + a * b + a ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg b]
  by_contra hle
  push Not at hle
  have hnonpos : (b - a) * (b ^ 2 + a * b + a ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hnonneg
  linarith

private lemma maxOracleOps_three_bounds_of_sq {R_c R_q lo hi : ℝ} (hRc : 0 < R_c) (hRq : 0 < R_q)
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (h1 : lo ^ 2 < twoWeekBudget ^ 2 * (R_q ^ 3 / R_c))
    (h2 : twoWeekBudget ^ 2 * (R_q ^ 3 / R_c) < hi ^ 2) :
    lo < maxOracleOps twoWeekBudget R_c⁻¹ R_q⁻¹ 3 ∧
      maxOracleOps twoWeekBudget R_c⁻¹ R_q⁻¹ 3 < hi := by
  have hm : 0 ≤ maxOracleOps twoWeekBudget R_c⁻¹ R_q⁻¹ 3 :=
    (maxOracleOps_pos twoWeekBudget_pos (inv_pos.mpr hRc) (inv_pos.mpr hRq)).le
  have hsq := maxOracleOps_three_sq_of_throughput hRc hRq twoWeekBudget
  exact ⟨lt_of_sq_lt_sq hlo hm (by rwa [hsq]), lt_of_sq_lt_sq hm hhi (by rwa [hsq])⟩

private lemma maxOracleOps_four_bounds_of_cube {R_c R_q lo hi : ℝ} (hRc : 0 < R_c) (hRq : 0 < R_q)
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (h1 : lo ^ 3 < twoWeekBudget ^ 3 * (R_q ^ 4 / R_c))
    (h2 : twoWeekBudget ^ 3 * (R_q ^ 4 / R_c) < hi ^ 3) :
    lo < maxOracleOps twoWeekBudget R_c⁻¹ R_q⁻¹ 4 ∧
      maxOracleOps twoWeekBudget R_c⁻¹ R_q⁻¹ 4 < hi := by
  have hm : 0 ≤ maxOracleOps twoWeekBudget R_c⁻¹ R_q⁻¹ 4 :=
    (maxOracleOps_pos twoWeekBudget_pos (inv_pos.mpr hRc) (inv_pos.mpr hRq)).le
  have hc := maxOracleOps_four_cube_of_throughput hRc hRq twoWeekBudget
  exact ⟨lt_of_cube_lt_cube hlo hm (by rwa [hc]), lt_of_cube_lt_cube hm hhi (by rwa [hc])⟩

section PerformanceGap

/-- Across all three datatypes (fp16, int32, binary), the ASIC-to-quantum per-operation
throughput gap — and therefore the quadratic crossover query count `crossoverQueries` —
exceeds `10 ^ 10` (`main.tex:346`). -/
theorem asic_quantum_gap_gt_ten_pow_ten :
    10 ^ 10 < crossoverQueries asicFp16Spec.throughput⁻¹ quantumFp16Spec.throughput⁻¹ 2 ∧
    10 ^ 10 < crossoverQueries asicInt32Spec.throughput⁻¹ quantumInt32Spec.throughput⁻¹ 2 ∧
    10 ^ 10 < crossoverQueries asicBinarySpec.throughput⁻¹ quantumBinarySpec.throughput⁻¹ 2 := by
  rw [crossoverQueries_two_of_throughput, crossoverQueries_two_of_throughput,
    crossoverQueries_two_of_throughput, asicFp16Spec_throughput_eq, asicInt32Spec_throughput_eq,
    asicBinarySpec_throughput_eq, quantumFp16Spec_metrics.2.2.2,
    quantumInt32Spec_metrics.2.2.2.1, quantumBinarySpec_metrics.2.2.1]
  norm_num

/-- For the A100 GPU, the GPU-to-quantum throughput gap exceeds `10 ^ 10` for fp16 and int32,
while for binary under the Methods-derived `2.3` Mop/s quantum rate it is about `2.17 × 10 ^ 9`
(below `10 ^ 10`, unlike the `2.12 × 10 ^ 10` ratio under Table 1's literal `235` kop/s). -/
theorem gpu_quantum_gap_bounds :
    10 ^ 10 < crossoverQueries a100Fp16Throughput⁻¹ quantumFp16Spec.throughput⁻¹ 2 ∧
    10 ^ 10 < crossoverQueries a100Int32Throughput⁻¹ quantumInt32Spec.throughput⁻¹ 2 ∧
    crossoverQueries a100BinaryThroughput⁻¹ quantumBinarySpec.throughput⁻¹ 2 < 2.2 * 10 ^ 9 := by
  rw [crossoverQueries_two_of_throughput, crossoverQueries_two_of_throughput,
    crossoverQueries_two_of_throughput, a100Fp16Throughput_eq, a100Int32Throughput_eq,
    a100BinaryThroughput_eq, quantumFp16Spec_metrics.2.2.2,
    quantumInt32Spec_metrics.2.2.2.1, quantumBinarySpec_metrics.2.2.1]
  norm_num

end PerformanceGap

section Table2Fp16

/-- Table 2 fp16 quadratic speedup (`main.tex:354`, reported `0.2`): `M_max ∈ (0.199, 0.200)`
against the exact ASIC throughput and `M_max ∈ (0.200, 0.201)` against Table 1's rounded
`550` Top/s ASIC throughput. -/
theorem table2_fp16_quadratic_bounds :
    (0.199 < maxOracleOps twoWeekBudget asicFp16Spec.throughput⁻¹
        quantumFp16Spec.throughput⁻¹ 2 ∧
      maxOracleOps twoWeekBudget asicFp16Spec.throughput⁻¹
        quantumFp16Spec.throughput⁻¹ 2 < 0.200) ∧
    (0.200 < maxOracleOps twoWeekBudget table1AsicFp16Throughput⁻¹
        quantumFp16Spec.throughput⁻¹ 2 ∧
      maxOracleOps twoWeekBudget table1AsicFp16Throughput⁻¹
        quantumFp16Spec.throughput⁻¹ 2 < 0.201) := by
  have hRq : 0 < quantumFp16Spec.throughput := by rw [quantumFp16Spec_metrics.2.2.2]; norm_num
  rw [maxOracleOps_two_of_throughput hRq, maxOracleOps_two_of_throughput hRq,
    twoWeekBudget_eq, asicFp16Spec_throughput_eq, table1AsicFp16Throughput_eq,
    quantumFp16Spec_metrics.2.2.2]
  norm_num

/-- Table 2 fp16 cubic speedup (`main.tex:354`, reported `45,800`): `M_max ∈ (45750, 45751)`
for exact ASIC throughput and `M_max ∈ (45877, 45878)` for Table 1's rounded `550` Top/s. -/
theorem table2_fp16_cubic_bounds :
    (45750 < maxOracleOps twoWeekBudget asicFp16Spec.throughput⁻¹
        quantumFp16Spec.throughput⁻¹ 3 ∧
      maxOracleOps twoWeekBudget asicFp16Spec.throughput⁻¹
        quantumFp16Spec.throughput⁻¹ 3 < 45751) ∧
    (45877 < maxOracleOps twoWeekBudget table1AsicFp16Throughput⁻¹
        quantumFp16Spec.throughput⁻¹ 3 ∧
      maxOracleOps twoWeekBudget table1AsicFp16Throughput⁻¹
        quantumFp16Spec.throughput⁻¹ 3 < 45878) := by
  have hRc : 0 < asicFp16Spec.throughput := asic_throughputs_pos.1
  have hRc1 : 0 < table1AsicFp16Throughput := by rw [table1AsicFp16Throughput_eq]; norm_num
  have hRq : 0 < quantumFp16Spec.throughput := by rw [quantumFp16Spec_metrics.2.2.2]; norm_num
  refine ⟨maxOracleOps_three_bounds_of_sq hRc hRq (by norm_num) (by norm_num) ?_ ?_,
          maxOracleOps_three_bounds_of_sq hRc1 hRq (by norm_num) (by norm_num) ?_ ?_⟩
  · rw [twoWeekBudget_eq, asicFp16Spec_throughput_eq, quantumFp16Spec_metrics.2.2.2]; norm_num
  · rw [twoWeekBudget_eq, asicFp16Spec_throughput_eq, quantumFp16Spec_metrics.2.2.2]; norm_num
  · rw [twoWeekBudget_eq, table1AsicFp16Throughput_eq, quantumFp16Spec_metrics.2.2.2]; norm_num
  · rw [twoWeekBudget_eq, table1AsicFp16Throughput_eq, quantumFp16Spec_metrics.2.2.2]; norm_num

/-- Table 2 fp16 quartic speedup (`main.tex:354`, reported `2,800,000`):
`M_max ∈ (2801000, 2802000)` for exact ASIC throughput and `M_max ∈ (2806000, 2807000)` for
Table 1's rounded `550` Top/s. -/
theorem table2_fp16_quartic_bounds :
    (2801000 < maxOracleOps twoWeekBudget asicFp16Spec.throughput⁻¹
        quantumFp16Spec.throughput⁻¹ 4 ∧
      maxOracleOps twoWeekBudget asicFp16Spec.throughput⁻¹
        quantumFp16Spec.throughput⁻¹ 4 < 2802000) ∧
    (2806000 < maxOracleOps twoWeekBudget table1AsicFp16Throughput⁻¹
        quantumFp16Spec.throughput⁻¹ 4 ∧
      maxOracleOps twoWeekBudget table1AsicFp16Throughput⁻¹
        quantumFp16Spec.throughput⁻¹ 4 < 2807000) := by
  have hRc : 0 < asicFp16Spec.throughput := asic_throughputs_pos.1
  have hRc1 : 0 < table1AsicFp16Throughput := by rw [table1AsicFp16Throughput_eq]; norm_num
  have hRq : 0 < quantumFp16Spec.throughput := by rw [quantumFp16Spec_metrics.2.2.2]; norm_num
  refine ⟨maxOracleOps_four_bounds_of_cube hRc hRq (by norm_num) (by norm_num) ?_ ?_,
          maxOracleOps_four_bounds_of_cube hRc1 hRq (by norm_num) (by norm_num) ?_ ?_⟩
  · rw [twoWeekBudget_eq, asicFp16Spec_throughput_eq, quantumFp16Spec_metrics.2.2.2]; norm_num
  · rw [twoWeekBudget_eq, asicFp16Spec_throughput_eq, quantumFp16Spec_metrics.2.2.2]; norm_num
  · rw [twoWeekBudget_eq, table1AsicFp16Throughput_eq, quantumFp16Spec_metrics.2.2.2]; norm_num
  · rw [twoWeekBudget_eq, table1AsicFp16Throughput_eq, quantumFp16Spec_metrics.2.2.2]; norm_num

/-- **Impracticality of quadratic speedup for fp16** (`main.tex:363`): for any oracle with
`M ≥ 1` fp16 operations, no positive query count achieves quadratic speedup within `10 ^ 6`
seconds against either the ASIC or the A100 GPU; moreover, the ASIC crossover time exceeds
`5 × 10 ^ 6` seconds (nearly two months). -/
theorem table2_fp16_quadratic_impractical {M : ℝ} (hM : 1 ≤ M) :
    (¬ ∃ N > 0, HasPracticalSpeedup twoWeekBudget N M
        asicFp16Spec.throughput⁻¹ quantumFp16Spec.throughput⁻¹ 2) ∧
    (¬ ∃ N > 0, HasPracticalSpeedup twoWeekBudget N M
        a100Fp16Throughput⁻¹ quantumFp16Spec.throughput⁻¹ 2) ∧
    5 * 10 ^ 6 < crossoverTime M asicFp16Spec.throughput⁻¹ quantumFp16Spec.throughput⁻¹ 2 := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hRc : 0 < asicFp16Spec.throughput := asic_throughputs_pos.1
  have hRg : 0 < a100Fp16Throughput := by rw [a100Fp16Throughput_eq]; norm_num
  have hRq : 0 < quantumFp16Spec.throughput := by rw [quantumFp16Spec_metrics.2.2.2]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [exists_practicalSpeedup_iff hMpos (inv_pos.mpr hRc) (inv_pos.mpr hRq) (by norm_num)]
    linarith [table2_fp16_quadratic_bounds.1.2]
  · rw [exists_practicalSpeedup_iff hMpos (inv_pos.mpr hRg) (inv_pos.mpr hRq) (by norm_num),
      maxOracleOps_two_of_throughput hRq, twoWeekBudget_eq, a100Fp16Throughput_eq,
      quantumFp16Spec_metrics.2.2.2]
    linarith [show (10 ^ 6 : ℝ) * (10500 ^ 2 / (195 * 10 ^ 12)) < 1 by norm_num]
  · rw [crossoverTime_two_of_throughput hRq, asicFp16Spec_throughput_eq,
      quantumFp16Spec_metrics.2.2.2]
    have hunit : (5 * 10 ^ 6 : ℝ) <
        ((271 : ℝ) * 10 ^ 14 / 49) / 10500 ^ 2 := by norm_num
    nlinarith

end Table2Fp16

section Table2Int32

/-- Table 2 int32 quadratic speedup (`main.tex:355`, reported `0.003`): `M_max ∈ (0.00320, 0.00321)`
for both the exact Methods values and Table 1's rounded values (`215` Top/s, `0.83` kop/s). -/
theorem table2_int32_quadratic_bounds :
    (0.00320 < maxOracleOps twoWeekBudget asicInt32Spec.throughput⁻¹
        quantumInt32Spec.throughput⁻¹ 2 ∧
      maxOracleOps twoWeekBudget asicInt32Spec.throughput⁻¹
        quantumInt32Spec.throughput⁻¹ 2 < 0.00321) ∧
    (0.00320 < maxOracleOps twoWeekBudget table1AsicInt32Throughput⁻¹
        table1QuantumInt32Throughput⁻¹ 2 ∧
      maxOracleOps twoWeekBudget table1AsicInt32Throughput⁻¹
        table1QuantumInt32Throughput⁻¹ 2 < 0.00321) := by
  have hRq : 0 < quantumInt32Spec.throughput := by
    linarith [quantumInt32Spec_metrics.2.2.2.2.1]
  have hRq1 : 0 < table1QuantumInt32Throughput := by
    rw [table1QuantumInt32Throughput_eq]; norm_num
  rw [maxOracleOps_two_of_throughput hRq, maxOracleOps_two_of_throughput hRq1,
    twoWeekBudget_eq, asicInt32Spec_throughput_eq, table1AsicInt32Throughput_eq,
    quantumInt32Spec_metrics.2.2.2.1, table1QuantumInt32Throughput_eq]
  norm_num

/-- Table 2 int32 cubic speedup (`main.tex:355`, reported `1,630`): `M_max ∈ (1630, 1631)` for
both the exact Methods values and Table 1's rounded values. -/
theorem table2_int32_cubic_bounds :
    (1630 < maxOracleOps twoWeekBudget asicInt32Spec.throughput⁻¹
        quantumInt32Spec.throughput⁻¹ 3 ∧
      maxOracleOps twoWeekBudget asicInt32Spec.throughput⁻¹
        quantumInt32Spec.throughput⁻¹ 3 < 1631) ∧
    (1630 < maxOracleOps twoWeekBudget table1AsicInt32Throughput⁻¹
        table1QuantumInt32Throughput⁻¹ 3 ∧
      maxOracleOps twoWeekBudget table1AsicInt32Throughput⁻¹
        table1QuantumInt32Throughput⁻¹ 3 < 1631) := by
  have hRc : 0 < asicInt32Spec.throughput := asic_throughputs_pos.2.1
  have hRc1 : 0 < table1AsicInt32Throughput := by rw [table1AsicInt32Throughput_eq]; norm_num
  have hRq : 0 < quantumInt32Spec.throughput := by
    linarith [quantumInt32Spec_metrics.2.2.2.2.1]
  have hRq1 : 0 < table1QuantumInt32Throughput := by
    rw [table1QuantumInt32Throughput_eq]; norm_num
  refine ⟨maxOracleOps_three_bounds_of_sq hRc hRq (by norm_num) (by norm_num) ?_ ?_,
          maxOracleOps_three_bounds_of_sq hRc1 hRq1 (by norm_num) (by norm_num) ?_ ?_⟩
  · rw [twoWeekBudget_eq, asicInt32Spec_throughput_eq, quantumInt32Spec_metrics.2.2.2.1]; norm_num
  · rw [twoWeekBudget_eq, asicInt32Spec_throughput_eq, quantumInt32Spec_metrics.2.2.2.1]; norm_num
  · rw [twoWeekBudget_eq, table1AsicInt32Throughput_eq, table1QuantumInt32Throughput_eq]; norm_num
  · rw [twoWeekBudget_eq, table1AsicInt32Throughput_eq, table1QuantumInt32Throughput_eq]; norm_num

/-- Table 2 int32 quartic speedup (`main.tex:355`, reported `130,000`):
`M_max ∈ (130200, 130300)` for both the exact Methods values and Table 1's rounded values. -/
theorem table2_int32_quartic_bounds :
    (130200 < maxOracleOps twoWeekBudget asicInt32Spec.throughput⁻¹
        quantumInt32Spec.throughput⁻¹ 4 ∧
      maxOracleOps twoWeekBudget asicInt32Spec.throughput⁻¹
        quantumInt32Spec.throughput⁻¹ 4 < 130300) ∧
    (130200 < maxOracleOps twoWeekBudget table1AsicInt32Throughput⁻¹
        table1QuantumInt32Throughput⁻¹ 4 ∧
      maxOracleOps twoWeekBudget table1AsicInt32Throughput⁻¹
        table1QuantumInt32Throughput⁻¹ 4 < 130300) := by
  have hRc : 0 < asicInt32Spec.throughput := asic_throughputs_pos.2.1
  have hRc1 : 0 < table1AsicInt32Throughput := by rw [table1AsicInt32Throughput_eq]; norm_num
  have hRq : 0 < quantumInt32Spec.throughput := by
    linarith [quantumInt32Spec_metrics.2.2.2.2.1]
  have hRq1 : 0 < table1QuantumInt32Throughput := by
    rw [table1QuantumInt32Throughput_eq]; norm_num
  refine ⟨maxOracleOps_four_bounds_of_cube hRc hRq (by norm_num) (by norm_num) ?_ ?_,
          maxOracleOps_four_bounds_of_cube hRc1 hRq1 (by norm_num) (by norm_num) ?_ ?_⟩
  · rw [twoWeekBudget_eq, asicInt32Spec_throughput_eq, quantumInt32Spec_metrics.2.2.2.1]; norm_num
  · rw [twoWeekBudget_eq, asicInt32Spec_throughput_eq, quantumInt32Spec_metrics.2.2.2.1]; norm_num
  · rw [twoWeekBudget_eq, table1AsicInt32Throughput_eq, table1QuantumInt32Throughput_eq]; norm_num
  · rw [twoWeekBudget_eq, table1AsicInt32Throughput_eq, table1QuantumInt32Throughput_eq]; norm_num

/-- **Impracticality of quadratic speedup for int32** (`main.tex:363`): for any oracle with
`M ≥ 1` 32-bit integer operations, no positive query count achieves quadratic speedup within
`10 ^ 6` seconds against either the ASIC or the A100 GPU, and the ASIC crossover time exceeds
`3.1 × 10 ^ 8` seconds (almost 10 years). -/
theorem table2_int32_quadratic_impractical {M : ℝ} (hM : 1 ≤ M) :
    (¬ ∃ N > 0, HasPracticalSpeedup twoWeekBudget N M
        asicInt32Spec.throughput⁻¹ quantumInt32Spec.throughput⁻¹ 2) ∧
    (¬ ∃ N > 0, HasPracticalSpeedup twoWeekBudget N M
        a100Int32Throughput⁻¹ quantumInt32Spec.throughput⁻¹ 2) ∧
    3.1 * 10 ^ 8 < crossoverTime M asicInt32Spec.throughput⁻¹ quantumInt32Spec.throughput⁻¹ 2 := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hRc : 0 < asicInt32Spec.throughput := asic_throughputs_pos.2.1
  have hRg : 0 < a100Int32Throughput := by rw [a100Int32Throughput_eq]; norm_num
  have hRq : 0 < quantumInt32Spec.throughput := by
    linarith [quantumInt32Spec_metrics.2.2.2.2.1]
  refine ⟨?_, ?_, ?_⟩
  · rw [exists_practicalSpeedup_iff hMpos (inv_pos.mpr hRc) (inv_pos.mpr hRq) (by norm_num)]
    linarith [table2_int32_quadratic_bounds.1.2]
  · rw [exists_practicalSpeedup_iff hMpos (inv_pos.mpr hRg) (inv_pos.mpr hRq) (by norm_num),
      maxOracleOps_two_of_throughput hRq, twoWeekBudget_eq, a100Int32Throughput_eq,
      quantumInt32Spec_metrics.2.2.2.1]
    linarith [show (10 ^ 6 : ℝ) * (((17 * 10 ^ 5 : ℝ) / 2048) ^ 2 / (9.75 * 10 ^ 12)) < 1 by
      norm_num]
  · rw [crossoverTime_two_of_throughput hRq, asicInt32Spec_throughput_eq,
      quantumInt32Spec_metrics.2.2.2.1]
    have hunit : (3.1 * 10 ^ 8 : ℝ) <
        ((271 : ℝ) * 10 ^ 14 / 126) / ((17 * 10 ^ 5 : ℝ) / 2048) ^ 2 := by norm_num
    nlinarith

end Table2Int32

section Table2Binary

/-- Table 2 binary quadratic speedup (`main.tex:356, 363`, reported `68`): using the
Methods-derived 23-unit quantum throughput (`2.3` Mop/s) against the exact ASIC binary
throughput (`77.43` Pop/s), `M_max ∈ (68.3, 68.4)`. -/
theorem table2_binary_quadratic_bounds :
    68.3 < maxOracleOps twoWeekBudget asicBinarySpec.throughput⁻¹
        quantumBinarySpec.throughput⁻¹ 2 ∧
    maxOracleOps twoWeekBudget asicBinarySpec.throughput⁻¹
        quantumBinarySpec.throughput⁻¹ 2 < 68.4 := by
  have hRq : 0 < quantumBinarySpec.throughput := by rw [quantumBinarySpec_metrics.2.2.1]; norm_num
  rw [maxOracleOps_two_of_throughput hRq, twoWeekBudget_eq, asicBinarySpec_throughput_eq,
    quantumBinarySpec_metrics.2.2.1]
  norm_num

/-- **At most 68 binary logical operations** (`main.tex:363`): any positive integer oracle
operation count `M : ℕ` achieving practical quadratic speedup within `10 ^ 6` seconds satisfies
`M ≤ 68`. -/
theorem table2_binary_quadratic_nat_le_68 {M : ℕ} (hM : 0 < M)
    (h : ∃ N > 0, HasPracticalSpeedup twoWeekBudget N (M : ℝ)
        asicBinarySpec.throughput⁻¹ quantumBinarySpec.throughput⁻¹ 2) :
    M ≤ 68 := by
  have hRc : 0 < asicBinarySpec.throughput := asic_throughputs_pos.2.2
  have hRq : 0 < quantumBinarySpec.throughput := by rw [quantumBinarySpec_metrics.2.2.1]; norm_num
  have hle := (exists_practicalSpeedup_iff (Nat.cast_pos.mpr hM)
    (inv_pos.mpr hRc) (inv_pos.mpr hRq) (by norm_num)).mp h
  have hlt : (M : ℝ) < 69 := lt_trans (lt_of_le_of_lt hle table2_binary_quadratic_bounds.2)
    (by norm_num)
  have hnat : M < 69 := by exact_mod_cast hlt
  omega

/-- **Sharpness / non-vacuity witness at `M = 68`**: `68` binary logical operations per oracle
call strictly achieves practical quadratic quantum speedup within `10 ^ 6` seconds under the
paper's hardware model (`main.tex:356, 363`). -/
theorem table2_binary_quadratic_nat_68_achievable :
    ∃ N > 0, HasStrictPracticalSpeedup twoWeekBudget N (68 : ℝ)
      asicBinarySpec.throughput⁻¹ quantumBinarySpec.throughput⁻¹ 2 := by
  have hRc : 0 < asicBinarySpec.throughput := asic_throughputs_pos.2.2
  have hRq : 0 < quantumBinarySpec.throughput := by rw [quantumBinarySpec_metrics.2.2.1]; norm_num
  rw [exists_strictPracticalSpeedup_iff (by norm_num) (inv_pos.mpr hRc)
    (inv_pos.mpr hRq) (by norm_num)]
  linarith [table2_binary_quadratic_bounds.1]

/-- Table 2 binary cubic speedup (`main.tex:356`, reported `12,500,000`):
`M_max ∈ (12535000, 12536000)`. -/
theorem table2_binary_cubic_bounds :
    12535000 < maxOracleOps twoWeekBudget asicBinarySpec.throughput⁻¹
        quantumBinarySpec.throughput⁻¹ 3 ∧
    maxOracleOps twoWeekBudget asicBinarySpec.throughput⁻¹
        quantumBinarySpec.throughput⁻¹ 3 < 12536000 := by
  have hRc : 0 < asicBinarySpec.throughput := asic_throughputs_pos.2.2
  have hRq : 0 < quantumBinarySpec.throughput := by rw [quantumBinarySpec_metrics.2.2.1]; norm_num
  refine maxOracleOps_three_bounds_of_sq hRc hRq (by norm_num) (by norm_num) ?_ ?_
  · rw [twoWeekBudget_eq, asicBinarySpec_throughput_eq, quantumBinarySpec_metrics.2.2.1]; norm_num
  · rw [twoWeekBudget_eq, asicBinarySpec_throughput_eq, quantumBinarySpec_metrics.2.2.1]; norm_num

/-- Table 2 binary quartic speedup (`main.tex:356`, reported `712,000,000`):
`M_max ∈ (712300000, 712400000)`. -/
theorem table2_binary_quartic_bounds :
    712300000 < maxOracleOps twoWeekBudget asicBinarySpec.throughput⁻¹
        quantumBinarySpec.throughput⁻¹ 4 ∧
    maxOracleOps twoWeekBudget asicBinarySpec.throughput⁻¹
        quantumBinarySpec.throughput⁻¹ 4 < 712400000 := by
  have hRc : 0 < asicBinarySpec.throughput := asic_throughputs_pos.2.2
  have hRq : 0 < quantumBinarySpec.throughput := by rw [quantumBinarySpec_metrics.2.2.1]; norm_num
  refine maxOracleOps_four_bounds_of_cube hRc hRq (by norm_num) (by norm_num) ?_ ?_
  · rw [twoWeekBudget_eq, asicBinarySpec_throughput_eq, quantumBinarySpec_metrics.2.2.1]; norm_num
  · rw [twoWeekBudget_eq, asicBinarySpec_throughput_eq, quantumBinarySpec_metrics.2.2.1]; norm_num

end Table2Binary

section ParallelismAndConsistency

/-- **Parallelism note (`main.tex:430`)**: restricting the classical computer to one operation
per cycle at `2` GHz (`2 × 10 ^ 9` op/s) slows down the A100 GPU fp16 peak throughput by
exactly `97,500x` (reported as "about 100,000 times") and increases the quadratic fp16 oracle
budget to exactly `55,125` operations within `10 ^ 6` seconds. -/
theorem serial_gpu_fp16_slowdown_and_budget :
    a100Fp16Throughput / (2 * 10 ^ 9 : ℝ) = 97500 ∧
      maxOracleOps twoWeekBudget (2 * 10 ^ 9 : ℝ)⁻¹ quantumFp16Spec.throughput⁻¹ 2 = 55125 := by
  have hRq : 0 < quantumFp16Spec.throughput := by rw [quantumFp16Spec_metrics.2.2.2]; norm_num
  rw [maxOracleOps_two_of_throughput hRq, twoWeekBudget_eq, a100Fp16Throughput_eq,
    quantumFp16Spec_metrics.2.2.2]
  norm_num

/-- **Formalization note on Table 1's literal `235` kop/s binary rate (`main.tex:333, 356`)**:
plugging the printed `235` kop/s (`table1QuantumBinaryLiteralThroughput`) into the Table 2
crossover formula against `asicBinarySpec.throughput` produces `M_max < 0.72` for `k = 2`,
`M_max < 411,000` for `k = 3`, and `M_max < 34,100,000` for `k = 4` — well below Table 2's
`68`, `12,500,000`, and `712,000,000`, confirming that Table 2 uses the Methods-derived
`2.3` Mop/s rate rather than Table 1's printed `235` kop/s. -/
theorem binary_table1_literal_discrepancy :
    maxOracleOps twoWeekBudget asicBinarySpec.throughput⁻¹
        table1QuantumBinaryLiteralThroughput⁻¹ 2 < 0.72 ∧
    maxOracleOps twoWeekBudget asicBinarySpec.throughput⁻¹
        table1QuantumBinaryLiteralThroughput⁻¹ 3 < 411000 ∧
    maxOracleOps twoWeekBudget asicBinarySpec.throughput⁻¹
        table1QuantumBinaryLiteralThroughput⁻¹ 4 < 34100000 := by
  have hRc : 0 < asicBinarySpec.throughput := asic_throughputs_pos.2.2
  have hRq : 0 < table1QuantumBinaryLiteralThroughput := by
    rw [table1QuantumBinaryLiteralThroughput_eq]; norm_num
  have h3 := (maxOracleOps_three_bounds_of_sq hRc hRq (by norm_num) (by norm_num)
    (lo := 0) (hi := 411000)
    (by rw [twoWeekBudget_eq, asicBinarySpec_throughput_eq,
          table1QuantumBinaryLiteralThroughput_eq]; norm_num)
    (by rw [twoWeekBudget_eq, asicBinarySpec_throughput_eq,
          table1QuantumBinaryLiteralThroughput_eq]; norm_num)).2
  have h4 := (maxOracleOps_four_bounds_of_cube hRc hRq (by norm_num) (by norm_num)
    (lo := 0) (hi := 34100000)
    (by rw [twoWeekBudget_eq, asicBinarySpec_throughput_eq,
          table1QuantumBinaryLiteralThroughput_eq]; norm_num)
    (by rw [twoWeekBudget_eq, asicBinarySpec_throughput_eq,
          table1QuantumBinaryLiteralThroughput_eq]; norm_num)).2
  refine ⟨?_, h3, h4⟩
  rw [maxOracleOps_two_of_throughput hRq, twoWeekBudget_eq, asicBinarySpec_throughput_eq,
    table1QuantumBinaryLiteralThroughput_eq]
  norm_num

/-- **Formalization note on `main.tex:435` total operations in `10 ^ 6` seconds**: multiplying
the three ASIC throughputs by `10 ^ 6` s yields `0.553`, `0.215`, `77.43` Zop (consistent with
`0.55`, `0.22`, `77.4` Zop in `main.tex:435`), whereas multiplying Table 1's quantum throughputs
by `10 ^ 6` s yields `10.5` Gop (not `7` Gop), `0.83` Gop (not `4` Gop), and `235` Gop under
the printed `235` kop/s (whereas the unfloored Methods binary rate yields `≈ 2,345` Gop,
consistent with `2,350` Gop in `main.tex:435`). -/
theorem methods_total_ops_1e6_discrepancy :
    quantumFp16Spec.throughput * twoWeekBudget = 10.5 * 10 ^ 9 ∧
      quantumFp16Spec.throughput * twoWeekBudget ≠ 7 * 10 ^ 9 ∧
    table1QuantumInt32Throughput * twoWeekBudget = 0.83 * 10 ^ 9 ∧
      table1QuantumInt32Throughput * twoWeekBudget ≠ 4 * 10 ^ 9 ∧
    table1QuantumBinaryLiteralThroughput * twoWeekBudget = 235 * 10 ^ 9 ∧
      table1QuantumBinaryLiteralThroughput * twoWeekBudget ≠ 2350 * 10 ^ 9 ∧
    2344 * 10 ^ 9 < quantumBinarySpec.fractionalThroughput * twoWeekBudget ∧
      quantumBinarySpec.fractionalThroughput * twoWeekBudget < 2345 * 10 ^ 9 := by
  have hfr := quantumBinarySpec_metrics.2.2.2
  rw [quantumFp16Spec_metrics.2.2.2, table1QuantumInt32Throughput_eq,
    table1QuantumBinaryLiteralThroughput_eq, twoWeekBudget_eq]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by linarith [hfr.1], by linarith [hfr.2]⟩

end ParallelismAndConsistency

end Papers.arxiv_2307_00523
