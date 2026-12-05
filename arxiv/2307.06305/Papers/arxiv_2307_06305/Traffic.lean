module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Saak, Jonas Schulze,
   "Diagonally-Addressed Matrix Nicknack: How to improve SpMV performance", arXiv:2307.06305v1,
   https://arxiv.org/abs/2307.06305, DOI: https://doi.org/10.1002/pamm.202300228. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.CompressedSparseRow

/-!
# Memory-Bound Roofline Law, Sparse Matrix Byte Traffic, and SpMV Throughput

Formalization of the memory-bound Roofline performance model, sparse matrix and bookkeeping byte
traffic, the `Janna/Bump_2911` traffic-reduction analysis, asymptotic data-type transition ratios
and multi-precision speedups, and Sparse Matrix-Vector Multiplication (SpMV) work, performance,
full vector-inclusive byte traffic, and relative throughput from Jens Saak and Jonas Schulze,
*Diagonally-Addressed Matrix Nicknack: How to improve SpMV performance* (`arXiv:2307.06305`,
`DAMN-SpMV/body.tex` and `figures/traffic.tex`).

## Main declarations

- **Memory-bound Roofline model (`body.tex:20-35`)**: `opPerf`, `opPerf_def`,
  `opThroughput`, `opThroughput_def`, `memory_bound_perf_ratio`,
  `memory_bound_perf_ratio_of_throughput_eq`, `memory_bound_perf_lt_iff_traffic_lt`,
  `memory_bound_speedup_gt_one_iff_traffic_lt`.
- **Matrix-related & bookkeeping byte traffic (`body.tex:208-219, 519-521`)**:
  `bookkeepingTraffic`, `bookkeepingTraffic_def`, `matrixTraffic`,
  `matrixTraffic_def`, `matrixTraffic_eq_bookkeeping_add_values`,
  `CSR.byteTraffic`, `StrictCSR.byteTraffic`, `StrictCSR.nnz_toMatrix`,
  `StrictCSR.byteTraffic_eq_matrixTraffic_toMatrix`,
  `bookkeepingTraffic_strict_lt_of_iindex_lt`,
  `matrixTraffic_strict_lt_of_iindex_lt`, `bookkeepingTraffic_half_iindex_ratio`,
  `bookkeepingTraffic_half_iindex_bounds`,
  `bookkeepingTraffic_half_iindex_eq_half_iff`,
  `bookkeepingTraffic_half_iindex_le_half_add`.
- **Example 3 — `Janna/Bump_2911` byte & MiB reductions (`body.tex:220-241`)**:
  `mibBytes`, `nearestMiB`, `bump2911Rows`, `bump2911Nnz`,
  `bump2911Bandwidth`, `bump2911_index_bounds`, `bump2911_avg_nnz_per_row`,
  `bump2911_component_bytes_and_mib`, `bump2911_bookkeeping_bytes_per_nnz`,
  `bump2911_mib_reduction_fractions`, `bump2911_exact_byte_reductions`.
- **Asymptotic traffic ratios, Figure 3, & multi-precision speedups (`body.tex:243-284`,
  `figures/traffic.tex`)**: `ScalarFmt`, `ScalarFmt.byteSize`, `IndexFmt`,
  `IndexFmt.byteSize`, `asymptoticTrafficRatio`,
  `matrixTraffic_zero_oindex_div_eq`,
  `matrixTraffic_zero_oindex_div_eq_asymptoticTrafficRatio`,
  `fig3_iso_index_int32`, `fig3_iso_index_int16`, `fig3_iso_index_int8`,
  `fig3_iso_index_dense`, `fig3_iso_scalar_int32_to_int16`,
  `fig3_iso_scalar_int16_to_int8`, `fig3_example3_asymptotic_reductions`,
  `scalar_halving_traffic_ratio_dense`, `scalar_halving_traffic_ratio_strict_mono`,
  `multiprecision_float64_to_float32_speedups`,
  `multiprecision_roofline_perf_ratios`.
- **SpMV work, performance, full traffic, & relative throughput (`body.tex:314-346, 446-448`)**:
  `spmvWork`, `CSR.spmvWork`, `StrictCSR.spmvWork`, `spmvPerf`,
  `spmvRelPerf`, `spmvPerf_div_eq_inv_time_ratio`, `spmvTotalTraffic`,
  `spmvTotalTrafficRW`, `CSR.spmvTotalTraffic`, `CSR.spmvTotalTrafficRW`,
  `StrictCSR.spmvTotalTraffic`, `spmvTotalTraffic_sub_of_iindex_le`,
  `spmvTotalTrafficRW_sub_of_iindex_le`, `spmvTotalTraffic_ratio_bounds`,
  `spmvTotalTrafficRW_ratio_bounds`, `spmvTotalTraffic_ratio_sub_le_div_nnz`,
  `spmvTotalTrafficRW_ratio_sub_le_div_nnz`, `spmvThroughput`,
  `spmvRelThroughput`, `spmvThroughput_div_eq`,
  `spmvThroughput_div_eq_traffic_ratio_mul_perf_ratio`,
  `one_lt_spmvPerf_div_iff_traffic_ratio_lt_throughput_div`,
  `spmv_speedup_of_slight_throughput_drop`, `spmv_large_cache_benchmark_47_48`,
  `exists_csr_spmv_traffic_roofline_witness`.

## Source correspondence

- `\label{eq:memory-bound}` (`body.tex:20-35`): `opPerf`, `opThroughput`,
  `memory_bound_perf_ratio`, `memory_bound_perf_lt_iff_traffic_lt`.
- `\label{snippet:csr}` & `\label{eq:traffic}` (`body.tex:88-100, 208-219, 519-521`):
  `bookkeepingTraffic`, `matrixTraffic`, `CSR.byteTraffic`,
  `StrictCSR.byteTraffic`, `bookkeepingTraffic_half_iindex_ratio`,
  `bookkeepingTraffic_half_iindex_bounds`,
  `bookkeepingTraffic_half_iindex_le_half_add`.
- Example 3 (`Janna/Bump_2911`, `body.tex:220-241`): `bump2911_index_bounds`,
  `bump2911_avg_nnz_per_row`, `bump2911_component_bytes_and_mib`,
  `bump2911_bookkeeping_bytes_per_nnz`, `bump2911_mib_reduction_fractions`,
  `bump2911_exact_byte_reductions`.
- `\label{fig:traffic}` (`figures/traffic.tex`, `body.tex:243-284`): `ScalarFmt`,
  `IndexFmt`, `asymptoticTrafficRatio`,
  `matrixTraffic_zero_oindex_div_eq_asymptoticTrafficRatio`,
  `fig3_iso_index_int32`, `fig3_iso_index_int16`, `fig3_iso_index_int8`,
  `fig3_iso_index_dense`, `fig3_iso_scalar_int32_to_int16`,
  `fig3_iso_scalar_int16_to_int8`, `scalar_halving_traffic_ratio_strict_mono`,
  `multiprecision_float64_to_float32_speedups`,
  `multiprecision_roofline_perf_ratios`.
- `\label{sec:spmv}` (`body.tex:314-346, 446-448`): `spmvWork`, `spmvPerf`,
  `spmvRelPerf`, `spmvPerf_div_eq_inv_time_ratio`, `spmvTotalTraffic`,
  `spmvTotalTrafficRW`, `spmvThroughput`, `spmvRelThroughput`,
  `spmvThroughput_div_eq`, `spmvThroughput_div_eq_traffic_ratio_mul_perf_ratio`,
  `one_lt_spmvPerf_div_iff_traffic_ratio_lt_throughput_div`,
  `spmv_speedup_of_slight_throughput_drop`, `spmv_large_cache_benchmark_47_48`.

-/

@[expose] public section

namespace Papers.arxiv_2307_06305

open Matrix

/-! ### 1. Memory-Bound Roofline Performance Law -/

section Roofline

/-- Operational floating-point performance `P = W / t` [FLOP/s] for work `W` and runtime `t`. -/
noncomputable def opPerf (W t : ℝ) : ℝ := W / t

/-- Definitional unfolding of `Matrix.opPerf`. -/
theorem opPerf_def (W t : ℝ) : opPerf W t = W / t := rfl

/-- Positive work executed in positive elapsed time yields strictly positive performance. -/
theorem opPerf_pos {W t : ℝ} (hW : 0 < W) (ht : 0 < t) : 0 < opPerf W t := by
  rw [opPerf_def]; exact div_pos hW ht

/-- Positive work executed in positive elapsed time yields nonzero performance. -/
theorem opPerf_ne_zero {W t : ℝ} (hW : 0 < W) (ht : 0 < t) : opPerf W t ≠ 0 :=
  (opPerf_pos hW ht).ne'

/-- Ratio of operational performances at equal positive work `W > 0` equals `t₂ / t₁`. -/
theorem opPerf_div_opPerf {W t₁ t₂ : ℝ} (hW : 0 < W) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    opPerf W t₁ / opPerf W t₂ = t₂ / t₁ := by
  have hW' : W ≠ 0 := hW.ne'
  have ht₁' : t₁ ≠ 0 := ht₁.ne'
  have ht₂' : t₂ ≠ 0 := ht₂.ne'
  rw [opPerf_def, opPerf_def]; field_simp [hW', ht₁', ht₂']

/-- Operational memory throughput `traffic / t` [Byte/s] for byte traffic `traffic` and runtime
`t`. -/
noncomputable def opThroughput (traffic t : ℝ) : ℝ := traffic / t

/-- Definitional unfolding of `Matrix.opThroughput`. -/
theorem opThroughput_def (traffic t : ℝ) : opThroughput traffic t = traffic / t := rfl

/-- Positive byte traffic transferred in positive elapsed time yields positive throughput. -/
theorem opThroughput_pos {traffic t : ℝ} (htraffic : 0 < traffic) (ht : 0 < t) :
    0 < opThroughput traffic t := by
  rw [opThroughput_def]; exact div_pos htraffic ht

/-- Under achieved memory throughput `B` over positive runtime `t > 0`, `traffic = B * t`. -/
theorem traffic_eq_of_opThroughput_eq {traffic t B : ℝ} (ht : 0 < t)
    (hsat : opThroughput traffic t = B) : traffic = B * t := by
  rwa [opThroughput_def, div_eq_iff ht.ne'] at hsat

/-- Saturating a positive memory bandwidth `B > 0` over runtime `t > 0` transfers positive
traffic. -/
theorem traffic_pos_of_opThroughput_eq {traffic t B : ℝ} (hB : 0 < B) (ht : 0 < t)
    (hsat : opThroughput traffic t = B) : 0 < traffic := by
  rw [traffic_eq_of_opThroughput_eq ht hsat]; exact mul_pos hB ht

/-- Exact memory-bound Roofline performance law: for two executions performing equal positive work
`W > 0` at saturation of the same positive hardware memory bandwidth `B > 0`, the ratio of their
performances equals the inverse ratio of their memory traffics `traffic₂ / traffic₁`. -/
theorem memory_bound_perf_ratio {W B traffic₁ traffic₂ t₁ t₂ : ℝ}
    (hW : 0 < W) (hB : 0 < B) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hsat₁ : opThroughput traffic₁ t₁ = B) (hsat₂ : opThroughput traffic₂ t₂ = B) :
    opPerf W t₁ / opPerf W t₂ = traffic₂ / traffic₁ := by
  have hq₁ : traffic₁ = B * t₁ := traffic_eq_of_opThroughput_eq ht₁ hsat₁
  have hq₂ : traffic₂ = B * t₂ := traffic_eq_of_opThroughput_eq ht₂ hsat₂
  have hB' : B ≠ 0 := hB.ne'
  have ht₁' : t₁ ≠ 0 := ht₁.ne'
  rw [opPerf_div_opPerf hW ht₁ ht₂, hq₁, hq₂]; field_simp [hB', ht₁']

/-- Bandwidth-free form of the memory-bound Roofline law when two executions with equal positive
work `W > 0` achieve equal positive memory throughput. -/
theorem memory_bound_perf_ratio_of_throughput_eq {W traffic₁ traffic₂ t₁ t₂ : ℝ}
    (hW : 0 < W) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (htraffic₁ : 0 < traffic₁)
    (hsat : opThroughput traffic₁ t₁ = opThroughput traffic₂ t₂) :
    opPerf W t₁ / opPerf W t₂ = traffic₂ / traffic₁ :=
  memory_bound_perf_ratio hW (opThroughput_pos htraffic₁ ht₁) ht₁ ht₂ rfl hsat.symm

/-- Under the memory-bound Roofline law at positive work `W > 0` and saturated positive memory
bandwidth `B > 0`, reducing memory traffic strictly increases performance:
`traffic₁ < traffic₂ ↔ opPerf W t₂ < opPerf W t₁`. -/
theorem memory_bound_perf_lt_iff_traffic_lt {W B traffic₁ traffic₂ t₁ t₂ : ℝ}
    (hW : 0 < W) (hB : 0 < B) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hsat₁ : opThroughput traffic₁ t₁ = B) (hsat₂ : opThroughput traffic₂ t₂ = B) :
    traffic₁ < traffic₂ ↔ opPerf W t₂ < opPerf W t₁ := by
  have hq₁ : 0 < traffic₁ := traffic_pos_of_opThroughput_eq hB ht₁ hsat₁
  have hp₂ : 0 < opPerf W t₂ := opPerf_pos hW ht₂
  rw [← one_lt_div hq₁, ← memory_bound_perf_ratio hW hB ht₁ ht₂ hsat₁ hsat₂, one_lt_div hp₂]

/-- Under the memory-bound Roofline law, `traffic₁ < traffic₂` holds iff `1 < P₁ / P₂`. -/
theorem memory_bound_speedup_gt_one_iff_traffic_lt {W B traffic₁ traffic₂ t₁ t₂ : ℝ}
    (hW : 0 < W) (hB : 0 < B) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hsat₁ : opThroughput traffic₁ t₁ = B) (hsat₂ : opThroughput traffic₂ t₂ = B) :
    traffic₁ < traffic₂ ↔ 1 < opPerf W t₁ / opPerf W t₂ := by
  have hq₁ : 0 < traffic₁ := traffic_pos_of_opThroughput_eq hB ht₁ hsat₁
  rw [memory_bound_perf_ratio hW hB ht₁ ht₂ hsat₁ hsat₂, one_lt_div hq₁]

end Roofline

/-! ### 2. Matrix-Related and Bookkeeping Byte Traffic -/

section MatrixTraffic

/-- Bookkeeping byte traffic `(nrows + 1) * sOIdx + nnz * sIIdx` incurred by `rowptr` and `colids`.
-/
def bookkeepingTraffic (nrows nnz sOIdx sIIdx : ℕ) : ℕ := (nrows + 1) * sOIdx + nnz * sIIdx

/-- Definitional unfolding of `Matrix.bookkeepingTraffic`. -/
theorem bookkeepingTraffic_def (nrows nnz sOIdx sIIdx : ℕ) :
    bookkeepingTraffic nrows nnz sOIdx sIIdx = (nrows + 1) * sOIdx + nnz * sIIdx := rfl

@[simp] theorem bookkeepingTraffic_zero_oindex (nrows nnz sIIdx : ℕ) :
    bookkeepingTraffic nrows nnz 0 sIIdx = nnz * sIIdx := by simp [bookkeepingTraffic_def]

@[simp] theorem bookkeepingTraffic_zero_nnz (nrows sOIdx sIIdx : ℕ) :
    bookkeepingTraffic nrows 0 sOIdx sIIdx = (nrows + 1) * sOIdx := by
  simp [bookkeepingTraffic_def]

/-- Bookkeeping traffic is strictly positive whenever `0 < nnz` and `0 < sIIdx`. -/
theorem bookkeepingTraffic_pos_of_iindex_pos {nrows nnz sOIdx sIIdx : ℕ}
    (hnnz : 0 < nnz) (hsI : 0 < sIIdx) : 0 < bookkeepingTraffic nrows nnz sOIdx sIIdx := by
  rw [bookkeepingTraffic_def]; exact Nat.add_pos_right _ (Nat.mul_pos hnnz hsI)

/-- Monotonicity of `bookkeepingTraffic` in all four arguments. -/
theorem bookkeepingTraffic_mono {nrows₁ nrows₂ nnz₁ nnz₂ sOIdx₁ sOIdx₂ sIIdx₁ sIIdx₂ : ℕ}
    (hr : nrows₁ ≤ nrows₂) (hnnz : nnz₁ ≤ nnz₂) (ho : sOIdx₁ ≤ sOIdx₂) (hi : sIIdx₁ ≤ sIIdx₂) :
    bookkeepingTraffic nrows₁ nnz₁ sOIdx₁ sIIdx₁ ≤
      bookkeepingTraffic nrows₂ nnz₂ sOIdx₂ sIIdx₂ := by
  rw [bookkeepingTraffic_def, bookkeepingTraffic_def]
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right hr 1) ho) (Nat.mul_le_mul hnnz hi)

/-- Shrinking `sIIdx` to `sIIdx' < sIIdx` strictly reduces `bookkeepingTraffic` when `0 < nnz`. -/
theorem bookkeepingTraffic_strict_lt_of_iindex_lt {nrows nnz sOIdx sIIdx' sIIdx : ℕ}
    (hnnz : 0 < nnz) (hlt : sIIdx' < sIIdx) :
    bookkeepingTraffic nrows nnz sOIdx sIIdx' < bookkeepingTraffic nrows nnz sOIdx sIIdx := by
  rw [bookkeepingTraffic_def, bookkeepingTraffic_def]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hlt hnnz) _

/-- Exact additive decomposition and byte savings in `bookkeepingTraffic` for `sIIdx' ≤ sIIdx`. -/
theorem bookkeepingTraffic_sub_of_iindex_le {nrows nnz sOIdx sIIdx' sIIdx : ℕ}
    (hle : sIIdx' ≤ sIIdx) :
    bookkeepingTraffic nrows nnz sOIdx sIIdx =
        bookkeepingTraffic nrows nnz sOIdx sIIdx' + nnz * (sIIdx - sIIdx') ∧
      bookkeepingTraffic nrows nnz sOIdx sIIdx - bookkeepingTraffic nrows nnz sOIdx sIIdx' =
        nnz * (sIIdx - sIIdx') := by
  have hadd : bookkeepingTraffic nrows nnz sOIdx sIIdx =
      bookkeepingTraffic nrows nnz sOIdx sIIdx' + nnz * (sIIdx - sIIdx') := by
    rw [bookkeepingTraffic_def, bookkeepingTraffic_def]
    calc
      (nrows + 1) * sOIdx + nnz * sIIdx =
          (nrows + 1) * sOIdx + nnz * (sIIdx' + (sIIdx - sIIdx')) := by
        rw [Nat.add_sub_of_le hle]
      _ = (nrows + 1) * sOIdx + nnz * sIIdx' + nnz * (sIIdx - sIIdx') := by ring
  exact ⟨hadd, by rw [hadd, Nat.add_sub_cancel_left]⟩

/-- Total matrix-related byte traffic `(nrows + 1) * sOIdx + nnz * (sIIdx + sScalar)` for storing
or streaming `rowptr`, `colids`, and `values`. -/
def matrixTraffic (nrows nnz sOIdx sIIdx sScalar : ℕ) : ℕ :=
  (nrows + 1) * sOIdx + nnz * (sIIdx + sScalar)

/-- Definitional unfolding of `Matrix.matrixTraffic`. -/
theorem matrixTraffic_def (nrows nnz sOIdx sIIdx sScalar : ℕ) :
    matrixTraffic nrows nnz sOIdx sIIdx sScalar =
      (nrows + 1) * sOIdx + nnz * (sIIdx + sScalar) := rfl

/-- `matrixTraffic` decomposes into `bookkeepingTraffic` plus `nnz * sScalar` value bytes. -/
theorem matrixTraffic_eq_bookkeeping_add_values (nrows nnz sOIdx sIIdx sScalar : ℕ) :
    matrixTraffic nrows nnz sOIdx sIIdx sScalar =
      bookkeepingTraffic nrows nnz sOIdx sIIdx + nnz * sScalar := by
  rw [matrixTraffic_def, bookkeepingTraffic_def]; ring

@[simp] theorem matrixTraffic_zero_oindex (nrows nnz sIIdx sScalar : ℕ) :
    matrixTraffic nrows nnz 0 sIIdx sScalar = nnz * (sIIdx + sScalar) := by simp [matrixTraffic_def]

@[simp] theorem matrixTraffic_zero_nnz (nrows sOIdx sIIdx sScalar : ℕ) :
    matrixTraffic nrows 0 sOIdx sIIdx sScalar = (nrows + 1) * sOIdx := by simp [matrixTraffic_def]

/-- Matrix-related byte traffic is strictly positive whenever `0 < nnz` and `0 < sIIdx + sScalar`.
-/
theorem matrixTraffic_pos {nrows nnz sOIdx sIIdx sScalar : ℕ}
    (hnnz : 0 < nnz) (hs : 0 < sIIdx + sScalar) :
    0 < matrixTraffic nrows nnz sOIdx sIIdx sScalar := by
  rw [matrixTraffic_def]; exact Nat.add_pos_right _ (Nat.mul_pos hnnz hs)

/-- Monotonicity of `matrixTraffic` in all five arguments. -/
theorem matrixTraffic_mono
    {nrows₁ nrows₂ nnz₁ nnz₂ sOIdx₁ sOIdx₂ sIIdx₁ sIIdx₂ sScalar₁ sScalar₂ : ℕ}
    (hr : nrows₁ ≤ nrows₂) (hnnz : nnz₁ ≤ nnz₂) (ho : sOIdx₁ ≤ sOIdx₂)
    (hi : sIIdx₁ ≤ sIIdx₂) (hs : sScalar₁ ≤ sScalar₂) :
    matrixTraffic nrows₁ nnz₁ sOIdx₁ sIIdx₁ sScalar₁ ≤
      matrixTraffic nrows₂ nnz₂ sOIdx₂ sIIdx₂ sScalar₂ := by
  rw [matrixTraffic_def, matrixTraffic_def]
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right hr 1) ho)
    (Nat.mul_le_mul hnnz (Nat.add_le_add hi hs))

/-- Shrinking `sIIdx` to `sIIdx' < sIIdx` strictly reduces `matrixTraffic` when `0 < nnz`. -/
theorem matrixTraffic_strict_lt_of_iindex_lt {nrows nnz sOIdx sIIdx' sIIdx sScalar : ℕ}
    (hnnz : 0 < nnz) (hlt : sIIdx' < sIIdx) :
    matrixTraffic nrows nnz sOIdx sIIdx' sScalar <
      matrixTraffic nrows nnz sOIdx sIIdx sScalar := by
  rw [matrixTraffic_def, matrixTraffic_def]
  exact Nat.add_lt_add_left
    (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right hlt sScalar) hnnz) _

/-- Exact byte savings in `matrixTraffic` for `sIIdx' ≤ sIIdx`, independent of `sOIdx` and
`sScalar`. -/
theorem matrixTraffic_sub_of_iindex_le {nrows nnz sOIdx sIIdx' sIIdx sScalar : ℕ}
    (hle : sIIdx' ≤ sIIdx) :
    matrixTraffic nrows nnz sOIdx sIIdx sScalar -
      matrixTraffic nrows nnz sOIdx sIIdx' sScalar = nnz * (sIIdx - sIIdx') := by
  rw [matrixTraffic_eq_bookkeeping_add_values, matrixTraffic_eq_bookkeeping_add_values,
    Nat.add_sub_add_right, (bookkeepingTraffic_sub_of_iindex_le hle).2]

namespace CSR

/-- Matrix-related byte traffic of `C : CSR m n nnz R` for byte widths `(sOIdx, sIIdx, sScalar)`. -/
def byteTraffic {m n nnz : ℕ} {R : Type*} (C : CSR m n nnz R) (sOIdx sIIdx sScalar : ℕ) : ℕ :=
  matrixTraffic m (C.rowptr (Fin.last m)) sOIdx sIIdx sScalar

/-- Definitional unfolding of `CSR.byteTraffic`. -/
theorem byteTraffic_def {m n nnz : ℕ} {R : Type*} (C : CSR m n nnz R) (sOIdx sIIdx sScalar : ℕ) :
    byteTraffic C sOIdx sIIdx sScalar =
      matrixTraffic m (C.rowptr (Fin.last m)) sOIdx sIIdx sScalar := rfl

@[simp] theorem byteTraffic_eq_matrixTraffic {m n nnz : ℕ} {R : Type*} (C : CSR m n nnz R)
    (sOIdx sIIdx sScalar : ℕ) :
    byteTraffic C sOIdx sIIdx sScalar = matrixTraffic m nnz sOIdx sIIdx sScalar := by
  rw [byteTraffic_def, C.rowptr_last]

/-- Shrinking the inner column-index byte width strictly reduces `CSR.byteTraffic C` when `0 <
nnz`. -/
theorem byteTraffic_strict_lt_of_iindex_lt {m n nnz : ℕ} {R : Type*} (C : CSR m n nnz R)
    {sOIdx sIIdx' sIIdx sScalar : ℕ} (hnnz : 0 < nnz) (hlt : sIIdx' < sIIdx) :
    byteTraffic C sOIdx sIIdx' sScalar < byteTraffic C sOIdx sIIdx sScalar := by
  rw [byteTraffic_eq_matrixTraffic C, byteTraffic_eq_matrixTraffic C]
  exact matrixTraffic_strict_lt_of_iindex_lt hnnz hlt

end CSR

namespace StrictCSR

/-- For any canonical strict CSR representation `S : StrictCSR m n R`, `S.toMatrix.nnz = S.nnz`. -/
@[simp] theorem nnz_toMatrix {R : Type*} [AddCommMonoid R] {m n : ℕ} (S : StrictCSR m n R) :
    S.toMatrix.nnz = S.nnz := by
  rw [StrictCSR.toMatrix_def]; exact (S.csr.isStrict_iff_nnz_toMatrix_eq).mp S.is_strict

/-- Matrix-related byte traffic of a canonical strict CSR representation `S : StrictCSR m n R`. -/
def byteTraffic {R : Type*} [Zero R] {m n : ℕ} (S : StrictCSR m n R)
    (sOIdx sIIdx sScalar : ℕ) : ℕ := CSR.byteTraffic S.csr sOIdx sIIdx sScalar

/-- Definitional unfolding of `StrictCSR.byteTraffic`. -/
theorem byteTraffic_def {R : Type*} [Zero R] {m n : ℕ} (S : StrictCSR m n R)
    (sOIdx sIIdx sScalar : ℕ) :
    byteTraffic S sOIdx sIIdx sScalar = CSR.byteTraffic S.csr sOIdx sIIdx sScalar := rfl

@[simp] theorem byteTraffic_eq_matrixTraffic {R : Type*} [Zero R] {m n : ℕ} (S : StrictCSR m n R)
    (sOIdx sIIdx sScalar : ℕ) :
    byteTraffic S sOIdx sIIdx sScalar = matrixTraffic m S.nnz sOIdx sIIdx sScalar := by
  rw [byteTraffic_def, CSR.byteTraffic_eq_matrixTraffic]

/-- `CSR.byteTraffic S.csr` coincides with `matrixTraffic m S.toMatrix.nnz` over any
`AddCommMonoid`. -/
theorem byteTraffic_eq_matrixTraffic_toMatrix {R : Type*} [AddCommMonoid R] {m n : ℕ}
    (S : StrictCSR m n R) (sOIdx sIIdx sScalar : ℕ) :
    CSR.byteTraffic S.csr sOIdx sIIdx sScalar =
      matrixTraffic m S.toMatrix.nnz sOIdx sIIdx sScalar := by
  rw [CSR.byteTraffic_eq_matrixTraffic, nnz_toMatrix]

end StrictCSR

/-- Matrix-related byte traffic of `A.toStrictCSR` equals `matrixTraffic m A.nnz`. -/
theorem toStrictCSR_byteTraffic {R : Type*} [Zero R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (sOIdx sIIdx sScalar : ℕ) :
    StrictCSR.byteTraffic A.toStrictCSR sOIdx sIIdx sScalar =
      matrixTraffic m A.nnz sOIdx sIIdx sScalar := by
  rw [StrictCSR.byteTraffic_eq_matrixTraffic, toStrictCSR_nnz]

/-- Exact rational decomposition of the bookkeeping traffic ratio when halving `2 * sIIdx'` to
`sIIdx'`: the ratio equals `1 / 2` plus `((nrows + 1) * sOIdx) / (2 * B_csr)`. -/
theorem bookkeepingTraffic_half_iindex_ratio {nrows nnz sOIdx sIIdx' : ℕ}
    (hnnz : 0 < nnz) (hsI : 0 < sIIdx') :
    (bookkeepingTraffic nrows nnz sOIdx sIIdx' : ℚ) /
        (bookkeepingTraffic nrows nnz sOIdx (2 * sIIdx') : ℚ) =
      (1 : ℚ) / 2 +
        (((nrows + 1) * sOIdx : ℕ) : ℚ) /
          (2 * (((nrows + 1) * sOIdx + nnz * (2 * sIIdx') : ℕ) : ℚ)) := by
  have hden_nat : 0 < bookkeepingTraffic nrows nnz sOIdx (2 * sIIdx') :=
    bookkeepingTraffic_pos_of_iindex_pos hnnz (by omega)
  have hden : ((bookkeepingTraffic nrows nnz sOIdx (2 * sIIdx') : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hden_nat.ne'
  rw [bookkeepingTraffic_def] at hden
  rw [bookkeepingTraffic_def, bookkeepingTraffic_def]
  field_simp [hden]; push_cast; ring

/-- Halving a positive inner index byte width `2 * sIIdx' → sIIdx'` when `0 < nnz` yields a
bookkeeping traffic ratio in `[1 / 2, 1)`. -/
theorem bookkeepingTraffic_half_iindex_bounds {nrows nnz sOIdx sIIdx' : ℕ}
    (hnnz : 0 < nnz) (hsI : 0 < sIIdx') :
    (1 : ℚ) / 2 ≤
        (bookkeepingTraffic nrows nnz sOIdx sIIdx' : ℚ) /
          (bookkeepingTraffic nrows nnz sOIdx (2 * sIIdx') : ℚ) ∧
      (bookkeepingTraffic nrows nnz sOIdx sIIdx' : ℚ) /
          (bookkeepingTraffic nrows nnz sOIdx (2 * sIIdx') : ℚ) < 1 := by
  refine ⟨?_, ?_⟩
  · rw [bookkeepingTraffic_half_iindex_ratio hnnz hsI]
    have hnonneg :
        (0 : ℚ) ≤
          (((nrows + 1) * sOIdx : ℕ) : ℚ) /
            (2 * (((nrows + 1) * sOIdx + nnz * (2 * sIIdx') : ℕ) : ℚ)) := by positivity
    linarith
  · have hlt := bookkeepingTraffic_strict_lt_of_iindex_lt (nrows := nrows) (sOIdx := sOIdx)
      hnnz (show sIIdx' < 2 * sIIdx' by omega)
    have hpos : (0 : ℚ) < (bookkeepingTraffic nrows nnz sOIdx (2 * sIIdx') : ℚ) :=
      Nat.cast_pos.mpr (bookkeepingTraffic_pos_of_iindex_pos hnnz (by omega))
    exact (div_lt_one hpos).mpr (Nat.cast_lt.mpr hlt)

/-- The bookkeeping traffic ratio under halving `2 * sIIdx' → sIIdx'` equals `1 / 2` iff
`sOIdx = 0`. -/
theorem bookkeepingTraffic_half_iindex_eq_half_iff {nrows nnz sOIdx sIIdx' : ℕ}
    (hnnz : 0 < nnz) (hsI : 0 < sIIdx') :
    (bookkeepingTraffic nrows nnz sOIdx sIIdx' : ℚ) /
        (bookkeepingTraffic nrows nnz sOIdx (2 * sIIdx') : ℚ) = (1 : ℚ) / 2 ↔
      sOIdx = 0 := by
  rw [bookkeepingTraffic_half_iindex_ratio hnnz hsI]
  have hden_pos : (0 : ℚ) < 2 * (((nrows + 1) * sOIdx + nnz * (2 * sIIdx') : ℕ) : ℚ) :=
    mul_pos zero_lt_two (Nat.cast_pos.mpr (Nat.add_pos_right _ (Nat.mul_pos hnnz (by omega))))
  refine ⟨fun h ↦ ?_, fun hsO ↦ by subst hsO; simp⟩
  have hfrac :
      (((nrows + 1) * sOIdx : ℕ) : ℚ) /
        (2 * (((nrows + 1) * sOIdx + nnz * (2 * sIIdx') : ℕ) : ℚ)) = 0 := by linarith
  have hnum : (((nrows + 1) * sOIdx : ℕ) : ℚ) = 0 :=
    (div_eq_zero_iff.mp hfrac).resolve_right hden_pos.ne'
  exact (Nat.mul_eq_zero.mp (Nat.cast_eq_zero.mp hnum)).resolve_left (Nat.succ_ne_zero nrows)

/-- Quantitative "nearly halves bookkeeping traffic" upper bound: halving `2 * sIIdx' → sIIdx'`
gives ratio at most `1 / 2 + ((nrows + 1) * sOIdx) / (4 * nnz * sIIdx')`. -/
theorem bookkeepingTraffic_half_iindex_le_half_add {nrows nnz sOIdx sIIdx' : ℕ}
    (hnnz : 0 < nnz) (hsI : 0 < sIIdx') :
    (bookkeepingTraffic nrows nnz sOIdx sIIdx' : ℚ) /
        (bookkeepingTraffic nrows nnz sOIdx (2 * sIIdx') : ℚ) ≤
      (1 : ℚ) / 2 + (((nrows + 1) * sOIdx : ℕ) : ℚ) / (4 * (nnz : ℚ) * (sIIdx' : ℚ)) := by
  rw [bookkeepingTraffic_half_iindex_ratio hnnz hsI]
  have hpos_rhs : (0 : ℚ) < 4 * (nnz : ℚ) * (sIIdx' : ℚ) := by positivity
  have hle_den :
      4 * (nnz : ℚ) * (sIIdx' : ℚ) ≤
        2 * (((nrows + 1) * sOIdx + nnz * (2 * sIIdx') : ℕ) : ℚ) := by
    push_cast
    have h0 : (0 : ℚ) ≤ ((nrows : ℚ) + 1) * (sOIdx : ℚ) := by positivity
    linarith
  exact add_le_add_right (div_le_div_of_nonneg_left (by positivity) hpos_rhs hle_den) ((1 : ℚ) / 2)

end MatrixTraffic

/-! ### 3. Example 3: `Janna/Bump_2911` Byte and MiB Traffic Reductions -/

section Bump2911

/-- Exact number of bytes in one mebibyte (`1 MiB = 2^20 = 1,048,576` bytes). -/
def mibBytes : ℕ := 2 ^ 20

theorem mibBytes_def : mibBytes = 2 ^ 20 := rfl

/-- Round-half-up conversion from exact byte count to nearest whole mebibyte (`MiB`). -/
def nearestMiB (bytes : ℕ) : ℕ := (bytes + mibBytes / 2) / mibBytes

theorem nearestMiB_def (bytes : ℕ) : nearestMiB bytes = (bytes + mibBytes / 2) / mibBytes := rfl

/-- Matrix row/column dimension `2,911,419` of SuiteSparse matrix `Janna/Bump_2911`. -/
def bump2911Rows : ℕ := 2911419

theorem bump2911Rows_def : bump2911Rows = 2911419 := rfl

/-- Nonzero entry count `127,729,899` of SuiteSparse matrix `Janna/Bump_2911`. -/
def bump2911Nnz : ℕ := 127729899

theorem bump2911Nnz_def : bump2911Nnz = 127729899 := rfl

/-- Matrix bandwidth `31,343` of SuiteSparse matrix `Janna/Bump_2911`. -/
def bump2911Bandwidth : ℕ := 31343

theorem bump2911Bandwidth_def : bump2911Bandwidth = 31343 := rfl

/-- Signed index-width and relative-bandwidth bounds for `Janna/Bump_2911`. -/
theorem bump2911_index_bounds :
    bump2911Bandwidth < 2 ^ 15 ∧ 2 ^ 15 < bump2911Rows ∧ bump2911Rows < 2 ^ 31 ∧
      bump2911Rows < bump2911Bandwidth * 100 ∧ bump2911Bandwidth * 100 < bump2911Rows * 2 := by
  rw [bump2911Bandwidth_def, bump2911Rows_def]; norm_num

/-- Average nonzeros per row of `Janna/Bump_2911`: floor quotient `43`, rounding to `44`. -/
theorem bump2911_avg_nnz_per_row :
    bump2911Nnz / bump2911Rows = 43 ∧ 43 * bump2911Rows < bump2911Nnz ∧
      bump2911Nnz < 44 * bump2911Rows ∧ 87 * bump2911Rows < 2 * bump2911Nnz := by
  rw [bump2911Nnz_def, bump2911Rows_def]; norm_num

/-- Exact byte sizes and nearest-MiB values of all component arrays for `Janna/Bump_2911` (`11`,
`487`, `244`, and `975` MiB). -/
theorem bump2911_component_bytes_and_mib :
    (bump2911Rows + 1) * 4 = 11645680 ∧ nearestMiB ((bump2911Rows + 1) * 4) = 11 ∧
      bump2911Nnz * 4 = 510919596 ∧ nearestMiB (bump2911Nnz * 4) = 487 ∧
      bump2911Nnz * 2 = 255459798 ∧ nearestMiB (bump2911Nnz * 2) = 244 ∧
      bump2911Nnz * 8 = 1021839192 ∧ nearestMiB (bump2911Nnz * 8) = 975 := by
  rw [bump2911Rows_def, bump2911Nnz_def, nearestMiB_def, nearestMiB_def, nearestMiB_def,
    nearestMiB_def, mibBytes_def]
  norm_num

/-- Bookkeeping bytes per nonzero entry of `Janna/Bump_2911`: `≈ 4.09` Byte/nnz for 32-bit CSR vs
`≈ 2.09` Byte/nnz for 16-bit DA-CSR. -/
theorem bump2911_bookkeeping_bytes_per_nnz :
    bookkeepingTraffic bump2911Rows bump2911Nnz 4 4 = 11645680 + 510919596 ∧
      bookkeepingTraffic bump2911Rows bump2911Nnz 4 2 = 11645680 + 255459798 ∧
      (408 : ℚ) < (bookkeepingTraffic bump2911Rows bump2911Nnz 4 4 : ℚ) / bump2911Nnz * 100 ∧
      (409 : ℚ) < (bookkeepingTraffic bump2911Rows bump2911Nnz 4 4 : ℚ) / bump2911Nnz * 100 ∧
      (bookkeepingTraffic bump2911Rows bump2911Nnz 4 4 : ℚ) / bump2911Nnz * 100 < 410 ∧
      (208 : ℚ) < (bookkeepingTraffic bump2911Rows bump2911Nnz 4 2 : ℚ) / bump2911Nnz * 100 ∧
      (209 : ℚ) < (bookkeepingTraffic bump2911Rows bump2911Nnz 4 2 : ℚ) / bump2911Nnz * 100 ∧
      (bookkeepingTraffic bump2911Rows bump2911Nnz 4 2 : ℚ) / bump2911Nnz * 100 < 210 := by
  rw [bookkeepingTraffic_def, bookkeepingTraffic_def, bump2911Rows_def, bump2911Nnz_def]; norm_num

/-- Exact values and percentage brackets for the three rounded-MiB traffic reductions of
`Janna/Bump_2911` (`48.8%` bookkeeping, `16.5%` 64-bit matrix, and `24.7%` 32-bit matrix). -/
theorem bump2911_mib_reduction_fractions :
    1 - (11 + 244 : ℚ) / (11 + 487) = 243 / 498 ∧
      (487 : ℚ) / 1000 < 243 / 498 ∧ (243 : ℚ) / 498 < 488 / 1000 ∧
      1 - (11 + 244 + 975 : ℚ) / (11 + 487 + 975) = 243 / 1473 ∧
      (1649 : ℚ) / 10000 < 243 / 1473 ∧ (243 : ℚ) / 1473 < 1650 / 10000 ∧
      1 - (11 + 244 + 487 : ℚ) / (11 + 487 + 487) = 243 / 985 ∧
      (2467 : ℚ) / 10000 < 243 / 985 ∧ (243 : ℚ) / 985 < 2468 / 10000 := by norm_num

/-- Unrounded exact-byte traffic reductions for `Janna/Bump_2911` (`48.89%`, `16.54%`, `24.72%`). -/
theorem bump2911_exact_byte_reductions :
    (488 : ℚ) / 1000 <
        1 - (bookkeepingTraffic bump2911Rows bump2911Nnz 4 2 : ℚ) /
          (bookkeepingTraffic bump2911Rows bump2911Nnz 4 4 : ℚ) ∧
      1 - (bookkeepingTraffic bump2911Rows bump2911Nnz 4 2 : ℚ) /
          (bookkeepingTraffic bump2911Rows bump2911Nnz 4 4 : ℚ) < 489 / 1000 ∧
      (165 : ℚ) / 1000 <
        1 - (matrixTraffic bump2911Rows bump2911Nnz 4 2 8 : ℚ) /
          (matrixTraffic bump2911Rows bump2911Nnz 4 4 8 : ℚ) ∧
      1 - (matrixTraffic bump2911Rows bump2911Nnz 4 2 8 : ℚ) /
          (matrixTraffic bump2911Rows bump2911Nnz 4 4 8 : ℚ) < 166 / 1000 ∧
      (247 : ℚ) / 1000 <
        1 - (matrixTraffic bump2911Rows bump2911Nnz 4 2 4 : ℚ) /
          (matrixTraffic bump2911Rows bump2911Nnz 4 4 4 : ℚ) ∧
      1 - (matrixTraffic bump2911Rows bump2911Nnz 4 2 4 : ℚ) /
          (matrixTraffic bump2911Rows bump2911Nnz 4 4 4 : ℚ) < 248 / 1000 := by
  rw [bookkeepingTraffic_def, bookkeepingTraffic_def, matrixTraffic_def, matrixTraffic_def,
    matrixTraffic_def, matrixTraffic_def, bump2911Rows_def, bump2911Nnz_def]
  norm_num

end Bump2911

/-! ### 4. Asymptotic Traffic Ratios, Figure 3, and Multi-Precision Speedups -/

section AsymptoticTraffic

/-- Standard floating-point scalar storage formats (`float64`, `float32`, `float16`, `float8`). -/
inductive ScalarFmt : Type
  /-- 64-bit IEEE 754 binary64 (`double`, 8 bytes). -/
  | float64
  /-- 32-bit IEEE 754 binary32 (`float`, 4 bytes). -/
  | float32
  /-- 16-bit floating-point scalar (2 bytes). -/
  | float16
  /-- 8-bit floating-point scalar (1 byte). -/
  | float8
  deriving DecidableEq, Repr

namespace ScalarFmt

/-- Storage size in bytes (`8, 4, 2, 1`) of a floating-point scalar format. -/
def byteSize : ScalarFmt → ℕ
  | .float64 => 8 | .float32 => 4 | .float16 => 2 | .float8 => 1

theorem byteSize_def (s : ScalarFmt) :
    s.byteSize = match s with
      | .float64 => 8 | .float32 => 4 | .float16 => 2 | .float8 => 1 := rfl

@[simp] theorem byteSize_float64 : ScalarFmt.float64.byteSize = 8 := rfl
@[simp] theorem byteSize_float32 : ScalarFmt.float32.byteSize = 4 := rfl
@[simp] theorem byteSize_float16 : ScalarFmt.float16.byteSize = 2 := rfl
@[simp] theorem byteSize_float8 : ScalarFmt.float8.byteSize = 1 := rfl

/-- Every floating-point scalar format occupies at least one byte (`0 < s.byteSize`). -/
theorem byteSize_pos (s : ScalarFmt) : 0 < s.byteSize := by cases s <;> decide

end ScalarFmt

/-- Column-index storage formats (`int32`, `int16`, `int8`, and index-free `dense` storage). -/
inductive IndexFmt : Type
  /-- 32-bit signed column/offset index (`int32_t`, 4 bytes). -/
  | int32
  /-- 16-bit signed column/offset index (`int16_t`, 2 bytes). -/
  | int16
  /-- 8-bit signed column/offset index (`int8_t`, 1 byte). -/
  | int8
  /-- Dense storage baseline requiring `0` index bytes per stored scalar. -/
  | dense
  deriving DecidableEq, Repr

namespace IndexFmt

/-- Storage size in bytes (`4, 2, 1, 0`) of an inner column-index format. -/
def byteSize : IndexFmt → ℕ
  | .int32 => 4 | .int16 => 2 | .int8 => 1 | .dense => 0

theorem byteSize_def (i : IndexFmt) :
    i.byteSize = match i with
      | .int32 => 4 | .int16 => 2 | .int8 => 1 | .dense => 0 := rfl

@[simp] theorem byteSize_int32 : IndexFmt.int32.byteSize = 4 := rfl
@[simp] theorem byteSize_int16 : IndexFmt.int16.byteSize = 2 := rfl
@[simp] theorem byteSize_int8 : IndexFmt.int8.byteSize = 1 := rfl
@[simp] theorem byteSize_dense : IndexFmt.dense.byteSize = 0 := rfl

end IndexFmt

/-- Combined per-entry byte size `i.byteSize + s.byteSize` is strictly positive. -/
theorem index_add_scalar_byteSize_pos (i : IndexFmt) (s : ScalarFmt) :
    0 < i.byteSize + s.byteSize := Nat.add_pos_right _ s.byteSize_pos

/-- Asymptotic (`sOIdx = 0`) matrix-related byte traffic ratio
`(iCand.byteSize + sCand.byteSize) / (iBase.byteSize + sBase.byteSize)`. -/
def asymptoticTrafficRatio (iCand : IndexFmt) (sCand : ScalarFmt)
    (iBase : IndexFmt) (sBase : ScalarFmt) : ℚ :=
  ((iCand.byteSize + sCand.byteSize : ℕ) : ℚ) / ((iBase.byteSize + sBase.byteSize : ℕ) : ℚ)

theorem asymptoticTrafficRatio_def (iCand : IndexFmt) (sCand : ScalarFmt)
    (iBase : IndexFmt) (sBase : ScalarFmt) :
    asymptoticTrafficRatio iCand sCand iBase sBase =
      ((iCand.byteSize + sCand.byteSize : ℕ) : ℚ) /
        ((iBase.byteSize + sBase.byteSize : ℕ) : ℚ) := rfl

/-- Every asymptotic traffic ratio between `(IndexFmt, ScalarFmt)` pairs is strictly positive. -/
theorem asymptoticTrafficRatio_pos (iCand : IndexFmt) (sCand : ScalarFmt)
    (iBase : IndexFmt) (sBase : ScalarFmt) :
    0 < asymptoticTrafficRatio iCand sCand iBase sBase := by
  rw [asymptoticTrafficRatio_def]
  exact div_pos (Nat.cast_pos.mpr (index_add_scalar_byteSize_pos iCand sCand))
    (Nat.cast_pos.mpr (index_add_scalar_byteSize_pos iBase sBase))

@[simp] theorem asymptoticTrafficRatio_self (i : IndexFmt) (s : ScalarFmt) :
    asymptoticTrafficRatio i s i s = 1 := by
  rw [asymptoticTrafficRatio_def]
  exact div_self (Nat.cast_ne_zero.mpr (index_add_scalar_byteSize_pos i s).ne')

/-- At `sOIdx = 0` with `0 < nnz` and `0 < iBase + sBase`, the exact `matrixTraffic` ratio cancels
`nnz` to give `(iCand + sCand) / (iBase + sBase)`. -/
theorem matrixTraffic_zero_oindex_div_eq {nrows nnz iCand sCand iBase sBase : ℕ}
    (hnnz : 0 < nnz) (hbase : 0 < iBase + sBase) :
    (matrixTraffic nrows nnz 0 iCand sCand : ℚ) /
        (matrixTraffic nrows nnz 0 iBase sBase : ℚ) =
      ((iCand + sCand : ℕ) : ℚ) / ((iBase + sBase : ℕ) : ℚ) := by
  have hden : (matrixTraffic nrows nnz 0 iBase sBase : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (matrixTraffic_pos hnnz hbase).ne'
  have hb : ((iBase + sBase : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hbase.ne'
  rw [div_eq_div_iff hden hb, matrixTraffic_zero_oindex, matrixTraffic_zero_oindex]
  push_cast; ring

/-- Specializing `matrixTraffic` at `sOIdx = 0` to `(IndexFmt, ScalarFmt)` pairs recovers
`asymptoticTrafficRatio` identically for every `nrows` and `0 < nnz`. -/
theorem matrixTraffic_zero_oindex_div_eq_asymptoticTrafficRatio {nrows nnz : ℕ}
    (hnnz : 0 < nnz) (iCand : IndexFmt) (sCand : ScalarFmt)
    (iBase : IndexFmt) (sBase : ScalarFmt) :
    (matrixTraffic nrows nnz 0 iCand.byteSize sCand.byteSize : ℚ) /
        (matrixTraffic nrows nnz 0 iBase.byteSize sBase.byteSize : ℚ) =
      asymptoticTrafficRatio iCand sCand iBase sBase := by
  rw [asymptoticTrafficRatio_def]
  exact matrixTraffic_zero_oindex_div_eq hnnz (index_add_scalar_byteSize_pos iBase sBase)

/-- Iso-index `int32` scalar-halving asymptotic traffic ratios (`2/3`, `3/4`, `5/6`). -/
theorem fig3_iso_index_int32 :
    asymptoticTrafficRatio .int32 .float32 .int32 .float64 = 2 / 3 ∧
      asymptoticTrafficRatio .int32 .float16 .int32 .float32 = 3 / 4 ∧
      asymptoticTrafficRatio .int32 .float8 .int32 .float16 = 5 / 6 := by
  simp only [asymptoticTrafficRatio_def, IndexFmt.byteSize_int32, ScalarFmt.byteSize_float64,
    ScalarFmt.byteSize_float32, ScalarFmt.byteSize_float16, ScalarFmt.byteSize_float8]
  norm_num

/-- Iso-index `int16` scalar-halving asymptotic traffic ratios (`3/5`, `2/3`, `3/4`). -/
theorem fig3_iso_index_int16 :
    asymptoticTrafficRatio .int16 .float32 .int16 .float64 = 3 / 5 ∧
      asymptoticTrafficRatio .int16 .float16 .int16 .float32 = 2 / 3 ∧
      asymptoticTrafficRatio .int16 .float8 .int16 .float16 = 3 / 4 := by
  simp only [asymptoticTrafficRatio_def, IndexFmt.byteSize_int16, ScalarFmt.byteSize_float64,
    ScalarFmt.byteSize_float32, ScalarFmt.byteSize_float16, ScalarFmt.byteSize_float8]
  norm_num

/-- Iso-index `int8` scalar-halving asymptotic traffic ratios (`5/9`, `3/5`, `2/3`). -/
theorem fig3_iso_index_int8 :
    asymptoticTrafficRatio .int8 .float32 .int8 .float64 = 5 / 9 ∧
      asymptoticTrafficRatio .int8 .float16 .int8 .float32 = 3 / 5 ∧
      asymptoticTrafficRatio .int8 .float8 .int8 .float16 = 2 / 3 := by
  simp only [asymptoticTrafficRatio_def, IndexFmt.byteSize_int8, ScalarFmt.byteSize_float64,
    ScalarFmt.byteSize_float32, ScalarFmt.byteSize_float16, ScalarFmt.byteSize_float8]
  norm_num

/-- Index-free `dense` scalar-halving asymptotic traffic ratios (`1/2`, `1/2`, `1/2`). -/
theorem fig3_iso_index_dense :
    asymptoticTrafficRatio .dense .float32 .dense .float64 = 1 / 2 ∧
      asymptoticTrafficRatio .dense .float16 .dense .float32 = 1 / 2 ∧
      asymptoticTrafficRatio .dense .float8 .dense .float16 = 1 / 2 := by
  simp only [asymptoticTrafficRatio_def, IndexFmt.byteSize_dense, ScalarFmt.byteSize_float64,
    ScalarFmt.byteSize_float32, ScalarFmt.byteSize_float16, ScalarFmt.byteSize_float8]
  norm_num

/-- Iso-scalar `int32 → int16` asymptotic traffic ratios across `float64`, `float32`, `float16`,
and `float8` (`5/6`, `3/4`, `2/3`, `3/5`). -/
theorem fig3_iso_scalar_int32_to_int16 :
    asymptoticTrafficRatio .int16 .float64 .int32 .float64 = 5 / 6 ∧
      asymptoticTrafficRatio .int16 .float32 .int32 .float32 = 3 / 4 ∧
      asymptoticTrafficRatio .int16 .float16 .int32 .float16 = 2 / 3 ∧
      asymptoticTrafficRatio .int16 .float8 .int32 .float8 = 3 / 5 := by
  simp only [asymptoticTrafficRatio_def, IndexFmt.byteSize_int32, IndexFmt.byteSize_int16,
    ScalarFmt.byteSize_float64, ScalarFmt.byteSize_float32, ScalarFmt.byteSize_float16,
    ScalarFmt.byteSize_float8]
  norm_num

/-- Iso-scalar `int16 → int8` asymptotic traffic ratios across `float64`, `float32`, `float16`,
and `float8` (`9/10`, `5/6`, `3/4`, `2/3`). -/
theorem fig3_iso_scalar_int16_to_int8 :
    asymptoticTrafficRatio .int8 .float64 .int16 .float64 = 9 / 10 ∧
      asymptoticTrafficRatio .int8 .float32 .int16 .float32 = 5 / 6 ∧
      asymptoticTrafficRatio .int8 .float16 .int16 .float16 = 3 / 4 ∧
      asymptoticTrafficRatio .int8 .float8 .int16 .float8 = 2 / 3 := by
  simp only [asymptoticTrafficRatio_def, IndexFmt.byteSize_int16, IndexFmt.byteSize_int8,
    ScalarFmt.byteSize_float64, ScalarFmt.byteSize_float32, ScalarFmt.byteSize_float16,
    ScalarFmt.byteSize_float8]
  norm_num

/-- Asymptotic (`sOIdx = 0`) relative traffic-reduction fractions `1/6` (`float64`) and `1/4`
(`float32`) for shrinking column indices from `int32` to `int16`. -/
theorem fig3_example3_asymptotic_reductions :
    1 - asymptoticTrafficRatio .int16 .float64 .int32 .float64 = 1 / 6 ∧
      1 - asymptoticTrafficRatio .int16 .float32 .int32 .float32 = 1 / 4 := by
  rw [fig3_iso_scalar_int32_to_int16.1, fig3_iso_scalar_int32_to_int16.2.1]; norm_num

/-- For index-free dense storage (`i = 0`), halving `2 * s' → s'` (`0 < s'`) gives factor `1 / 2`.
-/
theorem scalar_halving_traffic_ratio_dense {s' : ℕ} (hs : 0 < s') :
    ((0 + s' : ℕ) : ℚ) / ((0 + 2 * s' : ℕ) : ℚ) = 1 / 2 := by
  have hs' : (s' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  push_cast; field_simp [hs']; ring

/-- Smaller positive column-index byte widths `0 < i₁ < i₂` yield strictly smaller scalar-halving
traffic ratios `(i + s') / (i + 2 * s')` strictly closer to the dense factor `1 / 2`. -/
theorem scalar_halving_traffic_ratio_strict_mono {i₁ i₂ s' : ℕ}
    (hs : 0 < s') (hi₁ : 0 < i₁) (hlt : i₁ < i₂) :
    (1 : ℚ) / 2 < ((i₁ + s' : ℕ) : ℚ) / ((i₁ + 2 * s' : ℕ) : ℚ) ∧
      ((i₁ + s' : ℕ) : ℚ) / ((i₁ + 2 * s' : ℕ) : ℚ) <
        ((i₂ + s' : ℕ) : ℚ) / ((i₂ + 2 * s' : ℕ) : ℚ) := by
  have hd₁ : (0 : ℚ) < ((i₁ + 2 * s' : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hd₂ : (0 : ℚ) < ((i₂ + 2 * s' : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hs_q : (0 : ℚ) < (s' : ℚ) := Nat.cast_pos.mpr hs
  have hi₁_q : (0 : ℚ) < (i₁ : ℚ) := Nat.cast_pos.mpr hi₁
  have hlt_q : (i₁ : ℚ) < (i₂ : ℚ) := Nat.cast_lt.mpr hlt
  exact ⟨by rw [div_lt_div_iff₀ zero_lt_two hd₁]; push_cast; linarith,
    by rw [div_lt_div_iff₀ hd₁ hd₂]; push_cast; nlinarith⟩

/-- Multi-precision `float64 → float32` inverse traffic ratios: `3/2×` for 32-bit CSR vs `5/3×`
for 16-bit DA-CSR vs `2×` for dense storage. -/
theorem multiprecision_float64_to_float32_speedups :
    (asymptoticTrafficRatio .int32 .float32 .int32 .float64)⁻¹ = 3 / 2 ∧
      (asymptoticTrafficRatio .int16 .float32 .int16 .float64)⁻¹ = 5 / 3 ∧
      (asymptoticTrafficRatio .dense .float32 .dense .float64)⁻¹ = 2 ∧
      (3 : ℚ) / 2 < 5 / 3 ∧ (5 : ℚ) / 3 < 2 ∧ 2 - (5 : ℚ) / 3 < 2 - (3 : ℚ) / 2 := by
  rw [fig3_iso_index_int32.1, fig3_iso_index_int16.1, fig3_iso_index_dense.1]; norm_num

/-- Exact Roofline performance speedups at `sOIdx = 0` (`0 < nnz`, `W > 0`, `B > 0`): `3 / 2` for
`float64 → float32` with `int32` CSR, `5 / 3` with `int16` DA-CSR, and `6 / 5` (`+20%`) for
iso-scalar `int32 → int16` at `float64`. -/
theorem multiprecision_roofline_perf_ratios {nrows nnz : ℕ} {W B : ℝ}
    (hnnz : 0 < nnz) (hW : 0 < W) (hB : 0 < B) :
    (∀ {tCand tBase : ℝ}, 0 < tCand → 0 < tBase →
      opThroughput (matrixTraffic nrows nnz 0 IndexFmt.int32.byteSize
        ScalarFmt.float32.byteSize : ℝ) tCand = B →
      opThroughput (matrixTraffic nrows nnz 0 IndexFmt.int32.byteSize
        ScalarFmt.float64.byteSize : ℝ) tBase = B →
      opPerf W tCand / opPerf W tBase = 3 / 2) ∧
    (∀ {tCand tBase : ℝ}, 0 < tCand → 0 < tBase →
      opThroughput (matrixTraffic nrows nnz 0 IndexFmt.int16.byteSize
        ScalarFmt.float32.byteSize : ℝ) tCand = B →
      opThroughput (matrixTraffic nrows nnz 0 IndexFmt.int16.byteSize
        ScalarFmt.float64.byteSize : ℝ) tBase = B →
      opPerf W tCand / opPerf W tBase = 5 / 3) ∧
    (∀ {tCand tBase : ℝ}, 0 < tCand → 0 < tBase →
      opThroughput (matrixTraffic nrows nnz 0 IndexFmt.int16.byteSize
        ScalarFmt.float64.byteSize : ℝ) tCand = B →
      opThroughput (matrixTraffic nrows nnz 0 IndexFmt.int32.byteSize
        ScalarFmt.float64.byteSize : ℝ) tBase = B →
      opPerf W tCand / opPerf W tBase = 6 / 5) := by
  have hnnz_r : (nnz : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnnz.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro tCand tBase htCand htBase hsatC hsatB
    rw [memory_bound_perf_ratio hW hB htCand htBase hsatC hsatB]
    simp only [matrixTraffic_zero_oindex, IndexFmt.byteSize_int32, ScalarFmt.byteSize_float32,
      ScalarFmt.byteSize_float64, Nat.cast_mul]
    field_simp [hnnz_r]; norm_num
  · intro tCand tBase htCand htBase hsatC hsatB
    rw [memory_bound_perf_ratio hW hB htCand htBase hsatC hsatB]
    simp only [matrixTraffic_zero_oindex, IndexFmt.byteSize_int16, ScalarFmt.byteSize_float32,
      ScalarFmt.byteSize_float64, Nat.cast_mul]
    field_simp [hnnz_r]; norm_num
  · intro tCand tBase htCand htBase hsatC hsatB
    rw [memory_bound_perf_ratio hW hB htCand htBase hsatC hsatB]
    simp only [matrixTraffic_zero_oindex, IndexFmt.byteSize_int16, IndexFmt.byteSize_int32,
      ScalarFmt.byteSize_float64, Nat.cast_mul]
    field_simp [hnnz_r]; norm_num

end AsymptoticTraffic

/-! ### 5. SpMV Work, Performance, Full Traffic, and Relative Throughput -/

section SpMVMetrics

/-- Floating-point operation count `W = 2 * nnz + 2 * nrows` [FLOP] required by `y ← α A x + β y`.
-/
def spmvWork (nrows nnz : ℕ) : ℕ := 2 * nnz + 2 * nrows

theorem spmvWork_def (nrows nnz : ℕ) : spmvWork nrows nnz = 2 * nnz + 2 * nrows := rfl

@[simp] theorem spmvWork_pos_iff {nrows nnz : ℕ} :
    0 < spmvWork nrows nnz ↔ 0 < nrows ∨ 0 < nnz := by rw [spmvWork_def]; omega

namespace CSR

/-- SpMV floating-point work `2 * nnz + 2 * m` of `C : CSR m n nnz R`. -/
def spmvWork {m n nnz : ℕ} {R : Type*} (C : CSR m n nnz R) : ℕ :=
  _root_.Papers.arxiv_2307_06305.spmvWork m (C.rowptr (Fin.last m))

theorem spmvWork_def {m n nnz : ℕ} {R : Type*} (C : CSR m n nnz R) :
    CSR.spmvWork C = _root_.Papers.arxiv_2307_06305.spmvWork m (C.rowptr (Fin.last m)) := rfl

@[simp] theorem spmvWork_eq {m n nnz : ℕ} {R : Type*} (C : CSR m n nnz R) :
    CSR.spmvWork C = _root_.Papers.arxiv_2307_06305.spmvWork m nnz := by
  rw [spmvWork_def, C.rowptr_last]

end CSR

namespace StrictCSR

/-- SpMV floating-point work of a canonical strict CSR representation `S : StrictCSR m n R`. -/
def spmvWork {R : Type*} [Zero R] {m n : ℕ} (S : StrictCSR m n R) : ℕ := CSR.spmvWork S.csr

theorem spmvWork_def {R : Type*} [Zero R] {m n : ℕ} (S : StrictCSR m n R) :
    StrictCSR.spmvWork S = CSR.spmvWork S.csr := rfl

@[simp] theorem spmvWork_eq {R : Type*} [Zero R] {m n : ℕ} (S : StrictCSR m n R) :
    StrictCSR.spmvWork S = _root_.Papers.arxiv_2307_06305.spmvWork m S.nnz := by
  rw [spmvWork_def, CSR.spmvWork_eq]

/-- `StrictCSR.spmvWork S` equals `spmvWork m S.toMatrix.nnz` over any additive commutative
monoid. -/
theorem spmvWork_eq_toMatrix {R : Type*} [AddCommMonoid R] {m n : ℕ} (S : StrictCSR m n R) :
    StrictCSR.spmvWork S = _root_.Papers.arxiv_2307_06305.spmvWork m S.toMatrix.nnz := by
  rw [StrictCSR.spmvWork_eq, StrictCSR.nnz_toMatrix]

end StrictCSR

/-- SpMV performance `(2 * nnz + 2 * nrows) / t` [FLOP/s] for elapsed runtime `t` [s]. -/
noncomputable def spmvPerf (nrows nnz : ℕ) (t : ℝ) : ℝ := opPerf (spmvWork nrows nnz : ℝ) t

theorem spmvPerf_def (nrows nnz : ℕ) (t : ℝ) :
    spmvPerf nrows nnz t = opPerf (spmvWork nrows nnz : ℝ) t := rfl

/-- SpMV performance is strictly positive whenever `0 < spmvWork nrows nnz` and `0 < t`. -/
theorem spmvPerf_pos {nrows nnz : ℕ} {t : ℝ} (hW : 0 < spmvWork nrows nnz) (ht : 0 < t) :
    0 < spmvPerf nrows nnz t := by
  rw [spmvPerf_def]; exact opPerf_pos (Nat.cast_pos.mpr hW) ht

/-- Relative SpMV performance `P_candidate / P_baseline` at equal SpMV work `(nrows, nnz)`. -/
noncomputable def spmvRelPerf (nrows nnz : ℕ) (tCand tBase : ℝ) : ℝ :=
  spmvPerf nrows nnz tCand / spmvPerf nrows nnz tBase

theorem spmvRelPerf_def (nrows nnz : ℕ) (tCand tBase : ℝ) :
    spmvRelPerf nrows nnz tCand tBase = spmvPerf nrows nnz tCand / spmvPerf nrows nnz tBase := rfl

/-- At equal positive SpMV work `0 < spmvWork nrows nnz` and positive runtimes `tCand, tBase > 0`,
`spmvPerf nrows nnz tCand / spmvPerf nrows nnz tBase = tBase / tCand`. -/
theorem spmvPerf_div_eq_inv_time_ratio {nrows nnz : ℕ} {tCand tBase : ℝ}
    (hW : 0 < spmvWork nrows nnz) (htCand : 0 < tCand) (htBase : 0 < tBase) :
    spmvPerf nrows nnz tCand / spmvPerf nrows nnz tBase = tBase / tCand := by
  rw [spmvPerf_def, spmvPerf_def]; exact opPerf_div_opPerf (Nat.cast_pos.mpr hW) htCand htBase

/-- `spmvRelPerf` simplifies to `tBase / tCand` for `0 < spmvWork nrows nnz` and `tCand, tBase > 0`.
-/
theorem spmvRelPerf_eq_inv_time_ratio {nrows nnz : ℕ} {tCand tBase : ℝ}
    (hW : 0 < spmvWork nrows nnz) (htCand : 0 < tCand) (htBase : 0 < tBase) :
    spmvRelPerf nrows nnz tCand tBase = tBase / tCand := by
  rw [spmvRelPerf_def]; exact spmvPerf_div_eq_inv_time_ratio hW htCand htBase

/-- Candidate SpMV outperforms baseline (`1 < P_cand / P_base`) if and only if `tCand < tBase`. -/
theorem one_lt_spmvPerf_div_iff {nrows nnz : ℕ} {tCand tBase : ℝ}
    (hW : 0 < spmvWork nrows nnz) (htCand : 0 < tCand) (htBase : 0 < tBase) :
    1 < spmvPerf nrows nnz tCand / spmvPerf nrows nnz tBase ↔ tCand < tBase := by
  rw [spmvPerf_div_eq_inv_time_ratio hW htCand htBase, one_lt_div htCand]

/-- Full SpMV byte traffic accounting for matrix arrays `A`, `x` (`ncols * sX`), and single-transfer
`y` (`nrows * sY`). -/
def spmvTotalTraffic (nrows ncols nnz sOIdx sIIdx sScalar sX sY : ℕ) : ℕ :=
  matrixTraffic nrows nnz sOIdx sIIdx sScalar + ncols * sX + nrows * sY

theorem spmvTotalTraffic_def (nrows ncols nnz sOIdx sIIdx sScalar sX sY : ℕ) :
    spmvTotalTraffic nrows ncols nnz sOIdx sIIdx sScalar sX sY =
      matrixTraffic nrows nnz sOIdx sIIdx sScalar + ncols * sX + nrows * sY := rfl

/-- Full SpMV byte traffic with read-plus-write `y` (`2 * nrows * sY`, when `β ≠ 0`). -/
def spmvTotalTrafficRW (nrows ncols nnz sOIdx sIIdx sScalar sX sY : ℕ) : ℕ :=
  matrixTraffic nrows nnz sOIdx sIIdx sScalar + ncols * sX + 2 * nrows * sY

theorem spmvTotalTrafficRW_def (nrows ncols nnz sOIdx sIIdx sScalar sX sY : ℕ) :
    spmvTotalTrafficRW nrows ncols nnz sOIdx sIIdx sScalar sX sY =
      matrixTraffic nrows nnz sOIdx sIIdx sScalar + ncols * sX + 2 * nrows * sY := rfl

namespace CSR

/-- Full SpMV byte traffic (`x` read, `y` write) of `C : CSR m n nnz R`. -/
def spmvTotalTraffic {m n nnz : ℕ} {R : Type*} (C : CSR m n nnz R)
    (sOIdx sIIdx sScalar sX sY : ℕ) : ℕ :=
  _root_.Papers.arxiv_2307_06305.spmvTotalTraffic m n (C.rowptr (Fin.last m))
    sOIdx sIIdx sScalar sX sY

theorem spmvTotalTraffic_def {m n nnz : ℕ} {R : Type*} (C : CSR m n nnz R)
    (sOIdx sIIdx sScalar sX sY : ℕ) :
    CSR.spmvTotalTraffic C sOIdx sIIdx sScalar sX sY =
      _root_.Papers.arxiv_2307_06305.spmvTotalTraffic m n (C.rowptr (Fin.last m))
        sOIdx sIIdx sScalar sX sY := rfl

@[simp] theorem spmvTotalTraffic_eq {m n nnz : ℕ} {R : Type*} (C : CSR m n nnz R)
    (sOIdx sIIdx sScalar sX sY : ℕ) :
    CSR.spmvTotalTraffic C sOIdx sIIdx sScalar sX sY =
      _root_.Papers.arxiv_2307_06305.spmvTotalTraffic m n nnz sOIdx sIIdx sScalar sX sY := by
  rw [spmvTotalTraffic_def, C.rowptr_last]

/-- Full SpMV byte traffic with read-plus-write `y` (`2 * m * sY`) of `C : CSR m n nnz R`. -/
def spmvTotalTrafficRW {m n nnz : ℕ} {R : Type*} (C : CSR m n nnz R)
    (sOIdx sIIdx sScalar sX sY : ℕ) : ℕ :=
  _root_.Papers.arxiv_2307_06305.spmvTotalTrafficRW m n (C.rowptr (Fin.last m))
    sOIdx sIIdx sScalar sX sY

theorem spmvTotalTrafficRW_def {m n nnz : ℕ} {R : Type*} (C : CSR m n nnz R)
    (sOIdx sIIdx sScalar sX sY : ℕ) :
    CSR.spmvTotalTrafficRW C sOIdx sIIdx sScalar sX sY =
      _root_.Papers.arxiv_2307_06305.spmvTotalTrafficRW m n (C.rowptr (Fin.last m))
        sOIdx sIIdx sScalar sX sY := rfl

@[simp] theorem spmvTotalTrafficRW_eq {m n nnz : ℕ} {R : Type*} (C : CSR m n nnz R)
    (sOIdx sIIdx sScalar sX sY : ℕ) :
    CSR.spmvTotalTrafficRW C sOIdx sIIdx sScalar sX sY =
      _root_.Papers.arxiv_2307_06305.spmvTotalTrafficRW m n nnz sOIdx sIIdx sScalar sX sY := by
  rw [spmvTotalTrafficRW_def, C.rowptr_last]

end CSR

namespace StrictCSR

/-- Full SpMV byte traffic of a canonical strict CSR representation `S : StrictCSR m n R`. -/
def spmvTotalTraffic {R : Type*} [Zero R] {m n : ℕ} (S : StrictCSR m n R)
    (sOIdx sIIdx sScalar sX sY : ℕ) : ℕ := CSR.spmvTotalTraffic S.csr sOIdx sIIdx sScalar sX sY

theorem spmvTotalTraffic_def {R : Type*} [Zero R] {m n : ℕ} (S : StrictCSR m n R)
    (sOIdx sIIdx sScalar sX sY : ℕ) :
    StrictCSR.spmvTotalTraffic S sOIdx sIIdx sScalar sX sY =
      CSR.spmvTotalTraffic S.csr sOIdx sIIdx sScalar sX sY := rfl

@[simp] theorem spmvTotalTraffic_eq {R : Type*} [Zero R] {m n : ℕ} (S : StrictCSR m n R)
    (sOIdx sIIdx sScalar sX sY : ℕ) :
    StrictCSR.spmvTotalTraffic S sOIdx sIIdx sScalar sX sY =
      _root_.Papers.arxiv_2307_06305.spmvTotalTraffic m n S.nnz sOIdx sIIdx sScalar sX sY := by
  rw [spmvTotalTraffic_def, CSR.spmvTotalTraffic_eq]

/-- `StrictCSR.spmvTotalTraffic S` equals `spmvTotalTraffic m n S.toMatrix.nnz ...` over any
`AddCommMonoid`. -/
theorem spmvTotalTraffic_eq_toMatrix {R : Type*} [AddCommMonoid R] {m n : ℕ}
    (S : StrictCSR m n R) (sOIdx sIIdx sScalar sX sY : ℕ) :
    StrictCSR.spmvTotalTraffic S sOIdx sIIdx sScalar sX sY =
      _root_.Papers.arxiv_2307_06305.spmvTotalTraffic m n S.toMatrix.nnz
        sOIdx sIIdx sScalar sX sY := by
  rw [StrictCSR.spmvTotalTraffic_eq, StrictCSR.nnz_toMatrix]

end StrictCSR

/-- Vector traffic `ncols * sX + nrows * sY` cancels identically between CSR and DA-CSR, leaving
exact byte savings `nnz * (sIIdx - sIIdx')` in `spmvTotalTraffic`. -/
theorem spmvTotalTraffic_sub_of_iindex_le
    {nrows ncols nnz sOIdx sIIdx' sIIdx sScalar sX sY : ℕ} (hle : sIIdx' ≤ sIIdx) :
    spmvTotalTraffic nrows ncols nnz sOIdx sIIdx sScalar sX sY -
        spmvTotalTraffic nrows ncols nnz sOIdx sIIdx' sScalar sX sY =
      nnz * (sIIdx - sIIdx') := by
  rw [spmvTotalTraffic_def, spmvTotalTraffic_def, Nat.add_assoc, Nat.add_assoc,
    Nat.add_sub_add_right, matrixTraffic_sub_of_iindex_le hle]

/-- Vector traffic `ncols * sX + 2 * nrows * sY` likewise cancels identically in
`spmvTotalTrafficRW`, leaving exact byte savings `nnz * (sIIdx - sIIdx')`. -/
theorem spmvTotalTrafficRW_sub_of_iindex_le
    {nrows ncols nnz sOIdx sIIdx' sIIdx sScalar sX sY : ℕ} (hle : sIIdx' ≤ sIIdx) :
    spmvTotalTrafficRW nrows ncols nnz sOIdx sIIdx sScalar sX sY -
        spmvTotalTrafficRW nrows ncols nnz sOIdx sIIdx' sScalar sX sY =
      nnz * (sIIdx - sIIdx') := by
  rw [spmvTotalTrafficRW_def, spmvTotalTrafficRW_def, Nat.add_assoc, Nat.add_assoc,
    Nat.add_sub_add_right, matrixTraffic_sub_of_iindex_le hle]

/-- Shrinking `sIIdx' < sIIdx` strictly reduces both `spmvTotalTraffic` and `spmvTotalTrafficRW`
whenever `0 < nnz`. -/
theorem spmvTotalTraffic_strict_lt_of_iindex_lt
    {nrows ncols nnz sOIdx sIIdx' sIIdx sScalar sX sY : ℕ}
    (hnnz : 0 < nnz) (hlt : sIIdx' < sIIdx) :
    spmvTotalTraffic nrows ncols nnz sOIdx sIIdx' sScalar sX sY <
        spmvTotalTraffic nrows ncols nnz sOIdx sIIdx sScalar sX sY ∧
      spmvTotalTrafficRW nrows ncols nnz sOIdx sIIdx' sScalar sX sY <
        spmvTotalTrafficRW nrows ncols nnz sOIdx sIIdx sScalar sX sY := by
  have hm := matrixTraffic_strict_lt_of_iindex_lt (nrows := nrows) (sOIdx := sOIdx)
    (sScalar := sScalar) hnnz hlt
  rw [spmvTotalTraffic_def, spmvTotalTraffic_def, spmvTotalTrafficRW_def, spmvTotalTrafficRW_def]
  exact ⟨Nat.add_lt_add_right (Nat.add_lt_add_right hm _) _,
    Nat.add_lt_add_right (Nat.add_lt_add_right hm _) _⟩

private lemma spmvTotalTraffic_eq_nnz_add (nrows ncols nnz sOIdx i s sX sY : ℕ) :
    spmvTotalTraffic nrows ncols nnz sOIdx i s sX sY =
      nnz * (i + s) + ((nrows + 1) * sOIdx + ncols * sX + nrows * sY) := by
  rw [spmvTotalTraffic_def, matrixTraffic_def]; ring

private lemma spmvTotalTrafficRW_eq_nnz_add (nrows ncols nnz sOIdx i s sX sY : ℕ) :
    spmvTotalTrafficRW nrows ncols nnz sOIdx i s sX sY =
      nnz * (i + s) + ((nrows + 1) * sOIdx + ncols * sX + 2 * nrows * sY) := by
  rw [spmvTotalTrafficRW_def, matrixTraffic_def]; ring

private lemma ratio_with_overhead_bounds {nnz a b overhead : ℕ}
    (hnnz : 0 < nnz) (hb : 0 < b) (hle : a ≤ b) :
    (a : ℚ) / (b : ℚ) ≤ ((nnz * a + overhead : ℕ) : ℚ) / ((nnz * b + overhead : ℕ) : ℚ) ∧
      ((nnz * a + overhead : ℕ) : ℚ) / ((nnz * b + overhead : ℕ) : ℚ) ≤
        (a : ℚ) / (b : ℚ) + (overhead : ℚ) / ((nnz * b : ℕ) : ℚ) := by
  have hb_q : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  have hnb_q : (0 : ℚ) < ((nnz * b : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.mul_pos hnnz hb)
  have hden_q : (0 : ℚ) < ((nnz * b + overhead : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.add_pos_left (Nat.mul_pos hnnz hb) overhead)
  have hle_q : (a : ℚ) ≤ (b : ℚ) := Nat.cast_le.mpr hle
  have hov_q : (0 : ℚ) ≤ (overhead : ℚ) := Nat.cast_nonneg overhead
  refine ⟨by rw [div_le_div_iff₀ hb_q hden_q]; push_cast; nlinarith, ?_⟩
  have hcomb : (a : ℚ) / (b : ℚ) + (overhead : ℚ) / ((nnz * b : ℕ) : ℚ) =
      (((nnz * a + overhead : ℕ) : ℚ)) / ((nnz * b : ℕ) : ℚ) := by
    have hnnz_ne : (nnz : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hnnz.ne'
    have hb_ne : (b : ℚ) ≠ 0 := hb_q.ne'
    push_cast; field_simp [hnnz_ne, hb_ne]
  rw [hcomb]
  refine div_le_div_of_nonneg_left (by positivity) hnb_q ?_
  push_cast; linarith

private lemma ratio_with_overhead_abs_sub_le {nnz a b overhead bound : ℕ}
    (hnnz : 0 < nnz) (hb : 0 < b) (hle : a ≤ b) (hov : overhead ≤ bound) :
    |((nnz * a + overhead : ℕ) : ℚ) / ((nnz * b + overhead : ℕ) : ℚ) - (a : ℚ) / (b : ℚ)| ≤
      (bound : ℚ) / ((nnz * b : ℕ) : ℚ) := by
  obtain ⟨hlo, hhi⟩ := ratio_with_overhead_bounds (overhead := overhead) hnnz hb hle
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  have hdiv := div_le_div_of_nonneg_right (Nat.cast_le.mpr hov)
    (Nat.cast_nonneg (nnz * b) : (0 : ℚ) ≤ _)
  linarith

/-- Sandwich bounds on the full SpMV byte-traffic ratio (`spmvTotalTraffic`). -/
theorem spmvTotalTraffic_ratio_bounds
    {nrows ncols nnz sOIdx iCand sCand iBase sBase sX sY : ℕ}
    (hnnz : 0 < nnz) (hbase : 0 < iBase + sBase) (hle : iCand + sCand ≤ iBase + sBase) :
    ((iCand + sCand : ℕ) : ℚ) / ((iBase + sBase : ℕ) : ℚ) ≤
        (spmvTotalTraffic nrows ncols nnz sOIdx iCand sCand sX sY : ℚ) /
          (spmvTotalTraffic nrows ncols nnz sOIdx iBase sBase sX sY : ℚ) ∧
      (spmvTotalTraffic nrows ncols nnz sOIdx iCand sCand sX sY : ℚ) /
          (spmvTotalTraffic nrows ncols nnz sOIdx iBase sBase sX sY : ℚ) ≤
        ((iCand + sCand : ℕ) : ℚ) / ((iBase + sBase : ℕ) : ℚ) +
          (((nrows + 1) * sOIdx + ncols * sX + nrows * sY : ℕ) : ℚ) /
            ((nnz * (iBase + sBase) : ℕ) : ℚ) := by
  rw [spmvTotalTraffic_eq_nnz_add, spmvTotalTraffic_eq_nnz_add]
  exact ratio_with_overhead_bounds hnnz hbase hle

/-- Sandwich bounds on the read-plus-write full SpMV byte-traffic ratio (`spmvTotalTrafficRW`). -/
theorem spmvTotalTrafficRW_ratio_bounds
    {nrows ncols nnz sOIdx iCand sCand iBase sBase sX sY : ℕ}
    (hnnz : 0 < nnz) (hbase : 0 < iBase + sBase) (hle : iCand + sCand ≤ iBase + sBase) :
    ((iCand + sCand : ℕ) : ℚ) / ((iBase + sBase : ℕ) : ℚ) ≤
        (spmvTotalTrafficRW nrows ncols nnz sOIdx iCand sCand sX sY : ℚ) /
          (spmvTotalTrafficRW nrows ncols nnz sOIdx iBase sBase sX sY : ℚ) ∧
      (spmvTotalTrafficRW nrows ncols nnz sOIdx iCand sCand sX sY : ℚ) /
          (spmvTotalTrafficRW nrows ncols nnz sOIdx iBase sBase sX sY : ℚ) ≤
        ((iCand + sCand : ℕ) : ℚ) / ((iBase + sBase : ℕ) : ℚ) +
          (((nrows + 1) * sOIdx + ncols * sX + 2 * nrows * sY : ℕ) : ℚ) /
            ((nnz * (iBase + sBase) : ℕ) : ℚ) := by
  rw [spmvTotalTrafficRW_eq_nnz_add, spmvTotalTrafficRW_eq_nnz_add]
  exact ratio_with_overhead_bounds hnnz hbase hle

/-- Dimension-normalized convergence bound for `spmvTotalTraffic` as `nnz / max nrows ncols → ∞`. -/
theorem spmvTotalTraffic_ratio_sub_le_div_nnz
    {nrows ncols nnz sOIdx iCand sCand iBase sBase sX sY : ℕ}
    (hdim : 0 < max nrows ncols) (hnnz : 0 < nnz) (hbase : 0 < iBase + sBase)
    (hle : iCand + sCand ≤ iBase + sBase) :
    |(spmvTotalTraffic nrows ncols nnz sOIdx iCand sCand sX sY : ℚ) /
          (spmvTotalTraffic nrows ncols nnz sOIdx iBase sBase sX sY : ℚ) -
        ((iCand + sCand : ℕ) : ℚ) / ((iBase + sBase : ℕ) : ℚ)| ≤
      ((2 * sOIdx + sX + sY : ℕ) : ℚ) * (max nrows ncols : ℚ) /
        ((nnz * (iBase + sBase) : ℕ) : ℚ) := by
  have hov : (nrows + 1) * sOIdx + ncols * sX + nrows * sY ≤
      (2 * sOIdx + sX + sY) * max nrows ncols := by
    have hr1 : nrows + 1 ≤ 2 * max nrows ncols := by omega
    calc
      (nrows + 1) * sOIdx + ncols * sX + nrows * sY ≤
          (2 * max nrows ncols) * sOIdx + max nrows ncols * sX + max nrows ncols * sY :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right sOIdx hr1)
          (Nat.mul_le_mul_right sX (le_max_right _ _))) (Nat.mul_le_mul_right sY (le_max_left _ _))
      _ = (2 * sOIdx + sX + sY) * max nrows ncols := by ring
  rw [spmvTotalTraffic_eq_nnz_add, spmvTotalTraffic_eq_nnz_add, ← Nat.cast_max, ← Nat.cast_mul]
  exact ratio_with_overhead_abs_sub_le hnnz hbase hle hov

/-- Dimension-normalized convergence bound for `spmvTotalTrafficRW` as
`nnz / max nrows ncols → ∞`. -/
theorem spmvTotalTrafficRW_ratio_sub_le_div_nnz
    {nrows ncols nnz sOIdx iCand sCand iBase sBase sX sY : ℕ}
    (hdim : 0 < max nrows ncols) (hnnz : 0 < nnz) (hbase : 0 < iBase + sBase)
    (hle : iCand + sCand ≤ iBase + sBase) :
    |(spmvTotalTrafficRW nrows ncols nnz sOIdx iCand sCand sX sY : ℚ) /
          (spmvTotalTrafficRW nrows ncols nnz sOIdx iBase sBase sX sY : ℚ) -
        ((iCand + sCand : ℕ) : ℚ) / ((iBase + sBase : ℕ) : ℚ)| ≤
      ((2 * sOIdx + sX + 2 * sY : ℕ) : ℚ) * (max nrows ncols : ℚ) /
        ((nnz * (iBase + sBase) : ℕ) : ℚ) := by
  have hov : (nrows + 1) * sOIdx + ncols * sX + 2 * nrows * sY ≤
      (2 * sOIdx + sX + 2 * sY) * max nrows ncols := by
    have hr1 : nrows + 1 ≤ 2 * max nrows ncols := by omega
    calc
      (nrows + 1) * sOIdx + ncols * sX + 2 * nrows * sY ≤
          (2 * max nrows ncols) * sOIdx + max nrows ncols * sX + (2 * max nrows ncols) * sY :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right sOIdx hr1)
          (Nat.mul_le_mul_right sX (le_max_right _ _)))
          (Nat.mul_le_mul_right sY (Nat.mul_le_mul_left 2 (le_max_left _ _)))
      _ = (2 * sOIdx + sX + 2 * sY) * max nrows ncols := by ring
  rw [spmvTotalTrafficRW_eq_nnz_add, spmvTotalTrafficRW_eq_nnz_add, ← Nat.cast_max, ← Nat.cast_mul]
  exact ratio_with_overhead_abs_sub_le hnnz hbase hle hov

/-- SpMV memory throughput `traffic / t` [Byte/s] for byte traffic `traffic` and runtime `t`. -/
noncomputable def spmvThroughput (traffic : ℕ) (t : ℝ) : ℝ := opThroughput (traffic : ℝ) t

theorem spmvThroughput_def (traffic : ℕ) (t : ℝ) :
    spmvThroughput traffic t = opThroughput (traffic : ℝ) t := rfl

/-- `spmvThroughput` is strictly positive whenever `0 < traffic` and `0 < t`. -/
theorem spmvThroughput_pos {traffic : ℕ} {t : ℝ} (htraffic : 0 < traffic) (ht : 0 < t) :
    0 < spmvThroughput traffic t := by
  rw [spmvThroughput_def]; exact opThroughput_pos (Nat.cast_pos.mpr htraffic) ht

/-- Relative SpMV throughput `(trafficCand / tCand) / (trafficBase / tBase)`. -/
noncomputable def spmvRelThroughput (trafficCand trafficBase : ℕ) (tCand tBase : ℝ) : ℝ :=
  spmvThroughput trafficCand tCand / spmvThroughput trafficBase tBase

theorem spmvRelThroughput_def (trafficCand trafficBase : ℕ) (tCand tBase : ℝ) :
    spmvRelThroughput trafficCand trafficBase tCand tBase =
      spmvThroughput trafficCand tCand / spmvThroughput trafficBase tBase := rfl

/-- For `0 < trafficBase` and `tCand, tBase > 0`, relative SpMV throughput equals
`(trafficCand / trafficBase) * (tBase / tCand)`. -/
theorem spmvThroughput_div_eq {trafficCand trafficBase : ℕ} {tCand tBase : ℝ}
    (hBase : 0 < trafficBase) (htCand : 0 < tCand) (htBase : 0 < tBase) :
    spmvThroughput trafficCand tCand / spmvThroughput trafficBase tBase =
      ((trafficCand : ℝ) / (trafficBase : ℝ)) * (tBase / tCand) := by
  have hBase' : (trafficBase : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hBase.ne'
  have htCand' : tCand ≠ 0 := htCand.ne'
  have htBase' : tBase ≠ 0 := htBase.ne'
  rw [spmvThroughput_def, spmvThroughput_def, opThroughput_def, opThroughput_def]
  field_simp [hBase', htCand', htBase']

/-- Relative SpMV throughput equals the byte-traffic ratio `(trafficCand / trafficBase)` multiplied
by the relative SpMV performance. -/
theorem spmvThroughput_div_eq_traffic_ratio_mul_perf_ratio
    {nrows nnz trafficCand trafficBase : ℕ} {tCand tBase : ℝ}
    (hW : 0 < spmvWork nrows nnz) (hBase : 0 < trafficBase)
    (htCand : 0 < tCand) (htBase : 0 < tBase) :
    spmvThroughput trafficCand tCand / spmvThroughput trafficBase tBase =
      ((trafficCand : ℝ) / (trafficBase : ℝ)) *
        (spmvPerf nrows nnz tCand / spmvPerf nrows nnz tBase) := by
  rw [spmvThroughput_div_eq hBase htCand htBase, spmvPerf_div_eq_inv_time_ratio hW htCand htBase]

/-- Bundled `spmvRelThroughput` / `spmvRelPerf` form of the scaled relative performance identity. -/
theorem spmvRelThroughput_eq_traffic_ratio_mul_spmvRelPerf
    {nrows nnz trafficCand trafficBase : ℕ} {tCand tBase : ℝ}
    (hW : 0 < spmvWork nrows nnz) (hBase : 0 < trafficBase)
    (htCand : 0 < tCand) (htBase : 0 < tBase) :
    spmvRelThroughput trafficCand trafficBase tCand tBase =
      ((trafficCand : ℝ) / (trafficBase : ℝ)) * spmvRelPerf nrows nnz tCand tBase := by
  rw [spmvRelThroughput_def, spmvRelPerf_def]
  exact spmvThroughput_div_eq_traffic_ratio_mul_perf_ratio hW hBase htCand htBase

/-- Candidate SpMV achieves strict speedup `1 < P_cand / P_base` if and only if its relative
throughput strictly exceeds the traffic ratio `trafficCand / trafficBase`. -/
theorem one_lt_spmvPerf_div_iff_traffic_ratio_lt_throughput_div
    {nrows nnz trafficCand trafficBase : ℕ} {tCand tBase : ℝ}
    (hW : 0 < spmvWork nrows nnz) (hCand : 0 < trafficCand) (hBase : 0 < trafficBase)
    (htCand : 0 < tCand) (htBase : 0 < tBase) :
    1 < spmvPerf nrows nnz tCand / spmvPerf nrows nnz tBase ↔
      ((trafficCand : ℝ) / (trafficBase : ℝ)) <
        spmvThroughput trafficCand tCand / spmvThroughput trafficBase tBase := by
  have hr_pos : 0 < (trafficCand : ℝ) / (trafficBase : ℝ) :=
    div_pos (Nat.cast_pos.mpr hCand) (Nat.cast_pos.mpr hBase)
  rw [spmvThroughput_div_eq_traffic_ratio_mul_perf_ratio hW hBase htCand htBase]
  exact ⟨fun h ↦ by simpa using mul_lt_mul_of_pos_left h hr_pos,
    fun h ↦ lt_of_mul_lt_mul_left (by simpa using h) hr_pos.le⟩

/-- When `trafficCand < trafficBase`, even a slight drop in relative throughput below `1` still
yields strict SpMV speedup (`1 < P_cand / P_base` and `tCand < tBase`) whenever relative throughput
remains above `trafficCand / trafficBase`. -/
theorem spmv_speedup_of_slight_throughput_drop
    {nrows nnz trafficCand trafficBase : ℕ} {tCand tBase : ℝ}
    (hW : 0 < spmvWork nrows nnz) (hCand : 0 < trafficCand) (hlt : trafficCand < trafficBase)
    (htCand : 0 < tCand) (htBase : 0 < tBase)
    (hgt : ((trafficCand : ℝ) / (trafficBase : ℝ)) <
      spmvThroughput trafficCand tCand / spmvThroughput trafficBase tBase)
    (hdrop : spmvThroughput trafficCand tCand / spmvThroughput trafficBase tBase < 1) :
    (trafficCand : ℝ) / (trafficBase : ℝ) < 1 ∧
      1 < spmvPerf nrows nnz tCand / spmvPerf nrows nnz tBase ∧
      tCand < tBase := by
  have hBase : 0 < trafficBase := lt_trans hCand hlt
  have hperf : 1 < spmvPerf nrows nnz tCand / spmvPerf nrows nnz tBase :=
    (one_lt_spmvPerf_div_iff_traffic_ratio_lt_throughput_div hW hCand hBase htCand htBase).mpr hgt
  exact ⟨lt_trans hgt hdrop, hperf, (one_lt_spmvPerf_div_iff hW htCand htBase).mp hperf⟩

/-- At asymptotic `float64` traffic ratio `5 / 6` (`int32 → int16`) and speedup factor
`1 + 175 / 1000 = 47 / 40` (`87.5%` of the `+20% = 6 / 5` Roofline uplift), relative throughput
equals `(5 / 6) * (47 / 40) = 47 / 48 ∈ (5 / 6, 1)`. -/
theorem spmv_large_cache_benchmark_47_48 :
    (1 : ℚ) + 175 / 1000 = 47 / 40 ∧
      ((47 : ℚ) / 40 - 1) / ((6 : ℚ) / 5 - 1) = 875 / 1000 ∧
      asymptoticTrafficRatio .int16 .float64 .int32 .float64 * (47 / 40) = 47 / 48 ∧
      asymptoticTrafficRatio .int16 .float64 .int32 .float64 < 47 / 48 ∧
      (47 : ℚ) / 48 < 1 ∧ (1 : ℚ) < 47 / 40 ∧ (47 : ℚ) / 40 < 6 / 5 := by
  rw [fig3_iso_scalar_int32_to_int16.1]; norm_num

/-- Non-vacuity witness on a `4 × 4` banded sparse matrix (`nrows = ncols = 4`, `nnz = 5`,
`rectBandwidth = 1`): exhibits a strict, row-sorted `C : CSR 4 4 5 ℝ` jointly satisfying positive
SpMV work, strict matrix and full-SpMV byte-traffic reduction (`int32 → int16`), and strict
Roofline SpMV performance improvement. -/
theorem exists_csr_spmv_traffic_roofline_witness :
    ∃ (C : CSR 4 4 5 ℝ) (tCand tBase : ℝ),
      C.IsStrict ∧ C.IsRowSorted ∧ C.toMatrix.rectBandwidth = 1 ∧ CSR.spmvWork C = 18 ∧
      CSR.byteTraffic C 4 2 8 = 70 ∧ CSR.byteTraffic C 4 4 8 = 80 ∧
      CSR.spmvTotalTraffic C 4 2 8 8 8 = 134 ∧ CSR.spmvTotalTraffic C 4 4 8 8 8 = 144 ∧
      0 < tCand ∧ 0 < tBase ∧
      spmvThroughput (CSR.spmvTotalTraffic C 4 2 8 8 8) tCand =
        spmvThroughput (CSR.spmvTotalTraffic C 4 4 8 8 8) tBase ∧
      spmvPerf 4 5 tBase < spmvPerf 4 5 tCand := by
  let rowptr : Fin 5 → ℕ := ![0, 1, 2, 4, 5]
  let colids : Fin 5 → Fin 4 := ![0, 2, 1, 3, 3]
  let C : CSR 4 4 5 ℝ :=
    { rowptr := rowptr, colids := colids, values := fun _ ↦ 1
      rowptr_zero := rfl, rowptr_last := rfl
      rowptr_mono := fun a b hab ↦ by revert a b hab; decide
      colids_nodup_per_row := fun r i j hi₁ hi₂ hj₁ hj₂ hcol ↦ by
        revert r i j hi₁ hi₂ hj₁ hj₂ hcol; decide }
  have hstrict : C.IsStrict := fun _ ↦ one_ne_zero
  have hsorted : C.IsRowSorted := fun r i j hi₁ hij hj₂ ↦ by revert r i j hi₁ hij hj₂; decide
  have hbw : C.toMatrix.rectBandwidth = 1 := by
    rw [hstrict.rectBandwidth_toMatrix]
    have h0 : C.rowOfIdx 0 = 0 := (C.rowOfIdx_eq_iff 0 0).mpr (by decide)
    have h1 : C.rowOfIdx 1 = 1 := (C.rowOfIdx_eq_iff 1 1).mpr (by decide)
    have h2 : C.rowOfIdx 2 = 2 := (C.rowOfIdx_eq_iff 2 2).mpr (by decide)
    have h3 : C.rowOfIdx 3 = 2 := (C.rowOfIdx_eq_iff 3 2).mpr (by decide)
    have h4 : C.rowOfIdx 4 = 3 := (C.rowOfIdx_eq_iff 4 3).mpr (by decide)
    refine le_antisymm (Finset.sup_le_iff.mpr fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp [h0, h1, h2, h3, h4, C, colids]
    · have hle := Finset.le_sup (f := fun i : Fin 5 ↦
        Int.natAbs ((C.colids i : ℤ) - (C.rowOfIdx i : ℤ))) (Finset.mem_univ (1 : Fin 5))
      simpa [h1, C, colids] using hle
  have hwork : CSR.spmvWork C = 18 := by rw [CSR.spmvWork_eq, spmvWork_def]
  have hbt2 : CSR.byteTraffic C 4 2 8 = 70 := by
    rw [CSR.byteTraffic_eq_matrixTraffic, matrixTraffic_def]
  have hbt4 : CSR.byteTraffic C 4 4 8 = 80 := by
    rw [CSR.byteTraffic_eq_matrixTraffic, matrixTraffic_def]
  have htot2 : CSR.spmvTotalTraffic C 4 2 8 8 8 = 134 := by
    rw [CSR.spmvTotalTraffic_eq, spmvTotalTraffic_def, matrixTraffic_def]
  have htot4 : CSR.spmvTotalTraffic C 4 4 8 8 8 = 144 := by
    rw [CSR.spmvTotalTraffic_eq, spmvTotalTraffic_def, matrixTraffic_def]
  refine ⟨C, 134, 144, hstrict, hsorted, hbw, hwork, hbt2, hbt4, htot2, htot4,
    by norm_num, by norm_num, ?_, ?_⟩
  · rw [htot2, htot4, spmvThroughput_def, spmvThroughput_def, opThroughput_def, opThroughput_def]
    norm_num
  · rw [spmvPerf_def, spmvPerf_def, opPerf_def, opPerf_def, spmvWork_def]; norm_num

end SpMVMetrics

end Papers.arxiv_2307_06305
