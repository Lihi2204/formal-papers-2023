# Value-Compressed Sparse Column (VCSC): Sparse Matrix Storage for Redundant Data (`arXiv:2309.04355`)

Lean 4 (`v4.36.0`) formalization of the sparse matrix compression formats, binary serialization, algebraic operations, and analytical memory/redundancy theory introduced in `arXiv:2309.04355`.

## Source & Attribution

- **Title**: *Value-Compressed Sparse Column (VCSC): Sparse Matrix Storage for Redundant Data*
- **Author(s)**: Skyler Ruiter, Seth Wolfgang, Marc Tunnell, Timothy Triche, Erin Carrier, Zachary DeBruine
- **Copyright**: Copyright © 2023 Skyler Ruiter, Seth Wolfgang, Marc Tunnell, Timothy Triche, Erin Carrier, Zachary DeBruine (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.04355 (`arXiv:2309.04355`); DOI: https://doi.org/10.1109/BigData62323.2024.10825091
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, lossless data structures, exact byte-size equations, compressed linear-algebra operations, and analytical redundancy/compression properties from the compiled source `main.tex` (`arXiv:2309.04355`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical hardware timing benchmarks and real-world dataset measurements (Tables 1–2 and Figures 2–4 in Section 4) are outside the scope of formal proof.

## Module Map

| Module | Contents |
| :--- | :--- |
| [BytePacking.lean](Papers/arxiv_2309_04355/BytePacking.lean) | Positive-delta encoding/decoding, minimum uniform byte width (`byteWidth`, `listByteWidth`), base-256 byte-packing (`packNat`, `unpackNat`), pigeonhole delta-gap bounds, and prefix-free zero-delimited byte streams (`encodeDeltaBytes`, `decodeDeltaBytes`). |
| [Formats.lean](Papers/arxiv_2309_04355/Formats.lean) | Matrix sparsity/uniqueness statistics (`colSupport`, `colNnz`, `matrixNnz`, `colUniqueVals`, `colNUniq`, `colValRows`, `nonemptyCols`) and lossless `COOMatrix`, `CSCMatrix`, and `VCSCMatrix` formats with exact Equations (1) and (2). |
| [IVCSC.lean](Papers/arxiv_2309_04355/IVCSC.lean) | Fixed-width `ValueCodec`s (1-, 2-, 4-, 8-byte integer codecs), `IVCSCSection`, `IVCSCColumn`, `IVCSCMatrix`, literal single-array flat byte serialization/deserialization, exact Equation (3), and index byte-width bounds. |
| [Operations.lean](Papers/arxiv_2309_04355/Operations.lean) | Full nonzero iterators (and `List.Perm` equivalence across CSC, VCSC, and IVCSC), unique-value VCSC scalar multiplication (`VCSCMatrix.scale`), and compressed SpMV (`mulVec`) and SpMM (`mulMatrix`). |
| [Redundancy.lean](Papers/arxiv_2309_04355/Redundancy.lean) | Equation (4) (`columnRedundancy`), Mean Matrix Redundancy (`meanMatrixRedundancy`), scale invariance, comparison with naive redundancy, asymptotic row-count limit `→ 1`, CSC dense-ratio limit (`20%` at 90% sparsity), VCSC/IVCSC vs CSC crossover thresholds (`0.23` and `0.167`), VCSC theoretical minimum, and dense-matrix compression regimes. |
| [Witnesses.lean](Papers/arxiv_2309_04355/Witnesses.lean) | Unconditional non-degenerate intended-domain witnesses jointly exercising all formats, flat byte codecs, operations, sharpness at `MMR = 0`, delta byte-width reduction, and dense-matrix compression. |

## Source-to-Lean Correspondence (`arXiv:2309.04355`, `main.tex`)

All declarations live in `namespace Papers.arxiv_2309_04355`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| COO format (§1, `main.tex:120`) | `COOMatrix`, `COOMatrix.ofMatrix`, `COOMatrix.toMatrix`, `COOMatrix.toMatrix_ofMatrix`, `COOMatrix.entries_length_eq_nnz` |
| CSC format & Eq. (1) `eq:cscmem` (§1, §3.1, `main.tex:121, 204-209`) | `CSCMatrix`, `CSCMatrix.ofMatrix`, `CSCMatrix.ofCOO`, `CSCMatrix.toMatrix_ofMatrix`, `CSCMatrix.byteSize`, `CSCMatrix.byteSize_eq_formula` |
| VCSC format & Eq. (2) `eq:vcscmem` (§3.1, `main.tex:187-228`) | `VCSCColumn`, `VCSCMatrix`, `VCSCMatrix.ofMatrix`, `VCSCMatrix.ofCOO`, `VCSCMatrix.ofCSC`, `VCSCMatrix.toMatrix_ofMatrix`, `VCSCMatrix.byteSize`, `VCSCMatrix.byteSize_eq_formula` |
| Positive-delta encoding & byte-packing (§3.2, `main.tex:233-243`) | `positiveDeltaEncode`, `positiveDeltaDecode`, `positiveDeltaDecode_encode`, `positiveDeltaEncode_tail_pos`, `positiveDeltaEncode_le_last`, `positiveDeltaEncode_le_gap`, `byteWidth`, `listByteWidth`, `packNat`, `unpackNat`, `unpackNat_packNat`, `encodeDeltaBytes`, `decodeDeltaBytes`, `decodeDeltaBytes_encodeDeltaBytes_append`, `positiveDelta_bytePack_roundtrip` |
| IVCSC format, single-array byte stream & Eq. (3) `eq:ivcscmem` (§3.2, `main.tex:231-265`) | `ValueCodec`, `uint8Codec`..`uint64Codec`, `IVCSCSection`, `IVCSCColumn`, `IVCSCMatrix`, `IVCSCColumn.encodeBytes`, `decodeIVCSCColumnBytes`, `IVCSCColumn.decodeBytes_encodeBytes`, `IVCSCColumn.byteSize_eq_header_add_encodeBytes`, `IVCSCMatrix.byteSize_eq_formula`, `IVCSCMatrix.toMatrix_ofVCSC`, `IVCSCMatrix.toMatrix_ofMatrix`, `IVCSCMatrix.toMatrix_ofCOO` |
| Non-sequential full nonzero iteration (§3.1–3.2, §4.3, `main.tex:197, 242-243, 501`) | `CSCMatrix.nonzeroEntries`, `VCSCMatrix.nonzeroEntries`, `IVCSCMatrix.nonzeroEntries`, `VCSCMatrix.nonzeroEntries_perm_csc`, `IVCSCMatrix.nonzeroEntries_perm_csc`, `VCSCMatrix.nonzeroEntries_length`, `IVCSCMatrix.nonzeroEntries_length` |
| VCSC unique-value scalar multiplication (§4.3, `main.tex:504`) | `VCSCColumn.scale`, `VCSCMatrix.scale`, `VCSCMatrix.toMatrix_scale`, `VCSCMatrix.scale_byteSize_eq`, `VCSCMatrix.scale_mulCount_le_nnz` |
| Compressed SpMV & SpMM (§4.1, §4.3, `main.tex:292, 506`) | `VCSCMatrix.mulVec`, `VCSCMatrix.mulVec_eq`, `IVCSCMatrix.mulVec`, `IVCSCMatrix.mulVec_eq`, `VCSCMatrix.mulMatrix`, `VCSCMatrix.mulMatrix_eq`, `IVCSCMatrix.mulMatrix`, `IVCSCMatrix.mulMatrix_eq` |
| Column redundancy Eq. (4) `eq:redundancy` & MMR (§4.2, `main.tex:301-316`) | `columnRedundancy`, `matrixColRedundancy`, `meanMatrixRedundancy`, `naiveRedundancy`, `columnRedundancy_nonneg`, `columnRedundancy_lt_one`, `columnRedundancy_eq_zero_iff`, `columnRedundancy_scale_invariant`, `columnRedundancy_lt_iff_ratio_lt`, `columnRedundancy_lt_naiveRedundancy`, `columnRedundancy_example_million` |
| Row-count redundancy upper bound & limit `→ 1` (§4.2, `main.tex:356`) | `maxColumnRedundancy`, `matrixColRedundancy_le_max`, `maxColumnRedundancy_strictMono`, `maxColumnRedundancy_lt_one`, `tendsto_maxColumnRedundancy`, `meanMatrixRedundancy_le_max`, `meanMatrixRedundancy_lt_one` |
| CSC redundancy independence & 20% dense ratio at 90% sparsity (§4.2, `main.tex:348-350`) | `denseByteSize`, `csc_byteSize_indep_of_redundancy`, `csc_dense_ratio_eq`, `csc_dense_ratio_ninety_percent_tendsto` |
| VCSC vs CSC crossover (`0.23`), low-redundancy overhead & theoretical minimum (§4.2, `main.tex:351-352`) | `vcsc_le_csc_iff`, `vcsc_lt_csc_iff`, `vcsc_gt_csc_of_zero_redundancy`, `vcscCrossoverThreshold`, `vcsc_lt_csc_of_redundancy_gt_threshold`, `vcscCrossoverThreshold_four_four_bounds`, `vcsc_byteSize_ge_min`, `vcsc_byteSize_eq_min_iff`, `vcsc_fully_redundant_ratio_csc_tendsto` |
| IVCSC width bounds, CSC crossover (`0.167`) & dense-matrix compression (§4.2, `main.tex:321, 351-355`) | `IVCSCSection.idxWidth_le_of_rows`, `IVCSCSection.idxWidth_le_gap`, `IVCSCSection.idxWidth_eq_one_of_dense`, `ivcsc_byteSize_le_of_width_bound`, `ivcsc_byteSize_le_of_rows`, `ivcscCrossoverThreshold`, `ivcscCrossoverThreshold_four_four_three_bounds`, `ivcsc_lt_csc_of_bound`, `ivcsc_lt_dense_of_fully_dense_constant`, `vcsc_lt_dense_of_fully_dense_constant` |

## Formalization Notes

- **Zero-based positive-delta framing (`main.tex:235-236`)**: In 0-based `Fin m` row indexing, the first occurrence of a unique value may lie at row `0`. Because every unique value section in a column occurs at least once (`nnz_j ≥ 1`), storing `d₀ = r₀` as the mandatory first `w`-byte entry and `d_t = r_t - r_{t-1} ≥ 1` for all `t ≥ 1` ensures that the `w`-byte zero delimiter never collides with any subsequent delta while preserving the exact `(nnz_j + 1) * idxWid_j` byte count of Equation (3) (`eq:ivcscmem`).
- **Exact analytical crossover thresholds (`main.tex:344, 351`)**: For 4-byte values and 4-byte indices, the exact column-redundancy crossover above which VCSC beats CSC is `1 - 1 / (log₁₀(2) + 1) ∈ (0.23, 0.232)` (`vcscCrossoverThreshold_four_four_bounds`), matching the paper's reported `0.23`; at 3-byte delta packing (`m ≤ 2^24`, which holds for `m = 10^6` in Figure 3a), the exact asymptotic IVCSC-vs-CSC crossover is `1 - 1 / (log₁₀(8/5) + 1) ∈ (0.167, 0.171)` (`ivcscCrossoverThreshold_four_four_three_bounds`), matching the paper's reported `0.167`.
- **Empirical sections**: Section 4's cluster timing benchmarks and dataset compression ratios (Tables 1–2, Figures 2–4) are empirical measurements rather than mathematical theorems and are not formalized.
