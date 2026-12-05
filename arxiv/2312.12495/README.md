# A Huffman-Based Short Message Service Compression Technique Using Adjacent Distance Array

Standalone Lean 4 formalization of Pranta Sarker and Mir Lutfur Rahman, *"A Huffman based short message service compression technique using adjacent distance array"* (`arXiv:2312.12495`, DOI: `10.1504/IJICT.2022.10052558`). All definitions and theorems live in `namespace Papers.arxiv_2312_12495` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building directly on `Mathlib` and `CslibFrontier.Algorithms.Lean.Huffman`.

## Source & Attribution

- **Title**: *A Huffman based short message service compression technique using adjacent distance array*
- **Author(s)**: Pranta Sarker, Mir Lutfur Rahman
- **Copyright**: Copyright © 2023 Pranta Sarker, Mir Lutfur Rahman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.12495 (`arXiv:2312.12495`); DOI: https://doi.org/10.1504/IJICT.2022.10052558
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The paper introduces an Adjacent Distance Array (ADA) data structure built on binary Huffman coding to compress Short Message Service (SMS) payloads beyond the conventional 160-character GSM 7-bit limit (1,120 bits) while avoiding full Huffman tree traversal for adjacent symbols during decompression.

This formalization covers all mathematical definitions, algorithms, equations, worked examples, and quantitative compression bounds in the paper:

- **Huffman coding foundation** (Sections 3.3 and 4.1): directly reuses `CslibFrontier.Algorithms.Lean.Huffman.{Basic,Optimality,TwoQueue}` (`CodeTree`, `IsHuffmanBuild`, `huffman`, `huffman_spec`, `huffman_optimal`, `huffman_optimal_isPrefixFree`, `huffman_optimal_isUniquelyDecodable`, `CodeTree.decode_encode`, `CodeTree.length_encode_eq_weightedPathLength_count`) and `Mathlib.InformationTheory.Coding.{PrefixFree,UniquelyDecodable}` (`InformationTheory.IsPrefixFree`, `InformationTheory.IsUniquelyDecodable`).
- **ADA coding scheme & lossless correctness** (Sections 4.2.1–4.2.2 and 5.1–5.2): formalizes the threshold `T = 2^x - 1` (Equation (2)), the `(x + 2)`-bit `'1{0/1}'`-prefixed signed distance code and `'0'` separator grammar, proves prefix-freeness and unique decodability of the ADA stream alphabet, proves lossless round-trip recovery (`adaDecode_adaEncode`, `ada_endToEnd_huffman`), and proves exact Huffman tree-traversal reduction (`adaDecodeTraversals_adaEncodeWith`).
- **Memory equations & compression guarantees** (Sections 3.1, 4.2.1, 5.1, 6.1–6.2): proves exact bit-length formulas for `encoded` (Equation (3)), `adjacent` (repaired Equation (4) + separators `S_N`), and total memory (Equation (5)); proves a `2k`-bit undercount theorem and compiling counterexample for literal Equation (4); proves Section 5.1 Condition 2 bit savings, exact pure-Huffman comparison, unconditional GSM 7-bit dominance on alphabets of at most 64 distinct symbols, unconditional `> 200`-character SMS capacity on alphabets of at most 16 distinct symbols, and exact Table 1 / Tables 5–6 metric characterizations.
- **Worked examples & witnesses** (Tables 3, 5, and 6; Figures 1–5): verifies all 11 codewords, `IsHuffmanBuild` optimality (`WPL = 57`), and `T = 7` ADA encoding/decoding on `M = "Hi! good morning."`; provides a non-degenerate active-ADA witness (`activeWitnessMsg`) exercising positive and negative signed distances, traversal savings, the `T = 7` vs. `T = 15` threshold trade-off, and the Equation (4) counterexample; and verifies the exact ADA bit-count congruence and capacity bounds across all ten rows of Tables 5 and 6.

Empirical hardware/compiler execution timings (Windows 7 / GCC 8.1.0 in Section 6) are experimental measurements outside the scope of mathematical theorem proving.

## Module Structure

- [Papers/arxiv_2312_12495.lean](Papers/arxiv_2312_12495/): public re-export umbrella.
- [Defs.lean](Papers/arxiv_2312_12495/Defs.lean): SMS capacity constants, threshold and signed distance codecs, `AdaRun` / `AdaEncoded`, canonical ADA encoder/decoder and traversal counter, memory formulas `delta1` / `delta2Literal` / `delta2Exact` / `totalMemoryExact`, and SMS metrics.
- [Correctness.lean](Papers/arxiv_2312_12495/Correctness.lean): upstream Huffman optimality recalls, ADA token alphabet prefix-freeness and unique decodability, lossless ADA round-trip theorems, end-to-end Huffman + ADA theorem, and exact Huffman tree-traversal reduction.
- [Compression.lean](Papers/arxiv_2312_12495/Compression.lean): symbol frequency conservation, Equations (3)–(5), literal Equation (4) undercount analysis, Section 5.1 Condition 2 bit-savings bound, pure-Huffman comparison, balanced-tree and alphabet-bounded GSM 7-bit / `> 200`-character theorems, and Table 1 / Tables 5–6 metric equivalences.
- [Examples.lean](Papers/arxiv_2312_12495/Examples.lean): worked example `"Hi! good morning."` (Table 3, Figures 1–5), non-degenerate active-ADA witness and literal Equation (4) counterexample (`activeWitnessMsg`), and Table 5–6 verification.

## Source-to-Lean Correspondence

| Source item (`arXiv:2312.12495`) | Lean declaration(s) in `Papers.arxiv_2312_12495` |
| :--- | :--- |
| Section 3.1, Table 1: SMS payload limits | `smsPayloadBytes`, `smsCapacityBits`, `gsm7BitsPerChar`, `gsm7MaxChars`, `smsCapacity_table1` |
| Sections 3.3 & 4.1: Binary Huffman prefix-free codes and optimality | `huffman_codewordSet_isPrefixFree`, `huffman_codewordSet_isUniquelyDecodable`, `huffman_lossless_roundtrip`, `huffman_weightedPathLength_optimal`, `huffman_optimal_over_prefixFree`, `huffman_optimal_over_uniquelyDecodable` |
| Sections 3.3 & 4.1, Table 3 & Figure 1: `"Hi! good morning."` Huffman tree | `exampleMsg`, `exampleTree`, `exampleTree_codewords_table3`, `exampleTree_isHuffmanBuild`, `exampleTree_optimal` |
| Section 4.2.1, Equations (1)–(2): `T ≥ \|S_{i+1} - S_i\|`, `T = 2^x - 1` | `threshold`, `charDiff`, `charDist`, `charDist_le_threshold_iff_lt_pow` |
| Section 4.2.1: `'1{0/1}'`-prefixed distance coding and `'0'` separator | `adjCodeLen`, `encodeSignedDist`, `decodeSignedDist`, `adjTokenSet`, `adjTokenSet_isPrefixFree`, `adjTokenSet_isUniquelyDecodable` |
| Section 4.2.1, Equation (3): `δ₁ = ∑ (F_i - A_i) × C_i` | `abatementCount`, `delta1`, `count_msg_eq_base_add_adj`, `length_encoded_eq_delta1` |
| Section 4.2.1, Equation (4) (literal vs. repaired) | `delta2Literal`, `delta2Exact`, `length_adjacent_eq_delta2Exact_add_separators`, `length_adjacent_eq_pred_add_mul`, `length_adjacent_eq_delta2Literal_add_two_mul`, `literal_eq4_undercounts_of_adj_pos`, `literal_eq4_counterexample` |
| Section 4.2.1, Equation (5): `δ = δ₁ + δ₂ + H_T + S_N` | `separatorCount`, `totalMemoryExact`, `totalPayloadBits_add_header_eq_totalMemoryExact` |
| Sections 4.2.1–4.2.2 & 5.1–5.2: ADA encode/decode & Condition 2 | `adaCondition`, `adaEncode`, `adaDecode`, `adaDecode_adaEncode`, `ada_endToEnd_huffman`, `ada_totalBits_le_huffman_add_sep_sub_adj`, `ada_beats_pureHuffman_iff` |
| Abstract, Sections 4.2.2 & 7: Avoiding Huffman tree traversal | `adaDecodeTraversals`, `adaDecodeTraversals_adaEncodeWith`, `adaDecodeTraversals_adaEncode_lt` |
| Sections 4.2.1–4.2.2, Figures 3–5: Worked example ADA files at `T = 7` | `exampleMsg_adaEncode_T7` |
| Sections 6.1–6.2, Tables 5–6: Bits/char, `> 200` chars, GSM 7-bit dominance | `bitsPerChar`, `maxCharsAdjusted`, `charEnhancementPct`, `ada_strictly_beats_gsm7_of_alphabet_le_64`, `ada_exceeds_200_chars_of_alphabet_le_16`, `maxCharsAdjusted_gt_200_iff`, `maxCharsAdjusted_gt_160_iff`, `charEnhancementPct_pos_iff`, `table5_table6_verified`, `table5_T7_strictly_better_than_T15` |

## Formalization Notes

1. **Equation (4) bit-width accounting (Section 4.2.1, Equation (4), `arXiv:2312.12495`)**: Section 4.2.1 defines each entry in `adjacent` as a 2-bit header `'1{0/1}'` (commencing bit `'1'` plus sign bit `'0'`/`'1'`) followed by the `x`-bit binary distance code where `T = 2^x - 1` (Equation (2)), giving `x + 2` bits per adjacent entry. Equation (4) (`δ₂ = ∑ A_i × x`) writes only the `x` magnitude bits, omitting the 2-bit header on each of the `k = ∑ A_i` absorbed symbols. Across all ten empirical rows of Table 5 (Section 6.1), the reported `adjacent.txt` bit lengths match the repaired formula `k * (x + 2) + S_N = (L - 1) + k * (x + 1)` exactly (`table5_table6_verified`, yielding integer absorbed counts `k = 23, 67, 29, 28, 50` at `T = 7` and `k = 27, 65, 18, 15, 24` at `T = 15`). We prove the exact `2k`-bit gap (`length_adjacent_eq_delta2Literal_add_two_mul`, `literal_eq4_undercounts_of_adj_pos`), commit an unconditional compiling counterexample on a genuine Huffman-encoded ASCII message (`literal_eq4_counterexample`, where `54 < 62` for `k = 4`), and prove the repaired Equations (4)–(5) (`length_adjacent_eq_delta2Exact_add_separators`, `totalPayloadBits_add_header_eq_totalMemoryExact`).
2. **Worked example `"Hi! good morning."` and Section 5.1 Condition 2 (Section 4.2.1, Figures 3–5; Section 5.1)**: In `M = "Hi! good morning."`, several consecutive character pairs satisfy Equation (1) for `T = 7` (for instance, `'!'`→`' '` has distance `1`, `'o'`→`'o'` has distance `0`, and `'m'`→`'o'` has distance `2`). However, every symbol in Table 3 has Huffman codeword length `3` or `4`, which is strictly smaller than `adjCodeLen 3 = 5`, so Section 5.1 Condition 2 absorbs `0` symbols and places every character in `encoded` while filling `adjacent` with separator `'0'` bits, reproducing Figures 3–5 (`exampleMsg_adaEncode_T7`).
3. **Run anchoring and sign convention (Sections 4.2.1–4.2.2 and 5.2)**: Consistent with Section 4.2.2 (decoding consecutive symbols from the decoded base character `S_i`) and Table 5's exact bit counts, distances within a run are anchored to the run's base character `S_i` via `charDiff base adj = (adj.toNat : ℤ) - (base.toNat : ℤ)`, with sign bit `'0'` (`false`) for `d ≥ 0` and `'1'` (`true`) for `d < 0`, and separator bits `'0'` placed between consecutive runs without a trailing separator at EOF (Sections 4.2.2 and 5.2).
