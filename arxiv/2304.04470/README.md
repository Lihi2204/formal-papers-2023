# Kernel Code for DNA Digital Data Storage (`arXiv:2304.04470v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Kernel Code for DNA Digital Data Storage** by NallappaBhavithran G and Selvakumar R (`arXiv:2304.04470v1`, *International Journal of Bio-Inspired Computation*, 2023), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies in `bhavithran_DNA_Paper.tex` (`arXiv:2304.04470v1`) were identified during formalization:

### 1. Even-Length Middle Check in Equation (3) vs. 50% GC-Content Claim and Worked Examples

- **Source location**: `bhavithran_DNA_Paper.tex`, Section 5, Eq. (3) (line 218), Example 5.2 (line 223), Example 5.3 (line 243), line 245, and Figure 1 (`DNACode.jpg`, lines 266–274).
- **Note**: For even codeword length `n` and 1-indexed position `i = n / 2`, Eq. (3) (line 218) defines
  $$h_{n/2}(g_1, g_2, \dots, g_{n+1}) = g_1 + g_{n/2 + 1} + g_{n + 1} \pmod 2.$$
  Because every codeword `g` in the selected inner kernel subset `S` begins with `g_1 = 1` (Algorithm 1, line 178), the leading `g_1` term flips the bit `h_{n/2}(g)` relative to `g_{n/2 + 1} + g_{n + 1}`. Consequently:
  1. Under literal Eq. (3), every codeword of even length `n ≥ 2` has GC-weight `(n / 2) - 1` (when `g_{n+1} = 0`) or `(n / 2) + 1` (when `g_{n+1} = 1`), rather than `n / 2` (50% GC-content) as stated on line 245.
  2. In Example 5.2 (line 223, `n = 6`, `g = 1011010`), literal Eq. (3) produces `E_a = 101101001010` (`example5_2`), whereas the printed string `101101001110` (`example5_2_source_discrepancy`) evaluates `g_4 + g_7 = 1 + 0 = 1` without `g_1`. Similarly, in Example 5.3 (line 243, `n = 8`, `a = 1100101`), literal Eq. (3) yields `GGGCCTAT` (`example5_3_dnaEncode`), whereas the printed `GGGCATAT` (`example5_3`) and all 32 codewords of Figure 1 (`DNACode.jpg`, `l = 5, n = 6`) evaluate `g_{n/2 + 1} + g_{n + 1}` without `g_1`.
- **Counterexample (`Papers/arxiv_2304_04470/GCContent.lean`)**: `even_gcContent_half_counterexample` proves that for `l = 5`, `n = 6`, and information word `a = 00000`, literal Eq. (3) (`dnaEncode`) produces `GCCCAA` with `w_{GC}(GCCCAA) = 4` and `GC-content = 2 / 3 ≠ 1 / 2`, refuting both the 50% bound (`even_gcContent_half_not_satisfied`) and the `[40%, 60%]` bound (`even_gcContent_range_counterexample`).
- **Repair (`Papers/arxiv_2304_04470/GCContent.lean` and `DistanceAndFigure1.lean`)**: Defining `repairedRedundancyBit` with `g_{n/2 + 1} + g_{n + 1}` at `i = n / 2` for even `n` restores exact GC-weight `n / 2` (`GC-content = 1 / 2`, i.e., 50%) for every even length `n ≥ 2` (`repaired_gcWeight_even`, `repaired_gcContent_even_range`), matches the printed Example 5.2 (`repaired_example5_2`), Example 5.3 (`repaired_example5_3`), and all 32 codewords in Figure 1 (`figure1_all_rows`), coincides with `redundancyBit` for odd `n` (`repairedGeneratedDNACode_eq_of_odd`, `repaired_gcContent_odd_range`), preserves Hamming distance `d = 2` (`repairedGeneratedDNACode_satisfiesHammingConstraint`), reverse distance (`repairedGeneratedDNACode_satisfiesReverseConstraint`), reverse-complement distance `2 * ⌊(n - 3) / 2⌋` (`repairedGeneratedDNACode_satisfiesRevCompConstraint`), and low cross-correlation (`repaired_dnaCorrelation_eq_zero_of_gt_half`).

### 2. Odd-Length `[40%, 60%]` GC-Content Range Requires `n ≥ 5`

- **Source location**: `bhavithran_DNA_Paper.tex`, Section 5 (line 245) and Section 5.1, Table 1 (`tab:comparision_others`, lines 277–296).
- **Note**: The paper states that for odd codeword length `n`, the generated DNA code maintains a GC-content between `40%` and `60%` (`[2 / 5, 3 / 5]`). In fact, for odd `n ≥ 1`, `gcWeight_odd_of_mem_generatedDNACode` proves that `w_{GC}(y) ∈ {(n - 1) / 2, (n + 1) / 2}`. This implies `2 / 5 ≤ w_{GC}(y) / n ≤ 3 / 5` for all odd `n ≥ 5`, but fails at `n = 1` (where `w_{GC}(y) ∈ {0, 1}` yields GC-content `1 > 3 / 5`, proved in `odd_gcContent_range_counterexample_one`) and `n = 3` (where `l = 2`, `a = 00` gives `GCA` with GC-content `2 / 3 > 3 / 5` and `a = 01` gives `TCT` with GC-content `1 / 3 < 2 / 5`, proved in `odd_gcContent_range_counterexample_three`).
- **Formalization (`Papers/arxiv_2304_04470/GCContent.lean` and `DistanceAndFigure1.lean`)**: `gcContent_odd_bounds`, `gcContent_odd_range`, `repaired_gcContent_odd_range`, and `table1_kernel_code_summary` explicitly include the sharp hypothesis `5 ≤ n`.

## Source & Attribution

- **Title**: *Kernel Code for DNA Digital Data Storage*
- **Author(s)**: NallappaBhavithran G, Selvakumar R
- **Copyright**: Copyright © 2023 NallappaBhavithran G, Selvakumar R (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.04470 (`arXiv:2304.04470v1`); International Journal of Bio-Inspired computation, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

Every definition, construction, worked example, and mathematical claim in `bhavithran_DNA_Paper.tex` and Figure 1 (`DNACode.jpg`) is formalized inside `namespace Papers.arxiv_2304_04470` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **DNA Alphabet, Operations & Code Constraints (`Papers/arxiv_2304_04470/Defs.lean`)**:
   - Elementary nucleotide alphabet `Nucleotide` (`{A, T, G, C}`), Watson–Crick complementation `Nucleotide.complement`, and the Section 2.1 Levenshtein edit distance calculation `d_l(GATCTG, GTCAG) = 2` (`editDist_example_GATCTG_GTCAG`).
   - Reversal (`dnaReverse`), reverse complementation (`dnaRevComp`), GC-weight (`gcWeight`), GC-content (`gcContent`, `gcContentPercent`, and `AAGCT` example), concatenation substring non-hybridization (`SatisfiesNoRevCompConcatSubstring`), cross-correlation `x ∘ y` (`dnaCorrelation` and `CATCGT ∘ TCGTAC = 001001`), and the four distance/GC constraints (`SatisfiesHammingConstraint`, `SatisfiesReverseConstraint`, `SatisfiesRevCompConstraint`, `SatisfiesGCWeightConstraint`, `SatisfiesGCContentRange`).
2. **Kernel Codes & Concatenated Kernel Codes (`Papers/arxiv_2304_04470/KernelCode.lean`)**:
   - Definition 1 (`productHom`, `kernelCode`, `addProductHom`, `addKernelCode`, normality, and bridge `addKernelCodeAsAdditive` to `TauCeti.AdditiveCode`) and the 8-element Example 4.1 over `ZMod 2 × ZMod 4 × ZMod 2` (`example1KernelFinset`).
   - Double-layer concatenated kernel codes (`concatOuterHom`, `concatenatedKernelCode`, isomorphism `concatenatedKernelCodeEquiv`, and cardinality preservation `natCard_concatenatedKernelCode`) and the 9-element Example 4.2 over `(ZMod 3)^3 → (ZMod 3)^5` (`example2ConcatFinset`).
3. **Encoding & Decoding Algorithms (`Papers/arxiv_2304_04470/Construction.lean`)**:
   - Algorithm 1 (`binarySumHom`, `kernelCodeSubset`, cardinality `2 ^ (n - 1)`, and `n = 3` worked example).
   - Algorithm 2 (`kernelMap`, membership in `kernelCodeSubset`, injectivity, and Example 5.1).
   - Equation (3) outer check map (`redundancyBit`, `outerConcatMap`, `encodedBinaryWord`, and Example 5.2).
   - Algorithm 3 (`bitsToNucleotide`, `binaryToDNA`, `dnaEncode`, `generatedDNACode`, and Example 5.3) and Algorithm 4 (`nucleotideToBit`, `dnaDecode`, left-invertibility `dnaDecode_dnaEncode` for all `l + 1 ≤ n`, code cardinality `generatedDNACode_card : (generatedDNACode hl).card = 2 ^ l`, and the `n = 8, l = 7` decoding example).
4. **GC-Content Preservation, Eq. (3) Repair & Hamming Distance (`Papers/arxiv_2304_04470/GCContent.lean`)**:
   - Exact GC-weight formula under literal Eq. (3) (`gcWeight_binaryToDNA_outerConcatMap`), odd-length `[40%, 60%]` GC-content preservation for all odd `n ≥ 5` (`gcContent_odd_range`, `repaired_gcContent_odd_range`) with counterexamples at `n = 1` and `n = 3` (`odd_gcContent_range_counterexample_one`, `odd_gcContent_range_counterexample_three`), the `n = 6, l = 5` counterexamples under literal Eq. (3) (`even_gcContent_half_counterexample`, `even_gcContent_half_not_satisfied`, `even_gcContent_range_counterexample`), the repaired even check `repairedRedundancyBit` restoring exact 50% GC-content for all even `n ≥ 2` (`repaired_gcContent_even_range`) and matching Examples 5.2–5.3 (`repaired_example5_2`, `repaired_example5_3`), and minimum Hamming distance `d = 2` (`generatedDNACode_satisfiesHammingConstraint`, `two_le_generatedDNACode_hammingMinDist`, `repairedGeneratedDNACode_satisfiesHammingConstraint`, `two_le_repairedGeneratedDNACode_hammingMinDist`).
5. **Reverse / Reverse-Complement Distance, Correlation, Figure 1 & Table 1 (`Papers/arxiv_2304_04470/DistanceAndFigure1.lean`)**:
   - Reverse and reverse-complement Hamming distance lower bounds `H(y^R, y') ≥ 2 * ⌊(n - 3) / 2⌋` and `H(y^{RC}, y') ≥ 2 * ⌊(n - 3) / 2⌋` for all `n ≥ 3` (`generatedDNACode_satisfiesReverseConstraint`, `repairedGeneratedDNACode_satisfiesReverseConstraint`, `generatedDNACode_satisfiesRevCompConstraint`, `repairedGeneratedDNACode_satisfiesRevCompConstraint`), with sharpness attained at `n = 5` (`revComp_hammingDist_sharp_five`, `repaired_revComp_hammingDist_sharp_five`).
   - Vanishing of interior cross-correlation `(y ∘ y')[i] = 0` for `n / 2 < i` and `i + 1 < n` (`dnaCorrelation_eq_zero_of_gt_half`, `repaired_dnaCorrelation_eq_zero_of_gt_half`).
   - Full 32-row verification of Figure 1 (`DNACode.jpg`, `l = 5, n = 6`) against `repairedDNAEncode` (`figure1_all_rows`, `figure1_repaired_properties`) and the Section 5.1 Table 1 summary for `repairedGeneratedDNACode` / `repairedDNAEncode` (`table1_kernel_code_summary`).

## Module Map

- `Papers/arxiv_2304_04470/Defs.lean`: nucleotide alphabet, DNA word operations, Levenshtein example, correlation, and code constraints.
- `Papers/arxiv_2304_04470/KernelCode.lean`: product kernel codes, concatenated kernel codes, and Examples 4.1–4.2.
- `Papers/arxiv_2304_04470/Construction.lean`: Algorithms 1–4, Eq. (3), Examples 5.1–5.3, decoding correctness, and code cardinality.
- `Papers/arxiv_2304_04470/GCContent.lean`: GC-weight formulas, odd/even GC-content bounds and counterexamples, Eq. (3) repair, and minimum Hamming distance.
- `Papers/arxiv_2304_04470/DistanceAndFigure1.lean`: reverse and reverse-complement distance bounds, correlation bound, Figure 1 table verification, and Table 1 summary.
