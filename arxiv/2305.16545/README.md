# CARAMEL: A Succinct Read-Only Lookup Table via Compressed Static Functions

Lean 4 (`v4.36.0`) formalization of all mathematical definitions, theorems, corollary, and core algorithms from Benjamin Coleman, David Torres Ramos, Vihan Lakshman, Chen Luo, and Anshumali Shrivastava, *"CARAMEL: A Succinct Read-Only Lookup Table via Compressed Static Functions"* (`arXiv:2305.16545`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *CARAMEL: A Succinct Read-Only Lookup Table via Compressed Static Functions*
- **Author(s)**: Benjamin Coleman, David Torres Ramos, Vihan Lakshman, Chen Luo, Anshumali Shrivastava
- **Copyright**: Copyright © 2023 Benjamin Coleman, David Torres Ramos, Vihan Lakshman, Chen Luo, Anshumali Shrivastava (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.16545 (`arXiv:2305.16545`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live inside `namespace Papers.arxiv_2305_16545` and are exported through [`Papers/arxiv_2305_16545.lean`](Papers/arxiv_2305_16545/):

- [`Papers/arxiv_2305_16545/Defs.lean`](Papers/arxiv_2305_16545/Defs.lean): static functions (Definition 1), empirical first-order entropy `H₀(V)` linked to `Cslib.Probability.PMF.entropy` (Definition 2), Bloom-filter threshold parameters, and row-wise column permutations (Definition 3).
- [`Papers/arxiv_2305_16545/CodingEntropy.lean`](Papers/arxiv_2305_16545/CodingEntropy.lean): Huffman optimality via `Cslib.Algorithms.Lean.Huffman` (Theorem 3), Kraft–McMillan / Shannon lower and upper coding bounds, dominant-symbol length-1 lemma (`α > 1/2 ⇒ l₀ = 1`), 2D-vs-flat column entropy inequality (`main.tex:375`), and formalization-note counterexamples for the literal `1 / #(v)` entropy formula.
- [`Papers/arxiv_2305_16545/CSF.lean`](Papers/arxiv_2305_16545/CSF.lean): `ZMod 2` linear-system CSF data structure with lossless evaluation and probe bounds (Theorem 1), concrete `BloomFilter` and `BloomEnhancedCSF` (Algorithm 1), `CaramelArray` 2D column-store lookup and space bounds (Corollary 1), and a concrete 3×2 matrix witness.
- [`Papers/arxiv_2305_16545/BloomThreshold.lean`](Papers/arxiv_2305_16545/BloomThreshold.lean): finite-`N` Binomial expectation, exact analytic minimization of `bloomThresholdRatio` at `ε⋆`, repaired finite-`N` and asymptotic versions of Theorem 2, a concrete positive witness, and formalization-note counterexamples.
- [`Papers/arxiv_2305_16545/RowPermutation.lean`](Papers/arxiv_2305_16545/RowPermutation.lean): orbit invariants and global minimizer existence for Definition 3, plus an executable formalization of Algorithm 2 with proved validity, permanent locking, exact unlocked-occurrence tracking under duplicate-free rows, termination bound `≤ N * m / (B + 1)`, and an executable 2×2 witness.

## Formalized Results

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2305_16545` | Module |
| :--- | :--- | :--- |
| Definition 1 (`\label{def:csf_function}`, `main.tex:247-251`) | `IsStaticFunction`, `valueMultiset` | `Defs.lean` |
| Definition 2 (`main.tex:254-255`) | `empiricalEntropy`, `empiricalPMF`, `empiricalEntropy_eq_pmfEntropy`, `sum_logb_inv_freq_eq_mul_empiricalEntropy` | `Defs.lean` |
| Theorem 1 (`\label{thm:csf_size}`, `main.tex:296-300`) | `LinearSystemCSF`, `LinearSystemCSF.eval_eq_of_solves`, `LinearSystemCSF.walkSteps_le_maxDepth`, `exists_solVec_of_surjective_mulVecLin`, `csf_size`, `csf_size_huffman` | `CSF.lean` |
| Algorithm 1 (`\label{alg:construction}`, `main.tex:328-354, 370`) | `BloomFilter`, `BloomFilter.query_build_of_mem`, `BloomEnhancedCSF`, `BloomEnhancedCSF.eval_eq` | `CSF.lean` |
| 2D-vs-flat entropy advantage (`main.tex:375`) | `totalColumnEntropy_le_mul_flat`, `mul_totalColumnEntropy_le_mul_flat`, `two_col_strictly_better_witness` | `CodingEntropy.lean` |
| Corollary 1 (`main.tex:467-468`) | `CaramelArray`, `CaramelArray.lookup_eq`, `caramel_space_huffman`, `caramel_space_bigO_entropy`, `caramel_space_dyadic_exact`, `caramel_concrete_witness` | `CSF.lean` |
| Theorem 2 (`\label{thm:when_does_bloom_help}`, `main.tex:487-490, 731-772`) | `bloomThresholdRatio_min_at_optimal`, `optimalBloomFPR_le_one_iff`, `practical_threshold_approx_65_percent`, `when_does_bloom_help_codeCost`, `when_does_bloom_help_fullCost`, `when_does_bloom_help_fullCost_of_depth_le_succ`, `when_does_bloom_help_asymptotic`, `when_does_bloom_help_witness` | `BloomThreshold.lean` |
| Algorithm 2 (`\label{alg:permute_greedy}`, `main.tex:494-521`) | `PermuteState`, `applyMove_spec`, `applyMove_exactAvail`, `permuteGreedy`, `permuteGreedy_mem_rowPermuteSet`, `permuteGreedy_terminates`, `permuteGreedy_exactAvail`, `permuteGreedy_concrete_witness` | `RowPermutation.lean` |
| Definition 3 (`\label{def:permute_problem}`, `main.tex:529-531`) | `rowPermute`, `rowPermuteSet`, `totalColumnEntropy`, `IsRowPermuteMinimizer`, `rowPermute_rowMultiset`, `rowPermute_flatMultiset`, `exists_rowPermuteMinimizer`, `totalColumnEntropy_minimizer_le`, `rowPermute_strict_improvement_witness` | `Defs.lean`, `RowPermutation.lean` |
| Theorem 3 (`\label{thm:HuffmanOptimality}`, `main.tex:723-726`) | `huffman_optimality`, `huffman_optimality_fin`, `mul_empiricalEntropy_le_sum_length_of_isUniquelyDecodable`, `huffman_weightedPathLength_lt_entropy_add_one` | `CodingEntropy.lean` |

### Upstream Library Reuse

- **Prefix-free and uniquely decodable codes (`Mathlib`)**: `InformationTheory.IsPrefixFree`, `InformationTheory.IsUniquelyDecodable`, `InformationTheory.kraft_inequality`, and `InformationTheory.kraft_mcmillan_inequality` from `Mathlib.InformationTheory.Coding.*`.
- **Huffman coding and optimality (`Cslib` / `CslibFrontier`)**: `Cslib.Algorithms.Lean.Huffman.CodeTree`, `IsHuffmanBuild`, `huffman`, `huffman_optimal_isUniquelyDecodable`, and `exists_isPrefixFree_iff_kraft_le_one` from `CslibFrontier.Algorithms.Lean.Huffman.*`.
- **Shannon entropy (`Cslib` / `CslibFrontier`)**: `Cslib.Probability.PMF.entropy` from `CslibFrontier.Probability.Entropy`, proved equal to `empiricalEntropy` in `empiricalEntropy_eq_pmfEntropy`.

## Formalization Notes

During formalization of `arXiv:2305.16545` (`main.tex`), six concrete discrepancies between printed formulas in the preprint and the intended mathematics were identified, verified with compiling counterexample theorems under standard Lean axioms, and paired with sharpened formal statements:

1. **Empirical entropy formula in Definition 2 (`main.tex:255`) and Definition 3 (`main.tex:530`).**
   The displayed equations print $\sum_{v \in \mathrm{supp}(V)} \frac{1}{\#(v)} \log_2 \frac{N}{\#(v)}$ instead of the standard first-order empirical entropy $\sum_{v \in \mathrm{supp}(V)} \frac{\#(v)}{N} \log_2 \frac{N}{\#(v)}$ used in the paper's own analysis (`main.tex:301`, Table 1, and Corollary 1). On balanced two-symbol multisets of size $2k$ (`k ≥ 1`), the literal formula evaluates to $2 / k$ (`N * literalPaperH0 = 4`, independent of `k`), which cannot bound prefix-code lengths up to any constant factor (`Papers.arxiv_2305_16545.literalPaperH0_balanced_two_eq`, `Papers.arxiv_2305_16545.literalPaperH0_no_bigO_prefix_bound`). The formalization adopts standard `empiricalEntropy` (verified equal to `Cslib.Probability.PMF.entropy (empiricalPMF V hV)` in `empiricalEntropy_eq_pmfEntropy`).

2. **Missing probability-domain bound $\epsilon^{\star} \le 1$ in Theorem 2 (`main.tex:488, 733`).**
   For $\epsilon^{\star} = \frac{1.44}{\delta \ln 2} \frac{1 - \alpha}{\alpha}$, the displayed threshold ratio $\Phi(\alpha, \delta, \epsilon^{\star}) = \frac{1-\alpha}{\delta\alpha} 1.44 \log_2(1/\epsilon^{\star}) + \epsilon^{\star}$ simplifies identically to $\epsilon^{\star}(1 - \ln \epsilon^{\star}) \le 1$ for *all* $\alpha \in (0, 1)$ and $\delta > 0$ (`Papers.arxiv_2305_16545.bloomThresholdRatio_at_optimal_le_one_always`). When $\alpha < \frac{1.44}{1.44 + \delta \ln 2}$ (e.g., $\alpha = 0.6$, $\delta = 1$), the displayed inequality $\Phi \le 1$ still holds, yet $\epsilon^{\star} > 1$ is not a valid false-positive rate, the stated filter length $1.44 N (1 - \alpha) \log_2(1/\epsilon^{\star})$ is negative, and every valid $\epsilon \in (0, 1)$ satisfies $\Phi(\alpha, \delta, \epsilon) > 1$ (`Papers.arxiv_2305_16545.literal_thm2_vacuous_invalid_fpr_counterexample`). The genuine threshold condition is $\epsilon^{\star} \le 1 \iff \alpha \ge \frac{1.44}{1.44 + \delta \ln 2}$ (`optimalBloomFPR_le_one_iff`), which equals $\approx 65.6\%$ at $\delta = 1.089$, matching the paper's practical interpretation (`main.tex:523`, `practical_threshold_approx_65_percent`).

3. **Omitted $\delta$ factor in Section 4.1 (`main.tex:488`).**
   Theorem 2 in Section 4.1 (`main.tex:488`) omits the linear-system overhead factor $\delta$ that appears in both Appendix A (`main.tex:733, 769`) and Algorithm 1 (`main.tex:339`). Whenever $\delta \neq 1$, evaluating the Section 4.1 formula $\epsilon_{\text{sec4}} = \frac{1.44}{\ln 2}\frac{1-\alpha}{\alpha}$ is strictly suboptimal compared to $\epsilon^{\star} = \frac{1.44}{\delta \ln 2}\frac{1-\alpha}{\alpha}$ (`Papers.arxiv_2305_16545.sec4_missing_delta_suboptimal_counterexample`).

4. **Huffman tree depth bound and codebook header difference $D_{e'} - D_e$ in Appendix A (`main.tex:760, 762, 770`).**
   - Under arbitrary valid Huffman tie-breaking (`IsHuffmanBuild`), replacing $f_0$ with $f'_0 \le f_0$ can increase the maximum codeword length by $2$ rather than at most $1$ (`l'_max = 6 > 4 + 1`), and at finite $N$ the neglected header difference $D_{e'} - D_e$ can make $\mathbb{E}[C_B] > C_C$ even when $\epsilon^{\star} < 1$ and $\alpha > 0.675$ (`Papers.arxiv_2305_16545.arbitrary_huffman_tiebreak_depth_jump_counterexample`).
   - The side remark $l'_{\max} = l_{\max} + 1 \iff f'_0 \le \min_{i \ge 1} f_i$ (`main.tex:762`) also fails on the frequency vector $(10, 2, 2, 2, 2)$ with $f'_0 = 1$, where $l_{\max} = l'_{\max} = 3$ (`Papers.arxiv_2305_16545.maxdepth_iff_min_freq_counterexample`).
   - Repaired Theorem 2 is proved in four complementary forms: exact finite-$N$ CSF+Bloom code cost (`when_does_bloom_help_codeCost`), exact finite-$N$ total cost with explicit header margin (`when_does_bloom_help_fullCost`), finite-$N$ total cost under the depth-increase hypothesis $l'_{\max} \le l_{\max} + 1$ (`when_does_bloom_help_fullCost_of_depth_le_succ`), and the full asymptotic theorem under $|V| = o(N)$ (`when_does_bloom_help_asymptotic`), together with a concrete positive witness (`when_does_bloom_help_witness`).

5. **Set-difference typo in Algorithm 1 (`main.tex:350`).**
   Line 11 of Algorithm 1 prints $K_C = K \setminus K_B$ (retaining only dominant-value keys) instead of the filter-positive key set $K_C = \{k \in K \mid \mathrm{BF}(k) = \text{true}\}$ described in the surrounding prose (`main.tex:370`). Evaluating a CSF trained on $K \setminus K_B$ fails to recover non-dominant values (`Papers.arxiv_2305_16545.alg1_literal_complement_fails`). Using the filter-positive key set $K_C = \{k \in K \mid \mathrm{BF}(k) = \text{true}\}$ yields exact lossless recovery on all keys (`Papers.arxiv_2305_16545.BloomEnhancedCSF.eval_eq`).

6. **Per-key Huffman rounding overhead in Corollary 1 (`main.tex:467`).**
   Every prefix-free code uses at least $1$ bit per key on a non-degenerate column, so a highly skewed column with $N - 1$ zeros and a single $1$ has $N H_0(A_j) \le \log_2 N + 2$ while requiring at least $N$ encoded bits (`Papers.arxiv_2305_16545.skewed_column_exceeds_O_entropy`). The formalization proves the exact bound $\delta_s N \sum_j (H_0(A_j) + 1) + \sum_j D_j$ unconditionally (`caramel_space_huffman`), the $O(N \sum_j H_0(A_j))$ bound under a uniform positive column-entropy floor (`caramel_space_bigO_entropy`), and exact $\delta_s N \sum_j H_0(A_j)$ code cost for dyadic column distributions (`caramel_space_dyadic_exact`).

## Building

From the repository root:

```bash
lake build
```
