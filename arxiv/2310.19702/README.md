# Rank and Select on Degenerate Strings (`arXiv:2310.19702`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Philip Bille, Inge Li Gørtz, and Tord Stordalen, *"Rank and Select on Degenerate Strings"* (`arXiv:2310.19702`), built over `Mathlib`, `Cslib.Foundations.Data.BitString`, and `CslibFrontier.Computability.WordRAM`.

## Source & Attribution

- **Title**: *Rank and Select on Degenerate Strings*
- **Author(s)**: Philip Bille, Inge Li Gørtz, Tord Stordalen
- **Copyright**: Copyright © 2023 Philip Bille, Inge Li Gørtz, Tord Stordalen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.19702 (`arXiv:2310.19702v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2310_19702.Defs` | `bitRank`/`bitSelect`, `strRank`/`strSelect`, `DegenerateString`, `subsetRank`/`subsetSelect`, uniqueness/recovery theorems, sparse bitvector identity (`main.tex:97`), and static `w`-bit `Cslib.WordRAM` interfaces (`WordRAMRankSelect`, `WordRAMBitRank1Select0`, `WordRAMBitRankSelect`, `WordRAMSubsetRankSelect`). |
| `Papers.arxiv_2310_19702.ReductionMath` | Pure mathematical correctness of Reductions (i)–(iii) (Section 3), the Dense-Sparse Decomposition (Section 5.2), and the Figure 1 worked example (`main.tex:123–140`). |
| `Papers.arxiv_2310_19702.BitPackedRead` | Read-only bit-packed array and arbitrary-position bit-slice primitives built on `Cslib.BitString.packWords` with `O(1)`-instruction `Cslib.WordRAM` read subprograms (`readPackedCode`, `readBitsAtCode`). |
| `Papers.arxiv_2310_19702.SuccinctBitvectorRank` | Succinct block/superblock parameters (`bvL..bvKPtr2`) and Jacobson two-level + Four-Russians `rank` specification (`bvRank1_formula`). |
| `Papers.arxiv_2310_19702.SuccinctBitvectorSelect` | Clark two-level + Four-Russians `select` specification (`SelTables`, `buildSelTables`) with exact lookup correctness and disjoint-interval capacity bounds. |
| `Papers.arxiv_2310_19702.SuccinctBitvectorLayout` | Contiguous `w`-bit Word-RAM packed memory layout (`bvTotalWords`, `bvTotalBits`, `bvAuxBits`, `bvMem`, `BVWordFits`) and packed-array readback lemmas (`bvMem_raw..bvMem_pol_readPacked`). |
| `Papers.arxiv_2310_19702.SuccinctBitvectorAsymptotics` | Asymptotic proof that `bvTotalBits ℓ (w ℓ) - ℓ = o(ℓ)` for any word-size schedule `w(ℓ) = o(ℓ)` (in particular `w(ℓ) = O(log ℓ)`). |
| `Papers.arxiv_2310_19702.SuccinctBitvectorProg` | Uniform `O(1)`-instruction `Cslib.WordRAM` query programs (`bvRank1Code`, `bvRank0Code`, `bvSelectCode`) and calling combinators (`loadHdr`, `callPackedHdr`, `callPackedOne`, `callReadBits`). |
| `Papers.arxiv_2310_19702.SuccinctBitvectorWordRAM` | Frame-independent `O(1)`-step execution certificates (`bvRank1Code_execWithin`, `bvRank0Code_execWithin`, `bvSelectCode_execWithin`) and complete `jacobsonClarkBitvector : WordRAMBitRankSelect B w base`. |
| `Papers.arxiv_2310_19702.LowerBound` | Theorem 2 unconditional exact & asymptotic lower bounds across fixed-width, variable-length, non-empty, and uniform Word-RAM models; Section 4 uniform-block analysis and asymptotic refinement; explicit matrix-encoding non-vacuity witnesses. |
| `Papers.arxiv_2310_19702.UpperBound` | Theorem 1(i)–(iii) on `Cslib.WordRAM` (`theorem_1_i`, `theorem_1_ii`, `theorem_1_iii`), `o(N)`-bit overhead theorem, and concrete unconditional non-vacuity witnesses (`theorem_1_i_nonvacuous`, `theorem_1_ii_iii_nonvacuous`, `wordRAM_lower_bound_families_nonvacuous`). |

## Formalized Results

| Paper Item (`main.tex`) | Lean Declaration (`namespace Papers.arxiv_2310_19702`) |
| :--- | :--- |
| Section 2 sparse-bitvector identity (`main.tex:97`) | `bitRank_false_bitSelect_true` |
| Theorem 1(i) (`thm:general_upper_bound`, `main.tex:78–81`, Section 3.1 `main.tex:112–115`) | `red1_subsetRank_eq`, `red1_subsetSelect_eq`, `theorem_1_i`, `theorem_1_i_bounds`, `theorem_1_overhead_isLittleO` |
| Theorem 1(ii) (`thm:general_upper_bound`, `main.tex:82`, Section 3.1 `main.tex:116`) | `red2_emptyCount`, `red2_size`, `red2_subsetRank_eq`, `red2_subsetSelect_eq`, `theorem_1_ii`, `theorem_1_ii_bounds` |
| Theorem 1(iii) (`thm:general_upper_bound`, `main.tex:83`, Section 3.2 `main.tex:119–122`) | `red3_emptyCount`, `red3_size`, `red3_subsetRank_eq`, `red3_subsetSelect_eq`, `theorem_1_iii`, `theorem_1_iii_bounds` |
| Section 3 succinct bitvector `𝒱` (`main.tex:109`, Jacobson 1989 / Clark 1996) | `jacobsonClarkBitvector`, `jacobsonClarkBitvector_spaceBits_le`, `bvTotalBits_logWord_isLittleO` |
| Figure 1 worked example (`main.tex:123–140`) | `fig1String`, `fig1_example_verified`, `theorem_1_i_nonvacuous` |
| Theorem 2 (`thm:space_lower_bound`, `main.tex:100–102`) | `theorem_2_rank_exact`, `theorem_2_select_exact`, `theorem_2_noEmpty_rank_exact`, `theorem_2_noEmpty_select_exact`, `theorem_2_wordRAM_rank`, `theorem_2_wordRAM_select`, `theorem_2_varLen_rank`, `theorem_2_varLen_select`, `theorem_2_asymptotic` |
| Section 4 uniform-block bound (`main.tex:142–155`) | `card_uniformBlockClass`, `choose_ge_sub_div_pow`, `section4_uniform_block_bound`, `section4_uniform_block_asymptotic` |
| Section 5.2 Dense-Sparse Decomposition (`main.tex:168–169`) | `dsdDenseString`, `dsdSparseBitvec`, `dsd_subsetRank_eq` |

## Formalization Notes

- **Section 4 uniform-block asymptotic step (`main.tex:143, 152`, `arXiv:2310.19702`)**: In Section 4, the uniform-block counting argument chooses `k = ⌊log₂ N⌋` sets of equal size and obtains the bound `N log₂((σ - log₂ N) / log₂ N)` (`main.tex:151`), then writes `N log₂((σ - log₂ N) / log₂ N) = N log₂ σ - o(N log₂ σ)` under the stated condition `σ = ω(log N)` (`main.tex:143, 152`). That intermediate asymptotic simplification actually requires the stronger growth condition `log log N = o(log σ)` (i.e., `σ = (log N)^ω(1)`), rather than `σ = ω(log N)` alone: for `N = 2^m` and `σ = m^2` (`m ≥ 4`), we have `σ / log₂ N = m → ∞`, while `N log₂((σ - log₂ N) / log₂ N) = N log₂(m - 1) ≤ (1/2) N log₂ σ`, leaving a `Θ(N log₂ σ)` gap. This is verified in `Papers.arxiv_2310_19702.section4_omega_log_counterexample`, and the sharp sufficient condition `log₂(k(N)) = o(log₂(σ(N)))` is proved in `Papers.arxiv_2310_19702.section4_uniform_block_asymptotic`. Importantly, **Theorem 2 itself (`thm:space_lower_bound`, `main.tex:100–102`) holds unconditionally**—even without any growth assumption on `σ` relative to `N`—via the `σ^N` singleton degenerate strings (`n = N`, `|Xᵢ| = 1`, `n₀ = 0`), giving the exact bounds `B ≥ N log₂ σ` (fixed-width and Word-RAM) and `B ≥ N log₂ σ - 1` (variable-length) in `Papers.arxiv_2310_19702.theorem_2_rank_exact`, `Papers.arxiv_2310_19702.theorem_2_select_exact`, `Papers.arxiv_2310_19702.theorem_2_varLen_rank`, `Papers.arxiv_2310_19702.theorem_2_varLen_select`, and `Papers.arxiv_2310_19702.theorem_2_asymptotic`.
- **Empirical sections**: Sections 5.1, 6, and the Appendices of `arXiv:2310.19702` report C++/AVX-512 implementation details and experimental benchmarks rather than mathematical theorems; all mathematical definitions, reductions, bounds, and identities from Sections 1–5.2 are formalized.
