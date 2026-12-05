# $(\min,+)$ Matrix and Vector Products for Inputs Decomposable into Few Monotone Subsequences (`arXiv:2309.01136`)

Lean 4 (`v4.36.0`) formalization of Andrzej Lingas and Mia Persson,
*"$(\min,+)$ Matrix and Vector Products for Inputs Decomposable into Few Monotone Subsequences"*
(`arXiv:2309.01136`, *Theoretical Computer Science*, 2025, DOI `10.1016/j.tcs.2025.115158`),
proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *$(\min,+)$ Matrix and Vector Products for Inputs Decomposable into Few Monotone Subsequences*
- **Author(s)**: Andrzej Lingas, Mia Persson
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2309.01136 (`arXiv:2309.01136`); DOI: https://doi.org/10.1016/j.tcs.2025.115158
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Computational Model

Every algorithm and hardness reduction is formalized as a concrete executable `Cslib.FreeM` program
charging both external subroutine calls and every local elementary RAM operation (matrix/vector
construction, comparisons, sorting via `List.mergeSortM`, binary search via
`Cslib.Query.lowerBoundBy`, scans, and minimum updates).

- **Unconditional end-to-end complexity bounds under standard Lean axioms:**
  - **Fact 2** (`arithConvViaFFT`, `boolConvViaFFT`, built directly on `Cslib.Query.fftMul` over
    `ℂ`): $O(n \log n)$ arithmetic queries for both integer arithmetic convolution and Boolean
    vector convolution.
  - **Fact 3** (`minWitnessConvFFT`, `maxWitnessConvFFT`): $\tilde{O}(n^{3/2})$ total operations.
  - **Fact 4** (`greedyMonotoneDecompQ`, built on patience sorting via `Cslib.Query.lowerBoundBy`
    and `PaperLib.Order.Monotone.SubsequenceDecomposition` + `CslibFrontier`'s Erdős–Szekeres
    theorem):
    at most $\mathrm{mon}(f)(\lfloor \log_2 n \rfloor + 1)$ monotone subsequences in
    $O(n^{3/2} \log n)$ total comparisons.
  - **Theorem 4** (`theorem4_fft_nondecr_nonincr`, `theorem4_fft_nonincr_nondecr`):
    unconditional $\tilde{O}(m_a m_b n^{3/2})$ total operations.
  - **Theorem 5** (`theorem5_fft_b_bounded`, `theorem5_fft_a_bounded`):
    unconditional $\tilde{O}(h n^{3/2})$ total operations.
- **Exact black-box subroutine reductions under standard Lean axioms:**
  - **Fact 1** (`minWitnessMatViaRectBMM`, `maxWitnessMatViaRectBMM`): Czumaj–Kowaluk–Lingas
    reduction of extreme-witness Boolean matrix multiplication to rectangular BMM in
    $O(n^{2+\lambda})$ time whenever rectangular $(n \times n^\lambda) \times (n^\lambda \times n)$
    BMM runs in $O(n^{1+2\lambda})$ time ($\lambda \ge 1/2$, e.g. $\lambda = 0.569$).
  - **Fact 5** (`chanBoundedMinPlusMat`, `chanBoundedMinPlusMatLeft`): Chan's sorted-row-group
    reduction of $(\min,+)$ matrix multiplication with at most $c$ distinct entries in one matrix to
    square BMM in $O(c n^{(3+\omega)/2})$ time ($O(c n^{2.688})$ for $\omega = 2.376$).
  - **Theorem 1** (`eval_algo1_nondecr`, `eval_algo1_nonincr`, `cost_algo1_le_rpow`):
    $O(m_a m_b n^{2+\lambda})$ time ($O(m_a m_b n^{2.569})$ for $\lambda = 0.569$).
  - **Theorem 2** (`eval_algo2_cond1`, `eval_algo2_cond2`, `cost_algo2_le_rpow`):
    $O(m c n^{2+\lambda})$ time ($O(m c n^{2.569})$ for $\lambda = 0.569$).
  - **Corollary 1** (`eval_algoCor1ColBounded`, `eval_algoCor1RowBounded`,
    `cost_algoCor1ColBounded_le_rpow`, `cost_algoCor1RowBounded_le_rpow`): combines Theorem 2 with
    proved Fact 4 for $O(m_1 c_b n^{2+\lambda} \log n)$ and $O(m_2 c_a n^{2+\lambda} \log n)$ time.
  - **Remark 3** (`eval_algoRemark3`, `cost_algoRemark3_le_rpow`): $O(c_a c_b n^\omega)$ time.
  - **Theorem 3** (`eval_and_cost_minPlusViaOppositeMonotoneMat`,
    `eval_and_cost_minPlusViaOppositeMonotoneMatSymm`) & **Fact 6**
    (`eval_and_cost_minPlusConvViaMonotone`, `eval_and_cost_minPlusConvViaAntitone`): exact $O(n^2)$
    and $O(n)$ hardness reductions for both monotonicity orientations.

## Module Structure

- `PaperLib.Order.Monotone.SubsequenceDecomposition` (`PaperLib/Order/Monotone/SubsequenceDecomposition.lean`):
  reusable textbook theory of monotone subsequence covers, $\mathrm{mon}(f)$, pigeonhole and
  Erdős–Szekeres subset bounds, and the Fomin–Kratsch–Novelli greedy logarithmic and
  $O(n^{3/2} \log n)$ potential bounds.
- `Papers.arxiv_2309_01136.Defs`: semiring, $(\min,+)$, and Boolean matrix products and
  convolutions, tropical bridges to `MinTropical (WithTop ℤ)`, extreme witnesses, decompositions,
  and Remarks 1, 2, 4, and 5.
- `Papers.arxiv_2309_01136.FFTConvolution`: Facts 2 and 3 (FFT Boolean convolution and
  $\sqrt{n}$-blocked extreme-witness Boolean convolution).
- `Papers.arxiv_2309_01136.WitnessMatMul`: Fact 1 (Czumaj–Kowaluk–Lingas rectangular-BMM
  block reduction).
- `Papers.arxiv_2309_01136.PatienceDecomp`: Fact 4.
- `Papers.arxiv_2309_01136.MatrixProduct`: Section 3 (Algorithms 1–2, Theorems 1–3,
  Corollary 1, Remark 3, Example 1, and joint non-vacuity witness).
- `Papers.arxiv_2309_01136.Convolution`: Section 4 (Algorithms 3–4, Theorems 4–5, Fact 6,
  Example 2, and joint non-vacuity witness).
- `Papers.arxiv_2309_01136.BoundedMatrixProduct`: Fact 5 (Chan's $O(c n^{(3+\omega)/2})$ /
  $O(c n^{2.688})$ bounded-distinct-values $(\min,+)$ matrix multiplication).
- `Papers.arxiv_2309_01136` (`Papers/arxiv_2309_01136.lean`): top-level umbrella module.

## Formalization Notes

- **Example 2 (`main.tex:1000` vs. `main.tex:1010`, `arXiv:2309.01136`):** Line `main.tex:1000`
  displays $b = (13, 7, 11, 5, 10, 12)$, whereas `main.tex:1010` decomposes $b$ into the two
  non-increasing subsequences $b^1 = (13, \_, 11, \_, 10, \_)$ and $b^2 = (\_, 7, \_, 5, \_, 2)$.
  As verified in `Papers.arxiv_2309_01136.example2_literal_b5_not_antitone`, the index subset
  $\{1, 3, 5\}$ is not non-increasing on $(13, 7, 11, 5, 10, 12)$, while $b_5$ does not enter the
  computation of $c_4 = 11$ (which equals $11$ for both vectors). Accordingly,
  `Papers.arxiv_2309_01136.example2VecB` uses $b_5 = 2$ matching `main.tex:1010`, and
  `Papers.arxiv_2309_01136.example2_verified` verifies the example in full.
