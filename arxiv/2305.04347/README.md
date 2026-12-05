# Interpreting Training Aspects of Deep-Learned Error-Correcting Codes (`arXiv:2305.04347v1`)

Lean 4 formalization of the mathematical results in N. Devroye, A. Mulgund, R. Shekhar, Gy. Turán, M. Žefran, and Y. Zhou, *Interpreting Training Aspects of Deep-Learned Error-Correcting Codes* (`arXiv:2305.04347v1`, 2023).

## Formalization Notes

Source paper: N. Devroye, A. Mulgund, R. Shekhar, Gy. Turán, M. Žefran, and Y. Zhou, *Interpreting Training Aspects of Deep-Learned Error-Correcting Codes*, `arXiv:2305.04347v1` (`ISIT2023-arxiv.tex`).

Two minor typographical / pseudocode discrepancies in the compiled appendices of `arXiv:2305.04347v1` affect literal formalization and are recorded below alongside their formal counterexamples and repairs.

---

### 1. Fourth-Column Sum in the Appendix F Counterexample Matrix

- **Source location**: Appendix F (`ISIT2023-arxiv.tex`, lines 1503–1508, supporting Proposition 4).
- **Note**: The $4 \times 4$ channel symbol transition matrix $P = (p_{i,j})$, where $p_{i,j}$ denotes $\mathbb{P}(Y = i \mid X = j)$ (line 1460), has fourth column $(0.056,\, 0.343,\, 0.25,\, 0.35)^{\mathsf{T}}$, whose entries sum to
  $$0.056 + 0.343 + 0.25 + 0.35 = \frac{999}{1000} = 0.999 \neq 1.$$
  Consequently, no Markov transition kernel on four symbols realizes all sixteen printed entries simultaneously.
- **Formal disproof**: In `Papers/arxiv_2305_04347/CounterexampleBERvsBCE.lean`, `Papers.arxiv_2305_04347.sum_col_three_printedCounterexampleMatrix` proves $\sum_{i : \mathrm{Fin}\,4} P_{\mathrm{printed}}(i, 3) = 999 / 1000$, and `Papers.arxiv_2305_04347.not_exists_markovKernel_printedCounterexampleMatrix` proves that no `κ : ProbabilityTheory.Kernel (Fin 4) (Fin 4)` with `[IsMarkovKernel κ]` satisfies `(κ j {i}).toReal = printedCounterexampleMatrix i j` for all $i, j : \mathrm{Fin}\,4$.
- **Formalization**: Setting $p_{2,4} = 0.344$ (`repairedCounterexampleMatrix`, `repairedCounterexampleKernel`) makes every column sum to $1$, reproduces all six rational bit-error-rate values printed in the table on lines 1514–1519 ($0.4$, $0.5$, $0.40275$, $0.4$, $0.403$, $0.40275$ — confirming that $0.343$ was a single-digit typographical slip for $0.344$), preserves the three-decimal conditional entropy bounds ($0.943 < \mathbb{C}([1, 4]) = \mathbb{C}([3, 4]) < 0.944$, $0.949 < \mathbb{C}([2, 4]) < 0.950$, $0.969 < \mathbb{C}([1, 2]) = \mathbb{C}([2, 3]) < 0.970$, $\mathbb{C}([1, 3]) = 1$), and establishes Proposition 4 in full (`exists_channel_bce_minimizers_disjoint_ber_minimizers`, `repairedCounterexample_joint_bce_min_not_ber_min`).

---

### 2. Missing Square Root in the Rescaling Step of Algorithm 3 (Appendix H)

- **Source location**: Appendix H, Algorithm 3 (`ISIT2023-arxiv.tex`, lines 1595–1606).
- **Note**: Step 1 computes the optimal centering constant $C$ via Eq. (3); Step 2 computes Eq. (2) on $h - C$ — which equals the centered average **squared** code power $P(h - C) = \mathbb{E}\bigl[\frac{R}{k}\sum_{s=1}^{1/R}\sum_{i=1}^k (f_i^{(s)}(\mathbf{u}) - C)^2\bigr]$ — and assigns it directly to $S$; Step 3 sets $h \leftarrow (h - C) / S$. Because dividing the lookup table by $S$ divides the resulting average squared power by $S^2$, the output of Algorithm 3 as printed has average squared power
  $$P\bigl((h - C) / S\bigr) = \frac{P(h - C)}{S^2} = \frac{S}{S^2} = \frac{1}{S},$$
  which equals $1$ if and only if $S = 1$.
- **Formal disproof**: In `Papers/arxiv_2305_04347/PowerConstraint.lean`, `Papers.arxiv_2305_04347.codeAvgPower_constrainPowerPrinted_eq_inv` and `Papers.arxiv_2305_04347.codeAvgPower_constrainPowerPrinted_eq_one_iff` prove the exact $1 / S$ power law for `constrainPowerPrinted`, and `Papers.arxiv_2305_04347.constrainPowerPrinted_counterexample` instantiates the paper's rate-$1/3$ ($m = 3$), window-$5$ ($w = 5$), block-length $k = 16$ and $k = 100$ non-recursive Turbo model (for every interleaver permutation $\pi$) on the non-degenerate generator $h^{(s)}(v) = \pm 2$, showing $C = 0$, $S = 4$, and post-Algorithm-3 average code power $1 / 4 \neq 1$.
- **Formalization**: Defining the rescaling constant as $S = \sqrt{P(h - C)}$ (`constrainPowerRepaired`) yields zero code mean, exact unit average code power whenever $P(h - C) > 0$ (`constrainPowerRepaired_spec`), and the unique minimum positive rescaling factor achieving unit average power across all translations (`constrainPowerRepaired_min_scale`).

## Source & Attribution

- **Title**: *Interpreting Training Aspects of Deep-Learned Error-Correcting Codes*
- **Author(s)**: N. Devroye, A. Mulgund, R. Shekhar, Gy. Turán, M. Žefran, and Y. Zhou
- **Copyright**: Copyright © 2023 N. Devroye, A. Mulgund, R. Shekhar, Gy. Turán, M. Žefran, Y. Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.04347 (`arXiv:2305.04347v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Covers all mathematical definitions, optimization formulations, theorems, propositions, exact Boolean Fourier calculations, tightness constructions, counterexample constructions, and analytic power-normalization derivations in `arXiv:2305.04347v1` (Sections III, IV-B, V-A, V-B1, and Appendices A, B, D, E, F, G, H, I).
- **Experimental material**: Empirical neural-network training curves, heuristic sample-count sweeps, SQP / 6-iteration BCJR loss-landscape plots, and stochastic mini-batch Adam experiments (Sections IV-A, IV-B empirical plots, V-B2, and Appendices B heuristic tuning, C, G empirical gradient updates, I–J plots) are experimental illustrations rather than mathematical theorems.
- **Source formalization notes**: Two minor discrepancies in the compiled source text of `arXiv:2305.04347v1` (a $0.001$ column-sum typo in the Appendix F transition matrix and a missing square root on the rescaling constant $S$ in Appendix H Algorithm 3) are formally disproved as printed and accompanied by proved repairs; see [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`Papers/arxiv_2305_04347/`)

- `Papers/arxiv_2305_04347.lean`: Top-level export module for `namespace Papers.arxiv_2305_04347`.
- `Papers/arxiv_2305_04347/FourierGoldreichLevin.lean`: Unique Walsh–Fourier expansion, equivalence between minimum Hamming disagreement of signed parities and maximum $|\widehat{f}(S)|$, Theorem 1 (Section III) and Algorithm 1 (Appendix B) polynomial-time / query-bounded Goldreich–Levin recovery, Footnote 1 (Appendix B) uniqueness of Fourier coefficients exceeding $1/2$, Section IV-B Parseval average-power identity and $4$- / $5$-variable bent functions $x_1 x_2 \oplus x_3 x_4$, Appendix A Tables I–II exact spectra and best affine approximations for all three window-$5$ TurboAE-binary constituent blocks, and Section III / Fig. 2 window-junta Goldreich–Levin recovery on $n$ (and $n = 100$) input bits at $\gamma_1 = 4/5$, $\gamma_2 = 9/10$, $\gamma_3 = 9/20$.
- `Papers/arxiv_2305_04347/BCEDecompositionAndBounds.lean`: Problem 1 (Section V) expected base-$2$ binary cross-entropy formulation over general measurable Markov kernels, Eq. (1) (Section V-A) KL-plus-conditional-entropy decomposition, Proposition 2 (Section V-A; proof in Appendix D) global optimality and marginal almost-sure uniqueness of the soft-MAP decoder, decoupled encoder-decoder cross-entropy minimization, soft-MAP bit error rate closed form and optimality, and Proposition 3 (Section V-A; proof and tightness constructions in Appendix E) two-sided bounds $2\,\mathbb{B}_i(f) \le \mathbb{C}_i(f) \le \mathbb{H}_2(\mathbb{B}_i(f))$ together with binary symmetric channel upper-bound tightness and binary erasure channel lower-bound tightness across $[0, 1/2]$.
- `Papers/arxiv_2305_04347/CounterexampleBERvsBCE.lean`: Appendix F block error rate (`k = 1` equivalence `BER = BLER`), closed-form $4$-symbol discrete channel BER and conditional-entropy identities, Markov-kernel non-realizability of the verbatim printed matrix, repaired column-stochastic matrix ($p_{2,4} = 0.344$), exact rational BER table, rigorous conditional-entropy separation across all $16$ one-bit encoders, and Proposition 4 (Appendix F) separating cross-entropy minimizers from bit- and block-error-rate minimizers.
- `Papers/arxiv_2305_04347/PowerConstraint.lean`: Appendix H causal zero-padded sliding-window Turbo encoder model, interleaver invariance, lookup-table power formula (Eq. (2), Appendix H), quadratic translation identity and unique optimality of centering at the code mean (Eq. (3), Appendix H), Algorithm 3 (Appendix H) printed-rescaling disproof and square-root repair, Algorithm 2 (Appendix G) block-length power drift across $k = 16 \to 100$, and Appendix I zero-mean unit-power guarantees for signed Walsh parity initializations with active current-bit influence.

### Supporting Shared Modules (`PaperLib/`)

- `PaperLib/Analysis/BooleanFunction/PrefixBucket.lean`: Prefix-suffix hypercube splittings, Walsh character factorization, prefix-bucket Fourier weights, binary bucket splitting, Parseval heavy-bucket bounds, and the two-copy product expectation identity.
- `PaperLib/Analysis/BooleanFunction/GoldreichLevin.lean`: Step- and query-counted Goldreich–Levin prefix-tree oracle algorithm over i.i.d. uniform hypercube tapes, polynomial time and query bounds, Hoeffding concentration, high-probability heavy-Fourier recovery, and uniqueness of Boolean Fourier coefficients above $1/2$.
- `PaperLib/InformationTheory/ChannelCoding/BinaryCrossEntropy.lean`: Base-$2$ binary entropy, base-$2$ binary Kullback–Leibler divergence, extended binary cross-entropy loss, Radon–Nikodym posterior bit probabilities over general measurable Markov kernels, disintegration identities, measurable-singleton Bayes formulas, soft-MAP decoder, conditional bit entropy, and bit error rate.
