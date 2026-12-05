# Compressed Error HARQ: Feedback Communication on Noise-Asymmetric Channels

Lean 4 formalization of Sravan Kumar Ankireddy, S. Ashwin Hebbar, Yihan Jiang, Hyeji Kim, and Pramod Viswanath, *Compressed Error HARQ: Feedback Communication on Noise-Asymmetric Channels* (`arXiv:2302.10170v1`).

## Source & Attribution

- **Title**: *Compressed Error HARQ: Feedback Communication on Noise-Asymmetric Channels*
- **Author(s)**: Sravan Kumar Ankireddy, S. Ashwin Hebbar, Yihan Jiang, Hyeji Kim, Pramod Viswanath
- **Copyright**: Copyright © 2023 Sravan Kumar Ankireddy, S. Ashwin Hebbar, Yihan Jiang, Hyeji Kim, Pramod Viswanath (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.10170 (`arXiv:2302.10170v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Content

All formalized definitions, lemmas, and theorems in `Papers.arxiv_2302_10170` and the supporting `PaperLib.InformationTheory.RateDistortion` library modules are proved unconditionally under standard Lean axioms.

- **Formalized mathematical content**:
  - Section II (`sysmodel.tex`, Equations (1)–(3)): multi-round block-feedback communication over an AWGN forward channel with BPSK modulation, noiseless active feedback, termination/preservation of error-free decoding, and the $D$-round Block Error Rate (BLER) objective.
  - Section III (`ce_harq_v2.tex`, Equation (4), Figure 2): CE-HARQ residual error vector $\mathbf{e}^{(i)} = \mathbf{u} \oplus \hat{\mathbf{u}}^{(i)}$, Hamming sparsity check $|\mathbf{e}^{(i)}| < K\tau^\star$, two-phase MAC/PHY coding and effective rate factorization $\frac{H(\mathbf{e}^{(i)})}{K}\cdot\frac{K}{N} = \frac{H(\mathbf{e}^{(i)})}{N}$, two-stage decoding with XOR error correction, error-monitored fallback trajectory guaranteeing monotone non-increase of error Hamming weight and sparsity, and `BlockFeedbackRound` instantiation.
  - Section V (`results.tex`, Equation (5)): forward-channel spectral efficiency $\mathrm{SE} = \frac{KQ}{\mathbb{E}[N_c]}(1 - \mathrm{BLER})$, constant-length code identity $\mathbb{E}[N_c] = N\mathbb{E}[D_c]$, monotonicity in BLER and expected rounds, and the Bluetooth rate-$1/2$ ($K = 800, N = 1600$) benchmark comparison.
  - Appendix A & B (`Appendix.tex`, Equations (6)–(9)): Chase combining effective SNR $S_i = S + 10\log_{10} i$, maximum HARQ SNR $S_H = S + 10\log_{10} D$, remaining CE-HARQ SNR $S_i = S + 10\log_{10}(D - i + 1)$, i.i.d. Bernoulli error entropy $H(\mathbf{e}^{(i)})$ and lowest FEC rate $R_i = H(\mathbf{e}^{(i)})/N$, analytical optimal sparsity threshold $\tau_i^\star$, 21-point grid search over $\{0, 0.005, \dots, 0.1\}$, and continuous compression baseline ($\tau = 1$).
  - Appendix C (`Appendix.tex`, Theorem 1, Equations (10)–(12), Figure 3): multi-letter converse chain Equations (10)–(12), non-asymptotic converse $K R_{\mathrm{SI}}(D) \le N C$, operational asymptotic source-channel separation converse and achievability with two-sided side information, specialization to CE-HARQ round $i$ with side information $S = U \oplus E$, and explicit counterexamples (`Papers.arxiv_2302_10170.appendixC_finite_blocklength_counterexample`, `Papers.arxiv_2302_10170.appendixC_zero_rateDistortion_counterexample`) documenting the asymptotic/non-boundary hypotheses required by Theorem 1.
- **Empirical simulations**: Monte Carlo simulation curves in Section V (`results.tex`, Figures 4–6) and Appendix B (`Appendix.tex`, Figure 7) are numerical experiments rather than mathematical theorems; their underlying analytical definitions and monotonicity relations are formalized.

## Formalization Notes

1. **Appendix C, Theorem 1 (`Appendix.tex:214` in `arXiv:2302.10170v1`) — Asymptotic Blocklength, Zero-Rate, and Capacity-Boundary Clarifications**:
   - *Source statement*: "Let $d(u,v)$ denote a distortion-metric. A rate-$K/N$ code achieves the distortion $D$ if and only if $K/N \leq C/R_\text{SI}(D)$, where $C = \max_{p(x)} I(X;Y)$ and $R_\text{SI}(D) = \min_{p(v|u,s): \mathbb{E}[d(u,v)] \le D} I(U;V|S)$."
   - *Asymptotic blocklength regime vs. fixed finite $(K, N)$*: The forward direction is an asymptotic Shannon source-channel separation statement (achieving expected distortion $\le D + \varepsilon$ at symbol ratios $\rho < C/R_{\mathrm{SI}}(D)$ for sufficiently large blocklengths $K, N \to \infty$), rather than a literal statement for fixed integers $(K, N)$. In `Papers.arxiv_2302_10170.appendixC_finite_blocklength_counterexample` (`Papers/arxiv_2302_10170/SourceChannelSeparation.lean`), a uniform ternary source $U \sim \mathrm{Unif}(\mathrm{Fin}\,3)$ with trivial side information $S = ()$, Hamming distortion $d(u, v) = \mathbf{1}[u \neq v]$, target distortion $D = 1/4$, and a noiseless binary channel $X = Y = \mathrm{Bool}$ ($C = 1$) satisfies $0 < R_{\mathrm{SI}}(1/4) < 1$ so $1/1 < C/R_{\mathrm{SI}}(1/4)$, yet every $(1, 1)$ code incurs normalized expected distortion at least $1/3 > 1/4$.
   - *Zero side-information rate-distortion boundary ($R_{\mathrm{SI}}(D) = 0$)*: When $S$ already determines a reconstruction of distortion $\le D$ (such as $S = U$ at $D = 0$), $R_{\mathrm{SI}}(D) = 0$ and $C/R_{\mathrm{SI}}(D)$ divides by zero, whereas every symbol ratio $\rho \ge 0$ is achievable even over a zero-capacity channel ($C = 0$). Writing the condition in multiplicative form $\rho\, R_{\mathrm{SI}}(D) \le C$ avoids the $R_{\mathrm{SI}}(D) = 0$ singularity (`Papers.arxiv_2302_10170.appendixC_zero_rateDistortion_counterexample`).
   - *Capacity boundary ($\rho\, R_{\mathrm{SI}}(D) = C$)*: At exact equality without excess-distortion slack $\varepsilon > 0$, achievability depends on second-order dispersion; strict inequality $\rho\, R_{\mathrm{SI}}(D) < C$ (or $R_{\mathrm{SI}}(D) = 0 \le C$) is the sharp interior condition.
   - *Formalized statements*: Non-asymptotic converse `Papers.arxiv_2302_10170.appendixC_theorem1_converse_nonasymptotic` ($K\, R_{\mathrm{SI}}(D) \le N\, C$) and `Papers.arxiv_2302_10170.appendixC_theorem1_converse_nonasymptotic_ratio` ($K/N \le C/R_{\mathrm{SI}}(D)$ for $R_{\mathrm{SI}}(D) > 0$); operational asymptotic separation equivalence away from the capacity boundary `Papers.arxiv_2302_10170.appendixC_theorem1_iff` and `Papers.arxiv_2302_10170.appendixC_theorem1_ratio_iff`.
2. **Appendix C, Equation (12) (`Appendix.tex:244` in `arXiv:2302.10170v1`) — Side-Information Sequence Length Notation**:
   - Line 244 writes $\sum_{i=1}^N I(X_i; Y_i \mid S^N)$ where the side-information sequence $\mathbf{S} = S^K$ has length $K$ (as in lines 199, 224, 235, 241–243, and 250). When $K \neq N$, the conditioning variable is $S^K$, and the memoryless channel identity $H(Y_i \mid X_i, S^K) = H(Y_i \mid X_i)$ together with conditioning reducing entropy yields $I(X_i; Y_i \mid S^K) \le I(X_i; Y_i) \le C$ directly for every $i \in \{1, \dots, N\}$ without passing through $I(X_i; Y_i \mid S_i)$. This is formalized directly in `Papers.arxiv_2302_10170.appendixC_proof_eq3`.

## Module Map

### Paper Modules (`Papers/arxiv_2302_10170/`)

- `Papers/arxiv_2302_10170.lean` — Root module re-exporting all paper modules.
- `Papers/arxiv_2302_10170/SystemModel.lean` — Section II block-feedback architecture, BPSK/binary embeddings, AWGN channel model (Equations (1)–(3)), error-free estimate preservation, concrete uncoded residual-error scheme, and BLER probability bounds.
- `Papers/arxiv_2302_10170/CompressedErrorHARQ.lean` — Section III residual error vector, Hamming sparsity selection, MAC/PHY two-phase encoding and rate factorization (Equation (4)), two-stage decoding, error-monitored fallback trajectory, and `BlockFeedbackRound` instantiation.
- `Papers/arxiv_2302_10170/ThresholdAnalysis.lean` — Appendix A Chase combining SNR formulas (Equations (6)–(8)), i.i.d. Bernoulli error entropy and lowest FEC rate (Equation (9)), analytical optimal sparsity threshold $\tau_i^\star$, and 21-point grid search optimality.
- `Papers/arxiv_2302_10170/SpectralEfficiency.lean` — Section V forward-channel spectral efficiency (Equation (5)), constant-length channel-use factorization, strict monotonicity in BLER and expected rounds, and Bluetooth rate-$1/2$ evaluation.
- `Papers/arxiv_2302_10170/SourceChannelSeparation.lean` — Appendix C converse Equations (10)–(12), non-asymptotic and asymptotic source-channel separation theorems with two-sided side information (Theorem 1), CE-HARQ round-$i$ binary specialization, and finite-blocklength / zero-rate counterexamples.

### Reusable `PaperLib` Modules (`PaperLib/InformationTheory/RateDistortion/`)

- `PaperLib/InformationTheory/RateDistortion/SideInformation.lean` — Two-sided side-information rate-distortion function $R_{\mathrm{SI}}(p_{U,S}, d, D)$ in nats and bits, attainment, convexity, monotonicity, variational fiber decomposition, and zero-rate characterization.
- `PaperLib/InformationTheory/RateDistortion/SideInformationConverse.lean` — Multi-letter conditional mutual information lower bound $I(U^K; V^K \mid S^K) \ge K R_{\mathrm{SI}}(D)$ for memoryless sources with two-sided side information.
- `PaperLib/InformationTheory/RateDistortion/SideInformationCovering.lean` — Type-covering and operational two-sided side-information source-channel coding achievability.
- `PaperLib/InformationTheory/RateDistortion/SourceChannelSeparation.lean` — Operational $(K, N)$ two-sided side-information JSCC codes, Markov chain data processing, and asymptotic separation converse.

## Key Formalized Declarations

- **Section II (System Model & BLER)**:
  - `Papers.arxiv_2302_10170.BlockFeedbackRound`, `Papers.arxiv_2302_10170.BlockFeedbackScheme`
  - `Papers.arxiv_2302_10170.blockFeedbackTransmitted`, `Papers.arxiv_2302_10170.blockFeedbackReceived`, `Papers.arxiv_2302_10170.blockFeedbackEstimate`
  - `Papers.arxiv_2302_10170.blockFeedbackEstimate_eq_of_le`, `Papers.arxiv_2302_10170.blockErrorProb_add_successProb_eq_one`
- **Section III (CE-HARQ Algorithm & Fallback)**:
  - `Papers.arxiv_2302_10170.ceHarqErrorVec`, `Papers.arxiv_2302_10170.hammingNorm_ceHarqErrorVec_eq_hammingDist`, `Papers.arxiv_2302_10170.ceHarqSelectMode`
  - `Papers.arxiv_2302_10170.ceHarqMacRate_mul_ceHarqPhyRate`
  - `Papers.arxiv_2302_10170.ceHarqErrorVec_ceHarqCorrectEstimate`, `Papers.arxiv_2302_10170.ceHarqDecodeRound_transmitCodeword_exact_recovery`
  - `Papers.arxiv_2302_10170.antitone_hammingNorm_ceHarqFallbackTrajectory`, `Papers.arxiv_2302_10170.antitone_ceHarqSparsity_ceHarqFallbackTrajectory`
- **Section V (Spectral Efficiency)**:
  - `Papers.arxiv_2302_10170.spectralEfficiency`, `Papers.arxiv_2302_10170.spectralEfficiency_bpsk_constLength`
  - `Papers.arxiv_2302_10170.spectralEfficiency_strictAntiOn_bler`, `Papers.arxiv_2302_10170.spectralEfficiency_constLength_lt_of_expectedRounds_lt`
- **Appendix A & B (Sparsity Threshold & Chase Combining)**:
  - `Papers.arxiv_2302_10170.chaseCombiningSnr_strictMono`, `Papers.arxiv_2302_10170.ceHarqRoundMaxSnr_lt_harqMaxSnr`
  - `Papers.arxiv_2302_10170.pmfEntropyBase_pi_bernoulliBitPMF`, `Papers.arxiv_2302_10170.ceHarqLowestFecRate_lt_ceHarqPhyRate`
  - `Papers.arxiv_2302_10170.mem_ceHarqFavorableSparsitySet_of_ceHarqSelectMode`, `Papers.arxiv_2302_10170.gridSearchBestThreshold_le`
- **Appendix C (Source-Channel Separation)**:
  - `Papers.arxiv_2302_10170.appendixC_proof_eq1`, `Papers.arxiv_2302_10170.appendixC_proof_eq2`, `Papers.arxiv_2302_10170.appendixC_proof_eq3`
  - `Papers.arxiv_2302_10170.appendixC_theorem1_converse_nonasymptotic`, `Papers.arxiv_2302_10170.appendixC_theorem1_iff`, `Papers.arxiv_2302_10170.appendixC_theorem1_ratio_iff`
  - `Papers.arxiv_2302_10170.ceHarqRound_sourceChannelSeparation_iff`
