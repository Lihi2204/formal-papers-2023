# Compressed Error HARQ: Feedback Communication on Noise-Asymmetric Channels

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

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
  - Section II (`sysmodel.tex`, Equations (1)–(3)): multi-round block-feedback communication over an AWGN forward channel with both literal $\{0,1\}$-embedding (`awgnChannelOutput`) and antipodal BPSK modulation (`bpskModVec`, `bpskAwgnChannelOutput`), noiseless active feedback, termination/preservation of error-free decoding, and the $D$-round Block Error Rate (BLER) objective.
  - Section III (`ce_harq_v2.tex`, Equation (4), Figure 2): CE-HARQ residual error vector $\mathbf{e}^{(i)} = \mathbf{u} \oplus \hat{\mathbf{u}}^{(i)}$, Hamming sparsity check $|\mathbf{e}^{(i)}| < K\tau^\star$, two-phase MAC/PHY coding and effective rate factorization $\frac{H(\mathbf{e}^{(i)})}{K}\cdot\frac{K}{N} = \frac{H(\mathbf{e}^{(i)})}{N}$, two-stage decoding with XOR error correction, error-monitored fallback trajectory with physical retransmission of the previous error codeword and Chase combining (`ceHarqFallbackActiveError`, `ceHarqFallbackTransmitCodeword`, `chaseCombineAvg`, `ceHarqFallbackChaseCombine_exact_recovery`) guaranteeing monotone non-increase of error Hamming weight and sparsity, and `BlockFeedbackRound` instantiation.
  - Section V (`results.tex`, Equation (5)): forward-channel spectral efficiency $\mathrm{SE} = \frac{KQ}{\mathbb{E}[N_c]}(1 - \mathrm{BLER})$, constant-length code identity $\mathbb{E}[N_c] = N\mathbb{E}[D_c]$, monotonicity in BLER and expected rounds, and the Bluetooth rate-$1/2$ ($K = 800, N = 1600$) benchmark comparison.
  - Appendix A & B (`Appendix.tex`, Equations (6)–(9)): Chase combining effective SNR $S_i = S + 10\log_{10} i$, maximum HARQ SNR $S_H = S + 10\log_{10} D$, remaining CE-HARQ SNR $S_i = S + 10\log_{10}(D - i + 1)$, i.i.d. Bernoulli error entropy $H(\mathbf{e}^{(i)})$ and lowest FEC rate $R_i = H(\mathbf{e}^{(i)})/N$, analytical optimal sparsity threshold $\tau_i^\star$ with formal symmetry and supremum-vs-maximum proofs, 21-point grid search over $\{0, 0.005, \dots, 0.1\}$, and continuous compression baseline ($\tau = 1$).
  - Appendix C (`Appendix.tex`, Theorem 1, Equations (10)–(12), Figure 7): multi-letter converse chain Equations (10)–(12), non-asymptotic converse $K R_{\mathrm{SI}}(D) \le N C$, operational asymptotic source-channel separation converse, achievability, and boundary-inclusive positive-rate/positive-capacity equivalence with two-sided side information, specialization to CE-HARQ round $i$ with side information $S = U \oplus E$, and explicit counterexamples (`Papers.arxiv_2302_10170.appendixC_finite_blocklength_counterexample`, `Papers.arxiv_2302_10170.appendixC_zero_rateDistortion_counterexample`, `Papers.arxiv_2302_10170.appendixC_infeasible_distortion_counterexample`, `Papers.arxiv_2302_10170.appendixC_zero_capacity_boundary_counterexample`) documenting all structural hypotheses required by Theorem 1.
- **Empirical simulations**: Monte Carlo simulation curves in Section V (`results.tex`, Figures 3–5) and Appendix B (`Appendix.tex`, Figure 6) are numerical experiments rather than mathematical theorems; their underlying analytical definitions and monotonicity relations are formalized.

## Formalization Notes

1. **Section II (`sysmodel.tex:4,10-14` in `arXiv:2302.10170v1`) — Binary Embedding vs. BPSK Modulation**:
   - Line 4 specifies BPSK modulation ($0 \mapsto +1, 1 \mapsto -1$), while lines 10–14 literally write $\mathbf{x}^{(i)} \in \{0, 1\}^N$ and $\mathbf{y}^{(i)} = \mathbf{x}^{(i)} + \mathbf{n}^{(i)}$. Both forward channel models and their associated hard-decision slicers, multi-round trajectories, and BLER definitions are formalized in `Papers/arxiv_2302_10170/SystemModel.lean` (`awgnChannelOutput` / `hardThresholdVec` with noise tolerance $|n_j| < 1/2$, and `bpskAwgnChannelOutput` / `bpskHardThresholdVec` with noise tolerance $|n_j| < 1$).
2. **Section III (`ce_harq_v2.tex:73,77,156-159` in `arXiv:2302.10170v1`) — Threshold Boundary & Fallback Retransmission**:
   - Lines 73 and 77 compare $|\mathbf{e}^{(i)}| < K\tau^\star$ (CE) and $|\mathbf{e}^{(i)}| > K\tau^\star$ (HARQ) without assigning the equality $|\mathbf{e}^{(i)}| = K\tau^\star$; `ceHarqSelectMode` selects `.compressedError` strictly when $|\mathbf{e}^{(i)}| < K\tau^\star$ and `.harq` otherwise.
   - Line 158 triggers fallback when $|\mathbf{e}^{(i+1)}| > |\mathbf{e}^{(i)}|$; `ceHarqFallbackUpdate`, `ceHarqFallbackActiveError`, and `ceHarqFallbackTransmitCodeword` trigger fallback whenever the candidate error is not strictly sparser ($|\mathbf{e}_{\mathrm{cand}}| \ge |\mathbf{e}_{\mathrm{prev}}|$), retaining the previous estimate, physically retransmitting the previous error codeword (`ceHarqFallbackTrajectoryCodeword_succ_of_le`), and enabling Chase combining across repeated AWGN observations (`chaseCombineAvg`, `ceHarqFallbackChaseCombine_exact_recovery`).
3. **Appendix A, Optimal Sparsity Threshold (`Appendix.tex:26` in `arXiv:2302.10170v1`) — Symmetry Domain $[0, 1/2]$ and `sSup` vs. `max`**:
   - *Source statement*: "Thus, for round $i$, we define optimal threshold $\tau_i^\star$ as the maximum value of sparsity $\tau_i$ such that $P_e(S_i, R_i) < P_e(S_H, R)$."
   - *Restriction to $\tau \in [0, 1/2]$*: Because binary error entropy is symmetric ($H_2(\tau) = H_2(1 - \tau)$, `ceHarqLowestFecRate_one_sub`), any favourable $\tau$ has symmetric partner $1 - \tau \in [1/2, 1]$ satisfying the same inequality (`favorable_one_sub_of_mem_ceHarqFavorableSparsitySet`), and $\tau = 1$ ($R_i = 0$) satisfies the strict inequality whenever the favourable set is nonempty and $P_e(S_i, \cdot)$ is monotone (`one_mem_unrestricted_favorable_of_nonempty`). Thus $\tau_i$ must be restricted to the sparse branch $[0, 1/2]$.
   - *Supremum `sSup` instead of `max`*: Because $P_e(S_i, R_i) < P_e(S_H, R)$ is a strict inequality, under continuity of $R \mapsto P_e(S_i, R)$ and $P_e(S_H, R) \le P_e(S_i, K/N)$ (which holds for $1 < i \le D$ when $P_e$ is antitone in SNR), `ceHarqFavorableSparsitySet` is open on the right and has no maximum element (`ceHarqFavorableSparsitySet_no_max`), so `optimalSparsityThreshold` uses `sSup` and satisfies the exact selection equivalence `ceHarqSelectMode_optimalSparsityThreshold_iff`.
4. **Appendix C, Theorem 1 (`Appendix.tex:214` in `arXiv:2302.10170v1`) — Asymptotic Blocklength, Feasibility, Zero-Rate, and Capacity-Boundary Clarifications**:
   - *Source statement*: "Let $d(u,v)$ denote a distortion-metric. A rate-$K/N$ code achieves the distortion $D$ if and only if $K/N \leq C/R_\text{SI}(D)$, where $C = \max_{p(x)} I(X;Y)$ and $R_\text{SI}(D) = \min_{p(v|u,s): \mathbb{E}[d(u,v)] \le D} I(U;V|S)$."
   - *Asymptotic blocklength regime vs. fixed finite $(K, N)$*: The forward direction is an asymptotic Shannon source-channel separation statement (achieving expected distortion $\le D + \varepsilon$ at symbol ratios $\rho < C/R_{\mathrm{SI}}(D)$ for sufficiently large blocklengths $K, N \to \infty$), rather than a literal statement for fixed integers $(K, N)$. In `Papers.arxiv_2302_10170.appendixC_finite_blocklength_counterexample` (`Papers/arxiv_2302_10170/SourceChannelSeparation.lean`), a uniform ternary source $U \sim \mathrm{Unif}(\mathrm{Fin}\,3)$ with trivial side information $S = ()$, Hamming distortion $d(u, v) = \mathbf{1}[u \neq v]$, target distortion $D = 1/4$, and a noiseless binary channel $X = Y = \mathrm{Bool}$ ($C = 1$) satisfies $0 < R_{\mathrm{SI}}(1/4) < 1$ so $1/1 < C/R_{\mathrm{SI}}(1/4)$, yet every $(1, 1)$ code incurs normalized expected distortion at least $1/3 > 1/4$.
   - *Distortion feasibility (`hfeas`) and nonempty channel input (`[Nonempty X]`)*: If no conditional distribution $p(v \mid u, s)$ achieves expected distortion $\le D$, `siRdFeasibleChannels` is empty and `siRateDistortion` totalizes to `sInf ∅ = 0 ≤ C`, yet no code can achieve distortion $\le D + \varepsilon$ (`Papers.arxiv_2302_10170.appendixC_infeasible_distortion_counterexample`). Channel codes with $N \ge 1$ also require `[Nonempty X]`.
   - *Zero side-information rate-distortion boundary ($R_{\mathrm{SI}}(D) = 0$)*: When $S$ already determines a reconstruction of distortion $\le D$ (such as $S = U$ at $D = 0$), $R_{\mathrm{SI}}(D) = 0$ and $C/R_{\mathrm{SI}}(D)$ divides by zero, whereas every symbol ratio $\rho \ge 0$ is achievable even over a zero-capacity channel ($C = 0$). Writing the condition in multiplicative form $\rho\, R_{\mathrm{SI}}(D) \le C$ avoids the $R_{\mathrm{SI}}(D) = 0$ singularity (`Papers.arxiv_2302_10170.appendixC_zero_rateDistortion_counterexample`).
   - *Capacity boundary ($\rho\, R_{\mathrm{SI}}(D) = C$)*: Under the operational asymptotic definition `IsAchievableSideInfoJSCCRatio` (which allows arbitrary small rate and distortion slacks $\varepsilon > 0$), the equivalence **holds even on the boundary** $\rho\, R_{\mathrm{SI}}(D) = C$ whenever $\rho > 0$ (`appendixC_theorem1_iff_of_pos`, and `appendixC_theorem1_ratio_iff_of_pos_cap` whenever $C > 0$ and $R_{\mathrm{SI}}(D) > 0$). Only the degenerate $\rho = 0, C = 0$ boundary fails when $R_{\mathrm{SI}}(D + \varepsilon) > 0$ (`appendixC_zero_capacity_boundary_counterexample`).
   - *Formalized statements*: Non-asymptotic converse `Papers.arxiv_2302_10170.appendixC_theorem1_converse_nonasymptotic` ($K\, R_{\mathrm{SI}}(D) \le N\, C$) and `Papers.arxiv_2302_10170.appendixC_theorem1_converse_nonasymptotic_ratio` ($K/N \le C/R_{\mathrm{SI}}(D)$ for $R_{\mathrm{SI}}(D) > 0$); operational asymptotic separation equivalences `Papers.arxiv_2302_10170.appendixC_theorem1_iff`, `Papers.arxiv_2302_10170.appendixC_theorem1_ratio_iff`, `Papers.arxiv_2302_10170.appendixC_theorem1_iff_of_pos`, and `Papers.arxiv_2302_10170.appendixC_theorem1_ratio_iff_of_pos_cap`.
5. **Appendix C, Equation (12) (`Appendix.tex:244` in `arXiv:2302.10170v1`) — Side-Information Sequence Length Notation**:
   - Line 244 writes $\sum_{i=1}^N I(X_i; Y_i \mid S^N)$ where the side-information sequence $\mathbf{S} = S^K$ has length $K$ (as in lines 199, 224, 235, 241–243, and 250). When $K \neq N$, the conditioning variable is $S^K$, and the memoryless channel identity $H(Y_i \mid X_i, S^K) = H(Y_i \mid X_i)$ together with conditioning reducing entropy yields $I(X_i; Y_i \mid S^K) \le I(X_i; Y_i) \le C$ directly for every $i \in \{1, \dots, N\}$ without passing through $I(X_i; Y_i \mid S_i)$. This is formalized directly in `Papers.arxiv_2302_10170.appendixC_proof_eq3`.

## Module Map

### Paper Modules (`Papers/arxiv_2302_10170/`)

- `Papers/arxiv_2302_10170/SystemModel.lean` — Section II block-feedback architecture, BPSK and $\{0,1\}$ channel embeddings, AWGN channel models (Equations (1)–(3)), error-free estimate preservation, concrete uncoded residual-error schemes, and BLER probability bounds.
- `Papers/arxiv_2302_10170/CompressedErrorHARQ.lean` — Section III residual error vector, Hamming sparsity selection, MAC/PHY two-phase encoding and rate factorization (Equation (4)), two-stage decoding, error-monitored fallback trajectory with physical error retransmission and Chase combining, and `BlockFeedbackRound` instantiation.
- `Papers/arxiv_2302_10170/ThresholdAnalysis.lean` — Appendix A Chase combining SNR formulas (Equations (6)–(8)), i.i.d. Bernoulli error entropy and lowest FEC rate (Equation (9)), analytical optimal sparsity threshold $\tau_i^\star$ (with symmetry and `sSup`-vs-`max` proofs), and 21-point grid search optimality.
- `Papers/arxiv_2302_10170/SpectralEfficiency.lean` — Section V forward-channel spectral efficiency (Equation (5)), constant-length channel-use factorization, strict monotonicity in BLER and expected rounds, and Bluetooth rate-$1/2$ evaluation.
- `Papers/arxiv_2302_10170/SourceChannelSeparation.lean` — Appendix C converse Equations (10)–(12), non-asymptotic and asymptotic source-channel separation theorems with two-sided side information (Theorem 1), CE-HARQ round-$i$ binary specialization, and structural counterexamples.

### Reusable `PaperLib` Modules (`PaperLib/InformationTheory/RateDistortion/`)

- `PaperLib/InformationTheory/RateDistortion/SideInformation.lean` — Two-sided side-information rate-distortion function $R_{\mathrm{SI}}(p_{U,S}, d, D)$ in nats and bits, attainment, convexity, monotonicity, variational fiber decomposition, and zero-rate characterization.
- `PaperLib/InformationTheory/RateDistortion/SideInformationConverse.lean` — Multi-letter conditional mutual information lower bound $I(U^K; V^K \mid S^K) \ge K R_{\mathrm{SI}}(D)$ for memoryless sources with two-sided side information.
- `PaperLib/InformationTheory/RateDistortion/SideInformationCovering.lean` — Type-covering and operational two-sided side-information source-channel coding achievability.
- `PaperLib/InformationTheory/RateDistortion/SourceChannelSeparation.lean` — Operational $(K, N)$ two-sided side-information JSCC codes, Markov chain data processing, and asymptotic separation converse.

## Key Formalized Declarations

- **Section II (System Model & BLER)**:
  - `Papers.arxiv_2302_10170.BlockFeedbackRound`, `Papers.arxiv_2302_10170.BlockFeedbackScheme`
  - `Papers.arxiv_2302_10170.blockFeedbackTransmitted`, `Papers.arxiv_2302_10170.blockFeedbackReceived`, `Papers.arxiv_2302_10170.blockFeedbackEstimate`
  - `Papers.arxiv_2302_10170.bpskAwgnChannelOutput`, `Papers.arxiv_2302_10170.bpskBlockFeedbackStep`, `Papers.arxiv_2302_10170.bpskBlockFeedbackEstimate`
  - `Papers.arxiv_2302_10170.blockFeedbackEstimate_eq_of_le`, `Papers.arxiv_2302_10170.blockErrorProb_add_successProb_eq_one`
- **Section III (CE-HARQ Algorithm, Fallback & Chase Combining)**:
  - `Papers.arxiv_2302_10170.ceHarqErrorVec`, `Papers.arxiv_2302_10170.hammingNorm_ceHarqErrorVec_eq_hammingDist`, `Papers.arxiv_2302_10170.ceHarqSelectMode`
  - `Papers.arxiv_2302_10170.ceHarqMacRate_mul_ceHarqPhyRate`
  - `Papers.arxiv_2302_10170.ceHarqErrorVec_ceHarqCorrectEstimate`, `Papers.arxiv_2302_10170.ceHarqDecodeRound_transmitCodeword_exact_recovery`
  - `Papers.arxiv_2302_10170.ceHarqFallbackActiveError`, `Papers.arxiv_2302_10170.ceHarqFallbackTransmitCodeword`, `Papers.arxiv_2302_10170.chaseCombineAvg`, `Papers.arxiv_2302_10170.ceHarqFallbackChaseCombine_exact_recovery`
  - `Papers.arxiv_2302_10170.antitone_hammingNorm_ceHarqFallbackTrajectory`, `Papers.arxiv_2302_10170.antitone_ceHarqSparsity_ceHarqFallbackTrajectory`
- **Section V (Spectral Efficiency)**:
  - `Papers.arxiv_2302_10170.spectralEfficiency`, `Papers.arxiv_2302_10170.spectralEfficiency_bpsk_constLength`
  - `Papers.arxiv_2302_10170.spectralEfficiency_strictAntiOn_bler`, `Papers.arxiv_2302_10170.spectralEfficiency_constLength_lt_of_expectedRounds_lt`
- **Appendix A & B (Sparsity Threshold & Chase Combining)**:
  - `Papers.arxiv_2302_10170.chaseCombiningSnr_strictMono`, `Papers.arxiv_2302_10170.ceHarqRoundMaxSnr_lt_harqMaxSnr`
  - `Papers.arxiv_2302_10170.pmfEntropyBase_pi_bernoulliBitPMF`, `Papers.arxiv_2302_10170.ceHarqLowestFecRate_lt_ceHarqPhyRate`
  - `Papers.arxiv_2302_10170.mem_ceHarqFavorableSparsitySet_of_ceHarqSelectMode`, `Papers.arxiv_2302_10170.ceHarqFavorableSparsitySet_no_max`, `Papers.arxiv_2302_10170.ceHarqSelectMode_optimalSparsityThreshold_iff`, `Papers.arxiv_2302_10170.gridSearchBestThreshold_le`
- **Appendix C (Source-Channel Separation)**:
  - `Papers.arxiv_2302_10170.appendixC_proof_eq1`, `Papers.arxiv_2302_10170.appendixC_proof_eq2`, `Papers.arxiv_2302_10170.appendixC_proof_eq3`
  - `Papers.arxiv_2302_10170.appendixC_theorem1_converse_nonasymptotic`, `Papers.arxiv_2302_10170.appendixC_theorem1_iff`, `Papers.arxiv_2302_10170.appendixC_theorem1_ratio_iff`, `Papers.arxiv_2302_10170.appendixC_theorem1_iff_of_pos`, `Papers.arxiv_2302_10170.appendixC_theorem1_ratio_iff_of_pos_cap`
  - `Papers.arxiv_2302_10170.ceHarqRound_sourceChannelSeparation_iff`, `Papers.arxiv_2302_10170.ceHarqRound_sourceChannelSeparation_iff_of_pos`
