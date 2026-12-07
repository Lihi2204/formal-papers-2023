# MU-Massive MIMO with Multiple RISs: SINR Maximization and Asymptotic Analysis

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Somayeh Aghashahi, Zolfa Zeinalpour-Yazdi, Aliakbar Tadaion, Mahdi Boloursaz Mashhadi, and Ahmed Elzanaty, *MU-Massive MIMO with Multiple RISs: SINR Maximization and Asymptotic Analysis* (`arXiv:2303.04272v2`, DOI: `10.1109/LWC.2023.3256187`).

## Scope

All mathematical definitions, equations, algorithms, propositions, corollaries, rank bounds, and asymptotic complexity results in Sections II–III of the compiled preprint (`Zeinalpour_WCL2022-1976.tex`, `arXiv:2303.04272v2`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2303_04272`.

- **Source Discrepancies & Clarifications**: Verified discrepancies and tacit normalization/feasibility assumptions in Sections III-A, III-B, and III-C (unit-power normalization of BS-UE-ZF beamformers, $1/\sqrt{M}$ channel scaling and unit-norm direct-UE asymptotics, the $KN + U_d \le M$ threshold for exact Gaussian rank additivity of $\mathbf{Q}_2$, and the $\mathcal{O}(N^2)$ vs. $\mathcal{O}(N)$ complexity of BS-UE-ZF) are proved and documented collegially in [Formalization Notes](#formalization-notes).
- **Non-Theorem Sections**: Section IV (*Simulation Results*, numerical average sum-rate plots in Figs. 2–3) and Section V (*Conclusion*, prose summary) contain no mathematical theorems or proofs beyond Sections II–III.

## Module Map

| Module | Paper Section / Results |
| :--- | :--- |
| [`SystemModel.lean`](Papers/arxiv_2303_04272/SystemModel.lean) | Section II: RIS diagonal reflection matrices, effective channels, downlink received signals (Eqs. (1)–(2)), blocked/direct SINR expressions (Eqs. (3)–(4)), and Algorithm 1 user scheduling and RIS assignment (`alg1`, including channel broadcast powers `powBS` and `powIRS`) |
| [`BsUeZf.lean`](Papers/arxiv_2303_04272/BsUeZf.lean) | Section III-A (finite $M$): BS-UE-ZF channel and precoding matrices (Eq. (5)), feasibility $M \ge U_b + U_d$, interference cancellation, SINR factorization (Eq. (6)), unit-power normalized BS-UE-ZF SINR, sum-SINR Rayleigh-quotient maximum eigenvalue optimality (Eq. (7)), and single-UE phase alignment (Eq. (8)) |
| [`BsUeZfAsymptotics.lean`](Papers/arxiv_2303_04272/BsUeZfAsymptotics.lean) | Section III-A (asymptotic $M \to \infty$): Proposition 1 (`pre_asymp`, Eqs. (9)–(13)), almost-sure channel hardening via the strong law of large numbers (and proper complex Gaussian instantiation), asymptotic convergence of the precoder and normalized BS-UE-ZF SINR, existence and necessity of fixed-point phase maximizers, Corollary 1 (`corollary1`) for $\mathbf{R}_k = \mathbf{I}_N$, and a concrete $K = 2, N = 2, U_d = 1$ non-vacuity witness |
| [`BsRisZf.lean`](Papers/arxiv_2303_04272/BsRisZf.lean) | Section III-B: BS-RIS-ZF channel matrix $\mathbf{Q}_2$, selector $\mathbf{\Gamma}$, and precoder $\mathbf{W}_{\mathrm{ZF}}'$ (Eqs. (14)–(15)), antenna feasibility $KN + U_d \le M$, interference cancellation, SINR and closed-form optimal phase shifts (Eqs. (16)–(17)), Proposition 2 (`eq_phase_aymp`, `eq_SINR_asymp`, Eqs. (18)–(21)), and a concrete $K = 2, N = 2, U_d = 1, M = 5$ non-vacuity witness |
| [`RankAndComplexity.lean`](Papers/arxiv_2303_04272/RankAndComplexity.lean) | Section III-B rank analysis of $\mathbf{Q}_2$ under $\mathbf{H}_k = \mathbf{F}_k \mathbf{D}_k$ (deterministic `iSupIndep` and almost-sure Gaussian rank additivity under $KN + U_d \le M$, counterexample below $KN + U_d \le M$, and unconditional $\mathbf{D}_k = \mathbf{R}_k^{1/2}$ upper bound) and Section III-C computational complexity scaling ($\mathcal{O}(M)$, $\mathcal{O}(N^3)$, disproof of the claimed $\mathcal{O}(N)$ bound, sharp $\mathcal{O}(N^2)$ repair, and little-$o$ comparison) |

## Source & Attribution

- **Title**: *MU-Massive MIMO with Multiple RISs: SINR Maximization and Asymptotic Analysis*
- **Author(s)**: Somayeh Aghashahi, Zolfa Zeinalpour-Yazdi, Aliakbar Tadaion, Mahdi Boloursaz Mashhadi, Ahmed Elzanaty
- **Copyright**: Copyright © 2023 Somayeh Aghashahi, Zolfa Zeinalpour-Yazdi, Aliakbar Tadaion, Mahdi Boloursaz Mashhadi, Ahmed Elzanaty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.04272 (`arXiv:2303.04272v2`); DOI: https://doi.org/10.1109/LWC.2023.3256187; arXiv eess.SP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This file records verified mathematical discrepancies and tacit conventions in the compiled source of Somayeh Aghashahi, Zolfa Zeinalpour-Yazdi, Aliakbar Tadaion, Mahdi Boloursaz Mashhadi, and Ahmed Elzanaty, *MU-Massive MIMO with Multiple RISs: SINR Maximization and Asymptotic Analysis* (`arXiv:2303.04272v2`, `Zeinalpour_WCL2022-1976.tex`).

### 1. Section III-A: BS-UE-ZF Beamformer Normalization

- **Location**: Section III-A (*BS-UE-ZF Beamforming*), `Zeinalpour_WCL2022-1976.tex:438-558` (`arXiv:2303.04272v2`).
- **Source claim**: Eq. (5) defines $\mathbf{W}_{\mathrm{ZF}} = \mathbf{Q}_1^H (\mathbf{Q}_1 \mathbf{Q}_1^H)^{-1}$, and Eqs. (6)–(13), Proposition 1, and Corollary 1 optimize the RIS phase shifts $\mathbf{\Phi}_k$ to maximize $\mathrm{SINR}_{b,k,\ell}$.
- **Discrepancy**: With literal unnormalized columns $\mathbf{W}_{\mathrm{ZF}} = \mathbf{Q}_1^H (\mathbf{Q}_1 \mathbf{Q}_1^H)^{-1}$, we have $\mathbf{Q}_1 \mathbf{W}_{\mathrm{ZF}} = \mathbf{I}$, so $\mathbf{g}_{k,\ell}^H \mathbf{w}_{b,k,\ell} = 1$ and $\mathrm{SINR}_{b,k,\ell} = 1 / \sigma_{k,\ell}^2$ identically, independent of $\mathbf{\Phi}_k$ (`Papers.arxiv_2303_04272.bsUeZf_blockedSINR_eq_one_div`).
- **Formalization**: Both the verbatim unnormalized algebraic factorization (`bsUeZf_blockedSINR_eq_qVec`) and asymptotic precoder limit (`tendsto_singleUe_precoder`, `proposition1_asymptotic_phase_eq`) are proved, together with unit-power column-normalized beamformers (`bsUeZfNormalizedBlockedBeamformer`, `bsUeZfNormalizedDirectBeamformer`) whose finite-$M$ SINR equals $1 / (\mathrm{Re}((\mathbf{Q}_1 \mathbf{Q}_1^H)^{-1}_{(k,\ell),(k,\ell)}) \sigma_{k,\ell}^2)$ (`bsUeZf_normalized_blockedSINR_eq`, witnessed at finite $M$ alongside unnormalized collapse in `bsUeZf_normalized_vs_unnormalized_witness`), converges as $M \to \infty$ to $\mathbf{h}_{k,1}^H \mathbf{\Phi}_k \mathbf{R}_k \mathbf{\Phi}_k^H \mathbf{h}_{k,1} / \sigma_{k,1}^2$ (`tendsto_singleUe_normalized_blockedSINR`), admits global maximizers, and satisfies Proposition 1's fixed-point phase equations on the unit circle at every maximizer wherever the right-hand complex sum is nonzero (`proposition1_maximizer_satisfies_phase_eq`, `proposition1_exists_maximizer_and_phase_eq`, `proposition1_end_to_end_ae`), while for $\mathbf{R}_k = \mathbf{I}_N$ arbitrary phases achieve the maximum (`corollary1_arbitrary_phase_maximizes_sinr`).

### 2. Sections III-A & III-B: Channel Scaling and Direct-UE Asymptotics

- **Location**: Sections II and III-A–III-B, `Zeinalpour_WCL2022-1976.tex:371, 516-537, 622-674` (`arXiv:2303.04272v2`).
- **Tacit conventions**: The paper writes $\mathbf{H}_k^H \mathbf{H}_n \to \delta_{k,n} \mathbf{R}_k$ without an explicit $1/M$ factor (corresponding to $1/\sqrt{M}$-normalized antenna channels so $\mathbb{E}[\mathbf{H}_k^H \mathbf{H}_k] = \mathbf{R}_k$), and in Proposition 2 writes $(\mathbf{Q}_2 \mathbf{Q}_2^H)^{-1} \to \mathrm{blkdiag}(\mathbf{R}_1^{-1}, \dots, \mathbf{R}_K^{-1}, \mathbf{I}_{U_d})$ (Eq. (20)), tacitly normalizing direct-UE channels to asymptotic unit norm and pairwise orthogonality ($\mathbf{h}_{d,u}^H \mathbf{h}_{d,v} \to \delta_{u,v}$).
- **Formalization**: `BsUeZfAsymptotics.lean` proves both the explicit $1/M$-normalized strong-law channel hardening (`strong_law_channel_gram_ae`, `strong_law_uncorrelated_properComplexGaussian_ae`) and the unscaled limit formulations (`tendsto_singleUe_gram`, `proposition1_end_to_end_ae`) with arbitrary positive direct-UE norms $d_u > 0$; `BsRisZf.lean` (`proposition2_bsRisZf_asymptotic`) makes the unit-norm orthogonality limit `hdd` explicit.

### 3. Section III-B: Rank Additivity Condition for $\mathbf{Q}_2$

- **Location**: Section III-B (*Analysis of the rank of matrix $\mathbf{Q}_2$*), `Zeinalpour_WCL2022-1976.tex:619, 676-690` (`arXiv:2303.04272v2`).
- **Source claim**: Under $\mathbf{H}_k = \mathbf{F}_k \mathbf{D}_k$ with independent random Gaussian matrices $\mathbf{F}_k$ and $\mathbf{H}_d$, the paper states $\mathrm{rank}(\mathbf{Q}_2) = \sum_{k=1}^K \mathrm{rank}(\mathbf{D}_k^H \mathbf{F}_k^H) + \mathrm{rank}(\mathbf{H}_d)$ and $\mathrm{rank}(\mathbf{H}_d) = \min\{M, U_d\}$, then assumes $N \le M$ and $U_d < M$ to conclude $\mathrm{rank}(\mathbf{Q}_2) \le \sum_{k=1}^K \mathrm{rank}(\mathbf{D}_k^H) + U_d$.
- **Clarification and counterexample below $KN + U_d \le M$**: Exact rank additivity holds deterministically whenever the block row spaces are linearly independent (`iSupIndep`, `rank_Q2_eq_sum_of_iSupIndep`), and holds almost surely for independent standard proper complex Gaussian $\mathbf{F}_k, \mathbf{H}_d$ under the BS-RIS-ZF antenna feasibility condition $KN + U_d \le M$ (`ae_rank_Q2_eq_sum_properComplexGaussian`, `ae_rank_Q2_eq_sum_of_absCont`, witnessed at $K = 2, N = 2, U_d = 1, M = 5$ in `ae_rank_Q2_eq_sum_witness`), together with $\mathrm{rank}(\mathbf{H}_d) = \min\{M, U_d\}$ almost surely (`ae_rank_Hd_eq_min_properComplexGaussian`). When $M < KN + U_d$ (for example $K = 2, N = 2, U_d = 1, M = 3$ with $\mathbf{D}_k = \mathbf{I}_2$, which still satisfies $N \le M$ and $U_d < M$), exact rank additivity fails almost surely because $\mathrm{rank}(\mathbf{Q}_2) \le M < KN + U_d$ (`ae_rank_Q2_lt_sum_properComplexGaussian_of_lt`, `ae_rank_Q2_lt_sum_witness`), while the correlation upper bound $\mathrm{rank}(\mathbf{Q}_2) \le \sum_{k=1}^K \mathrm{rank}(\mathbf{R}_k) + U_d$ (`rank_Q2_le_sum_rank_sqrt_R_add_Ud`) holds unconditionally.

### 4. Section III-C: Asymptotic Complexity of BS-UE-ZF in $N$

- **Location**: Section III-C (*Computational Complexity*), `Zeinalpour_WCL2022-1976.tex:691-694` (`arXiv:2303.04272v2`).
- **Source claim**: The paper gives the BS-UE-ZF multiplication count
  $$U_b\bigl((U_b+U_d)^3 + 2M(U_b+U_d)^2 + MN(U_b+U_d) + MN^2 + MN + 1\bigr)$$
  and states that the complexities of BS-UE-ZF and BS-RIS-ZF with respect to the number of RIS elements $N$ are $\mathcal{O}(N)$ and $\mathcal{O}(N^3)$, respectively.
- **Discrepancy**: Because the BS-UE-ZF expression contains the quadratic term $U_b M N^2$, its growth as $N \to \infty$ is quadratic rather than linear whenever $M > 0$ and $U_b > 0$.
- **Formal disproof and witness** (proved under standard Lean axioms in [`RankAndComplexity.lean`](Papers/arxiv_2303_04272/RankAndComplexity.lean)):
  - `Papers.arxiv_2303_04272.bsUeZfComplexity_not_isBigO_N`: proves that for all natural numbers $M > 0$, $U_b > 0$, and $U_d$, the BS-UE-ZF multiplication count is not $\mathcal{O}(N)$ as $N \to \infty$.
  - `Papers.arxiv_2303_04272.bsUeZfComplexity_not_isBigO_N_witness`: instantiates the disproof on concrete parameters $M = 1, U_b = 1, U_d = 0$.
- **Sharp repair and downstream preservation**:
  - `Papers.arxiv_2303_04272.bsUeZfComplexity_isBigO_N_sq` and `Papers.arxiv_2303_04272.bsUeZfComplexity_isTheta_N_sq`: prove the sharp $\mathcal{O}(N^2)$ and tight $\Theta(N^2)$ scaling bounds for BS-UE-ZF in $N$.
  - `Papers.arxiv_2303_04272.bsUeZfComplexity_isLittleO_bsRisZfComplexity_N`: proves that for every $U_b > 0$, BS-UE-ZF complexity is still $o(\text{BS-RIS-ZF complexity})$ as $N \to \infty$, preserving the paper's qualitative conclusion that BS-RIS-ZF is strictly more sensitive to $N$.
