# MU-Massive MIMO with Multiple RISs: SINR Maximization and Asymptotic Analysis

Formalization in Lean 4 of Somayeh Aghashahi, Zolfa Zeinalpour-Yazdi, Aliakbar Tadaion, Mahdi Boloursaz Mashhadi, and Ahmed Elzanaty, *MU-Massive MIMO with Multiple RISs: SINR Maximization and Asymptotic Analysis* (`arXiv:2303.04272v1`, DOI: `10.1109/LWC.2023.3256187`).

## Scope

All mathematical definitions, equations, algorithms, propositions, corollaries, rank bounds, and asymptotic complexity results in Sections II–III of the compiled preprint (`Zeinalpour_WCL2022-1976.tex`, `arXiv:2303.04272v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2303_04272`.

- **Source Erratum (Repaired)**: Section III-C (`Zeinalpour_WCL2022-1976.tex:694`) claims that the BS-UE-ZF multiplication count scales as $\mathcal{O}(N)$ with respect to the number of RIS elements $N$, whereas its explicit expression contains an $M N^2$ term. We prove both the disproof of $\mathcal{O}(N)$ for all $M > 0, U_b > 0$, the sharp $\mathcal{O}(N^2)$ bound, and the strict little-$o$ comparison against BS-RIS-ZF's $\mathcal{O}(N^3)$ complexity. See [Formalization Notes](#formalization-notes).
- **Non-Theorem Sections**: Section IV (*Simulation Results*, numerical average sum-rate plots in Figs. 2–3) and Section V (*Conclusion*, prose summary) contain no mathematical theorems or proofs beyond Sections II–III.

## Module Map

| Module | Paper Section / Results |
| :--- | :--- |
| [`Papers/arxiv_2303_04272.lean`](Papers/arxiv_2303_04272/) | Public umbrella re-exporting all five modules |
| [`SystemModel.lean`](Papers/arxiv_2303_04272/SystemModel.lean) | Section II: RIS diagonal reflection matrices, effective channels, downlink received signals (Eqs. (1)–(2)), blocked/direct SINR expressions (Eqs. (3)–(4)), and Algorithm 1 user scheduling and RIS assignment (`alg1`, including channel broadcast powers `powBS` and `powIRS`) |
| [`BsUeZf.lean`](Papers/arxiv_2303_04272/BsUeZf.lean) | Section III-A (finite $M$): BS-UE-ZF channel and precoding matrices (Eq. (5)), feasibility $M \ge U_b + U_d$, interference cancellation, SINR factorization (Eq. (6)), unit-power normalized BS-UE-ZF SINR, sum-SINR Rayleigh-quotient maximum eigenvalue optimality (Eq. (7)), and single-UE phase alignment (Eq. (8)) |
| [`BsUeZfAsymptotics.lean`](Papers/arxiv_2303_04272/BsUeZfAsymptotics.lean) | Section III-A (asymptotic $M \to \infty$): Proposition 1 (`pre_asymp`, Eqs. (9)–(13)), almost-sure channel hardening via the strong law of large numbers (and proper complex Gaussian instantiation), asymptotic convergence of the precoder and normalized BS-UE-ZF SINR, existence and necessity of fixed-point phase maximizers, Corollary 1 (`corollary1`) for $\mathbf{R}_k = \mathbf{I}_N$, and a concrete $K = 2, N = 2, U_d = 1$ non-vacuity witness |
| [`BsRisZf.lean`](Papers/arxiv_2303_04272/BsRisZf.lean) | Section III-B: BS-RIS-ZF channel matrix $\mathbf{Q}_2$, selector $\mathbf{\Gamma}$, and precoder $\mathbf{W}_{\mathrm{ZF}}'$ (Eqs. (14)–(15)), antenna feasibility $KN + U_d \le M$, interference cancellation, SINR and closed-form optimal phase shifts (Eqs. (16)–(17)), Proposition 2 (`eq_phase_aymp`, `eq_SINR_asymp`, Eqs. (18)–(21)), and a concrete $K = 2, N = 2, U_d = 1, M = 5$ non-vacuity witness |
| [`RankAndComplexity.lean`](Papers/arxiv_2303_04272/RankAndComplexity.lean) | Section III-B rank analysis of $\mathbf{Q}_2$ under $\mathbf{H}_k = \mathbf{F}_k \mathbf{D}_k$ (including $\mathbf{D}_k = \mathbf{R}_k^{1/2}$) and Section III-C computational complexity scaling ($\mathcal{O}(M)$, $\mathcal{O}(N^3)$, disproof of the claimed $\mathcal{O}(N)$ bound, sharp $\mathcal{O}(N^2)$ repair, and little-$o$ comparison) |

## Source & Attribution

- **Title**: *MU-Massive MIMO with Multiple RISs: SINR Maximization and Asymptotic Analysis*
- **Author(s)**: Somayeh Aghashahi, Zolfa Zeinalpour-Yazdi, Aliakbar Tadaion, Mahdi Boloursaz Mashhadi, Ahmed Elzanaty
- **Copyright**: Copyright © 2023 Somayeh Aghashahi, Zolfa Zeinalpour-Yazdi, Aliakbar Tadaion, Mahdi Boloursaz Mashhadi, Ahmed Elzanaty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.04272 (`arXiv:2303.04272v1`); DOI: https://doi.org/10.1109/LWC.2023.3256187; arXiv eess.SP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This file records verified mathematical discrepancies found in the compiled source of Somayeh Aghashahi, Zolfa Zeinalpour-Yazdi, Aliakbar Tadaion, Mahdi Boloursaz Mashhadi, and Ahmed Elzanaty, *MU-Massive MIMO with Multiple RISs: SINR Maximization and Asymptotic Analysis* (`arXiv:2303.04272v1`, `Zeinalpour_WCL2022-1976.tex`).

### 1. Section III-C: Asymptotic Complexity of BS-UE-ZF in $N$

- **Location**: Section III-C (*Computational Complexity*), `Zeinalpour_WCL2022-1976.tex:694` (`arXiv:2303.04272v1`).
- **Source claim**: The paper gives the BS-UE-ZF multiplication count as
  $$U_b\bigl((U_b+U_d)^3 + 2M(U_b+U_d)^2 + MN(U_b+U_d) + MN^2 + MN + 1\bigr)$$
  and states that the complexities of BS-UE-ZF and BS-RIS-ZF with respect to the number of RIS elements $N$ are $\mathcal{O}(N)$ and $\mathcal{O}(N^3)$, respectively.
- **Discrepancy**: Because the BS-UE-ZF expression contains the quadratic term $U_b M N^2$, its growth as $N \to \infty$ is quadratic rather than linear whenever $M > 0$ and $U_b > 0$.
- **Formal disproof and non-vacuity witness** (proved under standard Lean axioms in [`RankAndComplexity.lean`](Papers/arxiv_2303_04272/RankAndComplexity.lean)):
  - `Papers.arxiv_2303_04272.bsUeZfComplexity_not_isBigO_N`: proves that for all natural numbers $M > 0$, $U_b > 0$, and $U_d$, the BS-UE-ZF multiplication count is not $\mathcal{O}(N)$ as $N \to \infty$.
  - `Papers.arxiv_2303_04272.bsUeZfComplexity_not_isBigO_N_witness`: instantiates the disproof on concrete parameters $M = 1, U_b = 1, U_d = 0$.
- **Sharp repair and downstream preservation**:
  - `Papers.arxiv_2303_04272.bsUeZfComplexity_isBigO_N_sq`: proves the sharp $\mathcal{O}(N^2)$ scaling bound for BS-UE-ZF in $N$.
  - `Papers.arxiv_2303_04272.bsUeZfComplexity_isLittleO_bsRisZfComplexity_N`: proves that for every $U_b > 0$, BS-UE-ZF complexity is still $o(\text{BS-RIS-ZF complexity})$ as $N \to \infty$, preserving the paper's qualitative conclusion that BS-RIS-ZF is strictly more sensitive to $N$.
