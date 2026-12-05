# Estimates of Constants in the Limit Theorems for Chaotic Dynamical Systems (`arXiv:2306.15057v1`)

Complete Lean 4 formalization proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) of Leonid A. Bunimovich and Yaofeng Su, *Estimates of constants in the limit theorems for chaotic dynamical systems* (`arXiv:2306.15057v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Leonid A. Bunimovich and Yaofeng Su, *Estimates of constants in the limit theorems for chaotic dynamical systems*, `arXiv:2306.15057v1` (`template.tex`), together with the amended formulations and compiling counterexamples in `Papers.arxiv_2306_15057`.

### 1. Quantitative CLT (Theorem 2.2, lines 251–257 & 357–390)

1. **Range of $t$ (`|t| ≥ 1`)**:
   - **Preprint statement**: Theorem 2.2 (line 252) states the bound $|\mathbb{E}\exp(it S_n / \sqrt{n}) - \exp(-t^2 \Sigma^2 / 2)| \le C_{t,n}$ for all $t \in \mathbb{R}$, with polynomial-in-$t$ leading term proportional to $|t|^4 \|\phi\|^4 / (n^{0.1} D^4)$.
   - **Note**: In lines 357–378 of the proof, lower-order remainder terms proportional to $t^2 \|\phi\|^2 / (n^{0.1} D^2)$ and $|t|^3 \|\phi\|^3 / (n^{0.1} D^3)$ are absorbed into $|t|^4 \|\phi\|^4 / (n^{0.1} D^4)$, which holds only when $|t| \ge 1$ (since $D \in (0, 1)$ and $\|\phi\| \ge 1$, whereas for $0 < |t| < D$ we have $t^4 / D^4 < t^2 / D^2$, verified in `erratum_clt_small_t_absorption_false`).
   - **Formalization**: `clt_characteristic_error_all_t_le` establishes the unconditional bound `cltAllTErrorBound` for all $t \in \mathbb{R}$ and $n \ge 1$ (retaining the $t^2$ and $|t|^3$ terms), and `clt_characteristic_error_le` establishes the simplified bound `cltErrorBound` under the hypothesis `1 ≤ |t|`.
2. **Denominator power $D^2$ vs. $D$ in the third term of $C_{t,n}$**:
   - **Preprint statement**: Theorem 2.2 (lines 255 and 390) writes $(1 - \theta)^2 (1 - a - \varepsilon) \ln\sqrt{z_0}$ in the denominator of the $64 t^2 n^3 \dots$ term.
   - **Note**: Bounding $\|\psi_k^2\|$ in line 388 combines $\|\psi_k\|_\infty \le 3\|\phi\|/D$ (equation `(3.3)`, line 315) with the Lipschitz constant of $\psi_k$ (equation `(3.5)`, line 341) and the correlation decay denominator $(1 - a - \varepsilon)\ln\sqrt{z_0} \ge D$, yielding $(1 - \theta)^2 D^2$ in the denominator (`cltErrorBound` in `CentralLimitTheorem.lean`).

### 2. Quantitative Strong Law of Large Numbers (Theorem 2.4, lines 272–276 & 406–419)

1. **Birkhoff summation index ($i \le n - 1$ vs. $i \le n$)**:
   - **Preprint statement**: Theorem 2.4 (line 273) writes $\big|\frac{\sum_{i \le n} \phi \circ \sigma^i(x)}{n}\big| \le n^{-(0.5 - \delta)}$ ($n + 1$ terms divided by $n$).
   - **Note**: Both the definition of the exceedance count $N_{x,\delta}$ (line 274, using $|\sum_{i \le n-1} \phi \circ \sigma^i(x)| \ge n^{0.5 + \delta}$) and the proof (lines 408–414) use the $n$-term Birkhoff average $\frac{1}{n}\sum_{i=0}^{n-1} \phi(\sigma^i x)$. On the fair Bernoulli shift with the mean-zero observable $\phi(x) = \text{if } x_0 \text{ then } 3/4 \text{ else } -3/4$ at $x = \text{constFalseBool}$ and $n = 1$, the $1$-term Birkhoff average satisfies $|\sum_{i=0}^{0} \phi(\sigma^i x)| / 1 = 3/4 \le 1 = 1^{-(0.5 - \delta)}$, whereas the $2$-term sum gives $|\sum_{i=0}^{1} \phi(\sigma^i x)| / 1 = 3/2 > 1 = 1^{-(0.5 - \delta)}$ (`erratum_largenumber_index_false`).
   - **Formalization**: `slln_almost_everywhere` proves the bound for the $n$-term Birkhoff average $\frac{1}{n}\sum_{i=0}^{n-1} \phi(\sigma^i x)$ for all $n \ge \max(1, N_{x,\delta})$.
2. **Outer index $N \ge 0$ vs. $N \ge 1$ in $\|N_{x,\delta}\|_1$**:
   - **Preprint statement**: Theorem 2.4 (line 274) defines $N_{x,\delta} := \sum_{N \ge 0} \mathbbm{1}_{\bigcup_{n \ge N} \dots}$ starting at $N = 0$ and bounds $\|N_{x,\delta}\|_1$ with prefactor $2$.
   - **Note**: Interchanging summation in lines 416–417 gives $\sum_{N \ge 0} \sum_{n \ge N} f(n) = \sum_{n \ge 1} (n + 1) f(n) \le 2 \sum_{n \ge 1} n f(n)$, whereas starting at $N = 1$ gives $\sum_{n \ge 1} n f(n)$ (`erratum_largenumber_zero_index_sum`).
   - **Formalization**: `lintegral_sllnExceedanceCountPos_le` establishes the prefactor-$2$ bound for `sllnExceedanceCountPos` ($N \ge 1$), and `lintegral_sllnExceedanceCount_le` establishes the prefactor-$4$ bound for `sllnExceedanceCount` ($N \ge 0$).

### 3. Section 4 Coupled Cat-Map Example (Section 4 Example, lines 425–447)

1. **Exact contraction rate $\theta_d$ and unstable log-determinant $C_{p,d}$ (line 428)**:
   - **Preprint statement**: After computing the exact eigenvalues $[(9 + 6\cos(2\pi j/d)) \pm \sqrt{(9 + 6\cos(2\pi j/d))^2 - 4}]/2$ ($j = 1, \dots, d$) of $f_d = A_d B_d A_d$, line 428 writes $\theta = (9 - \sqrt{77})/2$ and $\|\phi_p\| = d \ln\frac{15 + \sqrt{221}}{2}$.
   - **Note**: Since $\theta = \lambda_d^{-1}$ is the reciprocal of the *smallest* unstable eigenvalue over $j \in \{1, \dots, d\}$, evaluating at $\cos(2\pi j/d) = 0$ does not match $\lambda_d^{-1}$ for any $d \ge 1$: for $d = 1$, $\theta_1 = (15 - \sqrt{221})/2 < (9 - \sqrt{77})/2$, while for every $d \ge 2$, taking $j = \lfloor d/2 \rfloor$ gives $\cos(2\pi j/d) \le -1/2 < 0$ and $\theta_d > (9 - \sqrt{77})/2$ (e.g. $\theta_3 = 3 - 2\sqrt{2}$ at $d = 3$). Proved for all $d \ge 1$ in `vempalaTrueTheta_ne_paperTheta`. Similarly, $\sum_{j=1}^d \ln \lambda_+(d, j) \le d \ln\frac{15 + \sqrt{221}}{2}$ (`vempalaUnstableLogDet_le`) holds with strict inequality for every $d \ge 2$ (`vempalaUnstableLogDet_lt`).
2. **Numerical evaluation at $d = 3$ (lines 438–445)**:
   - **Preprint statement**: Line 438 sets $z_0 = 1.00000000083$ for $d = 3$; lines 440–445 deduce numerical constants $357.15265 \times 10^{56}$, $5.76388936 \times 10^{-16}$, and $5.9800357 \times 10^{-30}$, and line 445 writes $\exp(u \times 5.76388936 \times 10^{-16} / \|\phi\|)$ in $\|N_{x,\delta}\|_1$.
   - **Note**: The upper bound $\big(\frac{a + \varepsilon/2}{a}\big)^U$ at $d = 3$ is approximately $1 + 8.34 \times 10^{-11}$, so $z_0 = 1 + 8.3 \times 10^{-10}$ (missing one zero after the decimal point) exceeds `mixingUpperBoundZ0` (`erratum_vempala_d3_z0_exceeds_upper_bound`), whereas $z_0 = 1 + 8.3 \times 10^{-11}$ is admissible (`vempala_d3_z0_mem_Ioo`). Additionally, the numerical constants in lines 440–445 omit one factor of $(1 - z_0^{-0.5}) \approx \ln\sqrt{z_0}$ when evaluating $D = (1 - z_0^{-0.5})(1 - a - \varepsilon)\ln\sqrt{z_0}$, line 440 omits the two exponentially decaying terms in $n$ from $C_{t,n}$, and line 445 carries a typographical $u$ in the prefactor exponential of $\|N_{x,\delta}\|_1$.

## Source & Attribution

- **Title**: *Estimates of constants in the limit theorems for chaotic dynamical systems*
- **Author(s)**: Leonid A. Bunimovich, Yaofeng Su
- **Copyright**: Copyright © 2023 Leonid A. Bunimovich, Yaofeng Su (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.15057 (`arXiv:2306.15057v1`); arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All definitions (Definition 1), main theorems (Theorems 2.1–2.4: exponential correlation decay, quantitative Central Limit Theorem, quantitative Large Deviations Principle, quantitative Strong Law of Large Numbers), intermediate estimates `(3.1)`–`(3.5)`, and Section 4 applications to hyperbolic linear toral automorphisms and Vempala's coupled cat-map family $f_d = A_d B_d A_d \in \mathrm{SL}(2d, \mathbb{Z})$ are formalized. Minor statement discrepancies in the preprint are documented with compiling counterexamples in `## Formalization Notes`.

## Module Structure (`Papers.arxiv_2306_15057`)

| Module | Source correspondence (`template.tex`, `arXiv:2306.15057v1`) | Main formalized declarations |
|:--- |:--- |:--- |
| [`ShiftTransfer.lean`](Papers/arxiv_2306_15057/ShiftTransfer.lean) | Section 2 Definition 1 (lines 215–232), Theorem 2.1 (lines 243–249), Section 3 (lines 279–302) | `ShiftSpace`, `leftShift`, `shiftDist`, `transferOp`, `IsNormalizedPotential`, `IsEquilibriumState`, `equilibriumMeasure`, `existsUnique_equilibriumState`, `correlation_decay_error_le`, `correlation_decay_error_shiftLipNorm_le` |
| [`MartingaleCoboundary.lean`](Papers/arxiv_2306_15057/MartingaleCoboundary.lean) | Section 2 Theorem 2.2 (line 252), Section 3 equations `(3.1)`–`(3.5)` (lines 305–342) | `coboundaryH`, `revMartingaleDiff`, `fwdFiltration`, `fwdMartingale`, `martingale_fwdMartingale`, `abs_coboundaryH_le`, `abs_revMartingaleDiff_le`, `revMartingaleDiff_sub_le_lipschitz`, `asymptoticVar`, `abs_birkhoff_sq_div_sub_asymptoticVar_le`, `abs_revMartingaleDiff_sq_div_sub_asymptoticVar_le` |
| [`CentralLimitBlocks.lean`](Papers/arxiv_2306_15057/CentralLimitBlocks.lean) | Section 3 Proof of Theorem 2.2 (lines 346–391) | `norm_cexp_I_mul_sub_quadratic_le`, `integral_finset_sum_revMartingaleDiff_sq`, `integral_Ico_revMartingaleDiff_abs_pow_three_le`, `integral_abs_condExp_revMartingaleDiff_sq_le`, `condExp_block_sq_sub_ae_eq` |
| [`CentralLimitTheorem.lean`](Papers/arxiv_2306_15057/CentralLimitTheorem.lean) | Section 2 Theorem 2.2 (lines 251–257), Section 3 (lines 346–391) | `cltErrorBound`, `cltFullErrorBound`, `cltAllTErrorBound`, `clt_characteristic_error_all_t_le`, `clt_characteristic_error_full_le`, `clt_characteristic_error_le` |
| [`LargeDeviationsLLN.lean`](Papers/arxiv_2306_15057/LargeDeviationsLLN.lean) | Section 2 Theorems 2.3 & 2.4 (lines 259–276), Section 3 (lines 393–419) | `condExp_exp_mul_le`, `azuma_hoeffding_fwdMartingale`, `ldpErrorBound`, `large_deviation_estimate_le`, `sllnExceedanceCount`, `sllnExceedanceCountPos`, `lintegral_sllnExceedanceCountPos_le`, `lintegral_sllnExceedanceCount_le`, `slln_almost_everywhere` |
| [`ToralSpectrum.lean`](Papers/arxiv_2306_15057/ToralSpectrum.lean) | Section 4 (Applications, lines 421–429) | `torusAutomorphism`, `measurePreserving_torusAutomorphism`, `vempalaMatrix`, `vempalaSL`, `vempalaToralAuto`, `charpoly_vempalaMatrix`, `spectrum_vempalaMatrix`, `vempalaTrueTheta`, `vempalaUnstableLogDet`, `vempalaTrueTheta_ne_paperTheta` |
| [`ToralApplications.lean`](Papers/arxiv_2306_15057/ToralApplications.lean) | Section 4 (Applications and Section 4 Example, lines 421–447) | `toral_clt_characteristic_error_le`, `toral_large_deviation_estimate_le`, `toral_slln_almost_everywhere`, `vempala_clt_characteristic_error_le`, `vempala_large_deviation_estimate_le`, `vempala_slln_almost_everywhere`, `vempala_d3_epsilon_mem_Ioo`, `vempala_d3_z0_mem_Ioo` |
