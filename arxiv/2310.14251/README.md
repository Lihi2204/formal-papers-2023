# FAS-assisted NOMA Short-Packet Communication Systems (`arXiv:2310.14251v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the analytical results in *FAS-assisted NOMA Short-Packet Communication Systems* (`arXiv:2310.14251v1`, `CL2023-FAS-URLLC-v2.tex`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source `CL2023-FAS-URLLC-v2.tex` (`arXiv:2310.14251v1`, *FAS-assisted NOMA Short-Packet Communication Systems* by Jianchao Zheng, Tuo Wu, Xiazhi Lai, Cunhua Pan, Maged Elkashlan, and Kai-Kit Wong) under the paper's standing assumptions, together with the adjusted formulations formalized in `Papers/arxiv_2310_14251/` and compiling counterexamples in [`Papers/arxiv_2310_14251/Counterexamples.lean`](Papers/arxiv_2310_14251/Counterexamples.lean).

---

### 1. Strict Inequality in Index Recovery (Section III, Lemma 1, line 195)

- **Source statement (`arXiv:2310.14251v1`, Section III, Lemma 1):** Given $t = n + (m - 1)N - \frac{m(m+1)}{2}$ with $1 \le m < n \le N$, the text states that $m$ is the minimal integer $m'$ satisfying $\sum_{i=1}^{m'} (N - i) > t$, and $n = t - (m - 1)N + \frac{m(m+1)}{2}$.
- **Counterexample (`counterexample_strict_index_recovery`):** Take $N = 3$ and $(m, n) = (1, 3)$, so $t = 3 + 0 - 1 = 2$. At $m' = 1$, $\sum_{i=1}^{1} (3 - i) = 2 \not> 2$, so the minimal $m'$ satisfying $\sum_{i=1}^{m'} (3 - i) > 2$ is $m = 2$, which gives $n = 2 - 3 + 3 = 2$, violating $m < n$.
- **Repair:** Replace the strict inequality $\sum_{i=1}^{m'} (N - i) > t$ with the weak inequality $\sum_{i=1}^{m'} (N - i) \ge t$ (`indexToPair1`, `indexToPair1_pairToIndex1`, and `pairToIndex1_indexToPair1` in `CorrelatedRayleighSeries.lean`), which yields `(1, 3)` for $N = 3, t = 2$.

### 2. Missing Exponent $s_t^*$ on $\det(\mathbf{J})$ in $P_t$ (Section III, Lemma 1, Eq. (20), and Appendix A, Eq. (39))

- **Source statement (`arXiv:2310.14251v1`, Section III, Eq. (20) & Appendix A, Eq. (39)):** With $D = \det(\mathbf{J})$ and cofactor matrix $\mathbf{K} = \operatorname{adj}(\mathbf{J})$, the text defines $P_t = \frac{(-K_{m,n})^{s_t^*}}{s_t^*! D}$.
- **Counterexample (`counterexample_pairFactor_det_power`):** For $N = 2$ ($T = 1$), $s_1^* = 2$, and any $2 \times 2$ matrix $\mathbf{J}$ with $\det(\mathbf{J}) \notin \{0, 1\}$ and $K_{0,1} \ne 0$, $\frac{(-K_{0,1})^2}{2!\det(\mathbf{J})} \ne \frac{(-K_{0,1})^2}{2!\det(\mathbf{J})^2}$.
- **Repair:** Raise $D = \det(\mathbf{J})$ to the $s_t^*$-th power in the denominator, $P_t = \frac{(-K_{m,n})^{s_t^*}}{s_t^*! \det(\mathbf{J})^{s_t^*}}$ (`cdfPairFactor` in `CorrelatedRayleighSeries.lean`), matching the $s_t^*$-th power of the off-diagonal entry $\frac{K_{m,n}}{\det(\mathbf{J})}$ of $\mathbf{J}^{-1}$ in the Taylor expansion of the complex Gaussian quadratic form.

### 3. Spurious Prefactor $(1/2)^{\sum_{t=1}^T s_t^*}$ in $g(\mathbf{s}^*)$ (Section III, Lemma 1, Eq. (21))

- **Source statement (`arXiv:2310.14251v1`, Section III, Eq. (21)):** The text writes
  $$g(\mathbf{s}^*) = \frac{1}{2}^{\sum_{t=1}^T s_t^*} \sum_{\mathbf{v} \in \mathcal{V}} \left[\prod_{t=1}^T \binom{s_t^*}{v_t}\right] (2\pi)^N \prod_{i=1}^N \mathbf{1}_{\{\Delta_i = 0\}}.$$
- **Counterexample (`counterexample_phaseIntegralFactor_half_power`):** For $N = 2$ ($T = 1$) and $s_1^* = 2$, the phase integral $\int_0^{2\pi}\int_0^{2\pi} (2\cos(\theta_1 - \theta_2))^2\,d\theta_1\,d\theta_2 = \int_0^{2\pi}\int_0^{2\pi} (e^{i(\theta_1-\theta_2)} + e^{-i(\theta_1-\theta_2)})^2\,d\theta_1\,d\theta_2$ equals $\binom{2}{1}(2\pi)^2 = 8\pi^2$, whereas multiplying by $(1/2)^{s_1^*} = 1/4$ gives $2\pi^2 \ne 8\pi^2$. (The factor of $2$ in $2\cos(\theta_m - \theta_n)$ comes from the two conjugate off-diagonal terms $(m, n)$ and $(n, m)$ in $\mathbf{z}^H \mathbf{J}^{-1} \mathbf{z}$ and is already accounted for by $(e^{i(\theta_m-\theta_n)} + e^{-i(\theta_m-\theta_n)})^{s_t^*}$.)
- **Repair:** Remove the spurious $(1/2)^{\sum_{t=1}^T s_t^*}$ factor in `phaseIntegralFactor` (`CorrelatedRayleighSeries.lean` and `CorrelatedRayleighCDF.lean`).

### 4. Innermost Nested Summation Upper Bound $\sum_{s_T=0}^{s_T}$ vs. $\sum_{s_T=0}^{s_{T-1}}$ (Section III, Eq. (20), and Appendix A, Eq. (39))

- **Source statement (`arXiv:2310.14251v1`, Section III, Eqs. (20), (24), (25), (28), (31), (33), and Appendix A, Eq. (39)):** The nested summation is written $\sum_{s_1=0}^{s_0} \cdots \sum_{s_T=0}^{s_T}$ with the innermost upper limit printed as $s_T$ rather than $s_{T-1}$.
- **Counterexample (`counterexample_nested_sum_upper_bound`):** For $T = 2$ ($N = 3$ ports) and $s_0 = 1$, replacing the inner upper bound $s_1$ by $s_0$ admits $(s_1, s_2) = (0, 1)$, for which $s_1^* = s_1 - s_2 = -1 < 0$.
- **Repair:** Use the monotone triangular upper bounds $\sum_{s_1=0}^{s_0} \sum_{s_2=0}^{s_1} \cdots \sum_{s_T=0}^{s_{T-1}}$ (`nestedMonotoneSum` in `CorrelatedRayleighSeries.lean`), maintaining $s_0 \ge s_1 \ge \cdots \ge s_T \ge s_{T+1} = 0$ and $s_t^* = s_t - s_{t+1} \ge 0$.

### 5. Spurious Factor of $1/2$ in the Midpoint Quadrature Formula (Section IV, Eq. (35))

- **Source statement (`arXiv:2310.14251v1`, Section IV, Eq. (35)):** The text writes $\int_a^b f(\tau)\,d\tau = \frac{b - a}{2} f\!\left(\frac{b + a}{2}\right)$ instead of $(b - a) f\!\left(\frac{b + a}{2}\right)$ (although Eqs. (36)–(38) subsequently use the exact interval width $u - v = (\delta\sqrt{L})^{-1}$ without the extra $1/2$).
- **Counterexample (`counterexample_midpoint_half_factor`):** For $f(\tau) = 1$ on $[0, 2]$, $\int_0^2 1\,d\tau = 2$, whereas $\frac{2 - 0}{2} f(1) = 1 \ne 2$.
- **Repair:** Use the standard midpoint rule $(b - a) f\!\left(\frac{b + a}{2}\right)$ (`Asymptotics.lean`).

### 6. Per-Node Clamping vs. Global Collapse to $1$ in Gauss–Chebyshev Quadrature (Section III, Eqs. (28)–(29) and (33))

- **Source statement (`arXiv:2310.14251v1`, Section III, Eqs. (28)–(29) and (33)):** After substituting the piecewise CDF $F_{\gamma_{ce}}(\tau)$ (which equals $1$ for $\tau \ge \alpha_e / \alpha_c$) into the integral $\delta_{N_e, L}\sqrt{L} \int_{v_{N_e, L}}^{u_{N_e, L}} F_{\gamma_{ce}}(\tau)\,d\tau$, Eq. (28) applies the series formula "for $y_{pe} \le \frac{\alpha_e}{\alpha_c}$; otherwise, $\mathbb{E}[\epsilon_{ce}] = 1$" (and analogously for $\mathbb{E}[\epsilon_e]$ in Eq. (33)).
- **Counterexample (`counterexample_quadrature_branch_threshold`):** Whenever $v_{N_e, L} < \alpha_e / \alpha_c < u_{N_e, L}$, quadrature nodes $y_{pe} < \alpha_e / \alpha_c$ contribute $F_{\gamma_{ce}}(y_{pe}) < 1$ while nodes $y_{pe} \ge \alpha_e / \alpha_c$ contribute $1$; setting the entire average BLER to $1$ whenever a single node exceeds $\alpha_e / \alpha_c$ overestimates the linear-approximation integral $\delta_{N_e, L}\sqrt{L} \int_{v_{N_e, L}}^{u_{N_e, L}} F_{\gamma_{ce}}(\tau)\,d\tau < 1$.
- **Repair:** Evaluate the integrand per node as $F_{\gamma_{ce}}(y_{pe})$ when $y_{pe} < \alpha_e / \alpha_c$ and $1$ when $y_{pe} \ge \alpha_e / \alpha_c$ (`AverageBLER.lean`), matching Eqs. (27) and (32).

### 7. Boundary Inequality $\beta_{N_e, L} \le \alpha_e / \alpha_c$ vs. Strict $\beta_{N_e, L} < \alpha_e / \alpha_c$ in High-SNR Asymptotic BLER (Section IV, Eqs. (37)–(38))

- **Source statement (`arXiv:2310.14251v1`, Section IV, Eqs. (37)–(38)):** The high-SNR asymptotic expressions for $\mathbb{E}[\epsilon_{ce}]$ and $\mathbb{E}[\epsilon_e]$ apply the formula $\frac{1}{D}\left(\frac{d^a \beta_{N_e, L}}{\alpha_e \rho - \alpha_c \rho \beta_{N_e, L}}\right)^N$ "for $\beta_{N_e, L} \le \frac{\alpha_e}{\alpha_c}$; otherwise, $\mathbb{E}[\epsilon_{ce}] = 1$ and $\mathbb{E}[\epsilon_e] = 1$."
- **Boundary singularity:** At $\beta_{N_e, L} = \alpha_e / \alpha_c$, the denominator $\alpha_e \rho - \alpha_c \rho \beta_{N_e, L}$ vanishes, producing division by zero (consistent with the SINR ceiling $\gamma_{ce}, \gamma_e < \alpha_e / \alpha_c$, at which $F_{\gamma_{ce}}(\alpha_e / \alpha_c) = 1$).
- **Repair:** Tighten the condition in `asympBLERCE` (and `asympBLERE`) in `Asymptotics.lean` to the strict inequality `blerBeta Ne L < αe / αc`, returning $1$ whenever $\beta_{N_e, L} \ge \alpha_e / \alpha_c$.

---

*Note on minor typographical notation slips:* In `CL2023-FAS-URLLC-v2.tex`, Eqs. (27) and (32) print $\sqrt{m}$ for the blocklength factor $\sqrt{L}$ from Eq. (19), line 132 prints $y_e$ for $y^{(e)}_n$, Eq. (26) (lines 225–226) omits underscores in $K_{n,n}$ and $\bar{s}_n$, and line 257 writes "Substituting (28) into (29)" for "(31) into (32)". All equations are formalized with their intended variables.

## Source & Attribution

- **Title**: *FAS-assisted NOMA Short-Packet Communication Systems*
- **Author(s)**: Jianchao Zheng, Tuo Wu, Xiazhi Lai, Cunhua Pan, Maged Elkashlan, Kai-Kit Wong
- **Copyright**: Copyright © 2023 Jianchao Zheng, Tuo Wu, Xiazhi Lai, Cunhua Pan, Maged Elkashlan, Kai-Kit Wong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.14251 (`arXiv:2310.14251v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all analytical definitions, lemmas, approximations, convergence theorems, asymptotic derivations, and diversity-order results in Sections 2–4, Remark 1, and Appendix A of `arXiv:2310.14251v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Jakes Spatial Correlation & Spectral Channel Synthesis ([`JakesModel.lean`](Papers/arxiv_2310_14251/JakesModel.lean))**:
   Defines the Jakes correlation matrix $\mathbf{J}$ (`jakesCorrelationMatrix`, Eqs. (1)–(2)), proves symmetry, positive semidefiniteness via the Jacobi–Anger integral representation, strict positive definiteness and determinant positivity for $\sigma \ne 0$, $W > 0$, $N \ge 1$, and establishes the spectral channel synthesis law $g \sim \mathcal{CN}(0, \mathbf{J})$ from standard proper complex Gaussian innovations $\omega \sim \mathcal{CN}(0, \mathbf{I}_N)$ (Eqs. (3)–(4)).
2. **FAS-Assisted NOMA System Model & Polyanskiy BLER ([`SystemModel.lean`](Papers/arxiv_2310_14251/SystemModel.lean))**:
   Formalizes dynamic optimal port selection $|g_{\mathrm{FAS}}| = \max_n |g_n|$ (Eqs. (7)–(8)), baseband received signals (Eqs. (5)–(6)), instantaneous SINRs/SNRs $\gamma_{ce}$, $\gamma_{cc}$, $\gamma_e$ (Eqs. (9), (11), (14)), Polyanskiy finite-blocklength BLER $\Psi(\gamma, N_b, L)$ (Eqs. (10), (12), (15)), and central-user (CU) total BLER $\epsilon_c = \epsilon_{ce} + (1 - \epsilon_{ce})\epsilon_{cc}$ (Eq. (13)), together with strict antitonicity on $(0, \infty)$ and high/low-SNR limits.
3. **Linear-Ramp BLER Approximation & Integral Identities ([`LinearBLERApprox.lean`](Papers/arxiv_2310_14251/LinearBLERApprox.lean))**:
   Formalizes the piecewise-linear ramp approximation $\Psi_{\mathrm{lin}}(\gamma; N_b, L)$ (Eq. (18)), proves exact value and tangent-derivative matching at $\gamma = \beta_{N_b, L}$, derives the exact Fubini integral representation $\delta_{N_b, L}\sqrt{L}\int_{v_{N_b, L}}^{u_{N_b, L}} F_\gamma(\tau)\,d\tau$ (Eqs. (19), (27), (32)), and proves the CU average BLER identity (Eq. (16)) and two-sided bounds $\max(\mathbb{E}[\epsilon_{cc}], \mathbb{E}[\epsilon_{ce}]) \le \mathbb{E}[\epsilon_c] \le \mathbb{E}[\epsilon_{cc}] + \mathbb{E}[\epsilon_{ce}]$ (Eq. (30)).
4. **Multivariate Correlated Rayleigh Joint CDF Series ([`CorrelatedRayleighSeries.lean`](Papers/arxiv_2310_14251/CorrelatedRayleighSeries.lean), [`CorrelatedRayleighCDF.lean`](Papers/arxiv_2310_14251/CorrelatedRayleighCDF.lean))**:
   Formalizes the pair-index bijections between $\{(m, n) \mid 1 \le m < n \le N\}$ and $\{1, \dots, N(N-1)/2\}$, the phase-orthogonality factor, and the finite triangular partial sums, proving unconditional `HasSum` and partial-sum convergence to the multivariate correlated Rayleigh joint CDF $\Pr(|g_1| < r_1, \dots, |g_N| < r_N)$ (Lemma 1, Eqs. (20)–(23), and Appendix A, Eq. (39)).
5. **Induced CDFs & Gauss–Chebyshev Quadrature ([`AverageBLER.lean`](Papers/arxiv_2310_14251/AverageBLER.lean))**:
   Specializes the joint Rayleigh series to $F_{\gamma_{cc}}(\tau)$, $F_{\gamma_{ce}}(\tau)$, and $F_{\gamma_e}(\tau)$ (Eqs. (20), (25), (31), and Appendix A, Eqs. (40)–(41)), formalizes the $U_p$-point Gauss–Chebyshev quadrature approximations (Eqs. (24), (28)–(29), (33)), proves polynomial exactness up to degree $2U_p - 1$, and proves convergence as $U_p \to \infty$ to the exact linear-ramp average BLERs.
6. **High-SNR Asymptotic Analysis & Diversity Order $N$ ([`Asymptotics.lean`](Papers/arxiv_2310_14251/Asymptotics.lean))**:
   Proves the high-SNR FAS gain CDF asymptotic $F_{|g_{\mathrm{FAS}}|}(x) = x^{2N}/\det(\mathbf{J}) + o(x^{2N})$ (Eq. (34)), formalizes the midpoint quadrature rule (Eq. (35)) and high-SNR asymptotic BLER formulas (Eqs. (36)–(38)), proves the exact $\rho^N$-scaled high-SNR limits for $\overline{\epsilon}_{cc,\mathrm{lin}}(\rho)$, $\overline{\epsilon}_{ce,\mathrm{lin}}(\rho)$, and $\overline{\epsilon}_{e,\mathrm{lin}}(\rho)$, and proves that the diversity order equals $N$ (Remark 1), together with the interference-limited error floor when $\alpha_e / \alpha_c \le v_{N_e, L}$.
7. **Source Discrepancies & Joint Non-Vacuity ([`Counterexamples.lean`](Papers/arxiv_2310_14251/Counterexamples.lean), `## Formalization Notes`, [`NonVacuity.lean`](Papers/arxiv_2310_14251/NonVacuity.lean))**:
   Provides compiling counterexamples on genuine Jakes/FAS carriers for six mathematical discrepancies in the source formulas (plus documentation of the strict-inequality boundary repair in `asympBLERCE`) and verifies joint satisfiability of all main hypotheses on the Section 5 system parameters. Monte Carlo simulation curves in Section 5 (Figs. 1a–1b) are empirical numerical plots rather than mathematical theorems and are not formalized.
