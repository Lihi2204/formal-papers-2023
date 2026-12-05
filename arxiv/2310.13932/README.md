# Trajectory and Power Design for Aerial Multi-User Covert Communications

## Formalization Notes

The notes below record three mathematical discrepancies identified during the Lean 4 formalization of Hongjiang Lei, Jiacheng Jiang, Imran Shafique Ansari, Gaofeng Pan, and Mohamed-Slim Alouini, *"Trajectory and Power Design for Aerial Multi-User Covert Communications"* (`arXiv:2310.13932v1`), together with compiling Lean counterexamples and amended statements.

---

### 1. Multi-Antenna LRT Scale Factor $\kappa_j$ and Closed-Form DEP (Section IV, Eqs. (51)–(54))

- **Source location**: `arXiv:2310.13932v1`, Section IV, text following Eq. (50) and Eqs. (51)–(54).
- **Note**:
  1. For $\mathbf{Y}_{W_m}(n) = [\mathbf{y}_{W_m}^1(n), \dots, \mathbf{y}_{W_m}^I(n)] \in \mathbb{C}^{K \times I}$ with independent columns $\mathbf{y}_{W_m}^i(n) \sim \mathcal{CN}(\mathbf{0}, \mathbf{K}_j(n))$ where $\mathbf{K}_j(n) = \sigma^2 \mathbf{I}_K + v_j \mathbf{1}_K \mathbf{1}_K^T$ ($v_0 = P_J |h_{JW_m}(n)|^2$, $v_1 = v_0 + P_S(n)|h_{SW_m}(n)|^2$), the inner product $\mathbf{h}_{JW_m}^H(n)\mathbf{y}_{W_m}^i(n)$ has complex variance
     $$\mathbf{h}_{JW_m}^H(n)\mathbf{K}_j(n)\mathbf{h}_{JW_m}(n) = (\sigma^2 + K v_j)\|\mathbf{h}_{JW_m}(n)\|^2,$$
     and similarly $\mathbf{g}_m^H(n)\mathbf{K}_j(n)\mathbf{g}_m(n) = (\sigma^2 + K v_j)\|\mathbf{g}_m(n)\|^2$. The preprint instead writes $\det(\mathbf{K}_j(n))\|\mathbf{h}_{JW_m}(n)\|^2$ and $\det(\mathbf{K}_j(n))\|\mathbf{g}_m(n)\|^2$, introducing an extraneous factor $\sigma^{2(K-1)}$ from $\det(\mathbf{K}_j(n)) = (\sigma^2 + K v_j)\sigma^{2(K-1)}$ whenever $K > 1$.
  2. For a circularly-symmetric complex Gaussian scalar $Z \sim \mathcal{CN}(0, w)$, $|Z|^2 = (\mathrm{Re}\,Z)^2 + (\mathrm{Im}\,Z)^2 \sim \frac{w}{2}\chi^2_2$ (as correctly used in Section II-B, text preceding Eq. (15), $E_m(n) \sim \frac{\sigma_j^2}{2}\chi$). In Section IV, Eq. (51) writes $\Omega_m(n) \sim \kappa_j \chi$ without the factor $1/2$, and Eqs. (52)–(54) evaluate the regularized lower incomplete gamma function at $\lambda / \kappa_j$ rather than $\lambda / (2\kappa_j^{\mathrm{true}})$.
  - Combining (1) and (2), the preprint's coefficient $\kappa_j^{\mathrm{paper}}$ satisfies
    $$\kappa_j^{\mathrm{paper}} = 2 \sigma^{2(K-1)} \kappa_j^{\mathrm{true}}, \qquad \kappa_j^{\mathrm{true}} = \frac{K(v_1 - v_0)(\sigma^2 + K v_j)}{2(\sigma^2 + K v_1)(\sigma^2 + K v_0)}.$$
    At $\sigma^2 = 1$, the missing factor $1/2$ in $\kappa_j^{\mathrm{paper}}$ and the missing factor $2$ in $\lambda / \kappa_j^{\mathrm{paper}}$ cancel in the ratio $\lambda / \kappa_j^{\mathrm{paper}}$, whereas for $\sigma^2 \neq 1$ and $K > 1$ the resulting DEP expression Eq. (54) differs from the true LRT DEP $\xi_m(n)$.
  - Importantly, the subsequent Pinsker lower bound Eq. (55) and KL-divergence formula Lemma 2 (Eq. (57), ) apply directly to the exact LRT DEP $\xi_m(n)$ and remain completely valid.
- **Lean counterexamples & amended theorems** ([`MultiAntennaDetection.lean`](Papers/arxiv_2310_13932/MultiAntennaDetection.lean)):
  - `paperKappa_eq_two_mul_pow_mul_trueKappa`: proves $\kappa_j^{\mathrm{paper}} = 2 \sigma^{2(K-1)} \kappa_j^{\mathrm{true}}$.
  - `erratum1_kappa_counterexample`: proves `paperKappa 2 1 1 2 1 ≠ trueKappa 2 1 1 2 1` (`2/3 ≠ 1/3`).
  - `erratum1_multiAntennaDep_counterexample`: exhibits an admissible configuration with $I = 1, K = 2, \sigma^2 = 1/2, P_J = 1/4, P_S = 1/2, h_{JW} = 1, h_{SW} = 1$ ($v_0 = 1/4, v_1 = 3/4$), proving `paperMultiAntennaDep 1 2 (1/2) (1/4) (3/4) ≠ multiAntennaDep 1 2 (1/2) (1/4) (3/4)` (`13/16 ≠ 3/4`).
  - `map_omegaStat_multiAntennaObsMeasure` and `multiAntennaDep_eq`: prove the exact scaled chi-squared law of $\Omega_m(n)$ and the exact multi-antenna DEP
    $$\xi_m(n) = 1 + P\!\left(I, \frac{\lambda}{2\kappa_1^{\mathrm{true}}}\right) - P\!\left(I, \frac{\lambda}{2\kappa_0^{\mathrm{true}}}\right) = 1 + P\!\left(I, \frac{I\ln(1 + \gamma_{m,2}(n))}{\gamma_{m,2}(n)}\right) - P\!\left(I, \frac{I(1 + \gamma_{m,2}(n))\ln(1 + \gamma_{m,2}(n))}{\gamma_{m,2}(n)}\right).$$

---

### 2. Sign of the Lower Integration Limit in the Proof of Lemma 1 (Section III-A, Proof of Lemma 1)

- **Source location**: `arXiv:2310.13932v1`, Section III-A, Proof of Lemma 1, sentence following Eq. (23).
- **Note**: In showing that $\xi_m(n) = 1 - \frac{1}{\Gamma(I)}\int_{u(\gamma)}^{v(\gamma)} t^{I-1} e^{-t}\,dt$ is monotonically decreasing in $\gamma = \gamma_{m,1}(n) > 0$, where $u(\gamma) = \frac{I\ln(1+\gamma)}{\gamma}$ and $v(\gamma) = \frac{I(1+\gamma)\ln(1+\gamma)}{\gamma}$, the proof writes
  $$\frac{I\ln(1 + \gamma_{m,1}(n))}{\gamma_{m,1}(n)} \le 0 \quad \text{and} \quad \frac{I(1 + \gamma_{m,1}(n))\ln(1 + \gamma_{m,1}(n))}{\gamma_{m,1}(n)} \ge 0$$
  and infers from these inequalities that the two limits are decreasing and increasing in $\gamma_{m,1}(n) > 0$. In fact, for $I \ge 1$ and $\gamma > 0$, $\ln(1 + \gamma) > 0$, so the lower limit $u(\gamma) = \frac{I\ln(1+\gamma)}{\gamma}$ is strictly positive (not $\le 0$). What is nonpositive (in fact strictly negative) is its *derivative*
  $$u'(\gamma) = \frac{I\left(\frac{\gamma}{1 + \gamma} - \ln(1 + \gamma)\right)}{\gamma^2} < 0,$$
  while $v'(\gamma) = \frac{I(\gamma - \ln(1+\gamma))}{\gamma^2} > 0$, which yields $\frac{d}{d\gamma}\xi_m(n) < 0$.
- **Lean counterexample & amended theorems** ([`SingleAntennaDetection.lean`](Papers/arxiv_2310_13932/SingleAntennaDetection.lean)):
  - `erratum2_lower_limit_pos` and `erratum2_counterexample`: prove $0 < I\ln(1 + \gamma)/\gamma$ for all $I \ge 1, \gamma > 0$, and refute $\forall I \ge 1,\, \forall \gamma > 0,\, I\ln(1+\gamma)/\gamma \le 0$ at $I = 1, \gamma = 1$ ($\ln 2 > 0$).
  - `erratum2_deriv_lower_limit_neg`, `hasDerivAt_singleAntennaDepOfSinr`, and `strictAntiOn_singleAntennaDepOfSinr`: establish the exact negative derivative of $u(\gamma)$ and of $\xi(\gamma)$, proving strict antitonicity of the single-antenna DEP on $[0, \infty)$ (Lemma 1).

---

### 3. Omitted Prefactors in Intermediate Appendix A Displays (Appendix A, Proof of Lemma 2)

- **Source location**: `arXiv:2310.13932v1`, Appendix A (Proof of Lemma 2), Eqs. (62) and (73) ( and ).
- **Note**: Eq. (61) correctly writes
  $$\mathbb{D}(P_0^I \| P_1^I) = I\,\mathbb{D}(P_0 \| P_1) = 2I \int_{\mathbf{x} \in \mathbb{R}^K} f_0(\mathbf{x})\ln\left(\frac{f_0(\mathbf{x})}{f_1(\mathbf{x})}\right)d\mathbf{x},$$
  where $f_j$ is the real $K$-dimensional Gaussian density with covariance $\mathbf{D}_j(n) = \frac{1}{2}\mathbf{K}_j(n)$ (so each complex observation in $\mathbb{C}^K$ corresponds to two independent real $K$-vectors with covariance $\mathbf{D}_j(n)$, and $\int_{\mathbf{x}\in\mathbb{R}^K} f_0(\mathbf{x})\ln(f_0(\mathbf{x})/f_1(\mathbf{x}))\,d\mathbf{x} = \frac{1}{2}\mathbb{D}(P_0 \| P_1)$). However:
  1. When expanding $2I \int_{\mathbf{x}\in\mathbb{R}^K} f_0(\mathbf{x})\ln(f_0(\mathbf{x})/f_1(\mathbf{x}))\,d\mathbf{x}$, the factor $2$ cancels the factor $\frac{1}{2}$ inside $\ln(f_0(\mathbf{x})/f_1(\mathbf{x}))$, so the three integrals $D_1, D_2, D_3$ defined in Eq. (62) satisfy $D_1 + D_2 + D_3 = \mathbb{D}(P_0 \| P_1)$; Eq. (62) omits the remaining factor $I$ and writes $\mathbb{D}(P_0^I \| P_1^I) = D_1 + D_2 + D_3$.
  2. The first equality of Eq. (73) writes $\mathbb{D}(P_0^I \| P_1^I) = \ln(1 + \gamma_{m,2}(n)) + \frac{1}{1 + \gamma_{m,2}(n)} - 1$, omitting the factor $I$ before restoring $I$ in the second equality of Eq. (73) to obtain the exact statement of Lemma 2 (Eq. (57)).
- **Lean counterexample & amended theorems** ([`MultiAntennaDetection.lean`](Papers/arxiv_2310_13932/MultiAntennaDetection.lean)):
  - `erratum3_appendixA_prefactor_counterexample`: proves that for $I = 2, K = 2, \sigma^2 = 1, v_0 = 1, v_1 = 2$ ($\gamma = 2/3$), `appendixADSum (2 / 3) ≠ (klDiv (multiAntennaObsMeasure 2 2 1 1) (multiAntennaObsMeasure 2 2 1 2)).toReal` ($\ln(5/3) - 2/5 \neq 2(\ln(5/3) - 2/5)$).
  - `toReal_klDiv_multiAntennaObsMeasure_eq_mul_appendixADSum` and `toReal_klDiv_multiAntennaObsMeasure`: prove $(\mathbb{D}(P_0^I \| P_1^I)) = I \cdot (D_1 + D_2 + D_3) = I\left(\ln(1 + \gamma_{m,2}(n)) - \frac{\gamma_{m,2}(n)}{1 + \gamma_{m,2}(n)}\right)$, confirming Lemma 2 (Eq. (57)).

## Source & Attribution

- **Title**: *Trajectory and Power Design for Aerial Multi-User Covert Communications*
- **Author(s)**: Hongjiang Lei, Jiacheng Jiang, Imran Shafique Ansari, Gaofeng Pan, Mohamed-Slim Alouini
- **Copyright**: Copyright © 2023 Hongjiang Lei, Jiacheng Jiang, Imran Shafique Ansari, Gaofeng Pan, Mohamed-Slim Alouini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.13932 (`arXiv:2310.13932v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Mathematical Scope

This directory contains a Lean 4 (`v4.36.0`, `module` system) formalization of Hongjiang Lei, Jiacheng Jiang, Imran Shafique Ansari, Gaofeng Pan, and Mohamed-Slim Alouini, *"Trajectory and Power Design for Aerial Multi-User Covert Communications"* (`arXiv:2310.13932v1`). All declarations live in `namespace Papers.arxiv_2310_13932`, are re-exported by [`Papers/arxiv_2310_13932.lean`](Papers/arxiv_2310_13932/), and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without external axiom postulates.

### Formalized Scope vs. Numerical Simulation Scope

- **Fully formalized mathematical model and proofs (Sections II–V and Appendix A)**:
  - Line-of-sight (LoS) air-to-ground (A2G) channels, circular warden location uncertainty disks, worst-case channel-gain bounds, user SINR and average covert rate $R_k(n), \bar{R}_k$, and the non-convex joint trajectory-and-power optimization problem $\mathcal{P}_1$.
  - Circularly-symmetric complex Gaussian signal models (`properComplexGaussianMeasure`) for both single-antenna ($K = 1$) and multi-antenna ($K \ge 1$) wardens, Neyman–Pearson likelihood-ratio test (LRT) optimality, exact chi-squared laws of the detection statistics $E_m(n)$ and $\Omega_m(n)$, closed-form false alarm probability $P_{\mathrm{FA},m}(n)$, miss detection probability $P_{\mathrm{MD},m}(n)$, and detection error probability (DEP) $\xi_m(n)$ via the regularized lower incomplete gamma function.
  - Strict monotonicity of the single-antenna DEP in $\gamma_{m,1}(n)$ (Lemma 1) and unique bisection threshold $\gamma_{\max,1}$; Pinsker's inequality lower bound on the multi-antenna DEP, exact Kullback–Leibler (KL) divergence $\mathbb{D}(P_0^I \| P_1^I) = I(\ln(1 + \gamma_{m,2}(n)) - \gamma_{m,2}(n)/(1 + \gamma_{m,2}(n)))$ (Lemma 2 and Appendix A), strict monotonicity in $\gamma_{m,2}(n)$, and unique bisection threshold $\gamma_{\max,2} \le \gamma_{\max,1}$.
  - Epigraph reformulations $\mathcal{P}_{1.1}$ and $\mathcal{P}_{1.3}$, slack-variable decompositions, exact Yakubovich $\mathcal{S}$-procedure block LMI characterization of the worst-case warden disk constraint, first-order Taylor surrogates $R_k^{\mathrm{L},1}(n), A(n), B_m(n), C_m(n)$, convexity of the SCA subproblems $\mathcal{P}_{1.2}$ and $\mathcal{P}_{1.4}$, feasibility soundness into $\mathcal{P}_1$, and anchor re-feasibility.
  - Exact scalar non-SDP constraint count $A_t = N_U + 4 N_t N_W + N_t N_U + 3 N_t + 6$, Biswas–Lian–Wang–Ye interior-point complexity growth, feasible-set inclusions and objective dominance over Benchmarks 1–3, decoupled slot power caps, and comparative statics in $\varepsilon, I, P_J, r_m, K$.
  - Iterative SCA sequences (Algorithm 1), monotone objective ascent, convergence to the common limit of the epigraph and true minimum average covert rate, finite-step $\hat{\xi}$-termination, exact first-order derivative and Fréchet-derivative tangency of all surrogates, Marks–Wright KKT stationarity at regular limit points, and strictly positive-power witnesses on both Table I scenarios.
- **Outside symbolic formalization scope**: Numerical CVX interior-point solver runs and empirical Monte Carlo / trajectory plots in Section V (Figs. 2–10) are not executed numerically in Lean; instead, their underlying analytical feasibility, benchmark dominance, and parameter monotonicity theorems are proved symbolically and instantiated on the exact Table I parameter configurations.

---

## Module Organization & Source Correspondence

| Module | Source Section (`arXiv:2310.13932v1`) | Key Formalized Contents |
|:--- |:--- |:--- |
| [`SystemModel.lean`](Papers/arxiv_2310_13932/SystemModel.lean) | Section II-A, II-B, II-C, III-B, IV (Eqs. (1)–(7), (18)–(20g), (24), (37)–(38), (43)–(44), (57)–(58)), Section V (Table I) | `AerialCovertParams`, `Admissible`, `losLinkGain`, `losChannelPower`, `wardenUncertaintyDisk`, `UavControlPlan`, `slotCovertRate`, `avgCovertRate`, `minAvgCovertRate`, `singleAntennaWardenSinr`, `multiAntennaWardenSinr`, worst-case disk bounds, `FeasibleExactDepP1`, `FeasibleThresholdP1`, `straightLinePlan`, `table1Scenario1Params`, `table1Scenario2Params`. |
| [`SingleAntennaDetection.lean`](Papers/arxiv_2310_13932/SingleAntennaDetection.lean) | Section II-B, III-A (Eqs. (8)–(17), (21)–(24), Lemma 1) | `singleAntennaObsMeasure`, `singleAntennaJointDensity`, `singleAntennaLlr`, `neyman_pearson_lrt_optimal`, `map_singleAntennaEnergyStat`, `singleAntennaDep`, `singleAntennaDep_eq`, `singleAntennaDepOfSinr`, `hasDerivAt_singleAntennaDepOfSinr`, `strictAntiOn_singleAntennaDepOfSinr` (Lemma 1), `gammaMax1`, `singleAntennaDep_ge_iff_sinr_le_gammaMax1`, `strictMonoOn_gammaMax1_eps`. |
| [`MultiAntennaDetection.lean`](Papers/arxiv_2310_13932/MultiAntennaDetection.lean) | Section IV, Appendix A (Eqs. (45)–(58), (61)–(73), Lemma 2) | `spikedCovMatrix`, `det_spikedCovMatrix`, `inv_spikedCovMatrix` (Woodbury), `multiAntennaObsMeasure`, `omegaStat`, `multiAntennaThreshold`, `trueKappa`, `map_omegaStat_multiAntennaObsMeasure`, `multiAntennaDep`, `multiAntennaDep_eq`, `multiAntennaDep_ge_pinsker`, `klDivOfSinr`, `toReal_klDiv_multiAntennaObsMeasure` (Lemma 2), `gammaMax2`, `klDivOfSinr_le_iff_le_gammaMax2`, `strictMonoOn_gammaMax2_eps`, `strictAnti_gammaMax2_I`. |
| [`ScaSubproblems.lean`](Papers/arxiv_2310_13932/ScaSubproblems.lean) | Section III-B, IV (Eqs. (25a)–(42b), (55)–(60d)), Table I | `FeasiblePinskerP1`, `FeasibleP1_1`, `FeasibleP1_3`, `wardenDiskSProcedureMatrix`, `disk_bound_iff_sProcedureLmi` ($\mathcal{S}$-procedure LMI), `rateTaylorLower`, `logPowerTaylorUpper`, `invSlackTaylorLower`, `distSqTaylorLower`, `FeasibleP1_2`, `FeasibleP1_4`, `feasibleP1_1_of_feasibleP1_2`, `feasibleP1_3_of_feasibleP1_4`, `reanchor_feasibleP1_2`, `reanchor_feasibleP1_4`, `feasibleP1_2_convex_comb`, `feasibleP1_4_convex_comb`, `gammaMax2_le_gammaMax1`, strictly positive-power Table I witnesses. |
| [`ComplexityAndBenchmarks.lean`](Papers/arxiv_2310_13932/ComplexityAndBenchmarks.lean) | Section III-C (complexity display), Section V (Benchmarks 1–3, Figs. 6–10) | `nonSdpConstraintCount`, `nonSdpConstraintCount_decomposition`, `ipmIterationCost`, `algorithm1Complexity`, `algorithm1Complexity_le_poly`, `FeasibleBenchmark1`, `FeasibleBenchmark2`, `FeasibleBenchmark3Fixed`, `FeasibleBenchmark3FreeHover`, `sSup_benchmark_le_sSup_proposed`, `singleAntennaSlotPowerCap`, `multiAntennaSlotPowerCap`, comparative statics in $\gamma_{\max}, \varepsilon, I, P_J, r_m, K$. |
| [`ScaConvergence.lean`](Papers/arxiv_2310_13932/ScaConvergence.lean) | Section III-B (Algorithm 1), Section III-C (KKT convergence), Section IV | `ScaIterate`, `tightAnchor`, `tightSlacks`, `tight_reanchor_feasibleP1_2`, `tight_reanchor_feasibleP1_4`, `IsSingleAntennaScaSeq`, `IsMultiAntennaScaSeq`, `IsTightSingleAntennaScaSeq`, `IsTightMultiAntennaScaSeq`, `monotone_scaSeq_eta`, `tendsto_scaSeq_eta`, `monotone_tightScaSeq_minAvgCovertRate`, `tendsto_tightScaSeq_minAvgCovertRate_eq_eta`, `exists_alg1_finite_termination`, surrogate Fréchet-derivative tangency, `IsKktPoint`, `marks_wright_kkt_limit`, Table I SCA sequence witnesses. |

---
