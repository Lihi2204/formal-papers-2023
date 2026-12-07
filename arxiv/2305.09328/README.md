# Performance Analysis of NOMA-RIS aided Integrated Navigation and Communication (INAC) Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Tianwei Hou** and **Anna Li**, *"Performance Analysis of NOMA-RIS aided Integrated Navigation and Communication (INAC) Networks"*, `arXiv:2305.09328v1`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified in the compiled source of Tianwei Hou and Anna Li, *"Performance Analysis of NOMA-RIS aided Integrated Navigation and Communication (INAC) Networks"*, `arXiv:2305.09328v1` (`NOMA_RIS_INAC_Arxiv.tex`), together with the corresponding Lean 4 counterexamples in `Papers/arxiv_2305_09328/ErrataCounterexamples.lean` and amended theorems proved under standard Lean axioms.

---

### 1. Sign of the Rician Factor in ${}_1F_1$ for Single-Element Envelope Moments

- **Compiled location**: `arXiv:2305.09328v1` (`NOMA_RIS_INAC_Arxiv.tex`), Section III-A, Lemma 1 (line 336) and Appendix A, Eqs. (A.3)–(A.6) (lines 969–985).
- **Note**: The single-element Rician envelope means and variances are written with a positive third argument $+K$ in the confluent hypergeometric function, e.g., $m_1 = \sqrt{\frac{\pi}{4(1 + \mathcal{K}_{r,l})}}\,{}_1F_1\!\left(-\tfrac{1}{2}, 1; \mathcal{K}_{r,l}\right)$ and $v_1 = 1 - m_1^2$. For a unit-power Rician fading channel $\mathcal{CN}\!\left(\sqrt{\frac{K}{K+1}} h^{\mathrm{LoS}}, \frac{1}{K+1}\right)$, the envelope mean has third argument $-K$:
  $$m(K) = \sqrt{\frac{\pi}{4(1 + K)}}\,\mathrm{e}^{-K}\,{}_1F_1\!\left(\tfrac{3}{2}; 1; K\right) = \sqrt{\frac{\pi}{4(1 + K)}}\,{}_1F_1\!\left(-\tfrac{1}{2}; 1; -K\right)$$
  by Kummer's first transformation. Because $(-1/2)_n < 0$ for every $n \ge 1$, ${}_1F_1(-1/2; 1; +K)$ decreases to $-\infty$ as $K$ grows and becomes negative for $K \ge 2$.
- **Counterexample and formalization**: `Papers.arxiv_2305_09328.erratum_rician_mean_sign_of_K` shows that for $K = 2$ on `properComplexGaussianMeasure`, the true envelope expectation is strictly positive and equals $\sqrt{\pi / 12}\,{}_1F_1(-1/2; 1; -2)$, whereas $\sqrt{\pi / 12}\,{}_1F_1(-1/2; 1; 2) < 0$. The repaired moments `ricianEnvelopeMean` and `ricianEnvelopeVar` are derived from `properComplexGaussianMeasure` and Kummer's transformation in `Papers.arxiv_2305_09328.integral_rician_envelope` and `Papers.arxiv_2305_09328.variance_rician_envelope` (`RicianEnvelope.lean`).

---

### 2. Reflection-Amplitude Factor $\beta_l^2$ in the Cascaded Variance $v_3$

- **Compiled location**: `arXiv:2305.09328v1` (`NOMA_RIS_INAC_Arxiv.tex`), Section III-A, Lemma 1 (line 336) and Appendix A, Eq. (A.8) (lines 992–996).
- **Note**: For $\tilde{h} = \sum_{l=1}^L \beta_l |h_{r,l}| |g_{r,l}|$ with $\beta_l \in (0, 1]$, the variance $v_3 = \mathbb{E}\{\tilde{h}^2\} - (\mathbb{E}\{\tilde{h}\})^2$ is printed with a linear factor $\beta_l L (m_1^2 v_2 + m_2^2 v_1 + v_1 v_2)$ rather than $\beta_l^2 L (m_1^2 v_2 + m_2^2 v_1 + v_1 v_2)$. (Under the unit-modulus specialization $\beta_1 = \dots = \beta_L = 1$ adopted in Section II-B after Eq. 8, $\beta_l^2 = \beta_l = 1$ and the two expressions agree.)
- **Counterexample and formalization**: `Papers.arxiv_2305_09328.erratum_risEffectiveVar_beta_sq` instantiates $L = 2 > 1$ independent unit-power Rayleigh RIS elements with $\beta = 1/2 \in (0, 1]$ on a product of proper complex Gaussian measures and shows that the exact variance equals $\beta^2 L (2 m_1^2 v_1 + v_1^2)$ and differs strictly from $\beta L (2 m_1^2 v_1 + v_1^2)$. The general formula $\sum_{l=1}^L \beta_l^2 (m_1^2 v_2 + m_2^2 v_1 + v_1 v_2)$ and its uniform specialization are proved in `Papers.arxiv_2305_09328.variance_risEffectiveAmplitude` and `Papers.arxiv_2305_09328.risEffectiveVar_const` (`ChannelStatistics.lean`).

---

### 3. Prefactor $2/\sqrt{\pi}$ vs. $4/\sqrt{\pi}$ and Convergence Domain of the Outage Series

- **Compiled location**: `arXiv:2305.09328v1` (`NOMA_RIS_INAC_Arxiv.tex`), Section III-C, Corollary 1 Eq. (21) (lines 408–418), Corollary 2 Eq. (22) (lines 427–437), Remark 2 (lines 443–445); Section IV-B, Corollary 3 Eq. (44) (lines 675–685), Corollary 4 Eq. (45) (lines 691–701); Section V-2 (line 772); and Appendix C (lines 1074–1084).
- **Note**:
  1. In Appendix C Eq. (C.3), the prefactor is $\frac{1}{\sqrt{\pi}}$ and the factor $(1 - (-1)^k)$ equals $2$ for odd $k$ and $0$ for even $k$ (note line 1084 also interchanges the words "odd" and "even" in prose while retaining odd indices $k = 1, 3, \dots, 2n+1$ in Eqs. 21, 22, 44, 45). Multiplying $\frac{1}{\sqrt{\pi}}$ by $2$ yields leading prefactor $\frac{2}{\sqrt{\pi}}$, whereas Eqs. (21), (22), (44), and (45) write $\frac{4}{\sqrt{\pi}}$ (twice the exact outage probability).
  2. Remark 2 states that because the series uses the Maclaurin expansion (C.1) of $\mathrm{erf}(z)$, "$z$ should be smaller than 1, otherwise, the asymptotic result does not exist" (and Section V-2 states that the Taylor expansion does not exist for large $L$ or $\mathcal{K}_r = 100$). Since $\mathrm{erf}(z)$ is entire, its Maclaurin series (C.1) and the resulting binomial outage series converge on all of $\mathbb{R}$; the condition $0 \le z \le 1$ instead guarantees monotone decreasing term magnitudes from $n = 0$ for finite alternating-series truncation.
- **Counterexample and formalization**:
  - `Papers.arxiv_2305_09328.erratum_outageSeries_four_div_sqrt_pi` exhibits $L = 2$ unit-modulus Rayleigh RIS elements and valid CO-INAC parameters for which the exact outage probability is strictly less than $1$ while the $\frac{4}{\sqrt{\pi}}$-scaled series converges to a value strictly greater than $1$.
  - `Papers.arxiv_2305_09328.erratum_erf_series_converges_gt_one` exhibits $L = 16$ unit-modulus Rayleigh RIS elements at threshold $\omega = 1$, where $z = (\sqrt{\omega} + m_3)/\sqrt{2 v_3} > 1$ yet both the Maclaurin series of $\mathrm{erf}(z)$ and the binomial outage series converge to their exact values.
  - Repaired series convergence (`2 / √π` prefactor) for all $\omega \ge 0$ is proved in `hasSum_channelGainSqCdf` (`ChannelStatistics.lean`) and `hasSum_outageProbCoNav`, `hasSum_outageProbCoComm`, `hasSum_outageProbNoComm`, `hasSum_outageProbNoNav` (`OutageProbability.lean`), alongside explicit finite-truncation bounds on $0 \le z \le 1$ in `abs_erf_sub_sum_le` and `abs_erf_sub_sum_le_const`.

---

### 4. High-SNR Diversity Order under the Gaussian CLT Channel Approximation

- **Compiled location**: `arXiv:2305.09328v1` (`NOMA_RIS_INAC_Arxiv.tex`), Section III-C, Proposition 1 Eq. (23) (lines 448–453), Remark 4 (lines 459–461); and Section IV-B, Proposition 3 Eq. (46) (lines 708–713).
- **Note**: Propositions 1 and 3 write $d = -\lim_{p/\sigma^2 \to \infty} \frac{\log \bar{P}}{\log(p/\sigma^2)} \approx m_3$ (and Remark 4 gives $L m_2$ as $\mathcal{K}_r \to \infty$). Under the Gaussian CLT amplitude model $|\tilde{h}| \sim \mathcal{N}(m_3, v_3)$ with $v_3 > 0$, the Gaussian density at zero is strictly positive, so the $n = 0, k = 1$ leading term of the CDF satisfies $F_{|\tilde{h}|^2}(\omega) \sim \sqrt{\frac{2}{\pi v_3}}\,\mathrm{e}^{-m_3^2 / (2 v_3)} \sqrt{\omega}$ as $\omega \to 0^+$. Because $\omega \propto (p/\sigma^2)^{-1}$, the exact high-SNR log-log slope under the CLT model is $\frac{1}{2}$ for every $m_3 \in \mathbb{R}$ and $v_3 > 0$ (including arbitrarily large finite $\mathcal{K}_r$ when $v_2 > 0$), whereas $m_3$ is the effective mean amplitude (satisfying $m_3 \to L m_2$ as $\mathcal{K}_r \to \infty$ for unit amplitudes) governing the exponential factor $\mathrm{e}^{-m_3^2 / (2 v_3)}$.
- **Counterexample and formalization**: `Papers.arxiv_2305_09328.erratum_diversityOrder_ne_m3` shows that for $L = 10$ unit-modulus Rayleigh RIS elements, $m_3 = 5\pi / 2 \ne 1/2$ while the exact limit $-\lim_{\mathrm{snr} \to \infty} \log P_{\mathrm{out}}(\mathrm{snr}) / \log \mathrm{snr}$ equals $1/2$. The exact limit $1/2$ and the strong-LoS limits $m_3 \to L m_2$, $v_3 \to L v_2$, and persistence of slope $1/2$ are proved in `tendsto_neg_log_channelGainSqCdf_div_log`, `tendsto_diversityOrder_coNav`, `tendsto_diversityOrder_coComm`, `tendsto_diversityOrder_noComm`, `tendsto_diversityOrder_noNav`, `tendsto_risEffectiveMean_strongLoS_unit`, and `eventually_diversityOrder_strongLoS` (`OutageProbability.lean`).

---

### 5. Typographical Signs and Square-Root Placement in NO-INAC Outage Formulas

- **Compiled location**: `arXiv:2305.09328v1` (`NOMA_RIS_INAC_Arxiv.tex`), Section IV-B, Theorem 3 Eq. (42) (lines 647–655) and Theorem 4 Eq. (43) (lines 661–670).
- **Note**:
  1. In Theorem 3 Eq. (42), the second $\mathrm{erf}$ numerator is printed as $m_3 + \sqrt{\omega_{\mathrm{NO,C}}}$ rather than $m_3 - \sqrt{\omega_{\mathrm{NO,C}}}$, making the two $\mathrm{erf}$ terms identical so the printed difference vanishes identically.
  2. In Theorem 4 Eq. (43), the first $\mathrm{erf}$ numerator is printed as $\sqrt{m_3 + \omega_{\mathrm{NO,N}}}$ rather than $m_3 + \sqrt{\omega_{\mathrm{NO,N}}}$, and the second $\mathrm{erf}$ numerator is printed with $+\sqrt{\omega_{\mathrm{NO,N}}}$ rather than $-\sqrt{\omega_{\mathrm{NO,N}}}$.
- **Counterexample and formalization**: `Papers.arxiv_2305_09328.erratum_noInac_outage_typos` shows on $L = 2$ unit-modulus Rayleigh RIS elements ($m_3 = \pi / 2$, $v_3 > 0$) and valid NO-INAC parameters ($\omega_{\mathrm{NO,C}} = 1/2$, $\omega_{\mathrm{NO,N}} = 1$) that Eq. (42)'s printed right-hand side equals $0$ and Eq. (43)'s printed right-hand side is strictly negative, whereas both exact outage probabilities are strictly positive. The repaired closed-form expressions are proved in `outageProbNoComm_eq_erf` and `outageProbNoNav_eq_erf` (`OutageProbability.lean`).

---

### 6. Spatial Sign in the Navigation Jacobian Row and Coordinate Ordering in Algorithm 1

- **Compiled location**: `arXiv:2305.09328v1` (`NOMA_RIS_INAC_Arxiv.tex`), Section III-E, Eqs. (32)–(35) (lines 526–555) and Algorithm 1 (line 589).
- **Note**:
  1. From Eqs. (29)–(30), $\rho_{ci}(\mathbf{x}_u, \Delta t_r) = \|\mathbf{x}_i - \mathbf{x}_u\| + c \Delta t_r$, and Eq. (32) defines $b_i = \rho_{ci}(\mathbf{x}_r) - \rho_{ci}(\mathbf{x}_{r0})$. Differentiating $\|\mathbf{x}_i - \mathbf{x}_u\|$ with respect to $\mathbf{x}_u$ at $\mathbf{x}_{u0}$ produces negative direction cosines $-\frac{x_i - x_{u0}}{r_i(\mathbf{x}_{r0})}$, whereas Eq. (33) writes $\mathbf{u}_i = \left[\frac{x_i - x_{u0}}{r_i}, \frac{y_i - y_{u0}}{r_i}, \frac{z_i - z_{u0}}{r_i}, 1\right]$ without the minus signs on the three spatial entries (while keeping $+1$ on $c(\Delta t_r - \Delta t_{r0})$).
  2. In Algorithm 1 line 589 (`else` warm-start branch), $\mathbf{X}_0 = [x_{u0}, z_{u0}, y_{u0}, 0]^T$ transposes the $y$ and $z$ coordinates relative to the $[x, y, z, c \Delta t]^T$ ordering in Eqs. (33)–(34).
- **Counterexample and formalization**: `Papers.arxiv_2305_09328.erratum_navigation_jacobian_sign` verifies on explicit 3D satellite/user positions and clock offsets that the printed unnegated row disagrees with both $+b_i$ and $-b_i$, and that the transposed warm-start vector differs from `[x_{u0}, y_{u0}, z_{u0}, 0]`. Exact Fréchet derivatives with negated spatial direction cosines and consistent $[x, y, z, c\Delta t]$ coordinate ordering are proved in `hasFDerivAt_directPseudorange`, `hasFDerivAt_risPseudorange`, `dotProduct_pseudorangeJacobianRow_stateIncrement`, `mulVec_inacJacobianMatrix`, and `lsmInitialEstimate` (`NavigationAndCoverage.lean`).

## Source & Attribution

- **Title**: *Performance Analysis of NOMA-RIS aided Integrated Navigation and Communication (INAC) Networks*
- **Author(s)**: Tianwei Hou, Anna Li
- **Copyright**: Copyright © 2023 Tianwei Hou, Anna Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.09328 (`arXiv:2305.09328v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All analytical definitions, constructions, intermediate derivations, lemmas, propositions, theorems, corollaries, remarks, and algorithms in `arXiv:2305.09328v1` (`NOMA_RIS_INAC_Arxiv.tex`) are formalized inside `namespace Papers.arxiv_2305_09328` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional conjecture hypotheses.

- **Included analytical content**: NOMA superposition and power budget (Section II-A); 3D Euclidean Earth–satellite slant-range geometry via the Law of Cosines, free-space path loss, Rician fading channels, and RIS passive beamforming phase alignment (Sections II-B & III); single-element Rician envelope moments via the confluent hypergeometric function ${}_1F_1$ and Kummer's first transformation, cascaded RIS moments, Central Limit Theorem, squared-gain PDF/CDF, and error-function/binomial series (Section III-A, Lemma 1, Appendices A & C); closed-form CO-INAC and NO-INAC outage probabilities, series expansions, alternating truncation bounds, high-SNR diversity orders, and strong-LoS asymptotics (Sections III-C & IV-B, Theorems 1–4, Corollaries 1–4, Propositions 1 & 3, Remarks 1–4, Appendices B & C); RIS channel hardening in probability, deterministic and stochastic (`TendstoInMeasure`) large-$L$ SINR and achievable-rate limits, and the hybrid CO/NO-INAC capacity crossover (Sections III-D, IV-C & V-6, Propositions 2 & 4, Remarks 5–7); and 3D direct/RIS-aided pseudorange Fréchet Jacobians, Gauss–Markov least-squares normal equations, Algorithm 1 (`LSM Position Solution`), spherical-cap Earth coverage, and MEO vs. LEO minimal satellite bounds (Sections III-E & V-7).
- **Non-theorem empirical plots**: Monte Carlo simulation curves in Section V (Figs. 1–8) are numerical illustrations and lie outside theorem scope; every closed-form analytical curve, crossover threshold, and constellation-coverage equation plotted or analyzed in Section V is formalized.
- **Statement discrepancies**: Minor algebraic typos and asymptotic discrepancies in `arXiv:2305.09328v1` are documented with compiling counterexamples and amended statements in `## Formalization Notes` and `Papers/arxiv_2305_09328/ErrataCounterexamples.lean`.

## Module Map

| Module | Paper Sections | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2305_09328/SystemModel.lean` | Sections II, III, III-B, IV-A (Eqs. 1–12, 15–16, 38–39) | `nomaSuperposedSignal`, `satelliteSlantRange`, `slantRange_eq_of_euclidean_triangle`, `ricianChannel`, `risEffectiveComplexGain`, `cophasedPhaseShiftMod2Pi`, `norm_risEffectiveComplexGain_cophased`, `sinrCoNav`, `sinrCoComm`, `sinrNoComm`, `sinrNoNav` |
| `Papers/arxiv_2305_09328/RicianEnvelope.lean` | Section III-A, Remark 4, Appendix A (Eqs. A.3–A.6) | `hypergeometric1F1`, `kummer_transformation`, `ricianEnvelopeMean`, `ricianEnvelopeVar`, `integral_rician_envelope`, `variance_rician_envelope`, `tendsto_ricianEnvelopeMean_atTop`, `tendsto_ricianEnvelopeVar_atTop` |
| `Papers/arxiv_2305_09328/ChannelStatistics.lean` | Section III-A (Lemma 1, Remark 1, Eqs. 13–14), Appendices A & C | `risEffectiveMean`, `risEffectiveVar`, `integral_risEffectiveAmplitude`, `variance_risEffectiveAmplitude`, `tendstoInDistribution_risEffectiveAmplitude`, `channelGainSqPdf`, `channelGainSqCdf`, `measureReal_sq_lt_of_hasLaw_gaussianReal`, `hasSum_erf`, `hasSum_channelGainSqCdf` |
| `Papers/arxiv_2305_09328/OutageProbability.lean` | Sections III-C & IV-B (Theorems 1–4, Corollaries 1–4, Propositions 1 & 3, Remarks 2–4), Appendices B & C | `outageProbCoNav_eq_erf`, `outageProbCoComm_eq_erf`, `outageProbNoComm_eq_erf`, `outageProbNoNav_eq_erf`, `hasSum_outageProbCoNav`, `abs_erf_sub_sum_le`, `tendsto_diversityOrder_coNav`, `tendsto_channelGainSqCdf_strongLoS` |
| `Papers/arxiv_2305_09328/ChannelCapacity.lean` | Sections III-D, IV-C & V-6 (Propositions 2 & 4, Remarks 5–7, Eqs. 24–28, 47–50) | `tendstoInMeasure_risSampleAvgAmplitude`, `tendstoInMeasure_coInacMulticastRate`, `tendstoInMeasure_coInacUnicastRate_sub_hardened`, `tendstoInMeasure_noInacUnicastRate`, `tendstoInMeasure_noInacMulticastRate_sub_hardened`, `hybridUnicastCrossoverGainSq`, `hybridUnicastCrossover_nominal` |
| `Papers/arxiv_2305_09328/NavigationAndCoverage.lean` | Sections III-E & V-7 (Eqs. 29–37, Algorithm 1, Eqs. 51–52) | `hasFDerivAt_directPseudorange`, `hasFDerivAt_risPseudorange`, `inacJacobianMatrix`, `lsmResidualSq_pythagoras`, `eq_lsmNormalStep_of_lsmResidualSq_le`, `lsmPositionSolve_noiseless`, `geocentricAngle_eq_of_euclidean_triangle`, `elevation_ge_iff_mem_closedSphericalCap`, `meo_vs_leo_coverage_comparison`, `ten_thousand_lt_minRequiredSatellites_leo` |
| `Papers/arxiv_2305_09328/ErrataCounterexamples.lean` | Intended-domain witness & source discrepancies | `inac_joint_intended_domain_witness`, `erratum_rician_mean_sign_of_K`, `erratum_risEffectiveVar_beta_sq`, `erratum_outageSeries_four_div_sqrt_pi`, `erratum_erf_series_converges_gt_one`, `erratum_diversityOrder_ne_m3`, `erratum_noInac_outage_typos`, `erratum_navigation_jacobian_sign` |
