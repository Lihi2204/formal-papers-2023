# Does an IRS Degrade Out-of-Band Performance?

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of L. Yashvanth and Chandra R. Murthy, *"Does an IRS Degrade Out-of-Band Performance?"*, `arXiv:2302.12616v2` (IEEE 24th International Workshop on Signal Processing Advances in Wireless Communications, SPAWC 2023).

## Formalization Notes

The notes below record three formalization notes verified against the compiled source `IRS_arxiv_june.tex` of L. Yashvanth and Chandra R. Murthy, *"Does an IRS Degrade Out-of-Band Performance?"* (`arXiv:2302.12616v2`). Each entry cites the exact compiled location, states a compiling counterexample under all standing paper assumptions, and points to the sharp amended theorem in the formalization.

---

### 1. Proposition 1 (Section III) at $N = 0$

- **Compiled claim**: Section III defines the OOB channel gain offset (Eq. (11)) by
  $$Z_N^{(Y)} \triangleq |h_{1,q}|^2 + \bigl(-\mathbbm{1}_{\{N \neq 0\}}\bigr)|h_{2,q}|^2,$$
  so that $Z_0^{(Y)} = |h_{d,q}|^2 \ge 0$ a.s., whereas $Z_M^{(Y)} = |h_{1,q}^{(M)}|^2 - |h_{d,q}|^2$ for every $M > 0$. Proposition 1 asserts that for all $M, N \in \mathbb{N} \cup \{0\}$ with $M > N$, $Z_M^{(Y)} >_{\mathrm{st}} Z_N^{(Y)}$, i.e., $\bar{F}_{Z_M^{(Y)}}(z) \ge \bar{F}_{Z_N^{(Y)}}(z)$ for all $z \in \mathbb{R}$.
- **Why the claim fails at $N = 0$**: Because the indicator $-\mathbbm{1}_{\{N \neq 0\}}$ drops the subtraction term at $N = 0$, $Z_0^{(Y)} = |h_{d,q}|^2 \sim \mathrm{Exp}(\beta_{d,q}^{-1})$ is non-negative almost surely and has $\bar{F}_{Z_0^{(Y)}}(z) = 1$ for every $z \le 0$. By contrast, for every $M > 0$, $Z_M^{(Y)} = |h_{1,q}^{(M)}|^2 - |h_{d,q}|^2$ puts strictly positive probability mass on $(-\infty, 0)$, so $\bar{F}_{Z_M^{(Y)}}(z) < 1 = \bar{F}_{Z_0^{(Y)}}(z)$ for all $z \le 0$. This refutation holds in all three models: the asymptotic Theorem 2 law, the exact correlated-Gaussian law, and the exact finite-$N$ Rayleigh fading channel model.
- **Compiling counterexamples**:
  - Exact finite-$N$ Rayleigh model: `Papers.arxiv_2302_12616.measureCCDF_oobGainOffsetExactLaw_lt_zero` and `Papers.arxiv_2302_12616.ccdf_oobGainOffset_lt_fin_zero` (`Papers/arxiv-2302.12616/ExactStochasticDominance.lean`).
  - Asymptotic Theorem 2 piecewise law: `Papers.arxiv_2302_12616.measureCCDF_oobGainOffsetPiecewiseLaw_lt_zero` (`Papers/arxiv-2302.12616/OutOfBandCCDF.lean`).
  - Exact correlated-Gaussian law: `Papers.arxiv_2302_12616.measureCCDF_correlatedGainOffsetLaw_lt_expMeasure_zero` (`Papers/arxiv-2302.12616/OutOfBandCCDF.lean`).
- **Adjusted formulations**:
  - For the gain offset $Z_N^{(Y)}$ under the Theorem 2 asymptotic law, strict first-order stochastic dominance $Z_M^{(Y)} >_{\mathrm{st}} Z_N^{(Y)}$ holds for all $0 < N < M$ (`oobGainOffsetCCDF_lt_of_lt`, `cdf_oobGainOffsetPiecewiseLaw_le_of_pos_le`, `exists_isCoupling_oobGainOffsetPiecewiseLaw_of_pos_le` in `Papers/arxiv-2302.12616/OutOfBandCCDF.lean`).
  - For the channel power gains $|h_{1,q}^{(N)}|^2$ (which Proposition 1 invokes in its second sentence), exact first-order stochastic dominance $|h_{1,q}^{(N)}|^2 \le_{\mathrm{st}} |h_{1,q}^{(M)}|^2$ holds for **all** $0 \le N \le M$ including $N = 0$ on both the exponential approximation (`cdf_expMeasure_oob_le`, `exists_isCoupling_expMeasure_oob`) and the exact finite-$N$ Rayleigh fading model (`measureCCDF_oobGainWithIRSLaw_le_of_le`, `ccdf_oobGainWithIRS_le_of_le`, `ccdf_oobGainWithoutIRS_le_oobGainWithIRS`, `exists_isCoupling_oobGainWithIRS_of_le` in `Papers/arxiv-2302.12616/ExactStochasticDominance.lean`).

---

### 2. Proposition 1 (Section III) for $0 < N < M$ on the Exact Correlated-Gaussian Model

- **Compiled claim**: Proposition 1 deduces $Z_M^{(Y)} >_{\mathrm{st}} Z_N^{(Y)}$ for $M > N$ from the large-$N$ ($\rho_{12} \to 0$) CCDF of Theorem 2 (Eq. (13)), where the negative-tail decay scale is constant ($\beta_{d,q}$).
- **Why full-line dominance fails before letting $\rho_{12} \to 0$**: On the exact correlated complex Gaussian model $S \sim \mathcal{CN}(0, W)$, $h_d \sim \mathcal{CN}(0, \beta_d)$ independent ($W = N\beta_{r,q} > 0$), $Z = |S + h_d|^2 - |h_d|^2$ has exact asymmetric Laplace law `correlatedGainOffsetLaw W β_d` with positive and negative exponential scales
  $$\lambda_\pm(W, \beta_d) = \frac{\sqrt{W(W + 4\beta_d)} \pm W}{2}.$$
  Because $\lambda_-(W, \beta_d) = \frac{2 W \beta_d}{\sqrt{W(W + 4\beta_d)} + W}$ is **strictly increasing** in $W$ (approaching $\beta_d$ from below as $W \to \infty$), the negative-tail exponent $e^{z / \lambda_-(W, \beta_d)}$ decays more slowly for larger $W$ as $z \to -\infty$. Consequently, for every $0 < W_1 < W_2$ and $\beta_d > 0$, there exists $z < 0$ such that
  $$\bar{F}_{Z(W_2)}(z) < \bar{F}_{Z(W_1)}(z).$$
  For instance, at $N = 1$, $M = 2$, $\beta_d = \beta_r = 1$, full-line stochastic dominance fails on the exact correlated Gaussian model.
- **Compiling counterexamples**: `Papers.arxiv_2302_12616.exists_neg_measureCCDF_correlatedGainOffsetLaw_gt` and `Papers.arxiv_2302_12616.correlatedGainOffsetLaw_counterexample_one_two` (`Papers/arxiv-2302.12616/OutOfBandCCDF.lean`).
- **Adjusted formulations**:
  - On the non-negative half-line $z \ge 0$, the CCDF is strictly increasing in $W$ for all $0 < W_1 < W_2$ in the exact correlated Gaussian model (`measureCCDF_correlatedGainOffsetLaw_lt_of_lt_nonneg` in `Papers/arxiv-2302.12616/OutOfBandCCDF.lean`) and non-decreasing in $N$ for all $0 < N \le M$ in the exact finite-$N$ Rayleigh channel model (`measureCCDF_oobGainOffsetExactLaw_le_of_pos_le_nonneg`, `ccdf_oobGainOffset_le_of_pos_le_nonneg` in `Papers/arxiv-2302.12616/ExactStochasticDominance.lean`).
  - Full-line stochastic dominance $Z_M^{(Y)} >_{\mathrm{st}} Z_N^{(Y)}$ holds for all $0 < N < M$ in the decoupled ($\rho_{12} \to 0$) Theorem 2 asymptotic law (`oobGainOffsetCCDF_lt_of_lt`, `exists_isCoupling_oobGainOffsetPiecewiseLaw_of_pos_le`).

---

### 3. Power Correlation $\rho_{12}$ vs. Amplitude Correlation $\sqrt{\rho_{12}}$ in Appendix B (Eqs. (23)–(24))

- **Compiled claim**: Appendix B computes the power correlation coefficient between $\tilde{h}_{1,q} = |h_{1,q}|^2$ and $\tilde{h}_{2,q} = |h_{2,q}|^2$ as $\rho_{12} = (1 + N\beta_{r,q}/\beta_{d,q})^{-1}$ (Eq. (22)) and then substitutes $\rho_{12}$ directly into Simon's (2002) correlated-exponential difference CDF (Eqs. (23)–(24)), yielding the factor $1 - \rho_{12}^2$.
- **Why the intermediate formula is inaccurate**: In Simon's formula for the difference $|X_1|^2 - |X_2|^2$ of squared moduli of jointly circularly symmetric complex Gaussian variables, the parameter $\rho$ entering $1 - \rho^2$ is the **complex-Gaussian amplitude correlation magnitude** $|\mathbb{E}[X_1 X_2^*]| / \sqrt{\mu_1 \mu_2} = \sqrt{\rho_{12}}$, not the squared-modulus (power) correlation $\rho_{12} = |\mathbb{E}[X_1 X_2^*]|^2 / (\mu_1 \mu_2)$. Using $\rho = \sqrt{\rho_{12}}$ produces $1 - \rho^2 = 1 - \rho_{12} = \frac{N\beta_{r,q}}{N\beta_{r,q} + \beta_{d,q}}$, which matches the exact $2 \times 2$ orthogonal diagonalization of $\|S + h_d\|^2 - \|h_d\|^2$. Substituting $\rho_{12}$ instead of $\sqrt{\rho_{12}}$ gives the wrong intermediate CDF for every finite $N \ge 1$; for example, at $N = 1$, $\beta_d = \beta_r = 1$, $z = 0$, the exact CDF is $\frac{\sqrt{5} - 1}{2\sqrt{5}}$ whereas Eq. (23) with $\rho_{12} = \frac{1}{2}$ evaluates to $\frac{\sqrt{7} - 1}{2\sqrt{7}}$. Because both $\rho_{12} \to 0$ and $\sqrt{\rho_{12}} \to 0$ as $N \to \infty$, the limiting CCDF in Eq. (25) and Theorem 2 (Eq. (13)) is unaffected.
- **Compiling counterexample**: `Papers.arxiv_2302_12616.simonCDF_powerCorr_ne_exact_cdf_at_zero` (`Papers/arxiv-2302.12616/OutOfBandMoments.lean`).
- **Formalization**: `Papers.arxiv_2302_12616.hasLaw_norm_sq_add_sub_norm_sq_correlatedGainOffsetLaw`, `Papers.arxiv_2302_12616.cdf_correlatedGainOffsetLaw_eq_simonCDF_sqrt`, and `Papers.arxiv_2302_12616.tendsto_one_sub_simonCDF_nhds_zero` (`Papers/arxiv-2302.12616/OutOfBandMoments.lean`).

## Source & Attribution

- **Title**: *Does an IRS Degrade Out-of-Band Performance?*
- **Author(s)**: L. Yashvanth, Chandra R. Murthy
- **Copyright**: Copyright © 2023 L. Yashvanth, Chandra R. Murthy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.12616 (`arXiv:2302.12616v2`); DOI: https://doi.org/10.1109/SPAWC53906.2023.10304535; arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every compiled mathematical definition, theorem, proposition, and appendix derivation in `IRS_arxiv_june.tex` (`arXiv:2302.12616v2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axiom dependencies. Empirical Monte Carlo plots in Section IV (Figures 2–4) are outside the scope of theorem proving; the Section IV path-loss model and deployment parameters are formalized alongside the analytical results.

- **Downlink System Model, Optimal In-Band IRS Phase Alignment, and Random-Phase Invariance (Section II & Section III, Eqs. (1)–(7))**:
  - Single-antenna base stations BS-X and BS-Y serving $K$ in-band and $Q$ out-of-band (OOB) UEs in non-overlapping frequency bands in the presence of an $N$-element passive intelligent reflecting surface (IRS) with diagonal reflection matrix $\boldsymbol{\Theta} = \mathrm{diag}(e^{j\theta_1}, \dots, e^{j\theta_N})$.
  - Coherent phase alignment $\theta_{n,k}^* = \angle h_{d,k} - (\angle f_n^X + \angle g_{k,n})$ (`optimalPhaseConfig`, proved measurable via `measurable_optimalPhaseConfig`) maximizing the effective channel power gain $|h_{d,k} + \mathbf{g}_k^T \boldsymbol{\Theta} \mathbf{f}^X|^2$ and achieving the maximum instantaneous spectral efficiency $R_k^{\mathrm{BF}} = \log_2\left(1 + \frac{P}{\sigma^2}\left||h_{d,k}| + \sum_{n=1}^N |f_n^X g_{k,n}|\right|^2\right)$.
  - Independent proper complex Gaussian (Rayleigh fading) channel laws $\mathcal{CN}(0, \beta)$ and $\mathcal{CN}(\mathbf{0}, \beta \mathbf{I}_N)$, circular symmetry invariance $f_n^Y g_{q,n} e^{j\theta_{n,k}} \stackrel{d}{=} f_n^Y g_{q,n}$ proved for both deterministic phases and random phases independent of the OOB channels (including Operator X's random optimal phase configuration $\boldsymbol{\theta}_k^*$), and single-user and round-robin ergodic sum spectral efficiencies $\langle R_k^{(X)} \rangle$, $\langle R_q^{(Y)} \rangle$, $\bar{R}^{(X)}$, and $\bar{R}^{(Y)}$.
- **Rayleigh Moments, Ergodic Sum Spectral Efficiency, and SNR Scaling (Section III, Theorem 1 & Appendix A)**:
  - Exact Rayleigh fading moments $\mathbb{E}[|z|] = \sqrt{\frac{\pi}{4}\beta}$, $\mathbb{E}[|z|^2] = \beta$, and $\mathbb{E}[|z|^4] = 2\beta^2$ for $z \sim \mathcal{CN}(0, \beta)$.
  - Exact expectations of the coherently aligned in-band channel power gain
    $$\mathbb{E}\left[\left|\sum_{n=1}^N |f_n^X g_{k,n}| + |h_{d,k}|\right|^2\right] = N^2\left(\frac{\pi^2}{16}\beta_{r,k}\right) + N\left(\beta_{r,k} - \frac{\pi^2}{16}\beta_{r,k} + \frac{\pi^{3/2}}{4}\sqrt{\beta_{d,k}\beta_{r,k}}\right) + \beta_{d,k}$$
    and the unaligned OOB channel power gain
    $$\mathbb{E}\left[\left|\sum_{n=1}^N f_n^Y g_{q,n} + h_{d,q}\right|^2\right] = N\beta_{r,q} + \beta_{d,q}$$
    (noting a minor typographical subscript $\beta_{d,k}$ for $\beta_{d,q}$ in Appendix A Eq. (19), which matches $\beta_{d,q}$ in Theorem 1 Eq. (9)).
  - Concavity and Jensen upper bounds on the single-user and round-robin ergodic sum spectral efficiencies (Theorem 1, Eqs. (8)–(9), both with deterministic unconfigured phases and wired end-to-end with Operator X's random optimal phase configuration $\boldsymbol{\theta}_k^*$), together with the $\mathcal{O}(N^2)$ in-band vs. $\mathcal{O}(N)$ OOB average SNR scaling laws.
- **Exact OOB Mixed Moments, Correlated-Gaussian Diagonalization, and Simon's CDF (Section III & Appendix B)**:
  - Exact finite-$N$ Rayleigh channel mixed moment $\mathbb{E}[\tilde{h}_{1,q}\tilde{h}_{2,q}] = N\beta_{r,q}\beta_{d,q} + 2\beta_{d,q}^2$ and covariance $\mathrm{Cov}(\tilde{h}_{1,q}, \tilde{h}_{2,q}) = \beta_{d,q}^2$ proved directly on `(h_d, f, g)` without any Gaussian approximation, together with the power correlation coefficient $\rho_{12} = 1 / (1 + N(\beta_{r,q}/\beta_{d,q})) \to 0$.
  - Explicit $2 \times 2$ real orthogonal diagonalization proving that for independent $S \sim \mathcal{CN}(0, W)$ and $h_d \sim \mathcal{CN}(0, \beta_d)$, $|S + h_d|^2 - |h_d|^2$ has exact asymmetric Laplace law `correlatedGainOffsetLaw W β_d`, whose CDF equals Simon's formula at amplitude correlation $\sqrt{\rho_{12}}$, and whose $\rho \to 0$ limit recovers Eq. (25) and Theorem 2.
- **Theorem 2 CCDF, Stochastic Dominance (Proposition 1), Exact Finite-$N$ Dominance, and Section IV Benchmarks**:
  - Theorem 2 (Eq. (13)): closed-form CCDF $\bar{F}_{Z_N^{(Y)}}(z)$, asymmetric Laplace realization `oobGainOffsetLaw`, $\bar{F}_{Z_N^{(Y)}}(0) = 1 - 1 / (2 + N\tilde{\beta})$, and $\mathcal{O}(1/N)$ decay of the adverse-gain probability $\mathbb{P}(Z_N^{(Y)} < 0)$.
  - Proposition 1: strict first-order stochastic dominance $Z_M^{(Y)} >_{\mathrm{st}} Z_N^{(Y)}$ for $0 < N < M$ in the asymptotic Theorem 2 model (pointwise CCDF, reversed CDF, and almost-sure ordered coupling); exact finite-$N$ stochastic dominance $|h_{1,q}^{(N)}|^2 \le_{\mathrm{st}} |h_{1,q}^{(M)}|^2$ for all $0 \le N \le M$ directly on the Rayleigh fading channel model (including $|h_{2,q}|^2 \le_{\mathrm{st}} |h_{1,q}^{(N)}|^2$); exact finite-$N$ positive half-line monotonicity of $Z_N^{(Y)}$ for $0 < N \le M$; and the Section IV distance-dependent path-loss model $\beta = C_0 (d_0 / d)^\alpha$ and deployment benchmark.
  - Three verified formalization notes in `arXiv:2302.12616v2` (Proposition 1 at $N = 0$, Proposition 1 for $0 < N < M$ on the exact correlated-Gaussian model prior to $\rho_{12} \to 0$, and the $\rho_{12}$ vs. $\sqrt{\rho_{12}}$ substitution in Appendix B Eqs. (23)–(24)) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2302.12616v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II & Section III (Eqs. (1)–(7)) | `Papers.arxiv_2302_12616.SystemModel` | `irsPhaseMatrix`, `irsCascadedChannel`, `downlinkSignal`, `optimalPhaseConfig`, `measurable_optimalPhaseConfig`, `coherentChannelGain`, `unconfiguredChannelGain`, `beamformingRate`, `norm_irsCascadedChannel_optimalPhaseConfig`, `spectralEfficiency_irsCascadedChannel_le_beamformingRate`, `complexGaussianLaw`, `complexGaussianVecLaw`, `identDistrib_irsCascadedChannel_of_indepFun`, `identDistrib_irsCascadedChannel_of_indepFun_randomPhase`, `ergodicSEOutOfBand_eq_with_optimalPhaseConfig`, `ergodicSEInBand`, `ergodicSEOutOfBand`, `ergodicSumSEInBand`, `ergodicSumSEOutOfBand` |
| Appendix A Rayleigh fading moment lemmas | `Papers.arxiv_2302_12616.RayleighMoments` | `map_norm_sq_complexGaussianLaw_of_pos`, `map_norm_complexGaussianLaw`, `integral_norm_sq_complexGaussianLaw`, `integral_norm_complexGaussianLaw`, `integral_norm_pow_four_complexGaussianLaw`, `iIndepFun_eval_complexGaussianVecLaw` |
| Section III, Theorem 1 (Eqs. (8)–(9)) & Appendix A (Eqs. (15)–(19)) | `Papers.arxiv_2302_12616.ErgodicRate` | `coherentChannelGain_expand`, `expectedInBandGain`, `integral_coherentChannelGain_eq_expectedInBandGain`, `expectedOutOfBandGain`, `integral_unconfiguredChannelGain_eq_expectedOutOfBandGain`, `ergodicSEInBand_le_jensen`, `ergodicSEOutOfBand_le_jensen`, `jensenSumSEInBand`, `jensenSumSEOutOfBand`, `rate_characterization`, `rate_characterization_with_optimalPhaseConfig`, `tendsto_expectedInBandGain_div_sq`, `tendsto_expectedOutOfBandGain_div` |
| Section III (Eqs. (10)–(12)) & Appendix B (Eqs. (20)–(25)) | `Papers.arxiv_2302_12616.OutOfBandMoments` | `oobGainWithIRS`, `oobGainWithoutIRS`, `oobGainOffset`, `ccdf`, `measureCCDF`, `integral_oobGainWithIRS_mul_oobGainWithoutIRS`, `integral_cov_oobGainWithIRS_oobGainWithoutIRS`, `oobGainCorrelation_eq`, `tendsto_oobGainCorrelation_zero`, `correlatedGainOffsetLaw`, `hasLaw_norm_sq_add_sub_norm_sq_correlatedGainOffsetLaw`, `simonCDF`, `cdf_correlatedGainOffsetLaw_eq_simonCDF_sqrt`, `simonCDF_powerCorr_ne_exact_cdf_at_zero`, `tendsto_one_sub_simonCDF_nhds_zero` |
| Section III, Theorem 2 (Eq. (13)) & Proposition 1 (asymptotic & correlated Gaussian models) | `Papers.arxiv_2302_12616.OutOfBandCCDF` | `oobGainOffsetCCDF`, `oobGainOffsetLaw`, `oobGainOffsetPiecewiseLaw`, `measureCCDF_oobGainOffsetLaw_eq_oobGainOffsetCCDF`, `ccdf_eq_oobGainOffsetCCDF`, `tendsto_oobGainOffsetCCDF_zero_one`, `oobGainOffsetCCDF_lt_of_lt`, `cdf_oobGainOffsetPiecewiseLaw_le_of_pos_le`, `exists_isCoupling_oobGainOffsetPiecewiseLaw_of_pos_le`, `measureCCDF_oobGainOffsetPiecewiseLaw_lt_zero`, `measureCCDF_correlatedGainOffsetLaw_lt_expMeasure_zero`, `measureCCDF_correlatedGainOffsetLaw_lt_of_lt_nonneg`, `exists_neg_measureCCDF_correlatedGainOffsetLaw_gt`, `correlatedGainOffsetLaw_counterexample_one_two`, `cdf_expMeasure_oob_le`, `exists_isCoupling_expMeasure_oob` |
| Section III, Proposition 1 (exact finite-$N$ Rayleigh model) & Section IV | `Papers.arxiv_2302_12616.ExactStochasticDominance` | `map_oobGainWithIRS_of_fixed_f`, `map_oobGainDiff_of_fixed_f`, `oobGainWithIRSLaw`, `measureCCDF_oobGainWithIRSLaw_le_of_le`, `ccdf_oobGainWithIRS_le_of_le`, `ccdf_oobGainWithoutIRS_le_oobGainWithIRS`, `exists_isCoupling_oobGainWithIRS_of_le`, `oobGainOffsetExactLaw`, `measureCCDF_oobGainOffsetExactLaw_le_of_pos_le_nonneg`, `ccdf_oobGainOffset_le_of_pos_le_nonneg`, `measureCCDF_oobGainOffsetExactLaw_lt_zero`, `ccdf_oobGainOffset_lt_fin_zero`, `pathLoss`, `sectionIV_benchmark_verification` |
