# Joint Coding-Modulation for Digital Semantic Communications via Variational Autoencoder

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results of **Yufei Bo, Yiheng Duan, Shuo Shao, and Meixia
Tao**, *"Joint Coding-Modulation for Digital Semantic Communications via Variational Autoencoder"*,
`arXiv:2310.06690v2`.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing `arXiv:2310.06690v2`
(*Joint Coding-Modulation for Digital Semantic Communications via Variational Autoencoder*,
`conference_101719.tex`), together with their compiling Lean 4 counterexamples and repaired
statements under standard Lean axioms.

### 1. Uncoupled Axis Indicators in the Double Product of Proposition 2 / Eq. (10)

- **Compiled source location (`arXiv:2310.06690v2`)**: Section III-B, Proposition 2
  (`conference_101719.tex`, lines 490–495) and Eq. (10) (lines 423–426), proved in Appendix C
  (Eqs. (27)–(28), lines 1468–1490).
- **Note**: In Appendix C, Eqs. (27)–(28) factor both the single-symbol probability
  $P(Z_i = c_{Ir} + j c_{Qs} \mid \mathbf{x}, \theta) = q_{ir \mid \mathbf{x}, \theta}^I \cdot
  q_{is \mid \mathbf{x}, \theta}^Q$ and the 2D indicator
  $\mathbb{I}\{z_i = c_m\} = \mathbb{I}\{z_{Ii} = c_{Ir}\} \cdot \mathbb{I}\{z_{Qi} = c_{Qs}\}$.
  When substituting into Eq. (8), however, the display Eq. (10) writes a
  coupled double product over both $r, s \in \{-\sqrt{M}/2, \dots, \sqrt{M}/2 - 1\}$ while placing
  only the single-axis indicator $\mathbb{I}\{z_{Ii} = \frac{2r+1}{\sqrt{M}-1}\}$ on $q_{ir}^I$ and
  $\mathbb{I}\{z_{Qi} = \frac{2s+1}{\sqrt{M}-1}\}$ on $q_{is}^Q$:
  $$
  \prod_{i=1}^n \prod_{r=-\sqrt{M}/2}^{\sqrt{M}/2 - 1} \prod_{s=-\sqrt{M}/2}^{\sqrt{M}/2 - 1}
    \bigl(q_{ir \mid \mathbf{x}, \theta}^I\bigr)^{\mathbb{I}\{z_{Ii} = \frac{2r+1}{\sqrt{M}-1}\}}
    \cdot
    \bigl(q_{is \mid \mathbf{x}, \theta}^Q\bigr)^{\mathbb{I}\{z_{Qi} = \frac{2s+1}{\sqrt{M}-1}\}}.
  $$
  Because the first factor is independent of $s$ and the second is independent of $r$, each axis
  factor is multiplied $\sqrt{M}$ times, so the printed expression equals
  $\bigl(p_{\mathrm{en}}(\mathbf{z} \mid \mathbf{x}, \theta)\bigr)^{\sqrt{M}}$ rather than
  $p_{\mathrm{en}}(\mathbf{z} \mid \mathbf{x}, \theta)$ for every $M \ge 4$.
- **Lean 4 counterexample**: `Papers.arxiv_2310_06690.qamLiteralEq10Formula_eq_pow` and
  `Papers.arxiv_2310_06690.qamLiteralEq10Formula_counterexample_fourQAM` in
  `Papers/arxiv_2310_06690/Modulation.lean` prove on rectangular $4$-QAM ($n = 1$, $M = 4$,
  $K = 1$) with uniform I/Q weights $(1/2, 1/2)$ at codeword $z = (1 + i)$ that the true encoder
  PMF is $1/4$, whereas the printed Eq. (10) expression evaluates to $(1/4)^2 = 1/16 \ne 1/4$.
- **Amended statements**: `Papers/arxiv_2310_06690/Modulation.lean` proves both equivalent exact
  forms corresponding to Appendix C Eqs. (27)–(28):
  1. Factored single-axis product form
     (`Papers.arxiv_2310_06690.qamEncoderMeasure_real_singleton_factored`, and
     `qamEncoderMeasure_real_singleton_evenPow` for $M = 2^{2a}$):
     $$
     p_{\mathrm{en}}(\mathbf{z} \mid \mathbf{x}, \theta) = \prod_{i=1}^n
       \left(\prod_{r} (q_{ir \mid \mathbf{x}, \theta}^I)^{\mathbb{I}\{z_{Ii} = c_{Ir}\}}\right)
       \left(\prod_{s} (q_{is \mid \mathbf{x}, \theta}^Q)^{\mathbb{I}\{z_{Qi} = c_{Qs}\}}\right).
     $$
  2. Joint-indicator double-product form
     (`Papers.arxiv_2310_06690.qamEncoderMeasure_real_singleton_jointIndicator`): keeping the
     product $\mathbb{I}\{z_{Ii} = c_{Ir}\} \cdot \mathbb{I}\{z_{Qi} = c_{Qs}\}$ from Eq. (28) in
     both exponents inside $\prod_r \prod_s$.

### 2. Omitted Conditional-Variance Offset $+ k \sigma_1^2$ in Appendix D Eq. (32) (and Display Typo in Eq. (31) Step `(b)`)

- **Compiled source location (`arXiv:2310.06690v2`)**: Section III-C, Eq. (11)
  (`conference_101719.tex`, line 509) and Appendix D, Proof of
  Corollary 1, Eq. (31) (lines 1438–1446) and Eq. (32) (lines 1529–1530).
- **Note**: Under the Section III-C isotropic Gaussian posterior assumption
  $p(\mathbf{x} \mid \hat{\mathbf{z}}) = \mathcal{N}(\boldsymbol{\mu}(\hat{\mathbf{z}}),
  \sigma_1^2 \mathbf{I}_{k \times k})$ with $\sigma_1 > 0$ and $k \ge 1$ (Eq. (11)), the
  second-moment identity gives
  $$
  \mathbb{E}_{p(\mathbf{x}, \hat{\mathbf{z}})}\bigl[\|\mathbf{X} - f_\psi(\hat{\mathbf{Z}})\|_2^2\bigr]
  = \mathbb{E}_{p(\hat{\mathbf{z}})}\bigl[\|\boldsymbol{\mu}(\hat{\mathbf{z}}) - f_\psi(\hat{\mathbf{z}})\|_2^2\bigr] + k \sigma_1^2.
  $$
  Consequently, along i.i.d. samples $(\mathbf{x}_n, \hat{\mathbf{z}}_\theta^n)$, the empirical
  mean-square error $\frac{1}{N} \sum_{n=1}^N \|\mathbf{x}_n - f_\psi(\hat{\mathbf{z}}_\theta^n)\|_2^2$
  converges almost surely to
  $\mathbb{E}_{p(\hat{\mathbf{z}})}\bigl[\|\boldsymbol{\mu}(\hat{\mathbf{z}}) - f_\psi(\hat{\mathbf{z}})\|_2^2\bigr] + k \sigma_1^2$,
  whereas Eq. (32) omits the strictly positive variance offset $+ k \sigma_1^2$. (In addition, the
  intermediate integral display in step `(b)` of Eq. (31) on line 1440 writes $(2\pi)^{k/2}\sigma_1$
  and $(2\pi)^{k/2}\sigma_2$ in place of the $k$-dimensional Gaussian normalizing factors
  $(2\pi)^{k/2}\sigma_1^k$ and $(2\pi)^{k/2}\sigma_2^k$; step `(c)` and the final line of Eq. (31)
  hold with $d = \frac{1}{2\sigma_2^2}$ and
  $b = -\frac{k}{2}\log(2\pi\sigma_2^2) - \frac{k\sigma_1^2}{2\sigma_2^2}$.)
- **Lean 4 counterexample**:
  `Papers.arxiv_2310_06690.emp_sourceMse_ne_posteriorMeanMse_counterexample` in
  `Papers/arxiv_2310_06690/ImageLoss.lean` instantiates the JCM Markov chain on $L = 2$ classes,
  $k = 1$ real source dimension, and complex AWGN channel `awgnChannelKernel 1 1` with exact
  posterior $\mathcal{N}(0, 1)$ ($\boldsymbol{\mu} = 0$, $\sigma_1 = 1 > 0$) and decoder mean
  $f_\psi = 0$, showing that $\mathbb{E}_{p(\hat{\mathbf{z}})}[\|\boldsymbol{\mu} - f_\psi(\hat{\mathbf{z}})\|_2^2] = 0$
  while $\frac{1}{N}\sum_{n=1}^N \|\mathbf{x}_n - f_\psi(\hat{\mathbf{z}}_\theta^n)\|_2^2 \to 1 \ne 0$
  almost surely.
- **Amended statements & preservation of Corollary 1**:
  `Papers.arxiv_2310_06690.integral_sourceMse_eq_posteriorMeanMse_add_var` and
  `Papers.arxiv_2310_06690.tendsto_emp_sourceMse_gaussianPosterior_ae` prove the exact $+ k \sigma_1^2$
  strong-law limit. Furthermore,
  `Papers.arxiv_2310_06690.generalLoss_image_eq_populationImageLoss_add_const` and
  `Papers.arxiv_2310_06690.ae_tendsto_empiricalImageLoss_add_const_le_miObj` show that under the
  effective mutual-information weight $\lambda_{\mathrm{MI}} = 2 \sigma_2^2 \lambda$, the
  $+ k \sigma_1^2$ variance term in the empirical MSE cancels identically against the
  $-k \sigma_1^2 / (2 \sigma_2^2)$ term inside $b$, so the empirical loss of Eq. (13) and
  Corollary 1 remains an asymptotically exact estimator of VILB up to a parameter-independent
  additive constant.

## Source & Attribution

- **Title**: *Joint Coding-Modulation for Digital Semantic Communications via Variational Autoencoder*
- **Author(s)**: Yufei Bo, Yiheng Duan, Shuo Shao, Meixia Tao
- **Copyright**: Copyright © 2023 Yufei Bo, Yiheng Duan, Shuo Shao, Meixia Tao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.06690 (`arXiv:2310.06690v2`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Formalized arXiv version**: `arXiv:2310.06690v2` (`conference_101719.tex`).
- **Axiom footprint**: Verified exclusively under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry` declarations and zero external megatheorems.
- **Mathematical coverage**: Sections II (`Proposed JCM Framework`), III (`Variational Learning of
  The JCM Framework`), Appendices A–D (all lemmas, propositions, theorems, corollaries, and proof
  derivations), and the channel transmission-rate definition in Section IV-C (Eq. (20)). Empirical
  neural-network layer tables, optimizer hyperparameter schedules, and simulation benchmark curves
  on CIFAR-10 and Tiny ImageNet in Section IV are outside mathematical formalization scope.
- **Namespace**: Every declaration resides in `namespace Papers.arxiv_2310_06690` and is stated on
  canonical `Mathlib`, `TauCeti`, and `PaperLib` measure-theoretic, probabilistic, and
  information-theoretic carriers (`MeasureTheory.Measure`, `ProbabilityTheory.Kernel`,
  `InformationTheory.klDiv`, `InformationTheory.mutualInfo`, `InformationTheory.relDiffEntropy`,
  `InformationTheory.shannonEntropyReal`, `InformationTheory.multivariateDiffEntropy`,
  `ProbabilityTheory.multivariateGaussian`, `TauCeti.Probability.properComplexGaussianMeasure`,
  `TauCeti.Probability.categoricalMeasure`, `TauCeti.Probability.gumbelMeasure`, and
  `Finset.softmax`).

## Section-to-Module Mapping

| Paper Section / Appendix | Module | Main Formalized Content |
|:--- |:--- |:--- |
| Sec. II-A, II-B, Sec. IV-C Eq. (20), App. A Eq. (23) | `Papers/arxiv_2310_06690/SystemModel.lean` | Average transmit power (`avgTransmitPower`, `SatisfiesAvgPowerConstraint`), SNR (`channelSNR`), proper complex Gaussian AWGN channel (`awgnChannelKernel`, `hasLaw_add_awgnChannelKernel`), Markov chain $\mathbf{S} \to \mathbf{X} \to \mathbf{Z} \to \hat{\mathbf{Z}}$ (`jcmJointLaw`, `jcmReceivedLaw`, `jcmSemanticReceivedLaw`, `jcmSourceReceivedLaw`), MAP decoding (`IsMAPEstimate`, `isMAPEstimate_log_iff`), cascading vs. parallel data processing inequality (`mutualInfo_parallelComp_id_left_le`, `mutualInfo_cascading_le`), mutual-information objective (`miObj`), and transmission rate (`transmissionRate`). |
| Sec. III-A Eqs. (5)–(6), App. A Eqs. (21)–(22) | `Papers/arxiv_2310_06690/PosteriorBound.lean` | Standard-Borel Bayesian posterior kernel (`posteriorKernel`), conditional KL chain rule (`klDiv_map_swap_compProd_eq_lintegral`), Radon–Nikodym decoder density (`decoderDensity`), Barber–Agakov KL gap identity (`toReal_mutualInfo_eq_klDiv_add_variational`), single-term variational bound (`variational_lower_bound`), and a.e. posterior equality characterization (`variational_lower_bound_eq_iff`). |
| Sec. III-A Theorem 1 (Eq. (4)), App. A Lemma 1 (Eqs. (21), (24)) | `Papers/arxiv_2310_06690/VariationalBound.lean` | Entropy constant (`entropyConstant`), simpler bound (`vilbSimple`, `vilbSimple_le_miObj`), operational VILB loss (`generalLoss`, `generalLoss_eq_vilbSimple`, `generalLoss_le_miObj`), exact KL gap (`miObj_eq_vilbSimple_add_klDiv`), sharp equality attainment (`generalLoss_eq_miObj_iff`), sample-level tower expectation (`generalLoss_eq_sample_expectation`), discrete/continuous entropy bridges, and BPSK-Gaussian witness (`jcmGaussianBpsk_generalLoss_lt_and_eq_miObj`). |
| Sec. III-B Eqs. (7)–(10), Props. 1–2, App. B–C Eqs. (26)–(28) | `Papers/arxiv_2310_06690/Modulation.lean` | General $M$-order product constellation law and Markov kernel (`symbolModulatorMeasure`, `encoderModulatorMeasure`, `encoderModulatorKernel`, `encoderModulatorMeasure_real_singleton`), BPSK Bernoulli PMF (`bpskEncoderMeasure_real_singleton`), rectangular $(2K)^2$-QAM product I/Q law (`qamEncoderMeasure`, `indepFun_re_im_qamEncoderMeasure`), repaired factored and joint-indicator QAM PMFs (`qamEncoderMeasure_real_singleton_factored`, `qamEncoderMeasure_real_singleton_jointIndicator`), and Eq. (10) power identity + $4$-QAM counterexample (`qamLiteralEq10Formula_eq_pow`, `qamLiteralEq10Formula_counterexample_fourQAM`). |
| Sec. III-C Eqs. (11)–(13), Cor. 1, App. D Eqs. (29)–(32) | `Papers/arxiv_2310_06690/ImageLoss.lean` | Isotropic Gaussian kernels (`isotropicGaussianKernel`), Gaussian cross-entropy to MSE bound (`gaussian_source_mutualInfo_lower_bound`), discrete $L$-class semantic cross-entropy bound (`discrete_semantic_mutualInfo_lower_bound`), empirical/population image loss (`empiricalImageLoss`, `populationImageLoss`), Kolmogorov SLLN limits (`tendsto_emp_semanticCrossEntropy_ae`, `tendsto_emp_sourceMse_gaussianPosterior_ae`, `tendsto_empiricalImageLoss_ae`), Eq. (32) variance counterexample (`emp_sourceMse_ne_posteriorMeanMse_counterexample`), exact VILB constant/variance cancellation (`generalLoss_image_eq_populationImageLoss_add_const`, `ae_tendsto_empiricalImageLoss_add_const_le_miObj`), and AWGN JCM witness (`imageJcmCorollary_witness`). |
| Sec. III-D Eqs. (14)–(16) | `Papers/arxiv_2310_06690/GumbelMax.lean` | Score-function (REINFORCE) Fréchet derivative interchange (`fderiv_eq_smul_fderiv_log`, `hasFDerivAt_sum_score`, `fderiv_integral_sum_score`), tie nullity under i.i.d. $\mathrm{Gumbel}(0, 1)$ noise (`stdGumbelVecMeasure_ties_eq_zero`, `stdGumbelMatMeasure_ties_eq_zero`), exact Gumbel-Max categorical and multi-symbol constellation sampling (`map_gumbelMaxIndex_stdGumbelVecMeasure`, `map_gumbelSeqSample_stdGumbelMatMeasure`, `integral_encoderModulatorMeasure_eq_gumbelSeqSample`), and BPSK witnesses. |
| Sec. III-D Eqs. (17)–(19) | `Papers/arxiv_2310_06690/GumbelSoftmax.lean` | Gumbel-Softmax continuous relaxation (`gumbelSoftmaxWeight`, `gumbelSoftmaxSymbol`, `gumbelSoftmaxSeq`), zero-temperature hard limit $\rho \to 0^+$ pointwise off ties, a.e., and in expectation (`tendsto_gumbelSoftmaxWeight_nhdsGT_zero`, `ae_tendsto_gumbelSoftmaxSeq_nhdsGT_zero`, `tendsto_integral_gumbelSoftmaxSeq_nhdsGT_zero`), closed-form Fréchet derivative (`hasFDerivAt_gumbelSoftmaxWeight`), Leibniz reparameterization gradient interchange (`fderiv_integral_gumbelSoftmaxSeq`), and BPSK witness (`bpskGumbelSoftmax_reparam_witness`). |

## Source Statement Notes

See `## Formalization Notes` for details on two formula discrepancies in
`arXiv:2310.06690v2` (the uncoupled double-product exponent in Proposition 2 / Eq. (10), and the
omitted $+ k \sigma_1^2$ conditional-variance term in Appendix D Eq. (32) together with its exact
cancellation inside Corollary 1).
