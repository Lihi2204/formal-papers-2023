# Revealing the Impact of SIC in NOMA-ISAC (`arXiv:2302.03656v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chongjun Ouyang, Yuanwei Liu, and Hongwen Yang, *"Revealing the Impact of SIC in NOMA-ISAC"* (`arXiv:2302.03656v1`).

## Formalization Notes

All citations below refer to the compiled LaTeX source `SIC_ISAC.tex` of Chongjun Ouyang, Yuanwei Liu, and Hongwen Yang, *"Revealing the Impact of SIC in NOMA-ISAC"*, `arXiv:2302.03656v1`.

### 1. Missing Transmit Power Factor $p_{\mathrm{c}}$ in the C-SIC MMSE-SIC SINR Expression

- **Source location**: `SIC_ISAC.tex` (`arXiv:2302.03656v1`), Section III-A.2 ("Performance of Communications"), line 197 (immediately preceding Eq. (7)).
- **Note**: The text prints the C-SIC MMSE-SIC SINR of communication user $k$ as
  $$\gamma_{k}^{\mathrm{c}} = \mathbf{h}_k^{\mathsf{H}}\!\left(\mathbf{I} + \sum_{i=1}^{k-1} p_{\mathrm{c}}\mathbf{h}_i\mathbf{h}_i^{\mathsf{H}}\right)^{-1}\mathbf{h}_k,$$
  omitting the leading per-user transmit power factor $p_{\mathrm{c}}$ (where $\mathbb{E}\{\lvert x_{k,l}\rvert^2\} = p_{\mathrm{c}}$ and the additive noise has unit variance). Without the leading $p_{\mathrm{c}}$, the sum-rate chain rule in Eq. (7),
  $$\sum_{k=1}^K \log_2(1 + \gamma_k^{\mathrm{c}}) = \log_2\det(\mathbf{I}_M + p_{\mathrm{c}}\mathbf{H}\mathbf{H}^{\mathsf{H}}),$$
  fails whenever $p_{\mathrm{c}} \ne 1$ and $\mathbf{H} \ne \mathbf{0}$.
- **Lean counterexample & amended identity** ([`ChannelModel.lean`](Papers/arxiv_2302_03656/ChannelModel.lean)):
  - `Papers.arxiv_2302_03656.unscaledPaperSinrCSIC` defines the printed formula without the leading $p_{\mathrm{c}}$, and `Papers.arxiv_2302_03656.unscaledPaperSinrCSIC_counterexample` proves that at $M = 1$, $K = 1$, $\mathbf{H} = \mathbf{I}_1$, and $p_{\mathrm{c}} = 2$,
    $$\sum_{k=1}^1 \log_2(1 + \gamma_k^{\mathrm{c,print}}) = 1 \ne \log_2 3 = \log_2\det(\mathbf{I}_1 + 2\mathbf{I}_1).$$
  - `Papers.arxiv_2302_03656.mmseSicSinrCSIC` includes the leading $p_{\mathrm{c}}$, and `Papers.arxiv_2302_03656.sum_logb_one_add_mmseSicSinrCSIC_eq` (together with `Papers.arxiv_2302_03656.sum_logb_one_add_mmseSicSinrCSIC_perm_eq` for an arbitrary decoding permutation $\sigma \in S_K$) proves the exact chain rule for all $p_{\mathrm{c}} \ge 0$.

### 2. Parenthesization of the Euler–Mascheroni Constant in High-SNR Communication Power Offsets

- **Source location**: `SIC_ISAC.tex` (`arXiv:2302.03656v1`), Section III-A.2 Theorem 3 (Eq. (9), line 236) and Section III-B.1 Theorem 5 (Eq. (11), line 289).
- **Note**: Equations (9) and (11) print the high-SNR communication power offsets as
  $$\mathcal{L}_{\mathrm{c}}^{\mathrm{c}} = \frac{-1}{K}\sum_{k=1}^{K}\left(\log_2 \alpha_k + \sum_{a=1}^{M-k} \frac{a^{-1} - \emph{C}}{\ln 2}\right), \qquad \mathcal{L}_{\mathrm{c}}^{\mathrm{s}} = \frac{1}{L}\sum_{l=1}^{L}\log_2 \varrho_l^2 - \frac{1}{K}\sum_{k=1}^{K}\left(\log_2 \alpha_k + \sum_{a=1}^{M-k} \frac{a^{-1} - \emph{C}}{\ln 2}\right),$$
  where $\emph{C}$ denotes the Euler–Mascheroni constant $\gamma$. For a central complex Wishart matrix $\overline{\mathbf{H}}^{\mathsf{H}}\overline{\mathbf{H}}$ with $\overline{\mathbf{H}} \in \mathbb{C}^{M \times K}$ ($K \le M$), Bartlett's decomposition gives $\mathbb{E}[\ln\det(\overline{\mathbf{H}}^{\mathsf{H}}\overline{\mathbf{H}})] = \sum_{k=1}^K \psi(M - k + 1)$, where the digamma value at a positive integer is $\psi(M - k + 1) = -\gamma + \sum_{a=1}^{M-k} a^{-1}$. Placing $-\emph{C}$ inside the inner sum $\sum_{a=1}^{M-k}$ scales $\gamma$ by $M - k$ rather than $1$ (in particular, when $M = k$, the empty sum vanishes and the $-\gamma/\ln 2$ term is dropped).
- **Lean counterexample & amended identity** ([`ErgodicCommRate.lean`](Papers/arxiv_2302_03656/ErgodicCommRate.lean)):
  - `Papers.arxiv_2302_03656.unadjustedPaperCommPowerOffsetCSIC` defines the printed formula with $-\gamma / \ln 2$ inside the inner sum, and `Papers.arxiv_2302_03656.unadjustedPaperCommPowerOffsetCSIC_counterexample` proves that for $M = 1$, $K = 1$, and $\alpha_1 = 1$, the printed formula evaluates to $0$ whereas the true high-SNR power offset is $\gamma / \ln 2 > 0$.
  - `Papers.arxiv_2302_03656.commPowerOffsetCSIC` and `Papers.arxiv_2302_03656.commPowerOffsetSSIC` place $-\gamma$ outside the inner harmonic sum, and `Papers.arxiv_2302_03656.tendsto_ergodicCommRateCSIC_sub_asymptotic` / `Papers.arxiv_2302_03656.tendsto_ergodicCommRateSSIC_sub_asymptotic` prove the resulting high-SNR affine asymptotics for all $1 \le K \le M$ and $\alpha_k > 0$.

## Source & Attribution

- **Title**: *Revealing the Impact of SIC in NOMA-ISAC*
- **Author(s)**: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2302.03656 (`arXiv:2302.03656v1`); arXiv cs.IT (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, covariance and mutual-information derivations, spectral water-filling optimizations, Rayleigh outage diversity bounds, central complex Wishart log-determinant expectations, high-SNR slope/power-offset asymptotics, time-sharing and FDSAC rate-region comparisons (Sections II–IV and Appendices A–C), Section V system parameter instantiations (`sectionFive_benchmark_witness`, matching the analytical curves plotted in Figures 2–4), and statement discrepancy repairs are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2302_03656`.

## Section-to-Module Map

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II-A & II-B: Uplink signal model (Eqs. (1)–(2)) & two-stage C-SIC / S-SIC decompositions (Eqs. (6), (12)) | [`Papers/arxiv_2302_03656/ChannelModel.lean`](Papers/arxiv_2302_03656/ChannelModel.lean) | `uplinkReceivedSignal`, `targetResponseMatrix`, `postCSICSignal`, `postSSICSignal` |
| Section III-A.2: MMSE-SIC SINR, sum-rate chain rule (Eq. (7)), decoding-order invariance & Note 1 | [`Papers/arxiv_2302_03656/ChannelModel.lean`](Papers/arxiv_2302_03656/ChannelModel.lean) | `mmseSicSinrCSIC`, `sum_logb_one_add_mmseSicSinrCSIC_eq`, `sum_logb_one_add_mmseSicSinrCSIC_perm_eq`, `unscaledPaperSinrCSIC_counterexample` |
| Section III-B.1: S-SIC effective slot noise variance & per-slot / block-averaged communication sum rates | [`Papers/arxiv_2302_03656/ChannelModel.lean`](Papers/arxiv_2302_03656/ChannelModel.lean) | `ssicSlotNoiseVar`, `sumCommRateSSICSlot`, `sumCommRateSSIC` |
| Section III-A.1, Lemma 1 & Appendix A: C-SIC interference covariance & complex MIMO Gaussian sensing MI rate | [`Papers/arxiv_2302_03656/MutualInformationRates.lean`](Papers/arxiv_2302_03656/MutualInformationRates.lean) | `csicInterfNoiseVar`, `sensingRateCSIC`, `integral_csicEffNoise_mul_conj_eq`, `mutualInfo_complexMimoJointLaw`, `mutualInfo_pi_complexMimoJointLaw_bits_per_slot` |
| Section III-B.1, Lemma 2 & Appendix C: S-SIC interference-plus-noise second-order covariance identity | [`Papers/arxiv_2302_03656/MutualInformationRates.lean`](Papers/arxiv_2302_03656/MutualInformationRates.lean) | `ssicEffNoise`, `integral_ssicEffNoise_eq_zero`, `integral_ssicEffNoise_mul_conj_eq` |
| Section III-A.1 Theorem 1 & Section III-B.2 Theorem 6: Water-filling sensing rate optimization & high-SNR asymptotics (Eqs. (3)–(5), (13)–(15)) | [`Papers/arxiv_2302_03656/SensingWaterfilling.lean`](Papers/arxiv_2302_03656/SensingWaterfilling.lean) | `waterfillingLevel`, `waterfillingAlloc`, `waterfillingAlloc_optimal`, `exists_waveform_with_gram_diagonal`, `maxSensingRateCSIC_eq_waterfilling`, `maxSensingRateSSIC_eq_waterfilling`, `tendsto_maxSensingRateCSIC_sub_asymptotic`, `tendsto_maxSensingRateSSIC_sub_asymptotic` |
| Section III-A.2 Theorem 2 & Section III-B.1 Theorem 4: Rayleigh channel ensemble & outage diversity order `M K` | [`Papers/arxiv_2302_03656/OutageDiversity.lean`](Papers/arxiv_2302_03656/OutageDiversity.lean) | `rayleighChannelMatrixMeasure`, `outageProbCSIC`, `outageProbCSIC_isTheta_rpow`, `tendsto_neg_log_outageProbCSIC_div_log`, `outageProbSSIC`, `outageProbSSIC_sandwich`, `outageProbSSIC_isTheta_rpow`, `tendsto_neg_log_outageProbSSIC_div_log` |
| Section III-A.2 Theorem 3, Section III-B.1 Theorem 5 & Appendix B: Wishart log-det expectation, high-SNR ergodic CR asymptotics (Eqs. (9), (11)) & Note 2 | [`Papers/arxiv_2302_03656/ErgodicCommRate.lean`](Papers/arxiv_2302_03656/ErgodicCommRate.lean) | `integral_log_gammaNat_eq_digamma`, `integral_logb_det_conjTranspose_mul_self_stdRayleigh`, `ergodicCommRateCSIC`, `ergodicCommRateSSIC`, `tendsto_ergodicCommRateCSIC_sub_asymptotic`, `tendsto_ergodicCommRateSSIC_sub_asymptotic`, `unadjustedPaperCommPowerOffsetCSIC_counterexample` |
| Section III-C Corollaries 1–2, Section III-D Corollaries 3–5, Section IV Corollaries 6–7 & Section V parameters | [`Papers/arxiv_2302_03656/OrderingAndRateRegion.lean`](Papers/arxiv_2302_03656/OrderingAndRateRegion.lean) | `sensingPowerOffsetGap`, `tendsto_maxSensingRateSSIC_sub_maxSensingRateCSIC`, `commPowerOffsetGap`, `tendsto_ergodicCommRateCSIC_sub_ergodicCommRateSSIC`, `isacRateRegion`, `tendsto_neg_log_outageProbTimeSharing_div_log`, `tendsto_timeSharingErgodicCommRate_sub_asymptotic`, `tendsto_timeSharingSensingRate_sub_asymptotic`, `fdsacRateRegion`, `tendsto_neg_log_fdsacOutageProb_div_log`, `tendsto_fdsacErgodicCommRate_sub_asymptotic`, `tendsto_fdsacMaxSensingRate_sub_asymptotic`, `fdsacRateRegion_endpoints_mem_isacRateRegion`, `eventually_fdsacPoint_mem_isacRateRegion`, `sectionFive_benchmark_witness` |

See `## Formalization Notes` for two typographical discrepancies in printed expressions in `arXiv:2302.03656v1` together with Lean counterexamples and amended statements.
