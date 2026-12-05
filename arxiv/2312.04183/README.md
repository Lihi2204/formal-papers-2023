# Formalization of `arXiv:2312.04183v3`

Lean 4 formalization of *Enhanced Uplink Data Detection for Massive MIMO with 1-Bit ADCs: Analysis
and Joint Detection* (`arXiv:2312.04183v3`, submitted 2026-03-24, updated 2026-03-26).

## Source & Attribution

- **Title**: *Enhanced Uplink Data Detection for Massive MIMO with 1-Bit ADCs: Analysis and Joint Detection*
- **Author(s)**: Amin Radbord, Italo Atzeni, Antti Tölli
- **Copyright**: Copyright © 2023 Amin Radbord, Italo Atzeni, Antti Tölli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.04183 (`arXiv:2312.04183v3`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, counterexamples, and non-vacuity witnesses compile
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical content**:
  - **System model & BLMMSE channel estimation** (Sections I, II, II-A): 1-bit complex ADC
    quantizer $Q(\cdot)$, correlated Rayleigh fading block covariance
    $\mathbf{C}_{\mathbf{h}} = \mathrm{blkdiag}(\mathbf{C}_{\mathbf{h}_1}, \ldots, \mathbf{C}_{\mathbf{h}_K})$,
    Kronecker pilot matrices $\bar{\mathbf{P}}$, Bussgang gain $\mathbf{A}_{\mathrm{p}}$,
    closed-form arcsine-law covariance matrices $\mathbf{C}_{\mathbf{r}_{\mathrm{p}}}$ and
    $\mathbf{C}_{\mathbf{r}\mathbf{r}_{\mathrm{p}}}$, and BLMMSE estimator
    $\hat{\mathbf{h}}, \hat{\mathbf{h}}_k, \hat{\mathbf{H}}$.
  - **16-QAM constellation & conventional receivers** (Sections II-B, III-A): normalized 16-QAM
    constellation $\mathcal{S}$ with amplitude shells $\mathcal{S}^{(1)}, \mathcal{S}^{(2)}, \mathcal{S}^{(3)}$
    and unit average energy, uplink data signal $\mathbf{y} = \sqrt{\rho}\,\mathbf{H}\mathbf{x} + \mathbf{z}$,
    MRC/ZF/MMSE receivers, and canonical proper complex Gaussian laws (`channelLaw`, `pilotNoiseLaw`,
    `dataNoiseLaw`, `channelNoiseLaw`) with `CFC.sqrt` whitening.
  - **MRC expectation theorem & Appendix A** (Section III-A, Theorem 1, Appendix A Proposition 1):
    real multivariate Gaussian sign correlation law, channel whitening and sign cross-correlation
    symmetries, closed-form covariance identities for $\mathbf{C}_{\mathbf{r}_{\mathrm{p}}}$ and
    $\mathbf{C}_{\mathbf{r}\mathbf{r}_{\mathrm{p}}}$, and the trace formula for
    $\mathsf{E}_k^{(\mathrm{MRC})}(\mathbf{x}, \mathbf{P})$.
  - **Asymptotic orthogonality & Appendix B** (Section III-B, Lemma 1, Appendix B):
    Bussgang noise covariance $\mathbf{C}_{\mathbf{n}}$, estimator weight matrices $\mathbf{X}_k$,
    quadratic expansion of $\hat{\mathbf{h}}_k^{\mathrm{H}}\hat{\mathbf{h}}_{k'}$, i.i.d. Rayleigh
    quantized pilot correlation matrix $\boldsymbol{\Phi}$, circulant/DFT orthogonality, and
    almost-sure convergence over `Measure.infinitePi` via the strong law of large numbers, paired
    with explicit pilot counterexamples.
  - **ZF and MMSE closed-form approximations** (Section III-B): Bochner integrability of
    $\hat{x}_k^{(\mathrm{ZF})}$ and $\hat{x}_k^{(\mathrm{MMSE})}$, exact orthogonal-column
    reductions, general-$K$ and two-UE rank-one Sherman–Morrison / Woodbury decompositions, and
    the closed-form formulas `zfClosedFormApprox` and `mmseClosedFormApprox` (formalizing the
    paper's asymptotic scaling formulas Eq. (24) and Eq. (28) via exact definitions alongside
    exact orthogonal-limit reductions).
  - **LMMD receiver design & Appendix C** (Section IV, Appendix C): shifted $\mathcal{N}(0, 1/2)$
    moments, exact conditional data moments $\mathbf{C}_{\mathbf{y}\mid\mathbf{x}}$,
    $\mathbf{C}_{\mathbf{y}\mathbf{r}\mid\mathbf{x}}$, $\mathbf{C}_{\mathbf{r}\mid\mathbf{x}}$,
    average quantized covariance $\mathbf{C}_{\mathbf{r}}$, Bussgang gain $\mathbf{G}(\mathbf{x})$
    and orthogonality $\mathbb{E}_{\mathbf{z}}[\mathbf{d}\mathbf{y}^{\mathrm{H}}\mid\mathbf{x}] = \mathbf{0}$,
    degeneracy of unconstrained Eq. (29) at $\mathbf{V} = \mathbf{0}$, and stochastic dispersion
    minimization with exact Moore–Penrose pseudoinverse optimality.
  - **Data detection strategies & RML** (Section V, Table I, Appendix D): E-SUD, H-SUD
    (Eq. (36)), genie-aided SUD, JD, $N$-JD, the $N = 1$ H-SUD equivalence (Section V-B / Section VI),
    Table I cardinality and search-complexity counts, and the realified RML objective (Appendix D).
- **Discrepancies repaired and documented**: Three discrepancies in `arXiv:2312.04183v3`
  (Appendix B Eq. (67), Section III-B Lemma 1 / Appendix B Eq. (75), and Section IV Eq. (31)) have
  formal counterexamples and repaired formulations; see [Formalization Notes](#formalization-notes).
- **Non-formalized empirical/narrative sections**: Section I (literature survey and motivation),
  Section VI (Figs. 1–9 Monte Carlo SER simulation curves and scatter plots under the one-ring
  model and Zadoff–Chu sequences, except for the formal $N = 1$ $N$-JD/H-SUD equivalence noted
  above), and Section VII (narrative conclusions) contain empirical evaluations and commentary
  rather than formal mathematical claims.

## Module Architecture

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Papers.«arxiv-2312.04183»`](Papers/arxiv_2312_04183/) | Umbrella export | Public re-export of all eight modules |
| [`SystemModel.lean`](Papers/arxiv_2312_04183/SystemModel.lean) | Sec. I Notation, Sec. II, II-A, III-A | `phiErf`, `omegaArcsin`, `oneBitQuantizeScalar`, `channelBlockCov`, `kroneckerPilot`, `pilotBussgangGain`, `quantizedPilotCovClosedForm`, `quantizedCrossCovClosedForm`, `blmmseChannelEstMat` |
| [`ConstellationAndReceivers.lean`](Papers/arxiv_2312_04183/ConstellationAndReceivers.lean) | Sec. II-B, III-A | `qam16Constellation`, `avgEnergy_qam16Constellation`, `receivedDataVec`, `mrcReceiver`, `zfReceiver`, `mmseReceiver`, `channelNoiseLaw` |
| [`MrcExpectation.lean`](Papers/arxiv_2312_04183/MrcExpectation.lean) | Sec. III-A (Theorem 1), App. A (Proposition 1) | `integral_sign_dotProduct_mul_sign_dotProduct_multivariateGaussian`, `integral_quantizedPilotVec_mul_star_eq_closedForm`, `expectedSoftSymbolMRC_canonical_eq_formula`, `mrcExpectation_nonvacuity_witness` |
| [`AsymptoticOrthogonality.lean`](Papers/arxiv_2312_04183/AsymptoticOrthogonality.lean) | Sec. III-B (Lemma 1), App. B | `bussgangPilotNoiseCov`, `blmmseChannelEstInner_bussgangExpansion`, `pilotQuantizedCorrMat`, `pilotCorrBilin_eq_zero_of_isCirculant_dftPilotVec`, `tendsto_ae_channelEst_asymptoticOrthogonality_infinitePi_dft` |
| [`PilotCounterexamples.lean`](Papers/arxiv_2312_04183/PilotCounterexamples.lean) | Sec. III-B (Lemma 1), App. B Notes | `expectedChannelEstNormSq_offDiag_counterexample`, `bussgangExpansion_missingRho_counterexample`, `circulantGramPilot_asymptoticOrthogonality_counterexample`, `nonCirculantUnitPilot_asymptoticOrthogonality_counterexample` |
| [`ConventionalApprox.lean`](Papers/arxiv_2312_04183/ConventionalApprox.lean) | Sec. III-B (Eqs. (21)–(28)) | `expectedSoftSymbolZF`, `expectedSoftSymbolMMSE`, `zfClosedFormApprox_iidRayleigh`, `mmseGram_inv_eq_sherman_morrison`, `mmseClosedFormApprox_iidRayleigh`, `conventionalApprox_nonvacuity_witness` |
| [`LmmdReceiver.lean`](Papers/arxiv_2312_04183/LmmdReceiver.lean) | Sec. IV, App. C & Notes | `condCrossDataQuantizedCov`, `condQuantizedDataCov`, `dataBussgangGain`, `lmmdReceiver`, `lmmdReceiverExact`, `lmmdStochasticDispersion_strict_min_of_posDef`, `exists_condCrossDataQuantizedCov_diag_ne_literal_paper`, `exists_lmmdCrossMoment_ne_exact_qam16`, `lmmd_nonvacuity_witness` |
| [`DataDetection.lean`](Papers/arxiv_2312_04183/DataDetection.lean) | Sec. V, Table I, Sec. VI, App. D | `IsEsudMinimizer`, `IsHsudMinimizer`, `IsGenieMinimizer`, `IsJdMinimizer`, `IsNjdMinimizer`, `isNjdMinimizer_of_isNjdClosestSet_one`, `rmlSearchComplexity`, `rmlObjective`, `IsRmlMinimizer`, `exists_joint_detectors_qam16_two_by_two` |

## Upstream Libraries Reused

- **Mathlib**: `Matrix` (`PosDef`, `NonsingularInverse`, `Trace`, `Block`, `Vec`), continuous
  functional calculus (`CFC.sqrt`), `gaussianReal`, `Measure.infinitePi`, `iIndepFun_infinitePi`,
  `strong_law_ae`, and `Real.log` / `Real.arcsin`.
- **TauCeti**: `TauCeti.Analysis.SpecialFunctions.Erf`, `TauCeti.Analysis.Complex.Euclidean.{Space,Matrix}`,
  `TauCeti.Analysis.Matrix.Sqrt`, `TauCeti.LinearAlgebra.Matrix.Realify`,
  `TauCeti.MeasureTheory.Function.Sign`, `TauCeti.Probability.Distributions.Gaussian.{Affine,Independence,Multivariate,Cdf}`,
  `TauCeti.Probability.Distributions.Gaussian.ProperComplex.{Basic,Affine,Moments}`, and
  `TauCeti.Probability.Distributions.TruncatedNormal.Moments`.
- **PaperLib**: `PaperLib.Probability.Distributions.GaussianSign` and
  `PaperLib.LinearAlgebra.Matrix.{CirculantSpectral,Woodbury,GeneralizedInverse,DiagDominant}`.

## Formalization Notes

This document records three literal statement discrepancies observed in the compiled source
`Final_version.tex` (`arXiv:2312.04183v3`, submitted 2026-03-24, updated 2026-03-26) of Amin
Radbord, Italo Atzeni, and Antti Tölli, *"Enhanced Uplink Data Detection for Massive MIMO with
1-Bit ADCs: Analysis and Joint Detection"*, together with their formalized counterexample theorems
and repaired counterparts inside `Papers.«arxiv-2312.04183»` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

*(Note: Two typographical discrepancies present in `arXiv:2312.04183v1`—an off-diagonal index in
Appendix B Eq. (69) and a missing conjugate on the diagonal real part in Appendix C Eq. (79)—were
already corrected by the authors in `arXiv:2312.04183v3`. Their corresponding sanity-check theorems
`expectedChannelEstNormSq_offDiag_counterexample` in `PilotCounterexamples.lean` and
`exists_condCrossDataQuantizedCov_diag_ne_literal_paper` in `LmmdReceiver.lean` are retained in
the formalization as regression checks.)*

---

### 1. Omitted $\rho$ Factor in the Bussgang Quadratic Expansion (Appendix B, Eq. (67))

- **Source location**: Appendix B, Eq. (67) (`Final_version.tex`, `arXiv:2312.04183v3`).
- **Discrepancy**: In expanding
  $\hat{\mathbf{h}}_k^{\mathrm{H}} \hat{\mathbf{h}}_{k'} = \rho\,\mathbf{r}_{\mathrm{p}}^{\mathrm{H}}\mathbf{X}_k^{\mathrm{H}}\mathbf{X}_{k'}\mathbf{r}_{\mathrm{p}}$
  with $\mathbf{r}_{\mathrm{p}} = \sqrt{\rho}\,\mathbf{A}_{\mathrm{p}}\bar{\mathbf{P}}^*\mathbf{C}_{\mathbf{h}}^{1/2}\bar{\mathbf{h}} + \mathbf{C}_{\mathbf{n}}^{1/2}\bar{\mathbf{n}}$,
  the fourth term in Eq. (67) is written as
  $\bar{\mathbf{n}}^{\mathrm{H}}\mathbf{C}_{\mathbf{n}}^{1/2}\mathbf{X}_k^{\mathrm{H}}\mathbf{X}_{k'}\mathbf{C}_{\mathbf{n}}^{1/2}\bar{\mathbf{n}}$,
  omitting the overall scaling factor $\rho$ (which is subsequently restored in Eq. (71)).
- **Counterexample theorem**:
  `Papers.«arxiv-2312.04183».bussgangExpansion_missingRho_counterexample`
  ([`PilotCounterexamples.lean`](Papers/arxiv_2312_04183/PilotCounterexamples.lean)) constructs $\rho = 2$, $K = M = \tau = 2$,
  $\mathbf{C}_{\mathbf{h}_k} = \mathbf{I}_2$, `witnessPilotMat`, $\bar{\mathbf{h}} = \mathbf{0}$, and
  an explicit $\bar{\mathbf{n}}$ with positive definite $\mathbf{C}_{\mathbf{n}} = (5 - 8/\pi)\mathbf{I}_2$,
  showing $q = \bar{\mathbf{n}}^{\mathrm{H}}\mathbf{C}_{\mathbf{n}}^{1/2}\mathbf{X}_0^{\mathrm{H}}\mathbf{X}_0\mathbf{C}_{\mathbf{n}}^{1/2}\bar{\mathbf{n}} \neq 0$
  and $\hat{\mathbf{h}}_0^{\mathrm{H}}\hat{\mathbf{h}}_0 = 2q \neq q$.
- **Repaired theorem**:
  `Papers.«arxiv-2312.04183».blmmseChannelEstInner_bussgangExpansion`
  ([`AsymptoticOrthogonality.lean`](Papers/arxiv_2312_04183/AsymptoticOrthogonality.lean)) includes the factor $\rho$ on the
  noise quadratic term, matching Eq. (71).

---

### 2. Sufficiency of Circulant $\mathbf{P}\mathbf{P}^{\mathrm{H}}$ in Lemma 1 and Appendix B Eq. (75)

- **Source location**: Section III-B, Lemma 1 (Eq. (23)) and Appendix B, Eq. (75)
  (`Final_version.tex`, `arXiv:2312.04183v3`).
- **Discrepancy**: Lemma 1 states that the 1-bit BLMMSE channel estimates of two UEs $k \neq k'$ are
  almost surely asymptotically orthogonal as $M \to \infty$ "if $\mathbf{P}$ is chosen such that
  $\mathbf{P}\mathbf{P}^{\mathrm{H}}$ is circulant", and Appendix B Eq. (75) asserts that
  circulant $\mathbf{P}\mathbf{P}^{\mathrm{H}}$ implies
  $\mathbf{p}_k^{\mathrm{T}} \boldsymbol{\Phi}^{-1} \mathbf{p}_{k'}^* = 0$. However, while
  circulant $\mathbf{P}\mathbf{P}^{\mathrm{H}}$ forces $\boldsymbol{\Phi}$ to be circulant, orthogonal
  pilot columns need not remain in orthogonal eigenspaces of $\boldsymbol{\Phi}$ when a unitary
  rotation mixes distinct DFT modes (because $\boldsymbol{\Phi}$ applies componentwise nonlinear
  $\Omega(\cdot)$ transformations and therefore is generally not proportional to
  $\mathbf{P}\mathbf{P}^{\mathrm{H}}$).
- **Counterexample theorem**:
  `Papers.«arxiv-2312.04183».circulantGramPilot_asymptoticOrthogonality_counterexample` and
  `Papers.«arxiv-2312.04183».pilotCorrBilin_circulantGramPilot_ne_zero`
  ([`PilotCounterexamples.lean`](Papers/arxiv_2312_04183/PilotCounterexamples.lean)) exhibit an explicit $3 \times 2$ pilot
  matrix `circulantGramPilot` (unitary $2 \times 2$ Hadamard rotation of two $3$-point DFT columns)
  with constant row power $\sum_k |P_{u,k}|^2 = 2$, orthogonal columns
  $\mathbf{P}^{\mathrm{H}}\mathbf{P} = 3\mathbf{I}_2$, and circulant $\mathbf{P}\mathbf{P}^{\mathrm{H}}$,
  yet at $\rho = 1$ the positive definite matrix $\boldsymbol{\Phi}$ satisfies
  $\mathbf{p}_1^{\mathrm{T}}\boldsymbol{\Phi}^{-1}\mathbf{p}_0^* \neq 0$, so almost-sure convergence
  of `normalizedChannelEstInner` to $0$ on `iidRayleighAntennaProductLaw` fails. (In addition,
  `nonCirculantUnitPilot_asymptoticOrthogonality_counterexample` provides a $4 \times 2$
  unit-modulus orthogonal pilot matrix witnessing the negative part of Lemma 1 that asymptotic
  orthogonality does not hold in general.)
- **Repaired theorems**:
  `Papers.«arxiv-2312.04183».isCirculant_pilotQuantizedCorrMat_of_isCirculant`,
  `Papers.«arxiv-2312.04183».pilotCorrBilin_eq_zero_of_mulVec_eq_smul`,
  `Papers.«arxiv-2312.04183».pilotCorrBilin_eq_zero_of_isCirculant_dftPilotVec`,
  `Papers.«arxiv-2312.04183».tendsto_ae_channelEst_asymptoticOrthogonality_infinitePi`, and
  `Papers.«arxiv-2312.04183».tendsto_ae_channelEst_asymptoticOrthogonality_infinitePi_dft`
  ([`AsymptoticOrthogonality.lean`](Papers/arxiv_2312_04183/AsymptoticOrthogonality.lean)) prove exact vanishing of
  $\mathbf{p}_k^{\mathrm{T}}\boldsymbol{\Phi}^{-1}\mathbf{p}_{k'}^*$ and almost-sure asymptotic
  orthogonality via `Measure.infinitePi` SLLN under the sharp hypothesis that $\mathbf{p}_{k'}^*$
  is an eigenvector of $\boldsymbol{\Phi}^{-1}$ orthogonal to $\mathbf{p}_k$ (in particular, for
  distinct DFT pilot columns).

---

### 3. Nonzero Conditional Distortion Mean in the Closed-Form LMMD Receiver (Section IV, Eq. (31))

- **Source location**: Section IV, Eq. (31) and Appendix C (`Final_version.tex`,
  `arXiv:2312.04183v3`).
- **Discrepancy**: Setting the derivative of Eq. (30) to zero gives the exact
  normal equation $\mathbf{C}_{\mathbf{r}}\mathbf{V}^{\star} = \mathbb{E}_{\mathbf{x},\mathbf{z}}[\mathbf{r}\mathbf{e}(\mathbf{x})^{\mathrm{H}}]$.
  In substituting the conditional Bussgang decomposition $\mathbf{r} = \mathbf{G}(\mathbf{x})\mathbf{y} + \mathbf{d}$,
  Eq. (31) drops the conditional distortion mean $\mathbb{E}_{\mathbf{z}}[\mathbf{d}\mid\mathbf{x}]$
  and writes
  $$\mathbf{V}^{(\mathrm{LMMD})} = \frac{\sqrt{\rho}}{L^K}\mathbf{C}_{\mathbf{r}}^{\dagger}\sum_{\mathbf{x}\in\mathcal{S}^K}\mathbf{G}(\mathbf{x})\hat{\mathbf{H}}\mathbf{x}\mathbf{e}(\mathbf{x})^{\mathrm{H}}.$$
  While Bussgang orthogonality guarantees $\mathbb{E}_{\mathbf{z}}[\mathbf{d}\mathbf{y}^{\mathrm{H}}\mid\mathbf{x}] = \mathbf{0}$,
  the conditional mean $\mathbb{E}_{\mathbf{z}}[\mathbf{y}\mid\mathbf{x}] = \sqrt{\rho}\,\mathbf{H}\mathbf{x}$
  is generally nonzero, so $\mathbb{E}_{\mathbf{z}}[\mathbf{d}\mid\mathbf{x}] = \mathbb{E}_{\mathbf{z}}[\mathbf{r}\mid\mathbf{x}] - \sqrt{\rho}\,\mathbf{G}(\mathbf{x})\mathbf{H}\mathbf{x}$
  does not vanish in general and shifts the cross-moment away from the exact minimizer.
- **Counterexample theorems**:
  `Papers.«arxiv-2312.04183».exists_bussgang_condDataMean_ne` and
  `Papers.«arxiv-2312.04183».exists_lmmdCrossMoment_ne_exact_qam16`
  ([`LmmdReceiver.lean`](Papers/arxiv_2312_04183/LmmdReceiver.lean)) prove:
  1. For $M = K = 1$, $\rho = 1$, $\mathbf{H} = \mathbf{I}_1$, $\mathbf{x} = [1]$, we have
     $\mathbb{E}_{\mathbf{z}}[r_0\mid\mathbf{x}] \neq \sqrt{\rho}\,(\mathbf{G}(\mathbf{x})\mathbf{H}\mathbf{x})_0$
     and $\mathbb{E}_{\mathbf{z}}[d_0\mid\mathbf{x}] \neq 0$.
  2. For $M = K = \tau = 1$, $\rho = 1$, $\mathbf{C}_{\mathbf{h}} = \mathbf{I}_1$,
     $\mathbf{P} = \mathbf{I}_1$, $\hat{\mathbf{H}} = \mathbf{H} = \mathbf{I}_1$, and 16-QAM
     $\mathcal{S}$ with $\mathbf{e}(\mathbf{x}) = \mathbf{e}^{(\mathrm{MRC})}(\mathbf{x})$,
     $\mathbf{C}_{\mathbf{r}}$ is positive definite, yet `lmmdCrossMoment ≠ lmmdExactCrossMoment`,
     `lmmdReceiver` fails the normal equation, and `lmmdReceiverExact` achieves strictly smaller
     dispersion on both `lmmdDispersionObjective` and `lmmdStochasticDispersion` than
     `lmmdReceiver`.
- **Repaired definitions and theorems**:
  `Papers.«arxiv-2312.04183».lmmdExactCrossMoment`,
  `Papers.«arxiv-2312.04183».lmmdReceiverExact`,
  `Papers.«arxiv-2312.04183».lmmdExactCrossMoment_sub_lmmdCrossMoment_eq_distortion`, and
  `Papers.«arxiv-2312.04183».lmmdStochasticDispersion_strict_min_of_posDef`
  ([`LmmdReceiver.lean`](Papers/arxiv_2312_04183/LmmdReceiver.lean)) preserve both the literal paper formula `lmmdReceiver`
  and the exact normal-equation minimizer `lmmdReceiverExact` using
  $\mathbb{E}_{\mathbf{z}}[\mathbf{r}\mid\mathbf{x}] = \sqrt{\frac{\rho K + 1}{2}}\Phi(\boldsymbol{\zeta})$.
