# Novel Expressions for the Outage Probability and Diversity Gains in Fluid Antenna System

Lean 4 formalization of `arXiv:2309.08441v1` by José David Vega-Sánchez, Arianna Estefanía
López-Ramírez, Luis Urquiza-Aguiar, and Diana Pamela Moya Osorio.

## Formalization Notes

Source: José David Vega-Sánchez, Arianna Estefanía López-Ramírez, Luis Urquiza-Aguiar, and Diana
Pamela Moya Osorio, *"Novel Expressions for the Outage Probability and Diversity Gains in Fluid
Antenna System"*, `arXiv:2309.08441v1` (`Main.tex`).

Two typographical discrepancies in intermediate display equations of `arXiv:2309.08441v1` were
identified during formalization. In both cases, the authors' own subsequent or headline equations
in `Main.tex` reflect the intended expressions, and both literal printed formulas are accompanied
by compiling counterexamples in `Papers/arxiv_2309_08441/MGCOutage.lean`.

### 1. Nakagami-$m$ Envelope Prefactor and Exponent in Equations (5) and (7)

- **Location**: Section III.A, Eq. (5) (`Main.tex:224–226`) and Eq. (7)
  (`Main.tex:237–239`), compared against Appendix A, Eq. (12) (`Main.tex:373–375`).
- **Note**: Equations (5) and (7) print the outer prefactor and integration power as
  \[
    \frac{2^m m}{\Gamma(m)\Omega_1^{2m}} \int_0^{\sqrt{\cdots}} r_1^{2m}
    \exp\!\left(-\frac{m r_1^2}{\Omega_1^2}\right) \cdots \mathrm{d}r_1
  \]
  (along with a misplaced closing parenthesis after the first argument of $Q_m$, and `\sqrt{x}` for
  `\sqrt{x_j}` in Eq. (7)). For a Nakagami-$m$ envelope $R_1 \sim \mathrm{Nakagami}(m,
  \Omega_1^2)$, the probability density on $(0, \infty)$ has prefactor $\frac{2 m^m}{\Gamma(m)
  \Omega_1^{2m}}$ and power $r_1^{2m - 1}$, which is the exact form used by the authors in
  Appendix A, Eq. (12) (`Main.tex:373`). With $r_1^{2m}$ in place of $r_1^{2m - 1}$, the
  integral scales at $0^+$ as $O(x^{K m + 1/2}) = o(x^{K m})$ rather than $a_{0,j} x^{K m}$ in
  Eq. (13).
- **Counterexample**: `Papers.arxiv_2309_08441.literalPaperBranchIntegral_not_isEquivalent_a0Branch`
  (`Papers/arxiv_2309_08441/MGCOutage.lean`) proves that for $K = 1$, $m = 1$, and $\Omega_1 = 1$,
  `literalPaperBranchIntegral` is bounded above by $\frac{2}{3} x^{3/2}$ for $x > 0$ and is not
  asymptotically equivalent at $0^+$ to $a_{0,1} x^{1} = x$.
- **Resolution**: `branchFASCDF` and `nonDiversityFASOP` (`Papers/arxiv_2309_08441/Defs.lean`) use
  the Nakagami-$m$ density factor $\frac{2 m^m}{\Gamma(m)\Omega_1^{2m}} r_1^{2m - 1}$ from
  Eq. (12), verified in `cdf_fasGain_fasBranchPortMeasure` and
  `branchFASCDF_one_eq_cdf_map_sq` to equal the exact cumulative distribution function of the
  correlated Nakagami-$m$ port model.

### 2. Uncancelled $\Gamma(\alpha_j^{\mathrm{FAS}})$ Factors and Reciprocal Convention in Equation (16)

- **Location**: Appendix A, Eq. (15a) (`Main.tex:412–414`), Eq. (16)
  (`Main.tex:421–423`), and `Main.tex:434`, compared against Proposition 1, Eq. (10a)
  (`Main.tex:267`).
- **Note**: In Eq. (15a), $\widetilde{c}_0 = \Gamma(\alpha_{\mathrm{MGC}})
  \beta_{\mathrm{MGC}}^{\alpha_{\mathrm{MGC}}}$ is placed in the denominator of $\widetilde{f}(x)
  \simeq x^{\widetilde{d}_0} / \widetilde{c}_0$, whereas Eq. (16) defines $c_0$ as the
  numerator coefficient $f(x) \simeq c_0 x^{d_0}$ via
  \[
    c_0 = \frac{\prod_{j=1}^M \left[\frac{1}{\Gamma(\alpha_j^{\mathrm{FAS}})
      (\beta_j^{\mathrm{FAS}})^{\alpha_j^{\mathrm{FAS}}}}\right]}
      {\Gamma\!\left(\sum_{j=1}^M \alpha_j^{\mathrm{FAS}}\right)}.
  \]
  When convolving $M$ independent Gamma densities $f_j(x) \simeq \frac{x^{\alpha_j - 1}}
  {\Gamma(\alpha_j)\beta_j^{\alpha_j}}$, the Beta-integral factors $\prod_{j=1}^M
  \Gamma(\alpha_j)$ cancel the $\Gamma(\alpha_j)$ denominators, yielding numerator coefficient
  $\frac{\prod_{j=1}^M (\beta_j^{\mathrm{FAS}})^{-\alpha_j^{\mathrm{FAS}}}}
  {\Gamma(\sum_{j=1}^M \alpha_j^{\mathrm{FAS}})} = \widetilde{c}_0^{-1}$, which is the exact
  calibration yielding Proposition 1's stated formula Eq. (10a) for $\beta_{\mathrm{MGC}}$.
- **Counterexamples**: For $M = 2$, $\alpha_j = 3$, and $\beta_j = 1$,
  `Papers.arxiv_2309_08441.literalApeq5Coeff_ne_matchedGammaCoeff` proves
  `literalApeq5Coeff α β ≠ 1 / (Γ(∑ α_j) * ∏ β_j^{α_j})` ($1/480 \ne 1/120$), and
  `Papers.arxiv_2309_08441.literalApeq5Coeff_ne_mgcApproxPDFDenom` proves
  `literalApeq5Coeff α β ≠ Γ(∑ α_j) * ∏ β_j^{α_j}` ($1/480 \ne 120$).
- **Resolution**: `betaMGC` (`Papers/arxiv_2309_08441/Defs.lean`) formalizes Eq. (10a)
  verbatim, `prod_a0Branch_mul_gamma_div_eq_mgcCoeff` proves the Stage-2 CDF coefficient
  cancellation matching Eq. (10a) and Eq. (15b), and
  `prod_betaBranch_inv_rpow_div_gamma_eq_inv_mgcApproxPDFDenom` (`Papers/arxiv_2309_08441/MGCOutage.lean`)
  proves the exact Stage-2 PDF denominator identity matching Eq. (10a) and Eq. (15a).

## Source & Attribution

- **Title**: *Novel Expressions for the Outage Probability and Diversity Gains in Fluid Antenna System*
- **Author(s)**: José David Vega-Sánchez, Arianna Estefanía López-Ramírez, Luis Urquiza-Aguiar, and Diana Pamela Moya Osorio
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2309.08441 (`arXiv:2309.08441v1`); arXiv cs.IT (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, propositions, remarks, and appendix derivations from Sections II, III, and
Appendix A of `arXiv:2309.08441v1` are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems or open-conjecture hypotheses:

- **System & Channel Models (Section II, Eqs. (1)–(4))**: Non-diversity FAS port
  selection `fasGain`, received SNR `fasSNR`, $M$-branch maximum-gain combining branch and sum
  gains `mgcBranchGain` and `mgcFasGain`, and received MGC SNR `mgcFasSNR`, together with transmit
  power / AWGN noise identities (`fasSNR_div_eq`, `mgcFasSNR_div_eq`).
- **Exact Outage Distributions & Spatial Correlation (Section III.A, Eqs. (5)–(8))**:
  Clarke-type spatial correlation `spatialCorrelationSq` (`0 ≤ μ² ≤ 1`, and `μ² < 1` whenever
  `2 ≤ L` and `W ≠ 0`), the canonical correlated Nakagami-$m$ $K$-port probability measure
  `fasBranchPortMeasure` whose maximum gain `fasGain` has exact CDF `branchFASCDF`
  (`cdf_fasGain_fasBranchPortMeasure`) and exact non-diversity outage probability
  `nonDiversityFASOP` (`nonDiversityOutageProb_eq_nonDiversityFASOP`), and Brennan's simplex
  integral identity (`cdf_mgcFasGain_eq_setIntegral_simplex`, `mgcSimplex_eq_iteratedBounds`) for
  arbitrarily correlated branches admitting a joint density.
- **Stage 1 & Stage 2 Asymptotic Matching (Section III.B & Appendix A, Proposition 1 & Remark 1)**:
  Closed-form incomplete-Gamma evaluation of the envelope integral $I_1$
  (`apeq1Integral_eq_lowerIncompleteGamma`), non-asymptotic Marcum-$Q$ envelope bounds and
  small-argument branch CDF equivalence $F_{g_j^{\mathrm{FAS}}}(x) \sim a_{0,j} x^{K m_j}$ at $0^+$
  (`branchFASCDF_isEquivalent_nhdsGT_zero`), Stage-1 Gamma CDF matching
  (`branchFASCDF_isEquivalent_gammaScaleMeasure`), and Stage-2 sum matching proving that under the
  canonical independent-tube / correlated-port measure `mgcPortMeasure` (and general independent
  sub-FAS tube families), the exact MGC sum CDF is asymptotically equivalent at $0^+$ to
  `mgcApproxCDF` and the exact high-SNR outage probability is asymptotically equivalent as
  $\overline{\gamma} \to \infty$ to the single incomplete-Gamma expression `mgcApproxOP`
  (`cdf_mgcFasGain_mgcPortMeasure_isEquivalent_mgcApproxCDF`,
  `mgcPortMeasure_outageProb_isEquivalent_mgcApproxOP_atTop`,
  `mgcApproxOP_eq_cdf_gammaScaleMeasure`). In Stage 2, $\beta_{\mathrm{MGC}}$ calibrates the sum
  of independent branch Gamma laws while retaining full intra-branch spatial correlation
  $\mu_{k,j}^2$ within each sub-FAS tube; furthermore, replacing $(m_j!)^{K-1}$ in Eq. (10c)
  by $\Gamma(m_j + 1)^{K-1}$ extends all results from positive integer $m_j$ (`a0Branch_natCast`)
  to arbitrary real fading severity $m_j > 0$.
- **High-SNR Outage Asymptotics & Diversity Order (Proposition 2 & Remark 2, Eq. (11))**:
  Asymptotic equivalence `mgcApproxOP ~ mgcAsymptoticOP` (and exact outage equivalence under
  `mgcPortMeasure`) as $\overline{\gamma} \to \infty$, array-gain factorization
  $\mathrm{OP}^\infty = G_c \overline{\gamma}^{-G_d}$ (`mgcAsymptoticOP_eq_arrayGain_mul_rpow`),
  high-SNR log-log slope convergence to $G_d = \alpha_{\mathrm{MGC}}$
  (`tendsto_neg_log_mgcApproxOP_div_log_atTop`), homogeneous fading reduction $G_d = L m$ when
  $L = M K$ (`alphaMGC_const_eq_mul`), and $M = 1$ specialization to `nonDiversityFASOP`.
- **Numerical Section Boundary (Section IV)**: Empirical Monte Carlo simulation plots in Section IV
  (`Figures 1–4`) are outside theorem scope; the concrete parameter configuration of Figure 1
  (`M = 2`, `K = 5`, `L = 10`, `W = 2` so sub-FAS length `W / M = 1`, `m = 1`, `Ω = 1`) is verified
  analytically in `fig1IntendedDomainWitness`.

## Module Structure

- `Papers/arxiv_2309_08441.lean`: Top-level umbrella module.
- `Papers/arxiv_2309_08441/Defs.lean`: Channel gains, spatial correlation bounds, exact branch
  integrals, asymptotic-matching parameters, and closed-form approximate/asymptotic outage defs.
- `Papers/arxiv_2309_08441/BranchAsymptotics.lean`: Stage-1 integral identities, Marcum-$Q$
  envelope sandwich, and branch Gamma CDF asymptotic matching (Appendix A, Stage 1).
- `Papers/arxiv_2309_08441/ChannelModel.lean`: Canonical correlated Nakagami-$m$ port measure,
  exact branch CDF and non-diversity outage theorems, Brennan simplex identity, and multi-tube
  product measure.
- `Papers/arxiv_2309_08441/MGCOutage.lean`: Proposition 1, Remark 1, Proposition 2, Remark 2,
  Figure 1 intended-domain witness, and formalization notes counterexamples.
- [Formalization Notes](#formalization-notes): Notes on typographical discrepancies in
  `arXiv:2309.08441v1`.

### Reusable Prerequisite Modules Added to `PaperLib`

- `PaperLib/Analysis/SpecialFunctions/MarcumQExt.lean`: Real-order Marcum $Q$-function
  `Real.marcumQReal`, Poisson--Gamma series and modified Bessel integral representations, and
  small-argument envelope bounds and asymptotic equivalences for `TauCeti.lowerIncompleteGamma`
  and `1 - Real.marcumQReal`.
- `PaperLib/Probability/Distributions/OriginConvolution.lean`: Small-argument ($0^+$)
  cumulative distribution asymptotics for pairwise, sequential, and finite independent sums of
  nonnegative random variables, specialized to `ProbabilityTheory.gammaScaleMeasure` and
  `ProbabilityTheory.finiteGammaConv`.
