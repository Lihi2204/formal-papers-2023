# Zero-Energy Reconfigurable Intelligent Surfaces (zeRIS)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of *Zero-Energy Reconfigurable Intelligent Surfaces (zeRIS)* (`arXiv:2305.07686v3`) in Lean 4 (`v4.36.0`, `module` system), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record factual mathematical discrepancies and minor hypothesis clarifications identified in the compiled LaTeX source of *Zero-Energy Reconfigurable Intelligent Surfaces (zeRIS)* (`ZERIS_Final.tex`, `arXiv:2305.07686v3`) while constructing the formalization in `Papers/arxiv_2305_07686/`.

### 1. Proposition 1 Folded-Normal Variance Formula (Eq. (21) vs. Appendix A Eq. (50))

- **Compiled statement**: In Proposition 1 (Eq. (21)), the folded-normal variance parameter is printed as
  $$\sigma^2 = \frac{N}{2}\left(\frac{I_2(\kappa)}{I_0(\kappa)(K+1)} + \frac{K}{K+1}\right) = \frac{N}{2}\varphi_2.$$
  By contrast, the proof in Appendix A (above Eq. (50)) states $\sigma^2 = \frac{N}{2}(1 + \varphi_2 - 2\varphi_1^2)$, matching $\mathrm{Var}(\sum_{i=1}^N \cos\Theta_i) = N\bigl(\frac{1+\varphi_2}{2} - \varphi_1^2\bigr)$ proved in `variance_sum_cos_abdiPhase`.
- **Counterexample**:
  - Under Rayleigh NLoS fading ($m = 1$, $\kappa = 0$, $K = 0$), $\varphi_1 = \varphi_2 = 0$, so Proposition 1's printed variance (`abdiPhasorVarPaperEq21`) evaluates to $0$, whereas the true folded-normal variance (`abdiPhasorVar`) is $N/2 > 0$ (`abdiPhasorVarPaperEq21_lt_abdiPhasorVar_rayleigh`). Thus Eq. (21)'s folded-normal CDF formula is singular ($\sigma^2 = 0$ in the denominator $\sqrt{2\sigma^2}$, with right-hand limit $1$ as $\sigma^2 \to 0^+$ for $w_1 > 0$, proved in `tendsto_foldedNormalCdfExpr_zero_nhdsGT`).
  - At strictly positive-variance in-domain parameters with $m \ge 2$ and $\kappa > 0$ (such as Table I's $m = 2$, $\kappa = 3$), $2\varphi_1^2 > 1$, so $0 < \text{abdiPhasorVar} < \text{abdiPhasorVarPaperEq21}$ (`abdiPhasorVar_lt_paperEq21_of_ge_two`), and whenever $\mu \le w_1$ with $0 < \rho < 1$, $0 \le R_{\mathrm{thr}}$, and $\Omega > 0$, `bsPSOutagePaperEq21 < bsPSOutageApprox` (`bsPSOutagePaperEq21_lt_bsPSOutageApprox`, instantiated on `table1BSLink` at $\rho = 1/4, R_{\mathrm{thr}} = 1, m = 2, \Omega = 1, \kappa = 3$ in `bsPSOutagePaperEq21_lt_bsPSOutageApprox_table1`).
- **Formalization**:
  - Corrected expression: `abdiPhasorVar` (`DistributionTheory.lean`) and `bsPSOutageApprox` (`OutageApproximations.lean`).
  - Exact difference identity: `abdiPhasorVarPaperEq21_sub_abdiPhasorVar`.
  - Variance, singularity-limit, and outage disproofs: `abdiPhasorVarPaperEq21_lt_abdiPhasorVar_rayleigh`, `tendsto_foldedNormalCdfExpr_zero_nhdsGT`, `abdiPhasorVar_lt_paperEq21_of_ge_two`, `bsPSOutagePaperEq21_lt_bsPSOutageApprox`, and `bsPSOutagePaperEq21_lt_bsPSOutageApprox_table1` (`OutageApproximations.lean`).

### 2. Proposition 1 Gamma Shape Parameter and Swapped Labels (Eqs. (18)–(19) and Appendix A)

- **Compiled statement**: Proposition 1 (Eq. (18)) prints
  $$k_{\mathrm{PS}} = \frac{N\left(\frac{\Gamma(m + 1/2)}{m}\right)^2}{m - \left(\frac{\Gamma(m + 1/2)}{m}\right)^2},$$
  with $\Gamma(m)$ replaced by $m$ in the ratio denominators inside $k_{\mathrm{PS}}$, whereas $\theta_{\mathrm{PS}}$ (Eq. (19)) and the Appendix A second-order moment-matching derivation use $\Gamma(m + 1/2)/\Gamma(m)$ so that $k_{\mathrm{PS}}\theta_{\mathrm{PS}} = \mathbb{E}[Z_1]$ and $k_{\mathrm{PS}}\theta_{\mathrm{PS}}^2 = \mathrm{Var}[Z_1]$. In addition, Appendix A refers to $k_{\mathrm{PS}}$ as the "scale parameter" and $\theta_{\mathrm{PS}}$ as the "shape parameter", reversing standard Gamma parameterization terminology (used consistently in Section II.D).
- **Counterexample**:
  - At $m = 1/2$, Proposition 1's printed shape formula (`nakagamiSumShapePaperEq18`) evaluates to $-(8/7)N < 0$ (`nakagamiSumShapePaperEq18_neg_half`), outside the positive shape domain $s > 0$ of the Gamma distribution.
  - At the in-domain value $m = 2 \ge 1$, $\Gamma(2) = 1 \neq 2$, so $0 < \text{nakagamiSumShapePaperEq18}\ N\ 2 < \text{nakagamiSumShape}\ N\ 2$ (`nakagamiSumShapePaperEq18_pos_two`, `nakagamiSumShapePaperEq18_lt_nakagamiSumShape_two`). At $m = 2$ and $\kappa = 0$ (where both folded-normal variances coincide and are strictly positive), strict anti-monotonicity of the regularized lower incomplete Gamma function in its positive shape parameter yields `bsPSOutageApprox < bsPSOutagePaperEq17` for every admissible link with $0 < \rho < 1$, $R_{\mathrm{thr}} > 0$, and $\Omega > 0$ (`bsPSOutageApprox_lt_bsPSOutagePaperEq17_two`).
- **Formalization**:
  - Corrected shape parameter: `nakagamiSumShape` (`DistributionTheory.lean`), verified via `matchesRealMomentsUpTo_two_nakagami_sum`.
  - Shape and outage disproofs: `nakagamiSumShapePaperEq18_neg_half`, `nakagamiSumShapePaperEq18_pos_two`, `nakagamiSumShapePaperEq18_lt_nakagamiSumShape_two`, and `bsPSOutageApprox_lt_bsPSOutagePaperEq17_two` (`OutageApproximations.lean`).

### 3. Propositions 2 and 3 Strict Inequality Boundary Condition (Definition 1 / Eq. (15) vs. Proposition 2 / Eq. (24) and Proposition 3 / Eq. (28))

- **Compiled statement**: Definition 1 (Eq. (15)) defines outage using weak inequalities $Q_{q_2} \leq E_{q_2} \cup R_{q_2} \leq R_{\mathrm{thr}}$, matching Proposition 1, Proposition 2's proof (Eq. (25): $\tau \zeta P_t G_t \ell_1 N^2 \leq (1-\tau)NP_e + P_{\mathrm{circ}}$), and Proposition 3's proof (Eq. (32): $\zeta P_t G_t \ell_1 N_1^2 \leq N_2 P_e + P_{\mathrm{circ}}$). However, the piecewise displays in Proposition 2 (Eq. (24), and Eq. (26) in its proof) and Proposition 3 (Eq. (28)) print strict inequalities $N < w_3$ and $N_1 < w_5$ for the deterministic energy-outage branch $= 1$.
- **Counterexample**: At the exact boundary $N = w_3$ (resp. $N_1 = w_5$), $Q_{\mathrm{TS}} = E_{\mathrm{TS}}$ (resp. $Q_{\mathrm{ES}} = E_{\mathrm{ES}}$), so the Definition 1 (Eq. (15)) outage probability is $1$, whereas the strict-inequality branches (`bsTSOutagePaperEq25`, testing Proposition 2's Eq. (24), and `bsESOutagePaperEq28`, testing Proposition 3's Eq. (28)) evaluate to the incomplete Gamma/Nakagami CDF strictly less than $1$.
- **Formalization**:
  - Corrected branch condition `≤`: `bsTSOutageApprox` and `bsESOutageApprox` (`OutageApproximations.lean`), with exact outage theorems `bsTSOutage_exact_of_le` and `bsESOutage_exact_of_le` (`OutageReductions.lean`).
  - Boundary disproofs: `bsTSOutagePaperEq25_lt_bsTSOutageApprox` and `bsESOutagePaperEq28_lt_bsESOutageApprox` (`OutageApproximations.lean`).

### 4. Remark 5 Optimal UE-Side TS Splitting Equation (Eq. (42), following Proposition 5 / Eq. (40))

- **Compiled statement**: Remark 5 (Eq. (42), following Proposition 5, Eq. (40), in Section III.B) sets $w_3 = w_4$ to characterize $\tau_{\mathrm{U}}^{*}$ and prints
  $$\tau_{\mathrm{U}}^{*} - \frac{\zeta\sigma^2 + (N P_e + P_{\mathrm{circ}}) G_r \ell_2}{N P_e + 2^{\frac{R_{\mathrm{thr}}}{1 - \tau_{\mathrm{U}}^{*}}}\zeta\sigma^2} = 0.$$
  Starting from $w_3 = w_4$, where $w_3 = \sqrt{\frac{(1-\tau)N P_e + P_{\mathrm{circ}}}{\tau \zeta P_t G_t \ell_1}}$ and $w_4 = \sqrt{\frac{2^{R_{\mathrm{thr}}/(1-\tau)} - 1}{\gamma_t G \ell}}$, cross-multiplying and solving for $\tau$ gives
  $$((1 - \tau) N P_e + P_{\mathrm{circ}}) G_r \ell_2 = \tau \zeta \sigma^2 \bigl(2^{\frac{R_{\mathrm{thr}}}{1 - \tau}} - 1\bigr),$$
  which rearranges to
  $$\tau - \frac{(N P_e + P_{\mathrm{circ}}) G_r \ell_2}{N P_e G_r \ell_2 + \zeta \sigma^2 \bigl(2^{\frac{R_{\mathrm{thr}}}{1 - \tau}} - 1\bigr)} = 0.$$
  Compared with this exact root condition (`ueTSTradeoffFn`), the printed Eq. (42) adds $\zeta\sigma^2$ to the numerator, drops the factor $G_r \ell_2$ from $N P_e G_r \ell_2$ in the denominator, and prints $2^{R_{\mathrm{thr}}/(1-\tau)}$ without the $-1$ inside the noise term.
- **Counterexample**:
  - Algebraically, for any admissible link with $P_e = 0$, $R_{\mathrm{thr}} > 0$, $\tau < 1$, and $\zeta\sigma^2(2^{R_{\mathrm{thr}}/(1-\tau)} - 1) < P_{\mathrm{circ}} G_r \ell_2$, `ueTSTradeoffFn_lt_paperEq41` proves `ueTSTradeoffFn link Rthr tau < ueTSTradeoffFnPaperEq41 link Rthr tau` (where `ueTSTradeoffFnPaperEq41` encodes Remark 5's Eq. (42)).
  - On the paper's benchmark `table1UELink` configuration with $R_{\mathrm{thr}} = 3.46$, the unique solution `τ_U* = ueTSOptTau table1UELink (346 / 100) ∈ (0, 1)` of $w_3(\tau) = w_4(\tau)$ satisfies `ueTSTradeoffFn table1UELink (346 / 100) τ_U* = 0` (`ueTSOptTau_spec`) and globally minimizes `ueTSOutageApprox` (`ueTSOutageApprox_eq_min`), yet `ueTSTradeoffFnPaperEq41_pos_at_table1UELink_opt` proves `0 < ueTSTradeoffFnPaperEq41 table1UELink (346 / 100) τ_U*`.
- **Formalization**:
  - Corrected fixed-point equation, unique root, and global optimality: `ueTSTradeoffFn`, `ueTS_thresh_eq_iff`, `exists_unique_ueTSOptTau`, `ueTSOptTau`, `ueTSOptTau_spec`, `ueTSOutageApprox_eq_min` (`OptimizationAndAsymmetry.lean`).
  - Disproofs: `ueTSTradeoffFn_lt_paperEq41` and `ueTSTradeoffFnPaperEq41_pos_at_table1UELink_opt` (`OptimizationAndAsymmetry.lean`).

### 5. Element Splitting Bandwidth Factor (`B` in Eq. (12) vs. Section III)

- **Compiled statement**: Eq. (12) prints $R_{\mathrm{ES}} = B \log_2\bigl(1 + \gamma_t G \ell |\sum_{i=N_1+1}^N |h_{1i}||h_{2i}||^2\bigr)$ with a multiplicative bandwidth factor $B$, whereas $R_{\mathrm{PS}}$ (Eq. (3)), $R_{\mathrm{TS}}$ (Eq. (8)), and all Section III derivations ($R_{\mathrm{thr}}$ in bit/s/Hz, Eq. (32), and $w_6$) omit $B$, implicitly normalizing $B = 1$.
- **Formalization**: `esRate` (`ChannelModel.lean`) takes `B : ℝ` explicitly to match Eq. (12), `esRate_le_iff_of_pos` (`OutageApproximations.lean`) handles arbitrary `0 < B`, and `esRate_le_iff` as well as the Section III ES outage theorems (`OutageReductions.lean`) instantiate `B = 1`.

## Source & Attribution

- **Title**: *Zero-Energy Reconfigurable Intelligent Surfaces (zeRIS)*
- **Author(s)**: Dimitrios Tyrovolas, Sotiris A. Tegos, Vasilis K. Papanikolaou, Yue Xiao, Prodromos-Vasileios Mekikis, Panagiotis D. Diamantoulakis, Sotiris Ioannidis, Christos K. Liaskos, George K. Karagiannidis
- **Copyright**: Copyright © 2023 Dimitrios Tyrovolas, Sotiris A. Tegos, Vasilis K. Papanikolaou, Yue Xiao, Prodromos-Vasileios Mekikis, Panagiotis D. Diamantoulakis, Sotiris Ioannidis, Christos K. Liaskos, George K. Karagiannidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.07686 (`arXiv:2305.07686v3`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations are packaged inside `namespace Papers.arxiv_2305_07686` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Exact system-model, stochastic, and optimization theorems**: Every compiled physical-layer formula (Section II), exact outage reduction and inclusion-exclusion factorization (Propositions 1–6), exact small-element boundary regime (`N₂ = 1` in BS-side ES; `N₁ = N₂ = 1` in UE-side ES), threshold monotonicity, closed-form optimal splitting rules (`τ_B*`, `N_{1,B}*`, `ρ_U*`), implicit optimal UE-side TS fixed point (`τ_U*` under the minimal positivity condition `0 < N P_e + P_circ`), and BS-side vs. UE-side deployment asymmetry theorem (Section IV) is proved unconditionally.
- **Approximation steps in Propositions 1–6**: In the paper, closed-form expressions (Propositions 1–6) approximate finite-`N` folded-normal/sum-of-Nakagami distributions by continuous folded-normal, Gamma, and Nakagami-`m` CDFs. These analytical approximations are formalized via:
  1. Exact distribution definitions and CDF formulas (`abdiPhaseMeasure`, `foldedNormalCdfExpr`, `nakagamiSumShape`, `nakagamiSumScale`, `esShape`, `esSecondMoment`, `nakagamiCdfExpr`).
  2. Exact moment-matching theorems (`ProbabilityTheory.MatchesRealMomentsUpTo 2`, exact mean/variance and 2nd/4th-order Nakagami moments, and Abdi phasor moments).
  3. Explicit quantitative `O(N^(-1/2))` Berry–Esseen convergence rates (`bsPSOutage_phasor_re_berry_esseen`, `bsPSOutage_foldedNormal_berry_esseen`, `bsPSOutage_berry_esseen`, `bsPSOutage_phasor_norm_le`, `bsPSOutage_amp_sum_berry_esseen`) using Berry–Esseen bounds.
- **Section IV figures and Monte Carlo simulation plots**: Compiled numerical plot tables (Figs. 2–6) are Monte Carlo / numerical evaluations rather than theorem statements; the theoretical Table I configurations (`table1BSLink`, `table1UELink`) and the deployment asymmetry explained by Section IV are formalized and proved in Lean.
- **Source discrepancies**: Four printing/boundary discrepancies in `arXiv:2305.07686v3` and the Section II Eq. (12) vs. Section III bandwidth normalization convention are documented in `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`ChannelModel.lean`](Papers/arxiv_2305_07686/ChannelModel.lean) | Section II (eqs. 1–14), Section III Defs. 1–2 (eqs. 15–16), Table I | `ZeRISLink`, `AdmissibleLink`, `psRate`, `psEnergyHarvested`, `tsRate`, `tsEnergyHarvested`, `esRate`, `esEnergyHarvested`, `jointOutageProb`, `energyEfficiency`, `table1BSLink`, `table1UELink` |
| [`DistributionTheory.lean`](Papers/arxiv_2305_07686/DistributionTheory.lean) | Appendix A (eqs. 46–56), Section III | `riceFactorApprox`, `abdiPhaseMeasure`, `abdiTrigMoment`, `abdiPhasorMean`, `abdiPhasorVar`, `foldedNormalCdfExpr`, `nakagamiSumShape`, `nakagamiSumScale`, `matchesRealMomentsUpTo_two_nakagami_sum`, `esSecondMoment`, `esFourthMoment`, `esShape`, `matchesRealMomentsUpTo_two_nakagami_sum_sq`, `nakagamiCdfExpr` |
| [`OutageApproximations.lean`](Papers/arxiv_2305_07686/OutageApproximations.lean) | Section III.A–B Props. 1–6 (eqs. 17–45) | `psHarvestThresh`–`esRateThresh` (`w₁`–`w₆`), event equivalences, `bsPSOutageApprox`–`ueESOutageApprox`, formalization notes comparisons, `bsPSEnergyEff`–`ueESEnergyEff` |
| [`OutageReductions.lean`](Papers/arxiv_2305_07686/OutageReductions.lean) | Section III.A–B Props. 1–6, Appendix A | `bsPSOutage_exact_factorization`, `bsPSOutage_berry_esseen`, `bsPSOutage_amp_sum_berry_esseen`, `bsTSOutage_exact_of_le`, `bsESOutage_exact_of_N2_eq_one`, `uePSOutage_exact`, `ueTSOutage_exact`, `ueESOutage_exact_factorization`, `ueESOutage_exact_of_one` |
| [`OptimizationAndAsymmetry.lean`](Papers/arxiv_2305_07686/OptimizationAndAsymmetry.lean) | Section III Remarks 2–5, Section IV | `bsTSOptTau`, `bsESOptN1`, `uePSOptRho`, `exists_unique_ueTSOptTau`, `ueTSOptTau`, `ueTSTradeoffFnPaperEq41_pos_at_table1UELink_opt`, `ZeRISLink.swapPlacement`, `bsSide_ueSide_harvestThresh_asymmetry`, `table1BSLink_harvestThresh_asymmetry`, `bsSide_ueSide_tsOutage_asymmetry`, `table1BSLink_tsOutage_asymmetry` |
