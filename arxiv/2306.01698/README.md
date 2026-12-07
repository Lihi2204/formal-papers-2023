# *Universality Conjectures for Activated Random Walk* (`arXiv:2306.01698v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lionel Levine and Vittoria Silvestri, *"Universality Conjectures for
Activated Random Walk"* (`arXiv:2306.01698v2`, *Probability Surveys* 2024).

## Formalization Notes

**Authors**: Lionel Levine, Vittoria Silvestri
**Source**: `arXiv:2306.01698v2` (https://arxiv.org/abs/2306.01698, DOI: https://doi.org/10.1214/24-ps25)

### 1. Unrestricted Box Size in Conjecture 27 and Question 28

- **Compiled Location**: `universality-conjectures-ARW_arxiv_v1.tex`,
  Section 8.2, Conjecture 27 (lines 636–643),
  and Section 8.3, Question 28 (lines 668–674).
- **Statement in Source**: For $\zeta < \zeta_c$ and **any** box
  $B = [0, \ell_1 - 1] \times \cdots \times [0, \ell_d - 1] \subset \mathbb{Z}_L^d$, the source
  displays
  $$\operatorname{Var}(|\phi_{\zeta L^d}|_B) = \Theta(\ell_1 \cdots \ell_d) \qquad \text{and} \qquad \operatorname{Var}_{\eta \sim \nu_{L, \zeta}}(|\eta|_B) = \Theta(\ell_1 \cdots \ell_d)$$
  with implied constants depending only on $d, \lambda, \zeta$, without placing an upper bound on
  the box volume $|B| = \prod_{i=1}^d \ell_i$ relative to the torus volume $L^d$ (and without
  writing $0 < \zeta$ or $\zeta \le 1$ explicitly in the display).
- **Obstruction and Counterexample**: Because both the free chain $\phi_m$ and the wake-chain
  stationary distribution $\nu_{L, \zeta}$ conserve total particle number on the torus
  $\mathbb{Z}_L^d$ ($|\phi_m|_{\mathbb{Z}_L^d} = |\eta|_{\mathbb{Z}_L^d} = m$ almost surely for
  $m = \lfloor \zeta L^d \rfloor \le L^d$):
  1. For the full torus $B = \mathbb{Z}_L^d$ ($\ell_1 = \cdots = \ell_d = L$), the particle count
     $|\cdot|_B$ is almost surely constant and its variance is identically $0$ for every $d \ge 1$,
     $L \ge 1$, $\lambda > 0$, and $m \le L^d$ (proved in
     `Papers.arxiv_2306_01698.torusBoxVariance_full_eq_zero`), falsifying any positive lower
     bound $c L^d$.
  2. Even when restricted to strict sub-boxes $B \subsetneq \mathbb{Z}_L^d$, taking $d = 1$ and
     $B = [0, L - 2]$ ($\ell_1 = L - 1$, $L \ge 2$) gives
     $|\eta|_B = m - \mathbf{1}_{\{\eta(L-1) = \mathfrak{s}\}}$ almost surely, so
     $\operatorname{Var}(|\eta|_B) \le 1/4$ uniformly in $L$ for both the free chain and the wake
     stationary law (`Papers.arxiv_2306_01698.torusBoxVariance_pred_oneDim_le_quarter`), which
     precludes any linear lower bound $c(L - 1)$ as $L \to \infty$ for every $\lambda > 0$ and
     $\zeta \in [0, 1]$ (`Papers.arxiv_2306_01698.not_unrestricted_subbox_linear_lower_bound`).
  3. At $m = 0$ (e.g. $\zeta = 0$ or $L$ so small that $\lfloor \zeta L^d \rfloor = 0$), every box
     $B \subseteq \mathbb{Z}_L^d$ has variance $0$ (`Papers.arxiv_2306_01698.torusBoxVariance_zero_eq_zero`).
- **Repair in Formalization**: `Papers.arxiv_2306_01698.FreeChainHyperuniformityProp` and
  `Papers.arxiv_2306_01698.WakeChainHyperuniformityProp` (`Papers/arxiv_2306_01698/Hyperuniformity.lean`)
  state the subcritical $\Theta(\prod_{i=1}^d \ell_i)$ bounds for boxes bounded away from the full
  torus via $2 \prod_{i=1}^d \ell_i \le L^d$ (matching the paper's half-torus test boxes in
  Figures 8 and 9) with $0 < \zeta < \zeta_c$ and
  $L \ge \max(L_0, 2)$, and the critical/supercritical $O((\prod_{i=1}^d \ell_i)^{1-\varepsilon})$
  upper bound for $\zeta_c \le \zeta \le 1$ and $L \ge 2$.

## Source & Attribution

- **Title**: *Universality Conjectures for Activated Random Walk*
- **Author(s)**: Lionel Levine, Vittoria Silvestri
- **Copyright**: Copyright © 2024 Lionel Levine, Vittoria Silvestri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.01698 (`arXiv:2306.01698v2`); DOI: https://doi.org/10.1214/24-ps25; *Probability Surveys* 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conditional Hypotheses

This formalization covers the paper's Activated Random Walk reductions, Kolmogorov projective-limit
constructions, Markovian Abelian identities, exact sampling uniqueness, Følner bounds, hockey-stick
proof, wake-chain primitivity, dense-indistinguishability implications, i.i.d. linear-variance
computation, and `d = 2` non-vacuity witnesses in `namespace Papers.arxiv_2306_01698`.

Conjectures and open questions from the paper (`Conjectures 1–27` and `Questions 14, 22, 28`) are
formalized as `Prop` predicates inside `namespace Papers.arxiv_2306_01698` (building on canonical
`ARWHockeyStickConjecture` and `ARWDenseIndistinguishableConjecture` predicates in `PaperLib`).
Empirical simulation figures and Monte Carlo correlation tables in Sections 2–9 (including Section 9
`Tables 1–3`) report numerical observations rather than mathematical theorems and lie outside the
deductive scope of the formalization.

## Module Overview

All five formalized sections live inside `namespace Papers.arxiv_2306_01698` under `Papers/arxiv_2306_01698/`.

### `Papers/arxiv_2306_01698/PointAndMultipleSources.lean` (Sections 2–3)
- Point-source aggregate density (Conjecture 1, `IsAggregateDensity`, uniqueness `IsAggregateDensity.unique`),
- Macroscopic weak-`*` uniformity (Conjecture 2, `WeakStarTendsto`, `HasUniformRescaledAggregate.unique`),
- Microscopic limit (Conjecture 3) and Kolmogorov projective-limit extension (`existsUnique_pointSourceMicroscopicLimit`),
- Translation invariance (Conjecture 4) and bulk aggregate density (Conjecture 5, `pointSource_origin_sleepProb_eq_aggregateDensity`),
- Multiple-source quadrature domains (Conjecture 6, `IsQuadratureDomain`, `volume_eq_of_isQuadratureDomain`, `volume_sdiff_eq_zero_of_isQuadratureDomain`) and universal microstructure (Conjecture 7), plus `exists_d2_pointAndMultipleSources_witness`.

### `Papers/arxiv_2306_01698/StationaryErgodic.lean` (Section 4)
- Rolla–Sidoravicius–Zindy threshold density universality and uniqueness (Theorem 8, `rsz_thresholdDensity_universality`, `existsUnique_rsz_thresholdDensity`),
- Stationary ergodic `ARWState` laws and independent Poisson sprinkling (`IsErgodicARWStateLawOfDensity`, `poissonSprinkleFieldLaw`, `sprinkleARWConfig`),
- Infinite-volume stabilization under subcritical Poisson sprinkling (`ae_fixatesLocallyState_poissonSprinkle`), thermodynamic box stabilization coupling (`ae_eventually_box_terminalBoolConfig_poissonSprinkle`),
- Universal limit of subcritical measures (Conjecture 9, `IsSubcriticalUniversalLimit.unique`, `existsUnique_subcriticalUniversalLimit_iff`) and `exists_d2_stationaryErgodic_witness`.

### `Papers/arxiv_2306_01698/WiredMarkovChain.lean` (Section 5)
- Commutation of single-site wired operators (`wiredLatticeSingleSite_comm`) and Levine–Liang Exact Sampling (Proposition 10, `wiredLattice_exactSampling_stationary`, `wiredLattice_exactSampling_unique_singleSite`, `wiredLattice_exactSampling_unique_uniform`),
- Følner box exhaustions (`isFolnerExhaustion_latticeBox`), stationary density bounds and uniqueness (Conjecture 11, `IsWiredStationaryDensity.bounds`, `IsWiredStationaryDensity.unique`), density coincidence (Conjecture 12),
- Infinite-volume wired limit via Kolmogorov extension (Conjecture 13, `existsUnique_wiredInfiniteVolumeLimit`), measure coincidence (Question 14), and wired bulk density (Conjecture 15),
- Rolla–Tournier inequality (Theorem 16), hockey-stick conjecture (Conjecture 17), full Markov contradiction proof of `ζ_w = ζ_c` (Proposition 18, `wiredThresholdDensity_eq_arwCriticalDensity_of_hockeyStick`), ball mixing-time cutoff (Conjecture 19, `WiredBallCutoffProp.tendsto_mixingTime_div`), incompressibility (Conjecture 20), and `exists_d2_wiredMarkovChain_witness`.

### `Papers/arxiv_2306_01698/FreeAndWakeChains.lean` (Sections 6–7)
- Free Markov chain sample space, mass conservation `|φ_k| = |φ_0| + k` and finite stabilization (`ae_freeChainTrajectory_count_eq`), walk counts `U_k` and threshold time `τ_f` (`ae_freeStepWalkCount_card_eq_top`, `ae_freeThresholdTime_le_card`), Abelian average reduction (`torusFreeChainLaw_eq_average_torusSleepLaw`), concentration conjecture (Conjecture 21), and slow/fast stabilization transition (Question 22),
- Wake Markov chain on `FixedCountConfig`, entrywise positivity, primitivity, and unique stationary law (`wakeMatrix_entry_pos`, `isPrimitive_wakeMatrix`, `existsUnique_stationary_wakeMatrix`, `wakeStationaryLaw_eq_mixture_torusSleepLaw`),
- Full proofs that dense indistinguishability (Conjecture 24) implies free–wake total-variation equivalence (Conjecture 23, `freeWakeTvEquivalence_of_denseIndistinguishable`) and instantaneous supercritical wake mixing `t_mix = 1` (Conjecture 25, `wakeFastMixing_of_denseIndistinguishable`, `wakeMatrix_mixingTime_eq_one_of_denseIndistinguishable`), plus `exists_nontrivial_freeAndWake_witness`.

### `Papers/arxiv_2306_01698/Hyperuniformity.lean` (Section 8)
- Wired chain hyperuniformity (Conjecture 26, `cubeCountVariance`, `WiredHyperuniformityProp.sublinear_volume_ratio`) contrasted with the proved i.i.d. linear-variance benchmark `p(1 - p)L^d` (`cubeCountVariance_iidBernoulliLatticeLaw`),
- Free-chain and wake-chain box hyperuniformity dichotomies (Conjecture 27, Question 28),
- Full-torus zero-variance conservation (`torusBoxVariance_univ_eq_zero`, `torusBoxVariance_full_eq_zero`), zero-particle edge case (`torusBoxVariance_zero_eq_zero`), and strict-subbox counterexample bounds (`torusBoxVariance_pred_oneDim_le_quarter`, `not_unrestricted_subbox_linear_lower_bound`), plus `exists_d2_hyperuniformity_witness`.

## Reusable `PaperLib` Modules

Six companion library modules in `PaperLib/Probability/InteractingParticleSystem/ActivatedRandomWalk/`
support this formalization:
- `ThresholdSharpness` (Rolla–Sidoravicius–Zindy pillars, unique critical density, and `lam ≤ 0` / non-ergodic sharpness counterexamples),
- `FlatInstructionStream` (general `ARWState` stabilization, exact active superposition, and flat-stream memorylessness),
- `WiredSampling` (single-site commutation, exact sampling stationarity, and Doeblin uniqueness),
- `WiredChain` (positive lattice cube conservation bounds, wired threshold density, and `ARWHockeyStickConjecture`),
- `ConservativeStabilization` (finite-graph conservative stabilization dichotomy, discrete torus laws, and `ARWDenseIndistinguishableConjecture`),
- `WiredNonFixation` (Rolla–Tournier lower bound pillar, sub-threshold retention limits, and `lam ≤ 0` / `t > 1` sharpness results).
