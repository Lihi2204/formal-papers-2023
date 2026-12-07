# Multi-Population Opinion Dynamics Model (`arXiv:2311.16986v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, models, propositions, theorems, examples, and analytical case-study regimes in *Multi-population opinion dynamics model* (`arXiv:2311.16986v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2311_16986`.

## Formalization Notes

- **Filippov differential inclusions**: Discontinuous bounded-confidence cutoffs (`d(x, y) ≤ ε`) and population-threshold kernels (`W_p(μ, ν) ≤ σ` or `> σ`) are formalized via Filippov essential convexification (`filippovConvexification`, `IsFilippovSolution`, `IsNonautFilippovSolution` built on `PaperLib.Analysis.ODE.FilippovSignum`), matching the citation to Filippov in the proof of Proposition 2.2. When kernels are locally Lipschitz, `localKernel_unique_c1_of_locallyLipschitz` recovers classical $C^1$ solutions and uniqueness.
- **Stubbornness range**: Section 2 introduces $\alpha_i \in [0, 1]$; our well-posedness and $\Omega^N$-invariance theorems generalize this standing range to $\alpha_i \ge 0$ (`exists_escape_omega_of_neg_stubbornness` verifies sharpness when $\alpha < 0$).
- **One-dimensional Wasserstein formulas and typographical conventions**: In Section 3 (lines 519–522), the display integral over $\Omega = [-1, 1]$ holds directly for CDFs at $p = 1$ (`dist_omegaWasserstein_one_eq_setIntegral_cdf`, since CDFs of $\Omega$-supported probability measures agree outside $[-1, 1]$), while for $1 \le p < \infty$ quantile functions are integrated over $(0, 1)$ with values in $\Omega$ (`dist_omegaWasserstein_eq_quantile_rpow`). Similarly, in Examples 4.1–4.2 and Subsection 7.1, the threshold condition written $W_p(\mu_{\mathcal{X}_t^i}, \mu_{\mathcal{X}_t^j}) \le \sigma_i$ inside identity-invariant kernels $K(\mu_0^{\Lambda(i)}, \mu_0^{\Lambda(j)}, \sigma_i)$ is formalized on the initial group distributions $W_p(\mu_0^{\Lambda(i)}, \mu_0^{\Lambda(j)}) \le \sigma_i$ matching the surrounding model equations, and `\eqref{def-empirical}` averages over $k \in \Lambda(j)$ (`subpopEmpiricalMeasure`).

The notes below record two statement discrepancies identified while formalizing Tigran Bakaryan, Yuliang Gu, Naira Hovakimyan, Tarek Abdelzaher, and Christian Lebiere, *Multi-population opinion dynamics model* (`arXiv:2311.16986v1`, `Multi-population-v2.tex`), together with the corresponding counterexamples and amended hypotheses verified in Lean 4 under standard Lean axioms.

---

### 1. Smoothness Condition in Section 5.2, Example 5.3

- **Source location**: `Multi-population-v2.tex` (`arXiv:2311.16986v1`), Section 5.2, Assumption 1 (`\label{assump-Lip-ker}`, lines 844–846) and Example 5.3 (`\label{exam-ass-Lip-ker}`, lines 847–850).
- **Source statement**: Assumption 1 requires $\varepsilon > 0$, $\kappa_d(\cdot, \varepsilon) \in C^1(\mathbb{R}^2)$, global Lipschitz continuity of $\kappa_d(\cdot, \varepsilon)$ and $\kappa_d^e(x, y, \varepsilon) = \kappa_d(x, y, \varepsilon) y$ on $\mathbb{R}^2$, and bounds $c \le \kappa_d(x, y, \varepsilon) \le 1$ for some $c > 0$. Immediately afterward, Example 5.3 presents as an instance satisfying Assumption 1 any function $\kappa_d(\cdot, \varepsilon)$ that is Lipschitz on $[-2, 2]^2$, equal to $c > 0$ outside $[-2, 2]^2$ (written $x, y \in \mathbb{R} \setminus [-2, 2]$), and bounded in $[c, 1]$ on $\mathbb{R}^2$.
- **Note**: Even under the exterior-complement reading $(x, y) \in \mathbb{R}^2 \setminus [-2, 2]^2$, Lipschitz continuity restricted to $[-2, 2]^2$ together with constancy outside $[-2, 2]^2$ and values in $[c, 1]$ allows jump discontinuities across $\partial([-2, 2]^2)$; moreover, even imposing global Lipschitz continuity on all of $\mathbb{R}^2$ allows piecewise-linear corners where $C^1(\mathbb{R}^2)$ differentiability fails:
  1. `Papers.arxiv_2311_16986.boxStepKernel_satisfies_example_hypotheses_and_not_isIntegratedLocalKernel` (`Papers/arxiv_2311_16986/IntegratedMeanFieldKernels.lean`): `boxStepKernel`, equal to $1$ on $[-2, 2]^2$ and $1/2$ outside $[-2, 2]^2$, is $0$-Lipschitz on $[-2, 2]^2$, equals $c = 1/2 > 0$ outside $[-2, 2]^2$, and takes values in $[1/2, 1] \subseteq [0, 1]$, yet is discontinuous on $\mathbb{R}^2$ and therefore does not satisfy `IsIntegratedLocalKernel`.
  2. `Papers.arxiv_2311_16986.not_isIntegratedLocalKernel_boxTentKernel` (`Papers/arxiv_2311_16986/IntegratedMeanFieldKernels.lean`): `boxTentKernel(x, y) = 1/2 + (1/4)\max(0, 2 - \max(\lvert x\rvert, \lvert y\rvert))` is globally $(1/4)$-Lipschitz on $\mathbb{R}^2$, equals $1/2$ outside $[-2, 2]^2$, and takes values in $[1/2, 1]$, yet is not $C^1$ at the origin ridge and therefore does not satisfy `IsIntegratedLocalKernel`.
- **Formalized resolution**: Adding $C^1(\mathbb{R}^2)$ regularity (`ContDiff ℝ 1 (Function.uncurry κ)`) to constancy outside $[-2, 2]^2$ and bounds in $[c, 1]$ ($c > 0$) yields a valid sufficient criterion for Assumption 1 (`Papers.arxiv_2311_16986.isIntegratedLocalKernel_of_c1_const_outside_box`), inhabited by smooth non-constant bumped Gaussian kernels (`Papers.arxiv_2311_16986.isIntegratedLocalKernel_bumpGaussianKernel`).

---

### 2. Range Bound on the Decaying Factor $\beta_i(t)$ in Section 4 (`\eqref{multi-p-invar}`)

- **Source location**: `Multi-population-v2.tex` (`arXiv:2311.16986v1`), Section 4, `\eqref{multi-p-invar}` and normalization formula $Z_\beta$ (lines 555–565).
- **Source statement**: Equation `\eqref{multi-p-invar}` defines the identity-invariant multi-population dynamics
  $$\frac{\mathrm{d}X_t^i}{\mathrm{d}t} = -\alpha_i X_t^i + \frac{\alpha_i}{Z_\beta} \sum_{\Lambda(j) \in I} \beta_i(t) K(\mu_0^{\Lambda(i)}, \mu_0^{\Lambda(j)}, \sigma_i) \sum_{j \in \Lambda(j)} \kappa_d(X_t^i, X_t^j, \varepsilon_i) X_t^j$$
  with normalization constant $Z_\beta = \sum_{j=1}^N K(\mu_0^{\Lambda(i)}, \mu_0^{\Lambda(j)}, \sigma_i)\kappa_d(X_t^i, X_t^j, \varepsilon_i)$ omitting $\beta_i(t)$, and remarks without specifying range bounds on $\beta_i(t)$ that well-definiteness of `\eqref{multi-p-invar}` (including invariance of $\Omega^N = [-1, 1]^N$) follows from Proposition 5.2.
- **Note**: Because $\beta_i(t)$ multiplies the normalized interaction average without appearing in $Z_\beta$ or scaling the $-\alpha_i X_t^i$ damping term, the convex-hull invariance argument requires $0 \le \beta_i(t) \le 1$ (as well as measurability in $t$ for the non-autonomous differential inclusion). Whenever $\beta_i(t) > 1$ on a positive-duration interval, trajectories starting in $\Omega^N$ can leave $\Omega^N$ even when every standing assumption of the paper holds:
  1. `Papers.arxiv_2311_16986.identityInvariant_escape_of_strictAnti_beta` (`Papers/arxiv_2311_16986/IdentityInvariant.lean`): with $N = 1$, $P = 1$, $\alpha_1 = 1 \in [0, 1]$, $\sigma_1 = 1 > 0$, $\varepsilon_1 = 1 > 0$, $\mu_0 = \delta_0$ supported in $\Omega = [-1, 1]$, $K_d \equiv 1$, $\kappa_d \equiv 1 \in [0, 1]$, $X_0 = 1 \in \Omega$, and the smooth, strictly positive, strictly decreasing decaying factor $\beta_1(t) = 2 e^{-t} \to 0$, the closed-form trajectory $X_t = \exp(2(1 - e^{-t}) - t)$ solves `\eqref{multi-p-invar}` globally on $[0, \infty)$ and leaves $\Omega = [-1, 1]$ at $t_1 = \log(3/2) > 0$.
  2. `Papers.arxiv_2311_16986.identityInvariant_escape_of_beta_gt_one` (`Papers/arxiv_2311_16986/IdentityInvariant.lean`): for constant $\beta_1(t) \equiv 2$, $X_t = e^t$ leaves $\Omega = [-1, 1]$ for every $t > 0$.
- **Formalized resolution**: `Papers.arxiv_2311_16986.identityInvariant_wellPosed` states global non-autonomous Filippov existence and universal $\Omega^N$ invariance under measurable $\beta_i(t) \in [0, 1]$ (`∀ i, Measurable fun t ↦ β t i` and `∀ t i, β t i ∈ Set.Icc 0 1`), while `Papers.arxiv_2311_16986.identityInvariant_const_wellPosed` establishes autonomous hull monotonicity (`MonotoneOn (sMin ∘ X)` and `AntitoneOn (sMax ∘ X)`) when $\beta \equiv 1$.

## Source & Attribution

- **Title**: *Multi-population opinion dynamics model*
- **Author(s)**: Tigran Bakaryan, Yuliang Gu, Naira Hovakimyan, Tarek Abdelzaher, Christian Lebiere
- **Copyright**: Copyright © 2023 Tigran Bakaryan, Yuliang Gu, Naira Hovakimyan, Tarek Abdelzaher, Christian Lebiere (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.16986 (`arXiv:2311.16986v1`, `Multi-population-v2.tex`); arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes Sections 2–7 of `arXiv:2311.16986v1`, including all analytical propositions, theorems, remarks, kernel classes, Wasserstein population-similarity properties, and mathematical realizations of the examples and Section 7 case studies (accompanied by closed-form Filippov and continuity-equation trajectories where the source illustrates qualitative regimes numerically in Figures 1–18). Two statement discrepancies in Example 5.3 and Section 4 `\eqref{multi-p-invar}` are documented with compiling counterexamples in `## Formalization Notes`.

## Module Architecture

| Module | Lines | Scope |
|:--- | ---: |:--- |
| [`OpinionExtrema.lean`](Papers/arxiv_2311_16986/OpinionExtrema.lean) | 707 | Opinion state space $\Omega = [-1, 1]$, hypercube $\Omega^N$, $L^1$ metric, profile extrema `sMin`/`sMax`, piecewise continuity, Filippov convexification, and autonomous/non-autonomous Filippov solutions |
| [`FilippovConsensus.lean`](Papers/arxiv_2311_16986/FilippovConsensus.lean) | 1,291 | Mirror-reflection extension and general autonomous/non-autonomous Filippov consensus-averaging well-posedness and $\Omega^N$ invariance engine |
| [`LocalKernel.lean`](Papers/arxiv_2311_16986/LocalKernel.lean) | 1,351 | Section 2 local-kernel bounded-confidence ODEs, Proposition 2.2 Filippov well-posedness, Remark 2.3 $C^1$ uniqueness under local Lipschitz regularity, uniform/triangular/exponential/resistance kernels, and static multi-population models |
| [`IntegratedMeanFieldKernels.lean`](Papers/arxiv_2311_16986/IntegratedMeanFieldKernels.lean) | 1,278 | Section 5.2 Assumptions 1–2 (`IsIntegratedLocalKernel`, `IsIntegratedPopKernel`), Example 5.3 smooth criterion and counterexamples, complete Wasserstein space `OmegaWasserstein`, and global velocity Lipschitz bounds |
| [`IntegratedMeanField.lean`](Papers/arxiv_2311_16986/IntegratedMeanField.lean) | 1,471 | Section 5.2 single- and multi-population integrated mean-field ODE flows, Banach fixed-point coupling, distributional continuity equations, pushforward representations, and random initial-law propagation |
| [`PopulationSimilarity.lean`](Papers/arxiv_2311_16986/PopulationSimilarity.lean) | 765 | Section 3 and Section 5 $p$-Wasserstein metric axioms, 1D CDF and quantile formulas, Dirac isometric embedding, empirical-measure Lipschitz stability, intergroup/in-group decomposition, and threshold kernel classes |
| [`IsolatedMultiPopulation.lean`](Papers/arxiv_2311_16986/IsolatedMultiPopulation.lean) | 923 | Subsection 5.1 isolated empirical-measure and bounded-scope local-information multi-population well-posedness (Proposition 5.2 and `\eqref{def-multi-dyn-iso-scope}`) and Example 5.6 isolated-vs-integrated divergence |
| [`IdentityInvariant.lean`](Papers/arxiv_2311_16986/IdentityInvariant.lean) | 1,189 | Section 4 identity-invariant multi-population dynamics (`\eqref{multi-p-invar}`), Examples 4.1–4.2 (in-group favoritism and asymmetric group bias), and Subsection 7.1 decaying-effects reversion |
| [`MultiIdentity.lean`](Papers/arxiv_2311_16986/MultiIdentity.lean) | 1,064 | Section 6 multi-identity multi-population partitions, aggregated kernel $K(\mathcal{M})$, mixed dynamic/static well-posedness, and Example 6.1 group-identity dominance limits and consensus-to-polarization transition |
| [`PolarizationReduction.lean`](Papers/arxiv_2311_16986/PolarizationReduction.lean) | 646 | Subsection 7.2 stubborn-agent stationarity and closed-form three-regime polarization reduction via a stubborn neutral bridge and threshold-from-below activation |

## Main Formalized Results by Section

- **Section 2 — Local Kernel Model (`OpinionExtrema.lean`, `FilippovConsensus.lean`, `LocalKernel.lean`)**:
  - `mem_convexHull_range_iff_Icc_sMin_sMax`: $y \in \mathrm{conv}\{X^1, \dots, X^N\} \iff s_{\min}(X) \le y \le s_{\max}(X)$.
  - `localKernel_wellPosed`: Proposition 2.2 global Filippov existence, universal $\Omega^N$ invariance, and `sMin`/`sMax` monotonicity for piecewise-continuous local kernels $\kappa_d(\cdot, \cdot, \varepsilon_i) \in [0, 1]$ with uniform diagonal lower bound $\delta_0 > 0$ on $\Omega$.
  - `localKernel_unique_c1_of_locallyLipschitz`: Remark 2.3 global $C^1$ classical regularity and trajectory uniqueness when each $\kappa_d(\cdot, \cdot, \varepsilon_i)$ is locally Lipschitz.
  - `uniformKernel_wellPosed`, `triangularKernel_wellPosed_unique_c1`, `exponentialKernel_wellPosed`, `resistanceKernel_wellPosed`, `popKernel_wellPosed`, `staticMultiPop_wellPosed`: concrete local, state-dependent resistance (Example 2.5), and static multi-population realizations.
- **Section 3 — Population Similarity Measure (`PopulationSimilarity.lean`)**:
  - `multiPopDist_nonneg`, `multiPopDist_self`, `multiPopDist_comm`, `multiPopDist_eq_zero_iff_omega`, `multiPopDist_triangle_omega`: metric axioms of $W_p$ ($1 \le p < \infty$) on $\Omega$-supported Borel probability measures.
  - `dist_omegaWasserstein_one_eq_setIntegral_cdf`, `dist_omegaWasserstein_eq_quantile_rpow`: one-dimensional $L^1(\Omega)$ CDF integral representation for $p = 1$ and $L^p(0, 1)$ quantile integral representation for $1 \le p < \infty$.
  - `isometry_diracOmega`, `lipschitzWith_two_multiPopDist_subpopEmpirical`: isometric Dirac embedding $x \mapsto \delta_x$ from $\Omega$ into $(\mathcal{P}(\Omega), W_p)$ and Lipschitz stability of empirical sub-population distributions under state perturbations.
- **Section 4 — Identity-Invariant Multi-Population Model (`IdentityInvariant.lean`)**:
  - `identityInvariant_wellPosed`, `identityInvariant_const_wellPosed`: global Filippov well-posedness and $\Omega^N$ invariance for `\eqref{multi-p-invar}` under measurable $\beta_i(t) \in [0, 1]$ (see `## Formalization Notes` for `identityInvariant_escape_of_strictAnti_beta` when $\beta_i(t) > 1$).
  - `inGroupFavoritism_wellPosed`, `asymmetricGroupBiasWeight_nonreciprocal`, `asymmetricGroupBias_wellPosed`, `identityInvariant_asymmetric_fin4_witness`: Examples 4.1 and 4.2.
- **Section 5 — Time-Variant Multi-Population Models (`PopulationSimilarity.lean`, `IsolatedMultiPopulation.lean`, `IntegratedMeanFieldKernels.lean`, `IntegratedMeanField.lean`)**:
  - `timeVaryingMultiPopField_eq_intergroup_ingroup`: decomposition `\eqref{multi-p-decomp}` into intergroup and in-group sums, together with `noThresholdPopKernel`, `thresholdAbovePopKernel`, `thresholdBelowPopKernel`, and `groupCohesionPopKernel` (Example 5.1).
  - `isolatedMultiPop_wellPosed`, `isolatedMultiPop_wellPosed_of_one_le`, `scopedIsolatedMultiPop_wellPosed`: Proposition 5.2 global Filippov well-posedness and $\Omega^N$ invariance for the isolated empirical-measure model `\eqref{def-multi-dyn-iso}` and its bounded-scope local-information extension `\eqref{def-multi-dyn-iso-scope}`.
  - `singleMeanField_wellPosed`, `multiMeanField_wellPosed`, `multiMeanField_pushforward_and_random_law`, `multiMeanField_wellPosed_one`: Theorem 5.4 and Theorem 5.5 unique $C^1([0, T])$ representative trajectories, coupled distributional continuity equations (`TauCeti.IsContinuityEquation`), $\Omega$ support invariance, pushforward representations, and random initial-condition law propagation.
  - `isolated_vs_integrated_divergence`: Example 5.6 analytical realization where $N = 2$ empirical samples from well-separated population laws achieve global consensus under the isolated model while the integrated mean-field populations remain permanently separated.
- **Section 6 — Multi-Identity Multi-Population Model (`MultiIdentity.lean`)**:
  - `pairwiseDisjoint_multiIdentitySubpop`, `biUnion_multiIdentitySubpop`, `multiIdentityField_eq_sum_affiliations`, `multiIdentity_wellPosed`, `multiIdentity_autonomous_wellPosed`, `multiIdentity_mixed_wellPosed`: multi-partition framework and global Filippov well-posedness combining dynamic empirical and static time-modulated affiliations.
  - `tendsto_multiIdentityField_convex_dominance`, `tendsto_multiIdentityField_ratio_dominance`, `groupIdentityDominance_example`: Example 6.1 dominance limits and closed-form $N = 4$ transition from neutral consensus ($\gamma = 0$) to ideological polarization ($\gamma = 1$).
- **Section 7 — Case Studies (`IdentityInvariant.lean`, `PolarizationReduction.lean`)**:
  - `decayingEffects_wellPosed`, `tendsto_decayingEffectsField_withinGroup`, `decayingEffects_threePop_witness`: Subsection 7.1 decaying intergroup effects and asymptotic reversion to within-group social-identity dynamics as $\Gamma(t) \to \infty$.
  - `stubborn_agent_const_of_filippovSolution`, `polarizationReduction_wellPosed`, `polarizationReduction_threeRegimes`: Subsection 7.2 exact stationarity of stubborn agents ($\alpha_i = 0$) and closed-form three-regime trajectories (persistent polarization at gap $3/2$, stubborn-bridge consensus at $0$, and threshold-from-below arrest at residual polarization $1/2 \in (0, 3/2)$).
