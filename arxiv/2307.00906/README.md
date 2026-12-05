# A Data-Driven Kinetic Model for Opinion Dynamics with Social Network Contacts

Lean 4 formalization of Giacomo Albi, Elisa Calzola, and Giacomo Dimarco, *"A data-driven kinetic model for opinion dynamics with social network contacts"*, `arXiv:2307.00906v1` (*Eur. J. Appl. Math.* 36 (2025), 264–290).

## Formalization Notes

The notes below record mathematical statement discrepancies identified in the compiled LaTeX source `arxiv_v2.tex` (`arXiv:2307.00906v1`, published as G. Albi, E. Calzola, G. Dimarco, *Eur. J. Appl. Math.* 36 (2025), 264–290) relative to its standing assumptions, together with the verified Lean 4 counterexamples and sharp amended formulations.

### 1. Section 2: Derivative asymmetry range for $\Psi_\delta$ near $s = 0$

- **Source location**: `arxiv_v2.tex`, Section 2, Eq. (2.3) (lines 173–176).
- **Compiled claim**:
  $$\frac{\mathrm{d}}{\mathrm{d}s}\Psi_\delta(s)\Big|_{1 + \Delta s} < \frac{\mathrm{d}}{\mathrm{d}s}\Psi_\delta(s)\Big|_{1 - \Delta s} \qquad \text{for all } 0 < \Delta s \le 1.$$
- **Note**: For $\mu \in (0, 1)$ and $\delta > 0$, $\Psi_\delta$ has an inflection point $\bar s \in (0, 1)$, is strictly convex on $(0, \bar s)$, and satisfies $\lim_{s \to 0^+} \Psi_\delta'(s) = 0$ (`tendsto_deriv_valueFun_nhdsGT_zero`), whereas $\Psi_\delta'(2) > 0$ (`deriv_valueFun_pos`). Consequently, as $\Delta s \to 1^-$ (so $1 - \Delta s \to 0^+$ and $1 + \Delta s \to 2$), the left-hand side remains strictly positive while the right-hand side tends to $0$, reversing Eq. (2.3) on a neighborhood of $\Delta s = 1$.
- **Formal counterexamples**:
  - `exists_deriv_valueFun_reversal` (`Papers/arxiv-2307.00906/ContactValueFunction.lean`): for every $\mu \in (0, 1)$ and $\delta > 0$, there exists $\Delta s \in (0, 1)$ such that $\Psi_\delta'(1 - \Delta s) < \Psi_\delta'(1 + \Delta s)$.
  - `deriv_valueFun_counterexample` (`Papers/arxiv-2307.00906/ContactValueFunction.lean`): explicit numerical witness at the plotted parameter $\mu = 3/20$, $\delta = 1$, and $\Delta s = 9/10$, where $\Psi_1'(1 - 9/10) = \Psi_1'(1/10) < \Psi_1'(19/10) = \Psi_1'(1 + 9/10)$.
- **Formalization**: On the concavity region $[\bar s, \infty)$ (where $\Psi_\delta'$ is strictly decreasing), the inequality holds for all $0 < \Delta s \le 1 - \bar s$ (equivalently $1 - \Delta s \ge \bar s$). This is proved in `existsUnique_inflectionPoint_valueFun` and `existsUnique_inflectionPoint_Ioo` (`Papers/arxiv-2307.00906/ContactValueFunction.lean`).

### 2. Section 3.1, Proposition 3.1: Extremum direction in $\gamma^*$

- **Source location**: `arxiv_v2.tex`, Section 3.1, Proposition 3.1, Eqs. (3.25) and (3.26) (lines 385–394; proof on lines 401–416).
- **Compiled claim**: Under $0 < P(v, v_*, c, c_*) \le 1$, $0 < \alpha \le 1/2$, and $|\xi| \le (1 - \gamma^*) d$, the binary opinion updates (3.23) preserve $v', v'_* \in [-1, 1]$, where Eq. (3.26) defines
  $$\gamma^* = \alpha \min_{\substack{v, v_* \in [-1, 1], \\ c, c_* > 0}} P(v, v_*, c, c_*), \qquad d = \min_{\substack{v \in [-1, 1], \\ c > 0}} \left\{ \frac{1 - |v|}{D(v, c)}, \, D(v, c) \neq 0 \right\}.$$
- **Note**: In the proof step on lines 411–415, $|\xi| \le (1 - \gamma)(1 - |v|)/D(v, c)$ with $\gamma = \alpha P(v, v_*, c, c_*)$ requires replacing $1 - \gamma$ by its *lower* bound $1 - \alpha \sup P$, not its *upper* bound $1 - \alpha \min P$. Whenever $P$ is non-constant, choosing $(v, v_*, c, c_*)$ near $\sup P$ while choosing $|\xi| = (1 - \alpha \min P) d$ violates $|v'| \le 1$.
- **Formal counterexample**:
  - `not_opinionPost_mem_Icc_of_min_gammaStar` (`Papers/arxiv-2307.00906/OpinionBoltzmann.lean`): with smooth positive propensity $P(v, v_*, c, c_*) = \frac{1}{5} + \frac{4}{5} v_*^2 \in [1/5, 1]$ and $\alpha = 1/2$, we have $\gamma^*_{\min} = \alpha \inf P = 1/10$, yet taking $v = 3/5$, $v_* = 1$, $\xi = 9/20 = (1 - 1/10) \cdot (1/2)$ with $D(v, c) = 1 - v^2$ (margin $d = 1/2$) gives $v' > 1$, and similarly taking $v = 0$, $v_* = 1$, $\xi = 9/10 = (1 - 1/10) \cdot 1$ with $D(v, c) = 1 - |v|$ (margin $d = 1$) gives $v' > 1$.
- **Formalization**: Defining $\gamma^* = \alpha \sup_{v, v_* \in [-1, 1],\, c, c_* > 0} P(v, v_*, c, c_*)$ (`propensitySup`) and $d = \inf \{ (1 - |v|)/D(v, c) \mid D(v, c) \neq 0 \}$ (`diffusionMargin`) yields sharp uniform $[-1, 1]$ preservation in `opinionPost_mem_Icc` and `opinionPostPartner_mem_Icc`, verified jointly on a concrete non-constant model in `opinionPost_mem_Icc_nonvacuous` (`Papers/arxiv-2307.00906/OpinionBoltzmann.lean`).

### 3. Section 3.2: Missing factor of $2$ in the $O(\epsilon^2)$ mixed-partial Taylor term

- **Source location**: `arxiv_v2.tex`, Section 3.2, Eqs. (3.32) (lines 471–480, specifically line 478) and (3.35) (lines 523–527, specifically line 526).
- **Compiled claim**: Inside the $\frac{\epsilon^2}{2}(\dots)$ bracket of Eq. (3.32) (and the $\frac{\epsilon}{2}(\dots)$ bracket of Eq. (3.35)), the mixed second-derivative contribution is written as
  $$-\mu \alpha \frac{L_\epsilon(c)}{\epsilon} E(v, v_*, c, c_*) \frac{\partial^2 \varphi}{\partial v \partial c}.$$
- **Note**: In the second-order bivariate Taylor expansion of $\varphi(v + \Delta v, c + \Delta c) - \varphi(v, c)$, the mixed term is $\Delta v\,\Delta c\,\frac{\partial^2 \varphi}{\partial v \partial c}$ (without $1/2$). Substituting $\mathbb{E}[\Delta c\,\Delta v] = -\epsilon \mu \alpha L_\epsilon(c) E(v, v_*, c, c_*)$ from Eq. (3.30) produces $-\epsilon \mu \alpha L_\epsilon(c) E \frac{\partial^2 \varphi}{\partial v \partial c} = \frac{\epsilon^2}{2}\bigl(-2 \mu \alpha \frac{L_\epsilon(c)}{\epsilon} E \frac{\partial^2 \varphi}{\partial v \partial c}\bigr)$, twice the displayed mixed term inside $\frac{\epsilon^2}{2}(\dots)$. Because this term is $O(\epsilon^2)$ before dividing by $\epsilon$ (so $\frac{\epsilon^2}{2}(\dots)/\epsilon \to 0$), the $\epsilon \to 0^+$ Fokker–Planck limit (3.34) $\to$ (3.37) is unaffected.
- **Formal counterexample**:
  - `taylorExpansion_mixed_coeff_discrepancy` (`Papers/arxiv-2307.00906/CoupledMoments.lean`): for $\varphi(v, c) = v c$ and deterministic noise $\xi = \eta = 0$, the exact increment $\varphi(v', c') - \varphi(v, c)$ equals `expectedTaylorMain` identically and differs from `literalTaylorMain` by $-\frac{1}{2}\epsilon \mu \alpha L_\epsilon(c) E(v, v_*, c, c_*)$, proved nonzero at the explicit point $(\epsilon, \alpha, \mu, \delta, \bar c, v, v_*, c, c_*) = (1, 1/2, 1/2, 1, 1, 0, 1, 2, 1)$ with $P \equiv 1, D \equiv 0$.
- **Formalization**: `expectedTaylorMain` carries the exact factor $-2$ inside the $\frac{\epsilon^2}{2}$ bracket, matching $\mathbb{E}[\mathrm{bivariateSecondOrderTaylor}]$ in `expectation_bivariateSecondOrderTaylor` (`CoupledMoments.lean`) and yielding the $O(\epsilon^{3/2})$ remainder bound `abs_taylorRemainder_le`, `tendsto_taylorRemainder_div_eps`, and grazing limit `tendsto_expected_increment_div_eps` (`Papers/arxiv-2307.00906/GrazingRemainder.lean`).

### 4. Section 6, Algorithm 1: Omitted opinion-difference factor $(v_{i_*}^n - v_i^n)$

- **Source location**: `arxiv_v2.tex`, Section 6, Algorithm 1 (lines 973–974).
- **Compiled claim**: Algorithm 1 displays the quasi-invariant binary opinion updates as
  $$v_i^{n+1} = v_i^n + \epsilon \alpha P(v_i^n, v_{i_*}^n, c_i^n, c_{i_*}^n \mid \theta) + \sqrt{\epsilon}\sigma D(v_i^n, c_i^n \mid \theta)\xi_i^n$$
  and symmetrically for $v_{i_*}^{n+1}$.
- **Note**: Relative to the binary interaction rules (3.23) under the quasi-invariant scaling (3.27) ($\alpha \mapsto \epsilon \alpha$, $\sigma \mapsto \sqrt{\epsilon}\sigma$), lines 973–974 omit the alignment factor $(v_{i_*}^n - v_i^n)$ (respectively $(v_i^n - v_{i_*}^n)$). Without that factor, agents already in consensus at $v_i^n = v_{i_*}^n = 1$ with zero diffusion ($\xi = 0$) and positive propensity are pushed strictly above $1$, violating opinion-domain invariance $[-1, 1]$ and consensus preservation.
- **Formal counterexample**:
  - `not_literalNanbuAlgorithmStep_mem_Icc` (`Papers/arxiv-2307.00906/Calibration.lean`): for any $\epsilon > 0$, $\alpha > 0$, and propensity $P \equiv 1$, the literal display `literalNanbuAlgorithmStep` gives $v_i^{n+1} = 1 + \epsilon \alpha > 1 \notin [-1, 1]$ at $v = v_* = 1$, $\xi = 0$, whereas the faithful update `nanbuOpinionStep` preserves $v_i^{n+1} = 1$.
- **Formalization**: `nanbuOpinionStep` includes the factor $(v_* - v)$, matching `opinionPost` at scaled parameters (`nanbuOpinionStep_eq_opinionPost`), preserving $[-1, 1]$ under zero noise (`nanbuOpinionStep_zero_noise_mem_Icc`), and conserving the pairwise mean opinion under symmetric propensity (`nanbuOpinionStep_pair_mean_eq`, all in `Papers/arxiv-2307.00906/Calibration.lean`).

## Source & Attribution

- **Title**: *A data-driven kinetic model for opinion dynamics with social network contacts*
- **Author(s)**: Giacomo Albi, Elisa Calzola, Giacomo Dimarco
- **Copyright**: Copyright © 2025 Giacomo Albi, Elisa Calzola, Giacomo Dimarco (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.00906 (`arXiv:2307.00906v1`); DOI: https://doi.org/10.1017/S0956792524000068; Eur. J. Appl. Math 36 (2025) 264-290
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All formalized definitions, lemmas, propositions, analytical derivations, steady-state distributions, interaction kernels, and calibration identities in `arXiv:2307.00906v1` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems.

- **Shared mathematical carriers**: Log-normal, generalized-gamma, inverse-gamma, uniform, and finite-sample empirical probability laws are stated directly on `TauCeti.Probability` carriers (`logNormalMeasure`, `logNormalPDFReal`, `generalizedGammaPDFReal`, `inverseGammaPDFReal`, `uniformMeasure`, `empiricalMeasureOfFintype`), and empirical Wasserstein calibration distances are stated on `TauCeti.wassersteinEDist`.
- **Empirical data & simulation boundary**: Every analytical definition, inequality, ODE, integration-by-parts identity, asymptotic grazing-limit derivation, kernel characterization, DSMC convex-combination conservation property, Nanbu binary opinion update analysis, and 1D Wasserstein / $L^p$ calibration identity in Sections 2, 3, 4, and 6 is formalized. Empirical Twitter API scraping, VADER lexicon text scoring, Monte Carlo particle trajectory plots, and MATLAB `lsqcurvefit` / `patternsearch` / `fmincon` numerical runs in Sections 2.2 and 4 are empirical/computational procedures rather than mathematical theorems; their mathematical kernel parameterizations, initial/equilibrium profiles, and compact-box optimization formulations are formalized in `SteadyStateAndKernels.lean` and `Calibration.lean`.
- **Statement discrepancies**: Four mathematical statement discrepancies in `arXiv:2307.00906v1` (Section 2 derivative asymmetry range near $s = 0$, Proposition 3.1 extremum direction on $P$, Section 3.2 second-order bivariate Taylor mixed-derivative factor, and Section 6 Algorithm 1 missing opinion-difference factor) are documented with formal counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2307.00906.lean` | Top-level umbrella re-exporting all 10 formalization modules. |
| `Papers/arxiv-2307.00906/Defs.lean` | Prospect-theory value functions $\Psi_\delta$, $\Psi_\delta^\epsilon$, $\Psi_0^\epsilon$; microscopic contact and binary opinion interaction laws; weak Boltzmann and weak/strong Fokker–Planck operators; Amoroso, log-normal, and stationary opinion densities; Section 4 interaction kernels; DSMC update step and calibration discrepancies. |
| `Papers/arxiv-2307.00906/ContactValueFunction.lean` | Section 2 analysis of $\Psi_\delta$ (monotonicity, derivative, asymptotic limits, two-sided bounds, loss-aversion asymmetry, unique inflection point $\bar s \in (0, 1)$, convexity/concavity, repaired derivative asymmetry for $0 < \Delta s \le 1 - \bar s$, and reversal counterexamples). |
| `Papers/arxiv-2307.00906/ContactKineticLimit.lean` | Section 2.1 strict positivity preservation for rescaled ($\delta > 0$) and degenerate ($\delta = 0$) contacts, symmetric uniform fluctuation moments, linear Boltzmann mass conservation and first-moment non-conservation, and 1D quasi-invariant grazing limits. |
| `Papers/arxiv-2307.00906/ContactEquilibria.lean` | Section 2.1 weak-to-strong contact Fokker–Planck integration by parts on $(0, \infty)$, unique Amoroso stationary state (Eq. (2.18)), canonical `TauCeti.Probability` generalized-gamma and inverse-gamma realizations with unit mass, and degenerate log-normal stationary state (Eq. (2.22)) with exact mean and variance. |
| `Papers/arxiv-2307.00906/OpinionBoltzmann.lean` | Section 3.1 sharp uniform opinion invariance (`opinionPost_mem_Icc`, `opinionPostPartner_mem_Icc`) via `propensitySup` and `diffusionMargin`, joint non-vacuity witness on $D(v, c) = 1 - v^2$, counterexample to the literal $\min P$ bound, and weak coupled Boltzmann mass conservation and exchange-symmetry reduction. |
| `Papers/arxiv-2307.00906/CoupledMoments.lean` | Section 3.2 exact formulas for all nine first-, second-, and third-order coupled increment moments under `IndepFun`, together with the bivariate Taylor expansion comparison and $\varphi(v, c) = v c$ counterexample to the literal mixed-derivative coefficient. |
| `Papers/arxiv-2307.00906/GrazingRemainder.lean` | Section 3.2 $C^3$ bivariate Taylor remainder bound $R_\epsilon = O(\epsilon^{3/2})$ (`abs_taylorRemainder_le`), proof that $R_\epsilon / \epsilon \to 0$ (`tendsto_taylorRemainder_div_eps`), and convergence of $\frac{1}{\epsilon}\mathbb{E}[\varphi(v', c') - \varphi(v, c)]$ to the coupled Fokker–Planck integrand (`tendsto_expected_increment_div_eps`). |
| `Papers/arxiv-2307.00906/FokkerPlanckIBP.lean` | Section 3.2 weak-to-strong coupled Fokker–Planck integration by parts over $[-1, 1] \times (0, \infty)$ for compactly supported $C^2$ observables (`jointFokkerPlanckWeakMainRHS_eq_strong`). |
| `Papers/arxiv-2307.00906/SteadyStateAndKernels.lean` | Section 3.3 separable Fokker–Planck factorization, stationary opinion density $g_\infty(v)$ (positivity, boundary decay at $\pm 1$, normalization, ODE, and Fundamental Theorem of Calculus proof of mean self-consistency $\int_{-1}^1 v g_\infty(v)\,\mathrm{d}v = \bar m_v$), product equilibrium $f_\infty = g_\infty h_\infty$, and Section 4 social-network kernels. |
| `Papers/arxiv-2307.00906/Calibration.lean` | Appendix Section 6 DSMC nonnegativity, mass conservation, and Nanbu $\Delta t = \epsilon$ reduction; faithful vs. literal Algorithm 1 binary opinion updates; Remark 6.1 exact 1D empirical $p$-Wasserstein sorted-sample identity via quantile rearrangement; $L^p$ opinion discrepancy; and existence of global calibration minimizers on compact admissible parameter boxes. |
