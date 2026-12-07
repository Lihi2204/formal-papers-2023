# Chaos persists in large-scale multi-agent learning despite adaptive learning rates (`arXiv:2306.01032v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Four minor hypothesis/formula discrepancies in `arXiv:2306.01032v2` are formally witnessed by counterexamples and repaired in the corresponding theorems (see below for details):

1. **Normalized learning-rate factor (`Body/Prelims.tex`, lines 44 and 66)**: `rawMwuStep_eq_mwuMap` and `congestionAdaptiveStep_eq_normAdaptiveStep` use the exact factor $a = N \eta (\delta + \gamma)$, while `counterexample_div_normRate` witnesses the discrepancy with the printed $N \eta / (\delta + \gamma)$ formula.
2. **Interior equilibrium requirement $\{b\} \subset (\gamma, \delta)$ (`Body/FixedRate.tex` Theorem 2; `Body/DynamicRate.tex` Lemma 12 and Theorem 3)**: `volume_expansion`, `varRateIter_volume_expansion_basic`, and `dynIter_volume_expansion` require $\gamma < b < \delta$, while `counterexample_volume_expansion_oneSided` and `counterexample_dynamic_volume_expansion_oneSided` refute one-sided intervals $[1/2, \delta]$ at $b = 1/2$.
3. **Exclusion of symmetric equilibrium $b = 1/2$ in turbulent sets (`Body/Turbulence.tex`, Lemmas 5.1 and 5.2)**: `lemma_turbulence` and `lemma_turbulence_advanced` require $b \in (0, 1) \setminus \{1/2\}$ (matching Theorem C.1), while `counterexample_turbulence_half` and `not_isStrictlyTurbulentOn_mwuMap_iterate_two_half` refute disjoint turbulent intervals in $\mathcal{F}(a)$ at $b = 1/2$.
4. **Continuity hypothesis in uniform-limit chaos (`Body/Turbulence.tex`, Corollary 2)**: `varRateIter_isTrajectoryLiYorkeChaoticOn_of_tendstoUniformlyOn` includes continuity of $a_n$ on $[0, 1]$ and $b \in (0, 1) \setminus \{1/2\}$, while `counterexample_corollary_discontinuous` shows that discontinuous $a_0$ can collapse $[0, 1]$ into a 4-point set in one step despite uniform convergence $a_n \to a^\star$.

Numerical bifurcation and cobweb illustrations (`Figures/Fancy.png`, `Figures/AdaCobWeb-3.png`, `Figures/Unknown-3.png`, `Figures/Unknown-4.png`, `Figures/Unknown-5.png`, and Appendix D) are illustrative plots and carry no formal theorem obligations.

This document records mathematical discrepancies identified in the source archive (*Chaos persists in large-scale multi-agent learning despite adaptive learning rates*, Emmanouil-Vasileios Vlatakis-Gkaragkounis, Konstantinos Metaxas, Lampros Flokas, and Georgios Piliouras, `arXiv:2306.01032v2`), together with their formal Lean 4 counterexamples and repairs in `namespace Papers.arxiv_2306_01032`.

### 1. Change-of-Variables Formula for the Normalized Learning Rate

- **Location**: `Body/Prelims.tex`, lines 44 and 66 (`arXiv:2306.01032v2`).
- **Compiled text**: Line 44 writes the change of variables reducing the two-strategy congestion-game MWU update to `eq:transform` ($f(x, a, b) = \frac{x}{x + (1 - x)\exp(a(x - b))}$) as
  $$a = \frac{N \eta}{\delta + \gamma}, \qquad b = \frac{\delta}{\delta + \gamma},$$
  and line 66 similarly writes $f\!\left(x_n, \frac{N h(r_n)}{\gamma + \delta}, b\right)$ (dividing by $\gamma + \delta$ rather than multiplying by $\gamma + \delta$).
- **Note**: Substituting $c_1(x) = \gamma N x$ and $c_2(1 - x) = \delta N (1 - x)$ into the exponent gives
  $$-\eta\bigl(c_2(1 - x) - c_1(x)\bigr) = N \eta \bigl((\delta + \gamma) x - \delta\bigr) = N \eta (\delta + \gamma) (x - b),$$
  so the normalized learning rate is $a = N \eta (\delta + \gamma)$ rather than $\frac{N \eta}{\delta + \gamma}$ whenever $\delta + \gamma \ne 1$, $\eta \ne 0$, and $x \in (0, 1)$.
- **Formalization**:
  - Counterexample (`Papers.arxiv_2306_01032.counterexample_div_normRate` in `Papers/arxiv-2306.01032/Defs.lean`): constructs a congestion game with $\gamma = \delta = N = 1$, $\eta = 1$, and $x = 1/4$ where `rawMwuStep` differs from `mwuMap (N * η / (δ + γ)) b x`.
  - Repair (`Papers.arxiv_2306_01032.CongestionGame.normRate`, `Papers.arxiv_2306_01032.rawMwuStep_eq_mwuMap`, and `Papers.arxiv_2306_01032.congestionAdaptiveStep_eq_normAdaptiveStep` in `Papers/arxiv-2306.01032/Defs.lean`): uses $a = N \eta (\delta + \gamma)$, making `eq:transform` and `eq:old-update` exact identities.

### 2. One-Sided Intervals in Fixed-Rate and Dynamic Volume Expansion

- **Location**:
  - `Body/FixedRate.tex`, Theorem `thm:volume-expansion` (lines 98–104), and `Appendix/OmittedProofsFixedRate.tex`, Theorem `app:thm:volume-expansion` (lines 392–398) (`arXiv:2306.01032v2`).
  - `Body/DynamicRate.tex`, Lemma `lemma:dynamic-learning:volume-expansion-basic` (lines 76–82) and Theorem `theorem:dynamic-volume-expansion` (lines 106–112), and `Appendix/OmittedProofsDynamicRate_new.tex`, lines 181–187 and 251–257 (`arXiv:2306.01032v2`).
- **Compiled text**: States the interval inclusion as $\{b\} \subset [\gamma, \delta] \subset (0, 1)$ (respectively $\{b\} \subset [\gamma, \delta] \subseteq \mathcal{D}(a_{\min})$), which literally permits one-sided closed intervals $[b, \delta]$ or $[\gamma, b]$ having $b$ as an endpoint.
- **Note**: At $b = 1/2$, the map $f(\cdot, a, 1/2)$ swaps $[f_{\min}(a), 1/2]$ and $[1/2, f_{\max}(a)]$. Consequently, for any $a > a_{1/2}$, iterates of the one-sided interval $[1/2, x_{\min}(a)] \subset (0, 1)$ alternate between subsets of $[1/2, f_{\max}(a)]$ at even steps and subsets of $[f_{\min}(a), 1/2]$ at odd steps, and never cover $\mathcal{F}(a) = [f_{\min}(a), f_{\max}(a)]$ at any step $n \in \mathbb{N}$ (and similarly for constant dynamic rate $g \equiv a_{\max}$). The proof in `Appendix/OmittedProofsFixedRate.tex` (line 351) takes $R = f([\gamma, b], a, b) \cap [b, \delta]$ with non-empty right half $(b, \delta']$, implicitly requiring $\gamma < b < \delta$ ($b \in \operatorname{int}([\gamma, \delta])$).
- **Formalization**:
  - Counterexamples (`Papers.arxiv_2306_01032.counterexample_volume_expansion_oneSided` in `Papers/arxiv-2306.01032/FixedRate.lean` and `Papers.arxiv_2306_01032.counterexample_dynamic_volume_expansion_oneSided` in `Papers/arxiv-2306.01032/DynamicExpansion.lean`): prove that for every threshold $v$, there exist $a > v$ and $\delta > 1/2$ with $[1/2, \delta] \subseteq \mathcal{D}(a) \subset (0, 1)$ such that no iterate $n \in \mathbb{N}$ covers $\mathcal{F}(a)$ (respectively $\mathcal{F}(a_{\min})$ or $\mathcal{F}(g(0) - \varepsilon)$).
  - Repair (`Papers.arxiv_2306_01032.volume_expansion` in `FixedRate.lean`; `Papers.arxiv_2306_01032.varRateIter_volume_expansion_basic`, `Papers.arxiv_2306_01032.dynIter_volume_expansion_basic`, `Papers.arxiv_2306_01032.varRateIter_volume_expansion`, and `Papers.arxiv_2306_01032.dynIter_volume_expansion` in `DynamicExpansion.lean`): states the interior hypothesis $\gamma < b$ and $b < \delta$.

### 3. Symmetric Equilibrium $b = 1/2$ in Turbulent Sets

- **Location**: `Body/Turbulence.tex`, Lemma `lemma:turbulence` (lines 18–21) and Lemma `lemma:turbulence-advanced` (lines 26–32), and `Appendix/OmittedProofsTurbulence_new.tex`, lines 23–26 and 41–47 (`arXiv:2306.01032v2`).
- **Compiled text**: Lemma `lemma:turbulence` is stated "For every $b \in (0, 1)$" and Lemma `lemma:turbulence-advanced` "For every $a > u_b$" without excluding $b = 1/2$, whereas Theorem C.1 (`Appendix/OmittedProofsTurbulence_new.tex`, line 5) and Lemma `lemma:tracking` (`Body/Turbulence.tex`, line 57) explicitly assume $b \in (0, 1) \setminus \{1/2\}$.
- **Note**: When $b = 1/2$ and $a > \max(a_{1/2}, \ell_{1/2})$, $f(\cdot, a, 1/2)$ swaps $[f_{\min}(a), 1/2]$ and $[1/2, f_{\max}(a)]$, so $f^2(\cdot, a, 1/2)$ maps each half into itself, has no period-two points in $(x_{\max}(a), x_{\min}(a))$ other than $1/2$, satisfies $f^2(x) < x$ on $[p, 1/2)$ where $f(p) = x_{\min}(a)$, and is injective on $[f_{\min}(a), x_{\max}(a)]$. Hence $f^2(\cdot, a, 1/2)$ admits no pair of disjoint closed subintervals $K_a, J_a \subseteq \mathcal{F}(a)$ with $K_a \cup J_a \subseteq f^2(K_a) \cap f^2(J_a)$.
- **Formalization**:
  - Counterexamples (`Papers.arxiv_2306_01032.counterexample_turbulence_half` and `Papers.arxiv_2306_01032.not_isStrictlyTurbulentOn_mwuMap_iterate_two_half` in `Papers/arxiv-2306.01032/TurbulentSets.lean`): prove that for every $u \in \mathbb{R}$ there exists $a > u$ for which $(f(\cdot, a, 1/2))^{[2]}$ has no disjoint closed turbulent intervals in $\mathcal{F}(a)$ (and is not strictly turbulent on $\mathcal{F}(a)$).
  - Repair (`Papers.arxiv_2306_01032.lemma_turbulence`, `Papers.arxiv_2306_01032.mwuMap_iterate_two_strictlyTurbulentOn`, and `Papers.arxiv_2306_01032.lemma_turbulence_advanced` in `Papers/arxiv-2306.01032/TurbulentSets.lean`): includes the hypothesis $b \ne 1/2$.
  - Minor typographical note: in Definition 5.1 (`Body/Turbulence.tex`, line 7), the intersection $f(J) \cap f(K)$ is misprinted as $f(J) \cap J(K)$; `Papers.arxiv_2306_01032.IsTurbulentPairOn` uses $f(J) \cap f(K)$.

### 4. Continuity Hypothesis in Uniform-Limit Li–Yorke Chaos

- **Location**: `Body/Turbulence.tex`, Corollary 2 (lines 77–79) (`arXiv:2306.01032v2`).
- **Compiled text**: "Let $a_n(\cdot)$ be a sequence of maps uniformly converging in $[0,1]$ to $a^*> d_b$. Then the resulting dynamic learning rate system is Li-Yorke chaotic."
- **Note**: Continuity of each $a_n$ on $[0, 1]$ (used in Lemma 12 / Theorem 3 via the Intermediate Value Theorem on $x_n([\gamma, \delta])$) and the standing condition $b \in (0, 1) \setminus \{1/2\}$ (required for $d_b$) are omitted from the statement. Without continuity of $a_0$, setting
  $$a_0(x) = \begin{cases} \dfrac{\log(x / (1 - x))}{x - b}, & x \in (0, 1) \setminus \{b\}, \\ a^\star, & x \in \{0, b, 1\}, \end{cases} \qquad a_n(x) = a^\star \quad (n \ge 1)$$
  gives a sequence converging uniformly on $[0, 1]$ to $a^\star$ (in fact equal to $a^\star$ for all $n \ge 1$), yet $x_1([0, 1]) \subseteq \{0, 1/2, b, 1\}$, so all trajectories coincide from time $1$ onward whenever their time-$1$ values agree and no uncountable scrambled set can exist on $[0, 1]$.
- **Formalization**:
  - Counterexample (`Papers.arxiv_2306_01032.counterexample_corollary_discontinuous` in `Papers/arxiv-2306.01032/DynamicChaos.lean`): proves for all $b, a^\star \in \mathbb{R}$ the existence of `aSeq` converging uniformly on $[0, 1]$ to $a^\star$ whose `varRateIter b aSeq` trajectories are not Li–Yorke chaotic on $[0, 1]$.
  - Repair (`Papers.arxiv_2306_01032.varRateIter_isTrajectoryLiYorkeChaoticOn_of_tendstoUniformlyOn` in `Papers/arxiv-2306.01032/DynamicChaos.lean`): assumes $b \in (0, 1) \setminus \{1/2\}$, $a^\star > d_b$, `ContinuousOn (aSeq n) (Icc 0 1)` for all $n$, and uniform convergence on $[0, 1]$ to $a^\star$.

## Source & Attribution

- **Title**: *Chaos persists in large-scale multi-agent learning despite adaptive learning rates*
- **Author(s)**: Emmanouil-Vasileios Vlatakis-Gkaragkounis, Konstantinos Metaxas, Lampros Flokas, Georgios Piliouras
- **Copyright**: Copyright © 2023 Emmanouil-Vasileios Vlatakis-Gkaragkounis, Konstantinos Metaxas, Lampros Flokas, Georgios Piliouras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.01032 (`arXiv:2306.01032v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of `arXiv:2306.01032v2`, establishing that Multiplicative Weights Updates (MWU) in two-strategy non-atomic linear congestion games remains Li–Yorke chaotic when agents adapt their learning rates dynamically via a continuous function of time-averaged pseudo-regret.

All definitions and theorems are placed in `namespace Papers.arxiv_2306_01032` and proved under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on `Mathlib` and the interval-dynamics horseshoe/covering library in `PaperLib.Dynamics.Interval`.

## Modules

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| `Papers.arxiv_2306_01032` | Umbrella re-export | Imports all 7 modules below |
| `Papers.arxiv_2306_01032.Defs` | Section 2 & Definition 5.1 | `IsNonautonomousLiYorkeChaotic`, `isLiYorkeChaoticOn_of_minimalPeriod_three`, `CongestionGame`, `mwuMap`, `rawMwuStep_eq_mwuMap`, `dynIter`, `dynRate`, `normAdaptiveStep`, `congestionAdaptiveStep`, `varRateIter`, `IsTurbulentOn`, `IsStrictlyTurbulentOn` |
| `Papers.arxiv_2306_01032.MwuCalculus` | Section 3.1 & Appendix A.1–A.2 | `hasDerivAt_mwuMap`, `mwuMap_one_sub`, `xMax`, `xMin`, `fMax`, `fMin`, `perpetualSet`, `decreasingInterval`, `dynAbsorbingSet`, `sThreshold`, `mapsTo_perpetualSet` |
| `Papers.arxiv_2306_01032.FixedRate` | Section 3 & Appendix A | `aThreshold`, `lemma_structure`, `mwuMap_perpetual`, `mwuMap_absorption_uniform`, `antitoneOn_orbit_fixedPt_or_periodTwo`, `lThreshold`, `no_periodTwo_in_decreasingInterval`, `kThreshold`, `instability_of_b`, `zThreshold`, `vThreshold`, `volume_expansion` |
| `Papers.arxiv_2306_01032.DynamicCesaro` | Sections 4.1–4.2 & Appendix B.1–B.3 | `varRateIter_mapsTo_dynAbsorbingSet`, `varRateIter_absorption`, `varRateIter_uniform_bound`, `varRateIter_closedForm`, `varRateIter_cesaro_weighted_tendsto_zero`, `dynRate_tendstoUniformlyOn`, `varRateIter_cesaro_tendsto`, `varRateIter_tendstoUniformlyOn_iterate` |
| `Papers.arxiv_2306_01032.TurbulentSets` | Section 5.1 & Appendix C.1 | `periodThreeThreshold`, `exists_minimalPeriod_three_in_interior_perpetualSet`, `uThreshold`, `turbulentSetK`, `turbulentSetJ`, `lemma_turbulence`, `decaySetV`, `decaySetU`, `lemma_turbulence_advanced` |
| `Papers.arxiv_2306_01032.DynamicExpansion` | Section 4.3 & Appendix B.4 | `varRateIter_volume_expansion_basic`, `dynIter_volume_expansion_basic`, `varRateIter_volume_expansion`, `dynIter_volume_expansion` |
| `Papers.arxiv_2306_01032.DynamicChaos` | Section 5.2 & Appendix C.2 | `dThreshold`, `lemma_tracking`, `dynIter_tracking`, `varRateIter_tracking_on`, `exists_uncountable_scrambled_seq`, `theorem_dynamic_li_yorke`, `varRateIter_isTrajectoryLiYorkeChaoticOn_of_tendstoUniformlyOn`, `nonvacuity_dynamic_li_yorke` |
