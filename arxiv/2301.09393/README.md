# Heavy-Tailed Probability Distributions in Social Sciences (`arXiv:2301.09393v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lev B. Klebanov and Yulia V. Kuvaeva, *Heavy-tailed probability distributions in social sciences* (`arXiv:2301.09393v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record typographical discrepancies identified during the formalization of Lev B. Klebanov and Yulia V. Kuvaeva, *Heavy-tailed probability distributions in social sciences* (`arXiv:2301.09393v1`), together with machine-checked counterexamples and corrected statements.

### 1. Theorem 2.2: Exponent of `u` and Sign of `a` (`main.tex:150-157`)

- **Source location**: `main.tex`, Section 2, Theorem 2.2 (`\label{th2}`, lines 150–157).
- **Note**:
  1. Line 151 prints the limiting integral for $\lim_{p \to 0} \mathbb{P}\{Z_p < x\}$ ($x \ge 1$) as
     $$\int_{1}^{x} \frac{1}{b^{1/m}\Gamma(1/m)\,u^{1+1/m}\log^{1-1/m}(u)}\,du,$$
     whereas the proof immediately following (lines 155–156) observes that $\log Z_p$ converges in distribution to the $\mathrm{Gamma}(1/m, b)$ density $\exp(-u/b) / (u^{1 - 1/m} b^{1/m} \Gamma(1/m))$ on $u > 0$ (where $b = m a$ for $a = \mathbb{E}[\log X_1]$). Substituting $v = \log u$ ($dv = du/u$) gives $\exp(-(\log u)/b) / u = u^{-(1 + 1/b)}$, so the denominator exponent of $u$ is $1 + 1/b$ rather than $1 + 1/m$.
  2. Line 150 states "Let $a \neq 0$", while the positive-support $\mathrm{Gamma}(1/m, b)$ density on $u > 0$ with $b = m a > 0$ and the integration domain $[1, x]$ ($x \ge 1$) correspond to the positive-drift case $a > 0$ (for $a < 0$, $\log Z_p$ is supported on $(-\infty, 0)$ and $Z_p$ on $(0, 1]$).
- **Lean counterexample**: `Papers.arxiv_2301_09393.theorem_2_2_literal_counterexample` (`Papers/arxiv_2301_09393/CapitalGeometricGamma.lean`) constructs a genuine probability space with $m = 1$, $a = \mathbb{E}[\log X_1] = 2$, $b = m a = 2$, $\nu_p \sim \mathrm{Geom}_1(p)$ (so item 4 holds with $m = 1$), and $x = e$, proves $\lim_{p \to 0} \mathbb{P}\{Z_p < e\} = 1 - e^{-1/2}$, and proves that the literal display integral with $u^{1 + 1/m} = u^2$ evaluates to $\frac{1}{2}(1 - e^{-1}) \neq 1 - e^{-1/2}$.
- **Formalized statement**: `Papers.arxiv_2301_09393.theorem_2_2` (`Papers/arxiv_2301_09393/CapitalGeometricGamma.lean`) formalizes Theorem 2.2 with $a > 0$, $b = m a > 0$, and integrand exponent $u^{1 + 1/b}$.

### 2. Theorem 2.1: Exponent Sign for `a < 0` (`main.tex:136`)

- **Source location**: `main.tex`, Section 2, Theorem 2.1 (`\label{th1}`, line 136).
- **Note**: For $a = \mathbb{E}[\log X_1] < 0$ and $x \le 1$, line 136 writes $\lim_{p \to 0} \mathbb{P}\{Z_p < x\} = x^{1/a}$. Because $a < 0$, $1/a < 0$, so for $0 < x < 1$ we have $x^{1/a} > 1$, whereas $\lim_{p \to 0} \mathbb{P}\{Z_p < x\} = \mathbb{P}\{\mathrm{Exp}(1) > (\log x)/a\} = \exp(-(\log x)/a) = x^{-(1/a)} \in (0, 1)$ (equivalently $x^{1/|a|}$).
- **Lean counterexample**: `Papers.arxiv_2301_09393.theorem_2_1_neg_literal_counterexample` (`Papers/arxiv_2301_09393/CapitalGeometricGamma.lean`) proves that for every $a < 0$ and $0 < x < 1$, $1 < x^{1/a}$ and hence $x^{1/a}$ cannot be the limit of probabilities $\mathbb{P}\{Z_p < x\}$ along any filter clustering at $0$.
- **Formalized statement**: `Papers.arxiv_2301_09393.theorem_2_1_neg` and `Papers.arxiv_2301_09393.theorem_2_1` (`Papers/arxiv_2301_09393/CapitalGeometricGamma.lean`) establish $\lim_{p \to 0} \mathbb{P}\{Z_p < x\} = x^{-(1/a)}$ for $a < 0$ and $0 < x \le 1$.

## Source & Attribution

- **Title**: *Heavy-tailed probability distributions in social sciences*
- **Author(s)**: Lev B. Klebanov, Yulia V. Kuvaeva
- **Copyright**: Copyright © 2023 Lev B. Klebanov, Yulia V. Kuvaeva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.09393 (`arXiv:2301.09393v1`); arXiv physics.soc-ph (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This repository formalizes all mathematical definitions, models, asymptotic formulas, and theorems of `arXiv:2301.09393v1` (Sections 2 and 3; Sections 1 and 4 consist of historical overview and qualitative conclusions):

1. **Capital distribution under random stopping horizons (Section 2)**:
   - Stopped multiplicative capital processes $Z_p = \prod_{j=1}^{\nu_p} X_j^p$ and $Z'_p = \prod_{j=1}^{\nu_p} X_j^{\sqrt{p}}$ for i.i.d. positive returns $(X_j)$ and independent positive integer-valued stopping horizons $(\nu_p)$.
   - **Theorem 2.1**: Geometric horizons $\mathbb{P}\{\nu_p = k\} = p(1 - p)^{k-1}$ yield a $\mathrm{Pareto}(1, 1/a)$ limiting distribution $1 - x^{-1/a}$ ($x \ge 1$) when $a = \mathbb{E}[\log X_1] > 0$, and $x^{-(1/a)}$ ($0 < x \le 1$) when $a < 0$.
   - **Theorem 2.2**: Fractional-geometric horizons with probability generating function $\mathcal{P}(z, p, m) = p^{1/m} z / (1 - (1 - p) z^m)^{1/m}$ yield the log-gamma limiting distribution $\int_1^x \bigl(b^{1/m} \Gamma(1/m) u^{1 + 1/b} (\log u)^{1 - 1/m}\bigr)^{-1}\,du$ ($x \ge 1$, $b = ma > 0$).
   - **Theorem 2.3**: Chebyshev stopping horizons with $\mathcal{P}(z, n) = 1 / T_n(1/z)$ ($n = 1/\sqrt{p}$) and centered i.i.d. log-returns of variance $\sigma^2 > 0$ yield the arctangent-power limit $\frac{2}{\pi} \arctan\bigl(x^{\pi/(2\sigma)}\bigr)$ ($x > 0$).
2. **Citation counts and journal impact factor breakdown (Section 3)**:
   - **Cumulative-advantage citation model (`\eqref{eq1}`)**: Stopping probabilities $p_k = 1 / (ak + b)$ ($a > 0$, $b \ge 0$, $a + b > 1$) give Pochhammer PMF and tail formulas, the power-law tail asymptotic $\mathbb{P}\{Y \ge m\} \sim \frac{\Gamma((a+b)/a)}{\Gamma((a+b-1)/a)} m^{-1/a}$, heavier tails as $a$ increases, and infinite expectation $\mathbb{E}[Y] = \infty$ for $a \ge 1$.
   - **Compound Poisson–Sibuya journal impact factor model**: Superposition of $\mathrm{Poisson}(\lambda)$ submitted papers and $\mathrm{Sibuya}(p)$ citations per paper ($p \in (0, 1)$) has probability generating function $\mathcal{P}(z) = \exp(-\lambda(1 - z)^p)$, infinite first moment, and empirical impact factors $\frac{1}{n}\sum_{k < n} S_k \to +\infty$ almost surely as $n \to \infty$.
3. **Non-vacuity**: Concrete probability-space witnesses (`exists_nondegenerate_capital_and_citation_models`) instantiate every model in Sections 2 and 3 simultaneously on non-degenerate distributions.

## Module Structure

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Standing setup (§2–§3) | `Papers.arxiv_2301_09393.Basic` | `randomProduct`, `sqrtRandomProduct`, `IsPositiveIIDSeq`, `IsRandomHorizonFamily`, `pgf_compound_sum`, `tendstoInMeasure_randomIndex_avg`, `tendsto_measureReal_randomProduct_lt_of_log_tendsto` |
| Section 2, Theorems 2.1–2.2 | `Papers.arxiv_2301_09393.CapitalGeometricGamma` | `shiftedGeometricMeasure`, `HasLaw.shiftedGeometric_pgf`, `theorem_2_1_pos`, `theorem_2_1_neg`, `theorem_2_1`, `theorem_2_1_neg_literal_counterexample`, `HasFractionalGeomPGF`, `theorem_2_2`, `theorem_2_2_literal_counterexample` |
| Hyperbolic secant law (§2) | `Papers.arxiv_2301_09393.HyperbolicSecant` | `scaledHyperbolicSecantMeasure`, `scaledHyperbolicSecantMeasure_apply_Iio`, `charFun_scaledHyperbolicSecantMeasure` |
| Section 2, Theorem 2.3 | `Papers.arxiv_2301_09393.CapitalChebyshev` | `HasChebyshevPGF`, `HasChebyshevPGF.laplace_eq_sech`, `tendsto_mul_arcosh_exp_div_sq`, `HasChebyshevPGF.tendsto_laplace_sech`, `theorem_2_3` |
| Section 3 & non-vacuity | `Papers.arxiv_2301_09393.CitationsAndImpactFactor` | `citationStopProb`, `IsCitationCountRV`, `citation_pmf_eq_pochhammer`, `citation_tail_asymptotic`, `citation_heavier_tail_of_lt`, `citation_not_integrable_of_one_le`, `sibuya_pgf`, `poisson_pgf`, `poissonSibuya_pgf`, `poissonSibuya_not_integrable`, `poissonSibuya_sampleMean_tendsto_atTop`, `exists_nondegenerate_capital_and_citation_models` |
| Root export | `Papers.arxiv_2301_09393` | Re-exports all five submodules above |
