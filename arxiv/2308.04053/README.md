# Enhancing Markov and Chebyshev's Inequalities (`arXiv:2308.04053v1`)

## Formalization Notes

All statement notes below refer to the compiled source `MarkovCastillo.tex` (`arXiv:2308.04053v1`), where equations are numbered within sections (`(2.1)`–`(2.7)`) and `Theorem`, `Corollary`, and `Example` share a single counter (`Theorem 1`, `Corollary 2`, `Example 3`, `Example 4`). Compiling counterexamples on canonical `Mathlib` probability measures are provided in `Papers/arxiv_2308_04053/Errata.lean`.

### 1. Strict Monotonicity, Denominator Positivity, and Restricted-Expectation Threshold in Equation `(2.2)`, Corollary 2, and Equations `(2.6)`–`(2.7)`

- **Source location**: `MarkovCastillo.tex`, Section 2 (*Improving the accuracy of Markov's inequality*), equation `(2.2)` (line 111), Corollary 2 (lines 194–200), equation `(2.6)` (line 208), and equation `(2.7)` (line 212).
- **Source statements**:
  - Equation `(2.2)` states that for a nondecreasing nonnegative function $\varphi$,
    $$\Pr\{X > \nu\} = \Pr\{\varphi(X) > \varphi(\nu)\}.$$
  - Corollary 2 states that if $X$ is a nonnegative random variable and $\nu > 0$, then for a nondecreasing nonnegative function $\varphi$,
    $$\Pr\{X > \nu\} \le E_\nu(\varphi(X)) / \varphi(\nu) \le E(\varphi(X)) / \varphi(\nu).$$
  - Equations `(2.6)` and `(2.7)` specialize Corollary 2 to $\varphi(X) = X^k$ and $\varphi(X) = \exp(tX)$, writing
    $$\Pr\{X > \nu\} \le E_\nu(X^k)/\nu^k \le E(X^k)/\nu^k \quad\text{and}\quad \Pr\{X > \nu\} \le E_\nu(\exp(tX)) e^{-t\nu} \le E(\exp(tX)) e^{-t\nu}.$$
- **Notes**:
  1. **Nondecreasing vs. strictly increasing $\varphi$**: If $\varphi$ is merely nondecreasing (`Monotone φ`) rather than strictly increasing (`StrictMono φ`), then $\{X > \nu\}$ need not coincide with $\{\varphi(X) > \varphi(\nu)\}$. For instance, taking $X \equiv 2$ under `Measure.dirac ()`, $\nu = 1$, and the constant function $\varphi(x) = 1$, we have $\Pr\{X > 1\} = 1$ whereas $\Pr\{\varphi(X) > \varphi(1)\} = 0$ and $E_{\varphi(1)}(\varphi(X)) / \varphi(1) = 0$ (`counterexample_non_strict_monotone`).
  2. **Threshold subscript $E_{\varphi(\nu)}(\varphi(X))$ vs. $E_\nu(\varphi(X))$ (and parameter conditions in equations `(2.6)`–`(2.7)`)**: Applying Theorem 1 to the transformed variable $\varphi(X)$ at threshold $\varphi(\nu)$ (as described in the proof of Corollary 2 on lines 203–204) yields the restricted expectation $E_{\varphi(\nu)}(\varphi(X)) = E(\varphi(X)\mathbf{1}_{\{\varphi(X) > \varphi(\nu)\}})$, rather than the literal subscript $E_\nu(\varphi(X)) = E(\varphi(X)\mathbf{1}_{\{\varphi(X) > \nu\}})$ under definition `(2.4)`. Taking $\varphi(x) = \exp(x/10)$ (strictly increasing and positive), $\nu = 2$, and $X \equiv 3$ under `Measure.dirac ()` gives $\varphi(3) = \exp(3/10) < 2 = \nu$, so $E_\nu(\varphi(X)) / \varphi(\nu) = 0 < 1 = \Pr\{X > \nu\}$ (`counterexample_wrong_threshold_subscript`). Equations `(2.6)` and `(2.7)` in `MarkovCastillo.tex` likewise write the literal subscripts $E_\nu(X^k)$ and $E_\nu(\exp(tX))$ (rather than $E_{\nu^k}(X^k)$ and $E_{\exp(t\nu)}(\exp(tX))$) and leave implicit the parameter conditions $k \ge 1$ and $t > 0$ (needed for strict monotonicity of $x \mapsto x^k$ on $[0, \infty)$ and $x \mapsto \exp(tx)$ on $\mathbb{R}$) as well as integrability.
  3. **Positivity $\varphi(\nu) > 0$**: Nonnegativity $\varphi \ge 0$ and $\nu > 0$ allow $\varphi(\nu) = 0$ (e.g. $\varphi(x) = \max(0, x - 1)$ at $\nu = 1$), where division by $\varphi(\nu)$ is undefined (`counterexample_zero_denominator`).
- **Formalization resolution**: In `Papers/arxiv_2308_04053/EnhancedMarkov.lean`, `enhanced_chebyshev_inequality` includes `StrictMono φ`, `0 < φ ν`, `Integrable (φ ∘ X) P`, and threshold $\varphi(\nu)$ in $E_{\varphi(\nu)}(\varphi(X))$; `enhanced_chebyshev_inequality_monotone` provides the non-strict weak-inequality analogue $\Pr\{X \ge \nu\} \le E(\varphi(X)\mathbf{1}_{\{\varphi(X) \ge \varphi(\nu)\}})/\varphi(\nu) \le E(\varphi(X))/\varphi(\nu)$ valid for any monotone nonnegative $\varphi$ with $\varphi(\nu) > 0$; `enhanced_moment_inequality` uses threshold $\nu^k$ with `1 ≤ k` and `Integrable (fun ω ↦ X ω ^ k) P`; and `enhanced_chernoff_bound` uses threshold $\exp(t\nu)$ with `0 < t` and `Integrable (fun ω ↦ Real.exp (t * X ω)) P`. Theorem 1 (`enhanced_markov_inequality`) similarly assumes Bochner integrability `Integrable X P` and a.e. nonnegativity `0 ≤ᵐ[P] X`, with `enhanced_markov_inequality_ge` providing the non-strict threshold form matching the prose phrase "being at least $\nu$".

## Source & Attribution

- **Title**: *Enhancing Markov and Chebyshev's inequalities*
- **Author(s)**: Joan del Castillo
- **Copyright**: Copyright © 2023 Joan del Castillo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.04053 (`arXiv:2308.04053v1`); arXiv math.ST (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, inequalities, and worked distribution examples in Joan del Castillo, *"Enhancing Markov and Chebyshev's inequalities"* (`arXiv:2308.04053v1`, compiled source `MarkovCastillo.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib` probability and measure-theoretic carriers (`MeasureTheory.Measure`, `ProbabilityTheory.IsProbabilityMeasure`, `ProbabilityTheory.expMeasure`, `ProbabilityTheory.gaussianReal`, and `ProbabilityTheory.cdf`).

All declarations are isolated inside `namespace Papers.arxiv_2308_04053`.

## Module Structure

- **`Papers/arxiv_2308_04053.lean`**: Root module importing and re-exporting all sub-modules.
- **`Papers/arxiv_2308_04053/EnhancedMarkov.lean`**:
  - `restrictedExpectation`: restricted expectation $E_\nu(X) = E(X \mathbf{1}_{\{X > \nu\}})$ (equation `(2.4)`), together with $E_0(X) = E(X)$ for a.e. nonnegative $X$ (`restrictedExpectation_zero_of_nonneg`), monotonicity in $\nu$ (`restrictedExpectation_anti`), and the Lebesgue density formula $E_\nu(X) = \int_{(\nu, \infty)} x f(x)\,dx$ (`restrictedExpectation_eq_setIntegral_pdf`).
  - `enhanced_markov_inequality`: Theorem 1, proving $\Pr\{X > \nu\} \le E_\nu(X)/\nu \le E(X)/\nu$ for any a.e. nonnegative integrable random variable $X$ and $\nu > 0$ (plus the non-strict threshold variant `enhanced_markov_inequality_ge`).
  - `enhanced_chebyshev_inequality`: Corollary 2, proving $\Pr\{X > \nu\} \le E_{\varphi(\nu)}(\varphi(X))/\varphi(\nu) \le E(\varphi(X))/\varphi(\nu)$ for strictly increasing nonnegative $\varphi$ with $\varphi(\nu) > 0$ and integrable $\varphi \circ X$ (plus the non-strict monotone variant `enhanced_chebyshev_inequality_monotone`).
  - `enhanced_moment_inequality` & `enhanced_chernoff_bound`: higher-moment specialization $\Pr\{X > \nu\} \le E_{\nu^k}(X^k)/\nu^k \le E(X^k)/\nu^k$ for $k \ge 1$ (equation `(2.6)`) and Chernoff bound specialization $\Pr\{X > \nu\} \le E_{\exp(t\nu)}(\exp(tX)) e^{-t\nu} \le E(\exp(tX)) e^{-t\nu}$ for $t > 0$ (equation `(2.7)`).
- **`Papers/arxiv_2308_04053/ExponentialExample.lean`**:
  - Formalizes Example 3 (`MarkovCastillo.tex:251-274`) on `ProbabilityTheory.expMeasure 1`: density `exponentialPDFReal 1`, CDF $F(\nu) = 1 - e^{-\nu}$, tail probability $\Pr\{X > \nu\} = e^{-\nu}$, restricted expectation $E_\nu(X) = e^{-\nu}(1 + \nu)$, unit expectation $E(X) = 1$, the enhanced Markov chain $e^{-\nu} \le e^{-\nu}(1 + \nu)/\nu \le 1/\nu$, the $(1 - 1/n)$ quantile comparison at $\nu = \log n$ (`expMeasure_one_quantile_comparison`), and rational enclosures at the $0.999$ quantile $\nu = 6.908$ (`expMeasure_one_quantile_999_bounds`).
- **`Papers/arxiv_2308_04053/HalfNormalExample.lean`**:
  - Formalizes the half-normal distribution $|X|$ for $X \sim N(0, \sigma^2)$ (`halfNormalMeasure σ := (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).map abs`) and Example 4 (`MarkovCastillo.tex:308-350`): density $f_H(x; \sigma) = \frac{2}{\sqrt{2\pi}\sigma}\exp(-x^2/(2\sigma^2))$ on $[0, \infty)$ (`halfNormalMeasure_eq_withDensity`), CDF $F_H(x; \sigma) = 2\Phi(x/\sigma) - 1$ (`halfNormalMeasure_cdf`), restricted expectation $E_\nu(|X|) = \sigma\sqrt{2/\pi}\exp(-\nu^2/(2\sigma^2))$ (`halfNormalMeasure_restrictedExpectation`), mean $E(|X|) = \sigma\sqrt{2/\pi}$ (`halfNormalMeasure_expectation`), the unit-mean specialization $\sigma = \sqrt{\pi/2}$ (`unitMeanHalfNormal_expectation`, `unitMeanHalfNormal_restrictedExpectation`, `unitMeanHalfNormal_enhanced_markov_chain`), and rational bounds at the $0.999$ quantile $\nu = 4.124$ (`unitMeanHalfNormal_quantile_999_bounds`).
- **`Papers/arxiv_2308_04053/Errata.lean`**:
  - Compiling counterexamples on `Measure.dirac ()` documenting the hypotheses needed in equation `(2.2)` and Corollary 2; see `## Formalization Notes`.
