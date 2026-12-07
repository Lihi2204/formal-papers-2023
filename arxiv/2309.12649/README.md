# On the $\psi$-Mixing Coefficients of Rényi-Type Maps

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following notes record minor boundary conventions, domain restrictions, and numerical truncation discrepancies observed when formalizing `main.tex` (`arXiv:2309.12649v1`) in Lean 4, together with the exact symbolic statements and sharp bounds proved in the formalization.

1. **Right-endpoint behavior at $x = 1$ for branch inversion and natural extension (`Section 2.2`, lines 183–244)**
   - *Source statement*: Following `(2.1)` (line 183), the text states $(R_N \circ u_{N, i})(x) = x$ for all $x \in I = [0, 1]$. Line 194 states that $\overline{R}_N$ is bijective on $I^2$, and lines 239–244 state $\overline{a}_0(x, y) = a_1(y)$ and $\overline{a}_{-n}(x, y) = a_{n+1}(y)$ for all $(x, y) \in I^2$.
   - *Discrepancy*: At $x = 1$, $u_{N, i}(1) = 1 - N / (i + 1)$, so $N / (1 - u_{N, i}(1)) = i + 1 \in \mathbb{Z}$, which gives $R_N(u_{N, i}(1)) = 0 \ne 1$ and $a_1(u_{N, i}(1)) = i + 1$. Consequently, $\overline{R}_N(1, y) = (0, 1)$ collapses $\{1\} \times I$, and at $(1, 0)$ one has $\overline{a}_0(1, 0) = a_1(u_{N, N}(1)) = N + 1 \ne N = a_1(0)$.
   - *Formalization & witnesses*: Verified at $x = 1$ in `Basic.lean` (`renyiMap_renyiBranch_one`, `renyiDigit₁_renyiBranch_one`) and at $(1, 0)$ in `Errata.lean` (`renyiExtDigit_zero_one_zero_ne`). Restricting to the $\overline{\rho}_N$-conull half-open square $[0, 1)^2 = \{p \in I \times I \mid p_1 \ne 1 \wedge p_2 \ne 1\}$ restores exact bijectivity (`renyiNatExtEquivIco` in `NaturalExtension.lean`), all iteration identities, and $\overline{\rho}_N$-almost everywhere validity on $I^2$.

2. **Initial and one-step suprema on $[0, 1 / (N + 1))$ (`Section 3`, `Theorem 3.1`, eqs. `(3.16)` and `(3.17)`, lines 529–546, 709, 750–755; `Appendix A`, lines 1281–1300)**
   - *Source statement*: `Theorem 3.1` states $\alpha^t_{N, n} = \sup_{x \in I} |G^t_{N, n}(x) - G_N(x)| \le \delta_N c_N^{n - 1}$ for $N \ge 3$ and $n \ge 1$, where $\delta_N = \frac{2}{N + 1} - \left(\log\left(\frac{N}{N - 1}\right)\right)^{-1} \log\left(\frac{N^2}{N^2 - 1}\right)$ and $c_N = \beta_N + \frac{N - 1}{N(N + 1)}$.
   - *Discrepancy*: Lines 709 and 750 write the suprema for the one-step contraction factor and for $\alpha^t_{N, 1}$ over points $1 - N / (i + 1 + \theta)$ with $i \ge N$ and $\theta \in [0, 1)$, which ranges over $[1 / (N + 1), 1)$ and omits the leftmost branch $[0, 1 / (N + 1))$. On $[0, 1 / (N + 1))$, the one-step transition bound is $1 / N$, which exceeds $c_N$ for $2 \le N \le 6$ (`renyiContractionRate_lt_one_div_of_le_six` in `LevyContraction.lean`), and at $t = 0$ and any $s \in (0, 1 / (N + 1))$, $G^0_{N, 1}(s) = \rho^0_N(a_1 = N) = 1 / N$ while $G_N(s) \to 0$ as $s \to 0^+$, so $\alpha^0_{N, 1} \ge 1 / N > \delta_N$ for every $N \ge 2$ (for example, at $N = 2$, $\alpha^0_{2, 1} \ge 1 / 2 > 2 / 3 - \log(4 / 3) / \log 2 \approx 0.25163$).
   - *Formalization & witnesses*: Proved in `Errata.lean` (`one_div_le_renyiStateError_one_zero` and `renyiInitBound_lt_one_div`). On all of $I$, the sharp uniform one-step contraction rate is $\tilde{c}_N = \max(c_N, 1 / N) < 1$ (agreeing with $1 / N$ for $2 \le N \le 6$ and with $c_N$ for $N \ge 7$, `renyiUniformContractionRate_eq_one_div_of_le_six` and `renyiUniformContractionRate_eq_of_seven_le`), and the sharp initial error bound is $\alpha^t_{N, 1} \le 1 / N$ (`renyiStateError_succ_le` and `renyiStateError_one_le` in `LevyContraction.lean`), yielding $\alpha^t_{N, n} \le \frac{1}{N} \tilde{c}_N^{n - 1}$ and $|F^t_{N, n}(x) - G_N(x)| \le \beta_N \frac{1}{N} \tilde{c}_N^{n - 1}$ for all $N \ge 2$, $t \in I$, and $n \ge 1$ (`renyiStateError_le`, `abs_renyiStateCDF_sub_renyiCDF_le_pow`, `abs_renyiIterateCDF_sub_renyiCDF_le_pow`), as well as the corresponding factor $\frac{1}{N} \tilde{c}_N^{n - 2}$ in `Proposition 4.1` (`renyiFutureError_le` in `KernelVariation.lean`, also correcting the `c_N^{n - 1}` exponent typo on line 935 to match the proof at line 1017) and `Corollary 4.3` (`renyiPsiMixing_renyiCondMeasure_le_universal` for all $N \ge 2, n \ge 2$, `renyiPsiMixing_renyiCondMeasure_le_of_two_le` for $N \ge 3, n \ge 2$ or $N = 2, n \ge 3$, and `renyiPsiMixing_renyiMeasure_le` in `PsiMixingCorollaries.lean`).

3. **Inequality vs. equality and decimal truncations at $N = 2$ (`Section 3`, `Theorem 3.1`; `Section 4`, line 920 and `Corollary 4.3`, lines 1157–1191)**
   - *Source statement*: `Theorem 3.1` writes $0.171$, $0.251$, and $0.348$ at $N = 2$; line 920 writes $\varepsilon_{2, 2} = \zeta(2)\log 2 - 1 = 0.14018\ldots$; and `Corollary 4.3` writes equalities `=` for the upper bounds on $\psi_{\rho^t_N}(1)$ and $\psi_{\rho^t_N}(n)$ ($n \ge 2$) together with $\varepsilon_{2, 1} = 2\log 2 - 1 = 0.38629$, $\varepsilon_{2, 2} = \zeta(2)\log 2 - 1 = 0.14018$, $\psi_{\rho^t_2}(1) \le 0.612302575$, $\psi_{\rho_2}(1) = 2\log 2 - 1 = 0.38629$, and $\psi_{\rho_2}(2) = \zeta(2)\log 2 - 1 = 0.14018$.
   - *Discrepancy*:
     - The decimal values $0.171$, $0.251$, $0.348$, $0.38629$, and $0.14018$ truncate $\beta_2 = 3 - 2\sqrt{2} \approx 0.17157$, $\delta_2 \approx 0.25163$, $c_2 = 9 - 1 / 6 - 6\sqrt{2} \approx 0.34805$, $\varepsilon_{2, 1} = 2\log 2 - 1 \approx 0.38629436$, and $\varepsilon_{2, 2} = \frac{\pi^2}{6}\log 2 - 1 \approx 0.14018125$ from below.
     - Substituting the 5-digit truncations $0.38629$ and $0.14018$ into $(\varepsilon_{2, 1} + \varepsilon_{2, 2}) / (1 - \varepsilon_{2, 2})$ gives $0.612302575$, whereas with exact values $\varepsilon_{2, 1} = 2\log 2 - 1$ and $\varepsilon_{2, 2} = \frac{\pi^2}{6}\log 2 - 1$, one has
       $$\frac{\varepsilon_{2, 1} + \varepsilon_{2, 2}}{1 - \varepsilon_{2, 2}} = \frac{(2 + \pi^2 / 6)\log 2 - 2}{2 - (\pi^2 / 6)\log 2} \approx 0.61231001 > 0.612302575.$$
     - Lines 1157 and 1161 state upper bounds from `Theorem 4.2` (`(4.7)`) with `=` rather than `\le`.
   - *Formalization & witnesses*: Verified in `Errata.lean` (`truncation_underestimates_at_two`). `SecondIterateError.lean` and `PsiMixingCorollaries.lean` prove the exact symbolic identities (`renyiFutureError_two_two_eq`, `renyiPsiMixing_renyiMeasure_two_one_eq`, `renyiPsiMixing_renyiMeasure_two_two_eq`) and the sharp upper bounds (`renyiPsiMixing_renyiCondMeasure_one_le`, `renyiPsiMixing_renyiCondMeasure_two_one_le`, `renyiPsiMixing_renyiCondMeasure_le_of_two_le`).

## Source & Attribution

- **Title**: *On the $\psi$-mixing coefficients of Rényi-type maps*
- **Author(s)**: Gabriela Ileana Sebe, Dan Lascu
- **Copyright**: Copyright © 2023 Gabriela Ileana Sebe, Dan Lascu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.12649 (`arXiv:2309.12649v1`); arXiv math.NT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, and corollaries of Gabriela Ileana Sebe and Dan Lascu's preprint *On the $\psi$-mixing coefficients of Rényi-type maps* (`arXiv:2309.12649v1`, `main.tex`). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

For any integer $N \ge 2$, the Rényi-type transformation $R_N : [0, 1] \to [0, 1]$ is given by
$$R_N(x) = \frac{N}{1 - x} - \left\lfloor \frac{N}{1 - x} \right\rfloor \quad (x \ne 1), \qquad R_N(1) = 0,$$
with absolutely continuous invariant probability measure
$$\rho_N(A) = \left(\log\left(\frac{N}{N - 1}\right)\right)^{-1} \int_A \frac{\mathrm{d}x}{x + N - 1}$$
and Doeblin-type one-parameter family of conditional probability measures
$$\rho^t_N([0, x]) = \frac{N x}{N - (1 - x)(1 - t)}, \qquad t \in [0, 1].$$

Where the preprint writes endpoint identities on all of $[0, 1]$ or $[0, 1]^2$ (missing the measure-zero collapse at $x = 1$), omits $[0, 1 / (N + 1))$ in the one-step and initial suprema (where $\tilde{c}_N = \max(c_N, 1 / N)$ and $1 / N$ hold across all of $[0, 1]$), or substitutes 3- and 5-digit decimal truncations at $N = 2$, the formalization proves the exact symbolic statements and sharp uniform bounds; see `## Formalization Notes` for details and compiling witnesses.

## Module Structure

| Module | Paper Section | Mathematical Content |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2309_12649/Basic.lean) | §2.1–§2.2, §4 (`(2.01)`–`(2.1)`) | Rényi-type maps $R_N$, digits $a_n$, inverse branches $u_{N, i}$, continued fraction evaluation, invariant measure $\rho_N$, Doeblin measures $\rho^t_N$, Markov states $s^t_{N, n}$, cylinders $I(w)$, Brodén–Borel–Lévy disintegration on cylinders, and $\sigma$-algebras $\mathcal{B}^k_1$, $\mathcal{B}^\infty_k$. |
| [`NaturalExtension.lean`](Papers/arxiv_2309_12649/NaturalExtension.lean) | §2.2 (`(2.2)`–`(2.6)`) | Two-sided natural extension $\overline{R}_N$ on $[0, 1)^2$, signed iterates $(\overline{R}_N)^l$, extended invariant measure $\overline{\rho}_N$, Doeblin disintegration along both coordinates, marginals, and measure preservation. |
| [`ConditionalLaws.lean`](Papers/arxiv_2309_12649/ConditionalLaws.lean) | §2.2 (`Theorem 2.1`–`Corollary 2.6`) | Doubly infinite stationary sequence $(\overline{a}_l)_{l \in \mathbb{Z}}$, extended states $\overline{s}_l$, two-sided conditional laws (`Theorem 2.1`, `Corollary 2.2`, `Remark 2.3`), one-sided Markov chain (`Remark 2.4`), generalized Brodén–Borel–Lévy formula (`Theorem 2.5`), and future conditional law (`Corollary 2.6`). |
| [`DistributionLaws.lean`](Papers/arxiv_2309_12649/DistributionLaws.lean) | §3 (`(3.1)`–`(3.13)`) | Cumulative distribution functions $F^t_{N, n}$ and $G^t_{N, n}$, uniform error $\alpha^t_{N, n}$, Stieltjes integration by parts, integral equations, kernel supremum $\beta_N$, contraction rates $c_N$ and $\tilde{c}_N$, and branch endpoint recurrences. |
| [`TransProbVariation.lean`](Papers/arxiv_2309_12649/TransProbVariation.lean) | §3 (`(3.14)`–`(3.15)`) | Derivative $P'_{N, i+1}(s)$ and total variation $\beta_N(i, \theta)$ bounds across $i = N = 2$, $i = N \ge 3$, and $i \ge N + 1$. |
| [`LevyContraction.lean`](Papers/arxiv_2309_12649/LevyContraction.lean) | §3 (`Theorem 3.1`, Appendix A) | Contraction rates $0 < c_N \le \tilde{c}_N = \max(c_N, 1 / N) < 1$, one-step contraction $\alpha^t_{N, n+1} \le \tilde{c}_N \alpha^t_{N, n}$, sharp initial bound $\alpha^t_{N, 1} \le 1 / N$, and exponential convergence of $G^t_{N, n} - G_N$ and $F^t_{N, n} - G_N$. |
| [`DensityError.lean`](Papers/arxiv_2309_12649/DensityError.lean) | §4 (`(4.2)`–`(4.5)`) | Iterate densities $f^t_{N, n}$, future-tail relative error $\varepsilon_{N, n}$, density-ratio supremum $\varepsilon'_{N, n}$, proof of $\varepsilon_{N, n} = \varepsilon'_{N, n}$, closed form for $\varepsilon_{N, 1}$, and series expansion for $f^t_{N, 1}$. |
| [`HurwitzBounds.lean`](Papers/arxiv_2309_12649/HurwitzBounds.lean) | §4 (lines 896–921) | Telescoping rational envelopes and monotonicity bounds for shifted Hurwitz-zeta series $\sum_{k \ge 0} (A + k)^{-2}$. |
| [`KernelSeriesHelpers.lean`](Papers/arxiv_2309_12649/KernelSeriesHelpers.lean) | §4 (lines 896–914) | Algebraic definitions, shift identities, and rational envelopes for the second-iterate Hurwitz-zeta kernel series $S_N(x, t)$. |
| [`KernelSeriesHigh.lean`](Papers/arxiv_2309_12649/KernelSeriesHigh.lean) | §4 (lines 896–914) | Bernstein-polynomial rational envelopes for $S_N(u, u) \le S_N(0, 0)$ when $N \ge 3$ and $u \in [1/4, 1]$. |
| [`KernelSeriesBounds.lean`](Papers/arxiv_2309_12649/KernelSeriesBounds.lean) | §4 (lines 896–914) | Global extremal bounds $S_N(0, 1) \le S_N(x, t) \le S_N(0, 0)$ on $[0, 1]^2$ for $S_N(x, t)$. |
| [`SecondIterateError.lean`](Papers/arxiv_2309_12649/SecondIterateError.lean) | §4 (lines 896–921) | Exact Hurwitz-zeta formula for $\varepsilon_{N, 2}$ and specialization $\varepsilon_{2, 2} = \frac{\pi^2}{6}\log 2 - 1$. |
| [`KernelVariation.lean`](Papers/arxiv_2309_12649/KernelVariation.lean) | §4 (`Proposition 4.1`, `(4.6)`) | Kernel total variation bound $K_N$ ($K_2 = 7.55$), density difference bound, and exponential decay $\varepsilon_{N, n} \le \log(N / (N - 1)) K_N \frac{1}{N} \tilde{c}_N^{n - 2}$ for $n \ge 2$. |
| [`PsiMixing.lean`](Papers/arxiv_2309_12649/PsiMixing.lean) | §4 (`(4.1)`, `(4.7)`–`(4.12)`, `Theorem 4.2`) | $\psi$-mixing coefficients $\psi_\mu(n)$ and $\psi_{\overline{\rho}_N}(n)$, inequality $\psi_{\rho^t_N}(n) \le (\varepsilon_{N, n} + \varepsilon_{N, n+1}) / (1 - \varepsilon_{N, n+1})$, and equalities $\psi_{\overline{\rho}_N}(n) = \psi_{\rho_N}(n) = \varepsilon_{N, n}$. |
| [`PsiMixingCorollaries.lean`](Papers/arxiv_2309_12649/PsiMixingCorollaries.lean) | §4 (`Corollary 4.3`) | Bridge to `ProbabilityTheory.IsPsiMixing`, convergence $\psi(n) \to 0$, exponential decay bounds, and explicit evaluations at $n = 1, 2$ and $N = 2$. |
| [`Errata.lean`](Papers/arxiv_2309_12649/Errata.lean) | §2.2, §3, §4, Appendix A | Compiling boundary and numerical witness theorems for the notes recorded in `## Formalization Notes`. |
