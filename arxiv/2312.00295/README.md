# Formalization of `arXiv:2312.00295v1`

Lean 4 formalization of Shekhar Suman, *"On irrationality of Euler's constant and related asymptotic formulas"* (`arXiv:2312.00295v1`), carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies between the compiled source `main.tex` (`arXiv:2312.00295v1`, Shekhar Suman, *"On irrationality of Euler's constant and related asymptotic formulas"*) and the formalization in `Papers/arxiv_2312_00295/`.

### 1. Asymptotic Substitution Inside Fractional Parts and Irrationality Conclusion (Section 2, Main Theorem, Equations `(59)`–`(61)`)

- **Source location**: `main.tex`, lines 68–70 (Main Theorem) and lines 221–228 (equations `(59)`–`(61)`).
- **Source statement**: Invoking $d_{2n} \sim e^{2n}$ as $n \to \infty$ (where $d_{2n} = \mathrm{lcm}(1, 2, \dots, 2n)$), equation `(59)` substitutes $e^{2n}$ for $d_{2n}$ inside the fractional part $\{d_{2n} L_n\}$ multiplied by $4^{2n} n / d_{2n}$:
  $$\lim_{n \to \infty} \left(\frac{4^{2n} n}{d_{2n}}\right) \{\log S_n\} = \lim_{n \to \infty} \left(\frac{4^{2n} n}{e^{2n}}\right) \left\{e^{2n}\binom{2n}{n}\left(\log\left(\frac{3n}{2}\right) + \mathcal{O}\!\left(\frac{1}{n}\right)\right)\right\},$$
  and lines 223–228 assert $\lim_{n \to \infty} (4^{2n} n / d_{2n}) \{\log S_n\} = 0 \neq \pi / (6 \log 2)$ (equations `(60)`–`(61)`), concluding that Euler's constant $\gamma$ is irrational.
- **Note**:
  1. Asymptotic equivalence $u_n \sim v_n$ ($u_n / v_n \to 1$) does not imply that $\{u_n\}$ and $\{v_n\}$ have the same limit, even when $u_n - v_n \to 0$, and the prefactor $4^{2n} n / d_{2n} \sim n (16 / e^2)^n \to +\infty$ grows exponentially.
  2. Combining Sondow's identity $I_n = \binom{2n}{n}\gamma + L_n - A_n$ (`sondowIntegral_eq_centralBinom_mul_gamma_add_sub`) with $d_{2n} A_n \in \mathbb{Z}$ (`exists_int_lcmUpto_mul_sondowA`) yields the exact reduction
     $$\{\log S_n\} = \{d_{2n} L_n\} = \left\{d_{2n} I_n - d_{2n}\binom{2n}{n}\gamma\right\}$$
     (`fract_log_sondowS_eq`). If $\gamma = p / q$ were rational, then for $2n \ge q$ we would have $q \mid d_{2n}$ and $d_{2n}\binom{2n}{n}\gamma \in \mathbb{Z}$, while $0 \le d_{2n} I_n \le 4^{2n} I_n \sim \pi / (6 n \log 2) \to 0$, giving $\lim_{n \to \infty} (4^{2n} n / d_{2n}) \{\log S_n\} = \pi / (6 \log 2)$. Thus equation `(60)` implies `(61)`, and `(61)` (the Main Theorem, via Sondow's criterion) is a sufficient condition for the irrationality of Euler's constant $\gamma$ (not an equivalence, and `(60)` is strictly stronger); both `(60)` and `(61)` remain unproved in the preprint.
- **Counterexample**: `Papers.arxiv_2312_00295.erratum_asymptotic_fract_counterexample` in `Papers/arxiv_2312_00295/AsymptoticsAndMain.lean` constructs explicit sequences $u_n = n + 1/4$, $v_n = n + 3/4$, and $c_n = 1$ satisfying $u_n \sim v_n$ as $n \to \infty$ while $\lim_{n \to \infty} c_n \{u_n\} = 1/4 \neq 3/4 = \lim_{n \to \infty} c_n \{v_n\}$.
- **Formalization treatment**:
  - `fract_log_sondowS_eq` proves the exact fractional-part reduction unconditionally.
  - `sondow_irrationality_criterion_of_asymp` formalizes Sondow's sufficient condition for `Irrational Real.eulerMascheroniConstant` assuming Sondow's integral asymptotic $I_n \sim (\pi / (6 \log 2)) / (n 4^{2n})$.
  - `main_theorem_of_asymp_and_limit_zero` deduces both $\lim_{n \to \infty} (4^{2n} n / d_{2n}) \{\log S_n\} \neq \pi / (6 \log 2)$ and `Irrational Real.eulerMascheroniConstant` conditionally under Sondow's integral asymptotic and the explicit zero-limit hypothesis `(60)`.

### 2. Typographical Omission of Denominator Exponent in Lemma 3 Proof (Section 2, Equation `(29)`)

- **Source location**: `main.tex`, line 129 (equation `(29)`).
- **Source statement**: The double-pole term in the partial-fraction integrand is printed as `\frac{1}{x+j+k+n}` rather than `\frac{1}{(x+j+k+n)^2}`.
- **Discrepancy & treatment**: Equation `(30)` on line 130 integrates this term as $-(x + j + k + n)^{-1}$, confirming that the missing exponent `2` on line 129 is a typographical slip. In `Papers/arxiv_2312_00295/HarmonicIdentity.lean` (`sondowIntegral_eq_centralBinom_mul_gamma_sub`), the integrand is formalized with the squared denominator `1 / ((t + (n + j + k + 1 : ℕ)) ^ 2)` matching Lemma 1 and equation `(30)`.

## Source & Attribution

- **Title**: *On irrationality of Euler's constant and related asymptotic formulas*
- **Author(s)**: Shekhar Suman
- **Copyright**: Copyright © 2023 Shekhar Suman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.00295 (`arXiv:2312.00295v1`); arXiv math.GM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All definitions, algebraic identities, integral transformations, and asymptotic formulas in Sections 1 and 2 of `arXiv:2312.00295v1` (Lemmas 1, 2, 3, and 4, equations `(1)`–`(7)`, `(10)`, `(12)`–`(39)`, and `(47)`–`(58)`) are proved unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2312_00295`.

In the final deduction of the Section 2 Main Theorem (equations `(59)`–`(61)`), the preprint replaces $d_{2n} = \mathrm{lcm}(1, \dots, 2n)$ by $e^{2n}$ inside the fractional part $\{d_{2n} L_n\}$ multiplied by $4^{2n} n / d_{2n}$ on the grounds that $d_{2n} \sim e^{2n}$, and asserts that $\lim_{n \to \infty} (4^{2n} n / d_{2n}) \{\log S_n\} = 0 \neq \pi / (6 \log 2)$ and hence that Euler's constant $\gamma$ is irrational. Because asymptotic equivalence $u_n \sim v_n$ does not preserve limits of weighted fractional parts (see `## Formalization Notes` and `erratum_asymptotic_fract_counterexample`), this final step is formalized conditionally:
1. `fract_log_sondowS_eq` proves unconditionally that $\{\log S_n\} = \{d_{2n} I_n - d_{2n} \binom{2n}{n} \gamma\}$ for all $n \ge 1$.
2. `sondow_irrationality_criterion_of_asymp` proves Sondow's sufficient criterion for `Irrational Real.eulerMascheroniConstant` assuming Sondow's integral asymptotic $I_n \sim (\pi / (6 \log 2)) / (n 4^{2n})$.
3. `main_theorem_of_asymp_and_limit_zero` proves the Section 2 Main Theorem ($\lim_{n \to \infty} (4^{2n} n / d_{2n}) \{\log S_n\} \neq \pi / (6 \log 2)$) and `Irrational Real.eulerMascheroniConstant` conditionally under Sondow's integral asymptotic and the explicit zero-limit hypothesis `(60)`.

## Module Map

| Module | Source Reference (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2312_00295.lean`](Papers/arxiv_2312_00295/) | Entire preprint | Re-exports all five formalization modules |
| [`Defs.lean`](Papers/arxiv_2312_00295/Defs.lean) | Sec. 1, eqs. `(1)`–`(7)`; Sec. 2, eq. `(39)` | `gammaDoubleIntegral`, `sondowIntegral`, `sondowS`, `sondowL`, `sondowA`, `realBeta`, `sondowL_eq_neg_sum_harmonic_log_factorial`, `exists_int_lcmUpto_mul_sondowA` |
| [`PartialFractions.lean`](Papers/arxiv_2312_00295/PartialFractions.lean) | Sec. 2, Lemma 1, eqs. `(12)`–`(24)`, `(37)`–`(38)` | `stirlingFirst_succ_two`, `ascPochhammer_coeff_eq_stirlingFirst`, `descPochhammer_coeff_eq_stirlingFirst`, `inv_prod_sq_eq_partial_fractions`, `sum_choose_sq_harmonic_sub_eq_zero` |
| [`BetaIntegral.lean`](Papers/arxiv_2312_00295/BetaIntegral.lean) | Sec. 2, Lemma 2, eqs. `(10)`, `(25)` | `sondowIntegral_eq_tsum_integral_beta_sq`, `sondowIntegral_eq_tsum_integral_factorial_div_sq`, `sondowIntegral_nonneg`, `sondowIntegral_le_inv` |
| [`HarmonicIdentity.lean`](Papers/arxiv_2312_00295/HarmonicIdentity.lean) | Sec. 2, Lemma 3, eqs. `(4)`, `(26)`–`(38)` | `sondowIntegral_eq_centralBinom_mul_gamma_sub`, `sondowIntegral_eq_centralBinom_mul_gamma_add_sub` |
| [`AsymptoticsAndMain.lean`](Papers/arxiv_2312_00295/AsymptoticsAndMain.lean) | Sec. 1, eq. `(8)`; Sec. 2, Lemma 4 & Main Theorem, eqs. `(47)`–`(61)` | `sondowA_sub_centralBinom_isBigO`, `sondowA_isEquivalent`, `sondowL_isBigO`, `sondowL_isEquivalent`, `fract_log_sondowS_eq`, `sondow_irrationality_criterion_of_asymp`, `main_theorem_of_asymp_and_limit_zero`, `erratum_asymptotic_fract_counterexample` |
