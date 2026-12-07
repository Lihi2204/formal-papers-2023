# Computable Formulas for the Mean Square Sum of Dirichlet $L$-Functions (`arXiv:2307.01889v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Neha Elizabeth Thomas and K Vishnu Namboothiri, *"A computable formula for evaluating the mean square sum of $L$-functions"* (`arXiv:2307.01889v2`).

## Source & Attribution

- **Title**: *A computable formula for evaluating the mean square sum of $L$-functions*
- **Author(s)**: Neha Elizabeth Thomas, K Vishnu Namboothiri
- **Copyright**: Copyright © 2023 Neha Elizabeth Thomas, K Vishnu Namboothiri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.01889 (`arXiv:2307.01889v2`); arXiv math.NT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all definitions, intermediate lemmas, main theorems (**Lemma 3.1**, **Lemma 3.3**, **Theorem 3.2**, **Theorem 3.4**), and explicit Section 3.3 evaluations ($\mathrm{SIN}(2)$ through $\mathrm{SIN}(12)$ and mean-square $L$-values at $r = 5, 6$) from the compiled LaTeX source `main.tex` (`arXiv:2307.01889v2`).

## Theorem & Definition Map

| Paper Reference (`main.tex`, `arXiv:2307.01889v2`) | Lean Declaration (`namespace Papers.arxiv_2307_01889`) | Module |
|:--- |:--- |:--- |
| Section 2, Gauss sum $G(j, \chi)$ (line 104) | `gaussSumC`, `gaussSumC_intCast_eq_gaussSum` | `Papers/arxiv_2307_01889/Defs.lean` |
| Section 2, Jordan totient $J_r(k)$ (line 108) | `jordanTotient_real_eq_mul_prod` | `Papers/arxiv_2307_01889/Defs.lean` |
| Section 2, coefficients $A_{q,j}$ (`\label{aqj}`, line 127) | `alkanCoeff`, `alkanCoeff_pred_self` | `Papers/arxiv_2307_01889/Defs.lean` |
| Section 2, $\mathrm{SIN}(n)$ (line 134) & $\mathrm{SIN}(0) = \varphi(k)$ (line 476) | `coprimeResidues`, `sinPowSum`, `sinPowSum_zero` | `Papers/arxiv_2307_01889/Defs.lean` |
| Section 3, parity weight $E(\alpha)$ (line 470) | `evenParityWeight` | `Papers/arxiv_2307_01889/Defs.lean` |
| Section 3, nested sums $\Sigma_2$ (`\label{sigma2}`, line 319) & $\Sigma'_2$ (`\label{sigma2'}`, line 558) | `sigma2Odd`, `sigma2Even` | `Papers/arxiv_2307_01889/Defs.lean` |
| Section 3, derivatives of $(e^w - 1)^{-1}$ (lines 118–133) | `sum_pow_mul_cexp_eq_iteratedDeriv`, `iteratedDeriv_inv_cexp_sub_one`, `sum_pow_mul_cexp_eq_sum_alkanCoeff` | `Papers/arxiv_2307_01889/ChebyshevTrigonometric.lean` |
| **Lemma 3.1** (`\label{realjs}`, lines 197–206) | `re_sum_coprime_mul_exp_sum` | `Papers/arxiv_2307_01889/ChebyshevTrigonometric.lean` |
| Equation `(11)` (`\label{1}`, line 214) | `dirichletLFunction_eq_sum_bernoulli` | `Papers/arxiv_2307_01889/LValueAndSineRecursion.lean` |
| **Lemma 3.3** (`\label{lem:sineevenpowersum}`, lines 464–475) | `sinPowSum_even_rec` | `Papers/arxiv_2307_01889/LValueAndSineRecursion.lean` |
| Section 3, character parity orthogonality & cancellations (lines 236–395, 507–579) | `sum_odd_char_mul_star_eq`, `sum_even_char_mul_star_eq`, `sum_pow_mul_cexp_neg_eq`, `sum_choose_mul_bernoulli_Icc_even_bound`, `bernoulli_binom_alternating_sum_eq_zero`, `sum_bernoulli_re_exp_prod_eq_sigma2Gen` | `Papers/arxiv_2307_01889/OrthogonalityAndCancellations.lean` |
| **Theorem 3.2** (`\label{identity:oddcasefinalformula}`, lines 408–414) | `sum_normSq_dirichletLFunction_odd` | `Papers/arxiv_2307_01889/MeanSquareFormulas.lean` |
| **Theorem 3.4** (`\label{identity:evencasefinalformula}`, lines 582–588) | `sum_normSq_dirichletLFunction_even` | `Papers/arxiv_2307_01889/MeanSquareFormulas.lean` |
| Section 3.3, Examples items 1–6 ($\mathrm{SIN}(2)$–$\mathrm{SIN}(12)$, lines 593–602) | `sinPowSum_two`, `sinPowSum_four`, `sinPowSum_six`, `sinPowSum_eight`, `sinPowSum_ten`, `sinPowSum_twelve` | `Papers/arxiv_2307_01889/Examples.lean` |
| Section 3.3, Examples at $r = 5$ and $r = 6$ (lines 605–617) | `sigma2Odd_two`, `sum_normSq_dirichletLFunction_five`, `sigma2Even_three`, `sum_normSq_dirichletLFunction_six` | `Papers/arxiv_2307_01889/MeanSquareExamples.lean` |

### Source LaTeX Typographical Notes (`arXiv:2307.01889v2`)

Three minor unbound-subscript typos in intermediate displays of `main.tex` do not alter the paper's statements or proofs (`## Formalization Notes` is `None.`):
- Lines 186 and 442 write an upper summation limit with unbound $2c$ instead of $2e$ (immediately corrected to $2e$ in Equation `(10)` / `\label{abetaodd}` on line 191 and Equation `(22)` / `\label{L(r,x_0)}` on line 450).
- Equation `(26)` (`\label{sigma2'}`, line 562) writes $A_{2h+h_0-q_1-j, \alpha}$ with a stray undefined $+h_0$ instead of $A_{2h-q_1-j, \alpha}$ (matching line 551, the summation bound $2h-q_1-j+1$ on line 559, the symmetric factor $A_{2h-q_2-s, \beta}$, and the explicit evaluation of $\Sigma'_2$ at $h=3$ on line 614).

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2307_01889
```
