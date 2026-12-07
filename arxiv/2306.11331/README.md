# Formalization of *On a conjecture of Levesque and Waldschmidt* (`arXiv:2306.11331v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tobias Hilgart and Volker Ziegler, *On a conjecture of Levesque and
Waldschmidt* (`arXiv:2306.11331v1`), covering every numbered proposition, lemma, corollary, and main
theorem in `main.tex`.

## Formalization Notes

1. **Proposition 1 (`main.tex:249`, `arXiv:2306.11331v1`)**: The displayed modified-height hypothesis writes $h_i \ge \max(h(\gamma_i), \log|\gamma_i|\, D^{-1}, 0.16\, D^{-1})$, combining Matveev's $0.16 / D$ floor with Baker–Wüstholz's (1993) constant and omitting the absolute value on $\log \gamma_i$. The formalization uses the standard Baker–Wüstholz modified height $h_i \ge \max(h(\gamma_i), |\log(\sigma(\gamma_i))| / D, 1 / D)$ (and $\|\operatorname{Log}(\sigma(\gamma_i))\| / D$ for complex embeddings) in `Papers.arxiv_2306_11331.prop_baWh` and `Papers.arxiv_2306_11331.prop_baWh_complex` (`Papers/arxiv_2306_11331/Defs.lean`), while generalizing $\mathbb{Q}(\gamma_1, \dots, \gamma_t)$ to an arbitrary ambient number field $K$, dropping the redundant $\gamma_i \ne 1$ assumption, and stating $1 \le t$ explicitly.
2. **Corollary 1 (`main.tex:271`, `arXiv:2306.11331v1`)**: The compiled statement asserts $\log n < \log \lambda_0 < \log n + 1/n^2$ for $n \ge 3$. At $n = 3$, since $f_3(17/5) = -227/125 < 0$, we have $\lambda_0(3) > 17/5 > 3 e^{1/9}$, so $\log 3 + 1/3^2 < \log \lambda_0(3)$. A compiling counterexample proved under standard Lean axioms (zero megatheorem axioms) is given in `Papers.arxiv_2306_11331.erratum_cor_root_logs_counterexample` (`Papers/arxiv_2306_11331/Defs.lean`), and the sharp repaired inequality $\log n < \log \lambda_0 < \log n + 2/n^2$ is proved for all $n \ge 3$ in `Papers.arxiv_2306_11331.cor_root_logs_repaired` (`Papers/arxiv_2306_11331/Defs.lean`) and `PaperLib.NumberField.log_simplestCubicRoot₀_lt` (`PaperLib/NumberTheory/NumberField/SimplestCubic/Basic.lean`), supporting all downstream results.
3. **Lemma 2 (`main.tex:283–285`, `arXiv:2306.11331v1`)**: The compiled statement omits an explicit lower-bound threshold $n \ge N_0(\varepsilon)$ when asserting that there exists $c_1(\varepsilon) > 0$ such that $|\alpha_p / \alpha_q| < n^{-c_1 \tau} \le 1/2$ whenever $|\alpha_q| > |\alpha_p|$. At $(\varepsilon, n, s, t) = (1/5, 3, 7, 11)$, all standing hypotheses ($n \ge 3$, $st \ne 0$, and Condition (3) with $\tau = 11$, $\varepsilon \tau = 11/5 > 2$, and $\min(|2s - t|, |2t - s|, |s + t|) = 3 > 11/5$) hold and $|\alpha_1| < |\alpha_0|$, yet $|\alpha_1 / \alpha_0| > 1/2$, so no $c_1 > 0$ satisfies $|\alpha_1 / \alpha_0| < 3^{-c_1 \tau} \le 1/2$. A compiling counterexample proved under standard Lean axioms (zero megatheorem axioms) is given in `Papers.arxiv_2306_11331.erratum_lem_alphadiff_counterexample` (`Papers/arxiv_2306_11331/Separation.lean`). The sharp repaired statements `Papers.arxiv_2306_11331.lem_alphadiff_of_lt_eps`, `Papers.arxiv_2306_11331.lem_alphadiff`, and `Papers.arxiv_2306_11331.lem_alphadiff_arbitrarily_close` (`Papers/arxiv_2306_11331/Separation.lean`) establish the separation bounds for all $n \ge N_0(\varepsilon)$, while the finite range $3 \le n < N_0(\varepsilon)$ is resolved unconditionally under standard Lean axioms in `Papers.arxiv_2306_11331.exists_bound_of_lt_threshold` (`Papers/arxiv_2306_11331/SmallN.lean`), yielding `Papers.arxiv_2306_11331.thm_main` for all $n \ge 3$.

## Scope & Source Notes

- **Small-$n$ regime ($3 \le n < N_0(\varepsilon)$)**: Formalized unconditionally under standard Lean axioms (`finite_solutions_fixed_n` and `exists_bound_of_lt_threshold` in `Papers/arxiv_2306_11331/SmallN.lean`) via the Evertse–Schlickewei–Schmidt $S$-unit finiteness theorem (`TauCeti.hasFiniteNondegenerateHomogeneousRatios_of_fg`) applied to the 6-term Siegel unit equation in $\Gamma_n = \langle -1, \lambda_0(n), \lambda_2(n) \rangle$.

## Module Map

- `Papers/arxiv_2306_11331/Defs.lean`: Shanks's simplest cubic polynomial $f_n(X) = X^3 - (n - 1)X^2 - (n + 2)X - 1$, ordered real roots $\lambda_2 < \lambda_1 < \lambda_0$, twisted cubic Thue form $F(X, Y; n, s, t)$, separation condition `MainCondition`, Baker–Wüstholz bounds `prop_baWh` and `prop_baWh_complex` (Proposition 1), root enclosures `lem_root_approx` (Lemma 1), repaired logarithmic bounds `cor_root_logs_repaired` (Corollary 1) and counterexample `erratum_cor_root_logs_counterexample`, `lem_prodbymax` (Lemma 3), `eq_logalphaquotient`, Siegel's identity `eq_siegel`, and intended-domain witnesses.
- `Papers/arxiv_2306_11331/SimplestCubicUnits.lean`: Self-contained formalization of the simplest cubic field $\mathbb{Q}(\lambda_0)$, the order $\mathbb{Z}[\lambda_0]$ (`simplestCubicOrder`), conjugate real embeddings, norm $\pm 1$ for units, $\mathbb{Q}$-linear independence of $\log \lambda_0$ and $\log |\lambda_2|$, and Thomas's fundamental-unit theorem (`exists_simplestCubicOrder_unit_zpow`) for all $n \ge 2$.
- `Papers/arxiv_2306_11331/Separation.lean`: Thomas's fundamental-unit theorem `prop_tho` (Proposition 2), signed fundamental-unit representation `beta_unit_zpow` of $\beta_0, \beta_1, \beta_2$, injectivity of $\alpha_i$, and repaired root separation `lem_alphadiff` (Lemma 2) with counterexample `erratum_lem_alphadiff_counterexample`.
- `Papers/arxiv_2306_11331/CoeffBounds.lean`: Lemma 4 (`lem_alphamax_uncond`, `lem_alphamax_of_sep`, `lem_alphamax_of_lt_eps`), linear-form bounds (`betakl_lb`, `betaj_ub`, `eq_alphaj_y`), Lemma 5 (`lem_alphasalad`, `lem_alphasalad_large_n`), Lemma 6 (`lem_coeff_ub`, `lem_coeff_ub_large_n`, `lem_coeff_ub_of_mainCondition`), and Siegel linear-form estimates (`eq_LF`, `eq_LF_large_n`, `eq_lambdaprime_explicit`, `eq_lambdaprime`).
- `Papers/arxiv_2306_11331/LinearForms.lean`: Lemma 7 (`lem_logy_ub`), Lemma 8 (`lem_nonzero_LF`), Lemma 9 (`lem_tau_bound`), and derived bounds on $\log |y|$ and $\max(|a|, |b|)$.
- `Papers/arxiv_2306_11331/SmallN.lean`: Unconditional finiteness `finite_solutions_fixed_n` for fixed $n \ge 2$ and uniform boundedness `exists_bound_of_lt_threshold` for $3 \le n < N_0$.
- `Papers/arxiv_2306_11331/MainTheorem.lean`: Lemma 10 (`lem_contradiction`), large-$n$ bound `thm_main_large_n`, Theorem 1 (`thm_main`, `thm_main_strong`), unordered real- and complex-root Theorem 1 variants (`thm_main_of_real_roots`, `thm_main_of_roots`), and non-vacuity witness `witness_thm_main`.

### Reusable `PaperLib` Prerequisites

- `PaperLib/NumberTheory/NumberField/SimplestCubic/Basic.lean`: Irreducibility over $\mathbb{Q}$, real root isolation $\lambda_2 < \lambda_1 < \lambda_0$, Vieta relations, rational enclosures, and logarithmic bounds for Shanks's simplest cubic polynomials.
- `PaperLib/NumberTheory/NumberField/SimplestCubic/Height.lean`: Exact Weil logarithmic height $h(\lambda_i) = \frac{1}{3}\log(\lambda_0 + 1) < \log n$ via Mahler measure.
- `PaperLib/NumberTheory/DiophantineApproximation/BakerWustholz.lean`: Baker–Wüstholz lower bound for linear forms in logarithms (backed by the `PaperLib.NumberField.matveev_reducedDegree_linearForm_log` megatheorem).

## Source & Attribution

- **Title**: *On a conjecture of Levesque and Waldschmidt*
- **Author(s)**: Tobias Hilgart, Volker Ziegler
- **Copyright**: Copyright © 2023 Tobias Hilgart, Volker Ziegler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.11331 (`arXiv:2306.11331v1`); arXiv math.NT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
