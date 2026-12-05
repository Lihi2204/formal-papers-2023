module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, Yoshiki Otobe, "Power means
   of random variables and characterizations of distributions via fractional calculus",
   arXiv:2312.02698v2, https://arxiv.org/abs/2312.02698v2, DOI:
   https://doi.org/10.37190/0208-4147.00175. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02698.ApplicationsCauchy
public import Papers.arxiv_2312_02698.ApplicationsStudentT3
public import Papers.arxiv_2312_02698.ApplicationsPoincareBasic
public import Papers.arxiv_2312_02698.ApplicationsPoincare

/-!
# Section 5: Applications to Specific Probability Distributions

Barrel module re-exporting the formalization of Section 5 (`main.tex:754-1058`, `sec:appl`) of
*Power means of random variables and characterizations of distributions via fractional calculus*
(`arXiv:2312.02698`):

- `ApplicationsCauchy`: Section 5.1 — Cauchy distributions (`thm:neg-Cauchy-unbiased`,
  `expect_powerMean_cauchy_neg`).
- `ApplicationsStudentT3`: Section 5.2 — Student-$t_3$ distributions (`expect_add_cpow_studentT3`,
  `charFun_add_cpow_studentT3`, `expect_powerMean_studentT3`,
  `not_const_expect_powerMean_studentT3`).
- `ApplicationsPoincareBasic`: Section 5.3 — Poincaré distributions on `\mathbb{H}`, half-line
  characteristic function (`halfCharFun_poincare`), and exponential integrability
  (`integrable_exp_norm_poincare`).
- `ApplicationsPoincare`: Section 5.3 — fractional moments (`expect_cpow_poincare`),
  stretched-exponential integrability (`integrable_exp_norm_cpow_poincare`), and unbiasedness of
  power means (`expect_powerMean_poincare`).
-/
