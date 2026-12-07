# On Integer Linear Combinations of Terms of Rational Cycles for the Generalized $3x+1$ Problem (`arXiv:2307.11990v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Yagub N. Aliyev, *On integer linear combinations of terms of rational cycles for the generalized 3x+1 problem* (`arXiv:2307.11990v5`, `main.tex`).

## Formalization Notes

All core theorems and corollaries in Sections 2–3 of Yagub N. Aliyev, *On integer linear combinations of terms of rational cycles for the generalized 3x+1 problem* (`arXiv:2307.11990v5`, `main.tex`) hold as stated. The six items below record the implicit non-vanishing denominator guard in Sections 2–3, two typographical slips in the worked example of Section 4, and the base-$p$ and side-condition clarifications in Section 5, accompanied by compiling Lean 4 witnesses and repairs in `namespace Papers.arxiv_2307_11990`.

1. **Sections 2–3 implicit non-vanishing denominator condition (`main.tex:145, 149, 151`, `arXiv:2307.11990v5`)**
   - *Discrepancy*: Sections 2–3 place $q^n - p_0 p_1 \cdots p_{n-1}$ in the denominators of $x_0$, $x_i$, and $U_i$ without explicitly stating $q^n - p_0 p_1 \cdots p_{n-1} \neq 0$. Under the literal standing hypotheses ($n > 1$, $p_i, q \neq 0$, $(p_i, q) = 1$), degenerate parameters with $|q| = 1$ can satisfy $q^n - p_0 \cdots p_{n-1} = 0$ (e.g., $q = 1, n = 2, p_0 = p_1 = 1$), where Lean's `/ 0 = 0` totalization would collapse `unitTerm` and `cycleTerm` to `0`.
   - *Guard & characterization*: [`Basic.lean`](Papers/arxiv_2307_11990/Basic.lean) and [`MainResults.lean`](Papers/arxiv_2307_11990/MainResults.lean) make the non-vanishing denominator condition `(hden : denom q p ≠ 0)` explicit in `lemma_2_1`, `lemma_2_2`, `theorem_3_1`, `corollary_3_2`, and their corollaries, while `denom_ne_zero_of_one_lt_natAbs` proves `denom q p ≠ 0` automatically whenever $|q| > 1$ and $(p_j, q) = 1$.

2. **Section 4 sign slip in $B_3(x)$ (`main.tex:224`, `arXiv:2307.11990v5`)**
   - *Discrepancy*: Line 224 defines $B_3(x) = (-x + 3) / 3$ ($k_3 = 3$), whereas the displayed rational cycle $(x_0, x_1, x_2, x_3) = (-69/11, 37/11, 50/11, 12/11)$ on line 226 and both linear-combination tables on lines 230–246 correspond to $B_3(x) = (-x - 3) / 3$ ($k_3 = -3$).
   - *Counterexample & repair*: In [`Examples.lean`](Papers/arxiv_2307_11990/Examples.lean), `sec4KSource` encodes the literal tuple $k_{\mathrm{source}} = (-2, 1, 6, 3)$; `sec4Source_step_three_at_neg69_div_11` and `sec4Source_step_three_at_neg69_div_11_ne` prove $B_3(-69/11) = 34/11 \neq 12/11$, and `sec4Source_cycleTerm_zero` through `sec4Source_cycleTerm_three` compute the literal cycle $(-489/11, 289/11, 428/11, 174/11)$. Replacing $k_3 = 3$ with $k_3 = -3$ (`sec4K`) yields $B_3(-69/11) = 12/11$ (`sec4_step_three_at_neg69_div_11`) and the displayed cycle $(-69/11, 37/11, 50/11, 12/11)$ (`sec4_cycleTerm_zero` through `sec4_cycleTerm_five`).

3. **Section 4 base typo in $U_i$ (`main.tex:226`, `arXiv:2307.11990v5`)**
   - *Discrepancy*: Line 226 prints $U_i = 2^i / 11$ ($i = 0, 1, 2, 3, 4$), whereas the definition $U_i = q^i / (q^n - p_0 p_1 p_2 p_3)$ with $q = 3$ and $q^n - p_0 p_1 p_2 p_3 = 11$ gives $U_i = 3^i / 11$, which matches the divisibility checks $11 \mid (4 + 2 \cdot 3^2)$ and $11 \mid (-5 - 13 \cdot 3^1)$ immediately following on lines 226 and 238.
   - *Counterexample & repair*: In [`Examples.lean`](Papers/arxiv_2307_11990/Examples.lean), `sec4_unitTerm` proves `unitTerm 3 sec4P i = 3 ^ i / 11`, `sec4_unitTerm_two_ne` witnesses $U_2 = 9/11 \neq 2^2/11$, and `sec4_two_pow_combo_ne_two` shows $4 \cdot (2^0/11) + 2 \cdot (2^2/11) = 12/11 \neq 2$.

4. **Section 5 opposite-sign integer cycles in $p$-adic digit tail agreement (`main.tex:250`, `arXiv:2307.11990v5`)**
   - *Discrepancy*: Line 250 states without restriction that if $p^l x_i - p^{\sigma(i, i + b)} x_{i + b} \in \mathbb{Z}$, then the $p$-adic digits of $p^l x_i$ and $p^{\sigma(i, i + b)} x_{i + b}$ agree from some place value onward. When $x_i \in \mathbb{Z}$ and the two scaled integers have opposite signs, one canonical base-$p$ expansion has trailing digits $0$ while the other has trailing digits $p - 1$.
   - *Counterexample & repair*: In [`Applications.lean`](Papers/arxiv_2307_11990/Applications.lean), `counterexample_opposite_sign_digits_ne` exhibits $q = 2, p = 3, n = 2$ with $B_0(x) = (3x - 5)/2$, $B_1(x) = (x + 3)/2$, giving $x_0 = -1, x_1 = 1$, $3^0 U_0 - U_1 = -1 \in \mathbb{Z}$, and $3^0 x_0 - 3^1 x_1 = -4 \in \mathbb{Z}$, while for every $d \ge 2$ the $d$-th $3$-adic digit of $3^0 x_0 = -1$ is $2$ and that of $3^1 x_1 = 3$ is $0$. When $x_i \notin \mathbb{Z}$ (`twoType_padicDigit_eventually_eq`, `twoType_baseAdicDigit_eventually_eq`) or when both scaled integers have the same sign (`padicInt_digit_eventually_eq_of_sub_intCast_nonneg`, `padicInt_digit_eventually_eq_of_sub_intCast_neg`), eventual digit agreement holds.

5. **Section 5 positive $S$-step count ($m > 0$) for $p$-adic integrality (`main.tex:250`, `arXiv:2307.11990v5`)**
   - *Discrepancy*: Line 250 expands $x_i$ as a $p$-adic integer under $(p, q) = 1$, which requires at least one $S$-step ($m > 0$) so that $p \nmid q^n - p^m$; when $m = 0$ and $p \mid q^n - 1$, $x_i$ can have $p$-adic norm greater than $1$.
   - *Counterexample & repair*: In [`Applications.lean`](Papers/arxiv_2307_11990/Applications.lean), `counterexample_zero_s_count_norm_gt_one` exhibits $q = -2, p = 3, n = 2, m = 0$ with $B_0(x) = x/(-2)$ and $B_1(x) = (x + 1)/(-2)$, giving $(3, -2) = 1$ and $3^0 U_0 - U_1 = 1 \in \mathbb{Z}$, while $x_0 = 1/3$ satisfies $\|x_0\|_3 = 3 > 1$ ($x_0 \notin \mathbb{Z}_3$). Assuming $0 < m$ (`not_dvd_denom_twoTypeMul`, `not_dvd_den_pow_mul_cycleTerm`) guarantees $x_i \in \mathbb{Z}_p$.

6. **Section 5 base-$p$ restriction in $p$-adic digit tail agreement (`main.tex:250`, `arXiv:2307.11990v5`)**
   - *Discrepancy*: Line 250 introduces $S_k(x) = (px + k)/q$ for a nonzero integer $p$ with $(p, q) = 1$ (preserved for general `p : ℤ` in `twoType_linearComb_isInt`), and then discusses $p$-adic digit agreement. For $|p| = 1$, no $p$-adic digit expansion exists, and Mathlib's canonical $p$-adic integer ring $\mathbb{Z}_p$ (`PadicInt.digit`) requires $p$ to be prime.
   - *Repair & generalization*: In [`Applications.lean`](Papers/arxiv_2307_11990/Applications.lean) (building on [`BaseAdic.lean`](Papers/arxiv_2307_11990/BaseAdic.lean)), `twoType_padicDigit_eventually_eq` establishes eventual digit agreement in $\mathbb{Z}_p$ for prime $p$ (`[Fact p.Prime]`), while `twoType_baseAdicDigit_eventually_eq` proves the same eventual base-$|p|$ digit agreement (`baseAdicDigit p.natAbs`, coinciding with `PadicInt.digit` when $p$ is prime via `baseAdicDigit_eq_padicInt_digit`) for every integer $p$ with $|p| > 1$.

## Source & Attribution

- **Title**: *On integer linear combinations of terms of rational cycles for the generalized 3x+1 problem*
- **Author(s)**: Yagub N. Aliyev
- **Copyright**: Copyright © 2023 Yagub N. Aliyev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.11990 (`arXiv:2307.11990v5`); DOI: https://doi.org/10.7546/nntdm.2025.31.3.658-666; *Notes on Number Theory and Discrete Mathematics* 31(3), 658–666 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope & Module Structure

- Package modules under [`Papers/arxiv_2307_11990/`](Papers/arxiv_2307_11990/) (`namespace Papers.arxiv_2307_11990`).
- All declarations live inside `namespace Papers.arxiv_2307_11990` and are built directly on canonical `Mathlib` (`Nat.totient`, `IsCoprime`, `ZMod`, `ℚ`), `TauCeti.NumberTheory.Padics.PadicIntegers`, and `PaperLib.NumberTheory.Padics.DigitPeriodicity` carriers.

| Module | Source section (`main.tex`) | Key Lean declarations (`Papers.arxiv_2307_11990.*`) |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2307_11990/Basic.lean) | Section 2 (lines 135–166) & Section 5 (line 281) | `step`, `compFrom`, `cyclicComp`, `fragProd`, `mulProd`, `denom`, `cycleNum`, `cycleTerm`, `cyclicComp_eq_self_iff`, `cycleTerm_den_dvd_denom`, `unitTerm`, `unitTerm_length`, `cycleTerm_eq_sum_unitTerm`, `exists_int_linearComb_unitTerm_iff`, `exists_int_unitTerm_totient`, `infinite_nonzero_unitTerm_pairs`, `example_sec2_denom`, `example_sec2_not_one_one`, `example_sec2_nine_one`, `lemma_2_1`, `lemma_2_1_iff`, `lemma_2_2` |
| [`MainResults.lean`](Papers/arxiv_2307_11990/MainResults.lean) | Section 3 (lines 167–222) | `mainTermCoeff`, `linearComb_cycleTerm_eq_sum_mainTermCoeff`, `exists_int_mainTermCoeff`, `theorem_3_1`, `pow_mul_cycleTerm_sub_fragProd_mul_isInt`, `corollary_3_2`, `exists_int_unitTerm_zero_add_length_iff`, `remark_b_zero`, `remark_b_length`, `corollary_3_4`, `corollary_3_5` |
| [`Examples.lean`](Papers/arxiv_2307_11990/Examples.lean) | Section 4 (lines 223–249) | `sec4P`, `sec4K`, `sec4KSource`, `sec4_isCoprime`, `sec4_denom`, `sec4_unitTerm`, `sec4Source_*`, `sec4_cycleTerm_zero`–`sec4_cycleTerm_five`, `sec4_cyclicComp_fixed`, `sec4_cycleTerm_den`, `sec4_combo_one_isInt`, `sec4_combo_one_val_zero`–`sec4_combo_one_val_four`, `sec4_combo_two_isInt`, `sec4_combo_two_val_zero`–`sec4_combo_two_val_three` |
| [`BaseAdic.lean`](Papers/arxiv_2307_11990/BaseAdic.lean) | Section 5 (line 250) | `baseAdicAppr`, `baseAdicDigit`, `baseAdicDigit_eventually_eq_of_sub_intCast` |
| [`Applications.lean`](Papers/arxiv_2307_11990/Applications.lean) | Section 5 (lines 250–283) | `stepS`, `stepT`, `twoTypeMul`, `totalSCount`, `fragSCount`, `twoType_linearComb_isInt`, `ratToPadicInt`, `padicInt_digit_eventually_eq_of_sub_intCast_of_not_mem_range`, `twoType_padicDigit_eventually_eq`, `baseAdicDigit_eq_padicInt_digit`, `twoType_baseAdicDigit_eventually_eq`, `counterexample_opposite_sign_digits_ne`, `counterexample_zero_s_count_norm_gt_one`, `sec5_cycleTerm`, `sec5_unitTerm_diffs`, `sec5_linearComb_isInt`, `sec5_digits_table`, `sec5_digit_period_three_x0`, `collatz_known_cycles`, `theorem_3_1_converse_false`, `corollary_3_2_converse_false`, `cycleTerm_repeat_zero`, `p1_pow_cycleTerm_zero`–`p5_pow_cycleTerm_zero` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2307_11990.Basic Papers.arxiv_2307_11990.MainResults Papers.arxiv_2307_11990.Examples Papers.arxiv_2307_11990.BaseAdic Papers.arxiv_2307_11990.Applications
lake exe axioms --module Papers.arxiv_2307_11990.Applications
```
