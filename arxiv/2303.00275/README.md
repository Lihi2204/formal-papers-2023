# Formalization of `arXiv:2303.00275` — *Multi-Stirling numbers of the second kind*

Lean 4 (`v4.36.0`, `module` system) formalization of Taekyun Kim, Dae San Kim, and Hye Kyung
Kim, *Multi-Stirling numbers of the second kind* (`main.tex`,
`arXiv:2303.00275v1`, dated `2023-03-01`). All definitions, generating identities,
specializations, Theorems 1, 2, 4, and 5, and the amended forms of Eq. (21) and Theorems 3,
6, and 7 are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only,
with zero `sorry`s, zero megatheorems, and zero open-conjecture assumptions. Three printed key
results (Theorem 3, Theorem 6, and Theorem 7) and the middle integrand of Eq. (21) are false as
printed in `arXiv:2303.00275v1` and are formally disproved and amended (see
`## Refuted Key Results` below and [Formalization Notes](#formalization-notes)).

## Formalization Notes

This document records four statement discrepancies identified while formalizing the compiled LaTeX
source `main.tex` (`arXiv:2303.00275v1`, dated `2023-03-01`) of
Taekyun Kim, Dae San Kim, and Hye Kyung Kim, *Multi-Stirling numbers of the second kind*. Each item
is accompanied by machine-checked counterexamples and disproofs on the canonical analytic or formal
power-series carriers used in the paper, together with the sharp amended theorem proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`Papers/arxiv_2303_00275/Theorem3AndIntegralErrata.lean` and
`Papers/arxiv_2303_00275/Theorem6And7Errata.lean` (with standing-hypothesis non-vacuity verified in
`Papers.arxiv_2303_00275.exists_errata_and_repairs_witness`).

---

### 1. Equation (21) (Section 2, `main.tex:245`) — Omitted Derivative in Middle Integrand

- **Compiled source location (`arXiv:2303.00275v1`)**: `main.tex:245`
  (Section 2, Eq. (21)).
- **Source display**:
  $$\mathrm{Li}_{1,1}(1 - e^{1 - e^t}) = \int_0^t \mathrm{Li}_{1,1}(1 - e^{1 - e^x})\,dx = \int_0^t e^x(e^x - 1)\,dx = \frac{1}{2!}(e^t - 1)^2.$$
- **Note**:
  In view of Eq. (20) immediately above (`main.tex:238`,
  $\frac{d}{dt}\mathrm{Li}_{1,1}(1 - e^{1 - e^t}) = e^t\mathrm{Li}_1(1 - e^{1 - e^t}) = e^t(e^t - 1)$),
  the middle integrand omits $\frac{d}{dx}$ (or equivalently omits the factor $e^x$ while printing
  $\mathrm{Li}_{1,1}$ in place of $\mathrm{Li}_1$). On $[0, 1]$, since
  $\mathrm{Li}_{1,1}(1 - e^{1 - e^x}) = \frac{1}{2}(e^x - 1)^2$ is strictly increasing and bounded
  above by $\frac{1}{2}(e - 1)^2$, its integral over $[0, 1]$ is strictly smaller than
  $\frac{1}{2}(e^1 - 1)^2$.
- **Lean counterexamples and repairs (`Papers/arxiv_2303_00275/Theorem3AndIntegralErrata.lean`)**:
  - `Papers.arxiv_2303_00275.eq21_integral_counterexample` proves
    $\int_0^1 \mathrm{Li}_{1,1}(1 - e^{1 - e^x})\,dx \neq \frac{1}{2}(e - 1)^2$ in $\mathbb{C}$
    (and `Papers.arxiv_2303_00275.eq21_real_integral_counterexample` proves the real-part
    inequality).
  - `Papers.arxiv_2303_00275.eq21_repaired_integral` and
    `Papers.arxiv_2303_00275.eq21_repaired_integral_closed_form` prove
    $\mathrm{Li}_{1,1}(1 - e^{1 - e^t}) = \int_0^t e^x \mathrm{Li}_1(1 - e^{1 - e^x})\,dx =
    \frac{1}{2}(e^t - 1)^2$ for all $t \ge 0$, while
    `Papers.arxiv_2303_00275.derivative_multiStirlingSecondSeries_two_ones` and
    `Papers.arxiv_2303_00275.multiStirlingSecondSeries_two_ones`
    (`Papers/arxiv_2303_00275/MultiStirlingSecond.lean`) establish the formal power-series
    derivative Eq. (20) and closed form.

---

### 2. Theorem 3 (Section 2, `main.tex:340-357`, Eq. (27)) — Formal Series Divergence and Non-Vanishing for $0 \le n < r$

- **Compiled source location (`arXiv:2303.00275v1`)**: `main.tex:340`
  (Section 2, derivation Eq. (27) at `main.tex:320-328`, Theorem 3 Part 1 at `main.tex:345`,
  and Theorem 3 Part 2 at `main.tex:353`).
- **Statement discrepancies**:
  1. **Part 1 (`main.tex:345`)**: Expanding $(1 - e^{1 - e^t})^{-r}$ in Eq. (27) as
     $\sum_{l=0}^{\infty} \binom{r + l - 1}{l} e^{l(1 - e^t)}$ applies the binomial series for
     $(1 - u)^{-r}$ at $u = e^{1 - e^t}$, whose constant term at $t = 0$ is $1$ rather than $0$.
     As a result, the inner infinite sum over $l$ in Part 1,
     $$\sum_{l=0}^{\infty} \sum_{j=0}^{n - r} \binom{r + l - 1}{l} \phi_j(-l) \binom{n}{j} \genfrac{\{}{\}}{0pt}{}{n - j}{k_1, \dots, k_r},$$
     diverges for every nonempty index tuple $k = (k_1, \dots, k_r)$ ($r \ge 1$) at $n = r$: at
     $n = r$ ($j = 0$), the $l$-th summand equals
     $\binom{r + l - 1}{l} \genfrac{\{}{\}}{0pt}{}{r}{k_1, \dots, k_r}$ with
     $\genfrac{\{}{\}}{0pt}{}{r}{k_1, \dots, k_r} = r! \prod_{i=1}^r i^{-k_i} \neq 0$, which does not
     tend to $0$ as $l \to \infty$.
  2. **Part 2 (`main.tex:353`)**: Because $(1 - e^{1 - e^t})^r$ vanishes to order $r$ at $t = 0$ while
     $\mathrm{Li}_{k_1, \dots, k_r}(1 - e^{1 - e^t})$ also vanishes to order $r$, their quotient
     $\mathcal{B}^{(k)}(e^t - 1)$ in Eq. (26) has nonzero constant term $B_0^{(k)} \neq 0$
     and nonzero low-degree coefficients for $0 \le n < r$. Hence
     $\sum_{m=0}^n B_m^{(k_1, \dots, k_r)} \genfrac{\{}{\}}{0pt}{}{n}{m} = 0$ fails for $0 \le n < r$
     (in particular, at $n = 0$ for every nonempty $k$, and at $n = 1 < 2$ for $k = [1, 1]$).
- **Lean counterexamples and disproofs (`Papers/arxiv_2303_00275/Theorem3AndIntegralErrata.lean`)**:
  - `Papers.arxiv_2303_00275.theorem3_part1_not_summable`: non-summability of the $l$-series in
    Theorem 3 Part 1 at $n = |k|$ for every nonempty $k \neq []$.
  - `Papers.arxiv_2303_00275.theorem3_part1_tsum_counterexample`: at $k = [1]$ ($r = 1$) and
    $n = 1$, the left-hand side equals $1 / 2$ whereas the totalized infinite series equals $0$.
  - `Papers.arxiv_2303_00275.theorem3_part1_disproof`: formal refutation of the universally
    quantified printed statement of Theorem 3 Part 1.
  - `Papers.arxiv_2303_00275.theorem3_part2_counterexample_zero`: for every nonempty $k \neq []$,
    $0 < |k|$ and the $n = 0$ sum equals $B_0^{(k)} \neq 0$.
  - `Papers.arxiv_2303_00275.theorem3_part2_counterexample_pos`: at $k = [1, 1]$ ($r = 2$) and
    $n = 1$ ($0 < 1 < 2$), the printed sum equals $1 / 2 \neq 0$.
  - `Papers.arxiv_2303_00275.theorem3_part2_disproof`: formal refutation of the universally
    quantified printed statement of Theorem 3 Part 2.
- **Amended statements (`Papers/arxiv_2303_00275/Theorem3AndIntegralErrata.lean`)**:
  Clearing the factor $(1 - e^{1 - e^t})^r$ on the left-hand side of Eq. (26)
  (`Papers.arxiv_2303_00275.subst_exp_sub_one_multiBernoulliSeries`) and expanding the finite
  binomial sum $(1 - e^{1 - e^t})^r = \sum_{l=0}^r (-1)^l \binom{r}{l} e^{-l(e^t - 1)}$ via
  Touchard polynomials $T_j(-l)$
  (`Papers.arxiv_2303_00275.one_sub_innerExpSub_pow_eq_mk_touchard`) yields for all
  $k \in \mathbb{Z}^r$ and $n \in \mathbb{N}$:
  $$\sum_{j=0}^{n} \binom{n}{j} \left(\sum_{l=0}^{r} (-1)^l \binom{r}{l} T_j(-l)\right) \left(\sum_{m=0}^{n - j} B_m^{(k)} \genfrac{\{}{\}}{0pt}{}{n - j}{m}\right) = \genfrac{\{}{\}}{0pt}{}{n}{k_1, \dots, k_r}$$
  (`Papers.arxiv_2303_00275.repaired_theorem3`), which vanishes identically whenever $0 \le n < r$
  (`Papers.arxiv_2303_00275.repaired_theorem3_lt`), alongside the direct finite expansion
  `Papers.arxiv_2303_00275.sum_multiBernoulli_mul_stirlingSecond`.

---

### 3. Theorem 6 (Section 2, `main.tex:450-459`, Eq. (35) at `main.tex:455`) — Outer Index $n$ vs. Summation Index $m$

- **Compiled source location (`arXiv:2303.00275v1`)**: `main.tex:455`
  (Section 2, Theorem 6, Eq. (35); see also Eq. (33) at `main.tex:435` and Eq. (34) at
  `main.tex:440-444`).
- **Note**:
  In the displayed equation Eq. (35) of Theorem 6 (`main.tex:455`), the left-hand side prints
  $\sum_{m=r}^n \genfrac{\{}{\}}{0pt}{}{n}{k_1, \dots, k_r} S_1(n, m)$ with fixed upper parameter
  $n$ instead of the summation index $m$, whereas Eq. (33) directly above it (`main.tex:435`)
  has the correct factor $\genfrac{\{}{\}}{0pt}{}{m}{k_1, \dots, k_r}$. (In addition,
  `main.tex:443-444` and `main.tex:455` print lowercase $l^{(k_1, \dots, k_r)}(m, r)$ for the
  multi-Lah number $L^{(k_1, \dots, k_r)}(m, r)$ introduced in Eq. (8).)
- **Lean counterexample and disproof (`Papers/arxiv_2303_00275/Theorem6And7Errata.lean`)**:
  `Papers.arxiv_2303_00275.theorem6_printed_counterexample` proves at $k = [1, 1]$ ($r = 2$) and
  $n = 3$ that the printed left-hand side equals $-6$ whereas the right-hand side equals $0$, and
  `Papers.arxiv_2303_00275.theorem6_printed_disproof` refutes the printed universal statement.
- **Amended statement (`Papers/arxiv_2303_00275/Theorem6And7Errata.lean`)**:
  Replacing $\genfrac{\{}{\}}{0pt}{}{n}{k_1, \dots, k_r}$ by
  $\genfrac{\{}{\}}{0pt}{}{m}{k_1, \dots, k_r}$ yields for all $k \in \mathbb{Z}^r$ and
  $n \in \mathbb{N}$:
  $$\sum_{m=r}^{n} \genfrac{\{}{\}}{0pt}{}{m}{k_1, \dots, k_r} S_1(n, m) = \sum_{m=r}^{n} \frac{n!}{m!} L^{(k)}(m, r) \binom{r}{n - m} (-1)^{n - m}$$
  (`Papers.arxiv_2303_00275.repaired_theorem6` and `Papers.arxiv_2303_00275.theorem6_repaired`).

---

### 4. Theorem 7 (Section 2, `main.tex:485-494`, displayed equation at `main.tex:490`) — Outer Index $n$ vs. Summation Index $m$

- **Compiled source location (`arXiv:2303.00275v1`)**: `main.tex:490`
  (Section 2, Theorem 7; see also Eq. (36) at `main.tex:462-466` and Eq. (37) at `main.tex:472-477`).
- **Note**:
  As in Theorem 6, the left-hand side of Theorem 7 (`main.tex:490`) prints
  $\frac{1}{r!} \sum_{m=r}^n \genfrac{\{}{\}}{0pt}{}{n}{k_1, \dots, k_r} S_1(n, m)$ with fixed $n$
  instead of $\genfrac{\{}{\}}{0pt}{}{m}{k_1, \dots, k_r}$, whereas `main.tex:466` of Eq. (36)
  gives $\genfrac{\{}{\}}{0pt}{}{m}{k_1, \dots, k_r}$. (In passing from `main.tex:464` to
  `main.tex:466`, `main.tex:465` also contains a display typo $\sum_{n=r}^\infty$ on the outer sum
  that is corrected on `main.tex:466`.)
- **Lean counterexample and disproof (`Papers/arxiv_2303_00275/Theorem6And7Errata.lean`)**:
  `Papers.arxiv_2303_00275.theorem7_printed_counterexample` proves at $k = [1, 1]$ ($r = 2$) and
  $n = 3$ that the printed left-hand side equals $-3$ whereas the right-hand side equals $0$, and
  `Papers.arxiv_2303_00275.theorem7_printed_disproof` refutes the printed universal statement.
- **Amended statement (`Papers/arxiv_2303_00275/Theorem6And7Errata.lean`)**:
  Replacing $\genfrac{\{}{\}}{0pt}{}{n}{k_1, \dots, k_r}$ by
  $\genfrac{\{}{\}}{0pt}{}{m}{k_1, \dots, k_r}$ yields for all $k \in \mathbb{Z}^r$ and
  $n \in \mathbb{N}$:
  $$\frac{1}{r!} \sum_{m=r}^{n} \genfrac{\{}{\}}{0pt}{}{m}{k_1, \dots, k_r} S_1(n, m) = \sum_{j=r}^{n} \genfrac{\{}{\}}{0pt}{}{j}{r} (-1)^{j - r} \binom{n}{j} B_{n - j}^{(k)}$$
  (`Papers.arxiv_2303_00275.repaired_theorem7` and `Papers.arxiv_2303_00275.theorem7_repaired`).

## Source & Attribution

- **Title**: *Multi-Stirling numbers of the second kind*
- **Authors**: Taekyun Kim, Dae San Kim, and Hye Kyung Kim
- **Copyright**: Copyright © 2023 Taekyun Kim, Dae San Kim, and Hye Kyung Kim (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2303.00275 (`arXiv:2303.00275v1`, dated 2023-03-01; `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 formalization modules (`Papers/arxiv_2303_00275.lean`, `Papers/arxiv_2303_00275/*.lean`) and accompanying documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, translating and formalizing its mathematical definitions, statements, and proofs in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Four compiled statements in `main.tex` (`arXiv:2303.00275v1`) are
false as printed under the paper's standing hypotheses and are formally disproved under standard
Lean axioms only (with standing-hypothesis non-vacuity verified in
`Papers.arxiv_2303_00275.exists_errata_and_repairs_witness` and adjusted formulations proved in
`Theorem3AndIntegralErrata.lean` and `Theorem6And7Errata.lean`; see [Formalization Notes](#formalization-notes)):

1. **Eq. (21) (`main.tex:245`, `arXiv:2303.00275v1`)**:
   The middle integral $\int_0^t \mathrm{Li}_{1,1}(1 - e^{1 - e^x})\,dx$ omits $e^x \frac{d}{dx}$.
   Disproved at $t = 1$ in `Papers.arxiv_2303_00275.eq21_integral_counterexample` (and real part
   `Papers.arxiv_2303_00275.eq21_real_integral_counterexample`); repaired integral
   $\mathrm{Li}_{1,1}(1 - e^{1 - e^t}) = \int_0^t e^x \mathrm{Li}_1(1 - e^{1 - e^x})\,dx =
   \frac{1}{2}(e^t - 1)^2$ proved in `Papers.arxiv_2303_00275.eq21_repaired_integral` and
   `Papers.arxiv_2303_00275.eq21_repaired_integral_closed_form`.
2. **Theorem 3 (`main.tex:340-357`, `arXiv:2303.00275v1`)**:
   Both parts are false as printed and formally disproved in
   `Papers.arxiv_2303_00275.theorem3_part1_disproof` and
   `Papers.arxiv_2303_00275.theorem3_part2_disproof` (with concrete witnesses
   `Papers.arxiv_2303_00275.theorem3_part1_not_summable`,
   `Papers.arxiv_2303_00275.theorem3_part1_tsum_counterexample`,
   `Papers.arxiv_2303_00275.theorem3_part2_counterexample_zero`, and
   `Papers.arxiv_2303_00275.theorem3_part2_counterexample_pos`). For **Part 1 (`main.tex:345`)**,
   the inner $l$-series diverges for every nonempty $k$ at $n = |k|$; for **Part 2
   (`main.tex:353`)**, vanishing $\sum_{m=0}^n B_m^{(k)} \genfrac{\{}{\}}{0pt}{}{n}{m} = 0$ for
   $0 \le n < r$ fails for every nonempty $k$ at $n = 0$ and at $k = [1, 1], n = 1$. Adjusted formulations
   are proved in `Papers.arxiv_2303_00275.repaired_theorem3`,
   `Papers.arxiv_2303_00275.repaired_theorem3_lt`, and
   `Papers.arxiv_2303_00275.sum_multiBernoulli_mul_stirlingSecond`.
3. **Theorem 6 (`main.tex:450-459`, `arXiv:2303.00275v1`)**:
   The printed LHS in Eq. (35) has $\genfrac{\{}{\}}{0pt}{}{n}{k_1,\dots,k_r}$ instead of
   $\genfrac{\{}{\}}{0pt}{}{m}{k_1,\dots,k_r}$ inside the $m$-sum (`-6 ≠ 0` at $k = [1, 1], n = 3$).
   Disproved in `Papers.arxiv_2303_00275.theorem6_printed_counterexample` and
   `Papers.arxiv_2303_00275.theorem6_printed_disproof`; repaired in
   `Papers.arxiv_2303_00275.repaired_theorem6` and `Papers.arxiv_2303_00275.theorem6_repaired`.
4. **Theorem 7 (`main.tex:485-494`, `arXiv:2303.00275v1`)**:
   The printed LHS has $\genfrac{\{}{\}}{0pt}{}{n}{k_1,\dots,k_r}$ instead of
   $\genfrac{\{}{\}}{0pt}{}{m}{k_1,\dots,k_r}$ inside the $m$-sum (`-3 ≠ 0` at $k = [1, 1], n = 3$).
   Disproved in `Papers.arxiv_2303_00275.theorem7_printed_counterexample` and
   `Papers.arxiv_2303_00275.theorem7_printed_disproof`; repaired in
   `Papers.arxiv_2303_00275.repaired_theorem7` and `Papers.arxiv_2303_00275.theorem7_repaired`.

All remaining results in `main.tex` (Theorems 1, 2, 4, and 5) are
derived independently from their own generating identities and are formalized in full in
`MultiStirlingSecond.lean`.

## Module Structure and Source Correspondence

All declarations live strictly inside `namespace Papers.arxiv_2303_00275` and reuse canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers:

| Compiled Source Item (`main.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2303_00275.*`) |
|:--- |:--- |:--- |
| Shared definitions (Eq. (4), Eqs. (7)–(8), Eq. (11), Eq. (15), Eqs. (17)–(18), Eq. (28)) | `Defs.lean` | `multiLogCoeff`, `multiLogSeries`, `shiftedMultiLogSeries`, `complexMultiPolylog`, `unsignedMultiStirlingFirst`, `signedMultiStirlingFirst`, `multiBernoulliSeries`, `multiBernoulli`, `multiLahSeries`, `multiLah`, `fubiniOrder`, `fubiniOrderSeries`, `multiStirlingSecondSeries`, `multiStirlingSecond` |
| Falling factorials, Stirling recalls, and Fubini polynomials of order $r$ (Eqs. (1)–(3), Eqs. (15)–(17), lines 91–109, 194–215) | `FubiniPolynomial.lean` | `descPochhammer_zero_eq`, `descPochhammer_succ_eq`, `X_pow_eq_sum_stirlingSecond_descPochhammer`, `stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow`, `fubiniOrder_eq_sum`, `coeff_fubiniOrder`, `eval_fubiniOrder`, `eval_fubiniOrder_one_one`, `coeff_fubiniOrderSeries`, `fubiniOrderSeries_mul_one_sub_pow`, `two_sub_exp_pow_mul_fubiniOrderSeries_one`, `exists_fubiniOrder_witness` |
| Multiple polylogarithms and differential recurrences (Eqs. (4)–(6), lines 111–131) | `MultiPolylogSeries.lean` | `multiLogCoeff_eq_sum_strictMono`, `X_pow_mul_shiftedMultiLogSeries`, `X_mul_derivative_multiLogSeries_concat`, `one_sub_X_mul_derivative_multiLogSeries_concat_one`, `multiLogSeries_replicate_one`, `hasSum_complexMultiPolylog`, `hasSum_multiLogCoeff_mul_pow`, `complexMultiPolylog_natCast`, `complexMultiPolylog_singleton_natCast`, `exists_multiLogSeries_witness` |
| Multi-Bernoulli, multi-Lah, signed & unsigned multi-Stirling 1st kind, and Pochhammer bases (Eqs. (7)–(14), Eqs. (28)–(29), lines 132–193, 359–372) | `MultiSpecialNumbers.lean` | `one_sub_exp_neg_pow_mul_multiBernoulliSeries`, `multiBernoulli_singleton`, `multiBernoulli_replicate_one`, `multiBernoulli_replicate_one_eq_eval`, `one_sub_X_pow_mul_multiLahSeries`, `multiLah_replicate_one`, `unsignedMultiStirlingFirst_replicate_one`, `signedMultiStirlingFirst_eq_neg_one_pow_mul_unsigned`, `signedMultiStirlingFirst_replicate_one`, `descPochhammer_eq_sum_signedStirlingFirst`, `ascPochhammer_eq_sum_stirlingFirst`, `signedStirlingFirst_eq_neg_one_pow_mul_stirlingFirst`, `exists_multiSpecialNumbers_witness` |
| Multi-Stirling numbers of the second kind (Eqs. (18)–(25), Eqs. (30)–(32), Theorems 1, 2, 4, 5, lines 217–309, 375–429) | `MultiStirlingSecond.lean` | `derivative_multiStirlingSecondSeries_append_one`, `multiStirlingSecondSeries_two_ones`, `multiStirlingSecondSeries_three_ones`, `multiStirlingSecondSeries_replicate_one`, `multiStirlingSecond_replicate_one`, `theorem1_multiStirlingSecond_replicate_one` (Theorem 1), `multiStirlingSecond_append_one_succ`, `theorem2_multiStirlingSecond_append_one_succ` (Theorem 2), `multiStirlingSecond_eq_sum_stirlingSecond_mul_unsignedMultiStirlingFirst`, `theorem4_multiStirlingSecond` (Theorem 4), `subst_exp_sub_one_multiLahSeries`, `sum_stirlingSecond_mul_multiLah`, `theorem5_sum_stirlingSecond_mul_multiLah` (Theorem 5), `exists_multiStirlingSecond_witness` |
| Eqs. (21)–(22), Eqs. (26)–(27), and Theorem 3 disproofs & repairs (lines 242–256, 310–357) | `Theorem3AndIntegralErrata.lean` | `eq21_integral_counterexample`, `eq21_real_integral_counterexample`, `eq21_repaired_integral_closed_form`, `eq21_repaired_integral`, `eq22_integral_identity`, `subst_exp_sub_one_multiBernoulliSeries`, `one_sub_innerExpSub_pow_eq_mk_touchard`, `coeff_subst_exp_sub_one_multiBernoulliSeries`, `theorem3_part1_not_summable`, `theorem3_part1_tsum_counterexample`, `theorem3_part1_disproof`, `theorem3_part2_counterexample_zero`, `theorem3_part2_counterexample_pos`, `theorem3_part2_disproof`, `repaired_theorem3`, `repaired_theorem3_lt`, `sum_multiBernoulli_mul_stirlingSecond` |
| Eqs. (33)–(37) and Theorems 6 & 7 disproofs & repairs (lines 430–495) | `Theorem6And7Errata.lean` | `subst_log_multiStirlingSecondSeries`, `coeff_subst_log_multiStirlingSecondSeries`, `repaired_theorem6`, `theorem6_repaired`, `theorem6_printed_counterexample`, `theorem6_printed_disproof`, `repaired_theorem7`, `theorem7_repaired`, `theorem7_printed_counterexample`, `theorem7_printed_disproof`, `exists_errata_and_repairs_witness` |
| Top-level re-export umbrella | `../arxiv_2303_00275.lean` | Re-exports all seven modules under `Papers.arxiv_2303_00275` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2303_00275
```
