# Irreducibility via Location of Zeros (`arXiv:2309.08502v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the preprint *Irreducibility via location of zeros* by Jitender Singh and Sanjeev Kumar (`arXiv:2309.08502v2`, source file `JSSK2023v4.tex`).

## Formalization Notes

Adapted (AI-generated Lean 4 formalization) from: Jitender Singh and Sanjeev Kumar, *Irreducibility via location of zeros*, `arXiv:2309.08502` (`arXiv:2309.08502v2`, https://arxiv.org/abs/2309.08502). Original paper copyright © 2023 Jitender Singh, Sanjeev Kumar, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode; provided without warranties under Section 5). No endorsement by the original authors is implied. See `README.md` for full attribution details.

All theorems, corollaries, lemmas, and equivalence remarks in Sections 1 and 2, together with Examples 3, 4, 5, and 6 in Section 3 of `JSSK2023v4.tex` (`arXiv:2309.08502v2`), hold as stated and are proved unconditionally under standard Lean axioms. Below we record two localized proof-step discrepancies in Section 3, Examples 1 and 2, when invoking Theorems 1 and 2 for $\ell \ge 2$, together with our higher-order irreducibility and annular zero-separation formalizations bypassing those gaps.

---

### 1. Section 3, Example 1 (`JSSK2023v4.tex`, lines 288–300, `arXiv:2309.08502v2`)

- **Compiled source passage**: For positive integers $\ell$, $k \ge m + \ell$, $m > \ell$, $d \ge 1$, and a prime $p \ge 1 + d$ with $\gcd(p, \ell) = 1$ and $\gcd(k, \ell) = 1$, Example 1 defines
  $$
  F_1(z) = p^\ell + p^{\ell-1} z + \dots + p z^{\ell-1} - \ell z^\ell \pm (p^k d) z^m,
  $$
  evaluates $|F_1(p)| / d = p^{k + m}$ at $\alpha = 1$ and $n = p$, notes that $p$ divides $F_1^{(i)}(p) / i!$ for $0 \le i \le \ell - 1$, and concludes that $F_1$ is irreducible in $\mathbb{Z}[z]$ by Theorem 1 (Section 1).
- **Note**: Because $|F_1(p)| / d = p^{k + m}$, applying Theorem 1 at $n = p$ with prime-power exponent $K = k + m$ requires both $\gcd(k + m, \ell) = 1$ and full prime-power divisibility $p^{k + m} \mid F_1^{(i)}(p) / i!$ for each $0 \le i \le \ell - 1$ (rather than $p \mid F_1^{(i)}(p) / i!$).
  1. When $\gcd(k + m, \ell) > 1$ (for instance $(p, \ell, m, k, d, \varepsilon) = (5, 2, 3, 5, 1, 1)$, satisfying every parameter assumption of Example 1), $\gcd(k, \ell) = \gcd(5, 2) = 1$ holds while $\gcd(k + m, \ell) = \gcd(8, 2) = 2 \neq 1$; also at $k = m + \ell$ and $d = 1$, line 295's intermediate step $p^k d \ge p^{m + \ell + 1}$ does not hold, although strict Perron dominance $|a_m| > \sum_{i=0}^{m-1} |a_i|$ holds across all stated parameters (`perron_dom_example1Poly`).
  2. Even when $\gcd(k + m, \ell) = 1$ (for instance $(p, \ell, m, k, d, \varepsilon) = (5, 2, 4, 7, 1, 1)$), at $i = 1 < \ell$ one has $F_1'(5) = -15 + 4 \cdot 5^{10}$, which is divisible by $5$ but not by $5^{k + m} = 5^{11}$.
- **Lean counterexamples & higher-order formalization** (`Papers/arxiv_2309_08502/Examples.lean`, `Papers/arxiv_2309_08502/Example1Structure.lean`, `Papers/arxiv_2309_08502/Example1HigherOrder.lean`):
  - Counterexamples to the Theorem 1 hypotheses at $\alpha = 1, n = p$ for $\ell \ge 2$: `Papers.arxiv_2309_08502.example1Poly_discrepancy_not_coprime` and `Papers.arxiv_2309_08502.example1Poly_discrepancy_not_pow_dvd_hasseDeriv`.
  - Perron dominance and $\ell = 1$ irreducibility (`Examples.lean`): `Papers.arxiv_2309_08502.perron_dom_example1Poly` (Perron dominance at $\alpha = 1$ for all $1 \le \ell < m$ and $k \ge m + \ell$) and `Papers.arxiv_2309_08502.irreducible_example1Poly_of_ell_eq_one` (unconditional irreducibility in $\mathbb{Z}[X]$ via Theorem 1 for the $\ell = 1$ subfamily $p - z \pm (p^k d) z^m$ for all $m \ge 2$, $k \ge m + 1$, $1 \le d$, and prime $p \ge 1 + d$). Higher-order $(\ell = 2, k = 3)$ applicability of Theorem 1 is separately witnessed by `Papers.arxiv_2309_08502.irreducible_witness_perron_prime_pow` in `MainTheorems.lean`.
  - Full unconditional irreducibility in $\mathbb{Z}[X]$ for all $\ell \ge 1$ bypassing the Theorem 1 gap (`Example1Structure.lean`, `Example1HigherOrder.lean`):
    - `Papers.arxiv_2309_08502.irreducible_example1Poly`: unconditional irreducibility of $F_1$ in $\mathbb{Z}[X]$ for **all $\ell \ge 1$** under the parameter hypotheses of Example 1 (prime $p \ge 1 + d$, $m > \ell$, $k \ge m + \ell$, $d \ge 1$, $\gcd(p, \ell) = 1$, $\varepsilon \in \{1, -1\}$, without even needing $\gcd(k, \ell) = 1$), proved via an Ostrowski / Newton-polygon $p$-adic valuation analysis on factorizations of $F_1((z + 1)p)$ combined with Archimedean root bounds.
    - Direct corollaries and specialized families in `Example1HigherOrder.lean`: `Papers.arxiv_2309_08502.irreducible_example1Poly_of_ell_le_five` (for $1 \le \ell \le 5$ under all Example 1 hypotheses including $\gcd(k, \ell) = 1$), `Papers.arxiv_2309_08502.irreducible_example1Poly_of_coprime_sub` ($\gcd(k, m - \ell) = 1$), `Papers.arxiv_2309_08502.irreducible_example1Poly_of_not_dvd_tri` ($p \nmid \ell(\ell + 1)/2$), and `Papers.arxiv_2309_08502.irreducible_example1Poly_of_d_eq_one_of_not_sq_dvd_tri` ($d = 1$ and $p^2 \nmid \ell(\ell + 1)/2$).

---

### 2. Section 3, Example 2 (`JSSK2023v4.tex`, lines 301–314, `arXiv:2309.08502v2`)

- **Compiled source passage**: For positive integers $\ell \ge 2$, $j > \ell$, $k \ge 2(m + \ell) + j$, $m \ge j + 1$, $d \ge 1$, and a prime $p \ge 1 + d$ with $\gcd(p, \ell - 1) = 1$ and $\gcd(k, \ell) = 1$, Example 2 defines
  $$
  F_2(z) = p^m + (p^{\ell-1} z + \dots + p z^{\ell-1}) - (\ell - 1) z^\ell \pm (p^{k - j} d) z^j - z^m,
  $$
  sets $\alpha = 1 / p$, $\beta = p^2$, and $n = p$, writes $|a_j| \alpha^j = p^k d \ge p^{2m + 2\ell} > \sum_{i \neq j} |a_i| \beta^i$ (lines 308–310), notes that $p$ divides $F_2^{(i)}(p) / i!$ for $0 \le i \le \ell - 1$, and concludes that $F_2$ is irreducible in $\mathbb{Z}[z]$ by Theorem 2 (Section 1).
- **Note**:
  1. Since $|a_j| = p^{k - j} d$ and $\alpha = 1 / p$, the product $|a_j| \alpha^j$ equals $p^{k - 2j} d$ rather than $p^k d$. For $(p, \ell, j, m, k, d, \varepsilon) = (3, 2, 5, 6, 21, 1, 1)$ (satisfying every assumption of Example 2), $|a_5| \alpha^5 = 3^{11}$ whereas $\sum_{i \neq 5} |a_i| \beta^i = 3^6 + 3^3 + 3^4 + 3^{12} > 3^{12} > 3^{11}$, so the unscaled annular dominance inequality of Theorem 2 at $\alpha = 1 / p, \beta = p^2$ does not hold in one step under $k \ge 2(m + \ell) + j$.
  2. As in Example 1, applying Theorem 2 at $n = p$ with $|F_2(p)| / d = p^k$ requires $p^k \mid F_2^{(i)}(p) / i!$ for all $0 \le i \le \ell - 1$; at $(3, 2, 5, 6, 21, 1, 1)$ and $i = 1 < \ell$, $F_2'(3) = -3 - 6 \cdot 3^5 + 5 \cdot 3^{20}$ is divisible only by $3$ and not by $3^{21}$.
- **Lean counterexample, exact-exponent zero separation, and higher-order irreducibility** (`Papers/arxiv_2309_08502/Examples.lean`, `Papers/arxiv_2309_08502/Example2HigherOrder.lean`, `Papers/arxiv_2309_08502/Example2Structure.lean`, `Papers/arxiv_2309_08502/Example2Resultant.lean`, `Papers/arxiv_2309_08502/Example2GeneralCases.lean`, `Papers/arxiv_2309_08502/Example2Case3b.lean`, `Papers/arxiv_2309_08502/Example2General.lean`):
  - Simultaneous counterexample on $(p, \ell, j, m, k, d, \varepsilon) = (3, 2, 5, 6, 21, 1, 1)$: `Papers.arxiv_2309_08502.example2Poly_discrepancy_witness`.
  - Exact-exponent complex zero separation for all $\ell \ge 2$ (`Example2HigherOrder.lean`): applying Theorem 2's annular dominance inequality separately on $(\alpha, \beta) = (1, p^2)$ (`Papers.arxiv_2309_08502.annulus_dom_example2Poly`) and on $(\alpha, \beta) = (1 / p, 1)$ (`Papers.arxiv_2309_08502.annulus_dom_example2Poly_inv_prime`) yields unconditional root exclusion outside $[1 / p, p^2]$ (`Papers.arxiv_2309_08502.norm_lt_or_lt_norm_example2Poly`) under the paper's **exact** exponent bound $k \ge 2(m + \ell) + j$.
  - Full unconditional irreducibility in $\mathbb{Z}[X]$ for all $\ell \ge 2$ and $m \ge j + 1$ bypassing the Theorem 2 gap (`Example2HigherOrder.lean`, `Example2Structure.lean`, `Example2Resultant.lean`, `Example2GeneralCases.lean`, `Example2Case3b.lean`, `Example2General.lean`):
    - `Papers.arxiv_2309_08502.irreducible_example2Poly`: proves unconditional irreducibility in $\mathbb{Z}[X]$ of `example2Poly p ℓ j m k d ε` for **all** $\ell \ge 2$, $j > \ell$, $m \ge j + 1$, $k \ge 2(m + \ell) + j$, $d \ge 1$, prime $p \ge 1 + d$, $\gcd(p, \ell - 1) = 1$, and $\varepsilon \in \{1, -1\}$ (without needing $\gcd(k, \ell) = 1$). The proof combines the exact-exponent root-free annulus $[1/p, p^2]$ (`norm_lt_or_lt_norm_example2Poly`), $p$-adic valuation and shifted-polynomial (`example2ScaledPoly`) factorization analysis, Archimedean root-product estimates (`Example2GeneralCases.lean`, `Example2Case3b.lean`), and a $2$-adic Sylvester resultant bound (`Example2Resultant.lean`) for $p = 2$.
    - Direct subfamily theorems in `Example2HigherOrder.lean`: `Papers.arxiv_2309_08502.irreducible_example2Poly_of_ell_eq_two` (for $\ell = 2$ without $\gcd(k, 2) = 1$) and `Papers.arxiv_2309_08502.irreducible_example2Poly_of_m_eq_j_add_one` (for $m = j + 1$ across all $\ell \ge 2$, without $\gcd(p, \ell - 1) = 1$ or $\gcd(k, \ell) = 1$).
  - Strengthened-exponent & repaired $\ell = 1$ statements (`Examples.lean`): strengthening the exponent bound to $k \ge 2(m + \ell) + 2j$ yields single-step unscaled annular dominance (`Papers.arxiv_2309_08502.annulus_dom_example2Poly_of_two_mul_j_le`, `Papers.arxiv_2309_08502.norm_lt_or_lt_norm_example2Poly_of_two_mul_j_le`), while using exponent $k + j$ on $z^j$ with the $\ell = 1$ linear block $(p^m - p) + z \pm (p^{k + j} d) z^j - z^m$ yields unconditional irreducibility in $\mathbb{Z}[X]$ via Theorem 2 (`Papers.arxiv_2309_08502.irreducible_example2RepairedPoly`). Higher-order $(\ell = 2, k = 3)$ applicability of Theorem 2 is separately witnessed by `Papers.arxiv_2309_08502.irreducible_witness_annulus_prime_pow` in `MainTheorems.lean`.

## Source & Attribution

- **Title**: *Irreducibility via location of zeros*
- **Author(s)**: Jitender Singh, Sanjeev Kumar
- **Copyright**: Copyright © 2023 Jitender Singh, Sanjeev Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.08502 (`arXiv:2309.08502`, `arXiv:2309.08502v2`); arXiv math.NT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

Every theorem, lemma, corollary, equivalence remark, and parametric example in `arXiv:2309.08502v2` is formalized directly on canonical univariate polynomials `ℤ[X]`, `ℝ[X]`, and `ℂ[X]` inside `namespace Papers.arxiv_2309_08502`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axiom assumptions:

- **Section 1 (Introduction — Theorem A, Theorems 1–3, Remark, Corollaries 4–6)**:
  - **Theorem A**: Irreducibility of $f_m(z) = z^m - z^{m-1} - \dots - z - 1 \in \mathbb{Z}[z]$ for all $m \ge 2$ (`irreducible_millerPoly`), together with the paper's Bernoulli-inequality real-zero localization in $(2 - 2^{-(m-1)}, 2)$ (`existsUnique_real_root_millerPoly_mem_Ioo`) and Aziz–Mohammad / Eneström–Kakeya unit-disk enclosure of the quotient polynomial (`norm_lt_one_of_aeval_millerQuotient_eq_zero`).
  - **Theorems 1–3**: Perron-disk and unscaled/scaled annular irreducibility criteria combining coefficient dominance with prime-power values $f(n) = \pm p^k d$ and Hasse-derivative divisibility $p^k \mid f^{(i)}(n) / i!$ for $0 \le i < \ell$ (`irreducible_of_perron_prime_pow`, `irreducible_of_annulus_prime_pow`, `irreducible_of_scaled_annulus_prime_pow`), plus the $j = \deg f$ reduction remark (`scaled_annulus_dom_at_natDegree_iff`) and explicit $(k, \ell) = (3, 2)$ witnesses.
  - **Corollaries 4–6**: Specializations where $|f(n)| / d$ is either prime or a prime power coprime to $|f'(n)|$ (`irreducible_of_perron_prime_or_primePow`, `irreducible_of_annulus_prime_or_primePow`, `irreducible_of_scaled_annulus_prime_or_primePow`).
- **Section 2 (Proofs of Theorems 1–3 & Factorization Lemmas A–C)**:
  - **Lemma A, Lemma B, and Lemma C**: Constant-term prime-power factorization criterion (`dvd_coeff_of_dvd_eval_zero_mul`), Bonciocat–Bugeaud–Cipu–Mignotte leading-coefficient criterion for $f + p^k g$ (`dvd_leadingCoeff_of_add_prime_pow_mul_eq_mul`), reciprocal leading-coefficient criterion (`dvd_coeff_sub_of_dvd_leadingCoeff_mul`), and the reciprocal-polynomial equivalence construction (`reflect_eq_add_prime_pow_mul_of_not_dvd_coeff`, `dvd_coeff_of_dvd_eval_zero_mul_via_bonciocat`).
- **Section 3 (Examples 1–6)**:
  - Unconditional irreducibility proofs in `ℤ[X]` for Examples 3, 4, 5, and 6 (`irreducible_example3Poly`, `irreducible_example4Poly`, `irreducible_example5Poly`, `irreducible_example6Poly`).
  - Formalized discrepancy witnesses, unconditional all-$\ell$ Example 1 irreducibility, exact-exponent annular zero separation, unconditional all-$\ell \ge 2$ and all-$m \ge j + 1$ Example 2 irreducibility, and repaired statements (`example1Poly_discrepancy_not_coprime`, `example1Poly_discrepancy_not_pow_dvd_hasseDeriv`, `irreducible_example1Poly_of_ell_eq_one`, `irreducible_example1Poly_of_coprime_sub`, `irreducible_example1Poly_of_not_dvd_tri`, `irreducible_example1Poly_of_d_eq_one_of_not_sq_dvd_tri`, `irreducible_example1Poly_of_ell_le_five`, `irreducible_example1Poly`, `example2Poly_discrepancy_witness`, `annulus_dom_example2Poly`, `annulus_dom_example2Poly_inv_prime`, `norm_lt_or_lt_norm_example2Poly`, `irreducible_example2Poly_of_ell_eq_two`, `irreducible_example2Poly_of_m_eq_j_add_one`, `irreducible_example2Poly`, `annulus_dom_example2Poly_of_two_mul_j_le`, `irreducible_example2RepairedPoly`); see `## Formalization Notes`.

## Module Mapping

| Source section (`JSSK2023v4.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1, Theorem A (lines 104–133) | `Papers/arxiv_2309_08502/TheoremA.lean` | `millerPoly`, `millerQuotient`, `existsUnique_real_root_millerPoly_mem_Ioo`, `card_outer_roots_millerPoly_eq_one`, `irreducible_millerPoly` |
| Section 2, Lemmas A–C & Remark (lines 189–191, 251–285) | `Papers/arxiv_2309_08502/FactorizationLemmas.lean` | `dvd_coeff_of_dvd_eval_zero_mul`, `dvd_coeff_sub_of_dvd_leadingCoeff_mul`, `dvd_leadingCoeff_of_add_prime_pow_mul_eq_mul`, `reflect_eq_add_prime_pow_mul_of_not_dvd_coeff`, `dvd_coeff_of_dvd_eval_zero_mul_via_bonciocat` |
| Sections 1–2, Theorems 1–3, Remark & Corollaries 4–6 (lines 137–185, 192–250) | `Papers/arxiv_2309_08502/MainTheorems.lean` | `eval_iterate_derivative_ediv_factorial`, `norm_lt_of_perron_dom`, `norm_lt_or_lt_norm_of_annulus_dom`, `norm_lt_or_lt_norm_of_scaled_annulus_dom`, `irreducible_of_perron_prime_pow`, `irreducible_of_annulus_prime_pow`, `irreducible_of_scaled_annulus_prime_pow`, `irreducible_of_perron_prime_or_primePow`, `irreducible_of_annulus_prime_or_primePow`, `irreducible_of_scaled_annulus_prime_or_primePow` |
| Section 3, Examples 1–6 (lines 286–365) | `Papers/arxiv_2309_08502/Examples.lean` | `example1Poly`–`example6Poly`, `irreducible_example3Poly`–`irreducible_example6Poly`, `irreducible_example1Poly_of_ell_eq_one`, `annulus_dom_example2Poly_of_two_mul_j_le`, `example2RepairedPoly`, `irreducible_example2RepairedPoly` |
| Section 3, Example 1 structure & Ostrowski helpers (lines 288–300) | `Papers/arxiv_2309_08502/Example1Structure.lean` | `example1Poly_factor_structure`, `ostrowski_comp_X_add_one_bound`, `eval_one_derivative_H1`, `pow_sub_dvd_choose_succ` |
| Section 3, Example 1 higher-order (lines 288–300) | `Papers/arxiv_2309_08502/Example1HigherOrder.lean` | `irreducible_example1Poly`, `irreducible_example1Poly_of_ell_le_five`, `irreducible_example1Poly_of_coprime_sub`, `irreducible_example1Poly_of_not_dvd_tri`, `irreducible_example1Poly_of_d_eq_one_of_not_sq_dvd_tri` |
| Section 3, Example 2 higher-order (`\ell = 2`, `m = j + 1`, separation) (lines 301–314) | `Papers/arxiv_2309_08502/Example2HigherOrder.lean` | `annulus_dom_example2Poly`, `annulus_dom_example2Poly_inv_prime`, `norm_lt_or_lt_norm_example2Poly`, `irreducible_example2Poly_of_ell_eq_two`, `irreducible_example2Poly_of_m_eq_j_add_one` |
| Section 3, Example 2 structure & `p`-adic factor helpers (lines 301–314) | `Papers/arxiv_2309_08502/Example2Structure.lean` | `factor_root_product_bounds`, `norm_pow_inner_lt_example2Poly`, `norm_pow_outer_gt_example2Poly`, `example2ScaledPoly_eq`, `example2Poly_factor_structure`, `eval_one_derivative_H2`, `pow_sub_dvd_ex2_coeff` |
| Section 3, Example 2 `p = 2` Sylvester resultant helpers (lines 301–314) | `Papers/arxiv_2309_08502/Example2Resultant.lean` | `contradiction_resultant_p_two` |
| Section 3, Example 2 case-analysis & Ostrowski helpers (lines 301–314) | `Papers/arxiv_2309_08502/Example2GeneralCases.lean` | `norm_lt_c_in_of_two_mul_j_lt`, `norm_gt_p_pow_four_of_le_two_mul_j`, `c_out_real_properties`, `padicValNat_ell_and_tri`, `contra_vP_eq_zero`, `contra_vQ_eq_zero`, `ostrowski_bound_of_E_add_one_le` |
| Section 3, Example 2 Case 3b closure (lines 301–314) | `Papers/arxiv_2309_08502/Example2Case3b.lean` | `contra_subcase_E_add_one_le` |
| Section 3, Example 2 full higher-order irreducibility (lines 301–314) | `Papers/arxiv_2309_08502/Example2General.lean` | `irreducible_example2Poly` |
