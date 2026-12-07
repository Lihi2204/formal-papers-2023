# Two Curious $q$-Supercongruences and Their Extensions (`arXiv:2304.00960`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Haihong He and Xiaoxia Wang, *"Two curious $q$-supercongruences and their extensions"*, proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Two curious q-supercongruences and their extensions*
- **Author(s)**: Haihong He, Xiaoxia Wang
- **Copyright**: Copyright © 2024 Haihong He, Xiaoxia Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.00960 (`arXiv:2304.00960v1`); DOI: https://doi.org/10.1515/forum-2023-0164; *Forum Mathematicum* (2024)
- **Staged Source Provenance**: `main.tex` (`\end{document}` at line 593; unversioned `arXiv:2304.00960`, reflecting the published *Forum Mathematicum* (2024) source).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: All theorems, lemmas, corollaries, parametric extensions, and auxiliary congruences compiled in `main.tex` (`\end{document}` at line 593; unversioned `arXiv:2304.00960`) are formalized in full generality. One statement discrepancy in the unnumbered $p$-adic Gamma ratio formula (`main.tex:481-486`, omitting $\gcd(d, r) = 1$) is repaired and disproved by an explicit counterexample, together with three minor proof-exposition notes (`main.tex:324, 355, 375`), in [Formalization Notes](#formalization-notes).

## Reusable Upstream Modules

- [`PaperLib/Analysis/QCalculus/RamanujanPsi.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/QCalculus/RamanujanPsi.lean): integer-indexed $q$-shifted factorial `QCalculus.qPochhammerZ`.
- [`PaperLib/NumberTheory/QCongruence/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Cyclotomic/QCongruence/Basic.lean) & [`RationalCongruence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Supercongruence/RationalCongruence.lean): `RatFunc.QModEq` and `RatFunc.IsQLocalAt` polynomial-modulus congruences over rational function fields.
- [`PaperLib/Analysis/QCalculus/KarlssonMinton.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/QCalculus/KarlssonMinton.lean): Andrews' terminating $q$-binomial polynomial vanishing/evaluation theorem (Andrews, *The Theory of Partitions*, p. 36) and Gasper's Karlsson--Minton summation formula `(1.9.9)` over any field.
- [`PaperLib/NumberTheory/Padics/MoritaCongruence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Padics/MoritaCongruence.lean): Morita's modulo-$p^2$ shift linearity and shifted power reflection congruences for `PadicInt.moritaSeq` and `PadicInt.moritaGamma`.

## Paper Modules (`namespace Papers.arxiv_2304_00960`)

| Module | Contents | Source lines |
| :--- | :--- | :--- |
| [`Basic.lean`](Papers/arxiv_2304_00960/Basic.lean) | Negative-shift identities for `QCalculus.qPochhammerZ`, `RatFunc.QModEq` helpers, `CoeffDenomCoprime` via `RatFunc.IsQLocalAt`, cyclotomic coprimality | `main.tex:105-123, 200, 255, 260` |
| [`Bridge.lean`](Papers/arxiv_2304_00960/Bridge.lean) | Creative microscoping polynomial bridge, `qZPochhammerPair`, parametric `RatFunc.QModEq`, $q \to 1$ rational bridge, unified sum identity `(2.9)` / Sec. 4 | `main.tex:272, 282-290, 383, 447, 452-459` |
| [`Lemma1.lean`](Papers/arxiv_2304_00960/Lemma1.lean) | Parametric `RatFunc.QModEq` congruences `lemma_one_odd_param_modEq` (`(2.4)`) & `lemma_one_odd_odd_param_modEq` (`(2.5)`), `lemma_one_shifted_modEq_zero` (`(2.3)`), `lemma_one` (`(2.1)`), `lemma_one_r_one` (`(2.2)`) | `main.tex:183-273` |
| [`Theorem3Param.lean`](Papers/arxiv_2304_00960/Theorem3Param.lean) | Exponent `expA`, $a \leftrightarrow a^{-1}$ symmetry, Karlsson--Minton evaluation on symmetric sets | `main.tex:335-384, 394, 408-448` |
| [`Theorem3.lean`](Papers/arxiv_2304_00960/Theorem3.lean) | Parametric extensions `(4.3)`--`(4.6)`, `(3.2)`--`(3.3)`, `theorem_three` (Theorem 4.2, `(4.2)`), `theorem_one` (Theorem 1.2, `(1.7)`), `eq_similar_to` (`(1.5)`) | `main.tex:130-135, 150-157, 345-384, 396-448` |
| [`GuoLemmas.lean`](Papers/arxiv_2304_00960/GuoLemmas.lean) | `guo_p9_d2` (`[6, p. 9]`), `guo_1_1_d2` (`d = 2` of `(1.3)`), `cong_two_four` (`(2.10)`), `guo_odd_d3` (`d = 3` of `(1.4)`) | `main.tex:115-129, 298-300, 305-321` |
| [`Theorem4AndMain.lean`](Papers/arxiv_2304_00960/Theorem4AndMain.lean) | `cong_two_five` (`(2.11)`), `theorem_four`, `theorem_four_d_eq_two`, `theorem_four_d_eq_three`, `theorem_four_all` (Theorem 4.1, `(4.1)`), `eq_odd` (`(1.4)`), `theorem_two` (Theorem 1.1, `(1.6)`), `theorem_wang_li_tang` (Theorem 1.3) | `main.tex:125-129, 142-149, 166-172, 301-332, 388-395, 449-461` |
| [`PadicGammaRatio.lean`](Papers/arxiv_2304_00960/PadicGammaRatio.lean) | $q \to 1$ Pochhammer bridge, `factorial_div_pow_modEq_moritaGamma`, `factorial_div_pow_moritaGamma_counterexample` | `main.tex:481-486` |
| [`Corollary3AndWitnesses.lean`](Papers/arxiv_2304_00960/Corollary3AndWitnesses.lean) | `corollary_three_i`, `corollary_three_ii` (Corollary 4.3(i)--(ii)), `assertion_wang_li_tang` (`(1.8)`), concrete non-vacuity witnesses | `main.tex:160-164, 466-480` |

## Theorem Map

| Paper result | Lean declaration | File |
| :--- | :--- | :--- |
| `(1.3)` / `\eqref{aa}` (`d = 2`), `[6, p. 9]` | `guo_1_1_d2`, `guo_p9_d2` | [`GuoLemmas.lean`](Papers/arxiv_2304_00960/GuoLemmas.lean) |
| `(1.4)` / `\eqref{odd}` (odd `d ≥ 3`; `d = 3`; odd `d ≥ 5`) | `eq_odd`, `guo_odd_d3`, `theorem_four` | [`Theorem4AndMain.lean`](Papers/arxiv_2304_00960/Theorem4AndMain.lean), [`GuoLemmas.lean`](Papers/arxiv_2304_00960/GuoLemmas.lean) |
| `(1.5)` / `\eqref{similar to}` | `eq_similar_to` | [`Theorem3.lean`](Papers/arxiv_2304_00960/Theorem3.lean) |
| Theorem 1.1 (, `(1.6)`) | `theorem_two` | [`Theorem4AndMain.lean`](Papers/arxiv_2304_00960/Theorem4AndMain.lean) |
| Theorem 1.2 (, `(1.7)`) | `theorem_one` | [`Theorem3.lean`](Papers/arxiv_2304_00960/Theorem3.lean) |
| Assertion `(1.8)` (`\eqref{equality-Wang-Li-Tang}`) | `assertion_wang_li_tang` | [`Corollary3AndWitnesses.lean`](Papers/arxiv_2304_00960/Corollary3AndWitnesses.lean) |
| Theorem 1.3 | `theorem_wang_li_tang` | [`Theorem4AndMain.lean`](Papers/arxiv_2304_00960/Theorem4AndMain.lean) |
| Lemma 2.1 (, `(2.1)`--`(2.2)`) | `lemma_one`, `lemma_one_r_one` | [`Lemma1.lean`](Papers/arxiv_2304_00960/Lemma1.lean) |
| Parametric congruences `(2.4)`--`(2.5)` | `lemma_one_odd_param_modEq`, `lemma_one_odd_odd_param_modEq` | [`Lemma1.lean`](Papers/arxiv_2304_00960/Lemma1.lean) |
| Congruences `(2.10)` and `(2.11)` | `cong_two_four`, `cong_two_five` | [`GuoLemmas.lean`](Papers/arxiv_2304_00960/GuoLemmas.lean), [`Theorem4AndMain.lean`](Papers/arxiv_2304_00960/Theorem4AndMain.lean) |
| Gasper's Karlsson--Minton `(3.1)` & `(3.2)`--`(3.3)` | `QCalculus.karlssonMinton_sum`, `param_thm1_gt3`, `param_thm1_three` | [`KarlssonMinton.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/QCalculus/KarlssonMinton.lean), [`Theorem3.lean`](Papers/arxiv_2304_00960/Theorem3.lean) |
| Theorem 4.1 (, `(4.1)`) | `theorem_four`, `theorem_four_d_eq_two`, `theorem_four_d_eq_three`, `theorem_four_all` | [`Theorem4AndMain.lean`](Papers/arxiv_2304_00960/Theorem4AndMain.lean) |
| Theorem 4.2 (, `(4.2)`) | `theorem_three` | [`Theorem3.lean`](Papers/arxiv_2304_00960/Theorem3.lean) |
| Parametric congruences `(4.3)`--`(4.6)` | `param_two_a`, `param_two_b`, `param_C_q_ge_four`, `param_C_q_sub_two` | [`Theorem3.lean`](Papers/arxiv_2304_00960/Theorem3.lean) |
| Corollary 4.3(i)--(ii) | `corollary_three_i`, `corollary_three_ii` | [`Corollary3AndWitnesses.lean`](Papers/arxiv_2304_00960/Corollary3AndWitnesses.lean) |
| $p$-adic Gamma ratio formula (`main.tex:481-486`) | `factorial_div_pow_modEq_moritaGamma` (repaired with `gcd(d, r) = 1`), `factorial_div_pow_moritaGamma_counterexample` | [`PadicGammaRatio.lean`](Papers/arxiv_2304_00960/PadicGammaRatio.lean) |

## Formalization Notes

Observations on the compiled TeX source `main.tex` (`\end{document}` at line 593; unversioned `arXiv:2304.00960`, reflecting the published *Forum Mathematicum* 2024 source, DOI `10.1515/forum-2023-0164`).

### 1. Statement Discrepancy

#### Missing coprimality hypothesis $\gcd(d, r) = 1$ in the unnumbered $p$-adic Gamma ratio formula (`main.tex:481-486`)

- **Source text (`main.tex:481-486`)**:
  > *"for any positive integers $d, r$ with $d > r$ and prime $p \ge 5$ with $p \equiv -r \pmod d$,*
  > $$\frac{\big(p-1-\frac{p+r}{d}\big)!}{(\frac{p+r}{d})!^{d-1}} \equiv -(-1)^{\frac{p+r}{d}}\Gamma_p\big(-\tfrac{r}{d}\big)^d \pmod{p^2}."$$
- **Issue**: Without assuming $\gcd(d, r) = 1$, $p$ can divide $d$ (for instance when $p \mid d$ and $p \mid r$). In general $-r/d$ need not lie in $\mathbb{Z}_p$ (so $\Gamma_p(-r/d)$ is undefined), and even when $\gcd(d, r)$ cancels the factor of $p$ so that $-r/d \in \mathbb{Z}_p$, the modulo-$p^2$ congruence fails.
- **Concrete counterexample** (`Papers.arxiv_2304_00960.factorial_div_pow_moritaGamma_counterexample` in [`PadicGammaRatio.lean`](Papers/arxiv_2304_00960/PadicGammaRatio.lean)):
  Take $d = 10$, $r = 5$, and $p = 5$. Then $0 < r < d$, $p = 5 \ge 5$ is prime, $5 \equiv -5 \pmod{10}$ with $(5 + 5)/10 = 1$, and $-5/10 = -1/2 \in \mathbb{Z}_5$. However,
  $$\frac{(5 - 1 - 1)!}{1!^9} = 6, \qquad -(-1)^1 \Gamma_5(-1/2)^{10} = \Gamma_5(-1/2)^{10} \equiv \Gamma_5(12)^{10} \equiv 11^{10} \equiv 1 \pmod{25},$$
  and $6 \not\equiv 1 \pmod{25}$.
- **Repair**: Corollary 4.3 itself (`main.tex:468, 475`) already assumes $\gcd(d, r) = 1$, which implies $p \nmid d$ whenever $p \equiv -r \pmod d$. Adding `d.Coprime r` in `Papers.arxiv_2304_00960.factorial_div_pow_modEq_moritaGamma` makes the formula true for all odd primes $p$ with $p \equiv -r \pmod d$ (proved via `PadicInt.moritaGamma_shift_pow_modEq_sq`).

### 2. Minor Proof-Exposition Notes

- **Stray parameter symbol in the proof of Theorem 1.2 (`main.tex:355`)**:
  In the $d > 3$ specialization of Karlsson--Minton (where $r = 1$), `main.tex:355` writes $n_{(d-3)/2} = n_{(d+1)/2} = (n+r)/d - 1$ and $n_j = (n+r)/d$ using $r$ in place of $1$; the correct exponents are $(n+1)/d - 1$ and $(n+1)/d$, as used in Theorem 1.2 (`main.tex:154`) and formalized in `Papers.arxiv_2304_00960.param_thm1_gt3`.
- **Termination index in the $d = 3$ proof of Theorem 1.2 (`main.tex:375`)**:
  In the $d = 3$ case (`main.tex:369-375`), `main.tex:375` takes $N = (2n-1)/3 = n - (n+1)/3$ in `(3.1)` rather than $n - 1 - (n+1)/3$; because $(q^3; q^3)_{(2n-1)/3} = (q^3; q^3)_{n-1-(n+1)/3}(1 - q^{2n-1})$ and $(1 - q^{2n-1}) = -q^{2n-1}(1 - q^{1-2n})$, canceling the factor $1 - q^{1-2n}$ into $(1 - q^{1-2n})(1 - q^{1+2n})$ yields `(3.3)` (`main.tex:371`). This is handled directly in `Papers.arxiv_2304_00960.param_thm1_three`.
- **Denominator coprimality for proper divisors in Theorem 1.3 (`main.tex:324`)**:
  When reducing `(2.14)` modulo $\Phi_m(q)^2$ for proper divisors $1 < m \mid n$ in the proof of Theorem 1.3, `main.tex:324` factors $\Phi_m(q)^2$ out of the prefactor $(q^d; q^d)_{n-1}^d / (1-q)^{dn-d}$ without explicitly verifying that the individual summand denominators $(q^d; q^d)_k^d$ do not re-introduce $\Phi_m(q)$-poles when $k \ge m$. Because $\gcd(d, n) = 1$ implies $\gcd(d, m) = 1$, each block of $m$ consecutive factors in $(q^{d+1}; q^d)_k$, $(q; q^d)_k$, and $(q^{1-d}; q^d)_k$ supplies at least as many $\Phi_m(q)$-divisible factors as $(q^d; q^d)_k$, which is verified explicitly in `Papers.arxiv_2304_00960.theorem_wang_li_tang`.
