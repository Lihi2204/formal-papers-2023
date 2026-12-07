# Social Surplus Maximization in Sponsored Search Auctions Requires Communication

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Suat Evren's paper *Social Surplus Maximization in Sponsored Search Auctions Requires Communication* (`arXiv:2305.07729v1`).

## Formalization Notes

The following discrepancies occur in the compiled text of `main.tex` (`arXiv:2305.07729v1`, *Social Surplus Maximization in Sponsored Search Auctions Requires Communication* by Suat Evren). Each item below obeys all standing assumptions of the paper ($m, n \in \mathbb{N}$ with $m, n > 0$), is witnessed by a compiling Lean counterexample on canonical types in `Papers.arxiv_2305_07729`, and is paired with its exact amended statement.

### 1. Missing Ceiling in the Complexity of the Permutation Problem

- **Source location**: `arXiv:2305.07729v1`, `main.tex`, Theorem `\ref{communication complexity of PP}` (lines 287–289) and proof (line 296).
- **Note**: The paper states $C(\mathrm{PP}) = \log_2 \binom{2^m + n - 1}{n}$ without a ceiling (and line 296 maps $G \to [\log_2 \binom{2^m + n - 1}{n}]$ and states that the number of stars-and-bars solutions is $\log_2 \binom{2^m + n - 1}{n}$). Since deterministic communication complexity $C(\mathrm{PP})$ is an integer number of bits exchanged in the worst case, equality fails whenever $\binom{2^m + n - 1}{n}$ is not a power of $2$.
- **Lean counterexample**: `Papers.arxiv_2305_07729.erratum_pp_missing_ceiling` in [`Complexity.lean`](Papers/arxiv_2305_07729/Complexity.lean) proves at $(m, n) = (1, 2)$ ($m, n > 0$) that $\binom{2^1 + 2 - 1}{2} = \binom{3}{2} = 3$ and
  $$D(\mathrm{ppFun}\,1\,2) = D(\mathrm{ppBitFun}\,1\,2) = 2 > \log_2 3,$$
  so $D(\mathrm{ppFun}\,1\,2) \neq \log_2 \binom{3}{2}$.
- **Formalized statement**: `privateOutputComplexity_ppFun_eq` and `privateOutputComplexity_ppBitFun_eq` prove
  $$D(\mathrm{PP}) = \left\lceil \log_2 \binom{2^m + n - 1}{n} \right\rceil$$
  for all $m, n \in \mathbb{N}$, while `privateOutputComplexity_ppFun_eq_logb_of_eq_two_pow` recovers exact equality with $\log_2 \binom{2^m + n - 1}{n}$ whenever $\binom{2^m + n - 1}{n} = 2^k$.

### 2. Missing Ceiling in the OSSI Upper Bound

- **Source location**: `arXiv:2305.07729v1`, `main.tex`, Theorem `\ref{formal main theorem}` (lines 255–261, left inequality $\log_2 \binom{2^m + n - 1}{n} \ge C(\mathrm{OSSI})$) and proof (line 351).
- **Note**: The upper bound $\log_2 \binom{2^m + n - 1}{n} \ge C(\mathrm{OSSI})$ likewise omits the ceiling $\lceil \cdot \rceil$.
- **Lean counterexample**: `Papers.arxiv_2305_07729.erratum_ossi_upper_bound_missing_ceiling` in [`Complexity.lean`](Papers/arxiv_2305_07729/Complexity.lean) exhibits the $3$-element fooling set
  $$\{(((1,0), 0), (0,0)),\; (((1,0), 1), (1,0)),\; (((1,1), 2), (1,1))\}$$
  on `OSSIWebsiteInput 1 2 × OSSIBidderInput 1 2` ($m = 1, n = 2 > 0$), proving
  $$D(\mathrm{ossiFun}\,1\,2) = D(\mathrm{ossiUnsortedFun}\,1\,2) = 2 > \log_2 3 = \log_2 \binom{2^1 + 2 - 1}{2}.$$
- **Formalized statement**: `privateOutputComplexity_ossiFun_le_clog` and `privateOutputComplexity_ossiUnsortedFun_le_clog` establish the sharp ceiling upper bound
  $$D(\mathrm{OSSI}) \le \left\lceil \log_2 \binom{2^m + n - 1}{n} \right\rceil.$$

### 3. Bit-Length Expression $2m \log_2 n$ in Input Encoding and Reduction Message

- **Source location**: `arXiv:2305.07729v1`, `main.tex`, problem definition (line 245) and PP-to-OSSI reduction description and proof (lines 301 and 349).
- **Note**: Line 245 asserts that the website input $(\{a_i\}_{i \in [n]}, c)$ with $0 \le c < n \cdot 2^{2m}$ can be represented in $mn + 2m \log_2 n$ bits, and lines 301 and 349 state that Bob sends $\sum_{i=1}^n b_i^2$ using $2m \log_2 n$ bits (with line 349 stating that the reduction protocol's complexity equals $C(\mathrm{OSSI}) + 2m \log_2 n$). Since $\log_2(n \cdot 2^{2m}) = 2m + \log_2 n$ rather than $2m \log_2 n$, binary encoding of $c < n \cdot 2^{2m}$ or $\sum_{i=1}^n b_i^2 \le n(2^m - 1)^2$ requires $2m + \lceil \log_2 n \rceil$ (more tightly $\lceil \log_2(n(2^m - 1)^2 + 1) \rceil$) bits rather than $2m \log_2 n$ bits, which vanishes when $n = 1$.
- **Lean counterexample**: `Papers.arxiv_2305_07729.erratum_bit_length_at_one` in [`Complexity.lean`](Papers/arxiv_2305_07729/Complexity.lean) verifies at $(m, n) = (1, 1)$ ($m, n > 0$) that $2m \log_2 n = 0$, yet:
  1. `sumSq` on `Fin 1 → Fin 2` achieves both $0$ and $1$, so no map into $0$-bit strings (`Fin 0 → Bool`) is injective on the range of $\sum b_i^2$;
  2. $|\mathrm{OSSIWebsiteInput}\,1\,1| = 8 > 2^{1 \cdot 1 + 0} = 2$, so website inputs cannot be represented in $mn + 2m \log_2 n = 1$ bit.
- **Amended formulation and validity of the main lower bound**: Using `Fin (n * (2 ^ m - 1) ^ 2 + 1)` as Bob's message space yields the sound reduction lower bounds `clog_choose_le_ossiFun_add_clog` and `clog_choose_le_ossiFun_add_two_mul_add_clog`:
  $$\left\lceil \log_2 \binom{2^m + n - 1}{n} \right\rceil \le D(\mathrm{OSSI}) + \left\lceil \log_2\!\bigl(n(2^m - 1)^2 + 1\bigr) \right\rceil \le D(\mathrm{OSSI}) + 2m + \lceil \log_2 n \rceil.$$
  Moreover, the stated lower bound $\log_2 \binom{2^m + n - 1}{n} - 2m \log_2 n \le D(\mathrm{OSSI})$ in Theorem `\ref{formal main theorem}` remains unconditionally true for all integers $m, n > 0$ (`formal_main_lower_bound`, established via an explicit size-$2^m$ fooling set for $n = 1$, elementary nonnegativity estimates for $n = 2$ and $m = 1$, and $2^{2m + \lceil \log_2 n \rceil} \le n^{2m}$ for $m \ge 2, n \ge 3$).

## Source & Attribution

- **Title**: *Social Surplus Maximization in Sponsored Search Auctions Requires Communication*
- **Author(s)**: Suat Evren
- **Copyright**: Copyright © 2023 Suat Evren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.07729 (`arXiv:2305.07729v1`); arXiv cs.GT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, lemma, and theorem in `main.tex` (`arXiv:2305.07729v1`) is formalized under `namespace Papers.arxiv_2305_07729`. Three minor rounding and bit-length discrepancies in the preprint are documented with explicit counterexamples and amended formulations in `## Formalization Notes`; notably, the paper's headline lower bound
$$\log_2 \binom{2^m + n - 1}{n} - 2m \log_2 n \le D(\mathrm{OSSI})$$
holds unconditionally for all positive integers $m, n > 0$.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2305_07729.Model`](Papers/arxiv_2305_07729/Model.lean) | Deterministic one-party-output fooling-set bounds, sponsored search surplus, rearrangement optimality, top-$n$ advertiser reduction, $2^{-m}$ tick-size correspondence, sorted/unsorted OSSI definitions, local sorting invariance, and the Permutation Problem (`ppFun`, `ppBitFun`). |
| [`Papers.arxiv_2305_07729.Complexity`](Papers/arxiv_2305_07729/Complexity.lean) | Monotone diagonal fooling sets, exact complexity of PP, sum-of-squares reduction from PP to OSSI (completeness and soundness), main upper and lower bounds for OSSI, explicit and $\Theta(mn)$ asymptotics, non-vacuity checks, and formalization notes counterexamples. |
| [`Papers.arxiv_2305_07729`](Papers/arxiv_2305_07729/) | Umbrella module re-exporting `Model` and `Complexity`. |

## Source-to-Lean Correspondence

| Compiled source (`main.tex`, `arXiv:2305.07729v1`) | Lean declarations (`namespace Papers.arxiv_2305_07729`) |
|:--- |:--- |
| Section 2.1, Lemma `\ref{fooling set theorem}` | `foolingSet_logb_le_complexity`, `foolingSet_logb_le_complexity_bitstring`, `foolingSet_clog_le_complexity` |
| Section 2.2, Lemma `\ref{rearrangement ineq}` & top-$n$ advertiser reduction | `socialSurplus`, `optimalSocialSurplus`, `socialSurplus_perm_le_refl`, `optimalSocialSurplus_eq_refl`, `optimalSocialSurplus_eq_sum_descendingSort`, `topValuations`, `sum_comp_embedding_le_optimalSocialSurplus_topValuations`, `exists_embedding_sum_eq_optimalSocialSurplus_topValuations` |
| Section 2.2, discrete tick-size OSSI model & sorting invariance | `tickRate`, `OSSIWebsiteInput`, `OSSIBidderInput`, `sum_mul_lt_n_mul_two_pow`, `ossiFun`, `ossiFun_eq_true_iff_tickRate`, `ossiFun_eq_decide_sum_mul`, `ossiUnsortedFun`, `privateOutputComplexity_ossiUnsortedFun_eq_ossiFun` |
| Section 3.1, Permutation Problem & bit-string model | `ppFun`, `ppFun_eq_decide_descendingSort_eq`, `bitStringEquivTuple`, `ppBitFun`, `privateOutputComplexity_ppBitFun_eq_ppFun` |
| Section 3.1, Lemma `\ref{a fooling set for PP}` | `ppFoolingSet`, `card_ppFoolingSet`, `isFoolingSet_ppFoolingSet`, `ppBitFoolingSet`, `card_ppBitFoolingSet`, `isFoolingSet_ppBitFoolingSet` |
| Section 3.1, Theorem `\ref{communication complexity of PP}` (repaired) | `privateOutputComplexity_ppFun_eq`, `privateOutputComplexity_ppBitFun_eq`, `logb_choose_le_privateOutputComplexity_ppFun`, `privateOutputComplexity_ppFun_eq_logb_of_eq_two_pow` |
| Section 3.2, Lemmas `\ref{reduction-1}` & `\ref{reduction-2}` | `sumSq`, `ppReductionMsg`, `ppReductionWebsiteInput`, `ppReductionBidderInput`, `reduction_completeness`, `reduction_soundness`, `ossiFun_ppReduction_eq_ppFun`, `clog_choose_le_ossiFun_add_clog`, `clog_choose_le_ossiFun_add_two_mul_add_clog` |
| Section 3, Theorem `\ref{formal main theorem}` (upper repaired, lower exact) | `privateOutputComplexity_ossiFun_le_clog`, `privateOutputComplexity_ossiUnsortedFun_le_clog`, `privateOutputComplexity_ossiFun_le_mul`, `privateOutputComplexity_ossiUnsortedFun_le_mul`, `formal_main_lower_bound`, `formal_main_lower_bound_unsorted` |
| Section 1 & Section 3, Theorem `\ref{informal main theorem}` & $\Omega(mn)$ regime | `two_pow_mul_le_pow_mul_choose`, `ossi_complexity_explicit_bounds`, `ossiUnsorted_complexity_explicit_bounds`, `ossi_complexity_theta_mn`, `ossiUnsorted_complexity_theta_mn` |
| Non-vacuity & formalization notes witnesses | `exists_ossiFun_true_and_false`, `exists_ppFun_true_and_false`, `nonVacuity_ossi_pp_two_three`, `nonVacuity_theta_mn_sixteen`, `erratum_pp_missing_ceiling`, `erratum_ossi_upper_bound_missing_ceiling`, `erratum_bit_length_at_one` |
