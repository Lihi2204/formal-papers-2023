# Formalization of *On 2-Near Perfect Numbers* (`arXiv:2310.01305v1`)

## Formalization Notes

Source: Vedant Aryan, Dev Madhavani, Savan Parikh, Ingrid Slattery, and Joshua Zelinsky, *On 2-Near Perfect Numbers*, `arXiv:2310.01305v1` (`main.tex`).

### 1. Coupled vs. Independent Subset Witnesses in the Definition of Strongly $2$-Near Perfect Numbers

- **Source location**: Section 4 (*Strongly 2 near perfect numbers*), `main.tex`, line 705 (`arXiv:2310.01305v1`).
- **Source statement**:
  > We say that a number $n$ is strongly 2-near perfect if $n$ is strongly pseudoperfect and also 2-near perfect. Note that this is equivalent to $n$ having a divisor $d$ such that
  > $$\sigma(n) - d - \frac{n}{d} = 2n.$$
- **Note**:
  As indicated in the Abstract (line 51: *"under the additional restriction where $d_1 d_2 = n$"*), the table of the seven strongly $2$-near perfect numbers below $10^6$ (lines 707–721, beginning at $156$), and the proof of Lemma 14 (lines 728–730), the intended notion requires a **single** subset $S \subseteq D(n)$ of the positive divisors of $n$ to witness both conditions simultaneously (`|D(n) \ S| = 2`, $d \in S \iff n/d \in S$ for all $d \mid n$, and $\sum_{d \in S} d = 2n$), equivalently $\sigma(n) = 2n + d_1 + d_2$ with distinct divisors $d_1, d_2 \mid n$ satisfying $d_1 d_2 = n$.

  When a positive integer $n$ is merely required to be strongly pseudoperfect (via some self-complementary divisor subset $S_1 \subseteq D(n)$ summing to $2n$) *and* $2$-near perfect (via some possibly distinct subset $S_2 = D(n) \setminus \{d_1, d_2\}$ summing to $2n$), the implication toward $\exists d \mid n,\; \sigma(n) - d - n/d = 2n$ does not hold in general:
  - **$n = 36$** ($\sigma(36) = 91 = 2 \cdot 36 + 19$, one of the three solutions from Theorem 2): $36$ is strongly pseudoperfect via the self-complementary subset $S_1 = \{1, 2, 3, 12, 18, 36\} = D(36) \setminus \{4, 6, 9\}$ (sum $72 = 2 \cdot 36$) and $2$-near perfect via omitted divisors $\{1, 18\}$ ($1 + 18 = 19$), yet no divisor $d \mid 36$ satisfies $d + 36/d = 19$.
  - **$n = 84$** ($\sigma(84) = 224 = 2 \cdot 84 + 56$, a non-square example): $84$ is strongly pseudoperfect via the self-complementary subset $S_1 = \{1, 2, 6, 7, 12, 14, 42, 84\} = D(84) \setminus \{3, 4, 21, 28\}$ (sum $168 = 2 \cdot 84$) and $2$-near perfect via omitted divisors $\{14, 42\}$ ($14 + 42 = 56$), yet no divisor $d \mid 84$ satisfies $d + 84/d = 56$.
- **Lean counterexamples and repaired characterization** (`Papers/arxiv_2310_01305/StronglyTwoNearPerfect.lean`):
  - Counterexamples on `ℕ`:
    `Nat.isStronglyPseudoperfect_thirty_six`, `Nat.isTwoNearPerfect_thirty_six`,
    `Nat.not_isStronglyTwoNearPerfect_thirty_six`, `Nat.isStronglyPseudoperfect_eighty_four`,
    `Nat.isTwoNearPerfect_eighty_four`, `Nat.not_isStronglyTwoNearPerfect_eighty_four`, and
    `Nat.exists_isStronglyPseudoperfect_and_isTwoNearPerfect_not_exists_divisor_sub_eq`.
  - Sharp equivalences and forward implication:
    `Nat.IsStronglyTwoNearPerfectWith` (`IsTwoNearPerfectWith d₁ d₂ n ∧ d₁ * d₂ = n`) and
    `Nat.IsStronglyTwoNearPerfect` are proved equivalent both to the complementary-divisor equation
    `0 < n ∧ ∃ d ∈ n.divisors, σ 1 n - d - n / d = 2 * n`
    (`Nat.isStronglyTwoNearPerfect_iff_exists_divisor_sub_eq`, with `d ≠ n / d` automatic via
    `Nat.odd_sigma_one_sq`) and to the simultaneous single-subset condition
    `∃ S : Finset ℕ, IsStronglyPseudoperfectWith S n ∧ IsKNearPerfectWith 2 (n.divisors \ S) n`
    (`Nat.isStronglyTwoNearPerfect_iff_exists_simultaneous_subset`), while implying the uncoupled
    conjunction (`Nat.IsStronglyTwoNearPerfect.isStronglyPseudoperfect_and_isTwoNearPerfect`).

## Source & Attribution

- **Title**: *On 2-Near Perfect Numbers*
- **Authors**: Vedant Aryan, Dev Madhavani, Savan Parikh, Ingrid Slattery, and Joshua Zelinsky
- **Source**: https://arxiv.org/abs/2310.01305 (`arXiv:2310.01305v1`, October 2023)
- **Copyright**: Copyright © 2023 Vedant Aryan, Dev Madhavani, Savan Parikh, Ingrid Slattery, and Joshua Zelinsky (retained under the source license).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source work is licensed on an "as-is" basis without warranties or conditions of any kind, as set forth in Section 5 of `CC BY 4.0`.
- **Modifications / Adaptation Notice**: The Lean 4 files under `Papers/arxiv_2310_01305.lean` and `Papers/arxiv_2310_01305/` together with this `README.md` constitute an AI-generated formalization in Lean 4 adapted from the preprint above. No endorsement by, or affiliation with, the original authors is implied.

## Mathematical Scope

This directory contains a Lean 4 formalization of `arXiv:2310.01305v1` (`main.tex`) proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or imported megatheorems:

- **Sections 1–4**: Every definition, lemma, proposition, and theorem in the compiled TeX source is formalized and proved unconditionally on `ℕ`, `ℤ`, `ℚ`, `Finset ℕ`, and Mathlib's `ArithmeticFunction.sigma` (`σ 1`), building on `Nat.Perfect`, `Nat.Abundant`, `Nat.Deficient`, `Nat.Pseudoperfect`, `Nat.Weird`, and `PaperLib.NumberTheory.ArithmeticFunction.NearPerfect` (`Nat.IsKNearPerfectWith`, `Nat.IsKNearPerfect`, `Nat.IsTwoNearPerfectWith`, `Nat.IsTwoNearPerfect`, `Nat.WeirdNumbersEvenConjecture`). All seven strongly $2$-near-perfect witnesses listed in Section 4 ($156, 352, 6832, 60976, 91648, 152812, 260865$) and the initial prime entries $a = 3$ ($p = 11$) and $a = 7$ ($p = 179$) of the $(2^{a+3} - 2^a - 1)/5$ table are verified; the computer search asserting exhaustiveness of those seven numbers below $10^6$ and primality certificates for the larger illustrative table rows $a \in \{19, 27, 31, 39, 151, 199, 451\}$ are outside the formalized scope.
- **Section 5 (Open Problems)**: Conjectures 18 and 19 on the finiteness of $2$-near perfect numbers of the form $2^k p^m$ ($p$ prime, $m \ge 2$) are stated as `Prop` predicates (`Nat.TwoPowPrimePowTwoNearPerfectFiniteConjecture`, `Nat.TwoPowPrimePowTwoNearPerfectFiniteAt`, `Nat.FixedExpTwoPowPrimePowTwoNearPerfectFiniteConjecture`), accompanied by unconditional proofs that the global conjecture implies the fixed-exponent conjecture and that the cases $m = 0$ and $m = 2$ hold unconditionally.

## Module Layout & Source Correspondence

| Module | Source section(s) & labels (`main.tex`) | Principal Lean declarations (`namespace Nat`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2310_01305/PowerOfTwoPrime.lean` | Section 1 (pp. 1–3, Lemma 3 `\label{basic sigma properties}`) & Section 2 (pp. 3–4, Theorem 1 `\label{classification of 2 near perfect of form power of two times a prime}`, Eq. `\label{p equals in 2 to k p equation}`) | `IsMultiplyPerfectWith`, `IsMultiplyPerfect`, `IsQuasiperfect`, `isQuasiperfect_iff_isKNearPerfectWith_one`, `pollack_shevelev_family_one`, `pollack_shevelev_family_two`, `pollack_shevelev_family_three`, `sigma_one_prime_pow_eq_div_nat`, `IsTwoNearPerfectWith.two_pow_mul_prime_add_eq`, `IsTwoNearPerfectWith.two_pow_mul_prime_int_eq`, `isTwoNearPerfectWith_two_pow_mul_prime_classification`, `IsTwoNearPerfectWith.two_pow_mul_prime_cases`, `isTwoNearPerfectWith_two_pow_mul_prime_iff`, `isTwoNearPerfect_two_pow_mul_prime_iff` |
| `Papers/arxiv_2310_01305/PowerOfTwoPrimeSqLemmas.lean` | Section 3, first half (pp. 5–8: Lemma 4 `\label{Case I Lemma 1}`, Lemma 5 `\label{first Lemma for Case III, a=0, j=1}`, Lemma 6 `\label{Lemma for j=1, a=0, b <k-1 no solutions}`, Lemma 7 `\label{d1 and d2 opposite parities in 2-near of form power 2 times square of prime }`, Proposition 8 `\label{n =18 situation}`, Proposition 9) | `two_pow_prime_sq_case1_discriminant_int_eq_one`, `two_pow_prime_sq_case1_discriminant_eq_one`, `dvd_two_pow_sub_one_and_succ_dvd_two_pow_sub_two_int`, `dvd_two_pow_sub_one_and_succ_dvd_two_pow_sub_two_of_odd`, `two_pow_prime_sq_case3_j1_int_ne`, `two_pow_prime_sq_case3_j1_ne`, `not_isTwoNearPerfectWith_of_typeI_two_pow_mul_prime`, `IsTwoNearPerfectWith.two_pow_mul_odd_prime_sq_fundamental_int_eq`, `IsTwoNearPerfectWith.two_pow_mul_odd_prime_sq_opposite_parity`, `IsTwoPowPrimeSqTypeI`, `IsTwoPowPrimeSqTypeII`, `IsTwoPowPrimeSqTypeIII`, `not_isTwoNearPerfectWith_of_typeII_of_typeII`, `not_isTwoNearPerfectWith_of_typeIII_of_typeIII`, `eq_eighteen_of_isTwoNearPerfectWith_odd_prime_of_typeI_of_typeI`, `not_isTwoNearPerfectWith_of_typeI_of_typeII` |
| `Papers/arxiv_2310_01305/PowerOfTwoPrimeSq.lean` | Section 3, second half (pp. 8–16: Lemma 10 `\label{p divides Case III lemma}`, Lemma 11 `\label{p+1 divides Case III lemma}`, Proposition 12, Proposition 13, Theorem 2 `\label{Second main result power of 2 times square of a prime}`) & Section 5 (p. 19: Conjectures 18 & 19) | `dvd_two_pow_sub_one_case3_j2`, `succ_dvd_two_pow_add_two_case3_j2`, `dvd_two_pow_sub_one_and_succ_dvd_two_pow_add_two_case3_j2_pos`, `eq_thirty_six_of_isTwoNearPerfectWith_one_two_pow_mul_prime_sq`, `eq_thirty_six_of_isTwoNearPerfectWith_of_typeI_of_typeIII`, `eq_two_hundred_of_isTwoNearPerfectWith_odd_prime_of_typeII_of_typeIII`, `isTwoNearPerfectWith_two_pow_mul_prime_sq_mem`, `isTwoNearPerfectWith_two_pow_mul_prime_sq_iff`, `isTwoNearPerfect_two_pow_mul_prime_sq_iff`, `TwoPowPrimePowTwoNearPerfectFiniteConjecture`, `TwoPowPrimePowTwoNearPerfectFiniteAt`, `FixedExpTwoPowPrimePowTwoNearPerfectFiniteConjecture`, `TwoPowPrimePowTwoNearPerfectFiniteConjecture.fixedExp`, `twoPowPrimePowTwoNearPerfectFiniteAt_zero`, `twoPowPrimePowTwoNearPerfectFiniteAt_two` |
| `Papers/arxiv_2310_01305/StronglyTwoNearPerfect.lean` | Section 4 (pp. 17–19: definitions & $< 10^6$ witnesses, Lemma 14 `\label{Strong near perfect only arise from family 3}`, Lemma 15 `\label{k < 2a lemma}`, Proposition 16 `\label{description of strongly 2 near perfect of form power of 2 times a prime}`, Lemma 17 `\label{lemma about 2 b+1|3(2 a)+1}`, $p = 29$ remark & $a = 3, 7$ family witnesses) | `IsStronglyPseudoperfectWith`, `IsStronglyPseudoperfect`, `IsStronglyTwoNearPerfectWith`, `IsStronglyTwoNearPerfect`, `isStronglyTwoNearPerfect_iff_exists_divisor_sub_eq`, `isStronglyTwoNearPerfect_iff_exists_simultaneous_subset`, `isStronglyTwoNearPerfectWith_156`..`isStronglyTwoNearPerfectWith_260865`, `isStronglyTwoNearPerfect_two_pow_mul_odd_prime_family_three`, `lt_two_mul_of_isStronglyTwoNearPerfect_two_pow_mul_prime`, `two_pow_add_one_dvd_three_mul_two_pow_add_one_iff`, `eq_two_of_two_pow_add_one_dvd_three_mul_two_pow_add_one`, `twenty_nine_dvd_two_pow_fourteen_add_one_and_three_mul_two_pow_nine_add_one`, `isStronglyTwoNearPerfectWith_two_pow_mul_prime_description`, `isStronglyTwoNearPerfectWith_two_pow_mul_prime_iff`, `isStronglyTwoNearPerfect_two_pow_mul_prime_iff` |
