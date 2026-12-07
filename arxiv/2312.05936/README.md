# On an Identity of Delange and Its Application to Cohen–Ramanujan Expansions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vinod Sivadasan and K. Vishnu Namboothiri, *On an identity of Delange and its application to Cohen-Ramanujan expansions* ([arXiv:2312.05936](https://arxiv.org/abs/2312.05936)).

## Formalization Notes

The notes below record three mathematical discrepancies identified while formalizing Vinod Sivadasan and K. Vishnu Namboothiri, *On an identity of Delange and its application to Cohen-Ramanujan expansions* ([arXiv:2312.05936](https://arxiv.org/abs/2312.05936), `main.tex`), together with a minor notation clarification and verified Lean 4 counterexamples and repairs in [MobiusEvaluation.lean](Papers/arxiv_2312_05936/MobiusEvaluation.lean).

### 1. Cohen's Jordan-Totient Identity (Eq. (6), Section 2)

- **Source statement (`main.tex`, line 111)**:
  $$c_r^{(s)}(n) = \frac{J_s(n)\,\mu(m)}{J_s(m)} \quad \text{where } m = \frac{n}{(r, n)}.$$
- **Note**: In Cohen's Jordan-totient identity for $c_r^{(s)}(n)$, the totient in the numerator is $J_s(r)$ rather than $J_s(n)$, and the index $m$ is $r / (r^s, n)_s^{1/s}$ rather than $n / (r, n)$ (where $(r^s, n)_s^{1/s}$ denotes the unique positive $s$-th root of $(r^s, n)_s$, which divides $r$).
- **Counterexample (positive integers, nonzero denominator)**: Take $(r, n, s) = (2, 1, 1)$. Then $m = 1 / \gcd(2, 1) = 1$ with $J_1(1) = 1 \neq 0$, so the stated formula yields $\frac{J_1(1)\,\mu(1)}{J_1(1)} = 1$, whereas $c_2^{(1)}(1) = -1$. Formalized in `Papers.arxiv_2312_05936.counterexample_eq_crs_jordan`.
- **Formalized statement**: For all positive integers $r, n, s$, letting $m_s = r / (r^s, n)_s^{1/s}$,
  $$c_r^{(s)}(n) = \frac{J_s(r)\,\mu(m_s)}{J_s(m_s)}.$$
  Formalized in `Papers.arxiv_2312_05936.int_cohenRamanujanSum_mul_jordanTotient_eq` and `Papers.arxiv_2312_05936.cohenRamanujanSum_eq_jordanTotient_div`.

### 2. Möbius Evaluation of the Generalized-GCD Divisor Sum (Theorem 3.6, Section 3)

- **Source statement (`main.tex`, lines 243–257, the fourth theorem / second unlabelled theorem of Section 3)**:
  For $S(k, n) = \sum_{d \mid k} 2^{\omega\left(\frac{k^s}{(k^s, n)_s}\right)} (k^s, n)_s\,\mu(k/d)$, the theorem states
  $$S(k, n) = \begin{cases} \dfrac{J_s(k)}{J_s\left(\frac{k}{(k, n)}\right)} & \text{if } \dfrac{k}{(k, n)} \text{ is square-free}, \\[6pt] 0 & \text{otherwise.} \end{cases}$$
- **Discrepancies**:
  1. **Printed summand ($k^s$ vs. $d^s$, line 244)**: In the theorem statement, the summand uses $k^s$ rather than $d^s$ (whereas the proof on line 255 uses $d^s$, obtained by Möbius inversion of Theorem 3.4). Because the factor $2^{\omega(k^s / (k^s, n)_s)} (k^s, n)_s$ is independent of $d$, the literal sum vanishes whenever $k > 1$ since $\sum_{d \mid k} \mu(k/d) = 0$. At $(k, n, s) = (2, 2, 2)$, the literal sum equals $0$, whereas both $J_2(2)/J_2(1) = 3$ and $J_2(2)/J_2(2) = 1$ are nonzero (`Papers.arxiv_2312_05936.counterexample_literal_theorem_3_6`).
  2. **Ordinary GCD vs. generalized $s$-th root for $s \ge 2$ (lines 246–257)**: Even for the intended Möbius-inverted sum
     $$S(k, n) = \sum_{d \mid k} 2^{\omega\left(\frac{d^s}{(d^s, n)_s}\right)} (d^s, n)_s\,\mu(k/d) = \lvert c_k^{(s)}(n) \rvert,$$
     replacing $(k^s, n)_s^{1/s}$ by $(k, n)$ fails when $s \ge 2$:
     - At $(k, n, s) = (2, 2, 2)$, $k / (k, n) = 1$ is squarefree with $J_2(1) = 1 \neq 0$, so the stated formula yields $J_2(2) / J_2(1) = 3$, whereas $S(2, 2) = \lvert c_2^{(2)}(2) \rvert = 1$ (`Papers.arxiv_2312_05936.counterexample_intended_theorem_3_6`).
     - At $(k, n, s) = (4, 2, 2)$, $k / (k, n) = 2$ is squarefree with $J_2(2) = 3 \neq 0$, so the stated formula yields $J_2(4) / J_2(2) = 4$, whereas $m_2 = 4 / (16, 2)_2^{1/2} = 4$ is not squarefree and $S(4, 2) = \lvert c_4^{(2)}(2) \rvert = 0$ (`Papers.arxiv_2312_05936.counterexample_intended_theorem_3_6_non_squarefree`).
- **Formalized statement**: For all positive integers $k, n, s$, letting $m_s = k / (k^s, n)_s^{1/s}$,
  $$\sum_{d \mid k} 2^{\omega\left(\frac{d^s}{(d^s, n)_s}\right)} (d^s, n)_s\,\mu(k/d) = \begin{cases} \dfrac{J_s(k)}{J_s(m_s)} & \text{if } m_s \text{ is square-free}, \\[6pt] 0 & \text{otherwise.} \end{cases}$$
  When $s = 1$, $(k^1, n)_1^{1/1} = (k, n)$, recovering the paper's formula. Formalized in `Papers.arxiv_2312_05936.mobiusWeightedSum_eq_nat` and `Papers.arxiv_2312_05936.mobiusWeightedSum_eq_rat`.

### 3. Notation Note on Prime-Power Evaluation (Eq. (4), Section 2)

- In Eq. (4) (`main.tex`, line 101), the middle condition is typeset as $p^{s(j-1)} \parallel n$; in the paper's notation (defined on line 117), this denotes $p^{s(j-1)} \parallel_s n$, i.e., $p^{s(j-1)} \mid n$ and $p^{sj} \nmid n$ (as used in the proof of Theorem 3.1 on line 131 for $j = 1$ and $p^s \nmid n$).

## Source & Attribution

- **Title**: *On an identity of Delange and its application to Cohen-Ramanujan expansions*
- **Author(s)**: Vinod Sivadasan, K Vishnu Namboothiri
- **Copyright**: Copyright © 2023 Vinod Sivadasan, K Vishnu Namboothiri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.05936 (`arXiv:2312.05936v1`); arXiv math.NT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Formalized in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.
- All theorems, corollaries, and remarks of Section 2 and Section 3 are formalized faithfully on genuine arithmetic, complex-analytic, and infinite-sum carriers (`Nat.genGcd`, `ArithmeticFunction.jordanTotient`, `Complex.cohenRamanujanSum`, `Int.cohenRamanujanSum`, `ArithmeticFunction.moebius`, `ArithmeticFunction.cardDistinctFactors`, `Summable`, `HasSum`, `tsum`).
- As documented in `## Formalization Notes`, Eq. (6) and Theorem 3.6 (Möbius-weighted evaluation of $S(k, n)$) contain statement discrepancies in the source preprint for $s \ge 2$ (and in the printed summand $k^s$ vs. $d^s$). Both results are formalized in their exact amended forms alongside compiling positive-integer counterexamples to the unedited statements.

## Module Structure & Source Correspondence

| Source Reference (`main.tex`) | Module | Lean Declaration(s) (`Papers.arxiv_2312_05936.*`) |
|:--- |:--- |:--- |
| Section 2, generalized GCD root | `DelangeBound.lean` | `genGcdRoot`, `genGcdRoot_pow`, `genGcd_pow_mul_coprime` |
| Section 3, Theorem 3.1 | `DelangeBound.lean` | `sum_divisors_norm_cohenRamanujanSum_le`, `sum_divisors_natAbs_cohenRamanujanSum_le` |
| Section 3, Remark 3.2 | `DelangeBound.lean` | `sum_divisors_norm_cohenRamanujanSum_eq_of_pow` |
| Section 3, Theorem 3.4 | `DelangeBound.lean` | `sum_divisors_norm_cohenRamanujanSum`, `sum_divisors_natAbs_cohenRamanujanSum` |
| Section 3, Corollary 3.5 | `DelangeBound.lean` | `pow_mul_two_pow_omega_eq`, `pow_mul_two_pow_omega_eq_nat` |
| Section 2, Eq. (6) (repaired) | `MobiusEvaluation.lean` | `int_cohenRamanujanSum_mul_jordanTotient_eq`, `cohenRamanujanSum_eq_jordanTotient_div` |
| Section 3, Theorem 3.6 (repaired) | `MobiusEvaluation.lean` | `mobiusWeightedSum`, `mobiusWeightedSum_eq_natAbs_cohenRamanujanSum`, `mobiusWeightedSum_eq_nat`, `mobiusWeightedSum_eq_rat` |
| Counterexamples to unedited Section 2/3 formulas | `MobiusEvaluation.lean` | `counterexample_eq_crs_jordan`, `counterexample_intended_theorem_3_6`, `counterexample_intended_theorem_3_6_non_squarefree`, `counterexample_literal_theorem_3_6` |
| Section 1–2, Eq. (2) | `CohenRamanujanExpansions.lean` | `moebiusTransform`, `sum_divisors_moebiusTransform` |
| Section 3, Theorem 3.3 | `CohenRamanujanExpansions.lean` | `cohenRamanujanCoeff`, `summable_cohenRamanujanCoeff`, `summable_norm_cohenRamanujan_expansion`, `hasSum_cohenRamanujan_expansion`, `tsum_cohenRamanujan_expansion` |
| Section 3, Theorem 3.7 | `CohenRamanujanExpansions.lean` | `summable_two_pow_omega_mul_norm_div`, `summable_two_pow_omega_mul_norm_div_of_prod` |
| Intended-domain non-vacuity witness | `CohenRamanujanExpansions.lean` | `exists_nontrivial_cohenRamanujan_expansion` |
