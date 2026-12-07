# On Odd Perfect Numbers of Special Forms (`arXiv:2304.04109v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of L. H. Gallardo and O. Rahavandrainy, *On odd perfect numbers of special forms*, *Aportaciones Matemáticas Investigación* **20** (2011), 109–115 (`arXiv:2304.04109v1`).

## Scope

- Formalizes every compiled definition, claim, example, proposition, lemma, and theorem of `arXiv:2304.04109v1` inside `namespace Papers.arxiv_2304_04109` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
  - Section 1: definitions, the Section 1 claim on Equation (2), examples $31$ and $13$, Proposition 1.3, and Conjecture 1.4.
  - Section 2: Lemmas 2.1–2.7, including a complete proof of Yamada's uniform-exponent prime-factor bound $\omega(n) \le 4\beta^2 + 2\beta + 3$ (`PaperLib.NumberTheory.ArithmeticFunction.OddPerfect.UniformExponentBound`).
  - Section 3: Equations (3)–(7) and Theorem 1.1.
  - Section 4: Theorem 1.2(a)–(c) and Proposition 4.1.
- Every proved result relies strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Theorem 1.2(c) (`Papers.arxiv_2304_04109.theorem_1_2_c`) is explicitly parameterized by the paper's open Conjecture 1.4 (`AllPrimesGtSevenGood`, identified with `Nat.CyclotomicThreeGoodConjecture` from `PaperLib.NumberTheory.ArithmeticFunction.OddPerfect.CyclotomicThree`), matching the conditional statement in the source preprint.

## Module Overview

- [`Papers/arxiv_2304_04109/CyclotomicGoodPrimes.lean`](Papers/arxiv_2304_04109/CyclotomicGoodPrimes.lean) — Section 1 definitions (`InSigmaSet`, `primeStep`, `iterPrimeSet`, `IsGoodPrime`, `AllPrimesGtSevenGood`), the Section 1 claim on Equation (2) (`claim_1_3_not_cyclotomicThree_eq_three_pow` and `primeStep_nonempty_of_prime`), explicit examples for $31$ and $13$ (`isGoodPrime_thirty_one`, `isGoodPrime_thirteen`, `thirteen_chain_mem_or_seven_dvd`, `thirteen_chain_imp_seven_dvd`), and Proposition 1.3 (`proposition_1_3`: all primes $7 < p < 160$ are good).
- [`Papers/arxiv_2304_04109/SquarefreeOddPerfect.lean`](Papers/arxiv_2304_04109/SquarefreeOddPerfect.lean) — Section 2 Lemmas 2.1–2.2: Sylvester's $\omega(n) \ge 3$ (`lemma_2_1`) and Steuerwald–Kanold's exclusion of $n = p^\alpha c^2$ with $c$ square-free (`lemma_2_2`).
- [`Papers/arxiv_2304_04109/OddPerfectTools.lean`](Papers/arxiv_2304_04109/OddPerfectTools.lean) — Section 2 Lemmas 2.3–2.6: McDaniel's exclusion of $n = p^\alpha \prod_{q \in s} q^{2e_q}$ with $e_q \equiv 1 \pmod 3$ (`lemma_2_3`), Starni's divisibility $3^{2\beta} \mid \sigma_1(p^\alpha)$ (`lemma_2_4`), Sylvester's $105 \nmid n$ (`lemma_2_5`), and Dandapat–Hunsucker–Pomerance's exact-divisor criteria $q^b \parallel \sigma_1(p^c)$ (`lemma_2_6_a`, `lemma_2_6_b`, `lemma_2_6_b_eq`, `lemma_2_6_b_of_one_le`, plus `lemma_2_6_b_literal_counterexample`).
- [`Papers/arxiv_2304_04109/UniformFivePerfect.lean`](Papers/arxiv_2304_04109/UniformFivePerfect.lean) — Section 2 Lemma 2.7 (`lemma_2_7` and `lemma_2_7_of_eq_prime_pow_mul_squarefree_pow`), Section 3 decomposition and Equations (3)–(7) (`modFivePrimeDivisors`, `section_3_three_mul_decomp`, `section_3_eq_3_2`, `section_3_eq_3_3`, `section_3_eq_3_4`, `section_3_eq_3_5`), and Theorem 1.1 (`theorem_1_1`: no odd perfect number of the form $5^\alpha M^{2\beta}$ with $M$ square-free and $5 \nmid M$).
- [`Papers/arxiv_2304_04109/SpecialForms.lean`](Papers/arxiv_2304_04109/SpecialForms.lean) — Section 4 Theorem 1.2(a)–(c) (`theorem_1_2_a`, `theorem_1_2_b`, `theorem_1_2_c`) and Proposition 4.1 (`proposition_4_1`).
- [Conditional Hypotheses](#conditional-hypotheses) — explicit `: Prop` hypothesis for Conjecture 1.4.
- [Formalization Notes](#formalization-notes) — notes on minor typographical slips in `arXiv:2304.04109v1`.

## Conditional Hypotheses

- **Conjecture 1.4 (`main.tex:286–289`)**: `Papers.arxiv_2304_04109.AllPrimesGtSevenGood` (identified with `PaperLib.Nat.CyclotomicThreeGoodConjecture`), asserting that every prime $p > 7$ is good, is passed as an explicit `(hconj : AllPrimesGtSevenGood)` hypothesis to `Papers.arxiv_2304_04109.theorem_1_2_c` rather than assumed as an axiom.

## Formalization Notes

The following minor typographical and citation slips appear in the compiled LaTeX source of L. H. Gallardo and O. Rahavandrainy, *On odd perfect numbers of special forms* (`arXiv:2304.04109v1`, `main.tex`):

1. **Section 2, Lemma 2.5 (`main.tex:311–314`)**:
   - **Source text**: *"There is no odd perfect number $n$ divisible by $105 = 2 \cdot 5 \cdot 7$."*
   - **Clarification**: $2 \cdot 5 \cdot 7 = 70$, whereas $105 = 3 \cdot 5 \cdot 7$. The theorem statement $105 \nmid n$ is standard (Sylvester 1888) and is formalized in `Papers.arxiv_2304_04109.lemma_2_5` as `¬ 105 ∣ n`.

2. **Section 2, Lemma 2.6(b) (`main.tex:319–328`, `main.tex:326`)**:
   - **Source text**: *"if $p \not \equiv 1 \pmod{q}$, then $q^b \vert\vert \sigma(p^c)$ if and only if $b \geq a_q(p), \operatorname{ord}_q(p) \mid c+1$, and $q^{b-a_q(p)} \mid c+1$."*
   - **Clarification**: The final divisibility condition requires exact divisibility $q^{b - a_q(p)} \parallel c + 1$ for $b > a_q(p)$ (and $q \nmid c + 1$ when $b = a_q(p)$, with $b \ge 1$ under the positive-integer convention matching `main.tex:316`, since $q^0 \parallel m$ reduces to $1 \parallel m$) rather than ordinary divisibility $q^{b - a_q(p)} \mid c + 1$. For example, taking $p = 5$, $q = 3$, $c = 17$, and $b = 2$ gives $5 \not\equiv 1 \pmod 3$, $a_3(5) = 1$, $b = 2 \ge 1$, $\operatorname{ord}_3(5) = 2 \mid 18$, and $3^{2 - 1} = 3 \mid 18$, yet $v_3(\sigma_1(5^{17})) = 1 + v_3(18) = 3$ (see `Nat.padicValNat_three_sigma_one_five_pow_seventeen` in `PaperLib.NumberTheory.ArithmeticFunction.OddPerfect.SigmaValuation` and the formal disproof `Papers.arxiv_2304_04109.lemma_2_6_b_literal_counterexample`), so $3^3 \parallel \sigma_1(5^{17})$ and $3^2 \nparallel \sigma_1(5^{17})$. In `Papers/arxiv_2304_04109/OddPerfectTools.lean`, the sharp amended criterion is formalized via `lemma_2_6_b_of_one_le` (for all $b \ge 1$, via $v_q(c + 1) = b - a_q(p)$), `lemma_2_6_b` ($a_q(p) < b$, using $q^{b - a_q(p)} \parallel c + 1$), and `lemma_2_6_b_eq` ($b = a_q(p)$, using $q \nmid c + 1$), matching Dandapat–Hunsucker–Pomerance (1975) and the paper's own application in Equation (5) (`main.tex:354–357`).

## Source & Attribution

- **Title**: *On odd perfect numbers of special forms*
- **Authors**: Luis H. Gallardo, Olivier Rahavandrainy
- **Publication & Preprint**: *Aportaciones Matemáticas Investigación* 20 (2011), 109–115; `arXiv:2304.04109` (`arXiv:2304.04109v1`), <https://arxiv.org/abs/2304.04109>
- **Copyright**: Copyright © 2023 Luis H. Gallardo, Olivier Rahavandrainy, retained under the Creative Commons license.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided without warranties of any kind, as set out in Section 5 of the Creative Commons Attribution 4.0 International Public License (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modification Notice**: The Lean 4 formalization files (`Papers/arxiv_2304_04109/*.lean`) and accompanying documentation (`README.md`) are an AI-generated Lean 4 formalization adapted from `arXiv:2304.04109v1`.
- **Non-Endorsement**: No endorsement of this formalization by the original authors or any licensor is implied.
