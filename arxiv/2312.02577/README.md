# Fibonacci or Lucas Numbers That Are Products of Two Lucas or Two Fibonacci Numbers (`arXiv:2312.02577v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line numbers and labels refer to the staged compiled LaTeX source
`main.tex` (`arXiv:2312.02577v1`). None of the items below affects
the truth of the ordered positive-integer classifications in Equations (8)–(9) of Theorem 2 or
Corollaries 2–3, all of which hold as stated.

### 1. Integer vs. rational exponents in the setup for Matveev's theorem (Section 2, Theorem 1, lines 103–123)

- **Source statement**: Line 103 introduces the exponents $b_1, b_2, \dots, b_s$ in
  $\Lambda = \eta_1^{b_1} \cdots \eta_s^{b_s} - 1$ as "nonzero rational numbers" with
  $B = \max\{|b_1|, \dots, |b_s|\}$, before stating Matveev's lower bound in Theorem 1.
- **Discrepancy and counterexample**: Matveev (2000) requires integer exponents $b_j \in \mathbb{Z}$
  when $B = \max_j |b_j|$ is the naive absolute-value bound. Allowing rational exponents $b_j \in
  \mathbb{Q} \setminus \{0\}$ with $|b_j| \le B = 1$ permits fractional exponents
  $b = (1, -p / N)$ with $p = \lfloor N \log 2 / \log 3 \rfloor$ ($1 \le p < N$) on
  $\eta = (2, 3)$ over $\mathcal{F} = \mathbb{Q}$ ($D = 1$), for which $\max_j |b_j| = 1$,
  $0 < \log 2 - (p / N) \log 3 < (\log 3) / N$ (since $2^N \ne 3^p$), and the non-vanishing form
  $\Lambda = 2^1 \cdot 3^{-p / N} - 1 \ne 0$ can be made arbitrarily small as $N \to \infty$ for
  fixed $(D, B, A)$. In `Papers.arxiv_2312_02577.exists_rat_exp_matveev_counterexample`, choosing
  $N = \lceil 4 e^{M + 1} \rceil + 4$ (where $M$ is the Matveev bound for $s = 2$, $D = 1$, $B = 1$,
  $A = (2, 2)$) yields an explicit rational pair $b = (1, -p / N) \in (\mathbb{Q} \setminus \{0\})^2$
  on $\eta = (2, 3)$ over $\mathbb{Q}$ with $\max_j |b_j| = 1$ and $\Lambda \ne 0$ violating the
  Theorem 1 lower bound.
- **Formalized statement**: Restricting $b : \mathrm{Fin}\, s \to \mathbb{Z}$ to integer exponents
  (the only case used in Section 3, where $b = (-k, n + m, 1)$ or $(-k, n, 1)$) yields Matveev's
  theorem (`Papers.arxiv_2312_02577.matveev_theorem_real_field` and
  `Papers.arxiv_2312_02577.matveev_theorem_adjoin_sqrt_five`).

### 2. Typographical hypotheses and omitted $0 \le m$ bound in Lemma 1 (Section 2, lines 127–136)

- **Source statement**: Lemma 1 (citing Dujella and Pethö 1998) writes:
  "Let $M$ be a positive integer, $p/q$ be a convergent of the continued fraction of the irrational
  $\tau$ such that $q > 6M$, and let $A$, $B$, $\tau$ be positive rational numbers with $A > 0$ and
  $B > 1$ ... If $\varepsilon > 0$, then there is no integer solution $(m, n, k)$ of inequality
  $0 < m\tau - n + \mu < A B^{-k}$ with $m \le M$ and $k \ge \log(Aq/\varepsilon)/\log B$."
- **Discrepancies and counterexamples**:
  1. Requiring $\tau$ to be simultaneously irrational and rational is inconsistent
     (`Papers.arxiv_2312_02577.irrational_and_mem_range_ratCast_false`); the second $\tau$ is a
     typographical slip for real parameters $A, B, \mu$ ($A > 0$, $B > 1$, $\mu \in \mathbb{R}$).
  2. In Dujella and Pethö (1998, Lemma 5a), $m$ is a nonnegative integer ($0 \le m \le M$, or
     $|m| \le M$). Without $0 \le m$, negative integers $m \le M$ admit arbitrarily sharp
     approximations: for $M = 1$, $\tau = \sqrt{2}$, third convergent $p_3 / q_3 = 17 / 12$
     ($q_3 = 12 > 6 M$), and positive rationals $\mu = 1/24$, $A = 1$, $B = 2$, we have
     $\varepsilon = \|\mu q_3\| - M \|\tau q_3\| > 2/5 > 0$, yet $(m, n, k) = (-17, -24, 6)$
     satisfies $m \le M$, $k \ge \log(A q_3 / \varepsilon) / \log B$, and
     $0 < m\tau - n + \mu < A B^{-k}$
     (`Papers.arxiv_2312_02577.dujella_petho_missing_nonneg_counterexample`).
- **Formalized statement**: Replacing the duplicate $\tau \in \mathbb{Q}$ with real $\mu, A, B$
  ($A > 0$, $B > 1$) and adding $0 \le m$ (or $|m| \le M$) yields Dujella–Pethö's reduction lemma
  (`Papers.arxiv_2312_02577.dujella_petho_lemma_repaired` and
  `Papers.arxiv_2312_02577.dujella_petho_abs_lemma_repaired`).

### 3. Index $n = 0$ boundary cases in Lemma 2 (Section 2, lines 144–159)

- **Source statement**: Lemma 2 asserts four two-sided inequalities (4)–(7) for
  every "non-negative integer" $n \ge 0$:
  $\alpha^{n-2} \le F_n \le \alpha^{n-1}$, $\alpha^{n-1} \le L_n \le 2\alpha^n$,
  $|\beta|^{-(n-2)} \le F_n \le |\beta|^{-(n-1)}$, and
  $|\beta|^{-(n-1)} \le L_n \le |\beta|^{-(n+1)}$.
- **Discrepancy and counterexamples**: While (5) ($\alpha^{n-1} \le L_n \le 2\alpha^n$) holds for
  all $n \in \mathbb{N}$ (`Papers.arxiv_2312_02577.goldenRatio_bounds_lucas_all`), at $n = 0$
  ($F_0 = 0$, $L_0 = 2$) the lower bounds of (4) and (6) fail because $\alpha^{-2} = |\beta|^2 > 0
  = F_0$ (`Papers.arxiv_2312_02577.not_fib_zero_ge_goldenRatio_zpow_neg_two`,
  `Papers.arxiv_2312_02577.not_fib_zero_ge_abs_goldenConj_zpow_two`), and the upper bound of
  (7) fails because $L_0 = 2 > \alpha = |\beta|^{-1}$
  (`Papers.arxiv_2312_02577.not_lucas_zero_le_abs_goldenConj_zpow_neg_one`).
- **Formalized statement**: All four two-sided inequalities hold for every positive integer $n \ge 1$
  (`Papers.arxiv_2312_02577.fib_lucas_binet_bounds`), which covers every index in Section 3.

### 4. Strictness at $x = 0$ in Lemma 3 (Section 2, lines 166–168)

- **Source statement**: Lemma 3 states that for all $x \in (-1/2, 1/2)$,
  $|x| < 2|e^x - 1|$.
- **Discrepancy and counterexample**: At $x = 0 \in (-1/2, 1/2)$, both sides equal $0$, so the
  strict inequality fails
  (`Papers.arxiv_2312_02577.zero_mem_Ioo_half_and_not_abs_lt_two_mul_abs_exp_sub_one`).
- **Amended statements**: On $(-1/2, 1/2)$, the non-strict inequality $|x| \le 2|e^x - 1|$ holds
  everywhere (`Papers.arxiv_2312_02577.abs_le_two_mul_abs_exp_sub_one`), and the strict
  inequality $|x| < 2|e^x - 1|$ holds for all $x \in (-1/2, 1/2)$ with $x \ne 0$
  (`Papers.arxiv_2312_02577.abs_lt_two_mul_abs_exp_sub_one`).

### 5. Unordered nonzero symmetry triples in Theorem 2 (Section 3, lines 180–193)

- **Source statement**: Section 1 (line 76) notes that for positive integers $k, m, n$,
  multiplicative symmetry allows restricting to $k \ge 1$ and $1 \le m \le n$. Theorem 2
  (line 181) writes "Let $k$, $m$, and $n$ be a non-zero integer" and lists only the
  ordered triples with $1 \le m \le n$ in Equations (8) and (9).
- **Discrepancy and counterexamples**: Without the ordering $m \le n$, the swapped positive triples
  $(4, 2, 1), (8, 4, 2)$ satisfy $F_k = L_m L_n$ and $(1, 2, 1), (2, 4, 1), (2, 4, 2)$ satisfy
  $L_k = F_m F_n$ (`Papers.arxiv_2312_02577.fib_four_eq_lucas_two_mul_lucas_one`,
  `Papers.arxiv_2312_02577.lucas_one_eq_fib_two_mul_fib_one`).
- **Amended statements**: `MainResults.lean` establishes both the ordered positive-integer
  classifications (`fib_eq_lucas_mul_lucas_ordered_iff`, `lucas_eq_fib_mul_fib_ordered_iff`), the
  full unordered nonzero natural-number classifications (`fib_eq_lucas_mul_lucas_ne_zero_iff`,
  `lucas_eq_fib_mul_fib_ne_zero_iff`), and the full ordered classifications on $\mathbb{N}$
  including index $0$ (`fib_eq_lucas_mul_lucas_nat_iff`, `lucas_eq_fib_mul_fib_nat_iff`).

### 6. Quantifier direction in Lemma 4 and rationality of $\tau = \log\alpha / \log|\beta|$ (Section 3, lines 268–322)

- **Source statement**: Lemma 4 (line 269) phrases the Matveev bound summary as
  "Both Equations (2) and (3) are satisfied for all the ordered triples of $(k, m, n)$ over the
  ranges $k < 4n$, $1 \le m \le n$, and $n < 2.25 \times 10^{27}$." Subsequently (lines 290–298 and
  314–322), the proof sets $\tau = \log\alpha / \log|\beta|$ and invokes Lemma 1
  with a 47th continued-fraction convergent $p_{47}/q_{47}$.
- **Discrepancies and witnesses**:
  1. Not every triple in that box solves (2) or (3), as witnessed by $(1, 1, 2)$ and $(1, 1, 3)$
     (`Papers.arxiv_2312_02577.not_forall_fib_lucas_eq_on_lemma4_range`); the intended
     statement is the converse inclusion that every ordered positive-integer solution lies in that
     finite box (`Papers.arxiv_2312_02577.bounds_of_fib_eq_lucas_mul_lucas_or_lucas_eq_fib_mul_fib`).
  2. Because $|\beta| = \alpha^{-1}$, $\log|\beta| = -\log\alpha$, so the real ratio
     $\tau = \log\alpha / \log|\beta|$ equals $-1 \in \mathbb{Z}$ and is not irrational
     (`Papers.arxiv_2312_02577.log_goldenRatio_div_log_abs_goldenConj_eq_neg_one`,
     `Papers.arxiv_2312_02577.not_irrational_log_goldenRatio_div_log_abs_goldenConj`; the
     displayed $p_{47}/q_{47} \approx 0.15140857$ numerically matches $\log\alpha /
     \sqrt{(\log\alpha)^2 + \pi^2}$ from the complex principal logarithm of $\beta < 0$). Because
     both sequences share the same characteristic roots, `MainResults.lean` proves Theorem 2
     directly under standard Lean axioms via consecutive Fibonacci–Lucas sandwich inequalities.

### 7. Zero-indexed common term $L_0 = 2 = F_3$ in Corollary 1 (Section 3, lines 338–343)

- **Source statement**: Section 1 (line 56) defines $\{F_n\}_{n \ge 0}$ and $\{L_n\}_{n \ge 0}$
  with $(F_0, F_1) = (0, 1)$ and $(L_0, L_1) = (2, 1)$, and Corollary 1 states
  "All common terms of the Fibonacci and Lucas numbers are 1 and 3."
- **Discrepancy and witness**: Specializing $F_k = L_m L_n$ at $m = 1$ with positive indices
  $k, n \ge 1$ omits $n = 0$, where $L_0 = 2 = F_3$ gives the common value $2$
  (`Papers.arxiv_2312_02577.exists_common_fib_lucas_term_two`).
- **Amended statements**: Among positive-index terms ($k, n \ge 1$), the common values are $\{1,
  3\}$ (`Papers.arxiv_2312_02577.common_pos_index_fib_lucas_iff`); across all nonnegative
  indices ($k, n \ge 0$), `{F_k} ∩ {L_n} = {1, 2, 3}`
  (`Papers.arxiv_2312_02577.range_fib_inter_range_lucas`).

## Source & Attribution

* **Title**: Fibonacci or Lucas numbers that are products of two Lucas numbers or two Fibonacci numbers
* **Authors**: Ahmet Daşdemir and Ahmet Emin
* **Copyright**: Copyright © 2023 Ahmet Daşdemir and Ahmet Emin (retained by the authors under the Creative Commons license below)
* **Source**: [`https://arxiv.org/abs/2312.02577`](https://arxiv.org/abs/2312.02577) (`arXiv:2312.02577v1`, staged LaTeX source in `main.tex`)
* **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) (legal code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of Warranties**: The source work and this adapted formalization are provided "as-is" without warranty of any kind, express or implied, as set forth in Section 5 of the CC BY 4.0 license ([`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2312_02577/` and `README.md`) is an AI-generated Lean 4 formalization adapted from `arXiv:2312.02577v1` in which mathematical definitions, lemmas, theorems, corollaries, and proofs are translated and formalized in Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, theorems, and corollaries of `arXiv:2312.02577v1` (Sections 1–3):

* **Main Diophantine classifications and corollaries under standard Lean axioms (`Papers/arxiv_2312_02577/MainResults.lean`)**: Every result in Section 3 — the classification of all solutions to $F_k = L_m L_n$ (`fib_eq_lucas_mul_lucas_ordered_iff`, `fib_eq_lucas_mul_lucas_ne_zero_iff`, `fib_eq_lucas_mul_lucas_nat_iff`) and $L_k = F_m F_n$ (`lucas_eq_fib_mul_fib_ordered_iff`, `lucas_eq_fib_mul_fib_ne_zero_iff`, `lucas_eq_fib_mul_fib_nat_iff`), the finite search-box bound (`bounds_of_fib_eq_lucas_mul_lucas_or_lucas_eq_fib_mul_fib`), the determination of all common Fibonacci and Lucas numbers (`common_pos_index_fib_lucas_iff`, `range_fib_inter_range_lucas`), Lucas-square Fibonacci numbers $F_k = L_n^2$ (`fib_eq_lucas_sq_iff`), and Fibonacci-square Lucas numbers $L_k = F_n^2$ (`lucas_eq_fib_sq_iff`) — is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via the sharp consecutive Fibonacci–Lucas sandwich inequalities in `Papers/arxiv_2312_02577/LucasNumber.lean`.
* **Auxiliary tools and Matveev's pillar (`Papers/arxiv_2312_02577/BasicTools.lean`)**: Section 1's Binet formulas and characteristic equations, Section 2's conjugate-sum characterization of `NumberField.absLogHeight₁`, Dujella–Pethö inhomogeneous continued-fraction reduction (`Papers/arxiv_2312_02577/BakerDavenport.lean`), golden-ratio and conjugate power bounds (`Papers/arxiv_2312_02577/LucasNumber.lean`), exponential proximity inequality $|x| < 2|e^x - 1|$ on $(-1/2, 1/2) \setminus \{0\}$, and the arithmetic and logarithmic Weil height evaluations in $\mathbb{Q}(\sqrt{5})$ are proved under standard Lean axioms. For Section 2's statement of Matveev's lower bound on linear forms in logarithms (Theorem 1), `BasicTools.lean` (`matveev_theorem_real_field`, `matveev_theorem_real_field_of_ne_zero`, `matveev_theorem_adjoin_sqrt_five`) imports `PaperLib.Real.matveev_linearForm_log` from `PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent`.

## Axioms

* `Papers/arxiv_2312_02577/LucasNumber.lean`, `Papers/arxiv_2312_02577/BakerDavenport.lean`, and `Papers/arxiv_2312_02577/MainResults.lean` (including all Section 3 Diophantine classifications and Corollaries 1–3) depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
* In `Papers/arxiv_2312_02577/BasicTools.lean`, the three Matveev lower-bound wrappers (`matveev_theorem_real_field`, `matveev_theorem_real_field_of_ne_zero`, `matveev_theorem_adjoin_sqrt_five`) additionally depend on the `PaperLib` `@[megatheorem]` declaration `PaperLib.NumberField.matveev_reducedDegree_linearForm_log` (Matveev 2000, Corollary 2.3), exposed via `PaperLib.Real.matveev_linearForm_log` in `PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent`.

## Module Map

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1–2 (Introduction, Basic Tools) | [`Papers/arxiv_2312_02577/BasicTools.lean`](Papers/arxiv_2312_02577/BasicTools.lean) | `binet_fib_eq`, `binet_lucas_eq`, `absLogHeight₁_eq_primitiveMinpoly_sum_aroots`, `matveev_theorem_real_field`, `dujella_petho_lemma_repaired`, `fib_lucas_binet_bounds`, `abs_lt_two_mul_abs_exp_sub_one`, `finrank_adjoin_sqrt_five`, `absLogHeight₁_sqrt_five_mul_lucas` |
| Section 3 (Main Results) | [`Papers/arxiv_2312_02577/MainResults.lean`](Papers/arxiv_2312_02577/MainResults.lean) | `fib_eq_lucas_mul_lucas_ordered_iff`, `lucas_eq_fib_mul_fib_ordered_iff`, `fib_eq_lucas_mul_lucas_ne_zero_iff`, `lucas_eq_fib_mul_fib_ne_zero_iff`, `bounds_of_fib_eq_lucas_mul_lucas_or_lucas_eq_fib_mul_fib`, `common_pos_index_fib_lucas_iff`, `range_fib_inter_range_lucas`, `fib_eq_lucas_sq_iff`, `lucas_eq_fib_sq_iff` |
| Lucas number & sandwich infrastructure | [`Papers/arxiv_2312_02577/LucasNumber.lean`](Papers/arxiv_2312_02577/LucasNumber.lean) | `lucas`, `lucas_mul_lucas_intCast`, `five_mul_fib_mul_fib_intCast`, `fib_add_succ_lt_lucas_mul_lucas`, `lucas_mul_lucas_lt_fib_add_two`, `lucas_add_sub_four_lt_fib_mul_fib`, `fib_mul_fib_lt_lucas_add_sub_three` |
| Dujella–Pethö convergent reduction | [`Papers/arxiv_2312_02577/BakerDavenport.lean`](Papers/arxiv_2312_02577/BakerDavenport.lean) | `dujellaPethoEps`, `dujellaPetho_lt_log_div_of_convergent`, `not_dujellaPetho_of_convergent`, `not_dujellaPetho_pos_of_convergent`, `convergent_sqrt_two_three` |

See `## Formalization Notes` for documented statement discrepancies and formalization notes.
