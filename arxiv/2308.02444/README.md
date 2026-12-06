# On Sequences of Integers with Small Prime Factors (`arXiv:2308.02444v1`)

- **Author**: C. L. Stewart (University of Waterloo)
- **Title**: *On sequences of integers with small prime factors*
- **Publication**: *Acta Arithmetica* **212** (2024), DOI `10.4064/aa230804-2-9`
- **arXiv Version**: `arXiv:2308.02444v1` (`main.tex`)
- **Module Root**: `Papers.arxiv_2308_02444` (`Papers/arxiv_2308_02444/MainTheorems.lean`)

## Formalization Notes

All numbered results and definitions from `arXiv:2308.02444v1` (`main.tex`) are formalized faithfully under `Papers/arxiv_2308_02444/`. Theorem 1's lower bound (`LowerBound.lean`) relies on `PaperLib`'s Matveev linear-forms-in-logarithms megatheorem (`PaperLib.NumberField.matveev_reducedDegree_linearForm_log` via `PaperLib.Real.matveev_linearForm_log`), Lemma 4 (`UpperBound.lean`) is proved unconditionally via `PaperLib.NumberTheory.SmoothNumbers.Ennola`, and Theorem 2 (`AbcGap.lean`) takes `TauCeti.AbcConjecture` as an explicit hypothesis.

## Source & Attribution

- **Title**: *On sequences of integers with small prime factors*
- **Author(s)**: C. L. Stewart
- **Copyright**: Copyright © 2023 C. L. Stewart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.02444 (`arXiv:2308.02444`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview and Scope

Let $y : (0, \infty) \to [3, \infty)$ be a nondecreasing function, let $P(n)$ denote the greatest
prime factor of an integer $n$ (with $P(0) = P(\pm 1) = 1$), and let $(n_i)_{i = 1}^\infty$ be the
strictly increasing sequence of positive integers satisfying $P(n_i) \le y(n_i)$. Writing $\log_k$
for the $k$-th iterate of $x \mapsto \max(1, \log x)$ and
$\delta(x) = \exp(x \log_2 x / \log x)$, Stewart establishes two-sided bounds on the consecutive
gaps $n_{i + 1} - n_i$:

1. **Theorem 1 (Two-Sided Consecutive-Gap Bounds)**:
   - *Lower bound (Eq. (6))*: There exists $c > 0$ such that for all $i \ge 3$,
     $$n_{i + 1} - n_i > \frac{n_i}{(\log n_i)^{\delta(c y(n_{i + 1}))}}.$$
     In particular, if $y(n) = o\bigl(\frac{\log_2 n \log_3 n}{\log_4 n}\bigr)$, then
     $\lim_{i \to \infty} (n_{i + 1} - n_i) = \infty$.
   - *Upper bound (Eq. (7))*: There exists $c_1 > 0$ such that for infinitely many positive
     integers $i$,
     $$n_{i + 1} - n_i < \frac{n_i \exp(c_1 y(n_i))}{(\log n_i)^{r - 1}},
       \qquad r = \pi\bigl(y(\sqrt{n_i})\bigr).$$
2. **Theorem 2 (Conditional Refinement under the $abc$ Conjecture, Eq. (8))**:
   Assuming the $abc$ conjecture, for every $\varepsilon > 0$ there exist $c_1(\varepsilon) > 0$
   and $c_2 > 0$ such that for all $i \ge 1$,
   $$n_{i + 1} - n_i > \frac{c_1(\varepsilon) n_i^{1 - \varepsilon}}{\exp(c_2 y(n_{i + 1}))},$$
   whence $\lim_{i \to \infty} (n_{i + 1} - n_i) = \infty$ whenever $y(n) = o(\log n)$.

### Conditional Hypotheses

- **Explicit $abc$-conjecture hypothesis (`TauCeti.AbcConjecture`)**: Conjecture 5 is proved
  equivalent to `TauCeti.AbcConjecture` (`LinearFormLog.lean`), and Theorem 2 (`AbcGap.lean`)
  together with conditional gap divergence under $y(n) = o(\log n)$ (`AbcGap.lean`,
  `MainTheorems.lean`) take `(hAbc : TauCeti.AbcConjecture)` as an explicit hypothesis; all other
  formalized results in Sections 1–3 are unconditional.

## Section-to-Module Mapping

| Source section & labels (`main.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Section 1: $P(n)$, Eq. `(3)` sequence $(n_i)_{i = 1}^\infty$, $\log_k$, $\delta(x)$ | `Papers/arxiv_2308_02444/Defs.lean` | `Int.greatestPrimeFactor`, `Nat.smoothSeqSet`, `Nat.smoothSeq`, `Nat.IsSmoothSeq`, `Real.iterClipLog`, `Real.stewartDelta` |
| Section 1: Constant-cutoff Thue (`\label{eq1}`) and Tijdeman (`\label{2}`) bounds | `Papers/arxiv_2308_02444/LowerBound.lean`, `Papers/arxiv_2308_02444/UpperBound.lean` | `Nat.tendsto_smoothSeq_const_gap_atTop`, `Nat.exists_smoothSeq_const_gap_lower_bound`, `Nat.infinite_smoothSeq_const_gap_lt_of_lt_primeCounting_sub_one` |
| Section 1 & Section 3: Theorem 1 (`\label{Theorem 1}`, Eqs. `(6)`, `(7)`, `(9)`–`(23)`, `(a)`–`(g)`) | `Papers/arxiv_2308_02444/LowerBound.lean`, `Papers/arxiv_2308_02444/UpperBound.lean`, `Papers/arxiv_2308_02444/MainTheorems.lean` | `Nat.exists_smoothSeq_gap_lower_bound`, `Nat.exists_infinite_smoothSeq_gap_upper_bound`, `Nat.smoothSeq_gap_bounds`, `Nat.uniform_smoothSeq_gap_bounds`, `Nat.isSmoothSeq_gap_bounds` |
| Section 1: Unconditional gap divergence (`\label{4}` $\Rightarrow$ `\label{eq1}`) | `Papers/arxiv_2308_02444/LowerBound.lean`, `Papers/arxiv_2308_02444/MainTheorems.lean` | `Real.isLittleO_log_rpow_stewartDelta_of_isLittleO`, `Nat.tendsto_smoothSeq_gap_atTop_of_isLittleO`, `Nat.tendsto_smoothSeq_sub_atTop_of_isLittleO` |
| Section 2: Rational height $H(\alpha)$, Lemma 3 (`\label{lem 1}`), Conjecture 5 (`\label{con}`) | `Papers/arxiv_2308_02444/LinearFormLog.lean` | `Rat.mulHeight₁_eq_max_of_coprime`, `Nat.linearIndependent_rat_log_prime`, `Rat.exists_linearForm_log_lower_bound`, `Nat.exists_prime_linearForm_log_lower_bound`, `TauCeti.abcConjecture_iff_pairwise_coprime_pos` |
| Section 2: Lemma 4 (`\label{lem 2}`, Ennola's asymptotic for $\Psi(x, y)$) | `PaperLib/NumberTheory/SmoothNumbers/Ennola.lean`, `Papers/arxiv_2308_02444/UpperBound.lean` | `Nat.ennolaMainTerm`, `Nat.exists_abs_card_smoothUpToReal_sub_ennolaMainTerm_le`, `Nat.exists_abs_card_smoothUpToReal_sub_log_pow_div_prod_le`, `Nat.isBigO_card_smoothUpToReal_sub_log_pow_div_prod` |
| Section 1 & Section 4: Theorem 2 (`\label{Theorem 2}`, Eqs. `(8)`, `(24)`–`(26)`) & conditional divergence (`\label{5}` $\Rightarrow$ `\label{eq1}`) | `Papers/arxiv_2308_02444/AbcGap.lean` | `Nat.prod_primesLE_floor_lt_exp_mul`, `Nat.exists_smoothSeq_gap_lower_bound_of_abcConjecture`, `Nat.exists_uniform_smoothSeq_gap_lower_bound_of_abcConjecture`, `Nat.tendsto_smoothSeq_gap_atTop_of_abcConjecture` |
| Intended-domain inhabitation & regime separation | `Papers/arxiv_2308_02444/Witnesses.lean`, `Papers/arxiv_2308_02444/MainTheorems.lean` | `Real.slowSmoothBound`, `Real.sqrtLogSmoothBound`, `Real.exists_unbounded_smoothBound_iterClipLog_regime`, `Real.exists_smoothBound_log_not_iterClipLog_regime`, `Nat.tendsto_smoothSeq_slowSmoothBound_gap_atTop`, `Nat.tendsto_smoothSeq_sqrtLogSmoothBound_gap_atTop_of_abcConjecture` |
