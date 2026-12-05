# Note on Approximation of Truncated Baskakov Operators by Fuzzy Numbers (`arXiv:2312.00247v1`)

Lean 4 formalization of Ecem Acar, Sevilay K\i rc\i\ Serenbay, and Saleem Yaseen Majeed Al Khalidy,
*Note on approximation of truncated Baskakov operators by Fuzzy numbers* (`arXiv:2312.00247v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record five mathematical statement discrepancies in Ecem Acar, Sevilay K\i rc\i\
Serenbay, and Saleem Yaseen Majeed Al Khalidy, *Note on approximation of truncated Baskakov
operators by Fuzzy numbers* (`arXiv:2312.00247v1`, `main.tex`),
together with explicit counterexamples formalized in
[`Papers/arxiv_2312_00247/Errata.lean`](Papers/arxiv_2312_00247/Errata.lean) and the sharp amended statements proved under
standard Lean axioms.

### 1. Finite Truncated Baskakov Basis Sum (`main.tex:398`)

- **Compiled statement**: Section 3 (`main.tex:398`) asserts $\sum_{k=0}^{n} b_{n,k}(x) = 1$ for
  all $x \in [a, b]$, where
  $b_{n,k}(x) = \binom{n+k-1}{k} \left(\frac{x-a}{b-a}\right)^k
  \left(\frac{b-2a+x}{b-a}\right)^{-n-k}$.
- **Note**: Only the infinite Baskakov series $\sum_{k=0}^{\infty} b_{n,k}(x)$ sums to $1$
  on $[a, b]$; the finite truncation $\sum_{k=0}^{n} b_{n,k}(x)$ is strictly less than $1$ for
  every $x \in (a, b]$. For $a = 0$, $b = 1$, $n = 2$, and $x = 1$,
  $$\sum_{k=0}^{2} b_{2,k}(1) = \frac{1}{4} + \frac{1}{4} + \frac{3}{16} = \frac{11}{16} < 1.$$
- **Formalization**: Positivity of the denominator $\bigvee_{k=0}^{n} b_{n,k}(x) > 0$ on $[a, b]$
  still holds unconditionally because $b_{n,0}(x) > 0$, and is proved directly as
  `sup'_baskakovWeight_pos` in [`Weights.lean`](Papers/arxiv_2312_00247/Weights.lean). The counterexample at $n = 2, x = 1$
  is proved in `erratum_baskakov_finite_sum_lt_one` ([`Errata.lean`](Papers/arxiv_2312_00247/Errata.lean)).

### 2. Omitted Monotonicity Hypothesis in Concave Approximation (`Theorem 2 (ii)` & `Theorem 6 (ii)`, `main.tex:422-428, 548-555`)

- **Compiled statement**: `Theorem 2 (ii)` (`\label{t2}`, `main.tex:422-428`) and `Theorem 6 (ii)`
  (`\label{t6}`, `main.tex:548-555`) state that if $f : [a, b] \to \mathbb{R}_+$ is concave, then
  $|U_n^{(M)}(f; [a, b])(x) - f(x)| \le 2([b - a] + 1)\,\omega_1(f; 1/n)_{[a, b]}$ for all
  $x \in [a, b]$.
- **Note**: As noted in the paper's Introduction (`main.tex:151-153`, citing Bede, Coroianu,
  and Gal, Corollary 4.5), the improved $O(\omega_1(f; 1/n))$ rate requires $f$ to be both
  concave and nondecreasing. For the nonnegative concave decreasing function $f(x) = 1 - x$ on
  $[0, 1]$ and $n = 10$ at $x = 1$,
  $$|U_{10}^{(M)}(f; [0, 1])(1) - f(1)| \ge \frac{28}{85} > \frac{1}{5} = 2\,\omega_1(f; 1/10)_{[0, 1]}.$$
- **Formalization**: Both estimates are formalized with the additional hypothesis
  `MonotoneOn f (Set.Icc a b)` in `truncatedBaskakovMaxProd_unit_sub_le_of_concave_monotone` and
  `truncatedBaskakovMaxProd_sub_le_of_concave_monotone` ([`Approximation.lean`](Papers/arxiv_2312_00247/Approximation.lean)).
  The counterexample for $f(x) = 1 - x$ at $n = 10, x = 1$ is proved in
  `erratum_theorem2_ii_counterexample` ([`Errata.lean`](Papers/arxiv_2312_00247/Errata.lean)).

### 3. Split-Point Proximity and Error Bounds (`Theorem 3` `\label{t3}` & `Theorem 7` `\label{t7}`, `main.tex:431-440, 602-612`)

- **Compiled statement**: `Theorem 3` (`main.tex:431-440`) and `Theorem 7` (`main.tex:602-612`)
  claim that for a unimodal function $f : [a, b] \to \mathbb{R}_+$ with turning point $c \in [a, b]$,
  there exists a turning point $c' \in [a, b]$ of $U_n^{(M)}(f; [a, b])$ satisfying
  $|c - c'| \le (b - a)/(n + 1)$, $|U_n^{(M)}(f; [0, 1])(c) - f(c)| \le \omega_1(f; 1/(n + 1))$,
  and $|U_n^{(M)}(f; [a, b])(c) - f(c)| \le ([b - a] + 1)\,\omega_1(f; 1/\sqrt{n + 1})_{[a, b]}$.
- **Note**: The piecewise monotonicity of $U_n^{(M)}(f; [0, 1])$ is governed by the knot
  partition $j/(n - 1)$ ($0 \le j \le n - 2$), whose mesh size is $1/(n - 1) > 1/(n + 1)$, while
  the evaluation nodes are $k/n$. For $a = 0$, $b = 1$, $n = 2$, and $f(x) = \min(2x, 1)$ (which
  is nondecreasing on $[0, 1/2]$ and nonincreasing on $[1/2, 1]$), $U_2^{(M)}(f; [0, 1])(x) < 1$
  for every $x \in [0, 1)$ and $U_2^{(M)}(f; [0, 1])(1) = 1$, so the unique valid turning point is
  $c' = 1$, giving $|1/2 - c'| = 1/2 > 1/3 = 1/(2 + 1)$.
- **Formalization**: Both theorems are proved with the sharp bounds $|c - c'| \le 2(b - a)/n$ and
  $|U_n^{(M)}(f; [a, b])(c) - f(c)| \le (1 + \lfloor b - a \rfloor_+)\,\omega_1(f; 2/n)_{[a, b]}$ in
  `truncatedBaskakovMaxProd_unit_unimodal` and `truncatedBaskakovMaxProd_unimodal`
  ([`ShapePreserving.lean`](Papers/arxiv_2312_00247/ShapePreserving.lean)). The counterexample for $f(x) = \min(2x, 1)$ at
  $n = 2$ is proved in `erratum_theorem3_counterexample` ([`Errata.lean`](Papers/arxiv_2312_00247/Errata.lean)).

### 4. Interior Node Lower Bound (`Lemma 13` `\label{lemma13}`, `main.tex:735-765`)

- **Compiled statement**: `Lemma 13` (`main.tex:735-740`) states that for bounded
  $f : [a, b] \to \mathbb{R}_+$ and $j \in \{0, \dots, n - 2\}$,
  $$U_n^{(M)}(f; [a, b])\!\left(a + \frac{j(b - a)}{n - 1}\right) \ge f\!\left(a + \frac{j(b - a)}{n - 1}\right),$$
  while its proof (`main.tex:750-762`) evaluates at the grid node $a + j(b - a)/n$ and uses
  $b_{n, j}$ instead of the active weight $b_{n, j - 1}$.
- **Note**: Neither $a + j(b - a)/(n - 1)$ nor $a + j(b - a)/n$ satisfies $U_n^{(M)}(f)(x) \ge f(x)$
  in general, because $a + j(b - a)/(n - 1)$ is not a sampling node $a + k(b - a)/n$ for
  $1 \le j \le n - 2$, and at $x = a + j(b - a)/n$ the active index in `Lemma 12` is $j - 1$ rather
  than $j$. For $a = 0$, $b = 1$, $n = 3$, $j = 1$, and $f(x) = \max(0, 1/2 - 2|x - 1/2|)$,
  $$U_3^{(M)}(f; [0, 1])\!\left(\frac{1}{2}\right) = \frac{1}{6} < \frac{1}{2} = f\!\left(\frac{1}{2}\right).$$
- **Formalization**: We prove the left-endpoint inequality
  $f(a) \le U_n^{(M)}(f; [a, b])(a)$ (`truncatedBaskakovMaxProd_node_zero_ge`) and the sharp
  shifted interior node inequality
  $f(a + (b - a)(j - 1)/n) \le U_n^{(M)}(f; [a, b])(a + (b - a)j/n)$ for $1 \le j \le n - 1$
  (`truncatedBaskakovMaxProd_node_ge_prev` in [`Weights.lean`](Papers/arxiv_2312_00247/Weights.lean)). The counterexample at
  $n = 3, j = 1$ is proved in `erratum_lemma13_counterexample` ([`Errata.lean`](Papers/arxiv_2312_00247/Errata.lean)).

### 5. Core Endpoint Formulas and Error Bound (`Theorem 14 (ii)` `\label{teo14}`, `main.tex:778-782, 910-914`)

- **Compiled statement**: `Theorem 14 (ii)` (`main.tex:778-782`) states that if
  $\mathrm{core}(\widetilde{U}_n^{(M)}(u; [a, b])) = [c_n, d_n]$, then $c_n$ and $d_n$ are given
  explicitly (`main.tex:910-914` writes $c_n = a + (b - a)k(n, c)/n$ and
  $d_n = a + (b - a)(k(n, d) + 1)/(n + 1)$) and satisfy $|c - c_n| \le (b - a)/n$ and
  $|d - d_n| \le (b - a)/n$.
- **Note**: Because $U_n^{(M)}(u; [a, b])$ equals $1$ on a knot subinterval
  $[a + j(b - a)/(n - 1), a + (j + 1)(b - a)/(n - 1)]$ if and only if an active sampling node
  with $u = 1$ achieves weight ratio $1$, the exact core endpoints have denominator $n - 1$ rather
  than $n$ or $n + 1$, and the worst-case endpoint distance to $[c, d]$ is $2(b - a)/n$ rather
  than $(b - a)/n$. For $a = 0$, $b = 1$, $n = 3$, and the trapezoidal fuzzy number
  $u(x) = \min(5x/2, 1)$ on $[0, 1]$ with $\mathrm{core}(u) = [2/5, 1]$, we have
  $(1 - 0)/3 < 1 - 2/5$ and $\mathrm{core}(\widetilde{U}_3^{(M)}(u)) = [1, 1]$, so
  $|2/5 - 1| = 3/5 > 1/3$.
- **Formalization**: `fuzzyCore_extendedTruncatedBaskakovMaxProd` ([`FuzzyApprox.lean`](Papers/arxiv_2312_00247/FuzzyApprox.lean))
  establishes the exact closed-form core interval
  $[c_n, d_n] = [a + (b - a)k_1/(n - 1),\, a + (b - a)\min(k_2 + 1, n - 1)/(n - 1)]$ together with
  $|c - c_n| \le 2(b - a)/n$ and $|d - d_n| \le 2(b - a)/n$. The counterexample for $n = 3$ is
  proved in `erratum_theorem14_ii_counterexample` ([`Errata.lean`](Papers/arxiv_2312_00247/Errata.lean)).

## Source & Attribution

- **Title**: *Note on approximation of truncated Baskakov operators by Fuzzy numbers*
- **Author(s)**: Ecem Acar, Sevilay Kirci Serenbay, Saleem Yaseen Majeed Al Khalidy
- **Copyright**: Copyright © 2023 Ecem Acar, Sevilay Kirci Serenbay, Saleem Yaseen Majeed Al Khalidy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.00247 (`arXiv:2312.00247v1`); arXiv math.GM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, intermediate lemmas, direct uniform approximation
estimates, shape-preserving properties, and fuzzy-number approximation theorems in
`main.tex` (`arXiv:2312.00247v1`), built on canonical carriers from
`Mathlib` and `PaperLib` (`Metric.modulusOfContinuityOn`, `QuasiconvexOn`, `QuasiconcaveOn`,
`ConcaveOn`, `FuzzySet.IsUnitIntervalValued`, `FuzzySet.IsConvexFuzzySet`,
`FuzzySet.alphaCut`, and `FuzzySet.IsAdmissibleFuzzySet`).

All results are proved under standard Lean axioms. Five statements in the source preprint contain
minor mathematical inaccuracies (an infinite-series identity stated for the finite sum, an omitted
monotonicity hypothesis in concave approximation, $1/(n+1)$ vs. $2/n$ turning-point proximity
bounds, an unshifted node evaluation index, and $n$/$n+1$ vs. $n-1$ denominators in the discrete
fuzzy core); the sharp amended statements are proved in the main modules and concrete
counterexamples to the original statements are proved in
[`Papers/arxiv_2312_00247/Errata.lean`](Papers/arxiv_2312_00247/Errata.lean) and documented in
`## Formalization Notes`.

## Module Structure

- [`Papers/arxiv_2312_00247.lean`](Papers/arxiv_2312_00247/): root module importing all submodules.
- [`Papers/arxiv_2312_00247/Defs.lean`](Papers/arxiv_2312_00247/Defs.lean): Baskakov basis weights `baskakovWeight`,
  operators `linearBaskakov`, `truncatedBaskakov`, `truncatedBaskakovMaxProd`, and
  `extendedTruncatedBaskakovMaxProd`, fuzzy numbers `IsFuzzyNumber`, supports/cores (`fuzzySupp`,
  `fuzzyCore`), $\alpha$-cut endpoints (`fuzzyLowerCut`, `fuzzyUpperCut`), and numerical
  characteristics (`expectedInterval`, `expectedValue`, `fuzzyWidth`, `fuzzyValue`,
  `fuzzyAmbiguity`, `fuzzyValuePow`, `fuzzyAmbiguityPow`).
- [`Papers/arxiv_2312_00247/FuzzyBasic.lean`](Papers/arxiv_2312_00247/FuzzyBasic.lean): Section 2 parametric $LU$
  $\alpha$-cut interval representation, endpoint monotonicity, interval integrability,
  `expectedValue_mem_expectedInterval`, and nonnegativity of width and ambiguity.
- [`Papers/arxiv_2312_00247/Weights.lean`](Papers/arxiv_2312_00247/Weights.lean): affine invariance, basis weight ratio
  monotonicity and bounds (`Lemma 12`), active-index piecewise representations, repaired node lower
  bounds (`Lemma 13`), and first-moment ratio decay estimates.
- [`Papers/arxiv_2312_00247/Approximation.lean`](Papers/arxiv_2312_00247/Approximation.lean): Section 3 direct uniform
  approximation estimates on `[0, 1]` and `[a, b]` (`Theorem 2` and `Theorem 6`, with both the
  paper's constants `24`/`2` and sharp constant `5`).
- [`Papers/arxiv_2312_00247/ShapePreserving.lean`](Papers/arxiv_2312_00247/ShapePreserving.lean): Section 3 turning-point
  equivalences (`Definition (Gal)` and `Remark 3.1`), unimodality preservation and turning-point
  localization (`Theorem 3` and `Theorem 7`), and preservation of quasi-concavity, monotonicity,
  antitonicity, and quasi-convexity.
- [`Papers/arxiv_2312_00247/FuzzyApprox.lean`](Papers/arxiv_2312_00247/FuzzyApprox.lean): Section 4 preservation of the
  fuzzy number property, support, closed-form core interval, and global uniform approximation
  (`Theorem 14`).
- [`Papers/arxiv_2312_00247/Errata.lean`](Papers/arxiv_2312_00247/Errata.lean): compiling counterexamples for the five
  discrepancies in `## Formalization Notes`.

## Main Formalized Results

| Source (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1 (`V_n`, `U_n`, `U_n^{(M)}`) | `baskakovWeight`, `linearBaskakov`, `truncatedBaskakov`, `truncatedBaskakovMaxProd` |
| Section 2, Definition 1 (`fuzzy numbers`) | `IsFuzzyNumber`, `IsFuzzyNumber.isAdmissibleFuzzySet_Icc` |
| Section 2 (`LU` $\alpha$-cut representation, `EI`, `EV`, `wid`, `Val_s`, `Amb_s`) | `IsFuzzyNumber.alphaCut_eq_Icc_fuzzyLowerCut_fuzzyUpperCut`, `IsFuzzyNumber.fuzzySupp_eq_Icc`, `IsFuzzyNumber.fuzzyCore_eq_Icc`, `IsFuzzyNumber.monotoneOn_fuzzyLowerCut`, `IsFuzzyNumber.antitoneOn_fuzzyUpperCut`, `IsFuzzyNumber.expectedValue_mem_expectedInterval`, `IsFuzzyNumber.fuzzyWidth_nonneg`, `IsFuzzyNumber.fuzzyAmbiguity_nonneg` |
| Section 3 (`\label{f7}`, `\widetilde{U}_n^{(M)}`) | `truncatedBaskakovMaxProd`, `extendedTruncatedBaskakovMaxProd`, `continuousOn_truncatedBaskakovMaxProd` |
| Section 3, `Theorem 2` | `truncatedBaskakovMaxProd_unit_sub_le_sharp`, `truncatedBaskakovMaxProd_unit_sub_le`, `truncatedBaskakovMaxProd_unit_sub_le_of_concave_monotone` |
| Section 3, `Theorem 3` | `truncatedBaskakovMaxProd_unit_unimodal` |
| Section 3, `Definition (Gal)` & `Remark 3.1` | `quasiconcaveOn_Icc_iff_exists_turning_point`, `quasiconvexOn_Icc_iff_exists_turning_point` |
| Section 3, `Theorem 6` | `truncatedBaskakovMaxProd_sub_le_sharp`, `truncatedBaskakovMaxProd_sub_le`, `truncatedBaskakovMaxProd_sub_le_of_concave_monotone` |
| Section 3, `Theorem 7` | `truncatedBaskakovMaxProd_unimodal` |
| Section 3, `Remark` (`main.tex:660-668`) | `quasiconcaveOn_truncatedBaskakovMaxProd`, `monotoneOn_truncatedBaskakovMaxProd`, `antitoneOn_truncatedBaskakovMaxProd`, `quasiconvexOn_truncatedBaskakovMaxProd` |
| Section 4, `Lemma 12` & | `baskakovRatio_lt_one_of_mem_Ioo`, `baskakovRatio_le_one`, `sup'_baskakovWeight_eq`, `truncatedBaskakovMaxProd_eq_sup'_ratio` |
| Section 4, `Lemma 13` | `truncatedBaskakovMaxProd_node_zero_ge`, `truncatedBaskakovMaxProd_node_ge_prev`, `truncatedBaskakovMaxProd_node_ge_of_le` |
| Section 4, `Theorem 14` | `extendedTruncatedBaskakovMaxProd_isFuzzyNumber`, `fuzzySupp_extendedTruncatedBaskakovMaxProd`, `fuzzyCore_extendedTruncatedBaskakovMaxProd`, `extendedTruncatedBaskakovMaxProd_sub_le` |
