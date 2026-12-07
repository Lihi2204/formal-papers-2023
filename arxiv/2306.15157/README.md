# Revisiting Tropical Polynomial Division: Theory, Algorithms and Application to Neural Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Ioannis Kordonis and Petros Maragos,
*Revisiting Tropical Polynomial Division: Theory, Algorithms and Application to Neural Networks*
(`arXiv:2306.15157v1`).

## Formalization Notes

This document records mathematical statement discrepancies and minor formula typos encountered while
formalizing `TropicalDivisionArxiv.tex` (`arXiv:2306.15157v1`),
along with compiling counterexamples and adjusted formulations proved under standard Lean axioms.

### 1. Proposition 3(b) (`\label{EffectiveProp}`, `L259`, Appendix `L1437`)

* **Source claim**: If the division of $p$ by $d$ has quotient $q$ and remainder $r$, then the
  division of $p$ by $q$ has quotient $d$ and remainder $r$.
* **Note**: The conclusion fails in general even when the division of $p$ by $d$ is effective
  and $q$ is nonempty:
  1. For $p(x) = \max(0, x)$ and $d(x) = \max(0, x - 1)$ (`counterexample_effectiveProp_b` in
     [`DivisionProperties.lean`](Papers/arxiv_2306_15157/DivisionProperties.lean)), division of $p$ by $d$ is effective
     with $Q(p, d)(x) = 0$ and $R(p, d)(x) = x$, whereas dividing $p$ by $q = 0$ yields quotient
     $Q(p, q) = p \neq d$ and remainder $R(p, q) = -\infty \neq r$ (e.g., at $x = 1$ and $x = 1/2$).
  2. In Example 1 (`ex1_p`, `ex1_d`, `ex1_q`, `ex1_r`; formalized in
     `counterexample_effectiveProp_b_ex1` in [`DivisionProperties.lean`](Papers/arxiv_2306_15157/DivisionProperties.lean)),
     $Q(p, q)(x) = \max(x, \tfrac{3}{2}x, 2x - 1)$ so $Q(p, q)(1) = \tfrac{3}{2} \neq 1 = d(1)$
     and $R(p, q) = -\infty \neq r$.
* **Formalization**: Because $q \le Q(p, d) \iff q + d \le p \iff d \le Q(p, q)$, the operator
  $d \mapsto Q(p, d)$ forms an antitone Galois connection, yielding:
  * `eval_le_quotientPoly_quotientPoly`: $d(x) \le Q(p, Q(p, d))(x)$ for all $x \in \mathbb{R}^n$
    (when $0 < d.\mathrm{numTerms}$ and $0 < Q(p, d).\mathrm{numTerms}$).
  * `eval_remainderPoly_quotientPoly_le`: $R(p, Q(p, d))(x) \le R(p, d)(x)$ for all $x \in \mathbb{R}^n$.
  * `quotientPoly_quotientPoly_quotientPoly`: $Q(p, Q(p, Q(p, d))) = Q(p, d)$.
  * `divisionPair_swap_of_exact` / `IsDivisionPair.swap_of_bot_remainder`: when division is exact
    ($q + d = p$ everywhere, i.e. $r = -\infty$) and $0 < q.\mathrm{numTerms}$, dividing $p$ by $q$
    indeed has quotient $d$ and remainder $-\infty$.

### 2. Corollary 1 (`\label{Corollary_DimRed}`, `L293–302`, Appendix `L1475–1480`)

* **Source claim**: For a nontrivial division of $p(\mathbf{x}) = \bigvee_i (\mathbf{a}_i^T \mathbf{x} + b_i)$
  by $d(\mathbf{x}) = \bigvee_j (\tilde{\mathbf{a}}_j^T \mathbf{x} + \tilde{b}_j)$ with quotient
  $q(\mathbf{x}) = \bigvee_k (\hat{\mathbf{a}}_k^T \mathbf{x} + \hat{b}_k)$, it holds that
  $\mathrm{span}\{\tilde{\mathbf{a}}_j\} \subseteq \mathrm{span}\{\mathbf{a}_i\}$ and
  $\mathrm{span}\{\hat{\mathbf{a}}_k\} \subseteq \mathrm{span}\{\mathbf{a}_i\}$.
* **Note**: Both linear-span inclusions fail when $d$ is translated by a vector outside
  $\mathrm{span}\{\mathbf{a}_i\}$, because the Newton-polytope condition
  $\hat{\mathbf{a}}_k + \tilde{\mathbf{a}}_j \in \mathrm{Newt}(p)$ is invariant under shifting
  $d$ by $+\mathbf{v}$ and $q$ by $-\mathbf{v}$. In `counterexample_corollary_dimRed`
  ([`DivisionProperties.lean`](Papers/arxiv_2306_15157/DivisionProperties.lean)), taking $p(x, y) = \max(0, 2x)$ and
  $d(x, y) = \max(y, x + y)$ gives nontrivial exact quotient $q(x, y) = \max(-y, x - y)$, for
  which both $\mathrm{span}\{\tilde{\mathbf{a}}_j\}$ and $\mathrm{span}\{\hat{\mathbf{a}}_k\}$
  escape $\mathrm{span}\{\mathbf{a}_i\} = \mathbb{R} \times \{0\}$.
* **Formalization**:
  * `vectorSpan_slope_le_of_isNontrivialDivision`: unconditionally for every nontrivial division
    with $0 < d.\mathrm{numTerms}$, the affine direction subspaces satisfy
    $\mathrm{vectorSpan}\{\tilde{\mathbf{a}}_j\} \subseteq \mathrm{vectorSpan}\{\mathbf{a}_i\}$
    and $\mathrm{vectorSpan}\{\hat{\mathbf{a}}_k\} \subseteq \mathrm{vectorSpan}\{\mathbf{a}_i\}$.
  * `span_slope_le_iff_exists_mem_span`: the linear-span inclusions of Corollary 1 hold if and
    only if at least one divisor slope satisfies $\tilde{\mathbf{a}}_{j_0} \in \mathrm{span}\{\mathbf{a}_i\}$
    (satisfied in particular whenever $0 \in \{\tilde{\mathbf{a}}_j\}$, e.g., $d = 0$, as proved
    in `span_slope_le_of_zero_mem_range`).

### 3. Proposition 7, Inequalities `(17)`–`(18)` and Exact-Remainder Claim (`\label{IneqProp}`, `L671–674`, Appendix `L1572–1592`)

* **Source claim**: For tropical polynomials $p, d_1, d_2$:
  - `(17)` $Q(p, d_1 + d_2) \ge Q(p, d_1) + Q(p, d_2) - p$, with equality when
    $R(p, d_1) = R(p, d_2) = -\infty$;
  - `(18)` $Q(p, d_1 \vee d_2) \ge Q(p, d_1) \wedge Q(p, d_2)$.
* **Note**:
  1. For `(17)`, $Q(p, d_1) + Q(p, d_2) - p$ need not be convex (hence need not lie below its
     convex biconjugate $Q(p, d_1 + d_2)$), even when both remainders vanish identically.
     In `counterexample_ineqProp_17` ([`CompositeInequalities.lean`](Papers/arxiv_2306_15157/CompositeInequalities.lean)),
     $p(x) = \max(-4x - 3, -x, x, 4x - 3)$ and $d_1(x) = d_2(x) = \max(-2x, 2x)$ give
     $Q(p, d_1)(0) + Q(p, d_2)(0) - p(0) = -2 > -3 = Q(p, d_1 + d_2)(0)$. Even with identically
     $-\infty$ remainders $R(p, d_1) = R(p, d_2) = -\infty$, taking $p(x) = \max(-x, 2x, 4x - 2)$
     and $d_1(x) = d_2(x) = \max(0, 2x)$ gives $Q(p, d_1)(0) + Q(p, d_2)(0) - p(0) = 0 > -1 =
     Q(p, d_1 + d_2)(0)$ (`counterexample_ineqProp_17_exact`).
  2. For `(18)`, the pointwise minimum of two convex functions need not be convex, and the
     inequality actually holds in the reverse direction $Q(p, d_1 \vee d_2) \le Q(p, d_1) \wedge Q(p, d_2)$.
     In `counterexample_ineqProp_18` ([`CompositeInequalities.lean`](Papers/arxiv_2306_15157/CompositeInequalities.lean)),
     $p(x) = \max(-x - 1, 0, x - 1)$, $d_1(x) = -x$, $d_2(x) = x$ (again with
     $R(p, d_1) = R(p, d_2) = -\infty$) give $Q(p, d_1)(0) \wedge Q(p, d_2)(0) = 0 > -1 =
     Q(p, d_1 \vee d_2)(0)$.
* **Formalization**:
  * `quotientPoly_add_divisor_ge_convexBiconj`: $Q(p, d_1 + d_2) \ge
    \bigl(Q(p, d_1) + Q(p, d_2) - p\bigr)^{\star\star}$ holds unconditionally, and
    `quotientPoly_add_divisor_eq_of_all_remainder_bot` establishes equality when
    $R(p, d_1) = R(p, d_2) = R(p, d_1 + d_2) = -\infty$.
  * `quotientPoly_sup_divisor_le_inf` and `quotientPoly_sup_divisor_eq_convexBiconj_inf`:
    $Q(p, d_1 \vee d_2) = \bigl(Q(p, d_1) \wedge Q(p, d_2)\bigr)^{\star\star} \le
    Q(p, d_1) \wedge Q(p, d_2)$ holds unconditionally everywhere.

### 4. Minor Display Sign Typos

* **Example 1 (`L241`)**: The inline text prints $q(x) = \max(-3x + 1, 1 - x, -0.5x + 1, x - 2)$,
  which violates $q(-1) + d(-1) \le p(-1)$ (`ex1_printed_first_term_not_le` in
  [`ExistenceAndExact.lean`](Papers/arxiv_2306_15157/ExistenceAndExact.lean)); the first term matching `L235` and Figure 2
  is $-3x - 1$ (`ex1_q`).
* **Example 4 (`L746`)**: The inline sigmoid formula prints $\sigma(z) = 1 / (1 - e^{-z})$ instead
  of the logistic sigmoid $\sigma(z) = 1 / (1 + e^{-z})$ (`logisticSigmoid` / `Real.sigmoid`)
  required by the equal-prior Bayesian ratio `softmax_div_sum_pair_eq_logisticSigmoid` in
  [`CompositeQuotient.lean`](Papers/arxiv_2306_15157/CompositeQuotient.lean).
* **Appendix Proposition 6 (`L1527`)**: The closing prose sentence swaps "non-increasing" and
  "non-decreasing" when stating the conclusion from the preceding inequalities; the mathematical
  inequalities proved in `L1522–1525` establish that $e(t)$ is non-increasing (`approxError_step_le`
  and `approxError_antitone` in [`ApproxDivision.lean`](Papers/arxiv_2306_15157/ApproxDivision.lean)).

## Source & Attribution

- **Title**: *Revisiting Tropical Polynomial Division: Theory, Algorithms and Application to Neural Networks*
- **Author(s)**: Ioannis Kordonis, Petros Maragos
- **Copyright**: Copyright © 2023 Ioannis Kordonis, Petros Maragos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.15157 (`arXiv:2306.15157v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All compiled definitions, propositions, lemmas, corollaries, algorithms,
  and mathematical examples in `TropicalDivisionArxiv.tex`
  (Sections II–VI and Appendix A, up to `\end{document}`, excluding `\mycomment{...}`-disabled
  text such as the unnumbered post-Section-III draft example, Subsection V-B draft, and Appendix
  Lemma `UNIONlemma`—though the underlying closed-convex-hull of finite polyhedral unions theorem
  is proved in
  [`PaperLib/Geometry/Convex/PolyhedronResolution.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Convex/PolyhedronResolution.lean)).
  Section VII presents empirical MNIST/CIFAR-10 neural-network
  compression experiments and benchmark plots with no formal mathematical propositions or
  theorems; Section VIII presents the conclusion.
- **Discrepancies documented in `## Formalization Notes`**: Compiling counterexamples and adjusted formulations are
  provided for Proposition 3(b), Corollary 1(i)–(ii), Proposition 7 inequalities `(17)`–`(18)` and
  its exact-remainder equality claim for `(17)`, as well as minor sign/prose typos in
  Example 1 (`-3x + 1` vs `-3x - 1`), Example 4 (`1 - e^{-z}` vs `1 + e^{-z}`), and Appendix
  Proposition 6 (`non-increasing` vs `non-decreasing`).

## Module Map

- [`Papers.arxiv_2306_15157`](Papers/arxiv_2306_15157/) — Root umbrella module re-exporting all six
  paper modules.
- [`Defs.lean`](Papers/arxiv_2306_15157/Defs.lean) — Tropical polynomial representations `TropPoly n`, bridges to
  `MaxTropical (WithBot ℝ)` and `TropicalPolynomial n`, Newton polytopes, Extended Newton
  Functions (`enf`), Proposition 1 (`TropPoly.eval_le_iff_enf_le`), Fenchel conjugation, and core
  tropical division predicates (`IsQuotient`, `IsRemainder`, `IsDivisionPair`,
  `IsNontrivialDivision`, `IsEffectiveDivision`, `monomialBound`, `newtonQuotientSet`).
- [`ExistenceAndExact.lean`](Papers/arxiv_2306_15157/ExistenceAndExact.lean) — Linearity cell partition $P_{i,j}$ and
  epigraph decomposition $E_{i,j}$, biconjugate epigraph theorem, exact polyhedral Algorithm 1 and
  Proposition 5 (`alg_prop_of_representations`, `exactAlgOutput_spec`), existence and uniqueness
  (`exists_divisionPair`, `divisionPair_unique`, Proposition 2), and Examples 1 and 2.
- [`ApproxDivision.lean`](Papers/arxiv_2306_15157/ApproxDivision.lean) — Sample-based approximate division optimization
  `(Prob1)`–`(Prob4)`, extreme-point linear constraints for `newtonQuotientSet`, lower-epigraph hull
  reduction, single-cluster LP feasibility/attainment (`exists_optimal_prob3_term`), Algorithm 2
  traces (`IsApproxAlgRun`, `exists_approxAlgRun`), sample error monotonicity (`approxError_nonneg`,
  `approxError_antitone`, Proposition 6), and strict-decrease witness.
- [`CompositeInequalities.lean`](Papers/arxiv_2306_15157/CompositeInequalities.lean) — Proposition 7 inequalities `(15)`–`(16)`
  and exact-remainder equalities, monomial translation chain `(19)`, compiling counterexamples for
  `(17)` and `(18)`, reverse bound for divisor maxima, and sharp biconjugate envelope repairs.
- [`CompositeQuotient.lean`](Papers/arxiv_2306_15157/CompositeQuotient.lean) — Extended polyhedral Newton-polytope sums and
  Balas lifts (deriving zero projected recession from Newton-polytope compactness), ReLU networks
  as composite polynomial differences and zonotopes (Example 3), binary sigmoid and multiclass
  softmax shift-invariance reductions (Examples 4–5), invertible-generator order characterization
  (Lemma 1 and Proposition 8), Frank–Wolfe convex-combination feasibility, analytical vertex LP
  solver for `(Prob5)`, and §VI-E `(Prob3)` feasibility & closed-form box LP
  (`ParallelogramConstr`).
- [`DivisionProperties.lean`](Papers/arxiv_2306_15157/DivisionProperties.lean) — Polyhedrality and polytope theorem for
  `newtonQuotientSet`, Proposition 4 (`newtonQuotientSet` = domain of `monomialBound`),
  nontrivial/effective counterexample, Proposition 3(a) remainder idempotence, Remark 2 converse
  counterexample, Proposition 3(b) counterexamples and Galois closure / triple-quotient /
  exact-division swap theorems, Corollary 1 counterexample and affine/linear span repairs, and
  orthonormal dimensionality reduction (Remark 3).
- [`PaperLib/Geometry/Convex/PolyhedronResolution.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Convex/PolyhedronResolution.lean) —
  Reusable finite-dimensional affine Minkowski–Weyl resolution ($\mathcal{H} \leftrightarrow \mathcal{V}$),
  polyhedrality and generator formula for the closed convex hull of finite unions of convex
  polyhedra, and relative-interior center witness `Convex.vPolyhedronCenter`.

## Build & Verification

```bash
lake build PaperLib.Geometry.Convex.PolyhedronResolution
lake exe runLinter --no-build PaperLib.Geometry.Convex.PolyhedronResolution
lake exe axioms --module 'Papers.arxiv_2306_15157'
lake exe axioms --module PaperLib.Geometry.Convex.PolyhedronResolution
```
