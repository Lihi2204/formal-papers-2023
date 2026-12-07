# Safe Peeling for $\ell_0$-Regularized Least-Squares (`arXiv:2302.14471v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the branch-and-bound safe peeling methodology for $\ell_0$-regularized
least-squares optimization introduced by Théo Guyard, Gilles Monnoyer, Clément Elvira, and
Cédric Herzet.

## Formalization Notes

The notes below record mathematical nuances identified while formalizing Théo Guyard, Gilles Monnoyer,
Clément Elvira, and Cédric Herzet, *"Safe Peeling for $\ell_0$-Regularized Least-Squares with
supplementary material"* (`arXiv:2302.14471v4`).

### 1. Attainment Condition in Lemma 1

- **Source location**: Section III, Lemma 1 and eq. `(11)` (`sections/peeling.tex`); proof in
  Appendix A-A (`sections/app_proof.tex`).
- **Source statement**: Assuming $[\mathbf{l}, \mathbf{u}]$ and $[\mathbf{l}', \mathbf{u}']$
  satisfy eqs. `(10a)`–`(10b)`,
  $$\forall \mathbf{x} \in [\mathbf{l}, \mathbf{u}] \setminus [\mathbf{l}', \mathbf{u}'],\quad
  \mathrm{P}^\nu(\mathbf{x}; \mathbf{l}, \mathbf{u}) > \bar{p}, \qquad
  [\mathbf{l}', \mathbf{u}'] \subseteq [\mathbf{l}, \mathbf{u}],$$
  Lemma 1 concludes the strict pruning equivalence `(11)`:
  $$p^\nu(\mathbf{l}', \mathbf{u}') > \bar{p} \iff p^\nu(\mathbf{l}, \mathbf{u}) > \bar{p}.$$
- **Formalization note**: In `sections/app_proof.tex`, the proof of the forward implication argues
  by contraposition: if $p^\nu(\mathbf{l}, \mathbf{u}) \le \bar{p}$, then the minimizers of
  $\mathrm{P}^\nu(\cdot; \mathbf{l}, \mathbf{u})$ cannot lie in
  $[\mathbf{l}, \mathbf{u}] \setminus [\mathbf{l}', \mathbf{u}']$ and therefore lie in
  $[\mathbf{l}', \mathbf{u}']$, giving $p^\nu(\mathbf{l}', \mathbf{u}') = p^\nu(\mathbf{l}, \mathbf{u}) \le \bar{p}$.
  However, at a branch-and-bound node with $\nu_1 \neq \emptyset$, the search set
  $$\mathcal{X}^\nu = \{ \mathbf{x} \in \mathbb{R}^n \mid \mathbf{x}_{\nu_0} = \mathbf{0},\ \mathbf{x}_{\nu_1} \neq \mathbf{0} \}$$
  is not closed because coordinates in $\nu_1$ may approach $0$ along a minimizing sequence. When
  $\bar{p} > p^\star$ (a strictly suboptimal incumbent upper bound) and
  $p^\nu(\mathbf{l}, \mathbf{u}) = \bar{p}$ is an unattained infimum, shrinking $[\mathbf{l}, \mathbf{u}]$
  to a sub-box $[\mathbf{l}', \mathbf{u}']$ disjoint from $\mathcal{X}^\nu$ can yield
  $p^\nu(\mathbf{l}', \mathbf{u}') = +\infty > \bar{p}$ while $p^\nu(\mathbf{l}, \mathbf{u}) = \bar{p}$.
- **Counterexample (`counterexample_peeled_interval_strict_pruning_unattained`)**:
  Take $m = n = 1$, $\mathbf{A} = [1]$, $\mathbf{y} = [0]$, $\lambda = 1$, $\bar{p} = 1 > p^\star = 0$,
  $\nu = (\emptyset, \{0\})$, $[\mathbf{l}, \mathbf{u}] = [-1, 1]$, and
  $[\mathbf{l}', \mathbf{u}'] = [0, 0]$. For every $x \in [-1, 1] \setminus [0, 0]$, we have
  $x_0 \neq 0$ and $\mathrm{P}^\nu(x; \mathbf{l}, \mathbf{u}) = \frac{1}{2} x_0^2 + 1 > 1 = \bar{p}$,
  so $[\mathbf{l}', \mathbf{u}']$ satisfies both safe-peeling conditions. Yet
  $\mathcal{X}^\nu \cap [0, 0] = \emptyset$ gives $p^\nu(0, 0) = +\infty > 1$, whereas
  $p^\nu(-1, 1) = \inf_{x_0 \in [-1, 1] \setminus \{0\}} (\frac{1}{2} x_0^2 + 1) = 1 \not> 1$.
- **Lean formalization**:
  - `peeled_interval_pruning_iff_of_attained` proves the exact strict equivalence `(11)` under the
    attainment hypothesis used in the source proof (`∃ x, nodeBoxPrimalFun nu A y lam l u x = nodeBoxPrimalVal nu A y lam l u`).
  - `peeled_interval_pruning_iff_of_zero_oneSet` proves the unconditional strict equivalence `(11)`
    whenever $\nu_1 = \emptyset$ and $\lambda \ge 0$ (e.g., at the root node), where compactness
    of $\mathcal{X}^\nu \cap [\mathbf{l}, \mathbf{u}]$ and lower semicontinuity of $\mathrm{P}$
    guarantee attainment.
  - `peeled_interval_non_strict_pruning_iff` proves the unconditional non-strict equivalence
    $p^\nu(\mathbf{l}', \mathbf{u}') \ge \bar{p} \iff p^\nu(\mathbf{l}, \mathbf{u}) \ge \bar{p}$.
  - `counterexample_peeled_interval_strict_pruning_unattained` verifies the one-dimensional
    counterexample above.

## Source & Attribution

- **Title**: Safe Peeling for L0-Regularized Least-Squares with supplementary material
- **Authors**: Théo Guyard, Gilles Monnoyer, Clément Elvira, Cédric Herzet
- **Retained Copyright**: Copyright © 2023 Théo Guyard, Gilles Monnoyer, Clément Elvira, and
  Cédric Herzet (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2302.14471> (`arXiv:2302.14471v4`, submitted 2023-02-28,
  updated 2023-06-06)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: In accordance with Section 5 of CC BY 4.0
  (<https://creativecommons.org/licenses/by/4.0/legalcode>), the original preprint and this
  adapted formalization are provided "as-is" without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 files (`Papers/arxiv_2302_14471/*.lean`) and
  accompanying documentation (`README.md`) are
  an AI-generated formalization adapted from `arXiv:2302.14471v4`, translating the mathematical
  definitions, statements, and proofs into Lean 4. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Mathematical Scope & Formalization Summary

This development formalizes all mathematical definitions, lemmas, propositions, and appendix
proofs of `arXiv:2302.14471v4` **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms and zero `sorry` placeholders:

- **Problem & Branch-and-Bound Relaxation** (`Papers/arxiv_2302_14471/Defs.lean`,
  `Papers/arxiv_2302_14471/Relaxation.lean`):
  - The $\ell_0$-regularized least-squares problem $(1\text{-}\mathcal{P})$ (Section I) on
    `EuclideanSpace ℝ (Fin n)` and `Matrix (Fin m) (Fin n) ℝ`, using `EuclideanSpace.l0Norm`
    and extended-real indicator functions (`EReal`).
  - Branch-and-bound node partitions $\nu = (\nu_0, \nu_1, \nu_\bullet)$ (eqs. `(2)`–`(3)`),
    exact and relaxed pruning criteria (eqs. `(4)`–`(5)`), Big-$M$ box equivalence (eq. `(6)`),
    the piecewise-linear convex relaxation of $\|\mathbf{x}\|_0$ on
    $\mathcal{X}^\nu \cap [\mathbf{l}, \mathbf{u}]$ (eq. `(7)`), relaxation validity
    $r^\nu(\mathbf{l}, \mathbf{u}) \le p^\nu(\mathbf{l}, \mathbf{u})$
    (eqs. $(8\text{-}\mathcal{P}^\nu)$–$(9\text{-}\mathcal{R}^\nu)$), and monotonicity of
    $r^\nu(\mathbf{l}, \mathbf{u})$ under box tightening.
  - Quadratic Fenchel–Young duality and the two closed-form scalar convex conjugate formulas from
    Appendix B (Lemmas 5 and 6).
- **Safe Peeling & Tree Propagation** (`Papers/arxiv_2302_14471/Peeling.lean`):
  - **Lemma 1** (Section III, eq. `(11)`): pruning invariance of safe peeled intervals
    (`peeled_interval_pruning_iff_of_attained`, `peeled_interval_pruning_iff_of_zero_oneSet`,
    and `peeled_interval_non_strict_pruning_iff`), together with a formal attainment boundary note
    and counterexample in `## Formalization Notes`.
  - **Lemma 2** (Section III-A, eqs. `(12)`–`(14)`): ideal coordinate-wise peeling criterion
    (`ideal_peeling_test_safe`).
  - **Dual Lower Bound** (Section III-B, eqs. `(15)`–`(16)`): Fenchel-duality lower bound
    $p^\nu_\alpha(\mathbf{l}, \mathbf{u}) \ge \mathrm{D}^\nu(\mathbf{w}; \mathbf{l}, \mathbf{u}) +
    \psi_j(\mathbf{w}; \mathbf{l}, \mathbf{u}) + \alpha [-\mathbf{a}_j^{\mathrm{T}} \mathbf{w}]_+$
    (`lower_bound_on_peeling_metric`, `alpha_peeling_condition_implies_ideal`).
  - **Proposition 1** (Section III-B, eqs. `(17)`–`(18)`): tractable entrywise peeling rules for
    $\mathbf{a}_j^{\mathrm{T}} \mathbf{w} \ge 0$ (`entrywise_peeling_nonneg_safe`) and
    $\mathbf{a}_j^{\mathrm{T}} \mathbf{w} < 0$ (`entrywise_peeling_neg_safe`).
  - **Lemma 3** (Section III-B): intersection stability of safe peeled intervals
    (`parallel_peeling_safe`).
  - **Lemma 4** (Section III-C, eqs. `(19a)`–`(19b)`): propagation of peeled intervals down the
    branch-and-bound tree (`heritage_peeling_safe`, `heritage_entrywise_peeling_nonneg_safe`,
    `heritage_entrywise_peeling_neg_safe`).
  - **Non-vacuity check**: explicit instantiation on $(m, n) = (2, 3)$ demonstrating strict
    upper-bound shrinkage (`exists_nontrivial_safe_peeling_instance`).

The empirical synthetic solver experiments and timing plots in Section IV and Appendix C
(`sections/results.tex`, `sections/app_results.tex`) are computational benchmarks rather than
mathematical theorems and are outside the scope of this formalization.

## Module & Source Map

| Source Item (`arXiv:2302.14471v4`) | Lean Declaration (`Papers.arxiv_2302_14471`) | Module |
|:--- |:--- |:--- |
| Problem $(1\text{-}\mathcal{P})$ (Section I) | `primalObj`, `primalOptVal`, `minimizerSet` | `Defs.lean` |
| Node $\nu$, $p^\nu$, $p^\nu(\mathbf{l}, \mathbf{u})$, $r^\nu(\mathbf{l}, \mathbf{u})$ (eqs. `(2)`–`(3)`, $(8\text{-}\mathcal{P}^\nu)$, $(9\text{-}\mathcal{R}^\nu)$) | `BnbNode`, `nodePrimalVal`, `nodeBoxPrimalVal`, `nodeRelaxedVal` | `Defs.lean` |
| Pruning `(4)`–`(5)` & Big-$M$ equivalence `(6)` | `pruning_criterion`, `relaxed_pruning_criterion`, `box_equivalence_of_minimizers_subset` | `Relaxation.lean` |
| Convex $\ell_0$ relaxation `(7)`–$(9\text{-}\mathcal{R}^\nu)$ | `l0Norm_ge_convex_relaxation`, `nodeRelaxedVal_le_nodeBoxPrimalVal`, `nodeRelaxedVal_mono_box` | `Relaxation.lean` |
| Appendix B, Lemma 5 | `scalarConj_indicator_Icc_add_const` | `Relaxation.lean` |
| Appendix B, Lemma 6 | `scalarConj_indicator_Icc_piecewiseLinear` | `Relaxation.lean` |
| Lemma 1 (eq. `(11)`) | `peeled_interval_pruning_iff_of_attained`, `peeled_interval_pruning_iff_of_zero_oneSet`, `peeled_interval_non_strict_pruning_iff` | `Peeling.lean` |
| Lemma 2 (eqs. `(12)`–`(14)`) | `ideal_peeling_test_safe` | `Peeling.lean` |
| Dual lower bound `(15)`–`(16)` | `lower_bound_on_peeling_metric`, `alpha_peeling_condition_implies_ideal` | `Peeling.lean` |
| Proposition 1 (eqs. `(17)`–`(18)`) | `entrywise_peeling_nonneg_safe`, `entrywise_peeling_neg_safe` | `Peeling.lean` |
| Lemma 3 | `parallel_peeling_safe` | `Peeling.lean` |
| Lemma 4 (eqs. `(19a)`–`(19b)`) | `heritage_peeling_safe`, `heritage_entrywise_peeling_nonneg_safe`, `heritage_entrywise_peeling_neg_safe` | `Peeling.lean` |
