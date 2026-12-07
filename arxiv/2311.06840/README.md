# Omitted Labels Induce Nontransitive Paradoxes in Causality (`arXiv:2311.06840v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Omitted Labels Induce Nontransitive Paradoxes in Causality** by
**Bijan Mazaheri**, **Siddharth Jain**, **Matthew Cook**, and **Jehoshua Bruck**
(`arXiv:2311.06840v4`).

## Scope

- **Status**: Complete formalization of the main definitions (Definitions 1–6), Observation 1,
  equivalence theorem (Theorem 7, both open and closed-hull formulations), supporting lemmas
  (Lemmas 8, 9, 10, 11, 13), causal and covariate-shift paradoxes (Sections 2, 3.1, and 4.1,
  Tables 1–3, Equations (1)–(2)), 3-cycle curl bound (Section 5), and Appendix B DAG-faithful
  witness (Table 4) in `arXiv:2311.06840v4`, together with formal counterexamples and sharp
  repairs for the closed-simplex, $n = 0$, topological-closure, and off-affine perturbation edge
  cases, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2311_06840/Defs.lean`](Papers/arxiv_2311_06840/Defs.lean) — Core definitions for
  ordered and upper-triangular pairwise graphs (`OrderedPair`, `UpperPair`), categorical simplex
  distributions (`PosSimplex`), closed-simplex soft rankings (`closedSoftRanking`,
  `closedSoftRankingGraph`), situational opinions (`situationalOpinion`, `situationalExpertGraph`),
  aggregate expert graphs (`expertGraph`, `expertGraphSet`), ranking graphs (`rankingGraph`),
  linear ordering graphs (`linearOrderingGraph`), and the linear ordering polytope and its relative
  and upper-triangular interiors (`linearOrderingPolytope`, `openLinearOrderingPolytope`,
  `openUpperLinearOrderingPolytope`) corresponding to Section 4.2 (Definitions 1–6).
- [`Papers/arxiv_2311_06840/Equivalence.lean`](Papers/arxiv_2311_06840/Equivalence.lean) —
  Almost-tournament approximation (`almost_tournament_of_ranking`), full-dimensionality of the
  upper linear ordering polytope (`upperRankingGraph_affineSpan_eq_top`), inclusion of the open
  linear ordering polytope in the expert graph set (`openLinearOrderingPolytope_subset_expertGraphSet`,
  `openLinearOrderingPolytope_subset_closure_expertGraphSet`, Lemma 8 in Section 4.3), literal
  $\mathbb{R}^m$ convex-hull approximation (`lemma9_convexHull_approx_subset_closure`, Lemma 9),
  Appendix A perturbation recalls (`lemma11_halfspace_perturbed_interior_mem`,
  `lemma13_halfspace_perturbed_boundary_bound`), skew-symmetric ambient perturbation stability
  (`openLinearOrderingPolytope_perturbation_stability`) and off-affine counterexample
  (`offAffine_perturbation_counterexample`, `interior_linearOrderingPolytope_eq_empty`),
  Plackett–Luce prefix decomposition (`situationalExpertGraph_eq_plackettLuce_LOG`,
  `expertGraphSet_subset_openLinearOrderingPolytope`, Lemma 10 in Section 4.4), sharp Theorem 7
  equivalences (`expertGraphSet_eq_openLinearOrderingPolytope`,
  `closure_expertGraphSet_eq_linearOrderingPolytope`,
  `isExpertGraph_iff_mem_openUpperLinearOrderingPolytope`) and formal edge-case analyses
  (`openLinearOrderingPolytope_ne_closure_expertGraphSet`,
  `expertGraphSet_zero_ne_openLinearOrderingPolytope_zero`,
  `closedSoftRanking_zero_div_zero_counterexample`,
  `closedSoftRanking_boundary_notMem_openLOP`, `closedSoftRankingGraph_mem_linearOrderingPolytope`),
  plus concrete decomposition witnesses (`fig1_situational_EG_decomp_witness`,
  `fig2_situational_LOG_decomp_witness`, `fig3_eg_to_lop_decomp_witness` for Figures 2–3).
- [`Papers/arxiv_2311_06840/CausalParadox.lean`](Papers/arxiv_2311_06840/CausalParadox.lean) —
  Covariate re-weighting paradox (`table1_covariateReweighted_cycle`,
  `table1_truePairwisePrevalence_half`), equivalence of backdoor do-interventions and inverse
  propensity weighting (`ipwDoProb_eq_backdoorDoProb`, `ipwATE_eq_backdoorATE`, Section 2),
  Observation 1 ASR correspondence (`observation1_backdoorATE_eq_aggregateOpinion_sub`, and the
  closed-simplex companion `observation1_backdoorATE_eq_closedAggregateOpinion_sub`), Simpson's
  omitted-label reversal comparing restricted `backdoorATE` against full-table `fullBackdoorATE`
  (`fullBackdoorDoProb`, `fullBackdoorATE`, `simpsons_omitted_label_reversal`, Tables 1–2,
  Eq. (1)), cyclic causal ATE paradox (`table2_backdoor_cycle`, `table2_ipw_cycle`, Section 4.1,
  Table 3, Eq. (2)), the 3-cycle curl bound `≤ 2` (`linearOrderingPolytope_three_cycle_le_two`,
  `three_fourths_cycle_notMem_linearOrderingPolytope`, Section 5), and the Markov-faithful
  perturbed causal table (`perturbedWitness_faithful_to_DAG`, `perturbedWitness_ate_cycle`,
  Appendix B, Table 4).

### Shared `PaperLib` Prerequisites

- [`PaperLib/Geometry/Convex/PolytopePerturbation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Convex/PolytopePerturbation.lean) —
  Polytope vertex-perturbation stability lemmas corresponding to Appendix A:
  `Convex.exists_forall_norm_sub_lt_mem_interior_convexHull` (invoked in
  `openLinearOrderingPolytope_subset_expertGraphSet` and
  `openLinearOrderingPolytope_perturbation_stability`),
  `Convex.halfspace_perturbed_interior_mem` (recalled as `lemma11_halfspace_perturbed_interior_mem`),
  and `Convex.halfspace_perturbed_boundary_bound` (recalled as
  `lemma13_halfspace_perturbed_boundary_bound`).
- [`PaperLib/Combinatorics/Enumerative/PlackettLuce.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/PlackettLuce.lean) —
  Plackett–Luce permutation weights, sequential vertex-deletion probabilities, and prefix summation
  identities on `Equiv.Perm (Fin n)`.

## Formalization Notes

The notes below document the implicit mathematical conventions and minor statement repairs of
`arXiv:2311.06840v4` made explicit in the Lean 4 formalization:

1. **Nonempty label set (`[NeZero n]`)**:
   - Theorem 7 (`expertGraphSet_eq_openLinearOrderingPolytope`, `arxiv.tex:330-332`) and Lemma 8
     (`openLinearOrderingPolytope_subset_expertGraphSet`, `arxiv.tex:340`) strictly require
     `[NeZero n]` (i.e., $n \ge 1$). At $n = 0$, `PosSimplex 0` is empty so
     `expertGraphSet 0 = ∅` (`expertGraphSet_zero_eq_empty`), whereas `Equiv.Perm (Fin 0)` has a
     unique element and `openLinearOrderingPolytope 0 = Set.univ`
     (`openLinearOrderingPolytope_zero_eq_univ`), giving
     `expertGraphSet_zero_ne_openLinearOrderingPolytope_zero`. Meanwhile, Lemma 10
     (`expertGraphSet_subset_openLinearOrderingPolytope`, `arxiv.tex:375`) also carries
     `[NeZero n]` for symmetry with Theorem 7 (though `expertGraphSet 0 ⊆ openLinearOrderingPolytope 0`
     holds vacuously since `∅ ⊆ Set.univ`), and `situationalExpertGraph_eq_plackettLuce_LOG`
     derives `NeZero n` automatically from `p : PosSimplex n`.

2. **Closed simplex $\triangle^n$ vs. strictly positive `PosSimplex n` (Definition 4 & Observation 1)**:
   - Definition 4 (`arxiv.tex:305-310`) defines soft rankings $B(y^{(i)}, y^{(j)}) = p_i / (p_i + p_j)$
     for $\vec{p} \in \triangle^{|\mathcal{Y}|}$, while `arxiv.tex:328` embeds $\mathcal{A}$ and
     $\mathcal{B}$ in $\mathbb{R}^{n(n-1)}$ (distinct ordered pairs `OrderedPair n`, $i \neq j$).
   - Literal closed-simplex evaluation (`closedSoftRanking`, `closedSoftRankingGraph`) produces an
     indeterminate $0/0$ ratio whenever two entries vanish (`closedSoftRanking_zero_div_zero_counterexample`
     at $n = 3$ with $\vec{p} = (1, 0, 0)$, lying outside `linearOrderingPolytope 3` under Lean's
     totalized division). Even when $0/0$ is avoided ($p_i + p_j \neq 0$ for all $i \neq j$),
     boundary distributions with a single zero weight yield boundary points with $B(0, 1) = 0$
     outside $\mathrm{Co}(\mathcal{A})$ (`closedSoftRanking_boundary_notMem_openLOP`, refuting
     Lemma 10 on the closed simplex for all $n \ge 2$).
   - Because `aggregateOpinion` uses `PosSimplex n`, the positive-simplex Observation 1 theorems
     (`observation1_backdoorDoProb_eq_aggregateOpinion`,
     `observation1_backdoorATE_eq_aggregateOpinion_sub`) require `∀ t x y, 0 < C t x y`, which
     excludes zero-count tables such as Table 3 (`table2Counts`, whose rows contain `0`). The
     companion closed-simplex Observation 1 theorems
     (`observation1_backdoorDoProb_eq_closedAggregateOpinion`,
     `observation1_backdoorATE_eq_closedAggregateOpinion_sub`, using `closedCondLabelSimplex` and
     `closedAggregateOpinion`) relax strict cell positivity to nonnegative entries with positive row
     totals, covering Table 3 directly.
   - Sharp repairs: `closedSoftRankingGraph_mem_linearOrderingPolytope` proves that every
     $0/0$-free closed-simplex distribution lies in the closed polytope `linearOrderingPolytope n`,
     while restricting soft rankings to strictly positive distributions `PosSimplex n` yields the
     exact open-polytope equivalence (`expertGraphSet_eq_openLinearOrderingPolytope`).

3. **Relative interior (`intrinsicInterior`) vs. upper-triangular `interior`**:
   - In Theorem 7 (`arxiv.tex:330-332`), $\mathrm{Co}(\mathcal{A})$ denotes the open convex hull
     (relative interior `openLinearOrderingPolytope n = intrinsicInterior ℝ (linearOrderingPolytope n)`)
     in the $n(n-1)$-dimensional space `OrderedPair n → ℝ`. Because of skew-symmetry
     $f(i, j) + f(j, i) = 1$, the affine span has dimension $\binom{n}{2}$ and the ambient
     topological interior in `OrderedPair n → ℝ` is empty for $n \ge 2$
     (`interior_linearOrderingPolytope_eq_empty`). Equivalently,
     `isExpertGraph_iff_mem_openUpperLinearOrderingPolytope` characterizes membership via the
     topological `interior` in the full-dimensional upper-triangular chart `UpperPair n → ℝ`.

4. **Theorem 7 closure discrepancy ($\mathrm{Co}(\mathcal{A}) = \overline{\mathrm{Co}}(\mathcal{B})$)**:
   - Theorem 7 (`arxiv.tex:331`) literally states that $\mathrm{Co}(\mathcal{A})$ and
     $\overline{\mathrm{Co}}(\mathcal{B})$ are the same. For every $n \ge 2$,
     `openLinearOrderingPolytope_ne_closure_expertGraphSet` proves that
     `openLinearOrderingPolytope n ≠ closure (expertGraphSet n)` (witnessed by `rankingGraph 1`,
     which lies in the closure but not in the open polytope).
   - Sharp repairs: `expertGraphSet_eq_openLinearOrderingPolytope` proves
     $\mathcal{G} = \mathrm{Co}(\mathcal{A})$ without taking closure on $\mathcal{B}_{\mathrm{pos}}$,
     and `closure_expertGraphSet_eq_linearOrderingPolytope` proves
     $\overline{\mathrm{Co}}(\mathcal{B}_{\mathrm{pos}}) = \overline{\mathrm{Co}}(\mathcal{A})$
     when taking closure on both sides.

5. **Lemma 9 and Appendix A perturbation stability (Lemmas 9, 11, 13)**:
   - Lemma 9 (`arxiv.tex:343-346`) is formalized directly in arbitrary-dimensional Euclidean space
     $\mathbb{R}^m$ as `lemma9_convexHull_approx_subset_closure` without requiring
     full-dimensionality.
   - Appendix A (`arxiv.tex:438-534`, including Lemma 11 `lemma11_halfspace_perturbed_interior_mem`
     and Lemma 13 `lemma13_halfspace_perturbed_boundary_bound`) assumes a full-dimensional
     polytope in its ambient space. For $n \ge 2$ in $\mathbb{R}^{n(n-1)}$, arbitrary off-affine
     perturbations can shift the affine hull off the polytope so interior points leave the closed
     perturbed hull (`offAffine_perturbation_counterexample`), whereas perturbations preserving
     skew-symmetry $f(i, j) + f(j, i) = 1$ preserve membership in the relative interior
     (`openLinearOrderingPolytope_perturbation_stability`, proved via the full-dimensional
     upper-triangular chart `UpperPair n → ℝ`).


## Source & Attribution

- **Title**: Omitted Labels Induce Nontransitive Paradoxes in Causality
- **Authors / Creators**: Bijan Mazaheri, Siddharth Jain, Matthew Cook, Jehoshua Bruck
- **Source e-Print**: `arXiv:2311.06840v4` (<https://arxiv.org/abs/2311.06840>)
- **Copyright**: Copyright © 2023 the author(s)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty Disclaimer**: As provided under Section 5 of CC BY 4.0, the original work and this
  adapted formalization are provided "as-is" without warranties of any kind.
- **Modification Notice**: This repository contains an AI-generated Lean 4 formalization and
  accompanying documentation adapted from the original LaTeX preprint; mathematical definitions,
  statements, and proofs have been translated into formal Lean 4 code.
- **Non-Endorsement**: No endorsement of this formalization by the original authors or by arXiv is
  implied.
