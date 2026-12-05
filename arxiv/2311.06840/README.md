# Omitted Labels Induce Nontransitive Paradoxes in Causality (`arXiv:2311.06840v4`)

Lean 4 formalization of **Omitted Labels Induce Nontransitive Paradoxes in Causality** by
**Bijan Mazaheri**, **Siddharth Jain**, **Matthew Cook**, and **Jehoshua Bruck**
(`arXiv:2311.06840v4`).

## Scope

- **Status**: Complete formalization of the main definitions, equivalence theorem (Theorem 7),
  supporting lemmas (Lemmas 8, 9, 10, 11), causal and covariate-shift paradoxes (Sections 2 and 4.1,
  Table 3, Equation (2)), 3-cycle curl bound (Section 5), and Appendix B DAG-faithful witness
  (Table 4) in `arXiv:2311.06840v4`, verified under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2311_06840.lean`](Papers/arxiv_2311_06840/) — Top-level public export module.
- [`Papers/arxiv_2311_06840/Defs.lean`](Papers/arxiv_2311_06840/Defs.lean) — Core definitions for ordered and upper-triangular
  pairwise graphs (`OrderedPair`, `UpperPair`), categorical simplex distributions (`PosSimplex`),
  situational opinions, aggregate expert graphs (`expertGraph`, `expertGraphSet`), ranking graphs
  (`rankingGraph`), linear ordering graphs (`linearOrderingGraph`), and the open linear ordering
  polytope (`openLinearOrderingPolytope`, `openUpperLinearOrderingPolytope`) corresponding to
  Section 4.2 (Definitions 1–6).
- [`Papers/arxiv_2311_06840/Equivalence.lean`](Papers/arxiv_2311_06840/Equivalence.lean) — Almost-tournament approximation
  (`almost_tournament_of_ranking`), full-dimensionality of the upper linear ordering polytope
  (`upperRankingGraph_affineSpan_eq_top`), inclusion of the open linear ordering polytope in the
  expert graph set (`openLinearOrderingPolytope_subset_expertGraphSet`, Lemma 8 in Section 4.3),
  Plackett–Luce prefix decomposition of situational expert graphs
  (`situationalExpertGraph_eq_plackettLuce_LOG`, `expertGraphSet_subset_openLinearOrderingPolytope`,
  Lemma 10 in Section 4.4), equality of the expert graph set and the open linear ordering polytope
  (`expertGraphSet_eq_openLinearOrderingPolytope` and
  `isExpertGraph_iff_mem_openUpperLinearOrderingPolytope`, Theorem 7 in Section 4.2), and
  decomposition witnesses (`fig1_situational_EG_decomp_witness`,
  `fig2_situational_LOG_decomp_witness`, `fig3_eg_to_lop_decomp_witness` for Figures 2–3).
- [`Papers/arxiv_2311_06840/CausalParadox.lean`](Papers/arxiv_2311_06840/CausalParadox.lean) — Covariate re-weighting
  paradox (`table1_covariateReweighted_cycle`, `table1_truePairwisePrevalence_half`), equivalence
  of backdoor do-interventions and inverse propensity weighting (`ipwDoProb_eq_backdoorDoProb`,
  `ipwATE_eq_backdoorATE`, Section 2), cyclic causal ATE paradox (`table2_backdoor_cycle`,
  `table2_ipw_cycle`, Section 4.1, Table 3, Equation (2)), the 3-cycle curl bound `≤ 2`
  (`linearOrderingPolytope_three_cycle_le_two`,
  `three_fourths_cycle_notMem_linearOrderingPolytope`, Section 5), and the Markov-faithful
  perturbed causal table (`perturbedWitness_faithful_to_DAG`, `perturbedWitness_ate_cycle`,
  Appendix B, Table 4).

### Shared `PaperLib` Prerequisites

- [`PaperLib/Geometry/Convex/PolytopePerturbation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Convex/PolytopePerturbation.lean) —
  Polytope vertex-perturbation stability lemmas corresponding to Appendix A:
  `Convex.exists_forall_norm_sub_lt_mem_interior_convexHull` (Lemma 9, invoked in
  `openLinearOrderingPolytope_subset_expertGraphSet`) and `Convex.halfspace_perturbed_interior_mem`
  (Lemma 11). (Lemma 13 is an intermediate Cauchy–Schwarz boundary-shift step inside Appendix A's
  proof of Lemma 11 and is not separately exported.)
- [`PaperLib/Combinatorics/Enumerative/PlackettLuce.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/PlackettLuce.lean) —
  Plackett–Luce permutation weights, sequential vertex-deletion probabilities, and prefix summation
  identities on `Equiv.Perm (Fin n)`.

## Formalization Notes

The notes below document the implicit mathematical conventions of `arXiv:2311.06840v4` made
explicit in the Lean 4 formalization:

1. **Nonempty label set (`[NeZero n]`)**:
   - Theorem 7 (`expertGraphSet_eq_openLinearOrderingPolytope`), Lemma 8
     (`openLinearOrderingPolytope_subset_expertGraphSet`), and Lemma 10
     (`expertGraphSet_subset_openLinearOrderingPolytope`) assume `[NeZero n]` (i.e., $n \ge 1$).
     At $n = 0$, `PosSimplex 0` is empty so `expertGraphSet 0 = ∅`, whereas `Equiv.Perm (Fin 0)`
     has a unique element and `openLinearOrderingPolytope 0` is nonempty.

2. **Strict positivity (`PosSimplex n`) and irreflexive edge domain (`OrderedPair n`)**:
   - Definition 4 in Section 4.2 defines soft rankings $B(y^{(i)}, y^{(j)}) = p_i / (p_i + p_j)$
     for $\vec{p} \in \triangle^{|\mathcal{Y}|}$ on $\mathcal{Y} \times \mathcal{Y}$. To avoid
     indeterminate $0/0$ ratios and boundary degeneracies, the formalization restricts $\vec{p}$ to
     strictly positive distributions (`PosSimplex n`, with $p_i > 0$ for all $i$) and indexes
     edges by distinct ordered pairs `OrderedPair n` ($i \neq j$), matching the
     $n(n-1)$-dimensional vector space used in Theorem 7.

3. **Relative interior (`intrinsicInterior`) vs. upper-triangular `interior`**:
   - In Theorem 7 (Section 4.2), $\mathrm{Co}(\mathcal{A})$ denotes the open convex hull
     (relative interior, formalized as `intrinsicInterior ℝ (linearOrderingPolytope n)`) in the
     $n(n-1)$-dimensional space `OrderedPair n → ℝ`, where the affine span has dimension
     $\binom{n}{2}$ due to the skew-symmetry $f(i, j) + f(j, i) = 1$. Equivalently,
     `isExpertGraph_iff_mem_openUpperLinearOrderingPolytope` characterizes membership via the
     topological `interior` in the full-dimensional upper-triangular coordinate chart
     `UpperPair n → ℝ`.

4. **Finite convex combinations (`expertGraphSet`) vs. closure notation $\overline{\mathrm{Co}}(\mathcal{B})$**:
   - Theorem 7 states that $\mathrm{Co}(\mathcal{A})$ and $\overline{\mathrm{Co}}(\mathcal{B})$
     are the same. In the formalization, `expertGraphSet n` is defined as the set of finite convex
     combinations of strictly positive situational expert graphs (without taking topological
     closure), and `expertGraphSet_eq_openLinearOrderingPolytope` proves that this set already
     equals the relative interior `openLinearOrderingPolytope n`.

5. **Appendix A perturbation lemmas (Lemmas 9, 11, 13)**:
   - Lemma 9 (`Convex.exists_forall_norm_sub_lt_mem_interior_convexHull`) and Lemma 11
     (`Convex.halfspace_perturbed_interior_mem`) in `PaperLib.Geometry.Convex.PolytopePerturbation`
     are formulated using the topological `interior` of full-dimensional polytopes (applied in
     `Equivalence.lean` on the upper-triangular chart `upperLinearOrderingPolytope n`, rather than
     under off-affine perturbations of a degenerate ambient polytope). Lemma 13 is an intermediate
     Cauchy–Schwarz boundary-shift step within Appendix A's proof of Lemma 11 and is not
     separately exported.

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
