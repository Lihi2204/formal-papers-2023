# Integral Closure and Normality of Edge Ideals of Some Edge-Weighted Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Shiya Duan, Guangjun Zhu, Yijun Cui, and Jiaxin Li
- **Title**: *Integral closure and normality of edge ideals of some edge-weighted graphs*
- **Source**: `arXiv:2308.06016v1` (*Journal of Algebra and Its Applications*, DOI `10.1142/s0219498826500921`; staged source `main.tex`)

## Source & Attribution

- **Title**: *Integral closure and normality of edge ideals of some edge-weighted graphs*
- **Author(s)**: Shiya Duan, Guangjun Zhu, Yijun Cui, Jiaxin Li
- **Copyright**: Copyright © 2023 Shiya Duan, Guangjun Zhu, Yijun Cui, Jiaxin Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.06016v1 (`arXiv:2308.06016v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete formalization of `arXiv:2308.06016v1` in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`). Every definition, lemma, remark, proposition,
corollary, and theorem in Sections 1–4 of the compiled paper (including the cited background
characterizations of monomial integral closure, Newton polyhedra, linear-programming power
membership, and normality of trivially weighted star, path, and cycle edge ideals) is proved
unconditionally without external megatheorems or open-conjecture hypotheses.

Throughout the formalization, polynomial coefficients are generalized from a field $\mathbb{K}$ to
an arbitrary commutative integral domain `R` (`[CommRing R] [IsDomain R]`), and Section 3 as well
as the star-graph normality theorem are formulated on arbitrary finite vertex types `[Finite V]`.

## Section-to-Module Correspondence

All paper-specific Lean declarations are encapsulated inside `namespace Papers.arxiv_2308_06016`.

| Paper section & item (`main.tex`) | Lean module | Main Lean declarations |
|:--- |:--- |:--- |
| Sections 1–2: Edge-weighted graphs $G_\omega$, trivial vs non-trivial weights, weighted edge ideals $I(G_\omega)$, induced subgraphs, isomorphisms | `Papers/arxiv_2308_06016/Basic.lean` | `SimpleGraph.EdgeWeightedGraph`, `EdgeWeightedGraph.IsTriviallyWeighted`, `EdgeWeightedGraph.IsNonTriviallyWeighted`, `EdgeWeightedGraph.AllEdgesNonTrivial`, `EdgeWeightedGraph.edgeExponent`, `EdgeWeightedGraph.edgeIdeal`, `EdgeWeightedGraph.induce`, `EdgeWeightedGraph.induceAmbient`, `EdgeWeightedGraph.Iso` |
| Section 2, Definition 2.1, Theorem 2.2, Lemma 2.3 | `PaperLib/RingTheory/Filtration/IntegralClosure.lean`, `PaperLib/RingTheory/IntegralClosure/Ideal.lean`, `PaperLib/RingTheory/MvPolynomial/MonomialIntegralClosure.lean`, `Papers/arxiv_2308_06016/Basic.lean` | `Ideal.IsIntegralOverIdeal`, `Ideal.integralClosureIdeal`, `Ideal.IsIntegrallyClosedIdeal`, `Ideal.IsNormalIdeal`, `MvPolynomial.IsMonomialIdeal.integralClosureIdeal_eq_span_pow_mem`, `MvPolynomial.IsMonomialIdeal.integralClosureIdeal_eq_span_ceil_newtonPolyhedron`, `EdgeWeightedGraph.monomial_mem_integralClosureIdeal_edgeIdeal_iff_exists_convex` |
| Section 3, Theorem 3.1 (graphs with at most one non-trivial edge) | `Papers/arxiv_2308_06016/IntegralClosure.lean` | `SimpleGraph.EdgeWeightedGraph.isIntegrallyClosedIdeal_edgeIdeal_of_subsingleton_nonTrivialEdgeSet` |
| Section 3, Lemma 3.2 & Remark 3.3 (induced subgraph permanence) | `Papers/arxiv_2308_06016/IntegralClosure.lean` | `SimpleGraph.EdgeWeightedGraph.isIntegrallyClosedIdeal_edgeIdeal_induce_pow`, `SimpleGraph.EdgeWeightedGraph.isIntegrallyClosedIdeal_edgeIdeal_induceAmbient_pow`, `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_induce`, `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_induceAmbient` |
| Section 3, Lemma 3.4 & Corollary 3.5 (forbidden induced subgraphs) | `Papers/arxiv_2308_06016/IntegralClosure.lean` | `SimpleGraph.twoDisjointEdges`, `SimpleGraph.EdgeWeightedGraph.not_isIntegrallyClosedIdeal_pathGraph_three`, `SimpleGraph.EdgeWeightedGraph.not_isIntegrallyClosedIdeal_twoDisjointEdges`, `SimpleGraph.EdgeWeightedGraph.not_isIntegrallyClosedIdeal_cycleGraph_three`, `SimpleGraph.EdgeWeightedGraph.HasForbiddenInducedSubgraph`, `SimpleGraph.EdgeWeightedGraph.not_isIntegrallyClosedIdeal_of_hasForbiddenInducedSubgraph` |
| Section 3, Theorem 3.6 (integral closure characterization) | `Papers/arxiv_2308_06016/IntegralClosure.lean` | `SimpleGraph.EdgeWeightedGraph.isIntegrallyClosedIdeal_edgeIdeal_iff`, `SimpleGraph.EdgeWeightedGraph.not_hasForbiddenInducedSubgraph_iff_forall_nonTrivial_pair` |
| Section 4, Lemma 4.1 (LP power membership criteria) | `PaperLib/RingTheory/MvPolynomial/MonomialIntegralClosure.lean`, `Papers/arxiv_2308_06016/Basic.lean` | `MvPolynomial.IsMonomialIdeal.monomial_mem_pow_iff_le_maxMonomialPowerCount`, `MvPolynomial.IsMonomialIdeal.monomial_mem_integralClosureIdeal_pow_iff_le_maxRealMonomialPowerCount`, `EdgeWeightedGraph.monomial_mem_edgeIdeal_pow_iff`, `EdgeWeightedGraph.monomial_mem_integralClosureIdeal_edgeIdeal_pow_iff` |
| Section 4, Remark 4.2 (floor-ceiling rounding inequalities) | `Papers/arxiv_2308_06016/PathDivisibility.lean` | `Real.le_natCeil_add_natFloor_of_le_add`, `Real.natCeil_add_natFloor_le_of_add_le`, `Real.mul_natFloor_add_natCeil_le` |
| Section 4, Theorem 4.3 (weighted star graph normality) | `Papers/arxiv_2308_06016/StarNormality.lean` | `SimpleGraph.finStarGraph`, `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_starGraph`, `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_finStarGraph` |
| Section 4, Lemma 4.4, Lemma 4.5, Theorem 4.6 (path-edge divisibility) | `Papers/arxiv_2308_06016/PathDivisibility.lean` | `MvPolynomial.altPrefixSum`, `MvPolynomial.IsPathEdgePack`, `MvPolynomial.exists_prod_pathEdge_dvd_of_system2`, `MvPolynomial.exists_prod_pathEdge_dvd_of_system3`, `MvPolynomial.exists_pathEdgePack_of_pathSystem`, `MvPolynomial.exists_prod_pathEdge_dvd_of_pathSystem` |
| Section 4, Theorem 4.7 (cycles with three non-trivial edges) | `Papers/arxiv_2308_06016/CycleSixNormality.lean` | `SimpleGraph.EdgeWeightedGraph.nonTrivialEdgeSet_ncard_le_three_of_cycleGraph`, `SimpleGraph.EdgeWeightedGraph.eq_six_of_cycleGraph_nonTrivialEdgeSet_ncard_three`, `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_cycleGraph_six_alternating`, `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_cycleGraph_three_nonTrivial` |
| Section 4, Theorem 4.8 (cycles with two non-trivial edges) | `Papers/arxiv_2308_06016/CycleTwoNormality.lean` | `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_cycleGraph_subsingleton_nonTrivialEdgeSet`, `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_cycleGraph_triviallyWeighted`, `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_cycleGraph_two_nonTrivial` |
| Section 4, Theorem 4.9 & Theorem 4.10 (general weighted cycles and paths) | `Papers/arxiv_2308_06016/CyclePathNormality.lean` | `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_cycleGraph`, `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_pathGraph`, `SimpleGraph.EdgeWeightedGraph.witnessCycleSix`, `SimpleGraph.EdgeWeightedGraph.witnessPathFour`, `SimpleGraph.EdgeWeightedGraph.witnessPathThreeNonIC` |

## Formalization Notes

- **Coefficient rings and vertex types**: Polynomial coefficients are generalized from a field $\mathbb{K}$ to an arbitrary commutative integral domain `[CommRing R] [IsDomain R]` (and `[CommSemiring R]` for path-edge monomial divisibility in `PathDivisibility.lean`), and Section 3 as well as star-graph normality are proved on arbitrary finite vertex types `[Finite V]`.
- **Proof boundary in Theorem 4.8 (`n = 3`)**: In the source paper's proof of Theorem 4.8, reducing by symmetry to $\omega_1, \omega_3 \ge 2$ with all other weights $1$ implicitly assumes $n \ge 4$. For $n = 3$, the two non-trivially weighted edges necessarily share a vertex (rotating to $\omega_1, \omega_2 \ge 2$ and $\omega_3 = 1$). The theorem remains valid for $n = 3$, and the formalization handles both $n = 3$ and $n \ge 4$.
- **Proof boundary in Theorem 4.10 (`n < 2`)**: In the source paper's proof of Theorem 4.10, embedding the $n$-vertex path into the $(n + 1)$-cycle implicitly assumes $n \ge 2$ (so that $3 \le n + 1$). For $n < 2$, `SimpleGraph.pathGraph n = ⊥`, so the weighted edge ideal is `⊥` and already normal; the formalization covers all `n : ℕ`.
