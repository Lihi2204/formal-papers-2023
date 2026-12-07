# Independent Sets in Discrete Tori of Odd Sidelength (`arXiv:2310.02747`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Product-Measure Hypothesis in the Harris / FKG Inequality

- **Source location**: `indepsets_odd_tori.tex` (`arXiv:2310.02747`),
  Section 2, Lemma 2.1 (`\label{lem: FKG}`, lines 294–299).
- **Note**: Lemma 2.1 states that for $k \in \mathbb{N}$ and a probability space
  $(\{0, 1\}^k, \mathcal{F}, \mathbb{P})$, any two decreasing events $A, B \in \mathcal{F}$ with
  respect to the coordinatewise order on $\{0, 1\}^k$ satisfy
  $\mathbb{P}[A \cap B] \ge \mathbb{P}[A]\mathbb{P}[B]$, without stating that $\mathbb{P}$ is a
  product probability measure (as in Harris's inequality) or satisfies the FKG log-supermodularity
  condition (as in the Fortuin–Kasteleyn–Ginibre inequality). For an unrestricted probability
  measure $\mathbb{P}$ on $\{0, 1\}^k$, decreasing events can be negatively correlated: for $k = 2$,
  taking $\mathbb{P} = \frac{1}{2}\delta_{(1, 0)} + \frac{1}{2}\delta_{(0, 1)}$ and the decreasing
  events $A = \{x \in \{0, 1\}^2 \mid x_0 = 0\}$ and $B = \{x \in \{0, 1\}^2 \mid x_1 = 0\}$ gives
  $\mathbb{P}[A \cap B] = 0 < \frac{1}{4} = \mathbb{P}[A]\mathbb{P}[B]$.
- **Lean counterexample**: `Papers.arxiv_2310_02747.exists_measure_not_fkg_decreasing` in
  `Papers/arxiv_2310_02747/Preliminaries.lean` constructs this probability measure and pair of
  decreasing events on `Fin 2 → Bool`.
- **Formalized statement**: `Papers.arxiv_2310_02747.harris_pi_decreasing` (and its `ENNReal` form
  `Papers.arxiv_2310_02747.harris_pi_decreasing_ennreal`) in
  `Papers/arxiv_2310_02747/Preliminaries.lean` proves
  $\mathbb{P}[A \cap B] \ge \mathbb{P}[A]\mathbb{P}[B]$ for any product probability measure
  $\mathbb{P} = \bigotimes_{i=1}^k \mu_i$ (`MeasureTheory.Measure.pi μ`) on `Fin k → Bool` and any
  decreasing events $A, B$ (`IsLowerSet`). In the paper's sole application of Lemma 2.1 (the proof
  of `\label{lem: estimate partition function}`, lines 522–538), $\mathbb{P}$ is the independent
  $p$-biased product measure on $\{0, 1\}^{V(H)}$, so `harris_pi_decreasing` applies directly without
  altering any downstream hypothesis or conclusion.

## Source & Attribution

- **Title**: *Independent Sets in Discrete Tori of Odd Sidelength*
- **Author(s)**: Patrick Arras, Felix Joos
- **Copyright**: Copyright © 2025 Patrick Arras, Felix Joos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.02747 (`arXiv:2310.02747v1`); DOI: https://doi.org/10.1137/24m1703288; *SIAM Journal on Discrete Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, claim, and corollary of `arXiv:2310.02747` is formalized in
`namespace Papers.arxiv_2310_02747` and proved under standard Lean axioms, with zero external
megatheorem axioms and zero conditional conjecture hypotheses on proved theorems. The paper's open
conjecture on the asymptotic number of independent sets in $\mathbb{Z}_5^n$ and $\mathbb{Z}_7^n$ is formalized as the proposition `indepCountFiveSevenConjecture` (with
definitional and $(1 \pm \varepsilon)$ characterizations `indepCountFiveSevenConjecture_def` and
`indepCountFiveSevenConjecture_iff`).

## Mathematical Overview

Let $\mathbb{Z}_m^n = C_m \mathbin{\square} \cdots \mathbin{\square} C_m$ denote the
$n$-dimensional discrete torus of sidelength $m$, modeled as
`discreteTorus m n := SimpleGraph.boxPower n (SimpleGraph.cycleGraph m)` on `Fin n → Fin m`, and
let $|\mathcal{I}(G)|$ denote its Merrifield–Simmons index `G.merrifieldSimmonsIndex` (the total
number of independent sets in $G$). For odd $m = 2\ell + 1 \ge 3$, the paper establishes:

1. **Classification of maximum independent sets**: Every independent set in $\mathbb{Z}_m^n$ has
   size at most $\lfloor m / 2 \rfloor m^{n-1}$, and there are exactly $m \cdot 2^{n-1}$ maximum
   independent sets, parameterized bijectively by `iotaMap` over $\mathbb{Z}_m \times \{\pm 1\}^{n-1}$
   and related transitively by signed coordinate-shift automorphisms of $\mathbb{Z}_m^n$.
2. **Asymptotic lower bounds on $|\mathcal{I}(\mathbb{Z}_m^n)|$**:
   - For $m = 3$ (`discreteTorus_three_indep_lower_bound`):
     $$|\mathcal{I}(\mathbb{Z}_3^n)| \ge (1 - o(1)) \cdot 3 \cdot 2^{n-1} \cdot 2^{3^{n-1}} \exp\!\big((3/2)^{n-1}\big).$$
   - For arbitrary odd $m \ge 3$ (`discreteTorus_odd_indep_lower_bound`):
     $$|\mathcal{I}(\mathbb{Z}_m^n)| \ge 2^{\lfloor m/2 \rfloor m^{n-1}} \exp\!\big((1 - o(1))(m/2)^{n-1}\big).$$
3. **Polymer model and initial cluster expansion terms**: For any independent set $I$ of a finite
   graph $G$, independent sets in $G[\overline{I}]$ correspond bijectively to pairwise compatible
   families of $(2, I)$-linked polymers (`indepComplPolymersEquiv`), yielding
   $|\mathcal{I}(G)| = 2^{|I|} Z_{\mathcal{P}(G, I)}$
   (`merrifieldSimmonsIndex_eq_two_pow_mul_polymerPartitionFunction`). For odd $m \ge 5$ and any
   maximum independent set $I$ of $\mathbb{Z}_m^n$, the first two cluster expansion terms
   $L_1(\mathcal{P}(\mathbb{Z}_m^n, I))$ and $L_2(\mathcal{P}(\mathbb{Z}_m^n, I))$ are evaluated in
   closed form (`clusterExpansionTerm_one_discreteTorus`, `clusterExpansionTerm_two_discreteTorus`),
   motivating the asymptotic conjecture `indepCountFiveSevenConjecture` for $m \in \{5, 7\}$.
4. **Vertex-isoperimetric inequalities across partition classes**: Partitioning $\mathbb{Z}_m^n$
   into the $m$ independent classes $\mathcal{E}_m^n(p) = \{v \mid \sum_i v_i \equiv p \pmod m\}$
   (`classSet m n p`), any subset $A \subseteq \mathcal{E}_m^n(p)$ of density
   $\alpha = |A| / m^{n-1}$ satisfies
   $$|N_{\mathbb{Z}_m^n}(A, \mathcal{E}_m^n(p \pm 1))| \ge |A|\!\left(1 + \frac{1 - \alpha}{\sqrt{\ell^3 m n}}\right)$$
   (`card_relNeighborFinset_classSet_add_ge`, `card_relNeighborFinset_classSet_sub_ge`), with an
   extension to unions of pairwise non-adjacent classes (`card_extNeighborFinset_biUnion_classSet_ge`)
   and an explicit family of independent subsets $A \subseteq \overline{I_0}$ in $\mathbb{Z}_3^n$
   with $|A| / |\overline{I_0}| = 1/3$ and $|N_{\mathbb{Z}_3^n}(A, I_0)| = |A|$
   (`isoperimetry_compl_counterexample`).

## Section-to-Module Mapping

| Paper Section | Module | Key Lean Declarations |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2310_02747/Preliminaries.lean` | `discreteTorus`, `extNeighborFinset`, `relNeighborFinset`, `vertexClass`, `classSet`, `sliceFinset`, `harris_pi_decreasing`, `exists_measure_not_fkg_decreasing` |
| Section 3 (maximum independent sets) | `Papers/arxiv_2310_02747/MaxIndepSets.lean` | `card_indepSet_le_discreteTorus`, `iotaFinset`, `iotaMap`, `indepNum_discreteTorus`, `disjoint_iotaFinset_implies`, `iotaMap_bijective`, `maxIndepCount_discreteTorus`, `exists_torusIso_image_iota_eq`, `card_inter_maxIndep_three_le` |
| Section 3 (counting & probabilistic lemmas) | `Papers/arxiv_2310_02747/ProbabilisticBounds.lean` | `indepSetCount_ge_of_maxDegree_sq_le`, `defect_selection`, `binomial_central_window`, `poisson_central_window`, `estimate_partition_function` |
| Sections 1 & 3 | `Papers/arxiv_2310_02747/LowerBounds.lean` | `discreteTorus_three_indep_lower_bound`, `discreteTorus_three_indep_lower_bound_littleO`, `discreteTorus_odd_indep_lower_bound`, `discreteTorus_odd_indep_lower_bound_littleO` |
| Sections 4.1–4.2 (polymer model & Ursell functions) | `Papers/arxiv_2310_02747/PolymerModel.lean` | `isTwoLinked`, `Polymer`, `Polymer.Compatible`, `polymerPartitionFunction`, `indepComplPolymersEquiv`, `merrifieldSimmonsIndex_eq_two_pow_mul_polymerPartitionFunction`, `ursellFunction`, `PolymerCluster`, `clusterExpansionTerm` |
| Section 4.2 (general $L_1, L_2$ & class weights) | `Papers/arxiv_2310_02747/ClusterExpansionTypes.lean` | `clusterExpansionTerm_one_eq`, `isTwoLinked_pair_iff`, `clusterExpansionTerm_two_eq`, `evenClasses`, `classWeight` |
| Section 4.2 | `Papers/arxiv_2310_02747/ClusterExpansion.lean` | `clusterExpansionTerm_one_discreteTorus`, `clusterExpansionTerm_two_discreteTorus`, `indepCountFiveSevenConjecture` |
| Sections 1 & 5 | `Papers/arxiv_2310_02747/Isoperimetry.lean` | `sliceFinset_relNeighborFinset_classSet_add_card_ge`, `circular_mean_bounds_sub`, `sum_concaveOn_ge_extremal`, `card_relNeighborFinset_classSet_add_ge`, `card_relNeighborFinset_classSet_sub_ge`, `card_extNeighborFinset_biUnion_classSet_ge`, `isoperimetry_compl_counterexample` |
