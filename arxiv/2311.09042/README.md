# Formalization of `arXiv:2311.09042v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A necessary and sufficient condition for the existence of a properly coloured $f$-factor in an edge-coloured graph* (`arXiv:2311.09042v1`) in `namespace Papers.arxiv_2311_09042`, built on `Mathlib`, `TauCeti`, and `PaperLib`.

## Formalization Notes

All line numbers and section/theorem numbers refer to the compiled text of `main.tex` (`arXiv:2311.09042v1`, lines 1–1072).

### 1. Theorem C (`main.tex:236-242`)

- **Source statement**: `main.tex:240` prints Tutte's classical degree-sum condition as
  $$
    \sum_{u \in S} f(u) - \sum_{u \in T} \bigl(f(u) + d_S(u)\bigr) \ge h(S, T),
  $$
  omitting the positive term $+\sum_{u \in T} d_G(u)$ from Tutte (1952).
- **Discrepancy witness**: `Papers.arxiv_2311_09042.theoremC_paper_formula_counterexample` (`TutteComparison.lean`) constructs the connected graph $G = K_2$ (`⊤ : SimpleGraph (Fin 2)`), $f \equiv 1$, $S = \emptyset$, and $T = V(K_2)$. Here $G$ is its own $1$-factor (`HasFFactor G f`), yet the printed inequality evaluates to $-2 < 0 = h(\emptyset, V(K_2))$.
- **Formalized sharp statement**: `hasFFactor_iff_tutte_classical` (in `ℕ`) and `hasFFactor_iff_tutte_classical_int` (in `ℤ`) in `TutteComparison.lean` restore $+\sum_{u \in T} d_G(u)$:
  $$
    h(S, T) + \sum_{u \in T} \bigl(f(u) + d_S(u)\bigr) \le \sum_{u \in S} f(u) + \sum_{u \in T} d_G(u).
  $$

### 2. Section 2.3 Alternative Statement / Theorem 4 (`main.tex:651-720`, `main.tex:659-685`)

- **Source statement**: Section 2.3 defines $G_{\mathcal{S}}$ (`main.tex:659-665`) by modifying vertices in $S \cup T \cup W$ while retaining every vertex $y \notin S \cup T \cup W$ as a vertex of $G_{\mathcal{S}}$, uses $|A|$ in `main.tex:664, 682, 696`, and claims `odd(G_f^c - X_{\mathcal{S}}) = h(\mathcal{S}) + \sum_{u \in S} (d^c(u) - f(u))`.
- **Discrepancy witness**: `Papers.arxiv_2311_09042.theorem3_paper_formula_counterexample` (`AlternativeStatement.lean`) constructs the rainbow triangle $K_3$ with $f \equiv 2$ and $\mathcal{S} = (\emptyset, \emptyset, \emptyset)$. The graph $K_3$ itself is a properly coloured $2$-factor and satisfies $f(u) \le d^c(u)$ everywhere, yet `paperSplitGraph G c f 𝒮` is isomorphic to $K_3$ and has `paperOddCount G c f 𝒮 = 1 > 0`.
- **Additional boundary adjustments required for `odd(G_f^c - X_{\mathcal{S}}) = h^*(\mathcal{S}) + \sum_{u \in S} (d^c(u) - f(u))`**:
  1. For $v \notin S \cup T \cup W$, the cluster $S_v \cup T_v$ in $G_f^c - X_{\mathcal{S}}$ contracts to a single vertex only when it is connected (and has parity $1$ only when $d^c(v) - f(v)$ is even, i.e., when $|S_v \cup T_v| = 2 d^c(v) - f(v)$ is odd, matching $f(v) \equiv 0 \pmod{2}$); rather than unsplit singletons for every $v \notin S \cup T \cup W$, the parity-preserving contraction matches the $c$-split/twin construction with $|S_v \cup T_v|$ parity (`AlternativeStatement.lean`).
  2. When $v \in T^A$ has $f(v) = d^c(v)$, $T_v = \emptyset$ in $G_f^c$, so $S_v \setminus \{v_i \mid i \in A\}$ splits into isolated vertices rather than remaining joined via $T_v$.
  3. The cardinality $|A|$ in `main.tex:664, 682, 696` must be $|A \cap E^c(v)|$ (`activeColors`), since $A$ may contain colours not incident to $v$.
  4. When $v \in W^A$ satisfies $E^c(v) \subseteq A$, deleting all $S_v$-edges leaves $d^c(v) - f(v)$ isolated vertices in $T_v$ rather than a single twinned vertex.
- **Formalized sharp statement**: `splitTwinGraph`, `splitTwinOddCount`, `oddCompCount_paletteSystem_eq_splitTwinOddCount`, and `hasProperlyColoredFFactor_iff_forall_splitTwin` in `AlternativeStatement.lean`.

### 3. Section 3 Canonical Kneser Colouring Formula (`main.tex:1004-1006`)

- **Source statement**: While `main.tex:934-936` correctly defines $c^*(AB)$ as the unique element of $[2r - 1] \setminus (A \cup B)$, `main.tex:1004-1006` prints $c(x_i^X x_i^Y)$ and $c(\bar{x}_i^X \bar{x}_i^Y)$ as the unique element of $[2r - 1] \setminus (X \cap Y)$.
- **Discrepancy witness**: `Papers.arxiv_2311_09042.kneser_inter_complement_card_eq` (`DistanceFactorNP.lean`) proves that for every $r \ge 2$ and every edge $XY$ of $KG(2r - 1, r - 1)$ (so $X \cap Y = \emptyset$), $|[2r - 1] \setminus (X \cap Y)| = 2r - 1 \ge 3$, whereas `card_univ_sdiff_union_eq_one` (`KneserCanonicalColoring.lean`) proves $|[2r - 1] \setminus (X \cup Y)| = 1$.
- **Formalized construction**: `kneserCanonicalColoring` (`KneserCanonicalColoring.lean`) and `barGHColoring` (`DistanceFactorGadget.lean`) use the intended unique element of $[2r - 1] \setminus (X \cup Y)$.

### Formalization Scope Note

- In Sections 1 and 2 (`main.tex:204-205, 313-320, 675-685`), the auxiliary graph $G_f^c$ exists only under the standing feasibility condition $f(v) \le d^c(v)$ for every $v \in V(G)$. Both `hasProperlyColoredFFactor_iff_forall_paletteSystem` (Theorem 1) and `hasProperlyColoredFFactor_iff_forall_splitTwin` (amended Theorem 4) express this explicitly via `(∀ u, f u ≤ colorDegree G c u)`.

## Source & Attribution

- **Title**: *A necessary and sufficient condition for the existence of a properly coloured $f$-factor in an edge-coloured graph*
- **Author(s)**: Roman Čada, Michitaka Furuya, Kenji Kimura, Kenta Ozeki, Christopher Purcell, Takamasa Yashima
- **Copyright**: Copyright © 2023 Roman Čada, Michitaka Furuya, Kenji Kimura, Kenta Ozeki, Christopher Purcell, Takamasa Yashima (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.09042 (`arXiv:2311.09042v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled theorem, claim, lemma, problem, and diagram witness in `main.tex` (`arXiv:2311.09042v1`, lines 1–1072) is formalized and proved with zero `sorry`s under **standard Lean axioms** only (`propext`, `Classical.choice`, `Quot.sound`), with zero imported external megatheorems and zero open-conjecture hypotheses.
- Three mathematical discrepancies discovered in `arXiv:2311.09042v1` (Theorem C in `main.tex:240`, the alternative split-twin construction in `main.tex:659-685`, and the Kneser complement formula in `main.tex:1004-1006`) are proved false as printed via compiling counterexamples and replaced by sharp repaired equivalences; see `## Formalization Notes`.
- Complexity results (`HypergraphOneInThree`, `RainbowFactorNP`, `DistanceFactorNP`) establish unconditional `InNP`, polynomial-time reductions from `threeSATLanguage`, and unconditional `IsNPComplete` memberships (together with $\mathrm{P} = \mathrm{NP}$ collapse corollaries) using `PaperLib.Computability.Complexity`.

## Module Map & Source Correspondence

| Module | Source correspondence (`main.tex`) | Key declarations (`Papers.arxiv_2311_09042.*`) |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2311_09042/Defs.lean) | §1 (Introduction, Figures 1–2) | `IsFFactor`, `IsProperlyColoredFFactor`, `colorDegree`, `colorFactorGraph`, `hasProperlyColoredFFactor_iff_exists_isPerfectMatching`, `PaletteSystem` |
| [`FactorVariants.lean`](Papers/arxiv_2311_09042/FactorVariants.lean) | §1, §3, Figure 1 | `IsRainbowComponentFFactor`, `IsDistanceEdgeColoring`, `isDistanceEdgeColoring_iff_coloring_lineGraph_graphPower`, `IsDistanceColoredFFactor`, `IsOneInThreeColoring`, `exists_hasProperlyColoredFFactor_witness` |
| [`OddComponents.lean`](Papers/arxiv_2311_09042/OddComponents.lean) | §1 (Theorem A) & §2.1 | `delGraph`, `oddCompCount`, `tutte_oneFactor_iff_oddCompCount_le`, `oddCompCount_sdiff_of_neighbors_subset`, `oddCompCount_bipartite_bridge`, `oddCompCount_union_ge_of_single_bridge` |
| [`OddComponentBounds.lean`](Papers/arxiv_2311_09042/OddComponentBounds.lean) | §2.2 (Lemma 2 helpers) | `oddCompCount_insert_le_add_one`, `oddCompCount_sdiff_finset_le_add`, `oddCompCount_hub_bridge` |
| [`MainTheorem.lean`](Papers/arxiv_2311_09042/MainTheorem.lean) | §2.1 (Claims 2.1–2.2, Theorem 1) | `exists_isTutteViolator_isXTNormalized`, `exists_isTutteViolator_isXSWNormalized`, `hasProperlyColoredFFactor_iff_forall_paletteSystem` |
| [`TutteBlowup.lean`](Papers/arxiv_2311_09042/TutteBlowup.lean) | §1 (Theorem B) & §2.2 (Lemma 2, Theorem 3) | `tutteFactorGraph`, `satisfiesTutteC1_iff_satisfiesColorC2`, `tutte_fFactor_of_mainTheorem`, `hasFFactor_iff_satisfiesTutteC1` |
| [`TutteComparison.lean`](Papers/arxiv_2311_09042/TutteComparison.lean) | §1 (Theorem C) | `theoremC_paper_formula_counterexample`, `hasFFactor_iff_tutte_classical`, `hasFFactor_iff_tutte_classical_int` |
| [`AlternativeStatement.lean`](Papers/arxiv_2311_09042/AlternativeStatement.lean) | §2.3 (Alternative Statement, Theorem 4) | `theorem3_paper_formula_counterexample`, `splitTwinGraph`, `splitTwinOddCount`, `oddCompCount_paletteSystem_eq_splitTwinOddCount`, `hasProperlyColoredFFactor_iff_forall_splitTwin` |
| [`HypergraphOneInThreeBase.lean`](Papers/arxiv_2311_09042/HypergraphOneInThreeBase.lean) | §3 (Problem 2: `h-1-in-3-col`, Figure 3) | `tripartiteHypergraph`, `not_hasOneInThreeColoring_complete_fin4`, `baseSatHypergraph` |
| [`HypergraphOneInThreeGadgets.lean`](Papers/arxiv_2311_09042/HypergraphOneInThreeGadgets.lean) | §3 (`k`-regular `3`-SAT booster) | `boostedSatHypergraph`, `boostedSatHypergraph_degree`, `boostedSatHypergraph_hasOneInThreeColoring_iff` |
| [`HypergraphOneInThree.lean`](Papers/arxiv_2311_09042/HypergraphOneInThree.lean) | §3 Problem 2 (`h-1-in-3-col`) | `FinHypergraph3`, `hypergraphOneInThreeLanguage`, `kRegularHypergraphOneInThreeLanguage`, `isNPComplete_kRegularHypergraphOneInThreeLanguage`, `isNPComplete_hypergraphOneInThreeLanguage` |
| [`RainbowFactorGadget.lean`](Papers/arxiv_2311_09042/RainbowFactorGadget.lean) | §3 (Figure 3, Theorem 5 & `d ≥ 3`) | `ghGraph`, `ghColoring`, `hasRainbowComponentFFactor_ghGraph_iff`, `hasDistanceColoredFFactor_ghGraph_iff_hasOneInThreeColoring`, `not_hasRainbowComponentFFactor_ghGraph_complete_three_fin_four` |
| [`EdgeColoredGraphPoly.lean`](Papers/arxiv_2311_09042/EdgeColoredGraphPoly.lean) | §3 polytime graph/subgraph ops | `FinEdgeColoredGraph`, `FinFactorInput`, `encodeFinEdgeColoredGraph`, `bitsToSubgraph`, `reachIter`, `computableInPolyTime_mkFinEdgeColoredGraph` |
| [`FinFactorDegreePoly.lean`](Papers/arxiv_2311_09042/FinFactorDegreePoly.lean) | §3 Problem 1 binary degree check | `degreeMatchBin`, `computableInPolyTime_degreeMatchBin`, `degreeMatchBin_iff` |
| [`HypergraphIncidencePoly.lean`](Papers/arxiv_2311_09042/HypergraphIncidencePoly.lean) | §3 canonical incidence indexing | `finEdgeEquiv`, `finIncOrd`, `finNumEdges`, `finIncMatch`, `computableInPolyTime_finIncMatch` |
| [`RainbowFactorNP.lean`](Papers/arxiv_2311_09042/RainbowFactorNP.lean) | §3 (Problems 1 & 3, Theorem 5) | `rainbowComponentFactorLanguage`, `rainbowComponentRFactorLanguage`, `finHypergraphToGHGraph`, `isNPComplete_rainbowComponentRFactorLanguage`, `isNPComplete_rainbowComponentFactorLanguage`, `inP_rainbowComponentRFactorLanguage_iff_eq` |
| [`KneserCanonicalColoring.lean`](Papers/arxiv_2311_09042/KneserCanonicalColoring.lean) | §3 (`KG(2r-1, r-1)` & Figure 4) | `kneserCanonicalColoring`, `degree_kneserGraph_two_mul_sub_one`, `connected_kneserGraph_two_mul_sub_one`, `isDistanceEdgeColoring_two_kneserCanonicalColoring`, `petersen_isDistanceColoredFFactor` |
| [`DistanceFactorGadget.lean`](Papers/arxiv_2311_09042/DistanceFactorGadget.lean) | §3 (Figure 5, $\bar{G}_H^c$) | `BarGHVert`, `barGHGraph`, `barGHColoring`, `barGHFactor`, `hasDistanceColoredFFactor_barGHGraph_iff` |
| [`DistanceFactorPoly.lean`](Papers/arxiv_2311_09042/DistanceFactorPoly.lean) | §3 Problem 4 & `d ≥ 3` reduction | `distanceColoredRFactorLanguage`, `distanceColoredTwoRFactorLinearPaletteLanguage`, `graphPower_lineGraph_adj_iff_walk`, `distanceColoredRFactorLanguage_inNP`, `polyTimeManyOneReducible_kRegular_distanceColoredRFactor_ge_three` |
| [`DistanceFactorNP.lean`](Papers/arxiv_2311_09042/DistanceFactorNP.lean) | §3 (Theorem 6: `d, r ≥ 2`, & formalization note) | `finHypergraphToBarGHGraph`, `computableInPolyTime_finHypergraphToBarGHGraph`, `isNPComplete_distanceColoredTwoRFactorLinearPaletteLanguage`, `isNPComplete_distanceColoredRFactorLanguage`, `petersen_mem_distanceColoredTwoRFactorLinearPaletteLanguage`, `kneser_inter_complement_card_eq` |
