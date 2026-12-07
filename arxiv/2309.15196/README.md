# Resolvability and Convexity Properties in the Sierpiński Product of Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) using only the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of the preprint *"Resolvability and convexity properties in the
Sierpiński product of graphs"* (`arXiv:2309.15196v1`) by Michael A. Henning, Sandi Klavžar, and
Ismael G. Yero.

## Formalization Notes

Source paper: Michael A. Henning, Sandi Klavžar, and Ismael G. Yero, *"Resolvability and
convexity properties in the Sierpiński product of graphs"*, `arXiv:2309.15196v1` (2023).

All main theorems of `arXiv:2309.15196v1` — Theorem 2.1, Theorem 2.3, Lemma 2.5, Theorem 2.6,
Theorem 3.1, Lemma 3.2, Theorem 3.3, and Theorem 4.1 — hold as stated (with Lemma 2.5 and
Theorem 4.1 holding even more generally without the non-path and connectedness hypotheses,
respectively). Only one boundary-case convention note arises on the $1$-vertex path $P_1$:

### 1. Metric Dimension of $P_1$ and $(P_1, P_1)$ in Corollary 2.2 and Proposition 2.4

- **Source location**: Section 1.1 (`main.tex:119-123`), Section 2 (`main.tex:167` and
  Corollary 2.2, `main.tex:169-172`), and Section 2.2 (Proposition 2.4, `main.tex:292-306`), in
  `arXiv:2309.15196v1`.
- **Mathematical note**: In Section 1.1 (`main.tex:119-123`), a resolving set of $G$ is defined as
  an ordered subset $S = \{v_1, \ldots, v_k\}$ of vertices such that every two distinct vertices of
  $G$ have different metric $S$-representations. Corollary 2.2 states that for any tree $T$,
  $\dim(T) = 1$ if $T$ is a path and $\dim(T) \ge 2$ if $T$ is not a path, and Proposition 2.4
  states that $\dim_{\mathrm{S}}(T_1, T_2) = 1$ whenever $T_1$ and $T_2$ are both paths
  (explicitly considering $n = 1$ or $m = 1$ at `main.tex:296`).
  Under Slater's convention [29] requiring nonempty reference sets ($S \ne \emptyset$), one has
  $\dim(P_1) = 1$ and $\dim_{\mathrm{S}}(P_1, P_1) = 1$. Under the unrestricted subset convention
  used in `SimpleGraph.IsMetricGenerator` and `SimpleGraph.metricDim` (allowing $S = \emptyset$),
  the $1$-vertex path $P_1 \cong K_1$ has no pair of distinct vertices, so $S = \emptyset$ vacuously
  distinguishes all distinct vertex pairs, yielding $\dim(P_1) = 0$ and
  $\dim_{\mathrm{S}}(P_1, P_1) = 0$. On every graph with at least two vertices (`[Nontrivial V]`),
  the two conventions coincide (`nonemptyMetricDim_eq_metricDim`, `nonemptySierpinskiMetricDim_eq`).
- **Lean witnesses on genuine carriers**:
  - `Papers.arxiv_2309_15196.not_metricDim_pathGraph_one_eq_one` (and
    `SimpleGraph.metricDim_pathGraph_one : (pathGraph 1).metricDim = 0` in
    `PaperLib/Combinatorics/SimpleGraph/TreeMetricDimension.lean`).
  - `Papers.arxiv_2309_15196.sierpinskiMetricDim_pathGraph_one_one : sierpinskiMetricDim (pathGraph 1) (pathGraph 1) = 0`
    (in `Papers/arxiv_2309_15196/TreeLowerBounds.lean`).
  - `Papers.arxiv_2309_15196.nonemptyMetricDim_pathGraph_one_ne_metricDim`
    (`nonemptyMetricDim (pathGraph 1) = 1` vs. `(pathGraph 1).metricDim = 0`, in
    `Papers/arxiv_2309_15196/Defs.lean`).
- **Formalized statements**:
  - **Slater nonempty-resolving-set convention (`nonemptyMetricDim`, `nonemptySierpinskiMetricDim`)**:
    Corollary 2.2 (`Papers.arxiv_2309_15196.nonemptyMetricDim_eq_one_of_isTree_iso_pathGraph`,
    `Papers.arxiv_2309_15196.two_le_nonemptyMetricDim_of_isTree_not_iso_pathGraph`) and
    Proposition 2.4 (`Papers.arxiv_2309_15196.nonemptySierpinskiMetricDim_pathGraph`,
    `Papers.arxiv_2309_15196.nonemptySierpinskiMetricDim_of_iso_pathGraph`) hold 1:1 for all
    nonempty finite path trees including $P_1$ and $(P_1, P_1)$, with no `[Nontrivial]` or
    `2 ≤ n * m` guard.
  - **Unrestricted subset convention (`SimpleGraph.metricDim`, `sierpinskiMetricDim`)**:
    Corollary 2.2 (path clause: `Papers.arxiv_2309_15196.metricDim_eq_one_of_iso_pathGraph`)
    assumes `[Nontrivial V]`, while `Papers.arxiv_2309_15196.two_le_metricDim_of_isTree_not_iso_pathGraph`
    requires no extra hypothesis. Proposition 2.4 (`Papers.arxiv_2309_15196.sierpinskiMetricDim_pathGraph`
    and `Papers.arxiv_2309_15196.sierpinskiMetricDim_of_iso_pathGraph`) assumes `2 ≤ n * m`
    (respectively `[Nontrivial (V₁ × V₂)]`).

## Source & Attribution

- **Title**: *Resolvability and convexity properties in the Sierpiński product of graphs*
- **Authors / Creators**: Michael A. Henning, Sandi Klavžar, and Ismael G. Yero
- **Copyright**: Copyright © 2023 Michael A. Henning, Sandi Klavžar, and Ismael G. Yero (retained
  under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2309.15196> (`arXiv:2309.15196v1`, September 26, 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source preprint and adapted material are provided without
  warranties of any kind (see Section 5 of the CC BY 4.0 license at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2309_15196/*.lean`) and
  `README.md` are an AI-generated adaptation translating and formalizing the mathematical
  definitions, theorems, and proofs of the source preprint into Lean 4. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

- **Exact formalized version**: `arXiv:2309.15196v1` (verified against the complete `main.tex`
  source).
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`). No external
  axiomatic pillars or unproven conjecture hypotheses are assumed.
- **Coverage**: All formalizable definitions, theorems, propositions, lemmas, and corollaries of
  `arXiv:2309.15196v1` across Sections 1–4 are formalized on canonical `SimpleGraph` carriers under
  `namespace Papers.arxiv_2309_15196` (Section 5 poses open problems in prose without formal
  theorems).
- **Convention note**: Lemma 2.5 and Theorem 4.1 are proved in strictly greater generality (for
  arbitrary trees including paths in Lemma 2.5, and without requiring connectedness in Theorem 4.1,
  alongside explicit connected specializations). For Corollary 2.2 and Proposition 2.4, both
  Slater's nonempty-resolving-set convention (`nonemptyMetricDim`, `nonemptySierpinskiMetricDim`,
  holding unconditionally for all finite trees and paths including $P_1$ and $(P_1, P_1)$) and the
  unrestricted subset convention (`SimpleGraph.metricDim`, `sierpinskiMetricDim`, where
  $\dim(P_1) = 0$ and $\dim_{\mathrm{S}}(P_1, P_1) = 0$) are formalized (see
  `## Formalization Notes`).

## Section-to-Module Mapping

| Paper Section | Source Results / Objects | Lean Module | Key Declarations (`Papers.arxiv_2309_15196.*`) |
|:--- |:--- |:--- |:--- |
| Section 1 (Sections 1.1–1.2) | `G ⊗_f H`, `gH`, `dim_S`, `Dim_S` | `Papers/arxiv_2309_15196/Defs.lean`, `MetricProperties.lean` | `sierpinskiProd`, `sierpinskiLayer`, `edist_sierpinskiProd_same_fst`, `isTree_sierpinskiProd`, `sierpinskiMetricDim`, `nonemptyMetricDim`, `nonemptySierpinskiMetricDim`, `upperSierpinskiMetricDim` |
| Section 2 (Section 2.1, upper bounds) | Theorem 2.1, Corollary 2.2, Theorem 2.3 | `Papers/arxiv_2309_15196/UpperTrees.lean` | `metricDim_eq_of_isTree_not_iso_pathGraph`, `nonemptyMetricDim_eq_one_of_isTree_iso_pathGraph`, `metricDim_eq_one_of_iso_pathGraph`, `upperSierpinskiMetricDim_of_isTree` |
| Section 2 (Section 2.2, lower bounds & paths) | Proposition 2.4, Lemma 2.5, Theorem 2.6 | `Papers/arxiv_2309_15196/TreeLowerBounds.lean`, `PathTreeExact.lean` | `nonemptySierpinskiMetricDim_pathGraph`, `sierpinskiMetricDim_pathGraph`, `sum_max_metricDim_sub_degree_le_sierpinskiMetricDim`, `sierpinskiMetricDim_pathGraph_of_isTree` |
| Section 3 | Theorem 3.1, Lemma 3.2, Theorem 3.3 | `Papers/arxiv_2309_15196/TriangleCrown.lean`, `CycleProducts.lean` | `triangleCrownGraph`, `metricDim_triangleCrownGraph`, `upperSierpinskiMetricDim_cycleGraph_three`, `sierpinskiProdCycleThreeIsoTriangleCrown`, `sierpinskiMetricDim_cycleGraph_three` |
| Section 4 | Theorem 4.1 | `Papers/arxiv_2309_15196/Convexity.lean` | `isConvex_sierpinskiLayer`, `edist_sierpinskiLayer_coe`, `exists_walk_sierpinskiLayer_of_isGeodesic`, `sierpinskiLayer_connected_and_isConvex` |

Reusable infrastructure developed alongside this formalization lives in
`PaperLib/Combinatorics/SimpleGraph/TreeMetricDimension.lean` (twin symmetry and degree lower
bounds, path/cycle metric dimensions, terminal leaves, exterior branch vertices, and the
Harary–Melter / Slater tree metric dimension theorem) and
`PaperLib/Combinatorics/SimpleGraph/ConvexSubgraph.lean` (geodesic-walk and walk-shortening
criteria, preconnectivity transfer, metric-interval characterizations, complete-lattice closure,
and tree subtree characterizations for geodesically convex subgraphs and vertex sets).

## Verification

From the package root:

```bash
lake build --no-ansi -q
lake exe runLinter --no-build Papers.arxiv_2309_15196.Defs Papers.arxiv_2309_15196.MetricProperties Papers.arxiv_2309_15196.UpperTrees Papers.arxiv_2309_15196.TreeLowerBounds Papers.arxiv_2309_15196.PathTreeExact Papers.arxiv_2309_15196.TriangleCrown Papers.arxiv_2309_15196.CycleProducts Papers.arxiv_2309_15196.Convexity
lake exe axioms --module Papers.arxiv_2309_15196.UpperTrees
lake exe module-system Papers.arxiv_2309_15196.Defs Papers.arxiv_2309_15196.MetricProperties Papers.arxiv_2309_15196.UpperTrees Papers.arxiv_2309_15196.TreeLowerBounds Papers.arxiv_2309_15196.PathTreeExact Papers.arxiv_2309_15196.TriangleCrown Papers.arxiv_2309_15196.CycleProducts Papers.arxiv_2309_15196.Convexity
```
