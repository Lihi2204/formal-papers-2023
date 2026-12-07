# The $L^1$-Liouville Property on Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrea Adriani and Alberto G. Setti, *The $L^1$-Liouville property on
graphs*, `arXiv:2305.01300v1` (published in *Journal of Fourier Analysis and Applications*,
DOI `10.1007/s00041-023-10025-3`).

## Source & Attribution

- **Title**: *The $L^1$-Liouville property on graphs*
- **Author(s)**: Andrea Adriani, Alberto G. Setti
- **Copyright**: Copyright © 2023 Andrea Adriani, Alberto G. Setti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.01300 (`arXiv:2305.01300v1`); DOI: https://doi.org/10.1007/s00041-023-10025-3; Journal of Fourier Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

Every compiled definition, theorem, corollary, and concrete example in `main.tex`
is formalized inside `namespace Papers.arxiv_2305_01300`, built on canonical weighted-graph
carriers (`normWeightedDegree`, `weightedFormalLaplacian`, `dirichletHeatKernel`,
`minimalHeatKernel`, `pathWeight`) and reusable heat-kernel, Green-kernel, and
stochastic-completeness foundations in `PaperLib/Combinatorics/WeightedGraph/`.

### Reusable Library Foundations (`PaperLib/Combinatorics/WeightedGraph/`)

- `PaperLib.Combinatorics.WeightedGraph.FiniteHeatKernel`: finite-domain comparison and
  minimum principles (`ExitsFinset`), uniformized Markov matrix representation of the canonical
  `dirichletHeatKernel`, closed-component conservation, and uniform Lipschitz regularity bounds.
- `PaperLib.Combinatorics.WeightedGraph.DomainHeatKernel`: monotone exhaustion limits for
  general-domain `domainHeatKernel`, identification with canonical `minimalHeatKernel` on
  `Set.univ`, measurability, heat equation $\partial_t p_t + \Delta p_t = 0$, and
  `WeightedGraph.IsStochasticallyComplete`.
- `PaperLib.Combinatorics.WeightedGraph.StochasticCompleteness`: weak Omori–Yau maximum
  principle (`WeightedGraph.HasWeakOmoriYau`), Khas'minskii / Huang TFAE characterization of
  stochastic completeness, stochastic completeness of canonical `pathWeight`, and the explosive
  model `natExplosiveWeight`.
- `PaperLib.Combinatorics.WeightedGraph.GreenKernel`: finite-domain and global Dirichlet/full
  Green kernels, transience (`WeightedGraph.IsNonParabolic`), conformal invariance, Poisson
  equation, parabolicity implying stochastic completeness, and finite/infinite mean exit times.

### Paper Modules (`Papers/arxiv_2305_01300/`)

- `Papers.arxiv_2305_01300.Defs` — Subgraph interior/boundary/closure, complement components,
  and the $L^1$-Liouville (`IsL1Liouville`, Definition 3.1) and Dirichlet $L^1$-Liouville
  (`IsDirichletL1Liouville`, Definition 5.1) properties.
- `Papers.arxiv_2305_01300.SphericalGeometry` — Combinatorial balls and spheres, sphere/ball
  measures, inner/outer curvatures $k_\pm$, sphere boundary flux $\partial B(r)$, model graphs
  (`IsModelGraph`), antitrees (`IsAntitree`, `HasNoSphereEdges`), and stronger/weaker curvature
  growth predicates (Definition 4.1).
- `Papers.arxiv_2305_01300.Liouville` — Weak and strong minimum principles, Green kernel
  characterization of the $L^1$-Liouville property (Theorem 3.2), and
  stochastic completeness implying the $L^1$-Liouville property (Corollary 3.3).
- `Papers.arxiv_2305_01300.ModelGraphs` — Explicit Green kernel (Eq. (1)) and mean exit time on model
  graphs, stochastic completeness series criterion (Theorem 3.4),
  equivalence of $L^1$-Liouville and stochastic completeness on model graphs (Theorem 3.5), and
  the glued conformal stochastically incomplete $L^1$-Liouville graph (Example 3.6).
- `Papers.arxiv_2305_01300.Antitrees` — Antitree spherical formulas, one-endedness, cubic
  antitree, and the one-ended stochastically incomplete $L^1$-Liouville conformal antitree
  (Definition 3.7, Remark 3.8, and Example 3.9).
- `Papers.arxiv_2305_01300.ComparisonTheorems` — Curvature comparison with volume control
  (Theorem 4.2), finite-ball mean exit times $E_r$ and global dichotomy,
  curvature comparison for stochastic completeness (Theorem 4.5, proved
  directly rather than axiomatized), and mean-exit-time $L^1$-Liouville comparisons (Theorem 4.6
  and Remark 4.7).
- `Papers.arxiv_2305_01300.ComparisonExamples` — Concrete comparison pair on $\mathbb{N}_0$
  satisfying the hypotheses of Theorem 4.2 with $C = 1$ (Example 4.4).
- `Papers.arxiv_2305_01300.DirichletLiouville` — Subgraph Dirichlet Green kernel
  `subgraphGreenKernel` and mean exit time `subgraphMeanExitTime` (Definition 5.2 and Eq. (2)),
  exhaustion convergence and global comparison (Remark 5.3 and Eq. (3)), TFAE
  characterization of the $\mathcal{D}$-$L^1$-Liouville property (Theorem 5.4), and global
  $L^1$-Liouville criteria from subgraphs (Corollary 5.5).
- `Papers.arxiv_2305_01300.EndsCharacterization` — Cofinite subgraph invariance
  (`isL1Liouville_iff_exists_subgraphMeanExitTime_eq_top_of_finite_compl` and
  `isL1Liouville_iff_isDirichletL1Liouville_of_finite_compl`, Theorem 5.6(1)) and graph-ends
  characterization (`IsEndDirichletL1Liouville`,
  `isL1Liouville_iff_exists_isEndDirichletL1Liouville`, Theorem 5.6(2)).
- `Papers.arxiv_2305_01300.Counterexamples` — Concrete sharpness counterexamples for the
  non-parabolicity and connected-interior hypotheses in Section 5, together with unconditional
  non-degenerate joint-hypothesis witnesses.

## Main Results Mapping

| Paper Reference | Lean Declaration (`Papers.arxiv_2305_01300.*`) |
|---|---|
| Def. 3.1 (`main.tex:147`) | `IsL1Liouville` |
| Thm. 3.2 (`main.tex:165`) | `isL1Liouville_iff_meanExitTime_eq_top`, `isL1Liouville_iff_not_summable_greenKernel` |
| Cor. 3.3 (`main.tex:189`) | `isL1Liouville_of_isStochasticallyComplete` |
| Thm. 3.4 (`main.tex:220`) | `isStochasticallyComplete_iff_not_summable_ballMeasure_div_flux` |
| Thm. 3.5 (`main.tex:230`) | `isL1Liouville_iff_isStochasticallyComplete_of_isModelGraph` |
| Ex. 3.6 (`main.tex:252`) | `example36_not_isStochasticallyComplete_and_isL1Liouville`, `exists_not_isStochasticallyComplete_and_isL1Liouville_glued` |
| Def. 3.7 & Rem. 3.8 (`main.tex:285-291`) | `IsAntitree`, `HasNoSphereEdges` |
| Ex. 3.9 (`main.tex:293`) | `example39_not_isStochasticallyComplete_and_isL1Liouville_and_oneEnded`, `exists_not_isStochasticallyComplete_and_isL1Liouville_oneEnded` |
| Def. 4.1 (`main.tex:364`) | `HasStrongerCurvatureFrom`, `HasWeakerCurvatureFrom`, `HasStrongerCurvatureOutside`, `HasWeakerCurvatureOutside`, `HasStrongerCurvature`, `HasWeakerCurvature` |
| Thm. 4.2 (`main.tex:376`) | `not_isL1Liouville_of_hasStrongerCurvatureFrom_of_sphereMeasure_le` |
| Ex. 4.4 (`main.tex:414`) | `hasStrongerCurvatureFrom_example44`, `not_isL1Liouville_example44Model`, `not_isL1Liouville_example44Graph` |
| Thm. 4.5 (`main.tex:495`) | `not_isStochasticallyComplete_of_hasStrongerCurvature`, `isStochasticallyComplete_of_hasWeakerCurvature` |
| Thm. 4.6 & Rem. 4.7 (`main.tex:499-558`) | `isL1Liouville_of_hasWeakerCurvature`, `not_isL1Liouville_of_hasStrongerCurvature`, `isL1Liouville_of_hasWeakerCurvatureOutside`, `not_isL1Liouville_of_hasStrongerCurvatureOutside` |
| Def. 5.1 (`main.tex:580`) | `IsDirichletL1Liouville` |
| Def. 5.2 (Eq. (2)) & Rem. 5.3 (Eq. (3)) (`main.tex:593-612`) | `subgraphGreenKernel`, `subgraphMeanExitTime`, `tendsto_subgraphMeanExitTime_of_exhaustion`, `subgraphMeanExitTime_le_of_laplacian_ge`, `subgraphMeanExitTime_le_meanExitTime` |
| Thm. 5.4 (`main.tex:616`) | `not_isDirichletL1Liouville_iff_exists_subgraphMeanExitTime_lt_top`, `tfae_not_isDirichletL1Liouville_of_connected` |
| Cor. 5.5 (`main.tex:657`) | `isL1Liouville_of_isDirichletL1Liouville`, `isL1Liouville_of_tendsto_subgraphMeanExitTime_top` |
| Thm. 5.6 (`main.tex:667`) | `isL1Liouville_iff_exists_subgraphMeanExitTime_eq_top_of_finite_compl`, `isL1Liouville_iff_isDirichletL1Liouville_of_finite_compl`, `IsEndDirichletL1Liouville`, `isL1Liouville_iff_exists_isEndDirichletL1Liouville` |

## Formalization Notes

Three standing assumptions and one informal definition from the exposition of `arXiv:2305.01300v1`
are made explicit in Section 5, with matching sharpness counterexamples formalized in
`Papers.arxiv_2305_01300.Counterexamples`:

1. **Non-parabolicity in Theorem 5.6 (`main.tex:667-675`, `arXiv:2305.01300v1`)**: Earlier in
   Section 3 (`main.tex:155`), the paper remarks that parabolic graphs are trivially $L^1$-Liouville
   and restricts attention to non-parabolic graphs; in the proof of Theorem 5.6(1)
   (`main.tex:690-693`), the finiteness $\max_{x \in \partial \Omega_1} g(x, y_0) < \infty$ uses
   non-parabolicity. Without non-parabolicity, both parts of Theorem 5.6 fail on parabolic graphs
   of finite total measure: on the half-line $\mathbb{N}$ with unit nearest-neighbor weights and
   summable measure $m(n) = 2^{-n}$, the graph is parabolic and hence $L^1$-Liouville, yet the
   cofinite connected-interior subgraph $W = \{n \ge 1\}$ supports the non-zero $L^1(W, m)$
   superharmonic function $u = \mathbf{1}_{\{n \ge 2\}}$ vanishing on $\partial W = \{1\}$, so
   neither $W$ nor any end of the graph is $\mathcal{D}$-$L^1$-Liouville
   (`Papers.arxiv_2305_01300.counterexample_theorem56_parabolic`). The formalized statements
   `isL1Liouville_iff_exists_subgraphMeanExitTime_eq_top_of_finite_compl`,
   `isL1Liouville_iff_isDirichletL1Liouville_of_finite_compl`, and
   `isL1Liouville_iff_exists_isEndDirichletL1Liouville` explicitly include `IsNonParabolic b m`
   (which on a connected locally finite graph also implies that the vertex set is infinite, so no
   separate `[Infinite X]` hypothesis is needed).

2. **Connected interior and proper subgraphs in Theorem 5.4 and Theorem 5.6(1)
   (`main.tex:568, 616-626, 670-672`, `arXiv:2305.01300v1`)**: Section 5 (`main.tex:568`) assumes
   $N \subset G$ is an infinite connected subgraph, while the proofs of Theorem 5.4
   (`main.tex:636`) and Theorem 5.6(1) (`main.tex:686`) invoke the strong minimum principle to
   deduce $u > 0$ throughout $\mathrm{int}\, N$, which requires $\mathrm{int}\, N$ itself to be
   connected. Even when $N = (W, b|_{W \times W}, m|_W)$ is connected, infinite, and cofinite (for
   instance, attaching a single pendant vertex to the gluing vertex of an Example 3.6 graph and
   taking $W$ to be the complement of that pendant vertex, so that the gluing vertex lies in
   $\partial W$ and splits $\mathrm{int}\, W$ into one $\mathcal{D}$-$L^1$-Liouville component and
   one non-$\mathcal{D}$-$L^1$-Liouville component), $N$ fails to be $\mathcal{D}$-$L^1$-Liouville
   even though $G$ is non-parabolic and $L^1$-Liouville, and ${}^{\mathcal{D}}\!E_N$ is finite on
   one component and infinite on the other
   (`Papers.arxiv_2305_01300.counterexample_theorem54_and_56_disconnected`). In Lean, we prove
   both the general existential characterizations without assuming connectedness of
   $\mathrm{int}\, N$ (`not_isDirichletL1Liouville_iff_exists_subgraphMeanExitTime_lt_top`,
   `isL1Liouville_iff_exists_subgraphMeanExitTime_eq_top_of_finite_compl`) and the exact paper
   equivalences under connected interior (`tfae_not_isDirichletL1Liouville_of_connected`,
   `isL1Liouville_iff_isDirichletL1Liouville_of_finite_compl`). In Theorem 5.4, the proper-subgraph
   hypothesis `W ≠ Set.univ` ensures finite Dirichlet Green kernel `subgraphGreenKernel_lt_top`
   even on parabolic graphs (whereas on a parabolic graph of finite measure with $W = V$,
   $g \equiv \infty$ makes ${}^{\mathcal{D}}\!E = \infty$ while constant functions violate
   `IsDirichletL1Liouville`); under `IsNonParabolic b m`, Theorem 5.6(1)
   (`isL1Liouville_iff_isDirichletL1Liouville_of_finite_compl`) holds without any `W ≠ Set.univ`
   restriction.

3. **Formalization of $\mathcal{D}$-$L^1$-Liouville graph ends (`IsEndDirichletL1Liouville`,
   Theorem 5.6(2), `main.tex:673-675, 700`)**: The manuscript refers informally to a graph end
   being $\mathcal{D}$-$L^1$-Liouville by decomposing $G \setminus K = \bigcup_{i=1}^m F_i$ outside
   a finite set $K$. In Lean, a graph end `e : (supportGraph b hb).end` assigns to each finite $K$
   a connected component `e.val (Opposite.op K)` of $K^c$. Because the interior $\mathrm{int}\, C$
   of a raw complement component $C$ can still be disconnected (for instance, a pendant vertex
   attached solely to a boundary-adjacent vertex of $C$ becomes an isolated point of
   $\mathrm{int}\, C$, causing `IsDirichletL1Liouville` on $C$ to fail even on a one-ended
   $L^1$-Liouville graph), `IsEndDirichletL1Liouville` evaluates `IsDirichletL1Liouville` on the
   one-step closure `subgraphClosure b (e.val (Opposite.op K)).supp` for every nonempty finite
   $K$. This closure differs from $C$ only inside $K$ and guarantees a connected interior
   (`connected_induce_subgraphInterior_subgraphClosure`) containing $C$, yielding the unconditional
   characterization `isL1Liouville_iff_exists_isEndDirichletL1Liouville`.
