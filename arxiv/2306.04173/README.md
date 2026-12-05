# Local Version of Vizing's Theorem for Multi-Graphs

Lean 4 formalization of **Clinton T. Conley, Jan Grebík, and Oleg Pikhurko**, *"Local version of Vizing's theorem for multi-graphs"*, *Journal of Graph Theory* (2024), https://doi.org/10.1002/jgt.23155 (`arXiv:2306.04173v2`).

## Source & Attribution

- **Title**: *Local version of Vizing's theorem for multi-graphs*
- **Authors / Creators**: Clinton T. Conley, Jan Grebík, and Oleg Pikhurko
- **Source**: https://arxiv.org/abs/2306.04173 (`arXiv:2306.04173v2`); published in *Journal of Graph Theory* (2024), https://doi.org/10.1002/jgt.23155
- **Copyright**: Copyright © 2023–2024 Clinton T. Conley, Jan Grebík, and Oleg Pikhurko (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation / Modification Notice**: The Lean 4 modules (`Papers/arxiv_2306_04173.lean` and `Papers/arxiv_2306_04173/*.lean`) together with `README.md` are an AI-generated Lean 4 formalization adapted from the source preprint `arXiv:2306.04173v2`.
- **Non-Endorsement Notice**: No endorsement of this adaptation by the original authors or rightsholders is implied.

## Mathematical Scope & Foundations

Every definition, lemma, claim, theorem, specialization, algorithmic potential bound, and sharpness example in Sections 1–3 of `arXiv:2306.04173v2` is formalized in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, no imported megatheorems, and no conditional or open-conjecture assumptions. All paper declarations reside strictly inside `namespace Papers.arxiv_2306_04173`.

### Mathematical Carriers

- **Multigraphs (`Graph α β`)**: Loopless multigraphs with finitely many edges (`[G.Loopless] [Finite E(G)]`), where edge multiplicity $\pi(x, y)$ is `G.edgeMultiplicity x y`, vertex degree $d(x)$ is `G.degree x` (`degree_eq_sum_edgeMultiplicity_erase`), and local maximum multiplicity $\pi(x) := \max_{y \in V \setminus \{x\}} \pi(x, y)$ is `maxMultiplicityAt G x`.
- **Total and partial edge colourings**: Proper total edge colourings into $\mathbb{N}_{>0} = \{1, 2, \dots\}$ are represented by `G.EdgeColoring ℕ+`, with the locality condition $\phi(e) \le \max\{d(x) + \pi(x), d(y) + \pi(y)\}$ captured by `IsLocalEdgeColoring`. Partial colourings $\phi : E \rightharpoonup [k]$ are represented by `ϕ : E(G) → Option ℕ+` satisfying `IsProperLocalKColoring G k ϕ`.
- **Simple graphs (`SimpleGraph α` and `[G.Simple]`)**: Simple-graph results are stated on `Graph α β` under `[G.Simple]`, on `Graph.ofSimpleGraph`, and directly on Mathlib's `SimpleGraph α` via `SimpleGraph.EdgeLabeling ℕ+` and `SimpleGraph.IsProperEdgeColoring`.

## Section-to-Module Mapping

Umbrella entrypoint: `Papers/arxiv_2306_04173.lean` (all declarations in `namespace Papers.arxiv_2306_04173`).

| Source section & items (`arXiv:2306.04173v2`) | Lean module | Key declarations |
| :--- | :--- | :--- |
| Sec. 1–2: $\pi(x)$, proper/local (partial) colourings (eqs. (1), (2)), $d_\phi(z)$, $\overline{\phi}(x)$, $\widetilde{\phi}(x)$, $\Phi(\phi)$, $\phi$-chains, shifts, safe chains, Kempe graph | `Papers/arxiv_2306_04173/Defs.lean` | `maxMultiplicityAt`, `IsLocalEdgeColoring`, `IsProperPartialColoring`, `IsColorMissing`, `IsLocalPartialColoring`, `IsProperLocalKColoring`, `coloredDegree`, `missingColors`, `safeColors`, `potential`, `IsPhiChain`, `stepShift`, `chainShift`, `IsSafeTwoChain`, `IsSafeChain`, `kempeSimpleGraph` |
| Sec. 2: $\pi(x)$ bounds, degree-multiplicity decomposition, partial colouring updates/totalization, safe-colour pigeonhole bound, potential monotonicity | `Papers/arxiv_2306_04173/PartialColoring.lean` | `edgeMultiplicity_le_maxMultiplicityAt`, `maxMultiplicityAt_le_iff`, `degree_eq_sum_edgeMultiplicity_erase`, `isLocalEdgeColoring_iff_of_simple`, `IsProperLocalKColoring.update_some`, `IsProperLocalKColoring.toEdgeColoring`, `min_le_card_safeColors_add_coloredDegree`, `potential_update_some_lt` |
| Sec. 2: Maximal $(\alpha, \beta)$-bichromatic paths $P_\phi(x, \alpha, \beta)$ and Kempe-component separation | `Papers/arxiv_2306_04173/BichromaticPaths.lean` | `bichromaticPath`, `bichromaticPathVerts`, `bichromaticPathEnd`, `bichromaticPath_eq_nil_iff`, `bichromaticPathVerts_nodup`, `bichromaticPathEnd_isColorMissing`, `not_mem_and_not_reachable_bichromaticPathVerts`, `not_bichromaticPathEnd_eq_both` |
| Sec. 2: Safe chains and safe-shift potential lemma (Lemma 3) | `Papers/arxiv_2306_04173/SafeShifts.lean` | `isSafeChain_singleton_iff`, `isSafeChain_pair_iff`, `isSafeChain_cons_cons_iff`, `goodShift`, `goodShift_lt_iff`, `isProperLocalKColoring_chainShift_of_isSafeChain`, `potential_chainShift_le_of_isSafeChain` |
| Sec. 3: Multi-fans ((F1), (F2)), improving/Vizing chains, `2 ≤ k`, safe fan chains (Theorem 4(a)) | `Papers/arxiv_2306_04173/MultiFanChain.lean` | `IsMultiFan`, `multiFanVertexFinset`, `multiFanGraph`, `IsMaximalMultiFan`, `exists_isMaximalMultiFan`, `IsImprovingChain`, `IsVizingChain`, `two_le_of_no_improving_vizing_chain`, `exists_safeChain_of_isMultiFan` |
| Sec. 3: Local Fan Inequality (Theorem 4: parts (a), (b)/eq. (3), (c), (d)/eq. (4), Claim 1, (e)/eq. (5)), unique-uncoloured & simple forms (eq. (7)) | `Papers/arxiv_2306_04173/LocalFanInequality.lean` | `missingColors_inter_eq_empty_of_isMultiFan`, `bichromaticPathEnd_eq_of_isMultiFan`, `safeColors_inter_eq_empty_of_isMultiFan`, `multiFanEdgeColors_eq_biUnion_safeColors`, `card_multiFanVertexFinset_ge_two_of_isMaximalMultiFan`, `local_fan_inequality_sum`, `local_fan_inequality`, `local_fan_inequality_of_two_le`, `local_fan_inequality_of_unique_uncolored`, `local_fan_inequality_of_simple`, `exists_local_fan_inequality_witness` |
| Sec. 1 & 3: Potential descent in $\le \Phi(\phi_\emptyset) = O(\lvert E \rvert)$ steps, Local Vizing's Theorem (Theorem 1), Christiansen's simple-graph bound, minimum-potential pairs (Claim 2), acyclic maximum-degree local colouring (Theorem 2) | `Papers/arxiv_2306_04173/MainTheorems.lean` | `potential_empty_le_mul_card`, `potential_empty_le_sq_of_simple`, `exists_no_improving_vizing_chain_from_empty`, `exists_isLocalEdgeColoring`, `IsLocalEdgeColoring.coe_le_maxIncidenceCount_add_maxMultiplicity`, `exists_isLocalEdgeColoring_of_simple`, `simpleGraph_exists_isLocalEdgeColoring`, `simpleGraph_exists_edgeColoring_le_max_degree_add_one`, `simpleGraph_exists_edgeLabeling_le_max_degree_add_one`, `IsMinPotentialUncoloredPair`, `exists_two_degree_eq_of_isMinPotentialUncoloredPair`, `exists_isLocalEdgeColoring_le_of_isAcyclic_degree_eq`, `simpleGraph_exists_isLocalEdgeColoring_le_of_isAcyclic_degree_eq`, `simpleGraph_exists_edgeLabeling_le_of_isAcyclic_degree_eq`, `simpleGraph_exists_edgeLabeling_le_maxDegree_of_isAcyclic` |
| Sec. 1: Uniform-$m$ $3$-vertex tightness example and inhomogeneous multigraph locality vs. $(\Delta + \pi)$ separation | `Papers/arxiv_2306_04173/MultigraphWitnesses.lean` | `uniformTriangle`, `not_exists_edgeColoring_lt_uniformTriangle`, `isLocalEdgeColoring_uniformTriangleLocalColoring`, `inhomogeneousBanner`, `inhomogeneousBanner_edge_three_local_bound_lt_global`, `inhomogeneousBannerGlobalColoring_le_global_and_not_local` |
| Sec. 1: Cyclic non-bipartite witness for Theorem 2 and $K_3$ cycle-freeness sharpness | `Papers/arxiv_2306_04173/SimpleWitnesses.lean` | `pendantTriangle`, `isAcyclic_induce_pendantTriangle_degree_eq_three`, `not_isAcyclic_pendantTriangle`, `not_colorable_two_pendantTriangle`, `pendantTriangleEdgeLabeling`, `isProperEdgeColoring_and_le_three_pendantTriangleEdgeLabeling`, `not_exists_localEdgeColoring_le_two_completeGraph_fin_three`, `not_exists_localIsProperEdgeColoring_le_two_completeGraph_fin_three` |
| Sec. 1–3: Benchmark instantiations and unconditional $K_3$ joint-hypothesis witnesses | `Papers/arxiv_2306_04173/TheoremWitnesses.lean` | `exists_isLocalEdgeColoring_inhomogeneousBanner`, `inhomogeneousBanner_edge_three_lt_global_of_isLocalEdgeColoring`, `exists_and_sharp_isLocalEdgeColoring_uniformTriangle`, `exists_isLocalEdgeColoring_le_three_pendantTriangle`, `completeGraph_fin_three_sharpness_of_isAcyclic`, `exists_minPotentialUncoloredPair_and_local_fan_inequality_witness`, `exists_goodShift_witness` |

## Concrete Benchmark Constructions

1. **Uniform-$m$ $3$-vertex multigraph (`uniformTriangle m`)**: Every pair of distinct vertices in `Fin 3` has multiplicity $m \ge 1$, so $d(x) = 2m$, $\pi(x) = m$, and $d(x) + \pi(x) = 3m$. Its line graph is complete of order $3m$, proving that no proper edge colouring satisfies $\phi(e) < \max\{d(x) + \pi(x), d(y) + \pi(y)\}$ on every edge (`not_exists_edgeColoring_lt_uniformTriangle`), while `uniformTriangleLocalColoring` attains the bound.
2. **Inhomogeneous $4$-vertex multigraph (`inhomogeneousBanner`)**: A non-simple loopless multigraph with vertex bounds $d(x) + \pi(x) \in \{4, 5, 3, 2\}$ and global Vizing bound $\Delta + \pi = 5$, exhibiting an edge whose local bound is $3 < 5$ (`inhomogeneousBanner_edge_three_local_bound_lt_global`) and a proper $(\Delta + \pi)$-colouring that is not local (`inhomogeneousBannerGlobalColoring_le_global_and_not_local`).
3. **Cyclic non-bipartite maximum-degree-forest witness (`pendantTriangle`)**: A $5$-vertex simple graph containing a triangle with two pendant edges, satisfying $\Delta = 3$ with $\{v : d(v) = 3\} = \{0, 1\}$ inducing an acyclic $K_2$ subgraph while the graph itself is neither acyclic nor bipartite (`exists_isLocalEdgeColoring_le_three_pendantTriangle`, `isProperEdgeColoring_and_le_three_pendantTriangleEdgeLabeling`).
4. **Sharpness of degree-$k$ acyclicity (`SimpleGraph.completeGraph (Fin 3)`)**: At $k = 2$, $K_3$ satisfies $\Delta(K_3) \le 2$, its degree-$2$ vertices span a $3$-cycle, and no proper edge colouring into $\{1, 2\}$ exists (`completeGraph_fin_three_sharpness_of_isAcyclic`, `not_exists_localIsProperEdgeColoring_le_two_completeGraph_fin_three`).
5. **Joint-hypothesis witnesses (`exists_minPotentialUncoloredPair_and_local_fan_inequality_witness`, `exists_goodShift_witness`)**: Unconditional non-degenerate instantiations on $K_3$ ($k = 2$) verifying joint satisfiability of `IsMinPotentialUncoloredPair`, `local_fan_inequality`, and `goodShift` with equality.

## Formalization Notes

None.
