# Dispersion Entropy: A Measure of Irregularity for Graph Signals (`arxiv-2303.18079`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical definitions,
algorithms, Proposition 1, and theoretical graph/signal models in:

> John Stewart Fabila-Carrasco, Chao Tan, and Javier Escudero,
> *Dispersion entropy: A Measure of Irregularity for Graph Signals*,
> `arXiv:2303.18079` (2023-03-31 preprint staged in
> `Dispersion_Entropy_Arxiv.tex`).

## Source & Attribution

- **Title**: *Dispersion entropy: A Measure of Irregularity for Graph Signals*
- **Authors**: John Stewart Fabila-Carrasco, Chao Tan, and Javier Escudero
- **Source**: [https://arxiv.org/abs/2303.18079](https://arxiv.org/abs/2303.18079) (`arXiv:2303.18079v1`, 2023-03-31 preprint)
- **Copyright**: Copyright © 2023 John Stewart Fabila-Carrasco, Chao Tan, and Javier Escudero
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of warranties**: Provided as-is without warranties of any kind (CC BY 4.0 Section 5).
- **Modifications / adaptation**: The Lean 4 modules and `README.md` in this directory and
  [`Papers/arxiv_2303_18079/`](Papers/arxiv_2303_18079/) are an AI-generated formalization
  adapted from the source preprint.
- **Non-endorsement**: The authors and licensors do not endorse this formalization or its creators.

## Scope

Formalizes all mathematical definitions and properties of undirected graph dispersion entropy
($\mathrm{DE}_G$), weighted/matrix and directed graph dispersion entropy
($\mathrm{DE}_{\overrightarrow{G}}$), classical univariate time-series dispersion entropy
($\mathrm{DE}$), Proposition 1 ($\mathrm{DE} = \mathrm{DE}_{\overrightarrow{P}}$), positive
affine invariance, $d$-dimensional random geometric graphs ($\mathrm{RGG}$) and the
$\mathrm{MIX}_G(p)$ stochastic process (including mean, variance, and frequency/connectivity
sensitivity witnesses), normalized Laplacian smoothness and spectral multiplicity discrimination on
$C_4$ and $K_3$, Watts–Strogatz small-world networks ($G_p$) with logistic-map (fixed-point,
period-2, oscillatory $r = 3.3$, and chaotic $r = 3.7$ and $r = 4$), sinusoidal, and Wiener-process
signals, and all six graph centrality measures (degree, closeness, harmonic, betweenness,
Perron–Frobenius eigenvector centrality, and PageRank with existence/uniqueness, symmetry
vanishing, and strictly positive $\mathrm{DE}_G$ witnesses on $K_{1,3}$). Empirical Monte Carlo
simulations and numerical plots on benchmark/real-world networks (Figs. 1–6, Table I, and
Supplemental Section IV's empirical comparison against $\mathrm{PE}_G$) are experimental evaluations
outside this formalization's theorem-proving scope. Three minor indexing discrepancies in
Supplemental Sections I–II are documented with counterexamples and repairs under
[Formalization Notes](#formalization-notes) below.

## Module Architecture

All declarations across the modules below live inside `namespace Papers.arxiv_2303_18079`.

| Module | Scope |
| :--- | :--- |
| [`MapFunctions.lean`](Papers/arxiv_2303_18079/MapFunctions.lean) | Empirical mean/variance/standard deviation (bridged to `ProbabilityTheory.sampleMean` and `ProbabilityTheory.centeredL2Norm`), $\mathrm{NCDF}$ (bridged to `ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)`, general Gaussian CDF, integral formula, and `erf`), class rounding into `Fin c`, pattern relative frequencies, induced PMF, normalized Shannon pattern entropy with $[0, 1]$ bounds, and `0`/`1` characterizations. |
| [`Embedding.lean`](Papers/arxiv_2303_18079/Embedding.lean) | Walk row sums, diagonal normalization $D$, embedding columns and matrix $\mathbf{Y}$, random-walk normalized Laplacian $L_{\mathrm{rw}}$ (`y₁ = X - L X`, equality with `1 - G.normWalkMatrix`, and regular-graph equality with symmetric `normLapMatrix`), combinatorial Laplacian smoothness $\mathbf{X}^T \Delta \mathbf{X}$, and active-vertex set $V^*$. |
| [`DispersionEntropy.lean`](Papers/arxiv_2303_18079/DispersionEntropy.lean) | Pattern rows, undirected $\mathrm{DE}_G$, weighted/matrix and directed $\mathrm{DE}_{\overrightarrow{G}}$, explicit Step-5 negative-sum formulas, $[0, 1]$ enclosures, constant-signal vanishing, extremal characterizations, isomorphism and reindexing invariance, undirected-directed consistency, and $C_4$ witnesses. |
| [`TimeSeriesEquivalence.lean`](Papers/arxiv_2303_18079/TimeSeriesEquivalence.lean) | Directed path $\overrightarrow{P}$ (`Digraph.directedPathFin`), exact matrix powers and $|V^*| = N - (m - 1)L$, classical univariate time-series dispersion entropy $\mathrm{DE}$, Proposition 1 ($\mathrm{DE} = \mathrm{DE}_{\overrightarrow{P}}$), positive affine invariance of $\mathrm{NCDF}$ and dispersion entropy, path separation witnesses, and supplemental-section indexing counterexamples. |
| [`GraphModelsAndSpectrum.lean`](Papers/arxiv_2303_18079/GraphModelsAndSpectrum.lean) | $d$-dimensional random geometric graphs (`rggGraph`, with a.s. boundary-distance avoidance `ae_rggGraph_dist_ne_unitCube` on `EuclideanSpace.unitCube`/`EuclideanSpace.unitCubeMeasure`), the $\mathrm{MIX}_G(p)$ process (`mixNoiseMeasure` over `TauCeti.Probability.uniformMeasure`, `mixProcessMeasure`, and two-stage joint law `rggMixProcessMeasure`/`rggMixSignal` with marginal mean, second-moment, variance, and frequency/connectivity witnesses), and normalized Laplacian smoothness with spectral multiplicity witnesses on $C_4$ and $K_3$. |
| [`WattsStrogatz.lean`](Papers/arxiv_2303_18079/WattsStrogatz.lean) | Regular ring lattices (`ringLatticeGraph` via `SimpleGraph.circulantGraph`, exact regularity and edge count $N k$) and sequential rejection-free Watts–Strogatz random edge rewiring (`WattsStrogatzSlot`, `wattsStrogatzSlotList`, `wattsStrogatzValidTargets`, `wattsStrogatzRewireStep`, `wattsStrogatzGraph`, `wattsStrogatzMeasure`, `wattsStrogatzTargetMeasure`, `wattsStrogatzFullMeasure`, `wattsStrogatzTargetPMF`, `wattsStrogatzStepPMF`, `wattsStrogatzGraphPMF`, `wattsStrogatzGraphMeasure`, exact $N k$ edge preservation across the support, and $p = 0$ ring-lattice / $C_N$ recovery). |
| [`SmallWorldNetworks.lean`](Papers/arxiv_2303_18079/SmallWorldNetworks.lean) | Re-exports `WattsStrogatz.lean` and formalizes logistic-map dynamics (`logisticSignal`, bridged to `Dynamics.logisticMap`/`fullLogisticMap`), periodic sine signals (`sineSignal`, including positive `wattsStrogatzGraphMeasure` rewiring entropy increase for all $0 < p < 1$), and Wiener process trajectories (`wienerSignal` over `ProbabilityTheory.levyCiesielskiWienerMeasure`). |
| [`GraphCentrality.lean`](Papers/arxiv_2303_18079/GraphCentrality.lean) | Six graph centrality measures (`degreeCentrality`, `closenessCentrality`, `harmonicCentrality`, `betweennessCentrality`, `IsEigenvectorCentrality`, `IsPageRank`) reusing and bridging to canonical `PaperLib` centrality (`degreeCentrality`, `unnormalizedClosenessCentrality`, `rawHarmonic`, `betweennessCentrality`, `pageRankVec`) and `TauCeti` Perron–Frobenius APIs, with symmetry vanishing and positive-$\mathrm{DE}_G$ witnesses on $K_{1,3}$. |

## Source-to-Lean Correspondence

| Source item (`Dispersion_Entropy_Arxiv.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| Notation & undirected graph setup (lines 155–157) | `Embedding.lean` | `SimpleGraph`, `not_isIsolated_iff_hasNoIsolatedVertices`, `walkRowSum`, `walkNormDiag`, `activeVertices_simpleGraph_eq_univ` |
| $d$-dimensional RGG (line 158) | `GraphModelsAndSpectrum.lean` | `rggGraph`, `EuclideanSpace.unitCube`, `EuclideanSpace.unitCubeMeasure`, `ae_rggGraph_dist_ne_unitCube`, `rggGraph_card_edgeFinset_mono` |
| Step 1: Embedding matrix $\mathbf{Y}$ & $\mathbf{y}_k = D \mathbf{A}^{kL}\mathbf{X}$ (lines 163–166) | `Embedding.lean` | `walkRowSum`, `walkNormDiag`, `embeddingCol`, `embeddingMatrix`, `embeddingRow` |
| Step 2 & Map functions: $F = G \circ \mathrm{NCDF}$ (lines 168, 186–188) | `MapFunctions.lean`, `TimeSeriesEquivalence.lean` | `signalMean`, `signalVar`, `signalStd`, `normalCdf`, `normalCdf_eq_cdf_gaussianReal_zero_one`, `normalCdf_eq_cdf_gaussianReal`, `normalCdf_eq_integral_Iic`, `normalCdf_eq_erf`, `roundClassNat`, `roundClass`, `ncdfMap`, `signalNcdfMap`, `normalCdf_affine`, `signalNcdfMap_affine` |
| Steps 3–5 & Shannon entropy range $[0, 1]$ (lines 170–180, 192) | `MapFunctions.lean`, `DispersionEntropy.lean` | `patternFreq`, `patternPMF`, `normalizedPatternEntropy`, `matrixPatternRow`, `graphDispersionEntropyWith`, `graphDispersionEntropy`, `graphDispersionEntropy_eq_neg_sum`, `graphDispersionEntropy_mem_Icc`, `graphDispersionEntropyWith_eq_zero_iff`, `graphDispersionEntropyWith_eq_one_iff`, `Iso.graphDispersionEntropy_eq` |
| $\mathbf{y}_0 = \mathbf{X}$ and $\mathbf{y}_1 = \mathbf{X} - L\mathbf{X}$ (line 184) | `Embedding.lean` | `embeddingCol_zero`, `rwNormLapMatrix`, `rwNormLapMatrix_eq_one_sub_normWalkMatrix`, `embeddingCol_one_eq_normWalkMatrix_mulVec`, `embeddingCol_one_eq_sub_rwNormLapMatrix`, `rwNormLapMatrix_eq_invDegMatrix_mul_lapMatrix`, `rwNormLapMatrix_eq_normLapMatrix_of_isRegularOfDegree` |
| Proposition 1 (lines 199–205) & Supplemental Section II (lines 371–427) | `TimeSeriesEquivalence.lean` | `directedPath`, `directedPath_eq_directedPathFin`, `directedPath_adjMatrix_pow_apply`, `walkRowSum_directedPath`, `card_activeVertices_directedPath`, `timeSeriesPatternRow`, `timeSeriesDispersionEntropy`, `timeSeriesDispersionEntropy_eq_digraphDispersionEntropy`, `directedPath_five_timeSeries_witness`, `directedPath_four_ne_pathGraph_four_witness`, `walkRowSum_directedPath_cutoff_counterexample`, `embeddingCol_directedPath_last_entry_counterexample` |
| $\mathrm{MIX}_G(p)$ process on RGGs (Eq. (1), lines 208–246) | `GraphModelsAndSpectrum.lean` | `sinusoidSignal`, `mixSignal`, `mixBoolSignal`, `mixNoiseMeasure`, `integral_mixNoiseMeasure`, `integral_sq_mixNoiseMeasure`, `variance_mixNoiseMeasure`, `mixProcessMeasure`, `mixProcess_ae_eq_sinusoid_of_zero`, `mixProcess_ae_eq_noise_of_one`, `integral_mixProcess_eval`, `integral_mixProcess_eval_sq`, `variance_mixProcess_eval`, `rggMixProcessMeasure`, `rggMixSignal`, `integral_rggMixSignal_eval`, `integral_rggMixSignal_eval_sq`, `ae_graphDispersionEntropy_rggMixProcess_zero`, `exists_rggGraph_edge_card_lt_and_entropy_ne`, `exists_rggGraph_freq_lt_and_entropy_lt` |
| Laplacian smoothness $\mathbf{X}^T \Delta \mathbf{X}$ & spectral multiplicity (lines 248–263) | `Embedding.lean`, `GraphModelsAndSpectrum.lean` | `laplacianSmoothness`, `laplacianSmoothness_eq_half_sum`, `laplacianSmoothness_eq_zero_iff_forall_reachable`, `normalizedLaplacianSmoothness`, `laplacianSmoothness_le_of_mulVec_eq_smul`, `exists_cycleFour_eigenvectors_eq_smoothness_ne_graphDispersionEntropy`, `exists_orthogonal_eigenvectors_eq_smoothness_ne_graphDispersionEntropy` |
| Small-world Watts–Strogatz networks, logistic map, sine, and Wiener signals (lines 266–288) | `WattsStrogatz.lean`, `SmallWorldNetworks.lean` | `ringLatticeGraph`, `ringLatticeGraph_eq_circulantGraph`, `ringLatticeGraph_one_eq_cycleGraph`, `ringLatticeGraph_card_edgeFinset`, `WattsStrogatzSlot`, `wattsStrogatzSlotList`, `wattsStrogatzValidTargets`, `wattsStrogatzRewireStep`, `wattsStrogatzGraph`, `wattsStrogatzGraph_adj`, `wattsStrogatzGraph_card_edgeFinset_eq`, `wattsStrogatzMeasure`, `wattsStrogatzTargetMeasure`, `wattsStrogatzFullMeasure`, `wattsStrogatzFullMeasure_real_rewire_and_target`, `wattsStrogatzTargetPMF`, `wattsStrogatzTargetPMF_self_eq_zero`, `wattsStrogatzTargetPMF_adj_eq_zero`, `wattsStrogatzStepPMF`, `wattsStrogatzGraphPMF`, `wattsStrogatzGraphMeasure`, `ae_wattsStrogatzGraph_eq_ringLattice_of_zero`, `ae_wattsStrogatzGraph_eq_cycleGraph_of_zero`, `integral_graphDispersionEntropy_wattsStrogatzFullMeasure_zero`, `integral_graphDispersionEntropy_wattsStrogatzGraphMeasure_zero`, `card_edgeFinset_of_mem_support_wattsStrogatzGraphPMF`, `logisticSeq`, `logisticSeq_eq_iterate_logisticMap`, `logisticSignal`, `graphDispersionEntropy_ringLattice_logistic_fixedPoint`, `exists_ringLattice_logistic_periodTwo_pos_entropy`, `exists_ringLattice_logistic_oscillatory_pos_entropy`, `exists_ringLattice_logistic_chaotic_pos_entropy`, `exists_ringLattice_fullLogistic_chaotic_pos_entropy`, `exists_ringLattice_k_lt_logistic_entropy_ne`, `sineSignal`, `exists_wattsStrogatz_rewire_sineSignal_entropy_lt`, `wattsStrogatzGraphMeasure_sineSignal_entropy_lt_pos`, `wienerSignal`, `ae_graphDispersionEntropy_cycleGraph_wienerMeasure_zero`, `exists_wattsStrogatz_rewire_wienerMeasure_pos`, `exists_wattsStrogatz_rewire_wienerSignal_entropy_lt` |
| Six graph centrality measures & $\mathrm{DE}_G$ (lines 290–298) | `GraphCentrality.lean` | `degreeCentrality`, `closenessCentrality`, `closenessCentrality_eq_unnormalizedClosenessCentrality_of_connected`, `harmonicCentrality`, `harmonicCentrality_eq_rawHarmonic`, `harmonicCentrality_eq_mul_paperLib`, `betweennessCentrality`, `betweennessCentrality_eq_walk_support`, `shortestPathCount_eq_one_of_unique_shortestWalk`, `betweennessCentrality_of_unique_shortestWalk`, `shortestPathCount_eq_one_of_isTree`, `betweennessCentrality_of_isTree`, `IsEigenvectorCentrality`, `isIrreducible_adjMatrix_of_connected`, `exists_isEigenvectorCentrality_of_isIrreducible`, `exists_isEigenvectorCentrality_of_connected`, `isEigenvectorCentrality_pos_of_connected`, `isEigenvectorCentrality_unique_of_connected`, `isEigenvectorCentrality_eq_of_dotProduct_eq_one_of_connected`, `existsUnique_unit_isEigenvectorCentrality_of_connected`, `IsPageRank`, `isPageRank_iff_eq_pageRankVec`, `existsUnique_isPageRank`, `graphDispersionEntropy_cycleGraph_centralities_eq_zero`, `isEigenvectorCentrality_const_of_isRegularOfDegree`, `isPageRank_const_of_isRegularOfDegree`, `exists_starGraph_degreeCentrality_pos_entropy`, `exists_starGraph_closenessCentrality_pos_entropy`, `exists_starGraph_harmonicCentrality_pos_entropy`, `exists_starGraph_betweennessCentrality_pos_entropy`, `graphDispersionEntropy_pos_of_isEigenvectorCentrality_starGraph`, `exists_starGraph_eigenvectorCentrality_pos_entropy`, `exists_starGraph_pageRank_pos_entropy` |
| Supplemental Section I (lines 328–370): $\mathrm{DE}_{\overrightarrow{G}}$, weighted graphs, and undirected consistency | `Embedding.lean`, `DispersionEntropy.lean`, `TimeSeriesEquivalence.lean` | `activeVertices`, `activeVertices_simpleGraph_eq_univ_of_connected`, `matrixDispersionEntropy`, `digraphDispersionEntropy`, `digraphDispersionEntropy_eq_neg_sum`, `Digraph.Iso.digraphDispersionEntropy_eq`, `digraphDispersionEntropy_toDigraph_eq_of_not_isIsolated`, `digraphDispersionEntropy_toDigraph_eq_of_connected`, `directedPath_unrestricted_freq_sum_counterexample` |

## Formalization Notes

Three minor indexing discrepancies appear in the supplemental material of the compiled preprint
(`Dispersion_Entropy_Arxiv.tex`, `arXiv:2303.18079`). None affect the truth of Proposition 1
($\mathrm{DE}(m, L, c) = \mathrm{DE}_{\overrightarrow{P}}(m, L, c)$); each is repaired cleanly in
the formalization and accompanied by a public counterexample theorem proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Supplemental Section I, Step 4 (`Dispersion_Entropy_Arxiv.tex:352–354`, `arXiv:2303.18079`)**:
   The relative-frequency display for directed graphs writes
   $p(\pi) = |\{i \mid i \in \mathcal{V},\, \mathrm{row}_i(F(\mathbf{Y})) \text{ has type } \pi\}| / |\mathcal{V}^*|$
   (alongside $N \times m$ and $i = 1, \dots, N$ in lines 344 and 348), summing over all
   $i \in \mathcal{V}$ in the numerator while dividing by $|\mathcal{V}^*|$. Whenever
   $\mathcal{V}^* \subsetneq \mathcal{V}$, the literal sum over $\pi \in \Pi$ equals
   $|\mathcal{V}| / |\mathcal{V}^*| > 1$ (e.g., $4/3 \neq 1$ on $\overrightarrow{P}_4$ with
   $m = 2$, $L = 1$, $c = 2$, $\mathbf{X} = (0, 1, 2, 3)$, verified in
   `Papers.arxiv_2303_18079.directedPath_unrestricted_freq_sum_counterexample`). Restricting the
   numerator index set to $i \in \mathcal{V}^*$ (matching lines 337, 343, and 426) yields a genuine
   probability distribution (`Papers.arxiv_2303_18079.sum_patternFreq_eq_one`) and establishes
   Proposition 1 verbatim (`Papers.arxiv_2303_18079.timeSeriesDispersionEntropy_eq_digraphDispersionEntropy`).
2. **Proof of Proposition 1, row-sum cutoff (`Dispersion_Entropy_Arxiv.tex:397–403`, `arXiv:2303.18079`)**:
   The display asserts that for all $k = 0, 1, \dots, m - 1$,
   $\sum_{j=1}^N (\mathbf{A}^{kL})_{ij} = 1$ if $i = 1, \dots, N - (m - 1)L$ and $0$ otherwise.
   For fixed $k < m - 1$ with $L \ge 1$, the row sum equals $1$ on $1 \le i \le N - kL$, which
   strictly contains $\{1, \dots, N - (m - 1)L\}$ (e.g., on $\overrightarrow{P}_4$ with $m = 2$,
   $L = 1$, $k = 0$, vertex $i = 4$ lies outside $\mathcal{V}^*$ yet has row sum $1 \neq 0$,
   verified in `Papers.arxiv_2303_18079.walkRowSum_directedPath_cutoff_counterexample`). Using
   the exact per-step cutoff `i.val + r < N` (`Papers.arxiv_2303_18079.walkRowSum_directedPath`)
   and intersecting over $k = 0, \dots, m - 1$ recovers
   $\mathcal{V}^* = \{1, \dots, N - (m - 1)L\}$
   (`Papers.arxiv_2303_18079.mem_activeVertices_directedPath_iff`).
3. **Proof of Proposition 1, last entry of $\mathbf{y}^*_k$ (`Dispersion_Entropy_Arxiv.tex:408`, `arXiv:2303.18079`)**:
   Line 408 writes
   $\mathbf{y}^*_k = [x_{1+kL}, x_{2+kL}, \dots, x_{i+kL}, \dots, x_{N-(m-1)L}]^T$, omitting the
   $+ kL$ shift on the final entry (restored in the matrix display of $\mathbf{Y}^*$ at line 415).
   On $\overrightarrow{P}_4$ with $m = 2$, $L = 1$, $k = 1$, $\mathbf{X} = (0, 1, 2, 3)$, the final
   active vertex $i = 3$ satisfies $(\mathbf{y}^*_1)_3 = x_4 = 3 \neq 2 = x_3$
   (`Papers.arxiv_2303_18079.embeddingCol_directedPath_last_entry_counterexample`). Using the
   exact entry $x_{i + kL}$ (`Papers.arxiv_2303_18079.embeddingCol_directedPath_apply`) matches
   lines 411–416 and preserves Proposition 1.
