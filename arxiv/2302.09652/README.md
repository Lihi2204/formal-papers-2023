# Communication-Efficient Distributed Graph Clustering and Sparsification under Duplication Models

Lean 4 formalization of Chun Jiang Zhu, *"Communication-Efficient Distributed Graph Clustering and Sparsification under Duplication Models"* (`arXiv:2302.09652`).

All declarations live in `namespace Papers.arxiv_2302_09652`, are exported via `Papers/arxiv_2302_09652.lean`, and are proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Open conjectures invoked by the source paper (the Erdős girth conjecture) are passed strictly as explicit `Prop` hypotheses rather than axioms.

## Source & Attribution

- **Title**: *Communication-Efficient Distributed Graph Clustering and Sparsification under Duplication Models*
- **Author(s)**: Chun Jiang Zhu
- **Copyright**: Copyright © 2023 Chun Jiang Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.09652 (`arXiv:2302.09652`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.arxiv_2302_09652.ErdosGirthConjecture` (`Papers/arxiv_2302_09652/GraphDefs.lean`) — Erdős girth conjecture for parameter `k ≥ 1` (there exist `c > 0`, `n₀` such that for all `n ≥ n₀` there is an `n`-vertex simple graph with girth `≥ 2k + 1` and `≥ c · n^{1 + 1/k}` edges). Passed explicitly to `Papers.arxiv_2302_09652.thm_spanner_lb` and `Papers.arxiv_2302_09652.thm_spanner_lb_non`; unconditionally inhabited at `k = 2` by `Papers.arxiv_2302_09652.erdosGirthConjecture_two`.

## Module Overview

All formalization code is organized into 17 modules under `Papers/arxiv_2302_09652/` (re-exported by `Papers/arxiv_2302_09652.lean`), reusing upstream `Mathlib`, `TauCeti` (Courant–Fischer min-max theorem, matrix logarithm, matrix square root, operator norms), `Cslib` (`PMF`, probability spaces), and `CslibFrontier` (graph Laplacians, product `PMF`s, event measures, quantum relative entropy convexity for Lieb's concavity theorem):

| Module | Contents |
| :--- | :--- |
| `GraphDefs.lean` | Weighted graphs, combinatorial and normalized Laplacians, Loewner order, effective conductance and resistance, cut weight, conductance, `k`-way expansion, cluster-gap ratio `Υ_G(k)`, `ErdosGirthConjecture` |
| `Defs.lean` | Exact bit-level blackboard and coordinator message-passing protocol models (deterministic and randomized), distributed duplication and non-duplication graph models, multiplicative/additive/weighted/spectral spanners |
| `MatrixAnalysis.lean` | Scalar KL bounds, Lieb's concavity theorem via `Cslib.Quantum.relativeEntropy_sum_smul_le`, operator monotonicity of matrix logarithm, monotonicity of `Re(tr exp ·)` |
| `MatrixChernoff.lean` | Self-contained unconditional proof of the Matrix Chernoff Bound (`thm:mcb`: lower, upper, and two-sided spectral approximation tail bounds) |
| `WeightedSpanners.lean` | Weighted and unweighted greedy spanner algorithms in message-passing (`thm:spanner-mp`) and blackboard (`thm:spanner-bl`, `alg:spanner-unweighted`) models; Moore bound `O(n^{1+1/k})` |
| `BlackboardBFS.lean` | Blackboard BFS protocols (`thm:bfs`: diameter-bounded and heavy-light balanced), budget-based Phase 1 light-edge collector, synchronized heavy-frontier multi-BFS |
| `BlackboardAdditive.lean` | Hitting-set sampling lemma (`lemma:sample`), `+2`-spanner (`thm:+2u`), `3`-spanner (`cor:3u`), and `+k`-spanner (`thm:+kub`) blackboard upper bounds |
| `ResistanceAndBundles.lean` | `t`-bundle weighted spanner peeling in blackboard and message-passing models, effective resistance/conductance monotonicity, Rayleigh-monotonicity `t`-bundle resistance bound `R_eff(G; e) ≤ (4k - 2) / (t · w_e)` |
| `LightSparsifierStep.lean` | Single-step spectral sparsification (`alg:light`), Matrix Chernoff error bound per peeling round, multiplicative composition of `(1 ± ε)`-spectral sparsifiers, telescoping across `T` rounds |
| `SpectralSparsification.lean` | Full randomized blackboard spectral sparsification protocol (`alg:ss`, `thm:distributed` blackboard case, `O~(n + s)` bits) |
| `SpectralSparsificationMP.lean` | Full view-faithful randomized coordinator message-passing spectral sparsification protocol (`alg:ss`, `thm:distributed` message-passing case, `O~(n · s)` bits) |
| `SpectralClustering.lean` | Sparsifier conductance & `k`-way expansion preservation (`thm:conductance`), normalized Laplacian eigenvalue preservation via Courant–Fischer, unconditional proof of `[PSZ15]` spectral clustering recovery (`thm:spectralclustering`), and distributed clustering protocols (`thm:clustering` in blackboard and message-passing models) |
| `BlackboardLowerBounds.lean` | Combinatorial rectangle / fooling-set blackboard lower bounds (`lemma:lb`, `lemma:lb-non`, single-edge and disjoint-bundle variants), vertex-blowup reduction (`Fig. 1`), multiplicative spanner lower bounds (`thm:spanner-lb`, `thm:spanner-lb-non`) |
| `ProjectivePlaneSpanners.lean` | Projective-plane incidence (Levi) graph `PG(2, p)` of girth `≥ 6` via Bertrand's postulate (`lemma:+2`), `+2`/`3`-spanner blackboard lower bounds (`thm:+2l`, `thm:+2l-non`), Moore-bound obstruction for single-edge criticality on `+k`-spanners (`k ≥ 5`) |
| `AbboudBodwinGraph.lean` | Deterministic quadratic-weight layered obstacle graph with bipartite `K_{M, M}` port-switching gadgets, pairwise disjoint bundles, canonical walk length, 1D integer strict convexity, polynomial vertex count `O_{k,d}(q^{3d+2})`, simple-path macro-walk compression |
| `AbboudBodwin.lean` | Backbone-extended bundle lower bounds, `+k`-spanner bundle criticality, and unconditional `Ω(s + n^{4/3 - ε} log s)` and `Ω(s + n^{4/3 - ε})` blackboard lower bounds (`thm:+kl`, `thm:+kl-non`) |
| `Witnesses.lean` | Concrete non-degenerate joint-hypothesis witnesses for headline theorems, custom structures, well-clustered `4`-vertex graph with `Υ_G(2) ≥ 20001 ≥ 256 · 2³`, and unconditional `ErdosGirthConjecture 2` |

## Theorem Map

Every compiled theorem, lemma, and corollary in `main.tex` (`arXiv:2302.09652`) is formalized as follows:

| Source label (`main.tex`) | Lean declaration(s) | Status / Notes |
| :--- | :--- | :--- |
| `thm:spanner-mp` (`main.tex:288`) | `Papers.arxiv_2302_09652.thm_spanner_mp` | Weighted `(4k - 2)`-spanner in coordinator message-passing model (`O~(s · n^{1+1/k})` bits) |
| `thm:spanner-bl` (`main.tex:301, 520`) | `Papers.arxiv_2302_09652.thm_spanner_bl_weighted`, `Papers.arxiv_2302_09652.thm_spanner_bl_unweighted` | Weighted `(4k - 2)`-spanner and unweighted `(2k - 1)`-spanner in blackboard model (`O~(s + n^{1+1/k})` bits); see Formalization Note 1 |
| `thm:distributed` (`main.tex:373, 582`) | `Papers.arxiv_2302_09652.thm_distributed_bb`, `Papers.arxiv_2302_09652.thm_distributed_mp` | `(1 + ε)`-spectral sparsifier of size `O~(n)` using `O~(n + s)` bits (blackboard) and `O~(n · s)` bits (message passing); see Formalization Notes 2–3 |
| `thm:clustering` (`main.tex:397, 717`) | `Papers.arxiv_2302_09652.thm_clustering_bb`, `Papers.arxiv_2302_09652.thm_clustering_mp` | Distributed spectral clustering with symmetric-difference error `O(k³ / Υ_G(k)) · vol_G(S_i)` using `O~(n + s)` (blackboard) and `O~(n · s)` (message passing) bits |
| `thm:spanner-lb` (`main.tex:428`) | `Papers.arxiv_2302_09652.thm_spanner_lb` | `Ω(s + n^{1+1/k} log s)` duplication blackboard lower bound for `(2k - 1)`-spanners, explicitly conditioned on `ErdosGirthConjecture k` |
| `lemma:lb` (`main.tex:436`) | `Papers.arxiv_2302_09652.lemma_lb`, `Papers.arxiv_2302_09652.lemma_lb_bundles`, `Papers.arxiv_2302_09652.lemma_lb_bundles_backbone` | General duplication blackboard lower bound `Ω(s + m log s)` via fooling sets / combinatorial rectangles |
| `thm:spanner-lb-non` (`main.tex:454`) | `Papers.arxiv_2302_09652.thm_spanner_lb_non` | `Ω(s + n^{1+1/k} + n^{1+1/k} s^{-1/2 - 1/(2k)} log s)` non-duplication blackboard lower bound for `(2k - 1)`-spanners via `⌈√s⌉`-cloud vertex blowup, explicitly conditioned on `ErdosGirthConjecture k` |
| `thm:mcb` (`main.tex:571`) | `Papers.arxiv_2302_09652.thm_mcb_lower`, `Papers.arxiv_2302_09652.thm_mcb_upper`, `Papers.arxiv_2302_09652.thm_mcb_two_sided` | Unconditional proof of the Matrix Chernoff Bound under standard Lean axioms |
| `thm:conductance` (`main.tex:704`) | `Papers.arxiv_2302_09652.thm_conductance`, `Papers.arxiv_2302_09652.kWayExpansion_sparsifier_bounds`, `Papers.arxiv_2302_09652.normLapEigenvalue_sparsifier_bounds`, `Papers.arxiv_2302_09652.clusterGapRatio_sparsifier_bounds` | Preservation of cut weights, degrees, conductances, `k`-way expansion `ρ_G(k)` (`[0.5, 2]`), normalized Laplacian eigenvalues (`[0.5, 2]`), and cluster-gap ratio `Υ_G(k)` (`[0.25, 4]`) under `(1 + ε)`-spectral sparsification (`ε ≤ 1/3`) |
| `thm:spectralclustering` (`main.tex:711`) | `Papers.arxiv_2302_09652.thm_spectralclustering`, `Papers.arxiv_2302_09652.thm_spectralclustering_of_partition` | Unconditional proof of `[PSZ15]` spectral clustering recovery under standard Lean axioms |
| `thm:bfs` (`main.tex:783`) | `Papers.arxiv_2302_09652.thm_bfs_diameter`, `Papers.arxiv_2302_09652.thm_bfs_heavy_light` | Exact blackboard BFS tree protocols in `O((D + 1)s + n log n)` and `O(s + n √s log n)` bits; see Formalization Note 4 |
| `thm:+2u` (`main.tex:828`) | `Papers.arxiv_2302_09652.thm_plus2_upper` | Randomized blackboard `+2`-spanner protocol in `O~(s + n √(n + s))` bits; see Formalization Note 5 |
| `lemma:sample` (`main.tex:837`) | `Papers.arxiv_2302_09652.lemma_sample`, `Papers.arxiv_2302_09652.lemma_sample_le_delta` | Hitting-set sampling bound `(1 - τ/n)^k ≤ exp(-k τ / n)` and union bound over `C` sets of size `≥ τ` |
| `cor:3u` (`main.tex:862`) | `Papers.arxiv_2302_09652.cor_3u` | Randomized blackboard `3`-spanner protocol in `O~(s + n √(n + s))` bits |
| `thm:+2l` (`main.tex:874`) | `Papers.arxiv_2302_09652.thm_plus2_lower` | Unconditional `Ω(s + n^{3/2} log s)` duplication blackboard lower bound for `+2`-spanners and `3`-spanners |
| `lemma:+2` (`main.tex:882`) | `Papers.arxiv_2302_09652.lemma_plus2` | Explicit girth-`≥ 6` projective-plane Levi graph `PG(2, p)` with `Ω(n^{3/2})` edges |
| `lemma:lb-non` (`main.tex:891`) | `Papers.arxiv_2302_09652.lemma_lb_non`, `Papers.arxiv_2302_09652.lemma_lb_non_bundles`, `Papers.arxiv_2302_09652.lemma_lb_non_bundles_backbone` | General non-duplication blackboard lower bound `Ω(s + m)` via transcript counting |
| `thm:+2l-non` (`main.tex:900`) | `Papers.arxiv_2302_09652.thm_plus2_lower_non` | Unconditional `Ω(s + n^{3/2})` non-duplication blackboard lower bound for `+2`-spanners and `3`-spanners |
| `thm:+kub` (`main.tex:910`) | `Papers.arxiv_2302_09652.thm_plus_k_upper` | Randomized blackboard `+a`-spanner (`a ≥ 2`) protocol in `O~(s + n √(n + s))` bits |
| `thm:+kl` (`main.tex:916`) | `Papers.arxiv_2302_09652.thm_plus_k_lower` | Unconditional `Ω(s + n^{4/3 - ε} log s)` duplication blackboard lower bound for `+k`-spanners (`k ≥ 1`, `ε > 0`); see Formalization Note 6 |
| `thm:+kl-non` (`main.tex:922`) | `Papers.arxiv_2302_09652.thm_plus_k_lower_non` | Unconditional `Ω(s + n^{4/3 - ε})` non-duplication blackboard lower bound for `+k`-spanners (`k ≥ 1`, `ε > 0`); see Formalization Note 6 |

## Formalization Notes

During formalization of `arXiv:2302.09652` (`main.tex`), several subtle issues in intermediate pseudocode steps and proof-reduction details were identified. In every case, the headline theorems hold unconditionally (or under the stated `ErdosGirthConjecture` hypothesis) once the affected intermediate step is refined; below we record each point together with its compiling Lean witness and the exact repair formalized.

1. **Incremental vs. full-graph retransmission in blackboard spanner algorithms (`main.tex:299`, `alg:spanner-unweighted` `main.tex:547`)**:
   Line 8 of `alg:spanner-unweighted` (`main.tex:547`) and the blackboard adaptation description (`main.tex:299`) write *"Transmit the updated $H$ to the blackboard"* whenever a site inserts an edge. If each of `m` sites retransmits the entire accumulated edge set `H` rather than only its newly inserted edges, total communication is `∑_{j=1}^m j = m(m + 1) / 2 = Θ(m²)` edges rather than `O(m)` (witnessed by `Papers.arxiv_2302_09652.retransmit_full_spanner_quadratic_cost`). Broadcasting only newly inserted edges (plus a 1-bit done marker per site) recovers the exact `O~(s + n^{1 + 1/k})` bit bound in `Papers.arxiv_2302_09652.thm_spanner_bl_weighted` and `Papers.arxiv_2302_09652.thm_spanner_bl_unweighted`.

2. **Per-site sampling equation and loop-bound scaling in `alg:light` (`main.tex:319`, `339`, `641`)**:
   - Line 5 of `alg:light` (`main.tex:339`) defines per-site sampling probability `p_e` by `1 - (1 - p_e · r_e)^s = 0.25` and updates `r'_e = p_e · r_e` across iterations of `alg:ss`. First, once `r_e < 1 - 0.75^{1/s}`, no `p_e ∈ [0, 1]` satisfies `1 - (1 - p_e · r_e)^s = 0.25` (`Papers.arxiv_2302_09652.alg_light_small_r_no_solution`). Second, when `s ≥ 2` and an edge is sampled independently at all `s` sites with fixed probability `p_e`, the probability that it survives to round 2 and is sampled again does not equal `1 - (1 - p_2 · p_1 · r_e)^s` when `r_e = 1` (`Papers.arxiv_2302_09652.alg_light_iter2_counterexample`), because duplicated copies are independently subsampled rather than coupled by a single shared coin.
   - Similarly, the `⌊1 / (ε² log n)⌋` bundle count in `alg:light` (`main.tex:327`) can floor to `0` when `ε² log n > 1` (`Papers.arxiv_2302_09652.alg_light_floor_zero_counterexample`).
   - **Repair**: Using a shared public random hash `ω : Fin T → Sym2 (Fin n) → Fin 4` (with `repairedSampleProb` and explicit `t ≥ 1` bundles per round, `1/4` retention probability per peeling round, weight rescaling `4^r · w_e`, and `t`-bundle peeling on `2^r`-scaled remaining edges), every edge is sampled identically across all sites holding it regardless of duplication multiplicity, preserving exact unbiasedness `E[H] = G` and yielding the full `thm:distributed` guarantees in `Papers.arxiv_2302_09652.thm_distributed_bb` and `Papers.arxiv_2302_09652.thm_distributed_mp`.

3. **Unconditional `O(log ρ)` round count vs. `O(log n)` in `thm:distributed` (`main.tex:359, 375`)**:
   `alg:ss` runs `⌈log ρ⌉` peeling iterations where `ρ = max_{e} R_eff(G; e) · w_e` (`main.tex:359`), and `thm:distributed` states communication `O~(n + s)` / `O~(n · s)` without constraining `ρ` (`main.tex:375`). If the ratio of edge weights (or effective resistances via `w_max / w_min`) is arbitrary, `log ρ` is unbounded as a function of `n` (`Papers.arxiv_2302_09652.thm_distributed_rho_log_counterexample`). In our formalization (`thm_distributed_bb` and `thm_distributed_mp`), we expose the exact number of weight scales `numScales` (`w_e ∈ (W_max / 2^numScales, W_max]`) and peeling rounds `T` explicitly in both the communication bound and the failure probability `2 T n exp(-(ε / (2 T))² t / (12 (4k - 2))) + |E(G)| (1/4)^T`, which specializes immediately to `O~(n + s)` / `O~(n · s)` whenever `numScales = O(log n)` and `T = O(log n)` (in particular for polynomially bounded weights).

4. **Per-level marker cost and disconnected graphs in `alg:bfs` (`main.tex:756–775`)**:
   In `alg:bfs` (`main.tex:756`), every site transmits a 1-bit marker at every BFS level `ℓ` in which it contributes no frontier edge, and the loop terminates only when `|C| = n`. On an `n`-vertex path graph `P_n` held by a single site, the remaining `s - 1` sites emit `n (s - 1)` marker bits (`Papers.arxiv_2302_09652.literal_bfs_path_marker_cost`), exceeding `O(s + n log n)` when `s = Θ(n)`; moreover, on disconnected graphs `|C|` never reaches `n` (`Papers.arxiv_2302_09652.literal_bfs_disconnected_unreachable`).
   - **Repair**: Terminating as soon as a BFS frontier is empty yields exact eccentricity-bounded BFS in `(D_ecc + 2) s + (n + 1)(1 + edgePairBits n)` bits (`Papers.arxiv_2302_09652.thm_bfs_diameter`), and combining Phase 1 light-edge collection (`deg ≤ τ`) with Synchronized Heavy-Frontier Multi-BFS (`Papers.arxiv_2302_09652.thm_bfs_heavy_light`) achieves `O(s + n √s log n)` bits on arbitrary graphs (including disconnected graphs).

5. **Per-vertex marker cost in Phase 1 of `alg:+2` (`main.tex:804–812`)**:
   Scanning vertices `v ∈ V` sequentially and having each site `S_i` transmit a marker whenever it has no incident edge to `v` (`main.tex:804–812`) incurs `s · n` marker bits on an empty graph (`Papers.arxiv_2302_09652.literal_alg_plus2_phase1_marker_cost`), exceeding `O~(s + n √(n + s))` whenever `s = Θ(n²)`. Replacing the vertex-by-vertex loop with a single-pass site-by-site budget-based light-edge collector (`bbLightCollect`) reduces Phase 1 marker overhead from `s · n` to `s` bits and achieves the exact `O~(s + n √(n + s))` bound in `Papers.arxiv_2302_09652.thm_plus2_upper`, `cor_3u`, and `thm_plus_k_upper`.

6. **Single-edge vs. disjoint-bundle reduction for `+k`-spanner lower bounds (`main.tex:908`, `thm:+kl`, `thm:+kl-non`)**:
   `main.tex:908` sketches deriving `thm:+kl` and `thm:+kl-non` by applying `lemma:lb` and `lemma:lb-non` directly to a graph `F` of size `Ω(n^{4/3 - o(1)})` whose only `+k`-spanner is `F` itself. However, for every `k ≥ 5`, any simple graph `F` with no proper `+k`-spanner must have girth `≥ 6` (actually no edge can belong to a cycle of length `≤ k + 2`, so for `k ≥ 5` girth is `≥ 8`), which by the Moore bound forces `|E(F)| ≤ n · (n^{1/3} + 1)` — strictly below `Ω(n^{4/3 - ε})` (`Papers.arxiv_2302_09652.no_proper_plus_k_spanner_edge_bound`).
   - **Repair**: Using the backbone-extended disjoint-bundle versions `lemma_lb_bundles_backbone` and `lemma_lb_non_bundles_backbone` together with an explicit deterministic layered quadratic-weight obstacle graph with bipartite `K_{M, M}` port-switching gadgets (`AbboudBodwinGraph.lean`, `AbboudBodwin.lean`), we construct `Ω_{k,ε}(n^{4/3 - ε})` pairwise edge-disjoint bundles `B_p` such that every `+k`-spanner must contain at least one edge from every present bundle `B_p`, proving `thm_plus_k_lower` (`Ω(s + n^{4/3 - ε} log s)`) and `thm_plus_k_lower_non` (`Ω(s + n^{4/3 - ε})`) unconditionally under standard Lean axioms.
