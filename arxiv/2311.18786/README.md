# `arXiv:2311.18786` Formalization

Lean 4 (`v4.36.0`, `module` system, standard Lean axioms) formalization of:

> David Fabian, Patrick Morris, and Tibor Szabó,
> *Slow graph bootstrap percolation II: Accelerating properties*,
> `arXiv:2311.18786` (`Paper_II.tex`).

## Formalization Notes

Formalization notes identified during the Lean 4 formalization of `Paper_II.tex`
(*Slow graph bootstrap percolation II: Accelerating properties*, Fabian–Morris–Szabó), documented
.

### Formalization notes (False Literal Source Claims)

#### 1. Omitted `1 ≤ δ(H)` Hypothesis in `lem:growing_clique`

1. **Source location**: `Paper_II.tex`, lines 770–776
   (`Lemma \ref{lem:growing_clique}`).
2. **Counterexample explanation**: Lemma `lem:growing_clique` defines $r := v(H) - 1$ and
   $\delta := \delta(H)$ for an arbitrary graph $H$, assuming only that $\{v_1, \dots, v_r\}$ is a
   clique in $G$ and every later vertex $v_i$ ($i > r$) has at least $\delta - 1$ earlier
   neighbours. When $\delta(H) = 0$ (for instance $H = \overline{K}_2$, the edgeless $2$-vertex
   graph), $r = 1$, $\delta - 1 = 0$ (clamped in $\mathbb{N}$), and $G = \overline{K}_3$ trivially
   satisfies both hypotheses; yet $\overline{K}_2$-bootstrap percolation adds zero edges, so
   $(G_{n - r}) = \overline{K}_3 \ne K_3$.
3. **Compiling Lean counterexample**:
   `SimpleGraph.exists_growing_clique_sharpness_minDegree_zero` in
   `PaperLib/Combinatorics/SimpleGraph/BootstrapPercolation/Structural.lean`.
4. **Sharp amended theorem**:
   `SimpleGraph.growing_clique` in
   `PaperLib/Combinatorics/SimpleGraph/BootstrapPercolation/Structural.lean` adds the sharp
   minimal hypothesis `(hδ : 1 ≤ H.minDegree)` (note that the invocation inside `thm:23bound` has
   $2 \le \delta(H)$, so the theorem's main proof is unaffected).

#### 2. Omitted `n ≥ 6` Bound over `ℝ` in `fact:K6noK7`

1. **Source location**: `Paper_II.tex`, lines 992–994
   (`Fact \ref{fact:K6noK7}`).
2. **Counterexample explanation**: Fact `fact:K6noK7` claims that for **all** $n \in \mathbb{N}$
   there exists a $K_6$-process $(\tilde G_i)_{i \ge 0}$ on an $n$-vertex graph $\tilde G$ with
   $\tau_{K_6}(\tilde G) \ge n^2 / 2000$ and $\tilde G_i$ $K_7$-free. Over $\mathbb{R}$, this
   fails for $1 \le n \le 5$: no $n$-vertex graph can host an injective map from $K_6$, so
   $\tau_{K_6}(\tilde G) = 0 < n^2 / 2000$.
3. **Compiling Lean counterexample**:
   `SimpleGraph.not_exists_k6_bootstrap_real_quadratic_of_lt_six` in
   `PaperLib/Combinatorics/SimpleGraph/BootstrapPercolation/CliqueLowerBound.lean`.
4. **Sharp amended theorems**:
   - Real inequality for all $n \ge 6$ (and trivially at $n = 0$):
     `SimpleGraph.exists_k6_bootstrap_quadratic_k7_free` in
     `PaperLib/Combinatorics/SimpleGraph/BootstrapPercolation/CliqueLowerBound.lean`.
   - Natural floor-division variant valid for all $n \in \mathbb{N}$:
     `SimpleGraph.exists_k6_bootstrap_nat_quadratic_k7_free` in
     `PaperLib/Combinatorics/SimpleGraph/BootstrapPercolation/CliqueLowerBound.lean`.

#### 3. Off-by-One Minimum Degree of `H'_k` at `k = 3` in Section `sec:connect`

1. **Source location**: `Paper_II.tex`, line 373 (remark
   immediately after `Example \ref{ex:H'k}`).
2. **Counterexample explanation**: The prose asserts that $\delta(H'_k) = k - 1$ for every
   $k \ge 3$. However, for $k = 3$, $H'_3$ has $2k - 2 = 4$ vertices consisting of two triangles
   $\{0, 1, 2\}$ and $\{0, 1, 3\}$ sharing the edge $\{0, 1\}$ together with the cross-edge
   $\{2, 3\}$. Thus $H'_3 \cong K_4$, which has $\delta(H'_3) = 3 \ne 3 - 1 = 2$.
3. **Compiling Lean counterexample**:
   `SimpleGraph.gluedCliquesGraph_three_minDegree` in
   `Papers/arxiv_2311_18786/ConnectivityUpperBound.lean` (`(gluedCliquesGraph 3).minDegree = 3`).
4. **Sharp amended theorems**:
   - Exact minimum degree identity for all $k \ge 4$: `SimpleGraph.gluedCliquesGraph_minDegree_eq` in
     `Papers/arxiv_2311_18786/ConnectivityUpperBound.lean`.
   - Sufficient lower bound $2 \le \delta(H'_k)$ for all $k \ge 3$ (preserving Example `ex:H'k`):
     `SimpleGraph.gluedCliquesGraph_two_le_minDegree` and
     `SimpleGraph.isTheta_maxBootstrapTime_gluedCliquesGraph` (`Papers/arxiv_2311_18786/MainTheorems.lean`).

#### 4. Omitted Hypotheses in `clm:growing_complete_bipartite_graph`

1. **Source location**: `Paper_II.tex`, lines 876–882
   (`Claim \ref{clm:growing_complete_bipartite_graph}`).
2. **Counterexample explanation**: Claim `clm:growing_complete_bipartite_graph` omits three
   hypotheses required by its proof and true of the intended application in `thm:23bound`:
   - (a) $1 \le \delta(H)$ (otherwise, for $H = \overline{K}_2$ on $n = 3$ vertices with $K_{1, 1}$
     between $\{v_0\}$ and $\{v_1\}$ plus an isolated vertex $v_2 \in X$, no edges are added);
   - (b) $H$ is bipartite (for non-bipartite $H = K_4$, a bipartite $7$-vertex host $G$ with
     complete $K_{3,3}$ on $\{0,1,2\} \times \{3,4,5\}$ and $6 \in X$ joined to $\{3,4\} \subseteq Y$
     has $2 = \delta(K_4) - 1$ earlier $Y$-neighbours for $6$, yet every $K_4 - e$ contains $K_3$
     and cannot embed in bipartite $G$, so $G$ is $K_4$-stable and misses edge $\{6, 5\}$);
   - (c) $G$ is initially complete between $\{v_1, \dots, v_r\}$ and $\{v_{r+1}, \dots, v_{2r}\}$
     (for $H = C_4$ with $\delta = 2$, $r = 3$, and $G$ a single edge $\{3, 6\}$ on $7$ vertices
     with $X = \{0,1,2,6\}$, $Y = \{3,4,5\}$, vertex $6$ has $1 = \delta - 1$ neighbour in $Y$, yet
     $G$ has only $1$ edge while $C_4 - e$ has $3$ edges, so $G$ is $C_4$-stable).
3. **Compiling Lean counterexamples** (all satisfying `G.IsBipartiteWith X Y` and every remaining
   hypothesis of Claim `clm:growing_complete_bipartite_graph`):
   - `SimpleGraph.exists_growing_complete_bipartite_sharpness_minDegree_zero` (`MainTheorems.lean`)
   - `SimpleGraph.exists_growing_complete_bipartite_sharpness_not_isBipartite` (`MainTheorems.lean`)
   - `SimpleGraph.exists_growing_complete_bipartite_sharpness_not_initComplete` (`MainTheorems.lean`)
4. **Sharp amended theorem**:
   `SimpleGraph.growing_complete_bipartite_graph` in `Papers/arxiv_2311_18786/MinTwoMaxThree.lean`
   explicitly includes `(hδ : 1 ≤ H.minDegree)`, `(hbipH : H.IsBipartite)`, and `hcb₀` (while
   strictly generalizing `G.IsBipartiteWith X Y` to `Disjoint X Y`).

### Non-Formalization note Technical Clarifications in Formalized Proofs

These source statements are mathematically **true**, requiring only minor clarifications in proof
details:

- **`lem:trees` / `prop:tree_many_univ` / `clm:trees_finaliteration` (`Trees.lean`)**:
  - In `clm:trees_finaliteration` (line 719), the copy $T_0 \subseteq G_{i+1}$ completed at step
    $i + 1$ may lack one edge from $G_i$, weakening the edge count by $1$ to $(\delta^* + 3)k - 1 \le
    k + |B| - 1$, which still contradicts $k \ge 1$.
  - In `prop:tree_many_univ` (lines 650–653), the stage decomposition uses $\delta \ge 2$; when
    $\delta = 1$, Stage (i) already makes $U_1$ complete-bipartite to $V(G) \setminus U_1$ and one
    extra step makes all $n - |U| \ge |U| + \delta - 2$ vertices outside $U_1$ universal.
  - In Stage (ii) of `prop:tree_many_univ` (line 684), the $T[U]$-process starts at
    $t_1 = 1 + 2\lceil \mathrm{ht}_z(T)/2 \rceil$, so the new copy occurs at
    $i_2 \in [t_1 + 1, t_1 + \mu + 1]$.
- **`ex:star` (`Examples.lean`)**: At step $i = t - 2$ (for $t \ge 3$), both vertices of the
  $K_{1, 1}$ component reach degree $t - 2$ simultaneously and become universal; the stated
  equality $M_{K_{1, t-1}}(n) = t - 1$ holds unconditionally for all $n \ge \binom{t}{2} + 1$.
- **`clm:min2max3_free` (`MinTwoMaxThree.lean`)**: For $\delta \ge 3$, intermediate vertices in
  layers $j_0 < k < j_1$ lie outside the $\le 2$ endpoints of $e$ already accounted for in layers
  $j_0$ and $j_1$, hence have degree $\ge \delta = d + 1$ and must have $\ge 1$ neighbour in layer
  $k - 1$.
- **Isolated-vertex invariance (`Basic.lean`)**: As noted in §4 (line 864), isolated vertices gain
  no neighbours only when $2 \le \delta(H)$; `SimpleGraph.bootstrapTime_sum_bot` and
  `SimpleGraph.maxBootstrapTime_mono_of_two_le_minDegree` include `(hδ : 2 ≤ H.minDegree)`, with
  sharpness witnessed by `SimpleGraph.exists_nontrivial_isBootstrapSimulation_and_not`
  (`Structural.lean`).

## Source & Attribution

- **Title**: *Slow graph bootstrap percolation II: Accelerating properties*
- **Author(s)**: David Fabian, Patrick Morris, Tibor Szabó
- **Copyright**: Copyright © 2023 David Fabian, Patrick Morris, Tibor Szabó (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.18786 (`arXiv:2311.18786`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Inventory

### Layer 3 — Reusable `PaperLib` Infrastructure

Outline: `PaperLib/Combinatorics/SimpleGraph/BootstrapPercolation`  
Umbrella: `PaperLib/Combinatorics/SimpleGraph/BootstrapPercolation.lean` (`51` LOC)

| Module | LOC | Declarations | Role |
|:--- | ---: | ---: |:--- |
| `BootstrapPercolation/Basic.lean` | 764 | 81 | `bootstrapStep`, `bootstrapIter`, `IsBootstrapStable`, `bootstrapTime`, `bootstrapClosure`, `maxBootstrapTime`, isolated-vertex invariance |
| `BootstrapPercolation/Structural.lean` | 594 | 14 | Copy chain `lem:seq`, self-percolation `obs:self perc`, `IsBootstrapSimulation`, `growing_clique` (`lem:growing_clique`), star bound `lem:star`, witnesses |
| `BootstrapPercolation/CliqueLowerBound.lean` | 1000 | 5 | Standard Lean axioms triangle-necklace construction for `fact:K6noK7` ($n \ge 6$ over $\mathbb{R}$, all $n$ over $\mathbb{N}$, $K_7$-free, $n < 6$ sharpness, `Fin 30` witness) |
| `BootstrapPercolation/TreeCover.lean` | 797 | 32 | Rooted subtree height, non-leaf minimum vertex cover `lem:trees_vertexcover`, vertex cover bound $\tau(T) \le \lfloor t/2 \rfloor$, diameter-midpoint root selection |
| `BootstrapPercolation/Conjectures.lean` | 337 | 27 | Standard Lean axioms canonical `Prop` predicates (`TreeBootstrapLinearConjecture`, `TreeBootstrapGrowthConjecture`, `TreewidthTwoBootstrapLinearConjecture`), base cases & conditional consequences |

### Layer 4 — Paper Formalization (`Papers.arxiv_2311_18786`)

Umbrella: `Papers/arxiv_2311_18786.lean`

| Module | LOC | Declarations | Source Sections / Items |
|:--- | ---: | ---: |:--- |
| `Trees.lean` | 1411 | 6 | §3 (`obs:trees_core`, `lem:trees_almostuniversal`, `clm:trees_finaliteration`, `prop:tree_many_univ`, `thm:trees`) |
| `MinTwoMaxThree.lean` | 1316 | 8 | §4 (`clm:min2max3_free`, repaired `clm:growing_complete_bipartite_graph`, `thm:23bound` general + bipartite) |
| `CompleteBipartite.lean` | 699 | 10 | §5 (`clm:k2s_nbr`, `clm:k2s_blocks1`, `clm:k2s_blocks2`, `prop:k2s_upper` upper bound & $K_{2,s}$ degrees) |
| `DiamondChain.lean` | 1293 | 10 | §6 (`obs:H'-self-stable `, `clm:counter_embedding`, 18-vertex diamond chain & bipartite host locking) |
| `SimulationConstructions.lean` | 1011 | 24 | §6 (`thm:simulate`, `lem:cyclechord`, `thm:counterexample`) |
| `ConnectivityUpperBound.lean` | 904 | 17 | §1.3 & §7 (`clm:superlinear_3connected`, `clm:index upper bd`, `thm:girth_construction`, `ex:H'k` + `k = 3` formalization note) |
| `Examples.lean` | 1214 | 15 | §1.2 & §8 (`ex:clique pendent edge`, `ex:star`, `ex:triangles`, `fig:23counterexample`) |
| `MainTheorems.lean` | 672 | 24 | $\Theta(n)$ characterizations ($K_{2,s}$, $H'_k$, $K_5^-$), $M^*(t)$ bounds, $\mathrm{tw}(K_{2,s}) = 2$, and sharpness witnesses for `clm:growing_complete_bipartite_graph` |

## Source-to-Lean Correspondence Summary

| Source Label (`Paper_II.tex`) | Primary Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| `def:maxruntime` | `SimpleGraph.maxBootstrapTime` | Faithful |
| `thm:trees`, `prop:tree_many_univ`, `clm:trees_finaliteration`, `lem:trees_almostuniversal`, `obs:trees_core`, `lem:trees_vertexcover`, `lem:star` | `SimpleGraph.maxBootstrapTime_tree_le`, `SimpleGraph.exists_many_universal_of_lt_bootstrapTime`, `SimpleGraph.exists_new_universal_of_exact_universal_card`, `SimpleGraph.adj_bootstrapIter_of_mem_minVertexCover`, `SimpleGraph.bootstrapStep_adj_of_tree_replace`, `SimpleGraph.IsTree.exists_minVertexCover_no_leaves`, `SimpleGraph.maxBootstrapTime_starGraph_le` | Faithful |
| `ex:clique pendent edge` | `SimpleGraph.maxBootstrapTime_cliquePendantGraph_le` | Faithful |
| `thm:23bound`, `clm:min2max3_free` | `SimpleGraph.isBigO_id_maxBootstrapTime_of_minDegree_two_maxDegree_three`, `SimpleGraph.exists_isBipartite_linear_bootstrapTime`, `SimpleGraph.layeredGraph_free_of_connectedComponent_deleteEdge` | Faithful |
| `lem:growing_clique` | `SimpleGraph.growing_clique` (+ `exists_growing_clique_sharpness_minDegree_zero`) | Formalization note repaired (`## Formalization Notes` #1) |
| `clm:growing_complete_bipartite_graph` | `SimpleGraph.growing_complete_bipartite_graph` (+ 3 sharpness counterexamples in `MainTheorems.lean`) | Formalization note repaired (`## Formalization Notes` #4) |
| `prop:k2s_upper`, `clm:k2s_nbr`, `clm:k2s_blocks1`, `clm:k2s_blocks2` | `SimpleGraph.isTheta_maxBootstrapTime_completeBipartiteGraph_two`, `SimpleGraph.maxBootstrapTime_completeBipartiteGraph_two_le`, `SimpleGraph.k2s_neighborSet_subset_succ`, `SimpleGraph.k2s_isCompleteBetween_of_edge`, `SimpleGraph.k2s_isClique_of_edge`, `SimpleGraph.k2s_exists_coarser_partition` | Faithful / Generalizes |
| `def:simulation`, `obs:simulate` | `SimpleGraph.IsBootstrapSimulation`, `SimpleGraph.IsBootstrapSimulation.bootstrapTime_eq` | Faithful |
| `fact:K6noK7` | `SimpleGraph.exists_k6_bootstrap_quadratic_k7_free`, `SimpleGraph.exists_k6_bootstrap_nat_quadratic_k7_free` (+ `not_exists_k6_bootstrap_real_quadratic_of_lt_six`) | Formalization note repaired (`## Formalization Notes` #2) |
| `thm:simulate`, `lem:cyclechord`, `obs:H'-self-stable `, `clm:counter_embedding`, `thm:counterexample` | `SimpleGraph.exists_connected_minDegree_eq_quadratic_bootstrap`, `SimpleGraph.exists_chordedSixCycle_bipartite_linear_process`, `SimpleGraph.diamondChainGraph_isBootstrapStable`, `SimpleGraph.diamondChainGraph_deleteEdge_embedding_eq`, `SimpleGraph.exists_connected_minDegree_one_maxDegree_three_linear_bootstrap` | Faithful |
| `thm:girth_construction`, `lem:seq`, `obs:self perc`, `clm:superlinear_3connected`, `clm:index upper bd`, `K_5^-`, `ex:H'k` | `SimpleGraph.isBigO_maxBootstrapTime_id_of_vertexConnectivity_le_two`, `SimpleGraph.exists_bootstrap_copy_seq`, `SimpleGraph.bootstrapClosure_eq_top_of_self`, `SimpleGraph.isClique_union_bootstrapIter_of_vertexConnectivity_le_two`, `SimpleGraph.isTheta_maxBootstrapTime_k5_minus_edge`, `SimpleGraph.isTheta_maxBootstrapTime_gluedCliquesGraph` | Faithful (with `k=3` note #3 repaired in `ConnectivityUpperBound.lean`) |
| `q:tree`, `ex:star`, `conj:tree`, `conj:ranges`, `conj:tw`, `sec:tree-width`, `ex:triangles` | `SimpleGraph.maxTreeBootstrapLimsup`, `SimpleGraph.sub_one_le_maxTreeBootstrapLimsup`, `SimpleGraph.maxTreeBootstrapLimsup_le`, `SimpleGraph.maxBootstrapTime_starGraph_eq_eventually`, `SimpleGraph.TreeBootstrapLinearConjecture`, `SimpleGraph.TreeBootstrapGrowthConjecture`, `SimpleGraph.TreewidthTwoBootstrapLinearConjecture`, `SimpleGraph.treewidth_completeBipartiteGraph_two`, `SimpleGraph.maxBootstrapTime_trianglesCounterexampleGraph_le` | Faithful |

## Verification

- `sorry` count: `0`
- Axioms: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across all `PaperLib` and `Papers` modules.
- Build & lint commands:
  ```bash
  lake build PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation
  lake exe runLinter --no-build
  lake exe module-system PaperLib Papers
  lake exe axioms --module 'Papers.arxiv_2311_18786'
  lake exe axioms --module PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation
  ```
