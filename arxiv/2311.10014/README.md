# On the Number of Shortest Paths in Graphs (`arXiv:2311.10014v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Number of Shortest Paths in Graphs* by Itai Benjamini and Elad Tzalik (`arXiv:2311.10014v1`, staged arXiv version dated 2023-11-16).

All declarations live strictly inside `namespace Papers.arxiv_2311_10014`. Every theorem, construction, special case, sharpness witness, and counterexample builds with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — using zero external axioms or megatheorems. The paper's two open conjectures and two open problems (`OddDeltaEvenTConjecture`, `simpleGraphMaxShortestPaths`, `MinimalFillingsConjecture` for `d ≥ 1` — `d = 0` holds trivially since `simplicialBoundary K 0 = 0` — and `CubicalMinimalFillingsQuestion`, scoped to `𝔽₂` coefficients, irreducible cubical fillings `isIrreducibleCubicalFilling`, and high-probability parameters `∃ p₀ ∈ (0, 1), ∀ p ∈ (p₀, 1)` to avoid infinite zero-weight `2`-sphere fillings below plaquette percolation) are formalized faithfully as definitions/predicates alongside proved base cases, upper/lower bounds, and concrete witnesses.

## Formalization Notes

Formalization notes for *On the Number of Shortest Paths in Graphs* (`arXiv:2311.10014v1`, staged arXiv version dated 2023-11-16, compiled source `main.tex`). All counterexamples and amended statements below are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Theorem 1 Boundary at `t = 0` (`x = y`, `Δ ≤ 1`) and Indexing Typos (`main.tex:89-92, 116, 125`)

- **Compiled source text**: Theorem 1 (`main.tex:89-92`) states without restricting `(Δ, x, y)` that `n_G(x, y) ≤ Δ · (⌊Δ/2⌋ ⌈Δ/2⌉)^((t - 1)/2)` where `t = d_G(x, y)`. In addition, Eq. (2) (`main.tex:116`) writes `H(E_i | X_{i+1}, E_{i+1}, ..., X_t)` instead of conditioning starting at `X_i`, and Eq. (3) (`main.tex:125`) writes `H(E_{i-1} | X_i)` instead of `H(E_{i+1} | X_i)`.
- **Discrepancy at `t = 0` (`x = y`) and `Δ ≤ 1`**: When `x = y` (`t = 0`) and `Δ ≤ 1`, `⌊Δ/2⌋ = 0` so `(⌊Δ/2⌋ ⌈Δ/2⌉)^((0 - 1)/2)` evaluates `0^(-1/2)` (undefined as a real reciprocal, and `0` under real `rpow`), whereas `n_G(x, x) = 1` for every vertex `x ∈ V(G)`. By contrast, whenever `2 ≤ Δ`, `⌊Δ/2⌋ ⌈Δ/2⌉ ≤ (Δ / 2)^2` gives `Δ · (⌊Δ/2⌋ ⌈Δ/2⌉)^(-1/2) ≥ 2 > 1 ≥ n_G(x, x)`, so the printed inequality continues to hold even at `x = y`.
- **Lean witnesses (`Papers/arxiv_2311_10014/EntropyBound.lean`)**:
  - `exists_theorem1Bound_lt_self_delta_zero` (`K_1`, `Δ = 0`, `n_G(x, x) = 1 > 0 = theorem1Bound 0 0`).
  - `exists_theorem1Bound_lt_self_delta_one` (`K_2`, `Δ = 1`, `n_G(0, 0) = 1 > 0 = theorem1Bound 1 0`).
- **Formalization repair**: `counting_shortest_paths` includes the sharp hypothesis `2 ≤ Δ ∨ x ≠ y` (covering `x = y` for all `2 ≤ Δ` via `theorem1Bound_zero_ge_two` as well as all `x ≠ y` for all `Δ ≥ 0`), `counting_shortest_paths_sq_le` holds under `1 ≤ Δ ∨ x ≠ y`, and `shortestPathCount_self_le_one` (`n_G(x, x) ≤ 1`) and `counting_shortest_paths_abstract` (`n_G(x, y) ≤ 2 · (Δ / 2)^t`) hold unconditionally for all `x, y ∈ α` and all `Δ ≥ 0`. The entropy chain-rule proof in `EntropyBound.lean` uses the corrected conditioning index `X_i` and forward shift `E_{i+1}` matching `main.tex:120, 131`.

---

### 2. Random Walk Transition Bound Requires Symmetric Weights (`main.tex:171-174`)

- **Compiled source text**: Section 2 (`main.tex:171-174`) considers a random walk on a weighted graph approximated by rational weights in `(1 / Δ) ℤ`, concludes `(P^t)_{x,y} ≤ (1/2)^(t - 1)` at the minimal hitting step `t`, and writes "letting `Δ` go to `0`" (a typographical slip for `1 / Δ → 0`, i.e., `Δ → ∞`).
- **Discrepancy for row-normalized simple random walks**: The standard degree-normalized simple random walk (`P_{u, v} = 1 / deg(u)` for adjacent vertices `u ~ v`) has asymmetric transition probabilities when vertex degrees vary and can exceed `(1/2)^(t - 1)` at the minimal step `t`.
- **Lean witness (`Papers/arxiv_2311_10014/RandomWalkAndConjectures.lean`)**:
  - `srwCounterexampleGraph` (`Fin 6` simple graph with edges `0–1`, `1–{2, 3, 4}`, and `{2, 3, 4}–5`), transition matrix `srwCounterexampleMatrix` (`isStochasticMatrix_srwCounterexampleMatrix`), `srwCounterexampleMatrix_pow_lt_three` (`(P^k)_{0, 5} = 0` for `k < 3`), and `srwCounterexample_gt_bound` (`(P^3)_{0, 5} = 3 / 8 > 1 / 4 = (1 / 2)^(3 - 1)`).
- **Formalization repair**: `symmetric_substochastic_pow_le` (and `symmetric_stochastic_pow_le`) states the bound for nonnegative **symmetric** substochastic matrices (`P u v = P v u` and `∑ v, P u v ≤ 1`), where multiplying by `Δ` produces an undirected multigraph of uniform maximum degree `≤ Δ`, and carries out the `Δ → ∞` rational floor approximation rigorously.

---

### 3. Exact Shortest-Path Count in the Simple-Graph Biclique Blowups (`main.tex:177-179`, Footnote 2)

- **Compiled source text**: Section 2 (`main.tex:177-179`) blows up `C_{2t}` by replacing each vertex with `Δ / 2` vertices and each edge with a complete bipartite graph `K_{Δ/2, Δ/2}` (for even `Δ`), and in Footnote 2 for odd `Δ = 2k + 1` replaces each vertex by `⌈Δ/2⌉ = k + 1` vertices and alternates complete bipartite graphs `K_{k+1, k+1}` with `k`-regular bipartite graphs, asserting at `L179` that two antipodal vertices have `(Δ / 2)^(t - 1)` shortest paths.
- **Discrepancies**:
  - **Even `Δ = 2k` (`t ≥ 2`)**: Two antipodal layers `0` and `t` on `C_{2t}` are connected by **two** vertex-disjoint antipodal branches (`0 → 1 → ... → t` and `0 → 2t - 1 → ... → t`), each contributing `(Δ / 2)^(t - 1)` shortest walks. Thus for `t ≥ 2` and `k ≥ 1` the exact count is `2 · k^(t - 1)` rather than `k^(t - 1)` (`k^0 = 1` holds only at `t = 1`).
  - **Odd `Δ = 2k + 1` (Footnote 2, `t ≥ 2, k ≥ 1`)**: Alternating `K_{k+1, k+1}` with a `k`-regular circulant bipartite graph gives exact antipodal shortest-path count `k^(t/2) (k + 1)^((t-1)/2) + k^((t+1)/2) (k + 1)^((t-2)/2)` (explicitly `2 k^(t/2) (k + 1)^(t/2 - 1)` for even `t`, and `(2k + 1) k^(t/2) (k + 1)^(t/2 - 1)` for odd `t`). This differs from `(Δ / 2)^(t - 1)` in both directions: at `t = 2` every `k ≥ 1` yields `2k > (2k + 1) / 2`, whereas for `Δ = 3` (`k = 1`) and `t = 8` the asymptotic base `√(k(k + 1)) < k + 1/2` yields `16 < (3 / 2)^7 = 2187 / 128`.
- **Lean witnesses (`Papers/arxiv_2311_10014/SimpleAndGirth.lean`)**:
  - Even `Δ`: `bicliqueBlowupEven_isRegularOfDegree`, `dist_bicliqueBlowupEven_antipodal`, `shortestPathCount_bicliqueBlowupEven_antipodal` (`= 2 * k^(t - 1)` for `t ≥ 2, k ≥ 1`), `exists_bicliqueBlowupEven_gt_claimed_count`, and `shortestPathCount_bicliqueBlowupEven_dist_one` (`= 1` at `t = 1`).
  - Odd `Δ`: `bicliqueBlowupOdd_isRegularOfDegree`, `dist_bicliqueBlowupOdd_antipodal`, `shortestPathCount_bicliqueBlowupOdd_antipodal` (`_even_t`, `_odd_t`, `_ge`), `exists_bicliqueBlowupOdd_gt_claimed_count` (`t = 2, k ≥ 1`), and `bicliqueBlowupOdd_lt_claimed_count_eight` (`t = 8, k = 1`).

---

### 4. Large-Girth Lower-Bound Construction via Cyclic `C_{2t}`-Lift (`main.tex:191`)

- **Compiled source text**: Section 2 (`main.tex:191`) suggests constructing a high-girth graph with `(Δ / 2)^(t - Θ(g))` shortest paths by replacing each edge of `C_{2t}` with a `(Δ / 2)`-regular bipartite graph of large girth.
- **Discrepancy under independent block replacement**: Replacing consecutive edges of `C_{2t}` with copies of a large-girth bipartite block independently (with aligned shores) creates `4`-cycles `(0, u) - (1, v₁) - (2, u) - (1, v₂) - (0, u)` spanning adjacent blocks whenever a vertex has degree `≥ 2`, collapsing the girth to `≤ 4` regardless of the single-block girth.
- **Lean witness & repair (`Papers/arxiv_2311_10014/LargeGirth.lean`)**:
  - `exists_bipartite_four_cycle_gluing` proves that gluing the `2`-regular girth-`6` bipartite graph `c6BipartiteBlock` along `C_{2t}` (`t ≥ 2`) produces a `4`-regular graph `c6CycleGluing t` with `(c6CycleGluing t).egirth ≤ 4`.
  - `exists_large_girth_many_shortest_paths` implements the repaired construction by taking a `(2k)`-regular simple graph `H` of girth `≥ g + 1` via Erdős–Sachs (`SimpleGraph.exists_erdos_sachs`), partitioning `H` into edge-disjoint cycles (`SimpleGraph.forall_even_degree_iff_hasCycleDecomposition`) to obtain a balanced Eulerian orientation (`indeg = outdeg = k`), and forming the cyclic `C_{2t}`-lift `H × C_{2t}`, which preserves girth `≥ g + 1`, is `(2k)`-regular, and attains `≥ k^t / erdosSachsBound (2k) (g + 1) ≥ k^(t - 3g)` shortest paths at distance `t` for `3g ≤ t`.

---

### 5. Sphere-Triangulation Degree Sum Holds Along Geodesics (`main.tex:201` vs `203`)

- **Compiled source text**: The proof of Proposition 4 (`main.tex:201`) states "We claim that `∀ v ≠ x, y` we have `deg_x(v) + deg_y(v) ≤ Δ - 2`", before deducing the inequality for neighbors of `x` and along shortest `x`-`y` paths (`main.tex:203`).
- **Discrepancy off shortest paths**: For vertices `v ≠ x, y` that do **not** lie on any shortest `x`-`y` path, `deg_x(v) + deg_y(v)` can exceed `Δ - 2` (and even `deg(v) - 2`).
- **Lean witness & repair (`Papers/arxiv_2311_10014/SphereTriangulation.lean`)**:
  - `pentagonalBipyramidComplex` constructs a `7`-vertex sphere triangulation (`IsSphereTriangulation`) of maximum degree `Δ = 5` with `dist 0 1 = 2`, where the off-geodesic vertex `2 ∉ {0, 1}` satisfies `deg_0(2) + deg_1(2) = 1 + 3 = 4 > 5 - 2` (`exists_sphereTriangulation_towardDegree_add_gt_sub_two`).
  - `towardDegree_add_towardDegree_le_sub_two_of_isInteriorVertex` proves `deg_x(v) + deg_y(v) ≤ deg(v) - 2 ≤ Δ - 2` for every interior vertex `v ≠ x, y` lying on a shortest `x`-`y` path (`edist x v + edist v y = edist x y`), via a direct cyclic-link two-cut argument on `K.vertexLink v` (`IsLinkCycle.exists_cyclic_enum`), which suffices to prove Proposition 4 (`counting_shortest_paths_sphere_triangulation`).

## Source & Attribution

- **Title**: *On the Number of Shortest Paths in Graphs*
- **Author(s)**: Itai Benjamini, Elad Tzalik
- **Copyright**: Copyright © 2023 Itai Benjamini, Elad Tzalik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.10014 (`arXiv:2311.10014v1`, 2023-11-16); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Overview & Module Correspondence

| Source location (`main.tex`) | Content | Lean module & key declarations |
|:--- |:--- |:--- |
| Abstract (`L81`), Theorem 1 (`L89-92`) | `n_G(x, y) ≤ Δ (⌊Δ/2⌋ ⌈Δ/2⌉)^((t-1)/2)` (`2 ≤ Δ ∨ x ≠ y`) & `2 (Δ/2)^t` | `Defs.lean`, `EntropyBound.lean`: `shortestPathCount`, `theorem1Bound`, `abstractBound`, `theorem1Bound_zero_ge_two`, `counting_shortest_paths`, `counting_shortest_paths_abstract` |
| Section 1 (`L96-158`) | Entropy chain-rule proof on uniform random shortest paths | `EntropyBound.lean`: `counting_shortest_paths_of_layer_prod_le`, `counting_shortest_paths_sq_le` |
| Section 2 (`L161-169`) | Alternating multigraph cycle `C_{2t,Δ}`, sharpness, Conjecture 2 & `t = 0, 2` cases | `TightExamples.lean`: `altCycleGraph`, `theorem1Bound_attained_of_even_delta_or_odd_dist`, `altCycleGraph_odd_delta_even_t_count`, `OddDeltaEvenTConjecture`, `counting_shortest_paths_odd_delta_dist_two` |
| Section 2 (`L171-174`) | Random walk minimal-step bound `(P^t)_{x,y} ≤ (1/2)^{t-1}` (repaired to symmetric substochastic matrices + `Fin 6` SRW counterexample) | `RandomWalkAndConjectures.lean`: `srwCounterexample_gt_bound`, `symmetric_substochastic_pow_le`, `symmetric_stochastic_pow_le` |
| Section 2 (`L175-183`) | Simple graph bounds (`t = 1, 2, ≥ 3`), even/odd biclique blowups & Footnote 2 witnesses, Question 3 | `SimpleAndGirth.lean`: `counting_shortest_paths_simple_dist_{one,two,ge_three}`, `bicliqueBlowupEven`, `bicliqueBlowupOdd`, `shortestPathCount_bicliqueBlowup{Even,Odd}_antipodal`, `simpleGraphMaxShortestPaths` |
| Section 2 (`L191`) | Large-girth upper bound, `4`-cycle block-gluing counterexample, cyclic `C_{2t}`-lift of Erdős–Sachs | `LargeGirth.lean`: `towardDegree_eq_one_of_two_mul_dist_lt_egirth`, `counting_shortest_paths_large_girth`, `exists_bipartite_four_cycle_gluing`, `exists_large_girth_many_shortest_paths` |
| Section 2, Proposition 4 (`L193-204`) | Sphere triangulation bound `Δ (⌊(Δ-2)/2⌋ ⌈(Δ-2)/2⌉)^((t-1)/2)`, octahedron sharpness, 7-vertex off-geodesic witness | `SphereTriangulation.lean`: `towardDegree_add_towardDegree_le_sub_two_of_isInteriorVertex`, `counting_shortest_paths_sphere_triangulation`, `octahedronComplex_attains_sphere_bound`, `exists_sphereTriangulation_towardDegree_add_gt_sub_two` |
| Section 2 (`L206-215`) | Simplicial `𝔽₂`-minimal fillings (Conjecture 5 + `d = 1` proof) and `ℤ³` cubical `𝔽₂`-irreducible Bernoulli minimal fillings for `p ∈ (p₀, 1)` (Question 6 + witnesses) | `RandomWalkAndConjectures.lean`: `MinimalFillingsConjecture`, `minimalFillingsConjecture_one`, `CubicalMinimalFillingsQuestion`, `minimalWeightedFillings_all_ones`, `minimalWeightedFillings_zeroWeight_unitCube` |

## Canonical Mathematical Carriers Reused

- **Multigraphs, distance, geodesics & degrees**: `Mathlib.Combinatorics.Graph.Basic`, `TauCeti.Combinatorics.Graph.Connectivity.Walk.*`, `PaperLib.Combinatorics.Graph.Degree`, and `PaperLib.Combinatorics.Graph.Metric` (`Graph.edist`, `Graph.dist`, `Graph.Walk.IsGeodesic`).
- **Simple graphs, girth, Erdős–Sachs & cycle decompositions**: `Mathlib.Combinatorics.SimpleGraph.{Metric,Girth}`, `PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth`, `PaperLib.Combinatorics.ExtremalGraphTheory.RegularGirth`, and `PaperLib.Combinatorics.SimpleGraph.Eulerian`.
- **Discrete Shannon entropy**: `PaperLib.InformationTheory.Entropy.{Shannon,Conditional}` (`shannonEntropyRVReal`, `condEntropyRVReal`, `shannonEntropyRVReal_pi_fin`, `condEntropyRVReal_le_comp_right`).
- **Surface triangulations, simplicial chains & cubical complexes**: `PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.{Basic,LinkCycle,Orientability}`, `TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex`, `TauCeti.LowDimTopology.Plumbing.Cube.Generator`, and `PaperLib.AlgebraicTopology.LatticeHomology.CubicalChain`.
- **Stochastic matrices & product Bernoulli measures**: `PaperLib.Probability.MarkovProcess.IntertwiningDuality` and `Mathlib.Probability.{ProductMeasure,Distributions.Bernoulli}`.

## Source Notes & Clarifications

Five statement boundary conditions and indexing/construction discrepancies in `main.tex` are documented with compiling Lean repairs and counterexamples in `## Formalization Notes`.
