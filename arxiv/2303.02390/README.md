# Formalization of `arXiv:2303.02390`

Lean 4 (`v4.36.0`) formalization of George Manoussakis, *"Efficient maximal cliques enumeration in weakly closed graphs"* (`arXiv:2303.02390v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Status

This formalization covers all well-posed definitions and sound independent results of `main.tex` (`arXiv:2303.02390v1`), and formally refutes several key algorithmic correctness and complexity claims that fail under all standing hypotheses of the paper:

- **Proved in full:** Definitions 1 and 2 (`c`-closed and weakly `c`-closed graphs), the Moon–Moser maximal clique bound (`3 ^ (n / 3)`), the three-way maximal clique partition, Theorem 3 (both Fox et al.'s sharp `3 ^ ((c - 1) / 3) * n ^ 2` bound for weakly `c`-closed graphs and the literal `3 ^ (c - 1 / 3) * n ^ 2` bound), Algorithm 1 (`CClosedClique`) superset correctness, verified `Cslib.Algorithms.Lean.TimeM ℕ` implementations of Tomita–Tanaka–Takahashi (2006) and Tsukiyama–Ide–Ariyoshi–Shirakawa (1977), Lemma 6, and a sharp repaired version of Lemma 7 proved via an unconditional injectivity bound `∑ β_u ≤ n α_i`.
- **Formally refuted:** Theorem 4, Theorem 5 (correctness of `DoubleScan`), the key prefix claim in the proof of Theorem 5 (`main.tex:311`), exact maximal clique enumeration by Algorithm 2 (`CClosedClique2`), the literal statement of Lemma 7 (missing a factor of `n` on `α_i`), and the key charging identity `α = ∑ α_i` in the proof of Theorem 9 (`main.tex:364`).
- **Omitted downstream claims:** Because Theorem 5 and exactness of Algorithm 2 are irreparably false on concrete small `c`-closed graphs (even under every vertex and subgraph ordering), the full maximal-clique-enumeration claims of Theorem 8 and Theorem 9 are omitted rather than proved conditionally on false premises.

## Source & Attribution

- **Title**: *Efficient maximal cliques enumeration in weakly closed graphs*
- **Author(s)**: George Manoussakis
- **Copyright**: Copyright © 2023 George Manoussakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.02390 (`arXiv:2303.02390v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

All refutation theorems below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, retaining all standing and local hypotheses of `arXiv:2303.02390v1`. Standing-hypothesis joint non-vacuity is established unconditionally by `Papers.arxiv_2303_02390.nonvacuity_standing_hypotheses`.

- **Theorem 4 (`main.tex:176-180`, `arXiv:2303.02390v1`)**: Disproved by `Papers.arxiv_2303_02390.refute_theorem_mainth` on the 7-vertex `3`-closed graph `Papers.arxiv_2303_02390.graphG7` (`v` adjacent to triangle `{a, b, c}`, with non-neighbors `u₁ ~ {a, b}`, `u₂ ~ {b, c}`, `u₃ ~ {a, c}`). Under both graph-union (`stepUnionGraph`) and induced-subgraph (`stepInducedGraph`) interpretations, `G_{v_0}` is the triangle `{a, b, c}`, yet `{a, b}` is maximal in `G[N_H(u₁)]`, non-maximal in `G_{v_0}`, and not contained in `N_H(u')` for any `u' ∈ A_0 \ {u₁}`.
- **Theorem 5 (`main.tex:305-312`, `arXiv:2303.02390v1`)**: Disproved by `Papers.arxiv_2303_02390.refute_theorem_cor_G7` on the `3`-closed graph `graphG7` (`DoubleScan` outputs non-maximal `{1, 2}` and omits maximal `{1, 2, 3}`), by `Papers.arxiv_2303_02390.refute_theorem_cor_G8` on the 8-vertex `4`-closed graph `Papers.arxiv_2303_02390.graphG8` (where Theorem 4 *does* hold and `{0, 1, 2, 3}` is a genuine Type-3 maximal clique, yet for **every** ordering `us` of `A_0` and **every** linear order `ord` of the vertices, both the exact stateful `doubleScanCliques` and the stronger order-independent `doubleScanIdealized` output the non-maximal clique `{x, z}`), and by `Papers.arxiv_2303_02390.refute_cor_proof_prefix_claim` on the 8-vertex `4`-closed graph `Papers.arxiv_2303_02390.graphGPref` (refuting the key prefix assertion in `main.tex:311` under every valid `IsValidSigmaC` ordering).
- **Algorithm 2 (`CClosedClique2`, `main.tex:198-212`, `arXiv:2303.02390v1`) exact maximal clique enumeration**: Disproved by `Papers.arxiv_2303_02390.refute_alg2_exactness_paw` on the 4-vertex `2`-closed paw graph `Papers.arxiv_2303_02390.graphPaw`: even if `DoubleScan` is replaced by an exact oracle returning `M(G_{v_i})`, Algorithm 2 outputs the non-maximal clique `{0, 2}` (strictly contained in the Type-2 maximal clique `{0, 1, 2}`).
- **Lemma 7 (`main.tex:328-338`, `arXiv:2303.02390v1`) literal complexity bound**: Disproved by `Papers.arxiv_2303_02390.refute_lemma_lemsens_literal` on the weakly `(3t + 1)`-closed family `Papers.arxiv_2303_02390.graphWeaklyClosedFamily`: no polynomial `P(c) = C * (c + 1) ^ d` bounds `∑_{u ∈ A_0} β_u` (or the `TimeM ℕ` cost of `doubleScanTimeM`) by `α_0 * P(c) + P(c) * n`. A sharp repaired bound restoring the factor `n` on `α_i` is proved in `Papers.arxiv_2303_02390.lemma_sens_doubleScan_tsukiyama_time_union` and `Papers.arxiv_2303_02390.lemma_sens_doubleScan_tsukiyama_time_induced`.
- **Theorem 9 (`main.tex:351-370`, `arXiv:2303.02390v1`) charging identity (`main.tex:364`)**: Disproved by `Papers.arxiv_2303_02390.refute_algosens_sum_alpha_identity` on the `3`-closed family `Papers.arxiv_2303_02390.graphSumAlphaFamily r` (`r + 6` vertices, `α = 4`, `∑_i α_i ≥ r`), showing `∑_i α_i` exceeds `M * α` for every constant `M`.

Downstream results not formalized (depend on refuted Theorem 5 and Algorithm 2 exactness): Theorem 8 (`main.tex:340-349`) and Theorem 9 (`main.tex:351-370`). The independent sum of Lemma 6's `DoubleScan` costs over all `n` recursive steps is nonetheless formalized as `Papers.arxiv_2303_02390.sum_doubleScan_tomita_time_le`.

## Summary of Formalized Results

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2303_02390.*`) | Status |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:57-59`) | `IsCClosed`, `isCClosed_iff_commonNeighborCount`, `maxMaximalCliquesCClosed` | Formalized |
| Definition 2 (`main.tex:63-68`) | `IsBadPair`, `suffixSet`, `IsWeaklyCClosedOrdering`, `IsWeaklyCClosed` | Formalized |
| Algorithm 1 (`main.tex:93-122, 160`) | `alg1Cliques`, `maximalCliquesFinset_subset_alg1Cliques` | Formalized |
| Theorem 3 (`main.tex:148-151`) | `card_maximalCliquesFinset_le_moonMoser`, `card_maximalCliquesFinset_le_of_isWeaklyCClosed`, `fox_bound_sharp`, `theorem_fox_clique_bound` | Formalized (sharp + literal) |
| Theorem 4 (`main.tex:176-180`) | `refute_theorem_mainth`, `exists_other_wedgeNeighbors_of_type3_extension` | Refuted (+ Type-3 partial characterization) |
| Algorithm 2 & `DoubleScan` (`main.tex:186-297`) | `IsValidSigmaC`, `doubleScanCliques`, `doubleScanIdealized`, `alg2Cliques`, `refute_alg2_exactness_paw` | Formalized; exactness refuted |
| Theorem 5 (`main.tex:305-312`) | `refute_theorem_cor_G7`, `refute_theorem_cor_G8`, `refute_cor_proof_prefix_claim` | Refuted |
| Lemma 6 (`main.tex:315-324`) | `tomitaEnum`, `tomitaEnum_correct`, `tomitaEnum_time_le`, `doubleScanTimeM_ret_eq_doubleScanExec`, `lemma_exp_doubleScan_tomita_time` | Formalized |
| Lemma 7 (`main.tex:328-338`) | `tsukiyamaEnum`, `tsukiyamaEnum_correct`, `tsukiyamaEnum_time_le`, `refute_lemma_lemsens_literal`, `lemma_sens_doubleScan_tsukiyama_time_union`, `lemma_sens_doubleScan_tsukiyama_time_induced` | Literal bound refuted; sharp `n * α_i` repair proved |
| Theorem 8 (`main.tex:340-349`) | `sum_doubleScan_tomita_time_le` (cost sum only) | Omitted (depends on refuted Theorem 5 & Algorithm 2) |
| Theorem 9 (`main.tex:351-370`) | `refute_algosens_sum_alpha_identity` | Omitted (depends on refuted Theorem 5, Algorithm 2, & charging identity) |

## Module Structure

- `Papers/arxiv_2303_02390/Defs.lean` — Core definitions (`IsCClosed`, `IsBadPair`, `IsWeaklyCClosed`, `maxMaximalCliquesCClosed`, `stepNonNeighbors`, `stepWedgeNeighbors`, `stepUnionGraph`, `stepInducedGraph`, `IsValidSigmaC`, `doubleScanExec`, `doubleScanCliques`, `doubleScanIdealized`, `alg1Cliques`, `alg2Cliques`).
- `Papers/arxiv_2303_02390/MoonMoserFox.lean` — Elementary proof of the Moon–Moser theorem, three-way maximal clique classification, Fox et al.'s weakly `c`-closed clique bound, Theorem 3 (sharp and literal), Algorithm 1 superset correctness, unconditional subgraph clique-sum bounds `∑ β_u ≤ n α_i`, and the Type-3 partial characterization behind Theorem 4.
- `Papers/arxiv_2303_02390/Tomita.lean` — Verified `Cslib.Algorithms.Lean.TimeM ℕ` implementation of Tomita–Tanaka–Takahashi (2006) (`O(m ^ 2 * 3 ^ (m / 3))`).
- `Papers/arxiv_2303_02390/Tsukiyama.lean` — Verified `Cslib.Algorithms.Lean.TimeM ℕ` implementation of Tsukiyama–Ide–Ariyoshi–Shirakawa (1977) (`O(m ^ 3 * α)`).
- `Papers/arxiv_2303_02390/DoubleScanComplexity.lean` — Cost-tracked `doubleScanTimeM` (`TimeM ℕ`), Lemma 6, repaired Lemma 7, and total `DoubleScan` cost summation.
- `Papers/arxiv_2303_02390/RefutationsCore.lean` — Concrete counterexample graphs (`graphPaw`, `graphG7`, `graphG8`, `graphGPref`) and disproofs of Algorithm 2 exactness, Theorem 4, Theorem 5, and the proof's prefix claim (`main.tex:311`).
- `Papers/arxiv_2303_02390/RefutationsAsymptotic.lean` — Counterexample families (`graphWeaklyClosedFamily`, `graphSumAlphaFamily`), disproofs of Lemma 7's literal bound (`main.tex:330`) and Theorem 9's charging identity (`main.tex:364`), and `nonvacuity_standing_hypotheses`.
- `Papers/arxiv_2303_02390.lean` — Root re-export umbrella.

## Upstream Reuse

- `Mathlib.Combinatorics.SimpleGraph.Clique` (`SimpleGraph.IsClique`, `SimpleGraph.isMaximalClique_iff`)
- `PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree` (`SimpleGraph.maximalCliquesFinset`, `SimpleGraph.mem_maximalCliquesFinset_iff`, `SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj`, `SimpleGraph.exists_mem_maximalCliquesFinset_of_isClique`, `SimpleGraph.Iso.maximalCliquesFinset_map`)
- `PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient` (`SimpleGraph.commonNeighborCount`, `SimpleGraph.coe_commonNeighborFinset`, `SimpleGraph.commonNeighborCount_le_degree_left`, `SimpleGraph.commonNeighborCount_le_degree_right`)
- `Cslib.Algorithms.Lean.TimeM` (`Cslib.Algorithms.Lean.TimeM`, `TimeM.tick`, `TimeM.ret`, `TimeM.time`)

## Modeling Conventions

- **Exponent parenthesization in Theorem 3 (`main.tex:149`)**: The compiled source writes `$F(n, c) \leq 3^{c-1/3} n^2$` without parentheses around `c - 1`, whereas Fox et al. (2020) establish the sharper bound `$3^{(c-1)/3} n^2$`. Since `(c - 1) / 3 ≤ c - 1 / 3` for every `c ≥ 1`, both inequalities hold; we prove the sharper weakly `c`-closed bound (`card_maximalCliquesFinset_le_of_isWeaklyCClosed`, `fox_bound_sharp`) and deduce the literal inequality (`theorem_fox_clique_bound`).
- **Dual interpretations of `G_{v_i}` (`main.tex:171`)**: The source defines `G_{v_i}` as the union of the subgraphs `G[N_H(u)]` for `u ∈ A_i`. To cover both the edge-union interpretation (`stepUnionGraph`, edge set `⋃_u E(G[N_H(u)])`) and the induced-subgraph interpretation (`stepInducedGraph`, `G[⋃_u N_H(u)]`), we formalize both definitions. They coincide on every counterexample graph (`graphPaw`, `graphG7`, `graphG8`, `graphWeaklyClosedFamily`, and at every step `i < r` of `graphSumAlphaFamily`), and our repaired Lemma 7 holds for both.

## Formalization Notes

1. **Theorem 4 (`main.tex:176-180`, `arXiv:2303.02390v1`)**: Beyond a variable-shadowing typo (`$v \neq u$` for the existential vertex), the literal statement does not hold when `K` extends in `G_{v_i}` to a Type-2 maximal clique (a clique already maximal in `G \ {v_i}` and thus not contained in any single `N_H(u')`), as witnessed under all standing hypotheses by `Papers.arxiv_2303_02390.refute_theorem_mainth` on the `3`-closed graph `graphG7`. When `K ∪ {v_i}` extends strictly to a Type-3 maximal clique, such a `u' ≠ u` does exist (`Papers.arxiv_2303_02390.exists_other_wedgeNeighbors_of_type3_extension`).
2. **Theorem 5 (`main.tex:305-312`, `arXiv:2303.02390v1`) and Algorithm 2 (`main.tex:198-212`, `arXiv:2303.02390v1`)**: The proof of Theorem 5 asserts (`main.tex:311`) that if `K` is maximal in `G[N_H(u_i)]` and strictly extends to `K ∪ S` in `G[N_H(u_j)]` (`j > i`), then `K` forms a prefix of `K ∪ S` under `σ_c`. However, a vertex of `S` may appear in an earlier `N_H(u_ℓ)` (`ℓ < i`), placing it before elements of `K` in `σ_c` (`Papers.arxiv_2303_02390.refute_cor_proof_prefix_claim` on `graphGPref`). On `graphG7`, `DoubleScan` fails both soundness and completeness (`Papers.arxiv_2303_02390.refute_theorem_cor_G7`). More strongly, on `graphG8` (where Theorem 4 holds), for *every* total order `ord` on `{a, b, c}` (`x < y < z`), the non-maximal clique `{x, z}` is neither a prefix of `[x, y, z]` under `ord` nor a prefix of `[z, y, x]` under `revOrd ord`, so `DoubleScan` always outputs `{x, z}` (`Papers.arxiv_2303_02390.refute_theorem_cor_G8`). Independently, Algorithm 2 emits `{0, 2}` on the 4-vertex `2`-closed paw graph even if `DoubleScan` is replaced by an exact oracle for `M(G_{v_i})`, because it does not filter cliques of `R` that are proper subsets of Type-2 cliques already in `F` (`Papers.arxiv_2303_02390.refute_alg2_exactness_paw`).
3. **Lemma 7 (`main.tex:328-338`, `arXiv:2303.02390v1`)**: Although the proof derives `∑_{j=1}^k β_j ≤ n c α_i` via the refuted prefix property, the stronger inequality `∑_{j=1}^k β_j ≤ |A_i| α_i ≤ n α_i` holds unconditionally for all graphs by injectivity of clique extension from each induced subgraph `G[N_H(u_j)]` into `G_{v_i}` (`Papers.arxiv_2303_02390.sum_card_wedgeMaximalCliques_le_stepUnion`, `Papers.arxiv_2303_02390.sum_card_wedgeMaximalCliques_le_stepInduced`). However, the literal statement of Lemma 7 drops the factor `n` on `α_i`, which is refuted under all standing hypotheses (including `IsValidSigmaC`) by `Papers.arxiv_2303_02390.refute_lemma_lemsens_literal` on `graphWeaklyClosedFamily`. Restoring the factor `n` yields the proved `TimeM ℕ` bounds `Papers.arxiv_2303_02390.lemma_sens_doubleScan_tsukiyama_time_union` and `Papers.arxiv_2303_02390.lemma_sens_doubleScan_tsukiyama_time_induced`.
4. **Theorem 9 (`main.tex:351-370`, `arXiv:2303.02390v1`)**: Beyond depending on Theorem 5 and Algorithm 2 exactness (and containing an unbound `α_i` typo in the statement at `main.tex:353`), the proof relies at `main.tex:364` on the identity `α = ∑_{i=1}^n α_i`. On the `3`-closed family `graphSumAlphaFamily r`, `α = 4` while `∑_i α_i ≥ r` (`Papers.arxiv_2303_02390.refute_algosens_sum_alpha_identity`), showing that Type-2 cliques can reappear in `G_{v_i}` across `Ω(n)` recursive steps.
