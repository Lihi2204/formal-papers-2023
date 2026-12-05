# Deterministic Impartial Selection with Weights (`arXiv:2310.14991`)

Lean 4 formalization of *Deterministic Impartial Selection with Weights* by Javier Cembrano, Svenja M. Griesbach, and Maximilian J. Stahlberg (`arXiv:2310.14991`). All definitions, algorithms, lemmas, and theorems in the compiled LaTeX source (`main.tex`) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Deterministic Impartial Selection with Weights*
- **Author(s)**: Javier Cembrano, Svenja M. Griesbach, Maximilian J. Stahlberg
- **Copyright**: Copyright © 2023 Javier Cembrano, Svenja M. Griesbach, Maximilian J. Stahlberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.14991 (`arXiv:2310.14991`); DOI: https://doi.org/10.1145/3677177
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers.arxiv_2310_14991.Defs` (`Papers/arxiv_2310_14991/Defs.lean`): weight matrices (`WeightMatrix`), row-agreement (`AgreesExcept`), restricted and total scores (`scoreRestricted`, `score`, `agentScore`), optimal scores (`optScore`, `optAssignScore`), selection and assignment mechanisms (`SelectionMechanism`, `AssignmentMechanism`), impartiality, $\alpha$-optimality, and the double-counting subset averaging lemma (`exists_subset_card_mul_sum_ge`).
- `Papers.arxiv_2310_14991.PartitionSystems` (`Papers/arxiv_2310_14991/PartitionSystems.lean`): hypergraph linearity and simple-graph duality on `PaperLib`'s `MultiHypergraph` (Lemma 3.1), explicit $b$-regular bipartite graphs `bipartiteRegularGraph` (Lemma 3.2), robust balanced partition systems `PartitionSystem` constructed via Kőnig's line-coloring theorem from `TauCeti` (Lemma 3.3), and normalized canonical partition systems `canonicalPartitionSystem`.
- `Papers.arxiv_2310_14991.Selection` (`Papers/arxiv_2310_14991/Selection.lean`): modified scores (`modifiedScore`), lexicographic maximizers (`lexMax`), Algorithm 1 (`selectMechanism`, `selectMech`), Lemma 4.2 (`lemma_bound_nice`), Algorithm 2 (`padWeightMatrix`, `genSelectionMechanism`), Lemma 4.3 (`lemma_bounds_extension`), Theorem 4.1 (`theorem_main` and `theorem_main_alpha_ge_two_div_k`), and Theorem 4.4 (`theorem_tightness`).
- `Papers.arxiv_2310_14991.Assignment` (`Papers/arxiv_2310_14991/Assignment.lean`): injective candidate tuples (`validTuples`), Algorithm 3 (`assignMechanism`, `assignMech`), Lemma 5.2 (`lemma_bound_nice_assignment`), Algorithm 4 (`genAssignmentMechanism`), Lemma 5.3 (`lemma_bounds_extension_assignment`), and Theorem 5.1 (`theorem_assignment`).
- `Papers.arxiv_2310_14991.Witnesses` (`Papers/arxiv_2310_14991/Witnesses.lean`): concrete intended-domain non-vacuity witnesses for all main results.

## Correspondence to `main.tex`

All declarations live in `namespace Papers.arxiv_2310_14991`.

| Paper item (`main.tex`) | Lean declaration | Module |
| :--- | :--- | :--- |
| Section 2 preliminaries (`sec:prelims`, L187–226) | `WeightMatrix`, `AgreesExcept`, `scoreRestricted`, `score`, `optScore`, `SelectionMechanism`, `SelectionMechanism.IsImpartial`, `SelectionMechanism.IsAlphaOptimal` | `Defs` |
| Lemma 3.1 (`lem:simple_dual`, L239–241) | `lemma_simple_dual` | `PartitionSystems` |
| Lemma 3.2 (`lem:graph`, L272–275) | `bipartiteRegularGraph`, `lemma_graph` | `PartitionSystems` |
| Lemma 3.3 (`lem:partitions`, L371–379) | `PartitionSystem`, `lemma_partitions`, `exists_normalized_partitionSystem` | `PartitionSystems` |
| Theorem 4.1 (`thm:main`, L414–420) | `theorem_main`, `theorem_main_alpha_ge_two_div_k` | `Selection` |
| Algorithm 1 (`alg:partitions-n-k`, L438–454) | `modifiedScore`, `selectCandidate`, `selectMechanism`, `selectMech` | `Selection` |
| Lemma 4.2 (`lem:bound-nice-n-k`, L499–502) | `selectMechanism_isImpartial`, `selectMechanism_isAlphaOptimal`, `lemma_bound_nice` | `Selection` |
| Algorithm 2 (`alg:extension-alg-k`, L580–594) | `padWeightMatrix`, `restrictAgents`, `genSelectionMechanism` | `Selection` |
| Lemma 4.3 (`lem:bounds-nice-not-nice-n-k`, L600–604) | `lemma_bounds_extension` | `Selection` |
| Theorem 4.4 (`thm:tightness`, L665–668) | `selectMechanism_not_alphaOptimal_of_gt`, `theorem_tightness` | `Selection` |
| Section 5 preliminaries (`sec:assignment`, L700–726) | `FeasibleAssignment`, `assignScore`, `optAssignScore`, `AssignmentMechanism`, `AssignmentMechanism.IsImpartial`, `AssignmentMechanism.IsAlphaOptimal` | `Defs` |
| Theorem 5.1 (`thm:assignment`, L730–736) | `theorem_assignment` | `Assignment` |
| Algorithm 3 (`alg:assign-k`, L742–768) | `validTuples`, `assignTuple`, `initJobs`, `bestJob`, `assignMechanism`, `assignMech` | `Assignment` |
| Lemma 5.2 (`lem:bound-nice-n-k-assignment`, L779–782) | `assignMechanism_isImpartial`, `assignMechanism_isAlphaOptimal`, `lemma_bound_nice_assignment` | `Assignment` |
| Algorithm 4 (`alg:extension-alg-k-assignment`, L874–888) | `restrictAssignment`, `genAssignmentMechanism` | `Assignment` |
| Lemma 5.3 (`lem:bounds-nice-not-nice-n-k-assignment`, L894–897) | `lemma_bounds_extension_assignment` | `Assignment` |

## Upstream Declarations Reused

- `PaperLib.Combinatorics.Hypergraph.MultiHypergraph`: `MultiHypergraph`, `MultiHypergraph.dual`, `MultiHypergraph.dual_dual`, `MultiHypergraph.IsUniform`, `MultiHypergraph.IsRegular`, `MultiHypergraph.isUniform_dual_iff`, `MultiHypergraph.regularCycleWitness`, `MultiHypergraph.parallelTriangleWitness`.
- `PaperLib.Combinatorics.Hypergraph.Cut`: `SimpleGraph.toMultiHypergraph`, `SimpleGraph.isUniform_toMultiHypergraph`.
- `TauCeti.Combinatorics.Graph.Matching.EdgeColoring`: `SimpleGraph.IsBipartite.edgeColorable_iff_maxDegree_le` (Kőnig's line-coloring theorem).
- `TauCeti.Combinatorics.SimpleGraph.Coloring.Edge`: `SimpleGraph.EdgeColoring.ne_of_mem`, `SimpleGraph.EdgeColorable`.
- `Mathlib`: `SimpleGraph`, `SimpleGraph.IsBipartiteWith`, `SimpleGraph.IsRegularOfDegree`, `SimpleGraph.sum_degrees_eq_twice_card_edges`, `Matrix`, `Prod.Lex`, `Pi.Lex`, `Real.sqrt`, `Nat.ceil`.

## Implementation Notes

- **Multiplicative form of $\alpha$-optimality**: To guard against division by zero on all-zero weight matrices (where $\sigma(\mathrm{Opt}_k(A); A) = 0$), `IsAlphaOptimal` is formulated multiplicatively as $\alpha \cdot \sigma(\mathrm{Opt}_k(A); A) \le \sigma(f(A); A)$. Both `SelectionMechanism.isAlphaOptimal_iff_div` and `AssignmentMechanism.isAlphaOptimal_iff_div` prove exact equivalence with the ratio form $\sigma(f(A); A) / \sigma(\mathrm{Opt}_k(A); A) \ge \alpha$ on all instances with positive optimal score.
- **Restriction to original agents in Algorithms 2 and 4**: When extending a mechanism on $\tilde{n} \ge n$ agents to $n$ agents via zero-padding (`padWeightMatrix`), `genSelectionMechanism` and `genAssignmentMechanism` intersect the padded output with `[n]` (`restrictAgents`) so that dummy agents $j \ge n$ (which receive zero votes and never affect scores or impartiality) are excluded from the returned subset(s) of `[n]`.
- **Zero-based indexing**: Agent indices `[n]` and partition indices `[k]` are modeled as `Fin n` and `Fin k`. The technical normalization $S_2^1 = [b]$ (Section 3) is recorded as `S.cand ⟨0, hk_pos⟩ = {j : Fin n | j.val < b}`.
