# Differentially Private All-Pairs Shortest Distances for Low Tree-Width Graphs (`arXiv:2306.05916`)

Lean 4 (`v4.36.0`) formalization of Javad B. Ebrahimi, Alireza Tofighi Mohammadi, and Fatemeh Kermani, *Differentially Private All-Pairs Shortest Distances for Low Tree-Width Graphs* (`arXiv:2306.05916`). All definitions, algorithms, lemmas, propositions, examples, and main theorems of the paper are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, together with two documented source clarifications backed by compiling counterexample theorems (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *Differentially Private All-Pairs Shortest Distances for Low Tree-Width Graphs*
- **Author(s)**: Javad B. Ebrahimi, Alireza Tofighi Mohammadi, Fatemeh Kermani
- **Copyright**: Copyright © 2023 Javad B. Ebrahimi, Alireza Tofighi Mohammadi, Fatemeh Kermani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.05916 (`arXiv:2306.05916`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2306_05916` and are re-exported by `Papers/arxiv_2306_05916.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2306_05916/DifferentialPrivacy.lean` | Neighboring edge weights, `(ε, δ)`- and `ε`-differential privacy (bridging `CslibFrontier.Privacy.DifferentialPrivacy.Basic`), `ℓ₁`-sensitivity, product Laplace mechanism (on `TauCeti.Probability.Distributions.Laplace.Basic`), Propositions 3–4, Laplace tail union bounds, and the `P_3` packing counterexample `dp_gamma_uniform_impossibility_pathThree`. |
| `Papers/arxiv_2306_05916/HopDistance.lean` | Hop-bounded shortest-path distances `hopDist` / `hopDistReal` over `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic`, triangle inequality, Lipschitz perturbation bounds, continuity, and measurability. |
| `Papers/arxiv_2306_05916/TreeDecomp.lean` | Tree decompositions and treewidth (Definitions 1–2, aliasing `PaperLib.Combinatorics.GraphMinor.Treewidth`), finite bag structure `TreeDecompOn`, edge contraction, and Proposition 1 (`reduced_tree_decomposition`). |
| `Papers/arxiv_2306_05916/Separator.lean` | Half-balanced separators (`IsHalfBalancedSeparator`), constructive separator bag search `findSeparatorBagTimeM` in `Cslib.Algorithms.Lean.TimeM`, and Proposition 2 (`treewidth_implies_separator`). |
| `Papers/arxiv_2306_05916/ShortcutPlan.lean` | Recursive shortcut decomposition (`ShortcutPlan`, `buildShortcutPlan`), Lemma 1 (`recursion_depth_bound`, `recursion_depth_le_three_mul_log`), Lemma 2 (`starting_set_size_bound_log`), and Algorithms 1–2 (`ShortcutPlan.computeEdges`, `ShortcutPlan.graphTopology`, `ShortcutPlan.constructGraphWeight`). |
| `Papers/arxiv_2306_05916/ShortcutGraph.lean` | Lemma 3 (`constructGraph_l1_sensitivity_explicit`, `constructGraph_l1_sensitivity`), Lemma 4 (`distance_preservation_some_pair`), and Lemma 5 (`distance_preservation_all_pairs`). |
| `Papers/arxiv_2306_05916/MainAlgorithm.lean` | Algorithm 3 (`apsdMechanism`), Theorem 1 (`main_theorem`, `main_theorem_of_hasTreewidthLe`), Lemma 6 (`constructGraph_time_complexity_cubic`, `constructGraph_time_complexity`), and Theorem 2 (`apsdTimeM`, `apsd_time_complexity`). |
| `Papers/arxiv_2306_05916/Examples.lean` | Example 1 (`sealfon_path8_l1_sensitivity_eq_two`), the Algorithm 1 line-689 counterexample (`literalLine689_fails_hop_bound`), and the non-tree width-`2` joint non-vacuity witness (`main_theorem_joint_witness_cycle4`). |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2306_05916` |
| :--- | :--- |
| Example 1 (`main.tex:338-342`, Figure 1) | `sealfonPath8Query`, `sealfon_path8_l1_sensitivity_le_two`, `sealfon_path8_l1_sensitivity_eq_two` |
| Definition 1: Tree decomposition (`main.tex:440-446`) | `IsTreeDecomposition`, `IsTreeDecompositionOfWidthLe`, `TreeDecompOn` |
| Definition 2: Tree-width (`main.tex:448-451`) | `HasTreewidthLe`, `treewidth` |
| Proposition 1: Reduced tree decomposition (`main.tex:456-459`) | `reduced_tree_decomposition`, `TreeDecompOn.IsReduced.numBags_le_card` |
| Proposition 2: Tree-width implies separator (`main.tex:469-475`) | `IsHalfBalancedSeparator`, `findSeparatorBagTimeM`, `findSeparatorBagTimeM_spec`, `treewidth_implies_separator` |
| Definition 3: Neighboring weights (`main.tex:481-486`) | `NeighboringWeights` |
| Definition 4: Mechanism (`main.tex:488-493`) | `ProbabilityTheory.Kernel` / `(E → ℝ) → Measure Ω` |
| Definition 5: Differential privacy (`main.tex:495-501`) | `IsDifferentiallyPrivate`, `IsPureDP`, `isDifferentiallyPrivate_toMeasure_of_cslib` |
| Definition 6: `ℓ₁`-sensitivity (`main.tex:505-508`) | `HasL1Sensitivity`, `l1Sensitivity` |
| Definition 7: Laplace mechanism (`main.tex:516-522`) | `piLaplaceMeasure`, `laplaceMechanism` |
| Proposition 3: Laplace mechanism is `ε`-DP (`main.tex:526-531`) | `laplaceMechanism_isDifferentiallyPrivate` |
| Proposition 4: Post-processing (`main.tex:533-535`) | `postProcessing_measurable`, `postProcessing_kernel` |
| Algorithm 1: `ComputeEdges` (`main.tex:658-703`) | `buildShortcutPlan`, `ShortcutPlan.computeEdges`, `computeEdgesTimeM` |
| Algorithm 2: `ConstructGraph` (`main.tex:704-727`) | `ShortcutPlan.graphTopology`, `ShortcutPlan.constructGraphWeight`, `constructGraphTimeM` |
| Theorem 1: Main theorem (`main.tex:763-766`) | `main_theorem`, `main_theorem_of_hasTreewidthLe` |
| Lemma 1: Logarithmic recursion depth (`main.tex:779-782`) | `recursion_depth_bound`, `recursion_depth_le_max_floor_logb`, `recursion_depth_le_three_mul_log` |
| Lemma 2: Starting set size bound (`main.tex:786-789`) | `starting_set_size_bound`, `starting_set_size_bound_log` |
| Lemma 3: `ℓ₁`-sensitivity of Algorithm 2 (`main.tex:793-796`) | `constructGraph_l1_sensitivity_explicit`, `constructGraph_l1_sensitivity` |
| Lemma 4: Distance preservation, some-pair (`main.tex:801-805`) | `hopDist_le_vertexDist_some_pair`, `distance_preservation_some_pair` |
| Lemma 5: Distance preservation, all-pair (`main.tex:810-814`) | `hopDist_le_vertexDist_all_pairs`, `distance_preservation_all_pairs` |
| Algorithm 3: Differentially private APSD (`main.tex:827-845`) | `apsdMechanism`, `apsdMechanism_isPureDP`, `hopDistDPTimeM`, `apsdTimeM` |
| Lemma 6: Time complexity of Algorithm 2 (`main.tex:864-867`) | `constructGraph_time_complexity_cubic`, `constructGraph_time_complexity` |
| Theorem 2: Time complexity of Algorithm 3 (`main.tex:876-879`) | `apsd_time_complexity` |
| Joint non-vacuity witness (`C_4`, width `2`) | `main_theorem_joint_witness_cycle4` |

## Upstream Dependencies Reused

- `PaperLib.Combinatorics.GraphMinor.Treewidth`: canonical `SimpleGraph.IsTreeDecomposition`, `IsTreeDecompositionOfWidthLe`, `HasTreewidthLe`, and `treewidth`.
- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic`: weighted walk length `walkLength`, shortest-path distance `vertexDist`, and triangle/symmetry lemmas.
- `CslibFrontier.Privacy.DifferentialPrivacy.Basic`: `Cslib.Privacy.DifferentiallyPrivate` (bridged via `isDifferentiallyPrivate_toMeasure_of_cslib`).
- `Cslib.Algorithms.Lean.TimeM`: verified time-complexity monad `TimeM` for separator search (`findSeparatorBagTimeM`), shortcut graph construction (`computeEdgesTimeM`, `constructGraphTimeM`), and hop-bounded dynamic programming (`hopDistDPTimeM`, `apsdTimeM`).
- `TauCeti.Probability.Distributions.Laplace.Basic` and `TauCeti.MeasureTheory.Measure.PiWithDensity`: Laplace probability measure, density, and product density factorization.

## Formalization Notes

1. **Recursive starting-set assignment in Algorithm 1 (`main.tex:689`, `arXiv:2306.05916`)**:
   Line 689 of Algorithm 1 writes $V_i \gets V(C_i) \cap V_0'$. Since $C_i$ is a connected component of $G \setminus S$, $V(C_i)$ is disjoint from the separator $S$. Consequently, when `ConstructGraph` initializes $V_0 = \emptyset$, $V_0' = S$, so $V_i = V(C_i) \cap S = \emptyset$ at every recursive level. Under this literal assignment, on the 500-vertex path $P_{500}$ with its canonical width-$1$ tree decomposition and unit edge weights, every edge of the resulting shortcut graph has vertex-index span at most $11$, causing both Lemma 4 and Lemma 5 to fail (formally verified under standard Lean axioms by `Papers.arxiv_2306_05916.literalLine689_fails_hop_bound` in `Examples.lean`). The accompanying prose and appendix proofs (`main.tex:374, 979, 1010`) use the separator-inclusive assignment $V_i \gets (V(C_i) \cup S) \cap V_0'$, under which `buildShortcutPlan` satisfies Lemmas 1–6 and Theorems 1–2 unconditionally.

2. **Theorem 1 probability phrasing, Algorithm 3 noise scale, and $\gamma \to 1^-$ behavior (`main.tex:765, 838, 854`, `arXiv:2306.05916`)**:
   - Line 765 prints "with probability at most $1 - \gamma$", whereas the proof (line 854) establishes that the error bound holds with probability **at least** $1 - \gamma$.
   - Algorithm 3 (line 838) prints the Laplace scale as $c \cdot (p + 1)^2 \log(|V|) / \varepsilon$, omitting the square on $\log |V|$ that appears in the technical overview (line 376), Lemma 3 (`main.tex:795`), and the proof of Theorem 1 (`main.tex:852, 854`), where the $\ell_1$-sensitivity is $O((p+1)^2 \log^2 |V|)$. `apsdMechanism` uses the $\log^2 |V|$ scaling from Lemma 3 and line 852.
   - Line 854 derives the error bound $2c^2 \log(|V|/\gamma) \cdot p^2 \log^3(|V|)/\varepsilon$ (valid for every $\gamma \in (0, 1)$) and summarizes it as $O(\log(1/\gamma) \cdot p^2 \log^4(|V|)/\varepsilon)$. Because $\log(1/\gamma) \to 0$ as $\gamma \to 1^-$, no $\varepsilon$-differentially private mechanism can achieve an error bound of the form $K \log(1/\gamma)$ uniformly over all $\gamma \in (0, 1)$ (formally verified on the 3-vertex path $P_3$ under standard Lean axioms by `Papers.arxiv_2306_05916.dp_gamma_uniform_impossibility_pathThree` in `DifferentialPrivacy.lean`). Accordingly, `main_theorem` and `main_theorem_of_hasTreewidthLe` prove both the exact bound $11600 \cdot \log(|V|/\gamma) \cdot p^2 \log^3(|V|) / \varepsilon$ for all $\gamma \in (0, 1)$ and the simplified bound $46400 \cdot \log(1/\gamma) \cdot p^2 \log^4(|V|) / \varepsilon$ for all $\gamma \in (0, 1/2]$.
