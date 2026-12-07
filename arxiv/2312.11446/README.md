# An Intermediate Case of Exponential Multivalued Forbidden Matrix Configurations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Wallace Peaslee, Attila Sali, and Jun Yan**, *An intermediate case of exponential multivalued forbidden matrix configurations* (`arXiv:2312.11446v1`, 2023).

## Formalization Notes

The following minor statement and proof discrepancies were noted while formalizing `mainr_3.tex` (`arXiv:2312.11446v1`, 2023-12-18). Each item lists the exact compiled source location, a factual summary, a compiling Lean counterexample inside `namespace Papers.arxiv_2312_11446`, and the repaired Lean statement.

1. **Theorem 1.9 (`mainr_3.tex:135`) and Theorem 6.2 (`mainr_3.tex:1246`) — part size vs. exponent notation at $m = 6$**
   - **Note**: For $m \ge 3$ with $m \ne 6$, Theorems 1.9 and 6.2 define $k = k(m)$ as the unique exponent with $2^k + 2^{k-1} \le m < 2^k + 2^{k+1}$ and write $H_2(m, \alpha) = H_2(2^k, \alpha)\alpha^{m - 2^k} + H_2(m - 2^k, \alpha)\alpha^{2^k} + 2^k(m - 2^k)$. For the exceptional case $m = 6$, Theorem 1.9 sets $k = k(6) = 3$, and Theorem 6.2 sets $k = k(6) = 3$ for $2 \le \alpha < \sqrt{2} + 1$ and $k = k(6) = 4$ for $\alpha \ge \sqrt{2} + 1$. Substituting $k = 3$ or $k = 4$ into $2^k$ yields $2^3 = 8 > 6$ and $2^4 = 16 > 6$ (making $m - 2^k < 0$); as confirmed by the proof of Theorem 1.9 (`mainr_3.tex:1231`), the values $3$ and $4$ denote the optimal split part sizes $s \in \{3, 4\}$ themselves ($6 = 3 + 3$ for $2 \le \alpha < \sqrt{2} + 1$, and $6 = 4 + 2 = 2^2 + 2$ with $k = 2$ for $\alpha \ge \sqrt{2} + 1$), rather than the exponent $k$.
   - **Counterexamples**: `thm_lowerbds_six_exp_counterexample` and `thm_generallower_six_exp_counterexample` ([`OptimalSplitsBase.lean`](Papers/arxiv_2312_11446/OptimalSplitsBase.lean)).
   - **Amended statements**: `optimalSplitPart`, `maxTwoRecWeight_six_of_le`, `maxTwoRecWeight_six_of_ge` ([`OptimalSplitsBase.lean`](Papers/arxiv_2312_11446/OptimalSplitsBase.lean)), `maxTwoRecWeight_two_eq_optimal_split`, and `maxTwoRecWeight_eq_optimal_split` ([`OptimalSplits.lean`](Papers/arxiv_2312_11446/OptimalSplits.lean)).

2. **Lemma 4.5 Case 1 proof step (`mainr_3.tex:650`) — closed-pair choice when $k \le i$**
   - **Note**: The statement of Lemma 4.5 (`mainr_3.tex:632–645`) holds in full generality for all $t \ge 4$. In Case 1 of its proof (`mainr_3.tex:649–650`, where $y_t \in Y_i$ for some $3 \le i \le t - 1$ and triangle $x y_t z$ chooses $e \in \{x z, y_t z\}$ of multiplicity $m_e = m - k$ with $3 \le k < t$), line 650 prescribes swapping the choice from $x y_j$ to $x y_t$ in triangles $x y_t y_{t-1}, x y_t y_{t-2}, \dots, x y_t y_k$ successively, followed by swapping $e$ to $x y_t$ in $x y_t z$, asserting that the intermediate swaps preserve $w(\mathcal{G})$. When $k \le i$, however, the step $j = i$ acts on triangle $x y_t y_i$, which does not choose $x y_i$ (of multiplicity $m - i$): because $Y_i = \{y_i, y_t\}$ is a closed set of size $2$, triangle $x y_t y_i$ chooses the edge $y_i y_t$ of multiplicity $m - 2$, so swapping $x y_t y_i$ to $x y_t$ reduces $m_{y_i y_t}$ from $m - 2$ instead of $m_{x y_i}$ from $m - i$ and can strictly decrease $w(\mathcal{G}, 2)$ (from $148$ to $144$ on a 7-vertex TCM with $t = 5, i = 4, k = 3$ satisfying all hypotheses of Lemma 4.5).
   - **Counterexample**: `TCM.exampleLemma45ProofCounterexample`, `TCM.exampleLemma45PaperSwapped`, `TCM.exampleLemma45ProofCounterexample_hypotheses`, and `TCM.exampleLemma45PaperSwapped_weight_lt` ([`ConsecutiveClosedSets.lean`](Papers/arxiv_2312_11446/ConsecutiveClosedSets.lean)).
   - **Formalized statement**: Using closed-pair cloning (`TCM.cloneClosedPair`) and swap sequences proves Lemma 4.5 in full for all $4 \le t \le |V|$ and $\alpha > 1$ (`TCM.consecutive_closedSets_exists_lt_tcmWeight` in [`ConsecutiveClosedSets.lean`](Papers/arxiv_2312_11446/ConsecutiveClosedSets.lean)).

3. **Lemma 4.6 (`mainr_3.tex:658–662`) — omitted extremality hypothesis**
   - **Note**: Lemma 4.6 states the degree-multiplicity bound $\sum_{j \ge t} d_j(x) \le m - 1 - t$ for an arbitrary TCM $\mathcal{G}$ on $[m]$, whereas its proof (`mainr_3.tex:663–665`) applies Lemma 4.3, which requires $\mathcal{G}$ to be extremal with respect to some $\alpha > 1$. On a non-extremal 4-vertex TCM where every triple containing vertex $0$ chooses an edge incident to $0$, one has $d_1(0) = 3 > 2$.
   - **Counterexample**: `TCM.exampleNonExtremalLemma46Counterexample` and `TCM.exampleNonExtremalLemma46Counterexample_violates_bound` ([`ExtremalSwaps.lean`](Papers/arxiv_2312_11446/ExtremalSwaps.lean)).
   - **Formalized statement**: `TCM.sum_degAtMult_le_of_isExtremal` ([`ExtremalSwaps.lean`](Papers/arxiv_2312_11446/ExtremalSwaps.lean)), assuming `G.IsExtremal α` and `1 < α`.

4. **Lemma 4.8 (`mainr_3.tex:736–741`, Karamata's Inequality) — omitted equal-sum or monotonicity hypothesis**
   - **Note**: Lemma 4.8 states $\sum_{i=1}^n f(\lambda_i) \le \sum_{i=1}^n f(\mu_i)$ for an arbitrary convex function $f$ on $I$ under weak submajorization ($\sum_{i=1}^k \lambda_i \le \sum_{i=1}^k \mu_i$ for all $k \in [n]$), omitting either equality of total sums $\sum_{i=1}^n \lambda_i = \sum_{i=1}^n \mu_i$ or monotonicity of $f$ on $I$ (for example, $n = 1$, $f(x) = -x$, $\lambda_1 = 0 \le 1 = \mu_1$ gives $f(\lambda_1) = 0 > -1 = f(\mu_1)$). Both downstream applications in the paper hold: Lemma 4.10 satisfies $\sum (a_j - x_j) = n - n' = \sum (a_j - y_j)$, and Lemma 4.11 applies $f(x) = \alpha^x$ with $\alpha \ge 1$, which is nondecreasing as well as convex.
   - **Counterexample**: `karamata_weak_counterexample` ([`UpperBoundInequalities.lean`](Papers/arxiv_2312_11446/UpperBoundInequalities.lean)).
   - **Amended statements**: `karamata_of_sum_eq` and `karamata_of_monotoneOn` ([`UpperBoundInequalities.lean`](Papers/arxiv_2312_11446/UpperBoundInequalities.lean)).

5. **Lemma 5.1 (`mainr_3.tex:920–924`) and Lemma 5.3 first inequality (`mainr_3.tex:964–965`) — sign restriction on $\alpha$**
   - **Note**: Question 1.4 (`mainr_3.tex:100`) defines $w(\mathcal{G}, \alpha)$ and $H_2(m, \alpha)$ for all $\alpha \in \mathbb{R}$; Lemma 5.1 states the split recurrence for $H_2(m, \alpha)$ without restricting $\alpha \ge 0$ (and for $h_2(m, \alpha)$ assuming only $\alpha \ne 0$), and the first sentence of Lemma 5.3 (`mainr_3.tex:964–965`) states the lower bound on $\widetilde{g}(k + 1, \alpha)$ for $\alpha \ne 0$ before specializing to $\alpha > 1$. When $\alpha < 0$ and an odd exponent occurs, multiplying $w(\mathcal{G}_1, \alpha) \le H_2(a, \alpha)$ by $\alpha^{m-a} < 0$ reverses the inequality.
   - **Counterexamples**: `maxTwoRecWeight_recurrence_neg_counterexample` and `normTwoRecWeight_recurrence_neg_counterexample` ([`LowerRecurrence.lean`](Papers/arxiv_2312_11446/LowerRecurrence.lean)), and `tildeG_succ_ge_min_neg_counterexample` ([`AsymptoticLowerBound.lean`](Papers/arxiv_2312_11446/AsymptoticLowerBound.lean)).
   - **Amended statements**: `maxTwoRecWeight_recurrence` ($0 \le \alpha$) and `normTwoRecWeight_recurrence` ($0 < \alpha$) ([`LowerRecurrence.lean`](Papers/arxiv_2312_11446/LowerRecurrence.lean)), and `tildeG_succ_ge_min` ($0 < \alpha$) ([`AsymptoticLowerBound.lean`](Papers/arxiv_2312_11446/AsymptoticLowerBound.lean)).

## Source & Attribution

- **Title**: *An intermediate case of exponential multivalued forbidden matrix configuration*
- **Author(s)**: Wallace Peaslee, Attila Sali, Jun Yan
- **Copyright**: Copyright © 2023 Wallace Peaslee, Attila Sali, Jun Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.11446 (`arXiv:2312.11446`, version `arXiv:2312.11446v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, figures, small-$m$ tables, and conditional consequences of the open conjectures in `arXiv:2312.11446v1` are formalized inside `namespace Papers.arxiv_2312_11446` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Conjecture 1.10 ($H(m, 2) = H_2(m, 2)$ for $m \ge 3$) and its Section 6 generalization ($H(m, \alpha) = H_2(m, \alpha)$ for $m \ge 3$ and $\alpha \ge 2$) are open problems proposed by the paper; they are formalized as `Prop` definitions (`TwoRecOptimalityAtTwo` and `TwoRecOptimalityGeTwo`) and their stated consequences for $\operatorname{forb}(m, 3, M)$ and asymptotic limits are proved conditionally on those hypotheses. Minor statement/proof discrepancies identified during formalization of `arXiv:2312.11446v1` are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Overview

| Module | Paper Section | Summary |
|:--- |:--- |:--- |
| [`ForbiddenMatrix.lean`](Papers/arxiv_2312_11446/ForbiddenMatrix.lean) | Sec. 1 | Simple $r$-matrices (`IsSimpleMatrix`), configuration containment (`ContainsConfig`, `AvoidsConfig`), forbidden numbers (`forbFamily`, `forb`), column-set matrices (`colMatrix`), and target matrix $M = \bigl[\begin{smallmatrix} 0 & 1 \\ 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr]$ (`targetM`, `targetMR`). |
| [`BackgroundBounds.lean`](Papers/arxiv_2312_11446/BackgroundBounds.lean) | Sec. 1 | Theorem 1.1 (`forb_completeMatrix`, Sauer–Perles–Shelah), Theorem 1.2 (`forbFamily_dichotomy`, Füredi–Sali polynomial vs. exponential dichotomy), and exact binary forbidden number $\operatorname{forb}(m, 2, M) = \lfloor 3m/2 \rfloor + 1$ (`forb_targetM_two_eq`). |
| [`Choices.lean`](Papers/arxiv_2312_11446/Choices.lean) | Sec. 1 & 2.1 | Equation (1) (`trivi_lower_upper_bound`), triple choices (`Choice`, `Choice.IsGood`, `Choice.IsBad`), extremal choice decomposition (`forb_targetM_eq_max_forbChoice`, `existsUnique_choice_of_isExtremal`), valid columns, and Lemma 2.3 (`forbChoice_eq_sum`, `forbChoice_eq_sum_mul`). |
| [`ZeroImplications.lean`](Papers/arxiv_2312_11446/ZeroImplications.lean) | Sec. 2.2 | Zero implications (`HasZeroImplication`), directed zero-implication multigraph $\mathcal{D}_{\mathcal{B}}$ (`zeroImpMult`, `zeroImpDigraph`), edge count for good choices (`zeroImpEdgeCount_eq_of_isGood`), and Figure 2 (`exampleGoodChoice5`). |
| [`TriangularChoice.lean`](Papers/arxiv_2312_11446/TriangularChoice.lean) | Sec. 1 (Def. 1.3, Q. 1.4) | Triangular choice multigraphs (`TriangularChoiceMultigraph` / `TCM`), underlying graph (`TCM.toGraph`), edge multiplicities (`TCM.edgeMult`), exponential weight $w(\mathcal{G}, \alpha)$ (`TCM.tcmWeight`), and $H(m, \alpha)$ (`maxTCMWeight`, `TCM.IsExtremal`). |
| [`TwoRecursiveTCM.lean`](Papers/arxiv_2312_11446/TwoRecursiveTCM.lean) | Sec. 1 (Def. 1.3, Q. 1.4) | 2-recursive TCMs (`TCM.IsTwoRecursive`), compatible multigraph union characterization (`TCM.isTwoRecursive_iff_graph_union`), recursive join (`TCM.joinTwoRec`, `TCM.tcmWeight_joinTwoRec`), Figure 1 (`TCM.exampleTCM5`), and $H_2(m, \alpha)$ (`maxTwoRecWeight`). |
| [`GoodChoiceReduction.lean`](Papers/arxiv_2312_11446/GoodChoiceReduction.lean) | Sec. 3.1 | Strongly connected condensation analysis, Lemma 3.1 (`valid01Count_le`, `valid01Count_eq_of_isAcyclic`), Definition 3.2 (`Choice.toTCM`), Lemma 3.3 (`sum_nonEdgeCount_mul_pow`, `forbChoice_isGood_le`), uniformly directed realizations (`exists_perm_uniformlyDirected_goodChoice`), and lower half of Theorem 1.5 (`forb_targetM_ge_maxTwoRecWeight`). |
| [`ClosureDigraph.lean`](Papers/arxiv_2312_11446/ClosureDigraph.lean) | Sec. 3.2 | Transitive closure digraph $\overline{\mathcal{D}}_{\mathcal{B}}$ (`closureDigraph`), independence equivalence relation (`indepRel`, Lemma 3.5 `indepRel_equivalence`), block structure (`blockSet`, Lemma 3.6 `blocks_same_direction`, `exists_block_ordering`, Lemma 3.7 `block_not_matIc_before` / `block_not_matI_after`), and Lemma 3.8 (`valid01Count_le_card_add_blocks`). |
| [`BadChoiceReduction.lean`](Papers/arxiv_2312_11446/BadChoiceReduction.lean) | Sec. 3.2 & Thm. 1.5 | Special blocks (`IsSpecialBlock`), Proposition 3.9 (`valid01Count_le_card_add_blocks_sub_special`, `exists_goodChoice_nonSingleton_le`), Theorem 3.4 (`max_forbChoice_isBad_le`), and Theorem 1.5 (`forb_targetM_bounds`). |
| [`ClosedSets.lean`](Papers/arxiv_2312_11446/ClosedSets.lean) | Sec. 4.1 | Closed sets in TCMs (Definition 4.1 `TCM.IsClosedSet`), Lemma 4.2 (`TCM.closedSet_subset_or_subset`), maximal proper closed set partition (`TCM.IsMaximalClosedSet`, `TCM.maximalClosedSetPartition`), and Figure 3 (`TCM.exampleClosedSets5_maximal_parts`). |
| [`ExtremalSwaps.lean`](Papers/arxiv_2312_11446/ExtremalSwaps.lean) | Sec. 4.2 | Single and double swaps (Lemma 4.3 `TCM.isExtremal_choice_eq_iff`, Lemma 4.4 `TCM.tcmWeight_lt_doubleSwap`), closed-pair cloning (`TCM.cloneClosedPair`), pair consolidation (`TCM.consolidatePair`), and Lemma 4.6 (`TCM.sum_degAtMult_le_of_isExtremal`). |
| [`ConsecutiveClosedSets.lean`](Papers/arxiv_2312_11446/ConsecutiveClosedSets.lean) | Sec. 4.2 | Nested closed-set chain analysis, Lemma 4.5 (`TCM.consecutive_closedSets_ncard_eq_two`, `TCM.consecutive_closedSets_exists_lt_tcmWeight` for all $t \ge 4$), and uncovered-vertex shrinking (`TCM.isExtremal_and_uncoveredVertices_cloneClosedPair`). |
| [`ExtremalClosedSets.lean`](Papers/arxiv_2312_11446/ExtremalClosedSets.lean) | Sec. 4.2 | Proposition 4.7 (`TCM.exists_extremal_closedSet_two_or_three`) and maximal-closed-set size $\ge 2$ (`TCM.exists_extremal_maximalClosedSets_two_le`) for all $\alpha \ge 2$. |
| [`UpperBoundInequalities.lean`](Papers/arxiv_2312_11446/UpperBoundInequalities.lean) | Sec. 4.3 | Lemma 4.8 (`karamata_of_sum_eq`, `karamata_of_monotoneOn`), Lemma 4.9 (`weighted_sum_le_of_partial_sums_le`), Lemma 4.10 (`sum_sq_sub_le_greedyFill`), and Lemma 4.11 (`TCM.sum_pow_edgeMult_compl_le`, `TCM.sum_two_pow_edgeMult_compl_le`). |
| [`UpperBounds.lean`](Papers/arxiv_2312_11446/UpperBounds.lean) | Sec. 4.3 & Thm. 6.1 | Exact values of $H(m, \alpha)$ and $h(m, 2)$ for $m \le 6$ (`maxTCMWeight_four`, `maxTCMWeight_five`, `maxTCMWeight_six`, `maxTCMWeight_six_two`), Theorem 6.1 (`maxTCMWeight_le_general`), Theorem 1.6 (`maxTCMWeight_two_le`), and Theorem 1.7 (`forb_targetM_le`). |
| [`LowerRecurrence.lean`](Papers/arxiv_2312_11446/LowerRecurrence.lean) | Sec. 5.1 & 5.2 | Normalized weight $h_2(m, \alpha)$ (`normTwoRecWeight`), Lemma 5.1 (`maxTwoRecWeight_recurrence`, `normTwoRecWeight_recurrence`), greedy 2-recursive construction $\mathcal{G}(m)$ (`dyadicExp`, `greedyTwoRecTCM`, `barNormWeight_recurrence`), Lemma 5.2 (`barNormWeight_pow_two`), and exact table values $H_2(m, 2)$ for $1 \le m \le 8$. |
| [`AsymptoticLowerBound.lean`](Papers/arxiv_2312_11446/AsymptoticLowerBound.lean) | Sec. 5.2 & Thm. 1.8 | Series $\lambda(\alpha) = \sum_{j=1}^\infty 2^{j-1}/\alpha^{2^j}$ (`lambdaConst`, `summable_lambdaConst`, `one_div_two_mul_lt_lambdaConst`, `mul_lambdaConst_gt_quarter`), dyadic block minimum $\widetilde{g}(k, \alpha)$ (`tildeG`), Lemma 5.3 (`tildeG_succ_ge_min`, `tendsto_tildeG`, `liminf_barNormWeight`), and Theorem 1.8 (`eventually_maxTwoRecWeight_gt`, `eventually_forb_targetM_ge`). |
| [`OptimalSplitsBase.lean`](Papers/arxiv_2312_11446/OptimalSplitsBase.lean) | Sec. 5.3 & 6 | Optimal split part size (`optimalSplitPart`), exact $m = 5, 6$ phase transition at $\alpha = \sqrt{2} + 1$ (`maxTwoRecWeight_six_of_le`, `maxTwoRecWeight_six_of_ge`), and base cases $3 \le m \le 48$ for all $\alpha \ge 2$ (`maxTwoRecWeight_eq_optimal_split_le_48`). |
| [`OptimalSplitsCases.lean`](Papers/arxiv_2312_11446/OptimalSplitsCases.lean) | Sec. 5.3 | Major/minor term calculus (`majorTerm`, `minorTerm`) and all twelve inductive subcases 1.1.1–2.4.2 (`majorTerm_split_le_dyadic_of_ge_five`) for $k \ge 5$ and $\alpha \ge 2$. |
| [`OptimalSplits.lean`](Papers/arxiv_2312_11446/OptimalSplits.lean) | Sec. 5.3 & 6 | Theorem 6.2 (`maxTwoRecWeight_eq_optimal_split`, `tendsto_maxTwoRecWeight_div`), Theorem 5.4 (`dyadicExpTwo`, `normTwoRecWeight_two_eq_optimal_split` for all $m \ge 2, m \ne 6$), Lemma 5.5 (`normTwoRecWeight_two_le_dyadicSum_log`, `normTwoRecWeight_two_eq_dyadicSum_log_iff`), Theorem 1.9 (`maxTwoRecWeight_two_eq_optimal_split`, `tendsto_maxTwoRecWeight_two_div`), and Conjectures 1.10 & 6.3 (`TwoRecOptimalityAtTwo`, `TwoRecOptimalityGeTwo`). |

## Main Theorem Correspondence

| Paper Item | Lean Declaration (`namespace Papers.arxiv_2312_11446`) |
|:--- |:--- |
| Theorem 1.1 (Sauer's Theorem) | `forb_completeMatrix` |
| Theorem 1.2 (Füredi–Sali Dichotomy) | `forbFamily_dichotomy` |
| Equation (1) & Binary Bound | `trivi_lower_upper_bound`, `forb_targetM_two_eq` |
| Theorem 1.5 | `forb_targetM_bounds` |
| Theorem 1.6 | `maxTCMWeight_two_le` |
| Theorem 1.7 | `forb_targetM_le` |
| Theorem 1.8 & Riemann Sum Bound | `eventually_maxTwoRecWeight_gt`, `eventually_forb_targetM_ge`, `mul_lambdaConst_gt_quarter` |
| Theorem 1.9 | `maxTwoRecWeight_two_recurrence_exact`, `maxTwoRecWeight_two_eq_optimal_split`, `tendsto_maxTwoRecWeight_two_div` |
| Conjecture 1.10 | `TwoRecOptimalityAtTwo`, `forb_three_targetM_eq_of_twoRecOptimalityAtTwo`, `tendsto_forb_three_targetM_of_twoRecOptimalityAtTwo` |
| Lemma 2.3 | `forbChoice_eq_sum`, `forbChoice_eq_sum_mul` |
| Lemma 3.1 | `valid01Count_le`, `valid01Count_eq_of_isAcyclic` |
| Lemma 3.3 | `sum_nonEdgeCount_mul_pow`, `forbChoice_isGood_le` |
| Theorem 3.4 | `max_forbChoice_isBad_le` |
| Lemmas 3.5–3.8 & Prop. 3.9 | `indepRel_equivalence`, `blocks_same_direction`, `block_not_matIc_before`, `block_not_matI_after`, `valid01Count_le_card_add_blocks`, `valid01Count_le_card_add_blocks_sub_special`, `exists_goodChoice_nonSingleton_le` |
| Lemma 4.2 | `TCM.closedSet_subset_or_subset`, `TCM.maximalClosedSetPartition` |
| Lemmas 4.3–4.6 | `TCM.isExtremal_choice_eq_iff`, `TCM.tcmWeight_lt_doubleSwap`, `TCM.consecutive_closedSets_ncard_eq_two`, `TCM.consecutive_closedSets_exists_lt_tcmWeight`, `TCM.sum_degAtMult_le_of_isExtremal` |
| Proposition 4.7 | `TCM.exists_extremal_closedSet_two_or_three`, `TCM.exists_extremal_maximalClosedSets_two_le` |
| Lemmas 4.8–4.11 | `karamata_of_sum_eq`, `karamata_of_monotoneOn`, `weighted_sum_le_of_partial_sums_le`, `sum_sq_sub_le_greedyFill`, `TCM.sum_pow_edgeMult_compl_le`, `TCM.sum_two_pow_edgeMult_compl_le` |
| Lemmas 5.1–5.3 | `maxTwoRecWeight_recurrence`, `normTwoRecWeight_recurrence`, `barNormWeight_pow_two`, `tildeG_succ_ge_min`, `tendsto_tildeG`, `liminf_barNormWeight` |
| Theorem 5.4 & Lemma 5.5 | `dyadicExpTwo_spec`, `dyadicExpTwo_unique`, `normTwoRecWeight_two_eq_optimal_split`, `normTwoRecWeight_two_le_dyadicSum_log`, `normTwoRecWeight_two_eq_dyadicSum_log_iff`, `limsup_normTwoRecWeight_two` |
| Theorem 6.1 | `maxTCMWeight_le_general` |
| Theorem 6.2 | `maxTwoRecWeight_eq_dyadic_split_of_ne_six`, `maxTwoRecWeight_eq_optimal_split`, `tendsto_maxTwoRecWeight_div` |
| Conjecture 6.3 | `TwoRecOptimalityGeTwo`, `tendsto_maxTCMWeight_div_of_twoRecOptimalityGeTwo` |
