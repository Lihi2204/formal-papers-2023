# Preferential Pliable Index Coding (`arXiv:2305.06577v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, theoretical
characteristics, Pareto boundary calculation methods, greedy cover coding algorithms, and
appendix proofs from:

- **Authors**: Daniel Byrne, Lawrence Ong, Parastoo Sadeghi, and Badri N. Vellambi
- **Title**: *Preferential Pliable Index Coding*
- **Source**: `arXiv:2305.06577v2` (https://arxiv.org/abs/2305.06577, 2023)

## Formalization Notes

The notes below record a minor formula discrepancy observed in the compiled LaTeX source of
Daniel Byrne, Lawrence Ong, Parastoo Sadeghi, and Badri N. Vellambi, *Preferential Pliable Index
Coding*, `arXiv:2305.06577v2` (`PPICOD-ISIT-extended.tex`), together
with its amended statement and compiling witness in Lean 4.

### 1. Proposition 8 (`PPICOD-ISIT-extended.tex`, lines 613–615)

- **Compiled source statement (`arXiv:2305.06577v2`)**:
  > **Proposition 8.** Choosing $\eta_i = \min_{j \in [1:m]} P_{i,j}$, for all $i \in [1:n]$,
  > Algorithm 1 always produces a code that achieves
  > $s^* = \min\big\{m, \sum_{i \in [1:n]} \min_{j \in [1:m]} P_{i,j}\big\}$.

- **Observation**:
  By Equation (4) (`PPICOD-ISIT-extended.tex`, line 260), the overall satisfaction metric of
  any valid decoding choice $D : [1:n] \to [1:m]$ ($D(i) \in [1:m] \setminus H_i$) is
  $$s(D) = \sum_{i=1}^n P_{i, D(i)} \ge \sum_{i=1}^n \min_{j \in [1:m] \setminus H_i} P_{i,j}.$$
  This lower bound is attained by choosing $D^*(i) \in \arg\min_{j \in [1:m] \setminus H_i}
  P_{i,j}$ for each receiver $i$, so the minimum achievable satisfaction metric is
  $$s^* = \sum_{i \in [1:n]} \min_{j \in [1:m] \setminus H_i} P_{i,j},$$
  without taking a minimum with $m$. The discussion immediately following Proposition 8 (lines
  617–618) notes that a code achieving $s^*$ can be trivially constructed by transmitting either
  (i) $n$ uncoded messages $(X_{D^*(i)})_{i=1}^n$ or (ii) all $m$ uncoded messages $X_{[1:m]}$
  (giving trivial code length $\min\{n, m\} \le m$, as in Proposition 3), and Section V (line 637)
  likewise uses $s^* = \sum_{i=1}^n \min_j P_{i,j} = 20$ on an instance with $m = 8$ and $n = 20$.
  In Proposition 8, the code-length bound $m$ was inadvertently placed inside $\min\{m, \dots\}$ in
  the expression for $s^*$. When $\sum_{i=1}^n \min_{j \in [1:m] \setminus H_i} P_{i,j} > m$ (for
  example whenever $n > m$ under the consecutive-integer preference structure (10) where
  $\min_j P_{i,j} = 1$), the value $\min\{m, \sum_{i=1}^n \min_j P_{i,j}\} = m$ is strictly
  smaller than $s^*$ and cannot be achieved by any valid decoding choice.

- **Lean 4 counterexample to the literal $\min\{m, \dots\}$ expression**:
  - `Papers.arxiv_2305_06577.counterexampleProp8` and
    `Papers.arxiv_2305_06577.erratum_prop_lowest_score_counterexample`
    (`Papers/arxiv_2305_06577/Algorithm.lean`): a concrete `3`-receiver, `2`-message PPICOD
    instance (`n = 3, m = 2`) over `ZMod 2` with $|H_i| = 1 \subsetneq [1:2]$ and $P_{i,j} = 1$ for
    $j \notin H_i$, satisfying `HasPositiveRanks` and the consecutive-integer preference structure
    `HasConsecutivePreferences` (Equation 10). Every pair $(\ell, s)$ in the feasible region has
    $s = s^* = 3$, whereas $\min\{m, \sum_{i=1}^n \min_{j \notin H_i} P_{i,j}\} = \min\{2, 3\} = 2$
    is not an achievable satisfaction metric.

- **Sharp amended statement in Lean 4**:
  - `Papers.arxiv_2305_06577.PPICODProblem.prGrCov_satisfactionMetric_eq_optimalSatisfactionSum`
    (`Papers/arxiv_2305_06577/Algorithm.lean`): when $\eta_i = \min_{j \in [1:m] \setminus H_i}
    P_{i,j}$ (`prob.minPrefRank`) for all $i \in [1:n]$, every nondeterministic execution
    (`IsPrGrCov`, over arbitrary `arg max` tie-breaking) of Algorithm 1 (`PrGrCov`) produces a
    valid linear PPICOD code achieving the true minimum satisfaction metric
    $s^* = \sum_{i \in [1:n]} \min_{j \in [1:m] \setminus H_i} P_{i,j}$
    (`prob.optimalSatisfactionSum`), and this value coincides with
    $\min\{m, \sum_{i \in [1:n]} \min_{j \in [1:m] \setminus H_i} P_{i,j}\}$ if and only if
    $\sum_{i \in [1:n]} \min_{j \in [1:m] \setminus H_i} P_{i,j} \le m$ (with
    `prGrCovLinearCode_satisfactionMetric_eq_optimalSatisfactionSum` as the deterministic
    realization corollary).

## Source & Attribution

- **Title**: *Preferential Pliable Index Coding*
- **Author(s)**: Daniel Byrne, Lawrence Ong, Parastoo Sadeghi, Badri N. Vellambi
- **Copyright**: Copyright © 2023 Daniel Byrne, Lawrence Ong, Parastoo Sadeghi, Badri N. Vellambi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.06577 (`arXiv:2305.06577v2`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**:
  - All definitions, remarks, propositions, lemmas, examples, and proofs from Section II, Section III (including Section III-A and Section III-B), Section IV (including Algorithm 1 and Propositions 7–8), Section V (Equation 10 and Section V-A), and Appendices A–F.
  - Mathematical figures referenced by definitions, examples, and proofs: Figure 1
    (`convexity.pdf`, feasible region $\mathcal{R}$ and Pareto boundary
    $\mathcal{R}^* = \{(1, 3), (2, 2)\}$ for Equation 6) and Figure 2 (`graph.pdf`,
    Example 1 weighted bipartite PPICOD graph for Equation 6).
- **Empirical plots not formalized as theorems**:
  - Monte Carlo simulation curves in Figures 3–6 (`cost_alpha_grcov_prgrcov.pdf`,
    `code_length_alpha_grcov_prgrcov.pdf`, `greedy_optimality_sim_random_2023-02-06.pdf`,
    `greedy_optimality_sim_grouped_eta5_2023-02-06.pdf`,
    `greedy_optimality_sim_grouped_eta3_2023-02-06.pdf`), while the underlying mathematical
    preference structures (Equation 10 consecutive-integer preferences and Appendix F Group 1/2
    preference patterns and example vectors) are formalized in `Algorithm.lean`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II: Definition 1, Remark 1, Equations (2)–(5), Pareto boundary $\mathcal{R}^*$, Remark 2, and Section III-A bipartite graph carrier | `Papers/arxiv_2305_06577/Defs.lean` | `PPICODProblem`, `PPICODProblem.prefVector`, `PPICODProblem.sideInfo`, `PPICODProblem.unknownMessages`, `PPICODProblem.prefRank`, `PPICODProblem.IsValidDecodingChoice`, `PPICODProblem.card_validDecodingChoice`, `PPICODProblem.GeneralCode`, `PPICODProblem.LinearPPICODCode`, `PPICODProblem.CanDecodeMessage`, `PPICODProblem.canDecodeMessage_iff_exists_vecMul`, `PPICODProblem.satisfactionMetric`, `PPICODProblem.satisfactionMetric_lt_of_prefRank_lt`, `PPICODProblem.maxSatisfactionMetric`, `PPICODProblem.IsAchievable`, `PPICODProblem.feasibleRegion`, `Dominates`, `paretoBoundary`, `mem_paretoBoundary_iff_isEfficient`, `PPICODProblem.paretoRegion`, `PPICODProblem.minAchievableLength`, `PPICODProblem.minAchievableSatisfaction`, `PPICODProblem.pliableProblem`, `PPICODProblem.satisfactionMetric_pliableProblem`, `PPICODProblem.isPliableEncoding_image_sideInfo_iff`, `PPICODProblem.indexCodingProblem`, `PPICODProblem.satisfactionMetric_indexCodingProblem_eq_iff`, `PPICODProblem.toGenIndexCoding`, `PPICODProblem.isIndexEncoding_toGenIndexCoding_iff`, `PPICODGraph`, `PPICODProblem.toBipartiteGraph` |
| Section III, Section III-A, & Appendix A: Propositions 1–4, Equation (6), Figure 1, Bipartite graph & Example 1 (Figure 2) | `Papers/arxiv_2305_06577/Characteristics.lean` | `PPICODProblem.LinearPPICODCode.padZeros`, `PPICODProblem.IsAchievable.of_le`, `PPICODProblem.IsAchievable.of_lt`, `PPICODProblem.IsGenAchievable.of_lt`, `PPICODProblem.isAchievable_receivers_count`, `PPICODProblem.isAchievable_messages_count`, `PPICODProblem.minSideInfoCard`, `PPICODProblem.mdsMatrix`, `PPICODProblem.canDecodeMessage_mdsMatrix`, `PPICODProblem.isAchievable_sub_minSideInfoCard`, `PPICODProblem.isAchievable_min_receivers_messages`, `PPICODProblem.isAchievable_min_receivers_mds`, `PPICODProblem.fst_le_min_receivers_messages_of_mem_paretoRegion`, `PPICODProblem.fst_le_min_receivers_mds_of_mem_paretoRegion`, `PPICODProblem.length_lt_of_satisfaction_gt_of_mem_paretoRegion`, `examplePPICOD`, `exists_isAchievable_and_forall_ne_not_isAchievable`, `feasibleRegion_examplePPICOD`, `paretoRegion_examplePPICOD`, `PPICODProblem.simpleGraph`, `PPICODProblem.isBipartiteWith_simpleGraph`, `examplePPICOD_edges_eq`, `examplePPICOD_weights` |
| Section III-B & Appendices B, C, D: Lemma 1, $\ell^*$/$s^*$ characterizations, Method 1 (Proposition 5), Method 2 (Proposition 6), $\mathcal{R}_1 \neq \mathcal{R}_2$ | `Papers/arxiv_2305_06577/ParetoBoundary.lean` | `exists_mem_paretoBoundary_dominates_of_mem_diff`, `paretoBoundary_eq_of_subset`, `PPICODProblem.paretoBoundary_eq_paretoRegion_of_subset`, `PPICODProblem.minAchievableLength_eq_sInf_feasibleRegion`, `PPICODProblem.minAchievableSatisfaction_eq_sInf_feasibleRegion`, `PPICODProblem.minCodeLength`, `PPICODProblem.mem_paretoRegion_indexCodingProblem_iff`, `PPICODProblem.FitsDecodingChoice`, `PPICODProblem.card_fitsDecodingChoice`, `PPICODProblem.minCodeLength_eq_minRank_fitsDecodingChoice`, `PPICODProblem.method1Region`, `PPICODProblem.paretoBoundary_method1Region_eq_paretoRegion`, `PPICODProblem.paretoBoundary_genMethod1Region_eq_genParetoRegion`, `PPICODProblem.submatrixComplSideInfo`, `PPICODProblem.submatrixSideInfo`, `PPICODProblem.mulVec_eq_submatrixComplSideInfo_add_submatrixSideInfo`, `PPICODProblem.canDecodeMessage_iff_exists_unit_row_isReducedRowEchelon`, `PPICODProblem.canDecodeMessage_iff_exists_unit_row_rowReduceMatrix`, `numNonzeroRows`, `card_isReducedRowEchelon_ne_zero`, `card_isReducedRowEchelon_ne_zero_le`, `PPICODProblem.method2Region`, `PPICODProblem.paretoBoundary_method2Region_eq_paretoRegion`, `exists_method1Region_ne_method2Region` |
| Sections IV–V & Appendices E, F: `GrCov`, `PrGrCov` (Algorithm 1), Property 4, Complexity bounds, Propositions 7–8, Equation (10), Post-processing, Group 1/2 preferences | `Papers/arxiv_2305_06577/Algorithm.lean` | `PPICODProblem.unknownInSet`, `PPICODProblem.grCovSatisfied`, `PPICODProblem.uniqueDecodedMsg`, `PPICODProblem.subcode_decode_uniqueDecodedMsg`, `PPICODProblem.prGrCovSatisfied`, `PPICODProblem.sumSatisfactionRanks`, `PPICODProblem.etaMax`, `PPICODProblem.fitnessOn`, `PPICODProblem.fitness`, `PPICODProblem.neg_etaMax_le_fitnessOn_of_nonempty`, `PPICODProblem.fitnessOn_empty_lt_of_nonempty`, `PPICODProblem.IsPrGrCovInnerExec`, `PPICODProblem.IsPrGrCovTraceExec`, `PPICODProblem.IsPrGrCov`, `PPICODProblem.prGrCovInnerLoop`, `PPICODProblem.prGrCov`, `PPICODProblem.prGrCovTraceLinearCode`, `PPICODProblem.prGrCovLinearCode`, `PPICODProblem.prGrCovInnerLoop_steps_le_m`, `PPICODProblem.prGrCov_length_le_n`, `PPICODProblem.prGrCovTotalSteps_le`, `PPICODProblem.prGrCovTotalEdgeChecks_le`, `PPICODProblem.IsPrGrCovTraceExec.edgeChecks_le`, `PPICODProblem.prGrCovSatisfiedOn_eq_grCovSatisfiedOn`, `PPICODProblem.fitnessOn_one_eq_card_grCovSatisfiedOn`, `PPICODProblem.isPrGrCovInnerStep_one_iff_isGrCovInnerStep`, `PPICODProblem.optimalSatisfactionSum`, `PPICODProblem.prGrCov_satisfactionMetric_eq_optimalSatisfactionSum`, `PPICODProblem.prGrCovLinearCode_satisfactionMetric_eq_optimalSatisfactionSum`, `erratum_prop_lowest_score_counterexample`, `PPICODProblem.HasConsecutivePreferences`, `PPICODProblem.LinearPPICODCode.reduceRows`, `PPICODProblem.LinearPPICODCode.redecodeOptimal`, `PPICODProblem.IsGroup1Preference`, `PPICODProblem.IsGroup2Preference`, `exampleGroupedProblem_isGroup1_and_isGroup2` |
