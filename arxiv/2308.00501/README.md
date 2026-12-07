# Structural Parameterizations of the Biclique-Free Vertex Deletion Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Structural Parameterizations of the Biclique-Free Vertex Deletion Problem* (`arXiv:2308.00501v1`), covering all definitions, reduction rules, fixed-parameter tractable algorithms, $\mathrm{W}[1]$-hardness reductions, and polynomial kernels in Sections 1–6 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems. All cited auxiliary results—including Alon–Gutner's degeneracy neighborhood bound (Lemma 4), the polynomial-time constant-factor feedback vertex set approximation used in Algorithm 1, and Ganian et al.'s (2021) $\mathrm{W}[1]$-hardness of Bounded-Degree Deletion parameterized by treedepth (reduced unconditionally from `Cslib.Complexity.Clique_wHard`)—are proved directly in Lean under standard Lean axioms.

## Source & Attribution

- **Title**: *Structural Parameterizations of the Biclique-Free Vertex Deletion Problem*
- **Author(s)**: Lito Goldmann, Leon Kellerhals, Tomohiro Koana
- **Copyright**: Copyright © 2023 Lito Goldmann, Leon Kellerhals, Tomohiro Koana (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.00501 (`arXiv:2308.00501v1`); DOI: https://doi.org/10.46298/dmtcs.13018
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Two intermediate lemmas in Section 6 of `arXiv:2308.00501v1` admit boundary counterexamples in their literal compiled formulations; both are repairable without affecting any downstream proposition or theorem (all downstream results—Propositions 21, 23, 25 and Theorem 15—are proved in full):

1. **Lemma 17 (`lm:v3`, `main.tex:849–854`, `arXiv:2308.00501v1`)**:
   - *Source statement*: For a graph $G$ with minimum degree at least $2$, $|V_{\ge 3}| \le 2\,\mathrm{fen}(G) - 2$ and there are at most $3\,\mathrm{fen}(G) - 3$ maximal paths and cycles whose internal vertices have degree $2$.
   - *Counterexample*: On the 3-cycle $C_3$ (`⊤ : SimpleGraph (Fin 3)`), every vertex has degree $2$ and $\mathrm{fen}(C_3) = 1$, yet $C_3$ has $1$ maximal cycle while $3\,\mathrm{fen}(C_3) - 3 = 0$. (More generally, a single cycle has $\mathrm{fen} = 1$ and $1$ maximal cycle; an empty graph has $\mathrm{fen} = 0$.)
   - *Formalization*: `Papers.arxiv_2308_00501.lemma_v3_counterexample` proves this counterexample on $C_3$ under standard Lean axioms. `Papers.arxiv_2308_00501.lemma_v3_repaired` proves the sharp repaired bounds: for every finite graph of minimum degree $\ge 2$, $|V_{\ge 3}| \le 2\,\mathrm{fen}(G) - 2$ whenever $V$ is nonempty, $|\mathrm{MaximalChain}(G)| \le 3\,\mathrm{fen}(G) - 3$ whenever $\mathrm{fen}(G) \ge 2$, and $|\mathrm{MaximalChain}(G)| \le 3\,\mathrm{fen}(G)$ unconditionally. `Papers.arxiv_2308_00501.card_le_of_no_long_deg2_path` derives the linear bound $|V| \le |E| \le 3(L+1)\,\mathrm{fen}(G)$ for all $L \ge 3$.

2. **Lemma 19 (`lemma:shorter_path_base`, `main.tex:884–887`, `arXiv:2308.00501v1`)**:
   - *Source statement*: For every weighted 7-vertex path $P = (v_1, \dots, v_7)$ with valid weights (`IsValidPathWeight r 7 w`), there exists a valid weighted 6-vertex path $P' = (v'_1, \dots, v'_6)$ with identical characteristic matrix $M_{P'} = M_P$.
   - *Counterexample*: For every $r \ge 2$, the weighted 7-vertex path `capsToWeight r [0, 0, 0, 0, 0]` with inner residual capacities $(r - w_2, \dots, r - w_6) = (0, 0, 0, 0, 0)$ (i.e., weights $(r - 1, r, r, r, r, r, r - 1)$) has a characteristic matrix that is not achieved by any valid weighted 6-vertex path.
   - *Formalization*: `Papers.arxiv_2308_00501.lemma_shorter_path_base_counterexample` proves this counterexample for all $r \ge 2$ under standard Lean axioms. `Papers.arxiv_2308_00501.shorter_path_repaired_ge2` proves the sharp repair for $r \ge 2$ (every valid path of length $\ge 5$ shortens to a valid path of length $5 \le \ell' \le 9$ with identical characteristic matrix and $\mathrm{opt}(P') \le \mathrm{opt}(P)$), and `Papers.arxiv_2308_00501.shorter_path_uniform` proves the uniform repair for all $r \ge 0$ (every valid path of length $\ge 5$ shortens to $5 \le \ell' \le 10$, matching the maximal chain length bound of $11$ used in the proof of Proposition 21 at `main.tex:977`).

3. **Algorithmic model and parameter boundary notes**:
   - *Lemma 16 (`lm:wbdd_deg_rules`, `main.tex:808–839`)*: `Papers.arxiv_2308_00501.lemma_wbdd_deg_rules_wordRAM` and `Papers.arxiv_2308_00501.lemma_wbdd_deg_rules_ofWBDDInstance` (`WBDDDegWordRAM.lean`) formalize the literal $O(n + m)$ time bound on Word-RAM over compressed sparse row (CSR) graph encodings (`WBDDCSRInstance.encode`), proving uniform `Program.ComputesListInTime` execution of `wbddDegProgram` within `210 * (G.n + G.m + 1)` instructions, exact `WBDD` equivalence, Rules 2–5 reducedness, and `fesNum` monotonicity. Separately, `Papers.arxiv_2308_00501.lemma_wbdd_deg_rules` (`WBDDKernel.lean`) proves `ComputableInPolyTime` on multi-tape Turing machines over the unordered edge-list encoding `encWBDD` used by the `HasPolyKernel` theorems (Propositions 21, 23, 25 and Theorem 15).
   - *Positive-integer parameter convention (`main.tex:328`)*: The source paper defines $\mathbb{N}$ as the positive integers ($k \ge 1$). On unrestricted `BFVD` (`k : ℕ`, including `k = 0`), `bfvd_decidableInTimeO_vc`, `bfvd_decidableInTimeO_dk`, and `bfvd_decidableInTimeO_fvn` include `k + 1` / `+ graphFVN` so the time bounds remain valid at `k = 0` (where checking $K_{i,j}$-freeness still requires $2^{O(\mathrm{vc})}$, $2^{O(d)}$, or $2^{O(\mathrm{fvn})}$ time). Restricted to `BFVDPosK` (`1 ≤ x.k`, matching `main.tex:328`), `bfvdPosK_decidableInTimeO_vc`, `bfvdPosK_decidableInTimeO_dk`, and `bfvdPosK_decidableInTimeO_fvn` realize the literal exponents $16\,\mathrm{vc}\cdot k$, $80\,d k^2$, and $c(k^2 + \mathrm{fvn}\cdot k)$ without `+ 1` or `+ fvn`.
   - *Treedepth gadget (`main.tex:664–695`, `TreedepthHardness.lean`)*: Choosing pendant block size $t = i \cdot n + i + 1$ ensures $t > i \cdot n$ and $t > i$ uniformly for all $n \ge 0$ and $i \ge 1$ while preserving the stated bound $\mathrm{td}(G') \le i \cdot \mathrm{td}(G) + 1$.

## Upstream Libraries Reused

- **Mathlib**: `SimpleGraph`, `SimpleGraph.IsVertexCover`, `SimpleGraph.vertexCoverNum`, `SimpleGraph.IsAcyclic`, `SimpleGraph.deleteEdges`, `SimpleGraph.degree`, `SimpleGraph.sum_degrees_eq_twice_card_edges`.
- **PaperLib**: `PaperLib.Combinatorics.SimpleGraph.Degeneracy` (`SimpleGraph.degeneracy`), `PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet` (`SimpleGraph.IsFeedbackVertexSet`, `SimpleGraph.feedbackVertexNum`), `PaperLib.Combinatorics.SimpleGraph.TwoCoreExt` (`SimpleGraph.IsFeedbackEdgeSet`, `SimpleGraph.fesNum`), and `PaperLib.Combinatorics.StructuralDecomposition.Treedepth` (`SimpleGraph.IsTreedepthDecomposition`, `SimpleGraph.HasTreedepthLe`, `SimpleGraph.treedepth`).
- **Cslib & CslibFrontier**: multi-tape Turing machine complexity (`DecidableInTimeO`, `ComputableInPolyTime`, `ComputableInPolyTime.iterate`, `enc_structure`), Word-RAM list-valued complexity and CSR representations (`Cslib.WordRAM.Program.ComputesListInTime`, `Cslib.Algorithms.WordRAM.DFS.CSRAt`), graph encodings (`Cslib.Complexity.Graph`, `Cslib.Complexity.colorOf`), parameterized complexity (`Cslib.Complexity.FPT`, `Cslib.Complexity.WHard`, `Cslib.Complexity.Clique_wHard`, `Cslib.Complexity.IsKernelization`, `Cslib.Complexity.HasPolyKernel`).

## Main Results Mapping

All public declarations live in `namespace Papers.arxiv_2308_00501` across the concrete leaf modules under `Papers/arxiv_2308_00501/`.

| Paper reference (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Section 1: BDD $\leftrightarrow$ BFVD($i=1$), VC equivalence | `hasBDDSolution_iff_hasBFVDSolution`, `bdd_mem_iff_bfvd_one`, `hasBDDSolution_zero_iff_vertexCover` | `Defs.lean` |
| Rule 1 (`rr:part_of_a_biclique`, L411) | `rule1_hasBFVDSolution_iff`, `rule1_delete_vert_iff` | `Defs.lean` |
| Lemma 1 (`lemma:s-is-vc`, L427) | `lemma_s_is_vc`, `bicliqueCore_isVertexCover_smallerSideUnion` | `Defs.lean` |
| Proposition 2 (`prop:fpt-for-vc`, L435) | `bfvd_decidableInTimeO_vc_sharp`, `bfvd_decidableInTimeO_vc`, `bfvdPosK_decidableInTimeO_vc`, `bfvd_mem_FPT_vc` | `VertexCoverFPT.lean` |
| Proposition 3 (`obs:hitting-set-case`, L456) | `bfvd_decidableInTimeO_hittingSet_sharp`, `bfvd_decidableInTimeO_hittingSet`, `bfvd_mem_FPT_dkij` | `HittingSetFPT.lean` |
| Lemma 4 (`lemma:not-many-hit-many`, L477) | `lemma_not_many_hit_many` | `DegeneracyCore.lean` |
| Lemma 5 (`lemma:must-hit-many`, L486) | `lemma_must_hit_many` | `DegeneracyCore.lean` |
| Lemma 6 (`lemma:branches`, L503) | `lemma_branches` | `DegeneracyCore.lean` |
| Theorem 7 (`thm:fpt-for-dk`, L523) | `bfvd_decidableInTimeO_dk`, `bfvdPosK_decidableInTimeO_dk`, `bfvd_mem_FPT_dk` | `DegeneracyFPT.lean` |
| Theorem 8 (`thm:fpt-fvn`, L545) & Lemma 13 (`lem:fpt-fvn-time`, L645) | `bfvd_decidableInTimeO_fvn`, `bfvdPosK_decidableInTimeO_fvn`, `bfvd_mem_FPT_fvn_k` | `FeedbackVertexFPT.lean` |
| Corollary 9 (L553) | `bfvdGe2_decidableInTimeO_fvn`, `bfvdGe2_mem_FPT_fvn` | `FeedbackVertexFPT.lean` |
| Observation 10 (`obs:q-center`, L591) | `obs_q_center` | `FeedbackVertexCore.lean` |
| Lemma 11 (`lem:large-r`, L599) | `lem_large_r` | `FeedbackVertexCore.lean` |
| Lemma 12 (`lem:large-q`, L625) | `lem_large_q` | `FeedbackVertexCore.lean` |
| Theorem 14 (L664): W[1]-hardness by treedepth | `bfvd_wHard_treedepth`, `bddToBFVD_mem_iff`, `bddToBFVD_treedepth_le` (from `bdd_wHard_treedepth`) | `TreedepthHardness.lean`, `BDDTreedepthHardness.lean` |
| Theorem 15 (`thm:bdd-fen-kernel`, L703) | `thm_bdd_fen_kernel`, `thm_bfvd_fen_hasPolyKernel` | `FeedbackEdgeKernel.lean` |
| Rules 2–5 & Lemma 16 (`lm:wbdd_deg_rules`, L737–839) | `rule2_wbdd_low_weight`, `rule3_wbdd_high_weight`, `rule4_wbdd_deg_0`, `rule5_wbdd_deg_1_eq`, `rule5_wbdd_deg_1_pred`, `computesListInTime_wbddDegProgram`, `lemma_wbdd_deg_rules_wordRAM`, `lemma_wbdd_deg_rules_ofWBDDInstance`, `wbddDegReduceExhaustive`, `lemma_wbdd_deg_rules` | `WBDDRules.lean`, `WBDDDegCSR.lean`, `WBDDDegLinearCore.lean`, `WBDDDegLinearPotential.lean`, `WBDDDegWordRAMCode.lean`, `WBDDDegWordRAM.lean`, `WBDDKernelStep.lean`, `WBDDKernelStepPoly.lean`, `WBDDKernel.lean` |
| Lemma 17 (`lm:v3`, L849) | `lemma_v3_counterexample` (disproof), `lemma_v3_repaired` (repair), `card_le_of_no_long_deg2_path` | `FeedbackEdgeStruct.lean` |
| Definition 18 (`def:charm`, L868) | `charMatrix`, `pathOpt`, `pathBoundaryMin` | `PathMatrixDefs.lean` |
| Lemma 19 (`lemma:shorter_path_base`, L884) | `lemma_shorter_path_base_counterexample` (disproof), `shorter_path_repaired_ge2`, `shorter_path_uniform` (repairs) | `PathMatrix.lean` |
| Rule 6 (`rr:wbdd_path`, L897) & Lemma 20 (`lemma:wbdd_path`, L904) | `lemma_wbdd_path` | `WBDDPathRule.lean` |
| Proposition 21 (`prop:wbdd_kernel`, L966) | `prop_wbdd_kernel`, `prop_wbdd_kernel_hasPolyKernel` | `WBDDKernel.lean` |
| Rule 7 (`rr:weight`, L986) & Lemma 22 (`lemma:rr:weight`, L991) | `lemma_rr_weight_shift`, `lemma_rr_weight` | `WBDDRules.lean` |
| Proposition 23 (`thm:bdd_fen`, L1001) | `thm_bdd_fen`, `thm_bdd_fen_hasPolyKernel` | `BDDKernel.lean` |
| Rule 8 (`rr:fen:bfvd-1`, L1019) | `rr_fen_bfvd_1`, `not_partOfBicliqueVert_of_degree_le_one` | `FeedbackEdgeKernel.lean` |
| Rule 9 (`rr:fen:bfvd-2`, L1026) & Lemma 24 (L1031) | `lemma_rr_fen_bfvd_2`, `not_partOfBicliqueVert_of_deg2_path5` | `FeedbackEdgeKernel.lean` |
| Proposition 25 (`prop:bfvd-fen`, L1045) | `prop_bfvd_fen`, `prop_bfvd_fen_hasPolyKernel` | `FeedbackEdgeKernel.lean` |
| Joint non-vacuity & counterexample witnesses | `witness_K22_bfvdGe2_yes`, `witness_star3_bdd_yes`, `witness_C4_wbdd_yes`, `witness_innerDegTwoPath_path5`, `witness_case1_disproofs`, `witness_kernels_separate_yes_no` | `Witnesses.lean` |

## Module Structure

- **Foundations & Section 2**: `Defs.lean`, `GraphPrimitives.lean`, `BicliqueScan.lean`, `BicliqueEnum.lean`, `Odometer.lean`, `VertexCoverCore.lean`, `VertexCoverFPT.lean`, `HittingSetCore.lean`, `HittingSetFPT.lean`.
- **Section 3 (Degeneracy + $k$)**: `DegeneracyCore.lean`, `DegeneracyStep.lean`, `DegeneracyFPT.lean`.
- **Section 4 (Feedback Vertex Number)**: `FeedbackVertexCore.lean`, `FVSApproxCore.lean`, `FVSApprox.lean`, `FVSApproxPoly.lean`, `FeedbackVertexStep.lean`, `FeedbackVertexStepPoly.lean`, `FeedbackVertexFPT.lean`.
- **Section 5 (Treedepth $\mathrm{W}[1]$-Hardness)**: `BDDTreedepthCore.lean`, `BDDTreedepthPoly.lean`, `BDDTreedepthSwitch.lean`, `BDDTreedepthForward.lean`, `BDDTreedepthHardness.lean`, `TreedepthHardness.lean`.
- **Section 6 (Feedback Edge Number Kernels)**: `PathMatrixDefs.lean`, `PathMatrix.lean`, `WBDDRules.lean`, `WBDDPathRule.lean`, `FeedbackEdgeNum.lean`, `FeedbackEdgeStruct.lean`, `WBDDDegCSR.lean`, `WBDDDegLinearCore.lean`, `WBDDDegLinearPotential.lean`, `WBDDDegWordRAMCode.lean`, `WBDDDegWordRAM.lean`, `WBDDKernelCore.lean`, `WBDDKernelStep.lean`, `WBDDKernelStepPoly.lean`, `WBDDKernel.lean`, `BDDKernel.lean`, `FeedbackEdgeKernel.lean`.
- **Joint Witnesses**: `Witnesses.lean`.
