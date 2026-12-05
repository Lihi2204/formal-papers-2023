# Succinct Data Structure for Graphs with $d$-Dimensional $t$-Representation (`arXiv:2311.02427`)

Lean 4 formalization of Girish Balakrishnan, Sankardeep Chakraborty, Seungbum Jo, N S Narayanaswamy, and Kunihiko Sadakane, *"Succinct Data Structure for Graphs with $d$-Dimensional $t$-Representation"* (`arXiv:2311.02427`).

Every definition, supporting data structure (Jacobson binary `rank`, Clark–Munro binary `select`, Munro–Raman–Raman–Rao permutation inverse, Fredman–Komlós–Szemerédi static hashing, Willard X-fast trie, Fischer–Heun `2n + o(n)` RMQ, Golynski–Munro–Rao multi-regime `rank`/`select`/`access`, Esperet boxicity bound, and Griggs–West interval-number bound), main theorem, corollary, and conditional hardness reduction in the compiled source (`main.tex`) is proved from first principles under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms or megatheorems. All algorithmic bounds are formally verified as concrete `Cslib.WordRAM.Code .standard` programs over explicit bit-packed memory layouts (`ExecWithin`).

## Source & Attribution

- **Title**: *Succinct Data Structure for Graphs with $d$-Dimensional $t$-Representation*
- **Author(s)**: Girish Balakrishnan, Sankardeep Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane
- **Copyright**: Copyright © 2023 Girish Balakrishnan, Sankardeep Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.02427 (`arXiv:2311.02427`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2311_02427.CombinatorialBMMConjecture` (the combinatorial Boolean Matrix Multiplication conjecture of Henzinger–Krinninger–Nanongkai–Saranurak, STOC 2015, formulated as a `Prop` binder for `Papers.arxiv_2311_02427.thm_hardness_bmm_conditional`).

## Theorem & Declaration Map

All declarations live under `namespace Papers.arxiv_2311_02427`.

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Section 2 Preliminaries (`main.tex:210-240`) | `Box`, `TDRep`, `HasTDRep`, `HasTIntervalRep`, `HasDBoxRep`, `UnlabeledGraph`, `cardGtd`, `cardGt`, `cardGd` | `Defs.lean` |
| Section 4 Normalization (`main.tex:335`) | `IntTDRep`, `IntTDRep.IsAxis1Separated`, `exists_intTDRep_of_hasTDRep`, `exists_intTDRep_not_axis1Separated` | `Defs.lean` |
| Theorem 1 (`thm:succreplbkinterval`, `main.tex:128-131, 287-294`) | `thm_succreplbkinterval_explicit`, `thm_succreplbkinterval` | `LowerBound.lean` |
| Corollary 2 (`cor:lbtintdbox`, `main.tex:136-144, 300-303`) | `cor_lbtintdbox_interval`, `cor_lbtintdbox_boxicity` | `LowerBound.lean` |
| Observation 7 (`obs:range`, `main.tex:307-310`) | `obs_range_counterexample_one_one`, `obs_range_of_two_le_mul`, `obs_range_half`, `logb_cardGt_le` | `UpperBoundObs.lean` |
| Lemma 8 (`lem:rankselect`, `main.tex:343-345`, Golynski–Munro–Rao 2006) | `RankSelectAt`, `packRankSelectMem_spec`, `rsSelectCode_exec`, `rsAccessCode_exec`, `rsRankCode_exec`, `lem_rankselect_space_isLittleO` | `RankSelectDS.lean`, `RankSelectSpace.lean` |
| Lemma 9 (`lem:perm`, `main.tex:348-355`, Munro–Raman–Raman–Rao 2012) | `PermAt`, `permAt_packPermMem`, `permFwdCode_exec`, `permInvCode_exec`, `lem_perm_space_isLittleO` | `PermOrbits.lean`, `PermDS.lean` |
| Lemma 10 (`lem:neighbor`, `main.tex:395-401`, Acan–Chakraborty–Jo–Satti 2021) | `lem_neighbor_standalone_lower_bound`, `RMQData`, `rmqCandidates_spec`, `RMQAt`, `packRMQMem_spec`, `lem_rmq_extra_isLittleO`, `intervalReport_spec` | `IntervalRMQ.lean`, `IntervalRMQCode.lean` |
| Theorem 3 (`thm:tdintervalub`, `main.tex:150-153, 357-420`) | `SuccinctGraphAt`, `packSuccinctGraphMem_spec`, `thm_tdintervalub_space_isLittleO`, `decodeIntervalCode_exec`, `checkBoxCode_exec`, `adjSweepCode_exec`, `adjGeneralCode_exec`, `neighborScanCode_exec`, `neighborScanGeneralCode_exec`, `neighbor1D_exec_bounds`, `adj_step3_left_advance_counterexample` | `SuccinctData.lean`, `SuccinctSpace.lean`, `SuccinctAdj.lean`, `SuccinctQueries.lean` |
| Theorem 4 (`thm:dssucc`, `main.tex:166-169, 422-447`) | `thm_dssucc`, `thm_dssucc_const`, `thm_dssucc_counterexample_poly_t` | `SuccinctSpace.lean` |
| Remark 11 (`main.tex:449-451`) | `remark_lee_wong_not_littleO` | `SuccinctSpace.lean` |
| Esperet (2016) & Griggs–West (1980) (`main.tex:453`) | `boxicityBound`, `exists_hasDBoxRep_sqrt_m_log_m`, `exists_closed_eulerian_of_connected_even`, `exists_hasTIntervalRep_maxDegree` | `BoxicityBound.lean` |
| Corollary 12 Part 1 (`main.tex:458`) | `cor_bounded_edges_intRep`, `cor_bounded_edges_space`, `cor_bounded_edges_adj` | `Corollaries.lean` |
| Corollary 12 Part 2 (`main.tex:459`) | `cor_bounded_degree_intRep`, `cor_bounded_degree_odd_space`, `cor_bounded_degree_even_delta_gap`, `AdjListAt`, `adjListAdjCode_exec`, `adjListNeighborCode_exec`, `cor_bounded_degree_all_delta_space` | `Corollaries.lean` |
| Theorem 5 (`thm:hardness`, `main.tex:177-180, 463-495`) | `hardnessRep`, `hardnessRep_toGraph_adj`, `hardnessRep_stackBC_adj_iff`, `thm_hardness_diagonal_counterexample`, `TIntervalNeighborDS`, `thm_hardness`, `thm_hardness_half`, `CombinatorialBMMConjecture`, `thm_hardness_bmm_conditional` | `Hardness.lean` |
| Non-Vacuity Witnesses | `witnessRep422_nondegenerate`, `witnessRep421_nondegenerate`, `exists_succinctGraphFits_of_regime2`, `witness_headline_wordRAM_queries`, `witness_headline_asymptotics`, `witness_bmm_conjecture_nonvacuous` | `Hardness.lean` |

## Module Architecture

- **Graph Definitions & Counting Bounds**: `Defs.lean`, `LowerBound.lean`, `UpperBoundObs.lean`.
- **Word-RAM Primitives & Auxiliary Succinct Structures** (built on `Cslib.WordRAM`): `WordRAMBits.lean`, `BinaryRank.lean`, `BinarySelectData.lean`, `BinarySelect.lean`, `PermOrbits.lean`, `PermDS.lean`, `FKSHash.lean`, `XFastTrie.lean`, `IntervalRMQ.lean`, `IntervalRMQCode.lean`.
- **Multi-Regime Rank/Select/Access (Lemma 8)**: `SmallRankSelectData.lean`, `SmallRankSelectBounds.lean`, `SmallRankSelect.lean`, `SmallRankSelectSel.lean`, `WaveletTreeData.lean`, `WaveletTree.lean`, `RankSelectData.lean`, `RankSelectR3.lean`, `RankSelectR3Rank.lean`, `RankSelectDS.lean`, `RankSelectSpaceR12.lean`, `RankSelectSpace.lean`.
- **Main Succinct Graph Data Structure, Corollaries & Hardness**: `SuccinctData.lean`, `SuccinctSpace.lean`, `SuccinctAdj.lean`, `SuccinctQueries.lean`, `BoxicityBound.lean`, `Corollaries.lean`, `Hardness.lean`, exported via `Papers/arxiv_2311_02427.lean`.

## Formalization Conventions

- **Lemma 8 (`lem:rankselect`, `main.tex:343-345`)**: Formalized in terms of the alphabet size $A = \sigma + 1 \ge 2$ (`lem_rankselect_space_isLittleO`), giving the uniform $n \log_2 A + o(n \log_2 A)$ bound and handling the trivial unary alphabet $A = 1$ in Regime 0 (`RankSelectDS.lean`).
- **Lemma 9 (`lem:perm`, `main.tex:348-355`)**: The `o(n log n)` overhead of the Munro–Raman–Raman–Rao shortcut table uses `Tendsto f atTop atTop` (`f(n) → ∞`) in `lem_perm_space_isLittleO` and `thm_tdintervalub_space_isLittleO`.

## Formalization Notes

During formalization of the compiled preprint (`main.tex`, `arXiv:2311.02427`), several subtle edge cases and side conditions required explicit refinement. Each case is documented with a compiling Lean witness under standard Lean axioms and a corresponding repaired theorem:

1. **Observation 7 (`obs:range`, `main.tex:307-310`) at `t = d = 1`**: The stated bound $\log_2 |\mathcal{G}_{t,d}| \ge d t n \log_2 n$ does not hold for interval graphs ($t = d = 1$) at any $n \ge 2$, since $|\mathcal{G}_{1,1}(n)| \le (2n-1)!! < n^n$ (`Papers.arxiv_2311_02427.obs_range_counterexample_one_one`). We prove both the exact statement whenever $d t \ge 2$ and $\log_2(t d) = o(\log_2 n)$ (`obs_range_of_two_le_mul`), and the sharp $\frac{1}{2} d t n \log_2 n$ lower bound valid for all $t, d \ge 1$ including $t = d = 1$ (`obs_range_half`), which suffices for the succinctness proof in Theorem 4.
2. **Section 4 WLOG Assumption (ii) (`main.tex:335`)**: For $d \ge 2$ and $t \ge 2$, pairwise disjoint $d$-dimensional boxes assigned to the same vertex need not have pairwise disjoint projections onto axis $1$; hence condition (ii) ($r^u_{p,1} < l^u_{q,1}$ for $p < q$) is not without loss of generality on arbitrary input representations (`Papers.arxiv_2311_02427.exists_intTDRep_not_axis1Separated`), though it holds automatically whenever $d = 1$ or $t = 1$ (`exists_intTDRep_of_hasTDRep`). Accordingly, Theorem 3 provides both the $O(t d)$ axis-1 sweep (`adjSweepCode_exec`) under `IntTDRep.IsAxis1Separated` and an unconditional $O(t^2 d)$ general adjacency algorithm (`adjGeneralCode_exec`) for all `IntTDRep`.
3. **Adjacency Sweep Step 3 Advance Rule (`main.tex:384`)**: Advancing $p$ when $l^u_{p,1} < l^v_{q,1}$ can miss valid box intersections even on axis-1-separated representations when $I^u_{p,1}$ contains $I^v_{q,1}$ (`Papers.arxiv_2311_02427.adj_step3_left_advance_counterexample`). Advancing the interval with the smaller **right** endpoint ($r^u_{p,1} < r^v_{q,1}$) repairs the 2-pointer sweep in $O(t d)$ Word-RAM instructions (`adjSweepCode_exec`).
4. **Lemma 10 (`lem:neighbor`, `main.tex:395-401`) Base Endpoint Access & Degree-0 Reporting**: A standalone $O(n)$-bit encoding supporting intersection reporting on $n$ intervals without oracle access to endpoint decoding is information-theoretically impossible, since any such structure requires at least $\lfloor \log_2 n! \rfloor = \Omega(n \log n)$ bits (`Papers.arxiv_2311_02427.lem_neighbor_standalone_lower_bound`). Paired with the Theorem 3 endpoint decoder, the Fischer–Heun RMQ structure uses $2n + o(n)$ additional bits (`lem_rmq_extra_isLittleO`) and performs at most $2 \cdot \mathrm{deg}(u) + 3$ RMQ queries per pair $(p, q)$ (`neighbor1D_exec_bounds`, accounting for isolated vertices $\mathrm{deg}(u) = 0$ via $\mathrm{deg}(u) + 1$).
5. **Theorem 4 (`thm:dssucc`, `main.tex:166-169, 422-447`) Growth Regime for `t, d`**: The condition $t d^2 = o(n / \log n)$ alone permits $t(n) = \lfloor \sqrt{n} \rfloor, d(n) = 1$, for which the $2 d t n \log_2 t$ term in Theorem 3 is $\Theta(\log_2 |\mathcal{G}_{t,1}|)$ rather than $o(\log_2 |\mathcal{G}_{t,1}|)$ (`Papers.arxiv_2311_02427.thm_dssucc_counterexample_poly_t`). Adding the natural sub-polynomial condition $\log_2(t d) = o(\log_2 n)$ (which implies $t d^2 = o(n / \log n)$ and holds for all fixed $t, d \ge 1$) yields the exact succinctness theorem (`thm_dssucc`, `thm_dssucc_const`).
6. **Remark 11 (`main.tex:449-451`) Lee–Wong Extra Space**: For every fixed $d \ge 1$, $(\log_2 n)^{2d} / (d \log_2 n) \to \infty$ as $n \to \infty$ (`Papers.arxiv_2311_02427.remark_lee_wong_not_littleO`), so an additive $O(t n (\log_2 n)^{2d})$-bit auxiliary structure is never $o(d t n \log_2 n)$.
7. **Corollary 12 Part 2 (`main.tex:459`) Even Maximum Degree $\Delta$**: Griggs–West yields $t = \lceil (\Delta + 1)/2 \rceil$; for odd $\Delta$ with $\log_2 \Delta = o(\log_2 n)$, $2t - 1 = \Delta$ and Theorem 3 achieves $n \Delta \log_2 n + o(n \Delta \log_2 n)$ bits (`cor_bounded_degree_odd_space`). For even $\Delta \ge 2$, however, $2t - 1 = \Delta + 1$, adding an extra $n \log_2 n$ leading term (`Papers.arxiv_2311_02427.cor_bounded_degree_even_delta_gap`). To establish Corollary 12 Part 2 for **all** $\Delta \ge 1$ (both even and odd, with no growth restriction on $\Delta$), we additionally formalize a direct fixed-stride bit-packed Word-RAM adjacency-list structure (`AdjListAt`) achieving $n \Delta \log_2 n + o(n \Delta \log_2 n)$ bits (`cor_bounded_degree_all_delta_space`), $O(\Delta)$ `adj` (`adjListAdjCode_exec`), and $O(\mathrm{deg}(u) + 1)$ `neighbor` (`adjListNeighborCode_exec`).
8. **Theorem 5 (`thm:hardness`, `main.tex:478-490`) Diagonal Rule for $A A^\top$**: The literal diagonal rule in `main.tex:489` ("set $(A A^\top)_{u,v} = 1$ iff $u = v$ or $v$ is a neighbor of $u$") assigns $1$ to $(A A^\top)_{u,u}$ even when row $u$ of $A$ is identically zero (`Papers.arxiv_2311_02427.thm_hardness_diagonal_counterexample`). For $B \cdot C$ via the stacked block matrix $A = \binom{B}{C^\top}$ (`stackBC`, `stackBCHalf`), queried pairs $(u, n + v)$ are strictly off-diagonal (`hardnessRep_stackBC_adj_iff`), avoiding the diagonal completely; for $A A^\top$ itself, checking row non-emptiness takes $O(n t)$ time (`hardnessRep_aat_diag`). Furthermore, because $K_m$ is a $1$-interval graph (`completeGraph_hasTIntervalRep`), any `neighbor` data structure satisfies $m - 1 \le \alpha(t, m)$ (`TIntervalNeighborDS.pred_le_alpha`), absorbing the $n^2$ matrix-initialization cost into $O(n \alpha(t, 2n))$ (`thm_hardness`, `thm_hardness_half`).
