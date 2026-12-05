# An Approximation Algorithm for Covering Vertices by $4^+$-Paths

Lean 4 (`v4.36.0`) formalization of Mingyang Gong, Zhi-Zhong Chen, Guohui Lin, and Zhaohui Zhan,
*"An Approximation Algorithm for Covering Vertices by $4^+$-Paths"* (`arXiv:2304.12779v1`).

Every compiled definition, notation, invariant, fact, operation, lemma, and theorem of
`arXiv:2304.12779v1` (`main.tex`) is formalized under `namespace Papers.arxiv_2304_12779`
and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with three minor edge-case repairs and an explicit disclosure of the noncomputable
complexity-modeling approach documented in `## Formalization Notes` below (each repair paired with
a compiling counterexample and repaired theorem).

## Source & Attribution

- **Title**: *An Approximation Algorithm for Covering Vertices by 4^+-Paths*
- **Author(s)**: Mingyang Gong, Zhi-Zhong Chen, Guohui Lin, Zhaohui Zhan
- **Copyright**: Copyright © 2023 Mingyang Gong, Zhi-Zhong Chen, Guohui Lin, Zhaohui Zhan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.12779 (`arXiv:2304.12779v1`, submitted 25 April 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Used

- **Mathlib**: `SimpleGraph`, `SimpleGraph.Subgraph`, `SimpleGraph.Subgraph.IsMatching`,
  `SimpleGraph.Walk.IsPath`, `SimpleGraph.ConnectedComponent`, `Set.ncard`, `Finset`, and real
  arithmetic (`Real.sqrt`).
- **CSLib Frontier**: `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Berge`
  (`SimpleGraph.Subgraph.IsMaximumMatching`) for the maximum-matching characterization in Lemma 1.

## Module Organization

Root re-export: `Papers/arxiv_2304_12779.lean` (`Papers.arxiv_2304_12779`).

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2304_12779.Defs` | Core path-packing definitions, `opt`, `approxRatio`, Fact 1, Lemma 1 |
| `Papers.arxiv_2304_12779.Phase1Step1` | Step 1.1, `Phase11State` (Invariant 1), `AugmentingTriple` (Defs 1–2), Lemma 2 |
| `Papers.arxiv_2304_12779.Phase1` | Step 1.2, `HComp` (Defs 3 & 7), `Phase1Result`, Lemma 3 |
| `Papers.arxiv_2304_12779.Phase2Factor` | Step 2.1, Def 4, Lemma 4, Gabow dense-graph counterexample & repaired bound |
| `Papers.arxiv_2304_12779.Phase2` | Notations 3–4, Lemma 5, Defs 5–7, Lemmas 6–7, `RescueState` |
| `Papers.arxiv_2304_12779.CompOpt` | Notation 5 (`compVerts`, `compGraph`, `compS`, `compOpt`) and Lemma 8 |
| `Papers.arxiv_2304_12779.AnchorPaths` | Notation 6, anchor regions, `exists_anchorQ`/`P`, and Lemma 9 |
| `Papers.arxiv_2304_12779.CriticalClass` | Def 8 (`IsRawCritical`), `IsFig1FourteenTuple`, Lemmas 10–12 |
| `Papers.arxiv_2304_12779.CriticalClass13` | Lemma 13 (complete classification of one-`2`-anchor components) |
| `Papers.arxiv_2304_12779.Criticality` | Defs 9–10, `HasLemma14Shortcut`, Lemma 14, effective `IsCritical` |
| `Papers.arxiv_2304_12779.Responsibility` | Fact 2, Def 11 (`IsResponsible`), Figure-2 structural classification |
| `Papers.arxiv_2304_12779.Operations` | Operations 1–3, potential function, Lemmas 15–16 |
| `Papers.arxiv_2304_12779.BoundingOpt` | Notations 7–8 (`setR`, `setK`, `setKi`, `setKic`, `setRc`, `setUc`, `graphGc`), Lemma 17 |
| `Papers.arxiv_2304_12779.Performance` | Notation 9, Fact 3, Lemmas 18–19, `mpc4Approx`, Theorem 1, non-vacuity witness |

## Source-to-Lean Result Map

All Lean identifiers below live in `namespace Papers.arxiv_2304_12779`.

| Source item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Notation 1 (`main.tex:195`) | `IsPathSubgraph`, `IsKPathSubgraph`, `IsGeKPath`, `IsVertexPath` | Faithful |
| Notation 2 (`main.tex:231`) | `IsFeasiblePacking`, `IsBoundedFeasiblePacking`, `packingOrder`, `opt` | Faithful |
| Fact 1 (`main.tex:248`) | `fact01_bounded_refinement`, `fact01_exists_opt_bounded` | Faithful |
| Lemma 1 (`main.tex:267`) | `lemma01_nat`, `lemma01` | Faithful |
| Invariant 1 (`main.tex:291`) | `Phase11State` | Faithful |
| Definition 1 (`main.tex:301`) | `Phase11State.IsInternalNonMiddle`, `HComp.IsInternalNonMiddle` | Faithful |
| Definition 2 (`main.tex:315`) | `AugmentingTriple` | Faithful |
| Lemma 2 (`main.tex:349`) | `Phase11State.exists_terminal`, `lemma02` | Faithful |
| Lemma 3 (`main.tex:400`) | `Phase1Result`, `step12`, `exists_phase1Result` | Faithful |
| Definition 3 (`main.tex:443`) | `HComp.isBad` | Faithful |
| Definition 4 (`main.tex:461`) | `Saturates`, `pccWeight`, `maxPCCWeight`, `IsMaxWeightPCC` | Faithful |
| Lemma 4 (`main.tex:468`) | `lemma04_forward`, `lemma04_backward`, `lemma04_max_eq`, `lemma04_gabow_counterexample_dense`, `lemma04_gabow_repaired_bound` | Repaired (see Formalization Notes) |
| Notation 3 (`main.tex:555`) | `matchedVertsMC`, `ncard_matching_eq_matchedVertsMC_add` | Faithful |
| Lemma 5 (`main.tex:574`) | `lemma05_nat`, `lemma05`, `RescueState.four_mul_opt_le` | Faithful |
| Notation 4 (`main.tex:611`) | `HCompIdx`, `contractedGraph` | Faithful |
| Definition 5 (`main.tex:630`) | `IsCompositeComp`, `IsIsolatedComp` | Faithful |
| Lemma 6 (`main.tex:638`) | `lemma06_edge_has_bad_leaf`, `lemma06_comp_structure` | Faithful |
| Definition 6 (`main.tex:669`) | `RescueState.IsSatellite`, `RescueState.IsCenter`, `RescueState.IsIsolatedBad` | Faithful |
| Lemma 7 (`main.tex:682`) | `RescueState.lemma07`, `RescueState.exists` | Faithful |
| Definition 7 (`main.tex:745`) | `HComp.IsAnchor`, `RescueState.anchorDeg` | Faithful |
| Notation 5 (`main.tex:759`) | `RescueState.compVerts`, `RescueState.compGraph`, `RescueState.compS`, `RescueState.compOpt` | Faithful |
| Lemma 8 (`main.tex:771`) | `lemma08_card_le_10_of_edge`, `lemma08_card_le_6_of_star`, `lemma08_card_le_35`, `lemma08_opt_eq` | Faithful |
| Definition 8 (`main.tex:815`) | `RescueState.IsRawCritical` | Faithful |
| Notation 6 & Remark 1 (`main.tex:822`) | `RescueState.anchorRegion`, `RescueState.exists_anchorQ`, `RescueState.exists_anchorP` | Faithful |
| Lemma 9 (`main.tex:847`) | `lemma09_five_nonzeros`, `lemma09_four_nonzeros` | Faithful |
| Lemma 10 (`main.tex:893`) | `lemma10` | Faithful |
| Lemma 11 (`main.tex:941`) | `lemma11` | Faithful |
| Lemma 12 (`main.tex:969`) | `IsFig1FourteenTuple`, `lemma12_edge`, `lemma12_fivePath` | Faithful |
| Lemma 13 (`main.tex:1076`) | `lemma13_middle_opt_eq_five`, `lemma13_edge_star`, `lemma13_fivePath` | Faithful |
| Definition 9 (`main.tex:1227`) | `RescueState.IsRawCriticalAnchor`, `RescueState.IsRawCriticalSat`, `RescueState.IsCritical`, `RescueState.IsCriticalAnchor`, `RescueState.IsCriticalSat` | Faithful |
| Definition 10 (`main.tex:1233`) | `RescueState.moveSatMap`, `RescueState.moveSat` | Faithful |
| Fact 2 (`main.tex:1242`) | `fact02_delete`, `fact02_move_zero`, `fact02_move_one` | Faithful |
| Definition 11 (`main.tex:1300`) | `RescueState.IsResponsibleAnchor`, `RescueState.IsResponsible`, `RescueState.responsible_structure` | Faithful |
| Lemma 14 (`main.tex:1312`) | `RescueState.HasLemma14Shortcut`, `lemma14`, `RescueState.effCompOpt`, `RescueState.non_critical_ratio_lt` | Faithful |
| Operations 1–3 (`main.tex:1363–1646`) | `CanApplyOp1`, `CanApplyOp2`, `CanApplyOp3`, `op1_step`, `op2_step`, `op3_step` | Faithful |
| Lemma 15 (`main.tex:1778`) | `lemma15` | Faithful |
| Lemma 16 (`main.tex:1799`) | `RescueState.potential`, `RescueState.potential_bounds`, `lemma16_exists_terminal` | Faithful |
| Notations 7–8 (`main.tex:1822–1835`) | `RescueState.setR`, `RescueState.setK`, `RescueState.setKi`, `RescueState.setKic`, `RescueState.setRc`, `RescueState.setUc`, `RescueState.graphGc` | Faithful |
| Lemma 17 (`main.tex:1863`) | `lemma17` | Faithful |
| Notation 9 (`main.tex:1946`) | `fracPreceq`, `fracPreceqSet`, `setPreceqFrac`, `nota10_universal_counterexample` | Repaired (see Formalization Notes) |
| Fact 3 (`main.tex:1970`) | `fact03` | Faithful |
| Lemma 18 (`main.tex:2027`) | `lemma18_le`, `lemma18_strict_of_opt_pos`, `lemma18_zero_counterexample` | Repaired (see Formalization Notes) |
| Lemma 19 (`main.tex:2040`) | `lemma19` | Faithful |
| Theorem 1 (`main.tex:2115`) | `mpc4Approx`, `mpc4ApproxDepth`, `alg`, `approxRatio`, `thm01_approx`, `thm01_time_bound` | Faithful (see Formalization Notes) |
| Concrete non-vacuity witness | `witness_path6_nonvacuous` (6-vertex path $P_6$ with terminal `RescueState`, `opt = 6`, `4 ≤ alg`) | Verified |

## Formalization Notes

During formalization of `arXiv:2304.12779v1` (`main.tex`), three minor edge-case inaccuracies in
the preprint statements were identified and repaired while preserving all downstream results and
Theorem 1 in full:

1. **Lemma 4 dense-graph running-time bound (`main.tex:470, 480, 538`, `arXiv:2304.12779v1`)**:
   The text of Lemma 4 states that a maximum-weight path-cycle cover of $G_1$ can be computed in
   $O(\min\{nm, n^2\}\log n)$ time via Gabow's general-graph maximum-weight $[f, g]$-factor
   algorithm on $G'$, citing Gabow's $O(m' n' \log n')$ bound (`main.tex:480`). While the reduction
   to an $[f, g]$-factor problem (`lemma04_forward`, `lemma04_backward`, `lemma04_max_eq`) is
   completely sound and $|V(G')| \le 4n$ and $|E(G')| \le m + 4n$ hold unconditionally
   (`lemma04_card_verts_le`, `lemma04_ncard_edges_le`), substituting $n' = 4n$ and $m' = m + 4n$
   into $m' n' \log n'$ gives $(m + 4n)(4n) \log(4n)$, which grows as $\Theta(n^3 \log n)$ on dense
   graphs (such as $K_n$), so no constant $C$ satisfies
   $(m + 4n)(4n) \log(4n) \le C \cdot \min(nm, n^2) \log n$ across all graphs. We record this
   counterexample in `Papers.arxiv_2304_12779.lemma04_gabow_counterexample_dense` and prove the
   repaired polynomial bound $(m + 4n)(4n) \log(4n) \le 288 \cdot \min(m^2 n, n^4)$ under the
   connectedness and size hypotheses $2 \le n$ and $n - 1 \le m \le n^2$ in
   `Papers.arxiv_2304_12779.lemma04_gabow_repaired_bound` (preserving the overall
   $O(\min\{m^2 n^2, n^5\})$ running-time bound of Theorem 1 via
   `Papers.arxiv_2304_12779.thm01_time_bound`).

2. **Notation 9 quantifier in $\frac{s(K)}{\mathrm{opt}(K)} \preceq \mathcal{F}$ (`main.tex:1959–1960`, `arXiv:2304.12779v1`)**:
   Item 2 of Notation 9 writes that $\frac{s(K)}{\mathrm{opt}(K)} \preceq \mathcal{F}$ means
   $\frac{s(K)}{\mathrm{opt}(K)} \preceq \frac{a}{b}$ *"for all $\frac{a}{b} \in \mathcal{F}$"*.
   With a universal quantifier, even the pair $(10, 7)$ fails to satisfy
   $(10, 7) \preceq \{(8, 5), (10, 7)\}$ (as proved in
   `Papers.arxiv_2304_12779.nota10_universal_counterexample`), and in particular Fact 3(2)
   ($\mathcal{K}_1 \setminus \mathcal{K}_{1,c} \preceq \{6/5, 8/7, 10/8, 12/10, 14/12, 16/13\}$)
   cannot hold universally, whereas the proof of Lemma 19 uses the existential meaning
   *"for some $\frac{a}{b} \in \mathcal{F}$"*. We use the existential definition
   `Papers.arxiv_2304_12779.fracPreceqSet` throughout `fact03`, `lemma19`, and `thm01_approx`.

3. **Lemma 18 strict inequality at $\mathrm{opt}(G) = 0$ (`main.tex:2027–2031`, `arXiv:2304.12779v1`)**:
   Lemma 18 states the strict inequality $\mathrm{opt}(G) < \frac{35}{22}\mathrm{alg}(G)$ whenever
   no component of $H + C$ is critical. When $G$ has no $4^+$-path (for example, $K_3 \sqcup K_2$
   on $5$ vertices, which passes Step 0 since $|V(G)| > 4$), both $\mathrm{opt}(G) = 0$ and
   $\mathrm{alg}(G) = 0$, so $0 < \frac{35}{22} \cdot 0$ fails. We prove this counterexample in
   `Papers.arxiv_2304_12779.lemma18_zero_counterexample`, prove the unconditional non-strict
   inequality `Papers.arxiv_2304_12779.lemma18_le` (which suffices for Theorem 1), and prove the
   strict inequality under `0 < opt G` in `Papers.arxiv_2304_12779.lemma18_strict_of_opt_pos`.

*Implementation note (Lemma 16 potential)*: In the proof of Lemma 16 (`main.tex:1808`), the
potential function is written as $n_0 + n_{cc} - 3 n_c$; in the edge case where Operation 2 promotes
an edge satellite attached to both a star center $K'_c$ and $S$ at the *same* endpoint, $n_0$ can
increase by $1$ while $n_{cc}$ decreases by $1$ and $n_c$ stays constant. Weighting critical
components by $2$ via $\Phi = n_0 + 2 n_{cc} - 3 n_c$
(`Papers.arxiv_2304_12779.RescueState.potential`) preserves the $O(n)$ bound
(`RescueState.potential_bounds`, $\Phi \in [-3n, n]$ since $n_{cc} \le n_c$, giving at most $4n$
iterations) while ensuring strict decrease $\Phi' \le \Phi - 1$ on every application of Operations
1–3 (`op1_step`, `op2_step`, `op3_step`, `lemma16_exists_terminal`).

*Computability and complexity-model note*: The recursive algorithm
`Papers.arxiv_2304_12779.mpc4Approx` is defined as `noncomputable` (invoking classical choice for
maximum matchings, maximum-weight path-cycle covers, and Step 0 base-case optimal packings on
$|V(G)| \le 4$). Accordingly, the running-time claims in Lemmas 3, 4, 8, 14, 16, and Theorem 1 are
formalized via structural round/iteration bounds, constant-size kernelization bounds, and
recursion-depth bounds (`mpc4ApproxDepth`, `thm01_time_bound`) combined with symbolic asymptotic
arithmetic rather than an executable RAM or Turing-machine cost model.
