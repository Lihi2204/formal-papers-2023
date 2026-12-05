# Multipartite Entanglement Distribution in Quantum Networks using Subgraph Complementations

Lean 4 (`v4.36.0`) formalization of Aniruddha Sen, Kenneth Goodenough, and Don Towsley,
*Multipartite Entanglement Distribution in Quantum Networks using Subgraph Complementations*
(`arXiv:2308.13700`).

## Source & Attribution

- **Title**: *Multipartite Entanglement Distribution in Quantum Networks using Subgraph Complementations*
- **Author(s)**: Aniruddha Sen, Kenneth Goodenough, Don Towsley
- **Copyright**: Copyright © 2023 Aniruddha Sen, Kenneth Goodenough, Don Towsley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.13700 (`arXiv:2308.13700`); DOI: https://doi.org/10.22331/q-2025-11-17-1911
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This package formalizes the mathematical definitions, protocols, algebraic graph-state identities,
entanglement bounds, noise-model reductions, and graph-class classifications of `arXiv:2308.13700`
in `namespace Papers.arxiv_2308_13700`, proved unconditionally under standard Lean axioms with
zero `sorry`s.

- **Refuted key theorem and omitted dependent**: Theorem VI.1 (`main.tex:281-284`, claiming
  $\mathbb{c}_2(\mathcal{G}_{n,p}) = \Theta(n / \log n)$ with high probability for constant
  $0 < p < 1$) is refuted under standard Lean axioms (the true scaling is $\Theta(n)$). Its
  strictly dependent consequence Eq. (4) (`main.tex:286-288`, $T(\mathcal{G}_{n,p}) = O(n)$ w.h.p.;
  also listed in Section I.C, `main.tex:80`) is omitted. See [Refuted Key Results](#refuted-key-results)
  and [Formalization Notes](#formalization-notes).
- **Empirical simulations**: Sections VII.A–VII.C (`main.tex:309-394`) and Appendix A
  (`main.tex:404-430`) present Monte-Carlo simulation plots rather than theorem statements; the
  underlying analytical noise model (`main.tex:294-306`) is formalized in `Noise.lean`.

## Refuted Key Results

- **Theorem VI.1 (`main.tex:281-284`, `arXiv:2308.13700`)**: The paper states that for an
  Erdős–Rényi random graph $\mathcal{G}_{n,p}$ with constant edge probability $0 < p < 1$,
  $\mathbb{c}_2(\mathcal{G}_{n,p}) = \Theta(n / \log n)$ holds with high probability. Under all
  standing hypotheses ($0 < p < 1$, witnessed non-vacuously by
  `Papers.arxiv_2308_13700.random_graph_standing_hypotheses_nonvacuous`), this claim is refuted
  under standard Lean axioms by
  `Papers.arxiv_2308_13700.refute_random_graph_scNumber_theta_n_div_log_n` (and for
  $mr(\mathcal{G}_{n,p}, \mathbb{F}_2)$ by
  `Papers.arxiv_2308_13700.refute_random_graph_minRank_theta_n_div_log_n`), via
  `Papers.arxiv_2308_13700.tendsto_binomialRandom_scNumber_le_div_log_zero`, while the true
  linear scaling $\Omega(n) \le \mathbb{c}_2(\mathcal{G}_{n,p}) \le n - 1$ w.h.p. is proved in
  `Papers.arxiv_2308_13700.tendsto_binomialRandom_scNumber_linear`. Downstream results not
  formalized (depend on refuted Theorem VI.1): Eq. (4) (`main.tex:286-288`) and the corresponding
  Introduction bullet (`main.tex:80`) claiming $T(\mathcal{G}_{n,p}) = O(n)$ with high probability.

## Formalization Notes

1. **Random graph scaling (Theorem VI.1, `main.tex:281-284`, `arXiv:2308.13700`)**:
   At most $2^{nr}$ labeled graphs on $n$ vertices admit a subgraph complementation system of size
   $\le r$ (`Papers.arxiv_2308_13700.card_graphs_scNumber_le`), whereas each individual graph has
   probability at most $q^{\binom{n}{2}}$ under $\mathcal{G}_{n,p}$ with $q = \max(p, 1 - p) < 1$
   (`Papers.arxiv_2308_13700.binomialRandom_real_singleton_le`). By a union bound,
   $\mathbb{P}[\mathbb{c}_2(\mathcal{G}_{n,p}) \le C \cdot n / \log n] \to 0$ for every
   $C \in \mathbb{R}$ (`Papers.arxiv_2308_13700.tendsto_binomialRandom_scNumber_le_div_log_zero`),
   refuting the $\Theta(n / \log n)$ claim for both $\mathbb{c}_2$ and the symmetric $\mathbb{F}_2$
   minimum rank $mr(G, \mathbb{F}_2)$ (`Papers.arxiv_2308_13700.refute_random_graph_scNumber_theta_n_div_log_n`,
   `Papers.arxiv_2308_13700.refute_random_graph_minRank_theta_n_div_log_n`, with standing-hypothesis
   witness `Papers.arxiv_2308_13700.random_graph_standing_hypotheses_nonvacuous`), whereas the
   true scaling is linear $\Omega(n) \le \mathbb{c}_2(\mathcal{G}_{n,p}) \le n - 1$ w.h.p.
   (`Papers.arxiv_2308_13700.tendsto_binomialRandom_scNumber_linear`). The cited
   Golovnev–Regev–Weinstein $\Theta(n / \log n)$ bound concerns the non-symmetric index-coding
   minrank (where non-edges are free) rather than the symmetric $\mathbb{F}_2$ adjacency-pattern
   minimum rank $mr(G, \mathbb{F}_2)$ used in Section IV.B.

2. **Empty-graph edge case and $\log_2$ Schmidt-rank convention (Theorem IV.3, `main.tex:216-228`, `arXiv:2308.13700`)**:
   For the edgeless graph $G = \perp$, $\mathbb{c}_2(\perp) = 0 = \mathbb{E}_r(\perp)$, so the
   strict inequality $\mathbb{c}_2(G) > \mathbb{E}_r(G)$ requires $G \neq \perp$. The edgeless
   counterexample is proved in `Papers.arxiv_2308_13700.not_avgSchmidtRank_lt_scNumber_bot`, and
   the sharp bound for all non-empty graphs $G \neq \perp$ is proved in
   `Papers.arxiv_2308_13700.avgSchmidtRank_lt_scNumber` (alongside the non-strict bound
   `Papers.arxiv_2308_13700.avgCutRank_le_scNumber` valid for all $G$). In accordance with
   Eq. (2) (`main.tex:225`) and Dahlberg–Helsen–Wehner, the Schmidt-rank $r_G(X)$ is the base-2
   logarithm of the Schmidt number $\mathrm{rank}(\rho_X) = 2^{\rho_G(X)}$
   (`Papers.arxiv_2308_13700.schmidtNumber_graphState_eq_two_pow_cutRank`,
   `Papers.arxiv_2308_13700.schmidtRank_graphState_eq_cutRank`).

3. **Tree graph bound (Table I, `main.tex:199`, `arXiv:2308.13700`)**:
   Every path graph $P_n$ is a tree with $\mathbb{c}_2(P_n) = n - 1$
   (`Papers.arxiv_2308_13700.scNumber_pathGraph`), so $\mathbb{c}_2(T) \le n - 2$ does not hold
   for path trees (witnessed on $P_3$ by `Papers.arxiv_2308_13700.exists_isTree_scNumber_gt_card_sub_two`).
   For every non-path tree — equivalently, every tree containing a vertex of degree at least $3$ —
   the bound $\mathbb{c}_2(T) \le n - 2$ holds sharply
   (`Papers.arxiv_2308_13700.scNumber_le_card_sub_two_of_isTree_of_exists_degree_ge_three`).

4. **Complete $m$-partite and repeater graphs (Table I, `main.tex:179, 206, 208, 329`, `arXiv:2308.13700`)**:
   - Table I lists $\mathbb{c}_2 = m + 1$ for complete $m$-partite graphs. For small parts or odd
     $m \ge 3$, smaller values occur: $\mathbb{c}_2(K_{2,2}) = 2$
     (`Papers.arxiv_2308_13700.scNumber_completeBipartiteGraph_fin2`) and
     $\mathbb{c}_2(K_{3,3,3}) \le 3$
     (`Papers.arxiv_2308_13700.scNumber_completeMultipartiteGraph_fin3_le_three`). When every
     part has size at least $3$, the exact value is $m + 1$ for even $m \ge 2$ and $m$ for odd
     $m \ge 3$ (`Papers.arxiv_2308_13700.scNumber_completeMultipartiteGraph_of_card_ge_three`,
     specializing to $\mathbb{c}_2(K_{a,b}) = 3$ for $a, b \ge 3$ in
     `Papers.arxiv_2308_13700.scNumber_completeBipartiteGraph_eq_three`).
   - As noted in Section VII.B (`main.tex:329`), the `Repeater Graph` row (`main.tex:206`,
     $\mathbb{c}_2 \le 3$) refers to the core complete bipartite graph $K_{m,m}$
     (`Papers.arxiv_2308_13700.scNumber_completeBipartiteGraph_le_three`). By contrast, the
     full Azuma–Tamaki–Lo all-photonic repeater graph with leaf qubits (the corona $K_m \circ K_1$,
     `Papers.arxiv_2308_13700.coronaRepeaterGraph`) satisfies $\mathbb{c}_2(K_m \circ K_1) \ge m$
     (`Papers.arxiv_2308_13700.le_scNumber_coronaRepeaterGraph`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2308_13700.lean` | Umbrella re-exporting all submodules |
| `Papers/arxiv_2308_13700/Defs.lean` | Core graph, SC-system, cost, graph-state, and Schmidt/cut-rank definitions |
| `Papers/arxiv_2308_13700/GraphStates.lean` | Section II: $CZ$ product, stabilizers, $LC$ Clifford unitary, $Z$-measurement |
| `Papers/arxiv_2308_13700/Protocols.lean` | Section III & VI: sequential SC, edge reset, GHZ doubling, parallelized SC & depth bounds |
| `Papers/arxiv_2308_13700/MinRank.lean` | Section IV.A–B: Theorems IV.1–IV.2, $\mathbb{F}_2$ minimum-rank relation, $W_5$ |
| `Papers/arxiv_2308_13700/GraphClasses.lean` | Table I: $K_n$, $P_n$, $C_n$, and trees ($P_3$ counterexample + non-path tree repair) |
| `Papers/arxiv_2308_13700/MultipartiteGraphs.lean` | Table I: complete $m$-partite, $K_{a,b}$, and biclique vs. corona repeater graphs |
| `Papers/arxiv_2308_13700/Entanglement.lean` | Section IV.C: Eq. (1)–(2) and Theorem IV.3 ($\mathbb{c}_2(G) > \mathbb{E}_r(G)$) |
| `Papers/arxiv_2308_13700/Noise.lean` | Section VII: depolarizing channel, Pauli-to-$Z^b$ mapping, orthogonality, fidelity |
| `Papers/arxiv_2308_13700/RandomGraphs.lean` | Section VI.C: Theorem VI.1 refutations, $\Theta(n)$ scaling, non-vacuity witnesses |

## Paper-to-Lean Declaration Map

| Source Claim (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2308_13700.*`) |
| :--- | :--- |
| Graph state $\ket{G} = \prod CZ \ket{+}^n$, $CZ$ algebra (`:87-88`) | `graphState_eq_prod_czGate_plusState`, `czGate_symm`, `czGate_mul_self`, `czGate_comm`, `graphState_stabilizer` |
| $LC$, $Z$-measurement, $SC$ commutativity & relation to $LC$ (`:90-94`) | `lcUnitary_mulVec_graphState`, `zMeasure_graphState`, `subgraphCompl_comm`, `localCompl_eq_subgraphCompl_neighborSet` |
| Single SC protocol, $k$-clique corollary, gate counts (`:118-125, :139`) | `singleSCProtocol_adj`, `singleSCProtocol_clique`, `singleSCCZCount`, `singleSCLCCount` |
| Edge reset & full sequential distribution (`:128-130`) | `edgeReset_singleSCProtocol`, `fullSCStep_bellNetworkGraph`, `distributeGraph_correct` |
| SC systems, $\mathbb{c}_2(G)$, wheel $W_5$ (`:144-152`) | `IsSCSystem`, `exists_isSCSystem`, `scNumber`, `scNumber_wheelGraph_four`, `minRank_wheelGraph_four_zmod2` |
| Theorem IV.1 (`\label{GSDtime}`, `:157-160`) | `totalSCTime_eq_scNumber_mul_singleSCTime_avg`, `totalSCTime_eq_scNumber_mul_singleSCTime_avg_of_nonempty` |
| Theorem IV.2 (`:176-178`) | `scNumber_le_card_sub_one`, `scNumber_int_le_card_sub_one` |
| Minimum rank relation $\mathbb{c}_2(G) \in \{mr, mr+1\}$ (`:181`) | `minRank_zmod2_eq_sInf_add_diagonal`, `scNumber_eq_minRank_or_minRank_add_one` |
| Table I: $K_n$, $P_n$, $C_n$ (`:195-197, :204`) | `scNumber_top`, `scNumber_pathGraph`, `scNumber_cycleGraph` |
| Table I: Trees (`:199`) | `exists_isTree_scNumber_gt_card_sub_two`, `scNumber_le_card_sub_two_of_isTree_of_exists_degree_ge_three` |
| Table I: Complete $m$-partite & Repeater (`:179, :206, :208, :329`) | `scNumber_completeMultipartiteGraph_of_card_ge_three`, `scNumber_completeBipartiteGraph_eq_three`, `scNumber_completeBipartiteGraph_le_three`, `le_scNumber_coronaRepeaterGraph` |
| Eq. (1)–(2) & Theorem IV.3 (`:216-228`) | `rank_reducedDensityMatrix_eq_schmidtNumber`, `schmidtNumber_graphState_eq_two_pow_cutRank`, `schmidtRank_graphState_eq_cutRank`, `avgCutRank_lt_scNumber`, `avgSchmidtRank_lt_scNumber`, `not_avgSchmidtRank_lt_scNumber_bot` |
| Section VI.A–B: GHZ doubling & parallelized SC (`:239-267`) | `ghzDoublingStep_correct`, `logDepthStarDepth_le_real`, `parallelBatchedStarToggle_correct`, `parallelSCProtocol_correct` |
| Section VI.C: Eq. (3) $O(n/k + \log k)$, $O(\log n)$, $O(n \log n)$ (`:271-277`) | `parallelSCDepth_bound`, `parallelSCDepth_opt_bound`, `parallelTotalTime_bound` |
| Theorem VI.1 (`:281-284`, Refuted) | `refute_random_graph_scNumber_theta_n_div_log_n`, `refute_random_graph_minRank_theta_n_div_log_n`, `tendsto_binomialRandom_scNumber_linear` |
| Section VII: Eq. (5) depolarizing channel & $Z^b$ fidelity (`:296-306`) | `depolarizingChannel`, `isDensityMatrix_depolarizingChannel`, `pauliX_graphState_eq_pauliZPow`, `pauliY_graphState_eq_pauliZPow`, `orthonormal_pauliZPow_graphState`, `fidelity_pauliZMixture_eq_zero_prob` |
| Non-degenerate joint witnesses | `random_graph_standing_hypotheses_nonvacuous`, `scSystem_and_entanglement_hypotheses_nonvacuous`, `bipartite_and_cycle_hypotheses_nonvacuous` |
