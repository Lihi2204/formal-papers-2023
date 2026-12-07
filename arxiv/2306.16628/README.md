# Convergence Analysis and Strategy Control of Evolutionary Games with Imitation Rule on Toroidal Grid (`arXiv:2306.16628v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ge Chen and Yongyuan Yu, *"Convergence Analysis and Strategy Control of Evolutionary Games with Imitation Rule on Toroidal Grid: A Full Version"* (`arXiv:2306.16628v1`).

## Source & Attribution

- **Title**: *Convergence Analysis and Strategy Control of Evolutionary Games with Imitation Rule on Toroidal Grid: A Full Version*
- **Author(s)**: Ge Chen, Yongyuan Yu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2306.16628 (`arXiv:2306.16628v1`); arXiv `math.OC` (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All results in this formalization are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero open-conjecture hypotheses.

- **Scope covered**: Every compiled definition, payoff formulation, controllable-to-stochastic hitting bridge, convergence theorem (Theorems 1–3, Corollary 1, Remarks 1, 3, and 4), and constant-strategy control result (Propositions 1–2, Theorem 4, Remarks 5–6) in Sections II–IV and Appendix A of `arXiv:2306.16628v1` is formalized on canonical toroidal-grid (`PaperLib.Combinatorics.Grid.*`) and Ionescu–Tulcea Markov chain hitting (`PaperLib.Probability.MarkovChain.*`) carriers.
- **Multi-node Proposition 1**: As documented in [Formalization Notes](#formalization-notes), the multi-node statement of Proposition 1 does not hold verbatim when $|\mathcal{N}_D| \ge 2$ and $3 p_1 + p_2 > 2 p_3 + 2 p_4$ (witnessed by a $4 \times 4$ counterexample in `Convergence.lean`). Both the singleton MACC theorem (Remark 5) and the arbitrary nonempty control-set theorem under $3 p_1 + p_2 < p_3 + 3 p_4$ are formalized and proved.
- **Numerical simulations**: Section V presents $10 \times 10$ empirical simulation trajectories motivating critical thresholds; those numerical experiments are outside the theorem/proof scope and are not formalized.

## Module Map

| Module | Contents | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2306_16628` | Public umbrella exporting all paper modules | Imports `Defs` through `CoopControl` |
| `Papers.arxiv_2306_16628.Defs` | Strategies, toroidal payoffs, $\Omega^*$, $F$-CEG/CEG, and $F$-SEG/SEG trajectory measures | `Strategy`, `PayoffMatrix`, `payoff`, `IsEquilibriumEdgeConfig`, `fixedCegStep`, `FiniteTimeReachable`, `ImitationRule`, `fixedSegKernel`, `fixedSegTrajMeasure` |
| `Papers.arxiv_2306_16628.Bridge` | Multi-step Lyapunov criteria, CEG-to-SEG hitting bridge, $\Omega^*$ stabilization, $3 \times 3$ PD witnesses | `exists_finiteTimeReachable_of_strict_lyapunov`, `ae_reach_of_finiteTimeReachable`, `hasLaw_ae_converge_of_finiteTimeReachable_equilibrium`, `deterministicPdRule`, `stochasticPdRule` |
| `Papers.arxiv_2306_16628.GreedyControl` | Unified payoff conditions, disjoint mixed-edge payoffs, greedy defection control, frame isomorphisms, and two-step flip primitives | `IsConvergentPayoff`, `DisjointEdgePayoffs`, `greedyDefectionControl`, `IsGreedyFixed`, `HasTwoStepReduce`, `twoStep_reduce_square` |
| `Papers.arxiv_2306_16628.ReductionGadgets` | $1$-, $2$-, and $3$-neighbor two-step reduction gadgets, CEG reachability of $\Omega^*$, and singleton defection reachability | `exists_step_reduce_one_coop`, `exists_step_reduce_two_coop`, `exists_step_reduce_three_coop`, `finiteTimeReachable_equilibrium_of_convergent`, `finiteTimeReachable_allD_of_singleton_fixed` |
| `Papers.arxiv_2306_16628.StagHunt` | Theorem 3 on evolutionary stag hunt convergence from a $2 \times 2$ cooperator square, plus Remarks 3 & 4 | `HasCoopSquare`, `isKernelInvariant_hasCoopSquare`, `stagHunt_ae_converges_allC`, `stagHunt_dirac_ae_converges_allC`, `snowdriftGameMatrix`, `hawkDoveGameMatrix`, `chickenGameMatrix`, `stagHuntGameMatrix` |
| `Papers.arxiv_2306_16628.Convergence` | Two-player grid-sum identity, Theorems 1–2, Remark 3, Corollary 1, and Proposition 1 | `payoff_eq_sum_neighborFinset`, `prisonersDilemma_ae_converges`, `snowdrift_ae_converges`, `corollary1_ae_converges_allC_or_allD`, `singleton_defectControl_ae_converges_allD`, `nonempty_defectControl_ae_converges_allD_of_strong`, `not_prop1Counterexample_ae_reach_allD` |
| `Papers.arxiv_2306_16628.CoopShrink` | Constant-cooperation configurations, admissible rectangles `IsValidCoopRect`, rectangle symmetries, and Steps 1–4 of Theorem 4 | `fixedCoopInitConfig`, `rectAllDConfig`, `IsValidCoopRect`, `exists_coopShrink_step2`, `exists_coopShrink_step3`, `exists_coopShrink_step4`, `finiteTimeReachable_rectAllD_or_allC` |
| `Papers.arxiv_2306_16628.CoopControl` | Step 5 and Theorem 4, Proposition 2, Remark 6, and $5 \times 5$ witnesses | `rectCoopControl_ae_converges_allC`, `prop2_smallCoop_stationary_of_no_twoNbrs`, `prop2_smallCoop_outside_nonadj_defect`, `prop2_smallCoop_not_deterministic_allC`, `nearTotalCoop_singleDefector_stays_defect` |

## Formalization Notes

- **Paper**: Ge Chen and Yongyuan Yu, *"Convergence Analysis and Strategy Control of Evolutionary Games with Imitation Rule on Toroidal Grid: A Full Version"*, `arXiv:2306.16628v1` (`https://arxiv.org/abs/2306.16628`, 2023).

### 1. Multi-Node Constant Defection in Section IV, Proposition 1

- **Compiled source location**: `main.tex`, Section IV, Proposition 1 (`\label{Main_result_2}`, lines 1142–1151) and Remark 5 (lines 1153–1157) in `arXiv:2306.16628v1`.
- **Source statement**: Proposition 1 states that for any non-empty constant-defection vertex set $\mathcal{N}_D \subset \mathcal{N}$ on the toroidal grid $\mathcal{G}_{N,M}$ ($N, M \ge 3$) and any initial strategies on $\mathcal{N} \setminus \mathcal{N}_D$, if $(p_1, p_2, p_3, p_4)$ satisfies the conditions of Corollary 1 and the stochastic imitation rule satisfies Assumption (A1), then the $\mathcal{N}_D$-SEG reaches total defection $S_D$ in finite time almost surely.
- **Mathematical observation**: The two-step reduction in Step 3 of the proof of Theorem 1 (`\label{sec_proof_1}`, `main.tex`, lines 1016–1074) eliminates $3$-neighbor cooperators when $3 p_1 + p_2 > 2 p_3 + 2 p_4$ by temporarily switching an adjacent defector from $D$ to $C$ at an intermediate step so that a neighboring defector accumulates three cooperating neighbors and achieves payoff $3 p_3 + p_4 > 3 p_1 + p_2$. When $|\mathcal{N}_D| = 1$, at most one defector is fixed, so an unfixed defector neighbor remains available (as discussed in Remark 5, where a single constant-defection node solves the Minimum Agent Consensus Control problem). However, when $|\mathcal{N}_D| \ge 2$ and $3 p_1 + p_2 > 2 p_3 + 2 p_4$, all defecting neighbors of every cooperator can belong to $\mathcal{N}_D$ while each fixed defector has at most two cooperating neighbors:
  - Consider $\mathcal{G}_{4,4}$ ($N = M = 4 \ge 3$) with Prisoner's Dilemma payoffs $(p_1, p_2, p_3, p_4) = (9/2, 0, 5, 1)$, so $p_3 > p_1 > p_4 > p_2$ and $\{p_1 + 3 p_2, 2 p_1 + 2 p_2, 3 p_1 + p_2\} = \{9/2, 9, 27/2\}$ is disjoint from $\{p_3 + 3 p_4, 2 p_3 + 2 p_4\} = \{8, 12\}$.
  - Let $\mathcal{N}_D = \{0, 1\} \times \{0, 1\} \subsetneq \mathcal{N}$ (`4` vertices out of `16`) and let $S(0)$ assign $D$ on $\mathcal{N}_D$ and $C$ on $\mathcal{N} \setminus \mathcal{N}_D$.
  - Every vertex in $\mathcal{N}_D$ is fixed to $D$ and has exactly $2$ cooperating neighbors, earning payoff $2 p_3 + 2 p_4 = 12$. Every vertex in $\mathcal{N} \setminus \mathcal{N}_D$ adopts $C$ and is adjacent to at most one vertex of $\mathcal{N}_D$, so it has at least $3$ cooperating neighbors and earns payoff at least $3 p_1 + p_2 = 27/2 > 12$.
  - Under every stochastic imitation rule satisfying Assumption (A1), no vertex outside $\mathcal{N}_D$ ever encounters a strictly higher-payoff defecting neighbor, so $S(t) = S(0) \ne S_D$ for all $t \ge 0$ almost surely.
- **Formalized counterexample and sharp positive statements** (`Papers/arxiv_2306_16628/Convergence.lean`, under standard Lean axioms):
  - **Counterexample**: `Papers.arxiv_2306_16628.prop1CounterexampleMatrix`, `Papers.arxiv_2306_16628.prop1CounterexampleFixedSet`, `Papers.arxiv_2306_16628.prop1CounterexampleConfig`, `Papers.arxiv_2306_16628.prop1CounterexampleMatrix_satisfies_cor1`, `Papers.arxiv_2306_16628.prop1CounterexampleFixedSet_nonempty_ssubset`, `Papers.arxiv_2306_16628.prop1Counterexample_ae_always_eq_init`, `Papers.arxiv_2306_16628.not_prop1Counterexample_ae_reach_allD`, and `Papers.arxiv_2306_16628.not_prop1CounterexampleRule_ae_reach_allD`.
  - **Singleton constant-defection theorem (Remark 5 MACC setting)**: `Papers.arxiv_2306_16628.singleton_defectControl_ae_converges_allD`, `Papers.arxiv_2306_16628.singleton_defectControl_ae_reach_allD`, and `Papers.arxiv_2306_16628.singleton_defectControl_dirac_ae_converges_allD` prove that for any singleton $\mathcal{N}_D = \{w_0\}$ under the unmodified Corollary 1 payoff conditions, the $\{w_0\}$-SEG converges in finite time almost surely to `allD N M`.
  - **Arbitrary nonempty $\mathcal{N}_D$ under strong defection**: `Papers.arxiv_2306_16628.nonempty_defectControl_ae_converges_allD_of_strong` and `Papers.arxiv_2306_16628.nonempty_defectControl_dirac_ae_converges_allD_of_strong` prove that for any nonempty $\mathcal{N}_D \subseteq \mathcal{N}$ when $3 p_1 + p_2 < p_3 + 3 p_4$ (in addition to the Theorem 1 or Theorem 2 payoff inequalities), greedy defection alone eliminates all cooperators and the $\mathcal{N}_D$-SEG converges in finite time almost surely to `allD N M`.
