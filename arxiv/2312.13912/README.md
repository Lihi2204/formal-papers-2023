# Solving Long-run Average Reward Robust MDPs via Stochastic Games (`arXiv:2312.13912`)

## Source & Attribution

- **Title**: *Solving Long-run Average Reward Robust MDPs via Stochastic Games*
- **Author(s)**: Krishnendu Chatterjee, Ehsan Kafshdar Goharshady, Mehrdad Karrabi, Petr Novotný, Đorđe Žikelić
- **Copyright**: Copyright © 2023 Krishnendu Chatterjee, Ehsan Kafshdar Goharshady, Mehrdad Karrabi, Petr Novotný, Đorđe Žikelić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.13912 (`arXiv:2312.13912`); arXiv:2312.13912
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all compiled definitions, theorems, corollaries, remarks, algorithms, and appendices of `arXiv:2312.13912` (`main.tex`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and all declarations isolated inside `namespace Papers.arxiv_2312_13912`.

The paper shows that solving finite polytopic robust Markov decision processes (RMDPs) under the long-run average reward objective (and, via Remark 1 / Appendix C, under the discounted-sum reward objective) reduces in linear size and polynomial time to solving turn-based stochastic games (TBSGs). From this reduction and pure positional determinacy of TBSGs, the paper obtains pure positional determinacy for polytopic RMDPs, `NP ∩ coNP` membership of threshold decision problems, sub-exponential randomized solvers, a treewidth-preserving transformation yielding a quasi-polynomial solver for constant treewidth and action count, and the Robust Polytree Policy Iteration (RPPI) algorithm.

## Module Structure

| Module | Role |
| :--- | :--- |
| `Papers.arxiv_2312_13912` | Root re-export of all 16 submodules. |
| `Papers.arxiv_2312_13912.Defs` | Polytopic RMDPs, TBSGs, history-dependent and pure positional policies, Ionescu–Tulcea trajectory measures, long-run average and discounted payoffs, underlying graphs. |
| `Papers.arxiv_2312_13912.TBSGDiscounted` | Discounted Shapley contraction, value iteration, greedy policies, discounted determinacy, and rational function representation `P(γ) / Q(γ)` via Cramer's rule. |
| `Papers.arxiv_2312_13912.TBSGBlackwell` | Blackwell optimality of TBSGs via real-analytic sign stability of finite rational differences near `γ → 1⁻`. |
| `Papers.arxiv_2312_13912.TBSGDeterminacy` | Cesàro–Abel/Tauberian bridge (Hardy–Littlewood / Markov-chain limit) and **Theorem 1** (pure positional determinacy for TBSGs). |
| `Papers.arxiv_2312_13912.Reduction` | Induced TBSGs (`inducedTBSG`, `inducedDiscTBSG`), policy transformations `Φ`/`Ψ`, exact even-step pushforward trajectory coupling, **Theorem 2** (Appendix A), **Corollary 1**, and **Remark 1 / Appendix C** discounted soundness. |
| `Papers.arxiv_2312_13912.Treewidth` | **Appendix D** lifted tree-decomposition proof (`treewidth_inducedTBSG_le`, `treewidth_inducedDiscTBSG_le`) and balanced separator theorem (`exists_balanced_separator`). |
| `Papers.arxiv_2312_13912.RPPI` | Discounted strategy iteration (`discStrategyIter`), Policy Evaluation (`ppeIsOptimal`), **Algorithm 1** (`rppiSolve`), termination (`rppi_terminates`), and **Theorem 4** (`rppi_correct`). |
| `Papers.arxiv_2312_13912.RatEncoding` | Binary-encoded `RatPolytopicRMDP` and `RatTBSG`, `enc_structure` encodings, and **Theorem 3** (linear-size, polynomial-time, semantically faithful reduction, Appendix B). |
| `Papers.arxiv_2312_13912.Complexity` | Multichain Bellman LP certificates with bounded integer basic solutions (`exists_bounded_int_mulVec_le`) and **Corollary 2** (`rmdpThresholdLang_mem_NP_inter_coNP`). |
| `Papers.arxiv_2312_13912.ComplexityDisc` | Two-level rational discounted Bellman LP certificates (avoiding irrational `√γ`) and **Remark 1 / Appendix C** discounted `NP ∩ coNP` membership (`rmdpDiscThresholdLang_mem_NP_inter_coNP`). |
| `Papers.arxiv_2312_13912.QuantBlackwell` | Explicit integer-cleared Cramer coefficient bounds, quantitative Blackwell discount `quantBlackwellGamma`, and exact rational recovery from discounted approximations. |
| `Papers.arxiv_2312_13912.TreewidthSolver` | Nested approximate binary search on balanced separators, recursive subgame solver (`solveSubgame`), and **Corollary 4** (`rmdp_treewidth_quasipoly_solver`). |
| `Papers.arxiv_2312_13912.SubexpBounds` | Exact-arithmetic Ellipsoid Min-MDP solver (`ellipsoid_minMDP_feasible`) and Halman/Ludwig combinatorial recurrence bounds (`halmanBound`, `ludwigBound`). |
| `Papers.arxiv_2312_13912.RandomFacetCore` | Mask-restricted TBSGs, Random-Facet algorithm (`randomFacetRun`), expected Min-MDP call functional (`expectedMinMDPCalls`), and probability-1 optimality (`randomFacetRun_prob_one_optimal`). |
| `Papers.arxiv_2312_13912.Subexp` | Hidden-locked live-state analysis (`randomFacetRun_expectedCalls_bounds`) and **Corollary 3** (`rmdp_subexp_randomized_solver`, `rmdp_disc_subexp_randomized_solver`). |
| `Papers.arxiv_2312_13912.Witnesses` | Explicit 2-state, 2-action, 2-vertex-per-pair rational polytopic RMDP (`exampleRatRMDP`) with exact values (`1` and `22/7`) and joint non-vacuity witnesses for all headline theorems. |

## Upstream Declarations Reused

In addition to `Mathlib`, this formalization directly builds on existing `PaperLib`, `Cslib`, and `CslibFrontier` libraries:

- **`PaperLib.Combinatorics.GraphMinor.Treewidth`**: `SimpleGraph.TreeDecomposition`, `SimpleGraph.HasTreewidthLe`, `SimpleGraph.treewidth`, `SimpleGraph.treewidth_le_iff` (used in `Treewidth.lean` and `TreewidthSolver.lean` for Appendix D and Corollary 4).
- **`Cslib.Probability.PMF`**: `uniformOfFinset`, `uniformOfFinset_apply`, `mem_support_uniformOfFinset_iff` (used in `RandomFacetCore.lean` and `Subexp.lean` for Random-Facet sampling in Corollary 3).
- **`CslibFrontier.Algorithms.Ellipsoid.Basic`**: `Cslib.Algorithms.Ellipsoid.run`, `IsStrongSeparationOracle`, `center_mem_of_ball_subset` (used in `SubexpBounds.lean` for the exact polynomial-time Min-MDP LP feasibility oracle).
- **`CslibFrontier.Computability.Complexity.Classes.NP` & `NP.Witness`**: `NP`, `coNP`, `ComputableInPolyTime`, polynomial-time verifier witnesses (used in `RatEncoding.lean`, `Complexity.lean`, and `ComplexityDisc.lean` for Theorem 3 and Corollary 2).
- **`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.*` & `Complexity.PolyTime.*`**: `enc_structure`, `encIntBin`, `encUnary`, `encList`, `encPair`, and polynomial-time combinators over `ℕ`, `ℤ`, `List`, and integer dot products (used in `RatEncoding.lean`, `Complexity.lean`, and `ComplexityDisc.lean`).
- **`CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution` & `Data.List.DotProduct`**: basic feasible solution existence and list dot-product bridges (used in `Complexity.lean` and `ComplexityDisc.lean`).

## Paper-to-Lean Result Mapping

All line references are to the compiled sections of `main.tex` (excluding commented-out blocks).

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2312_13912.*`) | Notes |
| :--- | :--- | :--- |
| Section 2–3.1: Models & payoffs (`main.tex:174-242`) | `PolytopicRMDP`, `TBSG`, `AgentPolicy`, `EnvPolicy`, `MaxPolicy`, `MinPolicy`, `rmdpValLimAvg`, `rmdpOptValLimAvg`, `rmdpValDisc`, `rmdpOptValDisc`, `tbsgValLimAvg`, `tbsgOptValLimAvg`, `tbsgValDisc`, `tbsgOptValDisc` | Full history-dependent Ionescu–Tulcea trajectory measures over `ℕ → Discrete (S × A)`. |
| Theorem 1 (`\label{thm:determinacy}`, `main.tex:243-251`) | `tbsg_disc_pure_positional_determinacy`, `tbsg_limAvg_pure_positional_determinacy`, `tbsg_pure_positional_determinacy` | Pure positional determinacy for both discounted-sum and long-run average TBSGs. |
| Section 3.2: Induced TBSG construction (`main.tex:262-310`) | `InducedState`, `InducedAction`, `inducedTBSG`, `phiAgentPolicy`, `psiEnvPolicy`, `phiPureMax`, `unphiPureMax`, `unpsiPureMin`, `psiEnvPolicy_unpsiPureMin` | Exact state-indexed action space and bidirectional policy maps `Φ`, `Ψ`. |
| Theorem 2 & Appendix A (`\label{thm:soundness}`, `main.tex:311-313, 671-768`) | `map_projEven_inducedTBSG_eq_rmdp`, `tbsgValLimAvgFrom_inducedTBSG_eq`, `rmdp_optValLimAvg_eq_inducedTBSG` | Proves exact pushforward equality of even-step trajectory laws, yielding value preservation for every `(σ, π)`. |
| Theorem 3 & Appendix B (`\label{thm:complexity}`, `main.tex:338-340, 770-816`) | `RatPolytopicRMDP`, `RatTBSG`, `reduceRatRMDP`, `reduceRatRMDP_size_bounds`, `computableInPolyTime_reduceRatRMDP`, `reduceRatRMDP_semantic_match` | Linear size (`≤ 4 · totalSize`), multi-tape TM polynomial-time computability, and semantic match to `inducedTBSG`. |
| Corollary 1 (`\label{cor:rmdp-determinacy}`, `main.tex:352-355`) | `rmdp_soundness_and_determinacy` | Pure positional optimal agent policy and vertex-selecting positional optimal environment policy; value equality across general, Markovian, stationary, and pure positional classes. |
| Corollary 2 (`\label{cor:complexity}`, `main.tex:359-362`) | `RMDPThresholdInstance`, `rmdpThresholdLang`, `rmdpThresholdLang_mem_NP`, `rmdpThresholdLang_mem_coNP`, `rmdpThresholdLang_mem_NP_inter_coNP` | Exact membership in `NP encRMDPThreshold ∩ coNP encRMDPThreshold` via multichain Bellman LP certificates. |
| Corollary 3 (`\label{cor:subexp}`, `main.tex:368-371`) | `ellipsoid_minMDP_feasible`, `randomFacetRun`, `randomFacetRun_prob_one_optimal`, `randomFacetRun_expectedCalls_bounds`, `rmdp_subexp_randomized_solver` | Probability-1 optimal pure positional policy with `≤ exp(2√n)` expected Min-MDP solves for `m ≤ 2` (Ludwig) and `≤ exp(2√(n(1 + log(nm + 1))))` in general (Halman/MSW), plus exact-arithmetic Ellipsoid Min-MDP solver. |
| Remark 1 & Appendix C (`\label{app:discounted}`, `main.tex:373-376, 818-823`) | `inducedDiscTBSG`, `rmdp_disc_soundness_and_determinacy`, `rmdpDiscThresholdLang_mem_NP_inter_coNP`, `rmdp_disc_subexp_randomized_solver` | Discounted-sum reduction (`√γ` semantically; two-level rational Bellman LP in `ComplexityDisc.lean` avoiding irrational `√γ`) yielding discounted Corollaries 1–3. |
| Appendix D (`\label{app:treewidth}`, `main.tex:872-886`) | `liftedBag`, `isTreeDecomposition_liftedBag`, `treewidth_inducedTBSG_le`, `treewidth_inducedDiscTBSG_le` | Proves `treewidth(G_M) ≤ (t + 1)(m + 1) - 1` on `PaperLib.Combinatorics.GraphMinor.Treewidth`. |
| Corollary 4 (`main.tex:378-382`) | `exists_balanced_separator`, `tbsg_quant_blackwell_optimality`, `solveSubgame`, `rmdp_treewidth_quasipoly_solver` | Balanced-separator nested binary search over `G_M` at quantitative Blackwell discount `γ*`, recovering the exact rational value `rmdpOptValLimAvg` in explicit quasi-polynomial operation count for constant `t, m`. |
| Section 4, Algorithm 1 & Theorem 4 (`\label{alg:RPPI}`, `main.tex:421-424, 451-470`) | `discStrategyIter`, `ppeIsOptimal`, `rppiSolve`, `rppi_terminates`, `rppi_correct` | Termination and exactness of Robust Polytree Policy Iteration (RPPI) using discounted strategy iteration and Blackwell optimality. |
| Non-vacuity witnesses | `exampleRatRMDP`, `exampleRatRMDP_isValid`, `exampleRMDP_nontrivial_vertices`, `exampleRMDP_optValLimAvg`, `exampleRMDP_optValDisc`, `exampleRatRMDP_thresholdLang_witnesses`, `exampleRatRMDP_discThresholdLang_witnesses`, `exampleRatRMDP_algorithmic_witnesses` | Joint non-degenerate witnesses on a 2-state, 2-action RMDP with 2 distinct transition vertices per `(s, a)`, exact values `1` and `22/7`, positive/negative threshold instances, and instantiations of Theorems 3–4 and Corollaries 3–4. |

## Modeling & Design Notes

- **State-indexed induced actions**: In `inducedTBSG M`, Player Max states `Sum.inl s` choose actions `a : A` and Player Min states `Sum.inr (s, a)` choose vertices `v ∈ M.vertices s a`. To give `TBSG` a uniform finite action carrier while preserving exact cardinality, `InducedAction M` is defined as `A ⊕ Σ p : S × A, {v : PMF S // v ∈ M.vertices p.1 p.2}`, with `avail` restricting each state to its exact valid action set.
- **Exact pushforward measure coupling in Theorem 2**: Rather than only equating expectations, `map_projEven_inducedTBSG_eq_rmdp` proves equality of the full probability measures on infinite trajectories (`(tbsgTrajMeasureFrom (inducedTBSG M) (Sum.inl s₀) (phiAgentPolicy M σ) (psiEnvPolicy M π)).map projEven = rmdpTrajMeasureFrom M s₀ σ π`), from which both long-run average and discounted value preservation follow cleanly.
- **Two-level rational discounted LP in Appendix C**: Following Appendix C (`main.tex:822`), `ComplexityDisc.lean` avoids introducing irrational `√γ` into the `NP ∩ coNP` verifier by directly certifying the two-level discounted Bellman inequalities `v(s) ≤ r(s, σ(s)) + γ ∑_{s'} d(s') v(s')` (and dually `v(s) ≥ r(s, a) + γ ∑_{s'} π(s, a)(s') v(s')`) over `ℚ`.
- **Sub-exponential randomized solver (Corollary 3)**: `Subexp.lean` formalizes the full Random-Facet recurrence with hidden-locked live Max states, proving both Ludwig's `exp(2√|S|)` expected Min-MDP call bound when `|A| ≤ 2` and Halman's `exp(2√(|S|(1 + log(|S||A| + 1))))` bound for arbitrary finite action sets `|A|`, paired with `ellipsoid_minMDP_feasible` (`SubexpBounds.lean`) via `CslibFrontier.Algorithms.Ellipsoid.Basic`.

## Building & Verification

```bash
lake build
lake exe module-system Papers.arxiv_2312_13912
lake exe axioms --module Papers.arxiv_2312_13912
lake exe runLinter --no-build
```
