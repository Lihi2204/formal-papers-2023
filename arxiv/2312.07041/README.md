# Formalization of `arXiv:2312.07041v4`: Probabilistic Lookahead Strong Branching via a Stochastic Abstract Branching Model

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Probabilistic Lookahead Strong Branching via a Stochastic Abstract Branching Model* by Gioni Mexi, Somayeh Shamsi, Mathieu Besançon, and Pierre Le Bodic (`arXiv:2312.07041v4`, `dynamiclookahead.tex`). All definitions and theorems live strictly inside `namespace Papers.arxiv_2312_07041` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical upstream `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Formalization Notes

Source paper: Gioni Mexi, Somayeh Shamsi, Mathieu Besançon, Pierre Le Bodic, *Probabilistic Lookahead Strong Branching via a Stochastic Abstract Branching Model*, `arXiv:2312.07041v4` (`dynamiclookahead.tex`).

None.

## Source & Attribution

- **Title**: *Probabilistic Lookahead Strong Branching via a Stochastic Abstract Branching Model*
- **Author(s)**: Gioni Mexi, Somayeh Shamsi, Mathieu Besançon, Pierre Le Bodic
- **Copyright**: Copyright © 2023 Gioni Mexi, Somayeh Shamsi, Mathieu Besançon, Pierre Le Bodic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.07041 (`arXiv:2312.07041v4`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, proposition, theorem, assumption, and algorithm specification in `arXiv:2312.07041v4` is formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms:

- **Formalized mathematical content**:
  - **MIP & strong branching foundations** (Sections 1, 2, 7): LP relaxations on `Matrix.halfspacePolyhedron` and `mixedIntPoints` (`PaperLib.Optimization.IntegerProgramming.Basic`), fractional candidate sets, child polyhedron partition, down/upgains, bound pruning, SCIP working limits (`L = 9`, `K = 10^6`, `L^max`, `γ^max`), and shifted geometric mean metrics (`s = 1`, `s = 100`).
  - **Deterministic & stochastic abstract branching** (Sections 3.1–3.2): binary `BranchingTree`, `Definition 1` (`BranchingTree.nodeGap`), MVB and SVB sizes (`minMVBSize`, `svbSize`), restart-capable adaptive strategies (`PVBStrategy`, non-clairvoyance, strong branching restart simulation), and `Definition 2` (Pandora's Multi-Variable Branching Problem `IsAESolvablePVB` and `IsExpectedSolvablePVB`).
  - **Assumptions A0–A2 & Proposition 1** (Sections 4.1–4.2): geometric mean dual gain, `AssumptionA0`–`AssumptionA2`, joint asymmetric witnesses and counterexamples, minimum known depth `d*_i`, and `Proposition 1` (`t_i(G) = 2^{d*_i + 1} - 1 + 2 i`) with optimal strategy attainment.
  - **Depth distribution & Theorem 1** (Section 4.2): next-iteration depth recurrence `d*_{i+1}`, measurable interval partition, closed-form `depthProbLaw` for mixed exponential/Pareto/log-normal laws, `Theorem 1` for `E[t_{i+1}(G)]`, expected-savings stopping characterization `ProbLookaheadStops`, and bounded-support vs. heavy-tailed behavior.
  - **Zero-inflated gain laws & MLE / Kolmogorov–Smirnov fitting** (Section 5): zero-inflated mixture distributions on `Measure.atomMixture`, `IsAdmissibleGainLaw` separating mixed exponential/Pareto/log-normal from uniform/empirical/normal families, Kolmogorov–Smirnov bounds via `ProbabilityTheory.kolmogorovSmirnovDist` (`PaperLib.Statistics.Nonparametric.EmpiricalCdf`), and global MLE optimality/uniqueness for zero-mass Bernoulli, exponential, Pareto, and log-normal likelihoods.
  - **Algorithm 1 & end-to-end integration** (Section 6): shifted dual gain, weighted branching score, pseudocost update, `runProbLookaheadSB`, and end-to-end witnesses connecting MIP LP/child LP optima, `fitMixedParetoFromGains`, SCIP/PL-SB default parameters (`φ = 3/5`), early termination, heavy-tailed continuation, and adaptive PVB restart advantage.
- **Empirical benchmark reporting**: Computational solver benchmark tables reported in Sections 2, 4.3, and 7 (`Table 1` on SCIP parameter tuning on MIPLIB 2017, `Table 2` on `Trento1` simulation runs, and MIPLIB 2017 / MINLPLIB solver comparison tables) are empirical experimental measurements rather than mathematical theorems; their underlying performance metrics (shifted geometric means) and theoretical algorithm properties are formalized.

## Module Map

- [BranchingTree.lean](Papers/arxiv_2312_07041/BranchingTree.lean) — Abstract MVB/SVB trees, Definition 1 (`nodeGap`), depth lower bounds, `minMVBSize`, `svbSize`.
- [PandoraMVB.lean](Papers/arxiv_2312_07041/PandoraMVB.lean) — Adaptive strategies with restarts (`PVBStrategy`), non-clairvoyance, SB restart simulation, Definition 2 (`IsAESolvablePVB`, `IsExpectedSolvablePVB`).
- [MixedIntegerMIP.lean](Papers/arxiv_2312_07041/MixedIntegerMIP.lean) — MIP/LP relaxation, branching partition, down/upgain, pruning, SCIP working limits, shifted geometric mean.
- [Assumptions.lean](Papers/arxiv_2312_07041/Assumptions.lean) — Geometric mean dual gain, `svbSymDepth`, Assumptions `A0`–`A2`, joint witnesses, and counterexamples.
- [ZeroInflatedGains.lean](Papers/arxiv_2312_07041/ZeroInflatedGains.lean) — Zero-inflated continuous-discrete mixtures (`zeroInflatedGainLaw`), `IsAdmissibleGainLaw`, family classification.
- [DistributionFitting.lean](Papers/arxiv_2312_07041/DistributionFitting.lean) — Kolmogorov–Smirnov goodness-of-fit bounds and global MLEs (zero-mass, exponential, Pareto, log-normal).
- [NodesUsed.lean](Papers/arxiv_2312_07041/NodesUsed.lean) — Minimum known depth `d*_i`, gain-depth equivalence, Proposition 1 (`nodesUsedFormula`), optimal SB restart bounds.
- [DepthDistribution.lean](Papers/arxiv_2312_07041/DepthDistribution.lean) — Next-iteration depth `d*_{i+1}`, measurable partition, `depthProbLaw`, `depthProbRV`, closed-form formulas.
- [ProbabilisticLookahead.lean](Papers/arxiv_2312_07041/ProbabilisticLookahead.lean) — Theorem 1 (`expectedNodesNextLaw` / `expectedNodesNextRV`), `ProbLookaheadStops`, stopping and continuation results.
- [StrongBranching.lean](Papers/arxiv_2312_07041/StrongBranching.lean) — Shifted dual gain, branching score, pseudocost update, Algorithm 1 (`runProbLookaheadSB`) and loop invariants.
- [LookaheadIntegration.lean](Papers/arxiv_2312_07041/LookaheadIntegration.lean) — Zero-inflated Pareto fitting on gain lists, 9-variable MIP early-stopping witness, heavy-tailed continuation, and adaptive PVB separation.
