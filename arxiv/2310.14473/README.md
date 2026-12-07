# Optimal Exercise Decision of American Options under Model Uncertainty (`arXiv:2310.14473v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tongseok Lim, *Optimal exercise decision of American options under model uncertainty* (`arXiv:2310.14473v2`, `main.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Optimal exercise decision of American options under model uncertainty*
- **Author(s)**: Tongseok Lim
- **Copyright**: Copyright © 2023 Tongseok Lim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.14473 (`arXiv:2310.14473v2`); arXiv math.PR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2310.14473v2`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2310_14473/Defs.lean`](Papers/arxiv_2310_14473/Defs.lean) — finite-mass martingale transports (`IsFiniteMartingaleTransport`), vectorial relaxed martingale plans (`IsRelaxedMartingalePlan`), shared-kernel exercise plans (`sharedKernelPair`), primal (`americanPrimalValue`), subproblem (`americanSubproblemValue`), relaxed primal (`relaxedPrimalValue`), and relaxed dual (`relaxedDualValue`) problems, Hobson–Norgilas American put payoff (`americanPutPayoff`), pure-exercise equivalences (`mutuallySingular_sub_iff_inf_eq_zero`), midpoint non-convexity witness (`exists_sharedKernelPair_midpoint_not_sharedKernelPair`), and weak duality (`americanPrimalValue_le_relaxedPrimalValue`, `relaxedPrimalValue_le_relaxedDualValue`).
- [`Papers/arxiv_2310_14473/BoundedDuality.lean`](Papers/arxiv_2310_14473/BoundedDuality.lean) — cost-shift invariance under continuous $L^1$ marginal potentials (`addMarginalsCost`, `relaxedPrimalValue_add_marginals`, `relaxedDualValue_add_marginals`, `relaxedPrimalValue_eq_relaxedDualValue_iff_add_marginals`) and Hahn–Banach / Riesz–Markov–Kakutani construction of approximate martingale plans for bounded nonnegative continuous payoffs (`exists_approx_martingale_plan_of_bounded`).
- [`Papers/arxiv_2310_14473/Duality.lean`](Papers/arxiv_2310_14473/Duality.lean) — **Proposition 2.1**: bounded-case Prokhorov tightness (`relaxedPrimalValue_eq_relaxedDualValue_of_bounded`, internal) and truncation/monotone-dominated convergence extension establishing strong duality $\overline{P}_c = \overline{D}_c$ (`relaxedPrimalValue_eq_relaxedDualValue`).
- [`Papers/arxiv_2310_14473/DualLimit.lean`](Papers/arxiv_2310_14473/DualLimit.lean) — approximating dual-limit bundle (`HasDualApproximantLimits`) and local uniform compactness bounds for convex dual envelopes on compact exhaustions and endpoint atoms in the irreducible case (`exists_compact_exhaustion_and_bound_of_isIrreducibleConvexOrder`, `exists_bound_at_right_endpoint`, `exists_bound_at_left_endpoint`).
- [`Papers/arxiv_2310_14473/DualSelection.lean`](Papers/arxiv_2310_14473/DualSelection.lean) — rational diagonalization, forward-convex combination extraction, and Borel measurable subgradient selection of dual martingale multipliers $\theta_l(x)$ on `potentialStrictSet μ ν` (`exists_hasDualApproximantLimits_of_isIrreducibleConvexOrder`).
- [`Papers/arxiv_2310_14473/DualAttainment.lean`](Papers/arxiv_2310_14473/DualAttainment.lean) — **Proposition 2.2**: existence of an extended Borel-measurable dual optimizer $(\phi, \psi, \vec{\theta})$ (`IsExtendedRelaxedDualOptimizer`) satisfying $c_l(x,y) = \phi(x) + \psi(y) + \theta_l(x)(y-x)$ $\gamma_l$-a.e. on every relaxed primal optimizer (`exists_isExtendedRelaxedDualOptimizer_of_isIrreducibleConvexOrder`).
- [`Papers/arxiv_2310_14473/MainTheorem.lean`](Papers/arxiv_2310_14473/MainTheorem.lean) — **Theorem 1.1**: purity $\mu_1 \perp \mu - \mu_1$ (`americanOptimizer_mutuallySingular_of_isIrreducibleConvexOrder`, `americanOptimizer_mutuallySingular`), conditional uniqueness of $\mu_1$ given an optimal martingale coupling $\pi$ (`americanOptimizer_unique_of_coupling`), and the Section 1 Jensen continuation remark (`americanPrimalPayoff_le_zero_of_le_convex`, `isAmericanPrimalOptimizer_zero_of_le_convex`).
- [`Papers/arxiv_2310_14473/Examples.lean`](Papers/arxiv_2310_14473/Examples.lean) — joint non-vacuity witness (`exists_joint_witness_theorem_main`), non-trivial pure exercise witness (`exists_nontrivial_pure_exercise_measure`), and strict-convexity sharpness counterexample (`exists_non_strictly_convex_non_pure_optimizer`).

## Scope

- Every compiled definition, remark, proposition, and theorem in `arXiv:2310.14473v2` (`main.tex`) is formalized faithfully on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`ProbabilityTheory.ConvexOrder`, `ProbabilityTheory.IsMartingaleCouplingMeasure`, `ProbabilityTheory.IsIrreducibleConvexOrder`, `MeasureTheory.Measure`, `ProbabilityTheory.Kernel`).
- All declarations compile unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Manuscript revision (`arXiv:2310.14473v2`)**: This formalization follows `arXiv:2310.14473v2` (`main.tex`), in which the author removed the erroneous `v1` Proposition 2.1 and explicitly assumed $P_c = \overline{P}_c$ as a hypothesis in Theorem 1.1 (`americanOptimizer_mutuallySingular`, `americanOptimizer_unique_of_coupling`).
- **Totalization guards and non-vacuity**: All real-valued `sSup` / `sInf` objective values (`americanSubproblemValue`, `americanPrimalValue`, `relaxedPrimalValue`, `relaxedDualValue`) and conditional kernel disintegrations (`sharedKernelPair`) are paired with nonemptiness, boundedness, and finite-measure lemmas in `Defs.lean`, as well as joint non-vacuity and strict-convexity sharpness witnesses in `Examples.lean`.
