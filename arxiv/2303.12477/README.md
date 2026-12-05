# The Continuous Stochastic Gradient Method: Part II — Application and Numerics (`arXiv:2303.12477v1`)

Lean 4 formalization of Max Grieshammer, Lukas Pflug, Michael Stingl, and Andrian Uihlein,
*The Continuous Stochastic Gradient Method: Part II -- Application and Numerics*
(`arXiv:2303.12477v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Notes on statement discrepancies between `main.tex`
(`arXiv:2303.12477v1`) and the Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### 1. Section 4.1, Proposition 4.2 (, lines 621–654): Missing Coercivity / Strong-Convexity Hypothesis

- **Source statement**: Proposition 4.2 in `arXiv:2303.12477v1` states that if the CSG gradient
  approximation error satisfies
  `‖G_hat_n - ∇ J(u_n)‖ = O(ln(n) · n^{-1 / max{2, d_r}})`
  for an optimization problem of the form (3) with constant step size `τ < 2 / L`, then
  `‖u_{n+1} - u_n‖ = O(ln(n) · n^{-1 / max{2, d_r}})`.
- **Note**:
  1. In the proof (`main.tex`, lines 633–636), negating
     `‖u_{n+1} - u_n‖ = O(ln(n) · n^{-1 / max{2, d_r}})` is taken to yield an index `N ∈ ℕ` such that
     `‖∇ J(u_n) - G_hat_n‖ ≤ (1 / 2)(1 / τ - L / 2) ‖u_{n+1} - u_n‖` for *all* `n ≥ N`. Negation
     of an asymptotic `O(·)` bound only guarantees infinitely many indices `n` where the ratio is
     large, not all sufficiently large `n`.
  2. Without an additional regularity/coercivity condition such as strong convexity, the conclusion
     of Proposition 4.2 does not hold even when `J` has `L`-Lipschitz gradient on a compact convex set
     `U` and `0 < τ < 2 / L`.
- **Counterexample (`Papers/arxiv_2303_12477/Counterexample.lean`)**:
  `Papers.arxiv_2303_12477.not_step_norm_isBigO_of_grad_error_isBigO` constructs an explicit
  continuously differentiable objective `dyadicCascadeObj : ℝ → ℝ` with globally `1`-Lipschitz
  derivative `dyadicCascadeGrad` (`hasLipschitzGrad_dyadicCascadeObj`) on the compact convex
  interval `U = Set.Icc (0 : ℝ) 1`, constant step size `τ = 1 < 2 / 1`, and `d_r = 10`, together
  with projected iterates `cascadeIterate n ∈ [0, 1]` (`cascadeIterate_mem_Icc`,
  `cascadeIterate_succ_eq_hilbertProjection`) and gradient approximations `cascadeGradEst n`
  satisfying `‖cascadeGradEst n - dyadicCascadeGrad (cascadeIterate n)‖ = O(log n * n ^ (-1 / 10))`
  (`cascadeGradEst_isBigO`), for which `‖cascadeIterate (n + 1) - cascadeIterate n‖` fails to be
  `O(log n * n ^ (-1 / 10))` because sparse perturbations of size `2^{-(2m + 2)}` at epochs
  `n = 2^{20m}` trigger dyadic cascades of step size `2^{-(m + 2)}` at `n = 2^{20m} + m + 1`.
- **Formalized repair (`Papers/arxiv_2303_12477/ConvergenceRates.lean`)**:
  - `Papers.arxiv_2303_12477.summable_norm_step_sq_of_summable_error_sq` and
    `Papers.arxiv_2303_12477.tendsto_norm_step_zero_of_summable_error_sq` prove the valid
    unconditional consequence of the descent argument: whenever `0 < τ < 2 / L`, `J` is bounded
    below on `U`, and `∑ ‖gradJ (u n) - G_hat n‖ ^ 2` converges, the step increments satisfy
    `∑ ‖u (n + 1) - u n‖ ^ 2 < ∞` and `‖u (n + 1) - u n‖ → 0`.
  - `Papers.arxiv_2303_12477.step_norm_isBigO_of_grad_error_isBigO_of_strongConvexOn` proves that
    when `J` is additionally `m`-strongly convex (`0 < m`) on `Set.univ` (as in both quadratic
    test problems (5) and (6) of Section 4.2), `‖G_hat n - gradJ (u n)‖ = O(csgRateBound d_r)`
    implies `‖u (n + 1) - u n‖ = O(csgRateBound d_r)`.

### 2. Section 2.1, CIELAB Transfer Function Display Formula (line 172)

- **Source statement**: In `main.tex` (line 172), the piecewise
  definition of `f : ℝ → ℝ` prints the condition `\tilde{X} > \epsilon` instead of `t > \epsilon`.
- **Formalization**: `Papers.arxiv_2303_12477.cieLabTransfer` in
  `Papers/arxiv_2303_12477/NanoparticleColorModel.lean` uses the standard CIE branch guard
  `cieEpsilon < t`, while `Papers.arxiv_2303_12477.cieLabTransferSourceTypo` records the literal
  display expression.

## Source & Attribution

- **Title**: *The Continuous Stochastic Gradient Method: Part II -- Application and Numerics*
- **Author(s)**: Max Grieshammer, Lukas Pflug, Michael Stingl, Andrian Uihlein
- **Copyright**: Copyright © 2023 Max Grieshammer, Lukas Pflug, Michael Stingl, Andrian Uihlein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.12477 (`arXiv:2303.12477v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, forward models, error bounds, convergence
rate statements, and benchmark properties in `arXiv:2303.12477v1` under standard Lean axioms:

- **Colorimetric and optical forward models (Sections 2.1, 2.3, 2.4, 2.6, and 2.8)**: the CIE
  1931 XYZ to CIELAB nonlinear transformation `Ψ`, continuity of the piecewise cube-root transfer
  function `f` at `ε = 216 / 24389`, white-point mapping `(X_r, Y_r, Z_r) ↦ (100, 0, 0)`,
  Kubelka-Munk two-flux reflectance `R_∞`, Saunderson interface correction, unit-interval
  reflectance bounds `[0, 1]`, core-shell and discrete dipole approximation (DDA) paint-film
  objectives, weighted outer product norms, `3σ` truncation intervals, and equal-mass quantile
  interval partitions.
- **Online error estimation and two-level decomposition (Sections 3 and 4.3)**: the CSG
  design-dependent gradient estimator `G_hat_n`, nearest-neighbor joint distance `Z_n(x)` with
  `1`-Lipschitz continuity, strict product-metric Voronoi cells `M_k`, exact-weight Voronoi error
  bounds `‖∇ J(u_n) - G_hat_n‖ ≤ L_j ∑ μ(M_i) sup_{x ∈ M_i} Z_n(x) ≤ L_j sup_{x ∈ X} Z_n(x)`,
  sample-maximum lower bound `max_{k < n} Z_n(x_k) ≤ sup_{x ∈ X} Z_n(x)`, Kantorovich-Rubinstein
  `1`-Wasserstein + nearest-neighbor error bounds, and the two-level nested-expectation gradient
  error decomposition.
- **Convergence rate analysis and benchmarks (Section 4)**: the proposed asymptotic rate benchmark
  `csgRateBound d_r n = log(n) * n ^ (-1 / max 2 d_r)` (`Claim 4.1`, formalized as the explicit
  `Prop` predicate `ProposedConvergenceRateConjecture` since it is explicitly posed in the paper as
  an open rate prediction), one-step projected gradient descent and unconditional square-summability
  of step increments `‖u_{n+1} - u_n‖`, explicit `1`-smooth counterexample on `[0, 1]` refuting the
  unguarded statement of `Proposition 4.2` together with strong-convexity contraction and repaired
  step-size rate preservation, asymptotic dominance `csgRateBound d_r n = O(n ^ (-1 / max 2 d_r + ε))`,
  and smoothness, strong convexity, unique global minimizer `u^* = 0`, and exact quadratic
  decompositions around `u^* = 0` for the two quadratic test problems.
- **Numerical simulation sections and source notes**: Sections 2.7, 2.8, 4.2, and 4.3 also
  present empirical MATLAB `fmincon` and SCIBL-CSG simulation runs and plots illustrating the
  mathematical models and rate benchmarks formalized above. See `## Formalization Notes`
  for two statement discrepancies in `arXiv:2303.12477v1` (the missing strong-convexity condition in
  `Proposition 4.2` and a display-guard typo in the CIELAB transfer function).

## Module Map

- `Papers/arxiv_2303_12477.lean` — Top-level umbrella importing all paper modules.
- `Papers/arxiv_2303_12477/NanoparticleColorModel.lean` — CIE 1931 XYZ to CIELAB color
  transformation, Kubelka-Munk and Saunderson reflectance models, core-shell and DDA objectives,
  weighted outer norms, and quantile grids.
- `Papers/arxiv_2303_12477/ErrorEstimation.lean` — CSG gradient estimator, nearest-neighbor
  distance, Voronoi cells, exact-weight and Wasserstein error bounds, and two-level nested
  expectation error bounds.
- `Papers/arxiv_2303_12477/ConvergenceRates.lean` — Proposed rate benchmark, projected descent,
  square-summability, strong-convexity rate preservation, and quadratic test problem properties.
- `Papers/arxiv_2303_12477/Counterexample.lean` — Explicit `1`-smooth counterexample on `[0, 1]`
  disproving the unguarded statement of Proposition 4.2.
