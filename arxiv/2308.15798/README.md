# Formalization of *A Note on Linear Quadratic Regulator and Kalman Filter*

Lean 4 formalization of Midhun T. Augustine, *A Note on Linear Quadratic Regulator and Kalman Filter* (`arXiv:2308.15798v1`, 30 August 2023), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Formalization Notes

None.

All compiled mathematical statements, derivations, recursions, optimality theorems, stability and convergence results, and benchmark state-space models in Midhun T. Augustine, *A Note on Linear Quadratic Regulator and Kalman Filter* (`arXiv:2308.15798v1`, 30 August 2023), are consistent and formalized faithfully in `Papers/arxiv-2308.15798/`.

## Source & Attribution

- **Title**: *A Note on Linear Quadratic Regulator and Kalman Filter*
- **Author(s)**: Midhun T. Augustine
- **Copyright**: Copyright © 2023 Midhun T. Augustine (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.15798 (`arXiv:2308.15798v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.«arxiv-2308.15798»` and are re-exported by [`Papers/arxiv-2308.15798.lean`](Papers/arxiv_2308_15798/):

| Module | Paper Section | Formalized Content |
|:--- |:--- |:--- |
| [`PolePlacementAndLQR.lean`](Papers/arxiv_2308_15798/PolePlacementAndLQR.lean) | Sections 2 & 2.1 (eqs. (1)–(12), Algorithms 1–2) | Discrete-time LTV/LTI state-space trajectories, state-feedback stabilization, reference regulation shift, Mayne–Murdoch rank-one pole placement characteristic polynomial, finite-horizon LQR cost-to-go dynamic programming, backward Riccati recursion, completion of squares, and global optimality. |
| [`SteadyStateLQR.lean`](Papers/arxiv_2308_15798/SteadyStateLQR.lean) | Sections 2.2, 2.3 & 2.4 (eqs. (13)–(21)) | Infinite-horizon DARE existence, uniqueness, and closed-loop Schur stability; infinite-horizon LQR optimality; fixed-gain suboptimal LQR asymptotic comparison; Section 2.3 two-state LQR benchmark; Luenberger observer error decay, LQR–observer controllability/observability duality, and disturbed error dynamics. |
| [`LMMSEAndKalmanPredictor.lean`](Papers/arxiv_2308_15798/LMMSEAndKalmanPredictor.lean) | Sections 3 & 3.1 (eqs. (22)–(35), Algorithm 3) | Univariate and multivariate Gaussian density identities and moments; LMMSE conditional expectation, orthogonality, posterior covariance, and minimum-MSE optimality; discrete-time Kalman predictor error dynamics, unbiasedness, covariance recursion, gain optimality, Gaussian statistical equivalence, Algorithm 3, and closed-loop LQG separation. |
| [`KalmanFilterAndSmoother.lean`](Papers/arxiv_2308_15798/KalmanFilterAndSmoother.lean) | Sections 3.2, 3.3 & 3.4 (eqs. (36)–(56)) | One-stage and two-stage Kalman filter error dynamics, trace optimality, equivalence, and Loewner covariance reduction; Rauch–Tung–Striebel smoother backward recursion, orthogonality, and smoothed-vs-filtered-vs-predicted covariance hierarchy; steady-state Kalman predictor DARE duality, existence, uniqueness, convergence, and Section 3.4 two-state benchmark. |

## Scope & Verification

- **Axiom footprint**: Every theorem and lemma is proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external axioms.
- **Numerical simulation figures**: Empirical time-series simulation trajectory plots (Figures 1–5 in the source PDF) are outside formal theorem scope; their underlying discrete-time state-space models, feedback/observer gains, and discrete algebraic Riccati equations are formalized.
