module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ala' Alalabi, Kirsten Morris, "Boundary
   Control and Observer Design Via Backstepping for a Coupled Parabolic-Elliptic System",
   arXiv:2309.00093, https://arxiv.org/abs/2309.00093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00093.WellPosedness.Operators
public import Papers.arxiv_2309_00093.WellPosedness.Stability
public import Papers.arxiv_2309_00093.WellPosedness.BoundaryControl
public import Papers.arxiv_2309_00093.WellPosedness.CoupledWellPosedness
public import Papers.arxiv_2309_00093.WellPosedness.ClassicalSolutions

/-!
# Well-Posedness and Stability of the Coupled Parabolic–Elliptic System

Umbrella module re-exporting Section 1 (*Well-posedness and stability of system*) of Alalabi and
Morris (2023, `arXiv:2309.00093v1`) in Lean under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* `Papers.arxiv_2309_00093.WellPosedness.Operators`: genuine $L^2$ and Sobolev spaces on
  $(0, 1)$ and $(0, T)$, Neumann cosine Hilbert basis `cosineBasis`, Neumann Laplacian
  `laplacianNeumann`, elliptic operator `ellipticOp` ($A^\gamma = \gamma I - \Delta$) and its
  bounded inverse `ellipticOpInv`, and coupled generator `coupledOp`.
* `Papers.arxiv_2309_00093.WellPosedness.Stability`: $C_0$-semigroup generation
  `coupledSemigroup`, spectral characterization `coupledOp_eigenvalue_iff` and
  `coupledOp_spectrum_eq`, repaired exponential stability criterion
  `coupledSemigroup_isUniformlyExponentiallyStable_iff_of_pos`, and counterexamples
  `cor2_counterexample_neg_coupling` / `cor2_counterexample_neg_gamma`.
* `Papers.arxiv_2309_00093.WellPosedness.BoundaryControl`: Salamon–Weiss input-to-state map
  `inputMap`, mild state `mildState`, and Dirichlet boundary observation `outputMap` for all four
  endpoint configurations (`ctrlAtOne obsAtOne : Bool`).
* `Papers.arxiv_2309_00093.WellPosedness.CoupledWellPosedness`: input-output kernel `ioKernel`,
  bounded causal input-output operator `ioMap`, and output-feedthrough cocycle law
  `output_mildState_shift`.
* `Papers.arxiv_2309_00093.WellPosedness.ClassicalSolutions`: $C^\infty$ boundary-lifting profile
  `liftProfileH2`, classical $H^2$ PDE solutions `classicalCoupledPDESolution`, and unified
  well-posedness `coupledSystem_wellPosed`.

## Main declarations

* `Papers.arxiv_2309_00093.L2Unit`, `H1Unit`, `H2Unit`, `L2Time`
* `Papers.arxiv_2309_00093.cosineBasis`, `neumannDomain`, `laplacianNeumann`, `ellipticOp`,
  `ellipticOpInv`, `coupledOp`, `coupledEigenvalue`
* `Papers.arxiv_2309_00093.coupledSemigroup`, `existsUnique_semigroup_coupledOp`,
  `coupledOp_eigenvalue_iff`, `coupledOp_spectrum_eq`,
  `coupledSemigroup_isUniformlyExponentiallyStable_iff`,
  `coupledSemigroup_isUniformlyExponentiallyStable_iff_of_pos`,
  `cor2_counterexample_neg_coupling`, `cor2_counterexample_neg_gamma`
* `Papers.arxiv_2309_00093.inputMap`, `mildState`, `outputMap`, `ioMap`,
  `classicalCoupledPDESolution`, `coupledSystem_wellPosed`

## Source correspondence

* `autosam.tex` (`arXiv:2309.00093v1`):
  * System `\eqref{1}`–`\eqref{4}`, `A^\gamma`, and `\eqref{10}`: `neumannDomain`, `ellipticOp`,
    `ellipticOpInv`, `coupledOp`.
  * Generation and boundary well-posedness: `coupledSemigroup`,
    `existsUnique_semigroup_coupledOp`, `classicalCoupledPDESolution`, `coupledSystem_wellPosed`.
  * Eigenvalue computation: `coupledEigenvalue`,
    `coupledOp_eigenvalue_iff`, `coupledOp_spectrum_eq`.
  * Uncontrolled stability criterion (`\label{Th2}`, `\eqref{16}`):
    `coupledSemigroup_isUniformlyExponentiallyStable_iff` (general spectral criterion),
    `coupledSemigroup_isUniformlyExponentiallyStable_iff_of_pos` (repaired under `0 < γ` and
    `0 ≤ α * β`), plus `cor2_counterexample_neg_coupling` and `cor2_counterexample_neg_gamma`.

## Formalization Notes

* `\label{Th2}` (Section 1, eq. `\eqref{16}` in `arXiv:2309.00093v1`): the source asserts under
  only the standing hypotheses $\rho, \alpha, \beta, \gamma \in \mathbb{R}$, $\alpha, \beta \neq 0$,
  and $\gamma \neq -(n\pi)^2$ that the uncontrolled system is exponentially stable if and only if
  $\rho > \alpha\beta / \gamma$ (i.e., $\lambda_0 < 0$), with decay rate bounded by
  $\rho - \alpha\beta / \gamma$. This fails both when $\gamma > 0$ with $\alpha\beta < 0$ (e.g.
  `ρ = -150, α = 1, β = -1000, γ = 1`, where $\lambda_0 = -850 < 0$ yet $\lambda_1 > 34 > 0$)
  and when $\gamma < 0$ with $\alpha\beta > 0$ (e.g. `ρ = 0, α = 1, β = 1, γ = -9.85`, where
  $\lambda_0 < 0$ yet $\lambda_1 > 2 > 0$). Under the additional assumptions $\gamma > 0$ and
  $\alpha\beta \ge 0$, $\lambda_0 = \max_n \lambda_n$ holds and the equivalence and decay-rate
  bound are valid.
-/

public section
