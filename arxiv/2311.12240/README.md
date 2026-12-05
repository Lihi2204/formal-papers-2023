# Sturm--Liouville Systems for the Survival Probability in First-Passage Time Problems

Lean 4 formalization of M. Dahlenburg and G. Pagnini, *"Sturm--Liouville systems for the survival
probability in first-passage time problems"* (`arXiv:2311.12240v1`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Sturm-Liouville systems for the survival probability in first-passage time problems*
- **Author(s)**: M. Dahlenburg, G. Pagnini
- **Copyright**: Copyright © 2023 M. Dahlenburg, G. Pagnini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.12240 (`arXiv:2311.12240v1`); DOI: https://doi.org/10.1098/rspa.2023.0485; Proc. R. Soc. A 479 (2023) 20230485
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

The formalization covers all definitions, derivations, and explicit examples in Sections 1–4 of
`arXiv:2311.12240v1` under standard Lean axioms:

1. **Discrete-Time Survival Probabilities & Sparre Andersen Theorem (`SparreAndersen.lean`)**:
   Defines the half-line survival probability $\phi_n(a)$ and the Wiener--Hopf step operator,
   proves the Chapman--Kolmogorov / Wiener--Hopf recursion $\phi_{n+1}(\xi) = \int_0^\infty
   k(z-\xi)\phi_n(z)\,dz$ for random walks with jump density $k$, proves the exact Sparre
   Andersen identity $\phi_n(0) = 2^{-2n}\binom{2n}{n}$ and its Stirling asymptotic
   $\sqrt{n\pi}\,\phi_n(0) \to 1$ for symmetric continuous i.i.d. increments, and proves
   Spitzer's ratio-limit identities.
2. **Associated Sturm--Liouville System (`SturmLiouville.lean`)**:
   Formalizes symmetric kernels $k(z,\xi) = \kappa(|z-\xi|)$, the off-diagonal derivative
   formula $k'_z(z,\xi) = \operatorname{sgn}(z-\xi)\kappa'(|z-\xi|)$, the diagonal jump
   discontinuity $k'_z(\xi^+,\xi) - k'_z(\xi^-,\xi) = -1/p(\xi)$, elimination of $q(z)$ in the
   Sturm--Liouville system, Green's identity across the jump at $z=\xi$, and the equivalence
   between the Wiener--Hopf integral equation and the Lagrange boundary condition
   $[p(z)(k(z,\xi)\phi'_{n+1}(z) - \phi_{n+1}(z)k'_z(z,\xi))]_0^\infty = 0$.
3. **Discrete-Time Exponential Jump Example (`DiscreteTimeExample.lean`)**:
   Specializes to the normalized Laplace kernel $k(x) = \frac{1}{2}e^{-|x|}$ ($p(z) = 1$,
   $q(z) = -1$), derives the generating function $\overline{\phi}_+(\xi, u) =
   \frac{\sqrt{1-u}-1}{1-u}e^{-\sqrt{1-u}\,\xi} + \frac{1}{1-u}$ both via three-pole residue
   inversion with boundedness at infinity and via the Sturm--Liouville ODE and Laplace transform,
   and verifies directly that $\overline{\phi}_+$ solves the Fredholm/Wiener--Hopf equation.
4. **Continuous-Time Random Walk (CTRW) Example (`ContinuousTimeExample.lean`)**:
   Formalizes the waiting-time survival function $\Psi(t) = 1 - \int_0^t \psi(\tau)\,d\tau$ and
   $s\widetilde{\Psi}(s) = 1 - \widetilde{\psi}(s)$, the Fourier-space CTRW Wiener--Hopf
   equation and three-pole residue inversion for $k(x) = \frac{1}{2}e^{-|x|}$, the continuous-time
   Sparre Andersen limit $\widetilde{\Lambda}_+(0,s) = 1/\sqrt{s(1+s)} \sim 1/\sqrt{s}$ (and its
   extension to general finite-mean waiting-time densities), the closed-form Markovian survival
   Laplace transform $\widetilde{\Lambda}_+(\xi, s)$, agreement with the Kou--Wang first-passage
   formula, direct verification of the CTRW Wiener--Hopf integral equation, and the CTRW
   Sturm--Liouville differential equation and double Laplace transform.

## Module Map

| Module | Source Section | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2311_12240/SparreAndersen.lean` | Section 1 | `halfLineSurvivalProb`, `wienerHopfStep`, `halfLineSurvivalProb_succ_eq_wienerHopfStep`, `sparreAndersen_exact`, `sparreAndersen_asymptotic`, `tendsto_sqrt_pi_mul_of_ratio_tendsto`, `integral_kernel_mul_limit_eq` |
| `Papers/arxiv_2311_12240/SturmLiouville.lean` | Section 2 | `symmKernel`, `HasKernelDerivJump`, `symmKernel_hasKernelDerivJump`, `sturmLiouvilleOp`, `lagrangeBoundaryForm`, `sturmLiouville_elim_potential`, `integral_kernel_mul_sturmLiouvilleOp_eq`, `wienerHopf_iff_boundaryCond` |
| `Papers/arxiv_2311_12240/DiscreteTimeExample.lean` | Section 3 | `expKernel`, `integral_expKernel`, `expKernel_hasKernelDerivJump`, `expKernel_sturmLiouvilleOp_eq_zero`, `dtrwGenFun`, `dtrw_bounded_determines_const`, `dtrwGenFunSol`, `dtrwGenFunSol_solves_wienerHopf`, `dtrwGenFunSol_ode`, `laplace_dtrw_ode_eq`, `laplace_dtrwGenFunSol_eq` |
| `Papers/arxiv_2311_12240/ContinuousTimeExample.lean` | Section 4 | `waitingSurvival`, `laplace_waitingSurvival_eq`, `fourier_expKernel`, `ctrw_wienerHopf_fourier_algebra`, `ctrw_residue_inversion_eq`, `ctrw_markov_origin_laplace`, `tendsto_sqrt_mul_ctrw_origin_general`, `ctrw_markov_neg_origin_eq`, `ctrwMarkovLaplaceSol`, `ctrwMarkovLaplaceSol_solves_wienerHopf`, `kouWang_laplace_eq`, `ctrw_sturmLiouville_general`, `ctrwMarkovLaplaceSol_ode`, `doubleLaplace_ctrwMarkovLaplaceSol_eq` |
| `Papers/arxiv_2311_12240.lean` | Umbrella export | Re-exports all modules above |

## Formalization Notes

All mathematical statements, algebraic identities, boundary conditions, and integral/Laplace
transform derivations in M. Dahlenburg and G. Pagnini, *"Sturm--Liouville systems for the
survival probability in first-passage time problems"*, `arXiv:2311.12240v1`, hold as stated
under standard regularity and integrability assumptions.
