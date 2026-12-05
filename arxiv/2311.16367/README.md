# Regularized Reduced Order Lippmann-Schwinger-Lanczos Method for Inverse Scattering Problems in the Frequency Domain

Formalization in Lean 4 of the mathematical theory, reduced-order model identities, and inverse
scattering equations in Justin Baker, Elena Cherkaev, Vladimir Druskin, Shari Moskow, and Mikhail
Zaslavsky, *Regularized Reduced Order Lippmann-Schwinger-Lanczos Method for Inverse Scattering
Problems in the Frequency Domain* (`arXiv:2311.16367v1`, 2023), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies and formalization observations identified in
`arXiv:2311.16367v1` relative to the formal development in `Papers/arxiv_2311_16367/`.

### 1. Spurious $+\langle U_i, U_j \rangle$ Term in the Helmholtz Stiffness Matrix (Section 7, Equation (44))

- **Location**: `arXiv:2311.16367v1`, Section 7, Equation (44).
- **Statement in source**: For the Helmholtz problem
  $-\Delta u^{(r)} + \lambda n u^{(r)} = g^{(r)}$ with $\partial_\nu u^{(r)}|_{\partial\Omega} = 0$
  (Equation (43)), Equation (44) writes the Galerkin stiffness and mass blocks as
  $S_{ij} = \langle \nabla U_i, \nabla U_j \rangle + \langle U_i, U_j \rangle$ and
  $M_{ij} = \langle n U_i, U_j \rangle$.
- **Note**: The weak variational form of $-\Delta u + \lambda n u = g$ splits into the
  $\lambda$-independent Dirichlet stiffness form $\langle \nabla v, \nabla u \rangle_\Omega$ and
  the $\lambda$-weighted mass form $\lambda \langle n v, u \rangle_\Omega$, with no zero-order
  $\langle v, u \rangle_\Omega$ term. Retaining $+\langle U_i, U_j \rangle$ breaks the fundamental
  Galerkin pencil identity $S_{ij} + \lambda_j M_{ij} = F(\lambda_i)$ and disagrees with the
  data-driven stiffness matrix `mimoDataStiffMatrix`.
- **Counterexample and formalization**:
  - `Papers.arxiv_2311_16367.helmholtz_printed_stiff_counterexample` and
    `Papers.arxiv_2311_16367.helmholtz_printed_stiff_counterexample_nonunit`
    (`Papers/arxiv_2311_16367/HelmholtzLsl.lean`) verify on the open unit square
    $\Omega = (0, 1)^2 \subset \mathbb{R}^2$ (for $(n \equiv 1, g \equiv 1)$ off-diagonal and
    $(n \equiv 2, g \equiv 3)$ diagonal) that all hypotheses of Equation (43) hold while
    `helmholtzPrintedBlockStiff` fails both $S_{ij} + \lambda_j M_{ij} = F(\lambda_i)$ and
    equality with `mimoDataStiffMatrix`.
  - `Papers.arxiv_2311_16367.helmholtzBlockStiff` omits the spurious $+\langle U_i, U_j \rangle$
    term and recovers all divided-difference, derivative, and Proposition 3.1 interpolation
    identities (`helmholtzBlockStiff_eq_mimoDataStiffMatrix`, `helmholtz_rom_transfer_eq`).

### 2. Coefficient in the Cosine Three-Term Recurrence (Section 4, Equation (21))

- **Location**: `arXiv:2311.16367v1`, Section 4, Equation (21).
- **Statement in source**: The source states that since the solution to the wave ROM
  $S d(t) + M d_{tt}(t) = 0$ (Equation (20)) is a cosine, $d(\tau i)$ satisfies the second-order
  finite-difference scheme $d[\tau(i+1)] = (2I - \tau A) d[\tau i] - d[\tau(i-1)]$ with
  $A = M^{-1} S$ (note also the typographical index bound $i = i, \dots, m - 1$).
- **Note**: For the continuous cosine wave-ROM propagator
  $d(t) = M^{-1/2} \cos(t (M^{-1/2} S M^{-1/2})^{1/2}) M^{1/2} (M^{-1} b)$, the exact three-term
  Chebyshev recurrence uses $2 \cos(\tau (M^{-1/2} S M^{-1/2})^{1/2})$ in place of $2I - \tau A$
  (and for a second-order centered time discretization with step $\tau$, the step matrix is
  $2I - \tau^2 A$ rather than $2I - \tau A$).
- **Lean counterexample & exact formulations**:
  - `Papers.arxiv_2311_16367.cosine_fd_printed_coeff_counterexample`
    (`Papers/arxiv_2311_16367/TimeSnapshots.lean`) gives a 1D witness ($M = S = I_1$, $\tau = 1$)
    showing $2\cos(1) \ne 2 - 1$ and that the first exact cosine step differs from the printed
    scheme `fdTimeStep`.
  - Both formulations are formalized faithfully and proved to generate the Krylov subspace
    $\mathcal{K}_{k+1}(M^{-1} S, M^{-1} b)$: `span_fdTimeStep_eq_krylovSubspace` for the discrete
    leapfrog scheme (`fdTimeStep`) and `waveRomCosineSol_three_term` /
    `span_waveRomCosineSol_eq_krylovSubspace` for the continuous cosine propagator
    (`waveRomCosineSol`).

### 3. Weighted Mass Inner Product in the Helmholtz Lippmann-Schwinger-Lanczos Step (Section 7, Equation (45))

- **Location**: `arXiv:2311.16367v1`, Section 7, Equations (44)–(45).
- **Observation**: In the Helmholtz LSL algorithm, the data-driven internal snapshot reconstruction
  $\mathbf{U}$ uses Lanczos orthogonalization in the unknown $n$-weighted mass inner product
  $\langle n U_i, U_j \rangle_\Omega$ (Equation (44)), whereas the background basis $Q_0$ uses the
  unweighted inner product $\langle U_i^0, U_j^0 \rangle_\Omega$ ($n_0 \equiv 1$). As noted by the
  authors in Section 7, this inner-product mismatch introduces larger internal snapshot
  approximation error than in the Schrödinger setting.
- **Formalization**: `Papers.arxiv_2311_16367.helmholtz_lippmann_schwinger` and
  `Papers.arxiv_2311_16367.helmholtzLslForward_exact`
  (`Papers/arxiv_2311_16367/HelmholtzLsl.lean`) prove the exact $\lambda$-prefactored Helmholtz
  Lippmann-Schwinger identity (Equation (45)) and exact reproduction of the transfer-matrix
  difference when the reconstructed internal snapshots coincide with the true perturbed solutions.

## Source & Attribution

- **Title**: *Regularized Reduced Order Lippman-Schwinger-Lanczos Method for Inverse Scattering Problems in the Frequency Domain*
- **Author(s)**: Justin Baker, Elena Cherkaev, Vladimir Druskin, Shari Moskow, Mikhail Zaslavsky
- **Copyright**: Copyright © 2023 Justin Baker, Elena Cherkaev, Vladimir Druskin, Shari Moskow, Mikhail Zaslavsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.16367 (`arXiv:2311.16367v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Content

All mathematical definitions, reduced-order model constructions, Proposition 3.1 (for both SISO and
MIMO formulations), time-snapshot Krylov/Gram-Schmidt equivalences, Gramian truncation
regularization, breakdown-free $\tilde{M}$-Lanczos reduction, polar-decomposition block-Lanczos
initialization, Lippmann-Schwinger integral identities, and Helmholtz extensions (Sections 2–7 of
`arXiv:2311.16367v1`) are formalized in `namespace Papers.arxiv_2311_16367` under standard Lean
axioms.

Section 8 reports numerical finite-difference experiments and diagnostic figures for illustrative
Gaussian perturbations; those empirical numerical runs and figures are outside the scope of formal
mathematical theorem proving. Furthermore, statements in Sections 3–7 expressing informal
data-driven approximation heuristics (such as $V Q \approx V_0 Q_0$ and the causality discussion for
$w \approx \delta(x - t) + \eth(x, t)$) are formalized via the exact algebraic, spectral, ODE, and
subspace-projection identities from which those approximations arise, together with the exact
reproduction theorems when the subspace alignment holds.

## Module Overview

- `Papers.arxiv_2311_16367.SisoRom` (`Papers/arxiv_2311_16367/SisoRom.lean`):
  1D Neumann Schrödinger operator $\mathcal{L} = -\frac{d^2}{dx^2} + p$, Galerkin mass/stiffness
  matrices, divided-difference and derivative data formulas (Equations (7)–(9)), Proposition 3.1
  including Hermite derivative interpolation, $M$-Lanczos ROM transfer formulas
  (Equations (10)–(12)), and exact/differentiated SISO Lippmann-Schwinger equations
  (Equations (15) and (17)–(19)).
- `Papers.arxiv_2311_16367.TimeSnapshots` (`Papers/arxiv_2311_16367/TimeSnapshots.lean`):
  Second-order leapfrog finite-difference scheme (Equation (21)), exact spectral cosine wave-ROM
  propagator solving $M d''(t) + S d(t) = 0$ (Equation (20)), Chebyshev polynomial representation
  and three-term recurrence, non-aliased Krylov subspace equivalence, a concrete 1D witness
  comparing the exact cosine step with $2I - \tau A$, and equivalence of $M$-Lanczos with sequential
  $M$-Gram-Schmidt orthogonalization.
- `Papers.arxiv_2311_16367.RegularizedLsl` (`Papers/arxiv_2311_16367/RegularizedLsl.lean`):
  Gramian eigenvector truncation (Equation (22)), diagonalization and strict positive definiteness
  of $\tilde{M} = Z^\top M Z$, spectral isomorphism of $\tilde{M}$-symmetric Lanczos with real
  symmetric Lanczos on $\tilde{M}^{-1/2}\tilde{S}\tilde{M}^{-1/2}$, Householder-based breakdown-free
  existence, exact subspace snapshot recovery (Equation (29)), and the $l$-dimensional regularized
  LSL forward system (Equations (31)–(32) and Remark 5.1).
- `Papers.arxiv_2311_16367.MimoLsl` (`Papers/arxiv_2311_16367/MimoLsl.lean`):
  Multidimensional weak variational Neumann Schrödinger problem on $\Omega \subset \mathbb{R}^d$
  (Equation (33)), MIMO transfer-matrix symmetry, $mK \times mK$ block Galerkin data-driven matrices
  (Equation (36)), MIMO Proposition 3.1, truncated MIMO ROM (Equation (37)), polar-decomposition
  initial block $q_1 = \tilde{M}^{-1}\tilde{B}(\tilde{B}^\top \tilde{M}^{-1} \tilde{B})^{-1/2}$
  with $\tilde{M}$-orthonormality, block-Lanczos transfer identity, data-generated snapshots
  (Equation (40)), and exact MIMO Lippmann-Schwinger equation (Equations (41)–(42)).
- `Papers.arxiv_2311_16367.HelmholtzLsl` (`Papers/arxiv_2311_16367/HelmholtzLsl.lean`):
  Variable-coefficient weak Neumann Helmholtz / diffusive Maxwell problem (Equation (43)), repaired
  Galerkin stiffness matrix $S_{ij} = \langle \nabla U_i, \nabla U_j \rangle_\Omega$ and
  $n$-weighted mass matrix $M_{ij} = \langle n U_i, U_j \rangle_\Omega$, counterexamples to the
  printed $+\langle U_i, U_j \rangle$ term in Equation (44), and the $\lambda$-prefactored
  Helmholtz Lippmann-Schwinger equation (Equation (45)).
