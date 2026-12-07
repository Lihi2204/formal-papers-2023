# Terahertz Multiple Access: A Deep Reinforcement Learning Controlled Multihop IRS Topology (`arXiv:2303.09476v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical system model, analytical derivations, linear-algebraic
phase-alignment analysis, sum-rate upper bound, and complexity comparisons from `arXiv:2303.09476v1`
inside `namespace Papers.arxiv_2303_09476`, verified with zero `sorry`s under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Terahertz Multiple Access: A Deep Reinforcement Learning Controlled Multihop IRS Topology*
- **Author(s)**: Muhammad Shehab, Abdullateef Almohamad, Mohamed Elsayed, Ahmed Badawy, Tamer Khattab, Nizar Zorba, Mazen Hasna, Daniele Trinchero
- **Copyright**: Copyright © 2023 Muhammad Shehab, Abdullateef Almohamad, Mohamed Elsayed, Ahmed Badawy, Tamer Khattab, Nizar Zorba, Mazen Hasna, Daniele Trinchero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.09476 (`arXiv:2303.09476v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, propositions, analytical upper bounds,
  linear-system solvability and pseudoinverse analyses, block-solution reductions, DDPG
  formulations, and computational complexity theorems in Sections II–V and Appendix I of
  `main.tex` (`arXiv:2303.09476v1`). Section VI consists of
  Monte-Carlo/PyTorch simulation plots (whose numerical complexity parameters are verified in
  `DDPGAndComplexity.lean`), and Section VII is a prose conclusion.
- **Statement discrepancies**: Minor statement discrepancies in the Section III-C pseudoinverse
  display (`main.tex:638`, singular normal matrix $\mathbf{A}^T \mathbf{A}$ in
  $(\mathbf{A}^T \mathbf{A})^{-1} \mathbf{A}^T$) and the block multiplicity factor in the
  block-solution received-power expression are documented and repaired in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2303_09476/Defs.lean) | Phase-shift matrices, Rician/spatial-correlation channels, gains, FSPL, received power, $\mathrm{SINR}$, and sum rate |
| [ReceivedPower.lean](Papers/arxiv_2303_09476/ReceivedPower.lean) | FSPL and per-RU power factorizations, Appendix I expansion, Proposition I, coherent power bound, and alignment optimality |
| [PhaseLinearSystem.lean](Papers/arxiv_2303_09476/PhaseLinearSystem.lean) | Bipartite phase-alignment matrix kernel/rank/consistency, normal-matrix singularity disproof and Moore–Penrose repair, block reduction |
| [SumRateUpperBound.lean](Papers/arxiv_2303_09476/SumRateUpperBound.lean) | Interference-free upper bound $R_{\mathrm{sum}}^U$, strictness under interference, single-user alignment tightness, two-user witness |
| [DDPGAndComplexity.lean](Papers/arxiv_2303_09476/DDPGAndComplexity.lean) | DDPG state/action/Bellman/policy-gradient/soft-update contraction and DRL vs. block vs. pseudoinverse vs. exhaustive-search complexity |

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex`
(`arXiv:2303.09476v1`).

### 1. Singular Normal Matrix in Section III-C Pseudoinverse Display (`main.tex:638`)

- **Compiled claim**: For the $(M \times N) \times (M + N)$ bipartite phase-alignment matrix
  $\mathbf{A}$ representing $\eta_m + \psi_n = c_{mn}$, the pseudoinverse display at `main.tex:638`
  writes $\mathbf{A}^+ = (\mathbf{A}^T \mathbf{A})^{-1} \mathbf{A}^T$.
- **Discrepancy**: Because shifting all $\mathrm{IRS}_1$ phases by $+1$ and all $\mathrm{IRS}_2$
  phases by $-1$ cancels identically in $\eta_m + \psi_n$, the nonzero vector
  $v = (+1,\dots,+1,-1,\dots,-1)$ satisfies $\mathbf{A} v = 0$ and hence
  $\mathbf{A}^T \mathbf{A} v = 0$. Therefore $\mathbf{A}^T \mathbf{A}$ is singular for every
  $M \ge 1$ or $N \ge 1$ (in particular all $M \ge 1, N \ge 1$), and $(\mathbf{A}^T \mathbf{A})^{-1}$
  does not exist.
- **Verification & repair**:
  - `Papers.arxiv_2303_09476.normalMatrix_not_isUnit` and
    `Papers.arxiv_2303_09476.normalMatrix_det_eq_zero` prove $\neg\mathrm{IsUnit}(\mathbf{A}^T \mathbf{A})$
    and $\det(\mathbf{A}^T \mathbf{A}) = 0$ for all $M \ge 1$ or $N \ge 1$.
  - `Papers.arxiv_2303_09476.phaseSystemPseudoInverse` replaces the invalid normal-equation
    inverse with the Hilbert-space Moore–Penrose pseudoinverse, and
    `Papers.arxiv_2303_09476.phaseSystemLeastSquares_isUniqueMinNorm` proves that
    $\mathbf{A}^+ \mathbf{C}$ is the unique minimum-norm least-squares solution minimizing
    $\|\mathbf{A} \mathbf{\Theta} - \mathbf{C}\|_2$.

### 2. Block-Solution Multiplicity and Block-Size Indexing (`main.tex:648, 653, 656, 670, 887`)

- **Compiled claim**: The block-solution received power display (`main.tex:652-654`) rewrites the
  received power as a double sum over $V = M / N_{\mathrm{blk}}$ and $W = N / N_{\mathrm{blk}}$
  block indices without an explicit block-size factor; `main.tex:648` refers to $N_{\mathrm{blk}}$
  as the number of blocks whereas `main.tex:656` and `main.tex:887` compute $V = M / N_{\mathrm{blk}}$
  and $W = N / N_{\mathrm{blk}}$ (treating $N_{\mathrm{blk}}$ as block size; in `main.tex:900, 907`,
  $M = N = 64$ with $N_{\mathrm{blk}} = 6$ is non-divisible, so `blockSolutionComplexity` is
  formalized in `ℝ` without integer floor truncation).
- **Verification & repair**: `Papers.arxiv_2303_09476.receivedPowerPolar_block_collapse` proves
  that when channels and IRS phase shifts are constant across blocks of sizes $(b_1, b_2)$, the
  exact $M \times N$ polar received power equals $(b_1 b_2)^2$ times the $V \times W$
  block-representative received power.

### 3. Minor Notational and Display Discrepancies

- **Displayed binary matrix (`main.tex:562-568`)**: The display prints a block-identity form
  $[I \mid I]$ rather than the $(M \times N) \times (M + N)$ bipartite incidence matrix matching the
  phase-alignment system (`main.tex:538-600`). Formalized directly from the phase-alignment
  equations (`main.tex:538-548`) as `Papers.arxiv_2303_09476.phaseSystemMatrix`.
- **SINR denominator (`main.tex:468`)**: The interference sum in eq. `(16)` prints
  $P^k_{Rx}$ rather than $P^i_{Rx}$; the authors correct this in eq. `(23)` (`main.tex:519`).
- **Link phase sign in RHS display (`main.tex:545-547, 587-599`)**: The RHS displays
  $+\Omega_{3,n}$ whereas the phase-alignment equation (`main.tex:539`) has $+\Omega_3$ on the LHS
  (i.e., $-\Omega_3$ on the RHS).
- **Antenna pattern square (`main.tex:353` vs. `main.tex:362`)**: Eq. `(7)` omits the square on
  $J_1(\cdot)/\sin(o)$ needed to match the squared boresight peak gain in eq. `(8)` (the limit as
  $o \to 0$ of eq. `(7)` as written is $2 e_\varkappa \pi D_\varkappa / \lambda$ rather than
  $e_\varkappa (\pi D_\varkappa / \lambda)^2$). Both `Papers.arxiv_2303_09476.parabolicAntennaGain`
  (literal off-boresight expression) and `Papers.arxiv_2303_09476.parabolicAntennaGainSq`
  (repaired squared pattern) are formalized.
- **Spatial correlation exponent (`main.tex:332`)**: Eq. `(6)` prints
  $\rho^{|m-n|} e^{|m-n|\theta_{i,2}}$ without the imaginary unit $j$; both
  `Papers.arxiv_2303_09476.expSpatialCorrMatrix` and
  `Papers.arxiv_2303_09476.expSpatialCorrMatrixComplex` are formalized.
- **Appendix I intermediate display typos (`main.tex:1406, 1414, 1427`)**: Lines `1406` and
  `1414` print an extraneous outer $\sum_{m=1}^M$ inside the $1 \times M$ vector bracket, and line
  `1427` nests $e^{-j\eta_m}, e^{-j\phi_{mn}}, e^{-j\psi_n}$ inside the exponent (corrected by line
  `1429`). Proposition I (`main.tex:683-689`) holds as stated (`Papers.arxiv_2303_09476.proposition_I`).
