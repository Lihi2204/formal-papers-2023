# Pattern Reconstruction Through Generalized Eigenvectors on Defective Networks (`arXiv:2305.12930v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory, algorithms, and case-study verifications in Marie Dorchain, Riccardo Muolo, and Timoteo Carletti, *Pattern reconstruction through generalized eigenvectors on defective networks* (`arXiv:2305.12930v2`).

## Formalization Notes

1. **Formula for $B$ in the quadratic discriminant (Appendix A, `CarlettiEtAlV2.tex:321`)**:
   In `arXiv:2305.12930v2`, the auxiliary imaginary quantity $B$ in the discriminant $\Delta = (\mathrm{tr}(\mathbf{M}_j))^2 - 4\det(\mathbf{M}_j) = A + \mathrm{i} B$ is written in display line `321` as
   $$B = 2\,\Re\mathrm{tr}(\mathbf{M}_j)\,\Im\mathrm{tr}(\mathbf{M}_j) - 4\,\Re\det(\mathbf{M}_j),$$
   which has $\Re\det(\mathbf{M}_j)$ in place of $\Im\det(\mathbf{M}_j)$. The subsequent polynomial inequality $S_2(\Re\Lambda^{(j)})(\Im\Lambda^{(j)})^2 < -S_1(\Re\Lambda^{(j)})$ (`eq:S2S1`, lines `330–350`) is derived using the correct imaginary part
   $$B = 2\,\Re\mathrm{tr}(\mathbf{M}_j)\,\Im\mathrm{tr}(\mathbf{M}_j) - 4\,\Im\det(\mathbf{M}_j).$$
   In `InstabilityRegion.lean`, `discriminant_re_im` uses the exact imaginary part $B = 2\,\Re\mathrm{tr}(\mathbf{M}_j)\,\Im\mathrm{tr}(\mathbf{M}_j) - 4\,\Im\det(\mathbf{M}_j)$, and `complex_discriminant_B_counterexample` exhibits a concrete Brusselator parameter and complex Laplacian eigenvalue witness (`D_u = 1/5`, `D_v = 4/5`, `ζ = -4 + I`) where $(\mathrm{tr}(\mathbf{M})^2 - 4\det\mathbf{M}).\mathrm{im} \ne 2\,\Re\mathrm{tr}(\mathbf{M})\,\Im\mathrm{tr}(\mathbf{M}) - 4\,\Re\det(\mathbf{M})$.

2. **Note on the trace boundary $\Re\mathrm{tr}(\mathbf{M}(\zeta)) = 0$ (Appendix A, `CarlettiEtAlV2.tex:324–332`)**:
   Under the paper's standing assumptions for a stable homogeneous equilibrium ($\mathrm{tr}(\mathbf{J}_0) < 0$, $D_u, D_v > 0$) and non-positive-real Laplacian spectrum ($\Re\Lambda^{(j)} \le 0$), one always has $\Re\mathrm{tr}(\mathbf{M}(\zeta)) < 0$, so `exists_root_charpoly_re_pos_iff_of_trace_nonpos` shows that $\exists \mu,\ \Re\mu > 0$ is unconditionally equivalent to $S_2(\Re\zeta)(\Im\zeta)^2 < -S_1(\Re\zeta)$. At the algebraic boundary $\Re\mathrm{tr}(\mathbf{M}(\zeta)) = 0$ (outside the $\mathrm{tr}(\mathbf{J}_0) < 0, \Re\zeta \le 0$ regime), the polynomial condition specializes to $S_2(\Re\zeta)(\Im\zeta)^2 < 0$ whereas stability depends directly on $\Re\det(\mathbf{M}) < 0$; accordingly `exists_root_charpoly_re_pos_iff` explicitly states the equivalence away from $\Re\mathrm{tr}(\mathbf{M}) = 0$.

## Source & Attribution

- **Title**: *Pattern reconstruction through generalized eigenvectors on defective networks*
- **Author(s)**: Marie Dorchain, Riccardo Muolo, Timoteo Carletti
- **Copyright**: Copyright © 2023 Marie Dorchain, Riccardo Muolo, Timoteo Carletti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.12930 (`arXiv:2305.12930v2`); DOI: https://doi.org/10.1209/0295-5075/acfbad; Europhysics Letters, 2023, Volume 144(1), 11004
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem in `Papers/arxiv_2305_12930/` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using canonical shared carriers from `Mathlib` and `PaperLib` (`Matrix`, `Matrix.kronecker`, `Matrix.charpoly`, `Submodule.starProjection`, `Polynomial`, `Matrix.outLaplacian`, `Matrix.sylvesterEquivOfIsCoprimeCharpoly`).

**Mathematical scope vs. numerical simulations**: All analytical results in the main text and Appendices A–C (directed-network Turing linearization, Kronecker–Jordan similarity decoupling, characteristic polynomial of Jordan-block Turing operators, stability of the degenerate $0$-eigenvalue block, cascaded Jordan-chain ODE solutions, Brusselator equilibrium/Jacobian stability, complex dispersion polynomial instability characterization $S_2(\Re\Lambda)(\Im\Lambda)^2 < -S_1(\Re\Lambda)$, normal-equation least-squares orthogonal projection and $L^2$ monotonicity, real-imaginary splitting of non-real eigenvectors, weighted $L^1$ reconstruction error, time-average commutation, prescribed-spectrum defective directed network generation with folding-fan motifs, and both block gluing constructions) are formalized in full generality. Numerical Runge–Kutta ODE trajectories, random Erdős–Rényi network samples, and plotted simulation errors from the numerical case studies are outside formal deductive scope, while the exact benchmark parameter instability check at $b = 3.92, c = 3, D_u = 0.2, D_v = 0.8, \Lambda = -4$ and concrete defective network instantiations (e.g., the 7-node $(1, 2, 3, 1)$ construction) are formally verified.

## Module Map

| Module | Paper Coverage | Main Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2305_12930` | Root umbrella | Re-exports all five formalization modules |
| `Papers.arxiv_2305_12930.Linearization` | Main text (`eq:model`–`eq:lincompactJordanjmj`) | Directed Laplacian (`directedLaplacian_eq_neg_outLaplacian`), reaction–diffusion RHS, Kronecker linearization (`hasDerivAt_reactionDiffusion_linearization`), Jordan block similarity decoupling (`kronecker_jordan_conj`, `turingOperator_blockDiagonal`), characteristic polynomial identity `charpoly_turingOperator_lowerJordanBlock`, zero-block stability `charpoly_turingOperator_zero_block`, and cascaded Jordan ODE solutions `hasDerivAt_jordanChainMode` |
| `Papers.arxiv_2305_12930.InstabilityRegion` | Case study & Appendix A (`eq:bxl`, `sec:instreg`, `eq:S2S1`) | Brusselator unique equilibrium `brusselator_equilibrium_iff`, Jacobian stability `brusselator_homogeneous_stable_iff`, complex dispersion discriminant `discriminant_re_im`, polynomial instability characterization `exists_root_charpoly_re_pos_iff_of_trace_nonpos`, and benchmark verification `brusselator_benchmark_unstable_at_neg_four` |
| `Papers.arxiv_2305_12930.PatternReconstruction` | Reconstruction & Appendices B, D (`sec:recontr`, `eq:projVp`, `eq:werrordef`) | Gram matrix positive definiteness `gramMatrix_posDef`, orthogonal residual & `Submodule.starProjection` bridge (`patternProjection_eq_starProjection`), $L^2$ optimality and monotonicity (`patternProjection_minimizes_l2`, `patternProjection_monotone_l2`), complex mode splitting (`complexModeRealBasis_linearIndependent_of_nonreal_eigenvec`), weighted error `weightedReconstructionError`, and time-average commutation `reconstructedPattern_timeAveragePattern` |
| `Papers.arxiv_2305_12930.DefectiveNetworkConstruction` | Appendix C (`eq:dirdefnet`, `eq:Bj`–`eq:Ldiag`, `fig:figuremi`) | Parameterized Jordan block similarity `paramJordanBlock_similar_standard`, explicit shear $\mathbf{S}\mathbf{J}_L\mathbf{S}^{-1}$ construction `constructedLaplacian`, spectrum `charpoly_constructedLaplacian`, row-sum zero `constructedLaplacian_mulVec_one`, non-negative network realization `constructedAdjacency_realizes_spectrum`, root out-star and block folding-fan chains |
| `Papers.arxiv_2305_12930.NetworkGluing` | Appendix C (`fig:figureblocks2`, `fig:figureblocks`) | Non-root gluing multiplicity increase (`charpoly_X_sq_dvd_of_two_zero_rows`), leader-to-leader gluing Laplacian `directedLaplacian_leaderGlueAdjacency`, shifted leader charpoly `charpoly_hatLeaderLaplacian`, block diagonal similarity via `Matrix.sylvesterEquivOfIsCoprimeCharpoly`, and concrete benchmark instantiations |
