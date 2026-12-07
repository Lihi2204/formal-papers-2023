# Formalization of `arXiv:2308.15375v1` (Coale & Anistratov, 2024)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Reduced-Order Model for Nonlinear Radiative Transfer Problems Based on Moment Equations and POD-Petrov-Galerkin Projection of the Normalized Boltzmann Transport Equation*
- **Author(s)**: Joseph M. Coale, Dmitriy Y. Anistratov
- **Copyright**: Copyright © 2023 Joseph M. Coale, Dmitriy Y. Anistratov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.15375 (`arXiv:2308.15375v1`); DOI: https://doi.org/10.1016/j.jcp.2024.113044; Journal of Computational Physics v. 509, 113044 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations compile cleanly in Lean 4 (`v4.36.0`) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero `sorry`, and zero external axiomatized theorems.

This formalization covers all analytical definitions, multilevel moment derivations, spatial/temporal discretizations (polygonal and 2D rectangular SCB, opacity-scaled NBTE, and 2D FV LOQD), weighted POD and Petrov–Galerkin projection optimality theory, multi-cell conforming well-posedness, independent-grid $\mathbf{\Phi}$ coupling, Algorithms 1–3, and Appendix A (Sections 2–8 and Appendix A), together with analytical diagnostic laws and inequalities for the Fleck–Cummings test (Section 9.1 and Sections 9.3–9.5) in `jmc-dya-nbte-podpg-Arxiv.tex` (`arXiv:2308.15375v1`), as well as non-degenerate intended-domain solution witnesses in every major phase-space regime. Empirical floating-point PDE simulations producing the numerical data plots and tables in Section 9 (Figures 2–13 and Table 2) are outside the deductive mathematical theorems formalized here; their governing equations, norms, saturation triangle decompositions, breakout time properties, frequency grid (Table 1), $10 \times 10$ spatial mesh, rank-selection monotonicity, and spectral-density conservation identities are proved symbolically.

## Formalization Notes

Three minor mathematical statement discrepancies in `jmc-dya-nbte-podpg-Arxiv.tex` (`arXiv:2308.15375v1`) are resolved via explicit counterexamples and repaired formulations (all remaining results and downstream proofs hold cleanly):

1. **Inverted Weight Exponents in Weighted Snapshot POD (Eqs. (80) and (82), Algorithm 3, `jmc-dya-nbte-podpg-Arxiv.tex:941,957,1374,1378`, `arXiv:2308.15375v1`)**:
   The text prints $\hat{\mathbf{A}} = \mathbf{W}^{-1/2} \mathbf{A} \mathbf{H}^{-1/2}$ and $\boldsymbol{u}_\ell = \mathbf{W}^{1/2} \hat{\boldsymbol{u}}_\ell$. For non-uniform positive weights, these inverted exponents give $\mathbf{U}^\top \mathbf{W} \mathbf{U} = \hat{\mathbf{U}}^\top \mathbf{W}^2 \hat{\mathbf{U}} \neq \mathbf{I}_r$ and fail time-weighted $\mathbf{W}$-norm snapshot optimality, as witnessed by `Papers.arxiv_2308_15375.erratum1_inverted_pod_not_orthonormal_and_suboptimal` (`WeightedPod.lean`, with $\mathbf{W} = \mathrm{diag}(1,1,16,16)$). Following Volkwein (2013) as cited in the paper, `weightedSnapshotMatrix` ($\hat{\mathbf{A}} = \mathbf{W}^{1/2}\mathbf{A}\mathbf{H}^{1/2}$) and `podBasisMatrix` ($\boldsymbol{u}_\ell = \mathbf{W}^{-1/2}\hat{\boldsymbol{u}}_\ell$) satisfy $\mathbf{W}$-orthonormality (`isQOrthonormal_podBasisMatrix`) and minimal time-weighted $\mathbf{W}$-norm snapshot error (`podSnapshotOptimality`).
2. **Strict Convexity of $\|\cdot\|_W$ vs. $\|\cdot\|_W^2$ (Appendix A, Lemma 1, `jmc-dya-nbte-podpg-Arxiv.tex:1716-1731`, `arXiv:2308.15375v1`)**:
   Lemma 1 states that the norm $\|\cdot\|_W$ is strictly convex when $\mathbf{W}$ is SPD, whereas its proof computes the Hessian $2\mathbf{W}$ of the squared norm $f(\boldsymbol{x}) = \|\boldsymbol{x}\|_W^2$. Because $\|\cdot\|_W$ is positively homogeneous of degree $1$, it is affine on positive rays and therefore convex rather than strictly convex on any nonempty phase space (`Papers.arxiv_2308_15375.not_strictConvexOn_qNorm` and `Papers.arxiv_2308_15375.erratum2_scbWeight_qNorm_not_strictConvexOn` in `WeightedPod.lean`). The squared norm $\|\cdot\|_W^2$ is strictly convex (`strictConvexOn_qNormSq_of_posDef`), $\|\cdot\|_W$ is convex (`convexOn_qNorm_of_posSemidef`) and strictly convex on the closed unit ball (`strictConvex_closedUnitBall_qNorm_of_posDef`), and Appendix A, Theorem 1 relies solely on $\|\cdot\|_W^2$ (`PetrovGalerkin.lean`).
3. **Constant Coefficient Index $\lambda_k^n$ in POD Closure Expansions (Eqs. (98)–(99), `jmc-dya-nbte-podpg-Arxiv.tex:1187,1190`, `arXiv:2308.15375v1`)**:
   Equations (98) and (99) print the fixed scalar $\lambda_k^n$ inside $\sum_{\ell=1}^k \lambda_k^n \boldsymbol{\mathfrak{h}}_\ell$ and $\sum_{\ell=1}^k \lambda_k^n \boldsymbol{b}_\ell$. When $\lambda_1^n, \dots, \lambda_k^n$ are not all equal, this differs from $\mathcal{H}_h(\mathbf{U}_k\boldsymbol{\Lambda}^n)$ and $\mathcal{B}_h(\mathbf{U}_k\boldsymbol{\Lambda}^n)$ (`Papers.arxiv_2308_15375.erratum3_constCoeff_podClosure_ne_exactMoment` in `ROMCoupling.lean`). Using the summation index $\lambda_\ell^n$ in `podEddingtonExpansion` and `podBoundaryExpansion` gives exact agreement with $\mathcal{H}_h(\mathbf{U}_k \boldsymbol{\Lambda}^n)$ and $\mathcal{B}_h(\mathbf{U}_k \boldsymbol{\Lambda}^n)$ (`discreteEddingtonOp_podExpansion`, `discreteBoundaryFactorOp_podExpansion`, `podClosure_exact_of_mem_range`).

In addition, trivial typographical slips in `jmc-dya-nbte-podpg-Arxiv.tex`—specifically the group subscript in $\hat{\boldsymbol{\varphi}} = (E_g, \boldsymbol{F}_g)^\top$ (`line 559`) instead of $(E, \boldsymbol{F})^\top$, the summation dummy index $i=1$ (`lines 984, 1376`) instead of $\ell=1$, and writing $df/d\boldsymbol{x}=0$ alongside $df/d\boldsymbol{\Lambda}=0$ in Appendix A (`line 1742`)—are formalized with their clear mathematical meaning.

## Module Map

All declarations live strictly in namespace `Papers.arxiv_2308_15375` across fifteen focused modules under `Papers/arxiv_2308_15375/`:

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| `ContinuumBasics.lean` | Sec. 2, 9.1 | Spatial streaming/divergence operators on `ℝ³` (via `TauCeti.PDE`), Planckian radiation laws, exact Stefan–Boltzmann integral theorem, Fleck–Cummings opacity. |
| `NormalizedTransport.lean` | Sec. 2–5 | Multigroup BTE/MEB, normalized intensity and NBTE equivalences (conservative/non-conservative/operator), positive `G = 2` transport witness. |
| `EddingtonClosure.lean` | Sec. 4 (Stage 1) | Multigroup moments, Eddington and Miften–Larsen closures, positivity/trace/flux bounds, Fick's law, exact BTE-to-LOQD derivation. |
| `MomentHierarchy.lean` | Sec. 4 (Stage 2) | Spectrum-averaged grey LOQD and MEB systems, symmetry/trace/opacity bounds, grey-medium collapse, total energy conservation, operator hierarchy. |
| `MomentWitness.lean` | Sec. 4 | Explicit non-degenerate `G = 2` continuous solution jointly inhabiting the BTE, MEB, Stage-1 multigroup LOQD, and Stage-2 grey LOQD hierarchy. |
| `CornerBalanceMesh.lean` | Sec. 5 | Backward-Euler semi-discrete BTE, polygonal and 2D rectangular SCB meshes (`CornerCellMesh`, conforming interfaces), unnormalized SCB scheme and conservation. |
| `CornerBalance.lean` | Sec. 5–7 | Normalized SCB scheme, BTE equivalence, opacity scaling, single-cell invertibility, quadrature projection consistency, and 2D FV multigroup-to-grey LOQD. |
| `WeightedPod.lean` | Sec. 6, Alg. 3, App. A | SCB phase-space weight matrix, Fréchet calculus and strict convexity of `‖·‖_W²`, Volkwein weighted POD optimality, rank selection, source-note disproofs (Notes 1–2). |
| `PetrovGalerkin.lean` | Sec. 6, 8, App. A | NBTE residual, least-squares PG test basis and Jacobian, optimality (Appendix A, Theorem 1), reduced SPD uniqueness, `ReducedBasis` bridges, single-cell SCB well-posedness. |
| `ROMCoupling.lean` | Sec. 6, 8 | Discrete closure operators `H_h`/`B_h`, repaired POD closure expansions and `W`-norm Lipschitz bounds, source-note disproof (Note 3), discrete LOQD/MEB operators, coupled Algs. 1–3, FOM exactness. |
| `ROMWitness.lean` | Sec. 7–8 | Explicit non-degenerate `G = 2, M = 4, X = 1, C = 4, 0 < k ≤ 2` coupled SCB + FV ROM, FOM, and Algorithm 1 fixed-point witness. |
| `MultiCellWellPosedness.lean` | Sec. 5–6 | Multi-cell conforming coercive quadratic form, diagonal similarity factorization, unconditional multi-cell and rectangular SCB/NBTE invertibility, and PG well-posedness. |
| `IndependentGridROM.lean` | Sec. 6, 8, Algs. 1–2 | Independent-grid `Φ_{ho}` coupling, full `p = G(X + X_f)` snapshot matrix, Algorithm 1 inner/outer and Algorithm 2 FOM outer iterations, fixed-point theorems, and witness. |
| `ScaledROM.lean` | Sec. 5, 6, 8 | Opacity-scaled NBTE operators and residual, transformed `W_κ` SPD optimality, coupled scaled ROM (`SatisfiesScaledROMTimeStep`, `WithPhi`), FOM–ROM consistency, and `2 × 2` multi-cell witness. |
| `WaveDiagnostics.lean` | Sec. 5, 9.1, 9.3–9.5 | Fleck–Cummings heat capacity, 17-group grid (Table 1) and `10 × 10` mesh, single-sweep saturation bounds, right-boundary averages, breakout time, spectral density, `L²` wave witness. |

## Shared Mathematical Libraries

This formalization builds directly on canonical shared definitions and lemmas from:

- `PaperLib.Analysis.PDE.Biharmonic` (`TauCeti.PDE.spatialDiv`, `TauCeti.PDE.divMatrix`)
- `PaperLib.Analysis.KineticTransport.SphericalTurnOperator` (`UnitSphere 3`, `sphereMeasure 3`, `sphereArea_three`)
- `PaperLib.Analysis.KineticTransport.HalfSpaceReflection` (`outgoingHemisphere`, `incomingHemisphere`, `integral_sphere_eq_add_hemispheres`)
- `PaperLib.Analysis.Matrix.CompactSVD` (`Matrix.CompactSVD`, `canonicalThinSVD`, `IsOrderedThinSVD`)
- `PaperLib.NumericalAnalysis.ModelReduction.WeightedProj` (`Matrix.qInner`, `Matrix.qNormSq`, `Matrix.qNorm`, `Matrix.IsQOrthonormal`, `Matrix.qOrthProj`, `Matrix.obliqueProj`)
- `PaperLib.NumericalAnalysis.ReducedOrder.Snapshots` (`ReducedOrder.podCapturedEnergy`, `podResidualEnergy`, `podTotalEnergy`, `podEnergyRatio`)
- `PaperLib.NumericalAnalysis.ReducedOrder.ReducedBasisProjection` (`ReducedBasis.petrovGalerkinMatrix`, `petrovGalerkinRhs`, `IsPetrovGalerkinReducedSol`)
- `PaperLib.NumericalAnalysis.ModelReduction.WeightedLowRank.Tangent`
- `TauCeti.Analysis.Matrix.Frobenius`, `TauCeti.Analysis.Matrix.GramFactorization`, and `Mathlib`
