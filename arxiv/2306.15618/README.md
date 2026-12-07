# Learning Nonautonomous Systems via Dynamic Mode Decomposition

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record discrepancies identified in the compiled LaTeX source (`DMD_nonautonomous.tex`, `arXiv:2306.15618v1`) during formalization, together with compiling Lean counterexamples and amended formulations in `Papers/arxiv_2306_15618/ManifoldInterp.lean`.

### 1. Grassmann Exponential Singular-Value Factor in Algorithm 2 (Section 3.2.3)

- **Source location**: `DMD_nonautonomous.tex`, Section 3.2.3, Algorithm 2 (Step 4).
- **Note**: In Step 4, the interpolated horizontal tangent matrix $\mathbf{M}_{k,*} \in \mathcal{T}_{\mathcal{S}_0}$ is factored via thin singular value decomposition with $\tan^{-1}(\boldsymbol{\Omega}_{k,*})$ on the diagonal,
  $$\mathbf{M}_{k,*} = \mathbf{U}_{k,*} \operatorname{diag}(\tan^{-1}(\boldsymbol{\Omega}_{k,*})) \mathbf{W}_{k,*}^\top,$$
  and $\boldsymbol{\Omega}_{k,*}$ is then substituted into the Grassmann exponential formula
  $$\mathbf{V}_{k,*} = \mathbf{V}_0 \mathbf{W}_{k,*} \cos(\boldsymbol{\Omega}_{k,*}) + \mathbf{U}_{k,*} \sin(\boldsymbol{\Omega}_{k,*}).$$
  Because $\mathbf{M}_{k,*}$ already lies in the horizontal tangent space $\mathcal{T}_{\mathcal{S}_0}$ (having been constructed via the Grassmann logarithm $\log_{\mathcal{S}_0}$, which already applies $\tan^{-1}$ to the singular values of the projected tangent slope), the standard Amsallem–Farhat exponential map (Amsallem & Farhat, *AIAA Journal* 46(7), 2008, Eq. 15) takes the direct thin SVD $\mathbf{M}_{k,*} = \mathbf{U}_{k,*} \operatorname{diag}(\boldsymbol{\Omega}_{k,*}) \mathbf{W}_{k,*}^\top$ without an additional $\tan^{-1}$. Applying $\tan^{-1}$ a second time prevents $\exp_{\mathcal{S}_0}$ from inverting $\log_{\mathcal{S}_0}$ at interpolation nodes and restricts the singular values of $\mathbf{M}_{k,*}$ to $[0, \pi/2)$.
- **Compiling Lean counterexamples** (`Papers/arxiv_2306_15618/ManifoldInterp.lean`):
  - `grassmannExp_printed_arctan_discrepancy`: on $\mathcal{ST}(1, 2)$ with $\mathbf{V}_0 = [1, 0]^\top$ and $\mathbf{V}_1 = [2/\sqrt{5}, 1/\sqrt{5}]^\top$, for every decomposition $\log_{\mathcal{S}_0}(\mathcal{S}_1) = \mathbf{U} \operatorname{diag}(\tan^{-1}(\tilde{\boldsymbol{\Omega}})) \mathbf{W}^\top$ ($\tilde{\boldsymbol{\Omega}}_0 \ge 0$), the matrix $\mathbf{V}_0 \mathbf{W} \cos(\tilde{\boldsymbol{\Omega}}) + \mathbf{U} \sin(\tilde{\boldsymbol{\Omega}})$ spans a subspace strictly distinct from $\mathcal{S}_1 = \operatorname{span}(\mathbf{V}_1)$.
  - `grassmannExp_printed_arctan_no_decomp`: the horizontal tangent vector $\mathbf{M}_{\mathrm{big}} = [0, 2]^\top \in \mathcal{T}_{\mathcal{S}_0}$ on $\mathcal{ST}(1, 2)$ has singular value $2 > \pi/2$ and admits no factorization $\mathbf{M}_{\mathrm{big}} = \mathbf{U} \operatorname{diag}(\tan^{-1}(\tilde{\boldsymbol{\Omega}})) \mathbf{W}^\top$ with $\mathbf{U} \in \mathcal{ST}(1, 2)$ and $\mathbf{W} \in O(1)$.
- **Formalized statement**: `grassmannExpFormula`, `grassmannExpSubspace`, and `grassmannExpSubspace_grassmannLog` define the Grassmann exponential using the direct thin SVD $\mathbf{M}_{k,*} = \mathbf{U}_{k,*} \operatorname{diag}(\boldsymbol{\Omega}_{k,*}) \mathbf{W}_{k,*}^\top$ and prove $\exp_{\mathcal{S}_0}(\log_{\mathcal{S}_0}(\mathcal{S}_m)) = \mathcal{S}_m$ for all $1 \le r \le N$.

### 2. Transposed Orthogonal Procrustes Objective Preceding Algorithm 3 (Section 3.2.3)

- **Source location**: `DMD_nonautonomous.tex`, Section 3.2.3, display equation immediately preceding Algorithm 3.
- **Note**: The optimization problem aligning the $m$-th reduced-order basis $\mathbf{V}_m \in \mathbb{R}^{N \times r}$ to the reference basis $\mathbf{V}_0 \in \mathbb{R}^{N \times r}$ is printed as
  $$\min_{\mathbf{S} \in O(r)} \|\mathbf{V}_m^\top \mathbf{S} - \mathbf{V}_0\|_F,$$
  whereas Step 1 of Algorithm 3 computes the orthogonal SVD $\mathbf{V}_m^\top \mathbf{V}_0 = \mathbf{U} \operatorname{diag}(\boldsymbol{\Sigma}) \mathbf{Z}^\top$ and sets $\mathbf{S}_* = \mathbf{U} \mathbf{Z}^\top$. For $N > r$, $\mathbf{V}_m^\top \mathbf{S} \in \mathbb{R}^{r \times r}$ does not have the same dimensions as $\mathbf{V}_0 \in \mathbb{R}^{N \times r}$; even when $N = r$, the SVD of $\mathbf{V}_m^\top \mathbf{V}_0$ minimizes $\|\mathbf{V}_m \mathbf{S} - \mathbf{V}_0\|_F$ rather than $\|\mathbf{V}_m^\top \mathbf{S} - \mathbf{V}_0\|_F$.
- **Compiling Lean counterexample** (`Papers/arxiv_2306_15618/ManifoldInterp.lean`):
  - `procrustes_printed_objective_discrepancy`: for $r = N = 2$ with $\mathbf{V}_m = \begin{pmatrix} 3/5 & -4/5 \\ 4/5 & 3/5 \end{pmatrix} \in \mathcal{ST}(2, 2)$ and $\mathbf{V}_0 = \mathbf{I}_2$, Algorithm 3 yields $\mathbf{S}_* = \mathbf{U} \mathbf{Z}^\top = \mathbf{V}_m^\top$, which satisfies $\|\mathbf{V}_m \mathbf{S}_* - \mathbf{V}_0\|_F = 0$, whereas under the printed objective $\mathbf{S}_{\mathrm{alt}} = \mathbf{V}_m \in O(2)$ achieves $\|\mathbf{V}_m^\top \mathbf{S}_{\mathrm{alt}} - \mathbf{V}_0\|_F = 0 < \|\mathbf{V}_m^\top \mathbf{S}_* - \mathbf{V}_0\|_F$.
- **Formalized statement**: `procrustes_minimizes_frobenius` proves that $\mathbf{S}_* = \mathbf{U} \mathbf{Z}^\top \in O(r)$ globally minimizes $\|\mathbf{V}_m \mathbf{S} - \mathbf{V}_0\|_F$ over all $\mathbf{S} \in O(r)$ for all $r, N$.

## Source & Attribution

- **Title**: *Learning Nonautonomous Systems via Dynamic Mode Decomposition*
- **Author(s)**: Hannah Lu, Daniel M. Tartakovsky
- **Copyright**: Copyright © 2023 Hannah Lu, Daniel M. Tartakovsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.15618 (`arXiv:2306.15618v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, and theorems in this formalization are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external theorem hypotheses.

- **Formalized mathematical content**:
  - **Local parameterization & modified nonautonomous system** (Sections 2, 3.1, 3.2.1): mild/integral solutions of nonautonomous ODEs on Banach spaces, Picard–Lindelöf existence and uniqueness, Grönwall stability, Lagrange local basis representation on uniform time steps $[t_k, t_{k+1}]$, reduction of the modified system to a parameter-indexed autonomous flow $\boldsymbol{\Psi}_{\Delta t}(\cdot; \mathbf{p}_k)$, and the continuous-time approximation bound between true and modified trajectories.
  - **Koopman operators & offline DMD** (Section 3.2.2): continuous- and discrete-time Koopman operators, Koopman eigenfunctions, finite-dimensional Koopman-invariant dictionaries, reduced Koopman operators $\mathbf{B}_m = \mathbf{V}_m^* \mathbf{K}_m \mathbf{V}_m$, truncated rank-$r$ SVD DMD regression $\tilde{\mathbf{B}}_m = \mathbf{V}_m^* \mathbf{Y}_{2,m} \mathbf{Z}_m \boldsymbol{\Sigma}_m^{-1}$, matrix least-squares optimality, and offline storage indices with exact cross-Gramian reconstruction.
  - **Grassmann manifold & PROM interpolation** (Section 3.2.3): Stiefel and Grassmann manifolds, horizontal tangent spaces, Grassmann logarithm and exponential maps, exact inverse identity $\exp_{\mathcal{S}_0}(\log_{\mathcal{S}_0}(\mathcal{S}_m)) = \mathcal{S}_m$, nodal interpolation exactness, orthogonal Procrustes alignment minimizing $\|\mathbf{V}_m \mathbf{S} - \mathbf{V}_0\|_F$, and parametric reduced-order model (PROM) interpolation via matrix logarithm and exponential.
  - **Online prediction & error analysis** (Sections 3.2.3–3.2.4, 4.1): online reduced rollout, observable prediction, state reconstruction, exact recovery on the grid when local parameterization and Koopman invariance hold, and end-to-end continuous-to-discrete error bounds.
  - **Analytical & discrete properties of Section 4 test systems** (Section 4): three-point Cartesian parameter grid cardinalities ($1458$, $243$, $2187$, $54675$), exact closed-form solutions and Koopman-invariant dictionaries for the linear scalar equation and forced oscillator, local Lipschitz and total-population identities for the predator–prey system, positive semidefiniteness of the discrete 1D Dirichlet Laplacian and global well-posedness for the semi-discrete heat equation, and a joint non-degenerate witness exercising the full pipeline.
- **Outside formalization scope**: Numerical ODE45 integration runs, floating-point timing/error plots, and empirical comparison figures in Section 4 are not included.

## Module Overview & Source Correspondence

| Module | Source Section (`arXiv:2306.15618v1`) | Main Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2306_15618.ModifiedSystem` | Sections 2, 3.1, 3.2.1 | `StateSpace`, `timeGrid`, `IsNonautonomousODESolution`, `localParamInput`, `lagrangeLocalBasis`, `globalParamInput`, `exists_isNonautonomousODESolution`, `norm_sub_of_isNonautonomousODESolution_le`, `localParamFlow`, `modified_solution_step_eq_localParamFlow`, `exists_modified_isNonautonomousODESolution` |
| `Papers.arxiv_2306_15618.OfflineDMD` | Section 3.2.2 (Algorithm 1) | `koopmanContinuousOp`, `koopmanDiscreteOp`, `IsKoopmanEigenfunction`, `IsKoopmanInvariantDict`, `reducedKoopmanOp`, `IsTruncatedSVDFactor`, `IsExactRankRSVD`, `dmdReducedOp`, `dmdOperator_isMatrixLeastSquaresSol_conjTranspose`, `OfflineDMDStorageIndex`, `card_offlineDMDStorageIndex`, `reconstructCrossGramian_eq_robCrossGramian` |
| `Papers.arxiv_2306_15618.ManifoldInterp` | Section 3.2.3 (Algorithms 2, 3, 4) | `GrassmannManifold`, `StiefelManifold`, `grassmannHorizTangent`, `grassmannLog`, `grassmannExpFormula`, `grassmannExpSubspace`, `grassmannExpSubspace_grassmannLog`, `grassmannExpSubspace_nodal_exact`, `procrustes_minimizes_frobenius`, `procrustesTransformROM`, `promLog`, `promExp`, `eventually_promExp_promLog`, `promInterp_nodal_exact` |
| `Papers.arxiv_2306_15618.OnlinePrediction` | Sections 3.2.3–3.2.4, 4.1 (Algorithm 5) | `onlineReducedRollout`, `onlineObservablePred`, `onlineStatePred`, `procrustesTransformROM_dmdReducedOp`, `onlineObservablePred_eq_evalObservables_modified_grid`, `onlineStatePred_eq_modified_solution_grid`, `onlineStatePred_eq_true_solution_grid`, `norm_true_sub_modified_le`, `norm_modified_sub_predictor_le`, `norm_true_sub_onlineStatePred_le`, `norm_observable_step_defect_decomp` |
| `Papers.arxiv_2306_15618.BenchmarkSystems` | Section 4 (Sections 4.1–4.4) | `cartesianThreeGrid`, `card_scalarSource_trainingPairs`, `card_predatorPrey_trainingPairs`, `card_forcedOscillator_trainingPairs`, `card_heatEquation_trainingPairs`, `existsUnique_scalarSource_test_solution`, `isKoopmanInvariantDict_scalarAugmentedQuadDict`, `lipschitzOnWith_predatorPreyField`, `existsUnique_forcedOscillator_test`, `exists_forcedOscillator_local_affine_step`, `dotProduct_dirichletLaplacian1D_nonneg`, `existsUnique_semiDiscreteHeat_sawtooth` |
| `Papers.arxiv_2306_15618.PipelineWitness` | Sections 3–4 | `witnessStiefel₀`, `witnessStiefel₁`, `witnessInitSnaps₀`, `witnessInitSnaps₁`, `exists_joint_nonautonomous_drips_dmd_witness` |
