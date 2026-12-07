# Physics-Dynamics-Chemistry Coupling Across Different Meshes in LFRic-Atmosphere

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulation, operator properties, conservation theorems,
and analytical idealised test-case specifications from *Physics-Dynamics-Chemistry Coupling Across
Different Meshes in LFRic-Atmosphere: Formulation and Idealised Tests* (`arXiv:2310.01255`).

## Formalization Notes

The notes below record discrepancies identified during formalization of Alex Brown, Thomas M. Bendall,
Ian Boutle, Thomas Melvin, and Ben Shipway, *Physics-Dynamics-Chemistry Coupling Across Different
Meshes in LFRic-Atmosphere: Formulation and Idealised Tests* (`arXiv:2310.01255`, source dated
2023-10-02). Each item below is accompanied by a machine-checked counterexample under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) and a sharp amended theorem in
`Papers.arxiv_2310_01255`.

### 1. Interior Vertical Indexing in the Shifted-Mesh Density Operator $\mathcal{Q}$

- **Source location**: Section 4.5, Eq. (38), `main.tex:662-666`.
- **Printed statement**: Using 1-based indexing $k \in [2, N_k]$ for interior levels of $\widetilde{\mathbb{V}}_\rho$, Eq. (38) sums over primary levels $k$ and $k + 1$:
  $$\left.\widetilde{\rho}\right|_{i,j}^k = \frac{1}{2\int_{\widetilde{e}_{i,j}^k}\mathrm{d}V}\left[\left.\rho\right|_{i,j}^k\int_{e_{i,j}^k}\mathrm{d}V + \left.\rho\right|_{i,j}^{k+1}\int_{e_{i,j}^{k+1}}\mathrm{d}V\right], \quad k \in [2, N_k].$$
  At $k = N_k$, index $k + 1 = N_k + 1$ exceeds the $N_k$ primary levels, and for $k < N_k$ the formula pairs primary cells $k$ and $k + 1$ rather than the two primary cells $k - 1$ and $k$ straddling shifted level $k$.
- **Disproof (`TestCasesAndErrata.lean`)**:
  - `Papers.arxiv_2310_01255.printedShiftedDensityOp_not_mass_conserving` and `printedShiftedDensityOp_not_const_preserving` show that the literal index formula fails column mass conservation ($3/2 \neq 2$) and constant preservation ($1/2 \neq 1$) on a 2-layer uniform column.
  - `Papers.arxiv_2310_01255.printedShiftedDensityOp_three_layer_inbounds_not_const`, `printedShiftedDensityOp_three_layer_no_mass_conservation`, and `printedShiftedDensityOp_three_layer_fails_conservation` show on a stretched 3-layer column ($V = (3, 2, 1)$) that even at the strictly in-bounds interior level (1-based $k = 2$), constant unit density fails ($3/5 \neq 1$), and no choice of boundary-ghost completion at 1-based $k = 3$ can conserve total column mass simultaneously for $\rho_1 = (1, 1, 1)$ and $\rho_2 = (2, 1, 1)$.
- **Formalization**: Shifted interior level $k \in [2, N_k]$ (0-based $0 < k < N_k$) straddles primary levels $k - 1$ and $k$ (`shiftedDensityOp` in [`ShiftedMeshOperators.lean`](Papers/arxiv_2310_01255/ShiftedMeshOperators.lean) and `correctedShiftedDensityOp` in [`TestCasesAndErrata.lean`](Papers/arxiv_2310_01255/TestCasesAndErrata.lean)), yielding column mass conservation (`shiftedDensityOp_mass_conservation`), constant preservation (`shiftedDensityOp_const`), commutation with $\mathcal{A}_\rho, \mathcal{I}_\rho$ (`shiftedDensityOp_comm_densityRestriction`, `shiftedDensityOp_comm_densityIdentification`), and exact 3-layer preservation (`correctedShiftedDensityOp_three_layer_exact`).

### 2. Boundary Nonnegativity of $\mathcal{M}^{-1}$, $\mathcal{A}_m$, and $\mathcal{I}_m$ Without Clamping

- **Source location**: Section 4.5, `main.tex:684-686, 719-720`.
- **Printed statement**: While lines 684–686 mention a nonnegativity correction in $\mathcal{M}^{-1}$ parenthetically, lines 719–720 assert without boundary caveats that provided $\mathcal{B}_\rho[\rho_d] > 0$, $\mathcal{I}_m$ and $\mathcal{A}_m$ cannot generate negative mixing ratio values because none of $\mathcal{M}^{-1}, \mathcal{M}, \mathcal{Q}, \mathcal{A}_\rho, \mathcal{I}_\rho$ can generate negative values (whereas lines 700 and 704 use linear $\mathcal{M}^{-1}$ for reversibility and linearity).
- **Disproof (`MoistureErrataAndWitnesses.lean`)**:
  - `Papers.arxiv_2310_01255.unShiftMixingRatioOp_neg_at_boundary` shows $\mathcal{M}^{-1}[(0, 1, 0)]_0 = -1 < 0$.
  - `Papers.arxiv_2310_01255.moistureRestriction_neg_of_nonneg` and `moistureIdentification_neg_of_nonneg` construct 2-layer nested columns with strictly positive volumes and dry densities and nonnegative mixing ratios ($\widehat{m} \ge 0$, $m \ge 0$) for which linear $\mathcal{A}_m[\widehat{m}]|_0 < 0$ and $\mathcal{I}_m[m]|_{0,0} < 0$.
- **Formalization**: On every strictly interior vertical level $0 < k < N_k$, linear $\mathcal{A}_m$ and $\mathcal{I}_m$ preserve nonnegativity (`moistureRestriction_int_nonneg`, `moistureIdentification_int_nonneg` in [`MoistureErrataAndWitnesses.lean`](Papers/arxiv_2310_01255/MoistureErrataAndWitnesses.lean)); boundary nonnegativity requires nonlinear clamping (breaking linearity of $\mathcal{M}^{-1}$).

### 3. Reversibility and Boundary-Level Mass Conservation of $\mathcal{B}_m$ Under Vertically Varying $\lambda$

- **Source location**: Section 4.5 and Section 4.5.3, `main.tex:741-742` and Eq. (51).
- **Printed statement**: Line 741–742 states that since $\mathcal{A}_m$ is linear and $\mathcal{B}_m = (1 - \lambda)\mathcal{B}_m^\dagger + \lambda\mathcal{I}_m$, $\mathcal{B}_m$ satisfies reversibility (Property 1) and local moisture mass conservation (Property 5) for cellwise $\lambda \in \overline{\mathbb{V}}_\theta$, including the cellwise positivity factor $\lambda$ in Eq. (51).
- **Why an extra condition is needed**: Pointwise multiplication by $\lambda|_i^k$ on $\mathbb{V}_\theta$ does not commute with the vertical boundary averaging in $\mathcal{M}$ (and extrapolation in $\mathcal{M}^{-1}$) unless $\lambda|_i^0 = \lambda|_i^1$ and $\lambda|_i^{N_k - 1} = \lambda|_i^{N_k}$.
- **Disproof (`MoistureErrataAndWitnesses.lean`)**:
  - `Papers.arxiv_2310_01255.moistureRestriction_prolongation_fails_of_varying_lambda` proves on a 2-layer nested column with positive dry density $\rho_d = (1, 2)$, positive $\widehat{\rho}_d = \mathcal{B}_\rho[\rho_d]$, positive $m = (2, 1, 1)$, and $\lambda = (2/5, 0, 0) \in [0, 1]$ that $\mathcal{B}_m$ simultaneously violates reversibility ($\mathcal{A}_m[\mathcal{B}_m[m]]_0 \neq m_0$) and local moisture mass conservation at boundary level $k = 0$.
  - `Papers.arxiv_2310_01255.moistureProlongation_limited_fails_reversibility` shows that this exact choice $\lambda = (2/5, 0, 0)$ is produced by Eq. (51) in `moistureProlongationLimited`, giving a counterexample to $\mathcal{A}_m[\mathcal{B}_m^{\mathrm{lim}}[m]] = m$ at $k = 0$.
- **Formalization**:
  - At every strictly interior level $0 < k < N_k$, both reversibility (`moistureRestriction_prolongation_int` in [`MoistureOperators.lean`](Papers/arxiv_2310_01255/MoistureOperators.lean)) and local moisture mass conservation (`moistureProlongation_local_mass_conservation_int` and `coarseMoisturePhysicsStep_local_mass_conservation_int` in [`MoistureConservationAndLimiter.lean`](Papers/arxiv_2310_01255/MoistureConservationAndLimiter.lean)) hold unconditionally for any vertically varying $\lambda$.
  - Across all levels $0 \le k \le N_k$, full reversibility (`moistureRestriction_prolongation_of_col_const` in [`MoistureOperators.lean`](Papers/arxiv_2310_01255/MoistureOperators.lean)), local conservation (`moistureProlongation_local_mass_conservation_of_col_const`), and total column conservation (`moistureProlongation_column_mass_conservation_of_col_const`) hold whenever $\lambda$ is boundary-coupled ($\lambda|_i^0 = \lambda|_i^1$ and $\lambda|_i^{N_k - 1} = \lambda|_i^{N_k}$).

### 4. Dry-Density Condition for Constant and Affine Mixing-Ratio Preservation of $\mathcal{I}_m$ and $\mathcal{B}_m$

- **Source location**: Section 4.5, `main.tex:704, 748`.
- **Printed statement**: Line 704 writes $\mathcal{I}_m[m_r] \equiv \mathcal{M}^{-1}[\mathcal{I}_\rho[\mathcal{M}[m_r] \times \mathcal{Q}[\rho_d]] / \mathcal{Q}[\mathcal{B}_\rho[\rho_d]]]$, and line 748 asserts that the same algebra showing $\mathcal{B}_m^\dagger[C] = C$ also shows $\mathcal{B}_m[C] = C$.
- **Disproof (`MoistureErrataAndWitnesses.lean`)**: `Papers.arxiv_2310_01255.moistureProlongation_const_fails_of_nonzero_lambda` constructs positive nested densities with $\widehat{\rho}_d = \mathcal{B}_\rho[\rho_d] \neq \mathcal{I}_\rho[\rho_d]$ for which $\mathcal{I}_m[1]_{0,0} \neq 1$, and consequently $\mathcal{B}_m[1]_{0,0} \neq 1$ for constant $\lambda = 1/2$.
- **Formalization**: Exact constant preservation (Property 6) and affine linear-correlation preservation (Property 8) hold for $\mathcal{I}_m$ and $\mathcal{B}_m$ under arbitrary $\lambda$ whenever $\mathcal{Q}[\widehat{\rho}_d] = \mathcal{I}_\rho[\mathcal{Q}[\rho_d]]$ (`moistureIdentification_const_of_eq`, `moistureIdentification_affine_corr_of_eq`, `moistureProlongation_const_of_eq`, `moistureProlongation_linear_corr_of_eq`), and in particular whenever $\widehat{\rho}_d = \mathcal{I}_\rho[\rho_d]$ (`moistureIdentification_const`, `moistureIdentification_affine_corr`, `moistureProlongation_const`, `moistureProlongation_linear_corr` in [`MoistureOperators.lean`](Papers/arxiv_2310_01255/MoistureOperators.lean) and `moistureProlongationShared_linear_corr` in [`MoistureConservationAndLimiter.lean`](Papers/arxiv_2310_01255/MoistureConservationAndLimiter.lean)).

### 5. Face-Dependent Subdivision Counts in Wind Operators $\mathcal{A}_u$ and $\mathcal{B}_u$

- **Source location**: Section 4.3, `main.tex:544` and Eqs. (25)–(26).
- **Formalization**: [`ScalarAndWindOperators.lean`](Papers/arxiv_2310_01255/ScalarAndWindOperators.lean) provides both the uniform-subdivision operators (`windRestriction`, `windProlongation`) and the face-dependent prolongation `windProlongationDep` for varying $N_g(i, k, f)$, paired with `windRestrictionDep`, the reversibility theorem `windRestrictionDep_prolongationDep`, and the varying-subdivision witness `windDep_varying_subdivision_witness` in [`DiscreteDivergence.lean`](Papers/arxiv_2310_01255/DiscreteDivergence.lean).

## Source & Attribution

- **Title**: *Physics-Dynamics-Chemistry Coupling Across Different Meshes in LFRic-Atmosphere: Formulation and Idealised Tests*
- **Author(s)**: Alex Brown, Thomas M. Bendall, Ian Boutle, Thomas Melvin, Ben Shipway
- **Copyright**: Copyright © 2023 Alex Brown, Thomas M. Bendall, Ian Boutle, Thomas Melvin, Ben Shipway (retained under CC BY 4.0); `main.tex` also carries `© Crown Copyright, Met Office`.
- **Source**: https://arxiv.org/abs/2310.01255 (`arXiv:2310.01255v1`); arXiv `math.NA` (2023-10-02 source snapshot)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes the abstract recovery prolongation and tendency-mapping framework (Sections 3–4), pressure/temperature, dry density, and wind mapping operators (uniform and face-dependent $N_g$) plus the orography volume-mismatch obstruction (Sections 2.5 and 4.1–4.3), lowest-order finite-volume divergence and interior-face flux cancellation for consistent tracer transport (Section 4.4), vertically-shifted mesh operators $\mathcal{Q}, \mathcal{M}, \mathcal{M}^{-1}$, moisture mixing-ratio operators $\mathcal{A}_m, \mathcal{I}_m, \mathcal{B}_m^\dagger, \mathcal{B}_m$, positivity limiting $\Lambda$, multi-species correlation preservation, and fine/coarse moisture physics updates (Sections 2.3 and 4.5), as well as the analytical EOS and idealised test-case fields (Sections 2.1, 5.1, and 5.2). Discrepancies identified in Section 4.5 are resolved with explicit standard-Lean-axioms counterexamples to the unguarded printed statements alongside sharp amended theorems, as documented in `## Formalization Notes`.
- **Numerical Experiments**: Numerical integration plots and model runs in Section 5 (`fig_5_aY_transport.png` through `fig_9_held_suarez.png`) are computational simulations rather than formal mathematical theorems; the analytical test-case formulas and supporting discrete conservation/consistency guarantees are formalized.

## Module Map

- [`RecoveryOperators.lean`](Papers/arxiv_2310_01255/RecoveryOperators.lean): Abstract recovery prolongation $\mathcal{B} = \mathcal{R} - \mathcal{I}\mathcal{A}\mathcal{R} + \mathcal{I}$, Requirements 1–2, Properties 1, 2, 9, tendency-mapping updates, and cell-average extrema containment.
- [`ScalarAndWindOperators.lean`](Papers/arxiv_2310_01255/ScalarAndWindOperators.lean): Pressure/potential-temperature operators ($\mathcal{A}_\Pi, \mathcal{I}_\Pi, \mathcal{R}_\Pi, \mathcal{B}_\Pi$), affine exactness, density operators ($\mathcal{A}_\rho, \mathcal{I}_\rho, \mathcal{B}_\rho$), local mass conservation, orography volume-mismatch impossibility, and wind operators ($\mathcal{A}_u, \mathcal{B}_u$, including face-dependent `windProlongationDep`) with exterior-face flux conservation.
- [`DiscreteDivergence.lean`](Papers/arxiv_2310_01255/DiscreteDivergence.lean): Discrete finite-volume divergence $\bm{\nabla}\cdot$, closed-mesh divergence theorem, dependent-subdivision wind restriction and reversibility (`windRestrictionDep`, `windRestrictionDep_prolongationDep`), interior fine-face flux cancellation (Requirement 4), and concrete subdivided-mesh witnesses.
- [`TracerTransport.lean`](Papers/arxiv_2310_01255/TracerTransport.lean): Tracer density/mixing-ratio conversions, two-time-level conservative transport steps, global dry/tracer mass conservation (Property 3), constant mixing-ratio preservation (Property 4) including vertically-shifted coarse meshes, and a periodic nested two-cell witness.
- [`ShiftedMeshOperators.lean`](Papers/arxiv_2310_01255/ShiftedMeshOperators.lean): Repaired vertically-shifted density operator $\mathcal{Q}$, vertical shift operators $\mathcal{M}, \mathcal{M}^{-1}$, column mass conservation, mutual inversion, column-scaling commutation, and commutation with $\mathcal{A}_\rho$ and $\mathcal{I}_\rho$.
- [`MoistureOperators.lean`](Papers/arxiv_2310_01255/MoistureOperators.lean): Shifted moisture densities and column moist mass, moisture operators ($\mathcal{A}_m, \mathcal{I}_m, \mathcal{B}_m^\dagger, \mathcal{B}_m$), interior and boundary-coupled reversibility, constant preservation, and multi-species linear-correlation preservation (Property 8).
- [`MoistureConservationAndLimiter.lean`](Papers/arxiv_2310_01255/MoistureConservationAndLimiter.lean): Local and total column moisture mass conservation (Property 5), positivity factor $\lambda$ and blending operator $\Lambda$, shared multi-species limiting (Properties 7–8), and fine/coarse moisture parametrisation steps (Properties 2 and 7, Figure 4).
- [`MoistureErrataAndWitnesses.lean`](Papers/arxiv_2310_01255/MoistureErrataAndWitnesses.lean): Strictly interior nonnegativity of $\mathcal{A}_m$ and $\mathcal{I}_m$, counterexamples for the unguarded Section 4.5 boundary/limiter/constant-preservation claims, and a 2-layer joint non-vacuity witness.
- [`TestCasesAndErrata.lean`](Papers/arxiv_2310_01255/TestCasesAndErrata.lean): Ideal-gas Exner pressure EOS, Section 5.1 spherical deformational wind and twin Gaussian-hill tracer fields, Section 5.2 wet equivalent potential temperature, and formal disproofs plus repair of the printed index error in Eq. (38).
