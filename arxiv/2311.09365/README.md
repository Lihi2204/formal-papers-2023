# Semidefinite Programming by Projective Cutting Planes (`arXiv:2311.09365v1`)

## Formalization Notes

Source: Daniel Porumbel, *Semidefinite Programming by Projective Cutting Planes*, `arXiv:2311.09365v1`.

### Note 1: Strict Hit-Vector Non-Existence in the Case D Tricky Case (Section 3, Case D, following Eq. (12))

- **Source location (`arXiv:2311.09365v1`, Section 3, Case D, paragraph immediately following Eq. (12))**:
  > "If there is some $i \in [c+1..m]$ and some $j \in [1..c]$ such that the diagonal element $(i,i)$ of $D_{c+m}$ is zero while its non-diagonal element $(i,j)$ is non-zero, then any $t > 0$ leads to $X_{c+m} + t D_{c+m} \nsucceq 0$. We return $t^* = 0$, but there is no hit vector $\mathbf{v}$ such that $(X_{c+m} + t D_{c+m}) \bullet \mathbf{v}\mathbf{v}^\top < 0 \ \forall t > 0$. Because if we reduce the whole projection to rows and columns $i$ and $j$, there is no vector $\mathbf{v} \in \mathbb{R}^2$ such that $\begin{bmatrix} 1 & t \\ t & 0 \end{bmatrix} \bullet \mathbf{v}\mathbf{v}^\top < 0$ for any $t > 0$ no matter how small."
- **Note**:
  - The first conclusion ($X_{c+m} + t D_{c+m} \nsucceq 0$ for all $t > 0$ and $t^* = 0$) is unconditionally true and formalized in `Papers.arxiv_2311_09365.isMaxSdpStep_zero_of_diag_zero_offDiag_ne_zero` ([`GeneralProjection.lean`](Papers/arxiv_2311_09365/GeneralProjection.lean)).
  - The second claim (that no vector $\mathbf{v}$ satisfies $(X_{c+m} + t D_{c+m}) \bullet \mathbf{v}\mathbf{v}^\top < 0$ for all $t > 0$) holds when $E \succeq 0$ (in particular whenever $m = 1$, where reducing to rows and columns $i, j$ captures the entire $(c + 1) \times (c + 1)$ matrix, or whenever $E = 0$), because $\mathbf{v}$ must vanish on the core coordinates $1..c$ as $t \to 0^+$, leaving $t (\mathbf{v}_{\mathrm{act}}^\top E \mathbf{v}_{\mathrm{act}}) \ge 0$. However, when $m \ge 2$ and $E \nsucceq 0$, reducing to the $2 \times 2$ principal submatrix on indices $(j, i)$ overlooks negative curvature of $E$ in directions orthogonal to the coupling block $G$.
- **Lean counterexample**:
  - Formalized and verified in `Papers.arxiv_2311_09365.erratum1_trickyCase_counterexample` ([`GeneralProjection.lean`](Papers/arxiv_2311_09365/GeneralProjection.lean)): with $c = 1$, $m = 2$, $F = [0]$, $G = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$, and $E = \begin{bmatrix} 0 & 0 \\ 0 & -1 \end{bmatrix}$, every hypothesis of Case D and the tricky case holds ($G \neq 0$, $E_{1,1} = 0$, $G_{1,1} = 1 \neq 0$, and $t^* = 0$ is the maximum step size), yet $\mathbf{v} = (0, 0, 1)^\top$ satisfies $(X_{c+m} + t D_{c+m}) \bullet \mathbf{v}\mathbf{v}^\top = -t < 0$ for every $t > 0$ and is a valid first-hit vector (`IsFirstHitVec X D 0 v`).
- **Formalization**:
  - Formalized and proved in `Papers.arxiv_2311_09365.no_strict_hitVec_of_posSemidef_blockE` ([`GeneralProjection.lean`](Papers/arxiv_2311_09365/GeneralProjection.lean)): under the additional hypothesis $E \succeq 0$ (which holds automatically when $m = 1$ with $E_{1,1} = 0$, or when $E = 0$), no vector $\mathbf{w} \in \mathbb{R}^{c+m}$ satisfies $(X_{c+m} + t D_{c+m}) \bullet \mathbf{w}\mathbf{w}^\top < 0$ for all $t > 0$.

### Minor Notational & Typographical Notes (`arXiv:2311.09365v1`)

1. **Primal/dual vector dimension (Section 1, Eqs. (1a) and (2a))**: The text writes $\mathbf{y} \in \mathbb{R}^n$ for the decision vector paired with $k$ constraint matrices $A_1, \dots, A_k \in \mathbb{R}^{n \times n}$ and $\mathbf{b} \in \mathbb{R}^k$; the formalization uses the intended dimension $\mathbf{y} \in \mathbb{R}^k$.
2. **Transpose in reduced matrix (Section 3, Case D, Eq. (12))**: Equation (12) prints the upper-right block of $D_{c+m}$ as $G$ rather than $G^\top$; `projBlockD F G E` in [`CongruenceDefs.lean`](Papers/arxiv_2311_09365/CongruenceDefs.lean) uses `fromBlocks F Gᵀ G E` matching Eqs. (8)–(9).
3. **Active-row index range (Section 3, Case D, paragraph following Eq. (12))**: The phrase "$i \in [c+1..m]$" refers to the $m$ active indices $[c+1..c+m]$ (indexed by $i : m$ in `E : Matrix m m ℝ` and `G : Matrix m c ℝ` in [`GeneralProjection.lean`](Papers/arxiv_2311_09365/GeneralProjection.lean)).

## Source & Attribution

- **Title**: *Semidefinite Programming by Projective Cutting Planes*
- **Author(s)**: Daniel Porumbel
- **Copyright**: Copyright © 2023 Daniel Porumbel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.09365 (`arXiv:2311.09365v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This directory contains a Lean 4 formalization of the mathematical definitions, properties, algorithms, and appendix remarks in Daniel Porumbel, *Semidefinite Programming by Projective Cutting Planes* (`arXiv:2311.09365v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2311_09365`.

- **Formalized mathematical content**:
  - **Section 1 & Section 2**: Primal and dual semidefinite programming formulations (Eqs. (1a)–(1c) and (2a)–(2d)), outer LP polytope approximations, weak duality, complementary slackness, integer-program optimality termination ($\lfloor \mathrm{ub} \rfloor = \lfloor \mathrm{lb} \rfloor$), projective ray-projection step sets, and rank-one first-hit separating cuts.
  - **Section 3 (Properties 1–2 and Cases A, B, C, D)**: Column-image inclusion (Property 1), rectangular congruent matrix expansions (Property 2), general ray-projection formulation (Eq. (3)), Case A Cholesky reduction and identity-base spectral projection (Eqs. (4)–(5)), Case B `LDLT` core-submatrix reduction (Eq. (6)) and zero-padded first-hit lifting, QR active-column reduction of $[K_{nc}\; D]$ (Eqs. (7)–(10)), Case C ($G = 0$, Footnote 1, Eq. (11), Cases C.1 and C.2), and Case D (Eq. (12), the Case D tricky case together with its sharp $E \succeq 0$ condition and counterexample in [Formalization Notes](#formalization-notes), and two-step separation and projection).
  - **Appendix A (Remarks 1–4)**: Finite-precision cutting-plane convergence (Remark 1), Case D two-step separation (Remark 2, Cases D.1 and D.2), unit-trace and bordered trace-bound eigenvalue lifts (Remark 3), and initial box bounding, second-hit cuts, and cut coefficient normalization (Remark 4).
- **Excluded non-theorem empirical material**:
  - Section 4 (Tables 1–2 and Figure 2) and Appendix A, Remark 5 report wall-clock CPU timings comparing MATLAB, ConicBundle, and MOSEK on randomized instances and are outside the scope of formal mathematical proof.

## Section-to-Module Mapping

| Source Location (`arXiv:2311.09365v1`) | Lean Module | Key Declarations (`Papers.arxiv_2311_09365.*`) |
|:--- |:--- |:--- |
| Sections 1–2 (Eqs. (1a)–(2d)) & Section 3 (Eqs. (3)–(5)) | [`Defs.lean`](Papers/arxiv_2311_09365/Defs.lean) | `pcpLinearMap`, `pcpSlack`, `sdpCutVec`, `sdpCutRhs`, `IsSdpProgramFeasible`, `sdpFeasibleSet`, `sdpLpOuterSet`, `IsDualSdpFeasible`, `sdpRaySet`, `IsMaxSdpStep`, `IsUnboundedSdpRay`, `polytopeRayStepSet`, `IsFirstHitVec` |
| Section 2 & Appendix A (Remarks 1, 4) | [`CuttingPlaneLP.lean`](Papers/arxiv_2311_09365/CuttingPlaneLP.lean) | `IsDualSdpFeasible.dotProduct_le_frobInner`, `int_opt_eq_floor_of_sdpFeasibleSet_and_sdpLpOuterSet`, `firstHit_ray_separation_and_feasibility`, `sdpLpOuterSet_finset_optimal_or_exists_violated_cut`, `sdpLpOuterSet_cut_seq_iteration_bound`, `boxLinearCuts`, `sdpCutVec_sup_norm_normalize` |
| Sections 1–2 & Appendix A (Remark 3) | [`DualTraceLifts.lean`](Papers/arxiv_2311_09365/DualTraceLifts.lean) | `sdpFeasibleSet_eq_sdpLpOuterSet_univ`, `convex_sdpLpOuterSet`, `dotProduct_sumElim_le_inf_eigenvalues_of_posSemidef`, `zeroBorderMatrix`, `boundedTraceFamily`, `boundedTraceRhs_dotProduct_le_of_posSemidef` |
| Section 3 (Properties 1–2, Eqs. (7)–(9), (11)–(12)) | [`CongruenceDefs.lean`](Papers/arxiv_2311_09365/CongruenceDefs.lean) | `InColumnImage`, `IsCongruentExpansion`, `colConcat`, `projBlockX`, `projBlockD`, `colConcat_mul_projBlockX_mul_transpose`, `colConcat_mul_projBlockD_mul_transpose` |
| Section 3, Case A (Eqs. (3)–(5)) & Appendix A, Remark 4 (second-hit cuts) | [`SpectralProjection.lean`](Papers/arxiv_2311_09365/SpectralProjection.lean) | `sdpRaySet_eq_of_congruent`, `IsFirstHitVec.exists_lift`, `smallestEigenvalue`, `isMaxSdpStep_one_of_smallestEigenvalue_neg`, `exists_orthonormal_first_and_second_hit_one`, `choleskyFactor`, `isMaxSdpStep_of_posDef_smallestEigenvalue_neg`, `exists_firstHitVec_cholesky_of_smallestEigenvalue_neg` |
| Section 3, Case B (Eq. (6)) | [`CoreProjection.lean`](Papers/arxiv_2311_09365/CoreProjection.lean) | `LdltCoreIdx`, `ldltCoreFactor`, `ldltCoreSubmatrix`, `ldltCoreReducedDir`, `zeroPadCoreVec`, `isMaxSdpStep_of_ldlt_smallestEigenvalue_neg`, `exists_firstHitVec_ldlt_of_smallestEigenvalue_neg` |
| Section 3, QR active-column reduction (Eqs. (7)–(10)) | [`QrActiveReduction.lean`](Papers/arxiv_2311_09365/QrActiveReduction.lean) | `qrQMat`, `qrRMat`, `QrActiveIdx`, `qrActiveMatrix`, `qrCBar`, `qrMidMatrix`, `eq_colConcat_mul_projBlockD_mul_transpose`, `ldltCoreQr_decomp` |
| Section 3, Case C (Footnote 1, Eq. (11), Cases C.1 & C.2) | [`BlockDiagonalProjection.lean`](Papers/arxiv_2311_09365/BlockDiagonalProjection.lean) | `inColumnImage_mul_of_projBlockD_zero`, `projBlockG_eq_zero_of_ker_mul_le`, `posSemidef_fromBlocks_zero_zero_iff`, `sdpRaySet_projBlockD_zero`, `caseC1_unbounded_of_projBlockD_zero`, `caseC1_maxSdpStep_and_firstHit_of_projBlockD_zero`, `caseC2_maxSdpStep_zero_and_firstHit_of_projBlockD_zero`, `ldltCaseC1_unbounded`, `ldltCaseC1_maxSdpStep_and_firstHit`, `ldltCaseC2_maxSdpStep_zero_and_firstHit` |
| Section 3, Case D (Eq. (12), tricky case, two-step separation) & Appendix A, Remark 2 | [`GeneralProjection.lean`](Papers/arxiv_2311_09365/GeneralProjection.lean) | `sdpRaySet_eq_projBlockD`, `isMaxSdpStep_zero_of_diag_zero_offDiag_ne_zero`, `no_strict_hitVec_of_posSemidef_blockE`, `erratum1_trickyCase_counterexample`, `not_posSemidef_of_ge_of_not_posSemidef`, `twoStep_maxSdpStep_and_firstHit`, `inColumnImage_add_smul_of_posDef`, `pcpProjectionStep_fin_two_benchmark`, `pcpOptimal_fin_two_benchmark` |
| Root re-export | [`../arxiv_2311_09365.lean`](Papers/arxiv_2311_09365/) | Re-exports all modules above |
