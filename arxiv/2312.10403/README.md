# Generalizing the SVD of a Matrix under Non-Standard Inner Product (`arXiv:2312.10403v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Haibo Li, *"Generalizing the SVD of a matrix under non-standard inner product and its applications to linear ill-posed problems"* (`arXiv:2312.10403v1`, December 16, 2023), constructed under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) strictly inside `namespace Papers.arxiv_2312_10403`.

## Formalization Notes

The following minor statement discrepancies were found while formalizing `manuscript.tex` (`arXiv:2312.10403v1`). Each entry records the exact location in the source manuscript, a compiling Lean counterexample satisfying all standing assumptions, and the amended formulation proved in Lean 4.

### 1. Index Shift in Eq. (4.6) (line 469)

- **Source statement**: `manuscript.tex` line 469 states
  $$M^{-1} A^{\top} P_{k+1} = Q_k B_k^{\top} + \alpha_{k+1} q_k e_{k+1}^{\top}.$$
- **Note**: Comparing the `(k + 1)`-st column of both sides against Algorithm 1 line 450 (`\alpha_{k+1} q_{k+1} = M^{-1} A^{\top} p_{k+1} - \beta_{k+1} q_k`, which equals `Q_k B_k^{\top} e_{k+1} + \alpha_{k+1} q_{k+1}`), the rank-one remainder term involves `q_{k+1}` rather than `q_k`. With `q_k`, the formula fails whenever `\alpha_{k+1} \neq 0` since `q_k \perp_M q_{k+1}` are linearly independent unit vectors.
- **Counterexample**: `exists_wgkb_gkb2_index_counterexample` in `WeightedGKB.lean` (for `A = \mathrm{diag}(2, 1)`, `M = I_2`, `b = (1, 1)^{\top}`, `k = 1`).
- **Formalized statement**: `inv_mul_transpose_mul_wgkbPMat_eq` in `WeightedGKB.lean`:
  $$M^{-1} A^{\top} P_{k+1} = Q_k B_k^{\top} + \alpha_{k+1} q_{k+1} e_{k+1}^{\top}$$
  (with 0-based index `wgkbAlpha A M b k` and `wgkbQ A M b k` matching `1`-based `\alpha_{k+1}` and `q_{k+1}`).

### 2. Missing Scalar Entry and Index Typo in Proposition 4.1 (lines 486, 502, 507)

- **Source statement**: `manuscript.tex` line 486 states
  $$A^{\top}\bar{u}_i^{(k)} - \bar{\sigma}_i^{(k)} M \bar{v}_i^{(k)} = \alpha_{k+1} M q_{k+1} e_{k+1}^{\top},$$
  and lines 500–502 / 507 in the proof and stopping criterion write `\alpha_{k+1} M q_k e_{k+1}^{\top} y_i^{(k)}`.
- **Note**: In Eq. (4.9) (line 486), the trailing factor `y_i^{(k)}` (`e_{k+1}^{\top} y_i^{(k)} = y_{i, k+1}^{(k)}`, a scalar) is omitted—leaving a matrix-valued RHS (`M q_{k+1} e_{k+1}^{\top}`) equal to a vector-valued LHS—and in lines 500–502 and 507 `q_{k+1}` is misprinted as `q_k` (inherited from Eq. (4.6)).
- **Counterexample**: `exists_wgkb_prop4_1_counterexample` in `WeightedGKB.lean` witnesses that for `A = \mathrm{diag}(2, 1)`, `M = I_2`, `b = (1, 1)^{\top}`, `k = 1`, neither `(\alpha_2 y_{1,2}^{(1)}) M q_1` nor `\alpha_2 M q_2` agrees with `A^{\top} \bar{u}_1^{(1)} - \bar{\sigma}_1^{(1)} M \bar{v}_1^{(1)}`.
- **Formalized statement**: `wgkb_approx_triplet_residuals` in `WeightedGKB.lean` proves
  $$A^{\top} \bar{u}_i^{(k)} - \bar{\sigma}_i^{(k)} M \bar{v}_i^{(k)} = (\alpha_{k+1} e_{k+1}^{\top} y_i^{(k)}) M q_{k+1}.$$

### 3. Composite Simpson Quadrature Step Size in Section 6 (line 798)

- **Source statement**: `manuscript.tex` lines 781–798 partition `[t_1, t_2]` into `2l` uniform subintervals (`n = 2l + 1` nodes) and then print the quadrature weights on line 798 as
  $$\frac{h}{3}\{1, 4, 2, 4, 2, 4, \dots, 2, 4, 1\}, \qquad h = (t_2 - t_1)/n.$$
- **Note**: Because `[t_1, t_2]` is subdivided into `2l = n - 1` uniform subintervals of equal length (line 781), the correct step size is `h = (t_2 - t_1) / (n - 1) = (t_2 - t_1) / (2l)`. Using `h = (t_2 - t_1) / n` yields quadrature weights summing to `2l (t_2 - t_1) / (2l + 1) \neq t_2 - t_1`, failing to integrate the constant function `1` exactly.
- **Counterexample**: `exists_simpson_step_n_counterexample` in `WGKBRegularization.lean` (`l = 1`, `n = 3`, `[t_1, t_2] = [0, 1]`, where the weights sum to `2/3 \neq 1`).
- **Formalized statement**: `simpsonWeights` and `simpsonWeights_sum` in `TikhonovSPR.lean`, using `h = (t_2 - t_1) / (2l)` so that `\sum_{j=0}^{2l} w_j = t_2 - t_1` for all `l \ge 1`.

### 4. Generalized-Inverse Symmetry Condition in Section 3 (line 420)

- **Source statement**: `manuscript.tex` line 420 states that `A^{\dag_M}` is not a Moore–Penrose pseudoinverse "since `(A A^{\dag_M})^{\top} \neq A A^{\dag_M}`".
- **Note**: By `U^{\top} U = I_m`, `V^{\top} M V = I_n`, and `V V^{\top} = M^{-1}`, we actually have `A A^{\dag_M} = U \Sigma \Sigma^{\dag} U^{\top}`, which is always symmetric (`WeightedSVD.IsWeightedSVD.isSymm_mul_weightedPinv`). The fourth Moore–Penrose symmetry condition `(A^{\dag_M} A)^{\top} = A^{\dag_M} A` is the one that fails in general because `V^{\top} V \neq I_n` when `M \neq I_n`.
- **Counterexample**: `exists_weightedPinv_mul_not_symm` in `WeightedSVD.lean` constructs a diagonal SPD matrix `M = \mathrm{diag}(1, 4)` and `A` for which `(A^{\dag_M} A)^{\top} \neq A^{\dag_M} A`.

### 5. Vector Symbol Typos in Algorithm 2 (lines 539, 555)

- **Source statement**: `manuscript.tex` line 539 prints `\alpha_1 q_1 = M^{-1} A^{\top} q_1`, and line 555 prints `w_{i+1} = v_{i+1} - (\theta_{i+1}/\rho_i) w_i`.
- **Note**: Matching Algorithm 1 and the WLSQR Givens derivation, line 539 uses `p_1` (the normalized `b` vector) and line 555 uses the WGKB right Lanczos vector `q_{i+1}`. The recursion `wlsqrRec` in `WeightedLSQR.lean` uses `p_0` and `q_{i+1}` (0-indexed).

## Source & Attribution

- **Title**: *Generalizing the SVD of a matrix under non-standard inner product and its applications to linear ill-posed problems*
- **Author(s)**: Haibo Li
- **Copyright**: Copyright © 2023 Haibo Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.10403 (`arXiv:2312.10403v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **All mathematical definitions, constructions, lemmas, propositions, and theorems** in Sections 1–6 of `manuscript.tex` are formalized unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Numerical experiments (Section 6)**: All discretization formulas—composite Simpson quadrature coefficients and positive definite weight matrices (`simpsonCoeff`, `simpsonWeights`, `simpsonWeightMatrix`), uniform grids (`uniformGrid`), Fredholm quadrature discretization matrices (`fredholmQuadMatrix`), and all four benchmark integral kernels and exact solutions (`shawKernel`/`shawSol`, `phillipsPhi`/`phillipsKernel`/`phillipsSol`, `expProdKernel`/`expProdSol`, `greenKernel`/`greenSol`)—are formalized together with joint intended-domain checks combining Sections 3–6 (`exists_joint_simpson_fredholm_regularization_witness`, `exists_nondiagonal_spd_wsvd_wlsqr_witness`). Empirical MATLAB R2023b runtime plots (`./figs/*.eps`, not included in the arXiv source tarball) and benchmark tables (`Table 1`, `Table 2`) are outside the deductive mathematical scope.
- **Formalization notes**: Minor statement/index discrepancies discovered in the source manuscript are documented with compiling counterexamples and exact amended statements in `## Formalization Notes`.

## Module Map

| Module | Paper Coverage | Main Contents |
|:--- |:--- |:--- |
| [StandardSVD.lean](Papers/arxiv_2312_10403/StandardSVD.lean) | Sections 1–2 | Full SVD (Eqs. 1.1–1.2), Schatten `p`-norms (`p = 1, 2, ∞` endpoints & unitary invariance, Theorem 2.1), Eckart–Young–Mirsky (Theorem 2.2), Moore–Penrose least squares (Theorem 2.3), standard Tikhonov filter (Eq. 2.6) |
| [WeightedSVD.lean](Papers/arxiv_2312_10403/WeightedSVD.lean) | Section 3 | `M`-inner product, `‖x‖_M`, and `‖A‖_{M,2}` (Defs 3.1–3.2), orthogonal invariance (Prop 3.1), WSVD existence & structural properties (Theorem 3.1, Eqs. 3.3–3.6, range/null space), weighted Eckart–Young–Mirsky (Theorem 3.2), minimum-`M`-norm least squares & `A^{\dag_M}` (Theorem 3.3) |
| [WeightedGKB.lean](Papers/arxiv_2312_10403/WeightedGKB.lean) | Section 4 (WGKB) | Weighted adjoint `M⁻¹ Aᵀ`, Algorithm 1 (WGKB), 2- and `M`-orthonormality, Eqs. (4.5)–(4.6), Krylov subspace identity, Cholesky invariance, approximate WSVD triplet residuals (Prop 4.1) + counterexamples |
| [WeightedLSQR.lean](Papers/arxiv_2312_10403/WeightedLSQR.lean) | Section 4 (WLSQR) | Algorithm 2 (WLSQR) Givens QR recursion, `B_k` full column rank, `x_k = Q_k B_k^\dag (\beta_0 e_0)`, residual formula `‖Ax_k - b‖₂ = \bar{\phi}_k`, monotone residual decay, finite termination at `x_*` (Theorem 4.1) |
| [TikhonovSPR.lean](Papers/arxiv_2312_10403/TikhonovSPR.lean) | Sections 5–6 | Weighted Tikhonov objective & filtered WSVD global optimality/uniqueness (Theorem 5.1), SPR predicate & basis formula (Remarks 5.1–5.2), TWSVD, composite Simpson weight matrix (`PosDef`), Fredholm quadrature discretization & 4 test problems |
| [WGKBRegularization.lean](Papers/arxiv_2312_10403/WGKBRegularization.lean) | Sections 5–6 | WGKB–SPR equivalence, Morozov discrepancy principle, L-curve log-log coordinates, Algorithm 3 (early-stopped WLSQR), Cholesky–LSQR Krylov equivalence (Theorem 5.2), Simpson step counterexample & joint domain witnesses |

## Statement-by-Statement Correspondence

- **Eqs. (1.1)–(1.2)**: `fullSVD_eq_mul_sigmaMatrix_mul_transpose`, `fullSVD_transpose_mul_eq_sigmaMatrix`, `exists_fullSVD_transpose_mul_eq`
- **Theorem 2.1**: `schattenNorm`, `schattenSpectralNorm`, `schattenNorm_eq_tauCeti_schatten`, `schattenNorm_nonneg`, `schattenNorm_eq_zero_iff`, `schattenNorm_smul`, `schattenNorm_add_le`, `schattenNorm_orthogonal_mul_orthogonal`, `schattenNorm_one`, `schattenNorm_two`, `schattenSpectralNorm_eq_singularValue_zero`, `schattenSpectralNorm_eq_sSup_ratio`, `exists_attains_schattenSpectralNorm_ratio`
- **Theorem 2.2 (Eckart–Young–Mirsky)**: `rankKApprox`, `rank_rankKApprox_le`, `schattenSpectralNorm_sub_rankKApprox`, `singularValue_le_schattenSpectralNorm_sub_of_rank_le`, `eckartYoungMirsky_spectral`
- **Theorem 2.3 (Eq. (2.5)) & Eq. (2.6)**: `svdLeastSquaresSol`, `isLeastSquaresSol_svdLeastSquaresSol`, `norm_svdLeastSquaresSol_le`, `svdLeastSquaresSol_eq_pinv_mulVec`, `isLeastSquaresSol_min_norm_iff_eq_svdLeastSquaresSol`, `existsUnique_svdLeastSquaresSol`, `svdTikhonovSol`, `isLeast_tikhonovObjective_svdTikhonovSol`, `tikhonovObjective_eq_svdTikhonovSol_iff`
- **Definitions 3.1–3.2 & Proposition 3.1**: `weightedInner`, `weightedNorm`, `weightedLinOp`, `weightedOpNorm`, `IsMOrthogonal`, `opNorm_transpose_mul_eq_weightedOpNorm`
- **Theorem 3.1 (Eqs. (3.3)–(3.6))**: `WeightedSVD`, `WeightedSVD.IsWeightedSVD`, `exists_weightedSVD`, `canonicalWeightedSVD`, `WeightedSVD.IsWeightedSVD.eq_eval`, `WeightedSVD.IsWeightedSVD.mulVec_col_V_of_lt_min`, `WeightedSVD.IsWeightedSVD.transpose_mulVec_col_U_of_lt_min`, `WeightedSVD.IsWeightedSVD.range_mulVecLin_eq_span_U`, `WeightedSVD.IsWeightedSVD.ker_mulVecLin_eq_span_V`
- **Theorem 3.2 (Weighted Eckart–Young–Mirsky)**: `weightedRankKApprox`, `WeightedSVD.rank_weightedRankKApprox_le`, `WeightedSVD.IsWeightedSVD.weightedOpNorm_sub_weightedRankKApprox`, `WeightedSVD.IsWeightedSVD.le_weightedOpNorm_sub_of_rank_le`
- **Theorem 3.3 (Eqs. (3.8)–(3.10))**: `weightedMinNormLS`, `WeightedSVD.weightedPinv`, `WeightedSVD.IsWeightedSVD.weighted_ls_solution_set_iff`, `WeightedSVD.IsWeightedSVD.existsUnique_min_weightedNorm_ls`, `WeightedSVD.IsWeightedSVD.isSymm_mul_weightedPinv`, `exists_weightedPinv_mul_not_symm`
- **Algorithm 1 (Eqs. (4.5)–(4.6)) & Proposition 4.1 (Eqs. (4.8)–(4.9))**: `dotProduct_mulVec_eq_weightedInner_inv_mul_transpose`, `wgkbRec`, `wgkbPMat_transpose_mul_self`, `wgkbQMat_transpose_mul_mul_self`, `isMOrthogonal_wgkbQMat`, `mul_wgkbQMat_eq_wgkbPMat_mul_bidiag`, `inv_mul_transpose_mul_wgkbPMat_eq`, `span_wgkbQ_eq_krylovSubspace`, `wgkb_cholesky_invariance`, `wgkb_approx_triplet_residuals`
- **Algorithm 2 (Eq. (4.11)) & Theorem 4.1**: `wlsqrRec`, `injective_mulVec_wgkbBidiag`, `wlsqrIterate_eq_wgkbQMat_mulVec_pinv`, `euclidNorm_mulVec_wlsqrIterate_sub_eq_phiBar`, `euclidNorm_mulVec_wlsqrIterate_anti`, `wlsqr_terminates_at_min_weightedNorm_ls`
- **Theorem 5.1 (Eq. (5.1)), SPR (Eq. (5.2)), Remarks 5.1–5.2, TWSVD, Algorithm 3 (Eqs. (5.3)–(5.4)), & Theorem 5.2**: `weightedTikhonovObjective`, `weightedTikhonovSol`, `isLeast_weightedTikhonovObjective`, `weightedTikhonovObjective_eq_iff`, `IsSPRSol`, `sprBasisSol`, `existsUnique_isSPRSol_of_isMOrthonormalCols`, `isSPRSol_eye_krylov_iff`, `twsvdSol`, `isSPRSol_wsvd_subspace_twsvdSol`, `isSPRSol_wgkb_wlsqrIterate`, `isSPRSol_wgkb_krylov_wlsqrIterate`, `IsDiscrepancyStop`, `wlsqrDiscrepancyStop`, `wlsqrEarlyStop`, `wlsqrLCurvePoint`, `wlsqrIterate_eq_inv_mulVec_cholesky_lsqr`, `isSPRSol_cholesky_krylov_mulVec_wlsqrIterate`
- **Section 6 Quadrature & Test Problems**: `simpsonCoeff`, `simpsonWeights`, `simpsonWeights_sum`, `simpsonWeightMatrix`, `simpsonWeightMatrix_posDef`, `uniformGrid`, `fredholmQuadMatrix`, `shawKernel`, `shawKernel_neg_self`, `shawKernel_zero_zero`, `shawSol`, `phillipsPhi`, `phillipsKernel`, `phillipsSol`, `expProdKernel`, `expProdSol`, `greenKernel`, `greenSol`
