# Multi-functional OFDM Signal Design for Integrated Sensing, Communications, and Power Transfer

Lean 4 formalization of *Multi-functional OFDM Signal Design for Integrated Sensing,
Communications, and Power Transfer* (`arXiv:2311.00104v1`) by Yumeng Zhang, Sundar Aditya, and
Bruno Clerckx.

## Source & Attribution

- **Title**: *Multi-functional OFDM Signal Design for Integrated Sensing, Communications, and Power Transfer*
- **Author(s)**: Yumeng Zhang, Sundar Aditya, Bruno Clerckx
- **Copyright**: Copyright © 2023 Yumeng Zhang, Sundar Aditya, Bruno Clerckx (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.00104 (`arXiv:2311.00104v1`); arXiv eess.SP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Modules

All paper declarations live inside `namespace Papers.arxiv_2311_00104` and are re-exported by
`Papers/arxiv_2311_00104.lean`. Reusable Gaussian quadratic-form and complex-AWGN moment formulas
are formalized in the library leaf `PaperLib/Probability/Moments/GaussianQuadraticForm.lean`.

- `PaperLib/Probability/Moments/GaussianQuadraticForm.lean`: univariate non-central real
  Gaussian third and fourth moments, second and fourth norm moments under independent circularly
  symmetric complex Gaussian (CSCG) noise, and expectation, variance, and second-moment trace
  formulas for heteroscedastic non-centered real Gaussian quadratic forms.
- `Papers/arxiv_2311_00104/SignalModel.lean`: Definitions 1–3 (real, complex, symmetric/CSCG, and
  asymmetric complex Gaussian distributions) with existence witnesses, OFDM symbol vectors and
  power/mean matrices (`ofdmMeanVec`, `ofdmVarVec`, `ofdmPowerVec`, `ofdmUMat`, `ofdmPMat`),
  time-domain/CP/baseband/RF transmit models, and integer- and half-sample multipath sampling
  identities (§I.E, §II.A–B).
- `Papers/arxiv_2311_00104/ChannelMatrices.lean`: realification helpers, data-duration (`A_n`,
  `\tilde{A}_n`) and CP-duration (`B_{1,n}`, `B_{2,n}`, `B_n`, `D_n`, `E_n`, `B'_n` and tilde
  variants) channel matrices, positive semidefiniteness, Appendix B block-trace identities, and
  source-discrepancy counterexamples (§II.B, Appendix B).
- `Papers/arxiv_2311_00104/PoweringMoments.lean`: second- and fourth-order harvested-power moment
  derivations for data and CP sub-pulses (`eq_mean_OFDM`, `eq_4th_mean_OFDM`, `eq_4th_mean2_OFDM`,
  `eq_mean_CP`, `eq_mean4_CP`, `eq_4th_CP2`), total DC scaling metric `z_DC`
  (`eq_scaling_term1_eq_zDC`), unconditional non-degenerate joint witness
  `eq_scaling_term1_eq_zDC_joint_nonvacuity`, and CSCG noise-moment counterexamples (§II.B,
  Appendices A–B).
- `Papers/arxiv_2311_00104/SensingAndComm.lean`: sensing aISPLD metric (`\overline{UB}_{FAP}`
  and matrix reformulation `\widetilde{UB}_{FAP}`), zero-variance Remarks 3–4 minimization
  (`aISPLD_zero_var_le`, `aISPLD_uniform_zero_var_min`) and real/imaginary split invariance
  (`aISPLD_zero_var`, `aISPLD_zero_var_invariance`), communication achievable rate `R(\sigma)`
  (scalar and log-determinant forms) with concavity and strict concavity, and source-discrepancy
  counterexamples (§II.C–D).
- `Papers/arxiv_2311_00104/OptimizationP.lean`: ISCAP waveform design problem `(P1)` and its
  rank-1 relaxation, ADMM splitting `(P2)` and indicator-sum equivalence, convexity of `z_DC` in
  `P`, SCA linearizer `G^{(t)}`, convex square-root sensing upper bound
  `\widetilde{UB}_{FAP}^{(t)}(P)`, and convexity / strict convexity of QCQP `(P5)` (§III.A–B.1).
- `Papers/arxiv_2311_00104/OptimizationKKT.lean`: Lagrangian and KKT stationarity system for `(P5)`,
  closed-form off-diagonal and bordered-system diagonal updates, global optimality and strict
  uniqueness via `Optimization.IsStdKKT`, Algorithm 1 (`SCP-P`) bisection monotonicity in `u₂`,
  Algorithm 3 (`ADMM`) outer-loop fixed-point feasibility, unconditional non-degenerate joint
  witness `iscap_joint_nonvacuity` for `(P1)`, and scalar-broadcast counterexample (§III.B.1–2).
- `Papers/arxiv_2311_00104/OptimizationU.lean`: DC splitting of `-z_DC` in `U`, SCA gradient
  `J^{(t)}` and majorizer `-z_DC^{(t)}(U)`, monotone sensing threshold equivalence `r^{(l)}`,
  PSCA Cauchy–Schwarz linearization and equality characterization, convexity of `(P8)`, rank-1
  PSD extraction (`posSemidef_rank_one_eq_vecMulVec`, `admm_rank1_extraction`), and §III.B.2
  source-discrepancy counterexamples.
- `Papers/arxiv_2311_00104.lean`: umbrella module re-exporting all paper submodules.

Section IV (`sec_sim`, Wi-Fi Monte-Carlo numerical simulations and CVX plots) and Section V
(`sec_con`, prose summary) contain no mathematical theorem statements beyond the results proved in
Sections I–III and Appendices A–B.

## Formalization Notes

During formalization of `RadComPow_double_column.tex` (`arXiv:2311.00104v1`), several local
algebraic and indexing typos were identified. In each case, a concrete real-carrier counterexample
is formally proved under standard Lean axioms alongside the sharp mathematical repair and all
downstream results:

1. **Data-duration frequency channel and index offset** (`RadComPow_double_column.tex:312-319,
   328-331`, `eq_y_[n,m]`, `eq_y_[n,m]_tilde`, `arXiv:2311.00104v1`):
   - `h_{P,k}` (and `\tilde{h}_{P,k}`) is printed as `IDFT{a_l}_{(k)}` rather than `DFT{a_l}_{(k)}`,
     which reverses tap phases and disagrees with the convolution `∑_l a_l x_{CP}[n-l, m]`
     (counterexample: `Papers.arxiv_2311_00104.eq_y_data_typo_idft_counterexample`).
   - The IDFT row vector `f_n` on `K_G ≤ n ≤ K' - 1` omits the cyclic-prefix offset `n - K_G`
     (counterexample: `Papers.arxiv_2311_00104.eq_y_data_typo_index_counterexample`).
   - Repaired in `hFreq` and `AData` (evaluated at `n - K_G`), with the exact data-duration
     identities proved in `eq_y_data` and `eq_y_data_tilde`.

2. **CP-duration transform direction and index bound** (`RadComPow_double_column.tex:373-381`,
   `eq_com_b`–`eq_com_b2`, `arXiv:2311.00104v1`):
   - `b_{i,n}` is printed as `DFT{a_{CPi,n}}` rather than `IDFT{a_{CPi,n}}` (counterexample:
     `Papers.arxiv_2311_00104.eq_y_CP_typo_dft_counterexample`).
   - The support lower bound in `eq_com_b2` is printed as `K - K_G + n - 1 ≤ k ≤ K - 1` instead of
     `K - K_G + n + 1 ≤ k ≤ K - 1` matching line 368 (counterexample:
     `Papers.arxiv_2311_00104.eq_com_b2_typo_counterexample`).
   - Repaired in `aCP2`, `bCP1`, and `bCP2`, with the exact CP-duration identities proved in
     `eq_y_CP_idft`, `eq_y_CP`, and `eq_y_CP_tilde`.

3. **CSCG fourth-order noise coefficients and half-sample trace matrix**
   (`RadComPow_double_column.tex:342-349, 404-421, 936-938, 980`, `eq_4th_mean_OFDM`,
   `eq_4th_mean2_OFDM`, `eq_mean4_CP`, `eq_4th_CP2`, `arXiv:2311.00104v1`):
   - For circularly symmetric complex Gaussian noise $w \sim \mathcal{CN}(0, \sigma_{n_P}^2)$
     (independent real and imaginary parts $\mathcal{N}(0, \sigma_{n_P}^2 / 2)$),
     $\mathbb{E}[|z + w|^4] = \mathbb{E}[|z|^4] + 4\sigma_{n_P}^2 \mathbb{E}[|z|^2] +
     2\sigma_{n_P}^4$, rather than $+ 6\sigma_{n_P}^2 \mathbb{E}[|z|^2] + 3\sigma_{n_P}^4$
     (which are the coefficients for a real Gaussian of variance $\sigma_{n_P}^2$). Counterexamples
     on a concrete CSCG probability space:
     `Papers.arxiv_2311_00104.eq_4th_mean_OFDM_typo_counterexample` and
     `Papers.arxiv_2311_00104.eq_mean4_CP_typo_counterexample`.
   - Line 346 (`eq_4th_mean2_OFDM`) also prints `Tr(A_n P)` instead of `Tr(\tilde{A}_n P)` in the
     linear noise term (counterexample:
     `Papers.arxiv_2311_00104.eq_4th_mean2_OFDM_typo_A_counterexample`).
   - Repaired uniformly in `zData4`, `zData4Tilde`, `zCP4`, `zCP4Tilde`, and `zDC`, and propagated
     through all downstream derivatives and convexity/SCA theorems (`gradP_G`, `gradU_J`).

4. **Sensing metric index typo and zero-variance shorthand**
   (`RadComPow_double_column.tex:462-467, 479`, Remarks 3–4 and `eq_SPCA_UB`,
   `arXiv:2311.00104v1`):
   - Line 479 prints `f_n` instead of `f_r` in the definition of `f^{R/I}_{r,v}` (counterexample:
     `Papers.arxiv_2311_00104.aISPLDMatTypo_ne_aISPLD_witness`).
   - Remarks 3–4 write `\mu = p` as prose shorthand for the deterministic zero-variance case,
     whereas `eq_Gaussian_power_define` defines $p_i = \mu_i^2 + \sigma_i^2$, so zero variance
     corresponds to $p_i = \mu_i^2$ (counterexample:
     `Papers.arxiv_2311_00104.prose_mu_eq_p_counterexample`).
   - Repaired in `aISPLDMat`, `aISPLD_zero_var`, `aISPLD_zero_var_invariance`,
     `aISPLD_zero_var_le`, and `aISPLD_uniform_zero_var_min`.

5. **Communication channel matrix `H_C`** (`RadComPow_double_column.tex:505`,
   `eq_MI_communication`, `arXiv:2311.00104v1`):
   - Line 505 writes `H_C = diag(1_2 ⊗ [h_{C,0}, ..., h_{C,K-1}])` with complex gains `h_{C,k}`
     instead of squared magnitudes `|h_{C,k}|^2`, yielding a non-real determinant in general
     (counterexample: `Papers.arxiv_2311_00104.commChannelMatTypo_counterexample`).
   - Repaired in `commChannelMat`, with exact equivalence to `eq_MI_communication_scaler` proved
     in `commRateMat_eq_commRateScalar`.

6. **`(P5)` Lagrangian and diagonal KKT vector broadcast**
   (`RadComPow_double_column.tex:639, 674`, `eq_KKT_P`, `eq_p^D`, `arXiv:2311.00104v1`):
   - Line 639 includes an extraneous `-∑_n` prefix before `Tr((G^{(t)})^T P)` not present in
     `(P5)` (line 632) or its gradient (line 647); repaired in `lagrangianP5`.
   - Line 674 omits the all-ones vector `1` multiplying the scalar `-u_2 M(K_G M - 1)` in
     `q^{(t)}(u_2)` (non-degenerate counterexample under all standing OFDM constraints:
     `Papers.arxiv_2311_00104.eq_pD_scalar_typo_counterexample`); repaired in `kktDiagRHS` and
     verified in `gradLagrangianP5_diag`, `kktBorderedMat_mulVec_iff`, and `p5_isStdKKT`.

7. **`(P6)`–`(P8)` SCA surrogate, gradient `J^{(t)}`, sensing threshold `r^{(l)}`, and PSCA
   inequality** (`RadComPow_double_column.tex:736-748, 758, 763, 769`, `eq_SCP_P`,
   `eq_taylor_coeff_u`, `eq_UB_U_transform`, `eq_UB_U_radar`, `eq_optimization_P8`,
   `arXiv:2311.00104v1`):
   - `eq_SCP_P` omits the `3 k_4 / 4` factor and the `\tilde{A}_n` data-duration quadratic term in
     `z_{DC}^{(t)}(U)`, and `eq_optimization_P8` omits the leading minus sign on
     `-z_{DC}^{(t)}(U)` when minimizing (counterexample:
     `Papers.arxiv_2311_00104.zDC_TaylorU_typo_counterexample`); repaired in `zDC_TaylorU`,
     `objP8`, `neg_zDC_le_neg_TaylorU`, and `convexOn_objP8`.
   - `eq_taylor_coeff_u` prints `D_n^T` instead of `\tilde{D}_n^T` on the tilde trace term and
     uses the `3 σ_{n_P}^2` noise factor instead of `2 σ_{n_P}^2` (counterexample:
     `Papers.arxiv_2311_00104.gradU_J_typo_counterexample`); repaired in `gradU_J`.
   - Line 758 places `-Tr(P)` inside the sidelobe sum and omits the factor `M` in `-2 M r^{(l)}`
     (counterexample: `Papers.arxiv_2311_00104.r_l_typo_counterexample`); repaired in
     `aISPLDRadicalScalar` and `aISPLDMat_le_iff_diagSq_ge`.
   - `eq_UB_U_radar` writes the scalar `l₂`-norm `‖diag(U)‖` instead of the vector `diag(U)` (as
     used in `eq_optimization_P8_5`, line 770); interpreting the literal norm as scalar broadcast
     against `v` violates the inequality even for strictly positive-definite `U = I_2` and
     `v = (1, 1)` (counterexample:
     `Papers.arxiv_2311_00104.psca_norm_typo_counterexample`); repaired in
     `psca_cauchy_schwarz_ge`, `psca_cauchy_schwarz_eq_iff`, and
     `psca_linear_constraint_implies_diagSq_ge`.
