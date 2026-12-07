# Higher-Order Asymptotic Expansions and Finite Difference Schemes for the Fractional `p`-Laplacian

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Félix del Teso, María Medina, and Pablo Ochoa, *"Higher-order asymptotic expansions and finite difference schemes for the fractional p-Laplacian"* (`arXiv:2303.02502v1`; published in *Mathematische Annalen*).

## Source & Attribution

- **Title**: *Higher-order asymptotic expansions and finite difference schemes for the fractional p-Laplacian*
- **Author(s)**: Félix del Teso, María Medina, Pablo Ochoa
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2303.02502 (`arXiv:2303.02502` / `arXiv:2303.02502v1`, source TeX `2023-03-04-OrdersMVP.tex`); DOI: https://doi.org/10.1007/s00208-023-02748-x; Mathematische Annalen
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Verification status**: The entire formalization — all three supporting reusable `PaperLib` modules and all 25 modules under `Papers/arxiv_2303_02502/` — compiles with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms and no external conjecture assumptions.
- **Coverage**: Formalizes every compiled mathematical definition, lemma, theorem, corollary, and optimality remark in `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`), spanning arbitrary finite-dimensional real inner product spaces `E` (for the asymptotic expansion theory) and `EuclideanSpace ℝ (Fin d)` (for finite-difference discretizations and parabolic convergence), alongside non-vacuity and `[Nontrivial]` `d = 2` witnesses.
- **Statement discrepancies**: Seven local discrepancies in the compiled source statements are formally refuted by explicit standard-Lean-axioms counterexample theorems and sharply repaired across the downstream proofs; see [Formalization Notes](#formalization-notes).
- **Figures**:
  - Figure 1 (`UnifAllV7.png`, `UnifGradNonZeroV7.png`): visual phase diagrams of the expansion order `ν = γ + p(1 - s)` across `(p, s) ∈ (1, ∞) × (0, 1]` from Theorems 2.1 and 2.3; the exact piecewise formulas and optimality examples are formalized in `unifConvOrder`, `IsNoncritConvOrder`, and `OptimalityWitnesses.lean`.
  - Figure 2 (`p_1-s_mayor2pmayor3.jpg`): empirical log-log error plots for numerical simulations of truncated `φ(x) = max(0, x)^s` when `p(1 - s) ≥ 2` and `p ≥ 3`.

## Architecture & Module Map

All paper-specific declarations live strictly inside `namespace Papers.arxiv_2303_02502`, built on canonical shared carriers from `Mathlib`, `TauCeti`, and three paper-independent `PaperLib` modules:

### Supporting `PaperLib` Modules

| Module | Shared mathematical content |
| :--- | :--- |
| `PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.FractionalSphereMoments` | `PDE.negFracPLaplacianPV`, `PDE.fracPLaplacianPV`, `PDE.symmSecondDiffPLap`, `PDE.unitSphereProjMoment`, `PDE.kappaPLap`, `PDE.asympExpPLapConst`, `PDE.asympExpFracPLapConst`, `PDE.asympExpFracPLap`, `PDE.asympExpPLapSphere`, `PDE.asympExpPLapBall`, spherical Beta moments, `d = 1` specialization, and the `p = 2` bridge `PDE.fracLaplacianPointwise_eq_kernelConst_mul_fracPLaplacianPV` |
| `PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.FractionalPolarMoments` | Weighted polar integrability and exact ball/annulus directional Beta-moment identities (`PDE.setAverage_ball_abs_inner_direction_rpow`, `PDE.integral_ball_abs_inner_direction_rpow_div_norm`, `PDE.integral_euclidean_rpow_mul_quad`) |
| `PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.FractionalPointwise` | Symmetrization and exterior-tail cancellation (`PDE.asympExpPLapSphere_eq_half_symm`, `PDE.asympExpPLapBall_eq_half_symm`, `PDE.negFracPLaplacianPV_sub_asympExpFracPLap`), Hessian `p`-Laplace identities (`PDE.asympExpFracPLapConst_mul_integral_ball_hessian_eq_classicalPLaplacian`), Step-4 splitting (`PDE.negFracPLaplacianPV_sub_asympExpFracPLap_sub_classicalPLaplacian`), and `d = 1, 2` witnesses |

### `Papers/arxiv_2303_02502/` Modules (`25` modules)

1. **Part I — Asymptotic Mean-Value Expansions & Optimality**:
   - `ScalarInequalities.lean`: `IsBoundedContDiffOn`, `iteratedFDerivSupNorm`, `boundedContDiffNorm`, `gradInfNorm`, `noncritRadius`, ball Taylor bounds, and scalar `pLaplaceVec` expansions.
   - `AsymptoticConeMoments.lean`: directional gradient moment bounds (Lemma 3.1), Hessian identities (Lemma 3.2), `gradQuadCone`, spherical cap Beta bounds, and fourth-order Taylor decompositions.
   - `AsymptoticSupercubic.lean`: pointwise and local/PV expansions for `4 ≤ p` (Lemma 3.3, Theorem 3.4) and `3 ≤ p < 4` (Lemma 3.5, Lemma 3.6, Theorem 3.7).
   - `AsymptoticSubcubic.lean`: pointwise and local/PV expansions for `2 ≤ p ≤ 3`, `2 < p < 3` (Lemma 3.8, Lemma 3.9, Theorem 3.10), and `1 < p < 2` (Lemma 3.11, Theorem 3.12).
   - `AsymptoticExpansion.lean`: `p = 2` quadratic case, Step-4 exterior bridge, 1D quadratic theory (Lemma 3.13, Theorem 2.5 on `ball x₀ (R / 2)`), `unifConvOrder` & `asympExp_uniform_convergence` (Theorem 2.1), `IsNoncritConvOrder` & `asympExp_noncrit_convergence` (Theorem 2.3), and `d = 2` witnesses.
   - `OptimalityWitnesses.lean`: optimality of expansion exponents (Remarks 2.2 and 2.4) via `optimalityProfileQuad` (`\min(x^2, 1)`) and `optimalityProfileExp` (`\min(e^x, 2)`).
2. **Part II — Finite-Difference Discretizations & Optimal Convergence Orders**:
   - `DiscretizationTiling.lean`: `tilingBall`, near-origin and exterior quadrature functionals, `discreteFracPLapInt`, `discreteFracPLapMid`, and near-origin shell error bounds.
   - `DiscretizationQuadrature.lean`: near-origin ball quadrature bounds (Lemma 4.1) and subquadratic critical-point counterexample (`not_symmBallIntegral_sub_tilingBallIntegral_without_noncrit`).
   - `DiscretizationTailShell.lean`: exterior shell bounds (`|T_r^s - \tilde{T}_r^s|`).
   - `DiscretizationShellCounterexample.lean`: subquadratic exterior shell counterexample (`not_tailIntegral_sub_tilingTailIntegral_without_noncrit`).
   - `DiscretizationTailKernels.lean`, `DiscretizationTailSummation.lean`, `DiscretizationTail.lean`: cube decompositions, first/second-order kernel bounds, annulus lattice summation without `|\log r|` loss at `p = 2 / (1 - s)`, and repaired Lemmas 4.2 and 4.3.
   - `DiscretizationTailOscillation.lean`, `DiscretizationTailCounterexamples.lean`: oscillatory `C^∞ ∩ L^∞` counterexample `not_estT1_without_global_lipschitz` showing global Lipschitz regularity is needed for quantitative `O(h)` exterior rates when `p ≥ 2 / (1 - s)`.
   - `DiscretizationErrorRates.lean`: unified `(r, h)` error scale `discErrRate` and master operator bounds across uniform, non-critical, and 1D regimes.
   - `DiscretizationOrders.lean`: scaling `r ≍ h^μ` across Cases (i)–(iii) of the orders-of-convergence subsection of Section 4.
   - `DiscretizationConvergence.lean`: continuous-only `o_h(1)` outer quadrature error, Theorem 2.6 (`discretization_conv_unif`, `discretization_conv_noncrit`, `discretization_conv_one_dim`), continuity counterexample `not_discretization_conv_unif_without_continuous`, `TendstoUniformlyOn` rate corollaries, and `d = 2` witness.
3. **Part III — Explicit Parabolic Finite-Difference Scheme & Viscosity Convergence**:
   - `ParabolicScheme.lean`: lattice `gridPoint`/`gridCube`, scheme weights `schemeWeightInt`/`schemeWeightMid` (`IsSchemeWeightFamily`), moment scale `weightMomentScale`, near-`1` counterexample `not_lem_propwe_verbatim_near_one`, sharp repaired moment bounds (Lemma 5.1), `IsBoundedHolderData`, and `ℓ^∞` well-posedness (Lemma 5.2, `existsUnique_bounded_gridSchemeSol`).
   - `ParabolicStability.lean`: non-circular CFL condition `IsCFLAdmissible` (Assumption `(A_CFL)`, Eq. (2.16), `relation_cfl_tau`), near-`1` verbatim CFL counterexample `not_cfl_verbatim_near_one`, spatially continuous scheme `spaceSchemeSol`, and `L^∞` contraction helpers.
   - `ParabolicRegularity.lean`: uniform spatial `L^∞` and Hölder bounds `spaceSchemeSol_isBoundedHolderData` (Lemma 5.3), joint-CFL continuous dependence `spaceSchemeSol_sub_le` (Lemma 5.4) with counterexample `not_spaceSchemeSol_sub_le_without_joint_cfl`, and temporal regularity `spaceSchemeSol_time_scale_le`, `spaceSchemeSol_time_holder` (Lemma 5.5).
   - `ParabolicInterpolation.lean`: piecewise-linear temporal interpolation `interpSchemeSol`, Arzelà–Ascoli subsequence compactness (Corollary 5.6, `exists_subseq_tendstoLocallyUniformly_interpSchemeSol`), global-touching viscosity solution definitions `IsParabolicFracPLapVisc{Supersol,Subsol,Sol}` (Definition 5.1), and the touching-domain counterexamples (`not_verbatim_local_viscSupersol_zero`, `not_discontinuous_Ioo_viscSupersol_zero`, `not_isParabolicFracPLapViscSupersol_jump_down`).
   - `ParabolicViscPassage.lean`: `a = s` CFL specialization (`cflBound_eq_of_holder_eq_frac`), discrete Euler comparison step `discrete_euler_ineq_at_touch`, moving-point nonlocal consistency `tendsto_discreteNonlocalOp_negFracPLaplacianPV`, and smooth cutoff strictifiers `viscTestStrictifier`.
   - `ParabolicFixedRadiusCounterexample.lean`: fixed-radius (`r = 1/4`) counterexample `not_parabolic_convergence_fixed_radius` demonstrating necessity of `r_k → 0⁺` in Theorem 2.8.
   - `ParabolicConvergence.lean`: convergence of `h_k, τ_k → 0⁺` from `r_k → 0⁺`, subsequence viscosity convergence (`exists_subseq_viscSol_parabolic`, Theorem 2.8), unconditional viscosity existence (`exists_viscSol_parabolic`), and a non-constant `d = 2` witness (`witness_exists_viscSol_parabolic_dim2`).

## Source Claim Coverage (`2023-03-04-OrdersMVP.tex`)

| Source item | Main Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Eqs. (2.1)–(2.2) (`2023-03-04-OrdersMVP.tex:369-375`) | `PDE.asympExpFracPLap`, `PDE.asympExpPLapSphere`, `PDE.asympExpPLapBall` | Formalized |
| Theorem 2.1, Eqs. (2.3)–(2.5) (`2023-03-04-OrdersMVP.tex:379-396`) | `unifConvOrder`, `asympExp_uniform_convergence` | Formalized |
| Remarks 2.2 & 2.4 (`2023-03-04-OrdersMVP.tex:397-414, 438-441`) | `optimalityProfileQuad`, `optimalityProfileExp`, `abs_sub_*_optimalityProfileQuad`, `exists_abs_sub_*_optimalityProfileExp` | Formalized |
| Theorem 2.3, Eqs. (2.6)–(2.9) (`2023-03-04-OrdersMVP.tex:416-437`) | `IsNoncritConvOrder`, `noncritRadius`, `asympExp_noncrit_convergence` | Formalized |
| Eq. (2.10), Theorem 2.5, Lemma 3.13 (`2023-03-04-OrdersMVP.tex:464-477, 1123-1132`) | `PDE.asympExpPLapSphere_eq_of_finrank_eq_one`, `noncritRadius1D`, `asympExp_one_dim_convergence` | Formalized |
| Eqs. (2.12)–(2.13) (`2023-03-04-OrdersMVP.tex:484-490`) | `discreteFracPLapInt`, `discreteFracPLapMid`, `tailWeightInt`, `tailWeightMid` | Formalized |
| Theorem 2.6 (`2023-03-04-OrdersMVP.tex:493-497`) | `discretization_conv_unif`, `discretization_conv_noncrit`, `discretization_conv_one_dim` | Repaired (`Continuous φ`, `not_discretization_conv_unif_without_continuous`, see Formalization Notes #2) |
| Eqs. (2.14)–(2.15), (2.17), Assumptions `(A_{u_0,f})` & `(A_ω)` (`2023-03-04-OrdersMVP.tex:507-531, 554-560`) | `IsBoundedHolderData`, `IsSchemeWeightFamily`, `discreteNonlocalOp`, `gridSchemeSol`, `existsUnique_bounded_gridSchemeSol` | Formalized |
| Assumption `(A_CFL)`, Eq. (2.16), Remark 2.7 (`2023-03-04-OrdersMVP.tex:536-550`) | `IsCFLAdmissible`, `cflConst`, `cflBound`, `cflBound_eq_of_holder_eq_frac`, `relation_cfl_tau` | Repaired (`not_cfl_verbatim_near_one`, see Formalization Notes #4) |
| Theorem 2.8 (`2023-03-04-OrdersMVP.tex:562-569`) | `exists_subseq_viscSol_parabolic`, `exists_viscSol_parabolic` | Repaired (`Tendsto r atTop (𝓝 0)`, `not_parabolic_convergence_fixed_radius`, see Formalization Notes #7) |
| Lemma 3.1, Lemma 3.2 (`2023-03-04-OrdersMVP.tex:600-651`) | `pv_setAverage_grad_direction_rpow_le`, `integral_ball_hessian_div_norm_eq_classicalPLaplacian`, `hessian_pv_and_meanValue_eq_classicalPLaplacian` | Formalized |
| Lemmas 3.3, 3.5, 3.6, 3.8, 3.9, 3.11 & Theorems 3.4, 3.7, 3.10, 3.12 (`4 ≤ p`, `3 ≤ p < 4`, `2 < p < 3`, `1 < p < 2`; `2023-03-04-OrdersMVP.tex:696-1115`) | `AsymptoticSupercubic`, `AsymptoticSubcubic` | Formalized |
| Lemma 4.1 (`2023-03-04-OrdersMVP.tex:1172-1183`) | `abs_symmBallIntegral_sub_tilingBallIntegral_le`, `abs_tilingBallIntegral_sub_discreteBallSum_le` | Repaired (`not_symmBallIntegral_sub_tilingBallIntegral_without_noncrit`, see Formalization Notes #1) |
| Lemma 4.2, Lemma 4.3 (`2023-03-04-OrdersMVP.tex:1214-1266`) | `abs_tailIntegral_sub_tilingTailIntegral_le`, `abs_tilingTailIntegral_sub_discreteTailSumInt_le`, `abs_tilingTailIntegral_sub_discreteTailSumMid_le` | Repaired (`not_tailIntegral_sub_tilingTailIntegral_without_noncrit`, `not_estT1_without_global_lipschitz`, see Formalization Notes #1–2) |
| Section 4 orders-of-convergence subsection, Cases (i)–(iii) (`2023-03-04-OrdersMVP.tex:1310-1350`) | `discErrRate_case_*`, `discreteFracPLap*` scaling theorems | Formalized (see Formalization Notes #2) |
| Lemma 5.1, Lemma 5.2 (`2023-03-04-OrdersMVP.tex:1379-1422`) | `exists_tsum_moment_le_global`, `exists_tsum_moment_le_weightMomentScale`, `existsUnique_bounded_gridSchemeSol` | Repaired (`not_lem_propwe_verbatim_near_one`, see Formalization Notes #3) |
| Lemma 5.3, Lemma 5.4 (`2023-03-04-OrdersMVP.tex:1440-1449, 1521-1526`) | `spaceSchemeSol_isBoundedHolderData`, `spaceSchemeSol`, `spaceSchemeSol_sub_le` | Repaired (joint CFL, `not_spaceSchemeSol_sub_le_without_joint_cfl`, see Formalization Notes #5) |
| Lemma 5.5 (`2023-03-04-OrdersMVP.tex:1529-1539`) | `spaceSchemeSol_time_scale_le`, `spaceSchemeSol_time_holder` | Repaired (large-`t_k` branch, see Formalization Notes #5) |
| Section 5 time interpolation, Corollary 5.6 (`2023-03-04-OrdersMVP.tex:1596-1613`) | `interpSchemeSol`, `interpSchemeSol_eq_euler`, `exists_subseq_tendstoLocallyUniformly_interpSchemeSol` | Repaired (`j < N`, see Formalization Notes #6) |
| Definition 5.1 & Theorem 2.8 discrete Euler comparison (`2023-03-04-OrdersMVP.tex:1617-1678`) | `IsParabolicFracPLapViscSol`, `discrete_euler_ineq_at_touch` | Repaired (`not_verbatim_local_viscSupersol_zero`, see Formalization Notes #6) |

## Formalization Notes

Each note below records a locally repairable statement discrepancy encountered in `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`; published in *Mathematische Annalen*, DOI: `https://doi.org/10.1007/s00208-023-02748-x`): the formalization proves a concrete counterexample theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) establishing why the literal hypothesis set is insufficient, and proves the corresponding sharp repaired statement and all downstream results.

### 1. Non-critical gradient requirement for subquadratic (`1 < p < 2`) shell quadrature rates (Lemmas 4.1 and 4.2)

- **Source location**: `2023-03-04-OrdersMVP.tex:1172-1205` (Lemma 4.1) and `2023-03-04-OrdersMVP.tex:1214-1257` (Lemma 4.2), under the standing assumptions of Section 4 (`2023-03-04-OrdersMVP.tex:1162-1171`).
- **Discrepancy**: Lemma 4.1 states unconditionally for all `p > 1` that `|A_r(x) - \tilde{A}_r(x)| = O(r^{p+d-1} h)`, and Lemma 4.2 states unconditionally for all `p > 1` that `|T_r^s(x) - \tilde{T}_r^s(x)| = O(h r^{p-1-sp})`. Both proofs rely on `|\phi(x+y) - \phi(x)| \ge c |y|`, which fails at critical points when `1 < p < 2`: near `0`, `|\phi(x+y) - \phi(x)|^{p-2}` scales like `|y|^{2(p-2)}` rather than `|y|^{p-2}`, so the symmetric shell difference `|\phi(x+y) - \phi(x) + (\phi(x-y) - \phi(x))| \cdot |y|^{-(d+sp)}` can reach `O(r^{2(p-1) - 1} h)` in `|A_r - \tilde{A}_r|` and `O(r^{p-2-sp} h)` in `|T_r^s - \tilde{T}_r^s|`. Specifically, for `d = 1`, `p = 3/2`, and `φ(z) = \sin(z_0)^2` (`∇ φ(0) = 0`), along `h = r / 4` one gets `|A_r(0) - \tilde{A}_r(0)| \asymp r^2 \neq O(r^{5/2})` and `|T_r^s(0) - \tilde{T}_r^s(0)| \asymp r^{1/2 - 3s/2} \neq O(r^{3/2 - 3s/2})`.
- **Counterexamples**:
  - `Papers.arxiv_2303_02502.not_symmBallIntegral_sub_tilingBallIntegral_without_noncrit` (`Papers/arxiv_2303_02502/DiscretizationQuadrature.lean`)
  - `Papers.arxiv_2303_02502.not_tailIntegral_sub_tilingTailIntegral_without_noncrit` (`Papers/arxiv_2303_02502/DiscretizationShellCounterexample.lean`)
- **Formalized repairs**:
  - Sharp conditional shell bounds under `2 ≤ p ∨ 0 < gradInfNorm (Metric.ball x₀ R) φ`: `abs_symmBallIntegral_sub_tilingBallIntegral_le` (`DiscretizationTiling.lean`) and `abs_tailIntegral_sub_tilingTailIntegral_le` (`DiscretizationTailShell.lean`).
  - Unconditional uniform shell bounds (`O(r^{p+d-2} h)` and `O(h r^{p-2-sp})`) valid for all `1 < p` without gradient assumptions: `abs_symmBallIntegral_sub_tilingBallIntegral_unif_le` (`DiscretizationTiling.lean`) and `abs_tailIntegral_sub_tilingTailIntegral_unif_le` (`DiscretizationTailShell.lean`).

### 2. Global Lipschitz regularity in exterior quadrature (Lemmas 4.2 and 4.3), logarithmic-loss avoidance at `p = 2 / (1 - s)`, and `Continuous φ` in Theorem 2.6

- **Source location**: `2023-03-04-OrdersMVP.tex:493-497` (Theorem 2.6), `2023-03-04-OrdersMVP.tex:1162-1294` (Section 4 standing regularity, Lemma 4.2, and Lemma 4.3), and `2023-03-04-OrdersMVP.tex:1310-1350` (Subsection 4.1 Cases (i)–(iii)).
- **Discrepancy**: Section 4 assumes only `φ ∈ C_b^4(B_R(x)) ∩ L^∞(ℝ^d)`. Without control on oscillations of `φ` outside `B_R(x)`, lattice sampling `φ(x + y_α)` can oscillate arbitrarily inside each exterior cube `Q_α`. In fact, for `d = 1`, `p = 4`, `s = 1/2` (so `p ≥ 2 / (1 - s) = 4`), there exists a globally `C^∞` and globally bounded oscillatory-bump function `φ ∈ C_b^4(B_{1/2}(0)) ∩ C^∞(ℝ) ∩ L^∞(ℝ)` for which `|\tilde{T}_r^s(0) - \tilde{T}_{r,i}^{s,h}(0)|` fails `O(h)` for both `i = 1` and `i = 2`. Moreover, `φ ∈ C_b^4(B_R(x)) ∩ L^∞(ℝ^d)` alone allows measurable exterior discontinuities: in `d = 1`, `s = 1/2`, `p = 2`, the Dirichlet indicator `φ(z) = 1` if `1 ≤ |z_0| ∧ z_0 ∈ ℚ` (and `0` otherwise) satisfies `φ = 0` on `B_{1/2}(0)` and `φ = 0` a.e. on `ℝ` (`fracPLaplacianPV = 0`), yet `discreteFracPLapInt (1/2) 2 h (h^μ) φ 0 ≤ -1/16` along `h_n = 1 / (n + 1) → 0⁺`, refuting `o_h(1)` quadrature convergence in Theorem 2.6 without global continuity. Separately, in the proofs of Lemmas 4.2 and 4.3, integrating `|y|^{p - 2 - d - sp}` over `B_{3/2} \setminus B_{r/2}` gives `O(h |\log r|)` rather than `O(h)` at the borderline `p = 2 / (1 - s)` (`p - 2 - sp = 0`) unless cancellation on `Q_α` is used. Notice also that `0 < R ∧ R < 1` in `asympExp_noncrit_convergence`, `asympExp_one_dim_convergence`, and `discretization_conv_{unif,noncrit,one_dim}` directly matches `0 < R < 1` in TeX Theorems 2.1, 2.3, 2.5, and 2.6 (`2023-03-04-OrdersMVP.tex:387-497`).
- **Counterexamples**:
  - `Papers.arxiv_2303_02502.not_estT1_without_global_lipschitz` (`Papers/arxiv_2303_02502/DiscretizationTailCounterexamples.lean`)
  - `Papers.arxiv_2303_02502.not_discretization_conv_unif_without_continuous` (`Papers/arxiv_2303_02502/DiscretizationConvergence.lean`)
- **Formalized repairs**:
  - Quantitative exterior quadrature bounds under `LipschitzWith L_φ φ` (avoiding the spurious `|\log r|` factor at `p = 2 / (1 - s)` by cube symmetrization on `gridCube h 0`): `abs_tilingTailIntegral_sub_discreteTailSumInt_le`, `abs_discreteTailSumInt_sub_discreteTailSumMid_le`, and `abs_tilingTailIntegral_sub_discreteTailSumMid_le` (`DiscretizationTail.lean`).
  - Qualitative uniform convergence in Theorem 2.6 under only global `Continuous φ` and `BddAbove ((fun z ↦ |φ z|) '' Set.univ)` (without requiring global Lipschitz continuity): `outer_cube_int_error_tendsto_zero_of_continuous`, `discretization_conv_unif`, `discretization_conv_noncrit`, and `discretization_conv_one_dim` (`DiscretizationConvergence.lean`).
  - Note on the orders-of-convergence subsection of Section 4: in Case (i) with `p(1 - s) ≥ 2` and `μ = 1` (`r ≍ h`), preserving the mesh-ratio condition `h ≤ r / 4` (for `i = 1`) and `h ≤ r / (4 √d)` (for `i = 2`) from Lemmas 4.1, 4.2, and 4.3 explicitly requires `c₁ ≥ 4` (resp. `c₁ ≥ 4 √d`), which is recorded in `discreteFracPLapInt_unif_supercubic_ge_two_order_one` and `discreteFracPLapMid_unif_supercubic_ge_two_order_one` (`DiscretizationOrders.lean`).

### 3. Near-`1` singularity of the weight moment scale `S_ν(r)` at `ν = s p` (Lemma 5.1(b))

- **Source location**: `2023-03-04-OrdersMVP.tex:1371-1388`, definition of `S_ν(r)` and Lemma 5.1(b).
- **Discrepancy**: For `ν = s p`, `S_ν(r) = |\log r| → 0` as `r → 1⁻`, whereas the lattice sum `∑_{0 < |y_α| < 1} |y_α|^{sp} ω_α` stays bounded away from `0` near `r = 1⁻`. For example, when `d = 1`, `p = 3`, `s = 1/3` (`ν = sp = 1`), and `h = r / 4`, the single point `α = 1` contributes `≥ 1/8` as `r → 1⁻`, contradicting `≤ C_{s,p,d} |\log r|` for any fixed `C_{s,p,d}`.
- **Counterexample**:
  - `Papers.arxiv_2303_02502.not_lem_propwe_verbatim_near_one` (`Papers/arxiv_2303_02502/ParabolicScheme.lean`)
- **Formalized repairs**:
  - Globally on `r ∈ (0, 1)`, using `weightMomentScale` with `1 + |\log r|` at `ν = sp`: `exists_tsum_moment_le_global` (`ParabolicScheme.lean`).
  - Preserving the exact `S_ν(r)` scale (with `|\log r|`) on any compactly interior interval `r ∈ (0, r₀]` for `r₀ ∈ (0, 1)` (in particular `r₀ = e⁻¹`, where `|\log r| ≥ 1`): `exists_tsum_moment_le_weightMomentScale` and `exists_weightSumConst` (`ParabolicScheme.lean`).

### 4. CFL stability bound near `r = 1⁻` and non-circular definition of `K_{s,p,d}` (Assumption `(A_CFL)`, Eq. (2.16))

- **Source location**: `2023-03-04-OrdersMVP.tex:535-546` (CFL hypothesis `(A_CFL)` and Eq. (2.16)), together with Lemma 5.5 (`2023-03-04-OrdersMVP.tex:1529-1539`).
- **Discrepancy**:
  1. For `a ≥ sp / (p - 1)`, the verbatim bound `τ ≤ K_{s,p,d} r^a / |\log r|` permits arbitrarily large `τ` as `r → 1⁻` because `|\log r| → 0`, breaking nonnegativity of `1 - τ (p - 1) ∑ |u₀(x + y_β) - u₀(x)|^{p-2} ω_β` and the spatial Hölder preservation estimate in Lemma 5.3 (`2023-03-04-OrdersMVP.tex:1440-1449`).
  2. Eq. (2.16) defines `K_{s,p,d}` in terms of `\tilde{K}_2` from Lemma 5.5, while Lemma 5.5 assumes `(A_CFL)` (creating a formal circularity between `K_{s,p,d}` and `\tilde{K}_2`).
- **Counterexample**:
  - `Papers.arxiv_2303_02502.not_cfl_verbatim_near_one` (`Papers/arxiv_2303_02502/ParabolicStability.lean`)
- **Formalized repairs**:
  - Restricting `r ∈ (0, e⁻¹]` (where `|\log r| ≥ 1`, `S_ν(r) ≥ 1`, and `τ < 1`) in `IsCFLAdmissible` (`ParabolicStability.lean`).
  - Defining `timeStepDerivConst` directly and non-circularly from `(s, p, d, a, u₀)` via `weightSumConst`, `dataConst a u₀`, and `bumpKernelConst d` (`timeStepDerivConst`, `cflConst`, `cflBound`, `relation_cfl_tau` in `ParabolicStability.lean`).

### 5. Joint CFL assumption in continuous dependence (Lemma 5.4) and large-`t_k` estimate in temporal regularity (Lemma 5.5)

- **Source location**: `2023-03-04-OrdersMVP.tex:1521-1526` (Lemma 5.4) and `2023-03-04-OrdersMVP.tex:1529-1584` (Lemma 5.5).
- **Discrepancy**:
  1. Lemma 5.4 states `\|U^j - \tilde{U}^j\|_{L^∞} ≤ \|u₀ - \tilde{u}₀\|_{L^∞} + t_j \|f - \tilde{f}\|_{L^∞}` assuming `(A_CFL)` once, whereas `cflBound` for `(u₀, f) = (0, 0)` permits a fixed positive step `τ = cflBound ... 0 0 r > 0` independent of `v₀`. Without joint CFL admissibility for `(v₀, g)`, choosing a sufficiently tall bounded Lipschitz tent `v₀ x = M max(0, 1 - |x_0| / h)` (`M = 3 / (τ ∑_{β ≠ 0} ω_β)`, `g = 0`) yields `|U^1(0) - \tilde{U}^1(0)| = 2 M > M = \|u₀ - v₀\|_{L^∞} + t_1 \|f - g\|_{L^∞}` in a single step (`not_spaceSchemeSol_sub_le_without_joint_cfl`).
  2. In Lemma 5.5, the mollification step chooses `δ = (C / (2 L_{u₀}^{2-p}) t_k)^{1 / (2 + (1-a)(p-2))}` and implicitly uses `δ ≤ 1` in `1 ≤ δ^{(a-1)(p-2) + a - 2}` (which can fail when `L_{u₀}^{p-2} t_k > 1`).
- **Counterexample**:
  - `Papers.arxiv_2303_02502.not_spaceSchemeSol_sub_le_without_joint_cfl` (`Papers/arxiv_2303_02502/ParabolicRegularity.lean`)
- **Formalized repairs**:
  - `spaceSchemeSol_sub_le` (`ParabolicRegularity.lean`) carries explicit `IsCFLAdmissible` hypotheses for both `(u₀, f)` and `(v₀, g)` (with `IsCFLAdmissible.mono_data` handling comparison against `(0, f)` or mollified data `u₀,δ`).
  - In `spaceSchemeSol_time_holder` (`ParabolicRegularity.lean`), when `L_{u₀}^{p-2} t_k ≥ 1`, the large-`t_k` regime compares against the zero-initial-data solution `(0, f)` via `spaceSchemeSol_sub_le` and `spaceSchemeSol_time_scale_le` (`timeStepDerivConst ... 0 = 0`), yielding a uniform constant `K > 0` independent of `T`.

### 6. Global spatial touching and test-function continuity in nonlocal viscosity solutions (Definition 5.1) and interpolation index range (Section 5)

- **Source location**: `2023-03-04-OrdersMVP.tex:1617-1623` (Definition 5.1) and `2023-03-04-OrdersMVP.tex:1596-1599` (continuous-time interpolation Eq. (5.13) preceding Corollary 5.6).
- **Discrepancy**:
  1. Definition 5.1 checks the test-function inequality `φ(x, t) ≤ u(x, t)` (resp. `≥`) only locally on `B_R(x₀) × (t₀ - R, t₀)` and only assumes `φ ∈ C_b^4(B_R(x₀) × (t₀ - R, t₀ + R)) ∩ L^∞(\overline{Q_T})`. Because `(-\Delta)_p^s φ(x₀, t₀)` is a global integral over `ℝ^d` at the slice `t = t₀`:
     - Under local-only spatial touching, a continuous bounded test function `φ` can satisfy `φ ≤ 0` on `B_R(x₀)` and `φ ≡ +1` outside `B_1(0)`, making `∂_t φ(x₀, t₀) + (-\Delta)_p^s φ(x₀, t₀) < 0` even for `u ≡ 0` with `u₀ = 0, f = 0`.
     - Without global space-time continuity `ContinuousOn φ (ℝ^d × [0, T])`, a pointwise bounded measurable test function `φ` equal to `0` for `t < t₀` (and on `B_R(x₀) × (t₀ - R, t₀ + R)`) and ramping to `1` outside `B_1(0)` solely on the measure-zero slice `t = t₀` still satisfies `φ ≤ u ≡ 0` on `ℝ^d × (max 0 (t₀ - R), t₀)` while making `(-\Delta)_p^s φ(x₀, t₀) < 0`.
  2. The piecewise-linear time interpolation preceding Corollary 5.6 writes `j = 0, ..., N` for `[t_j, t_{j+1}]`, whereas `U^{j+1}` requires `j = 0, ..., N - 1`.
- **Counterexamples**:
  - `Papers.arxiv_2303_02502.not_verbatim_local_viscSupersol_zero` (`Papers/arxiv_2303_02502/ParabolicInterpolation.lean`)
  - `Papers.arxiv_2303_02502.not_discontinuous_Ioo_viscSupersol_zero` (`Papers/arxiv_2303_02502/ParabolicInterpolation.lean`)
- **Formalized repairs**:
  - `IsParabolicFracPLapViscSupersol`, `IsParabolicFracPLapViscSubsol`, and `IsParabolicFracPLapViscSol` (`ParabolicInterpolation.lean`) require global spatial touching on `ℝ^d × (max 0 (t₀ - R), t₀)` (`Set.Ioo (max 0 (t₀ - R)) t₀`) alongside `ContinuousOn φ (ℝ^d × [0, T])` (and `not_isParabolicFracPLapViscSupersol_jump_down` verifies that `Set.Ioo` properly rejects downward-jump LSC functions such as `1_{t < 1/2}` via `φ(x, t) = min(1, ‖x‖^2)`).
  - `interpTimeIndex` and `interpSchemeSol` (`ParabolicInterpolation.lean`) restrict the interval index to `min (N - 1) ⌊t / τ⌋₊` (`j : Fin N`).

### 7. Missing `r_k → 0⁺` hypothesis in parabolic scheme convergence (Theorem 2.8)

- **Source location**: `2023-03-04-OrdersMVP.tex:562-569` (Theorem 2.8) and `2023-03-04-OrdersMVP.tex:507-511` (Eq. (2.14)).
- **Discrepancy**: Theorem 2.8 asserts viscosity-solution convergence along all sequences `h, τ → 0⁺` satisfying `(A_ω)` and `(A_CFL)`, without requiring the asymptotic expansion radius `r` to tend to `0⁺`. If `r = r₀ > 0` is held fixed while `h_k, τ_k → 0⁺`, then `-(-\Delta)_{p,i}^{s,h_k}` converges to the fixed-radius operator `\mathcal{M}_{r₀}^{s,p}` rather than `-(-\Delta)_p^s`, so any locally uniform limit satisfies the `\mathcal{M}_{r₀}^{s,p}` equation rather than Eq. (2.14). Specifically, at `r = 1/4`, `d = 1`, `p = 3`, `s = 1/2`, `a = 1`, `T = 1`, taking `u₀(x) = unitBump 1 (32 • x)` and `f(x) = -\mathcal{M}_{1/4}^{1/2, 3}[u₀](x)` yields `O(h_k)` convergence of `interpSchemeSol` to the steady profile `u(x, t) = u₀(x)`, whereas `(-\Delta)_{3}^{1/2} u₀(0) > f(0)`, violating the viscosity subsolution inequality at `(0, 1/2)`.
- **Counterexample**:
  - `Papers.arxiv_2303_02502.not_parabolic_convergence_fixed_radius` (`Papers/arxiv_2303_02502/ParabolicFixedRadiusCounterexample.lean`)
- **Formalized repairs**:
  - Adding `Tendsto r atTop (𝓝 0)` to `exists_subseq_viscSol_parabolic` (`ParabolicConvergence.lean`) — which automatically forces `Tendsto h atTop (𝓝 0)` and `Tendsto τ atTop (𝓝 0)` under `IsCFLAdmissible` (`tendsto_h_and_tau_of_tendsto_r`) — yields full subsequence convergence to a viscosity solution, as well as unconditional viscosity existence (`exists_viscSol_parabolic` and `witness_exists_viscSol_parabolic_dim2` in `ParabolicConvergence.lean`).

## Verification

```bash
lake build
```
