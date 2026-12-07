# The Method of Harmonic Balance for the Giesekus Model under Oscillatory Shear

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
the mathematical constitutive equations, perturbative expansions, and Fourier harmonic balance
theory from Mittal, Joshi, and Shanbhag (`arXiv:2301.11131v1`).

## Source & Attribution

- **Title**: *The Method of Harmonic Balance for the Giesekus Model under Oscillatory Shear*
- **Author(s)**: Shivangi Mittal, Yogesh M. Joshi, Sachin Shanbhag
- **Copyright**: Copyright © 2023 Shivangi Mittal, Yogesh M. Joshi, Sachin Shanbhag (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.11131 (`arXiv:2301.11131v1`); DOI: https://doi.org/10.1016/j.jnnfm.2023.105092; Journal of Non-Newtonian Fluid Mechanics Volume 321, 2023, 105092
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

All declarations live inside `namespace Papers.arxiv_2301_11131` and are proved under standard Lean
axioms with zero `sorry`s:

- **Constitutive formulation & symmetries**: $3 \times 3$ single-mode Giesekus tensor equation with
  Newtonian solvent contribution, reduction to the four simple-shear component ODEs, decoupling and
  classification of periodic and transient solutions for $\sigma_{33}$, matrix splitting
  $\dot{\bm{y}} + \bm{K}\bm{y} + \bm{f}_{\mathrm{nl}}(\bm{y}) - \bm{f}_{\mathrm{ex}}(\bm{y},
  \dot{\gamma}) = \bm{0}$, half-period flip symmetry, non-dimensionalization in terms of
  $\mathrm{De} = \lambda \omega$ and $\mathrm{Wi} = \lambda \gamma_0 \omega$, exact upper-convected
  Maxwell ($\alpha = 0$) periodic steady state, normalized Lissajous coordinates, and discrete RMS
  ODE residual.
- **Step-shear relaxation**: Exact Holz et al. stress relaxation modulus $G(t, \gamma)$ and full
  stress tensor $\bm{\sigma}(t)$ at zero shear rate, $3 \times 3$ matrix Riccati factorization,
  Lodge–Meissner identity $N_1(t) = \gamma \sigma_{12}(t)$, long-time asymptotic time-strain
  separability with damping function $h(\gamma) = (1 + \alpha(1 - \alpha)\gamma^2)^{-1}$, and
  non-separability on $t \ge 0$ for $0 < \alpha < 1$.
- **Perturbative MAOS expansion**: Intrinsic linear ($G_{11}', G_{11}''$), second-order normal
  ($P_{20}'', P_{22}', P_{22}'', Q_{20}'', Q_{22}', Q_{22}'', F_{20}'', F_{22}', F_{22}'',
  S_{20}'', S_{22}', S_{22}''$), and third-order shear ($G_{31}', G_{31}'', G_{33}', G_{33}''$)
  moduli; exact order-by-order verification of the Giesekus ODEs; uniform $O(\gamma_0^4)$ and
  $O(\gamma_0^5)$ residual bounds; coincidence of $N_1(t)$ with the UCM waveform; $\alpha$-injectivity
  of $S_{20}''$; and quadratic scaling $I_{3/1}(\gamma_0)/\gamma_0^2 \to \sqrt{(G_{33}')^2 +
  (G_{33}'')^2} / \sqrt{(G_{11}')^2 + (G_{11}'')^2}$ as $\gamma_0 \to 0$.
- **General & Giesekus-specific harmonic balance**: Truncated complex Fourier series on
  `AddCircle (2 * Real.pi / ω)`, exact Fourier recovery and uniqueness, differentiation matrix
  $\bm{D}$ and residual matrix $\bm{R}(\bm{M}) = \bm{M}\bm{D} + \bm{K}\bm{M} + \bm{F}_{\mathrm{nl}}
  - \bm{F}_{\mathrm{ex}}$, discrete convolution with even/odd parity closure, Hermitian conjugate
  symmetry, exponential spectral convergence in a holomorphic strip, $(6H - 2)$-dimensional
  Giesekus HB algebraic residual system $(R_k^{11}, R_k^{22}, R_k^{12})$, exact derivation from
  Fourier projection of the Giesekus ODEs, dynamic moduli extraction, dimensionless Fourier
  derivative identities, and exact UCM ($\alpha = 0$) algebraic root for $H \ge 2$.
- **Empirical simulation scope**: Section 3.4 of the paper reports empirical MATLAB `fsolve` and
  `ode23s` runtime and residual benchmarks on an Intel Xeon workstation; those hardware timing
  measurements are numerical experiments rather than mathematical theorems.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2301_11131.GiesekusModel` (`Papers/arxiv_2301_11131/GiesekusModel.lean`) | $3 \times 3$ tensor constitutive model, componentwise simple-shear ODEs, $\sigma_{33}$ decoupling, matrix splitting, half-period flip symmetry, non-dimensionalization, UCM steady state, Lissajous ellipse, and discrete RMS residual. |
| `Papers.arxiv_2301_11131.StepShearRelaxation` (`Papers/arxiv_2301_11131/StepShearRelaxation.lean`) | Exact Holz et al. step-shear stress relaxation solution, $3 \times 3$ matrix Riccati factorization, Lodge–Meissner relation, asymptotic separability, and general non-separability. |
| `Papers.arxiv_2301_11131.PerturbativeMAOS` (`Papers/arxiv_2301_11131/PerturbativeMAOS.lean`) | Perturbative MAOS coefficients, exact order-by-order ODE verification, $O(\gamma_0^4)$/$O(\gamma_0^5)$ residual bounds, UCM $N_1$ coincidence, $\alpha$-identifiability, and $I_{3/1}$ scaling. |
| `Papers.arxiv_2301_11131.FourierHarmonicBalance` (`Papers/arxiv_2301_11131/FourierHarmonicBalance.lean`) | General Fourier harmonic balance basis, differentiation matrix, discrete convolution with parity closure, conjugate symmetry, and exponential convergence in a holomorphic strip. |
| `Papers.arxiv_2301_11131.GiesekusHarmonicBalance` (`Papers/arxiv_2301_11131/GiesekusHarmonicBalance.lean`) | Even/odd truncated stress ansatz, $(6H - 2)$-dimensional Giesekus HB residual equations, exact Fourier projection derivation, dynamic moduli, dimensionless derivatives, and exact UCM root. |

## Source Correspondence

| Source Reference (`giesekus.latex` & `Supplementary_material.pdf`) | Lean Declarations (`Papers.arxiv_2301_11131`) |
| :--- | :--- |
| Sec. 1.1, Eqs. `eq:SAOS`, `eq:N1_ucm` (ll. 176–193) | `saosShearStress`, `saosShearStress_lissajous_ellipse`, `ucmFirstNormalStress`, `ucm_periodic_solution`, `ucm_printed_eq_counterexample` |
| Sec. 1.1, Eqs. `eq:shear`–`eq:n2_power_series` & $I_{3/1}$ (ll. 197–242) | `maosSigma12`, `maosN1`, `maosN2`, `maosSigma12_eq_fourier`, `harmonicIntensity`, `intensityRatio31`, `maos_intensityRatio31_tendsto` |
| Sec. 1.2, Eqs. `eq:totalStress`, `eq:tensor_form` (ll. 255–271) | `totalStress`, `totalStress_of_isZeroSolvent`, `upperConvectedDeriv`, `giesekusTensorResidual`, `giesekusTensorResidual_shearStressMatrix_eq_zero_iff` |
| Sec. 1.2, Step-shear modulus $G(t, \gamma)$ & $h(\gamma)$ (ll. 274–281) | `stepShearRelaxModulus`, `stepShearDamping`, `stepShear_satisfies_giesekus_ode`, `stepShear_lodge_meissner`, `stepShearMatrix_mul_factor`, `stepShearRelaxModulus_asymptotic_separable`, `stepShearRelaxModulus_not_separable` |
| Sec. 1.2, Eqs. `eq:G1p_gurnon`, `eq:G11pp_gurnon`, $G_{33}'$, $G_{33}''$, normal MAOS modes (ll. 285–293) | `maosG11'`, `maosG11''`, `maosG31'`, `maosG31''`, `maosG33'`, `maosG33''`, `maosQ20''`–`maosP22''`, `maos_order1_ode`, `maos_order2_ode_11`, `maos_order2_ode_22`, `maos_order3_ode_12`, `maosG33'_printed_counterexample` |
| Sec. 2.1, Eqs. `eq:intro_eqn_system`–`eq:error` (ll. 354–450) | `trigPolyEval`, `fourierCoeffOn_trigPolyEval`, `trigPolyEval_eq_iff`, `fourierDerivMatrix`, `generalHBResidual`, `generalHBResidual_eq_zero_iff`, `discreteConv`, `trigPolyEval_mul`, `norm_trigPolyEval_sub_le_exp_decay`, `sSup_norm_trigPolyEval_sub_le_exp_decay` |
| Sec. 2.2, Eqs. `eq:giesekus_eqn`, `eq:general_DE_form`, `eq: fnl`, `fex` (ll. 453–478) | `IsGiesekusShearSol`, `IsGiesekusReducedSol`, `s33_periodic_eq_zero_or_neg_div`, `s33_periodic_eq_zero`, `s33_exact_solution`, `s33_tendsto_zero`, `giesekus_matrix_splitting_eq_zero_iff`, `IsGiesekusReducedSol.halfPeriodFlip` |
| Sec. 2.2, Eqs. `eq:stress_fourier_series`–`eq:vectorR`, moduli & Supp. Eqs. (4)–(22) (ll. 480–546) | `giesekusEvenSeries`, `giesekusOddSeries`, `hbStateDim_eq`, `packHBVec`, `giesekusHBRes11`, `giesekusHBRes22`, `giesekusHBRes12`, `giesekusHBResidualVec`, `fourierCoeffOn_complexGiesekusRes11_even`, `fourierCoeffOn_complexGiesekusRes22_even`, `fourierCoeffOn_complexGiesekusRes12_odd`, `hbShearModulus'`, `hbShearModulus''`, `hbFirstNormalModulus'`, `hbFirstNormalModulus''`, `hbSecondNormalModulus'`, `hbSecondNormalModulus''`, `giesekusOddSeries_eq_hbShearModulus`, `giesekusEvenSeries_eq_hbSecondNormalModulus`, `giesekusEvenSeries_sub_eq_hbFirstNormalModulus`, `giesekusHBResidualVec_ucm`, `hbShearModulus_ucm`, `hbFirstNormalModulus_ucm`, `hbModuliPrinted_counterexample` |
| Secs. 2.4–2.5, Eqs. `eq:dim_giesekus`–`eq:residual2` (ll. 589–683) | `dimShearRate`, `dimResidual11`, `dimResidual22`, `dimResidual12`, `isGiesekusReducedSol_iff_dimResiduals_eq_zero`, `nondimFourierSigma11`, `nondimFourierSigma22`, `nondimFourierSigma12`, `nondimFourierSigma11_eq_giesekusEvenSeries`, `nondimFourierSigma22_eq_giesekusEvenSeries`, `nondimFourierSigma12_eq_giesekusOddSeries`, `hasDerivAt_nondimFourierSigma11`, `hasDerivAt_nondimFourierSigma22`, `hasDerivAt_nondimFourierSigma12`, `rmsResidual`, `rmsResidual_eq_zero_iff` |
| Secs. 3.1–3.3, Eq. `eq:norm` (ll. 688–888) | `GiesekusParams.benchmark`, `OscillatoryShear.maosBenchmark`, `OscillatoryShear.laosBenchmark`, `maosF20''_pos`, `maosS20''_neg`, `maosS20''_injective_alpha`, `sSup_norm_even_trunc_le_exp_decay`, `sSup_norm_odd_trunc_le_exp_decay` |

## Formalization Notes

1. **$\cos(2\omega t)$ coefficient in `eq:N1_ucm` (`giesekus.latex:186`, `arXiv:2301.11131v1`)**:
   The $\cos(2\omega t)$ term of $N_1^{\mathrm{SAOS}}(t)/\gamma_0^2$ is printed with $G''(2\omega)/2$
   in place of $G'(2\omega)/2$, whereas Section 3.2 (line 819) states the intended relation
   $F_2'' = -G'(\omega) + G'(2\omega)/2$. The repaired expressions
   `Papers.arxiv_2301_11131.ucmFirstNormalStress` (`GiesekusModel.lean`) and
   `Papers.arxiv_2301_11131.maosF22''` (`PerturbativeMAOS.lean`) satisfy the UCM ($\alpha = 0$)
   simple-shear Giesekus ODE system for all $\gamma_0, \omega \in \mathbb{R}$ and $\lambda \ne 0$
   (`ucm_periodic_solution`, `maosN1_eq_ucmFirstNormalStress`), while
   `ucmFirstNormalStressPrinted_residual11_zero`, `ucm_printed_eq_counterexample`, and
   `maosF22''_ne_printed_ucm_cos` exhibit a nonzero $(1,1)$ ODE residual $-1/5 \ne 0$ at $t = 0$ for
   $G = \lambda = \gamma_0 = \omega = 1$, $\alpha = \eta_s = 0$.
2. **Exponent of $\mathrm{De}$ in $G_{33}'/G$ (`giesekus.latex:289`, `arXiv:2301.11131v1`)**:
   The second numerator term inside $G_{33}'/G$ is printed as $30\,\mathrm{De}$ rather than
   $30\,\mathrm{De}^2$. Because $G_{33}'(\mathrm{De})$ multiplies $\sin(3\omega t)$ in
   $\sigma_{12}^{(3)}(t)$, it must be even in $\mathrm{De} = \lambda\omega$ and satisfy the
   $O(\gamma_0^3)$ shear ODE. The repaired definition `Papers.arxiv_2301_11131.maosG33'`
   (`PerturbativeMAOS.lean`) is proved even (`maosG33'_neg_de`) and satisfies the third-order
   shear-stress ODE (`maos_order3_ode_12`), while `maosG33'_printed_not_even` and
   `maosG33'_printed_counterexample` verify that `maosG33'Printed` breaks evenness whenever
   $G, \alpha, \mathrm{De} \ne 0$ and produces a nonzero third-order residual at $t = 0$ for
   $G = 1, \lambda = 1, \alpha = 3/10, \omega = 2$.
3. **Supplementary Material summation & truncation conventions (`Supplementary_material.pdf`, Sec. 2, pp. S6, S8)**:
   Supplementary Eqs. (14) and (21) write the dummy summation variable $q$ while evaluating
   $C_{2p+1} C_{2(k-q)-1}$, and the paragraph after Eq. (22) prints $|2k| > 2H$ and
   $|2k+1| > 2H+1$; `GiesekusHarmonicBalance.lean` follows the exact summation index $m$ and
   truncation bounds $|j| > 2H - 2$ and $|j| > 2H - 1$ from `giesekus.latex:510-520`
   (`eq:eq_for_T11`, `eq:eq_for_T22`).
4. **Dynamic modulus normalizations and $n = 0$ mode (`giesekus.latex:543-545`, `arXiv:2301.11131v1`)**:
   Section 2.2 expresses the dynamic moduli in terms of the dimensional stress Fourier coefficients
   $(A_n, B_n, C_n)$ without the strain-amplitude normalizations $1/\gamma_0$ (for $G_n', G_n''$
   in `eq:shear`) and $1/\gamma_0^2$ (for $F_n', F_n'', S_n', S_n''$ in `eq:firstNormal` and
   `eq:secondNormal`, as well as `eq:sigma`), and applies $C_n + C_{-n}$, $(A_n - B_n) +
   (A_{-n} - B_{-n})$, and $B_n + B_{-n}$ uniformly at $n = 0$, which doubles the constant $n = 0$
   mode. `GiesekusHarmonicBalance.lean` repairs `hbShearModulus'`, `hbShearModulus''`,
   `hbFirstNormalModulus'`, `hbFirstNormalModulus''`, `hbSecondNormalModulus'`, and
   `hbSecondNormalModulus''` to include $\gamma_0^{-1}$ / $\gamma_0^{-2}$ and avoid doubling at
   $n = 0$, proves exact reconstruction of the dimensional and dimensionless stress series and UCM
   moduli (`giesekusOddSeries_eq_hbShearModulus`, `giesekusEvenSeries_eq_hbSecondNormalModulus`,
   `giesekusEvenSeries_sub_eq_hbFirstNormalModulus`, `nondimFourierSigma11_eq_giesekusEvenSeries`,
   `nondimFourierSigma22_eq_giesekusEvenSeries`, `nondimFourierSigma12_eq_giesekusOddSeries`,
   `hbShearModulus_ucm`, `hbFirstNormalModulus_ucm`), and witnesses the literal Section 2.2
   formulas (`*Printed`) via `hbModuliPrinted_counterexample`.
