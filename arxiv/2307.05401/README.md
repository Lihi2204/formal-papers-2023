# Formalization of `arXiv:2307.05401`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the Hang–Yang conjecture for GJMS equations on $${\mathbb {S}}^n$$*
- **Author(s)**: Ali Hyder, Quôc Anh Ngô
- **Copyright**: Copyright © 2023 Ali Hyder, Quôc Anh Ngô (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.05401 (`arXiv:2307.05401`); DOI: https://doi.org/10.1007/s00208-023-02678-8; Mathematische Annalen
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Pinned version: `arXiv:2307.05401v1` (`arXiv:2307.05401`, v1), published in Mathematische Annalen, DOI `10.1007/s00208-023-02678-8`.)*

## Scope & Status

This formalization covers all compiled theorems, propositions, corollaries, and lemmas of `main.tex` (`arXiv:2307.05401v1`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

All results are stated on canonical unit-sphere and Euclidean carriers (`Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` with `TauCeti.riemannianVolume (𝓡 n) _` / `volume.toSphere`, `EuclideanSpace ℝ (Fin n)`, spherical GJMS differential operators `ConformalGeometry.gjmsOperator`, and spectral Hilbert Sobolev spaces `ConformalGeometry.SphereSobolevH`). In Lemma 5.1, the paper's shorthand $\|v_\varepsilon^{-1}\|_{L^{\alpha-1}(\mathbb{S}^n)}^{\alpha+1}$ for the Euler–Lagrange multiplier denominator is formalized cleanly as $\bigl(\int_{\mathbb{S}^n} v_\varepsilon^{1-\alpha}\,d\mu_{\mathbb{S}^n}\bigr)^{(\alpha+1)/(\alpha-1)}$, which agrees identically for $\alpha > 1$ and remains well-defined for $\alpha \in (0, 1)$. For the intermediate Jensen inequalities (5.6) and (5.7) in the proof of Proposition 5.2, see [Formalization Notes](#formalization-notes).

## Module & Source Mapping

### Paper Modules (`Papers/arxiv_2307_05401/`)

| Source section / label | Lean module | Main declarations |
| :--- | :--- | :--- |
| `(1.1)`$_\varepsilon$, Subsection 2.1, Lemma 2.1, `(1.6)`, `(1.8)`$_\varepsilon$, Lemma 2.3 | [`Defs.lean`](Papers/arxiv_2307_05401/Defs.lean) | `GjmsEq`, `gjmsEq_const_solution`, `gjmsEq_comp_unitSphereEquiv`, `integral_eq_of_gjmsEq`, `eps_lt_one_of_gjmsEq`, `stereoNorthInv`, `stereoSouthInv`, `stereoNorthInv_eq_stereoSouthInv_inv`, `stereoSouthInv_eq_stereoNorthInv_inv`, `uNorth`, `uSouth`, `uSouth_eq_kelvin_uNorth`, `uNorth_eq_kelvin_uSouth`, `uNorth_solves_pde`, `uSouth_solves_pde` |
| `(2.3)`, `(1.7)`, Kelvin inversion | [`Pohozaev.lean`](Papers/arxiv_2307_05401/Pohozaev.lean) | `cAlpha`, `gjmsNonlinearRHS`, `norm_inv_sub_inv`, `gjmsNonlinearRHS_inversion`, `integral_comp_inversion`, `setIntegral_compl_ball_eq_ball_inversion`, `integral_gjmsNonlinearRHS_inversion` |
| Theorem 2.2, Lemma 2.4, Sec. 2.2 polynomial & sign lemmas | [`IntegralEq.lean`](Papers/arxiv_2307_05401/IntegralEq.lean) | `gammaConst_pos`, `uTildeSouth_eq_kelvin_uTildeNorth`, `uTildeNorth_eq_kelvin_uTildeSouth`, `exists_poly_uNorth_sub_uTildeNorth`, `exists_poly_uSouth_sub_uTildeSouth`, `uNorth_eq_uTildeNorth`, `uSouth_eq_uTildeSouth`, `gjmsEq_imp_integralEq_north`, `gjmsEq_imp_integralEq_south`, `conformalFactor_integral_identity` |
| Lemma 2.8 | [`PohozaevIdentity.lean`](Papers/arxiv_2307_05401/PohozaevIdentity.lean) | `pohozaev_integral_identity` |
| Lemma 3.2 (blow-up & Pohozaev regimes) | [`CompactnessBlowup.lean`](Papers/arxiv_2307_05401/CompactnessBlowup.lean), [`CompactnessLower.lean`](Papers/arxiv_2307_05401/CompactnessLower.lean) | `exists_rot_min_at_southPole`, `not_tendsto_zero_of_blowup_regime`, `pohozaev_gjms_identity`, `not_tendsto_zero_of_pohozaev_regime`, `inf_min_pos_of_gjmsEq_seq`, `exists_uniform_lower_bound_all_gjmsEq_pos`, `exists_uniform_lower_bound_all_gjmsEq_nonneg` |
| Theorem 3.1 | [`Compactness.lean`](Papers/arxiv_2307_05401/Compactness.lean) | `integral_le_of_gjmsEq`, `exists_upper_bound_of_gjmsEq_of_lower_bound`, `uniform_bounds_of_gjmsEq_seq`, `exists_uniform_bounds_all_gjmsEq_pos`, `exists_uniform_bounds_all_gjmsEq_nonneg`, `isConformalBounded_uNorth_of_bounds` |
| Lemma 4.1, Lemma 4.2, Lemma 4.3 | [`MovingPlanesSetup.lean`](Papers/arxiv_2307_05401/MovingPlanesSetup.lean) | `halfSpace`, `reflectPlane`, `movingPlaneDiff`, `movingPlaneKernel`, `IsConformalBounded`, `movingPlaneDiff_eq_integral`, `movingPlaneDiff_eq_setIntegral_halfSpace`, `exists_lambda0_movingPlaneDiff_nonneg`, `exists_epsStar_gjmsNonlinearRHS_le` |
| Lemma 4.4, Lemma 4.5, Lemma 4.6 | [`MovingPlanesPerturbation.lean`](Papers/arxiv_2307_05401/MovingPlanesPerturbation.lean), [`MovingPlanes.lean`](Papers/arxiv_2307_05401/MovingPlanes.lean) | `movingPlaneLambdaBar`, `exists_radius_delta_movingPlaneDiff_pos`, `movingPlaneDiff_eq_zero_of_lambdaBar_pos`, `movingPlaneLambdaBar_eq_zero`, `movingPlane_symm_zero` |
| Lemma 4.7, Theorem 1.1 | [`MainTheorem.lean`](Papers/arxiv_2307_05401/MainTheorem.lean) | `const_of_uNorth_symm_all_rotations`, `const_of_gjmsEq_small_alpha`, `liouville_of_gjmsEq_zero`, `liouville_of_gjmsEq` |
| `(5.1)`, Lemma 5.1 (Sobolev existence & Euler–Lagrange) | [`VariationalMinimizer.lean`](Papers/arxiv_2307_05401/VariationalMinimizer.lean) | `sobolevFunctional`, `sobolevAdmissible`, `sobolevInf`, `sobolevFunctional_smul_pos`, `sobolevFunctional_ofConst`, `spectral_euler_lagrange_of_minimizer`, `exists_sobolev_minimizer` |
| `(5.3)`, `(1.11)`, Proposition 5.2, errata counterexamples | [`SobolevOrder.lean`](Papers/arxiv_2307_05401/SobolevOrder.lean) | `SobolevIneqAt`, `LogSobolevIneqAt`, `sobolevIneqAt_of_critical`, `logSobolevIneqAt_of_sobolevIneqAt`, `sobolevIneqAt_of_logSobolevIneqAt`, `sobolevIneqAt_of_beta_direct`, `sobolevIneqAt_const_eq`, `logSobolevIneqAt_const_eq`, `sSobolev_limit_two_counterexample`, `sSobolev_limit_three_counterexample` |
| Lemma 5.1 ($C^\infty$ minimizer), Theorem 1.2, Remark 1.3 (`(1.10)`), Corollary 1.4, Proposition 5.2 bridge | [`SharpSobolev.lean`](Papers/arxiv_2307_05401/SharpSobolev.lean) | `exists_smooth_sobolev_minimizer`, `sharp_sobolev_gjms`, `sharp_sobolev_gjms_smooth`, `sharp_sobolev_gjms_const_eq`, `sharp_critical_sobolev_gjms`, `sharp_log_sobolev_gjms`, `sharp_log_sobolev_gjms_smooth`, `sharp_log_sobolev_gjms_const_eq`, `sharp_sobolev_order_chain_gjms` |

### Reusable Background Modules (`PaperLib/`)

All six paper-independent background leaves are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- [`PaperLib/Analysis/PDE/Polyharmonic/FundamentalSolution.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PDE/Polyharmonic/FundamentalSolution.lean): odd-dimensional Euclidean polyharmonic fundamental kernel $c_{2m,n}\lvert x\rvert^{2m-n}$ and distributional potential equation $(-\Delta)^m(K_{m,n} * F) = F$.
- [`PaperLib/Analysis/PDE/Polyharmonic/Liouville.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PDE/Polyharmonic/Liouville.lean): distributional polyharmonic Liouville classification for functions of polynomial growth (Martinazzi 2009, Theorem 5).
- [`PaperLib/Geometry/Riemannian/SphereSobolev/GjmsOperator.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/SphereSobolev/GjmsOperator.lean): spherical GJMS differential operators $\mathbf{P}_n^{2m}$, $Q$-curvature, $O(n+1)$-equivariance, spherical-harmonic spectrum, and Hang (2007) stereographic intertwining.
- [`PaperLib/Geometry/Riemannian/SphereSobolev/HigherOrder.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/SphereSobolev/HigherOrder.lean): spectral Hilbert Sobolev spaces $H^s(\mathbb{S}^n)$, spectral GJMS bilinear/quadratic forms, Gårding coercivity, weak sequential compactness, and weak lower semicontinuity.
- [`PaperLib/Geometry/Riemannian/SphereSobolev/HigherOrderEmbedding.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/SphereSobolev/HigherOrderEmbedding.lean): supercritical continuous and compact embedding $H^m(\mathbb{S}^n) \hookrightarrow C(\mathbb{S}^n)$ ($2m > n \ge 2$), exact telescoping spectral trace sum, and Hang (2007) Corollary 3.1.
- [`PaperLib/Geometry/Riemannian/SphereSobolev/HigherOrderRegularity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/SphereSobolev/HigherOrderRegularity.lean): shifted GJMS spectral a priori elliptic estimates, higher-order Sobolev embedding $H^s(\mathbb{S}^n) \hookrightarrow C^k(\mathbb{S}^n)$ ($2s > 2k + n$), and nonlinear $C^\infty$ elliptic bootstrap.

## Verification

- `lake build PaperLib.Analysis.PDE.Polyharmonic.FundamentalSolution PaperLib.Analysis.PDE.Polyharmonic.Liouville PaperLib.Geometry.Riemannian.SphereSobolev.GjmsOperator PaperLib.Geometry.Riemannian.SphereSobolev.HigherOrder PaperLib.Geometry.Riemannian.SphereSobolev.HigherOrderEmbedding PaperLib.Geometry.Riemannian.SphereSobolev.HigherOrderRegularity`
- `lake exe runLinter --no-build PaperLib.Analysis.PDE.Polyharmonic.FundamentalSolution PaperLib.Analysis.PDE.Polyharmonic.Liouville PaperLib.Geometry.Riemannian.SphereSobolev.GjmsOperator PaperLib.Geometry.Riemannian.SphereSobolev.HigherOrder PaperLib.Geometry.Riemannian.SphereSobolev.HigherOrderEmbedding PaperLib.Geometry.Riemannian.SphereSobolev.HigherOrderRegularity`
- `lake env .lake/build/bin/module-system Papers.arxiv_2307_05401 PaperLib.Analysis.PDE.Polyharmonic.FundamentalSolution PaperLib.Analysis.PDE.Polyharmonic.Liouville PaperLib.Geometry.Riemannian.SphereSobolev.GjmsOperator PaperLib.Geometry.Riemannian.SphereSobolev.HigherOrder PaperLib.Geometry.Riemannian.SphereSobolev.HigherOrderEmbedding PaperLib.Geometry.Riemannian.SphereSobolev.HigherOrderRegularity`

## Formalization Notes

### Source Notes & Errata (`arXiv:2307.05401v1`)

Source: Ali Hyder and Quôc Anh Ngô, *"On the Hang–Yang conjecture for GJMS equations on $\mathbb{S}^n$"* (`main.tex`, `arXiv:2307.05401v1`, DOI `10.1007/s00208-023-02678-8`).

### 1. Sign restriction on `\gamma` in intermediate Jensen bounds ((5.6) and (5.7))

- **Location**: `main.tex` (`arXiv:2307.05401v1`), Section 5, proof of Proposition 5.2, lines 1516–1536.
- **Statement discrepancy**: Applying Jensen's inequality (5.5) to $\psi = \phi^{-\gamma}$ and $\psi = \phi^\gamma$, the text states
  \[
    \exp\Bigl(-2 \fint_{\mathbb{S}^n} \log \phi \, d\mu_{\mathbb{S}^n}\Bigr)
    \le \Bigl(\fint_{\mathbb{S}^n} \phi^{-\gamma} \, d\mu_{\mathbb{S}^n}\Bigr)^{2/\gamma}
    \qquad \text{(5.6)}
  \]
  and
  \[
    \exp\Bigl(2 \fint_{\mathbb{S}^n} \log \phi \, d\mu_{\mathbb{S}^n}\Bigr)
    \le \Bigl(\fint_{\mathbb{S}^n} \phi^{\gamma} \, d\mu_{\mathbb{S}^n}\Bigr)^{2/\gamma}
    \qquad \text{(5.7)}
  \]
  **"for any $\gamma \in \mathbf{R}$"**. While $\exp(\mp \gamma \fint_{\mathbb{S}^n} \log \phi) \le \fint_{\mathbb{S}^n} \phi^{\mp \gamma}$ holds for every $\gamma \in \mathbb{R}$, raising both sides to the exponent $2/\gamma$ is undefined at $\gamma = 0$ (dividing by zero) and reverses the inequality whenever $\gamma < 0$ and Jensen's inequality is strict (which occurs for every non-constant positive continuous function $\phi$). Both downstream steps in the proof of Proposition 5.2 use strictly positive parameters ($\gamma = \beta - 1 > 0$ and $\gamma = 1 - \alpha > 0$), so Proposition 5.2 itself holds verbatim.
- **Lean counterexamples**: On $\mathbb{S}^3$ ($n = 3$ odd, $m = 2$), the smooth strictly positive function $\phi(x) = 4 + x_0 \in C^\infty(\mathbb{S}^3) \subseteq H^2(\mathbb{S}^3)$ (satisfying $3 \le \phi(x) \le 5$) with $\gamma = -1 < 0$ violates both inequalities strictly:
  - `Papers.arxiv_2307_05401.sSobolev_limit_two_counterexample` in [`SobolevOrder.lean`](Papers/arxiv_2307_05401/SobolevOrder.lean) proves
    $\bigl(\fint_{\mathbb{S}^3} \phi^{-\gamma}\bigr)^{2/\gamma} < \exp\bigl(-2 \fint_{\mathbb{S}^3} \log \phi\bigr)$.
  - `Papers.arxiv_2307_05401.sSobolev_limit_three_counterexample` in [`SobolevOrder.lean`](Papers/arxiv_2307_05401/SobolevOrder.lean) proves
    $\bigl(\fint_{\mathbb{S}^3} \phi^{\gamma}\bigr)^{2/\gamma} < \exp\bigl(2 \fint_{\mathbb{S}^3} \log \phi\bigr)$.
- **Repaired statements**: `Papers.arxiv_2307_05401.exp_neg_two_avg_log_le_rpow` (adding `0 < γ`) and `Papers.arxiv_2307_05401.rpow_avg_le_exp_neg_two_avg_log` (for `α < 1`, i.e., `0 < γ = 1 - α`) in [`SobolevOrder.lean`](Papers/arxiv_2307_05401/SobolevOrder.lean).
