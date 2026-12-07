# `arxiv-2306.07076`: Blow-Up Time Upper Bounds for the 2D Parabolic–Elliptic Patlak–Keller–Segel System

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Patrick Maheux,
*"Upper bounds for the blow-up time of the 2-d parabolic-elliptic Patlak-Keller-Segel model of
chemotaxis"* (`arXiv:2306.07076`, `main.tex`).

## Formalization Notes

1. **Remark 2.22 enclosing-ball center implicit in $V_2(n_0) \le R_0^2 - \|B_0\|^2$
   (`main.tex`, Remark 2.22)**:
   - **Source statement**: For a compactly supported nonnegative initial datum $n_0 \in L^1(\mathbb{R}^2)$ whose support $K$ lies in a closed ball $B'(z_0, R_0)$ of radius $R_0 > 0$ and arbitrary center $z_0 \in \mathbb{R}^2$, Remark 2.22 states
     $$V_2(n_0) = \frac{1}{M}\int_{\mathbb{R}^2} |x|^2 n_0(x)\,\mathrm{d}x - |B_0|^2 \le R_0^2 - |B_0|^2 \le R_0^2.$$
   - **Note**: The middle inequality $\frac{1}{M}\int_{\mathbb{R}^2} |x|^2 n_0(x)\,\mathrm{d}x - |B_0|^2 \le R_0^2 - |B_0|^2$ relies on $|x| \le R_0$ on $K$, which holds when $z_0 = 0$ but need not hold when $z_0 \neq 0$. Taking $z_0 = (3, 0)$, $R_0 = 1$, and $n_0 = 16\,\mathbf{1}_{B(z_0, 1)}$ gives a smooth-bounded, compactly supported, nonnegative datum with supercritical mass $M = 16\pi > 8\pi$ supported inside $B'(z_0, 1)$ for which $R_0^2 - \|B_0\|^2 \le -3 < 0 \le V_2(n_0)$.
   - **Counterexample and formalization**:
     - Counterexample (`Papers.arxiv_2306_07076.not_pksTwoVariance_le_sq_sub_barycenter_sq_general`, verified under standard Lean axioms in `Papers/arxiv_2306_07076/VarianceBounds.lean`): proves existence of $n_0 \in L^1(\mathbb{R}^2) \cap L^\infty(\mathbb{R}^2)$ nonnegative with compact support in $\overline{B}(z_0, R_0)$, $R_0 > 0$, $\int n_0 > 8\pi$, and $\neg\bigl(V_2(n_0) \le R_0^2 - \|B_0\|^2\bigr)$.
     - Origin specialization (`Papers.arxiv_2306_07076.pksTwoVariance_le_sq_sub_barycenter_sq_of_origin`): proves $V_2(n_0) \le R_0^2 - \|B_0\|^2 \le R_0^2$ when $z_0 = 0$.
     - General-$z_0$ repair (`Papers.arxiv_2306_07076.pksTwoVariance_le_sq_sub_barycenter_of_support_closedBall`): re-centering the parallel-axis identity at $z_0$ yields the sharp inequality $V_2(n_0) \le R_0^2 - \|z_0 - B_0\|^2 \le R_0^2$ for every $z_0 \in \mathbb{R}^2$, preserving all downstream compact-support bounds (`Papers.arxiv_2306_07076.pksUpperBoundFour_le_radius_bound`, `Papers.arxiv_2306_07076.pksUpperBoundFour_le_pksUpperBoundThree`).

## Source & Attribution

- **Title**: *Upper bounds for the blow-up time of the 2-d parabolic-elliptic Patlak-Keller-Segel model of chemotaxis*
- **Author(s)**: Patrick Maheux
- **Copyright**: Copyright © 2023 Patrick Maheux (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.07076 (`arXiv:2306.07076v2`; recorded unversioned in `NOTICE`); DOI: https://doi.org/10.1016/j.jmaa.2025.129487; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture

### Supporting Mathematical Infrastructure (`PaperLib`)
- `PaperLib/Analysis/PDE/HeatKernel/{Smoothing,PlanarLaplace,PlanarDisk}.lean`: spatial Fréchet derivatives of `TauCeti.heatKernel`, exact $L^q$ norms (`eLpNorm_heatKernel_eq`, `eLpNorm_heatKernel_top`), sharp $L^p \to L^\infty$ smoothing (`norm_heatKernel_convolution_le_sharp`), preservation of radial decreasing monotonicity (`isRadiallyDecreasing_heatKernel_convolution`), and planar ($d = 2$) polar, Laplace-transform, and disk-mass identities.
- `PaperLib/Analysis/PDE/PatlakKellerSegel/{Operators,MildSolution,HeatFluxContinuity,WeiDichotomy,Sharpness}.lean`: drift kernel and mild-solution framework (`IsTwoDPKSMildSolutionOn`, `IsNonnegTwoDPKSMildSolutionUpTo`, `IsMaximalTwoDPKSMildSolution`), symmetrized heat-drift kernel and joint flux continuity (`HeatFluxContinuity.lean`), with `WeiDichotomy.lean` containing the single external published `megatheorem` pillar (`wei_twod_pks_dichotomy`) and its `@[megatheorem_corollary]` interfaces together with the proved mass-conservation and heat-kernel monotonicity theorems (`wei_twod_pks_heat_monotonicity`, `isNonnegTwoDPKSMildSolutionUpTo_mass_conserved`, `isNonnegTwoDPKSMildSolutionUpTo_heat_monotonicity`, `isMaximalTwoDPKSMildSolution_zero`) under standard Lean axioms, plus unmarked positive base-case and sharpness theorems.
- `PaperLib/Analysis/ConvMaximal/{Basic,LayerCake}.lean` & `PaperLib/Geometry/Convex/Jung.lean`: maximal-function / Young-type convolution bounds and Bruhat–Tits circumcenter / Jung diameter theorem (`Metric.jung_sq_le`, `Metric.jung_circumradius_le`).

### Paper Formalization (`Papers/arxiv-2306.07076`)
All paper declarations reside in `namespace Papers.arxiv_2306_07076`:

- [`Defs.lean`](Papers/arxiv_2306_07076/Defs.lean) & [`RadialDefs.lean`](Papers/arxiv_2306_07076/RadialDefs.lean): threshold mass $L(M)$, threshold ratio $a(M)$, Gaussian heat weights $H_{z, n_0}(s)$, critical times $T^*_{c, z}$ and $T^*_c$, centered radial symmetry/monotonicity predicates, Laplace transform, disk mass $\mathcal{M}_z(\rho)$, radial CDF $g_z$, radial quantile $g_z^\leftarrow$, normalized barycenter $B_0$, $\beta$-variance $V_\beta$, and virial bound $T^*_v$.
- [`CriticalTime.lean`](Papers/arxiv_2306_07076/CriticalTime.lean) & [`RadialLaplace.lean`](Papers/arxiv_2306_07076/RadialLaplace.lean): Section 1 — Dongyi Wei's $8\pi$ dichotomy attachment (Theorem 1.1), heat-weight blow-up bounds $T^* \le T^*_c(n_0) < \infty$ (Theorem 1.2), critical-mass limit $M \to 8\pi^+$ (Remark 1.4), and radial Laplace-transform formulas (Theorem 1.7).
- [`GaussianWeightBound.lean`](Papers/arxiv_2306_07076/GaussianWeightBound.lean): Section 2 — two-parameter stretched-exponential convolution bound $T^*_{c_1}(n_0)$ (Corollary 2.1 and Remark 2.3).
- [`DiskMassBound.lean`](Papers/arxiv_2306_07076/DiskMassBound.lean), [`QuantileInfimum.lean`](Papers/arxiv_2306_07076/QuantileInfimum.lean), [`EnclosingDisk.lean`](Papers/arxiv_2306_07076/EnclosingDisk.lean), & [`QuantileCriteria.lean`](Papers/arxiv_2306_07076/QuantileCriteria.lean): Section 2 — disk-mass bound $T^*_{c_2}(n_0)$ and radial CDF characterizations (Corollary 2.4 (1), Remarks 2.5 and 2.7), radial-quantile infimum formulas (Corollary 2.4 (2)), minimal enclosing disk and Jung diameter bounds $T^*_{c_3}(R_0, M)$ (Corollary 2.4 (3), Remark 2.9), Lebesgue differentiation (Remark 2.11), and smooth quantile criteria (Corollary 2.12 (1)–(2) and Remark 2.16).
- [`BetaVariance.lean`](Papers/arxiv_2306_07076/BetaVariance.lean) & [`VarianceBounds.lean`](Papers/arxiv_2306_07076/VarianceBounds.lean): Section 2 — uncentered $\beta$-variance, moment integrability, parallel-axis identity, monotonicity/infimum properties (a)–(c) of $V_\beta$, variance blow-up bounds $T^*_{c_4}$ and $T^*_{c_5}$ (Corollary 2.18, Remarks 2.23–2.24), virial comparison $2 T^*_v \le T^*_{c_4}$ and $M \to 8\pi^+, \infty$ limits (Remark 2.21), and enclosing-ball bounds (including the Remark 2.22 counterexample and $z_0$-centered repair logged in `## Formalization Notes`).
- [`LowerBoundSup.lean`](Papers/arxiv_2306_07076/LowerBoundSup.lean) & [`LowerBounds.lean`](Papers/arxiv_2306_07076/LowerBounds.lean): Section 3 — $L^1$–$L^p$ interpolation, supremum lower bound $T^*_{c_5} \le T^*_c$ (Theorem 3.1 (1), Remark 3.2), two-regime explicit $L^p$ and $L^\infty$ bounds around $p_0 = (\ln(2e/3))^{-1}$ (Theorem 3.1 (2), Remark 3.6), weak $L^\infty$ bound and $\kappa$-comparison (Remark 3.3), non-reversibility, and $M \to 8\pi^+$ limit (Remark 3.4).
- [`GaussianDatum.lean`](Papers/arxiv_2306_07076/GaussianDatum.lean) & [`GaussianComparison.lean`](Papers/arxiv_2306_07076/GaussianComparison.lean): Section 4.1 — Gaussian initial data, exact $T^*_c$, optimal $L^q$ lower bound $T^*_{c_5} = T^*_c$, suboptimal lower bounds, Corollary 2.4 / 2.12 / 2.18 comparisons, and `joint_nonvacuity_gaussian_witness`.
- [`DiskDatum.lean`](Papers/arxiv_2306_07076/DiskDatum.lean) & [`DiskComparison.lean`](Papers/arxiv_2306_07076/DiskComparison.lean): Section 4.2 — disk initial data (Proposition 4.1 (1)–(3)), $f(\lambda) = (1 - e^{-\lambda})/\lambda$ inversion with proven bracket $0.874 < f^{-1}(2/3) < 0.875$, uniform bounds, $M \to 8\pi^+$ asymptotics (Remarks 4.2–4.4), and three verification routes.
- [`AnnulusExample.lean`](Papers/arxiv_2306_07076/AnnulusExample.lean) & [`AnalyticExamples.lean`](Papers/arxiv_2306_07076/AnalyticExamples.lean): compact-support cross-links ($T^*_{c_4}, T^*_{c_5} \le T^*_{c_3}$), Section 4.3 examples (annulus, polynomial-Gaussian, and difference-of-two-Gaussians initial data), disk variance improvement (Proposition 4.5 and Remark 4.6), and `joint_nonvacuity_disk_witness`.
