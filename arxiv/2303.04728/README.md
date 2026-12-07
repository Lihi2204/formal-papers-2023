# A Probabilistic Approach to Lorentz Balls (`arXiv:2303.04728`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A probabilistic approach to Lorentz balls ℓq,1n*
- **Author(s)**: Zakhar Kabluchko, Joscha Prochno, Mathias Sonnleitner
- **Copyright**: Copyright © 2025 Zakhar Kabluchko, Joscha Prochno, Mathias Sonnleitner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.04728 (`arXiv:2303.04728v1`); DOI: https://doi.org/10.1016/j.jfa.2024.110682; Journal of Functional Analysis (Rank #38)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace & carriers**: Every declaration is placed in `namespace Papers.arxiv_2303_04728` on canonical `EuclideanSpace ℝ (Fin n)`, `Convex.uniformBodyMeasure`, `TauCeti.orderStatistic`, `Measure.quantile`, `expMeasure`, `TauCeti.Probability.{rademacherMeasure,dirichletMeasure,gumbelMeasure,generalizedNormalMeasure,empiricalMeasureOfFintype,empiricalFiniteMeasure}`, `gaussianReal`, `TendstoInDistribution`, `LevyProkhorov`, and `TendstoInMeasure`.
- **Open conjecture `conj:allp`**: Formalized faithfully as a named `Prop` definition [`LorentzEmpiricalConvergenceConjecture`](Papers/arxiv_2303_04728/Heuristics.lean) (coupled with [`IsLorentzODEBoundarySol`](Papers/arxiv_2303_04728/Heuristics.lean)), not asserted as an axiom. The benchmark ODE verifications from the remark following `conj:allp` (`20230308_probabilistic_approach_lorentz.tex:383`) are proved unconditionally in [`pGaussianCDF_satisfies_lorentzODE`](Papers/arxiv_2303_04728/Heuristics.lean) ($p = q \in [1, \infty)$) and [`qOneCDF_satisfies_lorentzODE`](Papers/arxiv_2303_04728/Heuristics.lean) ($p = 1$, $1 < q < \infty$).
- **Note on `thm:clt-inf` (`20230308_probabilistic_approach_lorentz.tex:268`)**: The source statement includes an unused parameter `$r \in (0, \infty)$` (`"Let $1\le q<\infty$, $r\in(0,\infty)$..."`) that does not appear anywhere in the statement or proof of `thm:clt-inf`. The Lean theorems omit this unused parameter; all stated distributional limits hold faithfully across $1 \le q < \infty$.
- **Figure `fig:ode` (`lorentz-ode.pdf`, `20230308_probabilistic_approach_lorentz.tex:375-381`)**: Illustrative Mathematica plot of solutions $G(x)$ to $G''(x) = -G'(x)(1 - G(x))^{p/q - 1} x^{p - 1}$ ($G(0) = 0$) for varying initial slopes $G'(0) > 0$; contains no additional formalizable claims beyond `conj:allp` and its remark.
- **Formalization notes**: See `## Formalization Notes` (`None.`).

## Formalization Notes

None.

## Module Inventory

- [`Papers.arxiv_2303_04728`](Papers/arxiv_2303_04728/): Root umbrella re-exporting all nine submodules.
- [`Norms.lean`](Papers/arxiv_2303_04728/Norms.lean): Reciprocal exponent `invExp`, non-increasing rearrangement `nonIncreasingAbsRearr`, symmetries (`permVec`, `signVecMul`), and norms (`lInfNorm`, `lpNorm`, `lorentzNorm`).
- [`Defs.lean`](Papers/arxiv_2303_04728/Defs.lean): Unit and normalized balls (`lorentzUnitBall`, `normalizedLorentzBall`, `normalizedPosLorentzBall`, `lpUnitBall`, `volNormalizedLorentzBall`, `volNormalizedLpBall`), uniform body measures (`lorentzUniformMeasure`, `normalizedLorentzUniformMeasure`, `volNormalizedLorentzUniformMeasure`), `weylChamber`, `kappa`, `limitingDensity`, `limitingMeasure`, `limitingProbMeasure`, `limitOrderCurve`, `approxErrorScale`, `meanOrderCoeff`, `cltSigmaSq`, `llnLimitNorm`, and `intersectThreshold`.
- [`LorentzBall.lean`](Papers/arxiv_2303_04728/LorentzBall.lean): Extreme points of $\mathbb{B}_{q,1}^n \cap W$, exact volume formula, Schechtman–Zinn / Rényi-type stochastic representation on $\mathbb{B}_{q,1}^n$ and $\widetilde{\mathbb{D}}_{q,1}^n$, and exponential order-statistic cumulative sums.
- [`VolumeAsymptotics.lean`](Papers/arxiv_2303_04728/VolumeAsymptotics.lean): Quantitative power-sum and harmonic-sum bounds, cumulative weight asymptotics for $\kappa_q(j)$, Cesàro averages, and volume-radius product convergence.
- [`UniformApprox.lean`](Papers/arxiv_2303_04728/UniformApprox.lean): Convergence $\delta_n \to 0$ and uniform approximation of the rearranged coordinates $(\widetilde{X}^{(n)})^*_i$ by $G_q((i - 1)/n)$ (for 1-indexed $1 \le i \le n$, matching `(i : ℝ) / n` for 0-indexed `i : Fin n`).
- [`EmpiricalDistribution.lean`](Papers/arxiv_2303_04728/EmpiricalDistribution.lean): Sign-invariant symmetrization lemma, empirical coordinate distribution convergence in probability and in Lévy–Prokhorov distance, weak Poincaré–Maxwell–Borel principle, and $q \to 1^+$ / compact-support properties of $f_{q,1}$.
- [`MaxCoordCLT.lean`](Papers/arxiv_2303_04728/MaxCoordCLT.lean): Infinite exponential product space, limiting series $R_q$, Gumbel identification at $q = 1$, and three-regime fluctuation limit theorems for $\|\widetilde{X}^{(n)}\|_\infty$.
- [`NormIntersection.lean`](Papers/arxiv_2303_04728/NormIntersection.lean): Volume-radius asymptotics for $\mathbb{B}_{q,1}^n$ and $\mathbb{B}_r^n$, weak law of large numbers for $n^{-1/r}\|X^{(n)}\|_r$, Schechtman–Schmuckenschläger intersection threshold for $\mathbb{D}_{q,1}^n \cap t\mathbb{D}_r^n$, and $q \to 1^+$ / $q \to \infty$ boundary limits of $A_{q,r}$.
- [`Heuristics.lean`](Papers/arxiv_2303_04728/Heuristics.lean): Transfer lemma between $\widetilde{\mathbb{D}}_{q,p,+}^n$ and empirical quantile energy, variational signed-measure kernel lemma, general-`p` empirical convergence conjecture (`conj:allp`), and $p = q$ / $p = 1$ ODE benchmarks.

## Source-to-Lean Correspondence

| Paper Item | Source Location | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Lorentz/norm definitions & Weyl chamber `eq:weyl chamber` | Sec. 1, 2, 3.1 | `lorentzNorm`, `lorentzUnitBall`, `normalizedLorentzBall`, `volNormalizedLorentzBall`, `weylChamber`, `kappa`, `limitingDensity`, `limitingMeasure`, `limitOrderCurve` | [`Norms.lean`](Papers/arxiv_2303_04728/Norms.lean), [`Defs.lean`](Papers/arxiv_2303_04728/Defs.lean) |
| Theorem `thm:stochastic-rep` | `.tex:176-187` | `stochasticRepVec`, `stochasticRepMeasure`, `hasLaw_stochasticRep_lorentzUnitBall`, `hasLaw_stochasticRep_lorentzUnitBall_of_indepFun` | [`LorentzBall.lean`](Papers/arxiv_2303_04728/LorentzBall.lean) |
| Equation `eq:stochastic-rep` | Sec. 2 / Sec. 3.1 | `coordRepMeasure`, `hasLaw_coord_normalizedLorentzBall`, `hasLaw_coord_normalizedLorentzBall_of_indepFun`, `hasLaw_nonIncreasingAbsRearr_normalizedLorentzBall` | [`LorentzBall.lean`](Papers/arxiv_2303_04728/LorentzBall.lean) |
| Remark `rem:one` | `.tex:195-201` | `expOrderStats`, `expCumSum`, `map_orderStatistics_pi_expMeasure_eq_map_cumSum`, `hasLaw_orderStatistics_expMeasure_eq_cumSum`, `identDistrib_orderStatistics_expMeasure_cumSum`, `identDistrib_max_expMeasure_eq_sum_div` | [`LorentzBall.lean`](Papers/arxiv_2303_04728/LorentzBall.lean) |
| Lemma `lem:extreme` | `.tex:414-431` | `lorentzExtremeVertex`, `extremePoints_lorentzUnitBall_inter_weylChamber`, `lorentzUnitBall_inter_weylChamber_eq_convexHull` | [`LorentzBall.lean`](Papers/arxiv_2303_04728/LorentzBall.lean) |
| Exact volume & Lemma `lem:sum-asymp`, `eq:kappa-asymp` | `.tex:488-493`, Sec. 3.1 | `volume_lorentzUnitBall_eq_prod_kappa`, `exists_abs_sum_rpow_sub_le`, `exists_abs_harmonic_sub_log_le`, `exists_abs_kappa_sub_le`, `exists_abs_kappa_top_sub_log_le`, `tendsto_two_mul_prod_inv_kappa_rpow_inv` | [`LorentzBall.lean`](Papers/arxiv_2303_04728/LorentzBall.lean), [`VolumeAsymptotics.lean`](Papers/arxiv_2303_04728/VolumeAsymptotics.lean) |
| Corollary `cor:volume`, `eq:asymptotics` | `.tex:205-216` | `tendsto_vol_rpow_inv_lorentzUnitBall`, `isEquivalent_vol_rpow_inv_lorentzUnitBall` | [`NormIntersection.lean`](Papers/arxiv_2303_04728/NormIntersection.lean) |
| Lemma `lem:uniform-app` | `.tex:575-597` | `tendsto_approxErrorScale_zero`, `tendsto_prob_sup_abs_rearr_sub_limitOrderCurve`, `tendsto_measure_sup_abs_rearr_sub_limitOrderCurve` | [`UniformApprox.lean`](Papers/arxiv_2303_04728/UniformApprox.lean) |
| Lemma `lem:symmetry` | `.tex:747-756` | `tendsto_prob_empiricalAvg_of_signInvariant`, `tendsto_prob_empiricalAvg_of_signInvariant_of_continuous` | [`EmpiricalDistribution.lean`](Papers/arxiv_2303_04728/EmpiricalDistribution.lean) |
| Theorem `thm:main` | `.tex:221-240` | `tendsto_prob_empiricalAvg_lorentz_measure`, `tendsto_prob_empiricalAvg_lorentz`, `tendstoInMeasure_empiricalAvg_lorentz`, `tendsto_prob_empiricalMeasure_lorentz`, `tendsto_prob_levyProkhorov_empiricalMeasure_lorentz`, `tendstoInMeasure_empiricalMeasure_lorentz` | [`EmpiricalDistribution.lean`](Papers/arxiv_2303_04728/EmpiricalDistribution.lean) |
| Corollary `cor:coordinates` | `.tex:248-254` | `tendsto_integral_prod_prefix_lorentz`, `tendstoInDistribution_prefix_lorentz`, `tendsto_integral_prefix_lorentz_bounded`, `tendsto_integral_prefix_lorentz`, `tendsto_integral_prefix_lorentz_nat` | [`EmpiricalDistribution.lean`](Papers/arxiv_2303_04728/EmpiricalDistribution.lean) |
| Remarks on $q \to 1^+$ & compact support | `.tex:255-263` | `tendsto_limitingDensity_one_add_inv_nat`, `limitingDensity_eq_zero_of_lt`, `limitingDensity_top_eq_zero_of_one_lt`, `hasCompactSupport_limitingDensity` | [`EmpiricalDistribution.lean`](Papers/arxiv_2303_04728/EmpiricalDistribution.lean) |
| Theorem `thm:clt-inf` (i)–(iii) | `.tex:267-288` | `maxCoordLimitRV`, `maxCoordLimitMeasure`, `isGumbel_maxCoordLimitRV_add_eulerMascheroni`, `tendstoInDistribution_lInfNorm_sub_mean_lt_two` (`_self`), `tendstoInDistribution_lInfNorm_sub_mean_one_add_eulerMascheroni`, `tendstoInDistribution_lInfNorm_sub_mean_two` (`_self`), `tendstoInDistribution_lInfNorm_sub_mean_gt_two` (`_self`) | [`MaxCoordCLT.lean`](Papers/arxiv_2303_04728/MaxCoordCLT.lean) |
| Theorem `pro:lln-norm` | `.tex:295-309` | `tendsto_prob_rpow_neg_inv_lpNorm_volNormalizedLorentzUniformMeasure`, `tendsto_prob_rpow_neg_inv_lpNorm_volNormalizedLorentzBall`, `tendstoInMeasure_rpow_neg_inv_lpNorm_volNormalizedLorentzBall` | [`NormIntersection.lean`](Papers/arxiv_2303_04728/NormIntersection.lean) |
| Equation `eq:dirichlet` & Corollary `pro:intersect` | `.tex:314-340` | `volume_real_lpUnitBall_rpow_inv_eq`, `tendsto_vol_rpow_inv_lpUnitBall`, `tendsto_vol_volNormalizedLorentzBall_inter_smul_lp_of_gt`, `_of_lt`, `tendsto_vol_volNormalizedLorentzBall_inter_smul_lp` | [`NormIntersection.lean`](Papers/arxiv_2303_04728/NormIntersection.lean) |
| Remark on $q \to 1^+$ and $q \to \infty$ limits of $A_{q,r}$ | `.tex:342-350` | `tendsto_intersectThreshold_atOnePlus`, `tendsto_intersectThreshold_atTop` | [`NormIntersection.lean`](Papers/arxiv_2303_04728/NormIntersection.lean) |
| Conjecture `conj:allp`, `eq:ode` & Remark | `.tex:359-369`, `.tex:383-385` | `IsLorentzODEBoundarySol`, `LorentzEmpiricalConvergenceConjecture`, `pGaussianCDF`, `pGaussianCDF_satisfies_lorentzODE`, `qOneCDF`, `qOneCDF_satisfies_lorentzODE`, `pGaussianMeasure_eq_withDensity_half_deriv`, `limitingMeasure_eq_withDensity_half_deriv` | [`Heuristics.lean`](Papers/arxiv_2303_04728/Heuristics.lean) |
| Lemma `lem:transfer` | `.tex:1174-1186` | `empiricalCoordMeasure`, `transferWeight`, `setIntegral_quantile_rpow_mul_transferWeight_eq`, `mem_normalizedPosLorentzBall_iff_empiricalMeasure_mem` | [`Heuristics.lean`](Papers/arxiv_2303_04728/Heuristics.lean) |
| Lemma `lem:variation` | `.tex:1307-1314` | `signedMeasure_eq_add_dirac_of_ker_subset`, `signedMeasure_eq_add_dirac_of_ker_subset_toC0DualCLM` | [`Heuristics.lean`](Papers/arxiv_2303_04728/Heuristics.lean) |
