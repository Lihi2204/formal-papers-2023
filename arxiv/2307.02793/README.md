# Formalization of *Solvable stationary non equilibrium states* (`arXiv:2307.02793v2`)

## Source & Attribution

- **Title**: *Solvable stationary non equilibrium states*
- **Author(s)**: Gioia Carinci, Chiara Franceschini, Davide Gabrielli, Cristian Giardinà, Dimitrios Tsagkarogiannis
- **Copyright**: Copyright © 2023 Gioia Carinci, Chiara Franceschini, Davide Gabrielli, Cristian Giardinà, Dimitrios Tsagkarogiannis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.02793 (`arXiv:2307.02793v2`); arXiv math.PR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Formalization Scope

This directory formalizes the compiled mathematical definitions, intermediate generating-function, Frullani, Fubini, Laplace-uniqueness, and order-statistic association arguments, equilibrium specializations, and all three main theorems (Theorem 2.1, Theorem 4.1, and Theorem 6.1) of `arXiv:2307.02793v2` (`main.tex`, `2024-01-08`; initial `v1` `2023-07-06`). All proofs are verified in Lean 4 strictly **under standard Lean axioms** with zero `sorry`.

Two scope notes reflect the compiled source text:

1. **Discrepancy repaired in Section 4.2 (Eq. (4.5), see [Formalization Notes](#formalization-notes))**: As printed at `main.tex:551,553`, Eq. (4.5) writes `+` instead of `-` before the two reservoir tail terms $\mu(z) \int_{z_1}^{\infty} (d\alpha/\alpha) e^{-\alpha/T_A}$ and $\mu(z) \int_{z_N}^{\infty} (d\alpha/\alpha) e^{-\alpha/T_B}$. We refute the literal `+`-sign condition (`Papers.arxiv_2307_02793.heatInvariantDensity_fails_unrepaired_one` and `Papers.arxiv_2307_02793.not_isUnrepairedHeatStationary_heatInvariantDensity`) and prove Theorem 4.1 (`Papers.arxiv_2307_02793.heatInvariantDensity_isHeatStationary`) under the repaired `-`-sign condition `IsHeatStationary` consistent with the generator adjoint, the $N = 1$ equation Eq. (5.3), and the Laplace equation Eq. (5.11).
2. **Process construction in Section 4.1**: As noted in `main.tex:541`, the continuous heat conduction model has a dense set of jumps due to the $1/\alpha$ singularity at $0$, and the authors explicitly do not construct the Markov process or characterize the full generator domain. Matching `main.tex:525`, we define `heatGenerator` and prove its constituent integrals converge pointwise on bounded Lipschitz observables (`heatGenerator_integrable_on_posDomain` on $\Omega_N = (0, \infty)^N$ and `heatGenerator_integrable` globally). Uncompiled `%`-commented draft blocks in `main.tex` are excluded.

## Module Architecture

Root export module: [`Papers/arxiv_2307_02793.lean`](Papers/arxiv_2307_02793/) (re-exports every module below in `namespace Papers.arxiv_2307_02793`).

### Discrete Harmonic Model ($s = 1/2$, Sections 2–3, 6)

- `DiscreteHarmonic.lean`: lattice delta `siteDelta`, generators `discreteBulkGenerator` (Eq. (2.2)), `discreteBoundGenerator` (Eq. (2.3)), `discreteGenerator` (Eq. (2.1)), $N=1$ specialization `discreteGenerator_one_eq` (Eq. (3.2)), pointwise stationarity `IsDiscreteStationary` (Eq. (2.4)) and `isDiscreteStationary_one_iff` (Eq. (3.3)), adjoint equivalence `tsum_mul_discreteGenerator_eq_zero` / `isDiscreteStationary_of_tsum_mul_discreteGenerator_eq_zero`, reservoir densities `reservoirDensity`, geometric weights `geometricMeanWeight` (linked to `ProbabilityTheory.geometricMeasure`), `prodGeometricWeight`, ordered-simplex mixture weight `discreteInvariantWeight` (Eq. (2.6)), and `discreteInvariantMeasure` with `isProbabilityMeasure_discreteInvariantMeasure`.
- `DiscreteHarmonicMGF.lean`: elementary series identities (Eq. (3.5)), univariate and product geometric moment generating functions `geometricMGF` (Eq. (3.1)) and `prodGeometricMGF`, antiderivative `geometricMGFAntideriv` (Eq. (3.12)), and 1D telescoping (Eqs. (3.11) and (3.13)).
- `DiscreteHarmonicProductMGF.lean`: factored stationarity operators `discreteStationaryLHS` / `discreteStationaryRHS`, multivariate product MGF `hasSum_prodGeometricWeight_mul_prod_pow`, exact generating functions of the stationarity equations (`hasSum_prodGeometricWeight_discreteStationaryLHS`, `hasSum_prodGeometricWeight_discreteStationaryRHS`), difference identity (Eq. (3.15)), and Fubini slice cancellation on the ordered simplex (Eq. (3.16)).
- `DiscreteHarmonicProof.lean`: dominated summation over the ordered simplex, power-series uniqueness proof of Theorem 2.1 (`discreteInvariantWeight_isDiscreteStationary` and `discreteInvariantWeight_isDiscreteStationary_one`), generator expectation corollary `discreteInvariantMeasure_tsum_generator_eq_zero`, equilibrium specialization `prodGeometricWeight_isDiscreteStationary` ($\beta_A = \beta_B$), and non-vacuity witness `discreteHarmonic_joint_satisfiability_witness`.
- `DiscreteHarmonicAssociation.lean`: geometric mean parametrization `geometricMeanParam`, product measure `prodGeometricMeasure` (`isProbabilityMeasure_prodGeometricMeasure`, `prodGeometricMeasure_singleton`, `integral_prodGeometricMeasure`), product association `prodGeometricMeasure_isAssociated`, stochastic monotonicity `integral_prodGeometricMeasure_mono`, parameter continuity `continuousOn_integral_prodGeometricMeasure`, mixture formula `integral_discreteInvariantMeasure_eq_orderSimplexUniform`, positive association proof of Theorem 6.1 (discrete case) via `discreteInvariantMeasure_cov_nonneg_of_bdd`, `discreteInvariantMeasure_isAssociated_of_nonneg`, `discreteInvariantMeasure_isAssociated`, and `discreteInvariantWeight_tsum_mul_ge_mul_tsum` (Eq. (6.1)), plus the $N = 2$ non-vacuity witness `discreteAssociation_witness`.

### Continuous Integrable Heat Conduction Model ($s = 1/2$, Sections 4–6)

- `ContinuousHeat.lean`: state domain `posDomain` ($(0, \infty)^N$), generators `heatBulkGenerator` (Eq. (4.2)), `heatBoundGenerator` (Eq. (4.3)), `heatGenerator` (Eq. (4.1)), bounded Lipschitz integrability `heatGenerator_integrable_on_posDomain` and `heatGenerator_integrable`, $N = 1$ generators `heatGenerator_one_eq_on_posDomain` and `heatGenerator_one_eq` (Eq. (5.2)), repaired `heatStationaryResidual` / `IsHeatStationary` vs. literal `unrepairedHeatStationaryResidual` / `IsUnrepairedHeatStationary` (Eq. (4.5)), `heatStationaryResidual_one_eq` (Eq. (5.3)), exponential densities `exponentialDensity` (via `ProbabilityTheory.exponentialPDFReal`), `prodExponentialDensity`, ordered-simplex mixture `heatInvariantDensity` (Eq. (4.10)), `heatInvariantMeasure` with `isProbabilityMeasure_heatInvariantMeasure`, and MGF `exponentialMGF` (Eq. (5.1), via `TauCeti.Probability.mgf_id_expMeasure`) with antiderivative `expMGFAntideriv` (Eq. (5.8)).
- `ContinuousHeatProof.lean`: domain separation bounds, fixed-parameter integrability `integrableOn_bdry_and_bulk_fixed`, factorization lemmas for boundary and bulk jump integrals, reversible equilibrium proof `prodExponentialDensity_isHeatStationary` ($T_A = T_B = T$), and uniform MGF bounds.
- `ContinuousHeatLaplace.lean`: Frullani integral wrappers via `Mathlib.Analysis.SpecialFunctions.FrullaniIntegral` (`Frullani.integral_Ioi_eq`), 1D telescoping `integral_Icc_log_telescoping`, Tonelli–Frullani product integration engine, and exact Laplace transforms + uniform $L^1$ bounds for boundary terms (`laplace_bdryGain_sub`, `laplace_bdryLoss_add`).
- `ContinuousHeatBulkLaplace.lean`: exact Laplace transform and uniform $L^1$ bound for bulk energy-exchange jumps (`laplace_bulkJump_add`).
- `ContinuousHeatFubini.lean`: positivity `heatInvariantDensity_pos`, convergence of all stationarity integrals `heatInvariantDensity_isHeatStationaryIntegrable`, and simplex Fubini interchange `heatStationaryResidual_heatInvariantDensity_eq_integral`.
- `ContinuousHeatContinuity.lean`: dominated convergence continuity of the residual `continuousOn_heatStationaryResidual_heatInvariantDensity` on $(0, \infty)^N$.
- `ContinuousHeatMain.lean`: joint measurability and Tonelli lifting yielding `laplace_heatStationaryResidual_eq_zero`, multivariate Laplace determinacy via `TauCeti.Measure.ext_of_forall_lintegral_exp_sum_eq`, and pointwise stationarity Theorem 4.1 (`heatInvariantDensity_isHeatStationary` and `heatInvariantDensity_isHeatStationary_one`).
- `ContinuousHeatErrata.lean`: $N = 1$ failure (`heatInvariantDensity_fails_unrepaired_one`), general-$N$ refutation (`not_isUnrepairedHeatStationary_heatInvariantDensity`), and concrete $N = 2$ witness (`continuousHeat_joint_satisfiability_witness`).
- `ContinuousHeatAssociation.lean`: product exponential measure `prodExponentialMeasure` (`isProbabilityMeasure_prodExponentialMeasure`, `prodExponentialMeasure_eq_withDensity`, `integral_prodExponentialMeasure`), product association `prodExponentialMeasure_isAssociated`, monotone coupling `integral_prodExponentialMeasure_mono`, parameter continuity `continuousOn_integral_prodExponentialMeasure`, mixture formula `integral_heatInvariantMeasure_eq_orderSimplexUniform`, positive association proof of Theorem 6.1 (continuous case) via `heatInvariantMeasure_cov_nonneg_of_bdd`, `heatInvariantMeasure_isAssociated`, `heatInvariantMeasure_integral_mul_ge_mul_integral`, and the positive-orthant $\Omega_N = (0, \infty)^N$ FKG inequality `heatInvariantMeasure_integral_mul_ge_mul_integral_on_posDomain` (`heatInvariantMeasure_compl_posDomain`), plus the $N = 2$ non-vacuity witness `continuousAssociation_witness`.

### Reused Library Infrastructure

The formalization directly reuses shared carriers and lemmas from Mathlib (`ProbabilityTheory.geometricMeasure`, `ProbabilityTheory.exponentialPDFReal`, `ProbabilityTheory.expMeasure`, `Frullani.integral_Ioi_eq`), TauCeti (`TauCeti.Measure.ext_of_forall_lintegral_exp_sum_eq`, `TauCeti.Probability.mgf_id_expMeasure`, `TauCeti.Data.Fin.Tuple.OrderStatistic`, `TauCeti.Probability.Distributions.{Uniform,Exponential,Geometric}.Basic`, `TauCeti.MeasureTheory.Measure.PiWithDensity`), and `PaperLib`:
- `PaperLib.MeasureTheory.Integral.OrderSimplex`: `MeasureTheory.orderSimplex`, compactness/measurability, Fubini slicing `MeasureTheory.setIntegral_orderSimplex_succ`, and volume $(b - a)^N / N!$.
- `PaperLib.Probability.Moments.GeneratingFunctionUniqueness`: univariate and multivariate real power-series identity theorems on $[0, R)^N$.
- `PaperLib.Statistics.Dependence.Correlation`: `ProbabilityTheory.IsAssociated`, product association `ProbabilityTheory.isAssociated_id_pi`, and `ProbabilityTheory.IsAssociated.comp_monotone`.
- `PaperLib.Probability.Distributions.StochasticDomination`: `ProbabilityTheory.StochasticallyDominates`, `ProbabilityTheory.StochasticallyDominates.measure_ge_le`.
- `PaperLib.Statistics.Dependence.OrderStatisticsAssociation`: `ProbabilityTheory.orderStatTuple`, `ProbabilityTheory.isAssociated_orderStatTuple_pi`, `ProbabilityTheory.IsAssociated.integral_mul_ge_mul_integral`, `MeasureTheory.orderSimplexUniform`, `MeasureTheory.map_orderStatTuple_pi_uniformMeasure`, `ProbabilityTheory.isAssociated_orderSimplexUniform`, `ProbabilityTheory.stochasticallyDominates_geometricMeasure`, and `ProbabilityTheory.stochasticallyDominates_expMeasure`.

## Main Source-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2307_02793.*`) |
| :--- | :--- |
| Eqs. (2.1)–(2.3) | `discreteBulkGenerator`, `discreteBoundGenerator`, `discreteGenerator` |
| Eq. (2.4) | `IsDiscreteStationary` |
| Eqs. (3.2), (3.3) | `discreteGenerator_one_eq`, `isDiscreteStationary_one_iff` |
| Simplex $O_N^{\rho_A,\rho_B}$ & volume | `MeasureTheory.orderSimplex`, `MeasureTheory.volume_real_orderSimplex` |
| Theorem 2.1 (Eq. (2.6)) | `discreteInvariantWeight_isDiscreteStationary`, `discreteInvariantWeight_isDiscreteStationary_one` |
| Eqs. (3.1), (3.5), (3.12) | `geometricMGF`, `hasSum_pow_mul_harmonic_of_abs_lt_one`, `geometricMGFAntideriv` |
| Eqs. (3.11)–(3.16) | `intervalIntegral_log_geometricMGF_telescoping`, `setIntegral_orderSimplex_log_geometricMGF_telescoping` |
| Bounded Lipschitz domain (`main.tex:525`, Eqs. (4.1)–(4.3)) | `heatGenerator_integrable_on_posDomain`, `heatGenerator_integrable`, `heatBulkGenerator`, `heatBoundGenerator`, `heatGenerator` |
| Eq. (4.5) (literal `+` vs. repaired `-`) | `IsUnrepairedHeatStationary` (disproved) / `IsHeatStationary` (repaired) |
| Eqs. (5.2), (5.3) | `heatGenerator_one_eq_on_posDomain`, `heatGenerator_one_eq`, `heatStationaryResidual_one_eq` |
| Theorem 4.1 (Eq. (4.10)) | `heatInvariantDensity_isHeatStationary`, `heatInvariantDensity_isHeatStationary_one` |
| Eqs. (5.1), (5.8), (5.11) | `exponentialMGF`, `expMGFAntideriv`, `laplace_heatStationaryResidual_eq_zero` |
| Reversible equilibria ($\beta_A = \beta_B$, $T_A = T_B$) | `prodGeometricWeight_isDiscreteStationary`, `prodExponentialDensity_isHeatStationary` |
| Esary–Proschan–Walkup association & order statistics (Esary–Proschan–Walkup, 1967) | `ProbabilityTheory.IsAssociated`, `ProbabilityTheory.isAssociated_orderStatTuple_pi`, `ProbabilityTheory.isAssociated_orderSimplexUniform` |
| Stochastic monotonicity ($\underline m \le \underline m' \implies \mathcal{G}_{\underline m} \preccurlyeq \mathcal{G}_{\underline m'}$, $\mathcal{E}_{\underline m} \preccurlyeq \mathcal{E}_{\underline m'}$) | `integral_prodGeometricMeasure_mono`, `integral_prodExponentialMeasure_mono` |
| Theorem 6.1 (Eq. (6.1), discrete $\mu_N^{\rho_A,\rho_B}$) | `discreteInvariantMeasure_isAssociated_of_nonneg`, `discreteInvariantMeasure_isAssociated`, `discreteInvariantWeight_tsum_mul_ge_mul_tsum` |
| Theorem 6.1 (continuous $\mu_N^{T_A,T_B}$) | `heatInvariantMeasure_isAssociated`, `heatInvariantMeasure_integral_mul_ge_mul_integral`, `heatInvariantMeasure_integral_mul_ge_mul_integral_on_posDomain` |
| Non-vacuity joint witnesses ($N = 2$) | `discreteHarmonic_joint_satisfiability_witness`, `continuousHeat_joint_satisfiability_witness`, `discreteAssociation_witness`, `continuousAssociation_witness` |

## Formalization Notes

Source: Gioia Carinci, Chiara Franceschini, Davide Gabrielli, Cristian Giardinà, and Dimitrios Tsagkarogiannis, *Solvable stationary non equilibrium states* (`arXiv:2307.02793v2`, `main.tex`).

### 1. Discrete Harmonic Model (`main.tex`, Sections 2–3)

No discrepancies found. The generators Eqs. (2.1)–(2.3) and Eq. (3.2), stationarity conditions Eq. (2.4) and Eq. (3.3), generating-function identities Eqs. (3.1), (3.5), (3.11)–(3.13), (3.15), and (3.16), and Theorem 2.1 (Eq. (2.6)) hold as stated for all $N \ge 1$ and $0 < \beta_A < \beta_B < 1$.

### 2. Continuous Heat Conduction Model: Sign Discrepancy in Eq. (4.5) (`main.tex:550–556`, `551, 553`)

- **Location**: Section 4.2, `main.tex:550–556`, Eq. (4.5) (lines `551` and `553`; unchanged in `v2`).
- **Printed statement**: The compiled stationarity equation prints `+` before both reservoir tail terms:
  $$+\,\mu(z)\int_{z_1}^{+\infty}\frac{d\alpha}{\alpha}e^{-\alpha/T_A} \qquad\text{and}\qquad +\,\mu(z)\int_{z_N}^{+\infty}\frac{d\alpha}{\alpha}e^{-\alpha/T_B}.$$
- **Mathematical discrepancy**: By integration by parts against the generator $L_N$ (Eqs. (4.1)–(4.3)), the gain from a reservoir jump that lands at configuration $z$ comes from $0 < \alpha < z_x$, whereas the loss out of configuration $z$ integrates over all $\alpha \in (0, \infty)$; splitting $\int_0^\infty (d\alpha/\alpha) e^{-\alpha/T} \mu(z) = \int_0^{z_x} \dots + \int_{z_x}^\infty \dots$ leaves a **negative** tail term $-\,\mu(z)\int_{z_x}^{+\infty}(d\alpha/\alpha)e^{-\alpha/T}$. Both signs are already negative in the paper's own $N = 1$ equation Eq. (5.3) (`main.tex:594–601`, moving the right-hand side over) and in the Laplace-transform identity Eq. (5.11) (`main.tex:644–648`), where $\mu(z)\int_{z_1}^\infty (d\alpha/\alpha)e^{-\alpha/T_A}$ and $\mu(z)\int_{z_N}^\infty (d\alpha/\alpha)e^{-\alpha/T_B}$ contribute with `-` signs to match the left-hand side of Eq. (5.11).
- **Formalized refutation (under standard Lean axioms)**:
  - `Papers.arxiv_2307_02793.unrepairedHeatStationaryResidual` and `Papers.arxiv_2307_02793.IsUnrepairedHeatStationary` (`Papers/arxiv_2307_02793/ContinuousHeat.lean`) capture the literal `+`-sign expression from `main.tex:550–556`.
  - `Papers.arxiv_2307_02793.heatInvariantDensity_fails_unrepaired_one` (`Papers/arxiv_2307_02793/ContinuousHeatErrata.lean`) proves that for $N = 1$, $0 < T_A < T_B$, and every $z \in (0, \infty)^1$, `0 < unrepairedHeatStationaryResidual 1 Nat.one_pos TA TB (heatInvariantDensity 1 TA TB) z`.
  - `Papers.arxiv_2307_02793.not_isUnrepairedHeatStationary_heatInvariantDensity` (`Papers/arxiv_2307_02793/ContinuousHeatErrata.lean`) proves `¬ IsUnrepairedHeatStationary N hN TA TB (heatInvariantDensity N TA TB)` for every $N > 0$ and $0 < T_A < T_B$.
- **Sharp repair and downstream proof**:
  - `Papers.arxiv_2307_02793.heatStationaryResidual` and `Papers.arxiv_2307_02793.IsHeatStationary` replace the `+` signs on both `bdryGainOut` terms with `-` signs.
  - `Papers.arxiv_2307_02793.heatStationaryResidual_one_eq` establishes consistency with Eq. (5.3) at $N = 1$, and `Papers.arxiv_2307_02793.heatInvariantDensity_isHeatStationary` proves Theorem 4.1 for all $N > 0$ and $0 < T_A < T_B$.
  - `Papers.arxiv_2307_02793.continuousHeat_joint_satisfiability_witness` exhibits $N = 2$, $T_A = 1$, $T_B = 2$ satisfying positive ordered-simplex volume, repaired stationarity, probability-measure normalization, positive density at $(1, 1)$, and failure of the unrepaired condition.

### 3. Positive Association / FKG Inequality (`main.tex`, Section 6, Theorem 6.1)

No discrepancies found. Following `main.tex:684–732`, `Theorem 6.1` holds as stated for both $\mu_N^{\rho_A,\rho_B}$ and $\mu_N^{T_A,T_B}$: `IsAssociated` captures Definition 1.1 of Esary–Proschan–Walkup (1967) for square-integrable coordinatewise nondecreasing measurable observables, `discreteInvariantWeight_tsum_mul_ge_mul_tsum` gives the integrable series form Eq. (6.1) in the discrete setting, and `heatInvariantMeasure_integral_mul_ge_mul_integral_on_posDomain` proves the inequality for observables nondecreasing on $\Omega_N = (0, \infty)^N$ in the continuous setting (using `heatInvariantMeasure_compl_posDomain`).
