# Dynamics of a Double-Impulsive Control Model of Integrated Pest Management Using Perturbation Methods and Floquet Theory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fahad Al Basir, Jahangir Chowdhury, and Delfim F. M. Torres,
*"Dynamics of a Double-Impulsive Control Model of Integrated Pest Management Using Perturbation
Methods and Floquet Theory"*, `arXiv:2304.13548v1` (*Axioms* 12 (2023), no. 4, Art. 391, 14 pp.;
DOI: https://doi.org/10.3390/axioms12040391).

## Formalization Notes

Source formalized: Fahad Al Basir, Jahangir Chowdhury, and Delfim F. M. Torres,
*"Dynamics of a Double-Impulsive Control Model of Integrated Pest Management Using Perturbation
Methods and Floquet Theory"*, `arXiv:2304.13548v1` (`preprint-axioms-2203942.tex`).

1. **Carrying-capacity factor $k$ in the susceptible-pest threshold of Theorem 2 (`preprint-axioms-2203942.tex`, lines 385–402, 531, 548, 558, and 650–654, `arXiv:2304.13548v1`)**:
   - **Note**: In Theorem 2(i) (lines 385–389, restated in Subsection 3.3, lines 650–654) and Theorem 2(ii) (lines 395–402), as well as the comparison inequalities in the proof of Theorem 2 (lines 531, 548, 558), the susceptible-pest conversion term evaluated at the pest-free crop level $x = k$ is printed as $c_1 \alpha$ without the crop carrying-capacity factor $k$. By contrast, the linearized perturbation system (Subsection 3.3, line 458), the Floquet integral stability condition (lines 516 and 525), and both single-pesticide subcases (lines 664 and 676) include the factor $c_1 \alpha k$. Whenever $k > 1$ and $c_1 \alpha < d < c_1 \alpha k$ with sufficiently small pesticide impulses, the literal printed inequalities of Theorem 2(i) or Theorem 2(ii) hold on every period while the susceptible-pest Floquet multiplier exceeds $1$, so positive trajectories fail to converge to `pestFreeOrbit`.
   - **Lean counterexamples**: `Papers.arxiv_2304_13548.counterexample_unrepaired_cond1_same_period` ($\tau_1 = \tau_2 = 1$) and `Papers.arxiv_2304_13548.counterexample_unrepaired_cond3_diff_period` ($\tau_1 = 3 \neq 2 = \tau_2$) in `Papers/arxiv_2304_13548/Counterexamples.lean`, verified on strictly positive eighteen-parameter configurations satisfying `IPMParams.HasStandingAssumptions` and $c_1, c_2, \theta < 1$ from the strictly positive initial state `counterexamplePositiveInit` in $(0, \infty)^5$.
   - **Amended Lean statements**: `Papers.arxiv_2304_13548.IPMParams.stability_same_period_of_cond1`, `stability_same_period_of_pointwise`, `stability_of_floquetMultipliers_lt_one`, `stability_two_periods_of_cond3`, `stability_two_periods_of_pointwise`, `isLocallyAsymptoticallyStablePestFree_of_avg`, and `isGloballyAsymptoticallyStablePestFree_of_avg` in `Papers/arxiv_2304_13548/Stability.lean`.

2. **Exponent sign in the pest-free logistic crop formula and upper comparison bound (`preprint-axioms-2203942.tex`, lines 363–365 and 639–644, `arXiv:2304.13548v1`)**:
   - **Note**: In Subsection 3.2 (lines 363–365), the closed-form solution of the pest-free logistic crop equation $\dot{x} = r x (1 - x / k)$ (line 359) is printed as $x(t) = k x(0) / (x(0) + (k - x(0)) e^{r t})$ with $+r t$ in the exponent rather than $-r t$, and the upper logistic comparison bound in Subsection 3.3 (line 640) repeats $e^{r t}$ (whereas the companion lower bound in lines 641–643 uses the negative exponent $e^{-\{r - \delta_3 \alpha (1 + \phi)\} t}$). For $r > 0$ and $0 < x(0) < k$, the printed formula with $e^{r t}$ satisfies $\dot{x} = -r x (1 - x / k)$ rather than the logistic crop ODE and decays to $0$ rather than converging to $k$ as $t \to \infty$.
   - **Lean counterexamples**: `Papers.arxiv_2304_13548.not_hasDerivAt_printedLogisticFormula` and `Papers.arxiv_2304_13548.tendsto_printedLogisticFormula_zero` in `Papers/arxiv_2304_13548/Subsystems.lean`.
   - **Amended Lean statements**: `Papers.arxiv_2304_13548.hasDerivAt_logisticCropSol`, `Papers.arxiv_2304_13548.tendsto_logisticCropSol_atTop`, and `Papers.arxiv_2304_13548.crop_eq_logisticCropSol_of_pest_zero` in `Papers/arxiv_2304_13548/Subsystems.lean` (together with the crop comparison bounds `IPMParams.IsSolutionFrom.crop_le_max` and `IPMParams.IsSolutionFrom.eventually_crop_le_add_pos` in `Papers/arxiv_2304_13548/WellPosedness.lean`).

## Source & Attribution

- **Title**: *Dynamics of a Double-Impulsive Control Model of Integrated Pest Management Using Perturbation Methods and Floquet Theory*
- **Author(s)**: Fahad Al Basir, Jahangir Chowdhury, Delfim F. M. Torres
- **Copyright**: Copyright © 2023 Fahad Al Basir, Jahangir Chowdhury, and Delfim F. M. Torres (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2304.13548 (`arXiv:2304.13548v1`); DOI: https://doi.org/10.3390/axioms12040391; *Axioms* 12 (2023), no. 4, Art. 391, 14 pp.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2304.13548v1`. Mathematical statements, repaired formulations, counterexamples, and proofs have been translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2304_13548` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero
open-conjecture hypotheses:

- **Sections 2–3**: Formalized in full on canonical Euclidean and impulsive/Floquet ODE carriers
  (`EuclideanSpace ℝ (Fin 5)`, `ODE.nonnegOrthant (Fin 5)`, `TauCeti.dysonSeriesLeft`,
  `TauCeti.monodromyOp`), covering the five-compartment double-impulsive system (Eq. (1)), global
  well-posedness and nonnegativity invariance (Lemma 1), uniform boundedness (Theorem 1),
  decoupled periodic biopesticide and chemical pesticide subsystems (Subsection 3.2), pest-free
  logistic crop dynamics (Subsection 3.2), nonlinear perturbation equations and five-dimensional
  Floquet monodromy theory (Subsection 3.3), local Lyapunov, local asymptotic, and global
  asymptotic pest-free stability for equal, distinct, and single-agent impulse schedules
  (Theorem 2 and its single-agent subcases), and converse Floquet / time-averaged instability
  theorems.
- **Section 4**: Consists of numerical MATLAB `ode45` trajectory plots (Figures 1–4) without
  additional theorems; we formalize analytical instability and stability witnesses
  (`fig1UntreatedParams_unstable`, `fig3SameIntervalParams_stable`,
  `fig4DoubleImpulseParams_stable`, `fig4ScaledParams_stable`) corresponding to the untreated,
  equal-interval, and distinct-period double-impulsive parameter regimes.
- **Sections 1 & 5**: Prose biological motivation, literature review, and qualitative discussion
  (no mathematical statements).
- **Statement discrepancies**: Two typographical discrepancies in `arXiv:2304.13548v1` (omission of
  the carrying-capacity factor $k$ from $c_1 \alpha$ in Theorem 2(i)–(ii), and $+r t$ instead of
  $-r t$ in the pest-free logistic crop formula and upper comparison bound) are documented in
  `## Formalization Notes` alongside standing-assumption counterexamples and amended theorems.

## Section-to-Module Mapping

| Source section / result (`preprint-axioms-2203942.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 2 (Eq. (1)), Subsection 3.2 (periodic pesticide orbits), Subsection 3.3 (stability definitions) | `Papers/arxiv_2304_13548/Defs.lean` | `State`, `IPMParams`, `IPMParams.HasStandingAssumptions`, `IPMParams.ipmDrift`, `IPMParams.impulseJump`, `IPMParams.IsSolutionFrom`, `IPMParams.impulseTime`, `IPMParams.vStar`, `IPMParams.sStar`, `IPMParams.pestFreeOrbit`, `IPMParams.IsLocallyStablePestFree`, `IPMParams.IsLocallyAsymptoticallyStablePestFree`, `IPMParams.IsGloballyAsymptoticallyStablePestFree` |
| Subsection 3.1 (Lemma 1) & global IVP well-posedness | `Papers/arxiv_2304_13548/WellPosedness.lean` | `IPMParams.IsSolutionFrom.mem_nonnegOrthant`, `IPMParams.IsSolution.mem_nonnegOrthant`, `IPMParams.exists_isSolutionFrom`, `IPMParams.existsUnique_on_Ioi_isSolutionFrom`, `IPMParams.IsSolutionFrom.crop_le_max` |
| Subsection 3.1 (Theorem 1) | `Papers/arxiv_2304_13548/Boundedness.lean` | `totalBiomass`, `IPMParams.decayRateM`, `IPMParams.logisticPeakM₀`, `IPMParams.asymptoticTotalBound`, `IPMParams.IsSolutionFrom.totalBiomass_le_exp_bound`, `IPMParams.exists_pos_bound_of_isSolutionFrom`, `IPMParams.exists_pos_bound_of_isSolution` |
| Subsection 3.2 (decoupled pesticide and logistic crop subsystems) & Subsection 3.3 (residual comparison bounds) | `Papers/arxiv_2304_13548/Subsystems.lean` | `IPMParams.integral_vStar_zero_τ₁`, `IPMParams.integral_sStar_zero_τ₂`, `IPMParams.bioResidual`, `IPMParams.chemResidual`, `IPMParams.IsSolutionFrom.chemPesticide_eq`, `IPMParams.IsSolutionFrom.biopesticide_eq_of_infectedPest_eq_zero`, `logisticCropSol`, `crop_eq_logisticCropSol_of_pest_zero`, `printedLogisticFormula`, `not_hasDerivAt_printedLogisticFormula` |
| Subsection 3.3 (perturbation system, linearization, and Floquet monodromy theory) | `Papers/arxiv_2304_13548/Floquet.lean` | `IPMParams.perturbation`, `IPMParams.perturbationDrift`, `IPMParams.linearizedMatrix`, `IPMParams.fundamentalMatrix`, `IPMParams.monodromyMatrix`, `IPMParams.floquetMultiplier₁`..`floquetMultiplier₅`, `IPMParams.charpoly_monodromyMatrix`, `IPMParams.forall_isRoot_charpoly_monodromyMatrix_abs_lt_one_iff`, `benchmarkStabilizedParams_floquet_stable` |
| Subsection 3.3 (global attraction via zero-mean periodic gauge) | `Papers/arxiv_2304_13548/GaugeStability.lean` | `IPMParams.vGauge`, `IPMParams.sGauge`, `IPMParams.abs_vGauge_le`, `IPMParams.abs_sGauge_le`, `IPMParams.tendsto_sub_pestFreeOrbit_of_avg` |
| Subsection 3.3 (Theorem 2: equal-period, distinct-period, and single-agent stability) | `Papers/arxiv_2304_13548/Stability.lean` | `IPMParams.isLocallyAsymptoticallyStablePestFree_of_avg`, `IPMParams.isGloballyAsymptoticallyStablePestFree_of_avg`, `IPMParams.stability_of_floquetMultipliers_lt_one`, `IPMParams.stability_same_period_of_cond1`, `IPMParams.stability_same_period_of_pointwise`, `IPMParams.stability_two_periods_of_cond3`, `IPMParams.stability_two_periods_of_pointwise`, `IPMParams.stability_subcase_bio_only_of_pointwise`, `IPMParams.stability_subcase_chem_only_of_pointwise` |
| Subsection 3.3 (converse instability & Theorem 2 counterexamples); Section 4 (Figure 1) | `Papers/arxiv_2304_13548/Counterexamples.lean` | `IPMParams.not_isLocallyStablePestFree_of_one_lt_floquetMultiplier₂`, `IPMParams.not_isLocallyStablePestFree_of_one_lt_floquetMultiplier₃`, `counterexample_unrepaired_cond1_same_period`, `counterexample_unrepaired_cond3_diff_period`, `fig1UntreatedParams_unstable` |
| Subsection 3.2 ($x = 0$ boundary) & Section 4 (Figures 3 and 4) | `Papers/arxiv_2304_13548/Section4Regimes.lean` | `IPMParams.tendsto_sub_trivialPestFreeOrbit_of_crop_eq_zero`, `fig3SameIntervalParams_stable`, `fig4DoubleImpulseParams_stable`, `fig4ScaledParams_stable` |
