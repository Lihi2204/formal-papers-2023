# Local Weighted Topological Pressure (`arXiv:2307.08021`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Local weighted topological pressure*
- **Author(s)**: Fangzhou Cai
- **Copyright**: Copyright © 2023 Fangzhou Cai (`arXiv:2307.08021v1`, 2023 preprint; published in *Journal of Mathematical Physics* 65, 2024; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.08021 (`arXiv:2307.08021v1`, 2023 preprint); published in *Journal of Mathematical Physics* 65 (2024), DOI: https://doi.org/10.1063/5.0195440
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `0`-`sorry` Lean 4 formalization of every definition, remark,
lemma, claim, proposition, theorem, and corollary in Fangzhou Cai, *Local weighted topological
pressure*, `arXiv:2307.08021v1` (2023; published in *Journal of Mathematical Physics* 65, 2024).

Every declaration in `Papers.arxiv_2307_08021` and its supporting `PaperLib` ergodic-theory
leaves is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero custom axioms and zero external theorem hypotheses.

## Mathematical Conventions & Notation Dictionary

- **Factor-tower indexing**: The source paper indexes a $k$-level factor tower by $i \in \{1, \dots, k\}$
  with cumulative factor maps $\tau_{i-1} : X_1 \to X_i$ ($\tau_0 = \mathrm{id}_{X_1}$) and weights
  $\mathbf{a} = (a_1, \dots, a_k)$ satisfying $a_1 > 0$ and $a_i \ge 0$. In Lean, a $(m + 1)$-level
  factor tower (`k = m + 1`) is indexed over `Fin (m + 1)` (`i = 0, \dots, m`), with top system
  `(X 0, T 0)`, cumulative factor maps `τ : ∀ i : Fin (m + 1), X 0 → X i` (`τ 0 = id`), and weight
  predicate `IsValidWeights a` (`0 < a 0 ∧ ∀ i, 0 ≤ a i`).
- **Open-cover measure entropies**:
  - Cai's subadditive static-limit cover entropy
    $h_\mu(T, \mathcal{U}) = \lim_{n \to \infty} \frac{1}{n} H_\mu(\mathcal{U}_0^{n-1})$
    (`main.tex` line 458) corresponds to `MeasureTheory.romagnoliOpenCoverEntropy T μ 𝒰`.
  - Cai's partition-refinement infimum cover entropy
    $h_\mu^+(T, \mathcal{U}) = \inf_{\alpha \succeq \mathcal{U}} h_\mu(T, \alpha)$
    (`main.tex` line 459) corresponds to `MeasureTheory.openCoverMeasureEntropy T μ 𝒰`.

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Module | Lean declaration(s) |
|---|---|---|
| Standing tower & weights (L173–175) | `Defs.lean` | `IsFactorTower`, `IsValidWeights`, `weightPrefixSum`, `weightedHorizon` |
| Definition 2.1: $\mathbf{a}$-weighted Bowen ball (L176–180) | `Defs.lean` | `weightedBowenBall` |
| Definition 2.2: Weighted & average weighted pressure (L184–212) | `Defs.lean` | `weightedTermCost`, `IsBowenSubcover`, `weightedPressurePremeasure`, `weightedPressureMeasure`, `weightedScalePressure`, `weightedScalePressure_eq_sSup`, `weightedPressure`, `IsWeightedBowenCover`, `avgWeightedPressureFnPremeasure`, `avgWeightedPressurePremeasure`, `avgWeightedPressureMeasure`, `avgWeightedScalePressure`, `avgWeightedScalePressure_eq_sSup`, `avgWeightedPressure` |
| Monotonicity, scale limits & shifts (Sec. 2) | `BasicProperties.lean` | `weightedScalePressure_anti_radius`, `tendsto_weightedScalePressure_nhdsGT_zero`, `avgWeightedScalePressure_anti_radius`, `tendsto_avgWeightedScalePressure_nhdsGT_zero`, `localWeightedPressure_mono_subset`, `avgLocalWeightedPressure_add_const` |
| Proposition 2.3: Equivalence $P^{\mathbf{a}} = P_W^{\mathbf{a}}$ (L216–218) | `PressureEquivalence.lean` | `avgWeightedScalePressure_le_weightedScalePressure`, `weightedScalePressure_six_mul_le_avgWeightedScalePressure`, `weightedPressure_eq_avgWeightedPressure` |
| Definition 2.4: Local & average local weighted pressure (L225–249) | `Defs.lean` | `tailCoverJoin`, `weightedCoverJoin`, `IsLocalCoverSubcover`, `localWeightedPressurePremeasure`, `localWeightedPressureMeasure`, `localWeightedPressure`, `localWeightedPressure_eq_sSup`, `IsWeightedLocalCover`, `avgLocalWeightedPressureFnPremeasure`, `avgLocalWeightedPressurePremeasure`, `avgLocalWeightedPressureMeasure`, `avgLocalWeightedPressure`, `avgLocalWeightedPressure_eq_sSup` |
| Theorem 2.5: Open-cover supremum & small-diameter limit (L256–275) | `PressureEquivalence.lean` | `coverDiam`, `maxCoverDiam`, `neBot_comap_maxCoverDiam`, `localWeightedPressure_le_weightedScalePressure_of_lebesgue`, `weightedScalePressure_le_localWeightedPressure_of_coverDiam_lt`, `avgLocalWeightedPressure_le_avgWeightedScalePressure_of_lebesgue`, `avgWeightedScalePressure_le_avgLocalWeightedPressure_of_coverDiam_lt`, `weightedPressure_eq_iSup_localWeightedPressure`, `weightedPressure_eq_iSup_finite_localWeightedPressure`, `tendsto_localWeightedPressure_small_diam`, `avgWeightedPressure_eq_iSup_avgLocalWeightedPressure`, `avgWeightedPressure_eq_iSup_finite_avgLocalWeightedPressure`, `tendsto_avgLocalWeightedPressure_small_diam`, `weightedPressure_eq_local_and_avg_identities` |
| Proposition 2.6: Power rule for $T_1^M$ (L278–313) | `PowerRule.lean` | `localWeightedPressure_iterate`, `avgLocalWeightedPressure_iterate` |
| Proposition 3.1: Weighted Shannon–McMillan–Breiman (L321–327) | `LowerBoundPrep.lean` | `ae_tendsto_infoFun_weightedDynJoin`, `ergodic_ae_tendsto_infoFun_weightedDynJoin` |
| Lemma 3.2: Open-cover approximation of a Borel partition (L328–340) | `LowerBoundPrep.lean` | `exists_openCover_approx_partition` |
| Theorem 3.3: Local lower bound on $\mathrm{supp}\,\mu$ (L343–428) | `LowerBound.lean` | `exists_openCover_localWeightedPressure_ge` |
| Remark 3.4: Open-cover entropy matching (L429–438) | `LowerBound.lean` | `exists_openCover_localWeightedPressure_ge_and_romagnoliEntropy_close` |
| Lemma 3.5 (nested in Remark 3.4; HMRY Lemma 9): Cover-entropy continuity (L429–438) | `LowerBound.lean` | `exists_delta_openCoverMeasureEntropy_sub_lt_of_symmDiff_tds` |
| Corollary 3.6: Global lower variational inequality (L440–452) | `LowerBound.lean` | `measure_entropy_add_integral_le_weightedPressure`, `iSup_measure_entropy_add_integral_le_weightedPressure` |
| Lemma 4.1: Factor invariance of cover entropy (L462–464) | `LocalFrostman.lean` | `romagnoliOpenCoverEntropy_factor_preimage` |
| Lemma 4.2: Invertible equality $h_\mu^+ = h_\mu$ (L465–467) | `LocalFrostman.lean` | `openCoverMeasureEntropy_eq_romagnoliOpenCoverEntropy_of_homeomorph` |
| Lemma 4.3: Ergodic decomposition of $h_\mu(T, \mathcal{U})$ (L468–471) | `LocalFrostman.lean` | `romagnoliOpenCoverEntropy_eq_integral_ergodicComponent` |
| Lemma 4.4: Cao–Feng–Huang empirical Cesàro bound (L474–478) | `LocalFrostman.lean` | `partitionEntropy_dynamicalRefinement_div_le_cesaro` |
| Lemma 4.5: Feng–Huang Cesàro step continuity (L479–484) | `LocalFrostman.lean` | `abs_partitionEntropy_cesaro_succ_sub_le`, `abs_partitionEntropy_cesaro_add_sub_le` |
| Lemma 4.6: Feng–Huang ceiling-difference limsup lemma (L485–489) | `LocalFrostman.lean` | `limsup_sum_natCeil_sub_nonneg` |
| Lemma 4.7: HMRY monotone partition infimum (L490–493) | `LocalFrostman.lean` | `sInf_monotone_finpartition_refining_eq` |
| Lemma 4.8: Local Dynamical Frostman Lemma (L499–513) | `LocalFrostman.lean` | `local_dynamical_frostman` |
| Cover oscillation $w_f(\mathcal{V})$ (L514) | `Defs.lean`, `ZeroDimUpperBound.lean` | `coverOscillation`, `coverOscillation_add_const` |
| Claim in Theorem 4.9: Single-scale Frostman step (L525–611) | `ZeroDimStepBound.lean` | `ClopenCoverPart`, `nonempty_clopenCoverPart`, `zeroDim_frostman_step_bound` |
| Theorem 4.9, Case 1: Invertible zero-dimensional upper bound (L519–620) | `ZeroDimUpperBound.lean` | `avgLocalWeightedPressure_ne_top_of_finite`, `local_weighted_variational_upper_zeroDim_invertible` |
| Theorem 4.9, General zero-dimensional upgrade | `ZeroDimGeneralUpper.lean` | `local_weighted_variational_upper_zeroDim` |
| Theorem 4.9, Case 2 & Full General Theorem (L515–641) | `VariationalPrinciple.lean` | `local_weighted_variational_upper_invertible`, `local_weighted_variational_upper_two_osc`, `local_weighted_variational_upper` |
| Lemma 4.10: Open-cover conditional entropy approximation (L690–700) | `WeightedCoverEntropy.lean` | `exists_openCover_condPartitionEntropy_preimage_lt` |
| Theorem 4.11: Three-way weighted KS entropy supremum (L703–752) | `WeightedCoverEntropy.lean` | `limsup_weightedCoverStaticEntropy_div_le_tail`, `weighted_romagnoliOpenCoverEntropy_tailCoverJoin_le`, `weightedKolmogorovSinaiEntropy_eq_iSup_limsup_and_liminf`, `weightedKolmogorovSinaiEntropy_real_eq_iSup_limsup_and_liminf` |
| Corollary 4.12: Tail-cover Romagnoli entropy supremum (L753–755) | `WeightedCoverEntropy.lean` | `iSup_weighted_romagnoliOpenCoverEntropy_tailCoverJoin_eq` |
| Corollary 4.13: Variational principle for weighted pressure (L757–759) | `VariationalPrinciple.lean` | `weighted_variational_principle`, `weightedPressure_eq_iSup_ergodic` |
| Concrete $k = 2$ Bernoulli shift factor-tower witness | `VariationalPrinciple.lean` | `bernoulliAlphabet`, `bernoulliTowerSpace`, `bernoulliTowerMap`, `bernoulliTowerFactor`, `bernoulliTowerWeights`, `bernoulliTowerPotential`, `isFactorTower_bernoulliTower`, `isValidWeights_bernoulliTowerWeights`, `bernoulliTower_nonInjective_and_weightedPressure_ge_one` |

## Reusable `PaperLib` Additions

Six general ergodic-theoretic modules were developed in
`PaperLib/Dynamics/Ergodic/KolmogorovSinai/` alongside their companion `.tex` specifications:

- `WeightedJoin.lean`: multi-scale dynamical partition joins, time-slice decomposition, and
  telescoping chain rules.
- `WeightedMarkov.lean`: Doob maximal $L^1$ inequalities for supremum information functions and
  conditional expectation approximation along multi-scale joins.
- `WeightedBlock.lean`: telescoping block-sum approximation and pointwise convergence of weighted
  block sums.
- `WeightedEquipartition.lean`: Feng–Huang weighted Shannon–McMillan–Breiman theorem (almost
  everywhere and $L^1$ convergence).
- `CesaroEntropy.lean`: Cesàro empirical measure concavity, Cao–Feng–Huang subadditivity,
  Feng–Huang empirical continuity, ceiling-difference limsup nonnegativity, and Kenyon–Peres
  zero-dimensional Borel extensions (`exists_compact_zeroDim_extension`,
  `exists_compact_zeroDim_homeomorph_extension`).
- `CoverFactorInvariance.lean`: indexed partition coarsening, clopen partition approximation on
  compact zero-dimensional spaces, Romagnoli factor invariance, invertible cover-entropy
  coincidence, and Walters–HMRY symmetric-difference continuity.
