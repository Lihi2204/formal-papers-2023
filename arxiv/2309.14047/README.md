# Random-Energy Secret Sharing via Extreme Synergy (`arXiv:2309.14047v1`)

Lean 4 formalization of the mathematical definitions, thermodynamic limits, ternary phase diagram, and information-theoretic threshold secret-sharing results in *Random-Energy Secret Sharing via Extreme Synergy* (`arXiv:2309.14047v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: Vudtiwat Ngampruetikorn and David J. Schwab, *"Random-Energy Secret Sharing via Extreme Synergy"*, `arXiv:2309.14047v1`, *Phys. Rev. Lett.* **133**, 257401 (2024).

None.

## Source & Attribution

- **Title**: *Random-Energy Secret Sharing via Extreme Synergy*
- **Author(s)**: Vudtiwat Ngampruetikorn, David J. Schwab
- **Copyright**: Copyright © 2023 Vudtiwat Ngampruetikorn, David J. Schwab (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.14047 (`arXiv:2309.14047v1`); DOI: https://doi.org/10.1103/PhysRevLett.133.257401; Phys. Rev. Lett. 133, 257401 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized declarations live inside `namespace Papers.arxiv_2309_14047` and depend exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems, or conditional conjecture hypotheses. Every analytical equation, footnote, and phase-diagram characterization in the paper is proved formally; numerical Monte Carlo curves for $N = 27$ across 20 random realizations (Figures 4 and 5) are non-deductive simulations outside formal proof scope, while their qualitative finite-size theorems (strict positivity of subsystem and conditional entropies and the strict gap to exact recovery at any finite $N$ and finite $\beta$) are proved in `Basic.lean`.

## Module Structure

- `Papers/arxiv_2309_14047/Basic.lean` — Finite-$N$ REM canonical ensemble (Eq. 1), bit-entropy Legendre formula (Eq. 3, finite-$N$), subsystem projections, chain rules, share-count monotonicity (Footnotes 5–6), and finite-system non-freezing and recovery-gap theorems (Figures 4–5):
  - Ising configuration space `SpinConfig N`, spin sign `spinSign`, critical inverse temperature `criticalInvTemp` ($\beta_c = 2\sqrt{\ln 2}/J$), and reduced temperature `reducedTemp` ($t = \beta_c / \beta$).
  - Partition function `remPartitionFn`, log-partition function `remLogPartitionFn`, canonical Boltzmann–Gibbs distribution `remGibbsPMF` and measure `remGibbsMeasure`, total bit-entropy `remEntropyBits`, maximum-entropy bound `remEntropyBits_le_natCast`, infinite-temperature value `remEntropyBits_zero`, and Legendre differential identity `remEntropyBits_eq_sub_deriv`.
  - Subsystem restriction `subsystemRestrict`, marginal entropy `remSubsystemEntropyBits`, conditional entropy `remCondEntropyBits`, mutual information `remMutualInfoBits`, chain rules (`remCondEntropyBits_eq_sub`, `remMutualInfoBits_eq_sub_cond`, `remMutualInfoBits_eq_add_sub_union`), capacity bound `remMutualInfoBits_le_min`, and share-count monotonicity (`remCondEntropyBits_anti_right`, `remMutualInfoBits_mono_right`, `remMutualInfoBits_eq_zero_of_subset`, `remMutualInfoBits_eq_entropy_of_subset`).
  - Finite-$N$ strict positivity of subsystem entropy (`remSubsystemEntropyBits_pos`) and conditional entropy (`remCondEntropyBits_pos`), proving a strict recovery gap `remMutualInfoBits_lt_subsystemEntropyBits` at every finite $N$ and finite $\beta \in \mathbb{R}$.

- `Papers/arxiv_2309_14047/ThermodynamicLimit.lean` — Thermodynamic-limit free energy (Eq. 2), full-system entropy (Eq. 3), conditional REM rescaling (Eqs. 4–5), and extensive subsystem marginal entropy (Eq. 6, Footnote 2):
  - Limiting free-energy density `remFreeEnergyDensity` and convergence of $\mathbb{E}[\ln Z(\beta)] / (N \ln 2)$ for i.i.d. Gaussian energies $E_\sigma \sim \mathcal{N}(0, N J^2 / 2)$ (`tendsto_remExpectedLogPartition_div`).
  - Thermodynamic-limit bit-entropy density `remEntropyDensity` and total entropy `remThermoEntropy`, continuity and vanishing at $t = 1$ (`remEntropyDensity_one`, `continuousAt_remEntropyDensity_one`), strict monotonicity in the paramagnetic phase (`strictMonoOn_remEntropyDensity`), high-temperature convergence to $1$ bit per spin (`tendsto_remEntropyDensity_atTop`), and Legendre derivative identity (`remEntropyDensity_eq_sub_deriv`).
  - Conditional REM spin count `condSystemSize` ($\tilde{N} = N - M$), coupling `condCoupling` ($\tilde{J} = J / \sqrt{1 - m}$), critical inverse temperature `condCriticalInvTemp` ($\tilde{\beta}_c = \sqrt{1 - m}\,\beta_c$), variance invariance `condSystemSize_mul_condCoupling_sq`, conditional bit-entropy `remThermoCondEntropy`, and rescaling equivalence `remThermoCondEntropy_eq_rescaled`.
  - Marginal bit-entropy `remThermoMarginalEntropy` and its chain-rule and minimum formulas (`remThermoMarginalEntropy_eq_sub_cond`, `remThermoMarginalEntropy_eq_min`) across the frozen (`remThermoMarginalEntropy_of_lt_one`), maximal-correlation (`remThermoMarginalEntropy_eq_full`), and capacity-plateau (`remThermoMarginalEntropy_eq_capacity`) regimes.

- `Papers/arxiv_2309_14047/SynergyPhaseDiagram.lean` — Thermodynamic-limit mutual information (Eqs. 7–8), equal-halves specialization (Footnote 3), and five-region ternary composition phase diagram (Figure 2):
  - Conditional entropy `remThermoSubCondEntropy` and mutual information `remThermoMutualInfo`, chain and inclusion-exclusion identities (`remThermoMutualInfo_eq_sub_cond`, `remThermoMutualInfo_eq_add_sub`), capacity bound `remThermoMutualInfo_le_min`, and visible-fraction monotonicity `remThermoMutualInfo_mono_right`.
  - Equal-halves specialization `remThermoMutualInfo_half_half` ($m = v = 1/2$, $h = 0$), complete encoding for $1 \le t \le 1/\sqrt{1 - v}$ (`remThermoMutualInfo_eq_marginal_of_le_threshold`), capacity plateau (`remThermoMutualInfo_eq_capacity_plateau`), and high-temperature vanishing for $t \ge 1/\sqrt{h}$ (`remThermoMutualInfo_eq_zero_of_ge_inv_sqrt_hidden`).
  - Five-region ternary phase partition `TernaryRegion` (`A`–`E`) and `inTernaryRegion`, exhaustiveness and uniqueness (`exists_inTernaryRegion`, `inTernaryRegion_unique`), exact mutual-information formulas in each region (`remThermoMutualInfo_regionA` through `remThermoMutualInfo_regionE`), disappearance of Region E for $t \ge \sqrt{2}$ (`not_inTernaryRegion_E_of_sqrt_two_le`, `exists_inTernaryRegion_E_of_lt_sqrt_two`), and full secret capacity and decoding characterizations in Regions A, B, and C (`remThermoMarginalEntropy_eq_capacity_of_regionABC`, `remThermoSubCondEntropy_regionA`, `remThermoSubCondEntropy_regionB`, `remThermoSubCondEntropy_regionC`).

- `Papers/arxiv_2309_14047/ThresholdSecretSharing.lean` — Thermodynamic $(k, n)$ threshold secret-sharing schemes, temperature window $[t^-(m), t^+(m)]$, physical-limit entropy saturation, and optimal encoding point $(m^*, t^*)$ (Eqs. 9–13, Figure 3):
  - Share visible and hidden fractions `shareVisibleFraction` and `shareHiddenFraction`, mutual information `remShareMutualInfo` between the secret and $r$ shares, share-count monotonicity `remShareMutualInfo_mono`, and sufficiency of $r = k - 1$ for secrecy (`remShareMutualInfo_eq_zero_of_le`) and $r = k$ for correctness (`remShareMutualInfo_eq_marginal_of_ge`).
  - Secrecy and correctness predicates `SatisfiesThermoSecrecy`, `SatisfiesThermoCorrectness`, and `IsSecureThermoThresholdScheme`, lower and upper reduced-temperature bounds `thresholdTempLower` and `thresholdTempUpper`, and exact temperature-window equivalence `isSecureThermoThresholdScheme_iff`.
  - Maximum secret-fraction criterion `thresholdTempLower_le_thresholdTempUpper_iff` ($m \le 1/(n+1)$), nondegenerate window existence (`exists_secure_temp_of_lt_inv_succ`), impossibility above $1/(n+1)$ (`not_isSecureThermoThresholdScheme_of_gt_inv_succ`), physical-limit entropy saturation (`remThermoMarginalEntropy_eq_secret_capacity_of_secure`, `remThermoMarginalEntropy_eq_share_capacity_of_secure`), and share-vs-secret entropy comparison (`secret_entropy_le_share_entropy_of_secure`, `secret_entropy_eq_share_entropy_iff_of_secure`).
  - Unique optimal point `optimalSecretFraction` ($m^* = 1/(n+1)$) and `optimalReducedTemp` ($t^* = 1/\sqrt{1 - k/(n+1)}$), optimality and uniqueness theorems (`isSecureThermoThresholdScheme_optimal`, `optimal_entropies_eq_physical_limit`, `optimal_point_unique`), and Pareto-frontier collapse `pareto_frontier_collapse`.

- `Papers/arxiv_2309_14047.lean` — Umbrella module re-exporting all submodules.
