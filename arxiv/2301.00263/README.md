# On Bochner's Almost-periodicity criterion (`arXiv:2301.00263v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Bochner's Almost-periodicity criterion*
- **Author(s)**: Philippe Cieutat
- **Copyright**: Copyright © 2022 Philippe Cieutat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.00263 (`arXiv:2301.00263v1`, submitted 31 Dec 2022); arXiv `math.CA` (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, lemmas, propositions, theorems, corollaries, and remarks in Sections 2–5 of `arXiv:2301.00263v1` (Section 1 is the narrative introduction). Every theorem is proved with zero `sorry`s on canonical `Mathlib` and `PaperLib` carriers.

## Module Structure & Source Correspondence

| Paper Location (`arXiv:2301.00263v1`) | Lean Module (`Papers.arxiv_2301_00263`) | Main Declarations |
|:--- |:--- |:--- |
| Section 2: Classical Bochner, Haraux, and Ruess–Summers criteria (Theorems 2.1–2.4) | [`BochnerCriteria.lean`](Papers/arxiv_2301_00263/BochnerCriteria.lean) | `theorem_2_1`, `theorem_2_2`, `theorem_2_3`, `theorem_2_4` |
| Section 3: Half-line translation compactness criterion (Theorem 3.1, Lemma 3.2) | [`BochnerCriteria.lean`](Papers/arxiv_2301_00263/BochnerCriteria.lean) | `theorem_3_1`, `theorem_3_1_iff_nonneg`, `theorem_3_1_iff_restrictNonneg`, `lemma_3_2_relCompact`, `lemma_3_2_compact` |
| Section 3: Autonomous dynamical systems & equicontinuity (Corollary 3.3, Remark 3.4, Corollary 3.5) | [`DynamicalSystems.lean`](Papers/arxiv_2301_00263/DynamicalSystems.lean) | `IsDynamicalSystem`, `IsPositiveTrajectory`, `IsCompleteTrajectory`, `IsEquicontinuousOn`, `IsBoundedDynamicalSystem`, `corollary_3_3`, `remark_3_4_equicontinuous`, `remark_3_4_bounded_almostPeriodic`, `corollary_3_5` |
| Section 4: Relatively dense subsets (Corollaries 4.1 and 4.3) | [`BochnerCriteria.lean`](Papers/arxiv_2301_00263/BochnerCriteria.lean) | `corollary_4_1`, `corollary_4_3` |
| Section 4: Periodic Dafermos evolution processes (Corollary 4.5, concrete witnesses) | [`EvolutionProcesses.lean`](Papers/arxiv_2301_00263/EvolutionProcesses.lean) | `IsProcess`, `IsProcessPositiveTrajectory`, `IsProcessCompleteTrajectory`, `IsPeriodicProcess`, `IsBoundedProcess`, `corollary_4_5_complete`, `corollary_4_5_positive`, `periodicForcingProcess`, `periodicForcingTrajectory_isAlmostPeriodic`, `periodicForcingPositiveTrajectory_isAsymptoticallyAlmostPeriodic` |
| Section 5: Compactness of half-line translates & eventual periodicity (Corollaries 5.1 and 5.2, Remark 5.3) | [`BochnerCriteria.lean`](Papers/arxiv_2301_00263/BochnerCriteria.lean) | `corollary_5_1`, `IsEventuallyPeriodicOn`, `corollary_5_2`, `remark_5_3_unique_extension`, `remark_5_3_unique_extension_formula`, `remark_5_3_asymptoticallyAlmostPeriodic` |
| Section 5: Periodic trajectories & backward uniqueness (Corollaries 5.4 and 5.7, concrete witnesses) | [`PeriodicTrajectories.lean`](Papers/arxiv_2301_00263/PeriodicTrajectories.lean) | `corollary_5_4_positive`, `corollary_5_4_complete`, `corollary_5_4_exists_periodic`, `HasBackwardUniqueness`, `hasBackwardUniqueness_iff_injective`, `IsExtendableToPeriodicCompleteTrajectory`, `corollary_5_7_positive`, `corollary_5_7_complete`, `circleRotationSemigroup_isDynamicalSystem`, `circleRotationOrbit_isPeriodic`, `circleRotationPositiveOrbit_isExtendable` |
| Section 5: Right-shift semigroup on $L^1(0,1)$ counterexample (Remark 5.6) | [`ShiftCounterexample.lean`](Papers/arxiv_2301_00263/ShiftCounterexample.lean) | `unitIntervalMeasure`, `L1Unit`, `shiftL1Semigroup`, `shiftL1Semigroup_isDynamicalSystem`, `shiftL1Semigroup_positiveTrajectory_properties`, `shiftL1Semigroup_completeTrajectory_eq_zero`, `shiftL1Semigroup_isExtendable_iff_eq_zero`, `remark_5_6_nonextendable_witness` |
