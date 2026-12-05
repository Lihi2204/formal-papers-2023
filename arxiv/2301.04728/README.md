# Patch Locale of a Spectral Locale in Univalent Type Theory (`arXiv:2301.04728v1`)

## Source & Attribution

- **Title**: *Patch Locale of a Spectral Locale in Univalent Type Theory*
- **Author(s)**: Ayberk Tosun, Martín Hötzel Escardó
- **Copyright**: Copyright © 2023 Ayberk Tosun, Martín Hötzel Escardó (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.04728 (`arXiv:2301.04728v1`); DOI: https://doi.org/10.46298/entics.10808; Electronic Notes in Theoretical Informatics and Computer Science, Volume 1 - Proceedings of MFPS XXXVIII (February 22, 2023) entics:10808
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, corollaries, and theorems in Sections 2–7 of `arXiv:2301.04728v1`, proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live in `namespace Papers.arxiv_2301_04728` and are stated on canonical `Order.Frame`, `FrameHom`, `Locale`, `Nucleus`, `ScottContinuous`, `IsCompactElement`, `IsCompactlyGenerated`, `Order.WayBelow`, `Order.RatherBelow`, `Order.IsRegularFrame`, `Order.IsCoherentFrame`, `Order.CompactElements`, `FrameHom.rightAdjoint`, and `CategoryTheory.Coreflective` carriers.

## Section-to-Module Map

| Paper section | Lean module | Main results |
|:--- |:--- |:--- |
| Sections 2–3 (`sec:foundations`, `sec:spec-and-stone`) | `Papers/arxiv_2301_04728/BasesAndSpectral.lean` | `SmallFamily`, `IsSmallDirected`, `Prenucleus`, `IsBasis`, `HasSmallBasis`, `SmallWayBelow`, `subsingleton_smallWayBelow`, `smallWayBelow_iff_wayBelow`, `IsCompactFrame`, `IsSpectralFrame`, `IsSpectralHom`, `exists_eq_of_isCompactElement`, `IsClopen`, `ratherBelow_of_ratherBelow_of_le`, `ratherBelow_of_le_of_ratherBelow`, `IsZeroDimensionalFrame`, `HasSmallRegularBasis`, `IsZeroDimensionalFrame.hasSmallRegularBasis`, `wayBelow_implies_ratherBelow`, `smallWayBelow_implies_ratherBelow`, `ratherBelow_implies_wayBelow`, `ratherBelow_implies_smallWayBelow`, `IsStoneFrame`, `isCompactElement_iff_isClopen_of_isStoneFrame`, `IsStoneFrame.isSpectralFrame` |
| Section 4 (`sec:aft`) | `Papers/arxiv_2301_04728/AdjointFunctor.lean` | `IsSmallJoinPreserving`, `IsSmallScottContinuous`, `isSmallScottContinuous_iff_scottContinuous`, `basisRightAdjoint`, `adjointFunctorTheorem`, `basisRightAdjoint_eq_frameHom_rightAdjoint`, `basisHimp`, `basisHimp_eq_himp`, `IsPerfectHom`, `IsPerfectHom.map_wayBelow`, `IsPerfectHom.isSpectralHom`, `isPerfectHom_iff_isSpectralHom` |
| Sections 5–6 (`sec:meet-semilattice`, `sec:joins`) | `Papers/arxiv_2301_04728/PatchFrame.lean` | `nuclei_meet_semilattice_pointwise`, `PatchFrame`, `scottContinuous_top_nucleus`, `scottContinuous_inf_nucleus`, `iterComp`, `iterComp_append`, `iterComp_le_of_forall_le`, `scottContinuous_iterComp`, `isSmallDirected_iterComp`, `iterComp_inf_le_left`, `iterComp_inf_le_right`, `iterComp_inf_eq`, `iSupPatch`, `inf_iSupPatch`, `PatchFrame.instFrame`, `PatchFrame.toNucleusHom`, `BasicNucleiLe`, `basicNucleiLe_iff_le` |
| Section 7, opening & Subsection 7.1 (`sec:coreflection`) | `Papers/arxiv_2301_04728/PatchStone.lean` | `scottContinuous_of_compact_factor`, `closedPatch`, `closedPatchHom`, `openPatch`, `closedPatchHom_rightAdjoint_apply`, `iSup_apply_of_isSmallDirected`, `isPerfectHom_closedPatchHom`, `isCompl_closedPatch_openPatch`, `eq_iSup_closedPatch_inf_openPatch`, `iSup_closedPatch_inf_openPatch_eq`, `patchBasis`, `isZeroDimensionalFrame_patchFrame`, `isStoneFrame_patchFrame` |
| Subsection 7.2 (`subsec:universal`, `lem:extension`) | `Papers/arxiv_2301_04728/Extension.lean` | `ClopenSubalgebra`, `exists_compact_le_sup`, `extensionFrameHom`, `existsUnique_frameHom_extension`, `existsUnique_frameHom_extension_of_isSpectralFrame`, `dnfEval`, `listInf`, `cnfClauses`, `cnfEval`, `dnfEval_eq_cnfEval`, `dnfEval_mono_of_orderReflecting` |
| Subsection 7.2 & Main Theorem (`subsec:universal`, `thm:main`) | `Papers/arxiv_2301_04728/Coreflection.lean` | `compactClosedHom`, `compactSpectralClopenHom`, `patchClopenExtensionHom`, `patchLift`, `existsUnique_patchLift`, `SpecLoc`, `StoneLoc`, `stoneToSpec`, `patchFunctor`, `stoneToSpecAdjPatch`, `instCoreflectiveStoneToSpec`, and non-vacuity witnesses on `Fin 3` and `Bool` |
| Umbrella export | `Papers/arxiv_2301_04728.lean` | Re-exports all six modules above |
