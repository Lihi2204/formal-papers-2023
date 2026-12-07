# Formalization of *Proximal algorithm and calibrated cycles* (`arXiv:2312.11304v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Proximal algorithm and calibrated cycles*
- **Author(s)**: Ryohei Chihara
- **Copyright**: Copyright © 2023 Ryohei Chihara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.11304 (`arXiv:2312.11304v1`, `arXiv:2312.11304v1`); arXiv math.DG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, lemmas, propositions, theorems, and
remarks from Sections 2–4 of `main.tex` (`arXiv:2312.11304v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms
or external megatheorems. All paper declarations reside in `namespace Papers.arxiv_2312_11304`
and are built on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

Formalization notes:
* **Sequence indexing**: The paper writes `1`-indexed sequences `{z_k}_{k ≥ 1}` and
  `{ω_k}_{k ≥ 1}`; in Lean, `VariationalAnalysis.IsProximalStepSeq` uses `0`-indexed `ℕ → H`
  with `seq 0` as the initial iterate.
* **Kähler remark (Remark 4.3)**: The Kähler form `ω` itself has the complementary degree
  `m - 2 = 2` precisely on compact Kähler `4`-manifolds (`ℂ`-dimension `2`), where `⋆ω = ω`
  holds pointwise and yields `IsL2CalibratedCycle` directly (instantiated unconditionally on `ℂP²`).
  Any closed pointwise-calibrated smooth `l`-form (such as a leafwise/transverse form of a
  calibrated foliation) similarly defines an `L²` calibrated cycle via
  `isL2CalibratedCycle_toH_of_closed_of_calibrated`.

## Module Map

* [`Papers.arxiv_2312_11304.ExteriorMass`](Papers/arxiv_2312_11304/ExteriorMass.lean) (§2.1): Decomposable $k$-vectors,
  convex hull of the oriented Grassmannian `G(k, n)` as the unit mass ball, optimal decomposable
  decompositions (Lemma 2.1), dual comass attainment, norm inequalities `‖v‖* ≤ |v| ≤ ‖v‖` with
  simplicity TFAE (Proposition 2.2), and 4D decomposable / non-decomposable sharpness witnesses.
* [`Papers.arxiv_2312_11304.Defs`](Papers/arxiv_2312_11304/Defs.lean) (§§2.2–2.3): Currents
  `CurrentSpace I M k = WeakDual ℝ (ContinuousForm I M k)`, weak-* dense Hilbert embedding
  `currentOfHodgeL2 : H ↪ B`, cycles (`IsCycle`), `L²` cycles (`IsL2Cycle`), smooth cycle
  equivalence `∂T_ω = 0 ↔ dω = 0`, compact convex cones (`IsCompactConvexCone`), cone structures
  (`ConeStructure`), and smooth calibrations (`Calibration`).
* [`Papers.arxiv_2312_11304.PositiveCurrents`](Papers/arxiv_2312_11304/PositiveCurrents.lean) (§2.3): Pointed cones
  `positiveHodgeL2Cone` and `positiveCurrents`, existence of global continuous transversal forms
  via partition of unity, and weak-* closedness and compact convex cone structure of positive
  currents (Proposition 2.6).
* [`Papers.arxiv_2312_11304.CalibratedCurrents`](Papers/arxiv_2312_11304/CalibratedCurrents.lean) (§2.3): Fiberwise
  calibration cone structure `calibrationConeStructure`, `calibratedHodgeL2Cone`, `calibratedCurrents`,
  compatibility equivalence `T_w ∈ C_φ ↔ w ∈ calibratedHodgeL2Cone`, norm bound
  `‖toStrongDual T‖ ≤ T(φ)`, weak-* compactness of calibrated currents with `φ` as transversal
  form (Proposition 2.8), calibrated cycles (`IsCalibratedCycle`), and `L²` calibrated cycles
  (`IsL2CalibratedCycle`).
* [`Papers.arxiv_2312_11304.TotalVariationDenoising`](Papers/arxiv_2312_11304/TotalVariationDenoising.lean) (§3):
  Hilbert-space proximal algorithm convergence (`proximal_algorithm_weak_convergence`), total
  variation energy `totalVariationEnergy`, convexity, weak/strong lower semicontinuity, and
  non-constancy (Proposition 3.2), `L²` Hodge orthogonal decomposition (Theorem 3.3), zero-energy
  kernel characterization `E(w) = 0 ↔ w ∈ B^p_{L²} ⊕ ℋ^p` (Proposition 3.4), translation
  invariance (Proposition 3.5), inner-product conservation (Proposition 3.6), weak convergence to
  the orthogonal projection (Theorem 3.7), and non-constancy witness on `S²`.
* [`Papers.arxiv_2312_11304.CalibratedCycles`](Papers/arxiv_2312_11304/CalibratedCycles.lean) (§4): Constrained feasible
  cone `l2CalibratedCone`, cycle-energy and minimizer characterizations, Bochner inner-product
  identity `inner_eq_integral_hodgeL2SectionRep`, inner-product monotonicity (Proposition 4.1),
  weak convergence to a non-zero `L²` calibrated cycle (Theorem 4.2), zero-limit convergence when
  no non-zero `L²` calibrated cycles exist, and weak-* subsequence compactness on the unit-pairing
  slice `unitSliceL2CalibratedCone` (Remark 4.3).
* [`Papers.arxiv_2312_11304.KahlerCalibratedCycles`](Papers/arxiv_2312_11304/KahlerCalibratedCycles.lean) (§4, Remark 4.3):
  Kähler calibrations `kahlerCalibration`, closed pointwise-calibrated `l`-form criterion, compact
  Kähler `4`-manifold proximal convergence, and unconditional `ℂP²` Fubini–Study instantiation.
* [`Papers.arxiv_2312_11304.SphereCalibratedWitness`](Papers/arxiv_2312_11304/SphereCalibratedWitness.lean) (§4, Remark 4.3):
  Unconditional exact-calibration zero-limit proximal convergence witness on `S²`.
* [`Papers.arxiv_2312_11304`](Papers/arxiv_2312_11304/): Root export module.
* [Formalization Notes](#formalization-notes): Source discrepancy log (`None.`).

## Formalization Notes

All compiled definitions, intermediate lemmas, propositions, and theorems in Ryohei Chihara,
*Proximal algorithm and calibrated cycles* (`arXiv:2312.11304v1`,
`main.tex`) are mathematically sound under the paper's standing
assumptions on compact boundaryless Hausdorff oriented smooth Riemannian manifolds and are
formalized without mathematical errata under standard Lean axioms.
