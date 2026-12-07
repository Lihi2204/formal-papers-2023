# Homotopy Types of Truncated Projective Resolutions (`arxiv-2308.11871`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of:

> W. H. Mannan, *"Homotopy types of truncated projective resolutions"*,
> *Homology, Homotopy and Applications* Vol. 9 (2007), No. 2, pp. 445–449.
> Source staged at `main.tex`.

## Source & Attribution

- **Title**: *Homotopy types of truncated projective resolutions*
- **Author(s)**: Wajid Mannan
- **Copyright**: Copyright © 2023 Wajid Mannan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.11871 (`arXiv:2308.11871v2`); DOI: https://doi.org/10.4310/HHA.2007.v9.n2.a16; Homology, Homotopy and Applications Vol. 9 (2007), No. 2, pp. 445–449.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture (`Papers.arxiv_2308_11871`)

All declarations reside in `namespace Papers.arxiv_2308_11871`, building on canonical carriers from
`Mathlib`, `TauCeti`, and `PaperLib`:

- **Categorical stabilization & disk splitting** (`Stabilization.lean`, `Interpolating.lean`,
  `DiskSplitting.lean`): alternating stabilizing objects `stabilizeAltObj`, split inclusions
  `stabilizeAltIncl`, stabilized differentials `stabilizeAltDiff`, top-stabilized truncated complexes
  `stabilizeTopChain` and `stabilizeTopCochain`, fully stabilized complexes `stabilizedFull`,
  interpolating complexes `intermediateStabilize`, one-step disk-splitting homotopy equivalences
  `intermediateStabilizeSuccIso` / `intermediateStabilizeStepHomotopyEquiv` (via
  `PaperLib.Algebra.BfCanonicalComplexes.{ElementaryDisk,CanonicalDecomposition}`), and the
  augmentation-compatible equivalence `stabilizeTopHomotopyEquivStabilizedFull`.
- **Biproduct exactness & projective comparison** (`BiproductExactness.lean`, `Comparison.lean`):
  preadditive biproduct exactness `shortComplexExact_biprod` (via
  `TauCeti.Algebra.Homology.ShortComplex.Biproduct`), the `2 × 2` comparison matrix
  `mannanMatrixIso`, exactness of stabilized differentials (`exact_stabilizeAltDiff_aug`,
  `exact_stabilizeAltDiff_succ`), inductive projective lifting `stabilizedComparisonXIso` /
  `stabilizedFullIso`, and `stabilizeTopHomotopyEquivOfProjective`.
- **Opposite-category duality** (`Dual.lean`): cochain/chain duality `opChain`,
  `unopHomotopyEquiv`, `stabilizeTopCochainOpChainIso`, and `stabilizeTopHomotopyEquivOfInjective`.
- **Module-category specializations** (`Projective.lean`, `Injective.lean`): faithful theorems over
  an arbitrary unital ring `R` using right `R`-modules (`ModuleCat.{v} Rᵐᵒᵖ`), with no
  commutativity, finite-dimensionality, or smallness assumptions:

| Source (`main.tex`) | Lean declaration (`Papers.arxiv_2308_11871.*`) | Module |
|:--- |:--- |:--- |
| Map-sum convention (`lines 128–130`) | `biprodDesc_biprodIsoProd_symm_apply` | `Projective.lean` |
| Section 1 & 2 differentials / matrices (`lines 104–153`, `278–283`) | `stabilizeTopChain_d_top_biprodIsoProd_apply`, `stabilizeAltDiff_biprodIsoProd_apply`, `mannanMatrixIso_{hom,inv}_biprodIsoProd_apply` | `Projective.lean` |
| Section 2 Lemma (`lines 228–259`) | `mannanComparisonIso`, `mannanComparisonLemma` | `Projective.lean` |
| Section 1 Theorem (`lines 102–126`) | `mannanAlternatingProjective`, `mannanProjectiveHomotopyEquiv`, `mannanProjectiveStabilization`, `mannanOfProjectiveResolution` | `Projective.lean` |
| Section 3 Theorem (`lines 412–418`) | `mannanAlternatingInjective`, `mannanInjectiveHomotopyEquiv`, `mannanInjectiveStabilization`, `mannanInjectiveStabilizationOfLinearEquiv`, `mannanOfInjectiveResolution` | `Injective.lean` |
| Non-commutative `n = 2` & `n = 0` witnesses (`R = ℍ[ℚ]`) | `mannanProjectiveStabilization_witness_{pos,zero}`, `mannanInjectiveStabilization_witness_{pos,zero}` | `Witness.lean` |

## Intended-Domain Non-Vacuity

`Papers/arxiv_2308_11871/Witness.lean` verifies joint consistency of all hypotheses and conclusions
over the non-commutative quaternion division ring `ℍ[ℚ]` (`∃ a b : ℍ[ℚ], a * b ≠ b * a`) for
both `n = 2` (with nonzero differentials in all active degrees and non-isomorphic resolution terms
`ℍ[ℚ] × ℍ[ℚ] ≇ ℍ[ℚ] × (ℍ[ℚ] × ℍ[ℚ])` distinguished by `ℚ`-dimension `8 ≠ 12`) and the boundary
case `n = 0`, for both projective and injective resolutions.
