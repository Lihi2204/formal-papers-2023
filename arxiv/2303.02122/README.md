# On the Property (C) of Corson and Other Sequential Properties of Banach Spaces

Lean 4 formalization of `arXiv:2303.02122v1` by Gonzalo Martínez-Cervantes and Alejandro Poveda.

## Formalization Notes

**Paper**: Gonzalo Martínez-Cervantes, Alejandro Poveda, *"On the property (C) of Corson and other
sequential properties of Banach spaces"*, `arXiv:2303.02122v1` (*Journal of Mathematical Analysis
and Applications* 527 (2023), 127441).

- **Theorem 9 (`balogh_exists_increasingOmegaOneSeq`)**: stated for a noncompact countably compact
  regular Hausdorff (`[RegularSpace T] [T2Space T]`) topological space `T` carrying a free closed
  filter, matching the upstream `PaperLib` soundness strengthening of
  `TopologicalSpace.balogh_exists_increasingOmegaOneSeq_of_pfa` (backed by
  `PaperLib.Topology.Cardinal.dow_balogh_exists_proper_twoStep_continuousInj_omegaOne_escaping`)
  from `[T1Space T]` to `[RegularSpace T] [T2Space T]`. Because every subspace of the compact
  Hausdorff weak-star dual unit ball `(B_{X*}, w*)` is automatically regular Hausdorff, Lemma 6
  (`hasCountablyTightDualBall_of_hasCorsonProperty_of_pfa`), Theorem 1
  (`tfae_propertyEPrime_sequential_corson_countablyTight_of_pfa`), and all Banach-space results
  in the paper hold with no additional hypotheses.

## Source & Attribution

- **Title**: *On the property (C) of Corson and other sequential properties of Banach spaces*
- **Author(s)**: Gonzalo Martínez-Cervantes, Alejandro Poveda
- **Copyright**: Copyright © 2023 Gonzalo Martínez-Cervantes, Alejandro Poveda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.02122 (`arXiv:2303.02122v1`); DOI: https://doi.org/10.1016/j.jmaa.2023.127441; *Journal of Mathematical Analysis and Applications* 527 (2023), 127441
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All paper-specific declarations live inside `namespace Papers.arxiv_2303_02122` across the four
modules under `Papers/arxiv_2303_02122/`.

- **Unconditional results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - **Section 1 (`Papers/arxiv_2303_02122/Defs.lean`, backed by `PaperLib/Analysis/NormedSpace/CorsonProperty.lean` and `PaperLib/Topology/Cardinal/ClosedFilter.lean`)**:
    Corson's property `(C)` (`NormedSpace.HasCorsonProperty`), R. Pol's dual-ball characterization
    (`NormedSpace.hasCorsonProperty_iff_dualClosedBall_countable_closure` and
    `hasCorsonProperty_iff_dualUnitBall_countable_closure`), weak-star angelic, sequential,
    sequentially compact, countably tight, and convex block compact dual unit balls, Plichko–Yost
    property `ℰ` (`HasPropertyE`), Martínez-Cervantes property `ℰ'` (`HasPropertyEPrime`), convex
    block subsequences (`IsConvexBlockSubsequence`), every unconditional implication in the
    compact-space and Banach-space diagrams, weak-Lindelöf sufficiency for property `(C)`, and
    infinite-dimensional positive/negative witnesses on `ℓ²(ℕ)` and `ℓ^∞(ℝ)`.
  - **Section 2 (`Papers/arxiv_2303_02122/PropertyEPrime.lean` and `Papers/arxiv_2303_02122/ConvexBlockCompact.lean`)**:
    Lemma 2 (`hasCorsonProperty_of_hasPropertyEPrime`), Lemma 4
    (`weakStarClosure_eq_normClosure_of_seqClosure_eq`), Lemma 5
    (`metrizableSpace_of_isSeparable_isClosed_dualUnitBall`), and Theorem 3
    (`hasWeakStarConvexBlockCompactDualBall_of_hasPropertyEPrime`) proving that every real
    normed/Banach space with property `ℰ'` has a weak-star convex block compact dual unit ball.
- **Conditional results under the Proper Forcing Axiom (`Papers/arxiv_2303_02122/CorsonTightness.lean`)**:
  - **Section 3 & Theorem 1**: Theorem 9 (`balogh_exists_increasingOmegaOneSeq`), Lemma 6
    (`hasCountablyTightDualBall_of_hasCorsonProperty_of_pfa`), Theorem 1
    (`tfae_propertyEPrime_sequential_corson_countablyTight_of_pfa` and its pairwise `iff`
    corollaries), and Arhangel'skii's weak-Lindelöf consequence
    (`hasCountablyTightDualBall_of_lindelofSpace_weakSpace_of_pfa`) take the Proper Forcing Axiom
    as an explicit hypothesis binder `(hpfa : Forcing.ProperForcingAxiom.{u})`.
- **Open questions (Section 4)**: Section 4 of `arXiv:2303.02122v1` poses open consistency and
  implication questions (`Questions 10 and 11`) without proved theorems; under
  `Forcing.ProperForcingAxiom`, parts (1) and (2) of Question 11 are answered affirmatively by
  `hasPropertyEPrime_iff_hasWeakStarSequentialDualBall_of_pfa` and
  `hasCountablyTightDualBall_of_hasCorsonProperty_of_pfa`.

## Axioms

- **Unconditional modules (`Defs.lean`, `PropertyEPrime.lean`, `ConvexBlockCompact.lean`)**:
  rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Conditional PFA module (`CorsonTightness.lean`)**: in addition to standard Lean axioms, the
  conditional results under `(hpfa : Forcing.ProperForcingAxiom.{u})` invoke one upstream
  `PaperLib` `megatheorem` declared in `PaperLib/Topology/Cardinal/ForcedGroundTopology.lean`:
  - `PaperLib.Topology.Cardinal.dow_balogh_exists_proper_twoStep_continuousInj_omegaOne_escaping`
    (A. Dow, 1988, Proposition 5.8; Z. Balogh, 1989, Theorem 1.1 and Section 2), which backs both
    published external `@[megatheorem_corollary]` theorems cited without proof by the source paper
    in `PaperLib/Topology/Cardinal/BaloghMooreMrowka.lean`:
    - `TopologicalSpace.balogh_exists_increasingOmegaOneSeq_of_pfa` (Balogh 1988/1989, Theorem 1.1),
      and
    - `TopologicalSpace.balogh_sequentialSpace_of_isCountablyTight_of_pfa` (Balogh 1988/1989,
      Corollary 2.2, Moore–Mrówka problem under `PFA`, via
      `Forcing.dow_exists_proper_twoStep_groundEmbedding_omegaOne`).

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2303_02122/Defs.lean` | Dual unit ball `dualUnitBall X`, sequential/tightness/convex-block predicates, Pol's theorem restatement, unconditional diagram implications, and `ℓ²(ℕ)` / `ℓ^∞(ℝ)` witnesses |
| `Papers/arxiv_2303_02122/PropertyEPrime.lean` | Section 2 Lemmas 2, 4, and 5 (`ℰ' ⇒ (C)`, weak-star vs. norm closure under `ℰ'`, and weak-star metrizability of norm-separable closed subsets of `B_{X*}`) |
| `Papers/arxiv_2303_02122/ConvexBlockCompact.lean` | Section 2 Theorem 3 (`ℰ'` implies weak-star convex block compact dual ball via diagonalization and disjoint-block perturbation) |
| `Papers/arxiv_2303_02122/CorsonTightness.lean` | Section 3 Theorem 9, Lemma 6 (`(C)` implies weak-star countable tightness of `B_{X*}` under `PFA`), Theorem 1 (`TFAE` equivalence of `ℰ'`, weak-star sequential `B_{X*}`, `(C)`, and weak-star countable tightness under `PFA`), and universe-polymorphic `ℓ²(ULift ℕ)` witness |
