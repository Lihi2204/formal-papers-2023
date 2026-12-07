# Properties of Equi-Baire 1 and Equi-Lebesgue Families of Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2304.07824v1` (submitted and updated 2023-04-16), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external megatheorems
or unproven conjecture hypotheses.

## Formalization Notes

No statement-level mathematical discrepancies requiring hypothesis repairs were found in
*Properties of equi-Baire 1 and equi-Lebesgue families of functions* (`arXiv:2304.07824v1`,
2023-04-16) by Marek Balcerzak, Ľubica Holá, and Dušan Holý. Every theorem, proposition,
corollary, remark, and example in `main.tex` is formalized at full
or strictly greater generality under standard Lean axioms.

## Source & Attribution

- **Title**: *Properties of equi-Baire 1 and equi-Lebesgue families of functions*
- **Author(s)**: Marek Balcerzak, Ľubica Holá, Dušan Holý
- **Copyright**: Copyright © 2023 Marek Balcerzak, Ľubica Holá, Dušan Holý (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.07824 (`arXiv:2304.07824v1`, 2023-04-16); arXiv math.GN (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, corollaries, remarks, and counterexamples in Sections 1–6
of `main.tex` are formalized inside `namespace Papers.arxiv_2304_07824`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In accordance with the paper's metric-space terminology (`main.tex:88-89`), Baire 1 / Baire class 1
means $F_\sigma$-measurability, represented by `Descriptive.IsBaireOne` from `PaperLib` (whose
equivalence with `IsBaireClassOne` for real-valued maps on pseudometric spaces is reused in
Section 5 via `Descriptive.isBaireOne_iff_isBaireClassOne_real`). Diameter bounds on subsets of
pseudometric spaces are stated via `Metric.ediam s ≤ ENNReal.ofReal ε` (with equivalence to
`Bornology.IsBounded s ∧ Metric.diam s ≤ ε` proved in `ediam_le_ofReal_iff_isBounded_diam_le`) so
unbounded images are genuinely excluded.

## Module Structure

- **`Papers/arxiv_2304_07824/Defs.lean`**: Core predicates (`IsEpsDiscrete`, `HasLebesgueProperty`,
  `HasLTZProperty`, `IsHereditarilyBaire`, `IsEquiBaireOne`, `IsEquiLebesgue`, `IsCliquishAt`,
  `IsCliquish`, `IsQuasiContinuousAt`, `IsQuasiContinuous`, `IsEquiCliquishAt`, `IsEquiCliquish`,
  `equicontinuityPoints`, `equicontinuityOpenSet`, `IsAlmostEquicontinuous`) and `@[simp]`/`_iff`
  characterizations.
- **`Papers/arxiv_2304_07824/BaireCharacterizations.lean`**: Sections 2 and 3 — Lebesgue's
  characterization (`isBaireOne_iff_hasLebesgueProperty`), Fenecios–Cabral's characterization
  (`isBaireOne_iff_hasLTZProperty`) and its one-sided separability sharpenings, separability
  necessity (`separableSpace_iff_forall_isBaireOne_hasLebesgueProperty`,
  `separableSpace_iff_forall_hasLTZProperty_hasLebesgueProperty`), both directions of the
  Karlova–Mykhaylyuk theorem on hereditarily Baire spaces
  (`isBaireOne_iff_hasLTZProperty_of_isHereditarilyBaire`), and comparisons between equi-Baire 1
  and equi-Lebesgue families (`isEquiBaireOne_of_isEquiLebesgue`,
  `isEquiLebesgue_of_isEquiBaireOne_of_separable`,
  `exists_isEquiBaireOne_not_isEquiLebesgue_of_not_separableSpace`).
- **`Papers/arxiv_2304_07824/PointwiseConvergence.lean`**: Section 4 — Kelley's closure theorem
  (`equicontinuousAt_closure_pi`, `continuous_of_tendsto_pi_of_equicontinuous`), closure of
  equi-Lebesgue families under pointwise convergence (`isEquiLebesgue_closure_pi`), Baire 1
  preservation under net limits (`isBaireOne_of_tendsto_pi_of_isEquiLebesgue`,
  `isBaireOne_of_tendsto_pi_of_isEquiBaireOne`), the rational singleton indicator counterexample
  (`ratIndicatorSeq_tendsto_zero_not_isEquiBaireOne`), disjoint indicator families
  (`isEquiLebesgue_indicator_iff`), Helly-type subsequence extraction
  (`exists_subseq_tendsto_pi_isBaireOne_of_isEquiLebesgue`,
  `exists_subseq_tendsto_pi_isBaireOne_of_isEquiBaireOne`), and pointwise convergent sequences of
  continuous functions (`isEquiLebesgue_of_continuous_tendsto_pi`).
- **`Papers/arxiv_2304_07824/UniformConvergence.lean`**: Section 5 — finite $F_\sigma$ and
  open-or-$F_\sigma$-nowhere-dense covers for uniformly convergent Baire 1 sequences
  (`exists_finite_fSigma_cover_of_tendstoUniformly`,
  `exists_finite_open_or_fSigma_nowhereDense_cover_of_tendstoUniformly`), subsequence extraction
  under finite small-oscillation covers (`exists_subseq_tendstoUniformly_of_finite_cover_isCompact`,
  `exists_subseq_tendstoUniformly_of_finite_cover_pointwise_bounded`), the characterization
  answering Question 4.3 of Balcerzak–Karlova–Szuca
  (`exists_subseq_tendstoUniformly_iff_finite_open_or_fSigma_nowhereDense_cover`), and uniform
  convergence on bounded sets (`isEquiLebesgue_and_isEquiBaireOne_of_tendstoUniformlyOn_isBounded`).
- **`Papers/arxiv_2304_07824/CliquishAndEquicontinuity.lean`**: Section 6 (first part) —
  cliquishness of Lebesgue-property and Baire 1 maps (`isCliquish_of_hasLebesgueProperty`,
  `isCliquish_of_isBaireOne_of_separable`), Ewert's characterization
  (`isCliquish_iff_dense_continuousAt`), $G_\delta$ structure and residuality of equicontinuity
  points (`isGδ_equicontinuityPoints`, `dense_isGδ_equicontinuityPoints_of_isAlmostEquicontinuous`,
  `dense_isGδ_mem_residual_equicontinuityPoints_of_isEquiCliquish`,
  `dense_isGδ_equicontinuityPoints_of_isEquiLebesgue`,
  `dense_isGδ_equicontinuityPoints_of_isEquiBaireOne_of_separable`), the topologist's sine curve
  on `[0, 1]` (`sinInvUnit`, `isEquiBaireOne_singleton_sinInvUnit`,
  `not_equicontinuousAt_zero_sinInvUnit`), and Marcus's quasicontinuous function on `[0, 1]`
  with dense $G_\delta$ continuity points that is neither Lebesgue measurable nor Baire 1
  (`exists_isQuasiContinuous_dense_gdelta_not_nullMeasurable_not_isBaireOne`).
- **`Papers/arxiv_2304_07824/ExtensionTheorem.lean`**: Section 6 (conclusion) — simultaneous
  Kuratowski-type extension of equicontinuous families on a nonempty subset `H ⊆ X` of a separable
  pseudometric space `X` into a complete metric space `Y` to equi-Lebesgue and equi-Baire 1
  families on `X` (`exists_extension_isEquiLebesgue_of_equicontinuous`,
  `exists_extension_isEquiBaireOne_of_equicontinuous`; note that the paper's `IsGδ H` and
  `SeparableSpace Y` assumptions are not needed for equicontinuous families and are omitted as a
  strict generalization).
