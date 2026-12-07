# Continued Fractions for Permutations and D-Permutations with Weight `-1` per Cycle (`arXiv:2306.11500`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bishal Deb and Alan D. Sokal, *A Remark on Continued Fractions for
Permutations and D-Permutations with a Weight $-1$ per Cycle* (`arXiv:2306.11500`, source TeX
`lambda=-1.tex`), carried out inside
`namespace Papers.arxiv_2306_11500`.

## Source & Attribution

- **Title**: *A Remark on Continued Fractions for Permutations and D-Permutations with a Weight -1 per Cycle*
- **Author(s)**: Bishal Deb, Alan D. Sokal
- **Copyright**: Copyright © 2024 Bishal Deb, Alan D. Sokal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.11500 (`arXiv:2306.11500v2`); DOI: https://doi.org/10.37236/12149; The Electronic Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, propositions, and corollaries in
`lambda=-1.tex` (Sections 1–5: 2 lemmas, 9 propositions, and 1
corollary, plus the Figure 1 permutation witness) are formalized faithfully under standard Lean
axioms with no extra axioms, no conditional conjectures, and no `sorry`s. Both the Sokal–Zeng
first master J-fraction at `λ = 1` (Theorem 2.9 of Sokal–Zeng 2022) and the Deb–Sokal first master
T-fraction for D-permutations at `λ = 1` (Theorem 3.11 of Deb–Sokal 2022), as well as Lemma 4.2 of
Deb–Sokal for cycle-alternating permutations, are proved directly in Lean from first principles
using the exact prefix-automaton Motzkin-history bijection and T-fraction even contraction.

## Module Overview & Source Correspondence

| Module | Source Section / Labels | Main Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2306_11500/Defs.lean) | Sec 2, Sec 4.4, Sec 5 | `ereccvalCount`, `eareccpeakCount`, `ucrosscvalCount`, `pqInt`, `IsCycleAlt`, `cycleAltFinset`, parity counts, `IsDPerm`, `dpermFinset` |
| [`CycleParity.lean`](Papers/arxiv_2306_11500/CycleParity.lean) | Sec 1 & 3 | `add_totalCycleCount_modEq_inversionCount`, `totalCycleCount_modEq_peak`, `totalCycleCount_modEq_valley`, `neg_one_pow_totalCycleCount_split`, `fig1Perm`, `fig1Perm_cycle_stats` |
| [`MotzkinHistory.lean`](Papers/arxiv_2306_11500/MotzkinHistory.lean) | Sec 4.1, 4.4, 5.1 (cut heights & histories) | `MotzkinStepLabel`, `MotzkinHistoryPath`, `permHeight`, `historyOfPerm`, `weight_historyOfPerm`, `upperCrossingsAt_add_upperNestingsAt_of_cval`, `lowerCrossingsAt_add_lowerNestingsAt_of_cpeak`, `pseudoNestingsAt_eq_permHeight` |
| [`PermPrefixAutomaton.lean`](Papers/arxiv_2306_11500/PermPrefixAutomaton.lean) | D-perm weights & prefix-automaton inverse | `dpermWeight_historyOfPerm`, `isDPerm_historyOfPerm_iff`, `PermPrefixState`, `stepPermState`, `runHistory`, `permOfHistory` |
| [`MotzkinHistoryBijection.lean`](Papers/arxiv_2306_11500/MotzkinHistoryBijection.lean) | Exact bijection | `permOfHistory_historyOfPerm`, `historyOfPerm_permOfHistory`, `permEquivMotzkinHistory`, `dpermEquivMotzkinHistory`, `weight_permOfHistory`, `dpermWeight_permOfHistory` |
| [`MasterContinuedFractions.lean`](Papers/arxiv_2306_11500/MasterContinuedFractions.lean) | Sec 4.1, Sec 5.1 | `permMasterPoly`, `dpermMasterPoly`, `permMasterJFraction_one`, `dpermMasterTAlpha`, `dpermMasterTFraction_one` |
| [`Permutations.lean`](Papers/arxiv_2306_11500/Permutations.lean) | Sec 4.1–4.4 | `permMasterJFraction_neg_one`, `permPQPoly`, `permPQJFraction_neg_one`, `permSimplePoly`, `permSimpleJFraction_neg_one`, `cycleAltMasterPoly`, `cycleAltMasterSFraction_neg_one`, `permHeight_modEq_of_isCycleAlt`, `cycleAlt_cross_add_nest_modEq`, `cycleAltPQPoly`, `cycleAltPQSFraction_neg_one`, `cycleAltSimplePoly`, `cycleAltSimpleSFraction_neg_one`, `cycleAltSimpleSFraction_nonvacuity_witness` |
| [`DPermutations.lean`](Papers/arxiv_2306_11500/DPermutations.lean) | Sec 5.1–5.3 | `dpermMasterTFraction_neg_one`, `dpermPQPoly`, `dpermPQTFraction_neg_one`, `dpermSimplePoly`, `dpermSimpleTFraction_neg_one`, `dpermRecPoly`, `dpermRecJFraction_neg_one`, `dpermRecPoly_one`, `dpermRecJFraction_nonvacuity_witness` |
