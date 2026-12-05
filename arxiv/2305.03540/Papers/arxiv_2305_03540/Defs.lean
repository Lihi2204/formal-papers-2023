module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Ravindra, Sanghita Ghosh, and
   Abraham V. M., "Odd sun-free Triangulated Graphs are $S$-perfect", arXiv:2305.03540 (v1),
   https://arxiv.org/abs/2305.03540v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Contraction
public import Papers.arxiv_2305_03540.SPerfection
public import Papers.arxiv_2305_03540.StarCovers
public import Papers.arxiv_2305_03540.Suns

/-!
# Foundations for $S$-Perfect Graphs, Stars, Suns, Special Paths, and Super Suns

Aggregates Section 1 foundations and Section 2/3 definitions for Ravindra, Ghosh, and Abraham,
*Odd sun-free Triangulated Graphs are $S$-perfect* (`arXiv:2305.03540v1`), re-exporting
`StarCovers`, `SPerfection`, and `Suns`.

## Main declarations

- **Stars, $\mathbb{S}$-covers, $S$-independence & additivity** (`StarCovers`):
  `IsStarCover`, `starSubgraphCoverNumber`, `IsSIndepSet`, `sIndepNumber`,
  `sIndepNumber_le_dominationNumber`, `sIndepNumber_sum`, `sIndepNumber_sigmaGraph`,
  `starGraphFin_nonmonotone`.
- **$S$-perfection & star-perfection** (`SPerfection`):
  `IsSPerfect`, `IsMinimalSImperfect`, `IsInducedStarCover`, `inducedStarCoverNumber`,
  `IsStarPerfect`, `isStarPerfect_iff_isSPerfect_of_cliqueFree_three`.
- **Suns, extended suns, special paths & super suns** (`Suns`):
  `IsExtendedSun`, `IsSun`, `HasInducedSun`, `HasInducedExtendedSun`, `IsOddSunFree`,
  `IsOddExtendedSunFree`, `sunGraphFin`, `IsSpecialPath`, `IsSuperSun`, `HasInducedSuperSun`,
  `IsOddSuperSunFree`, `superSunGraphFin`.

## Source correspondence

`main.tex` (`arXiv:2305.03540v1`), Section 1 (lines 79–136),
Section 2 (lines 213–215), Section 3 (lines 263–270).

## Formalization Notes

None.
-/

@[expose] public section
