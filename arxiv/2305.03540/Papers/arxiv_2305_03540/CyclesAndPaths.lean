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

public import Papers.arxiv_2305_03540.OddSuns
public import Papers.arxiv_2305_03540.PathsAndCycles
public import Papers.arxiv_2305_03540.SpecialPaths

/-!
# $S$-Perfection and Imperfection of Paths, Cycles, Suns, and Special Paths

Re-exports `PathsAndCycles`, `OddSuns`, and `SpecialPaths` for Section 2 of
G. Ravindra, Sanghita Ghosh, and Abraham V. M.,
*Odd sun-free Triangulated Graphs are $S$-perfect* (`arXiv:2305.03540v1`).

## Main declarations

- **Paths and cycles** (`PathsAndCycles`): `dominationNumber_pathGraph`,
  `sIndepNumber_pathGraph`, `isSPerfect_pathGraph`, `isStarPerfect_pathGraph`,
  `isStarPerfect_sum_pathGraph`, `isStarPerfect_sigmaGraph_pathGraph`,
  `dominationNumber_cycleGraph_three_mul`, `sIndepNumber_cycleGraph_three_mul`,
  `isSPerfect_cycleGraph_three_mul`,
  `isMinimalSImperfect_cycleGraph_three_mul_add_one`,
  `isMinimalSImperfect_cycleGraph_three_mul_add_two`.
- **Odd suns and odd extended suns** (`OddSuns`): `IsSun.sIndepNumber_eq_of_odd`,
  `IsSun.dominationNumber_eq_of_odd`, `IsSun.not_isSPerfect_of_odd`,
  `IsSPerfect.isOddSunFree`, `IsExtendedSun.not_isSPerfect_of_odd`,
  `IsSPerfect.isOddExtendedSunFree`.
- **Special paths** (`SpecialPaths`): `IsSpecialPath.isSPerfect`.

## Source correspondence

`main.tex` (`arXiv:2305.03540v1`), Section 2: `path`
(lines 137–143), `lemma2.2` (lines 145–147), `forbidden` (lines 149–151), `oddsunlemma` and
`oddextendedsun` (lines 202–212), and `specialpath` (lines 216–221).

## Formalization Notes

None.
-/

@[expose] public section
