/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Yulle G. F. Borges,
   Rafael C. S. Schouery, "Fast Neighborhood Search Heuristics for the Colored Bin Packing
   Problem", arXiv:2310.04471 (v2), https://arxiv.org/abs/2310.04471. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04471.InitialHeuristics.BestFit
public import Papers.arxiv_2310_04471.InitialHeuristics.BfdLowerBound
public import Papers.arxiv_2310_04471.InitialHeuristics.GoodOrdering
public import Papers.arxiv_2310_04471.InitialHeuristics.Mbs
public import Papers.arxiv_2310_04471.InitialHeuristics.HardBfd
public import Papers.arxiv_2310_04471.InitialHeuristics.TwoByTwo

/-!
# Initial Construction Heuristics for the Colored Bin Packing Problem

Umbrella module re-exporting Section 5 of da Silva, Borges, and Schouery, *Fast Neighborhood
Search Heuristics for the Colored Bin Packing Problem* (`arXiv:2310.04471v2`):

- `InitialHeuristics.BestFit`: selection helpers, `PackInv`, Best Fit, and BFD (`Section 5.1`).
- `InitialHeuristics.BfdLowerBound`: `bfdBadInstance` (`OPT = 1`, `BFD = n / 2`) (`Section 5.2`).
- `InitialHeuristics.GoodOrdering`: `goodOrdering`, `goodOrderingPacking`, and `GO = 1`
  (`Section 5.2`).
- `InitialHeuristics.Mbs`: `mbsSearch`, `mmbsPrimePacking`, and `mmbsPrimeGoPacking`
  (`Section 5.3`).
- `InitialHeuristics.HardBfd`: `hardBfd_temporaryBin_color`, `hardBfdPacking`, and `O(n^2)` work
  bound (`Section 5.4`, Algorithm 2).
- `InitialHeuristics.TwoByTwo`: `twoByTwoScore`, color-class decomposition
  (`twoByTwo_colorClass_card_eq`, `twoByTwoScore_le_iff_of_colorClass`), `twoByTwoPacking`, and
  `Θ(n^2)` complexity bounds (`Section 5.5`, Algorithm 3).
-/
