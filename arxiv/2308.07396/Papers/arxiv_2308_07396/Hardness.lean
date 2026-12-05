module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Brandenberg, Paul Stursberg, "Extremal
   solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
   Trees", arXiv:2308.07396v1, https://arxiv.org/abs/2308.07396v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07396.HardnessDefs
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PairSubsetSum

import Papers.arxiv_2308_07396.HardnessNP
import Papers.arxiv_2308_07396.HardnessRetract
import Papers.arxiv_2308_07396.HardnessGadget
import Papers.arxiv_2308_07396.HardnessGadgetPoly
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

/-!
# NP-Completeness of Recognizing Degenerate Alpha-Tree Networks (`thm:rep_prop_hard`)

Formalizes the main computational complexity theorem (`thm:rep_prop_hard`) from Section 4.2
(`sec:hardness`) of Brandenberg and Stursberg, *Extremal solutions for Network Flow with
Differential Constraints -- A Generalization of Spanning Trees* (`arXiv:2308.07396v1`), under
standard Lean axioms, assembling:

- Unconditional $\mathrm{NP}$-membership `degenerateAlphaTreeLanguage_inNP` from `HardnessNP`.
- The repaired polynomial-time Subset Sum reduction (`subsetSumToRatNetwork_mem_iff`,
  `computableInPolyTime_subsetSumToRatNetwork`) from `HardnessGadget` and `HardnessGadgetPoly`.
- Cross-encoding $\mathrm{NP}$-hardness transfer via the polynomial-time retract
  `(embedRatToSubsetSum, retractSubsetSumToRat)` from `HardnessRetract`.

## Main declarations

- `Papers.arxiv_2308_07396.posSubsetSum_reducible_degenerateAlphaTree`: polynomial-time
  many-one reduction from `posSubsetSumPairLanguage` to `degenerateAlphaTreeLanguage`.
- `Papers.arxiv_2308_07396.degenerateAlphaTreeLanguage_isNPHard`: unconditional
  $\mathrm{NP}$-hardness of `degenerateAlphaTreeLanguage` under `encodeRatNetworkInput`.
- `Papers.arxiv_2308_07396.degenerateAlphaTreeLanguage_isNPComplete`: unconditional
  $\mathrm{NP}$-completeness (`thm:rep_prop_hard`) under standard Lean axioms.
- `Papers.arxiv_2308_07396.inP_degenerateAlphaTreeLanguage_iff_eq`: Cook--Karp collapse
  criterion (`InP ↔ P = NP` on `RatNetworkInput`).
- `Papers.arxiv_2308_07396.exists_mem_and_not_mem_degenerateAlphaTreeLanguage`: joint
  non-vacuity witness showing `degenerateAlphaTreeLanguage` is nontrivial.

## Source correspondence

Section 4.2 (`sec:hardness`, `thm:rep_prop_hard`) of
`Paper-Flows.tex`.

## Formalization notes

Uses the repaired lower-bound reduction `subsetSumToRatNetwork` from `HardnessGadgetDefs` /
`HardnessGadget` instead of the literal `Paper-Flows.tex:1439` upper-bound `1` gadget; see
`Papers.arxiv_2308_07396.literalPaperHardnessNetwork_not_mem_degenerateAlphaTreeLanguage` and
`Papers/arxiv_2308_07396/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2308_07396

open Computability

/-- Polynomial-time many-one reduction from `posSubsetSumPairLanguage` to
`degenerateAlphaTreeLanguage` via `subsetSumToRatNetwork`. -/
theorem posSubsetSum_reducible_degenerateAlphaTree :
    PolyTimeManyOneReducible encodeSubsetSumPair encodeRatNetworkInput
      posSubsetSumPairLanguage degenerateAlphaTreeLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨subsetSumToRatNetwork, computableInPolyTime_subsetSumToRatNetwork,
      fun I ↦ (subsetSumToRatNetwork_mem_iff I).symm⟩

/-- Unconditional $\mathrm{NP}$-hardness of `degenerateAlphaTreeLanguage` under
`encodeRatNetworkInput`, transferred from `posSubsetSumPairLanguage_isNPHard` via the
polynomial-time retract `(embedRatToSubsetSum, retractSubsetSumToRat)`. -/
theorem degenerateAlphaTreeLanguage_isNPHard :
    IsNPHard encodeRatNetworkInput degenerateAlphaTreeLanguage :=
  posSubsetSumPairLanguage_isNPHard.of_retract_manyOneReducible
    posSubsetSum_reducible_degenerateAlphaTree
    embedRatToSubsetSum retractSubsetSumToRat
    computableInPolyTime_embedRatToSubsetSum computableInPolyTime_retractSubsetSumToRat
    retractSubsetSumToRat_embed

/-- Main Theorem (`thm:rep_prop_hard`): deciding whether a rational network admits an alpha-tree
and a conforming non-extremal feasible differential flow is $\mathrm{NP}$-complete. -/
theorem degenerateAlphaTreeLanguage_isNPComplete :
    IsNPComplete encodeRatNetworkInput degenerateAlphaTreeLanguage :=
  isNPComplete_iff.mpr ⟨degenerateAlphaTreeLanguage_inNP, degenerateAlphaTreeLanguage_isNPHard⟩

/-- Cook--Karp characterization: `degenerateAlphaTreeLanguage` is decidable in polynomial time if
and only if `InP` and `InNP` coincide on `RatNetworkInput`. -/
theorem inP_degenerateAlphaTreeLanguage_iff_eq :
    InP encodeRatNetworkInput degenerateAlphaTreeLanguage ↔
      {S : Set RatNetworkInput | InP encodeRatNetworkInput S} =
        {S : Set RatNetworkInput | InNP encodeRatNetworkInput S} :=
  degenerateAlphaTreeLanguage_isNPComplete.inP_iff_eq

/-- Nontriviality witness: `degenerateAlphaTreeLanguage` contains both positive and negative
rational network instances. -/
theorem exists_mem_and_not_mem_degenerateAlphaTreeLanguage :
    ∃ G₁ G₂ : RatNetworkInput,
      G₁ ∈ degenerateAlphaTreeLanguage ∧ G₂ ∉ degenerateAlphaTreeLanguage :=
  ⟨subsetSumToRatNetwork yesWitnessSubsetSumPair, subsetSumToRatNetwork noWitnessSubsetSumPair,
    subsetSumToRatNetwork_yesWitness_mem, subsetSumToRatNetwork_noWitness_not_mem⟩

end Papers.arxiv_2308_07396

end
