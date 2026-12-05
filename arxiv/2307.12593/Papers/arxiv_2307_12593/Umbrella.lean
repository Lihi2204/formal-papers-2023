module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, Miha Moškon, Miha Mraz,
   "In search of maximum non-overlapping codes", arXiv:2307.12593 (v1),
   https://arxiv.org/abs/2307.12593, DOI: https://doi.org/10.1007/s10623-023-01344-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12593.Defs
public import Papers.arxiv_2307_12593.Constructions
public import Papers.arxiv_2307_12593.MotzkinWords
public import Papers.arxiv_2307_12593.BarcucciConstruction
public import Papers.arxiv_2307_12593.FimmelStructure
public import Papers.arxiv_2307_12593.Characterization
public import Papers.arxiv_2307_12593.Maximality
public import Papers.arxiv_2307_12593.MaximalityEvenLayer
public import Papers.arxiv_2307_12593.MaximalityEven
public import Papers.arxiv_2307_12593.MaximalityTheorem
public import Papers.arxiv_2307_12593.PartitionUniqueness
public import Papers.arxiv_2307_12593.Optimization
public import Papers.arxiv_2307_12593.UpperHalfReduction
public import Papers.arxiv_2307_12593.FourLetterMaximal
public import Papers.arxiv_2307_12593.BlackburnOptimal
public import Papers.arxiv_2307_12593.FourLetterSize
public import Papers.arxiv_2307_12593.ConjectureReduction

/-!
# In Search of Maximum Non-Overlapping Codes (`arXiv:2307.12593v1`)

Root export module for the Lean 4 formalization of Lidija Stanovnik, Miha Moškon, and Miha Mraz,
*"In search of maximum non-overlapping codes"*, `arXiv:2307.12593v1` (published in *Designs, Codes
and Cryptography*, DOI `10.1007/s10623-023-01344-z`).

All paper declarations live inside `namespace Papers.arxiv_2307_12593` on canonical
`PaperLib.Combinatorics.Words.NonOverlappingCode` carriers and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). See `Papers/arxiv_2307_12593/README.md` for
a full section-to-module index and formalization notes.
-/

public section

namespace Papers.arxiv_2307_12593

end Papers.arxiv_2307_12593
