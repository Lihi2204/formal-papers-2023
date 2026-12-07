module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Polujan, Enes Pasalic, Sadmir
   Kudin, Fengrong Zhang, "Bent functions satisfying the dual bent condition and permutations
   with the $(\mathcal{A}_m)$ property", arXiv:2310.10162, https://arxiv.org/abs/2310.10162.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10162.PartialSpreadBase

/-!
# Partial-Spread Kernel Check Chunk 3 (`uw ∈ {12, 13, 14, 15}`)
-/

public section

namespace Papers.arxiv_2310_10162

theorem chunk3_ok :
    checkUwAll 12 = true ∧ checkUwAll 13 = true ∧
    checkUwAll 14 = true ∧ checkUwAll 15 = true := by decide +kernel

end Papers.arxiv_2310_10162
