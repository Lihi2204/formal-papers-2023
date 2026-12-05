module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Edelman, John Urschel, "Some New
   Results on the Maximum Growth Factor in Gaussian Elimination", arXiv:2303.04892,
   https://arxiv.org/abs/2303.04892, DOI: https://doi.org/10.1137/23m1571903. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04892.LargeCertDataL
public import Papers.arxiv_2303_04892.LargeCertDataU

/-!
# Dimension-110 Complete-Pivoting Suffix Check Part 2 (Rows 45–69)

Kernel-verified suffix inner-product bounds for row chunks `9` through `13`
(rows `45` through `69`) of the `110 × 110` complete-pivoting certificate.
-/

public section

namespace Papers.arxiv_2303_04892

/-- Suffix inner-product bounds hold for rows `45` through `49` (`cp110LChunk9`). -/
theorem cp110_suffix_chunk_9 :
    checkAllSuffix cp110Bounds cp110LChunk9 cp110Ut = true := by
  decide +kernel

/-- Suffix inner-product bounds hold for rows `50` through `54` (`cp110LChunk10`). -/
theorem cp110_suffix_chunk_10 :
    checkAllSuffix cp110Bounds cp110LChunk10 cp110Ut = true := by
  decide +kernel

/-- Suffix inner-product bounds hold for rows `55` through `59` (`cp110LChunk11`). -/
theorem cp110_suffix_chunk_11 :
    checkAllSuffix cp110Bounds cp110LChunk11 cp110Ut = true := by
  decide +kernel

/-- Suffix inner-product bounds hold for rows `60` through `64` (`cp110LChunk12`). -/
theorem cp110_suffix_chunk_12 :
    checkAllSuffix cp110Bounds cp110LChunk12 cp110Ut = true := by
  decide +kernel

/-- Suffix inner-product bounds hold for rows `65` through `69` (`cp110LChunk13`). -/
theorem cp110_suffix_chunk_13 :
    checkAllSuffix cp110Bounds cp110LChunk13 cp110Ut = true := by
  decide +kernel

end Papers.arxiv_2303_04892
