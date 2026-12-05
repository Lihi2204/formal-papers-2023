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
# Dimension-110 Complete-Pivoting Suffix Check Part 3 (Rows 70–89)

Kernel-verified suffix inner-product bounds for row chunks `14` through `17`
(rows `70` through `89`) of the `110 × 110` complete-pivoting certificate.
-/

public section

namespace Papers.arxiv_2303_04892

/-- Suffix inner-product bounds hold for rows `70` through `74` (`cp110LChunk14`). -/
theorem cp110_suffix_chunk_14 :
    checkAllSuffix cp110Bounds cp110LChunk14 cp110Ut = true := by
  decide +kernel

/-- Suffix inner-product bounds hold for rows `75` through `79` (`cp110LChunk15`). -/
theorem cp110_suffix_chunk_15 :
    checkAllSuffix cp110Bounds cp110LChunk15 cp110Ut = true := by
  decide +kernel

/-- Suffix inner-product bounds hold for rows `80` through `84` (`cp110LChunk16`). -/
theorem cp110_suffix_chunk_16 :
    checkAllSuffix cp110Bounds cp110LChunk16 cp110Ut = true := by
  decide +kernel

/-- Suffix inner-product bounds hold for rows `85` through `89` (`cp110LChunk17`). -/
theorem cp110_suffix_chunk_17 :
    checkAllSuffix cp110Bounds cp110LChunk17 cp110Ut = true := by
  decide +kernel

end Papers.arxiv_2303_04892
