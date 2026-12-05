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
# Dimension-110 Complete-Pivoting Suffix Check Part 1 (Rows 0–44)

Kernel-verified suffix inner-product bounds for row chunks `0` through `8`
(rows `0` through `44`) of the `110 × 110` complete-pivoting certificate.
-/

public section

namespace Papers.arxiv_2303_04892

/-- Suffix inner-product bounds hold for rows `0` through `4` (`cp110LChunk0`). -/
theorem cp110_suffix_chunk_0 :
    checkAllSuffix cp110Bounds cp110LChunk0 cp110Ut = true := by
  decide +kernel

/-- Suffix inner-product bounds hold for rows `5` through `9` (`cp110LChunk1`). -/
theorem cp110_suffix_chunk_1 :
    checkAllSuffix cp110Bounds cp110LChunk1 cp110Ut = true := by
  decide +kernel

/-- Suffix inner-product bounds hold for rows `10` through `14` (`cp110LChunk2`). -/
theorem cp110_suffix_chunk_2 :
    checkAllSuffix cp110Bounds cp110LChunk2 cp110Ut = true := by
  decide +kernel

/-- Suffix inner-product bounds hold for rows `15` through `19` (`cp110LChunk3`). -/
theorem cp110_suffix_chunk_3 :
    checkAllSuffix cp110Bounds cp110LChunk3 cp110Ut = true := by
  decide +kernel

/-- Suffix inner-product bounds hold for rows `20` through `24` (`cp110LChunk4`). -/
theorem cp110_suffix_chunk_4 :
    checkAllSuffix cp110Bounds cp110LChunk4 cp110Ut = true := by
  decide +kernel

/-- Suffix inner-product bounds hold for rows `25` through `29` (`cp110LChunk5`). -/
theorem cp110_suffix_chunk_5 :
    checkAllSuffix cp110Bounds cp110LChunk5 cp110Ut = true := by
  decide +kernel

/-- Suffix inner-product bounds hold for rows `30` through `34` (`cp110LChunk6`). -/
theorem cp110_suffix_chunk_6 :
    checkAllSuffix cp110Bounds cp110LChunk6 cp110Ut = true := by
  decide +kernel

/-- Suffix inner-product bounds hold for rows `35` through `39` (`cp110LChunk7`). -/
theorem cp110_suffix_chunk_7 :
    checkAllSuffix cp110Bounds cp110LChunk7 cp110Ut = true := by
  decide +kernel

/-- Suffix inner-product bounds hold for rows `40` through `44` (`cp110LChunk8`). -/
theorem cp110_suffix_chunk_8 :
    checkAllSuffix cp110Bounds cp110LChunk8 cp110Ut = true := by
  decide +kernel

end Papers.arxiv_2303_04892
