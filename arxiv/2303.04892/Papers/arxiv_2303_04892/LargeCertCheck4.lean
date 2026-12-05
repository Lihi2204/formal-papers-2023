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
# Dimension-110 Complete-Pivoting Suffix Check Part 4 (Rows 90–109)

Kernel-verified suffix inner-product bounds for row chunks `18` through `21`
(rows `90` through `109`) of the `110 × 110` complete-pivoting certificate.
-/

public section

namespace Papers.arxiv_2303_04892

/-- Suffix inner-product bounds hold for rows `90` through `94` (`cp110LChunk18`). -/
theorem cp110_suffix_chunk_18 :
    checkAllSuffix cp110Bounds cp110LChunk18 cp110Ut = true := by
  decide +kernel

/-- Suffix inner-product bounds hold for rows `95` through `99` (`cp110LChunk19`). -/
theorem cp110_suffix_chunk_19 :
    checkAllSuffix cp110Bounds cp110LChunk19 cp110Ut = true := by
  decide +kernel

/-- Suffix inner-product bounds hold for rows `100` through `104` (`cp110LChunk20`). -/
theorem cp110_suffix_chunk_20 :
    checkAllSuffix cp110Bounds cp110LChunk20 cp110Ut = true := by
  decide +kernel

/-- Suffix inner-product bounds hold for rows `105` through `109` (`cp110LChunk21`). -/
theorem cp110_suffix_chunk_21 :
    checkAllSuffix cp110Bounds cp110LChunk21 cp110Ut = true := by
  decide +kernel

end Papers.arxiv_2303_04892
