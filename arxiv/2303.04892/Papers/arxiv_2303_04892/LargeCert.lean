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

public import Papers.arxiv_2303_04892.CompletePivotingCert

import Mathlib.Tactic.NormNum
import Papers.arxiv_2303_04892.LargeCertCheck1
import Papers.arxiv_2303_04892.LargeCertCheck2
import Papers.arxiv_2303_04892.LargeCertCheck3
import Papers.arxiv_2303_04892.LargeCertCheck4

/-!
# Dimension-110 Complete-Pivoting Lower Bound (`365 < g[CP_110(ℝ)]`)

Unconditional kernel-verified `110 × 110` integer LU certificate establishing
`365 < g[CP_110(ℝ)]` (so `g[CP_110(ℝ)] / 110 > 3.318 > 3.317`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_04892

private lemma cp110_header_valid :
    checkCPHeader 110 5000 365 1 cp110DiagU cp110L cp110Ut = true := by
  decide +kernel

private lemma cp110_suffix_valid :
    checkAllSuffix (makeBounds (5000 : ℤ).natAbs cp110DiagU) cp110L cp110Ut = true := by
  change checkAllSuffix cp110Bounds cp110L cp110Ut = true
  have hL : cp110L =
      cp110LChunk0 ++ cp110LChunk1 ++ cp110LChunk2 ++ cp110LChunk3 ++ cp110LChunk4 ++
      cp110LChunk5 ++ cp110LChunk6 ++ cp110LChunk7 ++ cp110LChunk8 ++ cp110LChunk9 ++
      cp110LChunk10 ++ cp110LChunk11 ++ cp110LChunk12 ++ cp110LChunk13 ++ cp110LChunk14 ++
      cp110LChunk15 ++ cp110LChunk16 ++ cp110LChunk17 ++ cp110LChunk18 ++ cp110LChunk19 ++
      cp110LChunk20 ++ cp110LChunk21 := rfl
  rw [hL]
  simp only [checkAllSuffix_append, cp110_suffix_chunk_0, cp110_suffix_chunk_1,
    cp110_suffix_chunk_2, cp110_suffix_chunk_3, cp110_suffix_chunk_4, cp110_suffix_chunk_5,
    cp110_suffix_chunk_6, cp110_suffix_chunk_7, cp110_suffix_chunk_8, cp110_suffix_chunk_9,
    cp110_suffix_chunk_10, cp110_suffix_chunk_11, cp110_suffix_chunk_12, cp110_suffix_chunk_13,
    cp110_suffix_chunk_14, cp110_suffix_chunk_15, cp110_suffix_chunk_16, cp110_suffix_chunk_17,
    cp110_suffix_chunk_18, cp110_suffix_chunk_19, cp110_suffix_chunk_20, cp110_suffix_chunk_21,
    Bool.and_true]

/-- Unconditional `110 × 110` complete-pivoting lower bound `365 < g[CP_110(ℝ)]`
(giving `g[CP_110(ℝ)] / 110 > 3.318 > 3.317`), proved under standard Lean axioms via a
kernel-verified integer LU certificate with denominator `5000`. -/
theorem cp_lowerbound_110 :
    (365 : ℝ) < Matrix.growthFactorSup (Matrix.completePivotedSet 110 (Set.univ : Set ℝ)) := by
  have h := growthFactorSup_cp_gt_of_header_and_suffix 110 5000 365 1 cp110DiagU cp110L cp110Ut
    cp110_header_valid cp110_suffix_valid
  norm_num at h ⊢
  exact h

end Papers.arxiv_2303_04892
