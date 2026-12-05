module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Goubault de Brugière, Simon
   Martiel, "Shallower CNOT circuits on realistic quantum hardware", arXiv:2303.07302,
   https://arxiv.org/abs/2303.07302. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07302.SmallBlocksDiagCommon

/-!
# Problem 1 Certificate Slices `0..2` for `grid2x4DiagPair`
-/

public section

namespace Papers.arxiv_2303_07302

private theorem diag_sl0 : chkSlice diagCfg (diagSliceData0 0) = true := rfl
private theorem diag_sl1 : chkSlice diagCfg (diagSliceData0 1) = true := rfl
private theorem diag_sl2 : chkSlice diagCfg (diagSliceData0 2) = true := rfl

/-- Kernel verification of `grid2x4DiagPair` witness slices `0..2`. -/
theorem diag_slices_part0 (s : ℕ) (hs : s < 3) : chkSlice diagCfg (diagSlice s) = true := by
  match s with
  | 0 => exact diag_sl0
  | 1 => exact diag_sl1
  | 2 => exact diag_sl2
  | n + 3 => omega

end Papers.arxiv_2303_07302

end
