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
# Problem 1 Certificate Slices `9..18` for `grid2x4DiagPair`
-/

public section

namespace Papers.arxiv_2303_07302

private theorem diag_sl9 : chkSlice diagCfg (diagSliceData1 9) = true := rfl
private theorem diag_sl10 : chkSlice diagCfg (diagSliceData1 10) = true := rfl
private theorem diag_sl11 : chkSlice diagCfg (diagSliceData1 11) = true := rfl
private theorem diag_sl12 : chkSlice diagCfg (diagSliceData1 12) = true := rfl
private theorem diag_sl13 : chkSlice diagCfg (diagSliceData1 13) = true := rfl
private theorem diag_sl14 : chkSlice diagCfg (diagSliceData1 14) = true := rfl
private theorem diag_sl15 : chkSlice diagCfg (diagSliceData1 15) = true := rfl
private theorem diag_sl16 : chkSlice diagCfg (diagSliceData1 16) = true := rfl
private theorem diag_sl17 : chkSlice diagCfg (diagSliceData1 17) = true := rfl
private theorem diag_sl18 : chkSlice diagCfg (diagSliceData1 18) = true := rfl

/-- Kernel verification of `grid2x4DiagPair` witness slices `9..18`. -/
theorem diag_slices_part2 (s : ℕ) (hlo : 9 ≤ s) (hhi : s < 19) :
    chkSlice diagCfg (diagSlice s) = true := by
  match s with
  | 9 => exact diag_sl9
  | 10 => exact diag_sl10
  | 11 => exact diag_sl11
  | 12 => exact diag_sl12
  | 13 => exact diag_sl13
  | 14 => exact diag_sl14
  | 15 => exact diag_sl15
  | 16 => exact diag_sl16
  | 17 => exact diag_sl17
  | 18 => exact diag_sl18
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _ + 19 => omega

end Papers.arxiv_2303_07302

end
