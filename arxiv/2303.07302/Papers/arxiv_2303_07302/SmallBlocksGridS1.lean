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

public import Papers.arxiv_2303_07302.SmallBlocksGridCommon

/-!
# Problem 1 Certificate Slices `6..14` for `grid2x4Pair`
-/

public section

namespace Papers.arxiv_2303_07302

private theorem grid_sl6 : chkSlice gridCfg (gridSliceData0 6) = true := rfl
private theorem grid_sl7 : chkSlice gridCfg (gridSliceData0 7) = true := rfl
private theorem grid_sl8 : chkSlice gridCfg (gridSliceData0 8) = true := rfl
private theorem grid_sl9 : chkSlice gridCfg (gridSliceData1 9) = true := rfl
private theorem grid_sl10 : chkSlice gridCfg (gridSliceData1 10) = true := rfl
private theorem grid_sl11 : chkSlice gridCfg (gridSliceData1 11) = true := rfl
private theorem grid_sl12 : chkSlice gridCfg (gridSliceData1 12) = true := rfl
private theorem grid_sl13 : chkSlice gridCfg (gridSliceData1 13) = true := rfl
private theorem grid_sl14 : chkSlice gridCfg (gridSliceData1 14) = true := rfl

/-- Kernel verification of `grid2x4Pair` witness slices `6..14`. -/
theorem grid_slices_part1 (s : ℕ) (hlo : 6 ≤ s) (hhi : s < 15) :
    chkSlice gridCfg (gridSlice s) = true := by
  match s with
  | 6 => exact grid_sl6
  | 7 => exact grid_sl7
  | 8 => exact grid_sl8
  | 9 => exact grid_sl9
  | 10 => exact grid_sl10
  | 11 => exact grid_sl11
  | 12 => exact grid_sl12
  | 13 => exact grid_sl13
  | 14 => exact grid_sl14
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 15 => omega

end Papers.arxiv_2303_07302

end
