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
# Problem 1 Certificate Slices `15..23` for `grid2x4Pair`
-/

public section

namespace Papers.arxiv_2303_07302

private theorem grid_sl15 : chkSlice gridCfg (gridSliceData1 15) = true := rfl
private theorem grid_sl16 : chkSlice gridCfg (gridSliceData1 16) = true := rfl
private theorem grid_sl17 : chkSlice gridCfg (gridSliceData1 17) = true := rfl
private theorem grid_sl18 : chkSlice gridCfg (gridSliceData1 18) = true := rfl
private theorem grid_sl19 : chkSlice gridCfg (gridSliceData1 19) = true := rfl
private theorem grid_sl20 : chkSlice gridCfg (gridSliceData1 20) = true := rfl
private theorem grid_sl21 : chkSlice gridCfg (gridSliceData1 21) = true := rfl
private theorem grid_sl22 : chkSlice gridCfg (gridSliceData2 22) = true := rfl
private theorem grid_sl23 : chkSlice gridCfg (gridSliceData2 23) = true := rfl

/-- Kernel verification of `grid2x4Pair` witness slices `15..23`. -/
theorem grid_slices_part2 (s : ℕ) (hlo : 15 ≤ s) (hhi : s < 24) :
    chkSlice gridCfg (gridSlice s) = true := by
  match s with
  | 15 => exact grid_sl15
  | 16 => exact grid_sl16
  | 17 => exact grid_sl17
  | 18 => exact grid_sl18
  | 19 => exact grid_sl19
  | 20 => exact grid_sl20
  | 21 => exact grid_sl21
  | 22 => exact grid_sl22
  | 23 => exact grid_sl23
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | _ + 24 => omega

end Papers.arxiv_2303_07302

end
