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
# Problem 1 Certificate Slices `24..31` for `grid2x4Pair`
-/

public section

namespace Papers.arxiv_2303_07302

private theorem grid_sl24 : chkSlice gridCfg (gridSliceData2 24) = true := rfl
private theorem grid_sl25 : chkSlice gridCfg (gridSliceData2 25) = true := rfl
private theorem grid_sl26 : chkSlice gridCfg (gridSliceData2 26) = true := rfl
private theorem grid_sl27 : chkSlice gridCfg (gridSliceData2 27) = true := rfl
private theorem grid_sl28 : chkSlice gridCfg (gridSliceData2 28) = true := rfl
private theorem grid_sl29 : chkSlice gridCfg (gridSliceData2 29) = true := rfl
private theorem grid_sl30 : chkSlice gridCfg (gridSliceData2 30) = true := rfl
private theorem grid_sl31 : chkSlice gridCfg (gridSliceData2 31) = true := rfl

/-- Kernel verification of `grid2x4Pair` witness slices `24..31`. -/
theorem grid_slices_part3 (s : ℕ) (hlo : 24 ≤ s) (hhi : s < 32) :
    chkSlice gridCfg (gridSlice s) = true := by
  match s with
  | 24 => exact grid_sl24
  | 25 => exact grid_sl25
  | 26 => exact grid_sl26
  | 27 => exact grid_sl27
  | 28 => exact grid_sl28
  | 29 => exact grid_sl29
  | 30 => exact grid_sl30
  | 31 => exact grid_sl31
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | _ + 32 => omega

end Papers.arxiv_2303_07302

end
