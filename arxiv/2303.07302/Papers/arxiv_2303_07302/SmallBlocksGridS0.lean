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
# Problem 1 Certificate Slices `0..5` for `grid2x4Pair`
-/

public section

namespace Papers.arxiv_2303_07302

private theorem grid_sl0 : chkSlice gridCfg (gridSliceData0 0) = true := rfl
private theorem grid_sl1 : chkSlice gridCfg (gridSliceData0 1) = true := rfl
private theorem grid_sl2 : chkSlice gridCfg (gridSliceData0 2) = true := rfl
private theorem grid_sl3 : chkSlice gridCfg (gridSliceData0 3) = true := rfl
private theorem grid_sl4 : chkSlice gridCfg (gridSliceData0 4) = true := rfl
private theorem grid_sl5 : chkSlice gridCfg (gridSliceData0 5) = true := rfl

/-- Kernel verification of `grid2x4Pair` witness slices `0..5`. -/
theorem grid_slices_part0 (s : ℕ) (hs : s < 6) : chkSlice gridCfg (gridSlice s) = true := by
  match s with
  | 0 => exact grid_sl0
  | 1 => exact grid_sl1
  | 2 => exact grid_sl2
  | 3 => exact grid_sl3
  | 4 => exact grid_sl4
  | 5 => exact grid_sl5
  | _ + 6 => omega

end Papers.arxiv_2303_07302

end
