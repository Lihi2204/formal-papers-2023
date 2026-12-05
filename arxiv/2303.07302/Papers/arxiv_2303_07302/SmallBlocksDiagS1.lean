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
# Problem 1 Certificate Slices `3..8` for `grid2x4DiagPair`
-/

public section

namespace Papers.arxiv_2303_07302

private theorem diag_sl3 : chkSlice diagCfg (diagSliceData0 3) = true := rfl
private theorem diag_sl4 : chkSlice diagCfg (diagSliceData0 4) = true := rfl
private theorem diag_sl5 : chkSlice diagCfg (diagSliceData0 5) = true := rfl
private theorem diag_sl6 : chkSlice diagCfg (diagSliceData0 6) = true := rfl
private theorem diag_sl7 : chkSlice diagCfg (diagSliceData0 7) = true := rfl
private theorem diag_sl8 : chkSlice diagCfg (diagSliceData1 8) = true := rfl

/-- Kernel verification of `grid2x4DiagPair` witness slices `3..8`. -/
theorem diag_slices_part1 (s : ℕ) (hlo : 3 ≤ s) (hhi : s < 9) :
    chkSlice diagCfg (diagSlice s) = true := by
  match s with
  | 3 => exact diag_sl3
  | 4 => exact diag_sl4
  | 5 => exact diag_sl5
  | 6 => exact diag_sl6
  | 7 => exact diag_sl7
  | 8 => exact diag_sl8
  | 0 | 1 | 2 | _ + 9 => omega

end Papers.arxiv_2303_07302

end
