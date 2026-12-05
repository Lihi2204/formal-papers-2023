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

public import Papers.arxiv_2303_07302.SmallBlocksTurnCommon

/-!
# Problem 1 Certificate Slices `5..14` for `alteredGridDiagTurnPair`
-/

public section

namespace Papers.arxiv_2303_07302

private theorem turn_sl5 : chkSlice turnCfg (turnSliceData0 5) = true := rfl
private theorem turn_sl6 : chkSlice turnCfg (turnSliceData0 6) = true := rfl
private theorem turn_sl7 : chkSlice turnCfg (turnSliceData0 7) = true := rfl
private theorem turn_sl8 : chkSlice turnCfg (turnSliceData1 8) = true := rfl
private theorem turn_sl9 : chkSlice turnCfg (turnSliceData1 9) = true := rfl
private theorem turn_sl10 : chkSlice turnCfg (turnSliceData1 10) = true := rfl
private theorem turn_sl11 : chkSlice turnCfg (turnSliceData1 11) = true := rfl
private theorem turn_sl12 : chkSlice turnCfg (turnSliceData1 12) = true := rfl
private theorem turn_sl13 : chkSlice turnCfg (turnSliceData1 13) = true := rfl
private theorem turn_sl14 : chkSlice turnCfg (turnSliceData1 14) = true := rfl

/-- Kernel verification of `alteredGridDiagTurnPair` witness slices `5..14`. -/
theorem turn_slices_part1 (s : ℕ) (hlo : 5 ≤ s) (hhi : s < 15) :
    chkSlice turnCfg (turnSlice s) = true := by
  match s with
  | 5 => exact turn_sl5
  | 6 => exact turn_sl6
  | 7 => exact turn_sl7
  | 8 => exact turn_sl8
  | 9 => exact turn_sl9
  | 10 => exact turn_sl10
  | 11 => exact turn_sl11
  | 12 => exact turn_sl12
  | 13 => exact turn_sl13
  | 14 => exact turn_sl14
  | 0 | 1 | 2 | 3 | 4 | _ + 15 => omega

end Papers.arxiv_2303_07302

end
