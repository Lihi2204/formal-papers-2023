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
# Problem 1 Certificate Slices `15..24` for `alteredGridDiagTurnPair`
-/

public section

namespace Papers.arxiv_2303_07302

private theorem turn_sl15 : chkSlice turnCfg (turnSliceData1 15) = true := rfl
private theorem turn_sl16 : chkSlice turnCfg (turnSliceData1 16) = true := rfl
private theorem turn_sl17 : chkSlice turnCfg (turnSliceData1 17) = true := rfl
private theorem turn_sl18 : chkSlice turnCfg (turnSliceData1 18) = true := rfl
private theorem turn_sl19 : chkSlice turnCfg (turnSliceData1 19) = true := rfl
private theorem turn_sl20 : chkSlice turnCfg (turnSliceData1 20) = true := rfl
private theorem turn_sl21 : chkSlice turnCfg (turnSliceData1 21) = true := rfl
private theorem turn_sl22 : chkSlice turnCfg (turnSliceData2 22) = true := rfl
private theorem turn_sl23 : chkSlice turnCfg (turnSliceData2 23) = true := rfl
private theorem turn_sl24 : chkSlice turnCfg (turnSliceData2 24) = true := rfl

/-- Kernel verification of `alteredGridDiagTurnPair` witness slices `15..24`. -/
theorem turn_slices_part2 (s : ℕ) (hlo : 15 ≤ s) (hhi : s < 25) :
    chkSlice turnCfg (turnSlice s) = true := by
  match s with
  | 15 => exact turn_sl15
  | 16 => exact turn_sl16
  | 17 => exact turn_sl17
  | 18 => exact turn_sl18
  | 19 => exact turn_sl19
  | 20 => exact turn_sl20
  | 21 => exact turn_sl21
  | 22 => exact turn_sl22
  | 23 => exact turn_sl23
  | 24 => exact turn_sl24
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | _ + 25 => omega

end Papers.arxiv_2303_07302

end
