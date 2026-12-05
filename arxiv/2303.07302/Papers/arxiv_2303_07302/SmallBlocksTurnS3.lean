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
# Problem 1 Certificate Slices `25..31` for `alteredGridDiagTurnPair`
-/

public section

namespace Papers.arxiv_2303_07302

private theorem turn_sl25 : chkSlice turnCfg (turnSliceData2 25) = true := rfl
private theorem turn_sl26 : chkSlice turnCfg (turnSliceData2 26) = true := rfl
private theorem turn_sl27 : chkSlice turnCfg (turnSliceData2 27) = true := rfl
private theorem turn_sl28 : chkSlice turnCfg (turnSliceData2 28) = true := rfl
private theorem turn_sl29 : chkSlice turnCfg (turnSliceData2 29) = true := rfl
private theorem turn_sl30 : chkSlice turnCfg (turnSliceData2 30) = true := rfl
private theorem turn_sl31 : chkSlice turnCfg (turnSliceData2 31) = true := rfl

/-- Kernel verification of `alteredGridDiagTurnPair` witness slices `25..31`. -/
theorem turn_slices_part3 (s : ℕ) (hlo : 25 ≤ s) (hhi : s < 32) :
    chkSlice turnCfg (turnSlice s) = true := by
  match s with
  | 25 => exact turn_sl25
  | 26 => exact turn_sl26
  | 27 => exact turn_sl27
  | 28 => exact turn_sl28
  | 29 => exact turn_sl29
  | 30 => exact turn_sl30
  | 31 => exact turn_sl31
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 | _ + 32 => omega

end Papers.arxiv_2303_07302

end
