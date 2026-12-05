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
# Problem 1 Certificate Slices `0..4` for `alteredGridDiagTurnPair`
-/

public section

namespace Papers.arxiv_2303_07302

private theorem turn_sl0 : chkSlice turnCfg (turnSliceData0 0) = true := rfl
private theorem turn_sl1 : chkSlice turnCfg (turnSliceData0 1) = true := rfl
private theorem turn_sl2 : chkSlice turnCfg (turnSliceData0 2) = true := rfl
private theorem turn_sl3 : chkSlice turnCfg (turnSliceData0 3) = true := rfl
private theorem turn_sl4 : chkSlice turnCfg (turnSliceData0 4) = true := rfl

/-- Kernel verification of `alteredGridDiagTurnPair` witness slices `0..4`. -/
theorem turn_slices_part0 (s : ℕ) (hs : s < 5) : chkSlice turnCfg (turnSlice s) = true := by
  match s with
  | 0 => exact turn_sl0
  | 1 => exact turn_sl1
  | 2 => exact turn_sl2
  | 3 => exact turn_sl3
  | 4 => exact turn_sl4
  | _ + 5 => omega

end Papers.arxiv_2303_07302

end
