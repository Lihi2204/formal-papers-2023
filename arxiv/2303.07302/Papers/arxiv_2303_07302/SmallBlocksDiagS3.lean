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
# Problem 1 Certificate Slices `19..31` for `grid2x4DiagPair`
-/

public section

namespace Papers.arxiv_2303_07302

private theorem diag_sl19 : chkSlice diagCfg (diagSliceData1 19) = true := rfl
private theorem diag_sl20 : chkSlice diagCfg (diagSliceData1 20) = true := rfl
private theorem diag_sl21 : chkSlice diagCfg (diagSliceData1 21) = true := rfl
private theorem diag_sl22 : chkSlice diagCfg (diagSliceData1 22) = true := rfl
private theorem diag_sl23 : chkSlice diagCfg (diagSliceData1 23) = true := rfl
private theorem diag_sl24 : chkSlice diagCfg (diagSliceData1 24) = true := rfl
private theorem diag_sl25 : chkSlice diagCfg (diagSliceData1 25) = true := rfl
private theorem diag_sl26 : chkSlice diagCfg (diagSliceData1 26) = true := rfl
private theorem diag_sl27 : chkSlice diagCfg (diagSliceData1 27) = true := rfl
private theorem diag_sl28 : chkSlice diagCfg (diagSliceData1 28) = true := rfl
private theorem diag_sl29 : chkSlice diagCfg (diagSliceData1 29) = true := rfl
private theorem diag_sl30 : chkSlice diagCfg (diagSliceData1 30) = true := rfl
private theorem diag_sl31 : chkSlice diagCfg (diagSliceData1 31) = true := rfl

/-- Kernel verification of `grid2x4DiagPair` witness slices `19..31`. -/
theorem diag_slices_part3 (s : ℕ) (hlo : 19 ≤ s) (hhi : s < 32) :
    chkSlice diagCfg (diagSlice s) = true := by
  match s with
  | 19 => exact diag_sl19
  | 20 => exact diag_sl20
  | 21 => exact diag_sl21
  | 22 => exact diag_sl22
  | 23 => exact diag_sl23
  | 24 => exact diag_sl24
  | 25 => exact diag_sl25
  | 26 => exact diag_sl26
  | 27 => exact diag_sl27
  | 28 => exact diag_sl28
  | 29 => exact diag_sl29
  | 30 => exact diag_sl30
  | 31 => exact diag_sl31
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
  | _ + 32 => omega

end Papers.arxiv_2303_07302

end
