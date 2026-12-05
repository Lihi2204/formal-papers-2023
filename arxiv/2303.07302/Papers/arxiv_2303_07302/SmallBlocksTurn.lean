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

public import Papers.arxiv_2303_07302.Defs

import Mathlib.Tactic.FinCases
import Papers.arxiv_2303_07302.SmallBlocksTurnCommon
import Papers.arxiv_2303_07302.SmallBlocksTurnS0
import Papers.arxiv_2303_07302.SmallBlocksTurnS1
import Papers.arxiv_2303_07302.SmallBlocksTurnS2
import Papers.arxiv_2303_07302.SmallBlocksTurnS3

/-!
# Problem 1 Depth Bound for `alteredGridDiagTurnPair` (`d ≤ 6`)

Proves `alteredGridDiagTurnPair_solvesProblem1 : SolvesProblem1 alteredGridDiagTurnPair 6`
(Section 5.3 / Proposition 3 vertical strip turns on `alteredGridDiagGraph`, `main.tex:1077-1079`)
via the reduced-Schubert `H_top × H_bot` orbit certificate verified in the Lean kernel.
-/

public section

namespace Papers.arxiv_2303_07302

private def turnAdj (u v : ℕ) : Bool :=
  (Nat.blt u 4 && Nat.blt v 4 && !(Nat.beq u v)) ||
  (Nat.ble 4 u && Nat.blt u 8 && Nat.ble 4 v && Nat.blt v 8 && !(Nat.beq u v)) ||
  (Nat.beq u 2 && Nat.beq v 4) || (Nat.beq u 4 && Nat.beq v 2) ||
  (Nat.beq u 3 && Nat.beq v 5) || (Nat.beq u 5 && Nat.beq v 3) ||
  (Nat.beq u 1 && Nat.beq v 5) || (Nat.beq u 5 && Nat.beq v 1) ||
  (Nat.beq u 3 && Nat.beq v 7) || (Nat.beq u 7 && Nat.beq v 3)

private theorem turnAdj_sound (u v : Fin 8) (h : turnAdj u.val v.val = true) :
    alteredGridDiagTurnPair.Adj (p1Equiv8 u) (p1Equiv8 v) := by
  fin_cases u <;> fin_cases v <;> simp [turnAdj] at h <;>
    simp [alteredGridDiagTurnPair_adj, p1Equiv8_apply_val]

private def turnPiFun : Fin 8 → Fin 8
  | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 6 | 4 => 0 | 5 => 2 | 6 => 5 | 7 => 7

private def turnPiInv : Fin 8 → Fin 8
  | 0 => 4 | 1 => 0 | 2 => 5 | 3 => 1 | 4 => 2 | 5 => 6 | 6 => 3 | 7 => 7

private def turnPi : Equiv.Perm (Fin 8) where
  toFun := turnPiFun
  invFun := turnPiInv
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def turnSplit : SplitSpec alteredGridDiagTurnPair where
  pi := turnPi
  adj_t00 := by simp [turnPi, turnPiFun, p1Equiv8_apply_val, alteredGridDiagTurnPair_adj]
  adj_t01 := by simp [turnPi, turnPiFun, p1Equiv8_apply_val, alteredGridDiagTurnPair_adj]
  adj_t10 := by simp [turnPi, turnPiFun, p1Equiv8_apply_val, alteredGridDiagTurnPair_adj]
  adj_t11 := by simp [turnPi, turnPiFun, p1Equiv8_apply_val, alteredGridDiagTurnPair_adj]
  adj_b00 := by simp [turnPi, turnPiFun, p1Equiv8_apply_val, alteredGridDiagTurnPair_adj]
  adj_b01 := by simp [turnPi, turnPiFun, p1Equiv8_apply_val, alteredGridDiagTurnPair_adj]
  adj_b10 := by simp [turnPi, turnPiFun, p1Equiv8_apply_val, alteredGridDiagTurnPair_adj]
  adj_b11 := by simp [turnPi, turnPiFun, p1Equiv8_apply_val, alteredGridDiagTurnPair_adj]

private theorem turnUnperm_lt16 (m : M8) (hm : m.Lt16) : (turnUnperm m).Lt16 := by
  rw [M8.lt16_iff] at hm ⊢
  rcases hm with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨h4, h0, h5, h1, h2, h6, h3, h7⟩

private theorem turnUnperm_toMatrix (m : M8) (_ : m.Lt16) :
    (turnUnperm m).toMatrix = m.toMatrix.submatrix turnSplit.pi.symm id := by
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, M8.toMatrix_apply]
  fin_cases i <;> rfl

private theorem turn_ops_valid : allOpsValid turnAdj turnOpRow turnNumOps = true := rfl
private theorem turn_cov : allSubCellsCovered false turnSlice = true := rfl

private theorem turn_all_slices (s : ℕ) (hs : s < 32) :
    chkSlice turnCfg (turnSlice s) = true := by
  by_cases h0 : s < 5
  · exact turn_slices_part0 s h0
  · by_cases h1 : s < 15
    · exact turn_slices_part1 s (by omega) h1
    · by_cases h2 : s < 25
      · exact turn_slices_part2 s (by omega) h2
      · exact turn_slices_part3 s (by omega) hs

/-- Problem 1 on the `8`-qubit vertical strip-turn block pair `alteredGridDiagTurnPair` is solved
in CNOT depth at most `6` (`main.tex:1077-1079`). -/
theorem alteredGridDiagTurnPair_solvesProblem1 : SolvesProblem1 alteredGridDiagTurnPair 6 :=
  solvesProblem1_of_p1Engine turnSplit turnCfg turnAdj turnAdj_sound rfl (by decide)
    turnUnperm_lt16 turnUnperm_toMatrix turn_ops_valid turnSlice turn_all_slices turn_cov
    (fun h ↦ nomatch h)

end Papers.arxiv_2303_07302

end
