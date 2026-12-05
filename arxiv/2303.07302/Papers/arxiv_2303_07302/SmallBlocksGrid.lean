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
import Papers.arxiv_2303_07302.SmallBlocksGridCommon
import Papers.arxiv_2303_07302.SmallBlocksGridS0
import Papers.arxiv_2303_07302.SmallBlocksGridS1
import Papers.arxiv_2303_07302.SmallBlocksGridS2
import Papers.arxiv_2303_07302.SmallBlocksGridS3

/-!
# Problem 1 Depth Bound for `grid2x4Pair` (`d ≤ 7`)

Proves `grid2x4Pair_solvesProblem1 : SolvesProblem1 grid2x4Pair 7` (Table 2 `Grid` row,
`main.tex:892`) via the reduced-Schubert `H_top × H_bot` orbit certificate verified in the Lean
kernel.
-/

public section

namespace Papers.arxiv_2303_07302

private def gridAdj (u v : ℕ) : Bool :=
  (Nat.beq u 0 && Nat.beq v 1) || (Nat.beq u 1 && Nat.beq v 0) ||
  (Nat.beq u 2 && Nat.beq v 3) || (Nat.beq u 3 && Nat.beq v 2) ||
  (Nat.beq u 0 && Nat.beq v 2) || (Nat.beq u 2 && Nat.beq v 0) ||
  (Nat.beq u 1 && Nat.beq v 3) || (Nat.beq u 3 && Nat.beq v 1) ||
  (Nat.beq u 4 && Nat.beq v 5) || (Nat.beq u 5 && Nat.beq v 4) ||
  (Nat.beq u 6 && Nat.beq v 7) || (Nat.beq u 7 && Nat.beq v 6) ||
  (Nat.beq u 4 && Nat.beq v 6) || (Nat.beq u 6 && Nat.beq v 4) ||
  (Nat.beq u 5 && Nat.beq v 7) || (Nat.beq u 7 && Nat.beq v 5) ||
  (Nat.beq u 2 && Nat.beq v 4) || (Nat.beq u 4 && Nat.beq v 2) ||
  (Nat.beq u 3 && Nat.beq v 5) || (Nat.beq u 5 && Nat.beq v 3)

private theorem gridAdj_sound (u v : Fin 8) (h : gridAdj u.val v.val = true) :
    grid2x4Pair.Adj (p1Equiv8 u) (p1Equiv8 v) := by
  fin_cases u <;> fin_cases v <;> simp [gridAdj] at h <;>
    simp [grid2x4Pair_adj, p1Equiv8_apply_val]

private def gridPiFun : Fin 8 → Fin 8
  | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 7 | 4 => 1 | 5 => 2 | 6 => 5 | 7 => 6

private def gridPiInv : Fin 8 → Fin 8
  | 0 => 0 | 1 => 4 | 2 => 5 | 3 => 1 | 4 => 2 | 5 => 6 | 6 => 7 | 7 => 3

private def gridPi : Equiv.Perm (Fin 8) where
  toFun := gridPiFun
  invFun := gridPiInv
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def gridSplit : SplitSpec grid2x4Pair where
  pi := gridPi
  adj_t00 := by simp [gridPi, gridPiFun, p1Equiv8_apply_val, grid2x4Pair_adj]
  adj_t01 := by simp [gridPi, gridPiFun, p1Equiv8_apply_val, grid2x4Pair_adj]
  adj_t10 := by simp [gridPi, gridPiFun, p1Equiv8_apply_val, grid2x4Pair_adj]
  adj_t11 := by simp [gridPi, gridPiFun, p1Equiv8_apply_val, grid2x4Pair_adj]
  adj_b00 := by simp [gridPi, gridPiFun, p1Equiv8_apply_val, grid2x4Pair_adj]
  adj_b01 := by simp [gridPi, gridPiFun, p1Equiv8_apply_val, grid2x4Pair_adj]
  adj_b10 := by simp [gridPi, gridPiFun, p1Equiv8_apply_val, grid2x4Pair_adj]
  adj_b11 := by simp [gridPi, gridPiFun, p1Equiv8_apply_val, grid2x4Pair_adj]

private theorem gridUnperm_lt16 (m : M8) (hm : m.Lt16) : (gridUnperm m).Lt16 := by
  rw [M8.lt16_iff] at hm ⊢
  rcases hm with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨h0, h4, h5, h1, h2, h6, h7, h3⟩

private theorem gridUnperm_toMatrix (m : M8) (_ : m.Lt16) :
    (gridUnperm m).toMatrix = m.toMatrix.submatrix gridSplit.pi.symm id := by
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, M8.toMatrix_apply]
  fin_cases i <;> rfl

private theorem grid_ops_valid : allOpsValid gridAdj gridOpRow gridNumOps = true := rfl
private theorem grid_cov : allSubCellsCovered false gridSlice = true := rfl

private theorem grid_all_slices (s : ℕ) (hs : s < 32) :
    chkSlice gridCfg (gridSlice s) = true := by
  by_cases h0 : s < 6
  · exact grid_slices_part0 s h0
  · by_cases h1 : s < 15
    · exact grid_slices_part1 s (by omega) h1
    · by_cases h2 : s < 24
      · exact grid_slices_part2 s (by omega) h2
      · exact grid_slices_part3 s (by omega) hs

/-- Problem 1 on the `2 × 4` grid block pair `grid2x4Pair` is solved in CNOT depth at most `7`
(Table 2, `main.tex:892`). -/
theorem grid2x4Pair_solvesProblem1 : SolvesProblem1 grid2x4Pair 7 :=
  solvesProblem1_of_p1Engine gridSplit gridCfg gridAdj gridAdj_sound rfl (by decide)
    gridUnperm_lt16 gridUnperm_toMatrix grid_ops_valid gridSlice grid_all_slices grid_cov
    (fun h ↦ nomatch h)

end Papers.arxiv_2303_07302

end
