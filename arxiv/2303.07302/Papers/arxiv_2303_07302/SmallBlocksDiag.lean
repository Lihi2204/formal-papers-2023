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
import Papers.arxiv_2303_07302.SmallBlocksDiagCommon
import Papers.arxiv_2303_07302.SmallBlocksDiagS0
import Papers.arxiv_2303_07302.SmallBlocksDiagS1
import Papers.arxiv_2303_07302.SmallBlocksDiagS2
import Papers.arxiv_2303_07302.SmallBlocksDiagS3

/-!
# Problem 1 Depth Bound for `grid2x4DiagPair` (`d ≤ 6`)

Proves `grid2x4DiagPair_solvesProblem1 : SolvesProblem1 grid2x4DiagPair 6` (Table 2
`Grid + diagonals` row, `main.tex:897`) via the reduced-Schubert `H_top × H_bot` orbit certificate
with zero-RCEF pair-swap automorphisms verified in the Lean kernel.
-/

public section

namespace Papers.arxiv_2303_07302

private def diagAdj (u v : ℕ) : Bool :=
  (Nat.blt u 4 && Nat.blt v 4 && !(Nat.beq u v)) ||
  (Nat.ble 4 u && Nat.blt u 8 && Nat.ble 4 v && Nat.blt v 8 && !(Nat.beq u v)) ||
  ((Nat.beq u 2 || Nat.beq u 3) && (Nat.beq v 4 || Nat.beq v 5)) ||
  ((Nat.beq u 4 || Nat.beq u 5) && (Nat.beq v 2 || Nat.beq v 3))

private theorem diagAdj_sound (u v : Fin 8) (h : diagAdj u.val v.val = true) :
    grid2x4DiagPair.Adj (p1Equiv8 u) (p1Equiv8 v) := by
  fin_cases u <;> fin_cases v <;> simp [diagAdj] at h <;>
    simp [grid2x4DiagPair_adj, p1Equiv8_apply_val]

private def diagPiFun : Fin 8 → Fin 8
  | 0 => 2 | 1 => 3 | 2 => 6 | 3 => 7 | 4 => 0 | 5 => 1 | 6 => 4 | 7 => 5

private def diagPiInv : Fin 8 → Fin 8
  | 0 => 4 | 1 => 5 | 2 => 0 | 3 => 1 | 4 => 6 | 5 => 7 | 6 => 2 | 7 => 3

private def diagPi : Equiv.Perm (Fin 8) where
  toFun := diagPiFun
  invFun := diagPiInv
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def diagSplit : SplitSpec grid2x4DiagPair where
  pi := diagPi
  adj_t00 := by simp [diagPi, diagPiFun, p1Equiv8_apply_val, grid2x4DiagPair_adj]
  adj_t01 := by simp [diagPi, diagPiFun, p1Equiv8_apply_val, grid2x4DiagPair_adj]
  adj_t10 := by simp [diagPi, diagPiFun, p1Equiv8_apply_val, grid2x4DiagPair_adj]
  adj_t11 := by simp [diagPi, diagPiFun, p1Equiv8_apply_val, grid2x4DiagPair_adj]
  adj_b00 := by simp [diagPi, diagPiFun, p1Equiv8_apply_val, grid2x4DiagPair_adj]
  adj_b01 := by simp [diagPi, diagPiFun, p1Equiv8_apply_val, grid2x4DiagPair_adj]
  adj_b10 := by simp [diagPi, diagPiFun, p1Equiv8_apply_val, grid2x4DiagPair_adj]
  adj_b11 := by simp [diagPi, diagPiFun, p1Equiv8_apply_val, grid2x4DiagPair_adj]

private theorem diagUnperm_lt16 (m : M8) (hm : m.Lt16) : (diagUnperm m).Lt16 := by
  rw [M8.lt16_iff] at hm ⊢
  rcases hm with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨h4, h5, h0, h1, h6, h7, h2, h3⟩

private theorem diagUnperm_toMatrix (m : M8) (_ : m.Lt16) :
    (diagUnperm m).toMatrix = m.toMatrix.submatrix diagSplit.pi.symm id := by
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, M8.toMatrix_apply]
  fin_cases i <;> rfl

private def diagAutFun (k : Fin 4) : Fin 4 ⊕ Fin 4 → Fin 4 ⊕ Fin 4 :=
  match k with
  | 0 => fun x ↦ match x with | Sum.inl 2 => Sum.inl 3 | Sum.inl 3 => Sum.inl 2 | y => y
  | 1 => fun x ↦ match x with | Sum.inr 2 => Sum.inr 3 | Sum.inr 3 => Sum.inr 2 | y => y
  | 2 => fun x ↦ match x with | Sum.inl 0 => Sum.inl 1 | Sum.inl 1 => Sum.inl 0 | y => y
  | 3 => fun x ↦ match x with | Sum.inr 0 => Sum.inr 1 | Sum.inr 1 => Sum.inr 0 | y => y

private def diagAut (k : Fin 4) : grid2x4DiagPair ≃g grid2x4DiagPair where
  toFun := diagAutFun k
  invFun := diagAutFun k
  left_inv x := by
    fin_cases k <;> rcases x with a | a <;> fin_cases a <;> rfl
  right_inv x := by
    fin_cases k <;> rcases x with a | a <;> fin_cases a <;> rfl
  map_rel_iff' := by
    intro u v
    fin_cases k <;> rcases u with a | a <;> rcases v with b | b <;>
      fin_cases a <;> fin_cases b <;> simp [diagAutFun, grid2x4DiagPair_adj]

private theorem diag_pairSwap_solvesP1At (k : Fin 4) (N : Matrix (Fin 8) (Fin 4) (ZMod 2))
    (h : SolvesP1At grid2x4DiagPair ((N.submatrix (pairSwap8 k) id).submatrix diagSplit.pi.symm id)
      6) :
    SolvesP1At grid2x4DiagPair (N.submatrix diagSplit.pi.symm id) 6 := by
  have hbot : ∀ a : Fin 4, ∃ b : Fin 4, diagAut k (Sum.inr a) = Sum.inr b := by
    intro a
    fin_cases k <;> fin_cases a <;> exact ⟨_, rfl⟩
  have hmat :
      (N.submatrix diagSplit.pi.symm id).submatrix
        (p1Equiv8.trans ((diagAut k).toEquiv.symm.trans p1Equiv8.symm)) id =
      (N.submatrix (pairSwap8 k) id).submatrix diagSplit.pi.symm id := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, Equiv.trans_apply]
    congr 1
    fin_cases k <;> fin_cases i <;>
      simp [diagAut, diagAutFun, diagSplit, diagPi, diagPiInv, pairSwap8_apply,
        p1Equiv8_apply_val, p1Equiv8_symm_apply_inl, p1Equiv8_symm_apply_inr]
  exact solvesP1At_of_aut (diagAut k) hbot (hmat.symm ▸ h)

private theorem diag_ops_valid : allOpsValid diagAdj diagOpRow diagNumOps = true := rfl
private theorem diag_cov : allSubCellsCovered true diagSlice = true := rfl

private theorem diag_all_slices (s : ℕ) (hs : s < 32) :
    chkSlice diagCfg (diagSlice s) = true := by
  by_cases h0 : s < 3
  · exact diag_slices_part0 s h0
  · by_cases h1 : s < 9
    · exact diag_slices_part1 s (by omega) h1
    · by_cases h2 : s < 19
      · exact diag_slices_part2 s (by omega) h2
      · exact diag_slices_part3 s (by omega) hs

/-- Problem 1 on the `2 × 4` grid-with-diagonals block pair `grid2x4DiagPair` is solved in CNOT
depth at most `6` (Table 2, `main.tex:897`). -/
theorem grid2x4DiagPair_solvesProblem1 : SolvesProblem1 grid2x4DiagPair 6 :=
  solvesProblem1_of_p1Engine diagSplit diagCfg diagAdj diagAdj_sound rfl (by decide)
    diagUnperm_lt16 diagUnperm_toMatrix diag_ops_valid diagSlice diag_all_slices diag_cov
    (fun _ ↦ diag_pairSwap_solvesP1At)

end Papers.arxiv_2303_07302

end
