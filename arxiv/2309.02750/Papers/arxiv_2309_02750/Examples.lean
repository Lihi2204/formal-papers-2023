module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Ćirić, Ivana Micić, Stefan
   Stanimirović, Linh Anh Nguyen, "Approximate State Reduction of Fuzzy Finite Automata",
   arXiv:2309.02750, https://arxiv.org/abs/2309.02750, DOI: https://doi.org/10.4204/EPTCS.386.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02750.KReduction

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Example 4.5 and Non-Degenerate Intended-Domain Witnesses

This module formalizes **Example 4.5** of Miroslav Ćirić, Ivana Micić,
Stefan Stanimirović, and Linh Anh Nguyen, "Approximate State Reduction of Fuzzy Finite Automata"
(`arXiv:2309.02750`), including every matrix `Q_0, Q_1, Q_2, Q_3 = Q_4`, `Q̂_0, Q̂_1`,
`P_0, P_1, P_2 = P_3`, `P̂_0, P̂_1, P̂_2 = P̂_3`, their distinct row counts `d(·)`, the greatest
invariant and weakly invariant identifications, and the reverse-automaton incomparability between
right and left `k`-reductions.

In addition, we provide two non-degenerate witnesses:
1. A 3-state automaton `sharpAutomaton` whose `0`-reduction strictly reduces state count (`2 < 3`)
   and is `0`-equivalent but not `1`-equivalent to the original automaton.
2. The 3-element Łukasiewicz chain `Luk3` (`{0, 1/2, 1}` with non-idempotent multiplication
   `⊗ ≠ ∧`) together with a concrete fuzzy finite automaton over `Luk3` satisfying Theorems
   4.1–4.4 with strict state reduction.

## Main definitions

- `Ex1Alpha`, `ex1Automaton`: the 2-letter alphabet `{x, y}` and 6-state automaton of Example 4.5
- `ex1Q0`, `ex1Q1`, `ex1Q2`, `ex1Q3`, `ex1P0`, `ex1P1`, `ex1P2`: the explicit matrices of
  Example 4.5
- `sharpAutomaton`: 3-state automaton demonstrating strict sharpness of `k`-equivalence
- `Luk3`, `luk3Automaton`: non-Boolean, non-idempotent complete residuated lattice and witness
  automaton

## Main results

- `ex1_rightInvSeq_0`..`ex1_rightInvSeq_4`, `ex1_distinctRowCount_Q0`..`ex1_distinctRowCount_Q3`,
  `ex1_rightInvSeq_3_isGreatest`, `ex1_rowAutomaton_Q3_equivalent`
- `ex1_weakRightInvSeq_0`, `ex1_weakRightInvSeq_1`, `ex1_weakRightInvSeq_1_eq_greatest`,
  `ex1_rowAutomaton_hatQ1_equivalent`
- `ex1_leftInvSeq_0`..`ex1_leftInvSeq_3`, `ex1_distinctRowCount_P0`..`ex1_distinctRowCount_P2`,
  `ex1_leftInvSeq_2_isGreatest`
- `ex1_weakLeftInvSeq_0`..`ex1_weakLeftInvSeq_3`, `ex1_weakLeftInvSeq_2_eq_greatest`
- `ex1_incomparability_right_left`: right vs. left incomparability on `ex1Automaton` and its
  reverse
- `sharpAutomaton_kEquivalent_zero_not_one` and `luk3Automaton_witness`
-/

public section

namespace Papers.arxiv_2309_02750

open FuzzyAutomaton

/-! ### Computable Boolean bridge for `FuzzyBool` matrices on `Fin n` -/

private def ofBoolVec {n : ℕ} (v : Fin n → Bool) : Fin n → FuzzyBool :=
  fun i ↦ ⟨v i⟩

private def ofBoolMat {m n : ℕ} (M : Fin m → Fin n → Bool) : Fin m → Fin n → FuzzyBool :=
  fun i j ↦ ⟨M i j⟩

private def boolMatMul {m k n : ℕ} (M : Fin m → Fin k → Bool) (N : Fin k → Fin n → Bool) :
    Fin m → Fin n → Bool :=
  fun i j ↦ (List.finRange k).any fun s ↦ M i s && N s j

private def boolMatVecMul {m n : ℕ} (M : Fin m → Fin n → Bool) (v : Fin n → Bool) :
    Fin m → Bool :=
  fun i ↦ (List.finRange n).any fun s ↦ M i s && v s

private def boolVecMatMul {m n : ℕ} (v : Fin m → Bool) (M : Fin m → Fin n → Bool) :
    Fin n → Bool :=
  fun j ↦ (List.finRange m).any fun s ↦ v s && M s j

private def boolLeftRes {m p n : ℕ} (N : Fin m → Fin p → Bool) (M : Fin n → Fin p → Bool) :
    Fin m → Fin n → Bool :=
  fun i j ↦ (List.finRange p).all fun k ↦ !M j k || N i k

private def boolRightRes {m n p : ℕ} (M : Fin m → Fin n → Bool) (N : Fin m → Fin p → Bool) :
    Fin n → Fin p → Bool :=
  fun j k ↦ (List.finRange m).all fun i ↦ !M i j || N i k

private def boolVecLeftRes {m n : ℕ} (β : Fin m → Bool) (α : Fin n → Bool) :
    Fin m → Fin n → Bool :=
  fun j i ↦ !α i || β j

private def boolVecRightRes {m n : ℕ} (α : Fin m → Bool) (β : Fin n → Bool) :
    Fin m → Fin n → Bool :=
  fun i j ↦ !α i || β j

private def boolMatInf {m n : ℕ} (A B : Fin m → Fin n → Bool) : Fin m → Fin n → Bool :=
  fun i j ↦ A i j && B i j

private theorem fuzzyMatMul_ofBoolMat {m k n : ℕ}
    (M : Fin m → Fin k → Bool) (N : Fin k → Fin n → Bool) :
    fuzzyMatMul (ofBoolMat M) (ofBoolMat N) = ofBoolMat (boolMatMul M N) := by
  funext i j
  apply FuzzyBool.ext
  rw [fuzzyMatMul_apply, ofBoolMat, boolMatMul]
  apply Bool.eq_iff_iff.mpr
  rw [FuzzyBool.val_iSup_eq_true]
  simp [ofBoolMat]

private theorem fuzzyMatVecMul_ofBoolMat {m n : ℕ}
    (M : Fin m → Fin n → Bool) (v : Fin n → Bool) :
    fuzzyMatVecMul (ofBoolMat M) (ofBoolVec v) = ofBoolVec (boolMatVecMul M v) := by
  funext i
  apply FuzzyBool.ext
  rw [fuzzyMatVecMul_apply, ofBoolVec, boolMatVecMul]
  apply Bool.eq_iff_iff.mpr
  rw [FuzzyBool.val_iSup_eq_true]
  simp [ofBoolMat, ofBoolVec]

private theorem fuzzyVecMatMul_ofBoolMat {m n : ℕ}
    (v : Fin m → Bool) (M : Fin m → Fin n → Bool) :
    fuzzyVecMatMul (ofBoolVec v) (ofBoolMat M) = ofBoolVec (boolVecMatMul v M) := by
  funext j
  apply FuzzyBool.ext
  rw [fuzzyVecMatMul_apply, ofBoolVec, boolVecMatMul]
  apply Bool.eq_iff_iff.mpr
  rw [FuzzyBool.val_iSup_eq_true]
  simp [ofBoolMat, ofBoolVec]

private theorem fuzzyLeftRes_ofBoolMat {m p n : ℕ}
    (N : Fin m → Fin p → Bool) (M : Fin n → Fin p → Bool) :
    fuzzyLeftRes (ofBoolMat N) (ofBoolMat M) = ofBoolMat (boolLeftRes N M) := by
  funext i j
  apply FuzzyBool.ext
  rw [fuzzyLeftRes_apply, ofBoolMat, boolLeftRes]
  apply Bool.eq_iff_iff.mpr
  rw [FuzzyBool.val_iInf_eq_true]
  simp [ofBoolMat, FuzzyBool.residuum_eq_imp]

private theorem fuzzyRightRes_ofBoolMat {m n p : ℕ}
    (M : Fin m → Fin n → Bool) (N : Fin m → Fin p → Bool) :
    fuzzyRightRes (ofBoolMat M) (ofBoolMat N) = ofBoolMat (boolRightRes M N) := by
  funext j k
  apply FuzzyBool.ext
  rw [fuzzyRightRes_apply, ofBoolMat, boolRightRes]
  apply Bool.eq_iff_iff.mpr
  rw [FuzzyBool.val_iInf_eq_true]
  simp [ofBoolMat, FuzzyBool.residuum_eq_imp]

private theorem fuzzyVecLeftRes_ofBoolVec {m n : ℕ}
    (β : Fin m → Bool) (α : Fin n → Bool) :
    fuzzyVecLeftRes (ofBoolVec β) (ofBoolVec α) = ofBoolMat (boolVecLeftRes β α) := by
  funext j i
  apply FuzzyBool.ext
  rw [fuzzyVecLeftRes_apply, ofBoolVec, ofBoolVec, FuzzyBool.residuum_eq_imp, ofBoolMat,
    boolVecLeftRes]

private theorem fuzzyVecRightRes_ofBoolVec {m n : ℕ}
    (α : Fin m → Bool) (β : Fin n → Bool) :
    fuzzyVecRightRes (ofBoolVec α) (ofBoolVec β) = ofBoolMat (boolVecRightRes α β) := by
  funext i j
  apply FuzzyBool.ext
  rw [fuzzyVecRightRes_apply, ofBoolVec, ofBoolVec, FuzzyBool.residuum_eq_imp, ofBoolMat,
    boolVecRightRes]

private theorem inf_ofBoolMat {m n : ℕ} (A B : Fin m → Fin n → Bool) :
    ofBoolMat A ⊓ ofBoolMat B = ofBoolMat (boolMatInf A B) := by
  funext i j
  apply FuzzyBool.ext
  rfl

private theorem distinctRowCount_ofBoolMat {m n : ℕ} (M : Fin m → Fin n → Bool) :
    distinctRowCount (ofBoolMat M) = (Finset.univ.image M).card := by
  rw [distinctRowCount_eq_card_image]
  refine Finset.card_bij (fun r _ ↦ fun j ↦ (r j).val) ?_ ?_ ?_
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨i, -, rfl⟩
    exact Finset.mem_image_of_mem M (Finset.mem_univ i)
  · intro r₁ _ r₂ _ h
    funext j
    exact FuzzyBool.ext (congr_fun h j)
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
    exact ⟨ofBoolMat M i, Finset.mem_image_of_mem (ofBoolMat M) (Finset.mem_univ i), rfl⟩

/-! ### Example 4.5 -/

/-- The two-letter input alphabet `X = {x, y}` of Example 4.5. -/
inductive Ex1Alpha
  /-- First input symbol `x`. -/
  | x
  /-- Second input symbol `y`. -/
  | y
  deriving DecidableEq

namespace Ex1Alpha

instance instFintype : Fintype Ex1Alpha where
  elems := {.x, .y}
  complete := fun a ↦ by cases a <;> simp

end Ex1Alpha

private theorem iInf_ex1Alpha_ofBoolMat {m n : ℕ} (f : Ex1Alpha → Fin m → Fin n → Bool) :
    (⨅ a : Ex1Alpha, ofBoolMat (f a)) = ofBoolMat (boolMatInf (f .x) (f .y)) := by
  funext i j
  apply FuzzyBool.ext
  rw [iInf_apply, iInf_apply, ofBoolMat, boolMatInf]
  apply Bool.eq_iff_iff.mpr
  rw [FuzzyBool.val_iInf_eq_true]
  simp only [Bool.and_eq_true, ofBoolMat]
  exact ⟨fun h ↦ ⟨h .x, h .y⟩, fun ⟨hx, hy⟩ a ↦ by cases a <;> assumption⟩

private def ex1SigmaBool : Fin 6 → Bool :=
  ![true, true, false, false, false, true]

private def ex1TauBool : Fin 6 → Bool :=
  ![true, true, false, true, false, true]

private def ex1DxBool : Fin 6 → Fin 6 → Bool :=
  ![![true, false, false, false, false, false],
    ![false, false, true, false, true, false],
    ![true, false, true, true, false, false],
    ![false, true, true, false, true, false],
    ![false, false, false, true, false, false],
    ![false, false, false, false, false, true]]

private def ex1DyBool : Fin 6 → Fin 6 → Bool :=
  ![![true, false, false, false, false, false],
    ![true, true, false, false, false, false],
    ![true, false, false, false, true, true],
    ![false, false, false, true, false, true],
    ![false, false, false, true, false, false],
    ![true, false, true, true, false, false]]

private def ex1Q0Bool : Fin 6 → Fin 6 → Bool :=
  ![![true, true, true, true, true, true],
    ![true, true, true, true, true, true],
    ![false, false, true, false, true, false],
    ![true, true, true, true, true, true],
    ![false, false, true, false, true, false],
    ![true, true, true, true, true, true]]

private def ex1Q1Bool : Fin 6 → Fin 6 → Bool :=
  ![![true, true, true, true, true, true],
    ![false, true, false, false, false, false],
    ![false, false, true, false, true, false],
    ![true, true, true, true, true, true],
    ![false, false, true, false, true, false],
    ![true, true, true, true, true, true]]

private def ex1Q2Bool : Fin 6 → Fin 6 → Bool :=
  ![![true, true, true, true, true, true],
    ![false, true, false, false, false, false],
    ![false, false, true, false, true, false],
    ![false, true, false, true, false, false],
    ![false, false, true, false, true, false],
    ![true, true, true, true, true, true]]

private def ex1Q3Bool : Fin 6 → Fin 6 → Bool :=
  ![![true, true, true, true, true, true],
    ![false, true, false, false, false, false],
    ![false, false, true, false, true, false],
    ![false, true, false, true, false, false],
    ![false, false, false, false, true, false],
    ![true, true, true, true, true, true]]

private def ex1P0Bool : Fin 6 → Fin 6 → Bool :=
  ![![true, true, false, false, false, true],
    ![true, true, false, false, false, true],
    ![true, true, true, true, true, true],
    ![true, true, true, true, true, true],
    ![true, true, true, true, true, true],
    ![true, true, false, false, false, true]]

private def ex1P1Bool : Fin 6 → Fin 6 → Bool :=
  ![![true, false, false, false, false, false],
    ![true, true, false, false, false, false],
    ![true, false, true, false, false, false],
    ![true, true, true, true, false, false],
    ![true, false, true, false, true, true],
    ![true, false, false, false, false, true]]

private def ex1P2Bool : Fin 6 → Fin 6 → Bool :=
  ![![true, false, false, false, false, false],
    ![true, true, false, false, false, false],
    ![true, false, true, false, false, false],
    ![true, false, false, true, false, false],
    ![true, false, false, false, true, false],
    ![true, false, false, false, false, true]]

/-- The 6-state fuzzy finite automaton of Example 4.5 over `𝔹 = FuzzyBool` and `{x, y}`. -/
def ex1Automaton : FuzzyAutomaton FuzzyBool Ex1Alpha (Fin 6) where
  init := ofBoolVec ex1SigmaBool
  trans a := match a with
    | .x => ofBoolMat ex1DxBool
    | .y => ofBoolMat ex1DyBool
  term := ofBoolVec ex1TauBool

/-- Explicit matrix `Q_0` (and `Q̂_0`) of Example 4.5. -/
def ex1Q0 : Fin 6 → Fin 6 → FuzzyBool := ofBoolMat ex1Q0Bool

/-- Explicit matrix `Q_1` (and `Q̂_1`) of Example 4.5. -/
def ex1Q1 : Fin 6 → Fin 6 → FuzzyBool := ofBoolMat ex1Q1Bool

/-- Explicit matrix `Q_2` of Example 4.5. -/
def ex1Q2 : Fin 6 → Fin 6 → FuzzyBool := ofBoolMat ex1Q2Bool

/-- Explicit matrix `Q_3 = Q_4` of Example 4.5. -/
def ex1Q3 : Fin 6 → Fin 6 → FuzzyBool := ofBoolMat ex1Q3Bool

/-- Explicit matrix `P_0` (and `P̂_0`) of Example 4.5. -/
def ex1P0 : Fin 6 → Fin 6 → FuzzyBool := ofBoolMat ex1P0Bool

/-- Explicit matrix `P_1` (and `P̂_1`) of Example 4.5. -/
def ex1P1 : Fin 6 → Fin 6 → FuzzyBool := ofBoolMat ex1P1Bool

/-- Explicit matrix `P_2 = P_3` (and `P̂_2 = P̂_3`) of Example 4.5. -/
def ex1P2 : Fin 6 → Fin 6 → FuzzyBool := ofBoolMat ex1P2Bool

private theorem ex1_rightStep_ofBoolMat (Q : Fin 6 → Fin 6 → Bool) :
    ofBoolMat Q ⊓
      ⨅ a : Ex1Alpha,
        fuzzyLeftRes (fuzzyMatMul (ex1Automaton.trans a) (ofBoolMat Q)) (ex1Automaton.trans a) =
      ofBoolMat
        (boolMatInf Q
          (boolMatInf
            (boolLeftRes (boolMatMul ex1DxBool Q) ex1DxBool)
            (boolLeftRes (boolMatMul ex1DyBool Q) ex1DyBool))) := by
  have hfn :
      (fun a : Ex1Alpha ↦
          fuzzyLeftRes (fuzzyMatMul (ex1Automaton.trans a) (ofBoolMat Q)) (ex1Automaton.trans a)) =
        fun a : Ex1Alpha ↦
          ofBoolMat (match a with
            | .x => boolLeftRes (boolMatMul ex1DxBool Q) ex1DxBool
            | .y => boolLeftRes (boolMatMul ex1DyBool Q) ex1DyBool) := by
    funext a
    cases a <;> simp [ex1Automaton, fuzzyMatMul_ofBoolMat, fuzzyLeftRes_ofBoolMat]
  rw [hfn, iInf_ex1Alpha_ofBoolMat, inf_ofBoolMat]

private theorem ex1_leftStep_ofBoolMat (P : Fin 6 → Fin 6 → Bool) :
    ofBoolMat P ⊓
      ⨅ a : Ex1Alpha,
        fuzzyRightRes (ex1Automaton.trans a) (fuzzyMatMul (ofBoolMat P) (ex1Automaton.trans a)) =
      ofBoolMat
        (boolMatInf P
          (boolMatInf
            (boolRightRes ex1DxBool (boolMatMul P ex1DxBool))
            (boolRightRes ex1DyBool (boolMatMul P ex1DyBool)))) := by
  have hfn :
      (fun a : Ex1Alpha ↦
          fuzzyRightRes (ex1Automaton.trans a)
            (fuzzyMatMul (ofBoolMat P) (ex1Automaton.trans a))) =
        fun a : Ex1Alpha ↦
          ofBoolMat (match a with
            | .x => boolRightRes ex1DxBool (boolMatMul P ex1DxBool)
            | .y => boolRightRes ex1DyBool (boolMatMul P ex1DyBool)) := by
    funext a
    cases a <;> simp [ex1Automaton, fuzzyMatMul_ofBoolMat, fuzzyRightRes_ofBoolMat]
  rw [hfn, iInf_ex1Alpha_ofBoolMat, inf_ofBoolMat]

/-- Example 4.5: `Q_0` matches the displayed matrix. -/
theorem ex1_rightInvSeq_0 : ex1Automaton.rightInvSeq 0 = ex1Q0 := by
  rw [rightInvSeq_zero, ex1Automaton, fuzzyVecLeftRes_ofBoolVec, ex1Q0]
  exact congrArg ofBoolMat (by decide)

/-- Example 4.5: `Q_1` matches the displayed matrix. -/
theorem ex1_rightInvSeq_1 : ex1Automaton.rightInvSeq 1 = ex1Q1 := by
  rw [rightInvSeq_succ, ex1_rightInvSeq_0, ex1Q0, ex1_rightStep_ofBoolMat, ex1Q1]
  exact congrArg ofBoolMat (by decide)

/-- Example 4.5: `Q_2` matches the displayed matrix. -/
theorem ex1_rightInvSeq_2 : ex1Automaton.rightInvSeq 2 = ex1Q2 := by
  rw [rightInvSeq_succ, ex1_rightInvSeq_1, ex1Q1, ex1_rightStep_ofBoolMat, ex1Q2]
  exact congrArg ofBoolMat (by decide)

/-- Example 4.5: `Q_3` matches the displayed matrix. -/
theorem ex1_rightInvSeq_3 : ex1Automaton.rightInvSeq 3 = ex1Q3 := by
  rw [rightInvSeq_succ, ex1_rightInvSeq_2, ex1Q2, ex1_rightStep_ofBoolMat, ex1Q3]
  exact congrArg ofBoolMat (by decide)

/-- Example 4.5: `Q_4 = Q_3` (sequence stabilizes at step 3). -/
theorem ex1_rightInvSeq_4 : ex1Automaton.rightInvSeq 4 = ex1Automaton.rightInvSeq 3 := by
  rw [rightInvSeq_succ, ex1_rightInvSeq_3, ex1Q3, ex1_rightStep_ofBoolMat]
  exact congrArg ofBoolMat (by decide)

/-- Example 4.5: `d(Q_0) = 2`. -/
theorem ex1_distinctRowCount_Q0 : distinctRowCount (ex1Automaton.rightInvSeq 0) = 2 := by
  rw [ex1_rightInvSeq_0, ex1Q0, distinctRowCount_ofBoolMat]
  decide

/-- Example 4.5: `d(Q_1) = 3`. -/
theorem ex1_distinctRowCount_Q1 : distinctRowCount (ex1Automaton.rightInvSeq 1) = 3 := by
  rw [ex1_rightInvSeq_1, ex1Q1, distinctRowCount_ofBoolMat]
  decide

/-- Example 4.5: `d(Q_2) = 4`. -/
theorem ex1_distinctRowCount_Q2 : distinctRowCount (ex1Automaton.rightInvSeq 2) = 4 := by
  rw [ex1_rightInvSeq_2, ex1Q2, distinctRowCount_ofBoolMat]
  decide

/-- Example 4.5: `d(Q_3) = 5`. -/
theorem ex1_distinctRowCount_Q3 : distinctRowCount (ex1Automaton.rightInvSeq 3) = 5 := by
  rw [ex1_rightInvSeq_3, ex1Q3, distinctRowCount_ofBoolMat]
  decide

/-- Example 4.5: `Q_3` is the greatest right invariant fuzzy quasi-order matrix. -/
theorem ex1_rightInvSeq_3_isGreatest :
    IsGreatest {U | ex1Automaton.IsRightInvariant U} (ex1Automaton.rightInvSeq 3) :=
  rightInvSeq_isGreatest_rightInvariant_of_stabilizes ex1Automaton ex1_rightInvSeq_4.symm

/-- Example 4.5: `𝒜_{Q_3}` is strictly equivalent to `𝒜`. -/
theorem ex1_rowAutomaton_Q3_equivalent :
    (ex1Automaton.rowAutomaton (ex1Automaton.rightInvSeq 3)).Equivalent ex1Automaton :=
  rowAutomaton_rightInvSeq_equivalent_of_stabilizes ex1Automaton le_rfl ex1_rightInvSeq_4.symm

/-- Example 4.5: `Q̂_0 = Q_0`. -/
theorem ex1_weakRightInvSeq_0 : ex1Automaton.weakRightInvSeq 0 = ex1Q0 := by
  rw [weakRightInvSeq_zero, ← rightInvSeq_zero, ex1_rightInvSeq_0]

private def ex1TauXBool : Fin 6 → Bool := ![true, false, true, true, true, true]
private def ex1TauYBool : Fin 6 → Bool := ![true, true, true, true, true, true]

private theorem ex1_tauVec_x :
    ex1Automaton.tauVec [.x] = ofBoolVec ex1TauXBool := by
  rw [tauVec_cons, tauVec_nil]
  change fuzzyMatVecMul (ofBoolMat ex1DxBool) (ofBoolVec ex1TauBool) = ofBoolVec ex1TauXBool
  rw [fuzzyMatVecMul_ofBoolMat]
  exact congrArg ofBoolVec (by decide)

private theorem ex1_tauVec_y :
    ex1Automaton.tauVec [.y] = ofBoolVec ex1TauYBool := by
  rw [tauVec_cons, tauVec_nil]
  change fuzzyMatVecMul (ofBoolMat ex1DyBool) (ofBoolVec ex1TauBool) = ofBoolVec ex1TauYBool
  rw [fuzzyMatVecMul_ofBoolMat]
  exact congrArg ofBoolVec (by decide)

private theorem ex1_tauVec_mem (u : List Ex1Alpha) :
    ex1Automaton.tauVec u = ofBoolVec ex1TauBool ∨
      ex1Automaton.tauVec u = ofBoolVec ex1TauXBool ∨
      ex1Automaton.tauVec u = ofBoolVec ex1TauYBool := by
  induction u with
  | nil =>
    left
    rw [tauVec_nil]
    rfl
  | cons a w ih =>
    rw [tauVec_cons]
    rcases ih with h | h | h
    · rw [h]
      cases a
      · right; left
        change fuzzyMatVecMul (ofBoolMat ex1DxBool) (ofBoolVec ex1TauBool) = _
        rw [fuzzyMatVecMul_ofBoolMat]
        exact congrArg ofBoolVec (by decide)
      · right; right
        change fuzzyMatVecMul (ofBoolMat ex1DyBool) (ofBoolVec ex1TauBool) = _
        rw [fuzzyMatVecMul_ofBoolMat]
        exact congrArg ofBoolVec (by decide)
    · rw [h]
      right; right
      cases a
      · change fuzzyMatVecMul (ofBoolMat ex1DxBool) (ofBoolVec ex1TauXBool) = _
        rw [fuzzyMatVecMul_ofBoolMat]
        exact congrArg ofBoolVec (by decide)
      · change fuzzyMatVecMul (ofBoolMat ex1DyBool) (ofBoolVec ex1TauXBool) = _
        rw [fuzzyMatVecMul_ofBoolMat]
        exact congrArg ofBoolVec (by decide)
    · rw [h]
      right; right
      cases a
      · change fuzzyMatVecMul (ofBoolMat ex1DxBool) (ofBoolVec ex1TauYBool) = _
        rw [fuzzyMatVecMul_ofBoolMat]
        exact congrArg ofBoolVec (by decide)
      · change fuzzyMatVecMul (ofBoolMat ex1DyBool) (ofBoolVec ex1TauYBool) = _
        rw [fuzzyMatVecMul_ofBoolMat]
        exact congrArg ofBoolVec (by decide)

/-- Example 4.5: `Q̂_1 = Q_1` matches the displayed matrix. -/
theorem ex1_weakRightInvSeq_1 : ex1Automaton.weakRightInvSeq 1 = ex1Q1 := by
  apply le_antisymm
  · have h0 : ex1Automaton.weakRightInvSeq 1 ≤
        fuzzyVecLeftRes (ofBoolVec ex1TauBool) (ofBoolVec ex1TauBool) := by
      simpa [tauVec_nil, ex1Automaton] using
        ex1Automaton.weakRightInvSeq_le (k := 1) (u := []) (by decide)
    have hx : ex1Automaton.weakRightInvSeq 1 ≤
        fuzzyVecLeftRes (ofBoolVec ex1TauXBool) (ofBoolVec ex1TauXBool) := by
      rw [← ex1_tauVec_x]
      exact ex1Automaton.weakRightInvSeq_le (k := 1) (u := [.x]) (by decide)
    have hy : ex1Automaton.weakRightInvSeq 1 ≤
        fuzzyVecLeftRes (ofBoolVec ex1TauYBool) (ofBoolVec ex1TauYBool) := by
      rw [← ex1_tauVec_y]
      exact ex1Automaton.weakRightInvSeq_le (k := 1) (u := [.y]) (by decide)
    have hinf := le_inf h0 (le_inf hx hy)
    have heq :
        fuzzyVecLeftRes (ofBoolVec ex1TauBool) (ofBoolVec ex1TauBool) ⊓
        (fuzzyVecLeftRes (ofBoolVec ex1TauXBool) (ofBoolVec ex1TauXBool) ⊓
         fuzzyVecLeftRes (ofBoolVec ex1TauYBool) (ofBoolVec ex1TauYBool)) = ex1Q1 := by
      rw [fuzzyVecLeftRes_ofBoolVec, fuzzyVecLeftRes_ofBoolVec, fuzzyVecLeftRes_ofBoolVec,
        inf_ofBoolMat, inf_ofBoolMat, ex1Q1]
      exact congrArg ofBoolMat (by decide)
    exact hinf.trans heq.le
  · rw [← ex1_rightInvSeq_1]
    exact rightInvSeq_le_weakRightInvSeq ex1Automaton 1

/-- Example 4.5: `Q̂_1` equals the greatest weakly right invariant fuzzy quasi-order matrix. -/
theorem ex1_weakRightInvSeq_1_eq_greatest :
    ex1Automaton.weakRightInvSeq 1 = ex1Automaton.greatestWeaklyRightInvariant := by
  apply le_antisymm
  · rw [le_greatestWeaklyRightInvariant_iff, isWeaklyRightInvariant_iff]
    intro u
    rcases ex1_tauVec_mem u with h | h | h
    · have h0 : ofBoolVec ex1TauBool = ex1Automaton.tauVec [] := (tauVec_nil ex1Automaton).symm
      rw [h, h0]
      exact (weakRightInvSeq_mul_tauVec ex1Automaton (k := 1) (u := []) (by decide)).le
    · rw [h, ← ex1_tauVec_x]
      exact (weakRightInvSeq_mul_tauVec ex1Automaton (k := 1) (u := [.x]) (by decide)).le
    · rw [h, ← ex1_tauVec_y]
      exact (weakRightInvSeq_mul_tauVec ex1Automaton (k := 1) (u := [.y]) (by decide)).le
  · exact greatestWeaklyRightInvariant_le_weakRightInvSeq ex1Automaton 1

/-- Example 4.5: `d(Q̂_0) = 2`. -/
theorem ex1_distinctRowCount_hatQ0 : distinctRowCount (ex1Automaton.weakRightInvSeq 0) = 2 := by
  rw [ex1_weakRightInvSeq_0, ex1Q0, distinctRowCount_ofBoolMat]
  decide

/-- Example 4.5: `d(Q̂_1) = 3` (strictly smaller than `d(Q_3) = 5`). -/
theorem ex1_distinctRowCount_hatQ1 : distinctRowCount (ex1Automaton.weakRightInvSeq 1) = 3 := by
  rw [ex1_weakRightInvSeq_1, ex1Q1, distinctRowCount_ofBoolMat]
  decide

/-- Example 4.5: `𝒜_{Q̂_1}` is strictly equivalent to `𝒜`. -/
theorem ex1_rowAutomaton_hatQ1_equivalent :
    (ex1Automaton.rowAutomaton (ex1Automaton.weakRightInvSeq 1)).Equivalent ex1Automaton := by
  rw [ex1_weakRightInvSeq_1_eq_greatest]
  exact rowAutomaton_equivalent_of_isWeaklyRightInvariant ex1Automaton
    ex1Automaton.greatestWeaklyRightInvariant_isFuzzyQuasiOrder
    ((le_greatestWeaklyRightInvariant_iff ex1Automaton _).mp le_rfl)

/-- Example 4.5: `P_0` matches the displayed matrix. -/
theorem ex1_leftInvSeq_0 : ex1Automaton.leftInvSeq 0 = ex1P0 := by
  rw [leftInvSeq_zero, ex1Automaton, fuzzyVecRightRes_ofBoolVec, ex1P0]
  exact congrArg ofBoolMat (by decide)

/-- Example 4.5: `P_1` matches the displayed matrix. -/
theorem ex1_leftInvSeq_1 : ex1Automaton.leftInvSeq 1 = ex1P1 := by
  rw [leftInvSeq_succ, ex1_leftInvSeq_0, ex1P0, ex1_leftStep_ofBoolMat, ex1P1]
  exact congrArg ofBoolMat (by decide)

/-- Example 4.5: `P_2` matches the displayed matrix. -/
theorem ex1_leftInvSeq_2 : ex1Automaton.leftInvSeq 2 = ex1P2 := by
  rw [leftInvSeq_succ, ex1_leftInvSeq_1, ex1P1, ex1_leftStep_ofBoolMat, ex1P2]
  exact congrArg ofBoolMat (by decide)

/-- Example 4.5: `P_3 = P_2` (sequence stabilizes at step 2). -/
theorem ex1_leftInvSeq_3 : ex1Automaton.leftInvSeq 3 = ex1Automaton.leftInvSeq 2 := by
  rw [leftInvSeq_succ, ex1_leftInvSeq_2, ex1P2, ex1_leftStep_ofBoolMat]
  exact congrArg ofBoolMat (by decide)

/-- Example 4.5: `d(P_0) = 2`. -/
theorem ex1_distinctRowCount_P0 : distinctRowCount (ex1Automaton.leftInvSeq 0) = 2 := by
  rw [ex1_leftInvSeq_0, ex1P0, distinctRowCount_ofBoolMat]
  decide

/-- Example 4.5: `d(P_1) = 6`. -/
theorem ex1_distinctRowCount_P1 : distinctRowCount (ex1Automaton.leftInvSeq 1) = 6 := by
  rw [ex1_leftInvSeq_1, ex1P1, distinctRowCount_ofBoolMat]
  decide

/-- Example 4.5: `d(P_2) = 6`. -/
theorem ex1_distinctRowCount_P2 : distinctRowCount (ex1Automaton.leftInvSeq 2) = 6 := by
  rw [ex1_leftInvSeq_2, ex1P2, distinctRowCount_ofBoolMat]
  decide

/-- Example 4.5: `P_2` is the greatest left invariant fuzzy quasi-order matrix. -/
theorem ex1_leftInvSeq_2_isGreatest :
    IsGreatest {U | ex1Automaton.IsLeftInvariant U} (ex1Automaton.leftInvSeq 2) :=
  leftInvSeq_isGreatest_leftInvariant_of_stabilizes ex1Automaton ex1_leftInvSeq_3.symm

/-- Example 4.5: `P̂_0 = P_0`. -/
theorem ex1_weakLeftInvSeq_0 : ex1Automaton.weakLeftInvSeq 0 = ex1P0 := by
  rw [weakLeftInvSeq_zero, ← leftInvSeq_zero, ex1_leftInvSeq_0]

private theorem ex1_sigmaVec_eval (u : List Ex1Alpha) :
    ex1Automaton.sigmaVec u =
      ofBoolVec
        (u.foldl
          (fun v a ↦ match a with
            | .x => boolVecMatMul v ex1DxBool
            | .y => boolVecMatMul v ex1DyBool)
          ex1SigmaBool) := by
  induction u using List.reverseRecOn with
  | nil => rw [sigmaVec_nil]; rfl
  | append_singleton u a ih =>
    rw [sigmaVec_append_singleton, ih, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases a <;> exact fuzzyVecMatMul_ofBoolMat _ _

/-- Example 4.5: `P̂_1 = P_1` matches the displayed matrix. -/
theorem ex1_weakLeftInvSeq_1 : ex1Automaton.weakLeftInvSeq 1 = ex1P1 := by
  apply le_antisymm
  · have h0 := ex1Automaton.weakLeftInvSeq_le (k := 1) (u := []) (by decide)
    have hx := ex1Automaton.weakLeftInvSeq_le (k := 1) (u := [.x]) (by decide)
    have hy := ex1Automaton.weakLeftInvSeq_le (k := 1) (u := [.y]) (by decide)
    have hinf := le_inf h0 (le_inf hx hy)
    have heq :
        fuzzyVecRightRes (ex1Automaton.sigmaVec []) (ex1Automaton.sigmaVec []) ⊓
        (fuzzyVecRightRes (ex1Automaton.sigmaVec [.x]) (ex1Automaton.sigmaVec [.x]) ⊓
         fuzzyVecRightRes (ex1Automaton.sigmaVec [.y]) (ex1Automaton.sigmaVec [.y])) = ex1P1 := by
      simp only [ex1_sigmaVec_eval, fuzzyVecRightRes_ofBoolVec, inf_ofBoolMat, ex1P1]
      exact congrArg ofBoolMat (by decide)
    exact hinf.trans heq.le
  · rw [← ex1_leftInvSeq_1]
    exact leftInvSeq_le_weakLeftInvSeq ex1Automaton 1

/-- Example 4.5: `P̂_2 = P_2` matches the displayed matrix. -/
theorem ex1_weakLeftInvSeq_2 : ex1Automaton.weakLeftInvSeq 2 = ex1P2 := by
  apply le_antisymm
  · have h1 : ex1Automaton.weakLeftInvSeq 2 ≤ ex1P1 :=
      (ex1Automaton.weakLeftInvSeq_antitone (by decide : 1 ≤ 2)).trans ex1_weakLeftInvSeq_1.le
    have hxx := ex1Automaton.weakLeftInvSeq_le (k := 2) (u := [.x, .x]) (by decide)
    have hxy := ex1Automaton.weakLeftInvSeq_le (k := 2) (u := [.x, .y]) (by decide)
    have hyx := ex1Automaton.weakLeftInvSeq_le (k := 2) (u := [.y, .x]) (by decide)
    have hyy := ex1Automaton.weakLeftInvSeq_le (k := 2) (u := [.y, .y]) (by decide)
    have hinf := le_inf h1 (le_inf hxx (le_inf hxy (le_inf hyx hyy)))
    have heq :
        ex1P1 ⊓
        (fuzzyVecRightRes (ex1Automaton.sigmaVec [.x, .x]) (ex1Automaton.sigmaVec [.x, .x]) ⊓
         (fuzzyVecRightRes (ex1Automaton.sigmaVec [.x, .y]) (ex1Automaton.sigmaVec [.x, .y]) ⊓
          (fuzzyVecRightRes (ex1Automaton.sigmaVec [.y, .x]) (ex1Automaton.sigmaVec [.y, .x]) ⊓
           fuzzyVecRightRes (ex1Automaton.sigmaVec [.y, .y]) (ex1Automaton.sigmaVec [.y, .y])))) =
          ex1P2 := by
      simp only [ex1_sigmaVec_eval, fuzzyVecRightRes_ofBoolVec, inf_ofBoolMat, ex1P1, ex1P2]
      exact congrArg ofBoolMat (by decide)
    exact hinf.trans heq.le
  · rw [← ex1_leftInvSeq_2]
    exact leftInvSeq_le_weakLeftInvSeq ex1Automaton 2

/-- Example 4.5: `P̂_2` equals the greatest weakly left invariant fuzzy quasi-order matrix. -/
theorem ex1_weakLeftInvSeq_2_eq_greatest :
    ex1Automaton.weakLeftInvSeq 2 = ex1Automaton.greatestWeaklyLeftInvariant := by
  apply le_antisymm
  · rw [ex1_weakLeftInvSeq_2, ← ex1_leftInvSeq_2, le_greatestWeaklyLeftInvariant_iff]
    exact (leftInvSeq_isLeftInvariant_of_stabilizes ex1Automaton
      ex1_leftInvSeq_3.symm).isWeaklyLeftInvariant
  · exact greatestWeaklyLeftInvariant_le_weakLeftInvSeq ex1Automaton 2

/-- Example 4.5: `P̂_3 = P̂_2`. -/
theorem ex1_weakLeftInvSeq_3 :
    ex1Automaton.weakLeftInvSeq 3 = ex1Automaton.weakLeftInvSeq 2 :=
  le_antisymm
    (ex1Automaton.weakLeftInvSeq_antitone (by decide : 2 ≤ 3))
    (ex1_weakLeftInvSeq_2_eq_greatest.symm ▸
      greatestWeaklyLeftInvariant_le_weakLeftInvSeq ex1Automaton 3)

/-- Example 4.5: `d(P̂_0) = 2`. -/
theorem ex1_distinctRowCount_hatP0 : distinctRowCount (ex1Automaton.weakLeftInvSeq 0) = 2 := by
  rw [ex1_weakLeftInvSeq_0, ex1P0, distinctRowCount_ofBoolMat]
  decide

/-- Example 4.5: `d(P̂_1) = 6`. -/
theorem ex1_distinctRowCount_hatP1 : distinctRowCount (ex1Automaton.weakLeftInvSeq 1) = 6 := by
  rw [ex1_weakLeftInvSeq_1, ex1P1, distinctRowCount_ofBoolMat]
  decide

/-- Example 4.5: `d(P̂_2) = 6`. -/
theorem ex1_distinctRowCount_hatP2 : distinctRowCount (ex1Automaton.weakLeftInvSeq 2) = 6 := by
  rw [ex1_weakLeftInvSeq_2, ex1P2, distinctRowCount_ofBoolMat]
  decide

/-- Example 4.5: `𝒜_{P_2}` is strictly equivalent to `𝒜`. -/
theorem ex1_rowAutomaton_P2_equivalent :
    (ex1Automaton.rowAutomaton (ex1Automaton.leftInvSeq 2)).Equivalent ex1Automaton :=
  rowAutomaton_leftInvSeq_equivalent_of_stabilizes ex1Automaton le_rfl ex1_leftInvSeq_3.symm

/-- Example 4.5: `𝒜_{P̂_2}` is strictly equivalent to `𝒜`. -/
theorem ex1_rowAutomaton_hatP2_equivalent :
    (ex1Automaton.rowAutomaton (ex1Automaton.weakLeftInvSeq 2)).Equivalent ex1Automaton := by
  rw [ex1_weakLeftInvSeq_2_eq_greatest]
  exact rowAutomaton_equivalent_of_isWeaklyLeftInvariant ex1Automaton
    ex1Automaton.greatestWeaklyLeftInvariant_isFuzzyQuasiOrder
    ((le_greatestWeaklyLeftInvariant_iff ex1Automaton _).mp le_rfl)

/-- Section 4 incomparability remark: `Q_1` and `Q̂_1` strictly outperform `P_1` and `P̂_1` on
`ex1Automaton`, while `P_1` and `P̂_1` strictly outperform `Q_1` and `Q̂_1` on
`ex1Automaton.reverse`. -/
theorem ex1_incomparability_right_left :
    distinctRowCount (ex1Automaton.rightInvSeq 1) < distinctRowCount (ex1Automaton.leftInvSeq 1) ∧
    distinctRowCount (ex1Automaton.weakRightInvSeq 1) <
      distinctRowCount (ex1Automaton.weakLeftInvSeq 1) ∧
    distinctRowCount (ex1Automaton.reverse.leftInvSeq 1) <
      distinctRowCount (ex1Automaton.reverse.rightInvSeq 1) ∧
    distinctRowCount (ex1Automaton.reverse.weakLeftInvSeq 1) <
      distinctRowCount (ex1Automaton.reverse.weakRightInvSeq 1) := by
  have hP1 : distinctRowCount (ex1Automaton.weakLeftInvSeq 1) = 6 := by
    rw [ex1_weakLeftInvSeq_1, ex1P1, distinctRowCount_ofBoolMat]; decide
  have hrevQ1 :
      distinctRowCount (ex1Automaton.reverse.rightInvSeq 1) =
        distinctRowCount (ex1Automaton.leftInvSeq 1) := by
    rw [← fuzzyTranspose_leftInvSeq]
    exact distinctRowCount_fuzzyTranspose (ex1Automaton.leftInvSeq_isFuzzyQuasiOrder 1)
  have hrevP1 :
      distinctRowCount (ex1Automaton.reverse.leftInvSeq 1) =
        distinctRowCount (ex1Automaton.rightInvSeq 1) := by
    rw [← fuzzyTranspose_rightInvSeq]
    exact distinctRowCount_fuzzyTranspose (ex1Automaton.rightInvSeq_isFuzzyQuasiOrder 1)
  have hrevHatQ1 :
      distinctRowCount (ex1Automaton.reverse.weakRightInvSeq 1) =
        distinctRowCount (ex1Automaton.weakLeftInvSeq 1) := by
    rw [← fuzzyTranspose_weakLeftInvSeq]
    exact distinctRowCount_fuzzyTranspose (ex1Automaton.weakLeftInvSeq_isFuzzyQuasiOrder 1)
  have hrevHatP1 :
      distinctRowCount (ex1Automaton.reverse.weakLeftInvSeq 1) =
        distinctRowCount (ex1Automaton.weakRightInvSeq 1) := by
    rw [← fuzzyTranspose_weakRightInvSeq]
    exact distinctRowCount_fuzzyTranspose (ex1Automaton.weakRightInvSeq_isFuzzyQuasiOrder 1)
  rw [hrevQ1, hrevP1, hrevHatQ1, hrevHatP1,
    ex1_distinctRowCount_Q1, ex1_distinctRowCount_P1, ex1_distinctRowCount_hatQ1, hP1]
  decide

/-! ### Sharpness witness: `0`-equivalence without `1`-equivalence -/

private def sharpSigmaBool : Fin 3 → Bool := ![true, false, false]
private def sharpTauBool : Fin 3 → Bool := ![false, false, true]
private def sharpDeltaBool : Fin 3 → Fin 3 → Bool :=
  ![![false, true, false],
    ![false, false, true],
    ![false, false, false]]

/-- A 3-state fuzzy automaton over `FuzzyBool` and `Unit` accepting only words of length `2`. -/
def sharpAutomaton : FuzzyAutomaton FuzzyBool Unit (Fin 3) where
  init := ofBoolVec sharpSigmaBool
  trans _ := ofBoolMat sharpDeltaBool
  term := ofBoolVec sharpTauBool

/-- Sharpness of Theorem 4.1(b): `sharpAutomaton`'s `0`-reduction strictly reduces state count
(`2 < 3`), is `0`-equivalent to `sharpAutomaton`, and is NOT `1`-equivalent to it. -/
theorem sharpAutomaton_kEquivalent_zero_not_one :
    distinctRowCount (sharpAutomaton.rightInvSeq 0) = 2 ∧
    (sharpAutomaton.rowAutomaton (sharpAutomaton.rightInvSeq 0)).KEquivalent sharpAutomaton 0 ∧
    ¬ (sharpAutomaton.rowAutomaton (sharpAutomaton.rightInvSeq 0)).KEquivalent
        sharpAutomaton 1 := by
  have hQ0 :
      sharpAutomaton.rightInvSeq 0 = ofBoolMat (boolVecLeftRes sharpTauBool sharpTauBool) := by
    rw [rightInvSeq_zero, sharpAutomaton, fuzzyVecLeftRes_ofBoolVec]
  refine ⟨?_, rowAutomaton_rightInvSeq_kEquivalent sharpAutomaton 0, ?_⟩
  · rw [hQ0, distinctRowCount_ofBoolMat]
    decide
  · intro h1
    have hbeh := kEquivalent_iff.mp h1 [()] (by decide)
    rw [rowAutomaton_behavior sharpAutomaton (sharpAutomaton.rightInvSeq_isFuzzyQuasiOrder 0),
      behavior_eq_fuzzyDot_tauVec, interleavedRight_cons, interleavedRight_nil,
      tauVec_cons, tauVec_nil, hQ0] at hbeh
    have hleft :
        fuzzyDot sharpAutomaton.init
          (fuzzyMatVecMul (ofBoolMat (boolVecLeftRes sharpTauBool sharpTauBool))
            (fuzzyMatVecMul (sharpAutomaton.trans ())
              (fuzzyMatVecMul (ofBoolMat (boolVecLeftRes sharpTauBool sharpTauBool))
                sharpAutomaton.term))) = ⟨true⟩ := by
      change fuzzyDot (ofBoolVec sharpSigmaBool)
        (fuzzyMatVecMul (ofBoolMat (boolVecLeftRes sharpTauBool sharpTauBool))
          (fuzzyMatVecMul (ofBoolMat sharpDeltaBool)
            (fuzzyMatVecMul (ofBoolMat (boolVecLeftRes sharpTauBool sharpTauBool))
              (ofBoolVec sharpTauBool)))) = ⟨true⟩
      simp only [fuzzyMatVecMul_ofBoolMat]
      apply FuzzyBool.ext
      rw [fuzzyDot_apply, FuzzyBool.val_iSup_eq_true]
      refine ⟨0, ?_⟩
      simp only [FuzzyBool.val_mul, ofBoolVec]
      decide
    have hright :
        fuzzyDot sharpAutomaton.init
          (fuzzyMatVecMul (sharpAutomaton.trans ()) sharpAutomaton.term) = ⟨false⟩ := by
      change fuzzyDot (ofBoolVec sharpSigmaBool)
        (fuzzyMatVecMul (ofBoolMat sharpDeltaBool) (ofBoolVec sharpTauBool)) = ⟨false⟩
      rw [fuzzyMatVecMul_ofBoolMat]
      apply FuzzyBool.ext
      rw [fuzzyDot_apply]
      apply Bool.eq_false_iff.mpr
      intro h
      rw [FuzzyBool.val_iSup_eq_true] at h
      rcases h with ⟨i, hi⟩
      simp only [FuzzyBool.val_mul, ofBoolVec] at hi
      fin_cases i <;> exact absurd hi (by decide)
    rw [hleft, hright] at hbeh
    exact absurd (congrArg FuzzyBool.val hbeh) (by decide)

/-! ### Non-Boolean, non-idempotent complete residuated lattice (`Luk3`) witness -/

/-- The 3-element Łukasiewicz complete residuated lattice `{0, 1/2, 1}` represented by `Fin 3`,
with non-idempotent multiplication `a ⊗ b = max(0, a + b - 2)`. -/
@[ext]
structure Luk3 where
  /-- Underlying element of `Fin 3` (`0`, `1` for `1/2`, `2` for `1`). -/
  val : Fin 3
  deriving DecidableEq

namespace Luk3

/-- Equivalence between `Luk3` and `Fin 3`. -/
@[expose, simps]
def equivFin3 : Luk3 ≃ Fin 3 where
  toFun := Luk3.val
  invFun := Luk3.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype : Fintype Luk3 :=
  Fintype.ofEquiv (Fin 3) equivFin3.symm

instance instNontrivial : Nontrivial Luk3 :=
  ⟨⟨⟨0⟩, ⟨2⟩, by decide⟩⟩

noncomputable instance instCompleteLattice : CompleteLattice Luk3 where
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl a := le_refl a.val
  le_trans _ _ _ h1 h2 := le_trans h1 h2
  lt_iff_le_not_ge a b := lt_iff_le_not_ge (a := a.val) (b := b.val)
  le_antisymm _ _ h1 h2 := Luk3.ext (le_antisymm h1 h2)
  sup a b := ⟨max a.val b.val⟩
  le_sup_left a b := le_max_left a.val b.val
  le_sup_right a b := le_max_right a.val b.val
  sup_le _ _ _ h1 h2 := max_le h1 h2
  inf a b := ⟨min a.val b.val⟩
  inf_le_left a b := min_le_left a.val b.val
  inf_le_right a b := min_le_right a.val b.val
  le_inf _ _ _ h1 h2 := le_min h1 h2
  top := ⟨2⟩
  le_top a := by rcases a with ⟨⟨v, hv⟩⟩; change v ≤ 2; omega
  bot := ⟨0⟩
  bot_le a := Nat.zero_le a.val.val
  sSup s := by
    classical
    exact if ⟨2⟩ ∈ s then ⟨2⟩ else if ⟨1⟩ ∈ s then ⟨1⟩ else ⟨0⟩
  isLUB_sSup s := by
    classical
    refine ⟨?_, ?_⟩
    · intro a ha
      split_ifs with h2 h1
      · rcases a with ⟨⟨v, hv⟩⟩; change v ≤ 2; omega
      · rcases a with ⟨⟨v, hv⟩⟩
        have hne : v ≠ 2 := by
          intro heq
          apply h2
          have : (⟨v, hv⟩ : Fin 3) = 2 := Fin.ext heq
          rwa [← this]
        change v ≤ 1; omega
      · rcases a with ⟨⟨v, hv⟩⟩
        have hne2 : v ≠ 2 := by
          intro heq
          apply h2
          have : (⟨v, hv⟩ : Fin 3) = 2 := Fin.ext heq
          rwa [← this]
        have hne1 : v ≠ 1 := by
          intro heq
          apply h1
          have : (⟨v, hv⟩ : Fin 3) = 1 := Fin.ext heq
          rwa [← this]
        change v ≤ 0; omega
    · intro b hb
      split_ifs with h2 h1
      · exact hb h2
      · exact hb h1
      · exact Nat.zero_le b.val.val
  sInf s := by
    classical
    exact if ⟨0⟩ ∈ s then ⟨0⟩ else if ⟨1⟩ ∈ s then ⟨1⟩ else ⟨2⟩
  isGLB_sInf s := by
    classical
    refine ⟨?_, ?_⟩
    · intro a ha
      split_ifs with h0 h1
      · exact Nat.zero_le a.val.val
      · rcases a with ⟨⟨v, hv⟩⟩
        have hne : v ≠ 0 := by
          intro heq
          apply h0
          have : (⟨v, hv⟩ : Fin 3) = 0 := Fin.ext heq
          rwa [← this]
        change 1 ≤ v; omega
      · rcases a with ⟨⟨v, hv⟩⟩
        have hne0 : v ≠ 0 := by
          intro heq
          apply h0
          have : (⟨v, hv⟩ : Fin 3) = 0 := Fin.ext heq
          rwa [← this]
        have hne1 : v ≠ 1 := by
          intro heq
          apply h1
          have : (⟨v, hv⟩ : Fin 3) = 1 := Fin.ext heq
          rwa [← this]
        change 2 ≤ v; omega
    · intro b hb
      split_ifs with h0 h1
      · exact hb h0
      · exact hb h1
      · rcases b with ⟨⟨v, hv⟩⟩; change v ≤ 2; omega

/-- Łukasiewicz multiplication `a ⊗ b = max(0, a + b - 2)` on `Luk3`. -/
def mul (a b : Luk3) : Luk3 :=
  ⟨⟨a.val.val + b.val.val - 2, by omega⟩⟩

/-- Łukasiewicz residuum `a → b = min(2, 2 - a + b)` on `Luk3`. -/
def imp (a b : Luk3) : Luk3 :=
  ⟨⟨min 2 (2 - a.val.val + b.val.val), by omega⟩⟩

instance instCommMonoid : CommMonoid Luk3 where
  mul := mul
  one := ⟨2⟩
  mul_assoc a b c := by
    rcases a with ⟨⟨a, ha⟩⟩; rcases b with ⟨⟨b, hb⟩⟩; rcases c with ⟨⟨c, hc⟩⟩
    ext; change (a + b - 2) + c - 2 = a + (b + c - 2) - 2; omega
  one_mul a := by
    rcases a with ⟨⟨a, ha⟩⟩; ext; change 2 + a - 2 = a; omega
  mul_one a := by
    rcases a with ⟨⟨a, ha⟩⟩; ext; change a + 2 - 2 = a; omega
  mul_comm a b := by
    rcases a with ⟨⟨a, ha⟩⟩; rcases b with ⟨⟨b, hb⟩⟩; ext; change a + b - 2 = b + a - 2; omega

/-- Adjunction `(R3)` for `Luk3`. -/
theorem mul_le_iff_le_imp (a b c : Luk3) : a * b ≤ c ↔ a ≤ imp b c := by
  rcases a with ⟨⟨a, ha⟩⟩; rcases b with ⟨⟨b, hb⟩⟩; rcases c with ⟨⟨c, hc⟩⟩
  change a + b - 2 ≤ c ↔ a ≤ min 2 (2 - b + c)
  omega

instance instIsQuantale : IsQuantale Luk3 :=
  isQuantale_of_residuation imp mul_le_iff_le_imp

/-- `Luk3` is non-idempotent: `(1/2) ⊗ (1/2) = 0 ≠ 1/2 = (1/2) ∧ (1/2)`. -/
theorem not_idempotent : (⟨1⟩ : Luk3) * ⟨1⟩ ≠ (⟨1⟩ : Luk3) ⊓ ⟨1⟩ := by
  intro h
  have hv := congrArg (fun x : Luk3 ↦ x.val.val) h
  exact absurd hv (by decide)

/-- Integrality `1 = ⊤` for `Luk3`. -/
theorem one_eq_top : (1 : Luk3) = ⊤ := by rfl

/-- Join-primality of `1` in `Luk3`. -/
theorem joinPrime_one (a b : Luk3) (h : a ⊔ b = 1) : a = 1 ∨ b = 1 := by
  rcases a with ⟨⟨a, ha⟩⟩; rcases b with ⟨⟨b, hb⟩⟩
  have hv : max a b = 2 := congrArg (fun x : Luk3 ↦ x.val.val) h
  rcases max_choice a b with hmax | hmax
  · left
    apply Luk3.ext
    apply Fin.ext
    change a = 2
    omega
  · right
    apply Luk3.ext
    apply Fin.ext
    change b = 2
    omega

end Luk3

/-- A 3-state fuzzy automaton over the non-idempotent Łukasiewicz lattice `Luk3` with two
equivalent states (`0` and `1`) at membership degree `1/2`, witnessing non-vacuous reduction
outside Boolean/Gödel lattices. -/
def luk3Automaton : FuzzyAutomaton Luk3 Unit (Fin 3) where
  init := ![⟨2⟩, ⟨1⟩, ⟨0⟩]
  trans _ :=
    ![![⟨1⟩, ⟨1⟩, ⟨0⟩],
      ![⟨1⟩, ⟨1⟩, ⟨0⟩],
      ![⟨0⟩, ⟨0⟩, ⟨2⟩]]
  term := ![⟨1⟩, ⟨1⟩, ⟨2⟩]

/-- Non-vacuity witness on the non-Boolean, non-idempotent Łukasiewicz chain `Luk3`:
all four `k`-reduction theorems apply with strict state reduction (`d(Q_0) = 2 < 3`) and
`ϱ(Q_0) = d(Q_0) = 2`. -/
theorem luk3Automaton_witness :
    distinctRowCount (luk3Automaton.rightInvSeq 0) = 2 ∧
    scheinRank (luk3Automaton.rightInvSeq 0) = 2 ∧
    (luk3Automaton.rowAutomaton (luk3Automaton.rightInvSeq 1)).KEquivalent luk3Automaton 1 ∧
    (luk3Automaton.rowAutomaton (luk3Automaton.leftInvSeq 1)).KEquivalent luk3Automaton 1 ∧
    (luk3Automaton.rowAutomaton (luk3Automaton.weakRightInvSeq 1)).KEquivalent luk3Automaton 1 ∧
    (luk3Automaton.rowAutomaton (luk3Automaton.weakLeftInvSeq 1)).KEquivalent luk3Automaton 1 := by
  have hQ0 : luk3Automaton.rightInvSeq 0 =
      fun i j ↦ Luk3.imp (luk3Automaton.term j) (luk3Automaton.term i) := by
    funext i j
    rw [rightInvSeq_zero, fuzzyVecLeftRes_apply]
    exact (residuum_eq_leftMulResiduation Luk3.imp Luk3.mul_le_iff_le_imp _ _).symm
  have hd : distinctRowCount (luk3Automaton.rightInvSeq 0) = 2 := by
    rw [hQ0, distinctRowCount_eq_card_image]
    have himg :
        Finset.univ.image
            (fun i j : Fin 3 ↦ Luk3.imp (luk3Automaton.term j) (luk3Automaton.term i)) =
          {fun j : Fin 3 ↦ Luk3.imp (luk3Automaton.term j) ⟨1⟩,
           fun j : Fin 3 ↦ Luk3.imp (luk3Automaton.term j) ⟨2⟩} := by
      ext r
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · left; rfl
        · left; rfl
        · right; rfl
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
    rw [himg, Finset.card_pair]
    intro h
    have h2 := congr_fun h 2
    exact absurd (congrArg (fun x : Luk3 ↦ x.val.val) h2) (by decide)
  have hsr : scheinRank (luk3Automaton.rightInvSeq 0) = 2 := by
    rw [scheinRank_eq_distinctRowCount_of_joinPrime_one Luk3.one_eq_top Luk3.joinPrime_one
      (luk3Automaton.rightInvSeq_isFuzzyQuasiOrder 0), hd]
  exact ⟨hd, hsr,
    rowAutomaton_rightInvSeq_kEquivalent luk3Automaton 1,
    rowAutomaton_leftInvSeq_kEquivalent luk3Automaton 1,
    rowAutomaton_weakRightInvSeq_kEquivalent luk3Automaton 1,
    rowAutomaton_weakLeftInvSeq_kEquivalent luk3Automaton 1⟩

end Papers.arxiv_2309_02750
