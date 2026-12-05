module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Yang, Robert Calderbank,
   "Spatially-Coupled QLDPC Codes", arXiv:2305.00137 (v6), https://arxiv.org/abs/2305.00137,
   DOI: https://doi.org/10.22331/q-2025-04-07-1693. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00137.CodeFamilyCycles

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Table I & II Partitioning Matrices and Fast Cycle-Count Evaluator Bridges

Partitioning matrix pairs `(P_a, P_b)` (`graph/constructions.tex`), exposed tail-recursive
modulo-10 evaluators, and bridge theorems under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00137

open scoped BigOperators

/-! ### All 14 Matrix Pairs from `graph/constructions.tex:1-190` -/

section CodeMatrices

/-- Table I Code 1 (`3_8_uni_opt`) integer partitioning matrix `P_A` (`graph/constructions.tex`). -/
@[expose] def code3_8_uni_optIntA : Matrix (Fin 3) (Fin 8) ℕ :=
  Matrix.of ![![2, 1, 3, 8, 4, 8, 3, 3], ![2, 0, 6, 1, 6, 6, 2, 5], ![6, 8, 2, 0, 4, 1, 5, 7]]
/-- Table I Code 1 (`3_8_uni_opt`) integer partitioning matrix `P_B` (`graph/constructions.tex`). -/
@[expose] def code3_8_uni_optIntB : Matrix (Fin 3) (Fin 8) ℕ :=
  Matrix.of ![![2, 2, 6, 5, 6, 3, 1, 0], ![7, 6, 2, 0, 0, 4, 3, 8], ![6, 0, 0, 7, 5, 8, 5, 3]]
/-- Table I Code 2 (`3_8_uni_ini`) integer partitioning matrix `P_A` (`graph/constructions.tex`). -/
@[expose] def code3_8_uni_iniIntA : Matrix (Fin 3) (Fin 8) ℕ :=
  Matrix.of ![![2, 3, 5, 3, 4, 0, 7, 0], ![3, 6, 1, 6, 6, 0, 2, 8], ![4, 8, 2, 7, 8, 5, 5, 1]]
/-- Table I Code 2 (`3_8_uni_ini`) integer partitioning matrix `P_B` (`graph/constructions.tex`). -/
@[expose] def code3_8_uni_iniIntB : Matrix (Fin 3) (Fin 8) ℕ :=
  Matrix.of ![![3, 3, 6, 6, 8, 3, 2, 5], ![1, 4, 2, 0, 0, 4, 7, 8], ![5, 1, 0, 7, 5, 8, 6, 2]]
/-- Table I Code 3 (`3_8_gd_opt`) integer partitioning matrix `P_A` (`graph/constructions.tex`). -/
@[expose] def code3_8_gd_optIntA : Matrix (Fin 3) (Fin 8) ℕ :=
  Matrix.of ![![8, 1, 2, 2, 6, 8, 6, 7], ![0, 2, 4, 5, 3, 7, 1, 5], ![8, 6, 8, 6, 2, 2, 1, 0]]
/-- Table I Code 3 (`3_8_gd_opt`) integer partitioning matrix `P_B` (`graph/constructions.tex`). -/
@[expose] def code3_8_gd_optIntB : Matrix (Fin 3) (Fin 8) ℕ :=
  Matrix.of ![![8, 8, 2, 6, 6, 0, 3, 0], ![7, 6, 6, 2, 1, 8, 2, 5], ![3, 1, 8, 5, 2, 3, 8, 7]]
/-- Table I Code 4 (`3_8_gd_ini`) integer partitioning matrix `P_A` (`graph/constructions.tex`). -/
@[expose] def code3_8_gd_iniIntA : Matrix (Fin 3) (Fin 8) ℕ :=
  Matrix.of ![![0, 1, 7, 2, 5, 8, 6, 8], ![0, 2, 4, 8, 3, 6, 0, 5], ![3, 6, 8, 6, 2, 2, 1, 0]]
/-- Table I Code 4 (`3_8_gd_ini`) integer partitioning matrix `P_B` (`graph/constructions.tex`). -/
@[expose] def code3_8_gd_iniIntB : Matrix (Fin 3) (Fin 8) ℕ :=
  Matrix.of ![![0, 5, 1, 6, 3, 3, 2, 0], ![6, 6, 8, 0, 1, 8, 2, 5], ![0, 4, 8, 8, 2, 6, 2, 7]]
/-- Table I Code 5 (`3_8_gd_m1`) integer partitioning matrix `P_A` (`graph/constructions.tex`). -/
@[expose] def code3_8_gd_m1IntA : Matrix (Fin 3) (Fin 8) ℕ :=
  Matrix.of ![![1, 3, 0, 2, 0, 0, 1, 2], ![0, 0, 3, 1, 1, 2, 2, 2], ![2, 0, 0, 0, 2, 3, 0, 1]]
/-- Table I Code 5 (`3_8_gd_m1`) integer partitioning matrix `P_B` (`graph/constructions.tex`). -/
@[expose] def code3_8_gd_m1IntB : Matrix (Fin 3) (Fin 8) ℕ :=
  Matrix.of ![![1, 2, 1, 3, 0, 2, 1, 0], ![1, 1, 0, 0, 1, 0, 2, 2], ![2, 0, 3, 0, 3, 1, 0, 1]]
/-- Table I Code 6 (`3_8_gd_m12`) integer partitioning matrix `P_A` (`graph/constructions.tex`). -/
@[expose] def code3_8_gd_m12IntA : Matrix (Fin 3) (Fin 8) ℕ :=
  Matrix.of ![![2, 4, 3, 1, 2, 3, 2, 3], ![3, 3, 0, 5, 4, 5, 0, 1], ![2, 0, 2, 3, 0, 0, 3, 5]]
/-- Table I Code 6 (`3_8_gd_m12`) integer partitioning matrix `P_B` (`graph/constructions.tex`). -/
@[expose] def code3_8_gd_m12IntB : Matrix (Fin 3) (Fin 8) ℕ :=
  Matrix.of ![![5, 1, 3, 0, 2, 0, 3, 5], ![0, 0, 1, 5, 3, 2, 2, 3], ![1, 5, 5, 1, 3, 5, 3, 2]]
/-- Table I Code 7 (`3_8_gd_m3`) integer partitioning matrix `P_A` (`graph/constructions.tex`). -/
@[expose] def code3_8_gd_m3IntA : Matrix (Fin 3) (Fin 8) ℕ :=
  Matrix.of
    ![![14, 12, 3, 3, 9, 11, 0, 2], ![15, 6, 8, 12, 1, 14, 0, 7], ![4, 0, 15, 10, 15, 3, 11, 12]]
/-- Table I Code 7 (`3_8_gd_m3`) integer partitioning matrix `P_B` (`graph/constructions.tex`). -/
@[expose] def code3_8_gd_m3IntB : Matrix (Fin 3) (Fin 8) ℕ :=
  Matrix.of
    ![![14, 9, 5, 5, 12, 0, 7, 3], ![12, 3, 6, 2, 1, 15, 0, 8], ![0, 1, 15, 14, 7, 2, 4, 15]]

/-- Table II Code 1 (`3_7_uni_opt`) integer matrix `P_A` (`graph/constructions.tex`). -/
@[expose] def code3_7_uni_optIntA : Matrix (Fin 3) (Fin 7) ℕ :=
  Matrix.of ![![2, 5, 6, 8, 0, 6, 5], ![6, 7, 2, 6, 5, 0, 6], ![7, 0, 2, 1, 7, 8, 5]]
/-- Table II Code 1 (`3_7_uni_opt`) integer matrix `P_B` (`graph/constructions.tex`). -/
@[expose] def code3_7_uni_optIntB : Matrix (Fin 3) (Fin 7) ℕ :=
  Matrix.of ![![2, 1, 3, 2, 0, 7, 6], ![1, 8, 8, 6, 8, 0, 5], ![6, 6, 2, 3, 0, 5, 1]]
/-- Table II Code 2 (`3_7_uni_ini`) integer matrix `P_A` (`graph/constructions.tex`). -/
@[expose] def code3_7_uni_iniIntA : Matrix (Fin 3) (Fin 7) ℕ :=
  Matrix.of ![![8, 3, 1, 7, 7, 2, 1], ![2, 4, 8, 1, 6, 0, 4], ![7, 5, 5, 4, 3, 6, 0]]
/-- Table II Code 2 (`3_7_uni_ini`) integer matrix `P_B` (`graph/constructions.tex`). -/
@[expose] def code3_7_uni_iniIntB : Matrix (Fin 3) (Fin 7) ℕ :=
  Matrix.of ![![5, 0, 4, 8, 1, 6, 1], ![6, 8, 1, 4, 5, 4, 3], ![3, 7, 2, 7, 7, 0, 2]]
/-- Table II Code 3 (`3_7_gd_opt`) integer partitioning matrix `P_A` (`graph/constructions.tex`). -/
@[expose] def code3_7_gd_optIntA : Matrix (Fin 3) (Fin 7) ℕ :=
  Matrix.of ![![6, 2, 5, 1, 6, 0, 8], ![4, 3, 8, 0, 1, 2, 2], ![2, 6, 0, 8, 1, 4, 1]]
/-- Table II Code 3 (`3_7_gd_opt`) integer partitioning matrix `P_B` (`graph/constructions.tex`). -/
@[expose] def code3_7_gd_optIntB : Matrix (Fin 3) (Fin 7) ℕ :=
  Matrix.of ![![6, 1, 0, 6, 7, 5, 2], ![8, 3, 0, 2, 2, 4, 6], ![1, 8, 3, 6, 8, 6, 0]]
/-- Table II Code 4 (`3_7_gd_ini`) integer partitioning matrix `P_A` (`graph/constructions.tex`). -/
@[expose] def code3_7_gd_iniIntA : Matrix (Fin 3) (Fin 7) ℕ :=
  Matrix.of ![![6, 2, 3, 0, 6, 7, 0], ![2, 6, 8, 5, 6, 8, 7], ![2, 0, 0, 8, 1, 4, 1]]
/-- Table II Code 4 (`3_7_gd_ini`) integer partitioning matrix `P_B` (`graph/constructions.tex`). -/
@[expose] def code3_7_gd_iniIntB : Matrix (Fin 3) (Fin 7) ℕ :=
  Matrix.of ![![2, 5, 7, 6, 7, 2, 2], ![8, 0, 0, 1, 6, 4, 6], ![1, 8, 3, 6, 8, 0, 0]]
/-- Table II Code 5 (`3_7_gd_m1`) integer partitioning matrix `P_A` (`graph/constructions.tex`). -/
@[expose] def code3_7_gd_m1IntA : Matrix (Fin 3) (Fin 7) ℕ :=
  Matrix.of ![![0, 3, 1, 3, 2, 1, 2], ![1, 0, 2, 3, 1, 3, 0], ![2, 3, 0, 0, 3, 2, 1]]
/-- Table II Code 5 (`3_7_gd_m1`) integer partitioning matrix `P_B` (`graph/constructions.tex`). -/
@[expose] def code3_7_gd_m1IntB : Matrix (Fin 3) (Fin 7) ℕ :=
  Matrix.of ![![1, 3, 3, 0, 0, 2, 1], ![2, 1, 0, 2, 3, 3, 1], ![3, 0, 2, 1, 3, 1, 2]]
/-- Table II Code 6 (`3_7_gd_m12`) integer partitioning matrix `P_A` (`graph/constructions.tex`). -/
@[expose] def code3_7_gd_m12IntA : Matrix (Fin 3) (Fin 7) ℕ :=
  Matrix.of ![![0, 2, 0, 3, 2, 5, 3], ![5, 0, 3, 4, 1, 2, 5], ![0, 4, 2, 2, 3, 3, 1]]
/-- Table II Code 6 (`3_7_gd_m12`) integer partitioning matrix `P_B` (`graph/constructions.tex`). -/
@[expose] def code3_7_gd_m12IntB : Matrix (Fin 3) (Fin 7) ℕ :=
  Matrix.of ![![2, 4, 5, 2, 0, 5, 0], ![3, 2, 2, 4, 2, 3, 5], ![4, 3, 0, 0, 5, 2, 4]]
/-- Table II Code 7 (`3_7_gd_m3`) integer partitioning matrix `P_A` (`graph/constructions.tex`). -/
@[expose] def code3_7_gd_m3IntA : Matrix (Fin 3) (Fin 7) ℕ :=
  Matrix.of ![![4, 10, 3, 12, 13, 1, 5], ![7, 8, 8, 11, 7, 11, 3], ![1, 6, 12, 3, 2, 0, 15]]
/-- Table II Code 7 (`3_7_gd_m3`) integer partitioning matrix `P_B` (`graph/constructions.tex`). -/
@[expose] def code3_7_gd_m3IntB : Matrix (Fin 3) (Fin 7) ℕ :=
  Matrix.of ![![4, 11, 13, 12, 7, 3, 12], ![3, 13, 15, 10, 6, 1, 0], ![4, 1, 5, 7, 14, 15, 3]]

/-- Decoded 2D partitioning matrix `P_A` for Table I Code 1 (`3_8_uni_opt`). -/
@[expose] def code3_8_uni_optPartA := partOfIntMatrix 2 2 code3_8_uni_optIntA
/-- Decoded 2D partitioning matrix `P_B` for Table I Code 1 (`3_8_uni_opt`). -/
@[expose] def code3_8_uni_optPartB := partOfIntMatrix 2 2 code3_8_uni_optIntB
/-- Decoded 2D partitioning matrix `P_A` for Table I Code 2 (`3_8_uni_ini`). -/
@[expose] def code3_8_uni_iniPartA := partOfIntMatrix 2 2 code3_8_uni_iniIntA
/-- Decoded 2D partitioning matrix `P_B` for Table I Code 2 (`3_8_uni_ini`). -/
@[expose] def code3_8_uni_iniPartB := partOfIntMatrix 2 2 code3_8_uni_iniIntB
/-- Decoded 2D partitioning matrix `P_A` for Table I Code 3 (`3_8_gd_opt`). -/
@[expose] def code3_8_gd_optPartA := partOfIntMatrix 2 2 code3_8_gd_optIntA
/-- Decoded 2D partitioning matrix `P_B` for Table I Code 3 (`3_8_gd_opt`). -/
@[expose] def code3_8_gd_optPartB := partOfIntMatrix 2 2 code3_8_gd_optIntB
/-- Decoded 2D partitioning matrix `P_A` for Table I Code 4 (`3_8_gd_ini`). -/
@[expose] def code3_8_gd_iniPartA := partOfIntMatrix 2 2 code3_8_gd_iniIntA
/-- Decoded 2D partitioning matrix `P_B` for Table I Code 4 (`3_8_gd_ini`). -/
@[expose] def code3_8_gd_iniPartB := partOfIntMatrix 2 2 code3_8_gd_iniIntB
/-- Decoded 2D partitioning matrix `P_A` for Table I Code 5 (`3_8_gd_m1`). -/
@[expose] def code3_8_gd_m1PartA := partOfIntMatrix 1 1 code3_8_gd_m1IntA
/-- Decoded 2D partitioning matrix `P_B` for Table I Code 5 (`3_8_gd_m1`). -/
@[expose] def code3_8_gd_m1PartB := partOfIntMatrix 1 1 code3_8_gd_m1IntB
/-- Decoded 2D partitioning matrix `P_A` for Table I Code 6 (`3_8_gd_m12`). -/
@[expose] def code3_8_gd_m12PartA := partOfIntMatrix 1 2 code3_8_gd_m12IntA
/-- Decoded 2D partitioning matrix `P_B` for Table I Code 6 (`3_8_gd_m12`). -/
@[expose] def code3_8_gd_m12PartB := partOfIntMatrix 1 2 code3_8_gd_m12IntB
/-- Decoded 2D partitioning matrix `P_A` for Table I Code 7 (`3_8_gd_m3`). -/
@[expose] def code3_8_gd_m3PartA := partOfIntMatrix 3 3 code3_8_gd_m3IntA
/-- Decoded 2D partitioning matrix `P_B` for Table I Code 7 (`3_8_gd_m3`). -/
@[expose] def code3_8_gd_m3PartB := partOfIntMatrix 3 3 code3_8_gd_m3IntB

/-- Decoded 2D partitioning matrix `P_A` for Table II Code 1 (`3_7_uni_opt`). -/
@[expose] def code3_7_uni_optPartA := partOfIntMatrix 2 2 code3_7_uni_optIntA
/-- Decoded 2D partitioning matrix `P_B` for Table II Code 1 (`3_7_uni_opt`). -/
@[expose] def code3_7_uni_optPartB := partOfIntMatrix 2 2 code3_7_uni_optIntB
/-- Decoded 2D partitioning matrix `P_A` for Table II Code 2 (`3_7_uni_ini`). -/
@[expose] def code3_7_uni_iniPartA := partOfIntMatrix 2 2 code3_7_uni_iniIntA
/-- Decoded 2D partitioning matrix `P_B` for Table II Code 2 (`3_7_uni_ini`). -/
@[expose] def code3_7_uni_iniPartB := partOfIntMatrix 2 2 code3_7_uni_iniIntB
/-- Decoded 2D partitioning matrix `P_A` for Table II Code 3 (`3_7_gd_opt`). -/
@[expose] def code3_7_gd_optPartA := partOfIntMatrix 2 2 code3_7_gd_optIntA
/-- Decoded 2D partitioning matrix `P_B` for Table II Code 3 (`3_7_gd_opt`). -/
@[expose] def code3_7_gd_optPartB := partOfIntMatrix 2 2 code3_7_gd_optIntB
/-- Decoded 2D partitioning matrix `P_A` for Table II Code 4 (`3_7_gd_ini`). -/
@[expose] def code3_7_gd_iniPartA := partOfIntMatrix 2 2 code3_7_gd_iniIntA
/-- Decoded 2D partitioning matrix `P_B` for Table II Code 4 (`3_7_gd_ini`). -/
@[expose] def code3_7_gd_iniPartB := partOfIntMatrix 2 2 code3_7_gd_iniIntB
/-- Decoded 2D partitioning matrix `P_A` for Table II Code 5 (`3_7_gd_m1`). -/
@[expose] def code3_7_gd_m1PartA := partOfIntMatrix 1 1 code3_7_gd_m1IntA
/-- Decoded 2D partitioning matrix `P_B` for Table II Code 5 (`3_7_gd_m1`). -/
@[expose] def code3_7_gd_m1PartB := partOfIntMatrix 1 1 code3_7_gd_m1IntB
/-- Decoded 2D partitioning matrix `P_A` for Table II Code 6 (`3_7_gd_m12`). -/
@[expose] def code3_7_gd_m12PartA := partOfIntMatrix 1 2 code3_7_gd_m12IntA
/-- Decoded 2D partitioning matrix `P_B` for Table II Code 6 (`3_7_gd_m12`). -/
@[expose] def code3_7_gd_m12PartB := partOfIntMatrix 1 2 code3_7_gd_m12IntB
/-- Decoded 2D partitioning matrix `P_A` for Table II Code 7 (`3_7_gd_m3`). -/
@[expose] def code3_7_gd_m3PartA := partOfIntMatrix 3 3 code3_7_gd_m3IntA
/-- Decoded 2D partitioning matrix `P_B` for Table II Code 7 (`3_7_gd_m3`). -/
@[expose] def code3_7_gd_m3PartB := partOfIntMatrix 3 3 code3_7_gd_m3IntB

/-- Every integer entry across all 14 matrix pairs lies strictly in `{0, ..., (m₁+1)*(m₂+1)-1}`. -/
theorem all_constructions_entries_in_range :
    (∀ i j, code3_8_uni_optIntA i j < 9 ∧ code3_8_uni_optIntB i j < 9) ∧
    (∀ i j, code3_8_uni_iniIntA i j < 9 ∧ code3_8_uni_iniIntB i j < 9) ∧
    (∀ i j, code3_8_gd_optIntA i j < 9 ∧ code3_8_gd_optIntB i j < 9) ∧
    (∀ i j, code3_8_gd_iniIntA i j < 9 ∧ code3_8_gd_iniIntB i j < 9) ∧
    (∀ i j, code3_8_gd_m1IntA i j < 4 ∧ code3_8_gd_m1IntB i j < 4) ∧
    (∀ i j, code3_8_gd_m12IntA i j < 6 ∧ code3_8_gd_m12IntB i j < 6) ∧
    (∀ i j, code3_8_gd_m3IntA i j < 16 ∧ code3_8_gd_m3IntB i j < 16) ∧
    (∀ i j, code3_7_uni_optIntA i j < 9 ∧ code3_7_uni_optIntB i j < 9) ∧
    (∀ i j, code3_7_uni_iniIntA i j < 9 ∧ code3_7_uni_iniIntB i j < 9) ∧
    (∀ i j, code3_7_gd_optIntA i j < 9 ∧ code3_7_gd_optIntB i j < 9) ∧
    (∀ i j, code3_7_gd_iniIntA i j < 9 ∧ code3_7_gd_iniIntB i j < 9) ∧
    (∀ i j, code3_7_gd_m1IntA i j < 4 ∧ code3_7_gd_m1IntB i j < 4) ∧
    (∀ i j, code3_7_gd_m12IntA i j < 6 ∧ code3_7_gd_m12IntB i j < 6) ∧
    (∀ i j, code3_7_gd_m3IntA i j < 16 ∧ code3_7_gd_m3IntB i j < 16) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro i j; fin_cases i <;> fin_cases j <;> decide)

end CodeMatrices

/-! ### Tail-Recursive Evaluators and Pairwise Cycle-Count Bridges -/

section FastEvaluatorBridges

/-- Tail-recursive integer summation `acc + ∑_{j=0}^{k-1} f (i + j)` for kernel reduction. -/
@[expose] def sumLoopAcc : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, i, f, acc => sumLoopAcc k (i + 1) f (acc + f i)

private theorem sumLoopAcc_eq (k i : ℕ) (f : ℕ → ℕ) (acc : ℕ) :
    sumLoopAcc k i f acc = acc + sumLoop k i f := by
  induction k generalizing i acc with
  | zero => simp [sumLoopAcc, sumLoop_zero]
  | succ k ih =>
    simp only [sumLoopAcc, sumLoop_succ, ih, Nat.add_assoc]

private theorem sumLoop_eq_finset_sum (n : ℕ) (f : ℕ → ℕ) :
    sumLoop n 0 f = ∑ k ∈ Finset.range n, f k := by
  have h : ∀ k i, sumLoop k i f = ∑ j ∈ Finset.range k, f (i + j) := by
    intro k
    induction k with
    | zero => intro i; simp [sumLoop_zero]
    | succ k ih =>
      intro i
      rw [sumLoop_succ, ih (i + 1), Finset.sum_range_succ']
      simp [Nat.add_comm, Nat.add_left_comm]
  simpa using h n 0

/-- Tail-recursive zero-alternating-sum 2-row edge-simple 8-cycle count modulo `(10, 10)`. -/
@[expose] def c8Pat1CountAcc (m₁ m₂ n : ℕ) (ra rb : List (ℕ × ℕ)) (acc : ℕ) : ℕ :=
  sumLoopAcc n 0 (fun c₀ ↦
    let d00 := ra.getD c₀ (0, 0); let d30 := rb.getD c₀ (0, 0)
    sumLoopAcc n 0 (fun c₁ ↦ if !(c₀ < c₁) then 0 else
      let d01 := ra.getD c₁ (0, 0); let d11 := rb.getD c₁ (0, 0)
      sumLoopAcc n 0 (fun c₂ ↦ if !(c₀ < c₂ && c₂ != c₁) then 0 else
        let d12 := rb.getD c₂ (0, 0); let d02 := ra.getD c₂ (0, 0)
        sumLoopAcc n 0 (fun c₃ ↦ if !(c₀ < c₃ && c₃ != c₁ && c₃ != c₂) then 0 else
          let d03 := ra.getD c₃ (0, 0); let d33 := rb.getD c₃ (0, 0)
          let s1 := d00.1 + d11.1 + d02.1 + d33.1 + 10 * (m₁ + 1) - (d01.1 + d12.1 + d03.1 + d30.1)
          let s2 := d00.2 + d11.2 + d02.2 + d33.2 + 10 * (m₂ + 1) - (d01.2 + d12.2 + d03.2 + d30.2)
          if s1 % 10 == 0 && s2 % 10 == 0 then 1 else 0) 0) 0) 0) acc

private theorem c8Pat1CountAcc_eq (m₁ m₂ n : ℕ) (ra rb : List (ℕ × ℕ)) (acc : ℕ) :
    c8Pat1CountAcc m₁ m₂ n ra rb acc = acc + c8Pat1Count m₁ m₂ n ra rb := by
  simp only [c8Pat1CountAcc, c8Pat1Count_def, sumLoopAcc_eq, Nat.zero_add]

/-- Tail-recursive zero-alternating-sum 3-row edge-simple 8-cycle count modulo `(10, 10)`. -/
@[expose] def c8Pat2CountAcc (m₁ m₂ n : ℕ) (ra rb rc : List (ℕ × ℕ)) (acc : ℕ) : ℕ :=
  sumLoopAcc n 0 (fun c₀ ↦
    let d00 := ra.getD c₀ (0, 0); let d30 := rc.getD c₀ (0, 0)
    sumLoopAcc n 0 (fun c₃ ↦ if !(c₀ < c₃) then 0 else
      let d03 := ra.getD c₃ (0, 0); let d33 := rc.getD c₃ (0, 0)
      sumLoopAcc n 0 (fun c₁ ↦ if !(c₁ != c₀ && c₁ != c₃) then 0 else
        let d01 := ra.getD c₁ (0, 0); let d11 := rb.getD c₁ (0, 0)
        sumLoopAcc n 0 (fun c₂ ↦ if !(c₂ != c₀ && c₂ != c₃ && c₂ != c₁) then 0 else
          let d12 := rb.getD c₂ (0, 0); let d02 := ra.getD c₂ (0, 0)
          let s1 := d00.1 + d11.1 + d02.1 + d33.1 + 10 * (m₁ + 1) - (d01.1 + d12.1 + d03.1 + d30.1)
          let s2 := d00.2 + d11.2 + d02.2 + d33.2 + 10 * (m₂ + 1) - (d01.2 + d12.2 + d03.2 + d30.2)
          if s1 % 10 == 0 && s2 % 10 == 0 then 1 else 0) 0) 0) 0) acc

private theorem c8Pat2CountAcc_eq (m₁ m₂ n : ℕ) (ra rb rc : List (ℕ × ℕ)) (acc : ℕ) :
    c8Pat2CountAcc m₁ m₂ n ra rb rc acc = acc + c8Pat2Count m₁ m₂ n ra rb rc := by
  simp only [c8Pat2CountAcc, c8Pat2Count_def, sumLoopAcc_eq, Nat.zero_add]

/-- Fast accumulated zero-alternating-sum edge-simple 8-cycle count modulo `(10, 10)`. -/
@[expose] def c8LoopCountFast (m₁ m₂ n : ℕ) (r0 r1 r2 : List (ℕ × ℕ)) : ℕ :=
  let a1 := c8Pat1CountAcc m₁ m₂ n r0 r1 0
  let a2 := c8Pat1CountAcc m₁ m₂ n r0 r2 a1
  let a3 := c8Pat1CountAcc m₁ m₂ n r1 r2 a2
  let a4 := c8Pat2CountAcc m₁ m₂ n r0 r1 r2 a3
  let a5 := c8Pat2CountAcc m₁ m₂ n r1 r0 r2 a4
  c8Pat2CountAcc m₁ m₂ n r2 r0 r1 a5

private theorem c8LoopCountFast_eq (m₁ m₂ n : ℕ) (r0 r1 r2 : List (ℕ × ℕ)) :
    c8LoopCountFast m₁ m₂ n r0 r1 r2 = c8LoopCount m₁ m₂ n r0 r1 r2 := by
  simp only [c8LoopCountFast, c8LoopCount_def, c8Pat1CountAcc_eq, c8Pat2CountAcc_eq, Nat.zero_add,
    Nat.add_assoc]

/-- Tail-recursive multiplicity counter for `(a, b)` in a list of integer pairs. -/
@[expose] def countPairAcc : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ
  | [], _, _, acc => acc
  | x :: xs, a, b, acc =>
    countPairAcc xs a b (if x.1 == a && x.2 == b then acc + 1 else acc)

private theorem countPairAcc_eq (l : List (ℕ × ℕ)) (a b acc : ℕ) :
    countPairAcc l a b acc = acc + l.count (a, b) := by
  induction l generalizing acc with
  | nil => simp [countPairAcc]
  | cons x xs ih =>
    simp only [countPairAcc, List.count_cons, ih]
    by_cases h : x = (a, b)
    · subst h; simp [Nat.add_assoc, Nat.add_comm]
    · have hne : (x.1 == a && x.2 == b) = false := by
        cases hx1 : (x.1 == a) <;> cases hx2 : (x.2 == b) <;> simp_all [Prod.ext_iff]
      simp [hne, h]

/-- Bucketed modulo-`(10, 10)` `(4, 4)`-pair count `∑_{a,b<10} cA(a,b) * (cB(a,b) + cB(-a,-b))`. -/
@[expose] def s44Bucketed (lA lB : List (ℕ × ℕ)) : ℕ :=
  sumLoopAcc 10 0 (fun a ↦
    sumLoopAcc 10 0 (fun b ↦
      let cA := countPairAcc lA a b 0
      if cA == 0 then 0 else
      cA * (countPairAcc lB a b 0 + countPairAcc lB ((10 - a) % 10) ((10 - b) % 10) 0)) 0) 0

/-- Equivalence between `s44Bucketed` and `s44Fast` when all entries of `lA` lie in `[0, 10)^2`. -/
theorem s44Bucketed_eq (lA lB : List (ℕ × ℕ))
    (hlA : ∀ x ∈ lA, x.1 < 10 ∧ x.2 < 10) :
    s44Bucketed lA lB = s44Fast lA lB := by
  let w : ℕ × ℕ → ℕ := fun p ↦ lB.count p + lB.count ((10 - p.1) % 10, (10 - p.2) % 10)
  have hrew : s44Bucketed lA lB =
      ∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10, lA.count (a, b) * w (a, b) := by
    simp only [s44Bucketed, sumLoopAcc_eq, Nat.zero_add, sumLoop_eq_finset_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [countPairAcc_eq, Nat.zero_add, w]
    cases h : (lA.count (a, b) == 0)
    · rfl
    · have hc0 : lA.count (a, b) = 0 := by simpa using h
      simp [hc0]
  rw [hrew, s44Fast_def]
  clear hrew
  induction lA with
  | nil => simp
  | cons x xs ih =>
    have hx := hlA x (by simp)
    have hxs : ∀ y ∈ xs, y.1 < 10 ∧ y.2 < 10 := fun y hy ↦ hlA y (by simp [hy])
    simp only [List.map_cons, List.sum_cons, List.count_cons, ← ih hxs]
    have hstep : (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10,
        (xs.count (a, b) + if (x == (a, b)) = true then 1 else 0) * w (a, b)) =
        (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10,
          if (a, b) = x then w (a, b) else 0) +
        (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10, xs.count (a, b) * w (a, b)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases heq : (a, b) = x
      · subst heq; simp [add_mul, add_comm]
      · have hbeq : (x == (a, b)) = false := by
          simp [Ne.symm heq]
        simp [heq, hbeq]
    have hsingle : (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10,
        if (a, b) = x then w (a, b) else 0) = w x := by
      rw [Finset.sum_eq_single x.1]
      · rw [Finset.sum_eq_single x.2]
        · simp
        · intro b _ hb
          have hne : (x.1, b) ≠ x := fun h ↦ hb (congrArg Prod.snd h)
          simp [hne]
        · intro hm; exact absurd (Finset.mem_range.mpr hx.2) hm
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hne : (a, b) ≠ x := fun h ↦ ha (congrArg Prod.fst h)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_range.mpr hx.1) hm
    rw [hstep, hsingle]

/-- Every entry produced by `c4RowList` lies strictly in `[0, 10) × [0, 10)`. -/
theorem c4RowList_lt_ten (n m₁ m₂ : ℕ) (r0 r1 r2 : List (ℕ × ℕ)) :
    ∀ x ∈ c4RowList n m₁ m₂ r0 r1 r2, x.1 < 10 ∧ x.2 < 10 := by
  intro x hx
  simp only [c4RowList_def, List.mem_flatMap, List.mem_map] at hx
  rcases hx with ⟨_, _, _, _, _, _, rfl⟩
  exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

/-- Lift pure-`Nat` kernel evaluations (`N_4, N_6, N_8, s_{44}`) to `lemma2N6`, `lemma2N8Repaired`,
and `lemma2N8Literal`. -/
theorem eval_pair_counts {n m₁ m₂ : ℕ}
    (MA MB : Matrix (Fin 3) (Fin n) ℕ)
    (PA PB : Matrix (Fin 3) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (hPA : PA = partOfIntMatrix m₁ m₂ MA)
    (hPB : PB = partOfIntMatrix m₁ m₂ MB)
    (n4A n4B n6A n6B n8A n8B s44 : ℕ)
    (h4A : (c4RowList n m₁ m₂ (decodeRow m₁ m₂ MA 0) (decodeRow m₁ m₂ MA 1)
      (decodeRow m₁ m₂ MA 2)).count (0, 0) = n4A)
    (h4B : (c4RowList n m₁ m₂ (decodeRow m₁ m₂ MB 0) (decodeRow m₁ m₂ MB 1)
      (decodeRow m₁ m₂ MB 2)).count (0, 0) = n4B)
    (h6A : c6LoopCount m₁ m₂ n (decodeRow m₁ m₂ MA 0) (decodeRow m₁ m₂ MA 1)
      (decodeRow m₁ m₂ MA 2) = n6A)
    (h6B : c6LoopCount m₁ m₂ n (decodeRow m₁ m₂ MB 0) (decodeRow m₁ m₂ MB 1)
      (decodeRow m₁ m₂ MB 2) = n6B)
    (h8A : c8LoopCountFast m₁ m₂ n (decodeRow m₁ m₂ MA 0) (decodeRow m₁ m₂ MA 1)
      (decodeRow m₁ m₂ MA 2) = n8A)
    (h8B : c8LoopCountFast m₁ m₂ n (decodeRow m₁ m₂ MB 0) (decodeRow m₁ m₂ MB 1)
      (decodeRow m₁ m₂ MB 2) = n8B)
    (hs44 : s44Bucketed
      (c4RowList n m₁ m₂ (decodeRow m₁ m₂ MA 0) (decodeRow m₁ m₂ MA 1)
        (decodeRow m₁ m₂ MA 2))
      (c4RowList n m₁ m₂ (decodeRow m₁ m₂ MB 0) (decodeRow m₁ m₂ MB 1)
        (decodeRow m₁ m₂ MB 2)) = s44) :
    let C4 := allOnesC4Set n
    let C6 := allOnesC6Set n
    let C8 := allOnesC8ESSet n
    (countAltModZero C4 10 10 PA = n4A ∧ countAltModZero C4 10 10 PB = n4B) ∧
    (countAltModZero C6 10 10 PA = n6A ∧ countAltModZero C6 10 10 PB = n6B) ∧
    (countAltModZero C8 10 10 PA = n8A ∧ countAltModZero C8 10 10 PB = n8B) ∧
    lemma2N6 C6 C6 10 10 PA PB = (n6A + n6B) * (n + 3) ∧
    lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 PA PB =
      (n8A + n8B) * (n + 3) + 30 * (n6A + n6B) * (3 * n) + 124 * s44 ∧
    lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 PA PB =
      (n8A + n8B) * (n + 3) + 30 * (n6A + n6B) * (3 * n) + 124 * (2 * s44 - 2 * n4A * n4B) := by
  intro C4 C6 C8
  subst hPA hPB
  have hc4A : countAltModZero C4 10 10 (partOfIntMatrix m₁ m₂ MA) = n4A := by
    rw [countAltModZero_c4_eq_rowList]; exact h4A
  have hc4B : countAltModZero C4 10 10 (partOfIntMatrix m₁ m₂ MB) = n4B := by
    rw [countAltModZero_c4_eq_rowList]; exact h4B
  have hc6A : countAltModZero C6 10 10 (partOfIntMatrix m₁ m₂ MA) = n6A := by
    rw [countAltModZero_c6_eq_loop]; exact h6A
  have hc6B : countAltModZero C6 10 10 (partOfIntMatrix m₁ m₂ MB) = n6B := by
    rw [countAltModZero_c6_eq_loop]; exact h6B
  have hc8A : countAltModZero C8 10 10 (partOfIntMatrix m₁ m₂ MA) = n8A := by
    rw [countAltModZero_c8_eq_loop, ← c8LoopCountFast_eq]; exact h8A
  have hc8B : countAltModZero C8 10 10 (partOfIntMatrix m₁ m₂ MB) = n8B := by
    rw [countAltModZero_c8_eq_loop, ← c8LoopCountFast_eq]; exact h8B
  have hsum44 : (∑ v : ZMod 10 × ZMod 10,
      countAltModVal C4 10 10 (partOfIntMatrix m₁ m₂ MA) v *
        (countAltModVal C4 10 10 (partOfIntMatrix m₁ m₂ MB) v +
         countAltModVal C4 10 10 (partOfIntMatrix m₁ m₂ MB) (-v))) = s44 := by
    rw [s44_c4_eq_rowList, ← s44Bucketed_eq _ _ (c4RowList_lt_ten _ _ _ _ _ _)]; exact hs44
  have hn6 : lemma2N6 C6 C6 10 10 (partOfIntMatrix m₁ m₂ MA) (partOfIntMatrix m₁ m₂ MB) =
      (n6A + n6B) * (n + 3) := by
    rw [lemma2N6_def, hc6A, hc6B]; ring
  have hn8rep : lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10
      (partOfIntMatrix m₁ m₂ MA) (partOfIntMatrix m₁ m₂ MB) =
      (n8A + n8B) * (n + 3) + 30 * (n6A + n6B) * (3 * n) + 124 * s44 := by
    rw [lemma2N8Repaired_def, hc8A, hc8B, hc6A, hc6B, numEdges_allOnes, hsum44]; ring
  have hlit_rel := lemma2N8Literal_add_eq_repaired C4 C6 C8 C4 C6 C8 10 10
    (partOfIntMatrix m₁ m₂ MA) (partOfIntMatrix m₁ m₂ MB)
  have hv0A : countAltModVal C4 10 10 (partOfIntMatrix m₁ m₂ MA) (0, 0) = n4A := by
    rw [countAltModVal_def, ← countAltModZero_def]; exact hc4A
  have hv0B : countAltModVal C4 10 10 (partOfIntMatrix m₁ m₂ MB) (0, 0) = n4B := by
    rw [countAltModVal_def, ← countAltModZero_def]; exact hc4B
  have hn4le : 2 * n4A * n4B ≤ 2 * s44 := by
    have h0 : n4A * (n4B + n4B) ≤ s44 := by
      have := Finset.single_le_sum (f := fun v : ZMod 10 × ZMod 10 ↦
        countAltModVal C4 10 10 (partOfIntMatrix m₁ m₂ MA) v *
          (countAltModVal C4 10 10 (partOfIntMatrix m₁ m₂ MB) v +
           countAltModVal C4 10 10 (partOfIntMatrix m₁ m₂ MB) (-v)))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ((0 : ZMod 10), (0 : ZMod 10)))
      simp only [Prod.neg_mk, neg_zero, hv0A, hv0B] at this
      linarith
    linarith
  have hn8lit : lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10
      (partOfIntMatrix m₁ m₂ MA) (partOfIntMatrix m₁ m₂ MB) =
      (n8A + n8B) * (n + 3) + 30 * (n6A + n6B) * (3 * n) + 124 * (2 * s44 - 2 * n4A * n4B) := by
    rw [hv0A, hv0B, hsum44, hn8rep] at hlit_rel
    zify [hn4le] at hlit_rel ⊢
    linarith
  exact ⟨⟨hc4A, hc4B⟩, ⟨hc6A, hc6B⟩, ⟨hc8A, hc8B⟩, hn6, hn8rep, hn8lit⟩

/-- Lower-bound impossibility for `N_8` from `s_{44}` alone when `n_{4,0,0}^A = 0` and
`printed < 124 * s_{44}`. -/
theorem n8_lower_bound_of_s44 {n m₁ m₂ : ℕ}
    (MA MB : Matrix (Fin 3) (Fin n) ℕ)
    (PA PB : Matrix (Fin 3) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (hPA : PA = partOfIntMatrix m₁ m₂ MA) (hPB : PB = partOfIntMatrix m₁ m₂ MB)
    (s printed : ℕ)
    (hs : s44Bucketed
      (c4RowList n m₁ m₂ (decodeRow m₁ m₂ MA 0) (decodeRow m₁ m₂ MA 1)
        (decodeRow m₁ m₂ MA 2))
      (c4RowList n m₁ m₂ (decodeRow m₁ m₂ MB 0) (decodeRow m₁ m₂ MB 1)
        (decodeRow m₁ m₂ MB 2)) = s)
    (hn4A : (c4RowList n m₁ m₂ (decodeRow m₁ m₂ MA 0) (decodeRow m₁ m₂ MA 1)
      (decodeRow m₁ m₂ MA 2)).count (0, 0) = 0)
    (hlt : printed < 124 * s) :
    ∀ C6A C8A C6B C8B,
      124 * s ≤ lemma2N8Repaired (allOnesC4Set n) C6A C8A (allOnesC4Set n) C6B C8B 10 10 PA PB ∧
      248 * s ≤ lemma2N8Literal (allOnesC4Set n) C6A C8A (allOnesC4Set n) C6B C8B 10 10 PA PB ∧
      printed < lemma2N8Repaired (allOnesC4Set n) C6A C8A (allOnesC4Set n) C6B C8B 10 10 PA PB ∧
      printed < lemma2N8Literal (allOnesC4Set n) C6A C8A (allOnesC4Set n) C6B C8B 10 10 PA PB ∧
      lemma2N8Repaired (allOnesC4Set n) C6A C8A (allOnesC4Set n) C6B C8B 10 10 PA PB ≠ printed ∧
      lemma2N8Literal (allOnesC4Set n) C6A C8A (allOnesC4Set n) C6B C8B 10 10 PA PB ≠
        printed := by
  subst hPA hPB
  intro C6A C8A C6B C8B
  have hsum : (∑ v : ZMod 10 × ZMod 10,
      countAltModVal (allOnesC4Set n) 10 10 (partOfIntMatrix m₁ m₂ MA) v *
        (countAltModVal (allOnesC4Set n) 10 10 (partOfIntMatrix m₁ m₂ MB) v +
         countAltModVal (allOnesC4Set n) 10 10 (partOfIntMatrix m₁ m₂ MB) (-v))) = s := by
    rw [s44_c4_eq_rowList, ← s44Bucketed_eq _ _ (c4RowList_lt_ten _ _ _ _ _ _)]; exact hs
  have h0 : countAltModVal (allOnesC4Set n) 10 10 (partOfIntMatrix m₁ m₂ MA) (0, 0) = 0 := by
    rw [countAltModVal_def, ← countAltModZero_def, countAltModZero_c4_eq_rowList]; exact hn4A
  have hrep : 124 * s ≤ lemma2N8Repaired (allOnesC4Set n) C6A C8A (allOnesC4Set n) C6B C8B 10 10
      (partOfIntMatrix m₁ m₂ MA) (partOfIntMatrix m₁ m₂ MB) := by
    rw [lemma2N8Repaired_def, hsum]; omega
  have hlit : 248 * s ≤ lemma2N8Literal (allOnesC4Set n) C6A C8A (allOnesC4Set n) C6B C8B 10 10
      (partOfIntMatrix m₁ m₂ MA) (partOfIntMatrix m₁ m₂ MB) := by
    have hrel := lemma2N8Literal_add_eq_repaired (allOnesC4Set n) C6A C8A (allOnesC4Set n)
      C6B C8B 10 10 (partOfIntMatrix m₁ m₂ MA) (partOfIntMatrix m₁ m₂ MB)
    rw [h0, hsum] at hrel; omega
  exact ⟨hrep, hlit, by omega, by omega, by omega, by omega⟩

end FastEvaluatorBridges

end Papers.arxiv_2305_00137
