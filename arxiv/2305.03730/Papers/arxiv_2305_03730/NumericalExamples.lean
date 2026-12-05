module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaan Übi, Evald Übi, "A version of the
   simplex method for solving linear systems of inequalities and linear programming problems",
   arXiv:2305.03730 (v1), https://arxiv.org/abs/2305.03730. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03730.DualFeasibility

/-!
# Numerical Examples and Scaling Remark for the Auxiliary Dual Simplex Method

Formalization of Section 3 (`main.tex:100-265`), including Example 3.1 (Tables 1–4), Remark 3.1,
and Example 3.2 (Tables 5–8), of Jaan Übi and Evald Übi, *A version of the simplex method for
solving linear systems of inequalities and linear programming problems* (`arXiv:2305.03730v1`).

## Main declarations

- `allTableauCols`: canonical left-to-right column ordering for lexicographic pivot-row selection.
- `ex31A`, `ex31b`, `ex31Table1`, `ex31Table2`, `ex31Table3`, `ex31Table4`, `ex31Sol`,
  `ex31Table1_lexMinPivot`, `ex31Table2_lexMinPivot`, `ex31Table3_lexMinPivot`: coefficient data,
  exact rational simplex tableaux (Tables 1–4), lexicographic leaving-row verifications,
  intermediate extracted primal candidates, and feasible solution `x = (0, 1, 0)ᵀ` for Example 3.1.
- `ex32A`, `ex32b`, `ex32c`, `ex32Table5`, `ex32Table6`, `ex32Table7`, `ex32Table8`, `ex32Sol`,
  `ex32Table5_lexMinPivot`, `ex32Table6_lexMinPivot`, `ex32Table7_lexMinPivot`,
  `exists_other_isIneqPrimalOptimal_ex32`: data, exact rational simplex tableaux (Tables 5–8),
  lexicographic leaving-row verifications, optimal solution `x* = (0, 2, 0, 2)ᵀ` with objective
  value `18`, and non-uniqueness (`x = (0, 4, 6, 2)ᵀ`) for the Gass–Vinjamuri cycling linear
  program in Example 3.2.
- `ex32ScaledA`, `isIneqPrimalFeasible_ex32Scaled_iff`, `isIneqPrimalOptimal_ex32Scaled_iff`,
  `ex32Scaled_support_two_le`, `not_isIneqPrimalFeasible_one_pivot_ex32Scaled`: literal analysis
  of Remark 3.1 on Example 3.2 showing that scaling the second inequality by `3` preserves
  feasibility and optimality while every feasible point has support size at least `2`, so no single
  pivot from the initial tableau yields a feasible extracted primal vector.
- `ex31ScaledA`, `ex31Scaledb`, `isIneqPrimalFeasible_ex31Scaled_iff`,
  `ex31Scaled_one_pivot_isBasicTableau`, `ex31Scaled_one_pivot_wRow_nonpos`,
  `ex31Scaled_one_pivot_extractedPrimal`, `isIneqPrimalFeasible_ex31Sol_of_one_pivot`: sharp repair
  of Remark 3.1 applied to Example 3.1, showing that multiplying the second inequality `x₂ ≥ 1` by
  `3` solves Example 3.1 in a single pivot step on constraint row `2` (0-indexed row `1`) and
  column `2` (`.inl 1`).

## Source correspondence

- `main.tex`, Section 3 (`main.tex:100-265`):
  - Example 3.1 and Tables 1–4 (`main.tex:103-184`), including lexicographic leaving-row selection
    (`main.tex:183`).
  - Remark 3.1 (`main.tex:185-186`).
  - Example 3.2 and Tables 5–8 (`main.tex:189-265`), including non-uniqueness of optimal solutions
    (`main.tex:264`).

## Formalization notes

- In Example 3.2 (`main.tex:203-259`), Tables 5–8 display rounded decimal approximations
  (`-0,33`, `0,33`, `-0,67`, `0,037`, `-0,074`, `0,148`, `0,11`, `0,111`) for exact rational
  entries (`-1/3`, `1/3`, `-2/3`, `1/27`, `-2/27`, `4/27`, `1/9`, `1/9`).
- In Remark 3.1 (`main.tex:185-186`), the literal claim that multiplying the second inequality of
  Example 3.2 by `3` solves the problem in one step does not hold: every feasible vector `x` has
  at least two nonzero entries (`ex32Scaled_support_two_le`), whereas a single pivot from
  `initialTableau ex32ScaledA ex32b` alters at most one `s`-column entry of `wRow` and hence
  produces an extracted primal vector with at most one nonzero coordinate
  (`not_isIneqPrimalFeasible_one_pivot_ex32Scaled`). Since Remark 3.1 immediately follows
  Example 3.1, "problem 3.2" is a typographical reference to Example 3.1: scaling the second
  inequality of Example 3.1 by `3` indeed solves Example 3.1 in one pivot step
  (`ex31Scaled_one_pivot_isBasicTableau`, `ex31Scaled_one_pivot_wRow_nonpos`,
  `ex31Scaled_one_pivot_extractedPrimal`).
-/

public section

namespace Papers.arxiv_2305_03730

open scoped Matrix

/-- Canonical left-to-right column ordering `[.inl 0, …, .inl (m - 1), .inr 0, …, .inr (n - 1)]`
for simplex tableaux with `m` constraint columns and `n` slack columns. -/
def allTableauCols (m n : ℕ) : List (Fin m ⊕ Fin n) :=
  (List.finRange m).map Sum.inl ++ (List.finRange n).map Sum.inr

lemma allTableauCols_def (m n : ℕ) :
    allTableauCols m n = (List.finRange m).map Sum.inl ++ (List.finRange n).map Sum.inr := by
  rw [allTableauCols]

/-! ### Example 3.1: Linear system of inequalities (Tables 1–4) -/

section Example31

/-- Constraint matrix `A` for Example 3.1:
`x₁ + 3x₂ ≥ 2`, `x₂ ≥ 1`, `-x₁ + x₃ ≥ -2`. -/
def ex31A : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦ (![ ![1, 3, 0], ![0, 1, 0], ![-1, 0, 1] ] : Fin 3 → Fin 3 → ℚ) i j

/-- Right-hand side vector `b = (2, 1, -2)ᵀ` for Example 3.1. -/
def ex31b : Fin 3 → ℚ := ![2, 1, -2]

/-- Table 1 (`main.tex:116-126`): initial simplex tableau for Example 3.1. -/
def ex31Table1 : SimplexTableau (Fin 3) (Fin 3) ℚ where
  wRow := Sum.elim ![2, 1, -2] ![0, 0, 0]
  mat := Matrix.of fun j ↦ Sum.elim
    ((![ ![1, 0, -1], ![3, 1, 0], ![0, 0, 1] ] : Fin 3 → Fin 3 → ℚ) j)
    ((![ ![1, 0, 0], ![0, 1, 0], ![0, 0, 1] ] : Fin 3 → Fin 3 → ℚ) j)

/-- Table 2 (`main.tex:133-145`): tableau after pivoting on row `0`, column `1` (`.inl 0`). -/
def ex31Table2 : SimplexTableau (Fin 3) (Fin 3) ℚ where
  wRow := Sum.elim ![0, 1, 0] ![-2, 0, 0]
  mat := Matrix.of fun j ↦ Sum.elim
    ((![ ![1, 0, -1], ![0, 1, 3], ![0, 0, 1] ] : Fin 3 → Fin 3 → ℚ) j)
    ((![ ![1, 0, 0], ![-3, 1, 0], ![0, 0, 1] ] : Fin 3 → Fin 3 → ℚ) j)

/-- Table 3 (`main.tex:152-164`): tableau after pivoting on row `1`, column `2` (`.inl 1`). -/
def ex31Table3 : SimplexTableau (Fin 3) (Fin 3) ℚ where
  wRow := Sum.elim ![0, 0, -3] ![1, -1, 0]
  mat := Matrix.of fun j ↦ Sum.elim
    ((![ ![1, 0, -1], ![0, 1, 3], ![0, 0, 1] ] : Fin 3 → Fin 3 → ℚ) j)
    ((![ ![1, 0, 0], ![-3, 1, 0], ![0, 0, 1] ] : Fin 3 → Fin 3 → ℚ) j)

/-- Table 4 (`main.tex:171-181`): final tableau after pivoting on row `0`, column `4` (`.inr 0`). -/
def ex31Table4 : SimplexTableau (Fin 3) (Fin 3) ℚ where
  wRow := Sum.elim ![-1, 0, -2] ![0, -1, 0]
  mat := Matrix.of fun j ↦ Sum.elim
    ((![ ![1, 0, -1], ![3, 1, 0], ![0, 0, 1] ] : Fin 3 → Fin 3 → ℚ) j)
    ((![ ![1, 0, 0], ![0, 1, 0], ![0, 0, 1] ] : Fin 3 → Fin 3 → ℚ) j)

/-- Table 1 coincides with `initialTableau ex31A ex31b`. -/
theorem ex31Table1_eq_initialTableau : ex31Table1 = initialTableau ex31A ex31b := by
  ext col
  · rw [initialTableau_wRow_apply]
    fin_cases col <;> norm_num [ex31Table1, ex31b]
  · rename_i j
    rw [initialTableau_mat_apply]
    fin_cases j <;> fin_cases col <;> norm_num [ex31Table1, ex31A]

/-- The first pivot entry `ex31Table1.mat 0 (.inl 0) = 1` is nonzero. -/
theorem ex31Table1_pivot_ne_zero : ex31Table1.mat 0 (.inl 0) ≠ 0 := by
  norm_num [ex31Table1]

/-- Table 2 is obtained from Table 1 by pivoting on row `0` and column `1` (`.inl 0`). -/
theorem ex31Table2_eq_pivotStep : ex31Table2 = ex31Table1.pivotStep 0 (.inl 0) := by
  ext col
  · rw [SimplexTableau.pivotStep_wRow]
    fin_cases col <;> norm_num [ex31Table2, ex31Table1]
  · rename_i j
    rw [SimplexTableau.pivotStep_mat]
    fin_cases j <;> fin_cases col <;> norm_num [ex31Table2, ex31Table1]

/-- The second pivot entry `ex31Table2.mat 1 (.inl 1) = 1` is nonzero. -/
theorem ex31Table2_pivot_ne_zero : ex31Table2.mat 1 (.inl 1) ≠ 0 := by
  norm_num [ex31Table2]

/-- Table 3 is obtained from Table 2 by pivoting on row `1` and column `2` (`.inl 1`). -/
theorem ex31Table3_eq_pivotStep : ex31Table3 = ex31Table2.pivotStep 1 (.inl 1) := by
  ext col
  · rw [SimplexTableau.pivotStep_wRow]
    fin_cases col <;> norm_num [ex31Table3, ex31Table2]
  · rename_i j
    rw [SimplexTableau.pivotStep_mat]
    fin_cases j <;> fin_cases col <;> norm_num [ex31Table3, ex31Table2]

/-- The third pivot entry `ex31Table3.mat 0 (.inr 0) = 1` is nonzero. -/
theorem ex31Table3_pivot_ne_zero : ex31Table3.mat 0 (.inr 0) ≠ 0 := by
  norm_num [ex31Table3]

/-- Table 4 is obtained from Table 3 by pivoting on row `0` and column `4` (`.inr 0`). -/
theorem ex31Table4_eq_pivotStep : ex31Table4 = ex31Table3.pivotStep 0 (.inr 0) := by
  ext col
  · rw [SimplexTableau.pivotStep_wRow]
    fin_cases col <;> norm_num [ex31Table4, ex31Table3]
  · rename_i j
    rw [SimplexTableau.pivotStep_mat]
    fin_cases j <;> fin_cases col <;> norm_num [ex31Table4, ex31Table3]

/-- In Table 1, row `0` is the lexicographically minimal leaving row for pivot column `.inl 0`. -/
theorem ex31Table1_lexMinPivot :
    IsLexMinPivotRow ex31Table1 (allTableauCols 3 3) (.inl 0) 0 := by
  rw [isLexMinPivotRow_iff]
  refine ⟨by norm_num [ex31Table1], fun r' hr' hne ↦ ?_⟩
  fin_cases r'
  · exact absurd rfl hne
  · simp only [allTableauCols, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    norm_num [ex31Table1]
    exact List.Lex.rel (by norm_num)
  · norm_num [ex31Table1] at hr'

/-- In Table 2, row `1` is the lexicographically minimal leaving row for pivot column `.inl 1`. -/
theorem ex31Table2_lexMinPivot :
    IsLexMinPivotRow ex31Table2 (allTableauCols 3 3) (.inl 1) 1 := by
  rw [isLexMinPivotRow_iff]
  refine ⟨by norm_num [ex31Table2], fun r' hr' hne ↦ ?_⟩
  fin_cases r'
  · norm_num [ex31Table2] at hr'
  · exact absurd rfl hne
  · norm_num [ex31Table2] at hr'

/-- In Table 3, row `0` is the lexicographically minimal leaving row for pivot column `.inr 0`. -/
theorem ex31Table3_lexMinPivot :
    IsLexMinPivotRow ex31Table3 (allTableauCols 3 3) (.inr 0) 0 := by
  rw [isLexMinPivotRow_iff]
  refine ⟨by norm_num [ex31Table3], fun r' hr' hne ↦ ?_⟩
  fin_cases r'
  · exact absurd rfl hne
  · norm_num [ex31Table3] at hr'
  · norm_num [ex31Table3] at hr'

/-- Table 1 is a valid basic tableau with initial slack basis `Sum.inr`. -/
theorem isBasicTableau_ex31Table1 : IsBasicTableau ex31A ex31b ex31Table1 Sum.inr := by
  rw [ex31Table1_eq_initialTableau]
  exact isBasicTableau_initialTableau ex31A ex31b

/-- Table 2 is a valid basic tableau. -/
theorem isBasicTableau_ex31Table2 :
    IsBasicTableau ex31A ex31b ex31Table2 (Function.update Sum.inr 0 (.inl 0)) := by
  rw [ex31Table2_eq_pivotStep]
  exact isBasicTableau_ex31Table1.pivotStep ex31Table1_pivot_ne_zero

/-- Table 3 is a valid basic tableau. -/
theorem isBasicTableau_ex31Table3 :
    IsBasicTableau ex31A ex31b ex31Table3
      (Function.update (Function.update Sum.inr 0 (.inl 0)) 1 (.inl 1)) := by
  rw [ex31Table3_eq_pivotStep]
  exact isBasicTableau_ex31Table2.pivotStep ex31Table2_pivot_ne_zero

/-- Table 4 is a valid basic tableau. -/
theorem isBasicTableau_ex31Table4 :
    IsBasicTableau ex31A ex31b ex31Table4
      (Function.update (Function.update (Function.update Sum.inr 0 (.inl 0)) 1 (.inl 1))
        0 (.inr 0)) := by
  rw [ex31Table4_eq_pivotStep]
  exact isBasicTableau_ex31Table3.pivotStep ex31Table3_pivot_ne_zero

/-- Extracted primal vector from Table 1 is `(0, 0, 0)ᵀ`. -/
theorem ex31Table1_extractedPrimal : ex31Table1.extractedPrimal = ![0, 0, 0] := by
  ext j
  rw [SimplexTableau.extractedPrimal_def]
  fin_cases j <;> norm_num [ex31Table1]

/-- Extracted primal vector from Table 2 is `(2, 0, 0)ᵀ` (`x₁ = 2`). -/
theorem ex31Table2_extractedPrimal : ex31Table2.extractedPrimal = ![2, 0, 0] := by
  ext j
  rw [SimplexTableau.extractedPrimal_def]
  fin_cases j <;> norm_num [ex31Table2]

/-- Extracted primal vector from Table 3 is `(-1, 1, 0)ᵀ` (`x₁ = -1, x₂ = 1`). -/
theorem ex31Table3_extractedPrimal : ex31Table3.extractedPrimal = ![-1, 1, 0] := by
  ext j
  rw [SimplexTableau.extractedPrimal_def]
  fin_cases j <;> norm_num [ex31Table3]

/-- The intermediate extracted primal vector `(-1, 1, 0)ᵀ` from Table 3 is not feasible since
`x₁ = -1 < 0`. -/
theorem not_isIneqPrimalFeasible_ex31Table3 :
    ¬ LinearProgramming.IsIneqPrimalFeasible ex31A ex31b ex31Table3.extractedPrimal := by
  intro hfeas
  have hx0 := hfeas.nonneg 0
  rw [ex31Table3_extractedPrimal] at hx0
  norm_num at hx0

/-- Feasible solution `x = (0, 1, 0)ᵀ` found in Table 4 of Example 3.1. -/
def ex31Sol : Fin 3 → ℚ := ![0, 1, 0]

/-- Extracted primal vector from Table 4 equals `ex31Sol = (0, 1, 0)ᵀ`. -/
theorem ex31Table4_extractedPrimal : ex31Table4.extractedPrimal = ex31Sol := by
  ext j
  rw [SimplexTableau.extractedPrimal_def]
  fin_cases j <;> norm_num [ex31Table4, ex31Sol]

/-- `ex31Sol = (0, 1, 0)ᵀ` is a feasible solution to Example 3.1, certified by Table 4 via
`IsBasicTableau.isIneqPrimalFeasible_extractedPrimal_iff`. -/
theorem isIneqPrimalFeasible_ex31Sol :
    LinearProgramming.IsIneqPrimalFeasible ex31A ex31b ex31Sol := by
  rw [← ex31Table4_extractedPrimal,
    ← isBasicTableau_ex31Table4.isIneqPrimalFeasible_extractedPrimal_iff]
  intro col
  fin_cases col <;> norm_num [ex31Table4]

end Example31

/-! ### Example 3.2: Gass–Vinjamuri cycling linear program (Tables 5–8) -/

section Example32

/-- Constraint matrix `A` for Example 3.2:
`2x₁ + 9x₂ - x₃ - 9x₄ ≥ 0`, `-x₁/3 - x₂ + x₃/3 + 2x₄ ≥ 0`, `-2x₁ - 3x₂ + x₃ + 12x₄ ≥ 18`. -/
def ex32A : Matrix (Fin 3) (Fin 4) ℚ :=
  Matrix.of fun i j ↦
    (![ ![2, 9, -1, -9], ![-1 / 3, -1, 1 / 3, 2], ![-2, -3, 1, 12] ] : Fin 3 → Fin 4 → ℚ) i j

/-- Right-hand side vector `b = (0, 0, 18)ᵀ` for Example 3.2. -/
def ex32b : Fin 3 → ℚ := ![0, 0, 18]

/-- Objective cost vector `c = (-2, -3, 1, 12)ᵀ` for Example 3.2. -/
def ex32c : Fin 4 → ℚ := ![-2, -3, 1, 12]

/-- Table 5 (`main.tex:201-211`): initial simplex tableau for Example 3.2. -/
def ex32Table5 : SimplexTableau (Fin 3) (Fin 4) ℚ where
  wRow := Sum.elim ![0, 0, 18] ![0, 0, 0, 0]
  mat := Matrix.of fun j ↦ Sum.elim
    ((![ ![2, -1 / 3, -2], ![9, -1, -3], ![-1, 1 / 3, 1], ![-9, 2, 12] ] :
      Fin 4 → Fin 3 → ℚ) j)
    ((![ ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1] ] :
      Fin 4 → Fin 4 → ℚ) j)

/-- Table 6 (`main.tex:218-228`): exact rational tableau after pivoting on row `2`, column `3`
(`.inl 2`). -/
def ex32Table6 : SimplexTableau (Fin 3) (Fin 4) ℚ where
  wRow := Sum.elim ![18, -6, 0] ![0, 0, -18, 0]
  mat := Matrix.of fun j ↦ Sum.elim
    ((![ ![0, 1 / 3, 0], ![6, 0, 0], ![-1, 1 / 3, 1], ![3, -2, 0] ] :
      Fin 4 → Fin 3 → ℚ) j)
    ((![ ![1, 0, 2, 0], ![0, 1, 3, 0], ![0, 0, 1, 0], ![0, 0, -12, 1] ] :
      Fin 4 → Fin 4 → ℚ) j)

/-- Table 7 (`main.tex:235-245`): exact rational tableau after pivoting on row `3`, column `1`
(`.inl 0`). -/
def ex32Table7 : SimplexTableau (Fin 3) (Fin 4) ℚ where
  wRow := Sum.elim ![0, 6, 0] ![0, 0, 54, -6]
  mat := Matrix.of fun j ↦ Sum.elim
    ((![ ![0, 1 / 3, 0], ![0, 4, 0], ![0, -1 / 3, 1], ![1, -2 / 3, 0] ] :
      Fin 4 → Fin 3 → ℚ) j)
    ((![ ![1, 0, 2, 0], ![0, 1, 27, -2], ![0, 0, -3, 1 / 3], ![0, 0, -4, 1 / 3] ] :
      Fin 4 → Fin 4 → ℚ) j)

/-- Table 8 (`main.tex:252-262`): exact rational terminal tableau after pivoting on row `1`,
column `6` (`.inr 2`). -/
def ex32Table8 : SimplexTableau (Fin 3) (Fin 4) ℚ where
  wRow := Sum.elim ![0, -2, 0] ![0, -2, 0, -2]
  mat := Matrix.of fun j ↦ Sum.elim
    ((![ ![0, 1 / 27, 0], ![0, 4 / 27, 0], ![0, 1 / 9, 1], ![1, -2 / 27, 0] ] :
      Fin 4 → Fin 3 → ℚ) j)
    ((![ ![1, -2 / 27, 0, 4 / 27], ![0, 1 / 27, 1, -2 / 27],
      ![0, 1 / 9, 0, 1 / 9], ![0, 4 / 27, 0, 1 / 27] ] : Fin 4 → Fin 4 → ℚ) j)

/-- Table 5 coincides with `initialTableau ex32A ex32b`. -/
theorem ex32Table5_eq_initialTableau : ex32Table5 = initialTableau ex32A ex32b := by
  ext col
  · rw [initialTableau_wRow_apply]
    fin_cases col <;> norm_num [ex32Table5, ex32b]
  · rename_i j
    rw [initialTableau_mat_apply]
    fin_cases j <;> fin_cases col <;> norm_num [ex32Table5, ex32A]

/-- The first pivot entry `ex32Table5.mat 2 (.inl 2) = 1` is nonzero. -/
theorem ex32Table5_pivot_ne_zero : ex32Table5.mat 2 (.inl 2) ≠ 0 := by
  norm_num [ex32Table5]

/-- Table 6 is obtained from Table 5 by pivoting on row `2` and column `3` (`.inl 2`). -/
theorem ex32Table6_eq_pivotStep : ex32Table6 = ex32Table5.pivotStep 2 (.inl 2) := by
  ext col
  · rw [SimplexTableau.pivotStep_wRow]
    fin_cases col <;> norm_num [ex32Table6, ex32Table5]
  · rename_i j
    rw [SimplexTableau.pivotStep_mat]
    fin_cases j <;> fin_cases col <;> norm_num [ex32Table6, ex32Table5]

/-- The second pivot entry `ex32Table6.mat 3 (.inl 0) = 3` is nonzero. -/
theorem ex32Table6_pivot_ne_zero : ex32Table6.mat 3 (.inl 0) ≠ 0 := by
  norm_num [ex32Table6]

/-- Table 7 is obtained from Table 6 by pivoting on row `3` and column `1` (`.inl 0`). -/
theorem ex32Table7_eq_pivotStep : ex32Table7 = ex32Table6.pivotStep 3 (.inl 0) := by
  ext col
  · rw [SimplexTableau.pivotStep_wRow]
    fin_cases col <;> norm_num [ex32Table7, ex32Table6]
  · rename_i j
    rw [SimplexTableau.pivotStep_mat]
    fin_cases j <;> fin_cases col <;> norm_num [ex32Table7, ex32Table6]

/-- The third pivot entry `ex32Table7.mat 1 (.inr 2) = 27` is nonzero. -/
theorem ex32Table7_pivot_ne_zero : ex32Table7.mat 1 (.inr 2) ≠ 0 := by
  norm_num [ex32Table7]

/-- Table 8 is obtained from Table 7 by pivoting on row `1` and column `6` (`.inr 2`). -/
theorem ex32Table8_eq_pivotStep : ex32Table8 = ex32Table7.pivotStep 1 (.inr 2) := by
  ext col
  · rw [SimplexTableau.pivotStep_wRow]
    fin_cases col <;> norm_num [ex32Table8, ex32Table7]
  · rename_i j
    rw [SimplexTableau.pivotStep_mat]
    fin_cases j <;> fin_cases col <;> norm_num [ex32Table8, ex32Table7]

/-- In Table 5, row `2` is the lexicographically minimal leaving row for pivot column `.inl 2`. -/
theorem ex32Table5_lexMinPivot :
    IsLexMinPivotRow ex32Table5 (allTableauCols 3 4) (.inl 2) 2 := by
  rw [isLexMinPivotRow_iff]
  refine ⟨by norm_num [ex32Table5], fun r' hr' hne ↦ ?_⟩
  fin_cases r'
  · norm_num [ex32Table5] at hr'
  · norm_num [ex32Table5] at hr'
  · exact absurd rfl hne
  · simp only [allTableauCols, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    norm_num [ex32Table5]
    exact List.Lex.rel (by norm_num)

/-- In Table 6, row `3` is the lexicographically minimal leaving row for pivot column `.inl 0`. -/
theorem ex32Table6_lexMinPivot :
    IsLexMinPivotRow ex32Table6 (allTableauCols 3 4) (.inl 0) 3 := by
  rw [isLexMinPivotRow_iff]
  refine ⟨by norm_num [ex32Table6], fun r' hr' hne ↦ ?_⟩
  fin_cases r'
  · norm_num [ex32Table6] at hr'
  · simp only [allTableauCols, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    norm_num [ex32Table6]
    exact List.Lex.rel (by norm_num)
  · norm_num [ex32Table6] at hr'
  · exact absurd rfl hne

/-- In Table 7, row `1` is the lexicographically minimal leaving row for pivot column `.inr 2`. -/
theorem ex32Table7_lexMinPivot :
    IsLexMinPivotRow ex32Table7 (allTableauCols 3 4) (.inr 2) 1 := by
  rw [isLexMinPivotRow_iff]
  refine ⟨by norm_num [ex32Table7], fun r' hr' hne ↦ ?_⟩
  fin_cases r'
  · simp only [allTableauCols, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    norm_num [ex32Table7]
    exact List.Lex.rel (by norm_num)
  · exact absurd rfl hne
  · norm_num [ex32Table7] at hr'
  · norm_num [ex32Table7] at hr'

/-- Table 5 is a valid basic tableau with initial slack basis `Sum.inr`. -/
theorem isBasicTableau_ex32Table5 : IsBasicTableau ex32A ex32b ex32Table5 Sum.inr := by
  rw [ex32Table5_eq_initialTableau]
  exact isBasicTableau_initialTableau ex32A ex32b

/-- Table 6 is a valid basic tableau. -/
theorem isBasicTableau_ex32Table6 :
    IsBasicTableau ex32A ex32b ex32Table6 (Function.update Sum.inr 2 (.inl 2)) := by
  rw [ex32Table6_eq_pivotStep]
  exact isBasicTableau_ex32Table5.pivotStep ex32Table5_pivot_ne_zero

/-- Table 7 is a valid basic tableau. -/
theorem isBasicTableau_ex32Table7 :
    IsBasicTableau ex32A ex32b ex32Table7
      (Function.update (Function.update Sum.inr 2 (.inl 2)) 3 (.inl 0)) := by
  rw [ex32Table7_eq_pivotStep]
  exact isBasicTableau_ex32Table6.pivotStep ex32Table6_pivot_ne_zero

/-- Table 8 is a valid basic tableau. -/
theorem isBasicTableau_ex32Table8 :
    IsBasicTableau ex32A ex32b ex32Table8
      (Function.update (Function.update (Function.update Sum.inr 2 (.inl 2)) 3 (.inl 0))
        1 (.inr 2)) := by
  rw [ex32Table8_eq_pivotStep]
  exact isBasicTableau_ex32Table7.pivotStep ex32Table7_pivot_ne_zero

/-- Optimal solution `x* = (0, 2, 0, 2)ᵀ` found in Table 8 of Example 3.2. -/
def ex32Sol : Fin 4 → ℚ := ![0, 2, 0, 2]

/-- Extracted primal vector from Table 8 equals `ex32Sol = (0, 2, 0, 2)ᵀ`. -/
theorem ex32Table8_extractedPrimal : ex32Table8.extractedPrimal = ex32Sol := by
  ext j
  rw [SimplexTableau.extractedPrimal_def]
  fin_cases j <;> norm_num [ex32Table8, ex32Sol]

/-- `ex32Sol = (0, 2, 0, 2)ᵀ` is primal feasible for Example 3.2, certified by Table 8 via
`IsBasicTableau.isIneqPrimalFeasible_extractedPrimal_iff`. -/
theorem isIneqPrimalFeasible_ex32Sol :
    LinearProgramming.IsIneqPrimalFeasible ex32A ex32b ex32Sol := by
  rw [← ex32Table8_extractedPrimal,
    ← isBasicTableau_ex32Table8.isIneqPrimalFeasible_extractedPrimal_iff]
  intro col
  fin_cases col <;> norm_num [ex32Table8]

/-- The objective value at `ex32Sol = (0, 2, 0, 2)ᵀ` is `18`. -/
theorem ex32_dotProduct_ex32Sol : ex32c ⬝ᵥ ex32Sol = 18 := by
  norm_num [ex32c, ex32Sol, dotProduct, Fin.sum_univ_four]

/-- `ex32Sol = (0, 2, 0, 2)ᵀ` is an optimal solution to the linear program of Example 3.2,
witnessed by the dual feasible multiplier `y = (0, 0, 1)ᵀ` via strong duality. -/
theorem isIneqPrimalOptimal_ex32Sol :
    LinearProgramming.IsIneqPrimalOptimal ex32A ex32b ex32c ex32Sol := by
  rw [LinearProgramming.isIneqPrimalOptimal_iff_exists_isIneqDualFeasible_eq]
  refine ⟨isIneqPrimalFeasible_ex32Sol, ![0, 0, 1], ⟨fun j ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · fin_cases j <;>
      norm_num [ex32A, ex32c, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · fin_cases i <;> norm_num
  · norm_num [ex32c, ex32Sol, ex32b, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]

/-- Example 3.2 admits a distinct optimal solution `x = (0, 4, 6, 2)ᵀ ≠ ex32Sol` with the same
optimal objective value `18`, confirming non-uniqueness of the optimal solution. -/
theorem exists_other_isIneqPrimalOptimal_ex32 :
    ∃ x, x ≠ ex32Sol ∧ LinearProgramming.IsIneqPrimalOptimal ex32A ex32b ex32c x := by
  refine ⟨![0, 4, 6, 2], ?_, ?_⟩
  · intro h
    have h1 := congrFun h 1
    norm_num [ex32Sol] at h1
  · rw [LinearProgramming.isIneqPrimalOptimal_iff_exists_isIneqDualFeasible_eq]
    refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, ![0, 0, 1], ⟨fun j ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · fin_cases i <;>
        norm_num [ex32A, ex32b, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · fin_cases j <;> norm_num
    · fin_cases j <;>
        norm_num [ex32A, ex32c, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> norm_num
    · norm_num [ex32c, ex32b, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]

end Example32

/-! ### Remark 3.1: Scaling the second inequality (refutation on Example 3.2 and repair on 3.1) -/

section Remark31

/-- Constraint matrix obtained from `ex32A` by multiplying the second inequality (`i = 1`) by `3`,
as considered in Remark 3.1 (`main.tex:185-186`). -/
def ex32ScaledA : Matrix (Fin 3) (Fin 4) ℚ :=
  Matrix.of fun i j ↦
    (![ ![2, 9, -1, -9], ![-1, -3, 1, 6], ![-2, -3, 1, 12] ] : Fin 3 → Fin 4 → ℚ) i j

/-- Multiplying the second inequality by `3 > 0` preserves primal feasibility (since `ex32b 1 = 0`).
-/
theorem isIneqPrimalFeasible_ex32Scaled_iff (x : Fin 4 → ℚ) :
    LinearProgramming.IsIneqPrimalFeasible ex32ScaledA ex32b x ↔
      LinearProgramming.IsIneqPrimalFeasible ex32A ex32b x := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, LinearProgramming.isIneqPrimalFeasible_iff]
  refine and_congr ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩ Iff.rfl
  · fin_cases i
    · simpa [ex32ScaledA, ex32A, ex32b, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h 0
    · have h1 := h 1
      norm_num [ex32ScaledA, ex32b, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h1
      norm_num [ex32A, ex32b, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      linarith
    · simpa [ex32ScaledA, ex32A, ex32b, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h 2
  · fin_cases i
    · simpa [ex32ScaledA, ex32A, ex32b, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h 0
    · have h1 := h 1
      norm_num [ex32A, ex32b, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h1
      norm_num [ex32ScaledA, ex32b, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      linarith
    · simpa [ex32ScaledA, ex32A, ex32b, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h 2

/-- Multiplying the second inequality by `3 > 0` preserves primal optimality. -/
theorem isIneqPrimalOptimal_ex32Scaled_iff (x : Fin 4 → ℚ) :
    LinearProgramming.IsIneqPrimalOptimal ex32ScaledA ex32b ex32c x ↔
      LinearProgramming.IsIneqPrimalOptimal ex32A ex32b ex32c x := by
  simp only [LinearProgramming.isIneqPrimalOptimal_iff, isIneqPrimalFeasible_ex32Scaled_iff]

/-- Every feasible solution `x` to the scaled system `(ex32ScaledA, ex32b)` has at least two
nonzero coordinates. -/
theorem ex32Scaled_support_two_le {x : Fin 4 → ℚ}
    (hx : LinearProgramming.IsIneqPrimalFeasible ex32ScaledA ex32b x) :
    2 ≤ (Finset.univ.filter fun j ↦ x j ≠ 0).card := by
  have hrow0 := hx.le_mulVec 0
  have hrow2 := hx.le_mulVec 2
  norm_num [ex32ScaledA, ex32b, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hrow0 hrow2
  have hx0 : 0 ≤ x 0 := hx.nonneg 0
  have hx1 : 0 ≤ x 1 := hx.nonneg 1
  by_contra hlt
  push Not at hlt
  have hle1 : (Finset.univ.filter fun j ↦ x j ≠ 0).card ≤ 1 := Nat.lt_succ_iff.mp hlt
  have huniq := Finset.card_le_one.mp hle1
  by_cases hx2 : x 2 = 0
  · by_cases hx3 : x 3 = 0
    · linarith
    · have h0 : x 0 = 0 := by
        by_contra h0
        have := huniq 0 (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0⟩)
          3 (Finset.mem_filter.mpr ⟨Finset.mem_univ 3, hx3⟩)
        exact absurd this (by decide)
      have h1 : x 1 = 0 := by
        by_contra h1
        have := huniq 1 (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, h1⟩)
          3 (Finset.mem_filter.mpr ⟨Finset.mem_univ 3, hx3⟩)
        exact absurd this (by decide)
      linarith
  · have h0 : x 0 = 0 := by
      by_contra h0
      have := huniq 0 (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0⟩)
        2 (Finset.mem_filter.mpr ⟨Finset.mem_univ 2, hx2⟩)
      exact absurd this (by decide)
    have h1 : x 1 = 0 := by
      by_contra h1
      have := huniq 1 (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, h1⟩)
        2 (Finset.mem_filter.mpr ⟨Finset.mem_univ 2, hx2⟩)
      exact absurd this (by decide)
    have h3 : x 3 = 0 := by
      by_contra h3
      have := huniq 3 (Finset.mem_filter.mpr ⟨Finset.mem_univ 3, h3⟩)
        2 (Finset.mem_filter.mpr ⟨Finset.mem_univ 2, hx2⟩)
      exact absurd this (by decide)
    linarith

/-- No single pivot step from `initialTableau ex32ScaledA ex32b` produces a primal feasible
extracted vector `x`, refuting the literal "solved in one step" remark in Remark 3.1. -/
theorem not_isIneqPrimalFeasible_one_pivot_ex32Scaled (r : Fin 4) (pCol : Fin 3 ⊕ Fin 4) :
    ¬ LinearProgramming.IsIneqPrimalFeasible ex32ScaledA ex32b
        ((initialTableau ex32ScaledA ex32b).pivotStep r pCol).extractedPrimal := by
  intro hfeas
  have htwo := ex32Scaled_support_two_le hfeas
  have hsub : (Finset.univ.filter fun j ↦
      ((initialTableau ex32ScaledA ex32b).pivotStep r pCol).extractedPrimal j ≠ 0) ⊆ {r} := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_singleton]
    by_contra hjr
    apply hj.2
    rw [SimplexTableau.extractedPrimal_def, SimplexTableau.pivotStep_wRow, initialTableau_wRow_inr,
      initialTableau_mat_inr, ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hjr))]
    ring
  have hle : (Finset.univ.filter fun j ↦
      ((initialTableau ex32ScaledA ex32b).pivotStep r pCol).extractedPrimal j ≠ 0).card ≤ 1 := by
    simpa using Finset.card_le_card hsub
  omega

/-- Constraint matrix obtained from `ex31A` by multiplying the second inequality `x₂ ≥ 1` by `3`,
giving the sharp repair of Remark 3.1 applied to Example 3.1. -/
def ex31ScaledA : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦ (![ ![1, 3, 0], ![0, 3, 0], ![-1, 0, 1] ] : Fin 3 → Fin 3 → ℚ) i j

/-- Right-hand side vector `b = (2, 3, -2)ᵀ` obtained from `ex31b` by multiplying the second
inequality by `3`. -/
def ex31Scaledb : Fin 3 → ℚ := ![2, 3, -2]

/-- Multiplying the second inequality of Example 3.1 by `3 > 0` preserves primal feasibility. -/
theorem isIneqPrimalFeasible_ex31Scaled_iff (x : Fin 3 → ℚ) :
    LinearProgramming.IsIneqPrimalFeasible ex31ScaledA ex31Scaledb x ↔
      LinearProgramming.IsIneqPrimalFeasible ex31A ex31b x := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, LinearProgramming.isIneqPrimalFeasible_iff]
  refine and_congr ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩ Iff.rfl
  · fin_cases i
    · simpa [ex31ScaledA, ex31A, ex31Scaledb, ex31b, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] using h 0
    · have h1 := h 1
      norm_num [ex31ScaledA, ex31Scaledb, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1
      norm_num [ex31A, ex31b, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      linarith
    · simpa [ex31ScaledA, ex31A, ex31Scaledb, ex31b, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] using h 2
  · fin_cases i
    · simpa [ex31ScaledA, ex31A, ex31Scaledb, ex31b, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] using h 0
    · have h1 := h 1
      norm_num [ex31A, ex31b, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1
      norm_num [ex31ScaledA, ex31Scaledb, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      linarith
    · simpa [ex31ScaledA, ex31A, ex31Scaledb, ex31b, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] using h 2

/-- A single pivot on constraint row `2` (0-indexed row `1`) and column `2` (`.inl 1`) from
`initialTableau ex31ScaledA ex31Scaledb` yields a valid basic tableau. -/
theorem ex31Scaled_one_pivot_isBasicTableau :
    IsBasicTableau ex31ScaledA ex31Scaledb
      ((initialTableau ex31ScaledA ex31Scaledb).pivotStep 1 (.inl 1))
      (Function.update Sum.inr 1 (.inl 1)) := by
  refine (isBasicTableau_initialTableau ex31ScaledA ex31Scaledb).pivotStep ?_
  rw [initialTableau_mat_inl]
  norm_num [ex31ScaledA]

/-- After the single pivot on constraint row `2` (0-indexed row `1`) and column `2` (`.inl 1`),
every `w`-row entry of the scaled Example 3.1 tableau is non-positive, certifying termination in
one step. -/
theorem ex31Scaled_one_pivot_wRow_nonpos :
    ∀ col, ((initialTableau ex31ScaledA ex31Scaledb).pivotStep 1 (.inl 1)).wRow col ≤ 0 := by
  intro col
  rw [SimplexTableau.pivotStep_wRow, initialTableau_wRow_apply, initialTableau_wRow_inl,
    initialTableau_mat_inl, initialTableau_mat_apply]
  fin_cases col <;> norm_num [ex31ScaledA, ex31Scaledb]

/-- The extracted primal vector after one pivot on the scaled Example 3.1 tableau is
`ex31Sol = (0, 1, 0)ᵀ`. -/
theorem ex31Scaled_one_pivot_extractedPrimal :
    ((initialTableau ex31ScaledA ex31Scaledb).pivotStep 1 (.inl 1)).extractedPrimal = ex31Sol := by
  ext j
  rw [SimplexTableau.extractedPrimal_def, SimplexTableau.pivotStep_wRow, initialTableau_wRow_inr,
    initialTableau_wRow_inl, initialTableau_mat_inl, initialTableau_mat_inr]
  fin_cases j <;> norm_num [ex31ScaledA, ex31Scaledb, ex31Sol]

/-- Feasibility of `ex31Sol = (0, 1, 0)ᵀ` for Example 3.1 derived directly from the single-step
scaled pivot tableau. -/
theorem isIneqPrimalFeasible_ex31Sol_of_one_pivot :
    LinearProgramming.IsIneqPrimalFeasible ex31A ex31b ex31Sol := by
  rw [← isIneqPrimalFeasible_ex31Scaled_iff, ← ex31Scaled_one_pivot_extractedPrimal,
    ← ex31Scaled_one_pivot_isBasicTableau.isIneqPrimalFeasible_extractedPrimal_iff]
  exact ex31Scaled_one_pivot_wRow_nonpos

end Remark31

end Papers.arxiv_2305_03730
