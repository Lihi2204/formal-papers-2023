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
# Four-Variable Klee–Minty Problem and Multi-Target Simplex Tableaux

Formalization of Section 4, Example 4.1 (`main.tex:271-465`) of Jaan Übi and Evald Übi,
*A version of the simplex method for solving linear systems of inequalities and linear programming
problems* (`arXiv:2305.03730v1`).

## Main declarations

- `kmA`, `kmb`, `kmc`, `kmOptSol`: the four-variable Klee–Minty linear program in inequality form
  and its unique optimal solution `(0, 0, 0, 625)ᵀ` (`isIneqPrimalOptimal_kmOptSol`,
  `kmc_dotProduct_kmOptSol`, `eq_kmOptSol_of_isIneqPrimalOptimal`).
- `kmAugmentedA`, `kmAugmentedB`: augmentation of the Klee–Minty constraints with the objective
  bound `-z ≥ target`.
- `kmSol500`, `kmSol600`: feasible solutions for `target = 500` (`(5, 5, 65 / 2, 375)ᵀ`) and
  `target = 600` (`(25 / 8, 0, 0, 575)ᵀ`).
- `kmTable1` through `kmTable9`: the nine 11-column multi-target simplex tableaux for the
  simultaneous target thresholds `700`, `600`, and `500`, together with exact pivot transitions,
  single-target slices `km500Table1`–`km500Table5`, `km600Table5`–`km600Table8`, and
  `km700Table8`–`km700Table9`, and chained Table 5 → 6 → 7 → 8 → 9 target-update invariance via
  `IsBasicTableau.updateWRowInl_pivotStep` (`isBasicTableau_km500Table5`,
  `isBasicTableau_km600Table6`–`isBasicTableau_km600Table8`, `isBasicTableau_km700Table9`).
- `kmTable3_pivot_row0_col6`: explicit verification showing that pivoting Table 3 on constraint
  row `3` (0-indexed row `2`), column `5` (`.inl 4`) yields `0` in constraint row `1`
  (0-indexed row `0`), column `7` (`.inl 6`) rather than the printed `0,5`.
- `km700_auxDual_unbounded`, `km700_infeasible`: dual unboundedness and primal infeasibility
  certificates for `-z ≥ 700` extracted from column 8 of Table 9.
- `exists_kmAugmented_feasible_iff`: exact feasibility threshold `target ≤ 625`.

## Source correspondence

- `main.tex`, Section 4, Example 4.1 (`main.tex:280-465`),
  Tables 1–9 (`main.tex:300-458`).

## Formalization notes

- In `main.tex`, Table 4 (`main.tex:357`), constraint row `1`
  (0-indexed row `0`), column `7` (`y₄`, `.inl 6`) is printed as `0,5`, whereas pivoting Table 3
  (`main.tex:339-341`) on constraint row `3` (0-indexed row `2`), column `5` (`y₂`, `.inl 4`) yields
  `0 - 0.5 · 0 = 0` (`kmTable3_pivot_row0_col6`, consistent with `y₄` being basic in constraint
  row `4` and with Table 5, `main.tex:375`, where the entry is `0`). `kmTable4` records the exact
  entry `0`.
-/

public section

namespace Papers.arxiv_2305_03730

open scoped Matrix

/-! ### Four-variable Klee–Minty linear program -/

/-- Constraint matrix `A` of the four-variable Klee–Minty problem in `A *ᵥ x ≥ b` form. -/
def kmA : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -1  | 0, 1 => 0  | 0, 2 => 0  | 0, 3 => 0
    | 1, 0 => -4  | 1, 1 => -1 | 1, 2 => 0  | 1, 3 => 0
    | 2, 0 => -8  | 2, 1 => -4 | 2, 2 => -1 | 2, 3 => 0
    | 3, 0 => -16 | 3, 1 => -8 | 3, 2 => -4 | 3, 3 => -1

@[simp] lemma kmA_apply (i j : Fin 4) :
    kmA i j =
      match i, j with
      | 0, 0 => -1  | 0, 1 => 0  | 0, 2 => 0  | 0, 3 => 0
      | 1, 0 => -4  | 1, 1 => -1 | 1, 2 => 0  | 1, 3 => 0
      | 2, 0 => -8  | 2, 1 => -4 | 2, 2 => -1 | 2, 3 => 0
      | 3, 0 => -16 | 3, 1 => -8 | 3, 2 => -4 | 3, 3 => -1 := by
  fin_cases i <;> fin_cases j <;> simp [kmA]

/-- Right-hand side vector `b = (-5, -25, -125, -625)ᵀ` of the four-variable Klee–Minty LP. -/
def kmb : Fin 4 → ℚ := ![-5, -25, -125, -625]
lemma kmb_def : kmb = ![-5, -25, -125, -625] := by rw [kmb]
@[simp] lemma kmb_apply (i : Fin 4) : kmb i = (![-5, -25, -125, -625] : Fin 4 → ℚ) i := by
  rw [kmb]

/-- Objective vector `c = (-8, -4, -2, -1)ᵀ` of the four-variable Klee–Minty LP. -/
def kmc : Fin 4 → ℚ := ![-8, -4, -2, -1]
lemma kmc_def : kmc = ![-8, -4, -2, -1] := by rw [kmc]
@[simp] lemma kmc_apply (j : Fin 4) : kmc j = (![-8, -4, -2, -1] : Fin 4 → ℚ) j := by
  rw [kmc]

/-- Optimal solution `x* = (0, 0, 0, 625)ᵀ` of the four-variable Klee–Minty LP. -/
def kmOptSol : Fin 4 → ℚ := ![0, 0, 0, 625]
lemma kmOptSol_def : kmOptSol = ![0, 0, 0, 625] := by rw [kmOptSol]
@[simp] lemma kmOptSol_apply (j : Fin 4) : kmOptSol j = (![0, 0, 0, 625] : Fin 4 → ℚ) j := by
  rw [kmOptSol]

/-- The objective value of `kmOptSol` is `-625`. -/
theorem kmc_dotProduct_kmOptSol : kmc ⬝ᵥ kmOptSol = -625 := by
  simp [kmc, kmOptSol, dotProduct, Fin.sum_univ_four]

/-- `kmOptSol` is primal feasible for the four-variable Klee–Minty LP. -/
theorem isIneqPrimalFeasible_kmOptSol :
    LinearProgramming.IsIneqPrimalFeasible kmA kmb kmOptSol := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> simp [kmA, kmb, kmOptSol, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · fin_cases j <;> simp [kmOptSol]

/-- Every primal feasible solution `x` of the four-variable Klee–Minty LP has objective value
`kmc ⬝ᵥ x ≥ -625`. -/
theorem neg_625_le_kmc_dotProduct {x : Fin 4 → ℚ}
    (hx : LinearProgramming.IsIneqPrimalFeasible kmA kmb x) : -625 ≤ kmc ⬝ᵥ x := by
  have h3 := hx.le_mulVec 3
  have ⟨hx0, hx1, hx2⟩ := (⟨hx.nonneg 0, hx.nonneg 1, hx.nonneg 2⟩ : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2)
  simp [kmA, kmb, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h3
  simp only [kmc, dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  linarith

/-- `kmOptSol = (0, 0, 0, 625)ᵀ` is an optimal solution of the four-variable Klee–Minty LP. -/
theorem isIneqPrimalOptimal_kmOptSol : LinearProgramming.IsIneqPrimalOptimal kmA kmb kmc kmOptSol :=
  ⟨isIneqPrimalFeasible_kmOptSol, fun _ hx' ↦
    kmc_dotProduct_kmOptSol.le.trans (neg_625_le_kmc_dotProduct hx')⟩

/-- `kmOptSol` is the unique optimal solution of the four-variable Klee–Minty LP. -/
theorem eq_kmOptSol_of_isIneqPrimalOptimal {x : Fin 4 → ℚ}
    (hx : LinearProgramming.IsIneqPrimalOptimal kmA kmb kmc x) : x = kmOptSol := by
  have hfeas := hx.isIneqPrimalFeasible
  have hopt : kmc ⬝ᵥ x ≤ -625 :=
    (hx.le_dotProduct isIneqPrimalFeasible_kmOptSol).trans_eq kmc_dotProduct_kmOptSol
  have h3 := hfeas.le_mulVec 3
  have ⟨hx0, hx1, hx2⟩ :=
    (⟨hfeas.nonneg 0, hfeas.nonneg 1, hfeas.nonneg 2⟩ : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2)
  simp [kmA, kmb, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h3
  simp only [kmc, dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hopt
  ext j; fin_cases j <;> simp [kmOptSol] <;> linarith

/-! ### Augmented constraint system `-z ≥ target` and target-slice feasible solutions -/

/-- Augmented `5 × 4` constraint matrix appending `-kmc = (8, 4, 2, 1)` as the fifth row. -/
def kmAugmentedA : Matrix (Fin 5) (Fin 4) ℚ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -1  | 0, 1 => 0  | 0, 2 => 0  | 0, 3 => 0
    | 1, 0 => -4  | 1, 1 => -1 | 1, 2 => 0  | 1, 3 => 0
    | 2, 0 => -8  | 2, 1 => -4 | 2, 2 => -1 | 2, 3 => 0
    | 3, 0 => -16 | 3, 1 => -8 | 3, 2 => -4 | 3, 3 => -1
    | 4, 0 => 8   | 4, 1 => 4  | 4, 2 => 2  | 4, 3 => 1

@[simp] lemma kmAugmentedA_apply (i : Fin 5) (j : Fin 4) :
    kmAugmentedA i j =
      match i, j with
      | 0, 0 => -1  | 0, 1 => 0  | 0, 2 => 0  | 0, 3 => 0
      | 1, 0 => -4  | 1, 1 => -1 | 1, 2 => 0  | 1, 3 => 0
      | 2, 0 => -8  | 2, 1 => -4 | 2, 2 => -1 | 2, 3 => 0
      | 3, 0 => -16 | 3, 1 => -8 | 3, 2 => -4 | 3, 3 => -1
      | 4, 0 => 8   | 4, 1 => 4  | 4, 2 => 2  | 4, 3 => 1 := by
  fin_cases i <;> fin_cases j <;> simp [kmAugmentedA]

/-- Augmented right-hand side `(-5, -25, -125, -625, target)ᵀ` encoding `-z ≥ target`. -/
def kmAugmentedB (target : ℚ) : Fin 5 → ℚ := ![-5, -25, -125, -625, target]
lemma kmAugmentedB_def (target : ℚ) : kmAugmentedB target = ![-5, -25, -125, -625, target] := by
  rw [kmAugmentedB]
@[simp] lemma kmAugmentedB_apply (target : ℚ) (i : Fin 5) :
    kmAugmentedB target i = (![-5, -25, -125, -625, target] : Fin 5 → ℚ) i := by
  rw [kmAugmentedB]

/-- Feasible solution `x = (5, 5, 65 / 2, 375)ᵀ` for `-z ≥ 500` read from Table 5. -/
def kmSol500 : Fin 4 → ℚ := ![5, 5, 65 / 2, 375]
lemma kmSol500_def : kmSol500 = ![5, 5, 65 / 2, 375] := by rw [kmSol500]
@[simp] lemma kmSol500_apply (j : Fin 4) :
    kmSol500 j = (![5, 5, 65 / 2, 375] : Fin 4 → ℚ) j := by
  rw [kmSol500]

/-- Feasible solution `x = (25 / 8, 0, 0, 575)ᵀ` (`(3.125, 0, 0, 575)ᵀ`) for `-z ≥ 600` read from
Table 8. -/
def kmSol600 : Fin 4 → ℚ := ![25 / 8, 0, 0, 575]
lemma kmSol600_def : kmSol600 = ![25 / 8, 0, 0, 575] := by rw [kmSol600]
@[simp] lemma kmSol600_apply (j : Fin 4) :
    kmSol600 j = (![25 / 8, 0, 0, 575] : Fin 4 → ℚ) j := by
  rw [kmSol600]

/-- `kmSol500` satisfies `-kmc ⬝ᵥ kmSol500 = 500`. -/
theorem neg_kmc_dotProduct_kmSol500 : -kmc ⬝ᵥ kmSol500 = 500 := by
  simp [kmc, kmSol500, dotProduct, Fin.sum_univ_four]; norm_num

/-- `kmSol600` satisfies `-kmc ⬝ᵥ kmSol600 = 600`. -/
theorem neg_kmc_dotProduct_kmSol600 : -kmc ⬝ᵥ kmSol600 = 600 := by
  simp [kmc, kmSol600, dotProduct, Fin.sum_univ_four]; norm_num

/-- `kmSol500` is primal feasible for the augmented system with `target = 500`. -/
theorem isIneqPrimalFeasible_kmSol500 :
    LinearProgramming.IsIneqPrimalFeasible kmAugmentedA (kmAugmentedB 500) kmSol500 := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;>
      simp [kmAugmentedA, kmAugmentedB, kmSol500, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      norm_num
  · fin_cases j <;> simp [kmSol500]; norm_num

/-- `kmSol600` is primal feasible for the augmented system with `target = 600`. -/
theorem isIneqPrimalFeasible_kmSol600 :
    LinearProgramming.IsIneqPrimalFeasible kmAugmentedA (kmAugmentedB 600) kmSol600 := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;>
      simp [kmAugmentedA, kmAugmentedB, kmSol600, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      norm_num
  · fin_cases j <;> simp [kmSol600]; norm_num

/-! ### Multi-target simplex tableaux (Tables 1–9) and single-target slices -/

/-- Helper constructor building a `SimplexTableau (Fin 7) (Fin 4) ℚ` representing the 11-column
multi-target tableau whose `.inl 0, .inl 1, .inl 2` columns correspond to targets `700, 600, 500`,
`.inl 3..6` correspond to dual variables `y₁..y₄`, and `.inr 0..3` correspond to slacks `s₁..s₄`. -/
private def mkMultiTableau (w : Fin 11 → ℚ) (r0 r1 r2 r3 : Fin 11 → ℚ) :
    SimplexTableau (Fin 7) (Fin 4) ℚ where
  wRow col :=
    match col with | .inl i => w ⟨i.1, by omega⟩ | .inr j => w ⟨j.1 + 7, by omega⟩
  mat := Matrix.of fun row col ↦
    let r := match row with | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3
    match col with | .inl i => r ⟨i.1, by omega⟩ | .inr j => r ⟨j.1 + 7, by omega⟩

private def sliceIdx (k : Fin 3) (i : Fin 5) : Fin 7 :=
  match i with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 6 | 4 => ⟨k.1, by omega⟩

/-- Extract the single-target `SimplexTableau (Fin 5) (Fin 4) ℚ` for target column `k : Fin 3`
(`0` for `700`, `1` for `600`, `2` for `500`), placing `y₁..y₄` in `.inl 0..3` and target column `k`
in `.inl 4`. -/
def sliceMultiTableau (k : Fin 3) (T : SimplexTableau (Fin 7) (Fin 4) ℚ) :
    SimplexTableau (Fin 5) (Fin 4) ℚ where
  wRow col :=
    match col with
    | .inl i => T.wRow (.inl (sliceIdx k i))
    | .inr j => T.wRow (.inr j)
  mat := Matrix.of fun r col ↦
    match col with
    | .inl i => T.mat r (.inl (sliceIdx k i))
    | .inr j => T.mat r (.inr j)

private lemma tableau_eq_of_entries {m : ℕ} (T₁ T₂ : SimplexTableau (Fin m) (Fin 4) ℚ)
    (hwl : ∀ i : Fin m, T₁.wRow (.inl i) = T₂.wRow (.inl i))
    (hwr : ∀ j : Fin 4, T₁.wRow (.inr j) = T₂.wRow (.inr j))
    (hml : ∀ (r : Fin 4) (i : Fin m), T₁.mat r (.inl i) = T₂.mat r (.inl i))
    (hmr : ∀ (r j : Fin 4), T₁.mat r (.inr j) = T₂.mat r (.inr j)) : T₁ = T₂ := by
  refine SimplexTableau.ext (funext fun col ↦ ?_) (funext fun r ↦ funext fun col ↦ ?_)
  · cases col with | inl i => exact hwl i | inr j => exact hwr j
  · cases col with | inl i => exact hml r i | inr j => exact hmr r j

private lemma sliceMultiTableau_pivotStep_other (k : Fin 3)
    (T : SimplexTableau (Fin 7) (Fin 4) ℚ) (r : Fin 4)
    (pCol7 : Fin 7 ⊕ Fin 4) (pCol5 : Fin 5 ⊕ Fin 4)
    (hpCol : ∀ j : Fin 4, T.mat j pCol7 = (sliceMultiTableau k T).mat j pCol5)
    (hwCol : T.wRow pCol7 = (sliceMultiTableau k T).wRow pCol5) :
    sliceMultiTableau k (T.pivotStep r pCol7) =
      (sliceMultiTableau k T).pivotStep r pCol5 := by
  refine tableau_eq_of_entries _ _ (fun i ↦ ?_) (fun j ↦ ?_) (fun row i ↦ ?_) (fun row j ↦ ?_)
  · simp [sliceMultiTableau, hpCol r, hwCol]
  · simp [sliceMultiTableau, hpCol r, hwCol]
  · simp [sliceMultiTableau, hpCol r, hpCol row]
  · simp [sliceMultiTableau, hpCol r, hpCol row]

/-- Table 1 (`main.tex:300-307`): initial 11-column tableau for targets `700`, `600`, and `500`. -/
def kmTable1 : SimplexTableau (Fin 7) (Fin 4) ℚ :=
  mkMultiTableau
    ![700, 600, 500, -5, -25, -125, -625, 0, 0, 0, 0]
    ![8, 8, 8, -1, -4, -8, -16, 1, 0, 0, 0]
    ![4, 4, 4, 0, -1, -4, -8, 0, 1, 0, 0]
    ![2, 2, 2, 0, 0, -1, -4, 0, 0, 1, 0]
    ![1, 1, 1, 0, 0, 0, -1, 0, 0, 0, 1]

/-- Table 2 (`main.tex:318-325`): after pivoting Table 1 on 0-indexed row `0`, column `3`
(`target = 500`). -/
def kmTable2 : SimplexTableau (Fin 7) (Fin 4) ℚ :=
  mkMultiTableau
    ![200, 100, 0, 115 / 2, 225, 375, 375, -125 / 2, 0, 0, 0]
    ![1, 1, 1, -1 / 8, -1 / 2, -1, -2, 1 / 8, 0, 0, 0]
    ![0, 0, 0, 1 / 2, 1, 0, 0, -1 / 2, 1, 0, 0]
    ![0, 0, 0, 1 / 4, 1, 1, 0, -1 / 4, 0, 1, 0]
    ![0, 0, 0, 1 / 8, 1 / 2, 1, 1, -1 / 8, 0, 0, 1]

/-- Table 3 (`main.tex:336-343`): after pivoting Table 2 on 0-indexed row `3`, column `7` (`y₄`).
-/
def kmTable3 : SimplexTableau (Fin 7) (Fin 4) ℚ :=
  mkMultiTableau
    ![200, 100, 0, 85 / 8, 75 / 2, 0, 0, -125 / 8, 0, 0, -375]
    ![1, 1, 1, 1 / 8, 1 / 2, 1, 0, -1 / 8, 0, 0, 2]
    ![0, 0, 0, 1 / 2, 1, 0, 0, -1 / 2, 1, 0, 0]
    ![0, 0, 0, 1 / 4, 1, 1, 0, -1 / 4, 0, 1, 0]
    ![0, 0, 0, 1 / 8, 1 / 2, 1, 1, -1 / 8, 0, 0, 1]

/-- Table 4 (`main.tex:354-361`): after pivoting Table 3 on 0-indexed row `2` (constraint row `3`),
column `5` (`y₂`). -/
def kmTable4 : SimplexTableau (Fin 7) (Fin 4) ℚ :=
  mkMultiTableau
    ![200, 100, 0, 5 / 4, 0, -75 / 2, 0, -25 / 4, 0, -75 / 2, -375]
    ![1, 1, 1, 0, 0, 1 / 2, 0, 0, 0, -1 / 2, 2]
    ![0, 0, 0, 1 / 4, 0, -1, 0, -1 / 4, 1, -1, 0]
    ![0, 0, 0, 1 / 4, 1, 1, 0, -1 / 4, 0, 1, 0]
    ![0, 0, 0, 0, 0, 1 / 2, 1, 0, 0, -1 / 2, 1]

/-- Table 5 (`main.tex:372-379`): optimal tableau for `-z ≥ 500` after pivoting Table 4 on
0-indexed row `1`, column `4` (`y₁`). -/
def kmTable5 : SimplexTableau (Fin 7) (Fin 4) ℚ :=
  mkMultiTableau
    ![200, 100, 0, 0, 0, -65 / 2, 0, -5, -5, -65 / 2, -375]
    ![1, 1, 1, 0, 0, 1 / 2, 0, 0, 0, -1 / 2, 2]
    ![0, 0, 0, 1, 0, -4, 0, -1, 4, -4, 0]
    ![0, 0, 0, 0, 1, 2, 0, 0, -1, 2, 0]
    ![0, 0, 0, 0, 0, 1 / 2, 1, 0, 0, -1 / 2, 1]

/-- Table 6 (`main.tex:390-397`): after switching objective column to column `2` (`target = 600`)
via 0-indexed row `0`, column `2`. -/
def kmTable6 : SimplexTableau (Fin 7) (Fin 4) ℚ :=
  mkMultiTableau
    ![100, 0, -100, 0, 0, -165 / 2, 0, -5, -5, 35 / 2, -575]
    ![1, 1, 1, 0, 0, 1 / 2, 0, 0, 0, -1 / 2, 2]
    ![0, 0, 0, 1, 0, -4, 0, -1, 4, -4, 0]
    ![0, 0, 0, 0, 1, 2, 0, 0, -1, 2, 0]
    ![0, 0, 0, 0, 0, 1 / 2, 1, 0, 0, -1 / 2, 1]

/-- Table 7 (`main.tex:410-417`): after pivoting Table 6 on 0-indexed row `2`, column `10` (`s₃`).
-/
def kmTable7 : SimplexTableau (Fin 7) (Fin 4) ℚ :=
  mkMultiTableau
    ![100, 0, -100, 0, -35 / 4, -100, 0, -5, 15 / 4, 0, -575]
    ![1, 1, 1, 0, 1 / 4, 1, 0, 0, -1 / 4, 0, 2]
    ![0, 0, 0, 1, 2, 0, 0, -1, 2, 0, 0]
    ![0, 0, 0, 0, 1 / 2, 1, 0, 0, -1 / 2, 1, 0]
    ![0, 0, 0, 0, 1 / 4, 1, 1, 0, -1 / 4, 0, 1]

/-- Table 8 (`main.tex:428-435`): optimal tableau for `-z ≥ 600` after pivoting Table 7 on
0-indexed row `1`, column `9` (`s₂`). -/
def kmTable8 : SimplexTableau (Fin 7) (Fin 4) ℚ :=
  mkMultiTableau
    ![100, 0, -100, -15 / 8, -25 / 2, -100, 0, -25 / 8, 0, 0, -575]
    ![1, 1, 1, 1 / 8, 1 / 2, 1, 0, -1 / 8, 0, 0, 2]
    ![0, 0, 0, 1 / 2, 1, 0, 0, -1 / 2, 1, 0, 0]
    ![0, 0, 0, 1 / 4, 1, 1, 0, -1 / 4, 0, 1, 0]
    ![0, 0, 0, 1 / 8, 1 / 2, 1, 1, -1 / 8, 0, 0, 1]

/-- Table 9 (`main.tex:448-455`): after switching objective column to column `1` (`target = 700`)
via 0-indexed row `0`, column `1`, exhibiting positive reduced cost `75 / 8` in column `8` (`s₁`)
with non-positive column entries `(-1 / 8, -1 / 2, -1 / 4, -1 / 8)ᵀ`. -/
def kmTable9 : SimplexTableau (Fin 7) (Fin 4) ℚ :=
  mkMultiTableau
    ![0, -100, -200, -115 / 8, -125 / 2, -200, 0, 75 / 8, 0, 0, -775]
    ![1, 1, 1, 1 / 8, 1 / 2, 1, 0, -1 / 8, 0, 0, 2]
    ![0, 0, 0, 1 / 2, 1, 0, 0, -1 / 2, 1, 0, 0]
    ![0, 0, 0, 1 / 4, 1, 1, 0, -1 / 4, 0, 1, 0]
    ![0, 0, 0, 1 / 8, 1 / 2, 1, 1, -1 / 8, 0, 0, 1]

/-- Table 2 (`kmTable2`) equals `kmTable1` pivoted on 0-indexed row `0`, column `3` (`.inl 2`). -/
theorem kmTable1_pivot : kmTable1.pivotStep 0 (.inl 2) = kmTable2 := by
  refine tableau_eq_of_entries _ _ (fun i ↦ ?_) (fun j ↦ ?_) (fun r i ↦ ?_) (fun r j ↦ ?_)
  · fin_cases i <;> simp [kmTable1, kmTable2, mkMultiTableau]; all_goals norm_num
  · fin_cases j <;> simp [kmTable1, kmTable2, mkMultiTableau]; norm_num
  · fin_cases r <;> fin_cases i <;> simp [kmTable1, kmTable2, mkMultiTableau]; all_goals norm_num
  · fin_cases r <;> fin_cases j <;> simp [kmTable1, kmTable2, mkMultiTableau]; all_goals norm_num

/-- Table 3 (`kmTable3`) equals `kmTable2` pivoted on 0-indexed row `3`, column `7` (`.inl 6`). -/
theorem kmTable2_pivot : kmTable2.pivotStep 3 (.inl 6) = kmTable3 := by
  refine tableau_eq_of_entries _ _ (fun i ↦ ?_) (fun j ↦ ?_) (fun r i ↦ ?_) (fun r j ↦ ?_)
  · fin_cases i <;> simp [kmTable2, kmTable3, mkMultiTableau]; all_goals norm_num
  · fin_cases j <;> simp [kmTable2, kmTable3, mkMultiTableau]; norm_num
  · fin_cases r <;> fin_cases i <;> simp [kmTable2, kmTable3, mkMultiTableau]; all_goals norm_num
  · fin_cases r <;> fin_cases j <;> simp [kmTable2, kmTable3, mkMultiTableau]; norm_num

/-- Table 4 (`kmTable4`) equals `kmTable3` pivoted on 0-indexed row `2` (constraint row `3`),
column `5` (`.inl 4`). -/
theorem kmTable3_pivot : kmTable3.pivotStep 2 (.inl 4) = kmTable4 := by
  refine tableau_eq_of_entries _ _ (fun i ↦ ?_) (fun j ↦ ?_) (fun r i ↦ ?_) (fun r j ↦ ?_)
  · fin_cases i <;> simp [kmTable3, kmTable4, mkMultiTableau]; all_goals norm_num
  · fin_cases j <;> simp [kmTable3, kmTable4, mkMultiTableau]; all_goals norm_num
  · fin_cases r <;> fin_cases i <;> simp [kmTable3, kmTable4, mkMultiTableau]; all_goals norm_num
  · fin_cases r <;> fin_cases j <;> simp [kmTable3, kmTable4, mkMultiTableau]; all_goals norm_num

/-- Exact pivot verification for Table 4 (`main.tex:357`): pivoting `kmTable3` on 0-indexed row `2`
(constraint row `3`), column `5` (`y₂`, `.inl 4`) yields `0` in 0-indexed row `0` (constraint row
`1`), column `7` (`y₄`, `.inl 6`) rather than `0,5`. -/
theorem kmTable3_pivot_row0_col6 : (kmTable3.pivotStep 2 (.inl 4)).mat 0 (.inl 6) = 0 := by
  simp [kmTable3, mkMultiTableau]

/-- Table 5 (`kmTable5`) equals `kmTable4` pivoted on 0-indexed row `1`, column `4` (`.inl 3`). -/
theorem kmTable4_pivot : kmTable4.pivotStep 1 (.inl 3) = kmTable5 := by
  refine tableau_eq_of_entries _ _ (fun i ↦ ?_) (fun j ↦ ?_) (fun r i ↦ ?_) (fun r j ↦ ?_)
  · fin_cases i <;> simp [kmTable4, kmTable5, mkMultiTableau]; all_goals norm_num
  · fin_cases j <;> simp [kmTable4, kmTable5, mkMultiTableau]; all_goals norm_num
  · fin_cases r <;> fin_cases i <;> simp [kmTable4, kmTable5, mkMultiTableau]; norm_num
  · fin_cases r <;> fin_cases j <;> simp [kmTable4, kmTable5, mkMultiTableau]; norm_num

/-- Table 6 (`kmTable6`) equals `kmTable5` pivoted on 0-indexed row `0`, column `2` (`.inl 1`). -/
theorem kmTable5_pivot : kmTable5.pivotStep 0 (.inl 1) = kmTable6 := by
  refine tableau_eq_of_entries _ _ (fun i ↦ ?_) (fun j ↦ ?_) (fun r i ↦ ?_) (fun r j ↦ ?_)
  · fin_cases i <;> simp [kmTable5, kmTable6, mkMultiTableau]; all_goals norm_num
  · fin_cases j <;> simp [kmTable5, kmTable6, mkMultiTableau]; all_goals norm_num
  · fin_cases r <;> fin_cases i <;> simp [kmTable5, kmTable6, mkMultiTableau]
  · fin_cases r <;> fin_cases j <;> simp [kmTable5, kmTable6, mkMultiTableau]

/-- Table 7 (`kmTable7`) equals `kmTable6` pivoted on 0-indexed row `2`, column `10` (`.inr 2`). -/
theorem kmTable6_pivot : kmTable6.pivotStep 2 (.inr 2) = kmTable7 := by
  refine tableau_eq_of_entries _ _ (fun i ↦ ?_) (fun j ↦ ?_) (fun r i ↦ ?_) (fun r j ↦ ?_)
  · fin_cases i <;> simp [kmTable6, kmTable7, mkMultiTableau]; all_goals norm_num
  · fin_cases j <;> simp [kmTable6, kmTable7, mkMultiTableau]; norm_num
  · fin_cases r <;> fin_cases i <;> simp [kmTable6, kmTable7, mkMultiTableau]; all_goals norm_num
  · fin_cases r <;> fin_cases j <;> simp [kmTable6, kmTable7, mkMultiTableau]; all_goals norm_num

/-- Table 8 (`kmTable8`) equals `kmTable7` pivoted on 0-indexed row `1`, column `9` (`.inr 1`). -/
theorem kmTable7_pivot : kmTable7.pivotStep 1 (.inr 1) = kmTable8 := by
  refine tableau_eq_of_entries _ _ (fun i ↦ ?_) (fun j ↦ ?_) (fun r i ↦ ?_) (fun r j ↦ ?_)
  · fin_cases i <;> simp [kmTable7, kmTable8, mkMultiTableau]; all_goals norm_num
  · fin_cases j <;> simp [kmTable7, kmTable8, mkMultiTableau]; norm_num
  · fin_cases r <;> fin_cases i <;> simp [kmTable7, kmTable8, mkMultiTableau]; all_goals norm_num
  · fin_cases r <;> fin_cases j <;> simp [kmTable7, kmTable8, mkMultiTableau]; all_goals norm_num

/-- Table 9 (`kmTable9`) equals `kmTable8` pivoted on 0-indexed row `0`, column `1` (`.inl 0`). -/
theorem kmTable8_pivot : kmTable8.pivotStep 0 (.inl 0) = kmTable9 := by
  refine tableau_eq_of_entries _ _ (fun i ↦ ?_) (fun j ↦ ?_) (fun r i ↦ ?_) (fun r j ↦ ?_)
  · fin_cases i <;> simp [kmTable8, kmTable9, mkMultiTableau]; all_goals norm_num
  · fin_cases j <;> simp [kmTable8, kmTable9, mkMultiTableau]; all_goals norm_num
  · fin_cases r <;> fin_cases i <;> simp [kmTable8, kmTable9, mkMultiTableau]
  · fin_cases r <;> fin_cases j <;> simp [kmTable8, kmTable9, mkMultiTableau]

/-! #### Slice for `target = 500` (Tables 1–5) -/

/-- Table 1 restricted to the `-z ≥ 500` system. -/
def km500Table1 : SimplexTableau (Fin 5) (Fin 4) ℚ := sliceMultiTableau 2 kmTable1

/-- Table 2 restricted to the `-z ≥ 500` system. -/
def km500Table2 : SimplexTableau (Fin 5) (Fin 4) ℚ := sliceMultiTableau 2 kmTable2

/-- Table 3 restricted to the `-z ≥ 500` system. -/
def km500Table3 : SimplexTableau (Fin 5) (Fin 4) ℚ := sliceMultiTableau 2 kmTable3

/-- Table 4 restricted to the `-z ≥ 500` system. -/
def km500Table4 : SimplexTableau (Fin 5) (Fin 4) ℚ := sliceMultiTableau 2 kmTable4

/-- Table 5 restricted to the `-z ≥ 500` system. -/
def km500Table5 : SimplexTableau (Fin 5) (Fin 4) ℚ := sliceMultiTableau 2 kmTable5

/-- `km500Table1` coincides with `initialTableau kmAugmentedA (kmAugmentedB 500)`. -/
theorem km500Table1_eq_initial :
    km500Table1 = initialTableau kmAugmentedA (kmAugmentedB 500) := by
  refine tableau_eq_of_entries _ _ (fun i ↦ ?_) (fun j ↦ ?_) (fun r i ↦ ?_) (fun r j ↦ ?_)
  · fin_cases i <;> rfl
  · fin_cases j <;> rfl
  · fin_cases r <;> fin_cases i <;> rfl
  · fin_cases r <;> fin_cases j <;> rfl

/-- `km500Table2` equals `km500Table1` pivoted on `(0, .inl 4)`. -/
theorem km500Table1_pivot : km500Table1.pivotStep 0 (.inl 4) = km500Table2 := by
  rw [km500Table1, km500Table2, ← kmTable1_pivot]
  exact (sliceMultiTableau_pivotStep_other 2 kmTable1 0 (.inl 2) (.inl 4)
    (fun _ ↦ rfl) rfl).symm

/-- `km500Table3` equals `km500Table2` pivoted on `(3, .inl 3)`. -/
theorem km500Table2_pivot : km500Table2.pivotStep 3 (.inl 3) = km500Table3 := by
  rw [km500Table2, km500Table3, ← kmTable2_pivot]
  exact (sliceMultiTableau_pivotStep_other 2 kmTable2 3 (.inl 6) (.inl 3)
    (fun _ ↦ rfl) rfl).symm

/-- `km500Table4` equals `km500Table3` pivoted on `(2, .inl 1)`. -/
theorem km500Table3_pivot : km500Table3.pivotStep 2 (.inl 1) = km500Table4 := by
  rw [km500Table3, km500Table4, ← kmTable3_pivot]
  exact (sliceMultiTableau_pivotStep_other 2 kmTable3 2 (.inl 4) (.inl 1)
    (fun _ ↦ rfl) rfl).symm

/-- `km500Table5` equals `km500Table4` pivoted on `(1, .inl 0)`. -/
theorem km500Table4_pivot : km500Table4.pivotStep 1 (.inl 0) = km500Table5 := by
  rw [km500Table4, km500Table5, ← kmTable4_pivot]
  exact (sliceMultiTableau_pivotStep_other 2 kmTable4 1 (.inl 3) (.inl 0)
    (fun _ ↦ rfl) rfl).symm

/-- `km500Table5` is a valid basic tableau for `target = 500` with basic columns `(y₅, y₁, y₂, y₄)`.
-/
theorem isBasicTableau_km500Table5 :
    IsBasicTableau kmAugmentedA (kmAugmentedB 500) km500Table5
      ![.inl 4, .inl 0, .inl 1, .inl 3] := by
  have h0 := isBasicTableau_initialTableau kmAugmentedA (kmAugmentedB 500)
  rw [← km500Table1_eq_initial] at h0
  have h1 := h0.pivotStep (r := 0) (pCol := .inl 4)
    (by simp [km500Table1, kmTable1, mkMultiTableau, sliceMultiTableau, sliceIdx])
  rw [km500Table1_pivot] at h1
  have h2 := h1.pivotStep (r := 3) (pCol := .inl 3)
    (by simp [km500Table2, kmTable2, mkMultiTableau, sliceMultiTableau, sliceIdx])
  rw [km500Table2_pivot] at h2
  have h3 := h2.pivotStep (r := 2) (pCol := .inl 1)
    (by simp [km500Table3, kmTable3, mkMultiTableau, sliceMultiTableau, sliceIdx])
  rw [km500Table3_pivot] at h3
  have h4 := h3.pivotStep (r := 1) (pCol := .inl 0)
    (by simp [km500Table4, kmTable4, mkMultiTableau, sliceMultiTableau, sliceIdx])
  rw [km500Table4_pivot] at h4
  convert h4 using 1
  ext r
  fin_cases r <;> rfl

/-- The primal candidate extracted from Table 5 equals `kmSol500 = (5, 5, 65 / 2, 375)ᵀ`. -/
theorem km500Table5_extractedPrimal : km500Table5.extractedPrimal = kmSol500 := by
  ext j
  fin_cases j <;> simp [km500Table5, kmTable5, mkMultiTableau, sliceMultiTableau,
    SimplexTableau.extractedPrimal_def, kmSol500]; norm_num

/-- Every `w`-row entry of `km500Table5` is non-positive. -/
theorem km500Table5_wRow_nonpos : ∀ col, km500Table5.wRow col ≤ 0 := by
  intro col
  cases col with
  | inl i =>
    fin_cases i <;>
      simp [km500Table5, kmTable5, mkMultiTableau, sliceMultiTableau, sliceIdx]; norm_num
  | inr j =>
    fin_cases j <;>
      simp [km500Table5, kmTable5, mkMultiTableau, sliceMultiTableau]; norm_num

/-- Tableau optimality certificate for `kmSol500` derived directly from `km500Table5`. -/
theorem isIneqPrimalFeasible_kmSol500_of_tableau :
    LinearProgramming.IsIneqPrimalFeasible kmAugmentedA (kmAugmentedB 500) kmSol500 := by
  rw [← km500Table5_extractedPrimal]
  exact isBasicTableau_km500Table5.isIneqPrimalFeasible_extractedPrimal_iff.mp
    km500Table5_wRow_nonpos

/-! #### Slice for `target = 600` (Tables 5–8) -/

/-- Table 5 restricted to the `-z ≥ 600` system before activating column 2. -/
def km600Table5 : SimplexTableau (Fin 5) (Fin 4) ℚ := sliceMultiTableau 1 kmTable5

/-- Table 6 restricted to the `-z ≥ 600` system. -/
def km600Table6 : SimplexTableau (Fin 5) (Fin 4) ℚ := sliceMultiTableau 1 kmTable6

/-- Table 7 restricted to the `-z ≥ 600` system. -/
def km600Table7 : SimplexTableau (Fin 5) (Fin 4) ℚ := sliceMultiTableau 1 kmTable7

/-- Table 8 restricted to the `-z ≥ 600` system. -/
def km600Table8 : SimplexTableau (Fin 5) (Fin 4) ℚ := sliceMultiTableau 1 kmTable8

/-- `km600Table6` equals `km600Table5` pivoted on `(0, .inl 4)`. -/
theorem km600Table5_pivot : km600Table5.pivotStep 0 (.inl 4) = km600Table6 := by
  rw [km600Table5, km600Table6, ← kmTable5_pivot]
  exact (sliceMultiTableau_pivotStep_other 1 kmTable5 0 (.inl 1) (.inl 4)
    (fun _ ↦ rfl) rfl).symm

/-- `km600Table7` equals `km600Table6` pivoted on `(2, .inr 2)`. -/
theorem km600Table6_pivot : km600Table6.pivotStep 2 (.inr 2) = km600Table7 := by
  rw [km600Table6, km600Table7, ← kmTable6_pivot]
  exact (sliceMultiTableau_pivotStep_other 1 kmTable6 2 (.inr 2) (.inr 2)
    (fun _ ↦ rfl) rfl).symm

/-- `km600Table8` equals `km600Table7` pivoted on `(1, .inr 1)`. -/
theorem km600Table7_pivot : km600Table7.pivotStep 1 (.inr 1) = km600Table8 := by
  rw [km600Table7, km600Table8, ← kmTable7_pivot]
  exact (sliceMultiTableau_pivotStep_other 1 kmTable7 1 (.inr 1) (.inr 1)
    (fun _ ↦ rfl) rfl).symm

private lemma kmAugmentedB_update_add (target δ target' : ℚ) (h : target + δ = target') :
    Function.update (kmAugmentedB target) 4 (kmAugmentedB target 4 + δ) =
      kmAugmentedB target' := by
  ext i
  fin_cases i <;> simp [kmAugmentedB, h]

/-- Updating column `.inl 4` of `km500Table5` by `+100` yields `km600Table5`. -/
theorem km500Table5_updateWRowInl : km500Table5.updateWRowInl 4 100 = km600Table5 := by
  refine tableau_eq_of_entries _ _ (fun i ↦ ?_) (fun j ↦ ?_) (fun r i ↦ ?_) (fun r j ↦ ?_)
  · fin_cases i <;>
      simp [km500Table5, km600Table5, kmTable5, mkMultiTableau, sliceMultiTableau, sliceIdx]
  · fin_cases j <;>
      simp [km500Table5, km600Table5, kmTable5, mkMultiTableau, sliceMultiTableau]
  · fin_cases r <;> fin_cases i <;>
      simp [km500Table5, km600Table5, kmTable5, mkMultiTableau, sliceMultiTableau, sliceIdx]
  · fin_cases r <;> fin_cases j <;>
      simp [km500Table5, km600Table5, kmTable5, mkMultiTableau, sliceMultiTableau]

/-- `km600Table6` is a valid basic tableau for `target = 600` with basic columns
`(y₅, y₁, y₂, y₄)`, obtained from `km500Table5` by updating the target column by `+100` and
re-pivoting on `(0, .inl 4)`. -/
theorem isBasicTableau_km600Table6 :
    IsBasicTableau kmAugmentedA (kmAugmentedB 600) km600Table6
      ![.inl 4, .inl 0, .inl 1, .inl 3] := by
  have h := isBasicTableau_km500Table5.updateWRowInl_pivotStep 0 4 rfl 100
  rw [kmAugmentedB_update_add 500 100 600 (by norm_num), km500Table5_updateWRowInl,
    km600Table5_pivot] at h
  exact h

/-- `km600Table7` is a valid basic tableau for `target = 600` with basic columns
`(y₅, y₁, s₃, y₄)`. -/
theorem isBasicTableau_km600Table7 :
    IsBasicTableau kmAugmentedA (kmAugmentedB 600) km600Table7
      ![.inl 4, .inl 0, .inr 2, .inl 3] := by
  have h := isBasicTableau_km600Table6.pivotStep (r := 2) (pCol := .inr 2)
    (by simp [km600Table6, kmTable6, mkMultiTableau, sliceMultiTableau])
  rw [km600Table6_pivot] at h
  convert h using 1
  ext r
  fin_cases r <;> rfl

/-- `km600Table8` is a valid basic tableau for `target = 600` with basic columns `(y₅, s₂, s₃, y₄)`.
-/
theorem isBasicTableau_km600Table8 :
    IsBasicTableau kmAugmentedA (kmAugmentedB 600) km600Table8
      ![.inl 4, .inr 1, .inr 2, .inl 3] := by
  have h := isBasicTableau_km600Table7.pivotStep (r := 1) (pCol := .inr 1)
    (by simp [km600Table7, kmTable7, mkMultiTableau, sliceMultiTableau])
  rw [km600Table7_pivot] at h
  convert h using 1
  ext r
  fin_cases r <;> rfl

/-- The primal candidate extracted from Table 8 equals `kmSol600 = (25 / 8, 0, 0, 575)ᵀ`. -/
theorem km600Table8_extractedPrimal : km600Table8.extractedPrimal = kmSol600 := by
  ext j
  fin_cases j <;> simp [km600Table8, kmTable8, mkMultiTableau, sliceMultiTableau,
    SimplexTableau.extractedPrimal_def, kmSol600]; norm_num

/-- Every `w`-row entry of `km600Table8` is non-positive. -/
theorem km600Table8_wRow_nonpos : ∀ col, km600Table8.wRow col ≤ 0 := by
  intro col
  cases col with
  | inl i =>
    fin_cases i <;>
      simp [km600Table8, kmTable8, mkMultiTableau, sliceMultiTableau, sliceIdx]; all_goals norm_num
  | inr j =>
    fin_cases j <;>
      simp [km600Table8, kmTable8, mkMultiTableau, sliceMultiTableau]; norm_num

/-- Tableau optimality certificate for `kmSol600` derived directly from `km600Table8`. -/
theorem isIneqPrimalFeasible_kmSol600_of_tableau :
    LinearProgramming.IsIneqPrimalFeasible kmAugmentedA (kmAugmentedB 600) kmSol600 := by
  rw [← km600Table8_extractedPrimal]
  exact isBasicTableau_km600Table8.isIneqPrimalFeasible_extractedPrimal_iff.mp
    km600Table8_wRow_nonpos

/-! #### Slice for `target = 700` (Tables 8–9) and infeasibility certificate -/

/-- Table 8 restricted to the `-z ≥ 700` system before activating column 1. -/
def km700Table8 : SimplexTableau (Fin 5) (Fin 4) ℚ := sliceMultiTableau 0 kmTable8

/-- Table 9 restricted to the `-z ≥ 700` system. -/
def km700Table9 : SimplexTableau (Fin 5) (Fin 4) ℚ := sliceMultiTableau 0 kmTable9

/-- `km700Table9` equals `km700Table8` pivoted on `(0, .inl 4)`. -/
theorem km700Table8_pivot : km700Table8.pivotStep 0 (.inl 4) = km700Table9 := by
  rw [km700Table8, km700Table9, ← kmTable8_pivot]
  exact (sliceMultiTableau_pivotStep_other 0 kmTable8 0 (.inl 0) (.inl 4)
    (fun _ ↦ rfl) rfl).symm

/-- Updating column `.inl 4` of `km600Table8` by `+100` yields `km700Table8`. -/
theorem km600Table8_updateWRowInl : km600Table8.updateWRowInl 4 100 = km700Table8 := by
  refine tableau_eq_of_entries _ _ (fun i ↦ ?_) (fun j ↦ ?_) (fun r i ↦ ?_) (fun r j ↦ ?_)
  · fin_cases i <;>
      simp [km600Table8, km700Table8, kmTable8, mkMultiTableau, sliceMultiTableau, sliceIdx]
  · fin_cases j <;>
      simp [km600Table8, km700Table8, kmTable8, mkMultiTableau, sliceMultiTableau]
  · fin_cases r <;> fin_cases i <;>
      simp [km600Table8, km700Table8, kmTable8, mkMultiTableau, sliceMultiTableau, sliceIdx]
  · fin_cases r <;> fin_cases j <;>
      simp [km600Table8, km700Table8, kmTable8, mkMultiTableau, sliceMultiTableau]

/-- `km700Table9` is a valid basic tableau for `target = 700` with basic columns `(y₅, s₂, s₃, y₄)`,
obtained from `km600Table8` by updating the target column by `+100` and re-pivoting on
`(0, .inl 4)`. -/
theorem isBasicTableau_km700Table9 :
    IsBasicTableau kmAugmentedA (kmAugmentedB 700) km700Table9
      ![.inl 4, .inr 1, .inr 2, .inl 3] := by
  have h := isBasicTableau_km600Table8.updateWRowInl_pivotStep 0 4 rfl 100
  rw [kmAugmentedB_update_add 600 100 700 (by norm_num), km600Table8_updateWRowInl,
    km700Table8_pivot] at h
  exact h

/-- Column 8 (`Sum.inr 0`, `s₁`) of Table 9 has `w`-row entry `75 / 8 = 9.375 > 0`. -/
theorem km700Table9_wRow_inr0 : km700Table9.wRow (.inr 0) = 75 / 8 := by
  simp [km700Table9, kmTable9, mkMultiTableau, sliceMultiTableau]

/-- Column 8 (`Sum.inr 0`, `s₁`) of Table 9 has non-positive entries
`(-1 / 8, -1 / 2, -1 / 4, -1 / 8)ᵀ`. -/
theorem km700Table9_col_inr0 (j : Fin 4) : km700Table9.mat j (.inr 0) ≤ 0 := by
  fin_cases j <;>
    simp [km700Table9, kmTable9, mkMultiTableau, sliceMultiTableau]; all_goals norm_num

/-- The auxiliary dual problem for `-z ≥ 700` is unbounded above, certified by column 8 of
Table 9. -/
theorem km700_auxDual_unbounded (M : ℚ) :
    ∃ y s, IsAuxDualFeasible kmAugmentedA y s ∧ M < kmAugmentedB 700 ⬝ᵥ y :=
  isBasicTableau_km700Table9.auxDual_unbounded_of_unboundedColumn
    (by rw [km700Table9_wRow_inr0]; norm_num) km700Table9_col_inr0 M

/-- The augmented Klee–Minty inequality system with `-z ≥ 700` is contradictory (infeasible). -/
theorem km700_infeasible :
    ¬ ∃ x, LinearProgramming.IsIneqPrimalFeasible kmAugmentedA (kmAugmentedB 700) x :=
  (auxDual_unbounded_iff_infeasible kmAugmentedA (kmAugmentedB 700)).mp km700_auxDual_unbounded

/-! ### Sharp feasibility threshold `target ≤ 625` -/

/-- Exact feasibility characterization for the target-constrained Klee–Minty inequality system:
`kmAugmentedA *ᵥ x ≥ kmAugmentedB target, x ≥ 0` is feasible if and only if `target ≤ 625`. -/
theorem exists_kmAugmented_feasible_iff (target : ℚ) :
    (∃ x, LinearProgramming.IsIneqPrimalFeasible kmAugmentedA (kmAugmentedB target) x) ↔
      target ≤ 625 := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hle ↦ ⟨kmOptSol, fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · have hxkm : LinearProgramming.IsIneqPrimalFeasible kmA kmb x := by
      refine ⟨fun i ↦ ?_, hx.nonneg⟩
      have hi := hx.le_mulVec ⟨i.1, by omega⟩
      fin_cases i <;>
        simpa [kmA, kmb, kmAugmentedA, kmAugmentedB, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
          using hi
    have h4 := hx.le_mulVec 4
    have hopt := neg_625_le_kmc_dotProduct hxkm
    simp [kmAugmentedA, kmAugmentedB, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h4
    simp only [kmc, dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hopt
    linarith
  · fin_cases i
    · simp [kmAugmentedA, kmAugmentedB, kmOptSol, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [kmAugmentedA, kmAugmentedB, kmOptSol, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [kmAugmentedA, kmAugmentedB, kmOptSol, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [kmAugmentedA, kmAugmentedB, kmOptSol, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [kmAugmentedA, kmAugmentedB, kmOptSol, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      linarith
  · fin_cases j <;> simp [kmOptSol]

end Papers.arxiv_2305_03730
