module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, Armend Salihu, "Laplace Method
   for calculate the Determinant of cubic-matrix of order 2 and order 3", arXiv:2307.00775 (v1),
   https://arxiv.org/abs/2307.00775, DOI: https://doi.org/10.55549/epstem.1566170. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00775.LaplaceOrder2And3
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.NormNum

/-!
# Worked Examples (`Examples 1–6`) and Compiling Discrepancy Witnesses

Formalization of all six worked real-valued examples (`Examples 1–6`) in Sections 2–4 of Orgest
Zaka and Armend Salihu, *Laplace Method for calculate the Determinant of cubic-matrix of order 2
and order 3*, `arXiv:2307.00775v1` (`math.GM`), together with compiling witnesses on those same
`ℝ`-valued cubic matrices illustrating the sign discrepancies documented in
`README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2307_00775.example1Matrix`, `Papers.arxiv_2307_00775.cubicDet_example1Matrix`:
  order-`2` real cubic matrix of Examples 1 and 5 and proof that `cubicDet example1Matrix = -3`.
* `Papers.arxiv_2307_00775.example2Matrix`, `Papers.arxiv_2307_00775.cubicDet_example2Matrix`:
  order-`3` real cubic matrix of Examples 2, 3, 4, and 6 and proof that
  `cubicDet example2Matrix = 326`.
* `Papers.arxiv_2307_00775.minor_example2Matrix_0_0_0`,
  `Papers.arxiv_2307_00775.minor_example2Matrix_0_1_2`: Example 3 minors `M_{111} = -13` and
  `M_{123} = 1`.
* `Papers.arxiv_2307_00775.cofactor_example2Matrix_0_0_0`,
  `Papers.arxiv_2307_00775.cofactor_example2Matrix_0_1_2`: Example 4 cofactors `C_{111} = 13`
  and `C_{123} = 1`.
* `Papers.arxiv_2307_00775.example5_all_expansions`: Example 5 verification that all `6`
  Laplace expansions (`i = 1, 2`, `j = 1, 2`, `k = 1, 2`) of `example1Matrix` equal `-3`.
* `Papers.arxiv_2307_00775.example6_all_expansions`: Example 6 verification that all `9`
  Laplace expansions (`i = 1, 2, 3`, `j = 1, 2, 3`, `k = 1, 2, 3`) of `example2Matrix` equal
  `326`.
* `Papers.arxiv_2307_00775.example1_unadjusted_cofactor_ne`,
  `Papers.arxiv_2307_00775.example2_unadjusted_cofactor_ne`,
  `Papers.arxiv_2307_00775.example1_algorithmP1_slice1_ne`,
  `Papers.arxiv_2307_00775.example2_algorithmP1_slice1_ne`: compiling witnesses over `ℝ`
  for `README.md#formalization-notes`.

## Source correspondence

* Section 2.3, Example 1: `example1Matrix`, `cubicDet_example1Matrix`.
* Section 2.3, Example 2: `example2Matrix`, `cubicDet_example2Matrix`.
* Section 3.1, Example 3: `minor_example2Matrix_0_0_0`, `minor_example2Matrix_0_1_2`.
* Section 3.2, Example 4: `cofactor_example2Matrix_0_0_0`, `cofactor_example2Matrix_0_1_2`.
* Section 4.1, Example 5: `example5_all_expansions`.
* Section 4.2, Example 6: `example6_all_expansions`.
-/

@[expose] public section

namespace Papers.arxiv_2307_00775

open Finset

/-! ### 1. Order-2 Worked Matrix (`Examples 1 and 5`) -/

section Order2Examples

/-- The `2 × 2 × 2` real cubic matrix from Examples 1 and 5:
vertical layer `k = 0` is `[[4, -3], [-1, 5]]` and vertical layer `k = 1` is
`[[-2, 4], [-7, 3]]`. -/
def example1Matrix : CubicMatrix 2 ℝ := fun i j k ↦
  match i.val, j.val, k.val with
  | 0, 0, 0 => 4
  | 0, 1, 0 => -3
  | 1, 0, 0 => -1
  | 1, 1, 0 => 5
  | 0, 0, 1 => -2
  | 0, 1, 1 => 4
  | 1, 0, 1 => -7
  | 1, 1, 1 => 3
  | _, _, _ => 0

/-- **Example 1**: `cubicDet example1Matrix = -3`. -/
theorem cubicDet_example1Matrix : cubicDet example1Matrix = -3 := by
  rw [cubicDet_two_eq, cubicDet2_def]
  simp only [example1Matrix, Fin.val_zero, Fin.val_one]
  norm_num

/-- **Example 5**: all six Laplace expansions (`L_1` for `i = 0, 1`,
`L_2` for `j = 0, 1`, and `L_3` for `k = 0, 1`) of `example1Matrix` equal `-3`. -/
theorem example5_all_expansions :
    (∀ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
      example1Matrix i j k * laplaceCofactor example1Matrix i j k = -3) ∧
    (∀ j : Fin 2, ∑ i : Fin 2, ∑ k : Fin 2,
      example1Matrix i j k * laplaceCofactor example1Matrix i j k = -3) ∧
    (∀ k : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
      example1Matrix i j k * laplaceCofactor example1Matrix i j k = -3) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩
  · rw [← cubicDet_eq_sum_horizontalLayer, cubicDet_example1Matrix]
  · rw [← cubicDet_eq_sum_verticalPage, cubicDet_example1Matrix]
  · rw [← cubicDet_eq_sum_verticalLayer, cubicDet_example1Matrix]

/-- **Counterexample on Example 1 (`README.md#formalization-notes`)**: using Definition 5's
unadjusted `cofactor`
along the first horizontal layer (`i = 0`, 1-based `i = 1`) of `example1Matrix` yields `+3` rather
than `cubicDet example1Matrix = -3`. -/
theorem example1_unadjusted_cofactor_ne :
    (∑ j : Fin 2, ∑ k : Fin 2, example1Matrix 0 j k * cofactor example1Matrix 0 j k = 3) ∧
    (cubicDet example1Matrix = -3) ∧
    (∑ j : Fin 2, ∑ k : Fin 2, example1Matrix 0 j k * cofactor example1Matrix 0 j k ≠
      cubicDet example1Matrix) := by
  have h1 : ∑ j : Fin 2, ∑ k : Fin 2, example1Matrix 0 j k * cofactor example1Matrix 0 j k = 3 := by
    rw [sum_horizontalLayer_mul_cofactor, cubicDet_example1Matrix]
    norm_num
  exact ⟨h1, cubicDet_example1Matrix, by rw [h1, cubicDet_example1Matrix]; norm_num⟩

/-- **Counterexample on Example 1 for Algorithm P 1 (`README.md#formalization-notes`)**: evaluating
the literal
Algorithm P 1 horizontal recurrence at slice index `s = 1` (1-based `x_1 = 2`) yields `+3` rather
than `cubicDet example1Matrix = -3`. -/
theorem example1_algorithmP1_slice1_ne :
    (det3DLaplaceLiteralP1Horizontal 1 example1Matrix = 3) ∧
    (cubicDet example1Matrix = -3) ∧
    (det3DLaplaceLiteralP1Horizontal 1 example1Matrix ≠ cubicDet example1Matrix) := by
  have h1 : det3DLaplaceLiteralP1Horizontal 1 example1Matrix = 3 := by
    rw [det3DLaplaceLiteralP1Horizontal_eq, cubicDet_example1Matrix]
    norm_num
  exact ⟨h1, cubicDet_example1Matrix, by rw [h1, cubicDet_example1Matrix]; norm_num⟩

end Order2Examples

/-! ### 2. Order-3 Worked Matrix (`Examples 2, 3, 4, and 6`) -/

section Order3Examples

/-- The `3 × 3 × 3` real cubic matrix from Examples 2, 3, 4, and 6:
- vertical layer `k = 0`: `[[3, 0, -4], [2, 5, -1], [0, 3, -2]]`,
- vertical layer `k = 1`: `[[-2, 4, 0], [-3, 0, 3], [-3, 2, 5]]`,
- vertical layer `k = 2`: `[[5, 1, 0], [3, 1, 2], [0, 4, 3]]`. -/
def example2Matrix : CubicMatrix 3 ℝ := fun i j k ↦
  match i.val, j.val, k.val with
  | 0, 0, 0 => 3
  | 0, 1, 0 => 0
  | 0, 2, 0 => -4
  | 1, 0, 0 => 2
  | 1, 1, 0 => 5
  | 1, 2, 0 => -1
  | 2, 0, 0 => 0
  | 2, 1, 0 => 3
  | 2, 2, 0 => -2
  | 0, 0, 1 => -2
  | 0, 1, 1 => 4
  | 0, 2, 1 => 0
  | 1, 0, 1 => -3
  | 1, 1, 1 => 0
  | 1, 2, 1 => 3
  | 2, 0, 1 => -3
  | 2, 1, 1 => 2
  | 2, 2, 1 => 5
  | 0, 0, 2 => 5
  | 0, 1, 2 => 1
  | 0, 2, 2 => 0
  | 1, 0, 2 => 3
  | 1, 1, 2 => 1
  | 1, 2, 2 => 2
  | 2, 0, 2 => 0
  | 2, 1, 2 => 4
  | 2, 2, 2 => 3
  | _, _, _ => 0

/-- **Example 2**: `cubicDet example2Matrix = 326`. -/
theorem cubicDet_example2Matrix : cubicDet example2Matrix = 326 := by
  rw [cubicDet_three_eq, cubicDet3_def]
  simp only [example2Matrix, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

/-- **Example 3 (part 1)**: the minor `M_{111}` (`minor example2Matrix 0 0 0`)
equals `-13`. -/
theorem minor_example2Matrix_0_0_0 : minor example2Matrix 0 0 0 = -13 := by
  rw [minor_def, cubicDet_two_eq, cubicDet2_def]
  simp only [submatrix3D_apply, example2Matrix, Fin.succAbove, Fin.lt_def, Fin.val_zero,
    Fin.val_one, Fin.val_succ, zero_add, Nat.not_lt_zero, ↓reduceIte]
  norm_num

/-- **Example 3 (part 2)**: the minor `M_{123}` (`minor example2Matrix 0 1 2`)
equals `1`. -/
theorem minor_example2Matrix_0_1_2 : minor example2Matrix 0 1 2 = 1 := by
  rw [minor_def, cubicDet_two_eq, cubicDet2_def]
  simp only [submatrix3D_apply, example2Matrix, Fin.succAbove, Fin.lt_def, Fin.val_zero,
    Fin.val_one, Fin.val_two, Fin.val_succ, zero_add, Nat.not_lt_zero, ↓reduceIte]
  norm_num

/-- **Example 4 (part 1)**: the cofactor `C_{111}`
(`cofactor example2Matrix 0 0 0`) equals `13`. -/
theorem cofactor_example2Matrix_0_0_0 : cofactor example2Matrix 0 0 0 = 13 := by
  rw [cofactor_def, minor_example2Matrix_0_0_0]
  norm_num

/-- **Example 4 (part 2)**: the cofactor `C_{123}`
(`cofactor example2Matrix 0 1 2`) equals `1`. -/
theorem cofactor_example2Matrix_0_1_2 : cofactor example2Matrix 0 1 2 = 1 := by
  rw [cofactor_def, minor_example2Matrix_0_1_2]
  norm_num

/-- **Example 6**: all nine Laplace expansions (`L_1` for `i = 0, 1, 2`,
`L_2` for `j = 0, 1, 2`, and `L_3` for `k = 0, 1, 2`) of `example2Matrix` equal `326`. -/
theorem example6_all_expansions :
    (∀ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      example2Matrix i j k * laplaceCofactor example2Matrix i j k = 326) ∧
    (∀ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
      example2Matrix i j k * laplaceCofactor example2Matrix i j k = 326) ∧
    (∀ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
      example2Matrix i j k * laplaceCofactor example2Matrix i j k = 326) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩
  · rw [← cubicDet_eq_sum_horizontalLayer, cubicDet_example2Matrix]
  · rw [← cubicDet_eq_sum_verticalPage, cubicDet_example2Matrix]
  · rw [← cubicDet_eq_sum_verticalLayer, cubicDet_example2Matrix]

/-- **Counterexample on Example 2 (`README.md#formalization-notes`)**: using Definition 5's
unadjusted `cofactor`
along the first horizontal layer (`i = 0`, 1-based `i = 1`) of `example2Matrix` yields `-326`
rather than `cubicDet example2Matrix = 326`. -/
theorem example2_unadjusted_cofactor_ne :
    (∑ j : Fin 3, ∑ k : Fin 3, example2Matrix 0 j k * cofactor example2Matrix 0 j k = -326) ∧
    (cubicDet example2Matrix = 326) ∧
    (∑ j : Fin 3, ∑ k : Fin 3, example2Matrix 0 j k * cofactor example2Matrix 0 j k ≠
      cubicDet example2Matrix) := by
  have h1 :
      ∑ j : Fin 3, ∑ k : Fin 3, example2Matrix 0 j k * cofactor example2Matrix 0 j k = -326 := by
    rw [sum_horizontalLayer_mul_cofactor, cubicDet_example2Matrix]
    norm_num
  exact ⟨h1, cubicDet_example2Matrix, by rw [h1, cubicDet_example2Matrix]; norm_num⟩

/-- **Counterexample on Example 2 for Algorithm P 1 (`README.md#formalization-notes`)**: evaluating
the literal
Algorithm P 1 horizontal recurrence at slice index `s = 1` (1-based `x_1 = 2`) yields `-326`
rather than `cubicDet example2Matrix = 326`. -/
theorem example2_algorithmP1_slice1_ne :
    (det3DLaplaceLiteralP1Horizontal 1 example2Matrix = -326) ∧
    (cubicDet example2Matrix = 326) ∧
    (det3DLaplaceLiteralP1Horizontal 1 example2Matrix ≠ cubicDet example2Matrix) := by
  have h1 : det3DLaplaceLiteralP1Horizontal 1 example2Matrix = -326 := by
    rw [det3DLaplaceLiteralP1Horizontal_eq, cubicDet_example2Matrix]
    norm_num
  exact ⟨h1, cubicDet_example2Matrix, by rw [h1, cubicDet_example2Matrix]; norm_num⟩

end Order3Examples

end Papers.arxiv_2307_00775
