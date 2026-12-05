module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armend Salihu, Orgest Zaka, "The
   Determinant of Cubic-Matrix of order 2 and order 3: Some basic Properties and Algorithms",
   arXiv:2306.13336 (v1), https://arxiv.org/abs/2306.13336v1, DOI:
   https://doi.org/10.55549/epstem.1605538. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2306_13336.Algorithms

import Mathlib.Tactic.NormNum

/-!
# Worked Real Examples, Discrepancy Checks, and Sharpness Witnesses

Formalization of all nine concrete real numerical examples from Armend Salihu and Orgest Zaka,
*The Determinant of Cubic-Matrix of order 2 and order 3: Some basic Properties and Algorithms*
(`arXiv:2306.13336v1`), together with explicit algorithm evaluations, non-vacuity witnesses,
distinct-swap sharpness witnesses, and Lean verifications of two printed-arithmetic discrepancies
in Examples 3 and 9.

## Main declarations

- `exampleOrder2`, `detOrder2_exampleOrder2`, `cubicDet_exampleOrder2`,
  `det3DDirect_exampleOrder2`, `det3DOptimized_exampleOrder2`: Example 1 ($2 \times 2 \times 2$,
  determinant $2$).
- `exampleOrder3`, `detOrder3_exampleOrder3`, `cubicDet_exampleOrder3`,
  `det3DDirect_exampleOrder3`, `det3DOptimized_exampleOrder3`: Example 2 ($3 \times 3 \times 3$,
  determinant $63$).
- `cubicDet_exampleOrder2_scaleHorizontal`, `cubicDet_exampleOrder2_scaleHorizontal_eq_three_mul`,
  `cubicDet_exampleOrder2_ne_three_mul_scaleHorizontal`: Example 3 ($6 = 3 \cdot 2$, plus
  disproof of the printed swapped relation $|A| = 3 \cdot |B|$).
- `cubicDet_exampleOrder2_swapHorizontal`, `cubicDet_exampleOrder3_swapHorizontal`:
  Examples 4 and 5 (horizontal-layer swaps preserving $2$ and $63$).
- `cubicDet_exampleOrder2_swapLateral`, `cubicDet_exampleOrder3_swapLateral`:
  Examples 6 and 7 (vertical-page swaps negating to $-2$ and $-63$).
- `cubicDet_exampleOrder2_swapFrontal`, `cubicDet_exampleOrder3_swapFrontal`,
  `example9_printed_sum_ne_det`, `example9_repaired_sum_eq_det`: Examples 8 and 9
  (vertical-layer swaps negating to $-2$ and $-63$, plus verification of the printed sum
  discrepancy in Example 9).
- `cubicDet_exampleOrder2_zeroHorizontal`, `cubicDet_exampleOrder2_swapLateral_self_ne_neg`,
  `cubicDet_exampleOrder2_swapFrontal_self_ne_neg`: zero-plane and distinct-swap sharpness
  witnesses.

## Source correspondence

Compiled source: `SalihuZaka-paper1-22Jun2023.tex`
(`arXiv:2306.13336v1`):

- Section 2.1, Example 1 (L204–235): `exampleOrder2`, `detOrder2_exampleOrder2`,
  `cubicDet_exampleOrder2`.
- Section 2.1, Example 2 (L297–336): `exampleOrder3`, `detOrder3_exampleOrder3`,
  `cubicDet_exampleOrder3`.
- Section 3, Example 3 (L1271–1287): `cubicDet_exampleOrder2_scaleHorizontal`,
  `cubicDet_exampleOrder2_scaleHorizontal_eq_three_mul`,
  `cubicDet_exampleOrder2_ne_three_mul_scaleHorizontal`.
- Section 3, Example 4 (L1401–1434): `cubicDet_exampleOrder2_swapHorizontal`.
- Section 3, Example 5 (L1437–1474): `cubicDet_exampleOrder3_swapHorizontal`.
- Section 3, Example 6 (L1766–1797): `cubicDet_exampleOrder2_swapLateral`.
- Section 3, Example 7 (L1799–1836): `cubicDet_exampleOrder3_swapLateral`.
- Section 3, Example 8 (L1838–1871): `cubicDet_exampleOrder2_swapFrontal`.
- Section 3, Example 9 (L1873–1910): `cubicDet_exampleOrder3_swapFrontal`,
  `example9_printed_sum_ne_det`, `example9_repaired_sum_eq_det`.

## Formalization Notes

Two printed arithmetic/notation discrepancies in Section 3 examples are documented in
`README.md#formalization-notes` and verified here:
1. Example 3 (L1286) prints $|A| = 3 \cdot |B|$ instead of $|B| = 3 \cdot |A|$
   (`cubicDet_exampleOrder2_ne_three_mul_scaleHorizontal`).
2. Example 9 (L1906) prints the intermediate sum $-6 + 3 - 24 - 24 - 10 - 6 + 6 - 10 - 4 - 4$
   (which evaluates to $-79$) instead of $+4 + 4$ for the last two terms, while stating the
   correct determinant value $-63$ (`example9_printed_sum_ne_det`, `example9_repaired_sum_eq_det`).
-/

public section

namespace Papers.arxiv_2306_13336

/-! ### 1. Concrete Order-2 and Order-3 Real Cubic Matrices -/

/-- The concrete $2 \times 2 \times 2$ real cubic matrix from Example 1, with frontal slices
`[[2, 1], [3, 5]]` and `[[4, 7], [3, 2]]`. -/
def exampleOrder2 : TubalTensor.Tensor3 ℝ 2 2 2 :=
  ofFrontalSlices fun k ↦ Matrix.of fun i j ↦
    match k.val, i.val, j.val with
    | 0, 0, 0 => 2
    | 0, 0, 1 => 1
    | 0, 1, 0 => 3
    | 0, 1, 1 => 5
    | 1, 0, 0 => 4
    | 1, 0, 1 => 7
    | 1, 1, 0 => 3
    | 1, 1, 1 => 2
    | _, _, _ => 0

/-- Definitional expansion of `exampleOrder2`. -/
theorem exampleOrder2_def :
    exampleOrder2 = ofFrontalSlices fun k ↦ Matrix.of fun i j ↦
      match k.val, i.val, j.val with
      | 0, 0, 0 => 2
      | 0, 0, 1 => 1
      | 0, 1, 0 => 3
      | 0, 1, 1 => 5
      | 1, 0, 0 => 4
      | 1, 0, 1 => 7
      | 1, 1, 0 => 3
      | 1, 1, 1 => 2
      | _, _, _ => 0 := by rfl

@[simp]
theorem exampleOrder2_apply (i j k : Fin 2) :
    exampleOrder2 i j k =
      match k.val, i.val, j.val with
      | 0, 0, 0 => 2
      | 0, 0, 1 => 1
      | 0, 1, 0 => 3
      | 0, 1, 1 => 5
      | 1, 0, 0 => 4
      | 1, 0, 1 => 7
      | 1, 1, 0 => 3
      | 1, 1, 1 => 2
      | _, _, _ => 0 := by
  rw [exampleOrder2_def, ofFrontalSlices_apply]
  rfl

/-- The concrete $3 \times 3 \times 3$ real cubic matrix from Example 2, with frontal slices
`[[1, 4, 2], [2, 0, 0], [0, 4, 2]]`, `[[3, 1, 3], [5, 1, 3], [3, 2, 0]]`, and
`[[2, 1, 0], [0, 1, 0], [2, 1, 0]]`. -/
def exampleOrder3 : TubalTensor.Tensor3 ℝ 3 3 3 :=
  ofFrontalSlices fun k ↦ Matrix.of fun i j ↦
    match k.val, i.val, j.val with
    | 0, 0, 0 => 1
    | 0, 0, 1 => 4
    | 0, 0, 2 => 2
    | 0, 1, 0 => 2
    | 0, 1, 1 => 0
    | 0, 1, 2 => 0
    | 0, 2, 0 => 0
    | 0, 2, 1 => 4
    | 0, 2, 2 => 2
    | 1, 0, 0 => 3
    | 1, 0, 1 => 1
    | 1, 0, 2 => 3
    | 1, 1, 0 => 5
    | 1, 1, 1 => 1
    | 1, 1, 2 => 3
    | 1, 2, 0 => 3
    | 1, 2, 1 => 2
    | 1, 2, 2 => 0
    | 2, 0, 0 => 2
    | 2, 0, 1 => 1
    | 2, 0, 2 => 0
    | 2, 1, 0 => 0
    | 2, 1, 1 => 1
    | 2, 1, 2 => 0
    | 2, 2, 0 => 2
    | 2, 2, 1 => 1
    | 2, 2, 2 => 0
    | _, _, _ => 0

/-- Definitional expansion of `exampleOrder3`. -/
theorem exampleOrder3_def :
    exampleOrder3 = ofFrontalSlices fun k ↦ Matrix.of fun i j ↦
      match k.val, i.val, j.val with
      | 0, 0, 0 => 1
      | 0, 0, 1 => 4
      | 0, 0, 2 => 2
      | 0, 1, 0 => 2
      | 0, 1, 1 => 0
      | 0, 1, 2 => 0
      | 0, 2, 0 => 0
      | 0, 2, 1 => 4
      | 0, 2, 2 => 2
      | 1, 0, 0 => 3
      | 1, 0, 1 => 1
      | 1, 0, 2 => 3
      | 1, 1, 0 => 5
      | 1, 1, 1 => 1
      | 1, 1, 2 => 3
      | 1, 2, 0 => 3
      | 1, 2, 1 => 2
      | 1, 2, 2 => 0
      | 2, 0, 0 => 2
      | 2, 0, 1 => 1
      | 2, 0, 2 => 0
      | 2, 1, 0 => 0
      | 2, 1, 1 => 1
      | 2, 1, 2 => 0
      | 2, 2, 0 => 2
      | 2, 2, 1 => 1
      | 2, 2, 2 => 0
      | _, _, _ => 0 := by rfl

@[simp]
theorem exampleOrder3_apply (i j k : Fin 3) :
    exampleOrder3 i j k =
      match k.val, i.val, j.val with
      | 0, 0, 0 => 1
      | 0, 0, 1 => 4
      | 0, 0, 2 => 2
      | 0, 1, 0 => 2
      | 0, 1, 1 => 0
      | 0, 1, 2 => 0
      | 0, 2, 0 => 0
      | 0, 2, 1 => 4
      | 0, 2, 2 => 2
      | 1, 0, 0 => 3
      | 1, 0, 1 => 1
      | 1, 0, 2 => 3
      | 1, 1, 0 => 5
      | 1, 1, 1 => 1
      | 1, 1, 2 => 3
      | 1, 2, 0 => 3
      | 1, 2, 1 => 2
      | 1, 2, 2 => 0
      | 2, 0, 0 => 2
      | 2, 0, 1 => 1
      | 2, 0, 2 => 0
      | 2, 1, 0 => 0
      | 2, 1, 1 => 1
      | 2, 1, 2 => 0
      | 2, 2, 0 => 2
      | 2, 2, 1 => 1
      | 2, 2, 2 => 0
      | _, _, _ => 0 := by
  rw [exampleOrder3_def, ofFrontalSlices_apply]
  rfl

/-! ### 2. Examples 1 and 2: Direct Order-2 and Order-3 Evaluations -/

/-- Evaluation of the $2 \times 2 \times 2$ real cubic matrix from Example 1:
$\det(A) = 2 \cdot 2 - 4 \cdot 5 - 1 \cdot 3 + 7 \cdot 3 = 2$. -/
theorem detOrder2_exampleOrder2 : detOrder2 exampleOrder2 = 2 := by
  rw [detOrder2_def]
  simp only [exampleOrder2_apply]
  norm_num

/-- `cubicDet exampleOrder2 = 2`. -/
theorem cubicDet_exampleOrder2 : cubicDet exampleOrder2 = 2 := by
  rw [cubicDet_two_eq, detOrder2_exampleOrder2]

/-- Both algorithms `det3DDirect` and `det3DOptimized` return `2` on `exampleOrder2`. -/
theorem det3DDirect_and_optimized_exampleOrder2 :
    det3DDirect exampleOrder2 = 2 ∧ det3DOptimized exampleOrder2 = 2 := by
  rw [det3DOptimized_eq_det3DDirect, det3DDirect_two, cubicDet_exampleOrder2]
  exact ⟨rfl, rfl⟩

/-- Evaluation of the $3 \times 3 \times 3$ real cubic matrix from Example 2: $\det(A) = 63$. -/
theorem detOrder3_exampleOrder3 : detOrder3 exampleOrder3 = 63 := by
  rw [detOrder3_def]
  simp only [exampleOrder3_apply]
  norm_num

/-- `cubicDet exampleOrder3 = 63`. -/
theorem cubicDet_exampleOrder3 : cubicDet exampleOrder3 = 63 := by
  rw [cubicDet_three_eq, detOrder3_exampleOrder3]

/-- Both algorithms `det3DDirect` and `det3DOptimized` return `63` on `exampleOrder3`. -/
theorem det3DDirect_and_optimized_exampleOrder3 :
    det3DDirect exampleOrder3 = 63 ∧ det3DOptimized exampleOrder3 = 63 := by
  rw [det3DOptimized_eq_det3DDirect, det3DDirect_three, cubicDet_exampleOrder3]
  exact ⟨rfl, rfl⟩

/-! ### 3. Example 3: Scaling a Horizontal Layer (and Swapped-Symbol Discrepancy) -/

/-- Scaling the first horizontal layer (`i = 0`) of `exampleOrder2` by `3` yields determinant
`6`. -/
theorem cubicDet_exampleOrder2_scaleHorizontal :
    cubicDet (scaleHorizontal exampleOrder2 0 3) = 6 := by
  rw [cubicDet_scaleHorizontal, cubicDet_exampleOrder2]
  norm_num

/-- Corrected scaling identity for Example 3: $\det(B) = 3 \cdot \det(A)$. -/
theorem cubicDet_exampleOrder2_scaleHorizontal_eq_three_mul :
    cubicDet (scaleHorizontal exampleOrder2 0 3) = 3 * cubicDet exampleOrder2 :=
  cubicDet_scaleHorizontal exampleOrder2 0 3

/-- Disproof of the swapped relation $|A| = 3 \cdot |B|$ printed in Example 3 (L1286):
$\det(A) = 2 \neq 18 = 3 \cdot \det(B)$. -/
theorem cubicDet_exampleOrder2_ne_three_mul_scaleHorizontal :
    cubicDet exampleOrder2 ≠ 3 * cubicDet (scaleHorizontal exampleOrder2 0 3) := by
  rw [cubicDet_exampleOrder2, cubicDet_exampleOrder2_scaleHorizontal]
  norm_num

/-! ### 4. Examples 4 and 5: Interchanging Horizontal Layers -/

/-- Interchanging the two horizontal layers of `exampleOrder2` preserves determinant `2`. -/
theorem cubicDet_exampleOrder2_swapHorizontal :
    cubicDet (swapHorizontal exampleOrder2 0 1) = 2 := by
  rw [cubicDet_swapHorizontal, cubicDet_exampleOrder2]

/-- Interchanging the first two horizontal layers of `exampleOrder3` preserves determinant `63`. -/
theorem cubicDet_exampleOrder3_swapHorizontal :
    cubicDet (swapHorizontal exampleOrder3 0 1) = 63 := by
  rw [cubicDet_swapHorizontal, cubicDet_exampleOrder3]

/-! ### 5. Examples 6–9: Interchanging Vertical Pages and Vertical Layers -/

/-- Interchanging the two vertical pages of `exampleOrder2` negates the determinant to `-2`. -/
theorem cubicDet_exampleOrder2_swapLateral :
    cubicDet (swapLateral exampleOrder2 0 1) = -2 := by
  rw [cubicDet_swapLateral exampleOrder2 (by decide), cubicDet_exampleOrder2]

/-- Interchanging the first two vertical pages of `exampleOrder3` negates the determinant to
`-63`. -/
theorem cubicDet_exampleOrder3_swapLateral :
    cubicDet (swapLateral exampleOrder3 0 1) = -63 := by
  rw [cubicDet_swapLateral exampleOrder3 (by decide), cubicDet_exampleOrder3]

/-- Interchanging the two vertical layers of `exampleOrder2` negates the determinant to `-2`. -/
theorem cubicDet_exampleOrder2_swapFrontal :
    cubicDet (swapFrontal exampleOrder2 0 1) = -2 := by
  rw [cubicDet_swapFrontal exampleOrder2 (by decide), cubicDet_exampleOrder2]

/-- Interchanging the first two vertical layers of `exampleOrder3` negates the determinant to
`-63`. -/
theorem cubicDet_exampleOrder3_swapFrontal :
    cubicDet (swapFrontal exampleOrder3 0 1) = -63 := by
  rw [cubicDet_swapFrontal exampleOrder3 (by decide), cubicDet_exampleOrder3]

/-- Disproof of the printed intermediate arithmetic sum in Example 9 (L1906):
$-6 + 3 - 24 - 24 - 10 - 6 + 6 - 10 - 4 - 4 = -79 \neq -63 = \det(B)$. -/
theorem example9_printed_sum_ne_det :
    (-6 + 3 - 24 - 24 - 10 - 6 + 6 - 10 - 4 - 4 : ℝ) ≠
      cubicDet (swapFrontal exampleOrder3 0 1) := by
  rw [cubicDet_exampleOrder3_swapFrontal]
  norm_num

/-- Repaired intermediate arithmetic sum for Example 9: changing the final two signs from
`- 4 - 4` to `+ 4 + 4` yields `-63 = det(B)`. -/
theorem example9_repaired_sum_eq_det :
    (-6 + 3 - 24 - 24 - 10 - 6 + 6 - 10 + 4 + 4 : ℝ) =
      cubicDet (swapFrontal exampleOrder3 0 1) := by
  rw [cubicDet_exampleOrder3_swapFrontal]
  norm_num

/-! ### 6. Zero-Plane and Distinct-Swap Sharpness Witnesses -/

/-- Zeroing out the first horizontal layer of `exampleOrder2` produces a matrix with a zero
horizontal slice and determinant `0`. -/
theorem cubicDet_exampleOrder2_zeroHorizontal :
    TubalTensor.horizontalSlice (scaleHorizontal exampleOrder2 0 0) 0 = 0 ∧
      cubicDet (scaleHorizontal exampleOrder2 0 0) = 0 := by
  refine ⟨?_, ?_⟩
  · ext j k
    simp [TubalTensor.horizontalSlice_apply]
  · rw [cubicDet_scaleHorizontal, zero_mul]

/-- Sharpness of the distinctness hypothesis `j₁ ≠ j₂` in `cubicDet_swapLateral`: swapping a
vertical page with itself leaves `cubicDet exampleOrder2 = 2 ≠ -2`. -/
theorem cubicDet_exampleOrder2_swapLateral_self_ne_neg :
    cubicDet (swapLateral exampleOrder2 0 0) ≠ -cubicDet exampleOrder2 := by
  have hself : swapLateral exampleOrder2 0 0 = exampleOrder2 := by
    funext i j k
    simp
  rw [hself, cubicDet_exampleOrder2]
  norm_num

/-- Sharpness of the distinctness hypothesis `k₁ ≠ k₂` in `cubicDet_swapFrontal`: swapping a
vertical layer with itself leaves `cubicDet exampleOrder2 = 2 ≠ -2`. -/
theorem cubicDet_exampleOrder2_swapFrontal_self_ne_neg :
    cubicDet (swapFrontal exampleOrder2 0 0) ≠ -cubicDet exampleOrder2 := by
  have hself : swapFrontal exampleOrder2 0 0 = exampleOrder2 := by
    funext i j k
    simp
  rw [hself, cubicDet_exampleOrder2]
  norm_num

end Papers.arxiv_2306_13336
