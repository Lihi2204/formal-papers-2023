module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Idema, C. Vuik, "A comparison of Krylov
   methods for Shifted Skew-Symmetric Systems", arXiv:2304.04092,
   https://arxiv.org/abs/2304.04092. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos

import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Givens QR Reduction of the Extended Ritz Matrix for SSS Lanczos

This module formalizes the Givens rotation QR reduction of the `(j + 1) × j` extended Ritz
matrix `\tilde{T}_j` arising in the shifted skew-symmetric Lanczos algorithm (MRS^3),
together with the closed-form alternating-product sequences `Z_i`, `R_i`, the planar Givens
parameters `(c_i, s_i)`, the three-rotation column truncation property, and the band-sparsity,
explicit entry, and invertibility properties of the resulting upper factor `U_j`.

## Main declarations

- `extendedRitz`: `(j + 1) × j` extended Ritz matrix `\tilde{T}_j` with diagonal `α`,
  subdiagonal `-β_{c+2}`, and superdiagonal `β_{r+2}` (1-based `β`).
- `RSeq`, `ZSeq`: positive sequences `R_i` and `Z_i = R_i + β_i^2` (`i ≥ 2`, `Z_1 = α^2`) with
  both step-2 recurrences and alternating-product formulas.
- `givensCosSeq`, `givensSinSeq`: closed-form Givens cosine and sine parameters `(c_i, s_i)`,
  preserving the sign of `α` on odd indices `i` (`c_1 = α / √Z_2`).
- `givensStepMat`, `givensChain`, `rotatedRitz`, `upperBandU`: elementary planar rotations `G_i`,
  cumulative orthogonal rotation `G_j ⋯ G_1 ∈ O(j + 1)`, rotated extended Ritz matrix
  `\tilde{U}_j`, and leading `j × j` square upper factor `U_j`.
- `rotatedRitz_bottom_row`, `upperBandU_isUpperTriangular`, `upperBandU_apply_superdiag1`,
  `upperBandU_apply_of_add_two_lt`, `upperBandU_diag`, `upperBandU_superdiag2`,
  `isUnit_upperBandU`: full QR reduction, band-sparsity, exact entry formulas, and nonsingularity
  of `U_j` under non-breakdown.
- `erratum_missing_sqrt_j3`, `erratum_neg_alpha_odd_sign`: concrete Lean counterexamples
  documenting two discrepancies in the source proof.

## Source correspondence

- `mrs3paper.tex` (`arXiv:2304.04092`, Section 3.2):
  - Lines 557–565: `extendedRitz`, `extendedRitz_def`.
  - Lines 632–666: `givensStepMat`, `givensChain`, `rotatedRitz`.
  - Lines 667–685: column truncation (`rotatedRitz_col_eq`), incremental stability
    (`rotatedRitz_castSucc_castSucc`, `upperBandU_castSucc_castSucc`), and `upperBandU`.
  - Lines 686–695 (Theorem 3.1): `upperBandU_isUpperTriangular`,
    `upperBandU_apply_superdiag1`, `upperBandU_apply_of_add_two_lt`, `upperBandU_apply_of_ne`,
    and `rotatedRitz_bottom_row`.
  - Lines 699–711: `RSeq`, `ZSeq`, `ZSeq_eq_RSeq_add`, `ZSeq_even_eq`, `ZSeq_odd_eq`.
  - Lines 714–857: `givensCosSeq`, `givensSinSeq`, `tauVec`, `tauVec_givensCos_eq`,
    `tauVec_givensSin_eq`, `upperBandU_diag`, `upperBandU_superdiag2`, `isUnit_upperBandU`.

## Formalization Notes

1. **Missing square root in second-superdiagonal proof formulas (lines 827, 834, 838, 845, 853)**:
   The source proof writes `-\beta_{j-1}\beta_j / Z_{j-1}` for entry `j - 2` of
   `\boldsymbol{\tau}_j^j` and `\mathbf{u}_j^j` (`j > 2`), omitting the square root from
   `s_{j-2} = -\beta_{j-1} / \sqrt{Z_{j-1}}` (line 769). The true entry is
   `-\beta_{j-1}\beta_j / \sqrt{Z_{j-1}}`, as witnessed at
   `j = 3, \alpha = 1, \beta_2 = \beta_3 = 1` in `erratum_missing_sqrt_j3` (`-1 / √2 ≠ -1 / 2`).
2. **Missing sign of `\alpha` on odd-indexed Givens cosines when `\alpha < 0`
   (lines 729, 768, 846)**:
   Because `Z_1 = \alpha^2` gives `\sqrt{Z_1} = |\alpha|`, the unsigned formulas
   `c_1 = \sqrt{Z_1}/\sqrt{Z_2}`, `c_i = \sqrt{Z_1 Z_3 \cdots Z_i / (Z_2 \cdots Z_{i+1})}`
   (`i` odd), and the `j`-th entry of `\boldsymbol{\tau}_j^j` (`j > 2` odd) only match the
   Givens rotation `G_{\boldsymbol{\tau}_j^i}(i, i+1)` when `\alpha \ge 0`; for `\alpha < 0`,
   each odd-indexed `c_i` and entry `j` of `\boldsymbol{\tau}_j^j` carries a minus sign.
   Witnessed at `\alpha = -1, \beta \equiv 1` (`i = 1` and `j = 3`) in `erratum_neg_alpha_odd_sign`.
3. **Minor typographical omission (lines 719–720)**: The denominators in the display for `c_i, s_i`
   write `\sqrt{\boldsymbol{\tau}_j^i(i) + \boldsymbol{\tau}_j^i(i+1)}` without squares `^2`
   (unlike lines 647–648).
-/

public section

namespace Papers.arxiv_2304_04092

open scoped Matrix

/-! ### 1. Extended Ritz Matrix -/

section ExtendedRitz

/-- The `(j + 1) × j` extended Ritz matrix with diagonal `α`, subdiagonal `-β (c + 2)`, and
superdiagonal `β (r + 2)` (using 1-based indexing `β k` for `k ≥ 2`). -/
def extendedRitz (α : ℝ) (β : ℕ → ℝ) (j : ℕ) : Matrix (Fin (j + 1)) (Fin j) ℝ :=
  Matrix.rectTridiagonal (fun _ ↦ α) (fun c ↦ -β (c + 2)) (fun r ↦ β (r + 2))

/-- Definitional expansion of `extendedRitz`. -/
theorem extendedRitz_def (α : ℝ) (β : ℕ → ℝ) (j : ℕ) :
    extendedRitz α β j =
      Matrix.rectTridiagonal (fun _ ↦ α) (fun c ↦ -β (c + 2)) (fun r ↦ β (r + 2)) := by rfl

/-- Diagonal entries of `extendedRitz` equal `α`. -/
@[simp, grind =] theorem extendedRitz_apply_castSucc (α : ℝ) (β : ℕ → ℝ) (j : ℕ) (c : Fin j) :
    extendedRitz α β j c.castSucc c = α := by
  simp [extendedRitz]

/-- First subdiagonal entries of `extendedRitz` equal `-β (c + 2)`. -/
@[simp, grind =] theorem extendedRitz_apply_succ (α : ℝ) (β : ℕ → ℝ) (j : ℕ) (c : Fin j) :
    extendedRitz α β j c.succ c = -β ((c : ℕ) + 2) := by
  simp [extendedRitz]

/-- First superdiagonal entries of `extendedRitz` equal `β (r + 2)`. -/
@[simp, grind =] theorem extendedRitz_apply_superdiag (α : ℝ) (β : ℕ → ℝ) {j : ℕ}
    {r c : Fin j} (hrc : (r : ℕ) + 1 = (c : ℕ)) :
    extendedRitz α β j r.castSucc c = β ((r : ℕ) + 2) := by
  simp [extendedRitz, hrc]

/-- Off-tridiagonal entries of `extendedRitz` vanish. -/
theorem extendedRitz_apply_of_off_tridiag (α : ℝ) (β : ℕ → ℝ) {j : ℕ}
    {r : Fin (j + 1)} {c : Fin j} (hrc : (c : ℕ) + 1 < (r : ℕ) ∨ (r : ℕ) + 1 < (c : ℕ)) :
    extendedRitz α β j r c = 0 :=
  Matrix.rectTridiagonal_apply_of_off_tridiag _ _ _ hrc

/-- Every `extendedRitz` matrix is rectangular tridiagonal. -/
theorem isRectTridiagonal_extendedRitz (α : ℝ) (β : ℕ → ℝ) (j : ℕ) :
    (extendedRitz α β j).IsRectTridiagonal :=
  Matrix.isRectTridiagonal_rectTridiagonal _ _ _

/-- General entry formula for `extendedRitz α β j r c`. -/
theorem extendedRitz_apply (α : ℝ) (β : ℕ → ℝ) {j : ℕ} (r : Fin (j + 1)) (c : Fin j) :
    extendedRitz α β j r c =
      if (r : ℕ) = (c : ℕ) then α
      else if (r : ℕ) = (c : ℕ) + 1 then -β ((c : ℕ) + 2)
      else if (r : ℕ) + 1 = (c : ℕ) then β ((r : ℕ) + 2)
      else 0 := by
  split_ifs with h0 h1 h2
  · have hr : r = c.castSucc := Fin.ext h0; rw [hr, extendedRitz_apply_castSucc]
  · have hr : r = c.succ := Fin.ext h1; rw [hr, extendedRitz_apply_succ]
  · let r' : Fin j := ⟨(r : ℕ), by omega⟩
    have hr : r = r'.castSucc := Fin.ext rfl
    rw [hr, extendedRitz_apply_superdiag α β (r := r') (c := c) h2, Fin.val_castSucc]
  · exact extendedRitz_apply_of_off_tridiag α β (by omega)

/-- Embedding `extendedRitz α β j` into the first `j` columns of `extendedRitz α β (j + 1)`
preserves the top `j + 1` rows. -/
theorem extendedRitz_castSucc_castSucc (α : ℝ) (β : ℕ → ℝ) (j : ℕ)
    (r : Fin (j + 1)) (c : Fin j) :
    extendedRitz α β (j + 1) r.castSucc c.castSucc = extendedRitz α β j r c := by
  simp [extendedRitz_apply]

/-- The bottom row entry of `extendedRitz α β (j + 1)` in any earlier column `c.castSucc` is `0`. -/
@[simp] theorem extendedRitz_last_castSucc (α : ℝ) (β : ℕ → ℝ) (j : ℕ) (c : Fin j) :
    extendedRitz α β (j + 1) (Fin.last (j + 1)) c.castSucc = 0 := by
  apply extendedRitz_apply_of_off_tridiag
  left; simp

end ExtendedRitz

/-! ### 2. Recurrence Sequences `RSeq` and `ZSeq` -/

section Sequences

/-- Auxiliary sequence `R_i` representing `Z_i - β_i ^ 2` for `i ≥ 2`:
`R_0 = R_1 = 0`, `R_2 = α ^ 2`, `R_3 = α ^ 2 + β_2 ^ 2`, and `R_{i+2} = R_i Z_{i+1} / Z_i`. -/
noncomputable def RSeq (α : ℝ) (β : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => α ^ 2
  | 3 => α ^ 2 + β 2 ^ 2
  | n + 4 =>
      let z2 := RSeq α β (n + 2) + β (n + 2) ^ 2
      let z3 := RSeq α β (n + 3) + β (n + 3) ^ 2
      RSeq α β (n + 2) * z3 / z2
termination_by n => n

/-- The sequence `Z_i` (`i ≥ 1`) governing the Givens QR reduction of `extendedRitz`:
`Z_1 = α ^ 2` and `Z_i = R_i + β_i ^ 2` for `i ≥ 2`. -/
noncomputable def ZSeq (α : ℝ) (β : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => α ^ 2
  | i + 2 => RSeq α β (i + 2) + β (i + 2) ^ 2

/-- Definitional expansion of `ZSeq`. -/
theorem ZSeq_def (α : ℝ) (β : ℕ → ℝ) (i : ℕ) :
    ZSeq α β i = match i with
      | 0 => 0
      | 1 => α ^ 2
      | i + 2 => RSeq α β (i + 2) + β (i + 2) ^ 2 := by
  cases i <;> rfl

@[simp, grind =] theorem RSeq_zero (α : ℝ) (β : ℕ → ℝ) : RSeq α β 0 = 0 := by simp [RSeq]
@[simp, grind =] theorem RSeq_one (α : ℝ) (β : ℕ → ℝ) : RSeq α β 1 = 0 := by simp [RSeq]
@[simp, grind =] theorem RSeq_two (α : ℝ) (β : ℕ → ℝ) : RSeq α β 2 = α ^ 2 := by simp [RSeq]
@[simp, grind =] theorem RSeq_three (α : ℝ) (β : ℕ → ℝ) : RSeq α β 3 = α ^ 2 + β 2 ^ 2 := by
  simp [RSeq]

@[simp, grind =] theorem ZSeq_zero (α : ℝ) (β : ℕ → ℝ) : ZSeq α β 0 = 0 := by rfl
@[simp, grind =] theorem ZSeq_one (α : ℝ) (β : ℕ → ℝ) : ZSeq α β 1 = α ^ 2 := by rfl

/-- `Z_2 = Z_1 + β_2 ^ 2`. -/
@[simp, grind =] theorem ZSeq_two (α : ℝ) (β : ℕ → ℝ) :
    ZSeq α β 2 = ZSeq α β 1 + β 2 ^ 2 := by
  simp [ZSeq]

/-- `Z_3 = Z_2 + β_3 ^ 2`. -/
@[simp, grind =] theorem ZSeq_three (α : ℝ) (β : ℕ → ℝ) :
    ZSeq α β 3 = ZSeq α β 2 + β 3 ^ 2 := by
  simp [ZSeq]

/-- For `i ≥ 2`, `ZSeq α β i = RSeq α β i + β i ^ 2`. -/
theorem ZSeq_eq_RSeq_add (α : ℝ) (β : ℕ → ℝ) {i : ℕ} (hi : 2 ≤ i) :
    ZSeq α β i = RSeq α β i + β i ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rfl

/-- `R_2 = Z_1`. -/
theorem RSeq_two_eq_ZSeq_one (α : ℝ) (β : ℕ → ℝ) : RSeq α β 2 = ZSeq α β 1 := by simp

/-- `R_3 = Z_2`. -/
theorem RSeq_three_eq_ZSeq_two (α : ℝ) (β : ℕ → ℝ) : RSeq α β 3 = ZSeq α β 2 := by simp

/-- Step-2 recurrence `R_{i+2} = R_i Z_{i+1} / Z_i` for all `i ≥ 2`. -/
theorem RSeq_add_two (α : ℝ) (β : ℕ → ℝ) {i : ℕ} (hi : 2 ≤ i) :
    RSeq α β (i + 2) = RSeq α β i * ZSeq α β (i + 1) / ZSeq α β i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [show n + 2 + 2 = n + 4 by ring]
  simp only [RSeq, ZSeq_eq_RSeq_add α β (show 2 ≤ n + 2 by omega),
    ZSeq_eq_RSeq_add α β (show 2 ≤ n + 3 by omega)]

/-- Unconditional nonnegativity of `RSeq α β i`. -/
theorem RSeq_nonneg (α : ℝ) (β : ℕ → ℝ) (i : ℕ) : 0 ≤ RSeq α β i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp [sq_nonneg]
    | 3 => simp only [RSeq_three]; positivity
    | n + 4 =>
      rw [show n + 4 = (n + 2) + 2 by omega, RSeq_add_two α β (by omega)]
      have h1 : 0 ≤ RSeq α β (n + 2) := ih (n + 2) (by omega)
      have h2 : 0 ≤ RSeq α β (n + 3) := ih (n + 3) (by omega)
      rw [ZSeq_eq_RSeq_add α β (by omega), ZSeq_eq_RSeq_add α β (by omega)]
      positivity

/-- Unconditional nonnegativity of `ZSeq α β i`. -/
theorem ZSeq_nonneg (α : ℝ) (β : ℕ → ℝ) (i : ℕ) : 0 ≤ ZSeq α β i := by
  match i with
  | 0 => simp
  | 1 => simp [sq_nonneg]
  | n + 2 =>
    rw [ZSeq_eq_RSeq_add α β (by omega)]
    exact add_nonneg (RSeq_nonneg α β _) (sq_nonneg _)

/-- Alternating-product formula for `RSeq α β (2 * m + 2)`. -/
theorem RSeq_even_eq (α : ℝ) (β : ℕ → ℝ) (m : ℕ) :
    RSeq α β (2 * m + 2) =
      (∏ k ∈ Finset.range (m + 1), ZSeq α β (2 * k + 1)) /
        (∏ k ∈ Finset.range m, ZSeq α β (2 * k + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by ring, RSeq_add_two α β (by omega), ih,
      div_mul_eq_mul_div, div_div, show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring,
      ← Finset.prod_range_succ (fun k ↦ ZSeq α β (2 * k + 1)) (m + 1),
      ← Finset.prod_range_succ (fun k ↦ ZSeq α β (2 * k + 2)) m]

/-- Alternating-product formula for `RSeq α β (2 * m + 3)`. -/
theorem RSeq_odd_eq (α : ℝ) (β : ℕ → ℝ) (m : ℕ) :
    RSeq α β (2 * m + 3) =
      (∏ k ∈ Finset.range (m + 1), ZSeq α β (2 * k + 2)) /
        (∏ k ∈ Finset.range m, ZSeq α β (2 * k + 3)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 3 = (2 * m + 3) + 2 by ring, RSeq_add_two α β (by omega), ih,
      div_mul_eq_mul_div, div_div, show 2 * m + 3 + 1 = 2 * (m + 1) + 2 by ring,
      ← Finset.prod_range_succ (fun k ↦ ZSeq α β (2 * k + 2)) (m + 1),
      ← Finset.prod_range_succ (fun k ↦ ZSeq α β (2 * k + 3)) m]

/-- Alternating-product formula for `ZSeq α β i` at even `i > 3`. -/
theorem ZSeq_even_eq (α : ℝ) (β : ℕ → ℝ) {i : ℕ} (hi : 3 < i) (he : Even i) :
    ZSeq α β i =
      (∏ k ∈ Finset.range (i / 2), ZSeq α β (2 * k + 1)) /
        (∏ k ∈ Finset.range (i / 2 - 1), ZSeq α β (2 * k + 2)) + β i ^ 2 := by
  rcases he with ⟨m, rfl⟩
  have hm : 2 ≤ m := by omega
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hi2 : m' + 2 + (m' + 2) = 2 * (m' + 1) + 2 := by omega
  rw [ZSeq_eq_RSeq_add α β (by omega), hi2, RSeq_even_eq,
    show (2 * (m' + 1) + 2) / 2 - 1 = m' + 1 by omega,
    show (2 * (m' + 1) + 2) / 2 = m' + 1 + 1 by omega]

/-- Alternating-product formula for `ZSeq α β i` at odd `i > 3`. -/
theorem ZSeq_odd_eq (α : ℝ) (β : ℕ → ℝ) {i : ℕ} (hi : 3 < i) (ho : Odd i) :
    ZSeq α β i =
      (∏ k ∈ Finset.range (i / 2), ZSeq α β (2 * k + 2)) /
        (∏ k ∈ Finset.range (i / 2 - 1), ZSeq α β (2 * k + 3)) + β i ^ 2 := by
  rcases ho with ⟨m, rfl⟩
  have hm : 2 ≤ m := by omega
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hi2 : 2 * (m' + 2) + 1 = 2 * (m' + 1) + 3 := by omega
  rw [ZSeq_eq_RSeq_add α β (by omega), hi2, RSeq_odd_eq,
    show (2 * (m' + 1) + 3) / 2 - 1 = m' + 1 by omega,
    show (2 * (m' + 1) + 3) / 2 = m' + 1 + 1 by omega]

/-- If `α ≠ 0`, then `0 < RSeq α β i` for all `i ≥ 2`. -/
theorem RSeq_pos_of_alpha_ne_zero {α : ℝ} (hα : α ≠ 0) (β : ℕ → ℝ) {i : ℕ} (hi : 2 ≤ i) :
    0 < RSeq α β i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 => omega
    | 1 => omega
    | 2 => simp only [RSeq_two]; exact sq_pos_of_ne_zero hα
    | 3 => simp only [RSeq_three]; positivity
    | n + 4 =>
      rw [show n + 4 = (n + 2) + 2 by ring, RSeq_add_two α β (by omega)]
      have hr2 : 0 < RSeq α β (n + 2) := ih (n + 2) (by omega) (by omega)
      have hr3 : 0 < RSeq α β (n + 3) := ih (n + 3) (by omega) (by omega)
      have hz2 : 0 < ZSeq α β (n + 2) := by
        rw [ZSeq_eq_RSeq_add α β (by omega)]; exact add_pos_of_pos_of_nonneg hr2 (sq_nonneg _)
      have hz3 : 0 < ZSeq α β (n + 3) := by
        rw [ZSeq_eq_RSeq_add α β (by omega)]; exact add_pos_of_pos_of_nonneg hr3 (sq_nonneg _)
      exact div_pos (mul_pos hr2 hz3) hz2

/-- If `α ≠ 0`, then `0 < ZSeq α β i` for all `i ≥ 1`. -/
theorem ZSeq_pos_of_alpha_ne_zero {α : ℝ} (hα : α ≠ 0) (β : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    0 < ZSeq α β i := by
  match i with
  | 0 => omega
  | 1 => simp only [ZSeq_one]; exact sq_pos_of_ne_zero hα
  | n + 2 =>
    rw [ZSeq_eq_RSeq_add α β (by omega)]
    exact add_pos_of_pos_of_nonneg (RSeq_pos_of_alpha_ne_zero hα β (by omega)) (sq_nonneg _)

/-- When `α = 0`, `RSeq 0 β` vanishes at every even index `2 * m + 2`. -/
theorem RSeq_zero_alpha_even (β : ℕ → ℝ) (m : ℕ) : RSeq 0 β (2 * m + 2) = 0 := by
  rw [RSeq_even_eq, Finset.prod_range_succ']
  simp

/-- Positivity of `RSeq α β i` at odd `i ≥ 3` whenever `ZSeq α β m ≠ 0` for `2 ≤ m < i`. -/
theorem RSeq_pos_of_odd_of_ZSeq_ne_zero (α : ℝ) (β : ℕ → ℝ) {i : ℕ} (hi : 3 ≤ i) (ho : Odd i)
    (hZ : ∀ m, 2 ≤ m → m < i → ZSeq α β m ≠ 0) : 0 < RSeq α β i := by
  rcases ho with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hi hm
  induction m' with
  | zero =>
    rw [show 2 * (0 + 1) + 1 = 3 by ring, RSeq_three_eq_ZSeq_two]
    exact lt_of_le_of_ne (ZSeq_nonneg α β 2) (hZ 2 (by omega) (by omega)).symm
  | succ m' ih =>
    have hZ_prev : ∀ k, 2 ≤ k → k < 2 * (m' + 1) + 1 → ZSeq α β k ≠ 0 :=
      fun k hk1 hk2 ↦ hZ k hk1 (by omega)
    have hr_prev : 0 < RSeq α β (2 * (m' + 1) + 1) := ih hZ_prev
    have hz_odd : 0 < ZSeq α β (2 * (m' + 1) + 1) :=
      lt_of_le_of_ne (ZSeq_nonneg α β _) (hZ _ (by omega) (by omega)).symm
    have hz_even : 0 < ZSeq α β (2 * (m' + 1) + 2) :=
      lt_of_le_of_ne (ZSeq_nonneg α β _) (hZ _ (by omega) (by omega)).symm
    rw [show 2 * (m' + 1 + 1) + 1 = (2 * (m' + 1) + 1) + 2 by ring, RSeq_add_two α β (by omega)]
    exact div_pos (mul_pos hr_prev hz_even) hz_odd

/-- Strict positivity of `ZSeq α β i` (`i ≥ 2`) under nonzero `β_k` for `2 ≤ k < i` and any of
`α ≠ 0`, `Odd i ∧ 3 ≤ i`, or `β i ≠ 0`. -/
theorem ZSeq_pos_of_ne_zero (α : ℝ) (β : ℕ → ℝ) {i : ℕ} (hi : 2 ≤ i)
    (hβ : ∀ k, 2 ≤ k → k < i → β k ≠ 0)
    (hlast : α ≠ 0 ∨ (Odd i ∧ 3 ≤ i) ∨ β i ≠ 0) : 0 < ZSeq α β i := by
  rcases hlast with hα | ⟨ho, h3⟩ | hβi
  · exact ZSeq_pos_of_alpha_ne_zero hα β (by omega)
  · have hZ : ∀ m, 2 ≤ m → m < i → ZSeq α β m ≠ 0 := fun m hm1 hm2 ↦ by
      rw [ZSeq_eq_RSeq_add α β hm1]
      exact (add_pos_of_nonneg_of_pos (RSeq_nonneg α β m) (sq_pos_of_ne_zero (hβ m hm1 hm2))).ne'
    rw [ZSeq_eq_RSeq_add α β hi]
    exact add_pos_of_pos_of_nonneg (RSeq_pos_of_odd_of_ZSeq_ne_zero α β h3 ho hZ) (sq_nonneg _)
  · rw [ZSeq_eq_RSeq_add α β hi]
    exact add_pos_of_nonneg_of_pos (RSeq_nonneg α β i) (sq_pos_of_ne_zero hβi)

/-- Strict positivity of `ZSeq α β i` (`i ≥ 2`) under `0 < β k` for `2 ≤ k < i` and any of
`α ≠ 0`, `Odd i ∧ 3 ≤ i`, or `0 < β i`. -/
theorem ZSeq_pos (α : ℝ) (β : ℕ → ℝ) {i : ℕ} (hi : 2 ≤ i)
    (hβ : ∀ k, 2 ≤ k → k < i → 0 < β k)
    (hlast : α ≠ 0 ∨ (Odd i ∧ 3 ≤ i) ∨ 0 < β i) : 0 < ZSeq α β i :=
  ZSeq_pos_of_ne_zero α β hi (fun k hk1 hk2 ↦ (hβ k hk1 hk2).ne')
    (hlast.imp id (Or.imp id (fun h ↦ h.ne')))

/-- Nonzeroness of `ZSeq α β k` for all `2 ≤ k ≤ j` under `0 < β k` (`2 ≤ k ≤ j`). -/
theorem ZSeq_ne_zero_of_pos (α : ℝ) (β : ℕ → ℝ) {j : ℕ}
    (hβ : ∀ k, 2 ≤ k → k ≤ j → 0 < β k) :
    ∀ k, 2 ≤ k → k ≤ j → ZSeq α β k ≠ 0 :=
  fun k hk1 hk2 ↦
    (ZSeq_pos α β hk1 (fun m hm1 hm2 ↦ hβ m hm1 (by omega))
      (Or.inr (Or.inr (hβ k hk1 hk2)))).ne'

/-- Nonzeroness of the denominator product in `ZSeq_even_eq` / `ZSeq_odd_eq` whenever `α ≠ 0` or
`∀ k, 2 ≤ k → k < i → β k ≠ 0`. -/
theorem prod_ZSeq_ne_zero {α : ℝ} {β : ℕ → ℝ} {i : ℕ}
    (hcond : α ≠ 0 ∨ ∀ k, 2 ≤ k → k < i → β k ≠ 0) :
    (∀ s ≤ i / 2 - 1, (∏ k ∈ Finset.range s, ZSeq α β (2 * k + 2)) ≠ 0) ∧
      (∀ s ≤ i / 2 - 1, 3 < i → (∏ k ∈ Finset.range s, ZSeq α β (2 * k + 3)) ≠ 0) := by
  have hZ : ∀ m, 2 ≤ m → m < i → ZSeq α β m ≠ 0 := fun m hm1 hm2 ↦ by
    rcases hcond with hα | hβ
    · exact (ZSeq_pos_of_alpha_ne_zero hα β (by omega)).ne'
    · exact (ZSeq_pos_of_ne_zero α β hm1 (fun k hk1 hk2 ↦ hβ k hk1 (by omega))
        (Or.inr (Or.inr (hβ m hm1 hm2)))).ne'
  refine ⟨fun s hs ↦ Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_,
    fun s hs hi3 ↦ Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_⟩
  · rw [Finset.mem_range] at hk; exact hZ (2 * k + 2) (by omega) (by omega)
  · rw [Finset.mem_range] at hk; exact hZ (2 * k + 3) (by omega) (by omega)

/-- Telescoping product identity `(R_k / Z_k) * (R_{k+1} / Z_{k+1}) = Z_1 / Z_{k+1}` for `k ≥ 2`
when `Z_2, ..., Z_k ≠ 0`. -/
theorem RSeq_div_ZSeq_mul_next (α : ℝ) (β : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k)
    (hZ : ∀ m, 2 ≤ m → m ≤ k → ZSeq α β m ≠ 0) :
    (RSeq α β k / ZSeq α β k) * (RSeq α β (k + 1) / ZSeq α β (k + 1)) =
      ZSeq α β 1 / ZSeq α β (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hz2 : ZSeq α β 2 ≠ 0 := hZ 2 (le_refl 2) (le_refl 2)
    rw [RSeq_two_eq_ZSeq_one, RSeq_three_eq_ZSeq_two]
    field_simp [hz2]
  | succ k hk ih =>
    have hZ_prev : ∀ m, 2 ≤ m → m ≤ k → ZSeq α β m ≠ 0 := fun m hm1 hm2 ↦ hZ m hm1 (by omega)
    have ih' := ih hZ_prev
    have hzk1 : ZSeq α β (k + 1) ≠ 0 := hZ (k + 1) (by omega) (le_refl _)
    rw [show k + 1 + 1 = k + 2 by ring, RSeq_add_two α β hk]
    calc (RSeq α β (k + 1) / ZSeq α β (k + 1)) *
          ((RSeq α β k * ZSeq α β (k + 1) / ZSeq α β k) / ZSeq α β (k + 2))
        = ((RSeq α β k / ZSeq α β k) * (RSeq α β (k + 1) / ZSeq α β (k + 1))) *
            (ZSeq α β (k + 1) / ZSeq α β (k + 2)) := by ring
      _ = (ZSeq α β 1 / ZSeq α β (k + 1)) * (ZSeq α β (k + 1) / ZSeq α β (k + 2)) := by rw [ih']
      _ = ZSeq α β 1 / ZSeq α β (k + 2) := by rw [mul_div_assoc', div_mul_cancel₀ _ hzk1]

/-- Cross-identity `Z_1 * R_{k+1} = (R_k / Z_k) * R_{k+1} ^ 2` for `k ≥ 2` when
`Z_2, ..., Z_{k+1} ≠ 0`. -/
theorem ZSeq_one_mul_RSeq_succ (α : ℝ) (β : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k)
    (hZ : ∀ m, 2 ≤ m → m ≤ k + 1 → ZSeq α β m ≠ 0) :
    ZSeq α β 1 * RSeq α β (k + 1) = (RSeq α β k / ZSeq α β k) * RSeq α β (k + 1) ^ 2 := by
  have htel := RSeq_div_ZSeq_mul_next α β hk (fun m hm1 hm2 ↦ hZ m hm1 (by omega))
  have hzk1 : ZSeq α β (k + 1) ≠ 0 := hZ (k + 1) (by omega) (le_refl _)
  have hmul := congrArg (· * (RSeq α β (k + 1) * ZSeq α β (k + 1))) htel
  have hinner :
      (RSeq α β (k + 1) / ZSeq α β (k + 1)) * (RSeq α β (k + 1) * ZSeq α β (k + 1)) =
      RSeq α β (k + 1) ^ 2 := by
    rw [mul_comm (RSeq α β (k + 1)), ← mul_assoc, div_mul_cancel₀ _ hzk1, sq]
  have hlhs :
      (RSeq α β k / ZSeq α β k) * (RSeq α β (k + 1) / ZSeq α β (k + 1)) *
        (RSeq α β (k + 1) * ZSeq α β (k + 1)) =
      (RSeq α β k / ZSeq α β k) * RSeq α β (k + 1) ^ 2 := by
    rw [mul_assoc, hinner]
  have hrhs :
      (ZSeq α β 1 / ZSeq α β (k + 1)) * (RSeq α β (k + 1) * ZSeq α β (k + 1)) =
      ZSeq α β 1 * RSeq α β (k + 1) := by
    rw [mul_comm (RSeq α β (k + 1)), ← mul_assoc, div_mul_cancel₀ _ hzk1]
  exact hrhs.symm.trans (hmul.symm.trans hlhs)

end Sequences

/-! ### 3. Givens Cosine and Sine Sequences -/

section GivensSeq

/-- Constructive Givens cosine `c_i` (`i ≥ 1`): `1` when `Z_{i+1} = 0`,
`√(R_{i+1} / Z_{i+1})` when `i` is even, and `(sign α) * √(R_{i+1} / Z_{i+1})` when `i` is odd
(where `sign α = 1` for `0 ≤ α` and `-1` for `α < 0`). -/
noncomputable def givensCosSeq (α : ℝ) (β : ℕ → ℝ) (i : ℕ) : ℝ :=
  if ZSeq α β (i + 1) = 0 then 1
  else
    let base := Real.sqrt (RSeq α β (i + 1) / ZSeq α β (i + 1))
    if Even i then base else (if 0 ≤ α then 1 else -1) * base

/-- Constructive Givens sine `s_i` (`i ≥ 1`): `0` when `Z_{i+1} = 0` and `-β_{i+1} / √Z_{i+1}`
otherwise. -/
noncomputable def givensSinSeq (α : ℝ) (β : ℕ → ℝ) (i : ℕ) : ℝ :=
  if ZSeq α β (i + 1) = 0 then 0
  else -β (i + 1) / Real.sqrt (ZSeq α β (i + 1))

/-- Definitional expansion of `givensCosSeq`. -/
theorem givensCosSeq_def (α : ℝ) (β : ℕ → ℝ) (i : ℕ) :
    givensCosSeq α β i =
      if ZSeq α β (i + 1) = 0 then 1
      else
        let base := Real.sqrt (RSeq α β (i + 1) / ZSeq α β (i + 1))
        if Even i then base else (if 0 ≤ α then 1 else -1) * base := by rfl

/-- Definitional expansion of `givensSinSeq`. -/
theorem givensSinSeq_def (α : ℝ) (β : ℕ → ℝ) (i : ℕ) :
    givensSinSeq α β i =
      if ZSeq α β (i + 1) = 0 then 0
      else -β (i + 1) / Real.sqrt (ZSeq α β (i + 1)) := by rfl

/-- Closed form for `c_i` when `i` is even. -/
theorem givensCosSeq_even (α : ℝ) (β : ℕ → ℝ) {i : ℕ} (hi : Even i) :
    givensCosSeq α β i =
      if ZSeq α β (i + 1) = 0 then 1
      else Real.sqrt (RSeq α β (i + 1) / ZSeq α β (i + 1)) := by
  simp [givensCosSeq, hi]

/-- Closed form for `c_i` when `i` is odd. -/
theorem givensCosSeq_odd (α : ℝ) (β : ℕ → ℝ) {i : ℕ} (hi : Odd i) :
    givensCosSeq α β i =
      if ZSeq α β (i + 1) = 0 then 1
      else (if 0 ≤ α then 1 else -1) * Real.sqrt (RSeq α β (i + 1) / ZSeq α β (i + 1)) := by
  simp [givensCosSeq, Nat.not_even_iff_odd.mpr hi]

/-- Alternating-product expression for `c_i` when `i = 2 * m` is even (`Z_{i+1} ≠ 0`). -/
theorem givensCosSeq_even_prod (α : ℝ) (β : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hZ : ZSeq α β (2 * m + 1) ≠ 0) :
    givensCosSeq α β (2 * m) =
      Real.sqrt
        ((∏ k ∈ Finset.range m, ZSeq α β (2 * k + 2)) /
          (∏ k ∈ Finset.range m, ZSeq α β (2 * k + 3))) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [givensCosSeq_even α β (even_two_mul _)]
  simp only [hZ, ↓reduceIte]
  have h2 : 2 * (m' + 1) + 1 = 2 * m' + 3 := by omega
  rw [h2, RSeq_odd_eq, div_div, ← Finset.prod_range_succ]

/-- Alternating-product expression for `c_i` when `i = 2 * m + 1` is odd (`Z_{i+1} ≠ 0`),
carrying the sign of `α`. -/
theorem givensCosSeq_odd_prod (α : ℝ) (β : ℕ → ℝ) (m : ℕ) (hZ : ZSeq α β (2 * m + 2) ≠ 0) :
    givensCosSeq α β (2 * m + 1) =
      (if 0 ≤ α then 1 else -1) *
        Real.sqrt
          ((∏ k ∈ Finset.range (m + 1), ZSeq α β (2 * k + 1)) /
            (∏ k ∈ Finset.range (m + 1), ZSeq α β (2 * k + 2))) := by
  rw [givensCosSeq_odd α β ⟨m, rfl⟩]
  simp only [hZ, ↓reduceIte, show 2 * m + 1 + 1 = 2 * m + 2 by ring, RSeq_even_eq, div_div,
    ← Finset.prod_range_succ]

/-- Explicit value of `c_1`: `1` if `Z_2 = 0`, else `α / √Z_2`. -/
theorem givensCosSeq_one (α : ℝ) (β : ℕ → ℝ) :
    givensCosSeq α β 1 = if ZSeq α β 2 = 0 then 1 else α / Real.sqrt (ZSeq α β 2) := by
  rw [givensCosSeq_odd α β odd_one]
  split_ifs with hz hα
  · rfl
  · rw [one_mul, show (1 + 1 : ℕ) = 2 by rfl, RSeq_two, Real.sqrt_div (sq_nonneg α),
      Real.sqrt_sq hα]
  · rw [show (1 + 1 : ℕ) = 2 by rfl, RSeq_two, Real.sqrt_div (sq_nonneg α),
      Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hα)]
    ring

/-- Normalization `c_i ^ 2 + s_i ^ 2 = 1` for all `i ≥ 1`. -/
theorem givensCosSeq_sq_add_givensSinSeq_sq (α : ℝ) (β : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    givensCosSeq α β i ^ 2 + givensSinSeq α β i ^ 2 = 1 := by
  rw [givensCosSeq, givensSinSeq]
  split_ifs with hz he hα
  · norm_num
  · have hzpos : 0 < ZSeq α β (i + 1) := lt_of_le_of_ne (ZSeq_nonneg α β _) (Ne.symm hz)
    rw [Real.sq_sqrt (div_nonneg (RSeq_nonneg α β _) hzpos.le), div_pow, neg_sq,
      Real.sq_sqrt hzpos.le, ← add_div, ← ZSeq_eq_RSeq_add α β (by omega), div_self hz]
  · have hzpos : 0 < ZSeq α β (i + 1) := lt_of_le_of_ne (ZSeq_nonneg α β _) (Ne.symm hz)
    rw [mul_pow, one_pow, one_mul, Real.sq_sqrt (div_nonneg (RSeq_nonneg α β _) hzpos.le),
      div_pow, neg_sq, Real.sq_sqrt hzpos.le, ← add_div, ← ZSeq_eq_RSeq_add α β (by omega),
      div_self hz]
  · have hzpos : 0 < ZSeq α β (i + 1) := lt_of_le_of_ne (ZSeq_nonneg α β _) (Ne.symm hz)
    rw [mul_pow, neg_one_sq, one_mul, Real.sq_sqrt (div_nonneg (RSeq_nonneg α β _) hzpos.le),
      div_pow, neg_sq, Real.sq_sqrt hzpos.le, ← add_div, ← ZSeq_eq_RSeq_add α β (by omega),
      div_self hz]

private lemma sign_mul_sqrt_sq (α : ℝ) :
    (if 0 ≤ α then (1 : ℝ) else -1) * Real.sqrt (α ^ 2) = α := by
  split_ifs with hα
  · rw [one_mul, Real.sqrt_sq hα]
  · rw [Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hα)]; ring

/-- Product of consecutive Givens cosines: `c_{j-2} c_{j-1} = α / √Z_j` for `j ≥ 3`. -/
theorem givensCosSeq_mul_pred (α : ℝ) (β : ℕ → ℝ) {j : ℕ} (hj : 3 ≤ j)
    (hZ : ∀ k, 2 ≤ k → k ≤ j → ZSeq α β k ≠ 0) :
    givensCosSeq α β (j - 2) * givensCosSeq α β (j - 1) = α / Real.sqrt (ZSeq α β j) := by
  have hz_j1 : ZSeq α β (j - 1) ≠ 0 := hZ (j - 1) (by omega) (by omega)
  have hz_j : ZSeq α β j ≠ 0 := hZ j (by omega) (le_refl j)
  have h1 : j - 2 + 1 = j - 1 := by omega
  have h2 : j - 1 + 1 = j := by omega
  have htel := RSeq_div_ZSeq_mul_next α β (show 2 ≤ j - 1 by omega)
    (fun m hm1 hm2 ↦ hZ m hm1 (by omega))
  rw [h2] at htel
  have hsqrt_prod :
      Real.sqrt (RSeq α β (j - 1) / ZSeq α β (j - 1)) * Real.sqrt (RSeq α β j / ZSeq α β j) =
        Real.sqrt (α ^ 2) / Real.sqrt (ZSeq α β j) := by
    rw [← Real.sqrt_mul (div_nonneg (RSeq_nonneg α β _) (ZSeq_nonneg α β _)), htel,
      ZSeq_one, Real.sqrt_div (sq_nonneg α)]
  rcases Nat.even_or_odd (j - 2) with he | ho
  · have ho1 : Odd (j - 1) := by
      rw [show j - 1 = (j - 2) + 1 by omega]; exact he.add_one
    rw [givensCosSeq_even α β he, givensCosSeq_odd α β ho1, h1, h2]
    simp only [hz_j1, hz_j, ↓reduceIte]
    calc Real.sqrt (RSeq α β (j - 1) / ZSeq α β (j - 1)) *
          ((if 0 ≤ α then 1 else -1) * Real.sqrt (RSeq α β j / ZSeq α β j))
        = (if 0 ≤ α then 1 else -1) *
            (Real.sqrt (RSeq α β (j - 1) / ZSeq α β (j - 1)) *
              Real.sqrt (RSeq α β j / ZSeq α β j)) := by ring
      _ = ((if 0 ≤ α then 1 else -1) * Real.sqrt (α ^ 2)) / Real.sqrt (ZSeq α β j) := by
          rw [hsqrt_prod, mul_div_assoc']
      _ = α / Real.sqrt (ZSeq α β j) := by rw [sign_mul_sqrt_sq]
  · have he1 : Even (j - 1) := by
      rw [show j - 1 = (j - 2) + 1 by omega]; exact ho.add_one
    rw [givensCosSeq_odd α β ho, givensCosSeq_even α β he1, h1, h2]
    simp only [hz_j1, hz_j, ↓reduceIte]
    calc ((if 0 ≤ α then 1 else -1) * Real.sqrt (RSeq α β (j - 1) / ZSeq α β (j - 1))) *
          Real.sqrt (RSeq α β j / ZSeq α β j)
        = (if 0 ≤ α then 1 else -1) *
            (Real.sqrt (RSeq α β (j - 1) / ZSeq α β (j - 1)) *
              Real.sqrt (RSeq α β j / ZSeq α β j)) := by ring
      _ = ((if 0 ≤ α then 1 else -1) * Real.sqrt (α ^ 2)) / Real.sqrt (ZSeq α β j) := by
          rw [hsqrt_prod, mul_div_assoc']
      _ = α / Real.sqrt (ZSeq α β j) := by rw [sign_mul_sqrt_sq]

/-- First annihilation identity in step `j ≥ 3`:
`β_j c_{j-2} c_{j-1} + α s_{j-1} = 0`. -/
theorem beta_mul_givensCosSeq_mul_add_alpha_mul_givensSinSeq (α : ℝ) (β : ℕ → ℝ) {j : ℕ}
    (hj : 3 ≤ j) (hZ : ∀ k, 2 ≤ k → k ≤ j → ZSeq α β k ≠ 0) :
    β j * givensCosSeq α β (j - 2) * givensCosSeq α β (j - 1) +
      α * givensSinSeq α β (j - 1) = 0 := by
  have hz_j : ZSeq α β j ≠ 0 := hZ j (by omega) (le_refl j)
  have hsin : givensSinSeq α β (j - 1) = -β j / Real.sqrt (ZSeq α β j) := by
    rw [givensSinSeq, show j - 1 + 1 = j by omega]
    simp only [hz_j, ↓reduceIte]
  rw [mul_assoc, givensCosSeq_mul_pred α β hj hZ, hsin]
  ring

private lemma alpha_mul_givensCosSeq_pred (α : ℝ) (β : ℕ → ℝ) {j : ℕ} (hj : 3 ≤ j)
    (hZ : ∀ k, 2 ≤ k → k ≤ j → ZSeq α β k ≠ 0) :
    α * givensCosSeq α β (j - 1) =
      givensCosSeq α β (j - 2) * (RSeq α β j / Real.sqrt (ZSeq α β j)) := by
  have hz_j1 : ZSeq α β (j - 1) ≠ 0 := hZ (j - 1) (by omega) (by omega)
  have hz_j : ZSeq α β j ≠ 0 := hZ j (by omega) (le_refl j)
  have h1 : j - 2 + 1 = j - 1 := by omega
  have h2 : j - 1 + 1 = j := by omega
  have hcross := ZSeq_one_mul_RSeq_succ α β (show 2 ≤ j - 1 by omega)
    (fun m hm1 hm2 ↦ hZ m hm1 (by omega))
  rw [show j - 1 + 1 = j by omega, ZSeq_one] at hcross
  have hr_j1_nn : 0 ≤ RSeq α β (j - 1) := RSeq_nonneg α β _
  have hz_j1_nn : 0 ≤ ZSeq α β (j - 1) := ZSeq_nonneg α β _
  have hr_j_nn : 0 ≤ RSeq α β j := RSeq_nonneg α β _
  have hcore :
      Real.sqrt (α ^ 2) * Real.sqrt (RSeq α β j / ZSeq α β j) =
        Real.sqrt (RSeq α β (j - 1) / ZSeq α β (j - 1)) *
          (RSeq α β j / Real.sqrt (ZSeq α β j)) := by
    calc Real.sqrt (α ^ 2) * Real.sqrt (RSeq α β j / ZSeq α β j)
        = Real.sqrt (α ^ 2) * (Real.sqrt (RSeq α β j) / Real.sqrt (ZSeq α β j)) := by
            rw [Real.sqrt_div hr_j_nn]
      _ = Real.sqrt (α ^ 2 * RSeq α β j) / Real.sqrt (ZSeq α β j) := by
            rw [mul_div_assoc', ← Real.sqrt_mul (sq_nonneg α)]
      _ = Real.sqrt ((RSeq α β (j - 1) / ZSeq α β (j - 1)) * RSeq α β j ^ 2) /
            Real.sqrt (ZSeq α β j) := by rw [hcross]
      _ = (Real.sqrt (RSeq α β (j - 1) / ZSeq α β (j - 1)) * Real.sqrt (RSeq α β j ^ 2)) /
            Real.sqrt (ZSeq α β j) := by
            rw [Real.sqrt_mul (div_nonneg hr_j1_nn hz_j1_nn)]
      _ = Real.sqrt (RSeq α β (j - 1) / ZSeq α β (j - 1)) *
            (RSeq α β j / Real.sqrt (ZSeq α β j)) := by
            rw [Real.sqrt_sq hr_j_nn, mul_div_assoc']
  have hsign_abs : (if 0 ≤ α then (1 : ℝ) else -1) * α = Real.sqrt (α ^ 2) := by
    split_ifs with hα
    · rw [one_mul, Real.sqrt_sq hα]
    · rw [Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hα)]; ring
  rcases Nat.even_or_odd (j - 2) with he | ho
  · have ho1 : Odd (j - 1) := by
      rw [show j - 1 = (j - 2) + 1 by omega]; exact he.add_one
    rw [givensCosSeq_odd α β ho1, givensCosSeq_even α β he, h1, h2]
    simp only [hz_j, hz_j1, ↓reduceIte]
    calc α * ((if 0 ≤ α then 1 else -1) * Real.sqrt (RSeq α β j / ZSeq α β j))
        = ((if 0 ≤ α then 1 else -1) * α) * Real.sqrt (RSeq α β j / ZSeq α β j) := by ring
      _ = Real.sqrt (α ^ 2) * Real.sqrt (RSeq α β j / ZSeq α β j) := by rw [hsign_abs]
      _ = Real.sqrt (RSeq α β (j - 1) / ZSeq α β (j - 1)) *
            (RSeq α β j / Real.sqrt (ZSeq α β j)) := hcore
  · have he1 : Even (j - 1) := by
      rw [show j - 1 = (j - 2) + 1 by omega]; exact ho.add_one
    rw [givensCosSeq_even α β he1, givensCosSeq_odd α β ho, h1, h2]
    simp only [hz_j, hz_j1, ↓reduceIte]
    calc α * Real.sqrt (RSeq α β j / ZSeq α β j)
        = (if 0 ≤ α then 1 else -1) * Real.sqrt (α ^ 2) * Real.sqrt (RSeq α β j / ZSeq α β j) := by
          rw [sign_mul_sqrt_sq]
      _ = (if 0 ≤ α then 1 else -1) *
            (Real.sqrt (α ^ 2) * Real.sqrt (RSeq α β j / ZSeq α β j)) := by ring
      _ = (if 0 ≤ α then 1 else -1) *
            (Real.sqrt (RSeq α β (j - 1) / ZSeq α β (j - 1)) *
              (RSeq α β j / Real.sqrt (ZSeq α β j))) := by rw [hcore]
      _ = ((if 0 ≤ α then 1 else -1) * Real.sqrt (RSeq α β (j - 1) / ZSeq α β (j - 1))) *
            (RSeq α β j / Real.sqrt (ZSeq α β j)) := by ring

/-- Second Givens step entry formula for `j ≥ 3`:
`-β_j c_{j-2} s_{j-1} + α c_{j-1} = ± √R_{j+1}` (positive when `j` is even, `sign α` when `j` is
odd). -/
theorem neg_beta_mul_givensCosSeq_mul_givensSinSeq_add_alpha_mul_givensCosSeq
    (α : ℝ) (β : ℕ → ℝ) {j : ℕ} (hj : 3 ≤ j)
    (hZ : ∀ k, 2 ≤ k → k ≤ j → ZSeq α β k ≠ 0) :
    -β j * givensCosSeq α β (j - 2) * givensSinSeq α β (j - 1) +
      α * givensCosSeq α β (j - 1) =
        (if Even j then 1 else if 0 ≤ α then 1 else -1) * Real.sqrt (RSeq α β (j + 1)) := by
  have hz_j1 : ZSeq α β (j - 1) ≠ 0 := hZ (j - 1) (by omega) (by omega)
  have hz_j : ZSeq α β j ≠ 0 := hZ j (by omega) (le_refl j)
  have hsin : givensSinSeq α β (j - 1) = -β j / Real.sqrt (ZSeq α β j) := by
    rw [givensSinSeq, show j - 1 + 1 = j by omega]
    simp only [hz_j, ↓reduceIte]
  rw [alpha_mul_givensCosSeq_pred α β hj hZ, hsin]
  have hcomb :
      -β j * givensCosSeq α β (j - 2) * (-β j / Real.sqrt (ZSeq α β j)) +
        givensCosSeq α β (j - 2) * (RSeq α β j / Real.sqrt (ZSeq α β j)) =
      givensCosSeq α β (j - 2) * Real.sqrt (ZSeq α β j) := by
    have hsplit : givensCosSeq α β (j - 2) * (ZSeq α β j / Real.sqrt (ZSeq α β j)) =
        givensCosSeq α β (j - 2) * Real.sqrt (ZSeq α β j) := by
      rw [Real.div_sqrt]
    rw [← hsplit, ZSeq_eq_RSeq_add α β (by omega)]
    ring
  rw [hcomb]
  have hr_next : RSeq α β (j + 1) =
      (RSeq α β (j - 1) / ZSeq α β (j - 1)) * ZSeq α β j := by
    rw [show j + 1 = (j - 1) + 2 by omega, RSeq_add_two α β (by omega),
      show j - 1 + 1 = j by omega, div_mul_eq_mul_div]
  have hsqrt_next :
      Real.sqrt (RSeq α β (j - 1) / ZSeq α β (j - 1)) * Real.sqrt (ZSeq α β j) =
        Real.sqrt (RSeq α β (j + 1)) := by
    rw [← Real.sqrt_mul (div_nonneg (RSeq_nonneg α β _) (ZSeq_nonneg α β _)), hr_next]
  have h1 : j - 2 + 1 = j - 1 := by omega
  rcases Nat.even_or_odd j with he | ho
  · have he2 : Even (j - 2) := by rcases he with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
    rw [givensCosSeq_even α β he2, h1]
    simp only [he, hz_j1, ↓reduceIte, one_mul, hsqrt_next]
  · have ho2 : Odd (j - 2) := by rcases ho with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
    have hne : ¬Even j := Nat.not_even_iff_odd.mpr ho
    rw [givensCosSeq_odd α β ho2, h1]
    simp only [hne, hz_j1, ↓reduceIte, mul_assoc, hsqrt_next]

end GivensSeq

/-! ### 4. Givens Step Matrices, Rotated Ritz Matrix, and `U_j` -/

section RotatedRitz

/-- Elementary `n × n` planar Givens rotation `G_{i+1}` acting on rows `(i, i + 1)` with
parameters `(givensCosSeq α β (i + 1), givensSinSeq α β (i + 1))`. -/
noncomputable def givensStepMat (n : ℕ) (α : ℝ) (β : ℕ → ℝ) (i : ℕ) (hi : i + 1 < n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.givensMatrix ⟨i, by omega⟩ ⟨i + 1, hi⟩
    (givensCosSeq α β (i + 1)) (givensSinSeq α β (i + 1))

/-- Definitional expansion of `givensStepMat`. -/
theorem givensStepMat_def (n : ℕ) (α : ℝ) (β : ℕ → ℝ) (i : ℕ) (hi : i + 1 < n) :
    givensStepMat n α β i hi =
      Matrix.givensMatrix ⟨i, by omega⟩ ⟨i + 1, hi⟩
        (givensCosSeq α β (i + 1)) (givensSinSeq α β (i + 1)) := by rfl

/-- Every `givensStepMat` belongs to the orthogonal group `Matrix.unitaryGroup (Fin n) ℝ`. -/
theorem givensStepMat_mem_unitaryGroup (n : ℕ) (α : ℝ) (β : ℕ → ℝ) (i : ℕ) (hi : i + 1 < n) :
    givensStepMat n α β i hi ∈ Matrix.unitaryGroup (Fin n) ℝ := by
  refine Matrix.givensMatrix_mem_unitaryGroup (Fin.ne_of_lt (by simp)) ?_
  simpa [Real.norm_eq_abs, sq_abs] using givensCosSeq_sq_add_givensSinSeq_sq α β (by omega)

/-- Every `givensStepMat` has determinant `1`. -/
theorem det_givensStepMat (n : ℕ) (α : ℝ) (β : ℕ → ℝ) (i : ℕ) (hi : i + 1 < n) :
    (givensStepMat n α β i hi).det = 1 := by
  refine Matrix.det_givensMatrix (Fin.ne_of_lt (by simp)) ?_
  simpa [Real.norm_eq_abs, sq_abs] using givensCosSeq_sq_add_givensSinSeq_sq α β (by omega)

/-- Action of `givensStepMat` on row `r` outside `{i, i + 1}`. -/
theorem givensStepMat_mulVec_of_ne (n : ℕ) (α : ℝ) (β : ℕ → ℝ) {i : ℕ} (hi : i + 1 < n)
    (v : Fin n → ℝ) {r : Fin n} (hr1 : (r : ℕ) ≠ i) (hr2 : (r : ℕ) ≠ i + 1) :
    (givensStepMat n α β i hi *ᵥ v) r = v r := by
  have h1 : r ≠ ⟨i, by omega⟩ := fun h ↦ hr1 (congrArg Fin.val h)
  have h2 : r ≠ ⟨i + 1, hi⟩ := fun h ↦ hr2 (congrArg Fin.val h)
  rw [Matrix.mulVec, dotProduct]
  calc ∑ j : Fin n, givensStepMat n α β i hi r j * v j
      = ∑ j : Fin n, (if r = j then 1 else 0) * v j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [givensStepMat, Matrix.givensMatrix_apply_of_ne_row h1 h2]
    _ = v r := by simp

/-- Action of `givensStepMat` on row `i`. -/
theorem givensStepMat_mulVec_fst (n : ℕ) (α : ℝ) (β : ℕ → ℝ) {i : ℕ} (hi : i + 1 < n)
    (v : Fin n → ℝ) :
    (givensStepMat n α β i hi *ᵥ v) ⟨i, by omega⟩ =
      givensCosSeq α β (i + 1) * v ⟨i, by omega⟩ +
        givensSinSeq α β (i + 1) * v ⟨i + 1, hi⟩ := by
  have hne : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, hi⟩ := Fin.ne_of_lt (by simp)
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_add ⟨i, by omega⟩ ⟨i + 1, hi⟩ hne]
  · simp [givensStepMat, hne]
  · intro j _ ⟨hj1, hj2⟩
    rw [givensStepMat, Matrix.givensMatrix_apply_of_ne_col hj1 hj2]
    simp [hj1.symm]
  · simp
  · simp

/-- Action of `givensStepMat` on row `i + 1`. -/
theorem givensStepMat_mulVec_snd (n : ℕ) (α : ℝ) (β : ℕ → ℝ) {i : ℕ} (hi : i + 1 < n)
    (v : Fin n → ℝ) :
    (givensStepMat n α β i hi *ᵥ v) ⟨i + 1, hi⟩ =
      -givensSinSeq α β (i + 1) * v ⟨i, by omega⟩ +
        givensCosSeq α β (i + 1) * v ⟨i + 1, hi⟩ := by
  have hne : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, hi⟩ := Fin.ne_of_lt (by simp)
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_add ⟨i, by omega⟩ ⟨i + 1, hi⟩ hne]
  · simp [givensStepMat, hne]
  · intro j _ ⟨hj1, hj2⟩
    rw [givensStepMat, Matrix.givensMatrix_apply_of_ne_col hj1 hj2]
    simp [hj2.symm]
  · simp
  · simp

/-- Cumulative product `G_m ⋯ G_1` of the first `m` Givens rotations in dimension `n`. -/
noncomputable def givensChain (n : ℕ) (α : ℝ) (β : ℕ → ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | m + 1 => (if h : m + 1 < n then givensStepMat n α β m h else 1) * givensChain n α β m

/-- Definitional expansion of `givensChain`. -/
theorem givensChain_def (n : ℕ) (α : ℝ) (β : ℕ → ℝ) (m : ℕ) :
    givensChain n α β m = match m with
      | 0 => 1
      | m + 1 =>
          (if h : m + 1 < n then givensStepMat n α β m h else 1) * givensChain n α β m := by
  cases m <;> rfl

@[simp] theorem givensChain_zero (n : ℕ) (α : ℝ) (β : ℕ → ℝ) :
    givensChain n α β 0 = 1 := by rfl

theorem givensChain_succ (n : ℕ) (α : ℝ) (β : ℕ → ℝ) (m : ℕ) :
    givensChain n α β (m + 1) =
      (if h : m + 1 < n then givensStepMat n α β m h else 1) * givensChain n α β m := by rfl

/-- Every cumulative Givens product `givensChain n α β m` is orthogonal. -/
theorem givensChain_mem_unitaryGroup (n : ℕ) (α : ℝ) (β : ℕ → ℝ) (m : ℕ) :
    givensChain n α β m ∈ Matrix.unitaryGroup (Fin n) ℝ := by
  induction m with
  | zero => exact Submonoid.one_mem _
  | succ m ih =>
    rw [givensChain_succ]
    split_ifs with h
    · exact Submonoid.mul_mem _ (givensStepMat_mem_unitaryGroup n α β m h) ih
    · simpa using ih

/-- Every cumulative Givens product `givensChain n α β m` has determinant `1`. -/
theorem det_givensChain (n : ℕ) (α : ℝ) (β : ℕ → ℝ) (m : ℕ) :
    (givensChain n α β m).det = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [givensChain_succ, Matrix.det_mul, ih, mul_one]
    split_ifs with h
    · exact det_givensStepMat n α β m h
    · simp

/-- The Givens-rotated `(j + 1) × j` extended Ritz matrix `\tilde{U}_j = G_j ⋯ G_1 \tilde{T}_j`. -/
noncomputable def rotatedRitz (α : ℝ) (β : ℕ → ℝ) (j : ℕ) : Matrix (Fin (j + 1)) (Fin j) ℝ :=
  givensChain (j + 1) α β j * extendedRitz α β j

/-- Definitional expansion of `rotatedRitz`. -/
theorem rotatedRitz_def (α : ℝ) (β : ℕ → ℝ) (j : ℕ) :
    rotatedRitz α β j = givensChain (j + 1) α β j * extendedRitz α β j := by rfl

/-- The leading `j × j` upper square factor `U_j` of `rotatedRitz α β j`. -/
noncomputable def upperBandU (α : ℝ) (β : ℕ → ℝ) (j : ℕ) : Matrix (Fin j) (Fin j) ℝ :=
  (rotatedRitz α β j).topSquare

/-- Definitional expansion of `upperBandU`. -/
theorem upperBandU_def (α : ℝ) (β : ℕ → ℝ) (j : ℕ) :
    upperBandU α β j = (rotatedRitz α β j).topSquare := by rfl

/-- Entrywise relation between `upperBandU` and `rotatedRitz`. -/
@[simp, grind =] theorem upperBandU_apply (α : ℝ) (β : ℕ → ℝ) (j : ℕ) (r c : Fin j) :
    upperBandU α β j r c = rotatedRitz α β j r.castSucc c := by
  rw [upperBandU, Matrix.topSquare_apply]

/-- Column `c` of `extendedRitz α β j`. -/
def ritzCol (α : ℝ) (β : ℕ → ℝ) {j : ℕ} (c : Fin j) : Fin (j + 1) → ℝ :=
  fun r ↦ extendedRitz α β j r c

/-- Definitional expansion of `ritzCol`. -/
theorem ritzCol_def (α : ℝ) (β : ℕ → ℝ) {j : ℕ} (c : Fin j) :
    ritzCol α β c = fun r ↦ extendedRitz α β j r c := by rfl

/-- Entrywise evaluation formula for `ritzCol`. -/
@[simp, grind =]
theorem ritzCol_apply (α : ℝ) (β : ℕ → ℝ) {j : ℕ} (c : Fin j) (r : Fin (j + 1)) :
    ritzCol α β c r = extendedRitz α β j r c := by rfl

/-- The transformation vector `\boldsymbol{\tau}_j^{c+1} = G_c ⋯ G_1 \mathbf{t}_j^{c+1}`
for column `c : Fin j`. -/
noncomputable def tauVec (j : ℕ) (α : ℝ) (β : ℕ → ℝ) (c : Fin j) : Fin (j + 1) → ℝ :=
  givensChain (j + 1) α β c *ᵥ ritzCol α β c

/-- Definitional expansion of `tauVec`. -/
theorem tauVec_def (j : ℕ) (α : ℝ) (β : ℕ → ℝ) (c : Fin j) :
    tauVec j α β c = givensChain (j + 1) α β c *ᵥ ritzCol α β c := by rfl

private lemma givensStepMat_mulVec_eq_self_of_zero {n : ℕ} (α : ℝ) (β : ℕ → ℝ)
    {i : ℕ} (hi : i + 1 < n) {v : Fin n → ℝ}
    (hv1 : v ⟨i, by omega⟩ = 0) (hv2 : v ⟨i + 1, hi⟩ = 0) :
    givensStepMat n α β i hi *ᵥ v = v := by
  ext r
  by_cases h1 : (r : ℕ) = i
  · have hr : r = ⟨i, by omega⟩ := Fin.ext h1
    rw [hr, givensStepMat_mulVec_fst, hv1, hv2, mul_zero, mul_zero, add_zero]
  · by_cases h2 : (r : ℕ) = i + 1
    · have hr : r = ⟨i + 1, hi⟩ := Fin.ext h2
      rw [hr, givensStepMat_mulVec_snd, hv1, hv2, mul_zero, mul_zero, add_zero]
    · exact givensStepMat_mulVec_of_ne n α β hi v h1 h2

/-- Head invariance: if `v` vanishes on all indices `≤ m`, then `givensChain n α β m *ᵥ v = v`. -/
theorem givensChain_mulVec_of_vanish_le (n : ℕ) (α : ℝ) (β : ℕ → ℝ) {m : ℕ}
    {v : Fin n → ℝ} (hv : ∀ r : Fin n, (r : ℕ) ≤ m → v r = 0) :
    givensChain n α β m *ᵥ v = v := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' : givensChain n α β m *ᵥ v = v := ih (fun r hr ↦ hv r (by omega))
    rw [givensChain_succ, ← Matrix.mulVec_mulVec, ih']
    split_ifs with h
    · exact givensStepMat_mulVec_eq_self_of_zero α β h (hv _ (by simp)) (hv _ (by simp))
    · simp

/-- Support invariance above `m`: `givensChain n α β m` acts as the identity on all coordinates
`r` with `m < (r : ℕ)`. -/
theorem givensChain_mulVec_of_gt (n : ℕ) (α : ℝ) (β : ℕ → ℝ) (m : ℕ)
    (v : Fin n → ℝ) {r : Fin n} (hr : m < (r : ℕ)) :
    (givensChain n α β m *ᵥ v) r = v r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [givensChain_succ, ← Matrix.mulVec_mulVec]
    split_ifs with h
    · rw [givensStepMat_mulVec_of_ne n α β h _ (by omega) (by omega)]
      exact ih (by omega)
    · simpa using ih (by omega)

/-- Tail invariance: if `givensChain n α β m₁ *ᵥ v` vanishes on all rows `≥ m₁`, then for all
`m₂ ≥ m₁`, `givensChain n α β m₂ *ᵥ v = givensChain n α β m₁ *ᵥ v`. -/
theorem givensChain_mulVec_eq_of_vanish_ge (n : ℕ) (α : ℝ) (β : ℕ → ℝ) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) {v : Fin n → ℝ}
    (hvan : ∀ r : Fin n, m₁ ≤ (r : ℕ) → (givensChain n α β m₁ *ᵥ v) r = 0) :
    givensChain n α β m₂ *ᵥ v = givensChain n α β m₁ *ᵥ v := by
  induction m₂, hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [givensChain_succ, ← Matrix.mulVec_mulVec, ih]
    split_ifs with h
    · exact givensStepMat_mulVec_eq_self_of_zero α β h (hvan _ (by simp; omega))
        (hvan _ (by simp; omega))
    · simp

private lemma dite_givensStepMat (n : ℕ) (α : ℝ) (β : ℕ → ℝ) (i : ℕ) (hi : i + 1 < n) :
    (if h : i + 1 < n then givensStepMat n α β i h else 1) = givensStepMat n α β i hi := by
  split_ifs; rfl

/-- Exact formula for `\boldsymbol{\tau}_j^{c+1}` under `Z_2, ..., Z_j ≠ 0`. -/
theorem tauVec_apply (j : ℕ) (α : ℝ) (β : ℕ → ℝ) (c : Fin j)
    (hZ : ∀ k, 2 ≤ k → k ≤ j → ZSeq α β k ≠ 0) (r : Fin (j + 1)) :
    tauVec j α β c r =
      if (r : ℕ) + 2 = (c : ℕ) then
        -β (c : ℕ) * β ((c : ℕ) + 1) / Real.sqrt (ZSeq α β (c : ℕ))
      else if (r : ℕ) = (c : ℕ) then
        (if Even ((c : ℕ) + 1) then 1 else if 0 ≤ α then 1 else -1) *
          Real.sqrt (RSeq α β ((c : ℕ) + 2))
      else if (r : ℕ) = (c : ℕ) + 1 then -β ((c : ℕ) + 2)
      else 0 := by
  rcases Nat.lt_trichotomy (c : ℕ) 1 with hc0 | hc1 | hc2
  · have hc_eq : (c : ℕ) = 0 := by omega
    rw [tauVec, hc_eq, givensChain_zero, Matrix.one_mulVec, ritzCol, extendedRitz_apply]
    simp only [hc_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      zero_add, RSeq_two, Nat.not_even_one]
    have hsign : (if 0 ≤ α then (1 : ℝ) else -1) * Real.sqrt (α ^ 2) = α := sign_mul_sqrt_sq α
    split_ifs <;> simp_all
  · have hc_eq : (c : ℕ) = 1 := hc1
    have hc_lt : 1 < j := hc_eq ▸ c.isLt
    have hz2 : ZSeq α β 2 ≠ 0 := hZ 2 (le_refl 2) (by omega)
    have hr0_1 : (0 : ℕ) + 1 < j + 1 := by omega
    rw [tauVec, hc_eq, givensChain_succ, givensChain_zero, Matrix.mul_one,
      dite_givensStepMat (j + 1) α β 0 hr0_1]
    have hc1_val : givensCosSeq α β 1 = α / Real.sqrt (ZSeq α β 2) := by
      rw [givensCosSeq_one]; simp only [hz2, ↓reduceIte]
    have hs1_val : givensSinSeq α β 1 = -β 2 / Real.sqrt (ZSeq α β 2) := by
      rw [givensSinSeq]; simp only [hz2, ↓reduceIte]
    have h0_val : ritzCol α β c ⟨0, by omega⟩ = β 2 := by
      have h0 : (⟨0, by omega⟩ : Fin (j + 1)) = (⟨0, by omega⟩ : Fin j).castSucc := by ext; rfl
      rw [ritzCol, h0, extendedRitz_apply_superdiag α β (by simp [hc_eq])]
    have h1_val : ritzCol α β c ⟨1, hr0_1⟩ = α := by
      have h1 : (⟨1, hr0_1⟩ : Fin (j + 1)) = c.castSucc := by ext; simp [hc_eq]
      rw [ritzCol, h1, extendedRitz_apply_castSucc]
    have hc1_eq : (givensStepMat (j + 1) α β 0 hr0_1 *ᵥ ritzCol α β c) ⟨0, by omega⟩ = 0 := by
      rw [givensStepMat_mulVec_fst, h0_val, h1_val, hc1_val, hs1_val]; simp; ring
    have hc1_1 : (givensStepMat (j + 1) α β 0 hr0_1 *ᵥ ritzCol α β c) ⟨1, hr0_1⟩ =
        Real.sqrt (ZSeq α β 2) := by
      rw [givensStepMat_mulVec_snd, h0_val, h1_val, hc1_val, hs1_val]
      simp only [neg_div, neg_neg]
      have hnum : β 2 * (β 2 / Real.sqrt (ZSeq α β 2)) + α * (α / Real.sqrt (ZSeq α β 2)) =
          ZSeq α β 2 / Real.sqrt (ZSeq α β 2) := by
        rw [ZSeq_two, ZSeq_one]; ring
      rw [mul_comm (β 2 / Real.sqrt (ZSeq α β 2)), mul_comm (α / Real.sqrt (ZSeq α β 2)), hnum,
        Real.div_sqrt]
    by_cases hr0 : (r : ℕ) = 0
    · have hreq : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hreq, hc1_eq]; simp
    · by_cases hr1 : (r : ℕ) = 1
      · have hreq : r = ⟨1, hr0_1⟩ := Fin.ext hr1
        rw [hreq, hc1_1]; simp
      · by_cases hr2 : (r : ℕ) = 2
        · rw [givensStepMat_mulVec_of_ne (j + 1) α β hr0_1 _ hr0 hr1, ritzCol]
          have hreq : r = c.succ := Fin.ext (by simp [hc_eq, hr2])
          rw [hreq, extendedRitz_apply_succ]; simp [hc_eq]
        · rw [givensStepMat_mulVec_of_ne (j + 1) α β hr0_1 _ hr0 hr1, ritzCol,
            extendedRitz_apply_of_off_tridiag α β (by left; omega)]
          simp [hr1, hr2]
  · set m : ℕ := (c : ℕ) - 2
    have hcm : (c : ℕ) = m + 2 := by omega
    have hm1 : m + 1 < j + 1 := by omega
    have hm2 : m + 2 < j + 1 := by omega
    have hvan : ∀ s : Fin (j + 1), (s : ℕ) ≤ m → ritzCol α β c s = 0 := fun s hs ↦
      extendedRitz_apply_of_off_tridiag α β (by right; omega)
    have hchain_split :
        givensChain (j + 1) α β (c : ℕ) =
          givensStepMat (j + 1) α β (m + 1) hm2 *
            givensStepMat (j + 1) α β m hm1 *
              givensChain (j + 1) α β m := by
      rw [hcm, givensChain_succ, dite_givensStepMat (j + 1) α β (m + 1) hm2,
        givensChain_succ, dite_givensStepMat (j + 1) α β m hm1, Matrix.mul_assoc]
    rw [tauVec, hchain_split, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      givensChain_mulVec_of_vanish_le (j + 1) α β hvan]
    set v1 := givensStepMat (j + 1) α β m hm1 *ᵥ ritzCol α β c
    have hcol_m : ritzCol α β c ⟨m, by omega⟩ = 0 := hvan _ (by simp)
    have hcol_m1 : ritzCol α β c ⟨m + 1, hm1⟩ = β (m + 3) := by
      have hr : (⟨m + 1, hm1⟩ : Fin (j + 1)) = (⟨m + 1, by omega⟩ : Fin j).castSucc := by ext; rfl
      rw [ritzCol, hr, extendedRitz_apply_superdiag α β (by simp [hcm])]
    have hcol_m2 : ritzCol α β c ⟨m + 2, hm2⟩ = α := by
      have hr : (⟨m + 2, hm2⟩ : Fin (j + 1)) = c.castSucc := by ext; simp [hcm]
      rw [ritzCol, hr, extendedRitz_apply_castSucc]
    have hcol_m3 : ritzCol α β c ⟨m + 3, by omega⟩ = -β (m + 4) := by
      have hr : (⟨m + 3, by omega⟩ : Fin (j + 1)) = c.succ := by ext; simp [hcm]
      rw [ritzCol, hr, extendedRitz_apply_succ, hcm]
    have hv1_m : v1 ⟨m, by omega⟩ = givensSinSeq α β (m + 1) * β (m + 3) := by
      rw [show v1 = givensStepMat (j + 1) α β m hm1 *ᵥ ritzCol α β c from rfl,
        givensStepMat_mulVec_fst, hcol_m, hcol_m1, mul_zero, zero_add]
    have hv1_m1 : v1 ⟨m + 1, hm1⟩ = givensCosSeq α β (m + 1) * β (m + 3) := by
      rw [show v1 = givensStepMat (j + 1) α β m hm1 *ᵥ ritzCol α β c from rfl,
        givensStepMat_mulVec_snd, hcol_m, hcol_m1, mul_zero, zero_add]
    have hv1_m2 : v1 ⟨m + 2, hm2⟩ = α := by
      rw [show v1 = givensStepMat (j + 1) α β m hm1 *ᵥ ritzCol α β c from rfl,
        givensStepMat_mulVec_of_ne _ _ _ hm1 _ (by simp) (by simp), hcol_m2]
    have hZ_sub : ∀ k, 2 ≤ k → k ≤ m + 3 → ZSeq α β k ≠ 0 :=
      fun k hk1 hk2 ↦ hZ k hk1 (by omega)
    have hzm2 : ZSeq α β (m + 2) ≠ 0 := hZ (m + 2) (by omega) (by omega)
    by_cases hrm : (r : ℕ) = m
    · have hreq : r = ⟨m, by omega⟩ := Fin.ext hrm
      rw [givensStepMat_mulVec_of_ne _ _ _ hm2 v1 (by omega) (by omega), hreq, hv1_m,
        givensSinSeq]
      simp only [hzm2, hcm, ↓reduceIte]; ring
    · by_cases hrm1 : (r : ℕ) = m + 1
      · have hreq : r = ⟨m + 1, hm1⟩ := Fin.ext hrm1
        rw [hreq, givensStepMat_mulVec_fst, hv1_m1, hv1_m2]
        have hzero := beta_mul_givensCosSeq_mul_add_alpha_mul_givensSinSeq α β
          (show 3 ≤ m + 3 by omega) hZ_sub
        rw [show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega] at hzero
        simp only [hcm, show ¬(m + 1 + 2 = m + 2) by omega,
          show ¬(m + 1 = m + 2) by omega, show ¬(m + 1 = m + 2 + 1) by omega, ↓reduceIte]
        linarith
      · by_cases hrm2 : (r : ℕ) = m + 2
        · have hreq : r = ⟨m + 1 + 1, hm2⟩ := Fin.ext (by omega)
          rw [hreq, givensStepMat_mulVec_snd, hv1_m1, hv1_m2]
          have hval := neg_beta_mul_givensCosSeq_mul_givensSinSeq_add_alpha_mul_givensCosSeq α β
            (show 3 ≤ m + 3 by omega) hZ_sub
          rw [show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega] at hval
          simp only [hcm, show ¬(m + 2 + 2 = m + 2) by omega, ↓reduceIte]
          calc -givensSinSeq α β (m + 2) * (givensCosSeq α β (m + 1) * β (m + 3)) +
                givensCosSeq α β (m + 2) * α
              = -β (m + 3) * givensCosSeq α β (m + 1) * givensSinSeq α β (m + 2) +
                  α * givensCosSeq α β (m + 2) := by ring
            _ = (if Even (m + 2 + 1) then 1 else if 0 ≤ α then 1 else -1) *
                  Real.sqrt (RSeq α β (m + 2 + 2)) := by
                simpa only [show m + 3 + 1 = m + 2 + 2 by omega] using hval
        · by_cases hrm3 : (r : ℕ) = m + 3
          · have hreq : r = ⟨m + 3, by omega⟩ := Fin.ext hrm3
            rw [givensStepMat_mulVec_of_ne _ _ _ hm2 v1 (by omega) (by omega),
              show v1 = givensStepMat (j + 1) α β m hm1 *ᵥ ritzCol α β c from rfl,
              givensStepMat_mulVec_of_ne _ _ _ hm1 _ (by omega) (by omega), hreq, hcol_m3]
            simp [hcm]
          · rw [givensStepMat_mulVec_of_ne _ _ _ hm2 v1 (by omega) (by omega),
              show v1 = givensStepMat (j + 1) α β m hm1 *ᵥ ritzCol α β c from rfl,
              givensStepMat_mulVec_of_ne _ _ _ hm1 _ (by omega) (by omega),
              ritzCol, extendedRitz_apply_of_off_tridiag α β (by omega)]
            simp [hcm, hrm, hrm2, hrm3]

private lemma tauVec_pair_props (j : ℕ) (α : ℝ) (β : ℕ → ℝ) (c : Fin j)
    (hZ : ∀ k, 2 ≤ k → k ≤ j → ZSeq α β k ≠ 0) :
    let a := tauVec j α β c c.castSucc
    let b := tauVec j α β c c.succ
    a = (if Even ((c : ℕ) + 1) then 1 else if 0 ≤ α then 1 else -1) *
        Real.sqrt (RSeq α β ((c : ℕ) + 2)) ∧
      b = -β ((c : ℕ) + 2) ∧
      ‖a‖ ^ 2 + ‖b‖ ^ 2 = ZSeq α β ((c : ℕ) + 2) ∧
      ((a = 0 ∧ b = 0) ↔ ZSeq α β ((c : ℕ) + 2) = 0) := by
  have ha : tauVec j α β c c.castSucc =
      (if Even ((c : ℕ) + 1) then 1 else if 0 ≤ α then 1 else -1) *
        Real.sqrt (RSeq α β ((c : ℕ) + 2)) := by
    rw [tauVec_apply j α β c hZ c.castSucc]
    simp only [Fin.val_castSucc, show ¬((c : ℕ) + 2 = (c : ℕ)) by omega, ↓reduceIte]
  have hb : tauVec j α β c c.succ = -β ((c : ℕ) + 2) := by
    rw [tauVec_apply j α β c hZ c.succ]
    simp only [Fin.val_succ, show ¬((c : ℕ) + 1 + 2 = (c : ℕ)) by omega,
      show ¬((c : ℕ) + 1 = (c : ℕ)) by omega, ↓reduceIte]
  have hr_nn : 0 ≤ RSeq α β ((c : ℕ) + 2) := RSeq_nonneg α β _
  have hs1 : (if Even ((c : ℕ) + 1) then (1 : ℝ) else if 0 ≤ α then 1 else -1) ^ 2 = 1 := by
    split_ifs <;> norm_num
  have hsum : ‖tauVec j α β c c.castSucc‖ ^ 2 + ‖tauVec j α β c c.succ‖ ^ 2 =
      ZSeq α β ((c : ℕ) + 2) := by
    rw [ha, hb]
    simp only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hr_nn, neg_sq, hs1, one_mul]
    rw [ZSeq_eq_RSeq_add α β (by omega)]
  refine ⟨ha, hb, hsum, ?_⟩
  constructor
  · intro ⟨h1, h2⟩
    have h1' : RSeq α β ((c : ℕ) + 2) = 0 := by
      rw [ha] at h1
      rcases mul_eq_zero.mp h1 with hs | hsq
      · split_ifs at hs <;> norm_num at hs
      · exact (Real.sqrt_eq_zero hr_nn).mp hsq
    have h2' : β ((c : ℕ) + 2) = 0 := by rw [hb] at h2; linarith
    rw [ZSeq_eq_RSeq_add α β (by omega), h1', h2']; norm_num
  · intro hz
    have hr0 : RSeq α β ((c : ℕ) + 2) = 0 := by
      have h0 := hz; rw [ZSeq_eq_RSeq_add α β (by omega)] at h0
      linarith [sq_nonneg (β ((c : ℕ) + 2))]
    have hb0 : β ((c : ℕ) + 2) = 0 := by
      have h0 := hz; rw [ZSeq_eq_RSeq_add α β (by omega), hr0, zero_add] at h0
      exact sq_eq_zero_iff.mp h0
    simp [ha, hb, hr0, hb0]

/-- The constructive cosine parameter `Matrix.givensCos` evaluated on rows `(c, c + 1)` of
`tauVec j α β c` equals `givensCosSeq α β (c + 1)`. -/
theorem tauVec_givensCos_eq (j : ℕ) (α : ℝ) (β : ℕ → ℝ) (c : Fin j)
    (hZ : ∀ k, 2 ≤ k → k ≤ j → ZSeq α β k ≠ 0) :
    Matrix.givensCos (tauVec j α β c c.castSucc) (tauVec j α β c c.succ) =
      givensCosSeq α β ((c : ℕ) + 1) := by
  obtain ⟨ha, _, hsum, hiff⟩ := tauVec_pair_props j α β c hZ
  rw [Matrix.givensCos_def, givensCosSeq, hsum]
  by_cases hz : ZSeq α β ((c : ℕ) + 2) = 0
  · simp [hiff.mpr hz, hz]
  · have hnot0 : ¬(tauVec j α β c c.castSucc = 0 ∧ tauVec j α β c c.succ = 0) :=
      fun h ↦ hz (hiff.mp h)
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot0 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hz h)), star_trivial, ha,
      Real.sqrt_div (RSeq_nonneg α β _), RCLike.ofReal_real_eq_id, id_eq]
    dsimp only
    rw [show (c : ℕ) + 1 + 1 = (c : ℕ) + 2 by ring]
    split_ifs <;> ring

/-- The constructive sine parameter `Matrix.givensSin` evaluated on rows `(c, c + 1)` of
`tauVec j α β c` equals `givensSinSeq α β (c + 1)`. -/
theorem tauVec_givensSin_eq (j : ℕ) (α : ℝ) (β : ℕ → ℝ) (c : Fin j)
    (hZ : ∀ k, 2 ≤ k → k ≤ j → ZSeq α β k ≠ 0) :
    Matrix.givensSin (tauVec j α β c c.castSucc) (tauVec j α β c c.succ) =
      givensSinSeq α β ((c : ℕ) + 1) := by
  obtain ⟨_, hb, hsum, hiff⟩ := tauVec_pair_props j α β c hZ
  rw [Matrix.givensSin_def, givensSinSeq, hsum]
  by_cases hz : ZSeq α β ((c : ℕ) + 2) = 0
  · simp [hiff.mpr hz, hz]
  · have hnot0 : ¬(tauVec j α β c c.castSucc = 0 ∧ tauVec j α β c c.succ = 0) :=
      fun h ↦ hz (hiff.mp h)
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot0 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hz h)), star_trivial, hb,
      RCLike.ofReal_real_eq_id, id_eq, show (c : ℕ) + 1 + 1 = (c : ℕ) + 2 by ring]

/-- Column truncation identity: applying `G_{c+1} ⋯ G_1` to column `c` of `extendedRitz α β j`
yields a vector with `\sqrt{Z_{c+2}}` at row `c`, `-\beta_c \beta_{c+1} / \sqrt{Z_c}` at row
`c - 2` (when `c ≥ 2`), and `0` everywhere else (in particular vanishing on all rows `≥ c + 1`). -/
theorem givensChain_succ_mulVec_ritzCol (j : ℕ) (α : ℝ) (β : ℕ → ℝ) (c : Fin j)
    (hZ : ∀ k, 2 ≤ k → k ≤ j → ZSeq α β k ≠ 0) (r : Fin (j + 1)) :
    (givensChain (j + 1) α β ((c : ℕ) + 1) *ᵥ ritzCol α β c) r =
      if (r : ℕ) = (c : ℕ) then Real.sqrt (ZSeq α β ((c : ℕ) + 2))
      else if (r : ℕ) + 2 = (c : ℕ) then
        -β (c : ℕ) * β ((c : ℕ) + 1) / Real.sqrt (ZSeq α β (c : ℕ))
      else 0 := by
  have hlt : (c : ℕ) + 1 < j + 1 := by omega
  rw [givensChain_succ, ← Matrix.mulVec_mulVec, dite_givensStepMat (j + 1) α β c hlt]
  change (givensStepMat (j + 1) α β c hlt *ᵥ tauVec j α β c) r = _
  have hcos := tauVec_givensCos_eq j α β c hZ
  have hsin := tauVec_givensSin_eq j α β c hZ
  obtain ⟨_, _, hsum, _⟩ := tauVec_pair_props j α β c hZ
  by_cases hrc : (r : ℕ) = (c : ℕ)
  · have hreq : r = ⟨(c : ℕ), by omega⟩ := Fin.ext hrc
    simp only [hrc, ↓reduceIte]
    rw [hreq, givensStepMat_mulVec_fst]
    have ha_eq : (⟨(c : ℕ), by omega⟩ : Fin (j + 1)) = c.castSucc := by ext; rfl
    have hb_eq : (⟨(c : ℕ) + 1, hlt⟩ : Fin (j + 1)) = c.succ := by ext; simp
    rw [ha_eq, hb_eq, ← hcos, ← hsin, Matrix.givensCos_mul_add_givensSin_mul, hsum,
      RCLike.ofReal_real_eq_id, id_eq]
  · by_cases hrc1 : (r : ℕ) = (c : ℕ) + 1
    · have hreq : r = ⟨(c : ℕ) + 1, hlt⟩ := Fin.ext hrc1
      simp only [hrc, show ¬((r : ℕ) + 2 = (c : ℕ)) by omega, ↓reduceIte]
      rw [hreq, givensStepMat_mulVec_snd]
      have ha_eq : (⟨(c : ℕ), by omega⟩ : Fin (j + 1)) = c.castSucc := by ext; rfl
      have hb_eq : (⟨(c : ℕ) + 1, hlt⟩ : Fin (j + 1)) = c.succ := by ext; simp
      rw [ha_eq, hb_eq, ← hcos, ← hsin]
      have hann := Matrix.neg_star_givensSin_mul_add_star_givensCos_mul
        (tauVec j α β c c.castSucc) (tauVec j α β c c.succ)
      simpa only [star_trivial] using hann
    · rw [givensStepMat_mulVec_of_ne _ _ _ hlt _ hrc hrc1, tauVec_apply j α β c hZ r]
      simp only [hrc, hrc1, ↓reduceIte]

/-- Exact column-truncation theorem: `rotatedRitz α β j r c = (G_{c+1} ⋯ G_1 t_j^c)_r`. -/
theorem rotatedRitz_col_eq (j : ℕ) (α : ℝ) (β : ℕ → ℝ) (c : Fin j)
    (hZ : ∀ k, 2 ≤ k → k ≤ j → ZSeq α β k ≠ 0) (r : Fin (j + 1)) :
    rotatedRitz α β j r c = (givensChain (j + 1) α β ((c : ℕ) + 1) *ᵥ ritzCol α β c) r := by
  have hcol : rotatedRitz α β j r c = (givensChain (j + 1) α β j *ᵥ ritzCol α β c) r := by
    rw [rotatedRitz, Matrix.mulVec, dotProduct, Matrix.mul_apply]; rfl
  rw [hcol]
  have hvan : ∀ s : Fin (j + 1), (c : ℕ) + 1 ≤ (s : ℕ) →
      (givensChain (j + 1) α β ((c : ℕ) + 1) *ᵥ ritzCol α β c) s = 0 := by
    intro s hs
    rw [givensChain_succ_mulVec_ritzCol j α β c hZ s]
    simp [show (s : ℕ) ≠ (c : ℕ) by omega, show ¬((s : ℕ) + 2 = (c : ℕ)) by omega]
  rw [givensChain_mulVec_eq_of_vanish_ge (j + 1) α β (show (c : ℕ) + 1 ≤ j by omega) hvan]

/-- **Master entry formula for `rotatedRitz α β j`** under `Z_2, ..., Z_j ≠ 0`. -/
theorem rotatedRitz_apply_of_hZ (j : ℕ) (α : ℝ) (β : ℕ → ℝ)
    (hZ : ∀ k, 2 ≤ k → k ≤ j → ZSeq α β k ≠ 0) (r : Fin (j + 1)) (c : Fin j) :
    rotatedRitz α β j r c =
      if (r : ℕ) = (c : ℕ) then Real.sqrt (ZSeq α β ((c : ℕ) + 2))
      else if (r : ℕ) + 2 = (c : ℕ) then
        -β (c : ℕ) * β ((c : ℕ) + 1) / Real.sqrt (ZSeq α β (c : ℕ))
      else 0 := by
  rw [rotatedRitz_col_eq j α β c hZ r, givensChain_succ_mulVec_ritzCol j α β c hZ r]

/-- Incremental stability of `rotatedRitz`: extending `j` to `j + 1` leaves all earlier columns
unchanged in the top `j + 1` rows. -/
theorem rotatedRitz_castSucc_castSucc (α : ℝ) (β : ℕ → ℝ) (j : ℕ)
    (hZ : ∀ k, 2 ≤ k → k ≤ j + 1 → ZSeq α β k ≠ 0) (r : Fin (j + 1)) (c : Fin j) :
    rotatedRitz α β (j + 1) r.castSucc c.castSucc = rotatedRitz α β j r c := by
  rw [rotatedRitz_apply_of_hZ (j + 1) α β hZ r.castSucc c.castSucc,
    rotatedRitz_apply_of_hZ j α β (fun k hk1 hk2 ↦ hZ k hk1 (by omega)) r c]
  simp

/-- Incremental stability of `upperBandU`: `U_j` is the leading `j × j` principal submatrix of
`U_{j+1}`. -/
theorem upperBandU_castSucc_castSucc (α : ℝ) (β : ℕ → ℝ) (j : ℕ)
    (hZ : ∀ k, 2 ≤ k → k ≤ j + 1 → ZSeq α β k ≠ 0) (r c : Fin j) :
    upperBandU α β (j + 1) r.castSucc c.castSucc = upperBandU α β j r c := by
  simpa only [upperBandU_apply] using rotatedRitz_castSucc_castSucc α β j hZ r.castSucc c

end RotatedRitz

/-! ### 5. Band Sparsity, Exact Formulas, and Invertibility -/

section Theorem3_1

/-- The bottom row of `rotatedRitz α β j` is identically `0` when `Z_2, ..., Z_j ≠ 0`. -/
theorem rotatedRitz_bottom_row_of_hZ (α : ℝ) (β : ℕ → ℝ) (j : ℕ)
    (hZ : ∀ k, 2 ≤ k → k ≤ j → ZSeq α β k ≠ 0) (c : Fin j) :
    rotatedRitz α β j (Fin.last j) c = 0 := by
  rw [rotatedRitz_apply_of_hZ j α β hZ]
  have hc : (c : ℕ) < j := c.isLt
  simp [show j ≠ (c : ℕ) by omega, show ¬(j + 2 = (c : ℕ)) by omega]

/-- The bottom row of `rotatedRitz α β j` is identically `0` under non-breakdown
`0 < β_k` (`2 ≤ k ≤ j`). -/
theorem rotatedRitz_bottom_row (α : ℝ) (β : ℕ → ℝ) (j : ℕ)
    (hβ : ∀ k, 2 ≤ k → k ≤ j → 0 < β k) (c : Fin j) :
    rotatedRitz α β j (Fin.last j) c = 0 :=
  rotatedRitz_bottom_row_of_hZ α β j (ZSeq_ne_zero_of_pos α β hβ) c

/-- `upperBandU α β j` is upper triangular (`r > c → U_{r,c} = 0`) when `Z_2, ..., Z_j ≠ 0`. -/
theorem upperBandU_isUpperTriangular_of_hZ (α : ℝ) (β : ℕ → ℝ) (j : ℕ)
    (hZ : ∀ k, 2 ≤ k → k ≤ j → ZSeq α β k ≠ 0) :
    (upperBandU α β j).IsUpperTriangular := by
  intro r c hcr
  have hcr' : (c : ℕ) < (r : ℕ) := hcr
  rw [upperBandU_apply, rotatedRitz_apply_of_hZ j α β hZ]
  simp [show (r : ℕ) ≠ (c : ℕ) by omega, show ¬((r : ℕ) + 2 = (c : ℕ)) by omega]

/-- `upperBandU α β j` is upper triangular under non-breakdown `0 < β_k` (`2 ≤ k ≤ j`). -/
theorem upperBandU_isUpperTriangular (α : ℝ) (β : ℕ → ℝ) (j : ℕ)
    (hβ : ∀ k, 2 ≤ k → k ≤ j → 0 < β k) :
    (upperBandU α β j).IsUpperTriangular :=
  upperBandU_isUpperTriangular_of_hZ α β j (ZSeq_ne_zero_of_pos α β hβ)

/-- The first superdiagonal of `upperBandU α β j` is identically `0`. -/
theorem upperBandU_apply_superdiag1_of_hZ (α : ℝ) (β : ℕ → ℝ) (j : ℕ)
    (hZ : ∀ k, 2 ≤ k → k ≤ j → ZSeq α β k ≠ 0) {r c : Fin j} (hrc : (r : ℕ) + 1 = (c : ℕ)) :
    upperBandU α β j r c = 0 := by
  rw [upperBandU_apply, rotatedRitz_apply_of_hZ j α β hZ]
  simp [show (r : ℕ) ≠ (c : ℕ) by omega, show ¬((r : ℕ) + 2 = (c : ℕ)) by omega]

/-- The first superdiagonal of `upperBandU α β j` is identically `0` under `0 < β_k`
(`2 ≤ k ≤ j`). -/
theorem upperBandU_apply_superdiag1 (α : ℝ) (β : ℕ → ℝ) (j : ℕ)
    (hβ : ∀ k, 2 ≤ k → k ≤ j → 0 < β k) {r c : Fin j} (hrc : (r : ℕ) + 1 = (c : ℕ)) :
    upperBandU α β j r c = 0 :=
  upperBandU_apply_superdiag1_of_hZ α β j (ZSeq_ne_zero_of_pos α β hβ) hrc

/-- All entries strictly above the second superdiagonal of `upperBandU α β j` vanish. -/
theorem upperBandU_apply_of_add_two_lt_of_hZ (α : ℝ) (β : ℕ → ℝ) (j : ℕ)
    (hZ : ∀ k, 2 ≤ k → k ≤ j → ZSeq α β k ≠ 0) {r c : Fin j} (hrc : (r : ℕ) + 2 < (c : ℕ)) :
    upperBandU α β j r c = 0 := by
  rw [upperBandU_apply, rotatedRitz_apply_of_hZ j α β hZ]
  simp [show (r : ℕ) ≠ (c : ℕ) by omega, show ¬((r : ℕ) + 2 = (c : ℕ)) by omega]

/-- All entries strictly above the second superdiagonal of `upperBandU α β j` vanish under
`0 < β_k` (`2 ≤ k ≤ j`). -/
theorem upperBandU_apply_of_add_two_lt (α : ℝ) (β : ℕ → ℝ) (j : ℕ)
    (hβ : ∀ k, 2 ≤ k → k ≤ j → 0 < β k) {r c : Fin j} (hrc : (r : ℕ) + 2 < (c : ℕ)) :
    upperBandU α β j r c = 0 :=
  upperBandU_apply_of_add_two_lt_of_hZ α β j (ZSeq_ne_zero_of_pos α β hβ) hrc

/-- Combined band-sparsity characterization: every entry outside the main diagonal and the second
superdiagonal of `upperBandU α β j` is `0`. -/
theorem upperBandU_apply_of_ne (α : ℝ) (β : ℕ → ℝ) (j : ℕ)
    (hβ : ∀ k, 2 ≤ k → k ≤ j → 0 < β k) {r c : Fin j}
    (h1 : (r : ℕ) ≠ (c : ℕ)) (h2 : (r : ℕ) + 2 ≠ (c : ℕ)) :
    upperBandU α β j r c = 0 := by
  rw [upperBandU_apply, rotatedRitz_apply_of_hZ j α β (ZSeq_ne_zero_of_pos α β hβ)]
  simp [h1, h2]

/-- Exact diagonal entry of `upperBandU α β j`: `U_{k,k} = √Z_{k+2}`. -/
theorem upperBandU_diag_of_hZ (α : ℝ) (β : ℕ → ℝ) (j : ℕ)
    (hZ : ∀ k, 2 ≤ k → k ≤ j → ZSeq α β k ≠ 0) (k : Fin j) :
    upperBandU α β j k k = Real.sqrt (ZSeq α β ((k : ℕ) + 2)) := by
  rw [upperBandU_apply, rotatedRitz_apply_of_hZ j α β hZ]
  simp

/-- Exact diagonal entry of `upperBandU α β j` under `0 < β_k` (`2 ≤ k ≤ j`). -/
theorem upperBandU_diag (α : ℝ) (β : ℕ → ℝ) (j : ℕ)
    (hβ : ∀ k, 2 ≤ k → k ≤ j → 0 < β k) (k : Fin j) :
    upperBandU α β j k k = Real.sqrt (ZSeq α β ((k : ℕ) + 2)) :=
  upperBandU_diag_of_hZ α β j (ZSeq_ne_zero_of_pos α β hβ) k

/-- Exact second-superdiagonal entry of `upperBandU α β j`:
`U_{k, k+2} = -β_{k+2} β_{k+3} / √Z_{k+2}`. -/
theorem upperBandU_superdiag2_of_hZ (α : ℝ) (β : ℕ → ℝ) (j : ℕ)
    (hZ : ∀ k, 2 ≤ k → k ≤ j → ZSeq α β k ≠ 0) {k c : Fin j} (hkc : (k : ℕ) + 2 = (c : ℕ)) :
    upperBandU α β j k c =
      -β ((k : ℕ) + 2) * β ((k : ℕ) + 3) / Real.sqrt (ZSeq α β ((k : ℕ) + 2)) := by
  rw [upperBandU_apply, rotatedRitz_apply_of_hZ j α β hZ]
  simp only [Fin.val_castSucc, ← hkc, show ¬((k : ℕ) = (k : ℕ) + 2) by omega, ↓reduceIte]

/-- Exact second-superdiagonal entry of `upperBandU α β j` under `0 < β_k` (`2 ≤ k ≤ j`). -/
theorem upperBandU_superdiag2 (α : ℝ) (β : ℕ → ℝ) (j : ℕ)
    (hβ : ∀ k, 2 ≤ k → k ≤ j → 0 < β k) {k c : Fin j} (hkc : (k : ℕ) + 2 = (c : ℕ)) :
    upperBandU α β j k c =
      -β ((k : ℕ) + 2) * β ((k : ℕ) + 3) / Real.sqrt (ZSeq α β ((k : ℕ) + 2)) :=
  upperBandU_superdiag2_of_hZ α β j (ZSeq_ne_zero_of_pos α β hβ) hkc

/-- Invertibility of `upperBandU α β j` when `Z_2, ..., Z_j ≠ 0` and
`α ≠ 0 ∨ Even j ∨ β (j + 1) ≠ 0`. -/
theorem isUnit_upperBandU_of_hZ (α : ℝ) (β : ℕ → ℝ) (j : ℕ)
    (hZ : ∀ k, 2 ≤ k → k ≤ j → ZSeq α β k ≠ 0)
    (hlast : α ≠ 0 ∨ Even j ∨ β (j + 1) ≠ 0) :
    IsUnit (upperBandU α β j) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have htri : (upperBandU α β j).IsUpperTriangular :=
    upperBandU_isUpperTriangular_of_hZ α β j hZ
  have hdet : (upperBandU α β j).det = ∏ k : Fin j, upperBandU α β j k k :=
    Matrix.BlockTriangular.det_eq_prod_diag htri Function.injective_id
  rw [hdet, isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
  rw [upperBandU_diag_of_hZ α β j hZ k]
  apply Real.sqrt_ne_zero'.mpr
  by_cases hkj : (k : ℕ) + 2 ≤ j
  · exact lt_of_le_of_ne (ZSeq_nonneg α β _) (hZ _ (by omega) hkj).symm
  · have hkeq : (k : ℕ) + 2 = j + 1 := by omega
    have hklt : (k : ℕ) < j := k.isLt
    rw [hkeq]
    rcases hlast with hα | he | hβlast
    · exact ZSeq_pos_of_alpha_ne_zero hα β (by omega)
    · rcases he with ⟨m, rfl⟩
      have hm1 : 1 ≤ m := by omega
      have ho : Odd (m + m + 1) := ⟨m, by ring⟩
      rw [ZSeq_eq_RSeq_add α β (by omega)]
      exact add_pos_of_pos_of_nonneg
        (RSeq_pos_of_odd_of_ZSeq_ne_zero α β (by omega) ho (fun p hp1 hp2 ↦ hZ p hp1 (by omega)))
        (sq_nonneg _)
    · rw [ZSeq_eq_RSeq_add α β (by omega)]
      exact add_pos_of_nonneg_of_pos (RSeq_nonneg α β _) (sq_pos_of_ne_zero hβlast)

/-- Invertibility of `upperBandU α β j` under non-breakdown `0 < β_k` (`2 ≤ k ≤ j`) and
`α ≠ 0 ∨ Even j ∨ 0 < β (j + 1)`. -/
theorem isUnit_upperBandU (α : ℝ) (β : ℕ → ℝ) (j : ℕ)
    (hβ : ∀ k, 2 ≤ k → k ≤ j → 0 < β k)
    (hlast : α ≠ 0 ∨ Even j ∨ 0 < β (j + 1)) :
    IsUnit (upperBandU α β j) :=
  isUnit_upperBandU_of_hZ α β j (ZSeq_ne_zero_of_pos α β hβ)
    (hlast.imp id (Or.imp id (fun h ↦ h.ne')))

/-- Complete QR reduction identity: `extendedRitz α β j = Qᵀ * rotatedRitz α β j` with
`Q = givensChain (j + 1) α β j ∈ O(j + 1)` and `det Q = 1`. -/
theorem extendedRitz_eq_transpose_givensChain_mul_rotatedRitz (α : ℝ) (β : ℕ → ℝ) (j : ℕ) :
    let Q := givensChain (j + 1) α β j
    Q ∈ Matrix.unitaryGroup (Fin (j + 1)) ℝ ∧ Q.det = 1 ∧
      extendedRitz α β j = Qᵀ * rotatedRitz α β j := by
  refine ⟨givensChain_mem_unitaryGroup (j + 1) α β j, det_givensChain (j + 1) α β j, ?_⟩
  have hQ := Matrix.mem_unitaryGroup_iff'.mp (givensChain_mem_unitaryGroup (j + 1) α β j)
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hQ
  rw [rotatedRitz, ← Matrix.mul_assoc, hQ, Matrix.one_mul]

end Theorem3_1

/-! ### 6. Concrete Source-Errata Witnesses -/

section ErrataWitnesses

/-- Concrete witness at `j = 3, α = 1, β_2 = 1, β_3 = 1` showing that the true `(0, 2)` entry of
`upperBandU` is `-β_2 β_3 / √Z_2 = -1 / √2`, whereas the formula `-β_2 β_3 / Z_2 = -1 / 2` in the
source proof (omitting the square root on `Z_{j-1}`) gives a strictly different value. -/
theorem erratum_missing_sqrt_j3 :
    let β : ℕ → ℝ := fun _ ↦ 1
    upperBandU 1 β 3 0 2 = -1 / Real.sqrt 2 ∧
      upperBandU 1 β 3 0 2 ≠ -(β 2 * β 3) / ZSeq 1 β 2 := by
  intro β
  have hz2 : ZSeq 1 β 2 = 2 := by simp [β]; norm_num
  have hentry : upperBandU 1 β 3 0 2 = -1 / Real.sqrt 2 := by
    rw [upperBandU_superdiag2 1 β 3 (fun _ _ _ ↦ by simp [β]) (by decide)]
    simp [β, hz2]
  refine ⟨hentry, fun hbad ↦ ?_⟩
  rw [hentry, hz2] at hbad
  have hsq : Real.sqrt 2 = 2 := by
    have hneg : (-1 : ℝ) / Real.sqrt 2 = (-1 : ℝ) / 2 := by simpa [β] using hbad
    have hpos : Real.sqrt 2 ≠ 0 := by positivity
    field_simp at hneg
    linarith
  have h24 : (2 : ℝ) = 4 := by
    have := congrArg (· ^ 2) hsq
    rw [Real.sq_sqrt (by norm_num)] at this
    linarith
  norm_num at h24

/-- Concrete witness at `α = -1 < 0, β ≡ 1` showing that:
1. at `i = 1`, `givensCosSeq (-1) β 1 = -1 / √2 ≠ +√(Z_1 / Z_2) = 1 / √2`, and the unsigned
   Givens rotation fails to annihilate the bottom entry of column `1`;
2. at `j = 3`, entry `2` of `\boldsymbol{\tau}_3^3` is `-√(3 / 2) ≠ +√(Z_1 Z_3 / Z_2)` and
   `givensCosSeq (-1) β 3 = -√(3 / 5) ≠ +√(3 / 5)`. -/
theorem erratum_neg_alpha_odd_sign :
    let β : ℕ → ℝ := fun _ ↦ 1
    givensCosSeq (-1) β 1 = -1 / Real.sqrt 2 ∧
      givensCosSeq (-1) β 1 ≠ Real.sqrt (ZSeq (-1) β 1 / ZSeq (-1) β 2) ∧
      (Matrix.givensMatrix (0 : Fin 2) 1 (Real.sqrt (ZSeq (-1) β 1 / ZSeq (-1) β 2))
          (givensSinSeq (-1) β 1) *ᵥ
        ritzCol (-1) β (j := 1) 0) 1 ≠ 0 ∧
      tauVec 3 (-1) β 2 2 = -Real.sqrt (3 / 2) ∧
      tauVec 3 (-1) β 2 2 ≠ Real.sqrt (ZSeq (-1) β 1 * ZSeq (-1) β 3 / ZSeq (-1) β 2) ∧
      givensCosSeq (-1) β 3 = -Real.sqrt (3 / 5) := by
  intro β
  have hz1 : ZSeq (-1) β 1 = 1 := by simp
  have hz2 : ZSeq (-1) β 2 = 2 := by simp [β]; norm_num
  have hz3 : ZSeq (-1) β 3 = 3 := by simp [β]; norm_num
  have hr4 : RSeq (-1) β 4 = 3 / 2 := by
    rw [show (4 : ℕ) = 2 + 2 by ring, RSeq_add_two (-1) β (le_refl 2), hz2, hz3]
    simp [β]
  have hz4 : ZSeq (-1) β 4 = 5 / 2 := by
    rw [ZSeq_eq_RSeq_add (-1) β (by omega), hr4]
    simp [β]; norm_num
  have hc1 : givensCosSeq (-1) β 1 = -1 / Real.sqrt 2 := by
    rw [givensCosSeq_one, hz2]
    norm_num
  have hs1 : givensSinSeq (-1) β 1 = -1 / Real.sqrt 2 := by
    rw [givensSinSeq, hz2]
    simp [β]
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨hc1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc1, hz1, hz2]
    intro heq
    have hneg : (-1 : ℝ) / Real.sqrt 2 < 0 := div_neg_of_neg_of_pos (by norm_num) hsqrt2
    have hnn : 0 ≤ Real.sqrt ((1 : ℝ) / 2) := Real.sqrt_nonneg _
    linarith
  · rw [hz1, hz2, hs1, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.givensMatrix_def]
    suffices (-1 / Real.sqrt 2 + -(Real.sqrt 2)⁻¹ : ℝ) ≠ 0 by
      simpa [ritzCol, extendedRitz_apply, β]
    have hrew : (-1 / Real.sqrt 2 + -(Real.sqrt 2)⁻¹ : ℝ) = -2 / Real.sqrt 2 := by ring
    rw [hrew]
    exact div_ne_zero (by norm_num) hsqrt2.ne'
  · rw [tauVec_apply 3 (-1) β 2 (ZSeq_ne_zero_of_pos (-1) β (fun _ _ _ ↦ by simp [β])) 2]
    simp [show ¬Even 3 by decide, hr4]
  · rw [tauVec_apply 3 (-1) β 2 (ZSeq_ne_zero_of_pos (-1) β (fun _ _ _ ↦ by simp [β])) 2,
      hz1, hz2, hz3]
    simp only [Fin.val_two, show ¬(2 + 2 = 2) by omega, ↓reduceIte,
      show ¬Even (2 + 1) by decide, show ¬((0 : ℝ) ≤ -1) by norm_num, neg_one_mul]
    rw [show (2 + 2 : ℕ) = 4 by rfl, hr4]
    norm_num
    have hpos32 : (0 : ℝ) < Real.sqrt 3 / Real.sqrt 2 := by positivity
    linarith
  · rw [givensCosSeq_odd (-1) β (by decide), show (3 + 1 : ℕ) = 4 by rfl, hr4, hz4]
    norm_num

end ErrataWitnesses

end Papers.arxiv_2304_04092
