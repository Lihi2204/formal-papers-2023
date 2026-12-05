module

/- Source paper attribution (adapted work):
   Adapted from: Xueyi Bu and Brian Plancher, "Symmetric Stair Preconditioning of Linear Systems
   for Parallel Trajectory Optimization", arXiv:2309.06427 (2023-09-12),
   https://arxiv.org/abs/2309.06427. Copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2309_06427.StairSpectrum

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Counterexample for Printed Theorem 4.2 at Zero Eigenvalue

Compiled Section 4 (`tex/5_symstair.tex`, lines 58–61,
`\label{thm4.2}`) states: if `(\lambda, v = v_e + v_o)` is an eigenpair of `\Psi_l^{-1} P_l`,
then `(1 - \lambda, v_o)` and `(1 - \lambda, v_e)` are eigenpairs of `\Phi_{sym}^{-1} S`.

Without the condition `\lambda \neq 0`, this conclusion fails on a concrete `3 × 3` symmetric
positive-definite block-tridiagonal matrix `S = symBlockTridiag D O` (`n = 3`, `m = 1`, `D = I`,
`O = [1/2, 1/2]`): taking `v = (1, 0, 1)^T` (supported on 1-based odd blocks), `(0, v)` is a
type-1 zero eigenpair of `\Psi_l^{-1} P_l`, yet `v_e = 0` (so `(1, v_e)` fails the eigenvector
nonvanishing condition) and `\Phi_{sym}^{-1} S v_o = (1/2, 0, 1/2)^T = (1/2) v_o \neq 1 \cdot v_o`.

## Main declarations

- `Papers.«arxiv-2309.06427».erratumCounterexampleS`,
  `Papers.«arxiv-2309.06427».erratumCounterexampleV`,
  `Papers.«arxiv-2309.06427».thm42_zero_eigenvalue_counterexample`.

## Source correspondence

- `tex/5_symstair.tex`, Theorem 4.2 (`\label{thm4.2}`, lines
  58–61). The discrepancy at `\lambda = 0` is documented in `README.md#formalization-notes` and
  repaired with the hypothesis `\lambda \neq 0` in
  `Papers.«arxiv-2309.06427».IsEigenpair.symStairPrecondInv_mul_even_of_stairLeftIter` and
  `Papers.«arxiv-2309.06427».IsEigenpair.symStairPrecondInv_mul_odd_of_stairLeftIter`.
-/

@[expose] public section

namespace Papers.arxiv_2309_06427

open scoped Matrix


/-- Concrete `3 × 3` symmetric positive-definite tridiagonal matrix with `1` on the diagonal and
`1/2` on the super/sub-diagonals (`n = 3`, `m = 1`). -/
noncomputable def erratumCounterexampleS : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ :=
  symBlockTridiag (fun _ ↦ !![(1 : ℝ)]) (fun _ ↦ !![(1 / 2 : ℝ)])

/-- Definitional unfolding of `Papers.«arxiv-2309.06427».erratumCounterexampleS`. -/
theorem erratumCounterexampleS_def :
    erratumCounterexampleS = symBlockTridiag (fun _ ↦ !![(1 : ℝ)]) (fun _ ↦ !![(1 / 2 : ℝ)]) :=
  rfl

/-- Type-1 null eigenvector `v = (1, 0, 1)^T` supported on 1-based odd blocks (`n = 3`, `m = 1`). -/
def erratumCounterexampleV : Fin 3 × Fin 1 → ℝ := fun p ↦ if p.1.1 = 1 then 0 else 1

/-- Definitional unfolding of `Papers.«arxiv-2309.06427».erratumCounterexampleV`. -/
theorem erratumCounterexampleV_def :
    erratumCounterexampleV = fun p : Fin 3 × Fin 1 ↦ if p.1.1 = 1 then (0 : ℝ) else 1 := rfl

private lemma erratumCounterexampleS_isBlockTridiagonal :
    IsBlockTridiagonal erratumCounterexampleS :=
  isBlockTridiagonal_symBlockTridiag _ _

private lemma erratumCounterexampleS_posDef : erratumCounterexampleS.PosDef := by
  have hsymm : erratumCounterexampleS.IsSymm :=
    isSymm_symBlockTridiag (fun _ ↦ by ext a b; fin_cases a; fin_cases b; rfl) _
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsymm)
    fun x hx ↦ ?_
  have hquad : x ⬝ᵥ (erratumCounterexampleS *ᵥ x) =
      (x (0, 0) + (1 / 2 : ℝ) * x (1, 0)) ^ 2 +
        (3 / 4 : ℝ) * (x (1, 0) + (2 / 3 : ℝ) * x (2, 0)) ^ 2 +
        (2 / 3 : ℝ) * x (2, 0) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_one, erratumCounterexampleS_def, symBlockTridiag_def, blockMatrix_apply]
    simp [Fin.ext_iff]
    ring
  rw [star_trivial, hquad]
  have hne : x (0, 0) ≠ 0 ∨ x (1, 0) ≠ 0 ∨ x (2, 0) ≠ 0 := by
    by_contra h0; push Not at h0
    apply hx; ext ⟨i, a⟩; fin_cases a; fin_cases i <;> simp [h0]
  rcases hne with h0 | h1 | h2
  · by_cases hx2 : x (2, 0) = 0
    · by_cases hx1 : x (1, 0) = 0
      · simp only [hx1, hx2, mul_zero, add_zero]; positivity
      · have : 0 < (3 / 4 : ℝ) * (x (1, 0) + (2 / 3 : ℝ) * x (2, 0)) ^ 2 := by
          simp only [hx2, mul_zero, add_zero]; positivity
        linarith [sq_nonneg (x (0, 0) + (1 / 2 : ℝ) * x (1, 0)), sq_nonneg (x (2, 0))]
    · have : 0 < (2 / 3 : ℝ) * x (2, 0) ^ 2 := by positivity
      linarith [sq_nonneg (x (0, 0) + (1 / 2 : ℝ) * x (1, 0)),
        sq_nonneg (x (1, 0) + (2 / 3 : ℝ) * x (2, 0))]
  · by_cases hx2 : x (2, 0) = 0
    · have : 0 < (3 / 4 : ℝ) * (x (1, 0) + (2 / 3 : ℝ) * x (2, 0)) ^ 2 := by
        simp only [hx2, mul_zero, add_zero]; positivity
      linarith [sq_nonneg (x (0, 0) + (1 / 2 : ℝ) * x (1, 0)), sq_nonneg (x (2, 0))]
    · have : 0 < (2 / 3 : ℝ) * x (2, 0) ^ 2 := by positivity
      linarith [sq_nonneg (x (0, 0) + (1 / 2 : ℝ) * x (1, 0)),
        sq_nonneg (x (1, 0) + (2 / 3 : ℝ) * x (2, 0))]
  · have : 0 < (2 / 3 : ℝ) * x (2, 0) ^ 2 := by positivity
    linarith [sq_nonneg (x (0, 0) + (1 / 2 : ℝ) * x (1, 0)),
      sq_nonneg (x (1, 0) + (2 / 3 : ℝ) * x (2, 0))]

private lemma erratumCounterexampleS_block_unit (i : Fin 3) :
    IsUnit (block erratumCounterexampleS i i) := by
  have h1 : block erratumCounterexampleS i i = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [erratumCounterexampleS_def, block_symBlockTridiag_self]
    ext a b; fin_cases a; fin_cases b; simp
  rw [h1]; exact isUnit_one

private lemma erratumCounterexample_inv_blockDiagPart :
    (blockDiagPart erratumCounterexampleS)⁻¹ =
      (1 : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ) := by
  rw [inv_blockDiagPart erratumCounterexampleS_block_unit]
  refine block_ext fun p q ↦ ?_
  ext a b; fin_cases a; fin_cases b
  by_cases hpq : p = q <;> simp [hpq, erratumCounterexampleS_def]

private lemma erratumCounterexample_inv_stairLeftMatrix :
    (stairLeftMatrix erratumCounterexampleS)⁻¹ =
      blockMatrix fun i j : Fin 3 ↦
        if i = j then (1 : Matrix (Fin 1) (Fin 1) ℝ)
        else if i.1 = 1 ∧ (j.1 = 0 ∨ j.1 = 2) then !![(-1 / 2 : ℝ)]
        else 0 := by
  rw [inv_stairLeftMatrix erratumCounterexampleS_block_unit]
  refine block_ext fun i j ↦ ?_
  rw [erratumCounterexample_inv_blockDiagPart, Matrix.one_mul, Matrix.mul_one, block_sub,
    block_smul, block_blockDiagPart, block_stairLeftMatrix, block_blockMatrix]
  ext a b; fin_cases a; fin_cases b
  fin_cases i <;> fin_cases j <;>
    simp [erratumCounterexampleS_def, block_symBlockTridiag,
      show ¬ Odd 0 by decide, show Odd 1 by decide, show ¬ Odd 2 by decide] <;>
    norm_num

private lemma erratumCounterexample_inv_stairRightMatrix :
    (stairRightMatrix erratumCounterexampleS)⁻¹ =
      blockMatrix fun i j : Fin 3 ↦
        if i = j then (1 : Matrix (Fin 1) (Fin 1) ℝ)
        else if (i.1 = 0 ∨ i.1 = 2) ∧ j.1 = 1 then !![(-1 / 2 : ℝ)]
        else 0 := by
  rw [inv_stairRightMatrix erratumCounterexampleS_block_unit]
  refine block_ext fun i j ↦ ?_
  rw [erratumCounterexample_inv_blockDiagPart, Matrix.one_mul, Matrix.mul_one, block_sub,
    block_smul, block_blockDiagPart, block_stairRightMatrix, block_blockMatrix]
  ext a b; fin_cases a; fin_cases b
  fin_cases i <;> fin_cases j <;>
    simp [erratumCounterexampleS_def, block_symBlockTridiag,
      show Even 0 by decide, show ¬ Even 1 by decide, show Even 2 by decide] <;>
    norm_num

/-- **Zero-eigenvalue counterexample without `\lambda \neq 0`**:
on the `3 × 3` symmetric positive-definite block-tridiagonal matrix `S = erratumCounterexampleS`
and `v = erratumCounterexampleV = (1, 0, 1)^T`:
1. `S` is symmetric, positive definite, and block tridiagonal.
2. `(0, v)` is an eigenpair of `\Psi_l^{-1} P_l` with `v = v_e + v_o`.
3. `v_e = 0`, so `(1 - 0, v_e)` is not an eigenpair of `\Phi_{sym}^{-1} S`.
4. `(\Phi_{sym}^{-1} S) v_o = (1/2) v_o \neq (1 - 0) v_o`, so `(1 - 0, v_o)` is not an
   eigenpair of `\Phi_{sym}^{-1} S`. -/
theorem thm42_zero_eigenvalue_counterexample :
    erratumCounterexampleS.PosDef ∧
      IsBlockTridiagonal erratumCounterexampleS ∧
      IsEigenpair (stairLeftIter erratumCounterexampleS) 0 erratumCounterexampleV ∧
      evenBlockVec erratumCounterexampleV = 0 ∧
      oddBlockVec erratumCounterexampleV = erratumCounterexampleV ∧
      ¬ IsEigenpair (symStairPrecondInv erratumCounterexampleS * erratumCounterexampleS)
        (1 - 0) (evenBlockVec erratumCounterexampleV) ∧
      ¬ IsEigenpair (symStairPrecondInv erratumCounterexampleS * erratumCounterexampleS)
        (1 - 0) (oddBlockVec erratumCounterexampleV) := by
  have hv_odd : oddBlockVec erratumCounterexampleV = erratumCounterexampleV := by
    ext ⟨i, a⟩; fin_cases a; fin_cases i <;> simp [oddBlockVec_apply, erratumCounterexampleV]
  have hv_even : evenBlockVec erratumCounterexampleV = 0 := by
    rw [← hv_odd, evenBlockVec_oddBlockVec]
  have hv_ne : erratumCounterexampleV ≠ 0 := by
    intro h0
    have := congrFun h0 (0, 0)
    simp [erratumCounterexampleV] at this
  have hleft : IsEigenpair (stairLeftIter erratumCounterexampleS) 0 erratumCounterexampleV := by
    refine ⟨hv_ne, ?_⟩
    rw [← hv_odd, stairLeftIter_mulVec_oddBlockVec erratumCounterexampleS_isBlockTridiagonal,
      zero_smul]
  have hsymm_mul : (symStairPrecondInv erratumCounterexampleS * erratumCounterexampleS) *ᵥ
      erratumCounterexampleV = (1 / 2 : ℝ) • erratumCounterexampleV := by
    rw [← Matrix.mulVec_mulVec, symStairPrecondInv_def, erratumCounterexample_inv_blockDiagPart,
      erratumCounterexample_inv_stairLeftMatrix, erratumCounterexample_inv_stairRightMatrix]
    ext ⟨i, a⟩
    fin_cases a
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
        erratumCounterexampleS_def, symBlockTridiag_def, blockMatrix_apply,
        erratumCounterexampleV] <;>
      norm_num
  refine ⟨erratumCounterexampleS_posDef, erratumCounterexampleS_isBlockTridiagonal,
    hleft, hv_even, hv_odd, ?_, ?_⟩
  · intro heig
    exact heig.ne_zero hv_even
  · intro heig
    have hmul := heig.mulVec_eq
    rw [hv_odd, hsymm_mul, sub_zero, one_smul] at hmul
    have h0 := congrFun hmul (0, 0)
    simp [erratumCounterexampleV] at h0

end Papers.arxiv_2309_06427
