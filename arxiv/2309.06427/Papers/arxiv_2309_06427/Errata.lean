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
# Counterexamples for Printed Theorems 4.2 and 4.3(3)

1. **Printed Theorem 4.2 (`tex/5_symstair.tex`, lines 58–61)**: states that if
   `(\lambda, v = v_e + v_o)` is an eigenpair of `\Psi_l^{-1} P_l`, then `(1 - \lambda, v_o)` and
   `(1 - \lambda, v_e)` are eigenpairs of `\Phi_{sym}^{-1} S`. Without `\lambda \neq 0`, this
   fails on a concrete `3 × 3` symmetric positive-definite block-tridiagonal matrix
   `erratumCounterexampleS` (`n = 3`, `m = 1`, `D = I`, `O = [1/2, 1/2]`) and
   `v = (1, 0, 1)^T`: `(0, v)` is a type-1 zero eigenpair of `\Psi_l^{-1} P_l`, yet `v_e = 0` and
   `\Phi_{sym}^{-1} S v_o = (1/2) v_o \neq 1 \cdot v_o`.
2. **Printed Theorem 4.3(3) (`tex/5_symstair.tex`, lines 92 and 113)**: informally states that
   `\Phi_{sym}^{-1} S` is positive definite. Because `\Phi_{sym}^{-1}` and `S` do not commute in
   general, `\Phi_{sym}^{-1} S` is neither Euclidean-symmetric nor Euclidean positive-definite (and
   its Euclidean quadratic form can be negative). On `thm43CounterexampleS` (`n = 3`, `m = 1`,
   `D = [1, 10, 100]`, `O = [2, 20]`), `S` is SPD block-tridiagonal yet `\Phi_{sym}^{-1} S` is
   asymmetric (`(0, 2)` entry `-4 ≠ -0.04` `(2, 0)` entry) and satisfies
   `v^T (\Phi_{sym}^{-1} S v) = -71/25 < 0` for `v = (1, 0, 1)^T`. The mathematically accurate
   PCG-admissibility formulation (`\Phi_{sym}^{-1}` SPD, `S^{1/2} \Phi_{sym}^{-1} S^{1/2}` SPD,
   `S`-inner-product positivity, and eigenvalues in `(0, 1]`) is proved in
   `Papers.arxiv_2309_06427.symStairPrecondInv_pcg_admissible`.

## Main declarations

- `Papers.arxiv_2309_06427.erratumCounterexampleS`,
  `Papers.arxiv_2309_06427.erratumCounterexampleV`,
  `Papers.arxiv_2309_06427.thm42_zero_eigenvalue_counterexample`.
- `Papers.arxiv_2309_06427.thm43CounterexampleS`,
  `Papers.arxiv_2309_06427.thm43_nonsymmetric_non_posdef_counterexample`.

## Source correspondence

- `tex/5_symstair.tex`, Theorem 4.2 (lines 58–61) and Theorem 4.3(3) (lines 92, 113). Both
  discrepancies are documented in `README.md#formalization-notes` and addressed in
  `Papers/arxiv_2309_06427/SymStairSpectrum.lean`.
-/

public section

namespace Papers.arxiv_2309_06427

open scoped Matrix


/-- Concrete `3 × 3` symmetric positive-definite tridiagonal matrix with `1` on the diagonal and
`1/2` on the super/sub-diagonals (`n = 3`, `m = 1`). -/
noncomputable def erratumCounterexampleS : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ :=
  symBlockTridiag (fun _ ↦ !![(1 : ℝ)]) (fun _ ↦ !![(1 / 2 : ℝ)])

/-- Definitional unfolding of `Papers.«arxiv-2309.06427».erratumCounterexampleS`. -/
theorem erratumCounterexampleS_def :
    erratumCounterexampleS = symBlockTridiag (fun _ ↦ !![(1 : ℝ)]) (fun _ ↦ !![(1 / 2 : ℝ)]) := by
  rfl

/-- Type-1 null eigenvector `v = (1, 0, 1)^T` supported on 1-based odd blocks (`n = 3`, `m = 1`). -/
def erratumCounterexampleV : Fin 3 × Fin 1 → ℝ := fun p ↦ if p.1.1 = 1 then 0 else 1

/-- Definitional unfolding of `Papers.«arxiv-2309.06427».erratumCounterexampleV`. -/
theorem erratumCounterexampleV_def :
    erratumCounterexampleV = fun p : Fin 3 × Fin 1 ↦ if p.1.1 = 1 then (0 : ℝ) else 1 := by rfl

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

/-- Concrete `3 × 3` symmetric positive-definite tridiagonal matrix with diagonal `(1, 10, 100)`
and off-diagonals `(2, 20)` (`n = 3`, `m = 1`), showing `\Phi_{sym}^{-1} S` is neither
Euclidean-symmetric nor Euclidean positive-definite in general. -/
noncomputable def thm43CounterexampleS : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ :=
  symBlockTridiag
    (fun i : Fin 3 ↦ !![match i.1 with | 0 => (1 : ℝ) | 1 => 10 | _ => 100])
    (fun i : Fin 2 ↦ !![if i.1 = 0 then (2 : ℝ) else 20])

/-- Definitional unfolding of `Papers.arxiv_2309_06427.thm43CounterexampleS`. -/
theorem thm43CounterexampleS_def :
    thm43CounterexampleS =
      symBlockTridiag
        (fun i : Fin 3 ↦ !![match i.1 with | 0 => (1 : ℝ) | 1 => 10 | _ => 100])
        (fun i : Fin 2 ↦ !![if i.1 = 0 then (2 : ℝ) else 20]) := by
  rfl

private lemma thm43CounterexampleS_isBlockTridiagonal :
    IsBlockTridiagonal thm43CounterexampleS :=
  isBlockTridiagonal_symBlockTridiag _ _

private lemma thm43CounterexampleS_posDef : thm43CounterexampleS.PosDef := by
  have hsymm : thm43CounterexampleS.IsSymm :=
    isSymm_symBlockTridiag (fun _ ↦ by ext a b; fin_cases a; fin_cases b; rfl) _
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsymm)
    fun x hx ↦ ?_
  have hquad : x ⬝ᵥ (thm43CounterexampleS *ᵥ x) =
      (x (0, 0) + 2 * x (1, 0)) ^ 2 +
        6 * (x (1, 0) + (10 / 3 : ℝ) * x (2, 0)) ^ 2 +
        (100 / 3 : ℝ) * x (2, 0) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_one, thm43CounterexampleS_def, symBlockTridiag_def, blockMatrix_apply]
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
      · have : 0 < 6 * (x (1, 0) + (10 / 3 : ℝ) * x (2, 0)) ^ 2 := by
          simp only [hx2, mul_zero, add_zero]; positivity
        linarith [sq_nonneg (x (0, 0) + 2 * x (1, 0)), sq_nonneg (x (2, 0))]
    · have : 0 < (100 / 3 : ℝ) * x (2, 0) ^ 2 := by positivity
      linarith [sq_nonneg (x (0, 0) + 2 * x (1, 0)),
        sq_nonneg (x (1, 0) + (10 / 3 : ℝ) * x (2, 0))]
  · by_cases hx2 : x (2, 0) = 0
    · have : 0 < 6 * (x (1, 0) + (10 / 3 : ℝ) * x (2, 0)) ^ 2 := by
        simp only [hx2, mul_zero, add_zero]; positivity
      linarith [sq_nonneg (x (0, 0) + 2 * x (1, 0)), sq_nonneg (x (2, 0))]
    · have : 0 < (100 / 3 : ℝ) * x (2, 0) ^ 2 := by positivity
      linarith [sq_nonneg (x (0, 0) + 2 * x (1, 0)),
        sq_nonneg (x (1, 0) + (10 / 3 : ℝ) * x (2, 0))]
  · have : 0 < (100 / 3 : ℝ) * x (2, 0) ^ 2 := by positivity
    linarith [sq_nonneg (x (0, 0) + 2 * x (1, 0)),
      sq_nonneg (x (1, 0) + (10 / 3 : ℝ) * x (2, 0))]

private lemma thm43CounterexampleS_block_unit (i : Fin 3) :
    IsUnit (block thm43CounterexampleS i i) :=
  (posDef_block_of_posDef thm43CounterexampleS_posDef i).isUnit

private lemma thm43Counterexample_inv_blockDiagPart :
    (blockDiagPart thm43CounterexampleS)⁻¹ =
      blockMatrix fun i j : Fin 3 ↦
        if i = j then !![match i.1 with | 0 => (1 : ℝ) | 1 => 1 / 10 | _ => 1 / 100] else 0 := by
  rw [inv_blockDiagPart thm43CounterexampleS_block_unit]
  refine block_ext fun i j ↦ ?_
  simp only [block_blockMatrix]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    apply Matrix.inv_eq_right_inv
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [thm43CounterexampleS_def, Matrix.mul_apply]
  · simp [hij]

/-- **Counterexample to literal Euclidean symmetry and positive-definiteness of `\Phi_{sym}^{-1} S`
in printed Theorem 4.3(3)**: on `S = thm43CounterexampleS` and `v = erratumCounterexampleV`:
1. `S` is symmetric, positive definite, and block tridiagonal.
2. `\Phi_{sym}^{-1} S` is not Euclidean-symmetric (`(0, 2)` entry `-4` vs `(2, 0)` entry `-1/25`).
3. `\Phi_{sym}^{-1} S` is not Euclidean positive-definite (`¬ PosDef`), and
   `v^T (\Phi_{sym}^{-1} S v) = -71/25 < 0` with `v ≠ 0`. -/
theorem thm43_nonsymmetric_non_posdef_counterexample :
    thm43CounterexampleS.PosDef ∧
      IsBlockTridiagonal thm43CounterexampleS ∧
      ¬ (symStairPrecondInv thm43CounterexampleS * thm43CounterexampleS).IsSymm ∧
      ¬ (symStairPrecondInv thm43CounterexampleS * thm43CounterexampleS).PosDef ∧
      erratumCounterexampleV ≠ 0 ∧
      erratumCounterexampleV ⬝ᵥ
        ((symStairPrecondInv thm43CounterexampleS * thm43CounterexampleS) *ᵥ
          erratumCounterexampleV) < 0 := by
  have hv_ne : erratumCounterexampleV ≠ 0 := by
    intro h0
    have := congrFun h0 (0, 0)
    simp [erratumCounterexampleV] at this
  have hpre : symStairPrecondInv thm43CounterexampleS =
      (blockDiagPart thm43CounterexampleS)⁻¹ *
        (2 • blockDiagPart thm43CounterexampleS - thm43CounterexampleS) *
        (blockDiagPart thm43CounterexampleS)⁻¹ :=
    symStairPrecondInv_eq thm43CounterexampleS_block_unit thm43CounterexampleS_isBlockTridiagonal
  have hentry02 :
      (symStairPrecondInv thm43CounterexampleS * thm43CounterexampleS) (0, 0) (2, 0) = -4 := by
    rw [hpre, thm43Counterexample_inv_blockDiagPart]
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
      two_smul, blockDiagPart_def, blockMatrix_apply,
      thm43CounterexampleS_def, symBlockTridiag_def]
    norm_num
  have hentry20 :
      (symStairPrecondInv thm43CounterexampleS * thm43CounterexampleS) (2, 0) (0, 0) = -1 / 25 := by
    rw [hpre, thm43Counterexample_inv_blockDiagPart]
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
      two_smul, blockDiagPart_def, blockMatrix_apply,
      thm43CounterexampleS_def, symBlockTridiag_def]
    norm_num
  have hnot_symm : ¬ (symStairPrecondInv thm43CounterexampleS * thm43CounterexampleS).IsSymm := by
    intro hsymm
    have heq := congrFun (congrFun hsymm.eq (2, 0)) (0, 0)
    rw [Matrix.transpose_apply, hentry02, hentry20] at heq
    norm_num at heq
  have hnot_pd : ¬ (symStairPrecondInv thm43CounterexampleS * thm43CounterexampleS).PosDef :=
    fun hpd ↦ hnot_symm hpd.isHermitian.isSymm
  have hquad_neg :
      erratumCounterexampleV ⬝ᵥ
        ((symStairPrecondInv thm43CounterexampleS * thm43CounterexampleS) *ᵥ
          erratumCounterexampleV) < 0 := by
    rw [hpre, thm43Counterexample_inv_blockDiagPart]
    simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
      two_smul, blockDiagPart_def, blockMatrix_apply,
      thm43CounterexampleS_def, symBlockTridiag_def, erratumCounterexampleV]
    norm_num
  exact ⟨thm43CounterexampleS_posDef, thm43CounterexampleS_isBlockTridiagonal,
    hnot_symm, hnot_pd, hv_ne, hquad_neg⟩

end Papers.arxiv_2309_06427
