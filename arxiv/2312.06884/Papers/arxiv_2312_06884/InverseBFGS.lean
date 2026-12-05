module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes J Brust, Philip E Gill, "An
   $LDL^T$ Trust-Region Quasi-Newton Method", arXiv:2312.06884 (v1),
   https://arxiv.org/abs/2312.06884v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SecondOrder.CubicRegularization.SR1
public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Inverse `LDLᵀ` Factorization, Two-Stage Inverse BFGS Update, SR1, and Strong-Wolfe Initialization

Formalization of Section 2.6, Section 3.2, Section 4, and Appendix B of Johannes J. Brust and
Philip E. Gill, *"An $LDL^T$ Trust-Region Quasi-Newton Method"* (`arXiv:2312.06884v1`).

## Main declarations

* **Inverse `LDLᵀ` factorization and positive definiteness** (Section 2.6, lines 385–395, 418):
  `diagonal_mul_diagonal_eq_one`, `diagonal_mul_diagonal_eq_one_symm`,
  `ldlt_mul_tgt_eq_one`, `tgt_mul_ldlt_eq_one`, `inv_ldlt_eq_tgt`, `inv_tgt_eq_ldlt`,
  `posDef_tgt_iff`, `posDef_ldlt_iff`.
* **Two-stage rank-one decomposition of inverse BFGS** (Section 2.6, eqs. (2.17), (2.19)–(2.20);
  Appendix B, lines 1161–1205):
  `bfgsBeta1`, `bfgsBeta2`, `bfgsAlpha1`, `bfgsAlpha2`, `bfgsL21`, `bfgsVecA1`, `bfgsVecA2`,
  `bfgsInvHalfStep`, `bfgsTwoMat`, `bfgsTwoLower`, `bfgsTwoDiag`, `bfgsTwo_ldlt_eq`,
  `bfgsInvHalfStep_add_rankOne_eq_bfgsInvUpdate`, `dotProduct_add_mulVec_pos_of_posDef`,
  `bfgsAlpha1_pos`, `bfgsAlpha2_neg`, `posDef_bfgsInvHalfStep`, `posDef_bfgsInvUpdate_twoStage`.
* **SR1 update and eq. (2.18) secant discrepancy** (Section 2.6, line 427):
  `isHermitian_sr1Update`, `sr1Inv_paper_formula_fails_inverse_secant_witness`
  (on canonical `Optimization.sr1Update` from `PaperLib.Optimization.CubicRegularization.SR1`).
* **Inverse spectral-norm bounds and Section 3.2 norm-bound discrepancy** (Section 3.2,
  lines 572–573):
  `one_le_opNorm_mul_opNorm_of_mul_eq_one`, `opNorm_le_iff_inv_quad_ge`,
  `not_bdd_inv_of_bdd_direct_witness`, `not_bdd_direct_of_bdd_inv_witness`.
* **Strong-Wolfe initialization curvature positivity** (Section 4, lines 579–581):
  `strongWolfe_init_curvature_pos`, `posDef_bfgsInvUpdate_of_strongWolfe_init`.

## Source correspondence

* Section 2.6 (lines 385–395, 418): `ldlt_mul_tgt_eq_one`, `tgt_mul_ldlt_eq_one`,
  `inv_ldlt_eq_tgt`, `posDef_tgt_iff`, `posDef_ldlt_iff`.
* Section 2.6 (eqs. `\label{eq:bfgsinv}`) and
  Appendix B (lines 1161–1205): `bfgsBeta1`, `bfgsBeta2`, `bfgsAlpha1`, `bfgsAlpha2`, `bfgsL21`,
  `bfgsVecA1`, `bfgsVecA2`, `bfgsInvHalfStep`, `bfgsTwo_ldlt_eq`,
  `bfgsInvHalfStep_add_rankOne_eq_bfgsInvUpdate`, `posDef_bfgsInvHalfStep`,
  `posDef_bfgsInvUpdate_twoStage`.
* Section 2.6 (eq. `\label{eq:sr1inv}`, line 427): `Optimization.sr1Update`,
  `Optimization.sr1Update_mulVec`, `isHermitian_sr1Update`,
  `sr1Inv_paper_formula_fails_inverse_secant_witness`.
* Section 3.2 (lines 572–573): `one_le_opNorm_mul_opNorm_of_mul_eq_one`,
  `opNorm_le_iff_inv_quad_ge`, `not_bdd_inv_of_bdd_direct_witness`,
  `not_bdd_direct_of_bdd_inv_witness`.
* Section 4 (`\label{sec:implementation}`, lines 579–581): `strongWolfe_init_curvature_pos`,
  `posDef_bfgsInvUpdate_of_strongWolfe_init`.

## Formalization Notes

* In `arXiv:2312.06884v1` (Section 2.6, eq. (2.18) `\label{eq:sr1inv}`, line 427), the inverse
  SR1 formula is printed with primal arguments `(s_k, y_k)` (`H_k + ((y_k - H_k s_k)ᵀ s_k)⁻¹
  (y_k - H_k s_k) (y_k - H_k s_k)ᵀ`), which satisfies the direct secant equation `M⁺ s_k = y_k`
  rather than the inverse secant equation `H_{k+1} y_k = s_k`
  (`sr1Inv_paper_formula_fails_inverse_secant_witness`); swapping `(s_k, y_k)` to
  `Optimization.sr1Update H_k y_k s_k` restores `H_{k+1} y_k = s_k`
  (`Optimization.sr1Update_mulVec`).
* In `arXiv:2312.06884v1` (Section 3.2, lines 572–573), the uniform direct bound
  `‖L_k D_k L_kᵀ‖₂ ≤ ĉ₁` (`∀ k`) is stated to be equivalent to a uniform upper bound
  `‖T_k G_k T_kᵀ‖₂ ≤ ĉ₂` (`∀ k`) on the inverse factorization. In fact, `‖B_k‖₂ ≤ ĉ₁` is
  equivalent to the uniform *lower* quadratic bound `(1 / ĉ₁) ‖v‖₂² ≤ vᵀ H_k v`
  (`opNorm_le_iff_inv_quad_ge`), and neither uniform upper norm bound implies the other
  (`not_bdd_inv_of_bdd_direct_witness`, `not_bdd_direct_of_bdd_inv_witness`).
-/

public section

namespace Papers.arxiv_2312_06884

open Matrix Optimization

/-! ### 1. Inverse `LDLᵀ` Factorization and Positive Definiteness -/

section InverseLDLT
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Pointwise reciprocal diagonals satisfy `diagonal d * diagonal g = 1`. -/
theorem diagonal_mul_diagonal_eq_one {d g : m → ℝ} (hdg : ∀ i, d i * g i = 1) :
    Matrix.diagonal d * Matrix.diagonal g = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := m) (α := ℝ) with i
  exact hdg i

/-- Pointwise reciprocal diagonals satisfy `diagonal g * diagonal d = 1`. -/
theorem diagonal_mul_diagonal_eq_one_symm {d g : m → ℝ} (hdg : ∀ i, d i * g i = 1) :
    Matrix.diagonal g * Matrix.diagonal d = 1 :=
  diagonal_mul_diagonal_eq_one fun i ↦ by rw [mul_comm, hdg i]

private lemma mul_transpose_eq_one_of_transpose_mul_eq_one {L T : Matrix m m ℝ}
    (hLT : Lᵀ * T = 1) : L * Tᵀ = 1 ∧ T * Lᵀ = 1 ∧ Tᵀ * L = 1 := by
  have hTLt : T * Lᵀ = 1 := mul_eq_one_comm.mp hLT
  have hLTt : L * Tᵀ = 1 := by
    simpa only [transpose_mul, transpose_transpose, transpose_one] using
      congrArg Matrix.transpose hTLt
  exact ⟨hLTt, hTLt, mul_eq_one_comm.mp hLTt⟩

/-- Right-inverse identity `(L D Lᵀ)(T G Tᵀ) = 1` when `Lᵀ * T = 1` and `∀ i, d i * g i = 1`. -/
theorem ldlt_mul_tgt_eq_one {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    {d g : m → ℝ} (hdg : ∀ i, d i * g i = 1) :
    (L * Matrix.diagonal d * Lᵀ) * (T * Matrix.diagonal g * Tᵀ) = 1 := by
  obtain ⟨hLTt, -, -⟩ := mul_transpose_eq_one_of_transpose_mul_eq_one hLT
  calc
    (L * Matrix.diagonal d * Lᵀ) * (T * Matrix.diagonal g * Tᵀ)
        = L * Matrix.diagonal d * (Lᵀ * T) * Matrix.diagonal g * Tᵀ := by
          simp only [Matrix.mul_assoc]
    _ = L * (Matrix.diagonal d * Matrix.diagonal g) * Tᵀ := by
          rw [hLT, Matrix.mul_one, Matrix.mul_assoc L]
    _ = L * Tᵀ := by rw [diagonal_mul_diagonal_eq_one hdg, Matrix.mul_one]
    _ = 1 := hLTt

/-- Left-inverse identity `(T G Tᵀ)(L D Lᵀ) = 1` when `Lᵀ * T = 1` and `∀ i, d i * g i = 1`. -/
theorem tgt_mul_ldlt_eq_one {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    {d g : m → ℝ} (hdg : ∀ i, d i * g i = 1) :
    (T * Matrix.diagonal g * Tᵀ) * (L * Matrix.diagonal d * Lᵀ) = 1 :=
  mul_eq_one_comm.mp (ldlt_mul_tgt_eq_one hLT hdg)

/-- Exact matrix inverse `(L D Lᵀ)⁻¹ = T G Tᵀ` when `Lᵀ * T = 1` and `∀ i, d i * g i = 1`. -/
theorem inv_ldlt_eq_tgt {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    {d g : m → ℝ} (hdg : ∀ i, d i * g i = 1) :
    (L * Matrix.diagonal d * Lᵀ)⁻¹ = T * Matrix.diagonal g * Tᵀ :=
  Matrix.inv_eq_right_inv (ldlt_mul_tgt_eq_one hLT hdg)

/-- Exact matrix inverse `(T G Tᵀ)⁻¹ = L D Lᵀ` when `Lᵀ * T = 1` and `∀ i, d i * g i = 1`. -/
theorem inv_tgt_eq_ldlt {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    {d g : m → ℝ} (hdg : ∀ i, d i * g i = 1) :
    (T * Matrix.diagonal g * Tᵀ)⁻¹ = L * Matrix.diagonal d * Lᵀ :=
  Matrix.inv_eq_right_inv (tgt_mul_ldlt_eq_one hLT hdg)

/-- For invertible `T`, `T * diagonal g * Tᵀ` is positive definite iff `∀ i, 0 < g i`. -/
theorem posDef_tgt_iff {T : Matrix m m ℝ} (hT : IsUnit T) (g : m → ℝ) :
    (T * Matrix.diagonal g * Tᵀ).PosDef ↔ ∀ i, 0 < g i := by
  have hstar : Tᵀ = star T := by ext i j; simp
  rw [hstar, hT.posDef_star_right_conjugate_iff, Matrix.posDef_diagonal_iff]

/-- Direct `LDLᵀ` positive-definiteness characterization when `IsUnit L`. -/
theorem posDef_ldlt_iff {L : Matrix m m ℝ} (hL : IsUnit L) (d : m → ℝ) :
    (L * Matrix.diagonal d * Lᵀ).PosDef ↔ ∀ i, 0 < d i :=
  posDef_tgt_iff hL d

end InverseLDLT

/-! ### 2. Two-Stage Rank-One Decomposition of Inverse BFGS -/

section TwoStageInverseBFGS
variable {m : Type*} [Fintype m]

/-- Scalar `(yᵀ s + yᵀ H y) / (yᵀ s)²` in the `2 × 2` inverse BFGS middle matrix. -/
noncomputable def bfgsBeta1 (H : Matrix m m ℝ) (s y : m → ℝ) : ℝ :=
  (dotProduct y s + dotProduct y (H *ᵥ y)) / (dotProduct y s) ^ 2
theorem bfgsBeta1_def (H : Matrix m m ℝ) (s y : m → ℝ) :
    bfgsBeta1 H s y = (dotProduct y s + dotProduct y (H *ᵥ y)) / (dotProduct y s) ^ 2 := by rfl

/-- Reciprocal curvature scalar `1 / (yᵀ s)` in the `2 × 2` inverse BFGS middle matrix. -/
noncomputable def bfgsBeta2 (s y : m → ℝ) : ℝ := 1 / dotProduct y s
theorem bfgsBeta2_def (s y : m → ℝ) : bfgsBeta2 s y = 1 / dotProduct y s := by rfl

/-- First rank-one weight `(yᵀ s + yᵀ H y) / (yᵀ s)²` of the two-stage inverse BFGS update. -/
noncomputable def bfgsAlpha1 (H : Matrix m m ℝ) (s y : m → ℝ) : ℝ :=
  (dotProduct y s + dotProduct y (H *ᵥ y)) / (dotProduct y s) ^ 2
theorem bfgsAlpha1_def (H : Matrix m m ℝ) (s y : m → ℝ) :
    bfgsAlpha1 H s y = (dotProduct y s + dotProduct y (H *ᵥ y)) / (dotProduct y s) ^ 2 := by rfl
@[simp, grind =] theorem bfgsAlpha1_eq_bfgsBeta1 (H : Matrix m m ℝ) (s y : m → ℝ) :
    bfgsAlpha1 H s y = bfgsBeta1 H s y := by rfl

/-- Second rank-one weight `-(1 / (yᵀ s + yᵀ H y))` of the two-stage inverse BFGS update. -/
noncomputable def bfgsAlpha2 (H : Matrix m m ℝ) (s y : m → ℝ) : ℝ :=
  -(1 / (dotProduct y s + dotProduct y (H *ᵥ y)))
theorem bfgsAlpha2_def (H : Matrix m m ℝ) (s y : m → ℝ) :
    bfgsAlpha2 H s y = -(1 / (dotProduct y s + dotProduct y (H *ᵥ y))) := by rfl

/-- Off-diagonal multiplier `-β₂ / β₁` of the `2 × 2` unit lower-triangular factor. -/
noncomputable def bfgsL21 (H : Matrix m m ℝ) (s y : m → ℝ) : ℝ :=
  -(bfgsBeta2 s y / bfgsBeta1 H s y)
theorem bfgsL21_def (H : Matrix m m ℝ) (s y : m → ℝ) :
    bfgsL21 H s y = -(bfgsBeta2 s y / bfgsBeta1 H s y) := by rfl

/-- First rank-one update vector `s + ((yᵀ s) * α_k^{(2)}) • (H *ᵥ y)`. -/
noncomputable def bfgsVecA1 (H : Matrix m m ℝ) (s y : m → ℝ) : m → ℝ :=
  s + (dotProduct y s * bfgsAlpha2 H s y) • (H *ᵥ y)
theorem bfgsVecA1_def (H : Matrix m m ℝ) (s y : m → ℝ) :
    bfgsVecA1 H s y = s + (dotProduct y s * bfgsAlpha2 H s y) • (H *ᵥ y) := by rfl
@[simp, grind =] theorem bfgsVecA1_apply (H : Matrix m m ℝ) (s y : m → ℝ) (i : m) :
    bfgsVecA1 H s y i = s i + (dotProduct y s * bfgsAlpha2 H s y) * (H *ᵥ y) i := by rfl

/-- Second rank-one update vector `H *ᵥ y`. -/
def bfgsVecA2 (H : Matrix m m ℝ) (y : m → ℝ) : m → ℝ := H *ᵥ y
theorem bfgsVecA2_def (H : Matrix m m ℝ) (y : m → ℝ) : bfgsVecA2 H y = H *ᵥ y := by rfl
@[simp, grind =] theorem bfgsVecA2_apply (H : Matrix m m ℝ) (y : m → ℝ) (i : m) :
    bfgsVecA2 H y i = (H *ᵥ y) i := by rfl

/-- Intermediate half-step matrix `H + α_k^{(1)} • vecMulVec a_k^{(1)} a_k^{(1)}`. -/
noncomputable def bfgsInvHalfStep (H : Matrix m m ℝ) (s y : m → ℝ) : Matrix m m ℝ :=
  H + bfgsAlpha1 H s y • Matrix.vecMulVec (bfgsVecA1 H s y) (bfgsVecA1 H s y)
theorem bfgsInvHalfStep_def (H : Matrix m m ℝ) (s y : m → ℝ) :
    bfgsInvHalfStep H s y =
      H + bfgsAlpha1 H s y • Matrix.vecMulVec (bfgsVecA1 H s y) (bfgsVecA1 H s y) := by rfl
@[simp, grind =] theorem bfgsInvHalfStep_apply (H : Matrix m m ℝ) (s y : m → ℝ) (i j : m) :
    bfgsInvHalfStep H s y i j =
      H i j + bfgsAlpha1 H s y * (bfgsVecA1 H s y i * bfgsVecA1 H s y j) := by rfl

/-- Algebraic relation `α_k^{(2)} = -β₂² / β₁` when `yᵀ s ≠ 0`. -/
theorem bfgsAlpha2_eq_neg_sq_div (H : Matrix m m ℝ) {s y : m → ℝ} (hys : dotProduct y s ≠ 0) :
    bfgsAlpha2 H s y = -(bfgsBeta2 s y ^ 2 / bfgsBeta1 H s y) := by
  rw [bfgsAlpha2_def, bfgsBeta2_def, bfgsBeta1_def]
  by_cases hsum : dotProduct y s + dotProduct y (H *ᵥ y) = 0
  · simp [hsum]
  · field_simp [hys, hsum]

/-- Algebraic relation `l₂₁ = (yᵀ s) * α_k^{(2)}` when `yᵀ s ≠ 0`. -/
theorem bfgsL21_eq_mul_bfgsAlpha2 (H : Matrix m m ℝ) {s y : m → ℝ} (hys : dotProduct y s ≠ 0) :
    bfgsL21 H s y = dotProduct y s * bfgsAlpha2 H s y := by
  rw [bfgsL21_def, bfgsBeta2_def, bfgsBeta1_def, bfgsAlpha2_def]
  by_cases hsum : dotProduct y s + dotProduct y (H *ᵥ y) = 0
  · simp [hsum]
  · field_simp [hys, hsum]

/-- Identity `a_k^{(1)} = s + l₂₁ • (H *ᵥ y)` when `yᵀ s ≠ 0`. -/
theorem bfgsVecA1_eq_add_bfgsL21 (H : Matrix m m ℝ) {s y : m → ℝ} (hys : dotProduct y s ≠ 0) :
    bfgsVecA1 H s y = s + bfgsL21 H s y • (H *ᵥ y) := by
  rw [bfgsVecA1_def, bfgsL21_eq_mul_bfgsAlpha2 H hys]

/-- Symmetric `2 × 2` middle coefficient matrix `Matrix.of ![![β₁, -β₂], ![-β₂, 0]]`. -/
noncomputable def bfgsTwoMat (H : Matrix m m ℝ) (s y : m → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![bfgsBeta1 H s y, -bfgsBeta2 s y], ![-bfgsBeta2 s y, 0]]
theorem bfgsTwoMat_def (H : Matrix m m ℝ) (s y : m → ℝ) :
    bfgsTwoMat H s y =
      Matrix.of ![![bfgsBeta1 H s y, -bfgsBeta2 s y], ![-bfgsBeta2 s y, 0]] := by rfl
@[simp, grind =] theorem bfgsTwoMat_apply (H : Matrix m m ℝ) (s y : m → ℝ) (i j : Fin 2) :
    bfgsTwoMat H s y i j =
      if i = 0 then (if j = 0 then bfgsBeta1 H s y else -bfgsBeta2 s y)
      else if j = 0 then -bfgsBeta2 s y else 0 := by
  fin_cases i <;> fin_cases j <;> simp [bfgsTwoMat_def]

/-- Unit lower-triangular `2 × 2` factor `Matrix.of ![![1, 0], ![l₂₁, 1]]`. -/
noncomputable def bfgsTwoLower (H : Matrix m m ℝ) (s y : m → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![bfgsL21 H s y, 1]]
theorem bfgsTwoLower_def (H : Matrix m m ℝ) (s y : m → ℝ) :
    bfgsTwoLower H s y = Matrix.of ![![1, 0], ![bfgsL21 H s y, 1]] := by rfl
@[simp, grind =] theorem bfgsTwoLower_apply (H : Matrix m m ℝ) (s y : m → ℝ) (i j : Fin 2) :
    bfgsTwoLower H s y i j =
      if i = 0 then (if j = 0 then 1 else 0)
      else if j = 0 then bfgsL21 H s y else 1 := by
  fin_cases i <;> fin_cases j <;> simp [bfgsTwoLower_def]

/-- Diagonal `2 × 2` factor `diagonal ![α_k^{(1)}, α_k^{(2)}]`. -/
noncomputable def bfgsTwoDiag (H : Matrix m m ℝ) (s y : m → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![bfgsAlpha1 H s y, bfgsAlpha2 H s y]
theorem bfgsTwoDiag_def (H : Matrix m m ℝ) (s y : m → ℝ) :
    bfgsTwoDiag H s y = Matrix.diagonal ![bfgsAlpha1 H s y, bfgsAlpha2 H s y] := by rfl
@[simp, grind =] theorem bfgsTwoDiag_apply (H : Matrix m m ℝ) (s y : m → ℝ) (i j : Fin 2) :
    bfgsTwoDiag H s y i j =
      if i = j then (if i = 0 then bfgsAlpha1 H s y else bfgsAlpha2 H s y) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [bfgsTwoDiag_def]

/-- Exact `2 × 2` `LDLᵀ` factorization `bfgsTwoLower * bfgsTwoDiag * bfgsTwoLowerᵀ = bfgsTwoMat`
when `yᵀ s ≠ 0` and `yᵀ s + yᵀ H y ≠ 0`. -/
theorem bfgsTwo_ldlt_eq (H : Matrix m m ℝ) {s y : m → ℝ}
    (hys : dotProduct y s ≠ 0) (hsum : dotProduct y s + dotProduct y (H *ᵥ y) ≠ 0) :
    bfgsTwoLower H s y * bfgsTwoDiag H s y * (bfgsTwoLower H s y)ᵀ = bfgsTwoMat H s y := by
  have hβ₁ : bfgsBeta1 H s y ≠ 0 := div_ne_zero hsum (pow_ne_zero 2 hys)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, bfgsL21_def, bfgsAlpha2_eq_neg_sq_div H hys]
  · field_simp [hβ₁]
  · field_simp [hβ₁]
  · field_simp [hβ₁]; ring

/-- Symmetry preservation of `bfgsInvHalfStep H s y`. -/
theorem isSymm_bfgsInvHalfStep {H : Matrix m m ℝ} (hH : H.IsSymm) (s y : m → ℝ) :
    (bfgsInvHalfStep H s y).IsSymm :=
  IsSymm.ext fun i j ↦ by simp only [bfgsInvHalfStep_apply, hH.apply]; ring

/-- Hermitian preservation of `bfgsInvHalfStep H s y`. -/
theorem isHermitian_bfgsInvHalfStep {H : Matrix m m ℝ} (hH : H.IsHermitian) (s y : m → ℝ) :
    (bfgsInvHalfStep H s y).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_bfgsInvHalfStep hH.isSymm s y)

/-- Under `H.PosDef` and `0 < yᵀ s`, the denominator `yᵀ s + yᵀ H y` is strictly positive. -/
theorem dotProduct_add_mulVec_pos_of_posDef {H : Matrix m m ℝ} (hH : H.PosDef)
    {s y : m → ℝ} (hys : 0 < dotProduct y s) :
    0 < dotProduct y s + dotProduct y (H *ᵥ y) := by
  have hnn : 0 ≤ dotProduct y (H *ᵥ y) := by
    simpa only [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg y
  linarith

/-- Under `H.PosDef` and `0 < yᵀ s`, the first rank-one scalar `α_k^{(1)}` is strictly positive. -/
theorem bfgsAlpha1_pos {H : Matrix m m ℝ} (hH : H.PosDef)
    {s y : m → ℝ} (hys : 0 < dotProduct y s) : 0 < bfgsAlpha1 H s y :=
  div_pos (dotProduct_add_mulVec_pos_of_posDef hH hys) (sq_pos_of_ne_zero hys.ne')

/-- Under `H.PosDef` and `0 < yᵀ s`, the second rank-one scalar `α_k^{(2)}` is strictly negative. -/
theorem bfgsAlpha2_neg {H : Matrix m m ℝ} (hH : H.PosDef)
    {s y : m → ℝ} (hys : 0 < dotProduct y s) : bfgsAlpha2 H s y < 0 := by
  rw [bfgsAlpha2_def, neg_lt_zero]
  exact one_div_pos.mpr (dotProduct_add_mulVec_pos_of_posDef hH hys)

/-- Stage-1 hereditary positive definiteness: when `H` is positive definite and `0 < yᵀ s`,
`bfgsInvHalfStep H s y` is positive definite. -/
theorem posDef_bfgsInvHalfStep {H : Matrix m m ℝ} (hH : H.PosDef)
    {s y : m → ℝ} (hys : 0 < dotProduct y s) : (bfgsInvHalfStep H s y).PosDef := by
  have hα₁ : 0 < bfgsAlpha1 H s y := bfgsAlpha1_pos hH hys
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_bfgsInvHalfStep hH.isHermitian s y)
    fun v hv ↦ ?_
  rw [star_trivial, bfgsInvHalfStep_def, add_mulVec, smul_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm (bfgsVecA1 H s y) v]
  have h1 : 0 < dotProduct v (H *ᵥ v) := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_pos hv
  have h2 : 0 ≤ bfgsAlpha1 H s y * (dotProduct v (bfgsVecA1 H s y) *
      dotProduct v (bfgsVecA1 H s y)) := mul_nonneg hα₁.le (mul_self_nonneg _)
  linarith

/-- Two-stage rank-one decomposition of inverse BFGS: adding `α_k^{(1)} a_k^{(1)} (a_k^{(1)})ᵀ`
and `α_k^{(2)} a_k^{(2)} (a_k^{(2)})ᵀ` to a symmetric matrix `H` yields `bfgsInvUpdate H s y`. -/
theorem bfgsInvHalfStep_add_rankOne_eq_bfgsInvUpdate [DecidableEq m]
    {H : Matrix m m ℝ} (hH : H.IsSymm) {s y : m → ℝ} (hys : dotProduct y s ≠ 0)
    (hsum : dotProduct y s + dotProduct y (H *ᵥ y) ≠ 0) :
    bfgsInvHalfStep H s y + bfgsAlpha2 H s y • Matrix.vecMulVec (bfgsVecA2 H y) (bfgsVecA2 H y) =
      bfgsInvUpdate H s y := by
  have hyH : y ᵥ* H = H *ᵥ y := by rw [← mulVec_transpose, hH.eq]
  ext i j
  simp only [Matrix.add_apply, bfgsInvHalfStep_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, bfgsVecA1_apply, bfgsVecA2_apply, bfgsInvUpdate_apply, hyH,
    bfgsAlpha1_def, bfgsAlpha2_def]
  field_simp [hys, hsum]; ring

/-- Stage-2 hereditary positive definiteness: when `H` is positive definite and `0 < yᵀ s`,
both `bfgsInvHalfStep H s y` and the full two-stage rank-one sum are positive definite. -/
theorem posDef_bfgsInvUpdate_twoStage {H : Matrix m m ℝ} (hH : H.PosDef)
    {s y : m → ℝ} (hys : 0 < dotProduct y s) :
    (bfgsInvHalfStep H s y).PosDef ∧
      (bfgsInvHalfStep H s y +
        bfgsAlpha2 H s y • Matrix.vecMulVec (bfgsVecA2 H y) (bfgsVecA2 H y)).PosDef := by
  classical
  have hsum : 0 < dotProduct y s + dotProduct y (H *ᵥ y) :=
    dotProduct_add_mulVec_pos_of_posDef hH hys
  refine ⟨posDef_bfgsInvHalfStep hH hys, ?_⟩
  rw [bfgsInvHalfStep_add_rankOne_eq_bfgsInvUpdate hH.isHermitian.isSymm hys.ne' hsum.ne']
  exact posDef_bfgsInvUpdate hH hys

end TwoStageInverseBFGS

/-! ### 3. Symmetric Rank-One (SR1) Update and Secant Discrepancy -/

section SR1Update

open PaperLib.Optimization

variable {m : Type*} [Fintype m]

/-- Hermitian preservation of `Optimization.sr1Update` over `ℝ`. -/
theorem isHermitian_sr1Update {M : Matrix m m ℝ} (hM : M.IsHermitian) (u v : m → ℝ) :
    (sr1Update M u v).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_sr1Update hM.isSymm u v)

/-- Concrete `Fin 2` witness demonstrating that on positive definite `H = 1`, `s = ![1, 0]`, and
`y = ![2, 0]` (`yᵀ s = 2 > 0`), `Optimization.sr1Update H s y` satisfies the direct secant
equation `sr1Update H s y *ᵥ s = y` and fails the inverse secant equation
(`sr1Update H s y *ᵥ y ≠ s`), whereas `Optimization.sr1Update H y s` satisfies
`sr1Update H y s *ᵥ y = s`. -/
theorem sr1Inv_paper_formula_fails_inverse_secant_witness :
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let s : Fin 2 → ℝ := ![1, 0]
    let y : Fin 2 → ℝ := ![2, 0]
    H.PosDef ∧
      0 < dotProduct y s ∧
      dotProduct (y - H *ᵥ s) s ≠ 0 ∧
      sr1Update H s y *ᵥ s = y ∧
      sr1Update H s y *ᵥ y ≠ s ∧
      dotProduct (s - H *ᵥ y) y ≠ 0 ∧
      sr1Update H y s *ᵥ y = s := by
  intro H s y
  have hden_paper : dotProduct (y - H *ᵥ s) s = 1 := by
    norm_num [H, s, y, dotProduct, mulVec, Fin.sum_univ_two]
  have hden_paper' : dotProduct s (sr1Residual H s y) ≠ 0 := by
    rw [sr1Residual_def, dotProduct_comm]; linarith
  have hden_true : dotProduct (s - H *ᵥ y) y = -2 := by
    norm_num [H, s, y, dotProduct, mulVec, Fin.sum_univ_two]
  have hden_true' : dotProduct y (sr1Residual H y s) ≠ 0 := by
    rw [sr1Residual_def, dotProduct_comm]; linarith
  refine ⟨Matrix.PosDef.one, ?_, by linarith, sr1Update_mulVec hden_paper', ?_,
    by linarith, sr1Update_mulVec hden_true'⟩
  · norm_num [s, y, dotProduct, Fin.sum_univ_two]
  · intro hcontra
    have h0 := congrFun hcontra 0
    simp only [sr1Update_def, sr1Residual_def, add_mulVec, smul_mulVec, vecMulVec_mulVec,
      op_smul_eq_smul, smul_smul, dotProduct_comm s (y - H *ᵥ s), hden_paper] at h0
    norm_num [H, s, y, dotProduct, mulVec, Fin.sum_univ_two] at h0

end SR1Update

/-! ### 4. Inverse Spectral-Norm Bounds and Uniform Norm-Bound Counterexamples -/

section SpectralNormDiscrepancy

private lemma norm_toLp_two_sq {m : Type*} [Fintype m] (v : m → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ m)‖ ^ 2 = dotProduct v v := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, pow_two]

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Submultiplicative lower bound for inverse matrices: if `B * H = 1` on a nonempty finite index
type, then `1 ≤ ‖B‖₂ * ‖H‖₂`. -/
theorem one_le_opNorm_mul_opNorm_of_mul_eq_one [Nonempty m] {B H : Matrix m m ℝ}
    (hBH : B * H = 1) :
    1 ≤ ‖B.toEuclideanLin.toContinuousLinearMap‖ * ‖H.toEuclideanLin.toContinuousLinearMap‖ := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  let e : EuclideanSpace ℝ m := WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
  have he_norm : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by rw [norm_toLp_two_sq]; simp [dotProduct_single]
    nlinarith [norm_nonneg e]
  have hcomp :
      B.toEuclideanLin.toContinuousLinearMap (H.toEuclideanLin.toContinuousLinearMap e) = e := by
    apply WithLp.ofLp_injective 2
    change B *ᵥ (H *ᵥ e.ofLp) = e.ofLp
    rw [mulVec_mulVec, hBH, one_mulVec]
  calc
    (1 : ℝ) = ‖e‖ := he_norm.symm
    _ = ‖B.toEuclideanLin.toContinuousLinearMap (H.toEuclideanLin.toContinuousLinearMap e)‖ := by
        rw [hcomp]
    _ ≤ ‖B.toEuclideanLin.toContinuousLinearMap‖ *
          ‖H.toEuclideanLin.toContinuousLinearMap e‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖B.toEuclideanLin.toContinuousLinearMap‖ *
          (‖H.toEuclideanLin.toContinuousLinearMap‖ * ‖e‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖B.toEuclideanLin.toContinuousLinearMap‖ *
          ‖H.toEuclideanLin.toContinuousLinearMap‖ := by rw [he_norm, mul_one]

/-- Spectral-norm / inverse-quadratic equivalence for positive definite `B` with right inverse `H`
(`B * H = 1`): for `0 < c`, `‖B‖₂ ≤ c` iff `(1 / c) * ‖v‖₂² ≤ vᵀ H v` for all `v`. -/
theorem opNorm_le_iff_inv_quad_ge {B H : Matrix m m ℝ}
    (hB : B.PosDef) (hBH : B * H = 1) {c : ℝ} (hc : 0 < c) :
    ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ c ↔
      ∀ v : m → ℝ, (1 / c) * ‖WithLp.toLp 2 v‖ ^ 2 ≤ dotProduct v (H *ᵥ v) := by
  open scoped Matrix.Norms.L2Operator RealInnerProductSpace in
  let b := hB.isHermitian.eigenvectorBasis
  have hHB : H * B = 1 := mul_eq_one_comm.mp hBH
  have heig_pos : ∀ i : m, 0 < hB.isHermitian.eigenvalues i := hB.eigenvalues_pos
  have hH_eig : ∀ i : m, H *ᵥ (b i).ofLp = (hB.isHermitian.eigenvalues i)⁻¹ • (b i).ofLp := by
    intro i
    have hB_eig := hB.isHermitian.mulVec_eigenvectorBasis i
    have hHB_v : H *ᵥ (B *ᵥ (b i).ofLp) = (b i).ofLp := by
      rw [mulVec_mulVec, hHB, one_mulVec]
    rw [hB_eig, mulVec_smul] at hHB_v
    calc
      H *ᵥ (b i).ofLp = (hB.isHermitian.eigenvalues i)⁻¹ •
          (hB.isHermitian.eigenvalues i • (H *ᵥ (b i).ofLp)) := by
            rw [smul_smul, inv_mul_cancel₀ (heig_pos i).ne', one_smul]
      _ = (hB.isHermitian.eigenvalues i)⁻¹ • (b i).ofLp := by rw [hHB_v]
  change ‖B‖ ≤ c ↔ ∀ v : m → ℝ, (1 / c) * ‖WithLp.toLp 2 v‖ ^ 2 ≤ dotProduct v (H *ᵥ v)
  rw [hB.isHermitian.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg hc.le]
  constructor
  · intro heig_le v
    let x : EuclideanSpace ℝ m := WithLp.toLp 2 v
    have hnorm_x : ‖x‖ ^ 2 = ∑ i : m, (b.repr x i) ^ 2 := by
      rw [← b.repr.norm_map x, EuclideanSpace.real_norm_sq_eq]
    have hrepr_Hv : ∀ i : m,
        b.repr (WithLp.toLp 2 (H *ᵥ v)) i = (hB.isHermitian.eigenvalues i)⁻¹ * b.repr x i := by
      intro i
      rw [b.repr_apply_apply, b.repr_apply_apply]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x]
      have hHsym : H.IsSymm := by
        have hinv : B⁻¹ = H := Matrix.inv_eq_right_inv hBH
        rw [← hinv]; exact hB.inv.isHermitian.isSymm
      rw [dotProduct_comm, ← hHsym.dotProduct_mulVec_comm, hH_eig i, dotProduct_smul, smul_eq_mul]
    have hquad_H : dotProduct v (H *ᵥ v) =
        ∑ i : m, (hB.isHermitian.eigenvalues i)⁻¹ * (b.repr x i) ^ 2 := by
      calc
        dotProduct v (H *ᵥ v) = ⟪x, WithLp.toLp 2 (H *ᵥ v)⟫ := by
          rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
        _ = ⟪b.repr x, b.repr (WithLp.toLp 2 (H *ᵥ v))⟫ := (b.repr.inner_map_map _ _).symm
        _ = ∑ i : m, (hB.isHermitian.eigenvalues i)⁻¹ * (b.repr x i) ^ 2 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          simp only [dotProduct, hrepr_Hv]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    change (1 / c) * ‖x‖ ^ 2 ≤ dotProduct v (H *ᵥ v)
    rw [hnorm_x, hquad_H, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hi_le : hB.isHermitian.eigenvalues i ≤ c := by
      have h := heig_le i; rwa [Real.norm_of_nonneg (heig_pos i).le] at h
    rw [one_div]; exact inv_anti₀ (heig_pos i) hi_le
  · intro hquad i
    rw [Real.norm_of_nonneg (heig_pos i).le]
    have hv := hquad (b i).ofLp
    have hbnorm : ‖WithLp.toLp 2 (b i).ofLp‖ ^ 2 = 1 := by
      change ‖b i‖ ^ 2 = 1; rw [b.norm_eq_one i, one_pow]
    have hbdot : dotProduct (b i).ofLp (b i).ofLp = 1 := by rw [← norm_toLp_two_sq]; exact hbnorm
    rw [hH_eig i, dotProduct_smul, smul_eq_mul, hbnorm, hbdot, mul_one, mul_one, one_div] at hv
    exact (inv_le_inv₀ hc (heig_pos i)).mp hv

/-- Concrete `Fin 2` sequence of inverse-factorized symmetric positive definite matrices
`B_k = L_k D_k L_kᵀ` and `H_k = T_k G_k T_kᵀ = B_k⁻¹` with uniform direct norm bound `‖B_k‖₂ ≤ 1`
for all `k : ℕ`, while `‖H_k‖₂ = k + 1` is unbounded above. -/
theorem not_bdd_inv_of_bdd_direct_witness :
    let L : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let T : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let d : ℕ → Fin 2 → ℝ := fun k _ ↦ 1 / ((k : ℝ) + 1)
    let g : ℕ → Fin 2 → ℝ := fun k _ ↦ (k : ℝ) + 1
    let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ L k * Matrix.diagonal (d k) * (L k)ᵀ
    let H : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ T k * Matrix.diagonal (g k) * (T k)ᵀ
    (∀ k, (L k)ᵀ * T k = 1 ∧ (∀ i, 0 < d k i) ∧ (∀ i, 0 < g k i) ∧
      (∀ i, d k i * g k i = 1) ∧ B k * H k = 1 ∧ (B k).PosDef ∧ (H k).PosDef ∧
      ‖(B k).toEuclideanLin.toContinuousLinearMap‖ = 1 / ((k : ℝ) + 1) ∧
      ‖(B k).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 ∧
      ‖(H k).toEuclideanLin.toContinuousLinearMap‖ = (k : ℝ) + 1) ∧
      ¬ ∃ c₂ : ℝ, ∀ k : ℕ, ‖(H k).toEuclideanLin.toContinuousLinearMap‖ ≤ c₂ := by
  intro L T d g B H
  have hmain : ∀ k : ℕ,
      (L k)ᵀ * T k = 1 ∧ (∀ i, 0 < d k i) ∧ (∀ i, 0 < g k i) ∧
      (∀ i, d k i * g k i = 1) ∧ B k * H k = 1 ∧ (B k).PosDef ∧ (H k).PosDef ∧
      ‖(B k).toEuclideanLin.toContinuousLinearMap‖ = 1 / ((k : ℝ) + 1) ∧
      ‖(B k).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 ∧
      ‖(H k).toEuclideanLin.toContinuousLinearMap‖ = (k : ℝ) + 1 := by
    intro k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hLT : (L k)ᵀ * T k = 1 := by simp [L, T]
    have hd_pos : ∀ i, 0 < d k i := fun _ ↦ one_div_pos.mpr hk1
    have hg_pos : ∀ i, 0 < g k i := fun _ ↦ hk1
    have hdg : ∀ i, d k i * g k i = 1 := fun _ ↦ one_div_mul_cancel hk1.ne'
    have hBH : B k * H k = 1 := ldlt_mul_tgt_eq_one hLT hdg
    have hB_eq : B k = Matrix.diagonal (d k) := by simp [B, L]
    have hH_eq : H k = Matrix.diagonal (g k) := by simp [H, T]
    have hB_pd : (B k).PosDef := (posDef_ldlt_iff isUnit_one (d k)).mpr hd_pos
    have hH_pd : (H k).PosDef := (posDef_tgt_iff isUnit_one (g k)).mpr hg_pos
    have hnormB : ‖(B k).toEuclideanLin.toContinuousLinearMap‖ = 1 / ((k : ℝ) + 1) := by
      open scoped Matrix.Norms.L2Operator in
      change ‖B k‖ = 1 / ((k : ℝ) + 1); rw [hB_eq, Matrix.l2_opNorm_diagonal]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (one_div_nonneg.mpr hk1.le)).mpr fun i ↦ ?_) ?_
      · rw [Real.norm_of_nonneg (hd_pos i).le]
      · have h0 := norm_le_pi_norm (d k) (0 : Fin 2); rwa [Real.norm_of_nonneg (hd_pos 0).le] at h0
    have hnormB_le : ‖(B k).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
      rw [hnormB]; exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hk1.le
    have hnormH : ‖(H k).toEuclideanLin.toContinuousLinearMap‖ = (k : ℝ) + 1 := by
      open scoped Matrix.Norms.L2Operator in
      change ‖H k‖ = (k : ℝ) + 1; rw [hH_eq, Matrix.l2_opNorm_diagonal]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg hk1.le).mpr fun i ↦ ?_) ?_
      · rw [Real.norm_of_nonneg (hg_pos i).le]
      · have h0 := norm_le_pi_norm (g k) (0 : Fin 2); rwa [Real.norm_of_nonneg (hg_pos 0).le] at h0
    exact ⟨hLT, hd_pos, hg_pos, hdg, hBH, hB_pd, hH_pd, hnormB, hnormB_le, hnormH⟩
  refine ⟨hmain, ?_⟩
  rintro ⟨c₂, hc₂⟩; obtain ⟨k, hk⟩ := exists_nat_gt c₂
  have hle := hc₂ k; rw [(hmain k).2.2.2.2.2.2.2.2.2] at hle; linarith

/-- Concrete `Fin 2` sequence of inverse-factorized symmetric positive definite matrices
`B_k = L_k D_k L_kᵀ` and `H_k = T_k G_k T_kᵀ = B_k⁻¹` with uniform inverse norm bound `‖H_k‖₂ ≤ 1`
for all `k : ℕ`, while `‖B_k‖₂ = k + 1` is unbounded above. -/
theorem not_bdd_direct_of_bdd_inv_witness :
    let L : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let T : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let d : ℕ → Fin 2 → ℝ := fun k _ ↦ (k : ℝ) + 1
    let g : ℕ → Fin 2 → ℝ := fun k _ ↦ 1 / ((k : ℝ) + 1)
    let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ L k * Matrix.diagonal (d k) * (L k)ᵀ
    let H : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ T k * Matrix.diagonal (g k) * (T k)ᵀ
    (∀ k, (L k)ᵀ * T k = 1 ∧ (∀ i, 0 < d k i) ∧ (∀ i, 0 < g k i) ∧
      (∀ i, d k i * g k i = 1) ∧ B k * H k = 1 ∧ (B k).PosDef ∧ (H k).PosDef ∧
      ‖(H k).toEuclideanLin.toContinuousLinearMap‖ = 1 / ((k : ℝ) + 1) ∧
      ‖(H k).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 ∧
      ‖(B k).toEuclideanLin.toContinuousLinearMap‖ = (k : ℝ) + 1) ∧
      ¬ ∃ c₁ : ℝ, ∀ k : ℕ, ‖(B k).toEuclideanLin.toContinuousLinearMap‖ ≤ c₁ := by
  intro L T d g B H
  obtain ⟨hmain, hunbdd⟩ := not_bdd_inv_of_bdd_direct_witness
  refine ⟨fun k ↦ ?_, hunbdd⟩
  obtain ⟨hLT, hg_pos, hd_pos, hgd, _, hH_pd, hB_pd, hnormH, hnormH_le, hnormB⟩ := hmain k
  have hdg : ∀ i, d k i * g k i = 1 := fun i ↦ by rw [mul_comm]; exact hgd i
  exact ⟨hLT, hd_pos, hg_pos, hdg, ldlt_mul_tgt_eq_one hLT hdg, hB_pd, hH_pd,
    hnormH, hnormH_le, hnormB⟩

end SpectralNormDiscrepancy

/-! ### 5. Strong-Wolfe Initialization Curvature Positivity -/

section StrongWolfeInit

/-- Starting at `x0` with nonzero gradient `g0 = grad x0` and positive initial inverse-Hessian scale
`φ > 0`, searching along `p0 = -(φ • g0)` with line function `ψ(α) = f(x0 + α • p0)`, any step
length `α0` satisfying `SatisfiesStrongWolfe ψ cW1 cW2 α0` with `cW2 < 1` yields `0 < α0`,
`0 < 2 * ‖x1 - x0‖`, and strictly positive secant curvature `0 < y0 ⬝ᵥ s0`. -/
theorem strongWolfe_init_curvature_pos {m : Type*} [Fintype m]
    {f : EuclideanSpace ℝ m → ℝ} {grad : EuclideanSpace ℝ m → EuclideanSpace ℝ m}
    {x0 : EuclideanSpace ℝ m} (hg0 : grad x0 ≠ 0) {φ : ℝ} (hφ : 0 < φ)
    {cW1 cW2 α0 : ℝ}
    (hgrad : ∀ t : ℝ,
      HasGradientAt f (grad (x0 + t • -(φ • grad x0))) (x0 + t • -(φ • grad x0)))
    (hwolfe : SatisfiesStrongWolfe (fun α : ℝ ↦ f (x0 + α • -(φ • grad x0))) cW1 cW2 α0)
    (hcW2 : cW2 < 1) :
    let g0 := grad x0
    let p0 := -(φ • g0)
    let x1 := x0 + α0 • p0
    let s0 := x1 - x0
    let y0 := grad x1 - g0
    let Δ1 := 2 * ‖s0‖
    0 < α0 ∧ 0 < Δ1 ∧ 0 < dotProduct y0.ofLp s0.ofLp := by
  open scoped RealInnerProductSpace in
  intro g0 p0 x1 s0 y0 Δ1
  have hline : ∀ t : ℝ, HasDerivAt (fun α : ℝ ↦ f (x0 + α • p0)) ⟪grad (x0 + t • p0), p0⟫ t := by
    intro t
    have hray : HasDerivAt (fun α : ℝ ↦ x0 + α • p0) p0 t :=
      ((hasDerivAt_const t x0).add ((hasDerivAt_id t).smul_const p0)).congr_deriv (by simp)
    have hfderiv := (hasGradientAt_iff_hasFDerivAt.mp (hgrad t)).comp_hasDerivAt t hray
    rw [Function.comp_def, InnerProductSpace.toDual_apply_apply] at hfderiv
    exact hfderiv
  have hd0 : HasDerivAt (fun α : ℝ ↦ f (x0 + α • p0)) ⟪g0, p0⟫ 0 := by simpa [g0] using hline 0
  obtain ⟨hα0, -, hcurv⟩ := (satisfiesStrongWolfe_iff_of_hasDerivAt hd0 (hline α0)).mp hwolfe
  have hg0_pos : 0 < ‖g0‖ := norm_pos_iff.mpr hg0
  have hg0_sq_pos : 0 < ‖g0‖ ^ 2 := sq_pos_of_pos hg0_pos
  have hp0_inner : ⟪g0, p0⟫ = -(φ * ‖g0‖ ^ 2) := by
    simp [p0, inner_neg_right, inner_smul_right]
  have habs_d0 : |⟪g0, p0⟫| = φ * ‖g0‖ ^ 2 := by
    rw [hp0_inner, abs_neg, abs_of_pos (mul_pos hφ hg0_sq_pos)]
  have hgrad_lb : -(cW2 * (φ * ‖g0‖ ^ 2)) ≤ ⟪grad x1, p0⟫ := (abs_le.mp (habs_d0 ▸ hcurv)).1
  have hs0_eq : s0 = α0 • p0 := add_sub_cancel_left x0 (α0 • p0)
  have hΔ1_pos : 0 < Δ1 := by
    have hp0_pos : 0 < ‖p0‖ := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hφ.le]; exact mul_pos hφ hg0_pos
    have hs0_pos : 0 < ‖s0‖ := by
      rw [hs0_eq, norm_smul, Real.norm_of_nonneg hα0.le]; exact mul_pos hα0 hp0_pos
    exact mul_pos two_pos hs0_pos
  have hdot : dotProduct y0.ofLp s0.ofLp = α0 * (⟪grad x1, p0⟫ - ⟪g0, p0⟫) := by
    have hinner : dotProduct y0.ofLp s0.ofLp = ⟪y0, s0⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [hinner, hs0_eq, inner_smul_right, inner_sub_left]
  refine ⟨hα0, hΔ1_pos, ?_⟩
  rw [hdot, hp0_inner]
  have hpos_rhs : 0 < α0 * ((1 - cW2) * (φ * ‖g0‖ ^ 2)) :=
    mul_pos hα0 (mul_pos (sub_pos.mpr hcW2) (mul_pos hφ hg0_sq_pos))
  nlinarith

/-- Initializing `H₀ = φ • 1` (`φ > 0`) and computing `x₁ = x₀ - α₀ φ g₀` by a strong-Wolfe line
search (`cW2 < 1`) guarantees positive definiteness of both stages of the first inverse BFGS update
`bfgsInvUpdate (φ • 1) s0.ofLp y0.ofLp`. -/
theorem posDef_bfgsInvUpdate_of_strongWolfe_init {m : Type*} [Fintype m] [DecidableEq m]
    {f : EuclideanSpace ℝ m → ℝ} {grad : EuclideanSpace ℝ m → EuclideanSpace ℝ m}
    {x0 : EuclideanSpace ℝ m} (hg0 : grad x0 ≠ 0) {φ : ℝ} (hφ : 0 < φ)
    {cW1 cW2 α0 : ℝ}
    (hgrad : ∀ t : ℝ,
      HasGradientAt f (grad (x0 + t • -(φ • grad x0))) (x0 + t • -(φ • grad x0)))
    (hwolfe : SatisfiesStrongWolfe (fun α : ℝ ↦ f (x0 + α • -(φ • grad x0))) cW1 cW2 α0)
    (hcW2 : cW2 < 1) :
    let g0 := grad x0
    let p0 := -(φ • g0)
    let x1 := x0 + α0 • p0
    let s0 := x1 - x0
    let y0 := grad x1 - g0
    (bfgsInvHalfStep (φ • (1 : Matrix m m ℝ)) s0.ofLp y0.ofLp).PosDef ∧
      (bfgsInvUpdate (φ • (1 : Matrix m m ℝ)) s0.ofLp y0.ofLp).PosDef := by
  intro g0 p0 x1 s0 y0
  obtain ⟨-, -, hcurv⟩ := strongWolfe_init_curvature_pos hg0 hφ hgrad hwolfe hcW2
  have hH0 : (φ • (1 : Matrix m m ℝ)).PosDef := Matrix.PosDef.one.smul hφ
  exact ⟨posDef_bfgsInvHalfStep hH0 hcurv, posDef_bfgsInvUpdate hH0 hcurv⟩

end StrongWolfeInit

end Papers.arxiv_2312_06884
