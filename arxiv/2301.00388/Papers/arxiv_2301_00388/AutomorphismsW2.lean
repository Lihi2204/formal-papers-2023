module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Dolores Martín Barquero,
   Cándido Martín González, "Conservative algebras of $2$-dimensional algebras, V",
   arXiv:2301.00388, https://arxiv.org/abs/2301.00388v1, DOI:
   https://doi.org/10.33048/semi.2025.22.039. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00388/README.md.
-/

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Papers.arxiv_2301_00388.DerivationsS2

import all Papers.arxiv_2301_00388.KantorAlgebras
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Subsection 2.2.1: Automorphisms of $W_2$

Formalization of Subsection "Automorphisms of $W_2$" (`arXiv:2301.00388v1`, lines 945–1176,
omitting `\remove{...}` lines 1178–1233) by Ivan Kaygorodov, Dolores Martín Barquero, and
Cándido Martín González, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_00388.w2LeftMulMatrix`, `Papers.arxiv_2301_00388.w2CharpolyCoeff1`–`6`,
  `Papers.arxiv_2301_00388.w2LeftMul_charpoly_eq`,
  `Papers.arxiv_2301_00388.ell1_aut_invariant`–`6`.
- `Papers.arxiv_2301_00388.w2_ecniuq`, `Papers.arxiv_2301_00388.w2_elady`,
  `Papers.arxiv_2301_00388.w2Aut_e4_e5_eq`, `Papers.arxiv_2301_00388.w2LeftAnnihilator_eq`,
  `Papers.arxiv_2301_00388.w2_samortoy`, `Papers.arxiv_2301_00388.w2_edrem`,
  `Papers.arxiv_2301_00388.w2_euqelad`, `Papers.arxiv_2301_00388.w2_oiverp`.
- `Papers.arxiv_2301_00388.w2AutMat`, `Papers.arxiv_2301_00388.w2Aut`,
  `Papers.arxiv_2301_00388.w2AutEquivS2Aut`, `Papers.arxiv_2301_00388.w2AutEquivAff2`,
  `Papers.arxiv_2301_00388.autFunctorW2`, `Papers.arxiv_2301_00388.autFunctorW2IsoAff2`.
-/

public section

namespace Papers.arxiv_2301_00388

open Matrix NonAssocAlgebra Polynomial

/-! ### 1. Shared helpers for `W2 R` automorphisms and row matrices -/

section Helpers
variable {R : Type*} [CommRing R]

/-- Extensionality for `W2 R` by checking all six basis coordinates. -/
theorem w2_ext6 {a b : W2 R} (h0 : a.toFun 0 = b.toFun 0) (h1 : a.toFun 1 = b.toFun 1)
    (h2 : a.toFun 2 = b.toFun 2) (h3 : a.toFun 3 = b.toFun 3) (h4 : a.toFun 4 = b.toFun 4)
    (h5 : a.toFun 5 = b.toFun 5) : a = b := by
  ext i; fin_cases i <;> [exact h0; exact h1; exact h2; exact h3; exact h4; exact h5]

/-- Coordinate `(φ (w2Basis R i)).toFun j` equals row-matrix entry `φ.rowMat (w2Basis R) i j`. -/
theorem w2RowMat_coord (φ : NonUnitalAlgAut R (W2 R)) (i j : Fin 6) :
    (φ (w2Basis R i)).toFun j = φ.rowMat (w2Basis R) i j :=
  (w2Basis_repr _ _).symm.trans (NonUnitalAlgAut.rowMat_apply _ _ i j).symm

/-- Basis expansion `x = ∑ i, x.toFun i • w2Basis R i` in `W2 R`. -/
theorem w2_eq_sum_basis (x : W2 R) : x = ∑ i : Fin 6, x.toFun i • w2Basis R i := by
  ext k; fin_cases k <;> simp [Fin.sum_univ_six]

/-- The `R`-linear endomorphism of `W2 R` whose matrix in row-convention on `w2Basis R` is `M`. -/
def w2RowLin (M : Matrix (Fin 6) (Fin 6) R) : W2 R →ₗ[R] W2 R where
  toFun x := ⟨fun k ↦ ∑ i : Fin 6, x.toFun i * M i k⟩
  map_add' _ _ := by ext k; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext k; simp [Finset.mul_sum, mul_assoc]

@[simp] theorem w2RowLin_toFun (M : Matrix (Fin 6) (Fin 6) R) (x : W2 R) (k : Fin 6) :
    (w2RowLin M x).toFun k = ∑ i : Fin 6, x.toFun i * M i k := (rfl)
theorem w2RowLin_w2Basis_toFun (M : Matrix (Fin 6) (Fin 6) R) (i k : Fin 6) :
    (w2RowLin M (w2Basis R i)).toFun k = M i k := by simp [w2RowLin]
theorem w2RowLin_comp (M N : Matrix (Fin 6) (Fin 6) R) (x : W2 R) :
    w2RowLin M (w2RowLin N x) = w2RowLin (N * M) x := by
  ext k; simp only [w2RowLin_toFun, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp] theorem w2RowLin_one (x : W2 R) : w2RowLin (1 : Matrix (Fin 6) (Fin 6) R) x = x := by
  ext k; simp [Matrix.one_apply]

/-- Build `NonUnitalAlgAut R (W2 R)` from an invertible row matrix `M` preserving multiplication. -/
noncomputable def w2AutOfRowMat (M N : Matrix (Fin 6) (Fin 6) R) (hMN : M * N = 1)
    (hNM : N * M = 1) (hmul : ∀ x y : W2 R, w2RowLin M (x * y) = w2RowLin M x * w2RowLin M y) :
    NonUnitalAlgAut R (W2 R) :=
  ⟨{ toFun := w2RowLin M, invFun := w2RowLin N, map_mul' := hmul
     left_inv := fun _ ↦ by rw [w2RowLin_comp, hMN, w2RowLin_one]
     right_inv := fun _ ↦ by rw [w2RowLin_comp, hNM, w2RowLin_one]
     map_add' := (w2RowLin M).map_add, map_smul' := (w2RowLin M).map_smul }⟩

@[simp] theorem w2AutOfRowMat_rowMat (M N : Matrix (Fin 6) (Fin 6) R) (hMN : M * N = 1)
    (hNM : N * M = 1) (hmul : ∀ x y : W2 R, w2RowLin M (x * y) = w2RowLin M x * w2RowLin M y) :
    (w2AutOfRowMat M N hMN hNM hmul).rowMat (w2Basis R) = M := by
  ext i j; rw [NonUnitalAlgAut.rowMat_apply, w2Basis_repr]; exact w2RowLin_w2Basis_toFun M i j

/-- Underlying `R`-linear equivalence of a non-unital `R`-algebra automorphism. -/
def NonUnitalAlgAut.toLinearEquiv {A : Type*} [AddCommGroup A] [Mul A] [Module R A]
    (θ : NonUnitalAlgAut R A) : A ≃ₗ[R] A where
  toFun x := θ x; invFun x := θ⁻¹ x; left_inv := θ.inv_apply_apply
  right_inv := θ.apply_inv_apply; map_add' := map_add θ.toEquiv; map_smul' := map_smul θ.toEquiv
end Helpers

/-! ### 2. Left multiplication matrix and characteristic polynomial invariants -/

instance instModuleFreeW2 (R : Type*) [CommRing R] : Module.Free R (W2 R) :=
  Module.Free.of_basis (w2Basis R)
instance instModuleFiniteW2 (R : Type*) [CommRing R] : Module.Finite R (W2 R) :=
  Module.Finite.of_basis (w2Basis R)

/-- Row-convention matrix of left multiplication `L_w` on `W2 R` in `w2Basis R` (`main.tex:950`).
-/
def w2LeftMulMatrix (R : Type*) [CommRing R] (w : W2 R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then -w.toFun 0 - 2 * w.toFun 4 else if j = 1 then 3 * w.toFun 1
      else if j = 2 then 2 * w.toFun 5 - 2 * w.toFun 2 else 0
    else if i = 1 then if j = 0 then w.toFun 5 - w.toFun 2
      else if j = 1 then -(3 * w.toFun 0) - 3 * w.toFun 4 else 0
    else if i = 2 then if j = 0 then 2 * w.toFun 1 else if j = 2 then w.toFun 0 - w.toFun 4
      else if j = 3 then 3 * w.toFun 5 - 3 * w.toFun 2 else 0
    else if i = 3 then if j = 2 then w.toFun 1 else if j = 3 then 3 * w.toFun 0 else 0
    else if i = 4 then if j = 4 then -w.toFun 0 - 2 * w.toFun 4
      else if j = 5 then w.toFun 2 - w.toFun 5 else 0
    else if j = 4 then -w.toFun 1 else if j = 5 then w.toFun 0 - w.toFun 4 else 0

section Charpoly
variable {R : Type*} [CommRing R]

/-- `w2LeftMulMatrix R w` equals the transpose of `LinearMap.toMatrix` of `LinearMap.mulLeft R w`.
-/
theorem w2LeftMulMatrix_eq_toMatrix_transpose (w : W2 R) :
    w2LeftMulMatrix R w = (LinearMap.toMatrix (w2Basis R) (w2Basis R) (LinearMap.mulLeft R w))ᵀ :=
  by ext i j; rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply,
    w2Basis_repr]; fin_cases i <;> fin_cases j <;> simp [w2LeftMulMatrix] <;> ring

/-- Conjugating `LinearMap.mulLeft R w` by an automorphism `θ` gives `LinearMap.mulLeft R (θ w)`.
-/
theorem w2LeftMul_conj_eq (θ : NonUnitalAlgAut R (W2 R)) (w : W2 R) :
    θ.toLinearEquiv.conj (LinearMap.mulLeft R w) = LinearMap.mulLeft R (θ w) := by
  ext y j; change (θ (w * θ⁻¹ y)).toFun j = (θ w * y).toFun j; rw [aut_map_mul, θ.apply_inv_apply]

/-- Automorphism invariance of `(LinearMap.mulLeft R w).charpoly`. -/
theorem w2LeftMul_charpoly_aut_invariant (θ : NonUnitalAlgAut R (W2 R)) (w : W2 R) :
    (LinearMap.mulLeft R (θ w)).charpoly = (LinearMap.mulLeft R w).charpoly := by
  let b := w2Basis R; let e := θ.toLinearEquiv
  let P := LinearMap.toMatrix b b e.toLinearMap; let Q := LinearMap.toMatrix b b e.symm.toLinearMap
  have hPQ : P * Q = 1 := by
    rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_one b]; congr 1; ext y; simp
  have hQP : Q * P = 1 := by
    rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_one b]; congr 1; ext y; simp
  let U : (Matrix (Fin 6) (Fin 6) R)ˣ := ⟨P, Q, hPQ, hQP⟩
  have hcomp : e.conj (LinearMap.mulLeft R w) =
      e.toLinearMap * LinearMap.mulLeft R w * e.symm.toLinearMap := by
    ext y; simp [LinearEquiv.conj_apply, Module.End.mul_eq_comp]
  have hconj : LinearMap.toMatrix b b (e.conj (LinearMap.mulLeft R w)) =
      U.val * LinearMap.toMatrix b b (LinearMap.mulLeft R w) * U.val⁻¹ := by
    rw [hcomp, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, Matrix.inv_eq_right_inv hPQ]
  rw [← w2LeftMul_conj_eq θ w, ← LinearMap.charpoly_toMatrix (e.conj (LinearMap.mulLeft R w)) b,
    hconj, Matrix.charpoly_units_conj U, LinearMap.charpoly_toMatrix]

/-- Characteristic-polynomial invariant $\ell_1(w) = 9\lambda_5$. -/
@[expose] def w2CharpolyCoeff1 (w : W2 R) : R := 9 * w.toFun 4
/-- Characteristic-polynomial invariant $\ell_2(w)$. -/
@[expose] def w2CharpolyCoeff2 (w : W2 R) : R := -(11 * w.toFun 0 ^ 2) - 11 * w.toFun 4 * w.toFun 0
  + 31 * w.toFun 4 ^ 2 + 11 * w.toFun 1 * w.toFun 2 - 11 * w.toFun 1 * w.toFun 5

theorem w2CharpolyCoeff2_apply (w : W2 R) :
    w2CharpolyCoeff2 w = -(11 * w.toFun 0 ^ 2) - 11 * w.toFun 4 * w.toFun 0 +
      31 * w.toFun 4 ^ 2 + 11 * w.toFun 1 * w.toFun 2 - 11 * w.toFun 1 * w.toFun 5 :=
  (rfl)
/-- Characteristic-polynomial invariant $\ell_3(w)$. -/
@[expose] def w2CharpolyCoeff3 (w : W2 R) : R := -(3 * w.toFun 4) * (22 * w.toFun 0 ^ 2 +
  22 * w.toFun 4 * w.toFun 0 - 17 * w.toFun 4 ^ 2 - 22 * w.toFun 1 * w.toFun 2 +
  22 * w.toFun 1 * w.toFun 5)
/-- Characteristic-polynomial invariant $\ell_4(w)$. -/
@[expose] def w2CharpolyCoeff4 (w : W2 R) : R := 19 * w.toFun 0 ^ 4 + 38 * w.toFun 4 * w.toFun 0 ^ 3
  - 120 * w.toFun 4 ^ 2 * w.toFun 0 ^ 2 - 38 * w.toFun 1 * w.toFun 2 * w.toFun 0 ^ 2 +
  38 * w.toFun 1 * w.toFun 5 * w.toFun 0 ^ 2 - 139 * w.toFun 4 ^ 3 * w.toFun 0 -
  38 * w.toFun 1 * w.toFun 2 * w.toFun 4 * w.toFun 0 +
  38 * w.toFun 1 * w.toFun 4 * w.toFun 5 * w.toFun 0 + 40 * w.toFun 4 ^ 4 +
  19 * w.toFun 1 ^ 2 * w.toFun 2 ^ 2 + 139 * w.toFun 1 * w.toFun 2 * w.toFun 4 ^ 2 +
  19 * w.toFun 1 ^ 2 * w.toFun 5 ^ 2 - 139 * w.toFun 1 * w.toFun 4 ^ 2 * w.toFun 5 -
  38 * w.toFun 1 ^ 2 * w.toFun 2 * w.toFun 5
/-- Characteristic-polynomial invariant $\ell_5(w)$. -/
@[expose] def w2CharpolyCoeff5 (w : W2 R) : R := 3 * w.toFun 4 * (w.toFun 0 ^ 2 +
  w.toFun 4 * w.toFun 0 - 2 * w.toFun 4 ^ 2 - w.toFun 1 * w.toFun 2 + w.toFun 1 * w.toFun 5) *
  (19 * w.toFun 0 ^ 2 + 19 * w.toFun 4 * w.toFun 0 - 2 * w.toFun 4 ^ 2 -
    19 * w.toFun 1 * w.toFun 2 + 19 * w.toFun 1 * w.toFun 5)
/-- Characteristic-polynomial invariant $\ell_6(w)$. -/
@[expose] def w2CharpolyCoeff6 (w : W2 R) : R := -(9 * (w.toFun 0 ^ 2 + w.toFun 4 * w.toFun 0 -
  w.toFun 1 * w.toFun 2 + w.toFun 1 * w.toFun 5) * (w.toFun 0 ^ 2 + w.toFun 4 * w.toFun 0 -
  2 * w.toFun 4 ^ 2 - w.toFun 1 * w.toFun 2 + w.toFun 1 * w.toFun 5) ^ 2)

private def w2LBlockA (w : W2 R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ w2LeftMulMatrix R w (Fin.castAdd 2 i) (Fin.castAdd 2 j)
private def w2LBlockB (w : W2 R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ w2LeftMulMatrix R w (Fin.natAdd 4 i) (Fin.natAdd 4 j)

private lemma charpoly_w2LBlockA (w : W2 R) :
    let q := w.toFun 0 ^ 2 + w.toFun 4 * w.toFun 0 - w.toFun 1 * w.toFun 2 + w.toFun 1 * w.toFun 5
    (w2LBlockA w).charpoly = X ^ 4 + C (6 * w.toFun 4) * X ^ 3 +
      C (-(10 * q) + 11 * w.toFun 4 ^ 2) * X ^ 2 +
      C (-(30 * w.toFun 4 * q) + 6 * w.toFun 4 ^ 3) * X + C (9 * q * (q - 2 * w.toFun 4 ^ 2)) := by
  dsimp only; rw [Matrix.charpoly, Matrix.det_fin_four]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    one_ne_zero, w2LBlockA, w2LeftMulMatrix, Matrix.of_apply, Fin.reduceCastAdd, map_zero,
    sub_zero, zero_sub, mul_zero, zero_mul, add_zero, map_sub, map_add, map_neg, map_mul,
    map_pow, map_ofNat]
  ring

private lemma charpoly_w2LBlockB (w : W2 R) :
    let q := w.toFun 0 ^ 2 + w.toFun 4 * w.toFun 0 - w.toFun 1 * w.toFun 2 + w.toFun 1 * w.toFun 5
    (w2LBlockB w).charpoly = X ^ 2 + C (3 * w.toFun 4) * X - C (q - 2 * w.toFun 4 ^ 2) := by
  dsimp only; rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    one_ne_zero, w2LBlockB, w2LeftMulMatrix, Matrix.of_apply, Fin.reduceNatAdd, zero_sub,
    map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat]
  ring

/-- Exact characteristic polynomial of `LinearMap.mulLeft R w` over any commutative ring `R`:
$\chi_{L_w}(t) = t^6 + \ell_1 t^5 + \ell_2 t^4 + \ell_3 t^3 + \ell_4 t^2 + \ell_5 t + \ell_6$.
-/
theorem w2LeftMul_charpoly_eq (w : W2 R) :
    (LinearMap.mulLeft R w).charpoly =
      X ^ 6 + C (w2CharpolyCoeff1 w) * X ^ 5 + C (w2CharpolyCoeff2 w) * X ^ 4 +
        C (w2CharpolyCoeff3 w) * X ^ 3 + C (w2CharpolyCoeff4 w) * X ^ 2 +
        C (w2CharpolyCoeff5 w) * X + C (w2CharpolyCoeff6 w) := by
  have hcp : (w2LeftMulMatrix R w).charpoly = (LinearMap.mulLeft R w).charpoly := by
    rw [w2LeftMulMatrix_eq_toMatrix_transpose, Matrix.charpoly_transpose,
      LinearMap.charpoly_toMatrix]
  have hre : Matrix.reindex (finSumFinEquiv (m := 4) (n := 2)).symm
      (finSumFinEquiv (m := 4) (n := 2)).symm (w2LeftMulMatrix R w) =
      Matrix.fromBlocks (w2LBlockA w) 0 0 (w2LBlockB w) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl
  rw [← hcp, ← Matrix.charpoly_reindex (finSumFinEquiv (m := 4) (n := 2)).symm
    (w2LeftMulMatrix R w), hre, Matrix.charpoly_fromBlocks_zero₁₂, charpoly_w2LBlockA,
    charpoly_w2LBlockB]
  simp only [w2CharpolyCoeff1, w2CharpolyCoeff2, w2CharpolyCoeff3, w2CharpolyCoeff4,
    w2CharpolyCoeff5, w2CharpolyCoeff6, map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat]
  ring

private lemma coeff_w2LeftMul_charpoly (w : W2 R) :
    (LinearMap.mulLeft R w).charpoly.coeff 5 = w2CharpolyCoeff1 w ∧
      (LinearMap.mulLeft R w).charpoly.coeff 4 = w2CharpolyCoeff2 w ∧
      (LinearMap.mulLeft R w).charpoly.coeff 3 = w2CharpolyCoeff3 w ∧
      (LinearMap.mulLeft R w).charpoly.coeff 2 = w2CharpolyCoeff4 w ∧
      (LinearMap.mulLeft R w).charpoly.coeff 1 = w2CharpolyCoeff5 w ∧
      (LinearMap.mulLeft R w).charpoly.coeff 0 = w2CharpolyCoeff6 w := by
  rw [w2LeftMul_charpoly_eq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [coeff_X, coeff_C]

private lemma cp_coeff_inv (θ : NonUnitalAlgAut R (W2 R)) (w : W2 R) (k : ℕ) :
    (LinearMap.mulLeft R (θ w)).charpoly.coeff k = (LinearMap.mulLeft R w).charpoly.coeff k := by
  rw [w2LeftMul_charpoly_aut_invariant]

/-- Automorphism invariance of $\ell_1(w) = 9\lambda_5$. -/
theorem ell1_aut_invariant (θ : NonUnitalAlgAut R (W2 R)) (w : W2 R) :
    w2CharpolyCoeff1 (θ w) = w2CharpolyCoeff1 w := by
  simpa [coeff_w2LeftMul_charpoly] using cp_coeff_inv θ w 5
/-- Automorphism invariance of $\ell_2(w)$. -/
theorem ell2_aut_invariant (θ : NonUnitalAlgAut R (W2 R)) (w : W2 R) :
    w2CharpolyCoeff2 (θ w) = w2CharpolyCoeff2 w := by
  simpa [coeff_w2LeftMul_charpoly] using cp_coeff_inv θ w 4
/-- Automorphism invariance of $\ell_3(w)$. -/
theorem ell3_aut_invariant (θ : NonUnitalAlgAut R (W2 R)) (w : W2 R) :
    w2CharpolyCoeff3 (θ w) = w2CharpolyCoeff3 w := by
  simpa [coeff_w2LeftMul_charpoly] using cp_coeff_inv θ w 3
/-- Automorphism invariance of $\ell_4(w)$. -/
theorem ell4_aut_invariant (θ : NonUnitalAlgAut R (W2 R)) (w : W2 R) :
    w2CharpolyCoeff4 (θ w) = w2CharpolyCoeff4 w := by
  simpa [coeff_w2LeftMul_charpoly] using cp_coeff_inv θ w 2
/-- Automorphism invariance of $\ell_5(w)$. -/
theorem ell5_aut_invariant (θ : NonUnitalAlgAut R (W2 R)) (w : W2 R) :
    w2CharpolyCoeff5 (θ w) = w2CharpolyCoeff5 w := by
  simpa [coeff_w2LeftMul_charpoly] using cp_coeff_inv θ w 1
/-- Automorphism invariance of $\ell_6(w)$. -/
theorem ell6_aut_invariant (θ : NonUnitalAlgAut R (W2 R)) (w : W2 R) :
    w2CharpolyCoeff6 (θ w) = w2CharpolyCoeff6 w := by
  simpa [coeff_w2LeftMul_charpoly] using cp_coeff_inv θ w 0

end Charpoly

/-! ### 3. Left annihilator and structural lemmas (`\label{ecniuq}` through `\label{oiverp}`) -/

/-- The left annihilator `{z : W2 R | ∀ y : W2 R, z * y = 0}` of `W2 R` as an `R`-submodule. -/
def w2LeftAnnihilator (R : Type*) [CommRing R] : Submodule R (W2 R) where
  carrier := {z : W2 R | ∀ y : W2 R, z * y = 0}
  zero_mem' := zero_mul; add_mem' ha hb y := by rw [add_mul, ha y, hb y, add_zero]
  smul_mem' _ _ ha y := by rw [smul_mul_assoc, ha y, smul_zero]

section Structural
variable {R : Type*} [CommRing R]

private lemma nine_reg (h3reg : ∀ r : R, 3 * r = 0 → r = 0) {r : R} (hr : 9 * r = 0) : r = 0 :=
  h3reg r (h3reg (3 * r) (by linear_combination hr))
private lemma w2_smul_unit_eq_zero {c : Rˣ} {z : W2 R} (h : (c : R) • z = 0) : z = 0 := by
  simpa [← smul_assoc] using congrArg (((c⁻¹ : Rˣ) : R) • ·) h

/-- Lemma `\label{ecniuq}`: under `tor_3(R) = 0`, any `x : W2 R` with $\ell_1(x) = 9$ and
$x^2 = -2x$ satisfies $x = s e_4 + e_5 + r e_6$ with $2s = 0$ (dropping redundant `x ≠ 0`). -/
theorem w2_ecniuq (h3reg : ∀ r : R, 3 * r = 0 → r = 0) {x : W2 R} (hℓ : w2CharpolyCoeff1 x = 9)
    (hx : x * x = -(2 : R) • x) :
    ∃ r s : R, 2 * s = 0 ∧ x = s • w2Basis R 3 + w2Basis R 4 + r • w2Basis R 5 := by
  have hx4 : x.toFun 4 = 1 :=
    sub_eq_zero.mp (nine_reg h3reg (by rw [w2CharpolyCoeff1] at hℓ; linear_combination hℓ))
  have hc1 := congrArg (·.toFun 1) hx; have hc3 := congrArg (·.toFun 3) hx
  have hc4 := congrArg (·.toFun 4) hx; have hc5 := congrArg (·.toFun 5) hx
  simp only [W2.mul_toFun_one, W2.mul_toFun_three, W2.mul_toFun_four, W2.mul_toFun_five,
    W2.smul_toFun, hx4] at hc1 hc3 hc4 hc5
  have hx1 : x.toFun 1 = 0 := by linear_combination -hc1
  have hx0 : x.toFun 0 = 0 := by linear_combination -hc4 - x.toFun 5 * hx1
  have hx2 : x.toFun 2 = 0 := by linear_combination hc5 - x.toFun 5 * hx0
  have h2s : 2 * x.toFun 3 = 0 := by
    linear_combination hc3 + (3 * x.toFun 2 - 3 * x.toFun 5) * hx2 - 3 * x.toFun 3 * hx0
  refine ⟨x.toFun 5, x.toFun 3, h2s, w2_ext6 ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> simp [hx0, hx1, hx2, hx4]

/-- Second part of Lemma `\label{ecniuq}`: when `2` is also a unit, $x = e_5 + r e_6$. -/
theorem w2_ecniuq_of_isUnit_two (h3reg : ∀ r : R, 3 * r = 0 → r = 0) (h2 : IsUnit (2 : R))
    {x : W2 R} (hℓ : w2CharpolyCoeff1 x = 9) (hx : x * x = -(2 : R) • x) :
    ∃ r : R, x = w2Basis R 4 + r • w2Basis R 5 := by
  obtain ⟨r, s, hs, rfl⟩ := w2_ecniuq h3reg hℓ hx; exact ⟨r, by simp [h2.mul_right_eq_zero.mp hs]⟩

/-- Lemma `\label{elady}` (generalized): under `tor_3(R) = 0`, if $\ell_1(x) = 9$,
$\ell_1(y) = 0$, $x^2 = -2x$, and $yx = -y$, then $x = s e_4 + e_5 + r e_6$ ($2s = 0$) and
$y = t e_6$. -/
theorem w2_elady (h3reg : ∀ r : R, 3 * r = 0 → r = 0) {x y : W2 R}
    (hxℓ : w2CharpolyCoeff1 x = 9) (hyℓ : w2CharpolyCoeff1 y = 0)
    (hxx : x * x = -(2 : R) • x) (hyx : y * x = -y) :
    ∃ r s t : R, 2 * s = 0 ∧
      x = s • w2Basis R 3 + w2Basis R 4 + r • w2Basis R 5 ∧ y = t • w2Basis R 5 := by
  obtain ⟨r, s, hs, rfl⟩ := w2_ecniuq h3reg hxℓ hxx
  have hy4 : y.toFun 4 = 0 := nine_reg h3reg (by simpa [w2CharpolyCoeff1] using hyℓ)
  have hc0 := congrArg (·.toFun 0) hyx; have hc1 := congrArg (·.toFun 1) hyx
  have hc2 := congrArg (·.toFun 2) hyx; have hc3 := congrArg (·.toFun 3) hyx
  simp only [W2.mul_toFun_zero, W2.mul_toFun_one, W2.mul_toFun_two, W2.mul_toFun_three,
    W2.add_toFun, W2.smul_toFun, W2.neg_toFun, w2Basis_toFun, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, hy4] at hc0 hc1 hc2 hc3
  have hy0 : y.toFun 0 = 0 := by linear_combination hc0
  have hy1 : y.toFun 1 = 0 := by linear_combination hc1
  refine ⟨r, s, y.toFun 5, hs, rfl, w2_ext6 ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    simp [hy0, hy1, show y.toFun 2 = 0 by linear_combination hc2 - s * hy1,
      show y.toFun 3 = 0 by linear_combination hc3 - 3 * s * hy0, hy4]

/-- First part of Lemma `\label{elady}`: when `2` is a unit, $x = e_5 + r e_6$ and $y = t e_6$. -/
theorem w2_elady_of_isUnit_two (h3reg : ∀ r : R, 3 * r = 0 → r = 0) (h2 : IsUnit (2 : R))
    {x y : W2 R} (hxℓ : w2CharpolyCoeff1 x = 9) (hyℓ : w2CharpolyCoeff1 y = 0)
    (hxx : x * x = -(2 : R) • x) (hyx : y * x = -y) :
    ∃ r t : R, x = w2Basis R 4 + r • w2Basis R 5 ∧ y = t • w2Basis R 5 := by
  obtain ⟨r, s, t, hs, hx, hy⟩ := w2_elady h3reg hxℓ hyℓ hxx hyx
  rw [h2.mul_right_eq_zero.mp hs, zero_smul, zero_add] at hx; exact ⟨r, t, hx, hy⟩

private lemma w2Aut_e4_e5_raw (h3reg : ∀ r : R, 3 * r = 0 → r = 0)
    (θ : NonUnitalAlgAut R (W2 R)) : ∃ r t : R,
      θ (w2Basis R 4) = w2Basis R 4 + r • w2Basis R 5 ∧ θ (w2Basis R 5) = t • w2Basis R 5 := by
  obtain ⟨r, s, t, _, h4, h5⟩ := w2_elady h3reg (x := θ (w2Basis R 4)) (y := θ (w2Basis R 5))
    (by rw [ell1_aut_invariant]; simp [w2CharpolyCoeff1])
    (by rw [ell1_aut_invariant]; simp [w2CharpolyCoeff1])
    (by rw [← aut_map_mul, show w2Basis R 4 * w2Basis R 4 = -(2 : R) • w2Basis R 4 by
      apply w2_ext6 <;> simp, aut_map_smul])
    (by rw [← aut_map_mul, show w2Basis R 5 * w2Basis R 4 = -w2Basis R 5 by
      apply w2_ext6 <;> simp, aut_map_neg])
  have h26 := congrArg (·.toFun 3) (by rw [← aut_map_mul, show w2Basis R 1 * w2Basis R 5 =
    -w2Basis R 4 by apply w2_ext6 <;> simp, aut_map_neg] :
    θ (w2Basis R 1) * θ (w2Basis R 5) = -θ (w2Basis R 4))
  rw [h4, h5] at h26; simp only [W2.mul_toFun_three, W2.smul_toFun, W2.neg_toFun, W2.add_toFun,
    w2Basis_toFun, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, sub_zero, add_zero, mul_one]
    at h26
  exact ⟨r, t, by simp [h4, show s = 0 by simpa using h26.symm], h5⟩

/-- Lemma L1024 (`main.tex:1024–1027`, generalized to any `R` with `tor_3(R) = 0`):
$\theta(e_5) = e_5 + r e_6$ and $\theta(e_6) = t e_6$ with $t \in R^\times$. -/
theorem w2Aut_e4_e5_eq (h3reg : ∀ r : R, 3 * r = 0 → r = 0) (θ : NonUnitalAlgAut R (W2 R)) :
    ∃ (r : R) (t : Rˣ), θ (w2Basis R 4) = w2Basis R 4 + r • w2Basis R 5 ∧
      θ (w2Basis R 5) = (t : R) • w2Basis R 5 := by
  obtain ⟨r, t, h4, h5⟩ := w2Aut_e4_e5_raw h3reg θ
  obtain ⟨_, t', _, h5'⟩ := w2Aut_e4_e5_raw h3reg θ⁻¹
  have htt' : t * t' = 1 := by
    have h := congrArg (·.toFun 5) (θ.inv_apply_apply (w2Basis R 5))
    rw [h5, aut_map_smul, h5'] at h; simpa [mul_comm] using h
  exact ⟨r, ⟨t, t', htt', mul_comm t t' ▸ htt'⟩, h4, h5⟩

@[simp] theorem mem_w2LeftAnnihilator_iff {z : W2 R} :
    z ∈ w2LeftAnnihilator R ↔ ∀ y : W2 R, z * y = 0 := Iff.rfl

/-- Algebra automorphisms of `W2 R` preserve `w2LeftAnnihilator R`. -/
theorem NonUnitalAlgAut.map_w2LeftAnnihilator_mem (θ : NonUnitalAlgAut R (W2 R)) {z : W2 R}
    (hz : z ∈ w2LeftAnnihilator R) : θ z ∈ w2LeftAnnihilator R := fun y ↦ by
  rw [← θ.apply_inv_apply y, ← aut_map_mul, hz (θ⁻¹ y), aut_map_zero]

/-- Equation `\eqref{rodaluna}`: over any commutative ring `R`,
$\mathrm{Lann}(W_2(R)) = \mathrm{Tor}_3(R)(e_1 + e_5) \oplus R(e_3 + e_6) \oplus R e_4$. -/
theorem w2LeftAnnihilator_eq (z : W2 R) : z ∈ w2LeftAnnihilator R ↔
    ∃ a₁ a₃ a₄ : R, 3 * a₁ = 0 ∧ z = a₁ • (w2Basis R 0 + w2Basis R 4) +
      a₃ • (w2Basis R 2 + w2Basis R 5) + a₄ • w2Basis R 3 := by
  constructor
  · intro hz
    have hc3 := congrArg (·.toFun 2) (hz (w2Basis R 3))
    have hd3 := congrArg (·.toFun 3) (hz (w2Basis R 3))
    have hc5 := congrArg (·.toFun 5) (hz (w2Basis R 4))
    have hd5 := congrArg (·.toFun 5) (hz (w2Basis R 5))
    simp only [W2.mul_toFun_two, W2.mul_toFun_three, W2.mul_toFun_five, W2.zero_toFun,
      w2Basis_toFun, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero,
      sub_zero, zero_add] at hc3 hd3 hc5 hd5
    refine ⟨z.toFun 0, z.toFun 2, z.toFun 3, hd3, w2_ext6 ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp [hc3, show z.toFun 4 = z.toFun 0 by linear_combination -hd5,
        show z.toFun 5 = z.toFun 2 by linear_combination -hc5]
  · rintro ⟨a₁, a₃, a₄, ha₁, rfl⟩ y; apply w2_ext6 <;> simp
    · linear_combination -y.toFun 0 * ha₁
    · linear_combination -2 * y.toFun 1 * ha₁
    · linear_combination y.toFun 3 * ha₁
    · linear_combination -y.toFun 4 * ha₁

/-- Lemma `\label{samortoy}`: if `a ∈ w2LeftAnnihilator R` satisfies `e₆ * a = 0` and
`e₅ * a = 0`, then `a ∈ R • e₄`. -/
theorem w2_samortoy {a : W2 R} (ha : a ∈ w2LeftAnnihilator R) (he6 : w2Basis R 5 * a = 0)
    (he5 : w2Basis R 4 * a = 0) : a ∈ Submodule.span R {w2Basis R 3} := by
  obtain ⟨a₁, a₃, _, _, rfl⟩ := (w2LeftAnnihilator_eq a).mp ha
  have hc6 := congrArg (·.toFun 5) he6; have hc5 := congrArg (·.toFun 2) he5
  simp only [W2.mul_toFun_five, W2.mul_toFun_two, W2.add_toFun, W2.smul_toFun, W2.zero_toFun,
    w2Basis_toFun, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, zero_mul, add_zero,
    sub_zero, zero_add] at hc6 hc5
  rw [show a₁ = 0 by linear_combination -hc6, show a₃ = 0 by linear_combination -hc5]
  simp only [zero_smul, zero_add]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- Under `tor_3(R) = 0`, every `θ : NonUnitalAlgAut R (W2 R)` satisfies `θ(e₄) = s • e₄` with
`s ∈ Rˣ`. -/
theorem w2Aut_e3_eq_smul (h3reg : ∀ r : R, 3 * r = 0 → r = 0) (θ : NonUnitalAlgAut R (W2 R)) :
    ∃ s : Rˣ, θ (w2Basis R 3) = (s : R) • w2Basis R 3 := by
  have hspan : ∀ ψ : NonUnitalAlgAut R (W2 R),
      ψ (w2Basis R 3) ∈ Submodule.span R {w2Basis R 3} := fun ψ ↦ by
    obtain ⟨r, t, h4, h5⟩ := w2Aut_e4_e5_eq h3reg ψ
    have ha :=
      ψ.map_w2LeftAnnihilator_mem ((w2LeftAnnihilator_eq (w2Basis R 3)).mpr ⟨0, 0, 1, by simp⟩)
    have h6a : w2Basis R 5 * ψ (w2Basis R 3) = 0 := w2_smul_unit_eq_zero (c := t) <| by
      rw [← smul_mul_assoc, ← h5, ← aut_map_mul,
        show w2Basis R 5 * w2Basis R 3 = 0 by apply w2_ext6 <;> simp, aut_map_zero]
    have h5a : w2Basis R 4 * ψ (w2Basis R 3) = 0 := by
      have hp4 : (w2Basis R 4 + r • w2Basis R 5) * ψ (w2Basis R 3) = 0 := by
        rw [← h4, ← aut_map_mul,
          show w2Basis R 4 * w2Basis R 3 = 0 by apply w2_ext6 <;> simp, aut_map_zero]
      rwa [add_mul, smul_mul_assoc, h6a, smul_zero, add_zero] at hp4
    exact w2_samortoy ha h6a h5a
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hspan θ)
  obtain ⟨s', hs'⟩ := Submodule.mem_span_singleton.mp (hspan θ⁻¹)
  have hss' : s * s' = 1 := by
    have h := congrArg (·.toFun 3) (θ.inv_apply_apply (w2Basis R 3))
    rw [← hs, aut_map_smul, ← hs'] at h; simpa [mul_comm] using h
  exact ⟨⟨s, s', hss', mul_comm s s' ▸ hss'⟩, hs.symm⟩

/-- Lemma `\label{edrem}` (generalized): under `tor_3(R) = 0`, any `x : W2 R` with
`x * e₄ = 0` and `x * e₆ = 0` lies in `R e₃ + R e₄ + R e₆`. -/
theorem w2_edrem (h3reg : ∀ r : R, 3 * r = 0 → r = 0) {x : W2 R} (hx4 : x * w2Basis R 3 = 0)
    (hx6 : x * w2Basis R 5 = 0) :
    x ∈ Submodule.span R {w2Basis R 2, w2Basis R 3, w2Basis R 5} := by
  have hc2 := congrArg (·.toFun 2) hx4; have hc3 := congrArg (·.toFun 3) hx4
  have hc5 := congrArg (·.toFun 5) hx6
  simp only [W2.mul_toFun_two, W2.mul_toFun_three, W2.mul_toFun_five, W2.zero_toFun,
    w2Basis_toFun, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, sub_zero,
    zero_add] at hc2 hc3 hc5
  have hx0 : x.toFun 0 = 0 := h3reg _ hc3
  rw [show x = x.toFun 2 • w2Basis R 2 + x.toFun 3 • w2Basis R 3 + x.toFun 5 • w2Basis R 5 by
    apply w2_ext6 <;> simp [hx0, hc2, show x.toFun 4 = 0 by linear_combination -hc5 + hx0]]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- Lemma `\label{euqelad}`: structure of `u` satisfying `u^2 = 0`, `\ell_1(u) = 0`,
`u(e_5 + r e_6) = 0`, and `t u e_6 = -(e_5 + r e_6)` when `tor_3(R) = 0`. -/
theorem w2_euqelad (h3reg : ∀ r : R, 3 * r = 0 → r = 0) {u : W2 R} {r t : R} (hu2 : u * u = 0)
    (huℓ : w2CharpolyCoeff1 u = 0) (hu5 : u * (w2Basis R 4 + r • w2Basis R 5) = 0)
    (hu6 : t • (u * w2Basis R 5) = -(w2Basis R 4 + r • w2Basis R 5)) :
    (∃ l₂ : Rˣ, (l₂ : R) = u.toFun 1 ∧ ((l₂⁻¹ : Rˣ) : R) = t ∧
      u = (u.toFun 0 ^ 3 * t ^ 2) • w2Basis R 3 + (u.toFun 0 ^ 2 * t) • w2Basis R 2 +
        u.toFun 0 • w2Basis R 0 + u.toFun 1 • w2Basis R 1) ∧ r = -(u.toFun 0 * t) ∧
    ∀ x₃ x₄ x₆ : R, w2CharpolyCoeff1 (u * (x₃ • w2Basis R 2 + x₄ • w2Basis R 3 +
      x₆ • w2Basis R 5)) = -(9 * u.toFun 1 * x₆) := by
  have hu4 : u.toFun 4 = 0 := nine_reg h3reg (by simpa [w2CharpolyCoeff1] using huℓ)
  have h6_4 := congrArg (·.toFun 4) hu6; have h6_5 := congrArg (·.toFun 5) hu6
  simp only [W2.smul_toFun, W2.mul_toFun_four, W2.mul_toFun_five, W2.neg_toFun, W2.add_toFun,
    w2Basis_toFun, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_sub, neg_zero,
    add_zero, sub_zero, zero_add] at h6_4 h6_5
  have htu1 : u.toFun 1 * t = 1 := by linear_combination -h6_4
  have hr : r = -(u.toFun 0 * t) := by linear_combination h6_5 + t * hu4
  have h2_4 := congrArg (·.toFun 4) hu2
  simp only [W2.mul_toFun_four, W2.zero_toFun, hu4, mul_zero, sub_zero] at h2_4
  have hu5_val : u.toFun 5 = 0 := by
    calc u.toFun 5 = (u.toFun 1 * t) * u.toFun 5 := by rw [htu1, one_mul]
      _ = -(t * (-0 - u.toFun 1 * u.toFun 5)) := by ring
      _ = 0 := by rw [h2_4, mul_zero, neg_zero]
  have h5_5 := congrArg (·.toFun 5) hu5
  simp only [W2.mul_toFun_five, W2.add_toFun, W2.smul_toFun, W2.zero_toFun, w2Basis_toFun,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_add, add_zero, hu4,
    hu5_val] at h5_5
  have hu2_val : u.toFun 2 = u.toFun 0 ^ 2 * t := by rw [hr] at h5_5; linear_combination h5_5
  have h2_2 := congrArg (·.toFun 2) hu2
  simp only [W2.mul_toFun_two, W2.zero_toFun, hu4, hu5_val] at h2_2
  have hu3_val : u.toFun 3 = u.toFun 0 ^ 3 * t ^ 2 := by
    calc u.toFun 3 = (u.toFun 1 * t) * u.toFun 3 := by rw [htu1, one_mul]
      _ = t * (u.toFun 0 * u.toFun 2) := by linear_combination t * h2_2
      _ = u.toFun 0 ^ 3 * t ^ 2 := by rw [hu2_val]; ring
  refine ⟨⟨⟨u.toFun 1, t, htu1, mul_comm _ t ▸ htu1⟩, rfl, rfl,
    by apply w2_ext6 <;> simp [hu2_val, hu3_val, hu4, hu5_val]⟩, hr, fun _ _ _ ↦ ?_⟩
  simp [w2CharpolyCoeff1, W2.mul_toFun_four, hu4]; ring

/-- Lemma `\label{oiverp}` (`\eqref{seisporseis}`, generalized to any `R` with `tor_3(R) = 0`):
every `θ : NonUnitalAlgAut R (W2 R)` has row matrix of the form `\eqref{seisporseis}`. -/
theorem w2_oiverp (h3reg : ∀ r : R, 3 * r = 0 → r = 0) (θ : NonUnitalAlgAut R (W2 R)) :
    ∃ (l₁ x₃ x₄ : R) (l₂ s t : Rˣ), ((l₂⁻¹ : Rˣ) : R) = (t : R) ∧
      θ.rowMat (w2Basis R) = Matrix.of fun i j ↦
        if i = 0 then if j = 0 then (l₂ : R) * x₃ else if j = 2 then 2 * l₁ * x₃
          else if j = 3 then 3 * l₁ ^ 2 * x₃ * ((l₂⁻¹ : Rˣ) : R) else 0
        else if i = 1 then if j = 0 then l₁ else if j = 1 then (l₂ : R)
          else if j = 2 then l₁ ^ 2 * ((l₂⁻¹ : Rˣ) : R)
          else if j = 3 then l₁ ^ 3 * ((l₂⁻¹ : Rˣ) : R) ^ 2 else 0
        else if i = 2 then if j = 2 then x₃ else if j = 3 then x₄ else 0
        else if i = 3 then if j = 3 then (s : R) else 0
        else if i = 4 then if j = 4 then 1 else if j = 5 then -(l₁ * (t : R)) else 0
        else if j = 5 then (t : R) else 0 := by
  obtain ⟨r, t, h4, h5⟩ := w2Aut_e4_e5_eq h3reg θ; obtain ⟨s, h3⟩ := w2Aut_e3_eq_smul h3reg θ
  have hθ2_4 : θ (w2Basis R 2) * w2Basis R 3 = 0 := w2_smul_unit_eq_zero (c := s) <| by
    rw [← mul_smul_comm, ← h3, ← aut_map_mul,
      show w2Basis R 2 * w2Basis R 3 = 0 by apply w2_ext6 <;> simp, aut_map_zero]
  have hθ2_6 : θ (w2Basis R 2) * w2Basis R 5 = 0 := w2_smul_unit_eq_zero (c := t) <| by
    rw [← mul_smul_comm, ← h5, ← aut_map_mul,
      show w2Basis R 2 * w2Basis R 5 = 0 by apply w2_ext6 <;> simp, aut_map_zero]
  rcases Submodule.mem_span_insert.mp (w2_edrem h3reg hθ2_4 hθ2_6) with ⟨x₃, _, hv, hv_eq⟩
  rcases Submodule.mem_span_insert.mp hv with ⟨x₄, _, hw, hw_eq⟩
  rcases Submodule.mem_span_singleton.mp hw with ⟨x₆, hx₆⟩
  have hθ2 : θ (w2Basis R 2) = x₃ • w2Basis R 2 + x₄ • w2Basis R 3 + x₆ • w2Basis R 5 := by
    rw [hv_eq, hw_eq, ← hx₆, add_assoc]
  obtain ⟨⟨l₂, hl₂_eq, hl₂_inv, hθ1⟩, hr_eq, hℓ_prod⟩ := w2_euqelad h3reg
    (u := θ (w2Basis R 1)) (r := r) (t := (t : R))
    (by rw [← aut_map_mul, show w2Basis R 1 * w2Basis R 1 = 0 by apply w2_ext6 <;> simp,
      aut_map_zero]) (by rw [ell1_aut_invariant]; simp [w2CharpolyCoeff1])
    (by rw [← h4, ← aut_map_mul, show w2Basis R 1 * w2Basis R 4 = 0 by apply w2_ext6 <;> simp,
      aut_map_zero])
    (by rw [← mul_smul_comm, ← h5, ← aut_map_mul, show w2Basis R 1 * w2Basis R 5 = -w2Basis R 4
      by apply w2_ext6 <;> simp, aut_map_neg, h4])
  have h0_4 : (θ (w2Basis R 0)).toFun 4 = 0 := nine_reg h3reg <| by
    have h0 := ell1_aut_invariant θ (w2Basis R 0); simpa [w2CharpolyCoeff1] using h0
  have hℓ12 : w2CharpolyCoeff1 (θ (w2Basis R 1) * θ (w2Basis R 2)) = 0 := by
    rw [← aut_map_mul, show w2Basis R 1 * w2Basis R 2 = (2 : R) • w2Basis R 0 by
      apply w2_ext6 <;> simp, aut_map_smul, w2CharpolyCoeff1, W2.smul_toFun, h0_4]; ring
  rw [hθ2, hℓ_prod x₃ x₄ x₆] at hℓ12
  have hx₆0 : x₆ = 0 :=
    l₂.mul_left_eq_zero.mp (hl₂_eq ▸ nine_reg h3reg (by linear_combination -hℓ12))
  have hθ2' : θ (w2Basis R 2) = x₃ • w2Basis R 2 + x₄ • w2Basis R 3 := by simp [hθ2, hx₆0]
  have hθ0 : θ (w2Basis R 0) = -(θ (w2Basis R 2) * θ (w2Basis R 1)) := by
    rw [← aut_map_mul, show w2Basis R 2 * w2Basis R 1 = -w2Basis R 0 by apply w2_ext6 <;> simp,
      aut_map_neg, neg_neg]
  refine ⟨(θ (w2Basis R 1)).toFun 0, x₃, x₄, l₂, s, t, hl₂_inv, ?_⟩
  ext i j; rw [NonUnitalAlgAut.rowMat_apply, w2Basis_repr]; fin_cases i <;> dsimp
  · rw [hθ0, hθ2', hθ1]; fin_cases j <;> simp [hl₂_eq, hl₂_inv] <;> ring
  · rw [hθ1]; fin_cases j <;> simp [hl₂_eq, hl₂_inv]
  · rw [hθ2']; fin_cases j <;> simp
  · rw [h3]; fin_cases j <;> simp
  · rw [h4, hr_eq]; fin_cases j <;> simp
  · rw [h5]; fin_cases j <;> simp

end Structural

/-! ### 4. Explicit automorphisms $w(x,t)$, and `\label{Lemma}` -/

/-- The $6 \times 6$ automorphism matrix $w(x, t)$ of `\eqref{auttor3nul}`. -/
@[expose] def w2AutMat (R : Type*) [CommRing R] (x : R) (t : Rˣ) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 1 else if j = 2 then 2 * (t : R) * x
      else if j = 3 then 3 * (t : R) ^ 2 * x ^ 2 else 0
    else if i = 1 then if j = 0 then x else if j = 1 then ((t⁻¹ : Rˣ) : R)
      else if j = 2 then (t : R) * x ^ 2 else if j = 3 then (t : R) ^ 2 * x ^ 3 else 0
    else if i = 2 then if j = 2 then (t : R) else if j = 3 then 3 * (t : R) ^ 2 * x else 0
    else if i = 3 then if j = 3 then (t : R) ^ 2 else 0
    else if i = 4 then if j = 4 then 1 else if j = 5 then -((t : R) * x) else 0
    else if j = 5 then (t : R) else 0

theorem w2AutMat_apply (R : Type*) [CommRing R] (x : R) (t : Rˣ) (i j : Fin 6) :
    w2AutMat R x t i j =
      if i = 0 then if j = 0 then 1 else if j = 2 then 2 * (t : R) * x
        else if j = 3 then 3 * (t : R) ^ 2 * x ^ 2 else 0
      else if i = 1 then if j = 0 then x else if j = 1 then ((t⁻¹ : Rˣ) : R)
        else if j = 2 then (t : R) * x ^ 2 else if j = 3 then (t : R) ^ 2 * x ^ 3 else 0
      else if i = 2 then if j = 2 then (t : R) else if j = 3 then 3 * (t : R) ^ 2 * x else 0
      else if i = 3 then if j = 3 then (t : R) ^ 2 else 0
      else if i = 4 then if j = 4 then 1 else if j = 5 then -((t : R) * x) else 0
      else if j = 5 then (t : R) else 0 := (rfl)

@[simp] theorem w2AutMat_one (R : Type*) [CommRing R] : w2AutMat R 0 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [w2AutMat]

/-- Matrix multiplication group law `\eqref{grouplaws}`:
$w(x, t) w(x', t') = w(x + x'/t, t t')$. -/
theorem w2AutMat_mul {R : Type*} [CommRing R] (x x' : R) (t t' : Rˣ) :
    w2AutMat R x t * w2AutMat R x' t' = w2AutMat R (x + x' * ((t⁻¹ : Rˣ) : R)) (t * t') := by
  have ht : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := Units.mul_inv t
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [w2AutMat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_six, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte,
      Units.val_mul, _root_.mul_inv_rev]
  all_goals (try (ring; done))
  · linear_combination -2 * (t' : R) * x' * ht
  · linear_combination -6 * (t : R) * (t' : R) ^ 2 * x * x' * ht -
      3 * (t' : R) ^ 2 * x' ^ 2 * (1 + (t : R) * ((t⁻¹ : Rˣ) : R)) * ht
  · linear_combination -((t' : R) * x' * (2 * x + x' * ((t⁻¹ : Rˣ) : R))) * ht
  · linear_combination -((t' : R) ^ 2 * x' * ((t : R) * ((t⁻¹ : Rˣ) : R) ^ 2 * x' ^ 2 +
      3 * (t : R) * ((t⁻¹ : Rˣ) : R) * x * x' + 3 * (t : R) * x ^ 2 +
      ((t⁻¹ : Rˣ) : R) * x' ^ 2 + 3 * x * x')) * ht
  · linear_combination -3 * (t : R) * (t' : R) ^ 2 * x' * ht
  · linear_combination (t' : R) * x' * ht

theorem w2AutMat_mul_inv {R : Type*} [CommRing R] (x : R) (t : Rˣ) :
    w2AutMat R x t * w2AutMat R (-((t : R) * x)) t⁻¹ = 1 := by
  rw [w2AutMat_mul, mul_inv_cancel,
    show x + -((t : R) * x) * ((t⁻¹ : Rˣ) : R) = 0 by linear_combination -x * Units.mul_inv t,
    w2AutMat_one]

theorem w2AutMat_inv_mul {R : Type*} [CommRing R] (x : R) (t : Rˣ) :
    w2AutMat R (-((t : R) * x)) t⁻¹ * w2AutMat R x t = 1 := by
  rw [w2AutMat_mul, inv_mul_cancel,
    show -((t : R) * x) + x * ((((t⁻¹)⁻¹ : Rˣ)) : R) = 0 by simp; ring, w2AutMat_one]

/-- The automorphism `w2Aut R x t : NonUnitalAlgAut R (W2 R)` whose row matrix is `w(x, t)`,
valid over any commutative ring `R`. -/
noncomputable def w2Aut (R : Type*) [CommRing R] (x : R) (t : Rˣ) : NonUnitalAlgAut R (W2 R) :=
  w2AutOfRowMat (w2AutMat R x t) (w2AutMat R (-((t : R) * x)) t⁻¹)
    (w2AutMat_mul_inv x t) (w2AutMat_inv_mul x t) (fun a b ↦ by
      have ht : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := Units.mul_inv t
      apply w2_ext6 <;> simp only [w2AutMat, Matrix.of_apply, w2RowLin_toFun, W2.mul_toFun_zero,
        W2.mul_toFun_one, W2.mul_toFun_two, W2.mul_toFun_three, W2.mul_toFun_four,
        W2.mul_toFun_five, Fin.sum_univ_six, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte,
        mul_zero, add_zero, zero_add]
      all_goals (try (ring; done))
      · linear_combination (2 * a.toFun 0 * b.toFun 1 * x - 4 * a.toFun 1 * b.toFun 0 * x -
          a.toFun 1 * b.toFun 1 * x ^ 2 - 2 * a.toFun 1 * b.toFun 2 + a.toFun 2 * b.toFun 1 +
          a.toFun 4 * b.toFun 1 * x - a.toFun 5 * b.toFun 1) * ht
      · linear_combination (-(a.toFun 1 * (t : R) * (3 * b.toFun 0 * x ^ 2 +
          b.toFun 1 * x ^ 3 + 3 * b.toFun 2 * x + b.toFun 3))) * ht
      · linear_combination (-(a.toFun 1 * (b.toFun 4 * x - b.toFun 5))) * ht)

@[simp] theorem w2Aut_rowMat {R : Type*} [CommRing R] (x : R) (t : Rˣ) :
    (w2Aut R x t).rowMat (w2Basis R) = w2AutMat R x t := w2AutOfRowMat_rowMat _ _ _ _ _
@[simp] theorem w2Aut_toFun {R : Type*} [CommRing R] (x : R) (t : Rˣ) (a : W2 R) (k : Fin 6) :
    (w2Aut R x t a).toFun k = ∑ i : Fin 6, a.toFun i * w2AutMat R x t i k := (rfl)
theorem w2Aut_one (R : Type*) [CommRing R] : w2Aut R 0 1 = 1 :=
  NonUnitalAlgAut.rowMat_inj (w2Basis R) (by rw [w2Aut_rowMat, w2AutMat_one,
    NonUnitalAlgAut.rowMat_one])
theorem w2Aut_mul {R : Type*} [CommRing R] (x x' : R) (t t' : Rˣ) :
    w2Aut R x t * w2Aut R x' t' = w2Aut R (x' + x * ((t'⁻¹ : Rˣ) : R)) (t * t') :=
  NonUnitalAlgAut.rowMat_inj (w2Basis R) (by
    rw [NonUnitalAlgAut.rowMat_mul, w2Aut_rowMat, w2Aut_rowMat, w2Aut_rowMat, w2AutMat_mul,
      mul_comm t' t])
theorem w2Aut_inv {R : Type*} [CommRing R] (x : R) (t : Rˣ) :
    (w2Aut R x t)⁻¹ = w2Aut R (-((t : R) * x)) t⁻¹ :=
  inv_eq_of_mul_eq_one_left (by
    rw [w2Aut_mul, mul_comm t⁻¹ t, mul_inv_cancel,
      show x + -((t : R) * x) * ((t⁻¹ : Rˣ) : R) = 0 by linear_combination -x * Units.mul_inv t,
      w2Aut_one])

/-- Under `tor_3(R) = 0`, every `φ : NonUnitalAlgAut R (W2 R)` has row matrix `w2AutMat R x t`
for a unique `(x, t) : R × Rˣ`. -/
theorem w2Aut_rowMat_eq_w2AutMat {R : Type*} [CommRing R] (h3reg : ∀ r : R, 3 * r = 0 → r = 0)
    (φ : NonUnitalAlgAut R (W2 R)) :
    ∃! p : R × Rˣ, φ.rowMat (w2Basis R) = w2AutMat R p.1 p.2 := by
  obtain ⟨l₁, x₃, x₄, l₂, s, t, hl₂_inv, hmat⟩ := w2_oiverp h3reg φ
  have hc35 := congrArg (·.toFun 5) (by rw [← aut_map_mul, show w2Basis R 2 * w2Basis R 4 =
    w2Basis R 5 by apply w2_ext6 <;> simp] : φ (w2Basis R 2) * φ (w2Basis R 4) = φ (w2Basis R 5))
  have hc52 := congrArg (·.toFun 3) (by rw [← aut_map_mul, show w2Basis R 5 * w2Basis R 2 =
    (3 : R) • w2Basis R 3 by apply w2_ext6 <;> simp, aut_map_smul] :
    φ (w2Basis R 5) * φ (w2Basis R 2) = (3 : R) • φ (w2Basis R 3))
  have hc42 := congrArg (·.toFun 3) (by rw [← aut_map_mul, show w2Basis R 4 * w2Basis R 2 =
    -w2Basis R 2 by apply w2_ext6 <;> simp, aut_map_neg] :
    φ (w2Basis R 4) * φ (w2Basis R 2) = -φ (w2Basis R 2))
  simp only [W2.mul_toFun_five, W2.mul_toFun_three, W2.smul_toFun, W2.neg_toFun, w2RowMat_coord,
    hmat, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, sub_zero,
    zero_add, mul_one] at hc35 hc52 hc42
  have hx₃ : x₃ = (t : R) := by linear_combination hc35
  have hs_eq : (s : R) = (t : R) ^ 2 := by
    rw [hx₃] at hc52; exact sub_eq_zero.mp (h3reg _ (by rw [mul_sub, sq]; linear_combination -hc52))
  have hx₄ : x₄ = 3 * (t : R) ^ 2 * l₁ := by rw [hx₃] at hc42; linear_combination hc42
  have hl₂_eq : (l₂ : R) = ((t⁻¹ : Rˣ) : R) := by
    calc (l₂ : R) = (l₂ : R) * ((t : R) * ((t⁻¹ : Rˣ) : R)) := by rw [Units.mul_inv, mul_one]
      _ = ((l₂ : R) * ((l₂⁻¹ : Rˣ) : R)) * ((t⁻¹ : Rˣ) : R) := by rw [hl₂_inv, mul_assoc]
      _ = ((t⁻¹ : Rˣ) : R) := by rw [Units.mul_inv, one_mul]
  refine ⟨⟨l₁, t⟩, ?_, fun ⟨x', t'⟩ h' ↦ Prod.ext
    (by have h10 := congrFun (congrFun h' 1) 0; rw [hmat] at h10; simpa [w2AutMat] using h10.symm)
    (Units.ext (by
      have h55 := congrFun (congrFun h' 5) 5; rw [hmat] at h55; simpa [w2AutMat] using h55.symm))⟩
  rw [hmat]; ext i j
  fin_cases i <;> fin_cases j <;> simp [w2AutMat, hx₃, hx₄, hs_eq, hl₂_inv, hl₂_eq] <;> ring

private noncomputable def w2ToS2Mat {R : Type*} [CommRing R] (φ : NonUnitalAlgAut R (W2 R)) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ φ.rowMat (w2Basis R) (Fin.castAdd 2 i) (Fin.castAdd 2 j)
private lemma s2ToW2_toFun_four {R : Type*} [CommRing R] (y : S2 R) :
    (s2ToW2 R y).toFun 4 = 0 := by
  rw [s2_eq_sum_basis y, map_sum]
  simp only [map_smul, s2ToW2_basis, Fin.sum_univ_four, W2.add_toFun, W2.smul_toFun,
    w2Basis_toFun]
  simp
private lemma s2ToW2_toFun_five {R : Type*} [CommRing R] (y : S2 R) :
    (s2ToW2 R y).toFun 5 = 0 := by
  rw [s2_eq_sum_basis y, map_sum]
  simp only [map_smul, s2ToW2_basis, Fin.sum_univ_four, W2.add_toFun, W2.smul_toFun,
    w2Basis_toFun]
  simp
private lemma s2ToW2_s2RowLin_w2ToS2Mat {R : Type*} [CommRing R]
    (h3reg : ∀ r : R, 3 * r = 0 → r = 0) (ψ : NonUnitalAlgAut R (W2 R)) (y : S2 R) :
    ψ (s2ToW2 R y) = s2ToW2 R (s2RowLin (w2ToS2Mat ψ) y) := by
  obtain ⟨⟨x, t⟩, hmat, _⟩ := w2Aut_rowMat_eq_w2AutMat h3reg ψ
  rw [s2_eq_sum_basis y, ← NonUnitalAlgAut.coe_toEquiv ψ, map_sum (s2ToW2 R), map_sum ψ.toEquiv,
    map_sum (s2RowLin (w2ToS2Mat ψ)), map_sum (s2ToW2 R)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [NonUnitalAlgAut.coe_toEquiv, map_smul, s2ToW2_basis]; congr 1; ext k
  rw [w2RowMat_coord]; fin_cases k
  · exact (s2RowLin_s2Basis_toFun (w2ToS2Mat ψ) i 0).symm
  · exact (s2RowLin_s2Basis_toFun (w2ToS2Mat ψ) i 1).symm
  · exact (s2RowLin_s2Basis_toFun (w2ToS2Mat ψ) i 2).symm
  · exact (s2RowLin_s2Basis_toFun (w2ToS2Mat ψ) i 3).symm
  · dsimp; rw [hmat, s2ToW2_toFun_four]; fin_cases i <;> simp [w2AutMat]
  · dsimp; rw [hmat, s2ToW2_toFun_five]; fin_cases i <;> simp [w2AutMat]

/-- Under `tor_3(R) = 0`, restriction along `s2ToW2 R` gives a group homomorphism
`NonUnitalAlgAut R (W2 R) →* NonUnitalAlgAut R (S2 R)`. -/
noncomputable def w2AutRestrictToS2 {R : Type*} [CommRing R] (h3reg : ∀ r : R, 3 * r = 0 → r = 0) :
    NonUnitalAlgAut R (W2 R) →* NonUnitalAlgAut R (S2 R) where
  toFun θ :=
    let hmap := s2ToW2_s2RowLin_w2ToS2Mat h3reg
    ⟨{ toFun := s2RowLin (w2ToS2Mat θ), invFun := s2RowLin (w2ToS2Mat θ⁻¹)
       left_inv := fun y ↦ s2ToW2_inj R (by rw [← hmap θ⁻¹ _, ← hmap θ _, θ.inv_apply_apply])
       right_inv := fun y ↦ s2ToW2_inj R (by rw [← hmap θ _, ← hmap θ⁻¹ _, θ.apply_inv_apply])
       map_add' := (s2RowLin _).map_add, map_smul' := (s2RowLin _).map_smul
       map_mul' := fun y₁ y₂ ↦ s2ToW2_inj R (by
         rw [map_mul (s2ToW2 R), ← hmap θ y₁, ← hmap θ y₂, ← aut_map_mul,
           ← map_mul (s2ToW2 R), hmap θ]) }⟩
  map_one' := NonUnitalAlgAut.ext (NonUnitalAlgEquiv.ext fun y ↦ s2ToW2_inj R (by
    change s2ToW2 R (s2RowLin (w2ToS2Mat 1) y) = s2ToW2 R y
    rw [← s2ToW2_s2RowLin_w2ToS2Mat h3reg 1 y]; simp))
  map_mul' θ₁ θ₂ := NonUnitalAlgAut.ext (NonUnitalAlgEquiv.ext fun y ↦ s2ToW2_inj R (by
    change s2ToW2 R (s2RowLin (w2ToS2Mat (θ₁ * θ₂)) y) =
      s2ToW2 R (s2RowLin (w2ToS2Mat θ₁) (s2RowLin (w2ToS2Mat θ₂) y))
    rw [← s2ToW2_s2RowLin_w2ToS2Mat h3reg, ← s2ToW2_s2RowLin_w2ToS2Mat h3reg,
      ← s2ToW2_s2RowLin_w2ToS2Mat h3reg]; rfl))

theorem w2AutRestrictToS2_rowMat {R : Type*} [CommRing R] (h3reg : ∀ r : R, 3 * r = 0 → r = 0)
    (θ : NonUnitalAlgAut R (W2 R)) (i j : Fin 4) :
    (w2AutRestrictToS2 h3reg θ).rowMat (s2Basis R) i j =
      θ.rowMat (w2Basis R) (Fin.castAdd 2 i) (Fin.castAdd 2 j) := by
  rw [NonUnitalAlgAut.rowMat_apply, s2Basis_repr]
  change (s2RowLin (w2ToS2Mat θ) (s2Basis R i)).toFun j = _
  rw [s2RowLin_s2Basis_toFun, w2ToS2Mat, Matrix.of_apply]

@[simp] theorem s2ToW2_w2AutRestrictToS2 {R : Type*} [CommRing R]
    (h3reg : ∀ r : R, 3 * r = 0 → r = 0) (θ : NonUnitalAlgAut R (W2 R)) (y : S2 R) :
    s2ToW2 R (w2AutRestrictToS2 h3reg θ y) = θ (s2ToW2 R y) :=
  (s2ToW2_s2RowLin_w2ToS2Mat h3reg θ y).symm

/-- Proposition `\label{algomayor}`: when $\frac{1}{3} \in R$ and either $\frac{1}{2} \in R$ or
$2R = 0$, restriction $\theta \mapsto \theta|_{S_2(R)}$ gives a group isomorphism
`NonUnitalAlgAut R (W2 R) ≃* NonUnitalAlgAut R (S2 R)`. -/
noncomputable def w2AutEquivS2Aut (R : Type*) [CommRing R] (h3 : IsUnit (3 : R))
    (h2 : IsUnit (2 : R) ∨ (2 : R) = 0) : NonUnitalAlgAut R (W2 R) ≃* NonUnitalAlgAut R (S2 R) :=
  MulEquiv.ofBijective (w2AutRestrictToS2 (fun _ hr ↦ h3.mul_right_eq_zero.mp hr)) (by
    let h3reg : ∀ r : R, 3 * r = 0 → r = 0 := fun _ hr ↦ h3.mul_right_eq_zero.mp hr
    constructor
    · intro θ₁ θ₂ h
      obtain ⟨⟨x₁, t₁⟩, hm1, _⟩ := w2Aut_rowMat_eq_w2AutMat h3reg θ₁
      obtain ⟨⟨x₂, t₂⟩, hm2, _⟩ := w2Aut_rowMat_eq_w2AutMat h3reg θ₂
      have hx : x₁ = x₂ := by
        have h10 := congrFun (congrFun (congrArg (NonUnitalAlgAut.rowMat (s2Basis R)) h) 1) 0
        rw [w2AutRestrictToS2_rowMat, w2AutRestrictToS2_rowMat, hm1, hm2] at h10
        simpa [w2AutMat] using h10
      have ht : t₁ = t₂ := Units.ext <| by
        have h22 := congrFun (congrFun (congrArg (NonUnitalAlgAut.rowMat (s2Basis R)) h) 2) 2
        rw [w2AutRestrictToS2_rowMat, w2AutRestrictToS2_rowMat, hm1, hm2] at h22
        simpa [w2AutMat] using h22
      exact NonUnitalAlgAut.rowMat_inj (w2Basis R) (by rw [hm1, hm2, hx, ht])
    · intro f; rcases h2 with h2u | h2z
      · let _ := h2u.invertible; let _ := h3.invertible
        obtain ⟨⟨l, m⟩, hmat, _⟩ := s2Aut_rowMat_eq_s2AutMatA f
        refine ⟨w2Aut R (m * (l : R) * ⅟(2 : R)) l⁻¹, NonUnitalAlgAut.rowMat_inj (s2Basis R) ?_⟩
        have hlt : (l : R) * ((l⁻¹ : Rˣ) : R) = 1 := Units.mul_inv l
        have h2i : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
        ext i j; rw [w2AutRestrictToS2_rowMat, w2Aut_rowMat, hmat]
        fin_cases i <;> fin_cases j <;>
          simp only [w2AutMat, Matrix.of_apply, Fin.reduceCastAdd, Fin.zero_eta, Fin.mk_one,
            Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, s2AutMatA_apply,
            inv_inv]
        all_goals (try (ring; done))
        · linear_combination m * ((l⁻¹ : Rˣ) : R) * (l : R) * h2i + m * hlt
        · linear_combination 3 * m ^ 2 * ⅟(2 : R) ^ 2 * (1 + (l : R) * ((l⁻¹ : Rˣ) : R)) * hlt
        · linear_combination (l : R) * ⅟(2 : R) ^ 2 * m ^ 2 * hlt
        · linear_combination (l : R) * ⅟(2 : R) ^ 3 * m ^ 3 *
            (1 + (l : R) * ((l⁻¹ : Rˣ) : R)) * hlt
        · linear_combination 3 * ((l⁻¹ : Rˣ) : R) * ⅟(2 : R) * m * hlt
      · obtain ⟨⟨l, m⟩, hmat, _⟩ := s2Aut_rowMat_eq_s2AutMatB h2z f
        refine ⟨w2Aut R m l⁻¹, NonUnitalAlgAut.rowMat_inj (s2Basis R) ?_⟩
        ext i j; rw [w2AutRestrictToS2_rowMat, w2Aut_rowMat, hmat]
        fin_cases i <;> fin_cases j <;>
          simp only [w2AutMat, Matrix.of_apply, Fin.reduceCastAdd, Fin.zero_eta, Fin.mk_one,
            Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, s2AutMatB_apply,
            inv_inv, h2z, zero_mul]
        all_goals (try (ring; done))
        · linear_combination ((l⁻¹ : Rˣ) : R) ^ 2 * m ^ 2 * h2z
        · linear_combination ((l⁻¹ : Rˣ) : R) ^ 2 * m * h2z)

@[simp] theorem w2AutEquivS2Aut_apply {R : Type*} [CommRing R] (h3 : IsUnit (3 : R))
    (h2 : IsUnit (2 : R) ∨ (2 : R) = 0) (θ : NonUnitalAlgAut R (W2 R)) :
    w2AutEquivS2Aut R h3 h2 θ =
      w2AutRestrictToS2 (fun _ hr ↦ h3.mul_right_eq_zero.mp hr) θ :=
  MulEquiv.ofBijective_apply _ _ θ

private noncomputable def w2AutUnit55 {R : Type*} [CommRing R]
    (h3reg : ∀ r : R, 3 * r = 0 → r = 0) (φ : NonUnitalAlgAut R (W2 R)) : Rˣ :=
  ⟨φ.rowMat (w2Basis R) 5 5, φ.rowMat (w2Basis R) 1 1,
    by obtain ⟨⟨_, _⟩, h, _⟩ := w2Aut_rowMat_eq_w2AutMat h3reg φ; rw [h]; simp [w2AutMat,
      Units.mul_inv],
    by obtain ⟨⟨_, _⟩, h, _⟩ := w2Aut_rowMat_eq_w2AutMat h3reg φ; rw [h]; simp [w2AutMat,
      Units.inv_mul]⟩
private lemma w2AutUnit55_of_eq {R : Type*} [CommRing R] (h3reg : ∀ r : R, 3 * r = 0 → r = 0)
    {φ : NonUnitalAlgAut R (W2 R)} {x : R} {t : Rˣ}
    (hmat : φ.rowMat (w2Basis R) = w2AutMat R x t) : w2AutUnit55 h3reg φ = t :=
  Units.ext (by change φ.rowMat (w2Basis R) 5 5 = (t : R); rw [hmat]; simp [w2AutMat])

/-- Under `tor_3(R) = 0`, `NonUnitalAlgAut R (W2 R) ≃* aff2Subgroup R` via
$w(x, t) \mapsto \begin{pmatrix} 1 & x \\ 0 & t^{-1} \end{pmatrix}$. -/
noncomputable def w2AutEquivAff2 (R : Type*) [CommRing R] (h3reg : ∀ r : R, 3 * r = 0 → r = 0) :
    NonUnitalAlgAut R (W2 R) ≃* aff2Subgroup R where
  toFun φ := aff2Mk (φ.rowMat (w2Basis R) 1 0) (w2AutUnit55 h3reg φ)⁻¹
  invFun h := w2Aut R ((h.1 : Matrix (Fin 2) (Fin 2) R) 0 1) (aff2DiagUnit h)⁻¹
  left_inv φ := by
    obtain ⟨⟨x, t⟩, hmat, _⟩ := w2Aut_rowMat_eq_w2AutMat h3reg φ
    apply NonUnitalAlgAut.rowMat_inj (w2Basis R); dsimp only
    rw [w2Aut_rowMat, aff2DiagUnit_aff2Mk, inv_inv, w2AutUnit55_of_eq h3reg hmat, aff2Mk_coe_01,
      hmat]; simp [w2AutMat]
  right_inv h := by
    rcases eq_aff2Mk h with ⟨x, u, rfl⟩; apply Subtype.ext; apply Units.ext; dsimp only
    rw [aff2DiagUnit_aff2Mk, aff2Mk_coe_01, w2AutUnit55_of_eq h3reg (w2Aut_rowMat x u⁻¹), inv_inv]
    rw [w2Aut_rowMat]; simp [w2AutMat]
  map_mul' φ ψ := by
    obtain ⟨⟨x₁, t₁⟩, h₁, _⟩ := w2Aut_rowMat_eq_w2AutMat h3reg φ
    obtain ⟨⟨x₂, t₂⟩, h₂, _⟩ := w2Aut_rowMat_eq_w2AutMat h3reg ψ
    have h12 : (φ * ψ).rowMat (w2Basis R) = w2AutMat R (x₂ + x₁ * ((t₂⁻¹ : Rˣ) : R)) (t₁ * t₂) :=
      by rw [NonUnitalAlgAut.rowMat_mul, h₁, h₂, w2AutMat_mul, mul_comm t₂ t₁]
    change aff2Mk _ (w2AutUnit55 h3reg (φ * ψ))⁻¹ =
      aff2Mk _ (w2AutUnit55 h3reg φ)⁻¹ * aff2Mk _ (w2AutUnit55 h3reg ψ)⁻¹
    rw [aff2Mk_mul, w2AutUnit55_of_eq h3reg h₁, w2AutUnit55_of_eq h3reg h₂,
      w2AutUnit55_of_eq h3reg h12, _root_.mul_inv_rev, mul_comm t₂⁻¹ t₁⁻¹]
    congr 1; rw [h12, h₁, h₂]; simp [w2AutMat]

@[simp] theorem w2AutEquivAff2_symm_apply {R : Type*} [CommRing R]
    (h3reg : ∀ r : R, 3 * r = 0 → r = 0) (x : R) (t : Rˣ) :
    (w2AutEquivAff2 R h3reg).symm (aff2Mk x t) = w2Aut R x t⁻¹ := by
  dsimp only [w2AutEquivAff2]; simp

@[simp] theorem w2AutEquivAff2_w2Aut {R : Type*} [CommRing R] (h3reg : ∀ r : R, 3 * r = 0 → r = 0)
    (x : R) (t : Rˣ) : w2AutEquivAff2 R h3reg (w2Aut R x t) = aff2Mk x t⁻¹ := by
  apply (w2AutEquivAff2 R h3reg).symm.injective
  rw [MulEquiv.symm_apply_apply, w2AutEquivAff2_symm_apply, inv_inv]

@[simp] theorem w2AutEquivAff2_coe_apply {R : Type*} [CommRing R]
    (h3reg : ∀ r : R, 3 * r = 0 → r = 0) (φ : NonUnitalAlgAut R (W2 R)) (i j : Fin 2) :
    (((w2AutEquivAff2 R h3reg φ : aff2Subgroup R) : GL (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) i j =
      if i = 0 then if j = 0 then 1 else φ.rowMat (w2Basis R) 1 0
      else if j = 0 then 0 else φ.rowMat (w2Basis R) 1 1 := by
  obtain ⟨⟨x, t⟩, hmat, _⟩ := w2Aut_rowMat_eq_w2AutMat h3reg φ
  have hφ : φ = w2Aut R x t := NonUnitalAlgAut.rowMat_inj (w2Basis R) (by rw [w2Aut_rowMat, hmat])
  rw [hφ, w2AutEquivAff2_w2Aut, w2Aut_rowMat]; fin_cases i <;> fin_cases j <;> simp [w2AutMat]

/-- Coordinatewise pushforward of `W2 R` along a commutative ring homomorphism `α : R →+* S`. -/
def w2RingMap {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S) : W2 R →ₙ+* W2 S where
  toFun x := ⟨fun i ↦ α (x.toFun i)⟩; map_zero' := by ext i; simp
  map_add' _ _ := by ext i; simp
  map_mul' _ _ := by ext i; fin_cases i <;> simp [map_sub, map_add, map_neg, map_mul, map_ofNat]

@[simp] theorem w2RingMap_toFun {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S) (x : W2 R)
    (i : Fin 6) : (w2RingMap α x).toFun i = α (x.toFun i) := (rfl)
theorem w2RingMap_w2Basis {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S) (i : Fin 6) :
    w2RingMap α (w2Basis R i) = w2Basis S i := by ext j; fin_cases i <;> fin_cases j <;> simp

private lemma w2AutMap_comm {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S)
    (φ : NonUnitalAlgAut R (W2 R)) (u : W2 R) :
    w2RingMap α (φ u) = w2RowLin ((φ.rowMat (w2Basis R)).map α) (w2RingMap α u) := by
  ext k
  have hu : φ u = ∑ i : Fin 6, u.toFun i • φ (w2Basis R i) := by
    conv_lhs => rw [w2_eq_sum_basis u, ← NonUnitalAlgAut.coe_toEquiv φ]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ aut_map_smul φ _ _
  have hsum : ∀ f : Fin 6 → W2 R, (∑ i : Fin 6, f i).toFun k = ∑ i : Fin 6, (f i).toFun k :=
    fun f ↦ by simp [Fin.sum_univ_six]
  rw [w2RingMap_toFun, hu, hsum, map_sum, w2RowLin_toFun]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [W2.smul_toFun, w2RingMap_toFun, map_mul, Matrix.map_apply,
      NonUnitalAlgAut.rowMat_apply, w2Basis_repr]

private noncomputable def w2AutMapFun {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S)
    (φ : NonUnitalAlgAut R (W2 R)) : NonUnitalAlgAut S (W2 S) :=
  w2AutOfRowMat ((φ.rowMat (w2Basis R)).map α) ((φ⁻¹.rowMat (w2Basis R)).map α)
    (by rw [← Matrix.map_mul, φ.rowMat_mul_inv (w2Basis R),
      Matrix.map_one α (map_zero α) (map_one α)])
    (by rw [← Matrix.map_mul, φ.rowMat_inv_mul (w2Basis R),
      Matrix.map_one α (map_zero α) (map_one α)])
    (fun x y ↦ by
      conv_lhs => rw [w2_eq_sum_basis x, w2_eq_sum_basis y]
      conv_rhs => rw [w2_eq_sum_basis x, w2_eq_sum_basis y]
      simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 2
      rw [← w2RingMap_w2Basis α i, ← w2RingMap_w2Basis α j, ← map_mul (w2RingMap α),
        ← w2AutMap_comm α φ (w2Basis R i * w2Basis R j), ← w2AutMap_comm α φ (w2Basis R i),
        ← w2AutMap_comm α φ (w2Basis R j), aut_map_mul, map_mul (w2RingMap α)])

/-- Base-change group homomorphism `NonUnitalAlgAut R (W2 R) →* NonUnitalAlgAut S (W2 S)`
induced by a ring homomorphism `α : R →+* S`. -/
noncomputable def w2AutMap {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S) :
    NonUnitalAlgAut R (W2 R) →* NonUnitalAlgAut S (W2 S) where
  toFun := w2AutMapFun α
  map_one' := NonUnitalAlgAut.rowMat_inj (w2Basis S) (by
    rw [w2AutMapFun, w2AutOfRowMat_rowMat, NonUnitalAlgAut.rowMat_one, NonUnitalAlgAut.rowMat_one,
      Matrix.map_one α (map_zero α) (map_one α)])
  map_mul' φ ψ := NonUnitalAlgAut.rowMat_inj (w2Basis S) (by
    rw [NonUnitalAlgAut.rowMat_mul (w2Basis S)]
    simp only [w2AutMapFun, w2AutOfRowMat_rowMat, NonUnitalAlgAut.rowMat_mul, Matrix.map_mul])

@[simp] theorem w2AutMap_rowMat {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S)
    (φ : NonUnitalAlgAut R (W2 R)) :
    (w2AutMap α φ).rowMat (w2Basis S) = (φ.rowMat (w2Basis R)).map α := by
  change (w2AutMapFun α φ).rowMat (w2Basis S) = _; exact w2AutOfRowMat_rowMat _ _ _ _ _

open CategoryTheory in
/-- The automorphism group functor $\mathbf{aut}(W_2) : \mathbf{Alg}_F \to \mathbf{Grp}$
sending an `F`-algebra `R` to `NonUnitalAlgAut R (W2 R)`. -/
noncomputable def autFunctorW2.{v, u} (F : Type u) [Field F] : CommAlgCat.{v} F ⥤ GrpCat.{v} where
  obj R := GrpCat.of (NonUnitalAlgAut R (W2 R))
  map α := GrpCat.ofHom (w2AutMap α.hom.toRingHom)
  map_id R := by apply GrpCat.ext; intro φ; apply NonUnitalAlgAut.rowMat_inj (w2Basis R); simp
  map_comp α β := by
    apply GrpCat.ext; intro φ; apply NonUnitalAlgAut.rowMat_inj (w2Basis _); simp [Matrix.map_map]

open CategoryTheory in
/-- Theorem `\label{Lemma}`: for a field `F` with `(3 : F) ≠ 0`, there is an isomorphism of
group schemes $\mathbf{aut}(W_2) \cong \mathbf{Aff}_2$. -/
noncomputable def autFunctorW2IsoAff2.{v, u} (F : Type u) [Field F] (h3 : (3 : F) ≠ 0) :
    autFunctorW2.{v, u} F ≅ aff2Functor.{v, u} F :=
  have h3reg : ∀ (T : CommAlgCat.{v} F) (r : T), 3 * r = 0 → r = 0 := fun T r hr ↦
    (by simpa only [map_ofNat] using
      IsUnit.map (algebraMap F T) (IsUnit.mk0 _ h3) : IsUnit (3 : T)).mul_right_eq_zero.mp hr
  NatIso.ofComponents (fun R ↦ (w2AutEquivAff2 R (h3reg R)).toGrpIso) (fun {R S} α ↦ by
    apply GrpCat.ext; intro (φ : NonUnitalAlgAut R (W2 R)); apply Subtype.ext; apply Units.ext
    ext i j; change (((w2AutEquivAff2 S (h3reg S) (w2AutMap α.hom.toRingHom φ)).1 :
      Matrix (Fin 2) (Fin 2) S) i j) =
      α.hom (((w2AutEquivAff2 R (h3reg R) φ).1 : Matrix (Fin 2) (Fin 2) R) i j)
    fin_cases i <;> fin_cases j <;> simp [-NonUnitalAlgAut.rowMat_apply, w2AutMap_rowMat])

/-- Non-vacuity check over `ℚ`: `NonUnitalAlgAut ℚ (W2 ℚ)` is non-abelian. -/
theorem w2Aut_nonabelian_rat : ∃ φ ψ : NonUnitalAlgAut ℚ (W2 ℚ), φ * ψ ≠ ψ * φ := by
  let u2 : ℚˣ := ⟨2, 2⁻¹, by norm_num, by norm_num⟩
  refine ⟨w2Aut ℚ 1 1, w2Aut ℚ 0 u2, fun h ↦ ?_⟩
  have h10 := congrFun (congrFun (congrArg (fun ξ : NonUnitalAlgAut ℚ (W2 ℚ) ↦
    ξ.rowMat (w2Basis ℚ)) h) 1) 0
  rw [NonUnitalAlgAut.rowMat_mul, NonUnitalAlgAut.rowMat_mul, w2Aut_rowMat, w2Aut_rowMat,
    w2AutMat_mul, w2AutMat_mul] at h10
  simp only [w2AutMat, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
    Units.val_inv_eq_inv_val, Units.val_one, inv_one, mul_one, add_zero, zero_add, u2] at h10
  norm_num at h10

/-- Non-vacuity check over `ZMod 2`: `w2Aut (ZMod 2) 1 1` is a nontrivial involution. -/
theorem w2Aut_involution_zmod2 :
    ∃ φ : NonUnitalAlgAut (ZMod 2) (W2 (ZMod 2)), φ ≠ 1 ∧ φ * φ = 1 := by
  refine ⟨w2Aut (ZMod 2) 1 1, fun h ↦ ?_, ?_⟩
  · have h10 := congrFun (congrFun (congrArg (fun ξ : NonUnitalAlgAut (ZMod 2) (W2 (ZMod 2)) ↦
      ξ.rowMat (w2Basis (ZMod 2))) h) 1) 0
    rw [w2Aut_rowMat, NonUnitalAlgAut.rowMat_one] at h10; revert h10; decide
  · rw [w2Aut_mul]; convert w2Aut_one (ZMod 2) using 2 <;> decide

end Papers.arxiv_2301_00388
