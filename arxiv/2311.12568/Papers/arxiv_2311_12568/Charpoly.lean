module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec J.A. Schiavoni Piazza, David Meadon,
   Stefano Serra-Capizzano, "The $\beta$ Maps: Strong Clustering and Distribution Results on the
   Complex Unit Circle", arXiv:2311.12568, https://arxiv.org/abs/2311.12568. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.Norm
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2311_12568.Defs

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Characteristic Polynomials and Reciprocal Polynomials of $B_n$

This module formalizes under standard Lean axioms the characteristic-polynomial computation,
growth bounds, invertibility, and reciprocal polynomial identities from Section 4 of *The $\beta$
Maps: Strong Clustering and Distribution Results on the Complex Unit Circle*:

- **Auxiliary determinant**: the bidiagonal-minus-rank-one matrix `auxMatrix`, its Toeplitz
  identification `auxMatrix_eq_toeplitzGen_sub`, and exact determinant `det_auxMatrix` equal to
  `(-1) ^ n * ∑ i ∈ Finset.range (n + 1), t ^ i`.
- **Characteristic polynomial of $B_n$**: `qPoly`, `rPoly`, `charPolyBeta`, the exact identity
  `charpoly_betaMatrix` for arbitrary complex $\beta \in \mathbb{C}$, monicity, degree, constant
  coefficient, polynomial growth bounds `l1Norm_charPolyBeta_le` and
  `circleSupNorm_charPolyBeta_le`, and invertibility / nonvanishing of $0$ as an eigenvalue when
  $\beta \neq 1$.
- **Reciprocal polynomials**: `tildeR`, `tildeQ`, `tildeP`, reversal identification
  `tildeP_eq_reverse`, degree, root duality `isRoot_tildeP_iff`, and root multiplicity invariance.

## Main declarations

- `auxMatrix`, `auxMatrix_eq_toeplitzGen_sub`, `det_auxMatrix`.
- `qPoly`, `rPoly`, `charPolyBeta`, `charpoly_betaMatrix`, `det_scalar_sub_betaMatrix`,
  `monic_charPolyBeta`, `natDegree_charPolyBeta`, `coeff_zero_charPolyBeta`,
  `l1Norm_charPolyBeta_le`, `circleSupNorm_charPolyBeta_le`.
- `coeff_zero_charpoly_betaMatrix`, `eval_zero_charpoly_betaMatrix_ne_zero`,
  `isUnit_det_betaMatrix`, `invertible_betaMatrix`.
- `tildeR`, `tildeQ`, `tildeP`, `tildeP_eq_reverse`, `eval_tildeP_eq_pow_mul_eval_inv`,
  `eval_tildeP_zero`, `natDegree_tildeP`, `isRoot_tildeP_iff`.

## Source correspondence

Corresponds to `Beta-matrix-sequence.tex` (Section 4):
- Lemma 1: `auxMatrix`, `auxMatrix_eq_toeplitzGen_sub`, `det_auxMatrix`.
- Lemma 2: `qPoly`, `rPoly`, `charPolyBeta`, `charpoly_betaMatrix`,
  `det_scalar_sub_betaMatrix`.
- Observation 1: `coeff_zero_charpoly_betaMatrix`,
  `eval_zero_charpoly_betaMatrix_ne_zero`, `zero_notMem_roots_charpoly_betaMatrix`,
  `isUnit_det_betaMatrix`, `invertible_betaMatrix`.
- Lemma 4 (algebraic definitions and reciprocal identities): `tildeR`, `tildeQ`,
  `tildeP`, `tildeP_eq_reverse`, `isRoot_tildeP_iff`, `rootMultiplicity_tildeP`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_12568

open scoped Polynomial Matrix

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (t : ℂ) :
    (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t := by
  rw [← Polynomial.coe_evalRingHom, map_sum]

private lemma coeff_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-! ### 1. Auxiliary Matrix and Determinant -/

section AuxDeterminant

/-- The `n × n` auxiliary matrix `-I_n + t (S_n - e_n eᵀ)` over a commutative ring `R`, where
`S_n` is the superdiagonal shift and `e_n` is the last canonical basis vector. -/
def auxMatrix {R : Type*} [CommRing R] (t : R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  -1 + t • Matrix.of fun i j : Fin n ↦
    (if (j : ℕ) = (i : ℕ) + 1 then (1 : R) else 0) - if (i : ℕ) = n - 1 then 1 else 0

/-- Definitional unfolding of `auxMatrix`. -/
theorem auxMatrix_def {R : Type*} [CommRing R] (t : R) (n : ℕ) :
    auxMatrix t n =
      -1 + t • Matrix.of fun i j : Fin n ↦
        (if (j : ℕ) = (i : ℕ) + 1 then (1 : R) else 0) - if (i : ℕ) = n - 1 then 1 else 0 :=
  rfl

/-- Explicit entry formula for `auxMatrix`. -/
@[simp, grind =] theorem auxMatrix_apply {R : Type*} [CommRing R] (t : R) (n : ℕ) (i j : Fin n) :
    auxMatrix t n i j =
      (if i = j then (-1 : R) else 0) +
        t * ((if (j : ℕ) = (i : ℕ) + 1 then (1 : R) else 0) -
          if (i : ℕ) = n - 1 then 1 else 0) := by
  rw [auxMatrix_def, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Over `ℂ`, `auxMatrix t n` coincides with `-1 + t • (T_n(e^{-i θ}) - e_n eᵀ)`. -/
theorem auxMatrix_eq_toeplitzGen_sub (t : ℂ) (n : ℕ) :
    auxMatrix t n =
      -1 + t • (toeplitzGen expNegSymbol n -
        Matrix.vecMulVec (stdBasisVec ℂ n (n - 1)) (allOnes ℂ n)) := by
  ext i j
  rw [auxMatrix_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.sub_apply, toeplitzGen_expNegSymbol_apply, Matrix.vecMulVec_apply, stdBasisVec_apply,
    allOnes_apply, mul_one, smul_eq_mul]
  split_ifs <;> simp

/-- Determinant formula for `auxMatrix`: `det (auxMatrix t n) = (-1)^n ∑_{i=0}^n t^i`. -/
theorem det_auxMatrix {R : Type*} [CommRing R] (t : R) (n : ℕ) :
    (auxMatrix t n).det = (-1 : R) ^ n * ∑ i ∈ Finset.range (n + 1), t ^ i := by
  induction n with
  | zero => simp [auxMatrix]
  | succ m ih =>
    cases m with
    | zero =>
      rw [Matrix.det_fin_one, auxMatrix_apply, Finset.sum_range_succ, Finset.sum_range_one]
      rw [ite_eq_left rfl, Fin.val_zero, ite_eq_right (by omega), ite_eq_left (by omega)]
      ring
    | succ k =>
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have h0_entry : auxMatrix t (k + 2) 0 0 = -1 := by
        rw [auxMatrix_apply, ite_eq_left rfl, Fin.val_zero, ite_eq_right (by omega),
          ite_eq_right (by omega)]
        ring
      have h0_sub :
          (auxMatrix t (k + 2)).submatrix (0 : Fin (k + 2)).succAbove Fin.succ =
            auxMatrix t (k + 1) := by
        ext a b
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, auxMatrix_apply, Fin.succ_inj,
          Fin.val_succ]
        have h1 : (b : ℕ) + 1 = (a : ℕ) + 1 + 1 ↔ (b : ℕ) = (a : ℕ) + 1 := by omega
        have h2 : (a : ℕ) + 1 = k + 2 - 1 ↔ (a : ℕ) = k + 1 - 1 := by omega
        simp
      have hmid_zero : ∀ i : Fin k,
          (-1 : R) ^ ((i.castSucc.succ : Fin (k + 2)) : ℕ) *
            auxMatrix t (k + 2) i.castSucc.succ 0 *
            ((auxMatrix t (k + 2)).submatrix i.castSucc.succ.succAbove Fin.succ).det = 0 := by
        intro i
        have hi := i.isLt
        have h_entry : auxMatrix t (k + 2) i.castSucc.succ 0 = 0 := by
          rw [auxMatrix_apply, ite_eq_right (Fin.succ_ne_zero _), Fin.val_zero,
            ite_eq_right (by simp), ite_eq_right (by simp; omega)]
          ring
        rw [h_entry, mul_zero, zero_mul]
      have hlast_eq : (Fin.last k).succ = Fin.last (k + 1) := rfl
      have hlast_entry : auxMatrix t (k + 2) (Fin.last (k + 1)) 0 = -t := by
        rw [auxMatrix_apply, ite_eq_right Fin.last_pos.ne', Fin.val_zero,
          ite_eq_right (by simp), ite_eq_left (by simp)]
        ring
      let L : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
        (auxMatrix t (k + 2)).submatrix (Fin.last (k + 1)).succAbove Fin.succ
      have hL_tri : L.IsLowerTriangular := fun a b hab ↦ by
        have ha : (a : ℕ) < (b : ℕ) := hab
        have h1 : a.castSucc ≠ b.succ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
        simp only [L, Matrix.submatrix_apply, Fin.succAbove_last]
        rw [auxMatrix_apply, ite_eq_right h1, ite_eq_right (by simp; omega),
          ite_eq_right (by simp; omega)]
        ring
      have hL_diag : ∀ a : Fin (k + 1), L a a = t := fun a ↦ by
        simp only [L, Matrix.submatrix_apply, Fin.succAbove_last]
        rw [auxMatrix_apply, ite_eq_right (Fin.castSucc_lt_succ (i := a)).ne,
          ite_eq_left (by simp), ite_eq_right (by simp; omega)]
        ring
      have hL_det : L.det = t ^ (k + 1) := by
        rw [Matrix.det_of_isLowerTriangular L hL_tri]; simp [hL_diag]
      simp only [Fin.val_zero, pow_zero, one_mul, h0_entry, h0_sub, ih, hmid_zero,
        Finset.sum_const_zero, zero_add, hlast_eq, hlast_entry]
      change -1 * ((-1 : R) ^ (k + 1) * ∑ i ∈ Finset.range (k + 2), t ^ i) +
          (-1 : R) ^ (Fin.last (k + 1) : ℕ) * -t * L.det =
        (-1 : R) ^ (k + 2) * ∑ i ∈ Finset.range (k + 3), t ^ i
      rw [hL_det, Fin.val_last, Finset.sum_range_succ (f := fun i ↦ t ^ i) (k + 2)]
      ring

end AuxDeterminant

/-! ### 2. Characteristic Polynomial of $B_n$ and Invertibility -/

section CharPolyBeta

/-- The geometric partial-sum polynomial `q_n(X) = ∑_{j=0}^n X^j`. -/
def qPoly (n : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.X ^ j

/-- Definitional unfolding of `qPoly`. -/
theorem qPoly_def (n : ℕ) : qPoly n = ∑ j ∈ Finset.range (n + 1), Polynomial.X ^ j := rfl

/-- Evaluation of `qPoly` at `t : ℂ`. -/
@[simp] theorem eval_qPoly (n : ℕ) (t : ℂ) :
    (qPoly n).eval t = ∑ j ∈ Finset.range (n + 1), t ^ j := by
  simp [qPoly_def]

/-- Coefficients of `qPoly n`. -/
@[simp] theorem coeff_qPoly (n k : ℕ) :
    (qPoly n).coeff k = if k ≤ n then 1 else 0 := by
  rw [qPoly_def, coeff_finset_sum_poly]
  simp_rw [Polynomial.coeff_X_pow, eq_comm (a := k)]
  rw [Finset.sum_ite_eq']
  simp

/-- The polynomial `r_n(X) = ∑_{i=1}^n ∑_{j=0}^{n-i} (β⁻¹)^i X^{i+j-1}`. -/
def rPoly (β : ℂ) (n : ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (n + 1 - i),
    Polynomial.C ((β⁻¹) ^ i) * Polynomial.X ^ (i + j - 1)

/-- Definitional unfolding of `rPoly`. -/
theorem rPoly_def (β : ℂ) (n : ℕ) :
    rPoly β n =
      ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (n + 1 - i),
        Polynomial.C ((β⁻¹) ^ i) * Polynomial.X ^ (i + j - 1) := rfl

/-- Evaluation of `rPoly` at `t : ℂ`. -/
theorem eval_rPoly (β : ℂ) (n : ℕ) (t : ℂ) :
    (rPoly β n).eval t =
      ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (n + 1 - i), (β⁻¹) ^ i * t ^ (i + j - 1) := by
  simp [rPoly_def, eval_finset_sum_poly]

/-- At `n = 0`, `rPoly β 0 = 0`. -/
@[simp] theorem rPoly_zero (β : ℂ) : rPoly β 0 = 0 := by
  simp [rPoly_def]

/-- The characteristic polynomial `p_n(X) = q_n(X) - r_n(X)` of the `n × n` `β`-matrix. -/
def charPolyBeta (β : ℂ) (n : ℕ) : ℂ[X] :=
  qPoly n - rPoly β n

/-- Definitional unfolding of `charPolyBeta`. -/
theorem charPolyBeta_def (β : ℂ) (n : ℕ) : charPolyBeta β n = qPoly n - rPoly β n := rfl

/-- Evaluation of `charPolyBeta` at `t : ℂ`. -/
theorem eval_charPolyBeta (β : ℂ) (n : ℕ) (t : ℂ) :
    (charPolyBeta β n).eval t = (qPoly n).eval t - (rPoly β n).eval t := by
  simp [charPolyBeta_def]

private lemma sum_Icc_one_succ (n : ℕ) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i ∈ Finset.Icc 1 (n + 1), f i = (∑ i ∈ Finset.Icc 1 n, f i) + f (n + 1) := by
  rw [Finset.sum_Icc_succ_top (by omega)]

private lemma charpoly_betaMatrix_succ (β : ℂ) (m : ℕ) :
    (betaMatrix β (m + 1)).charpoly = charPolyBeta β (m + 1) := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ[X] := (betaMatrix β (m + 1)).charmatrix
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ[X] := Matrix.of fun k j : Fin (m + 1) ↦
    (if k = j then (1 : ℂ[X]) else 0) - if k = Fin.last m ∧ j ≠ Fin.last m then 1 else 0
  have hU_tri : U.IsLowerTriangular := fun k j hkj ↦ by
    have hkj' : k < j := hkj
    have hnotlast : k ≠ Fin.last m := (hkj'.trans_le (Fin.le_last j)).ne
    simp [U, hkj'.ne, hnotlast]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U hU_tri]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    simp only [U, Matrix.of_apply, ↓reduceIte]
    split_ifs with h
    · exact absurd h.1 h.2
    · exact sub_zero 1
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ[X] := M * U
  have hA_det : (betaMatrix β (m + 1)).charpoly = A.det := by
    rw [Matrix.charpoly, ← mul_one M.det, ← hU_det, ← Matrix.det_mul]
  have hA_apply : ∀ i j : Fin (m + 1),
      A i j = M i j - if j ≠ Fin.last m then M i (Fin.last m) else 0 := fun i j ↦ by
    simp only [A, Matrix.mul_apply, U, Matrix.of_apply, mul_sub]
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 1
    by_cases hj : j = Fin.last m <;> simp [hj, Finset.sum_ite_eq']
  have hA_col_ne : ∀ i j : Fin (m + 1), j ≠ Fin.last m →
      A i j = (if i = j then Polynomial.X else 0) -
        (if i = Fin.last m then Polynomial.X else 0) -
        if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := fun i j hj ↦ by
    rw [hA_apply i j, ite_eq_left hj]
    simp only [M, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply, betaMatrix_apply]
    have hil : (i : ℕ) ≠ (Fin.last m : ℕ) + 1 := by simp; omega
    simp only [hil, ↓reduceIte]
    by_cases hi : (i : ℕ) = 0
    · have hij : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
      rw [ite_eq_left hi, ite_eq_left hi, ite_eq_right hij]
      ring
    · rw [ite_eq_right hi, ite_eq_right hi]
      split_ifs <;> simp <;> ring
  have hA_col_last : ∀ i : Fin (m + 1),
      A i (Fin.last m) = (if i = Fin.last m then Polynomial.X else 0) -
        Polynomial.C ((β⁻¹) ^ ((i : ℕ) + 1) - if (i : ℕ) = 0 then 1 else 0) := fun i ↦ by
    rw [hA_apply i (Fin.last m), ite_eq_right (not_not.mpr rfl), sub_zero]
    simp only [M, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply, betaMatrix_apply]
    have hil : (i : ℕ) ≠ (Fin.last m : ℕ) + 1 := by simp; omega
    simp only [hil, ↓reduceIte]
    by_cases hi : (i : ℕ) = 0 <;> simp [hi]
  have hsub_det : ∀ i : Fin (m + 1),
      (A.submatrix i.succAbove (Fin.last m).succAbove).det =
        Polynomial.X ^ (i : ℕ) * ((-1 : ℂ[X]) ^ (m - (i : ℕ)) *
          ∑ j ∈ Finset.range (m - (i : ℕ) + 1), Polynomial.X ^ j) := by
    intro i
    have hi_le : (i : ℕ) ≤ m := Nat.le_of_lt_succ i.isLt
    rw [Fin.succAbove_last]
    let S : Matrix (Fin m) (Fin m) ℂ[X] := A.submatrix i.succAbove Fin.castSucc
    let p : Fin m → Prop := fun k ↦ (k : ℕ) < (i : ℕ)
    have htri_blk : ∀ a, p a → ∀ b, ¬ p b → S a b = 0 := fun a ha b hb ↦ by
      have hab : (a : ℕ) < (b : ℕ) := lt_of_lt_of_le ha (not_lt.mp hb)
      have hsucc : i.succAbove a = a.castSucc :=
        Fin.succAbove_of_castSucc_lt i a (by simpa [Fin.lt_def] using ha)
      have hb_ne : b.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last b).ne
      change A (i.succAbove a) b.castSucc = 0
      rw [hsucc, hA_col_ne _ _ hb_ne,
        ite_eq_right (fun h ↦ by have := congrArg Fin.val h; simp at this; omega),
        ite_eq_right (Fin.castSucc_lt_last a).ne,
        ite_eq_right (by simp; omega)]
      ring
    change S.det = _
    rw [Matrix.twoBlockTriangular_det' S p htri_blk]
    congr 1
    · let e₁ : Fin (i : ℕ) ≃ {k : Fin m // p k} :=
        { toFun := fun r ↦ ⟨⟨(r : ℕ), by omega⟩, by simp [p]⟩
          invFun := fun k ↦ ⟨(k.1 : ℕ), k.2⟩
          left_inv := fun _ ↦ Fin.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
      rw [← Matrix.det_reindex_self e₁.symm]
      let B₁ : Matrix (Fin (i : ℕ)) (Fin (i : ℕ)) ℂ[X] :=
        (Matrix.toSquareBlockProp S p).reindex e₁.symm e₁.symm
      have hB₁_tri : B₁.IsLowerTriangular := fun a b hab ↦ by
        have hlt : (a : ℕ) < (b : ℕ) := hab
        have hai := a.isLt
        have hbi := b.isLt
        let a' : Fin m := ⟨(a : ℕ), by omega⟩
        let b' : Fin m := ⟨(b : ℕ), by omega⟩
        have hsucc : i.succAbove a' = a'.castSucc :=
          Fin.succAbove_of_castSucc_lt i a' (by rw [Fin.lt_def]; exact hai)
        have hb_ne : b'.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last b').ne
        change A (i.succAbove a') b'.castSucc = 0
        rw [hsucc, hA_col_ne _ _ hb_ne,
          ite_eq_right (fun h ↦ by have := congrArg Fin.val h; simp [a', b'] at this; omega),
          ite_eq_right (Fin.castSucc_lt_last a').ne,
          ite_eq_right (by simp [a', b']; omega)]
        ring
      have hB₁_diag : ∀ a : Fin (i : ℕ), B₁ a a = Polynomial.X := fun a ↦ by
        have hai := a.isLt
        let a' : Fin m := ⟨(a : ℕ), by omega⟩
        have hsucc : i.succAbove a' = a'.castSucc :=
          Fin.succAbove_of_castSucc_lt i a' (by rw [Fin.lt_def]; exact hai)
        have ha_ne : a'.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last a').ne
        change A (i.succAbove a') a'.castSucc = Polynomial.X
        rw [hsucc, hA_col_ne _ _ ha_ne, ite_eq_left rfl, ite_eq_right ha_ne,
          ite_eq_right (by simp)]
        ring
      change B₁.det = Polynomial.X ^ (i : ℕ)
      rw [Matrix.det_of_isLowerTriangular B₁ hB₁_tri]
      simp [hB₁_diag]
    · let e₂ : Fin (m - (i : ℕ)) ≃ {k : Fin m // ¬ p k} :=
        { toFun := fun r ↦ ⟨⟨(i : ℕ) + (r : ℕ), by omega⟩, by simp [p]⟩
          invFun := fun k ↦ ⟨(k.1 : ℕ) - (i : ℕ), by omega⟩
          left_inv := fun _ ↦ Fin.ext (by dsimp; omega)
          right_inv := fun k ↦ Subtype.ext (Fin.ext (by
            have hk : (i : ℕ) ≤ (k.1 : ℕ) := not_lt.mp k.2
            dsimp; omega)) }
      rw [← Matrix.det_reindex_self e₂.symm]
      have hB₂_eq :
          (Matrix.toSquareBlockProp S fun k ↦ ¬ p k).reindex e₂.symm e₂.symm =
            auxMatrix (Polynomial.X : ℂ[X]) (m - (i : ℕ)) := by
        refine Matrix.ext fun a b ↦ ?_
        have ha := a.isLt
        have hb := b.isLt
        let a' : Fin m := ⟨(i : ℕ) + (a : ℕ), by omega⟩
        let b' : Fin m := ⟨(i : ℕ) + (b : ℕ), by omega⟩
        have hsucc : i.succAbove a' = a'.succ :=
          Fin.succAbove_of_le_castSucc i a' (by simp [Fin.le_def, a'])
        have hb_ne : b'.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last _).ne
        change A (i.succAbove a') b'.castSucc = auxMatrix (Polynomial.X : ℂ[X]) (m - (i : ℕ)) a b
        rw [hsucc, hA_col_ne _ _ hb_ne, auxMatrix_apply]
        have h1 : a'.succ = b'.castSucc ↔ (b : ℕ) = (a : ℕ) + 1 := by
          simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, a', b']; omega
        have h2 : a'.succ = Fin.last m ↔ (a : ℕ) = m - (i : ℕ) - 1 := by
          simp only [Fin.ext_iff, Fin.val_succ, Fin.val_last, a']; omega
        have h3 : (a'.succ : ℕ) = (b'.castSucc : ℕ) + 1 ↔ a = b := by
          simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, a', b']; omega
        simp only [h1, h2, h3]
        split_ifs <;> ring
      rw [hB₂_eq, det_auxMatrix]
  rw [hA_det, Matrix.det_succ_column A (Fin.last m)]
  have hsum :
      ∑ i : Fin (m + 1), (-1 : ℂ[X]) ^ ((i : ℕ) + (Fin.last m : ℕ)) * A i (Fin.last m) *
        (A.submatrix i.succAbove (Fin.last m).succAbove).det =
      ∑ i : Fin (m + 1),
        ((if i = Fin.last m then Polynomial.X else 0) +
          (if (i : ℕ) = 0 then (1 : ℂ[X]) else 0) -
          Polynomial.C ((β⁻¹) ^ ((i : ℕ) + 1))) *
          (Polynomial.X ^ (i : ℕ) * ∑ j ∈ Finset.range (m - (i : ℕ) + 1), Polynomial.X ^ j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsub_det i, hA_col_last i, Fin.val_last]
    have hsign : (-1 : ℂ[X]) ^ ((i : ℕ) + m) * (-1 : ℂ[X]) ^ (m - (i : ℕ)) = 1 := by
      rw [← pow_add, show (i : ℕ) + m + (m - (i : ℕ)) = 2 * m by omega, pow_mul, neg_one_sq,
        one_pow]
    calc
      (-1 : ℂ[X]) ^ ((i : ℕ) + m) *
          ((if i = Fin.last m then Polynomial.X else 0) -
            Polynomial.C ((β⁻¹) ^ ((i : ℕ) + 1) - if (i : ℕ) = 0 then 1 else 0)) *
          (Polynomial.X ^ (i : ℕ) * ((-1 : ℂ[X]) ^ (m - (i : ℕ)) *
            ∑ j ∈ Finset.range (m - (i : ℕ) + 1), Polynomial.X ^ j))
          = ((-1 : ℂ[X]) ^ ((i : ℕ) + m) * (-1 : ℂ[X]) ^ (m - (i : ℕ))) *
              (((if i = Fin.last m then Polynomial.X else 0) -
                Polynomial.C ((β⁻¹) ^ ((i : ℕ) + 1) - if (i : ℕ) = 0 then 1 else 0)) *
                (Polynomial.X ^ (i : ℕ) *
                  ∑ j ∈ Finset.range (m - (i : ℕ) + 1), Polynomial.X ^ j)) := by ring
      _ = _ := by
          rw [hsign, one_mul]
          congr 1
          by_cases hi : (i : ℕ) = 0
          · simp [hi]; ring
          · simp [hi]
  rw [hsum]
  have hsplit : ∀ i : Fin (m + 1),
      ((if i = Fin.last m then Polynomial.X else 0) +
        (if (i : ℕ) = 0 then (1 : ℂ[X]) else 0) -
        Polynomial.C ((β⁻¹) ^ ((i : ℕ) + 1))) *
        (Polynomial.X ^ (i : ℕ) * ∑ j ∈ Finset.range (m - (i : ℕ) + 1), Polynomial.X ^ j) =
      (if i = Fin.last m then Polynomial.X ^ (m + 1) else 0) +
        (if (i : ℕ) = 0 then qPoly m else 0) -
        ∑ j ∈ Finset.range (m + 1 - (i : ℕ)),
          Polynomial.C ((β⁻¹) ^ ((i : ℕ) + 1)) * Polynomial.X ^ ((i : ℕ) + 1 + j - 1) := by
    intro i
    have h_last :
        (if i = Fin.last m then (Polynomial.X : ℂ[X]) else 0) *
          (Polynomial.X ^ (i : ℕ) * ∑ j ∈ Finset.range (m - (i : ℕ) + 1), Polynomial.X ^ j) =
        if i = Fin.last m then Polynomial.X ^ (m + 1) else 0 := by
      split_ifs with h
      · simp [h, ← pow_succ']
      · simp
    have h_zero :
        (if (i : ℕ) = 0 then (1 : ℂ[X]) else 0) *
          (Polynomial.X ^ (i : ℕ) * ∑ j ∈ Finset.range (m - (i : ℕ) + 1), Polynomial.X ^ j) =
        if (i : ℕ) = 0 then qPoly m else 0 := by
      split_ifs with h <;> simp [h, qPoly_def]
    have h_rem :
        Polynomial.C ((β⁻¹) ^ ((i : ℕ) + 1)) *
          (Polynomial.X ^ (i : ℕ) * ∑ j ∈ Finset.range (m - (i : ℕ) + 1), Polynomial.X ^ j) =
        ∑ j ∈ Finset.range (m + 1 - (i : ℕ)),
          Polynomial.C ((β⁻¹) ^ ((i : ℕ) + 1)) * Polynomial.X ^ ((i : ℕ) + 1 + j - 1) := by
      rw [show m + 1 - (i : ℕ) = m - (i : ℕ) + 1 by omega, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (i : ℕ) + 1 + j - 1 = (i : ℕ) + j by omega, pow_add]; ring
    rw [sub_mul, add_mul, h_last, h_zero, h_rem]
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 :
      (∑ i : Fin (m + 1), if i = Fin.last m then (Polynomial.X : ℂ[X]) ^ (m + 1) else 0) =
        (Polynomial.X : ℂ[X]) ^ (m + 1) := by simp
  have h2 : (∑ i : Fin (m + 1), if (i : ℕ) = 0 then qPoly m else 0) = qPoly m := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [show (i : ℕ) ≠ 0 from fun h ↦ hi (Fin.ext h)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hr :
      (∑ i : Fin (m + 1), ∑ j ∈ Finset.range (m + 1 - (i : ℕ)),
        Polynomial.C ((β⁻¹) ^ ((i : ℕ) + 1)) * Polynomial.X ^ ((i : ℕ) + 1 + j - 1)) =
      rPoly β (m + 1) := by
    rw [rPoly_def, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
      ∑ j ∈ Finset.range (m + 1 - i),
        Polynomial.C ((β⁻¹) ^ (i + 1)) * (Polynomial.X : ℂ[X]) ^ (i + 1 + j - 1)) (m + 1)]
    refine Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ by rw [Finset.mem_range] at hi; simp; omega)
      (fun a _ b _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
        by rw [Finset.mem_Icc] at hk; omega⟩)
      fun i _ ↦ by rw [show m + 1 - i = (m + 1) + 1 - (i + 1) by omega]
  have hq : (Polynomial.X : ℂ[X]) ^ (m + 1) + qPoly m = qPoly (m + 1) := by
    conv_rhs => rw [qPoly_def, Finset.sum_range_succ, add_comm]
    rw [← qPoly_def]
  rw [h1, h2, hr, hq, charPolyBeta_def]

/-- Exact characteristic polynomial of the `n × n` `β`-matrix for any `β : ℂ` and `n : ℕ`. -/
theorem charpoly_betaMatrix (β : ℂ) (n : ℕ) :
    (betaMatrix β n).charpoly = charPolyBeta β n := by
  cases n with
  | zero => simp [charPolyBeta_def, qPoly_def, rPoly_def]
  | succ m => exact charpoly_betaMatrix_succ β m

/-- Determinant formula `det (t I_n - B_n) = charPolyBeta β n .eval t`. -/
theorem det_scalar_sub_betaMatrix (β t : ℂ) (n : ℕ) :
    (t • (1 : Matrix (Fin n) (Fin n) ℂ) - betaMatrix β n).det = (charPolyBeta β n).eval t := by
  rw [← charpoly_betaMatrix, Matrix.eval_charpoly]
  congr 1
  ext i j
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `charPolyBeta β n` is monic for every `β : ℂ` and `n : ℕ`. -/
theorem monic_charPolyBeta (β : ℂ) (n : ℕ) : (charPolyBeta β n).Monic := by
  rw [← charpoly_betaMatrix]
  exact Matrix.charpoly_monic _

/-- `charPolyBeta β n` has natural degree `n` for every `β : ℂ` and `n : ℕ`. -/
@[simp] theorem natDegree_charPolyBeta (β : ℂ) (n : ℕ) : (charPolyBeta β n).natDegree = n := by
  rw [← charpoly_betaMatrix, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- `charPolyBeta β n` is nonzero for every `β : ℂ` and `n : ℕ`. -/
theorem charPolyBeta_ne_zero (β : ℂ) (n : ℕ) : charPolyBeta β n ≠ 0 :=
  (monic_charPolyBeta β n).ne_zero

/-- For `n ≥ 1`, the constant coefficient of `rPoly β n` equals `β⁻¹`. -/
theorem coeff_zero_rPoly {β : ℂ} {n : ℕ} (hn : 1 ≤ n) : (rPoly β n).coeff 0 = β⁻¹ := by
  rw [rPoly_def, coeff_finset_sum_poly, Finset.sum_eq_single 1]
  · rw [coeff_finset_sum_poly, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · intro i hi _
    rw [Finset.mem_Icc] at hi
    rw [coeff_finset_sum_poly]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · intro hmem
    exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) hmem

/-- For `n ≥ 1`, the constant coefficient of `charPolyBeta β n` equals `1 - β⁻¹`. -/
theorem coeff_zero_charPolyBeta {β : ℂ} {n : ℕ} (hn : 1 ≤ n) :
    (charPolyBeta β n).coeff 0 = 1 - β⁻¹ := by
  rw [charPolyBeta_def, Polynomial.coeff_sub, coeff_qPoly, ite_eq_left (Nat.zero_le n),
    coeff_zero_rPoly hn]

/-- For `n ≥ 1`, `(charPolyBeta β n).eval 0 = 1 - β⁻¹`. -/
theorem eval_zero_charPolyBeta {β : ℂ} {n : ℕ} (hn : 1 ≤ n) :
    (charPolyBeta β n).eval 0 = 1 - β⁻¹ := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_charPolyBeta hn]

/-- Coefficient `ℓ¹`-norm bound `(qPoly n).l1Norm ≤ n + 1`. -/
theorem l1Norm_qPoly_le (n : ℕ) : (qPoly n).l1Norm ≤ (n : ℝ) + 1 := by
  rw [qPoly_def]
  refine (Polynomial.l1Norm_sum_le _ _).trans ?_
  simp only [Polynomial.l1Norm_X_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one, le_refl]

/-- Coefficient `ℓ¹`-norm bound `(rPoly β n).l1Norm ≤ n ^ 2` for `1 ≤ ‖β‖`. -/
theorem l1Norm_rPoly_le {β : ℂ} (hβ : 1 ≤ ‖β‖) (n : ℕ) : (rPoly β n).l1Norm ≤ (n : ℝ) ^ 2 := by
  have hinv : ‖β⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hβ
  rw [rPoly_def]
  refine (Polynomial.l1Norm_sum_le _ _).trans ?_
  calc
    ∑ i ∈ Finset.Icc 1 n,
        (∑ j ∈ Finset.range (n + 1 - i),
          Polynomial.C ((β⁻¹) ^ i) * Polynomial.X ^ (i + j - 1)).l1Norm
        ≤ ∑ i ∈ Finset.Icc 1 n, ∑ _j ∈ Finset.range (n + 1 - i), (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ (Polynomial.l1Norm_sum_le _ _).trans ?_
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.l1Norm_monomial, norm_pow]
          exact pow_le_one₀ (norm_nonneg _) hinv
    _ ≤ ∑ _i ∈ Finset.Icc 1 n, (n : ℝ) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          exact_mod_cast (by omega : n + 1 - i ≤ n)
    _ = (n : ℝ) ^ 2 := by simp [Nat.card_Icc, sq]

/-- Polynomial-growth `ℓ¹`-norm bound `(charPolyBeta β n).l1Norm ≤ (n + 1) + n ^ 2` for
`1 ≤ ‖β‖`. -/
theorem l1Norm_charPolyBeta_le_add_sq {β : ℂ} (hβ : 1 ≤ ‖β‖) (n : ℕ) :
    (charPolyBeta β n).l1Norm ≤ (n : ℝ) + 1 + (n : ℝ) ^ 2 := by
  rw [charPolyBeta_def]
  exact (Polynomial.l1Norm_sub_le _ _).trans (add_le_add (l1Norm_qPoly_le n) (l1Norm_rPoly_le hβ n))

/-- Polynomial-growth `ℓ¹`-norm bound `(charPolyBeta β n).l1Norm ≤ (n + 1) ^ 2` for
`1 ≤ ‖β‖`. -/
theorem l1Norm_charPolyBeta_le {β : ℂ} (hβ : 1 ≤ ‖β‖) (n : ℕ) :
    (charPolyBeta β n).l1Norm ≤ ((n : ℝ) + 1) ^ 2 := by
  refine (l1Norm_charPolyBeta_le_add_sq hβ n).trans ?_
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- Lower bound `1 ≤ (charPolyBeta β n).circleSupNorm` from monicity. -/
theorem one_le_circleSupNorm_charPolyBeta (β : ℂ) (n : ℕ) :
    1 ≤ (charPolyBeta β n).circleSupNorm := by
  have h := (charPolyBeta β n).norm_coeff_le_circleSupNorm (charPolyBeta β n).natDegree
  rwa [← Polynomial.leadingCoeff, (monic_charPolyBeta β n).leadingCoeff, norm_one] at h

/-- Polynomial-growth unit-circle supremum bound `(charPolyBeta β n).circleSupNorm ≤ (n + 1) ^ 2`
for `1 ≤ ‖β‖`. -/
theorem circleSupNorm_charPolyBeta_le {β : ℂ} (hβ : 1 ≤ ‖β‖) (n : ℕ) :
    (charPolyBeta β n).circleSupNorm ≤ ((n : ℝ) + 1) ^ 2 :=
  (charPolyBeta β n).circleSupNorm_le_l1Norm.trans (l1Norm_charPolyBeta_le hβ n)

/-- For `n ≥ 1`, the constant coefficient of `(betaMatrix β n).charpoly` equals `1 - β⁻¹`. -/
theorem coeff_zero_charpoly_betaMatrix {β : ℂ} {n : ℕ} (hn : 1 ≤ n) :
    (betaMatrix β n).charpoly.coeff 0 = 1 - β⁻¹ := by
  rw [charpoly_betaMatrix, coeff_zero_charPolyBeta hn]

/-- For `n ≥ 1`, `(betaMatrix β n).charpoly.eval 0 = 1 - β⁻¹`. -/
theorem eval_zero_charpoly_betaMatrix {β : ℂ} {n : ℕ} (hn : 1 ≤ n) :
    (betaMatrix β n).charpoly.eval 0 = 1 - β⁻¹ := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_charpoly_betaMatrix hn]

/-- For `β ≠ 1` and every `n : ℕ`, `0` is not a root of `(betaMatrix β n).charpoly`. -/
theorem eval_zero_charpoly_betaMatrix_ne_zero {β : ℂ} (hβ : β ≠ 1) (n : ℕ) :
    (betaMatrix β n).charpoly.eval 0 ≠ 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [eval_zero_charpoly_betaMatrix (Nat.succ_pos m), sub_ne_zero]
    exact fun h ↦ hβ (inv_eq_one.mp h.symm)

/-- For `β ≠ 1` and every `n : ℕ`, `0` is not an eigenvalue of `betaMatrix β n`. -/
theorem zero_notMem_roots_charpoly_betaMatrix {β : ℂ} (hβ : β ≠ 1) (n : ℕ) :
    (0 : ℂ) ∉ (betaMatrix β n).charpoly.roots := by
  rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot.def]
  exact eval_zero_charpoly_betaMatrix_ne_zero hβ n

/-- Exact determinant of `betaMatrix β n` for `n ≥ 1`: `(-1)^n (1 - β⁻¹)`. -/
theorem det_betaMatrix {β : ℂ} {n : ℕ} (hn : 1 ≤ n) :
    (betaMatrix β n).det = (-1 : ℂ) ^ n * (1 - β⁻¹) := by
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, coeff_zero_charpoly_betaMatrix hn]

/-- For `β ≠ 1` and every `n : ℕ`, the determinant of `betaMatrix β n` is a unit. -/
theorem isUnit_det_betaMatrix {β : ℂ} (hβ : β ≠ 1) (n : ℕ) :
    IsUnit (betaMatrix β n).det := by
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, Polynomial.coeff_zero_eq_eval_zero]
  exact Ne.isUnit (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (eval_zero_charpoly_betaMatrix_ne_zero hβ n))

/-- Invertibility witness for `betaMatrix β n` when `β ≠ 1`. -/
@[instance_reducible]
def invertible_betaMatrix {β : ℂ} (hβ : β ≠ 1) (n : ℕ) : Invertible (betaMatrix β n) :=
  Matrix.invertibleOfIsUnitDet (betaMatrix β n) (isUnit_det_betaMatrix hβ n)

/-- For real `β > 1`, `0` is not an eigenvalue of `betaMatrix (β : ℂ) n`. -/
theorem eval_zero_charpoly_betaMatrix_ne_zero_of_one_lt {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    (betaMatrix (β : ℂ) n).charpoly.eval 0 ≠ 0 :=
  eval_zero_charpoly_betaMatrix_ne_zero (by exact_mod_cast hβ.ne') n

/-- For real `β > 1`, `det (betaMatrix (β : ℂ) n)` is a unit. -/
theorem isUnit_det_betaMatrix_of_one_lt {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    IsUnit (betaMatrix (β : ℂ) n).det :=
  isUnit_det_betaMatrix (by exact_mod_cast hβ.ne') n

/-- Invertibility witness for `betaMatrix (β : ℂ) n` when `β : ℝ` satisfies `1 < β`. -/
@[instance_reducible]
def invertible_betaMatrix_of_one_lt {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    Invertible (betaMatrix (β : ℂ) n) :=
  invertible_betaMatrix (by exact_mod_cast hβ.ne') n

/-- For real `β > 1`, `det (realBetaMatrix β n)` is a unit. -/
theorem isUnit_det_realBetaMatrix_of_one_lt {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    IsUnit (realBetaMatrix β n).det := by
  have hdet : ((realBetaMatrix β n).det : ℂ) = (betaMatrix (β : ℂ) n).det := by
    rw [← Complex.ofRealHom_eq_coe, RingHom.map_det]
    exact congrArg Matrix.det (map_realBetaMatrix β n)
  have hne : ((realBetaMatrix β n).det : ℂ) ≠ 0 := by
    rw [hdet]
    exact (isUnit_det_betaMatrix_of_one_lt hβ n).ne_zero
  exact Ne.isUnit (by exact_mod_cast hne)

/-- Invertibility witness for `realBetaMatrix β n` when `β : ℝ` satisfies `1 < β`. -/
@[instance_reducible]
def invertible_realBetaMatrix_of_one_lt {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    Invertible (realBetaMatrix β n) :=
  Matrix.invertibleOfIsUnitDet (realBetaMatrix β n) (isUnit_det_realBetaMatrix_of_one_lt hβ n)

end CharPolyBeta

/-! ### 3. Reciprocal Polynomials -/

section ReciprocalPoly

/-- The reciprocal polynomial `\tilde{r}_n(X) = ∑_{i=1}^n ∑_{j=0}^{n-i} (β⁻¹)^i X^{n+1-i-j}`. -/
def tildeR (β : ℂ) (n : ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (n + 1 - i),
    Polynomial.C ((β⁻¹) ^ i) * Polynomial.X ^ (n + 1 - i - j)

/-- Definitional unfolding of `tildeR`. -/
theorem tildeR_def (β : ℂ) (n : ℕ) :
    tildeR β n =
      ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (n + 1 - i),
        Polynomial.C ((β⁻¹) ^ i) * Polynomial.X ^ (n + 1 - i - j) := rfl

/-- Evaluation of `tildeR` at `t : ℂ`. -/
theorem eval_tildeR (β : ℂ) (n : ℕ) (t : ℂ) :
    (tildeR β n).eval t =
      ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (n + 1 - i), (β⁻¹) ^ i * t ^ (n + 1 - i - j) := by
  simp [tildeR_def, eval_finset_sum_poly]

/-- At `n = 0`, `tildeR β 0 = 0`. -/
@[simp] theorem tildeR_zero (β : ℂ) : tildeR β 0 = 0 := by
  simp [tildeR_def]

/-- The reciprocal polynomial `\tilde{q}_n(X) = q_n(X)`. -/
def tildeQ (n : ℕ) : ℂ[X] := qPoly n

/-- Definitional unfolding of `tildeQ`. -/
theorem tildeQ_def (n : ℕ) : tildeQ n = qPoly n := rfl

/-- Evaluation of `tildeQ` at `t : ℂ`. -/
@[simp] theorem eval_tildeQ (n : ℕ) (t : ℂ) :
    (tildeQ n).eval t = ∑ j ∈ Finset.range (n + 1), t ^ j := by
  simp [tildeQ_def]

/-- The reciprocal characteristic polynomial `\tilde{p}_n(X) = \tilde{q}_n(X) - \tilde{r}_n(X)`. -/
def tildeP (β : ℂ) (n : ℕ) : ℂ[X] :=
  tildeQ n - tildeR β n

/-- Definitional unfolding of `tildeP`. -/
theorem tildeP_def (β : ℂ) (n : ℕ) : tildeP β n = tildeQ n - tildeR β n := rfl

/-- Evaluation of `tildeP` at `t : ℂ`. -/
theorem eval_tildeP (β : ℂ) (n : ℕ) (t : ℂ) :
    (tildeP β n).eval t = (tildeQ n).eval t - (tildeR β n).eval t := by
  simp [tildeP_def]

private lemma reflect_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (N : ℕ) :
    (∑ i ∈ s, f i).reflect N = ∑ i ∈ s, (f i).reflect N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.reflect_add, ih]

private lemma reflect_sub_poly (p q : ℂ[X]) (N : ℕ) :
    (p - q).reflect N = p.reflect N - q.reflect N := by
  ext k; simp

private lemma reflect_qPoly (n : ℕ) : (qPoly n).reflect n = tildeQ n := by
  rw [tildeQ_def, qPoly_def, reflect_finset_sum]
  simp_rw [Polynomial.reflect_monomial]
  have hcongr : (∑ j ∈ Finset.range (n + 1), (Polynomial.X : ℂ[X]) ^ (Polynomial.revAt n j)) =
      ∑ j ∈ Finset.range (n + 1), (Polynomial.X : ℂ[X]) ^ (n - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Polynomial.revAt_le (by omega)]
  rw [hcongr]
  simpa [Nat.add_sub_cancel_right] using
    Finset.sum_range_reflect (fun k ↦ (Polynomial.X : ℂ[X]) ^ k) (n + 1)

private lemma reflect_rPoly (β : ℂ) (n : ℕ) : (rPoly β n).reflect n = tildeR β n := by
  rw [rPoly_def, tildeR_def, reflect_finset_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [reflect_finset_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le (by omega),
    show n - (i + j - 1) = n + 1 - i - j by omega]

/-- `tildeP β n` equals the polynomial reversal `(charPolyBeta β n).reverse`. -/
theorem tildeP_eq_reverse (β : ℂ) (n : ℕ) : tildeP β n = (charPolyBeta β n).reverse := by
  rw [Polynomial.reverse, natDegree_charPolyBeta, charPolyBeta_def, reflect_sub_poly,
    reflect_qPoly, reflect_rPoly, tildeP_def]

/-- Reciprocal evaluation identity `(tildeP β n).eval t = t ^ n * (charPolyBeta β n).eval t⁻¹`
for `t ≠ 0`. -/
theorem eval_tildeP_eq_pow_mul_eval_inv (β : ℂ) (n : ℕ) {t : ℂ} (ht : t ≠ 0) :
    (tildeP β n).eval t = t ^ n * (charPolyBeta β n).eval t⁻¹ := by
  rw [tildeP_eq_reverse, Polynomial.eval_reverse_of_ne_zero _ ht, natDegree_charPolyBeta]

/-- At `t = 0`, `tildeP β n` evaluates to `1`. -/
@[simp] theorem eval_tildeP_zero (β : ℂ) (n : ℕ) : (tildeP β n).eval 0 = 1 := by
  rw [tildeP_eq_reverse, Polynomial.eval_zero_reverse, (monic_charPolyBeta β n).leadingCoeff]

/-- `tildeP β n` is nonzero for every `β : ℂ` and `n : ℕ`. -/
theorem tildeP_ne_zero (β : ℂ) (n : ℕ) : tildeP β n ≠ 0 := fun h ↦ by
  have := congrArg (Polynomial.eval 0) h
  simp at this

/-- For `β ≠ 1`, `tildeP β n` has natural degree `n`. -/
theorem natDegree_tildeP {β : ℂ} (hβ : β ≠ 1) (n : ℕ) : (tildeP β n).natDegree = n := by
  cases n with
  | zero =>
    rw [tildeP_eq_reverse]
    exact le_antisymm ((charPolyBeta β 0).reverse_natDegree_le.trans_eq
      (natDegree_charPolyBeta β 0)) (Nat.zero_le _)
  | succ m =>
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
    · rw [tildeP_eq_reverse]
      exact (charPolyBeta β (m + 1)).reverse_natDegree_le.trans_eq
        (natDegree_charPolyBeta β (m + 1))
    · rw [tildeP_eq_reverse, Polynomial.coeff_reverse, natDegree_charPolyBeta,
        Polynomial.revAt_le le_rfl, Nat.sub_self, coeff_zero_charPolyBeta (Nat.succ_pos m)]
      exact fun h ↦ hβ (inv_eq_one.mp (sub_eq_zero.mp h).symm)

/-- For `β ≠ 1`, `t` is a root of `tildeP β n` if and only if `t⁻¹` is a root of
`charPolyBeta β n`. -/
theorem isRoot_tildeP_iff {β : ℂ} (hβ : β ≠ 1) (n : ℕ) (t : ℂ) :
    (tildeP β n).IsRoot t ↔ (charPolyBeta β n).IsRoot t⁻¹ := by
  by_cases ht : t = 0
  · subst ht
    rw [inv_zero, Polynomial.IsRoot.def, Polynomial.IsRoot.def, eval_tildeP_zero]
    have h0 : (charPolyBeta β n).eval 0 ≠ 0 := by
      rw [← charpoly_betaMatrix]
      exact eval_zero_charpoly_betaMatrix_ne_zero hβ n
    simp [h0]
  · simp [Polynomial.IsRoot.def, eval_tildeP_eq_pow_mul_eval_inv β n ht, ht]

/-- For any `β : ℂ` and `t ≠ 0`, `t` is a root of `tildeP β n` if and only if `t⁻¹` is a root
of `charPolyBeta β n`. -/
theorem isRoot_tildeP_iff_of_ne_zero (β : ℂ) (n : ℕ) {t : ℂ} (ht : t ≠ 0) :
    (tildeP β n).IsRoot t ↔ (charPolyBeta β n).IsRoot t⁻¹ := by
  simp [Polynomial.IsRoot.def, eval_tildeP_eq_pow_mul_eval_inv β n ht, ht]

/-- For `β ≠ 1`, root multiplicities of `tildeP β n` at `t` and `charPolyBeta β n` at `t⁻¹`
coincide for every `t : ℂ`. -/
theorem rootMultiplicity_tildeP {β : ℂ} (hβ : β ≠ 1) (n : ℕ) (t : ℂ) :
    (tildeP β n).rootMultiplicity t = (charPolyBeta β n).rootMultiplicity t⁻¹ := by
  by_cases ht : t = 0
  · subst ht
    rw [inv_zero, Polynomial.rootMultiplicity_eq_zero, Polynomial.rootMultiplicity_eq_zero]
    · rw [Polynomial.IsRoot.def, ← charpoly_betaMatrix]
      exact eval_zero_charpoly_betaMatrix_ne_zero hβ n
    · simp
  · rw [tildeP_eq_reverse]
    simpa only [inv_inv] using
      (charPolyBeta β n).rootMultiplicity_reverse (a := t⁻¹) (inv_ne_zero ht)

end ReciprocalPoly

end Papers.arxiv_2311_12568
