module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiuzhao Hua, "Canonical forms for pairs of
commuting nilpotent 4x4 matrices under simultaneous similarity", arXiv:2303.15862 (v1),
https://arxiv.org/abs/2303.15862v1. Original paper copyright (c) 2023 Jiuzhao Hua, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2303_15862/README.md.
-/

public import Papers.arxiv_2303_15862.CanonicalForms
public import Papers.arxiv_2303_15862.Defs

import Papers.arxiv_2303_15862.JordanNormalForm

/-!
# Stabilizer, Nilpotent Centralizer, and Block Conjugation in Case 4

This module formalizes the explicit block parametrization of the stabilizer
`matrixStab jordanFourFour`, the nilpotent centralizer `nilC jordanFourFour`, and the resulting
stabilizer conjugation formulas for `jordanFourFour = single 0 1 1` (Jordan partition `[2, 1, 1]`)
from Jiuzhao Hua, *Canonical forms for pairs of commuting nilpotent $4 \times 4$ matrices under
simultaneous similarity* (`arXiv:2303.15862v1`). All results hold over an arbitrary field `F`
(and the matrix parametrizations over an arbitrary semiring `R`).

## Main declarations

- **Block parametrizations**:
  - `Papers.arxiv_2303_15862.caseFourStabMatrix`,
    `Papers.arxiv_2303_15862.caseFourStabMatrix_def`,
    `Papers.arxiv_2303_15862.caseFourStabMatrix_apply`: `2 × 2` block parametrization of
    candidate stabilizer elements for `jordanFourFour`.
  - `Papers.arxiv_2303_15862.caseFourNilCMatrix`,
    `Papers.arxiv_2303_15862.caseFourNilCMatrix_def`,
    `Papers.arxiv_2303_15862.caseFourNilCMatrix_apply`: `2 × 2` block parametrization of
    candidate nilpotent centralizer elements for `jordanFourFour`.
- **Stabilizer and nilpotent centralizer characterizations**:
  - `Papers.arxiv_2303_15862.caseFourStabGL`,
    `Papers.arxiv_2303_15862.caseFourStabGL_coe`,
    `Papers.arxiv_2303_15862.caseFourStabGL_mem_matrixStab`,
    `Papers.arxiv_2303_15862.exists_gl_caseFourStabMatrix`: explicit construction of elements
    in `matrixStab jordanFourFour` realizing `caseFourStabMatrix x y s t p q G` for `x ≠ 0`.
  - `Papers.arxiv_2303_15862.mem_matrixStab_jordanFourFour_iff`: complete characterization of
    `matrixStab jordanFourFour`.
  - `Papers.arxiv_2303_15862.mem_nilC_jordanFourFour_iff`: complete characterization of
    `nilC jordanFourFour`.
- **Block conjugation formulas and `GL (Fin 2)` helpers**:
  - `Papers.arxiv_2303_15862.single01_sq`,
    `Papers.arxiv_2303_15862.upperTriGL2`,
    `Papers.arxiv_2303_15862.upperTriGL2_coe`,
    `Papers.arxiv_2303_15862.upperTriGL2_inv_coe`.
  - `Papers.arxiv_2303_15862.conj_caseFourNilCMatrix_eq`,
    `Papers.arxiv_2303_15862.conj_caseFourNilCMatrix_zero_eq`,
    `Papers.arxiv_2303_15862.inv_caseFourStabMatrix_one_apply_one_one`,
    `Papers.arxiv_2303_15862.conj_caseFourNilCMatrix_single_eq`: block conjugation identities,
    the sharp `(1, 1)` entry of `X⁻¹`, and the explicit conjugation formula when the
    bottom-right `2 × 2` block is `single 0 1 1`.

## Source correspondence

- **Section 2, Case 4** (`arXiv:2303.15862v1`, lines 897–1096): explicit block forms of
  $\mathrm{Stab}(A)$ and $\mathrm{NilC}(A)$ for $A = E_{12}$ (lines 897–952) and conjugation
  formulas used in the reduction of the bottom-right $2 \times 2$ block (lines 954–1096).

## Formalization Notes

- In `arXiv:2303.15862v1`, page 9, line 1075, the displayed formula for $X^{-1}$ (when $x = 1$ and
  the bottom-right block is $\begin{bsmallmatrix} z & u \\ 0 & z \end{bsmallmatrix}$) prints `0` in
  the `(2, 2)` position (`1`-indexed; `(1, 1)` in `0`-indexed `Fin 4`), whereas the inverse of the
  top-left block $\begin{bsmallmatrix} 1 & y \\ 0 & 1 \end{bsmallmatrix}$ has `(2, 2)` entry equal
  to `1` (as displayed on page 10, line 1174, and used in computing $X^{-1} B X$ on lines
  1085–1096). See `Papers.arxiv_2303_15862.inv_caseFourStabMatrix_one_apply_one_one` and
  `Papers.arxiv_2303_15862.conj_caseFourNilCMatrix_single_eq`.
-/

public section

namespace Papers.arxiv_2303_15862

open Matrix

/-! ### 1. Block parametrization of `matrixStab jordanFourFour` and `nilC jordanFourFour` -/

section Parametrization

variable {R : Type*} [Semiring R]

/-- The `4 × 4` block matrix associated with elements of `matrixStab jordanFourFour`, assembled via
`finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4` from top-left block
`single 0 0 x + single 0 1 y + single 1 1 x`, top-right block `single 0 0 s + single 0 1 t`,
bottom-left block `single 0 1 p + single 1 1 q`, and bottom-right `2 × 2` block `G`. -/
def caseFourStabMatrix (x y s t p q : R) (G : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks
      (single 0 0 x + single 0 1 y + single 1 1 x)
      (single 0 0 s + single 0 1 t)
      (single 0 1 p + single 1 1 q)
      G)

/-- Definitional unfolding of `Papers.arxiv_2303_15862.caseFourStabMatrix`. -/
theorem caseFourStabMatrix_def (x y s t p q : R) (G : Matrix (Fin 2) (Fin 2) R) :
    caseFourStabMatrix x y s t p q G =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks
          (single 0 0 x + single 0 1 y + single 1 1 x)
          (single 0 0 s + single 0 1 t)
          (single 0 1 p + single 1 1 q)
          G) := by rfl

private lemma symm_mk0 (h : 0 < 4) :
    (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm ⟨0, h⟩ = Sum.inl 0 := rfl
private lemma symm_mk1 (h : 1 < 4) :
    (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm ⟨1, h⟩ = Sum.inl 1 := rfl
private lemma symm_mk2 (h : 2 < 4) :
    (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm ⟨2, h⟩ = Sum.inr 0 := rfl
private lemma symm_mk3 (h : 3 < 4) :
    (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm ⟨3, h⟩ = Sum.inr 1 := rfl

@[simp, grind =]
theorem caseFourStabMatrix_apply (x y s t p q : R) (G : Matrix (Fin 2) (Fin 2) R)
    (i j : Fin 4) :
    caseFourStabMatrix x y s t p q G i j =
      if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 1) then x
      else if i.1 = 0 ∧ j.1 = 1 then y
      else if i.1 = 0 ∧ j.1 = 2 then s
      else if i.1 = 0 ∧ j.1 = 3 then t
      else if i.1 = 2 ∧ j.1 = 1 then p
      else if i.1 = 3 ∧ j.1 = 1 then q
      else if i.1 = 2 ∧ j.1 = 2 then G 0 0
      else if i.1 = 2 ∧ j.1 = 3 then G 0 1
      else if i.1 = 3 ∧ j.1 = 2 then G 1 0
      else if i.1 = 3 ∧ j.1 = 3 then G 1 1
      else 0 := by
  rcases i with ⟨_ | _ | _ | _ | i, hi⟩ <;> try omega
  all_goals rcases j with ⟨_ | _ | _ | _ | j, hj⟩ <;> try omega
  all_goals
    rw [caseFourStabMatrix_def, reindex_apply, submatrix_apply]
    repeat rw [symm_mk0]
    repeat rw [symm_mk1]
    repeat rw [symm_mk2]
    repeat rw [symm_mk3]
    simp

/-- The `4 × 4` block matrix associated with elements of `nilC jordanFourFour`, assembled via
`finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4` from top-left block `single 0 1 a`, top-right block
`single 0 0 sig + single 0 1 tau`, bottom-left block `single 0 1 l + single 1 1 m`, and
bottom-right `2 × 2` block `M`. -/
def caseFourNilCMatrix (a sig tau l m : R) (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks
      (single 0 1 a)
      (single 0 0 sig + single 0 1 tau)
      (single 0 1 l + single 1 1 m)
      M)

/-- Definitional unfolding of `Papers.arxiv_2303_15862.caseFourNilCMatrix`. -/
theorem caseFourNilCMatrix_def (a sig tau l m : R) (M : Matrix (Fin 2) (Fin 2) R) :
    caseFourNilCMatrix a sig tau l m M =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks
          (single 0 1 a)
          (single 0 0 sig + single 0 1 tau)
          (single 0 1 l + single 1 1 m)
          M) := by rfl

@[simp, grind =]
theorem caseFourNilCMatrix_apply (a sig tau l m : R) (M : Matrix (Fin 2) (Fin 2) R)
    (i j : Fin 4) :
    caseFourNilCMatrix a sig tau l m M i j =
      if i.1 = 0 ∧ j.1 = 1 then a
      else if i.1 = 0 ∧ j.1 = 2 then sig
      else if i.1 = 0 ∧ j.1 = 3 then tau
      else if i.1 = 2 ∧ j.1 = 1 then l
      else if i.1 = 3 ∧ j.1 = 1 then m
      else if i.1 = 2 ∧ j.1 = 2 then M 0 0
      else if i.1 = 2 ∧ j.1 = 3 then M 0 1
      else if i.1 = 3 ∧ j.1 = 2 then M 1 0
      else if i.1 = 3 ∧ j.1 = 3 then M 1 1
      else 0 := by
  rcases i with ⟨_ | _ | _ | _ | i, hi⟩ <;> try omega
  all_goals rcases j with ⟨_ | _ | _ | _ | j, hj⟩ <;> try omega
  all_goals
    rw [caseFourNilCMatrix_def, reindex_apply, submatrix_apply]
    repeat rw [symm_mk0]
    repeat rw [symm_mk1]
    repeat rw [symm_mk2]
    repeat rw [symm_mk3]
    simp

end Parametrization

section StabAndNilC

private abbrev stabTopRight {R : Type*} [Semiring R] (s t : R) : Matrix (Fin 2) (Fin 2) R :=
  single 0 0 s + single 0 1 t

private abbrev stabBotLeft {R : Type*} [Semiring R] (p q : R) : Matrix (Fin 2) (Fin 2) R :=
  single 0 1 p + single 1 1 q

private lemma reindex_fin22_mul {R : Type*} [Semiring R]
    (M N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv M *
        Matrix.reindex finSumFinEquiv finSumFinEquiv N =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (M * N) := by
  ext i j
  rw [Matrix.mul_apply, ← finSumFinEquiv.sum_comp]
  simp [Matrix.mul_apply]

private lemma reindex_fin22_one {R : Type*} [Semiring R] :
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) = 1 := by
  ext i j
  simp [Matrix.one_apply]

private lemma reindex_fin22_pow {R : Type*} [Semiring R]
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) :
    ∀ k : ℕ, (Matrix.reindex finSumFinEquiv finSumFinEquiv M) ^ k =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (M ^ k)
  | 0 => by simp
  | k + 1 => by rw [pow_succ, pow_succ, reindex_fin22_pow M k, reindex_fin22_mul]

private lemma botLeft_mul_topRight {R : Type*} [Semiring R] (p q s t : R) :
    stabBotLeft p q * stabTopRight s t = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stabBotLeft, stabTopRight, Matrix.mul_apply,
    Fin.sum_univ_two]

private lemma single01_mul_topRight {R : Type*} [Semiring R] (a s t : R) :
    single (0 : Fin 2) (1 : Fin 2) a * stabTopRight s t = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stabTopRight, Matrix.mul_apply, Fin.sum_univ_two]

private lemma botLeft_mul_single01 {R : Type*} [Semiring R] (p q a : R) :
    stabBotLeft p q * single (0 : Fin 2) (1 : Fin 2) a = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stabBotLeft, Matrix.mul_apply, Fin.sum_univ_two]

/-- The `2 × 2` upper-right elementary matrix `single 0 1 a` squares to zero over any semiring. -/
theorem single01_sq {R : Type*} [Semiring R] (a : R) :
    (single (0 : Fin 2) (1 : Fin 2) a) ^ 2 = 0 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit inverse block matrix for `caseFourStabMatrix x y s t p q G` when `x ≠ 0` and
`G : GL (Fin 2) F`. -/
private noncomputable def caseFourStabInvMatrix {F : Type*} [Field F] (x y s t p q : F)
    (G : GL (Fin 2) F) : Matrix (Fin 4) (Fin 4) F :=
  let Ginv : Matrix (Fin 2) (Fin 2) F := (G⁻¹ : GL (Fin 2) F)
  let c : F := (stabTopRight s t * Ginv * stabBotLeft p q) 0 1
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks
      (single 0 0 x⁻¹ + single 0 1 (x⁻¹ * x⁻¹ * (c - y)) + single 1 1 x⁻¹)
      (-(x⁻¹ • (stabTopRight s t * Ginv)))
      (-(x⁻¹ • (Ginv * stabBotLeft p q)))
      Ginv)

private lemma upper_mul_topRight {R : Type*} [CommSemiring R] (x y s t : R) :
    (single (0 : Fin 2) 0 x + single 0 1 y + single 1 1 x) * stabTopRight s t =
      x • stabTopRight s t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stabTopRight, Matrix.mul_apply, Fin.sum_univ_two]

private lemma caseFourStabMatrix_mul_inv {F : Type*} [Field F] (x y s t p q : F)
    (G : GL (Fin 2) F) (hx : x ≠ 0) :
    caseFourStabMatrix x y s t p q (G : Matrix (Fin 2) (Fin 2) F) *
      caseFourStabInvMatrix x y s t p q G = 1 := by
  let Ginv : Matrix (Fin 2) (Fin 2) F := (G⁻¹ : GL (Fin 2) F)
  let c : F := (stabTopRight s t * Ginv * stabBotLeft p q) 0 1
  rw [caseFourStabMatrix_def, caseFourStabInvMatrix, reindex_fin22_mul, fromBlocks_multiply]
  have hGG : (G : Matrix (Fin 2) (Fin 2) F) * Ginv = 1 := Units.mul_inv G
  have h11 : (single (0 : Fin 2) 0 x + single 0 1 y + single 1 1 x) *
        (single 0 0 x⁻¹ + single 0 1 (x⁻¹ * x⁻¹ * (c - y)) + single 1 1 x⁻¹) +
        stabTopRight s t * (-(x⁻¹ • (Ginv * stabBotLeft p q))) = 1 := by
    have hQ : stabTopRight s t * (Ginv * stabBotLeft p q) = single 0 1 c := by
      rw [← Matrix.mul_assoc]
      ext i j
      fin_cases i <;> fin_cases j
      · simp [stabBotLeft, Matrix.mul_apply]
      · simp [c]
      · simp [stabBotLeft, Matrix.mul_apply]
      · simp [stabTopRight, Matrix.mul_apply]
    have h01_val : x * (x⁻¹ * x⁻¹ * (c - y)) + y * x⁻¹ + -(x⁻¹ * c) = 0 := by
      calc
        x * (x⁻¹ * x⁻¹ * (c - y)) + y * x⁻¹ + -(x⁻¹ * c)
            = (x * x⁻¹) * (x⁻¹ * (c - y)) + y * x⁻¹ - x⁻¹ * c := by ring
        _ = 1 * (x⁻¹ * (c - y)) + y * x⁻¹ - x⁻¹ * c := by rw [mul_inv_cancel₀ hx]
        _ = 0 := by ring
    rw [Matrix.mul_neg, Algebra.mul_smul_comm, hQ]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hx]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, h01_val]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hx]
  have h12 : (single (0 : Fin 2) 0 x + single 0 1 y + single 1 1 x) *
        (-(x⁻¹ • (stabTopRight s t * Ginv))) +
        stabTopRight s t * Ginv = 0 := by
    rw [Matrix.mul_neg, Algebra.mul_smul_comm, ← Matrix.mul_assoc, upper_mul_topRight,
      Algebra.smul_mul_assoc, smul_smul, inv_mul_cancel₀ hx, one_smul, neg_add_cancel]
  have h21 : stabBotLeft p q *
        (single 0 0 x⁻¹ + single 0 1 (x⁻¹ * x⁻¹ * (c - y)) + single 1 1 x⁻¹) +
        (G : Matrix (Fin 2) (Fin 2) F) * (-(x⁻¹ • (Ginv * stabBotLeft p q))) = 0 := by
    have hGcancel : (G : Matrix (Fin 2) (Fin 2) F) * (-(x⁻¹ • (Ginv * stabBotLeft p q))) =
        -(x⁻¹ • stabBotLeft p q) := by
      rw [Matrix.mul_neg, Algebra.mul_smul_comm, ← Matrix.mul_assoc, hGG, Matrix.one_mul]
    rw [hGcancel]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stabBotLeft, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have h22 : stabBotLeft p q * (-(x⁻¹ • (stabTopRight s t * Ginv))) +
        (G : Matrix (Fin 2) (Fin 2) F) * Ginv = 1 := by
    rw [Matrix.mul_neg, Algebra.mul_smul_comm, ← Matrix.mul_assoc, botLeft_mul_topRight,
      Matrix.zero_mul, smul_zero, neg_zero, zero_add, hGG]
  rw [h11, h12, h21, h22, fromBlocks_one, reindex_fin22_one]

/-- Element of `GL (Fin 4) F` whose underlying matrix is `caseFourStabMatrix x y s t p q G`
for `x ≠ 0` and `G : GL (Fin 2) F`. -/
noncomputable def caseFourStabGL {F : Type*} [Field F] (x y s t p q : F)
    (G : GL (Fin 2) F) (hx : x ≠ 0) : GL (Fin 4) F :=
  ⟨caseFourStabMatrix x y s t p q (G : Matrix (Fin 2) (Fin 2) F),
    caseFourStabInvMatrix x y s t p q G,
    caseFourStabMatrix_mul_inv x y s t p q G hx,
    mul_eq_one_comm.mp (caseFourStabMatrix_mul_inv x y s t p q G hx)⟩

/-- Coercion of `caseFourStabGL x y s t p q G hx` to `Matrix (Fin 4) (Fin 4) F`. -/
theorem caseFourStabGL_coe {F : Type*} [Field F] (x y s t p q : F)
    (G : GL (Fin 2) F) (hx : x ≠ 0) :
    ((caseFourStabGL x y s t p q G hx : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) =
      caseFourStabMatrix x y s t p q (G : Matrix (Fin 2) (Fin 2) F) := by rfl

private lemma caseFourStabGL_inv_coe {F : Type*} [Field F] (x y s t p q : F)
    (G : GL (Fin 2) F) (hx : x ≠ 0) :
    (((caseFourStabGL x y s t p q G hx)⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) =
      caseFourStabInvMatrix x y s t p q G := by rfl

private lemma commute_jordanFourFour_iff {R : Type*} [Semiring R] {M : Matrix (Fin 4) (Fin 4) R} :
    jordanFourFour * M = M * jordanFourFour ↔
      M 1 0 = 0 ∧ M 1 1 = M 0 0 ∧ M 1 2 = 0 ∧ M 1 3 = 0 ∧ M 2 0 = 0 ∧ M 3 0 = 0 := by
  rw [jordanFourFour_def]
  constructor
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    have h01 := congr_fun (congr_fun h 0) 1
    have h02 := congr_fun (congr_fun h 0) 2
    have h03 := congr_fun (congr_fun h 0) 3
    have h21 := congr_fun (congr_fun h 2) 1
    have h31 := congr_fun (congr_fun h 3) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_four, single_apply, Fin.isValue, and_self,
      ↓reduceIte, one_mul, zero_ne_one, and_false, zero_mul, add_zero, one_ne_zero, false_and,
      zero_add, mul_one, mul_zero, Fin.reduceEq] at h00 h01 h02 h03 h21 h31
    exact ⟨h00, h01, h02, h03, h21.symm, h31.symm⟩
  · rintro ⟨h10, h11, h12, h13, h20, h30⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, h10, h11, h12, h13, h20, h30]

/-- Every `caseFourStabGL x y s t p q G hx` belongs to `matrixStab jordanFourFour`. -/
theorem caseFourStabGL_mem_matrixStab {F : Type*} [Field F] (x y s t p q : F)
    (G : GL (Fin 2) F) (hx : x ≠ 0) :
    caseFourStabGL x y s t p q G hx ∈ matrixStab (jordanFourFour (R := F)) := by
  rw [mem_matrixStab_iff_mul_eq, caseFourStabGL_coe, commute_jordanFourFour_iff]
  simp

/-- For any scalars `x, y, s, t, p, q : F` with `x ≠ 0` and any `G : GL (Fin 2) F`, there exists
`X : GL (Fin 4) F` in `matrixStab jordanFourFour` whose underlying matrix is
`caseFourStabMatrix x y s t p q G`. -/
theorem exists_gl_caseFourStabMatrix {F : Type*} [Field F] (x y s t p q : F)
    (G : GL (Fin 2) F) (hx : x ≠ 0) :
    ∃ X : GL (Fin 4) F, X ∈ matrixStab (jordanFourFour (R := F)) ∧
      (X : Matrix (Fin 4) (Fin 4) F) =
        caseFourStabMatrix x y s t p q (G : Matrix (Fin 2) (Fin 2) F) :=
  ⟨caseFourStabGL x y s t p q G hx, caseFourStabGL_mem_matrixStab x y s t p q G hx, rfl⟩

/-- Over any field `F`, an element `X : GL (Fin 4) F` fixes `jordanFourFour` under conjugation if
and only if `X` has the block form `caseFourStabMatrix x y s t p q G` for some scalars
`x, y, s, t, p, q : F` with `x ≠ 0` and some `G : GL (Fin 2) F`. -/
theorem mem_matrixStab_jordanFourFour_iff {F : Type*} [Field F] {X : GL (Fin 4) F} :
    X ∈ matrixStab (jordanFourFour (R := F)) ↔
      ∃ (x y s t p q : F) (G : GL (Fin 2) F),
        x ≠ 0 ∧
        (X : Matrix (Fin 4) (Fin 4) F) =
          caseFourStabMatrix x y s t p q (G : Matrix (Fin 2) (Fin 2) F) := by
  rw [mem_matrixStab_iff_mul_eq, commute_jordanFourFour_iff]
  constructor
  · rintro ⟨h10, h11, h12, h13, h20, h30⟩
    let M : Matrix (Fin 4) (Fin 4) F := (X : Matrix (Fin 4) (Fin 4) F)
    let Y : Matrix (Fin 4) (Fin 4) F := ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F)
    have hMY : M * Y = 1 := Units.mul_inv X
    have hYM : Y * M = 1 := Units.inv_mul X
    have hxY : M 0 0 * Y 1 1 = 1 := by
      have h := congr_fun (congr_fun hMY 1) 1
      simpa [M, Matrix.mul_apply, Fin.sum_univ_four, h10, h11, h12, h13] using h
    have hx : M 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hxY
    have hY12 : Y 1 2 = 0 := by
      have h := congr_fun (congr_fun hMY 1) 2
      simp only [M, Matrix.mul_apply, Fin.sum_univ_four, h10, h11, h12, h13, zero_mul, add_zero,
        zero_add, one_apply_ne (by decide : (1 : Fin 4) ≠ 2)] at h
      exact (mul_eq_zero.mp h).resolve_left hx
    have hY13 : Y 1 3 = 0 := by
      have h := congr_fun (congr_fun hMY 1) 3
      simp only [M, Matrix.mul_apply, Fin.sum_univ_four, h10, h11, h12, h13, zero_mul, add_zero,
        zero_add, one_apply_ne (by decide : (1 : Fin 4) ≠ 3)] at h
      exact (mul_eq_zero.mp h).resolve_left hx
    have hY20 : Y 2 0 = 0 := by
      have h := congr_fun (congr_fun hYM 2) 0
      simp only [M, Matrix.mul_apply, Fin.sum_univ_four, h10, h20, h30, mul_zero, add_zero,
        one_apply_ne (by decide : (2 : Fin 4) ≠ 0)] at h
      exact (mul_eq_zero.mp h).resolve_right hx
    have hY30 : Y 3 0 = 0 := by
      have h := congr_fun (congr_fun hYM 3) 0
      simp only [M, Matrix.mul_apply, Fin.sum_univ_four, h10, h20, h30, mul_zero, add_zero,
        one_apply_ne (by decide : (3 : Fin 4) ≠ 0)] at h
      exact (mul_eq_zero.mp h).resolve_right hx
    let G₀ : Matrix (Fin 2) (Fin 2) F := of ![![M 2 2, M 2 3], ![M 3 2, M 3 3]]
    let H₀ : Matrix (Fin 2) (Fin 2) F := of ![![Y 2 2, Y 2 3], ![Y 3 2, Y 3 3]]
    have hGH : G₀ * H₀ = 1 := by
      ext a b
      fin_cases a <;> fin_cases b
      · simpa [G₀, H₀, M, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, h20, hY12] using
          congr_fun (congr_fun hMY 2) 2
      · simpa [G₀, H₀, M, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, h20, hY13] using
          congr_fun (congr_fun hMY 2) 3
      · simpa [G₀, H₀, M, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, h30, hY12] using
          congr_fun (congr_fun hMY 3) 2
      · simpa [G₀, H₀, M, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, h30, hY13] using
          congr_fun (congr_fun hMY 3) 3
    have hHG : H₀ * G₀ = 1 := by
      ext a b
      fin_cases a <;> fin_cases b
      · simpa [G₀, H₀, M, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, hY20, h12] using
          congr_fun (congr_fun hYM 2) 2
      · simpa [G₀, H₀, M, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, hY20, h13] using
          congr_fun (congr_fun hYM 2) 3
      · simpa [G₀, H₀, M, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, hY30, h12] using
          congr_fun (congr_fun hYM 3) 2
      · simpa [G₀, H₀, M, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, hY30, h13] using
          congr_fun (congr_fun hYM 3) 3
    let G : GL (Fin 2) F := ⟨G₀, H₀, hGH, hHG⟩
    refine ⟨M 0 0, M 0 1, M 0 2, M 0 3, M 2 1, M 3 1, G, hx, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, G, G₀, h10, h11, h12, h13, h20, h30]
  · rintro ⟨x, y, s, t, p, q, G, -, hX⟩
    rw [hX]
    simp

private lemma caseFourNilCMatrix_sq {R : Type*} [Semiring R] (a sig tau l m : R)
    (M : Matrix (Fin 2) (Fin 2) R) :
    (caseFourNilCMatrix a sig tau l m M) ^ 2 =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks
          (stabTopRight sig tau * stabBotLeft l m)
          (stabTopRight sig tau * M)
          (M * stabBotLeft l m)
          (M ^ 2)) := by
  rw [caseFourNilCMatrix_def, reindex_fin22_pow, sq, fromBlocks_multiply, ← sq,
    single01_sq, zero_add, single01_mul_topRight, zero_add, botLeft_mul_single01, zero_add,
    botLeft_mul_topRight, zero_add, ← sq]

private lemma caseFourNilCMatrix_pow_four {R : Type*} [Semiring R] (a sig tau l m : R)
    (M : Matrix (Fin 2) (Fin 2) R) :
    (caseFourNilCMatrix a sig tau l m M) ^ 4 =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks
          (stabTopRight sig tau * (M ^ 2) * stabBotLeft l m)
          (stabTopRight sig tau * (M ^ 3))
          ((M ^ 3) * stabBotLeft l m)
          (M ^ 4)) := by
  have h22 : (caseFourNilCMatrix a sig tau l m M) ^ 4 =
      (caseFourNilCMatrix a sig tau l m M) ^ 2 * (caseFourNilCMatrix a sig tau l m M) ^ 2 := by
    change (caseFourNilCMatrix a sig tau l m M) ^ (2 + 2) = _
    rw [pow_add]
  have h0a : (stabTopRight sig tau * stabBotLeft l m) ^ 2 = 0 := by
    rw [sq, Matrix.mul_assoc, ← Matrix.mul_assoc (stabBotLeft l m), botLeft_mul_topRight,
      Matrix.zero_mul, Matrix.mul_zero]
  have h0b : (stabTopRight sig tau * stabBotLeft l m) * (stabTopRight sig tau * M) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (stabBotLeft l m), botLeft_mul_topRight,
      Matrix.zero_mul, Matrix.mul_zero]
  have h0c : (M * stabBotLeft l m) * (stabTopRight sig tau * stabBotLeft l m) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (stabBotLeft l m), botLeft_mul_topRight,
      Matrix.zero_mul, Matrix.mul_zero]
  have h0d : (M * stabBotLeft l m) * (stabTopRight sig tau * M) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (stabBotLeft l m), botLeft_mul_topRight,
      Matrix.zero_mul, Matrix.mul_zero]
  rw [h22, caseFourNilCMatrix_sq, reindex_fin22_mul, fromBlocks_multiply, ← sq,
    h0a, h0b, h0c, h0d, zero_add, zero_add, zero_add, zero_add]
  congr 2
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc (stabTopRight sig tau) M M, ← sq]
  · rw [Matrix.mul_assoc, ← pow_succ']
  · rw [← Matrix.mul_assoc, ← pow_succ]
  · rw [← pow_add]

/-- Over any field `F`, a `4 × 4` matrix `B` belongs to `nilC jordanFourFour` if and only if
`B = caseFourNilCMatrix a sig tau l m M` for some scalars `a, sig, tau, l, m : F` and some
`2 × 2` matrix `M` satisfying `M ^ 2 = 0`. -/
theorem mem_nilC_jordanFourFour_iff {F : Type*} [Field F] {B : Matrix (Fin 4) (Fin 4) F} :
    B ∈ nilC (jordanFourFour (R := F)) ↔
      ∃ (a sig tau l m : F) (M : Matrix (Fin 2) (Fin 2) F),
        M ^ 2 = 0 ∧ B = caseFourNilCMatrix a sig tau l m M := by
  rw [mem_nilC_iff, commute_jordanFourFour_iff]
  constructor
  · rintro ⟨hB4, h10, h11, h12, h13, h20, h30⟩
    have hpow0 : ∀ k : ℕ, (B ^ k) 0 0 = (B 0 0) ^ k ∧
        (B ^ k) 1 0 = 0 ∧ (B ^ k) 2 0 = 0 ∧ (B ^ k) 3 0 = 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rcases ih with ⟨ih0, ih1, ih2, ih3⟩
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_four, ih0, ih1, ih2, ih3, h10, h20, h30]
    have hB00_pow : (B 0 0) ^ 4 = 0 := by
      simpa [hB4] using ((hpow0 4).1).symm
    have hB00 : B 0 0 = 0 := eq_zero_of_pow_eq_zero hB00_pow
    have hB11 : B 1 1 = 0 := h11.trans hB00
    let M : Matrix (Fin 2) (Fin 2) F := of ![![B 2 2, B 2 3], ![B 3 2, B 3 3]]
    have hBeq : B = caseFourNilCMatrix (B 0 1) (B 0 2) (B 0 3) (B 2 1) (B 3 1) M := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, hB00, h10, hB11, h12, h13, h20, h30]
    have hM4 : M ^ 4 = 0 := by
      rw [hBeq, caseFourNilCMatrix_pow_four] at hB4
      ext i j
      have h := congr_fun (congr_fun hB4 (finSumFinEquiv (Sum.inr i)))
        (finSumFinEquiv (Sum.inr j))
      simpa using h
    have hM2 : M ^ 2 = 0 := isNilpotent_matrix_fin_two_iff_sq_eq_zero.mp ⟨4, hM4⟩
    exact ⟨B 0 1, B 0 2, B 0 3, B 2 1, B 3 1, M, hM2, hBeq⟩
  · rintro ⟨a, sig, tau, l, m, M, hM2, rfl⟩
    have hM3 : M ^ 3 = 0 := by rw [pow_succ, hM2, zero_mul]
    have hM4 : M ^ 4 = 0 := by rw [pow_succ, hM3, zero_mul]
    refine ⟨?_, by simp⟩
    simp [caseFourNilCMatrix_pow_four, hM2, hM3, hM4]

/-- General block conjugation formula for `X⁻¹ * B * X` when `X = caseFourStabGL 1 y s t p q G`
and `B = caseFourNilCMatrix a sig tau l m M`. -/
theorem conj_caseFourNilCMatrix_eq {F : Type*} [Field F]
    (a sig tau l m y s t p q : F) (M : Matrix (Fin 2) (Fin 2) F) (G : GL (Fin 2) F) :
    let Ginv : Matrix (Fin 2) (Fin 2) F := (G⁻¹ : GL (Fin 2) F)
    let R' : Matrix (Fin 2) (Fin 2) F :=
      (single 0 0 sig + single 0 1 tau) * (G : Matrix (Fin 2) (Fin 2) F) -
        (single 0 0 s + single 0 1 t) * Ginv * M * (G : Matrix (Fin 2) (Fin 2) F)
    let C' : Matrix (Fin 2) (Fin 2) F :=
      Ginv * ((single 0 1 l + single 1 1 m) + M * (single 0 1 p + single 1 1 q))
    let a' : F :=
      a + sig * p + tau * q -
        (((single 0 0 s + single 0 1 t : Matrix (Fin 2) (Fin 2) F) * C') 0 1)
    (((caseFourStabGL 1 y s t p q G one_ne_zero)⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) *
        caseFourNilCMatrix a sig tau l m M *
        ((caseFourStabGL 1 y s t p q G one_ne_zero : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) =
      caseFourNilCMatrix a' (R' 0 0) (R' 0 1) (C' 0 1) (C' 1 1)
        (Ginv * M * (G : Matrix (Fin 2) (Fin 2) F)) := by
  intro Ginv R' C' a'
  rw [caseFourStabGL_coe, caseFourStabGL_inv_coe, Matrix.mul_assoc, caseFourStabInvMatrix,
    caseFourNilCMatrix_def, caseFourStabMatrix_def, reindex_fin22_mul, reindex_fin22_mul,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [inv_one, one_mul, one_smul]
  let c : F := (stabTopRight s t * Ginv * stabBotLeft p q) 0 1
  let W : Matrix (Fin 2) (Fin 2) F := single 0 0 1 + single 0 1 (c - y) + single 1 1 1
  have hU1 : stabBotLeft l m * (single 0 0 (1 : F) + single 0 1 y + single 1 1 1) =
      stabBotLeft l m := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [stabBotLeft, Matrix.mul_apply, Fin.sum_univ_two]
  have hU2 : single (0 : Fin 2) 1 a * (single 0 0 (1 : F) + single 0 1 y + single 1 1 1) +
      stabTopRight sig tau * stabBotLeft p q = single 0 1 (a + sig * p + tau * q) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [stabTopRight, stabBotLeft, Matrix.mul_apply, Fin.sum_univ_two, add_assoc]
  have hC0 : ∀ i : Fin 2, C' i 0 = 0 := fun i ↦ by
    fin_cases i <;> simp [C', Matrix.mul_apply]
  have h11 : W * (single 0 1 a * (single 0 0 1 + single 0 1 y + single 1 1 1) +
        stabTopRight sig tau * stabBotLeft p q) +
        (-(stabTopRight s t * Ginv)) *
          (stabBotLeft l m * (single 0 0 1 + single 0 1 y + single 1 1 1) +
            M * stabBotLeft p q) =
      single 0 1 a' := by
    rw [hU1, hU2, Matrix.neg_mul, Matrix.mul_assoc (stabTopRight s t) Ginv]
    change W * single 0 1 (a + sig * p + tau * q) + -(stabTopRight s t * C') = single 0 1 a'
    ext i j
    fin_cases i <;> fin_cases j
    · simp [W, stabTopRight, Matrix.mul_apply, hC0]
    · simp only [W, a', Fin.zero_eta, Fin.mk_one, Fin.isValue, one_mul,
        Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, single_apply, and_self, ↓reduceIte,
        zero_ne_one, and_false, add_zero, one_ne_zero, false_and, zero_add, mul_zero,
        Matrix.neg_apply]
      ring
    · simp [W, stabTopRight, Matrix.mul_apply]
    · simp [W, stabTopRight, Matrix.mul_apply, Fin.sum_univ_two]
  have h12 : W * (single 0 1 a * stabTopRight s t +
        stabTopRight sig tau * (G : Matrix (Fin 2) (Fin 2) F)) +
        (-(stabTopRight s t * Ginv)) *
          (stabBotLeft l m * stabTopRight s t + M * (G : Matrix (Fin 2) (Fin 2) F)) =
      stabTopRight (R' 0 0) (R' 0 1) := by
    rw [single01_mul_topRight, zero_add, botLeft_mul_topRight, zero_add]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, R', stabTopRight, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_assoc,
        sub_eq_add_neg]
  have h21 : (-(Ginv * stabBotLeft p q)) *
        (single 0 1 a * (single 0 0 1 + single 0 1 y + single 1 1 1) +
          stabTopRight sig tau * stabBotLeft p q) +
        Ginv * (stabBotLeft l m * (single 0 0 1 + single 0 1 y + single 1 1 1) +
          M * stabBotLeft p q) =
      stabBotLeft (C' 0 1) (C' 1 1) := by
    rw [hU1, hU2, Matrix.neg_mul, Matrix.mul_assoc Ginv, botLeft_mul_single01, Matrix.mul_zero,
      neg_zero, zero_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C', stabBotLeft, hC0]
  have h22 : (-(Ginv * stabBotLeft p q)) *
        (single 0 1 a * stabTopRight s t +
          stabTopRight sig tau * (G : Matrix (Fin 2) (Fin 2) F)) +
        Ginv * (stabBotLeft l m * stabTopRight s t + M * (G : Matrix (Fin 2) (Fin 2) F)) =
      Ginv * M * (G : Matrix (Fin 2) (Fin 2) F) := by
    rw [single01_mul_topRight, zero_add, botLeft_mul_topRight, zero_add, Matrix.neg_mul,
      Matrix.mul_assoc Ginv, ← Matrix.mul_assoc (stabBotLeft p q), botLeft_mul_topRight,
      Matrix.zero_mul, Matrix.mul_zero, neg_zero, zero_add, Matrix.mul_assoc]
  change Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks
        (W * (single 0 1 a * (single 0 0 1 + single 0 1 y + single 1 1 1) +
          stabTopRight sig tau * stabBotLeft p q) +
          (-(stabTopRight s t * Ginv)) *
            (stabBotLeft l m * (single 0 0 1 + single 0 1 y + single 1 1 1) +
              M * stabBotLeft p q))
        (W * (single 0 1 a * stabTopRight s t +
          stabTopRight sig tau * (G : Matrix (Fin 2) (Fin 2) F)) +
          (-(stabTopRight s t * Ginv)) *
            (stabBotLeft l m * stabTopRight s t + M * (G : Matrix (Fin 2) (Fin 2) F)))
        ((-(Ginv * stabBotLeft p q)) *
          (single 0 1 a * (single 0 0 1 + single 0 1 y + single 1 1 1) +
            stabTopRight sig tau * stabBotLeft p q) +
          Ginv * (stabBotLeft l m * (single 0 0 1 + single 0 1 y + single 1 1 1) +
            M * stabBotLeft p q))
        ((-(Ginv * stabBotLeft p q)) *
          (single 0 1 a * stabTopRight s t +
            stabTopRight sig tau * (G : Matrix (Fin 2) (Fin 2) F)) +
          Ginv * (stabBotLeft l m * stabTopRight s t + M * (G : Matrix (Fin 2) (Fin 2) F)))) = _
  rw [h11, h12, h21, h22, caseFourNilCMatrix_def]

/-- Block conjugation formula specialized to `y = 0` and `M = 0`. -/
theorem conj_caseFourNilCMatrix_zero_eq {F : Type*} [Field F]
    (a sig tau l m s t p q : F) (G : GL (Fin 2) F) :
    let R' : Matrix (Fin 2) (Fin 2) F :=
      (single 0 0 sig + single 0 1 tau) * (G : Matrix (Fin 2) (Fin 2) F)
    let C' : Matrix (Fin 2) (Fin 2) F :=
      ((G⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * (single 0 1 l + single 1 1 m)
    let a' : F :=
      a + sig * p + tau * q -
        (((single 0 0 s + single 0 1 t : Matrix (Fin 2) (Fin 2) F) * C') 0 1)
    (((caseFourStabGL 1 0 s t p q G one_ne_zero)⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) *
        caseFourNilCMatrix a sig tau l m 0 *
        ((caseFourStabGL 1 0 s t p q G one_ne_zero : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) =
      caseFourNilCMatrix a' (R' 0 0) (R' 0 1) (C' 0 1) (C' 1 1) 0 := by
  intro R' C' a'
  simpa [R', C', a'] using conj_caseFourNilCMatrix_eq a sig tau l m 0 s t p q 0 G

/-- Upper-triangular element `z • 1 + single 0 1 u` of `GL (Fin 2) F` for `z ≠ 0`. -/
noncomputable def upperTriGL2 {F : Type*} [Field F] (z u : F) (hz : z ≠ 0) :
    GL (Fin 2) F :=
  ⟨z • 1 + single 0 1 u,
    z⁻¹ • 1 + single 0 1 (-(z⁻¹ ^ 2 * u)),
    by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hz]
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.add_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, single_apply,
          and_self, ↓reduceIte, zero_ne_one, and_false, add_zero, one_ne_zero, false_and, zero_add,
          mul_zero]
        calc
          z * 1 * -(z⁻¹ ^ 2 * u) + u * (z⁻¹ * 1)
              = -((z * z⁻¹) * (z⁻¹ * u)) + u * z⁻¹ := by ring
          _ = -(1 * (z⁻¹ * u)) + u * z⁻¹ := by rw [mul_inv_cancel₀ hz]
          _ = 0 := by ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hz],
    by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hz]
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.add_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, single_apply,
          and_self, ↓reduceIte, zero_ne_one, and_false, add_zero, one_ne_zero, false_and, zero_add,
          mul_zero]
        calc
          z⁻¹ * 1 * u + -(z⁻¹ ^ 2 * u) * (z * 1)
              = z⁻¹ * u - (z⁻¹ * u) * (z⁻¹ * z) := by ring
          _ = z⁻¹ * u - (z⁻¹ * u) * 1 := by rw [inv_mul_cancel₀ hz]
          _ = 0 := by ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hz]⟩

/-- Coercion of `upperTriGL2 z u hz` to `Matrix (Fin 2) (Fin 2) F`. -/
theorem upperTriGL2_coe {F : Type*} [Field F] (z u : F) (hz : z ≠ 0) :
    ((upperTriGL2 z u hz : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      z • 1 + single 0 1 u := by rfl

/-- Coercion of `(upperTriGL2 z u hz)⁻¹` to `Matrix (Fin 2) (Fin 2) F`. -/
theorem upperTriGL2_inv_coe {F : Type*} [Field F] (z u : F) (hz : z ≠ 0) :
    (((upperTriGL2 z u hz)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      z⁻¹ • 1 + single 0 1 (-(z⁻¹ ^ 2 * u)) := by rfl

/-- For any `X : GL (Fin 4) F` whose matrix equals
`caseFourStabMatrix 1 y s t p q (z • 1 + single 0 1 u)`, the `(1, 1)` entry (`0`-indexed) of
`X⁻¹` is equal to `1` and in particular is nonzero. -/
theorem inv_caseFourStabMatrix_one_apply_one_one {F : Type*} [Field F]
    {y s t p q z u : F} {X : GL (Fin 4) F}
    (hX : (X : Matrix (Fin 4) (Fin 4) F) =
      caseFourStabMatrix 1 y s t p q (z • 1 + single 0 1 u)) :
    ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) 1 1 = 1 ∧
      ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) 1 1 ≠ 0 := by
  have hmul : ((X : Matrix (Fin 4) (Fin 4) F) *
      ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F)) 1 1 = 1 := by
    rw [Units.mul_inv]
    rfl
  have h1 : ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) 1 1 = 1 := by
    simpa [hX, Matrix.mul_apply, Fin.sum_univ_four] using hmul
  exact ⟨h1, h1.symm ▸ one_ne_zero⟩

/-- Explicit stabilizer conjugation formula for `X⁻¹ * B * X` when
`B = caseFourNilCMatrix a sig tau l mu (single 0 1 1)` and
`X = caseFourStabMatrix 1 y s t p q (z • 1 + single 0 1 u)` with `z ≠ 0`. -/
theorem conj_caseFourNilCMatrix_single_eq {F : Type*} [Field F]
    (a sig tau l mu y s t p q z u : F) {X : GL (Fin 4) F} (hz : z ≠ 0)
    (hX : (X : Matrix (Fin 4) (Fin 4) F) =
      caseFourStabMatrix 1 y s t p q (z • 1 + single 0 1 u)) :
    ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) *
        caseFourNilCMatrix a sig tau l mu (single 0 1 1) *
        (X : Matrix (Fin 4) (Fin 4) F) =
      caseFourNilCMatrix
        (a - s * z⁻¹ * l + (s * z⁻¹ ^ 2 * u - t * z⁻¹) * mu +
          sig * p + (tau - s * z⁻¹) * q)
        (sig * z)
        (sig * u + tau * z - s)
        (z⁻¹ * (l - z⁻¹ * u * mu + q))
        (z⁻¹ * mu)
        (single 0 1 1) := by
  let G : GL (Fin 2) F := upperTriGL2 z u hz
  have hXeq : X = caseFourStabGL 1 y s t p q G one_ne_zero := by
    ext i j
    rw [hX]
    rfl
  rw [hXeq, conj_caseFourNilCMatrix_eq]
  let Ginv : Matrix (Fin 2) (Fin 2) F := (G⁻¹ : GL (Fin 2) F)
  have hG_coe : (G : Matrix (Fin 2) (Fin 2) F) = z • 1 + single 0 1 u :=
    upperTriGL2_coe z u hz
  have hGinv_coe : Ginv = z⁻¹ • 1 + single 0 1 (-(z⁻¹ ^ 2 * u)) :=
    upperTriGL2_inv_coe z u hz
  have hGMG : Ginv * single 0 1 1 * (G : Matrix (Fin 2) (Fin 2) F) = single 0 1 1 := by
    have hcomm : (G : Matrix (Fin 2) (Fin 2) F) * single 0 1 1 =
        single 0 1 1 * (G : Matrix (Fin 2) (Fin 2) F) := by
      rw [commute_single_zero_one_fin_two_iff, hG_coe]
      simp
    rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  let R' : Matrix (Fin 2) (Fin 2) F :=
    stabTopRight sig tau * (G : Matrix (Fin 2) (Fin 2) F) -
      stabTopRight s t * Ginv * single 0 1 1 * (G : Matrix (Fin 2) (Fin 2) F)
  let C' : Matrix (Fin 2) (Fin 2) F :=
    Ginv * (stabBotLeft l mu + single 0 1 1 * stabBotLeft p q)
  have hR' : R' = stabTopRight sig tau * (G : Matrix (Fin 2) (Fin 2) F) -
      stabTopRight s t * single 0 1 1 := by
    dsimp only [R']
    rw [Matrix.mul_assoc (stabTopRight s t), Matrix.mul_assoc (stabTopRight s t), hGMG]
  have hC01 : C' 0 1 = z⁻¹ * (l - z⁻¹ * u * mu + q) := by
    calc
      C' 0 1 = z⁻¹ * (l + q) + -(z⁻¹ ^ 2 * u * mu) := by
        simp [C', hGinv_coe, stabBotLeft, Matrix.mul_apply, Fin.sum_univ_two]
      _ = z⁻¹ * (l - z⁻¹ * u * mu + q) := by ring
  have hC11 : C' 1 1 = z⁻¹ * mu := by
    simp [C', hGinv_coe, stabBotLeft, Matrix.mul_apply, Fin.sum_univ_two]
  have ha' : a + sig * p + tau * q - (stabTopRight s t * C') 0 1 =
      a - s * z⁻¹ * l + (s * z⁻¹ ^ 2 * u - t * z⁻¹) * mu +
        sig * p + (tau - s * z⁻¹) * q := by
    have htopC : (stabTopRight s t * C') 0 1 = s * C' 0 1 + t * C' 1 1 := by
      simp [stabTopRight, Matrix.mul_apply, Fin.sum_univ_two]
    rw [htopC, hC01, hC11]
    ring
  have hR00 : R' 0 0 = sig * z := by
    rw [hR', hG_coe]
    simp [stabTopRight, Matrix.mul_apply, Fin.sum_univ_two]
  have hR01 : R' 0 1 = sig * u + tau * z - s := by
    rw [hR', hG_coe]
    simp [stabTopRight, Matrix.mul_apply, Fin.sum_univ_two]
  change caseFourNilCMatrix (a + sig * p + tau * q - (stabTopRight s t * C') 0 1)
      (R' 0 0) (R' 0 1) (C' 0 1) (C' 1 1)
      (Ginv * single 0 1 1 * (G : Matrix (Fin 2) (Fin 2) F)) = _
  rw [ha', hR00, hR01, hC01, hC11, hGMG]

end StabAndNilC

end Papers.arxiv_2303_15862
