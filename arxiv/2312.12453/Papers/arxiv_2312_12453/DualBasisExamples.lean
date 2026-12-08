module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, Dario Stein, "Overdrawing Urns
   using Categories of Signed Probabilities", arXiv:2312.12453,
   https://arxiv.org/abs/2312.12453, DOI: https://doi.org/10.4204/EPTCS.397.11. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12453.SignedAndDualBasis

/-!
# Explicit Dual Multinomial Basis Examples

Formalizes Appendix A, Example `BaseCoefficientEx`, and the explicit dual basis polynomial
`D_{1|0⟩ + 1|1⟩ + 1|2⟩}` in `HP 3 3` (supporting `SgnHypergeomEx`) for Bart Jacobs and Dario
Stein, *Overdrawing Urns using Categories of Signed Probabilities* (`arXiv:2312.12453`, EPTCS 397,
2023, pp. 172–189).

All results are proved under standard Lean axioms.

## Main declarations

* `BaseCoefficientEx` (`n = 3, K = 2`):
  `Papers.arxiv_2312_12453.mlt32M00`, `Papers.arxiv_2312_12453.mlt32M01`,
  `Papers.arxiv_2312_12453.mlt32M11`, `Papers.arxiv_2312_12453.mlt32M02`,
  `Papers.arxiv_2312_12453.mlt32M12`, `Papers.arxiv_2312_12453.mlt32M22`,
  `Papers.arxiv_2312_12453.mlt32EquivFin6`, `Papers.arxiv_2312_12453.card_mlt32`,
  `Papers.arxiv_2312_12453.fsMat32`, `Papers.arxiv_2312_12453.fsMat32_eq_factSumMat`,
  `Papers.arxiv_2312_12453.fsInvMat32`, `Papers.arxiv_2312_12453.fsMat32_mul_fsInvMat32`,
  `Papers.arxiv_2312_12453.factSumMat32_inv_eq`,
  `Papers.arxiv_2312_12453.fsInvMat32_zero_one_neg`,
  `Papers.arxiv_2312_12453.eval_dualMultinomialPoly_mlt32_00`,
  `Papers.arxiv_2312_12453.eval_dualMultinomialPoly_mlt32_01`,
  `Papers.arxiv_2312_12453.eval_dualMultinomialPoly_mlt32_11`,
  `Papers.arxiv_2312_12453.eval_dualMultinomialPoly_mlt32_02`,
  `Papers.arxiv_2312_12453.eval_dualMultinomialPoly_mlt32_12`,
  `Papers.arxiv_2312_12453.eval_dualMultinomialPoly_mlt32_22`,
  `Papers.arxiv_2312_12453.sum_eval_dualMultinomialPoly_mlt32`,
  `Papers.arxiv_2312_12453.sum_eval_dualMultinomialPoly_mlt32_eq_twelve`.
* Explicit degree-3 dual basis vector for `1|0⟩ + 1|1⟩ + 1|2⟩`:
  `Papers.arxiv_2312_12453.urn111`, `Papers.arxiv_2312_12453.mlt33EquivFin10`,
  `Papers.arxiv_2312_12453.eval_dualMultinomialPoly_urn111`.

## Source correspondence

From `act_main.tex` (`arXiv:2312.12453`):
* Appendix A, Example:
  enumeration `mlt32M00`..`mlt32M22`, `mlt32EquivFin6`, and `card_mlt32`; matrices `fsMat32` and
  `fsInvMat32`, inversion `fsMat32_mul_fsInvMat32` and `factSumMat32_inv_eq`, negative-entry
  witness `fsInvMat32_zero_one_neg`, explicit formulas
  `eval_dualMultinomialPoly_mlt32_{00,01,11,02,12,22}`, and simplex-sum verification
  `sum_eval_dualMultinomialPoly_mlt32`, `sum_eval_dualMultinomialPoly_mlt32_eq_twelve`.
* Supporting `SgnHypergeomEx`: `urn111` (`1|0⟩ + 1|1⟩ + 1|2⟩`) and its explicit dual basis
  polynomial `eval_dualMultinomialPoly_urn111`.

## Formalization Notes

None.
-/

public section

open Finset MvPolynomial
open scoped BigOperators Nat RealInnerProductSpace InnerProductSpace Matrix

namespace Papers.arxiv_2312_12453

/-! ### Computable integer tables for `n = 3, K = 2` and `n = 3, K = 3` -/

private def vec3 (a b c : ℕ) : Fin 3 → ℕ
  | 0 => a
  | 1 => b
  | 2 => c

private def mlt32Tuple : Fin 6 → Fin 3 → ℕ
  | 0 => vec3 2 0 0
  | 1 => vec3 1 1 0
  | 2 => vec3 0 2 0
  | 3 => vec3 1 0 1
  | 4 => vec3 0 1 1
  | 5 => vec3 0 0 2

private def fsEntry32 : Fin 6 → Fin 6 → ℕ
  | 0, 0 => 24 | 0, 1 => 6  | 0, 2 => 4  | 0, 3 => 6  | 0, 4 => 2  | 0, 5 => 4
  | 1, 0 => 6  | 1, 1 => 4  | 1, 2 => 6  | 1, 3 => 2  | 1, 4 => 2  | 1, 5 => 2
  | 2, 0 => 4  | 2, 1 => 6  | 2, 2 => 24 | 2, 3 => 2  | 2, 4 => 6  | 2, 5 => 4
  | 3, 0 => 6  | 3, 1 => 2  | 3, 2 => 2  | 3, 3 => 4  | 3, 4 => 2  | 3, 5 => 6
  | 4, 0 => 2  | 4, 1 => 2  | 4, 2 => 6  | 4, 3 => 2  | 4, 4 => 4  | 4, 5 => 6
  | 5, 0 => 4  | 5, 1 => 2  | 5, 2 => 4  | 5, 3 => 6  | 5, 4 => 6  | 5, 5 => 24

private def fsInvNum32 : Fin 6 → Fin 6 → ℤ
  | 0, 0 => 6  | 0, 1 => -8 | 0, 2 => 1  | 0, 3 => -8 | 0, 4 => 2  | 0, 5 => 1
  | 1, 0 => -8 | 1, 1 => 44 | 1, 2 => -8 | 1, 3 => -6 | 1, 4 => -6 | 1, 5 => 2
  | 2, 0 => 1  | 2, 1 => -8 | 2, 2 => 6  | 2, 3 => 2  | 2, 4 => -8 | 2, 5 => 1
  | 3, 0 => -8 | 3, 1 => -6 | 3, 2 => 2  | 3, 3 => 44 | 3, 4 => -6 | 3, 5 => -8
  | 4, 0 => 2  | 4, 1 => -6 | 4, 2 => -8 | 4, 3 => -6 | 4, 4 => 44 | 4, 5 => -8
  | 5, 0 => 1  | 5, 1 => 2  | 5, 2 => 1  | 5, 3 => -8 | 5, 4 => -8 | 5, 5 => 6

private lemma fsEntry32_eq_fact (i j : Fin 6) :
    fsEntry32 i j =
      (mlt32Tuple i 0 + mlt32Tuple j 0)! *
      (mlt32Tuple i 1 + mlt32Tuple j 1)! *
      (mlt32Tuple i 2 + mlt32Tuple j 2)! := by
  revert i j; decide

private lemma sum_fsEntry32_mul_fsInvNum32 (i j : Fin 6) :
    ∑ k : Fin 6, (fsEntry32 i k : ℤ) * fsInvNum32 k j = if i = j then 60 else 0 := by
  revert i j; decide

private def mlt33Tuple : Fin 10 → Fin 3 → ℕ
  | 0 => vec3 3 0 0
  | 1 => vec3 0 3 0
  | 2 => vec3 0 0 3
  | 3 => vec3 2 1 0
  | 4 => vec3 1 2 0
  | 5 => vec3 2 0 1
  | 6 => vec3 1 0 2
  | 7 => vec3 0 2 1
  | 8 => vec3 0 1 2
  | 9 => vec3 1 1 1

private def mlt33CoeffNat (i : Fin 10) : ℕ :=
  6 / ((mlt33Tuple i 0)! * (mlt33Tuple i 1)! * (mlt33Tuple i 2)!)

private def urn111Coeff : Fin 10 → ℤ
  | 0 | 1 | 2 => 100
  | 3 | 4 | 5 | 6 | 7 | 8 => -540
  | 9 => 4800

private lemma urn111_inner_int (i : Fin 10) :
    (mlt33CoeffNat i : ℤ) *
      ∑ j : Fin 10, urn111Coeff j *
        (((mlt33Tuple i 0 + mlt33Tuple j 0)! *
          (mlt33Tuple i 1 + mlt33Tuple j 1)! *
          (mlt33Tuple i 2 + mlt33Tuple j 2)! : ℕ) : ℤ) =
      if i = 9 then 40320 else 0 := by
  revert i; decide

noncomputable section

/-! ### Helper lemmas for multisets on `Fin 3` -/

private def mkMlt3 {K : ℕ} (a b c : ℕ) (h : a + b + c = K) : MltK (Fin 3) K :=
  ⟨Finsupp.equivFunOnFinite.symm (vec3 a b c), by
    rw [mltSize_eq_sum_fintype, Fin.sum_univ_three]
    simpa [vec3] using h⟩

private lemma mkMlt3_apply {K : ℕ} (a b c : ℕ) (h : a + b + c = K) (x : Fin 3) :
    (mkMlt3 a b c h).1 x = vec3 a b c x := by
  simp [mkMlt3]

private lemma mltFact_fin3 (m : Fin 3 →₀ ℕ) :
    mltFact m = (m 0)! * (m 1)! * (m 2)! := by
  rw [mltFact_eq_prod_fintype, Fin.prod_univ_three]

private lemma mltFact_add_fin3 (u v : Fin 3 →₀ ℕ) :
    mltFact (u + v) = (u 0 + v 0)! * (u 1 + v 1)! * (u 2 + v 2)! := by
  rw [mltFact_fin3]
  simp

private lemma mltCoeff_fin3 {K : ℕ} (m : MltK (Fin 3) K) :
    mltCoeff m.1 = K ! / ((m.1 0)! * (m.1 1)! * (m.1 2)!) := by
  rw [mltCoeff_def, m.2, mltFact_fin3]

private lemma eval_monomialVec_fin3 {K : ℕ} (m : MltK (Fin 3) K) (r : Fin 3 → ℝ) :
    MvPolynomial.eval r (monomialVec m).1.1 = r 0 ^ m.1 0 * r 1 ^ m.1 1 * r 2 ^ m.1 2 := by
  rw [eval_monomialVec, Fin.prod_univ_three]

/-! ### Example `BaseCoefficientEx`: `M[2](Fin 3)` and matrices `FS`, `FS⁻¹` -/

section BaseCoefficientExample

/-- The multiset `2|0⟩ ∈ M[2](Fin 3)` (`BaseCoefficientEx`). -/
def mlt32M00 : MltK (Fin 3) 2 := mkMlt3 2 0 0 rfl

/-- The multiset `1|0⟩ + 1|1⟩ ∈ M[2](Fin 3)` (`BaseCoefficientEx`). -/
def mlt32M01 : MltK (Fin 3) 2 := mkMlt3 1 1 0 rfl

/-- The multiset `2|1⟩ ∈ M[2](Fin 3)` (`BaseCoefficientEx`). -/
def mlt32M11 : MltK (Fin 3) 2 := mkMlt3 0 2 0 rfl

/-- The multiset `1|0⟩ + 1|2⟩ ∈ M[2](Fin 3)` (`BaseCoefficientEx`). -/
def mlt32M02 : MltK (Fin 3) 2 := mkMlt3 1 0 1 rfl

/-- The multiset `1|1⟩ + 1|2⟩ ∈ M[2](Fin 3)` (`BaseCoefficientEx`). -/
def mlt32M12 : MltK (Fin 3) 2 := mkMlt3 0 1 1 rfl

/-- The multiset `2|2⟩ ∈ M[2](Fin 3)` (`BaseCoefficientEx`). -/
def mlt32M22 : MltK (Fin 3) 2 := mkMlt3 0 0 2 rfl

@[simp] theorem mlt32_00_apply_zero : mlt32M00.1 0 = 2 := mkMlt3_apply 2 0 0 rfl 0
@[simp] theorem mlt32_00_apply_one : mlt32M00.1 1 = 0 := mkMlt3_apply 2 0 0 rfl 1
@[simp] theorem mlt32_00_apply_two : mlt32M00.1 2 = 0 := mkMlt3_apply 2 0 0 rfl 2

@[simp] theorem mlt32_01_apply_zero : mlt32M01.1 0 = 1 := mkMlt3_apply 1 1 0 rfl 0
@[simp] theorem mlt32_01_apply_one : mlt32M01.1 1 = 1 := mkMlt3_apply 1 1 0 rfl 1
@[simp] theorem mlt32_01_apply_two : mlt32M01.1 2 = 0 := mkMlt3_apply 1 1 0 rfl 2

@[simp] theorem mlt32_11_apply_zero : mlt32M11.1 0 = 0 := mkMlt3_apply 0 2 0 rfl 0
@[simp] theorem mlt32_11_apply_one : mlt32M11.1 1 = 2 := mkMlt3_apply 0 2 0 rfl 1
@[simp] theorem mlt32_11_apply_two : mlt32M11.1 2 = 0 := mkMlt3_apply 0 2 0 rfl 2

@[simp] theorem mlt32_02_apply_zero : mlt32M02.1 0 = 1 := mkMlt3_apply 1 0 1 rfl 0
@[simp] theorem mlt32_02_apply_one : mlt32M02.1 1 = 0 := mkMlt3_apply 1 0 1 rfl 1
@[simp] theorem mlt32_02_apply_two : mlt32M02.1 2 = 1 := mkMlt3_apply 1 0 1 rfl 2

@[simp] theorem mlt32_12_apply_zero : mlt32M12.1 0 = 0 := mkMlt3_apply 0 1 1 rfl 0
@[simp] theorem mlt32_12_apply_one : mlt32M12.1 1 = 1 := mkMlt3_apply 0 1 1 rfl 1
@[simp] theorem mlt32_12_apply_two : mlt32M12.1 2 = 1 := mkMlt3_apply 0 1 1 rfl 2

@[simp] theorem mlt32_22_apply_zero : mlt32M22.1 0 = 0 := mkMlt3_apply 0 0 2 rfl 0
@[simp] theorem mlt32_22_apply_one : mlt32M22.1 1 = 0 := mkMlt3_apply 0 0 2 rfl 1
@[simp] theorem mlt32_22_apply_two : mlt32M22.1 2 = 2 := mkMlt3_apply 0 0 2 rfl 2

private def mlt32OfFin6 : Fin 6 → MltK (Fin 3) 2
  | 0 => mlt32M00
  | 1 => mlt32M01
  | 2 => mlt32M11
  | 3 => mlt32M02
  | 4 => mlt32M12
  | 5 => mlt32M22

private def mlt32ToFin6 (m : MltK (Fin 3) 2) : Fin 6 :=
  match m.1 0, m.1 1 with
  | 2, 0 => 0
  | 1, 1 => 1
  | 0, 2 => 2
  | 1, 0 => 3
  | 0, 1 => 4
  | _, _ => 5

/-- Explicit enumeration of `M[2](Fin 3)` in the exact order of `BaseCoefficientEx`:
`2|0⟩`, `1|0⟩ + 1|1⟩`, `2|1⟩`, `1|0⟩ + 1|2⟩`, `1|1⟩ + 1|2⟩`, `2|2⟩`. -/
def mlt32EquivFin6 : Fin 6 ≃ MltK (Fin 3) 2 where
  toFun := mlt32OfFin6
  invFun := mlt32ToFin6
  left_inv i := by
    fin_cases i <;> simp [mlt32OfFin6, mlt32ToFin6]
  right_inv m := by
    have hm : m.1 0 + m.1 1 + m.1 2 = 2 := by
      have h := m.2
      rw [mltSize_eq_sum_fintype, Fin.sum_univ_three] at h
      exact h
    dsimp only [mlt32ToFin6]
    match h0 : m.1 0, h1 : m.1 1 with
    | 2, 0 =>
      apply Subtype.ext; ext x; fin_cases x <;> simp [mlt32OfFin6] <;> omega
    | 1, 1 =>
      apply Subtype.ext; ext x; fin_cases x <;> simp [mlt32OfFin6] <;> omega
    | 0, 2 =>
      apply Subtype.ext; ext x; fin_cases x <;> simp [mlt32OfFin6] <;> omega
    | 1, 0 =>
      apply Subtype.ext; ext x; fin_cases x <;> simp [mlt32OfFin6] <;> omega
    | 0, 1 =>
      apply Subtype.ext; ext x; fin_cases x <;> simp [mlt32OfFin6] <;> omega
    | 0, 0 =>
      apply Subtype.ext; ext x; fin_cases x <;> simp [mlt32OfFin6] <;> omega
    | a + 3, _ | _, b + 3 | 2, b + 1 | 1, b + 2 =>
      omega

@[simp] theorem mlt32EquivFin6_zero : mlt32EquivFin6 0 = mlt32M00 := by rfl
@[simp] theorem mlt32EquivFin6_one : mlt32EquivFin6 1 = mlt32M01 := by rfl
@[simp] theorem mlt32EquivFin6_two : mlt32EquivFin6 2 = mlt32M11 := by rfl
@[simp] theorem mlt32EquivFin6_three : mlt32EquivFin6 3 = mlt32M02 := by rfl
@[simp] theorem mlt32EquivFin6_four : mlt32EquivFin6 4 = mlt32M12 := by rfl
@[simp] theorem mlt32EquivFin6_five : mlt32EquivFin6 5 = mlt32M22 := by rfl

/-- Cardinality `|M[2](Fin 3)| = 6` (`BaseCoefficientEx`). -/
theorem card_mlt32 : Fintype.card (MltK (Fin 3) 2) = 6 := by
  simpa using Fintype.card_congr mlt32EquivFin6.symm

private lemma mlt32EquivFin6_apply (i : Fin 6) (x : Fin 3) :
    (mlt32EquivFin6 i).1 x = mlt32Tuple i x := by
  fin_cases i <;> fin_cases x <;> simp [mlt32Tuple, vec3]

/-- The explicit `6 × 6` factorial-of-sums matrix `FS` for `n = 3, K = 2`
(`BaseCoefficientEx`). -/
def fsMat32 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ (fsEntry32 i j : ℝ)

/-- Entrywise identification of `fsMat32` with `factSumMat 3 2` under `mlt32EquivFin6`
(`BaseCoefficientEx`). -/
theorem fsMat32_eq_factSumMat (i j : Fin 6) :
    fsMat32 i j = factSumMat 3 2 (mlt32EquivFin6 i) (mlt32EquivFin6 j) := by
  rw [fsMat32, Matrix.of_apply, factSumMat_apply, mltFact_add_fin3]
  simp_rw [mlt32EquivFin6_apply]
  exact_mod_cast fsEntry32_eq_fact i j

/-- The explicit inverse matrix `FS⁻¹` for `n = 3, K = 2` (`BaseCoefficientEx`). -/
def fsInvMat32 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ (fsInvNum32 i j : ℝ) / 60

/-- Matrix product verification `FS · FS⁻¹ = I` (`BaseCoefficientEx`). -/
theorem fsMat32_mul_fsInvMat32 : fsMat32 * fsInvMat32 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : ∑ k : Fin 6, fsMat32 i k * fsInvMat32 k j =
      ((∑ k : Fin 6, (fsEntry32 i k : ℤ) * fsInvNum32 k j : ℤ) : ℝ) / 60 := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [fsMat32, fsInvMat32, mul_div_assoc]
  rw [hsum, sum_fsEntry32_mul_fsInvNum32 i j]
  split_ifs <;> norm_num

/-- Entrywise identification of `(factSumMat 3 2)⁻¹` with `fsInvMat32` (`BaseCoefficientEx`). -/
theorem factSumMat32_inv_eq (i j : Fin 6) :
    (factSumMat 3 2)⁻¹ (mlt32EquivFin6 i) (mlt32EquivFin6 j) = fsInvMat32 i j := by
  let B : Matrix (MltK (Fin 3) 2) (MltK (Fin 3) 2) ℝ :=
    fsInvMat32.submatrix mlt32EquivFin6.symm mlt32EquivFin6.symm
  have hmul : factSumMat 3 2 * B = 1 := by
    ext u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    let a : Fin 6 := mlt32EquivFin6.symm u
    let b : Fin 6 := mlt32EquivFin6.symm v
    have hsum : ∑ w : MltK (Fin 3) 2, factSumMat 3 2 u w * B w v =
        ∑ k : Fin 6, fsMat32 a k * fsInvMat32 k b := by
      refine (Fintype.sum_equiv mlt32EquivFin6 _ _ fun k ↦ ?_).symm
      rw [fsMat32_eq_factSumMat]
      simp [B, a, b]
    rw [hsum]
    have hprod := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ ↦ M a b) fsMat32_mul_fsInvMat32
    rw [Matrix.mul_apply, Matrix.one_apply] at hprod
    rw [hprod]
    by_cases huv : u = v
    · subst huv
      simp [a, b]
    · have hab : a ≠ b := fun h ↦ huv (mlt32EquivFin6.symm.injective h)
      simp [huv, hab]
  have hEq : (factSumMat 3 2)⁻¹ = B := Matrix.inv_eq_right_inv hmul
  simpa [B] using congrArg (fun M : Matrix _ _ ℝ ↦ M (mlt32EquivFin6 i) (mlt32EquivFin6 j)) hEq

/-- Negative entries occur in `FS⁻¹` (`BaseCoefficientEx`): specifically `(FS⁻¹)_{0, 1} < 0`. -/
theorem fsInvMat32_zero_one_neg : fsInvMat32 0 1 < 0 := by
  simp only [fsInvMat32, Matrix.of_apply, fsInvNum32]
  norm_num

private lemma mltCoeff_mlt32_00 : mltCoeff mlt32M00.1 = 1 := by
  rw [mltCoeff_fin3]; simp
private lemma mltCoeff_mlt32_01 : mltCoeff mlt32M01.1 = 2 := by
  rw [mltCoeff_fin3]; simp
private lemma mltCoeff_mlt32_11 : mltCoeff mlt32M11.1 = 1 := by
  rw [mltCoeff_fin3]; simp
private lemma mltCoeff_mlt32_02 : mltCoeff mlt32M02.1 = 2 := by
  rw [mltCoeff_fin3]; simp
private lemma mltCoeff_mlt32_12 : mltCoeff mlt32M12.1 = 2 := by
  rw [mltCoeff_fin3]; simp
private lemma mltCoeff_mlt32_22 : mltCoeff mlt32M22.1 = 1 := by
  rw [mltCoeff_fin3]; simp

private lemma eval_dualMultinomialPoly_mlt32 (j : Fin 6) (r : Fin 3 → ℝ) :
    MvPolynomial.eval r (dualMultinomialPoly (mlt32EquivFin6 j)) =
      ∑ i : Fin 6,
        ((720 : ℝ) / (mltCoeff (mlt32EquivFin6 j).1 : ℝ)) * fsInvMat32 i j *
          (r 0 ^ mlt32Tuple i 0 * r 1 ^ mlt32Tuple i 1 * r 2 ^ mlt32Tuple i 2) := by
  rw [dualMultinomialPoly_def, dualMultinomialVec_eq_sum_monomialVec,
    SimplexHomogPoly.toSubmodule_finsetSum, eval_sum]
  refine (Fintype.sum_equiv mlt32EquivFin6 _ _ fun i ↦ ?_).symm
  rw [SimplexHomogPoly.toSubmodule_smul, SetLike.val_smul, smul_eval,
    dualCoeffMat_apply, factSumMat32_inv_eq, eval_monomialVec_fin3]
  simp_rw [mlt32EquivFin6_apply]
  have hfac : (((2 * 2 + 3 - 1)! : ℕ) : ℝ) = 720 := by norm_num
  rw [hfac]

/-- Explicit dual basis polynomial `D_{2|0⟩}` (`BaseCoefficientEx`). -/
theorem eval_dualMultinomialPoly_mlt32_00 (r : Fin 3 → ℝ) :
    MvPolynomial.eval r (dualMultinomialPoly mlt32M00) =
      72 * r 0 ^ 2 - 96 * r 0 * r 1 + 12 * r 1 ^ 2 -
        96 * r 0 * r 2 + 24 * r 1 * r 2 + 12 * r 2 ^ 2 := by
  rw [← mlt32EquivFin6_zero, eval_dualMultinomialPoly_mlt32]
  simp only [Fin.sum_univ_six, fsInvMat32, Matrix.of_apply, fsInvNum32, mlt32Tuple, vec3,
    mlt32EquivFin6_zero, mltCoeff_mlt32_00, Nat.cast_one, Int.cast_ofNat, Int.cast_neg]
  ring

/-- Explicit dual basis polynomial `D_{1|0⟩ + 1|1⟩}` (`BaseCoefficientEx`). -/
theorem eval_dualMultinomialPoly_mlt32_01 (r : Fin 3 → ℝ) :
    MvPolynomial.eval r (dualMultinomialPoly mlt32M01) =
      -48 * r 0 ^ 2 + 264 * r 0 * r 1 - 48 * r 1 ^ 2 -
        36 * r 0 * r 2 - 36 * r 1 * r 2 + 12 * r 2 ^ 2 := by
  rw [← mlt32EquivFin6_one, eval_dualMultinomialPoly_mlt32]
  simp only [Fin.sum_univ_six, fsInvMat32, Matrix.of_apply, fsInvNum32, mlt32Tuple, vec3,
    mlt32EquivFin6_one, mltCoeff_mlt32_01, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
  ring

/-- Explicit dual basis polynomial `D_{2|1⟩}` (`BaseCoefficientEx`). -/
theorem eval_dualMultinomialPoly_mlt32_11 (r : Fin 3 → ℝ) :
    MvPolynomial.eval r (dualMultinomialPoly mlt32M11) =
      12 * r 0 ^ 2 - 96 * r 0 * r 1 + 72 * r 1 ^ 2 +
        24 * r 0 * r 2 - 96 * r 1 * r 2 + 12 * r 2 ^ 2 := by
  rw [← mlt32EquivFin6_two, eval_dualMultinomialPoly_mlt32]
  simp only [Fin.sum_univ_six, fsInvMat32, Matrix.of_apply, fsInvNum32, mlt32Tuple, vec3,
    mlt32EquivFin6_two, mltCoeff_mlt32_11, Nat.cast_one, Int.cast_ofNat, Int.cast_neg]
  ring

/-- Explicit dual basis polynomial `D_{1|0⟩ + 1|2⟩}` (`BaseCoefficientEx`). -/
theorem eval_dualMultinomialPoly_mlt32_02 (r : Fin 3 → ℝ) :
    MvPolynomial.eval r (dualMultinomialPoly mlt32M02) =
      -48 * r 0 ^ 2 - 36 * r 0 * r 1 + 12 * r 1 ^ 2 +
        264 * r 0 * r 2 - 36 * r 1 * r 2 - 48 * r 2 ^ 2 := by
  rw [← mlt32EquivFin6_three, eval_dualMultinomialPoly_mlt32]
  simp only [Fin.sum_univ_six, fsInvMat32, Matrix.of_apply, fsInvNum32, mlt32Tuple, vec3,
    mlt32EquivFin6_three, mltCoeff_mlt32_02, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
  ring

/-- Explicit dual basis polynomial `D_{1|1⟩ + 1|2⟩}` (`BaseCoefficientEx`). -/
theorem eval_dualMultinomialPoly_mlt32_12 (r : Fin 3 → ℝ) :
    MvPolynomial.eval r (dualMultinomialPoly mlt32M12) =
      12 * r 0 ^ 2 - 36 * r 0 * r 1 - 48 * r 1 ^ 2 -
        36 * r 0 * r 2 + 264 * r 1 * r 2 - 48 * r 2 ^ 2 := by
  rw [← mlt32EquivFin6_four, eval_dualMultinomialPoly_mlt32]
  simp only [Fin.sum_univ_six, fsInvMat32, Matrix.of_apply, fsInvNum32, mlt32Tuple, vec3,
    mlt32EquivFin6_four, mltCoeff_mlt32_12, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
  ring

/-- Explicit dual basis polynomial `D_{2|2⟩}` (`BaseCoefficientEx`). -/
theorem eval_dualMultinomialPoly_mlt32_22 (r : Fin 3 → ℝ) :
    MvPolynomial.eval r (dualMultinomialPoly mlt32M22) =
      12 * r 0 ^ 2 + 24 * r 0 * r 1 + 12 * r 1 ^ 2 -
        96 * r 0 * r 2 - 96 * r 1 * r 2 + 72 * r 2 ^ 2 := by
  rw [← mlt32EquivFin6_five, eval_dualMultinomialPoly_mlt32]
  simp only [Fin.sum_univ_six, fsInvMat32, Matrix.of_apply, fsInvNum32, mlt32Tuple, vec3,
    mlt32EquivFin6_five, mltCoeff_mlt32_22, Nat.cast_one, Int.cast_ofNat, Int.cast_neg]
  ring

/-- Concrete sum of the six dual basis polynomials (`BaseCoefficientEx`):
`∑_{φ ∈ M[2](Fin 3)} D_φ(r) = 12 (r₀ + r₁ + r₂)²`. -/
theorem sum_eval_dualMultinomialPoly_mlt32 (r : Fin 3 → ℝ) :
    ∑ u : MltK (Fin 3) 2, MvPolynomial.eval r (dualMultinomialPoly u) =
      12 * (r 0 + r 1 + r 2) ^ 2 := by
  rw [← Fintype.sum_equiv mlt32EquivFin6 _ _ fun _ ↦ rfl, Fin.sum_univ_six]
  simp only [mlt32EquivFin6_zero, mlt32EquivFin6_one, mlt32EquivFin6_two, mlt32EquivFin6_three,
    mlt32EquivFin6_four, mlt32EquivFin6_five, eval_dualMultinomialPoly_mlt32_00,
    eval_dualMultinomialPoly_mlt32_01, eval_dualMultinomialPoly_mlt32_11,
    eval_dualMultinomialPoly_mlt32_02, eval_dualMultinomialPoly_mlt32_12,
    eval_dualMultinomialPoly_mlt32_22]
  ring

/-- Concrete simplex-sum check (`BaseCoefficientEx`, verifying `DualBaseSumProp` for `n = 3`,
`K = 2`): when `r₀ + r₁ + r₂ = 1`, `∑_{φ ∈ M[2](Fin 3)} D_φ(r) = 12`. -/
theorem sum_eval_dualMultinomialPoly_mlt32_eq_twelve {r : Fin 3 → ℝ}
    (hr : r 0 + r 1 + r 2 = 1) :
    ∑ u : MltK (Fin 3) 2, MvPolynomial.eval r (dualMultinomialPoly u) = 12 := by
  rw [sum_eval_dualMultinomialPoly_mlt32, hr]
  norm_num

end BaseCoefficientExample

/-! ### Explicit dual basis polynomial for `1|0⟩ + 1|1⟩ + 1|2⟩ ∈ M[3](Fin 3)` -/

section Urn111DualBasis

/-- The balanced three-color urn `1|0⟩ + 1|1⟩ + 1|2⟩ ∈ M[3](Fin 3)` (`SgnHypergeomEx`). -/
def urn111 : MltK (Fin 3) 3 :=
  ⟨onesMlt (Fin 3), by simp⟩

@[simp]
theorem urn111_apply (i : Fin 3) : urn111.1 i = 1 := by
  simp [urn111]

private def mlt33OfFin10 : Fin 10 → MltK (Fin 3) 3
  | 0 => mkMlt3 3 0 0 rfl
  | 1 => mkMlt3 0 3 0 rfl
  | 2 => mkMlt3 0 0 3 rfl
  | 3 => mkMlt3 2 1 0 rfl
  | 4 => mkMlt3 1 2 0 rfl
  | 5 => mkMlt3 2 0 1 rfl
  | 6 => mkMlt3 1 0 2 rfl
  | 7 => mkMlt3 0 2 1 rfl
  | 8 => mkMlt3 0 1 2 rfl
  | 9 => urn111

private def mlt33ToFin10 (m : MltK (Fin 3) 3) : Fin 10 :=
  match m.1 0, m.1 1 with
  | 3, 0 => 0
  | 0, 3 => 1
  | 0, 0 => 2
  | 2, 1 => 3
  | 1, 2 => 4
  | 2, 0 => 5
  | 1, 0 => 6
  | 0, 2 => 7
  | 0, 1 => 8
  | _, _ => 9

/-- Explicit enumeration of the 10 multisets in `M[3](Fin 3)`, placing `urn111` at index `9`. -/
def mlt33EquivFin10 : Fin 10 ≃ MltK (Fin 3) 3 where
  toFun := mlt33OfFin10
  invFun := mlt33ToFin10
  left_inv i := by
    fin_cases i <;> simp [mlt33OfFin10, mlt33ToFin10, mkMlt3_apply, vec3]
  right_inv m := by
    have hm : m.1 0 + m.1 1 + m.1 2 = 3 := by
      have h := m.2
      rw [mltSize_eq_sum_fintype, Fin.sum_univ_three] at h
      exact h
    dsimp only [mlt33ToFin10]
    match h0 : m.1 0, h1 : m.1 1 with
    | 3, 0 =>
      apply Subtype.ext; ext x; fin_cases x <;> simp [mlt33OfFin10, mkMlt3_apply, vec3] <;> omega
    | 0, 3 =>
      apply Subtype.ext; ext x; fin_cases x <;> simp [mlt33OfFin10, mkMlt3_apply, vec3] <;> omega
    | 0, 0 =>
      apply Subtype.ext; ext x; fin_cases x <;> simp [mlt33OfFin10, mkMlt3_apply, vec3] <;> omega
    | 2, 1 =>
      apply Subtype.ext; ext x; fin_cases x <;> simp [mlt33OfFin10, mkMlt3_apply, vec3] <;> omega
    | 1, 2 =>
      apply Subtype.ext; ext x; fin_cases x <;> simp [mlt33OfFin10, mkMlt3_apply, vec3] <;> omega
    | 2, 0 =>
      apply Subtype.ext; ext x; fin_cases x <;> simp [mlt33OfFin10, mkMlt3_apply, vec3] <;> omega
    | 1, 0 =>
      apply Subtype.ext; ext x; fin_cases x <;> simp [mlt33OfFin10, mkMlt3_apply, vec3] <;> omega
    | 0, 2 =>
      apply Subtype.ext; ext x; fin_cases x <;> simp [mlt33OfFin10, mkMlt3_apply, vec3] <;> omega
    | 0, 1 =>
      apply Subtype.ext; ext x; fin_cases x <;> simp [mlt33OfFin10, mkMlt3_apply, vec3] <;> omega
    | 1, 1 =>
      apply Subtype.ext; ext x; fin_cases x <;> simp [mlt33OfFin10] <;> omega
    | a + 4, _ | _, b + 4 | 3, b + 1 | 2, b + 2 | 1, b + 3 =>
      omega

@[simp]
theorem mlt33EquivFin10_nine : mlt33EquivFin10 9 = urn111 := by rfl

private lemma mlt33EquivFin10_apply (i : Fin 10) (x : Fin 3) :
    (mlt33EquivFin10 i).1 x = mlt33Tuple i x := by
  fin_cases i <;> fin_cases x <;>
    simp [mlt33EquivFin10, mlt33OfFin10, mlt33Tuple, mkMlt3_apply, vec3]

private lemma mltCoeff_mlt33 (i : Fin 10) :
    mltCoeff (mlt33EquivFin10 i).1 = mlt33CoeffNat i := by
  rw [mltCoeff_fin3, mlt33CoeffNat]
  simp_rw [mlt33EquivFin10_apply]
  rfl

private lemma inner_multinomialVec_monomialVec {n K : ℕ} [NeZero n] (u v : MltK (Fin n) K) :
    ⟪multinomialVec u, monomialVec v⟫_ℝ =
      (mltCoeff u.1 : ℝ) * ((mltFact (u.1 + v.1) : ℝ) / ((2 * K + n - 1)! : ℝ)) := by
  have hv_ne : (mltCoeff v.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mltCoeff_pos v.1).ne'
  have h := inner_multinomialVec_eq u v
  rw [multinomialVec_eq_smul_monomialVec v, real_inner_smul_right] at h
  exact mul_left_cancel₀ hv_ne (by rw [h]; ring)

private def urn111DualCandidate : HP 3 3 :=
  ∑ j : Fin 10, (urn111Coeff j : ℝ) • monomialVec (mlt33EquivFin10 j)

private lemma urn111DualCandidate_eq : urn111DualCandidate = dualMultinomialVec urn111 := by
  refine eq_dualMultinomialVec_of_inner_eq urn111 urn111DualCandidate fun u ↦ ?_
  let i : Fin 10 := mlt33EquivFin10.symm u
  have hu : mlt33EquivFin10 i = u := mlt33EquivFin10.apply_symm_apply u
  rw [← hu, urn111DualCandidate, inner_sum]
  simp_rw [real_inner_smul_right, inner_multinomialVec_monomialVec]
  have hfac : (((2 * 3 + 3 - 1)! : ℕ) : ℝ) = 40320 := by norm_num
  have hsum :
      ∑ j : Fin 10, (urn111Coeff j : ℝ) *
        ((mltCoeff (mlt33EquivFin10 i).1 : ℝ) *
          ((mltFact ((mlt33EquivFin10 i).1 + (mlt33EquivFin10 j).1) : ℝ) /
            (((2 * 3 + 3 - 1)! : ℕ) : ℝ))) =
      (((mlt33CoeffNat i : ℤ) *
        ∑ j : Fin 10, urn111Coeff j *
          (((mlt33Tuple i 0 + mlt33Tuple j 0)! *
            (mlt33Tuple i 1 + mlt33Tuple j 1)! *
            (mlt33Tuple i 2 + mlt33Tuple j 2)! : ℕ) : ℤ) : ℤ) : ℝ) / 40320 := by
    rw [hfac, Int.cast_mul, Int.cast_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mltCoeff_mlt33, mltFact_add_fin3]
    simp_rw [mlt33EquivFin10_apply]
    push_cast
    ring
  rw [hsum, urn111_inner_int i]
  by_cases hi9 : i = 9
  · rw [hi9]
    simp
  · have hne : mlt33EquivFin10 i ≠ urn111 := fun h ↦
      hi9 (mlt33EquivFin10.injective (h.trans mlt33EquivFin10_nine.symm))
    simp [hi9, hne]

private lemma sum_fin10 {α : Type*} [AddCommMonoid α] (f : Fin 10 → α) :
    ∑ j : Fin 10, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

/-- Explicit dual basis polynomial `D_{1|0⟩ + 1|1⟩ + 1|2⟩}` in `HP 3 3`, supporting the
signed hypergeometric computations in `SgnHypergeomEx`. -/
theorem eval_dualMultinomialPoly_urn111 (r : Fin 3 → ℝ) :
    MvPolynomial.eval r (dualMultinomialPoly urn111) =
      100 * (r 0 ^ 3 + r 1 ^ 3 + r 2 ^ 3) -
        540 * (r 0 ^ 2 * r 1 + r 0 * r 1 ^ 2 + r 0 ^ 2 * r 2 +
          r 0 * r 2 ^ 2 + r 1 ^ 2 * r 2 + r 1 * r 2 ^ 2) +
        4800 * (r 0 * r 1 * r 2) := by
  rw [dualMultinomialPoly_def, ← urn111DualCandidate_eq, urn111DualCandidate,
    SimplexHomogPoly.toSubmodule_finsetSum, eval_sum]
  have hterm : ∀ j : Fin 10,
      MvPolynomial.eval r ((urn111Coeff j : ℝ) • monomialVec (mlt33EquivFin10 j)).1.1 =
        (urn111Coeff j : ℝ) *
          (r 0 ^ mlt33Tuple j 0 * r 1 ^ mlt33Tuple j 1 * r 2 ^ mlt33Tuple j 2) := fun j ↦ by
    rw [SimplexHomogPoly.toSubmodule_smul, SetLike.val_smul, smul_eval,
      eval_monomialVec_fin3]
    simp_rw [mlt33EquivFin10_apply]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, sum_fin10]
  simp only [urn111Coeff, mlt33Tuple, vec3, Int.cast_ofNat, Int.cast_neg]
  ring

end Urn111DualBasis

end

end Papers.arxiv_2312_12453
