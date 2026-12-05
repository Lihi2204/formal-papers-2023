module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Logarithm of
   multivector in real 3D Clifford algebras", arXiv:2305.09469,
   https://arxiv.org/abs/2305.09469. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09469.ExpAndIsos
public import Papers.arxiv_2305_09469.GradesAndDet
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Signature Invariants, `Det` Factorizations, and Multiplicativity (`p + q = 3`)

Defines the signature-specific scalar invariants (`a₊`, `a₋`, `k₊²`, `k₋²`, `a₊^(2)`, `a₋^(2)`,
`f₊`, `f₋`) across `Cl(0, 3)`, `Cl(3, 0)`, `Cl(1, 2)`, and `Cl(2, 1)`, proves the explicit
determinant factorizations in every signature, establishes `detCoeff_mul` and `detNorm_mul`, and
shows `detCoeff hpq (NormedSpace.exp L) ≠ 0`.

## Main declarations

* `aPlusSq03`, `aMinusSq03`, `aPlus03`, `aMinus03`, `cl03_detCoeff_eq_factorized`: `Cl(0, 3)`.
* `aPlus30`, `aMinus30`, `kPlusSq30`, `kMinusSq30`, `cl30_12_detCoeff_eq_factorized`: `Cl(3, 0)`,
  `Cl(1, 2)`.
* `aPlusSq21`, `aMinusSq21`, `fPlus21`, `fMinus21`, `aPlus21`, `aMinus21`,
  `cl21_detCoeff_eq_factorized`: `Cl(2, 1)`.
* `detCoeff_mul`, `detNorm_mul`, `detCoeff_exp_ne_zero`: multiplicativity and non-vanishing on
  `exp`.

## Source correspondence

Corresponds to Sections 2.2, 3.1, 4.1, and 5 of A. Acus and A. Dargys, `arXiv:2305.09469`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_09469

open CliffordAlgebra TauCeti
open scoped Quaternion

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-! ### `Cl(0, 3)` Invariants and Determinant Factorization -/

section Cl03Invariants

theorem cl03_equiv_coeffs (B : CliffordAlgebra (realCliffordForm 0 3)) :
    let hpq03 : (0 : ℕ) + 3 = 3 := by decide
    let a0 := coeff0 hpq03 B
    let a1 := coeff1 hpq03 B
    let a2 := coeff2 hpq03 B
    let a3 := coeff3 hpq03 B
    let a12 := coeff12 hpq03 B
    let a13 := coeff13 hpq03 B
    let a23 := coeff23 hpq03 B
    let a123 := coeff123 hpq03 B
    cl03EquivQuatProd B =
      (⟨a0 - a123, a1 + a23, a2 - a13, a3 + a12⟩,
       ⟨a0 + a123, a1 - a23, a2 + a13, -a3 + a12⟩) := by
  intro hpq03 a0 a1 a2 a3 a12 a13 a23 a123
  conv_lhs => rw [eq_ofCoeffs_coeffs hpq03 B, ofCoeffs_def]
  have he12 : cl03EquivQuatProd (e12 hpq03) = (⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 1⟩) := by
    rw [e12_def, map_mul, cl03EquivQuatProd_e1, cl03EquivQuatProd_e2]
    ext <;> simp
  have he13 : cl03EquivQuatProd (e13 hpq03) = (⟨0, 0, -1, 0⟩, ⟨0, 0, 1, 0⟩) := by
    rw [e13_def, map_mul, cl03EquivQuatProd_e1, cl03EquivQuatProd_e3]
    ext <;> simp
  have he23 : cl03EquivQuatProd (e23 hpq03) = (⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩) := by
    rw [e23_def, map_mul, cl03EquivQuatProd_e2, cl03EquivQuatProd_e3]
    ext <;> simp
  simp only [map_add, map_smul, Algebra.algebraMap_eq_smul_one,
    cl03EquivQuatProd_e1, cl03EquivQuatProd_e2, cl03EquivQuatProd_e3,
    he12, he13, he23, cl03EquivQuatProd_volI]
  ext <;> simp [a0, a1, a2, a3, a12, a13, a23, a123] <;> ring

/-- Signed squared scalar `a₊²` in `Cl(0, 3)`: `-(ba·ba + cA·cA) - 2 (ba ∧ cA)₃`. -/
noncomputable def aPlusSq03 (B : CliffordAlgebra (realCliffordForm 0 3)) : ℝ :=
  -dotPart (p := 0) (q := 3) (by decide) B - 2 * wedgeScalar (p := 0) (q := 3) (by decide) B

/-- Signed squared scalar `a₋²` in `Cl(0, 3)`: `-(ba·ba + cA·cA) + 2 (ba ∧ cA)₃`. -/
noncomputable def aMinusSq03 (B : CliffordAlgebra (realCliffordForm 0 3)) : ℝ :=
  -dotPart (p := 0) (q := 3) (by decide) B + 2 * wedgeScalar (p := 0) (q := 3) (by decide) B

/-- Nonnegative scalar invariant `a₊ ≥ 0` in `Cl(0, 3)`. -/
noncomputable def aPlus03 (B : CliffordAlgebra (realCliffordForm 0 3)) : ℝ :=
  Real.sqrt (aPlusSq03 B)

/-- Nonnegative scalar invariant `a₋ ≥ 0` in `Cl(0, 3)`. -/
noncomputable def aMinus03 (B : CliffordAlgebra (realCliffordForm 0 3)) : ℝ :=
  Real.sqrt (aMinusSq03 B)

theorem aPlusSq03_def (B : CliffordAlgebra (realCliffordForm 0 3)) :
    aPlusSq03 B =
      -dotPart (p := 0) (q := 3) (by decide) B - 2 * wedgeScalar (p := 0) (q := 3) (by decide) B :=
  (rfl)

theorem aMinusSq03_def (B : CliffordAlgebra (realCliffordForm 0 3)) :
    aMinusSq03 B =
      -dotPart (p := 0) (q := 3) (by decide) B + 2 * wedgeScalar (p := 0) (q := 3) (by decide) B :=
  (rfl)

theorem aPlus03_def (B : CliffordAlgebra (realCliffordForm 0 3)) :
    aPlus03 B = Real.sqrt (aPlusSq03 B) := (rfl)

theorem aMinus03_def (B : CliffordAlgebra (realCliffordForm 0 3)) :
    aMinus03 B = Real.sqrt (aMinusSq03 B) := (rfl)

/-- Coordinate sum-of-squares expansion of `aPlusSq03`. -/
theorem aPlusSq03_eq (B : CliffordAlgebra (realCliffordForm 0 3)) :
    let hpq03 : (0 : ℕ) + 3 = 3 := by decide
    aPlusSq03 B = (coeff3 hpq03 B - coeff12 hpq03 B) ^ 2 +
      (coeff2 hpq03 B + coeff13 hpq03 B) ^ 2 + (coeff1 hpq03 B - coeff23 hpq03 B) ^ 2 := by
  intro hpq03
  rw [aPlusSq03_def, dotPart_eq, wedgeScalar_def]
  have hw0 : sigWeight 0 3 hpq03 0 = -1 := sigWeight_of_le hpq03 (by decide)
  have hw1 : sigWeight 0 3 hpq03 1 = -1 := sigWeight_of_le hpq03 (by decide)
  have hw2 : sigWeight 0 3 hpq03 2 = -1 := sigWeight_of_le hpq03 (by decide)
  rw [hw0, hw1, hw2]; ring

/-- Coordinate sum-of-squares expansion of `aMinusSq03`. -/
theorem aMinusSq03_eq (B : CliffordAlgebra (realCliffordForm 0 3)) :
    let hpq03 : (0 : ℕ) + 3 = 3 := by decide
    aMinusSq03 B = (coeff3 hpq03 B + coeff12 hpq03 B) ^ 2 +
      (coeff2 hpq03 B - coeff13 hpq03 B) ^ 2 + (coeff1 hpq03 B + coeff23 hpq03 B) ^ 2 := by
  intro hpq03
  rw [aMinusSq03_def, dotPart_eq, wedgeScalar_def]
  have hw0 : sigWeight 0 3 hpq03 0 = -1 := sigWeight_of_le hpq03 (by decide)
  have hw1 : sigWeight 0 3 hpq03 1 = -1 := sigWeight_of_le hpq03 (by decide)
  have hw2 : sigWeight 0 3 hpq03 2 = -1 := sigWeight_of_le hpq03 (by decide)
  rw [hw0, hw1, hw2]; ring

theorem aPlusSq03_nonneg (B : CliffordAlgebra (realCliffordForm 0 3)) : 0 ≤ aPlusSq03 B := by
  rw [aPlusSq03_eq]; positivity

theorem aMinusSq03_nonneg (B : CliffordAlgebra (realCliffordForm 0 3)) : 0 ≤ aMinusSq03 B := by
  rw [aMinusSq03_eq]; positivity

@[simp]
theorem aPlus03_sq (B : CliffordAlgebra (realCliffordForm 0 3)) :
    aPlus03 B ^ 2 = aPlusSq03 B := by
  rw [aPlus03_def, Real.sq_sqrt (aPlusSq03_nonneg B)]

@[simp]
theorem aMinus03_sq (B : CliffordAlgebra (realCliffordForm 0 3)) :
    aMinus03 B ^ 2 = aMinusSq03 B := by
  rw [aMinus03_def, Real.sq_sqrt (aMinusSq03_nonneg B)]

theorem aPlus03_nonneg (B : CliffordAlgebra (realCliffordForm 0 3)) : 0 ≤ aPlus03 B :=
  Real.sqrt_nonneg _

theorem aMinus03_nonneg (B : CliffordAlgebra (realCliffordForm 0 3)) : 0 ≤ aMinus03 B :=
  Real.sqrt_nonneg _

/-- In `Cl(0, 3)`, `detCoeff B` equals the product of the quaternion `normSq`s. -/
theorem cl03_detCoeff_eq_normSq_mul (B : CliffordAlgebra (realCliffordForm 0 3)) :
    detCoeff (p := 0) (q := 3) (by decide) B =
      (cl03EquivQuatProd B).1.normSq * (cl03EquivQuatProd B).2.normSq := by
  have hpq03 : (0 : ℕ) + 3 = 3 := by decide
  rw [cl03_equiv_coeffs, detCoeff_eq]
  have hw0 : sigWeight 0 3 hpq03 0 = -1 := sigWeight_of_le hpq03 (by decide)
  have hw1 : sigWeight 0 3 hpq03 1 = -1 := sigWeight_of_le hpq03 (by decide)
  have hw2 : sigWeight 0 3 hpq03 2 = -1 := sigWeight_of_le hpq03 (by decide)
  rw [hw0, hw1, hw2, dotPart_eq, hw0, hw1, hw2, wedgeScalar_def]
  simp only [Quaternion.normSq_def']; ring

/-- Factorization of `Det(B)` in `Cl(0, 3)`:
`Det(B) = (a₋² + (a₀ - a₁₂₃)²)(a₊² + (a₀ + a₁₂₃)²)`. -/
theorem cl03_detCoeff_eq_factorized (B : CliffordAlgebra (realCliffordForm 0 3)) :
    let hpq03 : (0 : ℕ) + 3 = 3 := by decide
    detCoeff hpq03 B =
      (aMinus03 B ^ 2 + (coeff0 hpq03 B - coeff123 hpq03 B) ^ 2) *
        (aPlus03 B ^ 2 + (coeff0 hpq03 B + coeff123 hpq03 B) ^ 2) := by
  intro hpq03
  rw [aMinus03_sq, aPlus03_sq, aMinusSq03_eq, aPlusSq03_eq, cl03_detCoeff_eq_normSq_mul,
    cl03_equiv_coeffs]
  simp only [Quaternion.normSq_def']; ring

end Cl03Invariants

/-! ### `Cl(3, 0)` and `Cl(1, 2)` Invariants and Determinant Factorization -/

section Cl30Invariants

/-- Scalar invariant `a₊ ≥ 0` for `Cl(3, 0)` and `Cl(1, 2)` (Eq. `bPM`). -/
noncomputable def aPlus30 {p q : ℕ} (hpq : p + q = 3)
    (B : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  let d := dotPart hpq B
  let w := 2 * wedgeScalar hpq B
  if w = 0 then if 0 ≤ d then Real.sqrt d else 0
  else Real.sqrt ((d + Real.sqrt (d ^ 2 + w ^ 2)) / 2)

/-- Scalar invariant `a₋` for `Cl(3, 0)` and `Cl(1, 2)` (Eq. `bPM`). -/
noncomputable def aMinus30 {p q : ℕ} (hpq : p + q = 3)
    (B : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  let d := dotPart hpq B
  let w := 2 * wedgeScalar hpq B
  if w = 0 then if 0 ≤ d then 0 else Real.sqrt (-d)
  else w / (Real.sqrt 2 * Real.sqrt (d + Real.sqrt (d ^ 2 + w ^ 2)))

/-- Squared scalar `k₊² = (a₊ + a₀)² + (a₋ + a₁₂₃)²` for `Cl(3, 0)` and `Cl(1, 2)`. -/
noncomputable def kPlusSq30 {p q : ℕ} (hpq : p + q = 3)
    (B : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  (aPlus30 hpq B + coeff0 hpq B) ^ 2 + (aMinus30 hpq B + coeff123 hpq B) ^ 2

/-- Squared scalar `k₋² = (a₊ - a₀)² + (a₋ - a₁₂₃)²` for `Cl(3, 0)` and `Cl(1, 2)`. -/
noncomputable def kMinusSq30 {p q : ℕ} (hpq : p + q = 3)
    (B : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  (aPlus30 hpq B - coeff0 hpq B) ^ 2 + (aMinus30 hpq B - coeff123 hpq B) ^ 2

theorem aPlus30_def {p q : ℕ} (hpq : p + q = 3) (B : CliffordAlgebra (realCliffordForm p q)) :
    aPlus30 hpq B =
      let d := dotPart hpq B
      let w := 2 * wedgeScalar hpq B
      if w = 0 then if 0 ≤ d then Real.sqrt d else 0
      else Real.sqrt ((d + Real.sqrt (d ^ 2 + w ^ 2)) / 2) := (rfl)

theorem aMinus30_def {p q : ℕ} (hpq : p + q = 3) (B : CliffordAlgebra (realCliffordForm p q)) :
    aMinus30 hpq B =
      let d := dotPart hpq B
      let w := 2 * wedgeScalar hpq B
      if w = 0 then if 0 ≤ d then 0 else Real.sqrt (-d)
      else w / (Real.sqrt 2 * Real.sqrt (d + Real.sqrt (d ^ 2 + w ^ 2))) := (rfl)

theorem kPlusSq30_def {p q : ℕ} (hpq : p + q = 3) (B : CliffordAlgebra (realCliffordForm p q)) :
    kPlusSq30 hpq B =
      (aPlus30 hpq B + coeff0 hpq B) ^ 2 + (aMinus30 hpq B + coeff123 hpq B) ^ 2 := (rfl)

theorem kMinusSq30_def {p q : ℕ} (hpq : p + q = 3) (B : CliffordAlgebra (realCliffordForm p q)) :
    kMinusSq30 hpq B =
      (aPlus30 hpq B - coeff0 hpq B) ^ 2 + (aMinus30 hpq B - coeff123 hpq B) ^ 2 := (rfl)

theorem aPlus30_sq_sub_aMinus30_sq {p q : ℕ} (hpq : p + q = 3)
    (B : CliffordAlgebra (realCliffordForm p q)) :
    aPlus30 hpq B ^ 2 - aMinus30 hpq B ^ 2 = dotPart hpq B := by
  rw [aPlus30_def, aMinus30_def]; dsimp only
  set d := dotPart hpq B
  set w := 2 * wedgeScalar hpq B
  by_cases hw : w = 0
  · by_cases hd : 0 ≤ d
    · simp [hw, hd, Real.sq_sqrt hd]
    · have hd' : 0 ≤ -d := by linarith
      simp [hw, hd, Real.sq_sqrt hd']
  · split_ifs
    have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw
    have hlt : |d| < Real.sqrt (d ^ 2 + w ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg d) (lt_add_of_pos_right _ hw2)
    have hsum_pos : 0 < d + Real.sqrt (d ^ 2 + w ^ 2) := by linarith [neg_abs_le d]
    have hmul : 2 ^ 2 * wedgeScalar hpq B ^ 2 = w ^ 2 := by dsimp [w]; ring
    rw [Real.sq_sqrt (by linarith), div_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hmul, Real.sq_sqrt hsum_pos.le]
    have hr2 : Real.sqrt (d ^ 2 + w ^ 2) ^ 2 = d ^ 2 + w ^ 2 := Real.sq_sqrt (by positivity)
    have hne : d + Real.sqrt (d ^ 2 + w ^ 2) ≠ 0 := hsum_pos.ne'
    field_simp [hne]; nlinarith [hr2]

theorem two_mul_aPlus30_mul_aMinus30 {p q : ℕ} (hpq : p + q = 3)
    (B : CliffordAlgebra (realCliffordForm p q)) :
    2 * aPlus30 hpq B * aMinus30 hpq B = 2 * wedgeScalar hpq B := by
  rw [aPlus30_def, aMinus30_def]; dsimp only
  set d := dotPart hpq B
  set w := 2 * wedgeScalar hpq B
  by_cases hw : w = 0
  · by_cases hd : 0 ≤ d <;> simp [hw, hd]
  · split_ifs
    have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw
    have hlt : |d| < Real.sqrt (d ^ 2 + w ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg d) (lt_add_of_pos_right _ hw2)
    have hsum_pos : 0 < d + Real.sqrt (d ^ 2 + w ^ 2) := by linarith [neg_abs_le d]
    rw [Real.sqrt_div hsum_pos.le]
    have hs1 : Real.sqrt 2 ≠ 0 := by positivity
    have hs2 : Real.sqrt (d + Real.sqrt (d ^ 2 + w ^ 2)) ≠ 0 := by positivity
    field_simp [hs1, hs2]
    exact (Real.sq_sqrt (by norm_num)).symm

theorem aPlus30_sq_add_aMinus30_sq {p q : ℕ} (hpq : p + q = 3)
    (B : CliffordAlgebra (realCliffordForm p q)) :
    aPlus30 hpq B ^ 2 + aMinus30 hpq B ^ 2 =
      Real.sqrt (dotPart hpq B ^ 2 + (2 * wedgeScalar hpq B) ^ 2) := by
  have h1 := aPlus30_sq_sub_aMinus30_sq hpq B
  have h2 := two_mul_aPlus30_mul_aMinus30 hpq B
  have hsq : (aPlus30 hpq B ^ 2 + aMinus30 hpq B ^ 2) ^ 2 =
      dotPart hpq B ^ 2 + (2 * wedgeScalar hpq B) ^ 2 := by
    rw [← h1, ← h2]; ring
  rw [← hsq, Real.sqrt_sq (by positivity)]

private theorem cl30_equiv_mat_det (B : CliffordAlgebra (realCliffordForm 3 0)) :
    let hpq30 : (3 : ℕ) + 0 = 3 := by decide
    let s0 := coeff0 hpq30 B ^ 2 - coeff123 hpq30 B ^ 2 - dotPart hpq30 B
    let sI := 2 * coeff0 hpq30 B * coeff123 hpq30 B - 2 * wedgeScalar hpq30 B
    (cl30EquivMatComplex B).det = (s0 : ℂ) + (sI : ℂ) * Complex.I := by
  intro hpq30 s0 sI
  have he12 : cl30EquivMatComplex (e12 hpq30) = !![Complex.I, 0; 0, -Complex.I] := by
    rw [e12_def, map_mul, cl30EquivMatComplex_e1, cl30EquivMatComplex_e2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have he13 : cl30EquivMatComplex (e13 hpq30) = !![(0 : ℂ), -1; 1, 0] := by
    rw [e13_def, map_mul, cl30EquivMatComplex_e1, cl30EquivMatComplex_e3]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have he23 : cl30EquivMatComplex (e23 hpq30) = !![(0 : ℂ), Complex.I; Complex.I, 0] := by
    rw [e23_def, map_mul, cl30EquivMatComplex_e2, cl30EquivMatComplex_e3]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  conv_lhs => rw [eq_ofCoeffs_coeffs hpq30 B, ofCoeffs_def]
  simp only [map_add, map_smul, Algebra.algebraMap_eq_smul_one, map_one,
    cl30EquivMatComplex_e1, cl30EquivMatComplex_e2, cl30EquivMatComplex_e3,
    he12, he13, he23, cl30EquivMatComplex_volI, Matrix.det_fin_two]
  have hw0 : sigWeight 3 0 hpq30 0 = 1 := sigWeight_of_lt hpq30 (by decide)
  have hw1 : sigWeight 3 0 hpq30 1 = 1 := sigWeight_of_lt hpq30 (by decide)
  have hw2 : sigWeight 3 0 hpq30 2 = 1 := sigWeight_of_lt hpq30 (by decide)
  simp only [s0, sI, dotPart_eq, hw0, hw1, hw2, wedgeScalar_def,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul]
  apply Complex.ext <;> simp [pow_two] <;> ring

/-- In `Cl(3, 0)`, `detCoeff B = Complex.normSq ((cl30EquivMatComplex B).det)`. -/
theorem cl30_detCoeff_eq_normSq_det (B : CliffordAlgebra (realCliffordForm 3 0)) :
    detCoeff (p := 3) (q := 0) (by decide) B =
      Complex.normSq (cl30EquivMatComplex B).det := by
  have hpq30 : (3 : ℕ) + 0 = 3 := by decide
  rw [cl30_equiv_mat_det, detCoeff_eq]
  have hw0 : sigWeight 3 0 hpq30 0 = 1 := sigWeight_of_lt hpq30 (by decide)
  have hw1 : sigWeight 3 0 hpq30 1 = 1 := sigWeight_of_lt hpq30 (by decide)
  have hw2 : sigWeight 3 0 hpq30 2 = 1 := sigWeight_of_lt hpq30 (by decide)
  rw [hw0, hw1, hw2]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im]
  ring

/-- Factorization of `Det(B)` in `Cl(3, 0)` and `Cl(1, 2)`: `Det(B) = k₋² k₊²`. -/
theorem cl30_12_detCoeff_eq_factorized {p q : ℕ} (hpq : p + q = 3)
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    (B : CliffordAlgebra (realCliffordForm p q)) :
    detCoeff hpq B = kMinusSq30 hpq B * kPlusSq30 hpq B := by
  rw [detCoeff_eq, kMinusSq30_def, kPlusSq30_def, hI]
  have hdiff := aPlus30_sq_sub_aMinus30_sq hpq B
  have hprod := two_mul_aPlus30_mul_aMinus30 hpq B
  rw [← hdiff, ← hprod]; ring

private theorem cl12_cl30_coeffs (B : CliffordAlgebra (realCliffordForm 1 2)) :
    let hpq12 : (1 : ℕ) + 2 = 3 := by decide
    let hpq30 : (3 : ℕ) + 0 = 3 := by decide
    cl30EquivCl12.symm B = ofCoeffs hpq30
      (coeff0 hpq12 B) (coeff1 hpq12 B) (coeff12 hpq12 B) (coeff13 hpq12 B)
      (coeff2 hpq12 B) (coeff3 hpq12 B) (-coeff23 hpq12 B) (-coeff123 hpq12 B) := by
  intro hpq12 hpq30
  have he1 : cl30EquivCl12.symm (e1 hpq12) = e1 hpq30 := cl30EquivCl12.injective (by simp)
  have he2 : cl30EquivCl12.symm (e12 hpq12) = e2 hpq30 := cl30EquivCl12.injective (by simp)
  have he3 : cl30EquivCl12.symm (e13 hpq12) = e3 hpq30 := cl30EquivCl12.injective (by simp)
  have he12 : cl30EquivCl12.symm (e2 hpq12) = e12 hpq30 := by
    have h12 : e2 hpq12 = sigWeight 1 2 hpq12 0 • (e1 hpq12 * e12 hpq12) := by
      rw [e1_mul_e12, smul_smul, sigWeight_mul_self, one_smul]
    rw [h12, sigWeight_of_lt hpq12 (by decide), one_smul, map_mul, he1, he2, e12_def]
  have he13 : cl30EquivCl12.symm (e3 hpq12) = e13 hpq30 := by
    have h13 : e3 hpq12 = sigWeight 1 2 hpq12 0 • (e1 hpq12 * e13 hpq12) := by
      rw [e1_mul_e13, smul_smul, sigWeight_mul_self, one_smul]
    rw [h13, sigWeight_of_lt hpq12 (by decide), one_smul, map_mul, he1, he3, e13_def]
  have hI : cl30EquivCl12.symm (volI hpq12) = -(volI hpq30) :=
    cl30EquivCl12.injective (by simp)
  have he23 : cl30EquivCl12.symm (e23 hpq12) = -(e23 hpq30) := by
    have h23 : e23 hpq12 = sigWeight 1 2 hpq12 0 • (e1 hpq12 * volI hpq12) := by
      rw [e1_mul_volI, smul_smul, sigWeight_mul_self, one_smul]
    rw [h23, sigWeight_of_lt hpq12 (by decide), one_smul, map_mul, he1, hI, mul_neg,
      e1_mul_volI, sigWeight_of_lt hpq30 (by decide), one_smul]
  conv_lhs => rw [eq_ofCoeffs_coeffs hpq12 B, ofCoeffs_def]
  simp only [map_add, map_smul, AlgEquiv.commutes, he1, he12, he13, he2, he3, he23, hI,
    smul_neg, ofCoeffs_def]
  module

/-- `cl30EquivCl12` preserves `detCoeff`. -/
theorem cl12_detCoeff_eq_cl30 (B : CliffordAlgebra (realCliffordForm 1 2)) :
    detCoeff (p := 1) (q := 2) (by decide) B =
      detCoeff (p := 3) (q := 0) (by decide) (cl30EquivCl12.symm B) := by
  have hpq12 : (1 : ℕ) + 2 = 3 := by decide
  have hpq30 : (3 : ℕ) + 0 = 3 := by decide
  rw [detCoeff_eq, cl12_cl30_coeffs, detCoeff_eq]
  have hw0_12 : sigWeight 1 2 hpq12 0 = 1 := sigWeight_of_lt hpq12 (by decide)
  have hw1_12 : sigWeight 1 2 hpq12 1 = -1 := sigWeight_of_le hpq12 (by decide)
  have hw2_12 : sigWeight 1 2 hpq12 2 = -1 := sigWeight_of_le hpq12 (by decide)
  have hw0_30 : sigWeight 3 0 hpq30 0 = 1 := sigWeight_of_lt hpq30 (by decide)
  have hw1_30 : sigWeight 3 0 hpq30 1 = 1 := sigWeight_of_lt hpq30 (by decide)
  have hw2_30 : sigWeight 3 0 hpq30 2 = 1 := sigWeight_of_lt hpq30 (by decide)
  simp only [dotPart_eq, wedgeScalar_def, coeff0_ofCoeffs, coeff1_ofCoeffs, coeff2_ofCoeffs,
    coeff3_ofCoeffs, coeff12_ofCoeffs, coeff13_ofCoeffs, coeff23_ofCoeffs, coeff123_ofCoeffs,
    hw0_12, hw1_12, hw2_12, hw0_30, hw1_30, hw2_30]
  ring

/-- In `Cl(1, 2)`, `detCoeff B = Complex.normSq ((cl12EquivMatComplex B).det)`. -/
theorem cl12_detCoeff_eq_normSq_det (B : CliffordAlgebra (realCliffordForm 1 2)) :
    detCoeff (p := 1) (q := 2) (by decide) B =
      Complex.normSq (cl12EquivMatComplex B).det := by
  rw [cl12_detCoeff_eq_cl30, cl30_detCoeff_eq_normSq_det, cl12EquivMatComplex_apply]

end Cl30Invariants

/-! ### `Cl(2, 1)` Invariants, Determinant Factorization, and Universal Multiplicativity -/

section Cl21AndDetMul

/-- Signed squared invariant `a₊^(2)` in `Cl(2, 1)`. -/
noncomputable def aPlusSq21 (B : CliffordAlgebra (realCliffordForm 2 1)) : ℝ :=
  -dotPart (p := 2) (q := 1) (by decide) B - 2 * wedgeScalar (p := 2) (q := 1) (by decide) B

/-- Signed squared invariant `a₋^(2)` in `Cl(2, 1)`. -/
noncomputable def aMinusSq21 (B : CliffordAlgebra (realCliffordForm 2 1)) : ℝ :=
  -dotPart (p := 2) (q := 1) (by decide) B + 2 * wedgeScalar (p := 2) (q := 1) (by decide) B

/-- Determinant factor `f₊ = (a₀ + a₁₂₃)² + a₊^(2)` in `Cl(2, 1)`. -/
noncomputable def fPlus21 (B : CliffordAlgebra (realCliffordForm 2 1)) : ℝ :=
  (coeff0 (p := 2) (q := 1) (by decide) B + coeff123 (p := 2) (q := 1) (by decide) B) ^ 2 +
    aPlusSq21 B

/-- Determinant factor `f₋ = (a₀ - a₁₂₃)² + a₋^(2)` in `Cl(2, 1)`. -/
noncomputable def fMinus21 (B : CliffordAlgebra (realCliffordForm 2 1)) : ℝ :=
  (coeff0 (p := 2) (q := 1) (by decide) B - coeff123 (p := 2) (q := 1) (by decide) B) ^ 2 +
    aMinusSq21 B

/-- Nonnegative magnitude `a₊ = √|a₊^(2)|` in `Cl(2, 1)`. -/
noncomputable def aPlus21 (B : CliffordAlgebra (realCliffordForm 2 1)) : ℝ :=
  Real.sqrt |aPlusSq21 B|

/-- Nonnegative magnitude `a₋ = √|a₋^(2)|` in `Cl(2, 1)`. -/
noncomputable def aMinus21 (B : CliffordAlgebra (realCliffordForm 2 1)) : ℝ :=
  Real.sqrt |aMinusSq21 B|

theorem aPlusSq21_def (B : CliffordAlgebra (realCliffordForm 2 1)) :
    aPlusSq21 B =
      -dotPart (p := 2) (q := 1) (by decide) B - 2 * wedgeScalar (p := 2) (q := 1) (by decide) B :=
  (rfl)

theorem aMinusSq21_def (B : CliffordAlgebra (realCliffordForm 2 1)) :
    aMinusSq21 B =
      -dotPart (p := 2) (q := 1) (by decide) B + 2 * wedgeScalar (p := 2) (q := 1) (by decide) B :=
  (rfl)

theorem fPlus21_def (B : CliffordAlgebra (realCliffordForm 2 1)) :
    fPlus21 B =
      (coeff0 (p := 2) (q := 1) (by decide) B + coeff123 (p := 2) (q := 1) (by decide) B) ^ 2 +
        aPlusSq21 B := (rfl)

theorem fMinus21_def (B : CliffordAlgebra (realCliffordForm 2 1)) :
    fMinus21 B =
      (coeff0 (p := 2) (q := 1) (by decide) B - coeff123 (p := 2) (q := 1) (by decide) B) ^ 2 +
        aMinusSq21 B := (rfl)

theorem aPlus21_def (B : CliffordAlgebra (realCliffordForm 2 1)) :
    aPlus21 B = Real.sqrt |aPlusSq21 B| := (rfl)

theorem aMinus21_def (B : CliffordAlgebra (realCliffordForm 2 1)) :
    aMinus21 B = Real.sqrt |aMinusSq21 B| := (rfl)

/-- Coordinate expansion of `aPlusSq21`. -/
theorem aPlusSq21_eq (B : CliffordAlgebra (realCliffordForm 2 1)) :
    let hpq21 : (2 : ℕ) + 1 = 3 := by decide
    aPlusSq21 B = -(coeff1 hpq21 B + coeff23 hpq21 B) ^ 2 -
      (coeff2 hpq21 B - coeff13 hpq21 B) ^ 2 + (coeff3 hpq21 B - coeff12 hpq21 B) ^ 2 := by
  intro hpq21
  rw [aPlusSq21_def, dotPart_eq, wedgeScalar_def]
  have hw0 : sigWeight 2 1 hpq21 0 = 1 := sigWeight_of_lt hpq21 (by decide)
  have hw1 : sigWeight 2 1 hpq21 1 = 1 := sigWeight_of_lt hpq21 (by decide)
  have hw2 : sigWeight 2 1 hpq21 2 = -1 := sigWeight_of_le hpq21 (by decide)
  rw [hw0, hw1, hw2]; ring

/-- Coordinate expansion of `aMinusSq21`. -/
theorem aMinusSq21_eq (B : CliffordAlgebra (realCliffordForm 2 1)) :
    let hpq21 : (2 : ℕ) + 1 = 3 := by decide
    aMinusSq21 B = -(coeff1 hpq21 B - coeff23 hpq21 B) ^ 2 -
      (coeff2 hpq21 B + coeff13 hpq21 B) ^ 2 + (coeff3 hpq21 B + coeff12 hpq21 B) ^ 2 := by
  intro hpq21
  rw [aMinusSq21_def, dotPart_eq, wedgeScalar_def]
  have hw0 : sigWeight 2 1 hpq21 0 = 1 := sigWeight_of_lt hpq21 (by decide)
  have hw1 : sigWeight 2 1 hpq21 1 = 1 := sigWeight_of_lt hpq21 (by decide)
  have hw2 : sigWeight 2 1 hpq21 2 = -1 := sigWeight_of_le hpq21 (by decide)
  rw [hw0, hw1, hw2]; ring

private theorem cl21_equiv_mat_det (B : CliffordAlgebra (realCliffordForm 2 1)) :
    (cl21EquivMatProd B).1.det = fPlus21 B ∧ (cl21EquivMatProd B).2.det = fMinus21 B := by
  have hpq21 : (2 : ℕ) + 1 = 3 := by decide
  have he12 : cl21EquivMatProd (e12 hpq21) =
      (!![(0 : ℝ), 1; -1, 0], !![(0 : ℝ), 1; -1, 0]) := by
    rw [e12_def, map_mul, cl21EquivMatProd_e1, cl21EquivMatProd_e2]
    ext <;> (rename_i i j; fin_cases i <;> fin_cases j <;> simp)
  have he13 : cl21EquivMatProd (e13 hpq21) =
      (!![(0 : ℝ), -1; -1, 0], !![(0 : ℝ), 1; 1, 0]) := by
    rw [e13_def, map_mul, cl21EquivMatProd_e1, cl21EquivMatProd_e3]
    ext <;> (rename_i i j; fin_cases i <;> fin_cases j <;> simp)
  have he23 : cl21EquivMatProd (e23 hpq21) =
      (!![(1 : ℝ), 0; 0, -1], !![(-1 : ℝ), 0; 0, 1]) := by
    rw [e23_def, map_mul, cl21EquivMatProd_e2, cl21EquivMatProd_e3]
    ext <;> (rename_i i j; fin_cases i <;> fin_cases j <;> simp)
  have hm : cl21EquivMatProd B =
      (!![coeff0 hpq21 B + coeff123 hpq21 B + coeff1 hpq21 B + coeff23 hpq21 B,
          coeff2 hpq21 B - coeff3 hpq21 B + coeff12 hpq21 B - coeff13 hpq21 B;
          coeff2 hpq21 B + coeff3 hpq21 B - coeff12 hpq21 B - coeff13 hpq21 B,
          coeff0 hpq21 B + coeff123 hpq21 B - coeff1 hpq21 B - coeff23 hpq21 B],
       !![coeff0 hpq21 B - coeff123 hpq21 B + coeff1 hpq21 B - coeff23 hpq21 B,
          coeff2 hpq21 B + coeff3 hpq21 B + coeff12 hpq21 B + coeff13 hpq21 B;
          coeff2 hpq21 B - coeff3 hpq21 B - coeff12 hpq21 B + coeff13 hpq21 B,
          coeff0 hpq21 B - coeff123 hpq21 B - coeff1 hpq21 B + coeff23 hpq21 B]) := by
    conv_lhs => rw [eq_ofCoeffs_coeffs hpq21 B, ofCoeffs_def]
    simp only [map_add, map_smul, Algebra.algebraMap_eq_smul_one, map_one,
      cl21EquivMatProd_e1, cl21EquivMatProd_e2, cl21EquivMatProd_e3,
      he12, he13, he23, cl21EquivMatProd_volI]
    ext <;> (rename_i i j; fin_cases i <;> fin_cases j <;> simp <;> ring)
  rw [hm, fPlus21_def, fMinus21_def, aPlusSq21_eq, aMinusSq21_eq]
  constructor <;> (rw [Matrix.det_fin_two]; simp; ring)

/-- In `Cl(2, 1)`, `detCoeff B = f₊(B) * f₋(B)`. -/
theorem cl21_detCoeff_eq_factorized (B : CliffordAlgebra (realCliffordForm 2 1)) :
    detCoeff (p := 2) (q := 1) (by decide) B = fPlus21 B * fMinus21 B := by
  have hpq21 : (2 : ℕ) + 1 = 3 := by decide
  rw [detCoeff_eq, fPlus21_def, fMinus21_def, aPlusSq21_def, aMinusSq21_def]
  have hw0 : sigWeight 2 1 hpq21 0 = 1 := sigWeight_of_lt hpq21 (by decide)
  have hw1 : sigWeight 2 1 hpq21 1 = 1 := sigWeight_of_lt hpq21 (by decide)
  have hw2 : sigWeight 2 1 hpq21 2 = -1 := sigWeight_of_le hpq21 (by decide)
  rw [hw0, hw1, hw2]; ring

/-- In `Cl(2, 1)`, `detCoeff B = (cl21EquivMatProd B).1.det * (cl21EquivMatProd B).2.det`. -/
theorem cl21_detCoeff_eq_det_mul_det (B : CliffordAlgebra (realCliffordForm 2 1)) :
    detCoeff (p := 2) (q := 1) (by decide) B =
      (cl21EquivMatProd B).1.det * (cl21EquivMatProd B).2.det := by
  rw [cl21_detCoeff_eq_factorized, (cl21_equiv_mat_det B).1, (cl21_equiv_mat_det B).2]

/-- `detCoeff` is multiplicative on `Cl(p, q)` for every signature `p + q = 3`. -/
theorem detCoeff_mul {p q : ℕ} (hpq : p + q = 3)
    (A B : CliffordAlgebra (realCliffordForm p q)) :
    detCoeff hpq (A * B) = detCoeff hpq A * detCoeff hpq B := by
  have hp : p ≤ 3 := by omega
  interval_cases p
  · obtain rfl : q = 3 := by omega
    rw [cl03_detCoeff_eq_normSq_mul, cl03_detCoeff_eq_normSq_mul, cl03_detCoeff_eq_normSq_mul,
      map_mul, Prod.fst_mul, Prod.snd_mul, map_mul, map_mul]
    ring
  · obtain rfl : q = 2 := by omega
    rw [cl12_detCoeff_eq_normSq_det, cl12_detCoeff_eq_normSq_det, cl12_detCoeff_eq_normSq_det,
      map_mul, Matrix.det_mul, Complex.normSq_mul]
  · obtain rfl : q = 1 := by omega
    rw [cl21_detCoeff_eq_det_mul_det, cl21_detCoeff_eq_det_mul_det, cl21_detCoeff_eq_det_mul_det,
      map_mul, Prod.fst_mul, Prod.snd_mul, Matrix.det_mul, Matrix.det_mul]
    ring
  · obtain rfl : q = 0 := by omega
    rw [cl30_detCoeff_eq_normSq_det, cl30_detCoeff_eq_normSq_det, cl30_detCoeff_eq_normSq_det,
      map_mul, Matrix.det_mul, Complex.normSq_mul]

/-- The determinant norm `detNorm` is multiplicative on `Cl(p, q)` (`p + q = 3`). -/
theorem detNorm_mul {p q : ℕ} (hpq : p + q = 3)
    (A B : CliffordAlgebra (realCliffordForm p q)) :
    detNorm hpq (A * B) = detNorm hpq A * detNorm hpq B := by
  rw [detNorm_def, detNorm_def, detNorm_def, detCoeff_mul, abs_mul,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

/-- Every exponential `NormedSpace.exp L` in `Cl(p, q)` (`p + q = 3`) has nonzero determinant. -/
theorem detCoeff_exp_ne_zero {p q : ℕ} (hpq : p + q = 3)
    (L : CliffordAlgebra (realCliffordForm p q)) :
    detCoeff hpq (NormedSpace.exp L) ≠ 0 := by
  have h1 : (1 : CliffordAlgebra (realCliffordForm p q)) =
      ofCoeffs hpq 1 0 0 0 0 0 0 0 := by
    simp [ofCoeffs_def]
  have hdet1 : detCoeff hpq (1 : CliffordAlgebra (realCliffordForm p q)) = 1 := by
    rw [h1, detCoeff_eq, dotPart_eq, wedgeScalar_def]
    simp
  have hmul : NormedSpace.exp L * NormedSpace.exp (-L) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right rfl),
      add_neg_cancel, NormedSpace.exp_zero]
  have hprod := congrArg (detCoeff hpq) hmul
  rw [detCoeff_mul, hdet1] at hprod
  intro hz
  rw [hz, zero_mul] at hprod
  exact zero_ne_one hprod

end Cl21AndDetMul

end Papers.arxiv_2305_09469

end
