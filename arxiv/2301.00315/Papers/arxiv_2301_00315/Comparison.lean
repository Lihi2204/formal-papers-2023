module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Jing Yang, "Parametric
   "Non-nested" Discriminants for Multiplicities of Univariate Polynomials", arXiv:2301.00315
   (v1), https://arxiv.org/abs/2301.00315, DOI: https://doi.org/10.1007/s11425-023-2143-3.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.RingTheory.Polynomial.Subresultant.Polynomial
public import Papers.arxiv_2301_00315.Discriminant
public import Papers.arxiv_2301_00315.MainTheorem

/-!
# Comparison of Discriminant Formulations and Maximal Degrees (Section 5)

This module formalizes Section 5 (`sec:comparison`) of Hong and Yang (`arXiv:2301.00315v1`):

* **Example 3.3 and Subsection 5.1 (Form of discriminants)**: For a quintic polynomial
  $F = a_5 x^5 + a_4 x^4 + a_3 x^3 + a_2 x^2 + a_1 x + a_0$, we verify all seven explicit
  matrices from Example 3.3 (`example3_3_explicit_matrices`), formalize the matrices and
  determinants $P_1, P_2, P_3$ (YHZ, bridged to `TauCeti`'s `Polynomial.psc`,
  `Polynomial.subresultant`, and Mathlib's `Polynomial.resultant`), $Q_1, Q_2, Q_3, Q_4$ (HY21),
  and $R_1, R_2, R_3$ (HY22) for $\boldsymbol{\mu} = (2, 2, 1)$, prove $R_1 = a_5 D(5) = P_1$,
  $R_2 = D(4, 1)$, $R_3 = D(3, 2)$, and verify all three quintic $(2, 2, 1)$ conditions
  explicitly on `examplePoly2_2`.

Subsection 5.2 (Lemma 5.1, Remark 5.2, and Table 1) is formalized in
`Papers.«arxiv-2301.00315».DegreeComparison`.
-/

@[expose] public section

namespace Papers.arxiv_2301_00315

open Polynomial

/-! ### Subsection 5.1: Form of Discriminants for $n = 5$ and $\boldsymbol{\mu} = (2, 2, 1)$ -/

section FormComparison

variable {R : Type*} [CommRing R]

/-- The $9 \times 9$ Sylvester matrix $P_1 = R_1$ for a quintic
$F = \sum_{i=0}^5 a_i x^i$ (`SCM-2023-0009.tex`, Section 5.1). -/
def yhzMatrixP1 (F : R[X]) : Matrix (Fin 9) (Fin 9) R :=
  let a : ℕ → R := F.coeff
  Matrix.of fun i => match i.1 with
    | 0 => ![a 5, a 4, a 3, a 2, a 1, a 0, 0, 0, 0]
    | 1 => ![0, a 5, a 4, a 3, a 2, a 1, a 0, 0, 0]
    | 2 => ![0, 0, a 5, a 4, a 3, a 2, a 1, a 0, 0]
    | 3 => ![0, 0, 0, a 5, a 4, a 3, a 2, a 1, a 0]
    | 4 => ![5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1, 0, 0, 0, 0]
    | 5 => ![0, 5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1, 0, 0, 0]
    | 6 => ![0, 0, 5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1, 0, 0]
    | 7 => ![0, 0, 0, 5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1, 0]
    | _ => ![0, 0, 0, 0, 5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1]

/-- The $7 \times 7$ first subresultant matrix $P_2 = Q_2$ for a quintic $F$. -/
def yhzMatrixP2 (F : R[X]) : Matrix (Fin 7) (Fin 7) R :=
  let a : ℕ → R := F.coeff
  Matrix.of fun i => match i.1 with
    | 0 => ![a 5, a 4, a 3, a 2, a 1, a 0, 0]
    | 1 => ![0, a 5, a 4, a 3, a 2, a 1, a 0]
    | 2 => ![0, 0, a 5, a 4, a 3, a 2, a 1]
    | 3 => ![5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1, 0, 0]
    | 4 => ![0, 5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1, 0]
    | 5 => ![0, 0, 5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1]
    | _ => ![0, 0, 0, 5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2]

/-- First $5 \times 5$ minor matrix appearing in YHZ's $P_3$ (and equal to HY21's $Q_3$). -/
def yhzMatrixP3_11 (F : R[X]) : Matrix (Fin 5) (Fin 5) R :=
  let a : ℕ → R := F.coeff
  Matrix.of fun i => match i.1 with
    | 0 => ![a 5, a 4, a 3, a 2, a 1]
    | 1 => ![0, a 5, a 4, a 3, a 2]
    | 2 => ![5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1]
    | 3 => ![0, 5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2]
    | _ => ![0, 0, 5 * a 5, 4 * a 4, 3 * a 3]

/-- Second $5 \times 5$ minor matrix appearing in YHZ's $P_3$. -/
def yhzMatrixP3_12 (F : R[X]) : Matrix (Fin 5) (Fin 5) R :=
  let a : ℕ → R := F.coeff
  Matrix.of fun i => match i.1 with
    | 0 => ![a 5, a 4, a 3, a 2, a 0]
    | 1 => ![0, a 5, a 4, a 3, a 1]
    | 2 => ![5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, 0]
    | 3 => ![0, 5 * a 5, 4 * a 4, 3 * a 3, a 1]
    | _ => ![0, 0, 5 * a 5, 4 * a 4, 2 * a 2]

/-- Third $5 \times 5$ minor matrix appearing in YHZ's $P_3$. -/
def yhzMatrixP3_13 (F : R[X]) : Matrix (Fin 5) (Fin 5) R :=
  let a : ℕ → R := F.coeff
  Matrix.of fun i => match i.1 with
    | 0 => ![a 5, a 4, a 3, a 2, 0]
    | 1 => ![0, a 5, a 4, a 3, a 0]
    | 2 => ![5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, 0]
    | 3 => ![0, 5 * a 5, 4 * a 4, 3 * a 3, 0]
    | _ => ![0, 0, 5 * a 5, 4 * a 4, a 1]

/-- YHZ's nested $3 \times 3$ determinant $P_3$ of $5 \times 5$ subresultant minors. -/
def yhzPolyP3 (F : R[X]) : R :=
  let d11 := (yhzMatrixP3_11 F).det
  let d12 := (yhzMatrixP3_12 F).det
  let d13 := (yhzMatrixP3_13 F).det
  (Matrix.of fun i : Fin 3 => match i.1 with
    | 0 => ![d11, d12, d13]
    | 1 => ![2 * d11, d12, 0]
    | _ => ![0, 2 * d11, d12]).det

/-- HY21's $5 \times 5$ determinant $Q_3$ (`SCM-2023-0009.tex`, Section 5.1). -/
def hy21MatrixQ3 (F : R[X]) : Matrix (Fin 5) (Fin 5) R :=
  yhzMatrixP3_11 F

/-- Helper building the $9 \times 9$ HY21 summand matrix with the $F'$ row placed at offset
`pos ∈ {0, 1, 2, 3, 4}` among the last 5 rows. -/
def hy21MatrixQ4Term (F : R[X]) (pos : Fin 5) : Matrix (Fin 9) (Fin 9) R :=
  Matrix.of fun i j : Fin 9 =>
    if _hi : i.1 < 4 then
      if j.1 < i.1 then 0
      else if j.1 ≤ i.1 + 5 then F.coeff (5 - (j.1 - i.1))
      else 0
    else
      let k := i.1 - 4
      if k = 4 - pos.1 then
        if j.1 < k then 0
        else if j.1 ≤ k + 4 then (5 - (j.1 - k)) * F.coeff (5 - (j.1 - k))
        else 0
      else
        if j.1 < k + 1 then 0
        else if j.1 ≤ k + 4 then
          Nat.choose (5 - (j.1 - (k + 1))) 2 * F.coeff (5 - (j.1 - (k + 1)))
        else 0

theorem hy21MatrixQ4Term_apply (F : R[X]) (pos : Fin 5) (i j : Fin 9) :
    hy21MatrixQ4Term F pos i j =
      if i.1 < 4 then
        if j.1 < i.1 then 0
        else if j.1 ≤ i.1 + 5 then F.coeff (5 - (j.1 - i.1))
        else 0
      else
        let k := i.1 - 4
        if k = 4 - pos.1 then
          if j.1 < k then 0
          else if j.1 ≤ k + 4 then (5 - (j.1 - k)) * F.coeff (5 - (j.1 - k))
          else 0
        else
          if j.1 < k + 1 then 0
          else if j.1 ≤ k + 4 then
            Nat.choose (5 - (j.1 - (k + 1))) 2 * F.coeff (5 - (j.1 - (k + 1)))
          else 0 := rfl

/-- HY21's sum $Q_4$ of five $9 \times 9$ non-nested determinants for
$\boldsymbol{\mu} = (2, 2, 1)$. -/
def hy21PolyQ4 (F : R[X]) : R :=
  ∑ pos : Fin 5, (hy21MatrixQ4Term F pos).det

theorem hy21PolyQ4_def (F : R[X]) :
    hy21PolyQ4 F = ∑ pos : Fin 5, (hy21MatrixQ4Term F pos).det := rfl

/-- The $8 \times 8$ matrix whose determinant divided by $a_5$ is HY22's $R_2 = D(4, 1)$. -/
def hy22MatrixR2 (F : R[X]) : Matrix (Fin 8) (Fin 8) R :=
  let a : ℕ → R := F.coeff
  Matrix.of fun i => match i.1 with
    | 0 => ![a 5, a 4, a 3, a 2, a 1, a 0, 0, 0]
    | 1 => ![0, a 5, a 4, a 3, a 2, a 1, a 0, 0]
    | 2 => ![0, 0, a 5, a 4, a 3, a 2, a 1, a 0]
    | 3 => ![5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1, 0, 0, 0]
    | 4 => ![0, 5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1, 0, 0]
    | 5 => ![0, 0, 5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1, 0]
    | 6 => ![0, 0, 0, 5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1]
    | _ => ![0, 0, 0, 0, 20 * a 5, 12 * a 4, 6 * a 3, 2 * a 2]

/-- The $7 \times 7$ matrix whose determinant divided by $a_5$ is HY22's $R_3 = D(3, 2)$. -/
def hy22MatrixR3 (F : R[X]) : Matrix (Fin 7) (Fin 7) R :=
  let a : ℕ → R := F.coeff
  Matrix.of fun i => match i.1 with
    | 0 => ![a 5, a 4, a 3, a 2, a 1, a 0, 0]
    | 1 => ![0, a 5, a 4, a 3, a 2, a 1, a 0]
    | 2 => ![5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1, 0, 0]
    | 3 => ![0, 5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1, 0]
    | 4 => ![0, 0, 5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1]
    | 5 => ![0, 0, 20 * a 5, 12 * a 4, 6 * a 3, 2 * a 2, 0]
    | _ => ![0, 0, 0, 20 * a 5, 12 * a 4, 6 * a 3, 2 * a 2]

private lemma coefMatrix_multiplicityDiscriminantPolys_eq (F : R[X])
    (γ : List ℕ) {m : ℕ} (hdim : (∑ i, blockRowCounts γ i) = m)
    (i j : Fin m) (p : Σ a : Fin (γ.length + 1), Fin (blockRowCounts γ a))
    (hp : (∑ a ∈ Finset.Iio p.1, blockRowCounts γ a) + p.2.1 = i.1)
    {k : ℕ} (hk : (p.2.rev : ℕ) = k) :
    (coefMatrix (multiplicityDiscriminantPolys F γ)).reindex (finCongr hdim) (finCongr hdim) i j =
      ((Polynomial.derivative^[p.1.1] F) * X ^ k).coeff ((m - 1) - j.1) := by
  have hi : (finCongr hdim).symm i = blockFinEquiv (blockRowCounts γ) p := by
    ext
    simp only [finCongr_symm, val_blockFinEquiv]
    exact hp.symm
  change coefMatrix (multiplicityDiscriminantPolys F γ)
    ((finCongr hdim).symm i) ((finCongr hdim).symm j) = _
  rw [coefMatrix_apply, hi, multiplicityDiscriminantPolys_blockFinEquiv,
    discriminantPolySigma_apply, hk]
  have hj1 : ((finCongr hdim).symm j).1 = j.1 := rfl
  have hj : (((finCongr hdim).symm j).rev : ℕ) = (m - 1) - j.1 := by
    rw [Fin.val_rev, hj1]
    omega
  rw [hj]

private lemma coeff_eq_zero_of_five_lt {F : R[X]}
    (hF : F.natDegree = 5) {k : ℕ} (hk : 5 < k) : F.coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt (by omega)

/-- For a quintic $F$ (`F.natDegree = 5`), `yhzMatrixP1 F` coincides with the coefficient matrix of
`multiplicityDiscriminantPolys F [5]`, so `(yhzMatrixP1 F).det = multiplicityDiscriminantDet F [5]`.
-/
theorem det_yhzMatrixP1_eq (F : R[X]) (hF : F.natDegree = 5) :
    (yhzMatrixP1 F).det = multiplicityDiscriminantDet F [5] := by
  have hdim : (∑ i, blockRowCounts [5] i) = 9 := by decide
  rw [multiplicityDiscriminantDet_def, detPoly_def, ← Matrix.det_reindex_self (finCongr hdim)
    (coefMatrix (multiplicityDiscriminantPolys F [5]))]
  congr 1
  ext i j
  fin_cases i
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [5] hdim _ j
      ⟨0, ⟨0, by decide⟩⟩ (by decide) (k := 3) (by decide)]
    fin_cases j <;> simp [yhzMatrixP1, coeff_mul_X_pow']
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [5] hdim _ j
      ⟨0, ⟨1, by decide⟩⟩ (by decide) (k := 2) (by decide)]
    fin_cases j <;> simp [yhzMatrixP1, coeff_mul_X_pow', coeff_eq_zero_of_five_lt hF]
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [5] hdim _ j
      ⟨0, ⟨2, by decide⟩⟩ (by decide) (k := 1) (by decide)]
    fin_cases j <;> simp [yhzMatrixP1, coeff_eq_zero_of_five_lt hF]
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [5] hdim _ j
      ⟨0, ⟨3, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;> simp [yhzMatrixP1, coeff_eq_zero_of_five_lt hF]
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [5] hdim _ j
      ⟨1, ⟨0, by decide⟩⟩ (by decide) (k := 4) (by decide)]
    fin_cases j <;> simp [yhzMatrixP1, coeff_mul_X_pow', coeff_derivative] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [5] hdim _ j
      ⟨1, ⟨1, by decide⟩⟩ (by decide) (k := 3) (by decide)]
    fin_cases j <;>
      simp [yhzMatrixP1, coeff_mul_X_pow', coeff_derivative, coeff_eq_zero_of_five_lt hF] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [5] hdim _ j
      ⟨1, ⟨2, by decide⟩⟩ (by decide) (k := 2) (by decide)]
    fin_cases j <;>
      simp [yhzMatrixP1, coeff_mul_X_pow', coeff_derivative, coeff_eq_zero_of_five_lt hF] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [5] hdim _ j
      ⟨1, ⟨3, by decide⟩⟩ (by decide) (k := 1) (by decide)]
    fin_cases j <;>
      simp [yhzMatrixP1, coeff_derivative, coeff_eq_zero_of_five_lt hF] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [5] hdim _ j
      ⟨1, ⟨4, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;> simp [yhzMatrixP1, coeff_derivative, coeff_eq_zero_of_five_lt hF] <;> ring

/-- For a quintic $F$, `hy22MatrixR2 F` coincides with the coefficient matrix of
`multiplicityDiscriminantPolys F [4, 1]`, so
`(hy22MatrixR2 F).det = multiplicityDiscriminantDet F [4, 1]`. -/
theorem det_hy22MatrixR2_eq (F : R[X]) (hF : F.natDegree = 5) :
    (hy22MatrixR2 F).det = multiplicityDiscriminantDet F [4, 1] := by
  have hdim : (∑ i, blockRowCounts [4, 1] i) = 8 := by decide
  rw [multiplicityDiscriminantDet_def, detPoly_def, ← Matrix.det_reindex_self (finCongr hdim)
    (coefMatrix (multiplicityDiscriminantPolys F [4, 1]))]
  congr 1
  ext i j
  fin_cases i
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [4, 1] hdim _ j
      ⟨0, ⟨0, by decide⟩⟩ (by decide) (k := 2) (by decide)]
    fin_cases j <;> simp [hy22MatrixR2, coeff_mul_X_pow']
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [4, 1] hdim _ j
      ⟨0, ⟨1, by decide⟩⟩ (by decide) (k := 1) (by decide)]
    fin_cases j <;> simp [hy22MatrixR2, coeff_eq_zero_of_five_lt hF]
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [4, 1] hdim _ j
      ⟨0, ⟨2, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;> simp [hy22MatrixR2, coeff_eq_zero_of_five_lt hF]
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [4, 1] hdim _ j
      ⟨1, ⟨0, by decide⟩⟩ (by decide) (k := 3) (by decide)]
    fin_cases j <;> simp [hy22MatrixR2, coeff_mul_X_pow', coeff_derivative] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [4, 1] hdim _ j
      ⟨1, ⟨1, by decide⟩⟩ (by decide) (k := 2) (by decide)]
    fin_cases j <;>
      simp [hy22MatrixR2, coeff_mul_X_pow', coeff_derivative, coeff_eq_zero_of_five_lt hF] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [4, 1] hdim _ j
      ⟨1, ⟨2, by decide⟩⟩ (by decide) (k := 1) (by decide)]
    fin_cases j <;>
      simp [hy22MatrixR2, coeff_derivative, coeff_eq_zero_of_five_lt hF] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [4, 1] hdim _ j
      ⟨1, ⟨3, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;> simp [hy22MatrixR2, coeff_derivative, coeff_eq_zero_of_five_lt hF] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [4, 1] hdim _ j
      ⟨2, ⟨0, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;>
      simp [hy22MatrixR2, coeff_derivative, Function.iterate_succ_apply',
        coeff_eq_zero_of_five_lt hF] <;>
      ring

/-- For a quintic $F$, `hy22MatrixR3 F` coincides with the coefficient matrix of
`multiplicityDiscriminantPolys F [3, 2]`, so
`(hy22MatrixR3 F).det = multiplicityDiscriminantDet F [3, 2]`. -/
theorem det_hy22MatrixR3_eq (F : R[X]) (hF : F.natDegree = 5) :
    (hy22MatrixR3 F).det = multiplicityDiscriminantDet F [3, 2] := by
  have hdim : (∑ i, blockRowCounts [3, 2] i) = 7 := by decide
  rw [multiplicityDiscriminantDet_def, detPoly_def, ← Matrix.det_reindex_self (finCongr hdim)
    (coefMatrix (multiplicityDiscriminantPolys F [3, 2]))]
  congr 1
  ext i j
  fin_cases i
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [3, 2] hdim _ j
      ⟨0, ⟨0, by decide⟩⟩ (by decide) (k := 1) (by decide)]
    fin_cases j <;> simp [hy22MatrixR3]
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [3, 2] hdim _ j
      ⟨0, ⟨1, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;> simp [hy22MatrixR3, coeff_eq_zero_of_five_lt hF]
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [3, 2] hdim _ j
      ⟨1, ⟨0, by decide⟩⟩ (by decide) (k := 2) (by decide)]
    fin_cases j <;> simp [hy22MatrixR3, coeff_mul_X_pow', coeff_derivative] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [3, 2] hdim _ j
      ⟨1, ⟨1, by decide⟩⟩ (by decide) (k := 1) (by decide)]
    fin_cases j <;>
      simp [hy22MatrixR3, coeff_derivative, coeff_eq_zero_of_five_lt hF] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [3, 2] hdim _ j
      ⟨1, ⟨2, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;> simp [hy22MatrixR3, coeff_derivative, coeff_eq_zero_of_five_lt hF] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [3, 2] hdim _ j
      ⟨2, ⟨0, by decide⟩⟩ (by decide) (k := 1) (by decide)]
    fin_cases j <;>
      simp [hy22MatrixR3, coeff_derivative, Function.iterate_succ_apply',
        coeff_eq_zero_of_five_lt hF] <;>
      ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [3, 2] hdim _ j
      ⟨2, ⟨1, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;>
      simp [hy22MatrixR3, coeff_derivative, Function.iterate_succ_apply',
        coeff_eq_zero_of_five_lt hF] <;>
      ring

/-- Over a field $K$, for a quintic $F \in K[X]$ (`F.natDegree = 5`, `F.leadingCoeff ≠ 0`),
HY22's three polynomials $R_1, R_2, R_3$ match $a_5 D(5)$, $D(4, 1)$, and $D(3, 2)$ respectively. -/
theorem hy22_quintic_discriminants {K : Type*} [Field K] (F : K[X]) (hF : F.natDegree = 5)
    (hlc : F.leadingCoeff ≠ 0) :
    (yhzMatrixP1 F).det = F.leadingCoeff * multiplicityDiscriminant F [5] ∧
    (F.leadingCoeff)⁻¹ * (hy22MatrixR2 F).det = multiplicityDiscriminant F [4, 1] ∧
    (F.leadingCoeff)⁻¹ * (hy22MatrixR3 F).det = multiplicityDiscriminant F [3, 2] := by
  have hne : F ≠ 0 := leadingCoeff_ne_zero.mp hlc
  refine ⟨?_, ?_, ?_⟩
  · rw [det_yhzMatrixP1_eq F hF, ← leadingCoeff_mul_multiplicityDiscriminant hne]
  · rw [det_hy22MatrixR2_eq F hF, ← leadingCoeff_mul_multiplicityDiscriminant hne,
      inv_mul_cancel_left₀ hlc]
  · rw [det_hy22MatrixR3_eq F hF, ← leadingCoeff_mul_multiplicityDiscriminant hne,
      inv_mul_cancel_left₀ hlc]

/-- The $7 \times 7$ matrix whose determinant divided by $a_5$ is $D(3, 1, 1)$
(`SCM-2023-0009.tex`, Example 3.3). -/
def hy22Matrix3_1_1 (F : R[X]) : Matrix (Fin 7) (Fin 7) R :=
  let a : ℕ → R := F.coeff
  Matrix.of fun i => match i.1 with
    | 0 => ![a 5, a 4, a 3, a 2, a 1, a 0, 0]
    | 1 => ![0, a 5, a 4, a 3, a 2, a 1, a 0]
    | 2 => ![5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1, 0, 0]
    | 3 => ![0, 5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1, 0]
    | 4 => ![0, 0, 5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1]
    | 5 => ![0, 0, 0, 20 * a 5, 12 * a 4, 6 * a 3, 2 * a 2]
    | _ => ![0, 0, 0, 0, 60 * a 5, 24 * a 4, 6 * a 3]

/-- The $6 \times 6$ matrix whose determinant divided by $a_5$ is $D(2, 2, 1)$
(`SCM-2023-0009.tex`, Example 3.3). -/
def hy22Matrix2_2_1 (F : R[X]) : Matrix (Fin 6) (Fin 6) R :=
  let a : ℕ → R := F.coeff
  Matrix.of fun i => match i.1 with
    | 0 => ![a 5, a 4, a 3, a 2, a 1, a 0]
    | 1 => ![5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1, 0]
    | 2 => ![0, 5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1]
    | 3 => ![0, 20 * a 5, 12 * a 4, 6 * a 3, 2 * a 2, 0]
    | 4 => ![0, 0, 20 * a 5, 12 * a 4, 6 * a 3, 2 * a 2]
    | _ => ![0, 0, 0, 60 * a 5, 24 * a 4, 6 * a 3]

/-- The $6 \times 6$ matrix whose determinant divided by $a_5$ is $D(2, 1, 1, 1)$
(`SCM-2023-0009.tex`, Example 3.3). -/
def hy22Matrix2_1_1_1 (F : R[X]) : Matrix (Fin 6) (Fin 6) R :=
  let a : ℕ → R := F.coeff
  Matrix.of fun i => match i.1 with
    | 0 => ![a 5, a 4, a 3, a 2, a 1, a 0]
    | 1 => ![5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1, 0]
    | 2 => ![0, 5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1]
    | 3 => ![0, 0, 20 * a 5, 12 * a 4, 6 * a 3, 2 * a 2]
    | 4 => ![0, 0, 0, 60 * a 5, 24 * a 4, 6 * a 3]
    | _ => ![0, 0, 0, 0, 120 * a 5, 24 * a 4]

/-- The $5 \times 5$ matrix whose determinant divided by $a_5$ is $D(1, 1, 1, 1, 1)$
(`SCM-2023-0009.tex`, Example 3.3). -/
def hy22Matrix1_1_1_1_1 (F : R[X]) : Matrix (Fin 5) (Fin 5) R :=
  let a : ℕ → R := F.coeff
  Matrix.of fun i => match i.1 with
    | 0 => ![5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1]
    | 1 => ![0, 20 * a 5, 12 * a 4, 6 * a 3, 2 * a 2]
    | 2 => ![0, 0, 60 * a 5, 24 * a 4, 6 * a 3]
    | 3 => ![0, 0, 0, 120 * a 5, 24 * a 4]
    | _ => ![0, 0, 0, 0, 120 * a 5]

/-- Example 3.3 ($n = 5$): `(hy22Matrix3_1_1 F).det = multiplicityDiscriminantDet F [3, 1, 1]`. -/
theorem det_hy22Matrix3_1_1_eq (F : R[X]) (hF : F.natDegree = 5) :
    (hy22Matrix3_1_1 F).det = multiplicityDiscriminantDet F [3, 1, 1] := by
  have hdim : (∑ i, blockRowCounts [3, 1, 1] i) = 7 := by decide
  rw [multiplicityDiscriminantDet_def, detPoly_def, ← Matrix.det_reindex_self (finCongr hdim)
    (coefMatrix (multiplicityDiscriminantPolys F [3, 1, 1]))]
  congr 1
  ext i j
  fin_cases i
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [3, 1, 1] hdim _ j
      ⟨0, ⟨0, by decide⟩⟩ (by decide) (k := 1) (by decide)]
    fin_cases j <;> simp [hy22Matrix3_1_1]
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [3, 1, 1] hdim _ j
      ⟨0, ⟨1, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;> simp [hy22Matrix3_1_1, coeff_eq_zero_of_five_lt hF]
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [3, 1, 1] hdim _ j
      ⟨1, ⟨0, by decide⟩⟩ (by decide) (k := 2) (by decide)]
    fin_cases j <;> simp [hy22Matrix3_1_1, coeff_mul_X_pow', coeff_derivative] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [3, 1, 1] hdim _ j
      ⟨1, ⟨1, by decide⟩⟩ (by decide) (k := 1) (by decide)]
    fin_cases j <;>
      simp [hy22Matrix3_1_1, coeff_derivative, coeff_eq_zero_of_five_lt hF] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [3, 1, 1] hdim _ j
      ⟨1, ⟨2, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;> simp [hy22Matrix3_1_1, coeff_derivative, coeff_eq_zero_of_five_lt hF] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [3, 1, 1] hdim _ j
      ⟨2, ⟨0, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;>
      simp [hy22Matrix3_1_1, coeff_derivative, Function.iterate_succ_apply',
        coeff_eq_zero_of_five_lt hF] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [3, 1, 1] hdim _ j
      ⟨3, ⟨0, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;>
      simp [hy22Matrix3_1_1, coeff_derivative, Function.iterate_succ_apply',
        coeff_eq_zero_of_five_lt hF] <;> ring

/-- Example 3.3 ($n = 5$): `(hy22Matrix2_2_1 F).det = multiplicityDiscriminantDet F [2, 2, 1]`. -/
theorem det_hy22Matrix2_2_1_eq (F : R[X]) (hF : F.natDegree = 5) :
    (hy22Matrix2_2_1 F).det = multiplicityDiscriminantDet F [2, 2, 1] := by
  have hdim : (∑ i, blockRowCounts [2, 2, 1] i) = 6 := by decide
  rw [multiplicityDiscriminantDet_def, detPoly_def, ← Matrix.det_reindex_self (finCongr hdim)
    (coefMatrix (multiplicityDiscriminantPolys F [2, 2, 1]))]
  congr 1
  ext i j
  fin_cases i
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [2, 2, 1] hdim _ j
      ⟨0, ⟨0, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;> simp [hy22Matrix2_2_1]
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [2, 2, 1] hdim _ j
      ⟨1, ⟨0, by decide⟩⟩ (by decide) (k := 1) (by decide)]
    fin_cases j <;> simp [hy22Matrix2_2_1, coeff_derivative] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [2, 2, 1] hdim _ j
      ⟨1, ⟨1, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;> simp [hy22Matrix2_2_1, coeff_derivative, coeff_eq_zero_of_five_lt hF] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [2, 2, 1] hdim _ j
      ⟨2, ⟨0, by decide⟩⟩ (by decide) (k := 1) (by decide)]
    fin_cases j <;>
      simp [hy22Matrix2_2_1, coeff_derivative, Function.iterate_succ_apply',
        coeff_eq_zero_of_five_lt hF] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [2, 2, 1] hdim _ j
      ⟨2, ⟨1, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;>
      simp [hy22Matrix2_2_1, coeff_derivative, Function.iterate_succ_apply',
        coeff_eq_zero_of_five_lt hF] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [2, 2, 1] hdim _ j
      ⟨3, ⟨0, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;>
      simp [hy22Matrix2_2_1, coeff_derivative, Function.iterate_succ_apply',
        coeff_eq_zero_of_five_lt hF] <;> ring

/-- Example 3.3 ($n = 5$):
`(hy22Matrix2_1_1_1 F).det = multiplicityDiscriminantDet F [2, 1, 1, 1]`. -/
theorem det_hy22Matrix2_1_1_1_eq (F : R[X]) (hF : F.natDegree = 5) :
    (hy22Matrix2_1_1_1 F).det = multiplicityDiscriminantDet F [2, 1, 1, 1] := by
  have hdim : (∑ i, blockRowCounts [2, 1, 1, 1] i) = 6 := by decide
  rw [multiplicityDiscriminantDet_def, detPoly_def, ← Matrix.det_reindex_self (finCongr hdim)
    (coefMatrix (multiplicityDiscriminantPolys F [2, 1, 1, 1]))]
  congr 1
  ext i j
  fin_cases i
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [2, 1, 1, 1] hdim _ j
      ⟨0, ⟨0, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;> simp [hy22Matrix2_1_1_1]
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [2, 1, 1, 1] hdim _ j
      ⟨1, ⟨0, by decide⟩⟩ (by decide) (k := 1) (by decide)]
    fin_cases j <;> simp [hy22Matrix2_1_1_1, coeff_derivative] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [2, 1, 1, 1] hdim _ j
      ⟨1, ⟨1, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;> simp [hy22Matrix2_1_1_1, coeff_derivative, coeff_eq_zero_of_five_lt hF] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [2, 1, 1, 1] hdim _ j
      ⟨2, ⟨0, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;>
      simp [hy22Matrix2_1_1_1, coeff_derivative, Function.iterate_succ_apply',
        coeff_eq_zero_of_five_lt hF] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [2, 1, 1, 1] hdim _ j
      ⟨3, ⟨0, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;>
      simp [hy22Matrix2_1_1_1, coeff_derivative, Function.iterate_succ_apply',
        coeff_eq_zero_of_five_lt hF] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [2, 1, 1, 1] hdim _ j
      ⟨4, ⟨0, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;>
      simp [hy22Matrix2_1_1_1, coeff_derivative, Function.iterate_succ_apply',
        coeff_eq_zero_of_five_lt hF] <;> ring

/-- Example 3.3 ($n = 5$):
`(hy22Matrix1_1_1_1_1 F).det = multiplicityDiscriminantDet F [1, 1, 1, 1, 1]`. -/
theorem det_hy22Matrix1_1_1_1_1_eq (F : R[X]) (hF : F.natDegree = 5) :
    (hy22Matrix1_1_1_1_1 F).det = multiplicityDiscriminantDet F [1, 1, 1, 1, 1] := by
  have hdim : (∑ i, blockRowCounts [1, 1, 1, 1, 1] i) = 5 := by decide
  rw [multiplicityDiscriminantDet_def, detPoly_def, ← Matrix.det_reindex_self (finCongr hdim)
    (coefMatrix (multiplicityDiscriminantPolys F [1, 1, 1, 1, 1]))]
  congr 1
  ext i j
  fin_cases i
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [1, 1, 1, 1, 1] hdim _ j
      ⟨1, ⟨0, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;> simp [hy22Matrix1_1_1_1_1, coeff_derivative] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [1, 1, 1, 1, 1] hdim _ j
      ⟨2, ⟨0, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;>
      simp [hy22Matrix1_1_1_1_1, coeff_derivative, Function.iterate_succ_apply',
        coeff_eq_zero_of_five_lt hF] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [1, 1, 1, 1, 1] hdim _ j
      ⟨3, ⟨0, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;>
      simp [hy22Matrix1_1_1_1_1, coeff_derivative, Function.iterate_succ_apply',
        coeff_eq_zero_of_five_lt hF] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [1, 1, 1, 1, 1] hdim _ j
      ⟨4, ⟨0, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    fin_cases j <;>
      simp [hy22Matrix1_1_1_1_1, coeff_derivative, Function.iterate_succ_apply',
        coeff_eq_zero_of_five_lt hF] <;> ring
  · rw [coefMatrix_multiplicityDiscriminantPolys_eq F [1, 1, 1, 1, 1] hdim _ j
      ⟨5, ⟨0, by decide⟩⟩ (by decide) (k := 0) (by decide)]
    (fin_cases j <;>
      simp [hy22Matrix1_1_1_1_1, coeff_derivative, Function.iterate_succ_apply',
        coeff_eq_zero_of_five_lt hF]); ring

/-- Complete Example 3.3 verification ($n = 5$): all seven explicit coefficient matrices match
`multiplicityDiscriminant` after scaling by `(F.leadingCoeff)⁻¹`. -/
theorem example3_3_explicit_matrices {K : Type*} [Field K] (F : K[X]) (hF : F.natDegree = 5)
    (hlc : F.leadingCoeff ≠ 0) :
    (F.leadingCoeff)⁻¹ * (yhzMatrixP1 F).det = multiplicityDiscriminant F [5] ∧
    (F.leadingCoeff)⁻¹ * (hy22MatrixR2 F).det = multiplicityDiscriminant F [4, 1] ∧
    (F.leadingCoeff)⁻¹ * (hy22MatrixR3 F).det = multiplicityDiscriminant F [3, 2] ∧
    (F.leadingCoeff)⁻¹ * (hy22Matrix3_1_1 F).det = multiplicityDiscriminant F [3, 1, 1] ∧
    (F.leadingCoeff)⁻¹ * (hy22Matrix2_2_1 F).det = multiplicityDiscriminant F [2, 2, 1] ∧
    (F.leadingCoeff)⁻¹ * (hy22Matrix2_1_1_1 F).det = multiplicityDiscriminant F [2, 1, 1, 1] ∧
    (F.leadingCoeff)⁻¹ * (hy22Matrix1_1_1_1_1 F).det =
      multiplicityDiscriminant F [1, 1, 1, 1, 1] := by
  have hne : F ≠ 0 := leadingCoeff_ne_zero.mp hlc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det_yhzMatrixP1_eq F hF, ← leadingCoeff_mul_multiplicityDiscriminant hne,
      inv_mul_cancel_left₀ hlc]
  · rw [det_hy22MatrixR2_eq F hF, ← leadingCoeff_mul_multiplicityDiscriminant hne,
      inv_mul_cancel_left₀ hlc]
  · rw [det_hy22MatrixR3_eq F hF, ← leadingCoeff_mul_multiplicityDiscriminant hne,
      inv_mul_cancel_left₀ hlc]
  · rw [det_hy22Matrix3_1_1_eq F hF, ← leadingCoeff_mul_multiplicityDiscriminant hne,
      inv_mul_cancel_left₀ hlc]
  · rw [det_hy22Matrix2_2_1_eq F hF, ← leadingCoeff_mul_multiplicityDiscriminant hne,
      inv_mul_cancel_left₀ hlc]
  · rw [det_hy22Matrix2_1_1_1_eq F hF, ← leadingCoeff_mul_multiplicityDiscriminant hne,
      inv_mul_cancel_left₀ hlc]
  · rw [det_hy22Matrix1_1_1_1_1_eq F hF, ← leadingCoeff_mul_multiplicityDiscriminant hne,
      inv_mul_cancel_left₀ hlc]

/-! #### Bridges to `TauCeti` Subresultants and Mathlib Resultants -/

/-- Matrix identity identifying YHZ's $P_1$ with `Polynomial.subresultantMatrix F F' 5 4 0`
(after row/column reversal and transposition). -/
theorem yhzMatrixP1_eq_subresultantMatrix (F : R[X]) :
    yhzMatrixP1 F =
      Matrix.transpose
        ((Polynomial.subresultantMatrix F F.derivative 5 4 0).reindex
          Fin.revPerm Fin.revPerm) := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.reindex_apply]
  fin_cases i
  · change yhzMatrixP1 F 0 j =
      (Polynomial.subresultantMatrix F F.derivative 5 4 0) (Fin.revPerm.symm j) (Fin.natAdd 5 3)
    rw [Polynomial.subresultantMatrix_natAdd]
    fin_cases j <;> simp [yhzMatrixP1]
  · change yhzMatrixP1 F 1 j =
      (Polynomial.subresultantMatrix F F.derivative 5 4 0) (Fin.revPerm.symm j) (Fin.natAdd 5 2)
    rw [Polynomial.subresultantMatrix_natAdd]
    fin_cases j <;> simp [yhzMatrixP1]
  · change yhzMatrixP1 F 2 j =
      (Polynomial.subresultantMatrix F F.derivative 5 4 0) (Fin.revPerm.symm j) (Fin.natAdd 5 1)
    rw [Polynomial.subresultantMatrix_natAdd]
    fin_cases j <;> simp [yhzMatrixP1]
  · change yhzMatrixP1 F 3 j =
      (Polynomial.subresultantMatrix F F.derivative 5 4 0) (Fin.revPerm.symm j) (Fin.natAdd 5 0)
    rw [Polynomial.subresultantMatrix_natAdd]
    fin_cases j <;> simp [yhzMatrixP1]
  · change yhzMatrixP1 F 4 j =
      (Polynomial.subresultantMatrix F F.derivative 5 4 0) (Fin.revPerm.symm j) (Fin.castAdd 4 4)
    rw [Polynomial.subresultantMatrix_castAdd]
    fin_cases j <;> simp [yhzMatrixP1, Polynomial.coeff_derivative] <;> ring
  · change yhzMatrixP1 F 5 j =
      (Polynomial.subresultantMatrix F F.derivative 5 4 0) (Fin.revPerm.symm j) (Fin.castAdd 4 3)
    rw [Polynomial.subresultantMatrix_castAdd]
    fin_cases j <;> simp [yhzMatrixP1, Polynomial.coeff_derivative] <;> ring
  · change yhzMatrixP1 F 6 j =
      (Polynomial.subresultantMatrix F F.derivative 5 4 0) (Fin.revPerm.symm j) (Fin.castAdd 4 2)
    rw [Polynomial.subresultantMatrix_castAdd]
    fin_cases j <;> simp [yhzMatrixP1, Polynomial.coeff_derivative] <;> ring
  · change yhzMatrixP1 F 7 j =
      (Polynomial.subresultantMatrix F F.derivative 5 4 0) (Fin.revPerm.symm j) (Fin.castAdd 4 1)
    rw [Polynomial.subresultantMatrix_castAdd]
    fin_cases j <;> simp [yhzMatrixP1, Polynomial.coeff_derivative] <;> ring
  · change yhzMatrixP1 F 8 j =
      (Polynomial.subresultantMatrix F F.derivative 5 4 0) (Fin.revPerm.symm j) (Fin.castAdd 4 0)
    rw [Polynomial.subresultantMatrix_castAdd]
    fin_cases j <;> simp [yhzMatrixP1, Polynomial.coeff_derivative] <;> ring

/-- YHZ's $P_1 = Q_1 = R_1$ equals the $0$-th principal subresultant coefficient of $F$ and $F'$
and Mathlib's `Polynomial.resultant F F.derivative 5 4`. -/
theorem det_yhzMatrixP1_eq_psc (F : R[X]) :
    (yhzMatrixP1 F).det = Polynomial.psc F F.derivative 5 4 0 := by
  rw [yhzMatrixP1_eq_subresultantMatrix, Matrix.det_transpose, Matrix.det_reindex_self,
    Polynomial.psc_def]

theorem det_yhzMatrixP1_eq_resultant (F : R[X]) :
    (yhzMatrixP1 F).det = Polynomial.resultant F F.derivative 5 4 := by
  rw [det_yhzMatrixP1_eq_psc, Polynomial.psc_zero]

/-- Matrix identity identifying YHZ's $P_2 = Q_2$ with `Polynomial.subresultantMatrix F F' 5 4 1`.
-/
theorem yhzMatrixP2_eq_subresultantMatrix (F : R[X]) :
    yhzMatrixP2 F =
      Matrix.transpose
        ((Polynomial.subresultantMatrix F F.derivative 5 4 1).reindex
          Fin.revPerm Fin.revPerm) := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.reindex_apply]
  fin_cases i
  · change yhzMatrixP2 F 0 j =
      (Polynomial.subresultantMatrix F F.derivative 5 4 1) (Fin.revPerm.symm j) (Fin.natAdd 4 2)
    rw [Polynomial.subresultantMatrix_natAdd]
    fin_cases j <;> simp [yhzMatrixP2]
  · change yhzMatrixP2 F 1 j =
      (Polynomial.subresultantMatrix F F.derivative 5 4 1) (Fin.revPerm.symm j) (Fin.natAdd 4 1)
    rw [Polynomial.subresultantMatrix_natAdd]
    fin_cases j <;> simp [yhzMatrixP2]
  · change yhzMatrixP2 F 2 j =
      (Polynomial.subresultantMatrix F F.derivative 5 4 1) (Fin.revPerm.symm j) (Fin.natAdd 4 0)
    rw [Polynomial.subresultantMatrix_natAdd]
    fin_cases j <;> simp [yhzMatrixP2]
  · change yhzMatrixP2 F 3 j =
      (Polynomial.subresultantMatrix F F.derivative 5 4 1) (Fin.revPerm.symm j) (Fin.castAdd 3 3)
    rw [Polynomial.subresultantMatrix_castAdd]
    fin_cases j <;> simp [yhzMatrixP2, Polynomial.coeff_derivative] <;> ring
  · change yhzMatrixP2 F 4 j =
      (Polynomial.subresultantMatrix F F.derivative 5 4 1) (Fin.revPerm.symm j) (Fin.castAdd 3 2)
    rw [Polynomial.subresultantMatrix_castAdd]
    fin_cases j <;> simp [yhzMatrixP2, Polynomial.coeff_derivative] <;> ring
  · change yhzMatrixP2 F 5 j =
      (Polynomial.subresultantMatrix F F.derivative 5 4 1) (Fin.revPerm.symm j) (Fin.castAdd 3 1)
    rw [Polynomial.subresultantMatrix_castAdd]
    fin_cases j <;> simp [yhzMatrixP2, Polynomial.coeff_derivative] <;> ring
  · change yhzMatrixP2 F 6 j =
      (Polynomial.subresultantMatrix F F.derivative 5 4 1) (Fin.revPerm.symm j) (Fin.castAdd 3 0)
    rw [Polynomial.subresultantMatrix_castAdd]
    fin_cases j <;> simp [yhzMatrixP2, Polynomial.coeff_derivative] <;> ring

/-- YHZ's $P_2 = Q_2$ equals the $1$-st principal subresultant coefficient of $F$ and $F'$. -/
theorem det_yhzMatrixP2_eq_psc (F : R[X]) :
    (yhzMatrixP2 F).det = Polynomial.psc F F.derivative 5 4 1 := by
  rw [yhzMatrixP2_eq_subresultantMatrix, Matrix.det_transpose, Matrix.det_reindex_self,
    Polynomial.psc_def]

/-- Matrix identity identifying $P_{3,11} = Q_3$ with `Polynomial.subresultantMatrix F F' 5 4 2`.
-/
theorem yhzMatrixP3_11_eq_subresultantMatrix (F : R[X]) :
    yhzMatrixP3_11 F =
      Matrix.transpose
        ((Polynomial.subresultantMatrix F F.derivative 5 4 2).reindex
          Fin.revPerm Fin.revPerm) := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.reindex_apply]
  fin_cases i
  · change yhzMatrixP3_11 F 0 j =
      (Polynomial.subresultantMatrix F F.derivative 5 4 2) (Fin.revPerm.symm j) (Fin.natAdd 3 1)
    rw [Polynomial.subresultantMatrix_natAdd]
    fin_cases j <;> simp [yhzMatrixP3_11]
  · change yhzMatrixP3_11 F 1 j =
      (Polynomial.subresultantMatrix F F.derivative 5 4 2) (Fin.revPerm.symm j) (Fin.natAdd 3 0)
    rw [Polynomial.subresultantMatrix_natAdd]
    fin_cases j <;> simp [yhzMatrixP3_11]
  · change yhzMatrixP3_11 F 2 j =
      (Polynomial.subresultantMatrix F F.derivative 5 4 2) (Fin.revPerm.symm j) (Fin.castAdd 2 2)
    rw [Polynomial.subresultantMatrix_castAdd]
    fin_cases j <;> simp [yhzMatrixP3_11, Polynomial.coeff_derivative] <;> ring
  · change yhzMatrixP3_11 F 3 j =
      (Polynomial.subresultantMatrix F F.derivative 5 4 2) (Fin.revPerm.symm j) (Fin.castAdd 2 1)
    rw [Polynomial.subresultantMatrix_castAdd]
    fin_cases j <;> simp [yhzMatrixP3_11, Polynomial.coeff_derivative] <;> ring
  · change yhzMatrixP3_11 F 4 j =
      (Polynomial.subresultantMatrix F F.derivative 5 4 2) (Fin.revPerm.symm j) (Fin.castAdd 2 0)
    rw [Polynomial.subresultantMatrix_castAdd]
    fin_cases j <;> simp [yhzMatrixP3_11, Polynomial.coeff_derivative] <;> ring

/-- Matrix identity identifying $P_{3,12}$ with `Polynomial.subresultantCoeffMatrix F F' 5 4 2 1`.
-/
theorem yhzMatrixP3_12_eq_subresultantCoeffMatrix (F : R[X]) :
    yhzMatrixP3_12 F =
      Matrix.transpose
        ((Polynomial.subresultantCoeffMatrix F F.derivative 5 4 2 1).reindex
          Fin.revPerm Fin.revPerm) := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.reindex_apply]
  fin_cases i
  · change yhzMatrixP3_12 F 0 j =
      (Polynomial.subresultantCoeffMatrix F F.derivative 5 4 2 1)
        (Fin.revPerm.symm j) (Fin.natAdd 3 1)
    rw [Polynomial.subresultantCoeffMatrix_natAdd]
    fin_cases j <;> simp [yhzMatrixP3_12]
  · change yhzMatrixP3_12 F 1 j =
      (Polynomial.subresultantCoeffMatrix F F.derivative 5 4 2 1)
        (Fin.revPerm.symm j) (Fin.natAdd 3 0)
    rw [Polynomial.subresultantCoeffMatrix_natAdd]
    fin_cases j <;> simp [yhzMatrixP3_12]
  · change yhzMatrixP3_12 F 2 j =
      (Polynomial.subresultantCoeffMatrix F F.derivative 5 4 2 1)
        (Fin.revPerm.symm j) (Fin.castAdd 2 2)
    rw [Polynomial.subresultantCoeffMatrix_castAdd]
    fin_cases j <;> simp [yhzMatrixP3_12, Polynomial.coeff_derivative] <;> ring
  · change yhzMatrixP3_12 F 3 j =
      (Polynomial.subresultantCoeffMatrix F F.derivative 5 4 2 1)
        (Fin.revPerm.symm j) (Fin.castAdd 2 1)
    rw [Polynomial.subresultantCoeffMatrix_castAdd]
    fin_cases j <;> simp [yhzMatrixP3_12, Polynomial.coeff_derivative] <;> ring
  · change yhzMatrixP3_12 F 4 j =
      (Polynomial.subresultantCoeffMatrix F F.derivative 5 4 2 1)
        (Fin.revPerm.symm j) (Fin.castAdd 2 0)
    rw [Polynomial.subresultantCoeffMatrix_castAdd]
    fin_cases j <;> simp [yhzMatrixP3_12, Polynomial.coeff_derivative] <;> ring

/-- Matrix identity identifying $P_{3,13}$ with `Polynomial.subresultantCoeffMatrix F F' 5 4 2 0`.
-/
theorem yhzMatrixP3_13_eq_subresultantCoeffMatrix (F : R[X]) :
    yhzMatrixP3_13 F =
      Matrix.transpose
        ((Polynomial.subresultantCoeffMatrix F F.derivative 5 4 2 0).reindex
          Fin.revPerm Fin.revPerm) := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.reindex_apply]
  fin_cases i
  · change yhzMatrixP3_13 F 0 j =
      (Polynomial.subresultantCoeffMatrix F F.derivative 5 4 2 0)
        (Fin.revPerm.symm j) (Fin.natAdd 3 1)
    rw [Polynomial.subresultantCoeffMatrix_natAdd]
    fin_cases j <;> simp [yhzMatrixP3_13]
  · change yhzMatrixP3_13 F 1 j =
      (Polynomial.subresultantCoeffMatrix F F.derivative 5 4 2 0)
        (Fin.revPerm.symm j) (Fin.natAdd 3 0)
    rw [Polynomial.subresultantCoeffMatrix_natAdd]
    fin_cases j <;> simp [yhzMatrixP3_13]
  · change yhzMatrixP3_13 F 2 j =
      (Polynomial.subresultantCoeffMatrix F F.derivative 5 4 2 0)
        (Fin.revPerm.symm j) (Fin.castAdd 2 2)
    rw [Polynomial.subresultantCoeffMatrix_castAdd]
    fin_cases j <;> simp [yhzMatrixP3_13, Polynomial.coeff_derivative] <;> ring
  · change yhzMatrixP3_13 F 3 j =
      (Polynomial.subresultantCoeffMatrix F F.derivative 5 4 2 0)
        (Fin.revPerm.symm j) (Fin.castAdd 2 1)
    rw [Polynomial.subresultantCoeffMatrix_castAdd]
    fin_cases j <;> simp [yhzMatrixP3_13, Polynomial.coeff_derivative] <;> ring
  · change yhzMatrixP3_13 F 4 j =
      (Polynomial.subresultantCoeffMatrix F F.derivative 5 4 2 0)
        (Fin.revPerm.symm j) (Fin.castAdd 2 0)
    rw [Polynomial.subresultantCoeffMatrix_castAdd]
    fin_cases j <;> simp [yhzMatrixP3_13, Polynomial.coeff_derivative] <;> ring

theorem det_yhzMatrixP3_11_eq_psc (F : R[X]) :
    (yhzMatrixP3_11 F).det = Polynomial.psc F F.derivative 5 4 2 := by
  rw [yhzMatrixP3_11_eq_subresultantMatrix, Matrix.det_transpose, Matrix.det_reindex_self,
    Polynomial.psc_def]

theorem det_yhzMatrixP3_12_eq_coeff_subresultant (F : R[X]) :
    (yhzMatrixP3_12 F).det = (Polynomial.subresultant F F.derivative 5 4 2).coeff 1 := by
  rw [yhzMatrixP3_12_eq_subresultantCoeffMatrix, Matrix.det_transpose, Matrix.det_reindex_self,
    ← Polynomial.subresultantCoeff_def, Polynomial.coeff_subresultant]
  simp

theorem det_yhzMatrixP3_13_eq_coeff_subresultant (F : R[X]) :
    (yhzMatrixP3_13 F).det = (Polynomial.subresultant F F.derivative 5 4 2).coeff 0 := by
  rw [yhzMatrixP3_13_eq_subresultantCoeffMatrix, Matrix.det_transpose, Matrix.det_reindex_self,
    ← Polynomial.subresultantCoeff_def, Polynomial.coeff_subresultant]
  simp

/-- YHZ's nested discriminant $P_3$ equals the resultant of the $2$-nd subresultant polynomial
$S = \mathrm{subresultant}(F, F', 5, 4, 2)$ and its derivative $S'$ (order $(2, 1)$). -/
theorem yhzPolyP3_eq_resultant_subresultant (F : R[X]) :
    yhzPolyP3 F =
      Polynomial.resultant (Polynomial.subresultant F F.derivative 5 4 2)
        (Polynomial.subresultant F F.derivative 5 4 2).derivative 2 1 := by
  set S := Polynomial.subresultant F F.derivative 5 4 2
  have hc2 : S.coeff 2 = (yhzMatrixP3_11 F).det := by
    rw [det_yhzMatrixP3_11_eq_psc, ← Polynomial.subresultantCoeff_self]
    dsimp only [S]
    rw [Polynomial.coeff_subresultant]
    simp
  have hc1 : S.coeff 1 = (yhzMatrixP3_12 F).det :=
    (det_yhzMatrixP3_12_eq_coeff_subresultant F).symm
  have hc0 : S.coeff 0 = (yhzMatrixP3_13 F).det :=
    (det_yhzMatrixP3_13_eq_coeff_subresultant F).symm
  rw [← Polynomial.psc_zero, Polynomial.psc_def, yhzPolyP3]
  let lhs : Matrix (Fin 3) (Fin 3) R :=
    Matrix.of fun i => match i.1 with
      | 0 => ![(yhzMatrixP3_11 F).det, (yhzMatrixP3_12 F).det, (yhzMatrixP3_13 F).det]
      | 1 => ![2 * (yhzMatrixP3_11 F).det, (yhzMatrixP3_12 F).det, 0]
      | _ => ![0, 2 * (yhzMatrixP3_11 F).det, (yhzMatrixP3_12 F).det]
  have hmat :
      lhs = Matrix.transpose
        ((Polynomial.subresultantMatrix S S.derivative 2 1 0).reindex
          Fin.revPerm Fin.revPerm) := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.reindex_apply]
    fin_cases i
    · change lhs 0 j =
        (Polynomial.subresultantMatrix S S.derivative 2 1 0) (Fin.revPerm.symm j) (Fin.natAdd 2 0)
      rw [Polynomial.subresultantMatrix_natAdd]
      fin_cases j <;> simp [lhs, hc0, hc1, hc2]
    · change lhs 1 j =
        (Polynomial.subresultantMatrix S S.derivative 2 1 0) (Fin.revPerm.symm j) (Fin.castAdd 1 1)
      rw [Polynomial.subresultantMatrix_castAdd]
      fin_cases j <;> simp [lhs, Polynomial.coeff_derivative, hc1, hc2]
      · ring
    · change lhs 2 j =
        (Polynomial.subresultantMatrix S S.derivative 2 1 0) (Fin.revPerm.symm j) (Fin.castAdd 1 0)
      rw [Polynomial.subresultantMatrix_castAdd]
      fin_cases j <;> simp [lhs, Polynomial.coeff_derivative, hc1, hc2]
      · ring
  change lhs.det = _
  rw [hmat, Matrix.det_transpose, Matrix.det_reindex_self]

/-! #### Explicit Quintic $(2, 2, 1)$ Comparison on `examplePoly2_2` -/

private noncomputable def examplePoly2_2Int : ℤ[X] :=
  X ^ 5 - 5 * X ^ 4 + 7 * X ^ 3 + X ^ 2 - 8 * X + 4

private def examplePoly2_2IntCoeffs : ℕ → ℤ
  | 0 => 4
  | 1 => -8
  | 2 => 1
  | 3 => 7
  | 4 => -5
  | 5 => 1
  | _ => 0

private lemma examplePoly2_2Int_eq_sum :
    examplePoly2_2Int = ∑ i : Fin 6, monomial i.1 (examplePoly2_2IntCoeffs i.1) := by
  have h0 : ((0 : Fin 6) : ℕ) = 0 := rfl
  have h1 : ((1 : Fin 6) : ℕ) = 1 := rfl
  have h2 : ((2 : Fin 6) : ℕ) = 2 := rfl
  have h3 : ((3 : Fin 6) : ℕ) = 3 := rfl
  have h4 : ((4 : Fin 6) : ℕ) = 4 := rfl
  have h5 : ((5 : Fin 6) : ℕ) = 5 := rfl
  rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]
  dsimp only [examplePoly2_2IntCoeffs]
  simp only [examplePoly2_2Int, ← C_mul_X_pow_eq_monomial, eq_intCast, Int.cast_ofNat,
    Int.cast_neg, Int.cast_one]
  ring

private lemma coeff_examplePoly2_2Int (k : ℕ) :
    examplePoly2_2Int.coeff k = examplePoly2_2IntCoeffs k := by
  change (Polynomial.lcoeff ℤ k) examplePoly2_2Int = _
  rw [examplePoly2_2Int_eq_sum, map_sum]
  simp only [Polynomial.lcoeff_apply]
  rcases lt_or_ge k 6 with hk | hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb
      have hb' : b.1 ≠ k := fun h => hb (Fin.ext h)
      simp [Polynomial.coeff_monomial, hb']
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hzero : (∑ i : Fin 6, (monomial i.1 (examplePoly2_2IntCoeffs i.1)).coeff k) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      have hb : b.1 ≠ k := by omega
      simp [Polynomial.coeff_monomial, hb]
    rw [hzero]
    rcases k with _ | _ | _ | _ | _ | _ | k
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rfl

private lemma map_examplePoly2_2Int :
    examplePoly2_2Int.map (Int.castRingHom ℂ) = examplePoly2_2 := by
  rw [examplePoly2_2_def]
  simp [examplePoly2_2Int]

private lemma examplePoly2_2Int_eq_prod :
    examplePoly2_2Int =
      C (1 : ℤ) * ∏ i : Fin 3, (X - C (![(1 : ℤ), 2, -1] i)) ^ (![2, 2, 1] i) := by
  rw [Fin.prod_univ_three]
  simp only [examplePoly2_2Int, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_one, map_ofNat, map_neg]
  ring

private def det5 (A : Matrix (Fin 5) (Fin 5) ℤ) : ℤ :=
  ∑ j : Fin 5, (-1 : ℤ) ^ j.1 * A 0 j *
    (∑ k : Fin 4, (-1 : ℤ) ^ k.1 * (A.submatrix Fin.succ j.succAbove) 0 k *
      let B := (A.submatrix Fin.succ j.succAbove).submatrix Fin.succ k.succAbove
      (B 0 0 * B 1 1 * B 2 2 - B 0 0 * B 1 2 * B 2 1 - B 0 1 * B 1 0 * B 2 2 +
        B 0 1 * B 1 2 * B 2 0 + B 0 2 * B 1 0 * B 2 1 - B 0 2 * B 1 1 * B 2 0))

private lemma det_eq_det5 (A : Matrix (Fin 5) (Fin 5) ℤ) : A.det = det5 A := by
  rw [det5, Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.det_succ_row_zero, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.det_fin_three]

private lemma det_yhzMatrixP3_11_int :
    (yhzMatrixP3_11 examplePoly2_2Int).det = -144 := by
  let a := examplePoly2_2IntCoeffs
  have hM : yhzMatrixP3_11 examplePoly2_2Int =
      Matrix.of (fun i : Fin 5 => match i.1 with
        | 0 => ![a 5, a 4, a 3, a 2, a 1]
        | 1 => ![0, a 5, a 4, a 3, a 2]
        | 2 => ![5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, a 1]
        | 3 => ![0, 5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2]
        | _ => ![0, 0, 5 * a 5, 4 * a 4, 3 * a 3]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [yhzMatrixP3_11, coeff_examplePoly2_2Int, a]
  rw [hM, det_eq_det5]; decide

private lemma det_yhzMatrixP3_12_int :
    (yhzMatrixP3_12 examplePoly2_2Int).det = 432 := by
  let a := examplePoly2_2IntCoeffs
  have hM : yhzMatrixP3_12 examplePoly2_2Int =
      Matrix.of (fun i : Fin 5 => match i.1 with
        | 0 => ![a 5, a 4, a 3, a 2, a 0]
        | 1 => ![0, a 5, a 4, a 3, a 1]
        | 2 => ![5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, 0]
        | 3 => ![0, 5 * a 5, 4 * a 4, 3 * a 3, a 1]
        | _ => ![0, 0, 5 * a 5, 4 * a 4, 2 * a 2]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [yhzMatrixP3_12, coeff_examplePoly2_2Int, a]
  rw [hM, det_eq_det5]; decide

private lemma det_yhzMatrixP3_13_int :
    (yhzMatrixP3_13 examplePoly2_2Int).det = -288 := by
  let a := examplePoly2_2IntCoeffs
  have hM : yhzMatrixP3_13 examplePoly2_2Int =
      Matrix.of (fun i : Fin 5 => match i.1 with
        | 0 => ![a 5, a 4, a 3, a 2, 0]
        | 1 => ![0, a 5, a 4, a 3, a 0]
        | 2 => ![5 * a 5, 4 * a 4, 3 * a 3, 2 * a 2, 0]
        | 3 => ![0, 5 * a 5, 4 * a 4, 3 * a 3, 0]
        | _ => ![0, 0, 5 * a 5, 4 * a 4, a 1]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [yhzMatrixP3_13, coeff_examplePoly2_2Int, a]
  rw [hM, det_eq_det5]; decide

private lemma yhzPolyP3_int :
    yhzPolyP3 examplePoly2_2Int = 2985984 := by
  rw [yhzPolyP3, det_yhzMatrixP3_11_int, det_yhzMatrixP3_12_int, det_yhzMatrixP3_13_int]
  decide

private lemma yhzMatrixP3_11_map {S : Type*} [CommRing S] (f : R →+* S) (F : R[X]) :
    yhzMatrixP3_11 (F.map f) = f.mapMatrix (yhzMatrixP3_11 F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [yhzMatrixP3_11, Polynomial.coeff_map, map_mul, map_ofNat]

private lemma yhzPolyP3_map {S : Type*} [CommRing S] (f : R →+* S) (F : R[X]) :
    yhzPolyP3 (F.map f) = f (yhzPolyP3 F) := by
  rw [yhzPolyP3_eq_resultant_subresultant, yhzPolyP3_eq_resultant_subresultant,
    ← Polynomial.psc_zero, ← Polynomial.psc_zero]
  conv_lhs =>
    rw [Polynomial.derivative_map, Polynomial.subresultant_map_map f F F.derivative 5 4 2,
      Polynomial.derivative_map]
  exact Polynomial.psc_map_map f _ _ 2 1 0

private noncomputable def hy21Q4BottomPolys (F : R[X]) (pos : Fin 5) : Fin 5 → R[X] :=
  fun k =>
    if k.1 = 4 - pos.1 then F.derivative * X ^ (k.rev : ℕ)
    else Polynomial.hasseDeriv 2 F * X ^ (k.rev : ℕ)

private lemma hy21MatrixQ4Term_eq_coefMatrix {F : R[X]} (hF : F.natDegree ≤ 5) (pos : Fin 5) :
    hy21MatrixQ4Term F pos = coefMatrix (augmentedPolys F (hy21Q4BottomPolys F pos)) := by
  ext i j
  have hj_rev : (j.rev : ℕ) = 8 - j.1 := by rw [Fin.val_rev]; omega
  by_cases hi : i.1 < 4
  · have hi_eq : i = Fin.castAdd 5 ⟨i.1, hi⟩ := Fin.ext rfl
    have hirev : ((⟨i.1, hi⟩ : Fin 4).rev : ℕ) = 3 - i.1 := by rw [Fin.val_rev]; dsimp; omega
    rw [hi_eq, coefMatrix_apply, augmentedPolys_castAdd, hj_rev, hirev,
      Polynomial.coeff_mul_X_pow']
    simp only [hy21MatrixQ4Term, Matrix.of_apply, Fin.val_castAdd, hi, ↓reduceDIte]
    split_ifs
    · have hlt : F.natDegree < 8 - j.1 - (3 - i.1) := by omega
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt hlt).symm
    · rfl
    · congr 1; omega
    · exfalso; omega
    · exfalso; omega
    · rfl
  · have hi_eq : i = Fin.natAdd 4 (⟨i.1 - 4, by have := i.2; omega⟩ : Fin 5) := by
      ext; simp only [Fin.val_natAdd]; omega
    have hirev : ((⟨i.1 - 4, by have := i.2; omega⟩ : Fin 5).rev : ℕ) = 4 - (i.1 - 4) := by
      rw [Fin.val_rev]; dsimp; omega
    rw [hi_eq, coefMatrix_apply, augmentedPolys_natAdd, hj_rev]
    dsimp only [hy21Q4BottomPolys]
    simp only [hy21MatrixQ4Term, Matrix.of_apply, Fin.val_natAdd]
    have hnot : ¬ (4 + (i.1 - 4) < 4) := by omega
    simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, hirev]
    by_cases hk : i.1 - 4 = 4 - pos.1
    · rw [ite_eq_left hk, ite_eq_left hk, Polynomial.coeff_mul_X_pow']
      split_ifs
      · have hdeg : F.natDegree < 8 - j.1 - (4 - (i.1 - 4)) + 1 := by omega
        rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, zero_mul]
      · rfl
      · have hidx : 8 - j.1 - (4 - (i.1 - 4)) + 1 = 5 - (j.1 - (i.1 - 4)) := by omega
        have hnat : 8 - j.1 - (4 - (i.1 - 4)) = 4 - (j.1 - (i.1 - 4)) := by omega
        have h4 : j.1 - (i.1 - 4) ≤ 4 := by omega
        have hk_le : i.1 - 4 ≤ j.1 := by omega
        rw [Polynomial.coeff_derivative, hidx, hnat, Nat.cast_sub h4, Nat.cast_sub hk_le]
        push_cast
        ring
      · exfalso; omega
      · exfalso; omega
      · rfl
    · rw [ite_eq_right hk, ite_eq_right hk, Polynomial.coeff_mul_X_pow']
      split_ifs
      · have hdeg : F.natDegree < 8 - j.1 - (4 - (i.1 - 4)) + 2 := by omega
        simp [Polynomial.hasseDeriv_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
      · rfl
      · have hidx : 8 - j.1 - (4 - (i.1 - 4)) + 2 = 5 - (j.1 - (i.1 - 4 + 1)) := by omega
        simp [Polynomial.hasseDeriv_coeff, hidx]
      · exfalso; omega
      · exfalso; omega
      · rfl

private lemma natDegree_hy21Q4BottomPolys_le {F : R[X]} (hF : F.natDegree ≤ 5) (pos k : Fin 5) :
    (hy21Q4BottomPolys F pos k).natDegree ≤ 2 * 5 - 2 := by
  dsimp only [hy21Q4BottomPolys]
  split_ifs
  · have hd : F.derivative.natDegree ≤ 4 := le_trans (natDegree_derivative_le F) (by omega)
    have hxp : (X ^ (k.rev : ℕ) : R[X]).natDegree ≤ (k.rev : ℕ) := natDegree_X_pow_le _
    have hmul := natDegree_mul_le (p := F.derivative) (q := X ^ (k.rev : ℕ))
    have hrev : (k.rev : ℕ) ≤ 4 := by omega
    omega
  · have hd : (Polynomial.hasseDeriv 2 F).natDegree ≤ 3 :=
      le_trans (Polynomial.natDegree_hasseDeriv_le F 2) (by omega)
    have hxp : (X ^ (k.rev : ℕ) : R[X]).natDegree ≤ (k.rev : ℕ) := natDegree_X_pow_le _
    have hmul := natDegree_mul_le (p := Polynomial.hasseDeriv 2 F) (q := X ^ (k.rev : ℕ))
    have hrev : (k.rev : ℕ) ≤ 4 := by omega
    omega

private lemma hy21MatrixQ4Term_map {S : Type*} [CommRing S] (f : R →+* S) (F : R[X])
    (pos : Fin 5) :
    hy21MatrixQ4Term (F.map f) pos = f.mapMatrix (hy21MatrixQ4Term F pos) := by
  ext i j
  simp only [hy21MatrixQ4Term, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp only [Polynomial.coeff_map, map_zero, map_mul, map_sub, map_natCast,
    map_ofNat]

private lemma hy21PolyQ4_map {S : Type*} [CommRing S] (f : R →+* S) (F : R[X]) :
    hy21PolyQ4 (F.map f) = f (hy21PolyQ4 F) := by
  rw [hy21PolyQ4, hy21PolyQ4, map_sum]
  refine Finset.sum_congr rfl fun pos _ => ?_
  rw [hy21MatrixQ4Term_map, RingHom.map_det]

private def exampleQ4RowEvalF' : Fin 5 → Fin 5 → ℤ
  | ⟨0, _⟩ => ![0, 4, 0, 96, 36]
  | ⟨1, _⟩ => ![0, 4, 0, 48, -36]
  | ⟨2, _⟩ => ![0, 4, 0, 24, 36]
  | ⟨3, _⟩ => ![0, 4, 0, 12, -36]
  | ⟨4, _⟩ => ![0, 4, 0, 6, 36]

private def exampleQ4RowEvalH : Fin 5 → Fin 5 → ℤ
  | ⟨0, _⟩ => ![2, -1, 48, 432, -60]
  | ⟨1, _⟩ => ![2, -3, 24, 204, 60]
  | ⟨2, _⟩ => ![2, -5, 12, 96, -60]
  | ⟨3, _⟩ => ![2, -7, 6, 45, 60]
  | ⟨4, _⟩ => ![2, -9, 3, 21, -60]

private lemma eval_iterate_F'_row (k : Fin 5) (p : Σ j : Fin 3, Fin (![2, 2, 1] j)) :
    (Polynomial.derivative^[p.2.1] (examplePoly2_2Int.derivative * X ^ (k.rev : ℕ))).eval
        (![(1 : ℤ), 2, -1] p.1) =
      exampleQ4RowEvalF' k (blockFinEquiv ![2, 2, 1] p) := by
  have hpoly_der : examplePoly2_2Int.derivative =
      5 * X ^ 4 - 20 * X ^ 3 + 21 * X ^ 2 + 2 * X - 8 := by
    simp [examplePoly2_2Int, Polynomial.derivative_pow]
    ring
  rw [hpoly_der]
  rcases p with ⟨j, ℓ⟩
  have hidx : ∀ b : Fin 5,
      (blockFinEquiv ![2, 2, 1] ⟨j, ℓ⟩ : ℕ) = b.1 →
        blockFinEquiv ![2, 2, 1] ⟨j, ℓ⟩ = b := fun _ h => Fin.ext h
  fin_cases j <;> fin_cases ℓ
  · rw [hidx 0 (by rw [val_blockFinEquiv]; decide)]
    fin_cases k <;> simp [exampleQ4RowEvalF', eval_add, eval_sub, eval_mul, eval_pow, eval_X,
      eval_ofNat]
  · rw [hidx 1 (by rw [val_blockFinEquiv]; decide)]
    fin_cases k <;> simp [exampleQ4RowEvalF', eval_add, eval_sub, eval_mul, eval_pow, eval_X,
      eval_ofNat]
  · rw [hidx 2 (by rw [val_blockFinEquiv]; decide)]
    fin_cases k <;> simp [exampleQ4RowEvalF', eval_add, eval_sub, eval_mul, eval_pow, eval_X,
      eval_ofNat]
  · rw [hidx 3 (by rw [val_blockFinEquiv]; decide)]
    fin_cases k <;> simp [exampleQ4RowEvalF', eval_add, eval_sub, eval_mul, eval_pow, eval_X,
      eval_ofNat]
  · rw [hidx 4 (by rw [val_blockFinEquiv]; decide)]
    fin_cases k <;> simp [exampleQ4RowEvalF', eval_add, eval_sub, eval_mul, eval_pow, eval_X,
      eval_ofNat]

private lemma eval_iterate_H_row (k : Fin 5) (p : Σ j : Fin 3, Fin (![2, 2, 1] j)) :
    (Polynomial.derivative^[p.2.1]
        (Polynomial.hasseDeriv 2 examplePoly2_2Int * X ^ (k.rev : ℕ))).eval
        (![(1 : ℤ), 2, -1] p.1) =
      exampleQ4RowEvalH k (blockFinEquiv ![2, 2, 1] p) := by
  have hpoly_hasse : Polynomial.hasseDeriv 2 examplePoly2_2Int =
      10 * X ^ 3 - 30 * X ^ 2 + 21 * X + 1 := by
    have h0 : ((0 : Fin 6) : ℕ) = 0 := rfl
    have h1 : ((1 : Fin 6) : ℕ) = 1 := rfl
    have h2 : ((2 : Fin 6) : ℕ) = 2 := rfl
    have h3 : ((3 : Fin 6) : ℕ) = 3 := rfl
    have h4 : ((4 : Fin 6) : ℕ) = 4 := rfl
    have h5 : ((5 : Fin 6) : ℕ) = 5 := rfl
    have hc3 : Nat.choose 3 2 = 3 := by decide
    have hc4 : Nat.choose 4 2 = 6 := by decide
    have hc5 : Nat.choose 5 2 = 10 := by decide
    rw [examplePoly2_2Int_eq_sum, map_sum]
    simp only [Polynomial.hasseDeriv_monomial]
    rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]
    dsimp only [examplePoly2_2IntCoeffs]
    simp only [hc3, hc4, hc5, ← C_mul_X_pow_eq_monomial, map_mul, map_natCast, eq_intCast,
      Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    norm_num
    ring
  rw [hpoly_hasse]
  rcases p with ⟨j, ℓ⟩
  have hidx : ∀ b : Fin 5,
      (blockFinEquiv ![2, 2, 1] ⟨j, ℓ⟩ : ℕ) = b.1 →
        blockFinEquiv ![2, 2, 1] ⟨j, ℓ⟩ = b := fun _ h => Fin.ext h
  fin_cases j <;> fin_cases ℓ
  · rw [hidx 0 (by rw [val_blockFinEquiv]; decide)]
    fin_cases k <;> simp [exampleQ4RowEvalH, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
      eval_ofNat]
  · rw [hidx 1 (by rw [val_blockFinEquiv]; decide)]
    fin_cases k <;> simp [exampleQ4RowEvalH, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
      eval_ofNat]
  · rw [hidx 2 (by rw [val_blockFinEquiv]; decide)]
    fin_cases k <;> simp [exampleQ4RowEvalH, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
      eval_ofNat]
  · rw [hidx 3 (by rw [val_blockFinEquiv]; decide)]
    fin_cases k <;> simp [exampleQ4RowEvalH, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
      eval_ofNat]
  · rw [hidx 4 (by rw [val_blockFinEquiv]; decide)]
    fin_cases k <;> simp [exampleQ4RowEvalH, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
      eval_ofNat]

private lemma hy21PolyQ4_int :
    hy21PolyQ4 examplePoly2_2Int = 1296 := by
  have hdeg : examplePoly2_2Int.natDegree ≤ 5 := by
    rw [examplePoly2_2Int]; compute_degree!
  have hsum5 : (∑ i : Fin 3, ![2, 2, 1] i) = 5 := rfl
  let M : Fin 5 → Matrix (Fin 5) (Fin 5) ℤ := fun pos =>
    Matrix.of fun k j : Fin 5 =>
      if k.1 = 4 - pos.1 then exampleQ4RowEvalF' k j else exampleQ4RowEvalH k j
  have hterm : ∀ pos : Fin 5,
      (hy21MatrixQ4Term examplePoly2_2Int pos).det * (36 : ℤ) = (M pos).det := by
    intro pos
    have hconf := detPoly_augmentedPolys_mul_confluentFactor (n := 5) (by decide)
      (a_n := (1 : ℤ)) one_ne_zero (![2, 2, 1]) hsum5 ![(1 : ℤ), 2, -1]
      examplePoly2_2Int_eq_prod (G := hy21Q4BottomPolys examplePoly2_2Int pos)
      (natDegree_hy21Q4BottomPolys_le hdeg pos)
    have hfac :
        ((∏ i : Fin 3, ∏ ℓ : Fin (![2, 2, 1] i), (ℓ.1.factorial : ℤ)) *
          ((∏ i : Fin 3, (-1 : ℤ) ^ (![2, 2, 1] i * (![2, 2, 1] i - 1) / 2)) *
            ∏ i : Fin 3, ∏ j ∈ Finset.Ioi i,
              ((![(1 : ℤ), 2, -1] i - ![(1 : ℤ), 2, -1] j) ^
                (![2, 2, 1] i * ![2, 2, 1] j)))) = (36 : ℤ) := by
      decide
    rw [hfac, one_pow, one_mul, detPoly_def,
      ← hy21MatrixQ4Term_eq_coefMatrix hdeg pos] at hconf
    have hmat :
        derivConfluentEvalBlock
          (hy21Q4BottomPolys examplePoly2_2Int pos ∘ finCongr hsum5)
          ![(1 : ℤ), 2, -1] = M pos := by
      ext i j
      obtain ⟨p, rfl⟩ := (blockFinEquiv ![2, 2, 1]).surjective j
      rw [derivConfluentEvalBlock_apply_blockFinEquiv]
      let i5 : Fin 5 := finCongr hsum5 i
      rw [Function.comp_apply]
      change (Polynomial.derivative^[p.2.1]
          (hy21Q4BottomPolys examplePoly2_2Int pos i5)).eval (![(1 : ℤ), 2, -1] p.1) =
        M pos i5 (blockFinEquiv ![2, 2, 1] p)
      have hM_apply : M pos i5 (blockFinEquiv ![2, 2, 1] p) =
          if i5.1 = 4 - pos.1 then exampleQ4RowEvalF' i5 (blockFinEquiv ![2, 2, 1] p)
          else exampleQ4RowEvalH i5 (blockFinEquiv ![2, 2, 1] p) :=
        Matrix.of_apply _ i5 (blockFinEquiv ![2, 2, 1] p)
      rw [hM_apply]
      dsimp only [hy21Q4BottomPolys]
      split_ifs
      · exact eval_iterate_F'_row i5 p
      · exact eval_iterate_H_row i5 p
    rw [hmat] at hconf
    exact hconf
  have hsum_det : (∑ pos : Fin 5, (M pos).det) = 46656 := by
    simp_rw [det_eq_det5]
    decide
  have hsum : hy21PolyQ4 examplePoly2_2Int * 36 = 1296 * 36 := by
    rw [hy21PolyQ4, Finset.sum_mul]
    simp_rw [hterm]
    rw [hsum_det]
    decide
  exact mul_right_cancel₀ (by decide : (36 : ℤ) ≠ 0) hsum

theorem det_yhzMatrixP1_examplePoly2_2 :
    (yhzMatrixP1 examplePoly2_2).det = 0 := by
  have hne : examplePoly2_2 ≠ 0 := by
    intro h0
    have hd := natDegree_examplePoly2_2
    rw [h0, Polynomial.natDegree_zero] at hd
    omega
  rw [det_yhzMatrixP1_eq _ natDegree_examplePoly2_2,
    ← leadingCoeff_mul_multiplicityDiscriminant hne,
    example3_6_examplePoly2_2.2.1, mul_zero]

theorem det_hy22MatrixR2_examplePoly2_2 :
    (hy22MatrixR2 examplePoly2_2).det = 0 := by
  have hne : examplePoly2_2 ≠ 0 := by
    intro h0
    have hd := natDegree_examplePoly2_2
    rw [h0, Polynomial.natDegree_zero] at hd
    omega
  rw [det_hy22MatrixR2_eq _ natDegree_examplePoly2_2,
    ← leadingCoeff_mul_multiplicityDiscriminant hne,
    example3_6_examplePoly2_2.2.2.1, mul_zero]

theorem det_hy22MatrixR3_examplePoly2_2_ne_zero :
    (hy22MatrixR3 examplePoly2_2).det ≠ 0 := by
  have hne : examplePoly2_2 ≠ 0 := by
    intro h0
    have hd := natDegree_examplePoly2_2
    rw [h0, Polynomial.natDegree_zero] at hd
    omega
  have hlc : examplePoly2_2.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
  rw [det_hy22MatrixR3_eq _ natDegree_examplePoly2_2,
    ← leadingCoeff_mul_multiplicityDiscriminant hne]
  exact mul_ne_zero hlc example3_6_examplePoly2_2.2.2.2

theorem det_yhzMatrixP2_examplePoly2_2 :
    (yhzMatrixP2 examplePoly2_2).det = 0 := by
  rw [det_yhzMatrixP2_eq_psc, Polynomial.psc_def]
  have hm : examplePoly2_2.natDegree ≤ 5 := le_of_eq natDegree_examplePoly2_2
  have hn : examplePoly2_2.derivative.natDegree ≤ 4 :=
    le_trans (Polynomial.natDegree_derivative_le _) (by omega)
  let v : Fin ((5 - 1) + (4 - 1)) → ℂ :=
    Fin.append (![(-2 : ℂ), 1, 2, -1]) ![(-4 : ℂ), -5, 5]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hv4 : v (Fin.natAdd 4 0) = -4 := by
      dsimp only [v]
      exact Fin.append_right (![(-2 : ℂ), 1, 2, -1]) ![(-4 : ℂ), -5, 5] 0
    rw [hv0, Pi.zero_apply] at hv4
    norm_num at hv4
  have hmul :
      (Polynomial.subresultantMatrix examplePoly2_2 examplePoly2_2.derivative 5 4 1).mulVec v =
        0 := by
    ext i
    rw [Polynomial.subresultantMatrix_mulVec hm hn 1 v i, Pi.zero_apply]
    have hB :
        Polynomial.ofFn (5 - 1) (fun k => v (Fin.castAdd (4 - 1) k)) =
          -X ^ 3 + 2 * X ^ 2 + X - 2 := by
      rw [Polynomial.ofFn_eq_sum_monomial, Fin.sum_univ_four]
      have h0 : v (Fin.castAdd (4 - 1) 0) = -2 :=
        Fin.append_left (![(-2 : ℂ), 1, 2, -1]) ![(-4 : ℂ), -5, 5] 0
      have h1 : v (Fin.castAdd (4 - 1) 1) = 1 :=
        Fin.append_left (![(-2 : ℂ), 1, 2, -1]) ![(-4 : ℂ), -5, 5] 1
      have h2 : v (Fin.castAdd (4 - 1) 2) = 2 :=
        Fin.append_left (![(-2 : ℂ), 1, 2, -1]) ![(-4 : ℂ), -5, 5] 2
      have h3 : v (Fin.castAdd (4 - 1) 3) = -1 :=
        Fin.append_left (![(-2 : ℂ), 1, 2, -1]) ![(-4 : ℂ), -5, 5] 3
      change C (v (Fin.castAdd (4 - 1) 0)) + monomial 1 (v (Fin.castAdd (4 - 1) 1)) +
          monomial 2 (v (Fin.castAdd (4 - 1) 2)) + monomial 3 (v (Fin.castAdd (4 - 1) 3)) = _
      rw [h0, h1, h2, h3]
      simp only [← C_mul_X_pow_eq_monomial, map_neg, map_one, map_ofNat]
      ring
    have hA :
        Polynomial.ofFn (4 - 1) (fun k => v (Fin.natAdd (5 - 1) k)) =
          5 * X ^ 2 - 5 * X - 4 := by
      rw [Polynomial.ofFn_eq_sum_monomial, Fin.sum_univ_three]
      have h0 : v (Fin.natAdd (5 - 1) 0) = -4 :=
        Fin.append_right (![(-2 : ℂ), 1, 2, -1]) ![(-4 : ℂ), -5, 5] 0
      have h1 : v (Fin.natAdd (5 - 1) 1) = -5 :=
        Fin.append_right (![(-2 : ℂ), 1, 2, -1]) ![(-4 : ℂ), -5, 5] 1
      have h2 : v (Fin.natAdd (5 - 1) 2) = 5 :=
        Fin.append_right (![(-2 : ℂ), 1, 2, -1]) ![(-4 : ℂ), -5, 5] 2
      change C (v (Fin.natAdd (5 - 1) 0)) + monomial 1 (v (Fin.natAdd (5 - 1) 1)) +
          monomial 2 (v (Fin.natAdd (5 - 1) 2)) = _
      rw [h0, h1, h2]
      simp only [← C_mul_X_pow_eq_monomial, map_neg, map_ofNat]
      ring
    have hF_der : examplePoly2_2.derivative =
        5 * X ^ 4 - 20 * X ^ 3 + 21 * X ^ 2 + 2 * X - 8 := by
      rw [examplePoly2_2_def]
      simp [Polynomial.derivative_pow, map_ofNat]
      ring
    have hzero :
        (Polynomial.ofFn (5 - 1) fun k => v (Fin.castAdd (4 - 1) k)) *
            examplePoly2_2.derivative +
          (Polynomial.ofFn (4 - 1) fun k => v (Fin.natAdd (5 - 1) k)) *
            examplePoly2_2 = 0 := by
      rw [hB, hA, hF_der, examplePoly2_2_def]
      ring
    rw [hzero, Polynomial.coeff_zero]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hmul⟩

theorem det_yhzMatrixP3_11_examplePoly2_2 :
    (yhzMatrixP3_11 examplePoly2_2).det = -144 := by
  rw [← map_examplePoly2_2Int, yhzMatrixP3_11_map, ← RingHom.map_det, det_yhzMatrixP3_11_int]
  norm_num

theorem yhzPolyP3_examplePoly2_2 :
    yhzPolyP3 examplePoly2_2 = 2985984 := by
  rw [← map_examplePoly2_2Int, yhzPolyP3_map, yhzPolyP3_int]
  norm_num

theorem hy21PolyQ4_examplePoly2_2 :
    hy21PolyQ4 examplePoly2_2 = 1296 := by
  rw [← map_examplePoly2_2Int, hy21PolyQ4_map, hy21PolyQ4_int]
  norm_num

/-- Explicit quintic comparison on `examplePoly2_2` (`SCM-2023-0009.tex`, Section 5.1):
all three criteria — YHZ ($P_1 = P_2 = 0, P_3 \ne 0$), HY21 ($Q_1 = Q_2 = 0, Q_3 \ne 0, Q_4 \ne 0$),
and HY22 ($R_1 = R_2 = 0, R_3 \ne 0$) — hold simultaneously for $\boldsymbol{\mu} = (2, 2, 1)$. -/
theorem quintic_comparison_examplePoly2_2 :
    ((yhzMatrixP1 examplePoly2_2).det = 0 ∧
      (yhzMatrixP2 examplePoly2_2).det = 0 ∧
      yhzPolyP3 examplePoly2_2 ≠ 0) ∧
    ((yhzMatrixP1 examplePoly2_2).det = 0 ∧
      (yhzMatrixP2 examplePoly2_2).det = 0 ∧
      (hy21MatrixQ3 examplePoly2_2).det ≠ 0 ∧
      hy21PolyQ4 examplePoly2_2 ≠ 0) ∧
    ((yhzMatrixP1 examplePoly2_2).det = 0 ∧
      (hy22MatrixR2 examplePoly2_2).det = 0 ∧
      (hy22MatrixR3 examplePoly2_2).det ≠ 0) := by
  refine ⟨⟨det_yhzMatrixP1_examplePoly2_2, det_yhzMatrixP2_examplePoly2_2, ?_⟩,
    ⟨det_yhzMatrixP1_examplePoly2_2, det_yhzMatrixP2_examplePoly2_2, ?_, ?_⟩,
    ⟨det_yhzMatrixP1_examplePoly2_2, det_hy22MatrixR2_examplePoly2_2,
      det_hy22MatrixR3_examplePoly2_2_ne_zero⟩⟩
  · rw [yhzPolyP3_examplePoly2_2]; norm_num
  · change (yhzMatrixP3_11 examplePoly2_2).det ≠ 0
    rw [det_yhzMatrixP3_11_examplePoly2_2]; norm_num
  · rw [hy21PolyQ4_examplePoly2_2]; norm_num

end FormComparison

end Papers.arxiv_2301_00315
