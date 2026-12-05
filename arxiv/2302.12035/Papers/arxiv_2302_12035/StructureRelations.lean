module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Misael E. Marriaga, Guillermo Vera de Salas, Marta Latorre, Rubén Muñoz Alcázar, "On classical
orthogonal polynomials and the Cholesky factorization of a class of Hankel matrices",
arXiv:2302.12035 (v1), https://arxiv.org/abs/2302.12035. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2302_12035.Hahn

/-!
# First and Second Structure Relations for Classical Moment Sequences and Orthogonal Polynomials

This module formalizes the first and second structure-relation characterizations of classical
moment sequences and classical monic orthogonal polynomial sequences (MOPS), together with the
unit-upper-triangular banded matrix `U_n`, the explicit Pearson polynomials recovered from the
second structure relation, and Chebyshev `U` non-vacuity witnesses.

## Main declarations

* `OrthogonalPolynomial.firstStructure_poly_of_isClassicalSeq`,
  `OrthogonalPolynomial.firstStructure_matrix_of_isClassicalSeq`,
  `OrthogonalPolynomial.isClassicalSeq_of_firstStructure_matrix`,
  `OrthogonalPolynomial.isClassicalSeq_iff_firstStructure_matrix`,
  `OrthogonalPolynomial.isClassicalSeq_iff_firstStructure_matrix_of_two_le`,
  `OrthogonalPolynomial.isClassicalFunctional_iff_firstStructure_poly`:
  matrix and polynomial formulations of the first structure-relation characterization of classical
  sequences and classical moment functionals.
* `OrthogonalPolynomial.structureU`, `OrthogonalPolynomial.structureU_def`,
  `OrthogonalPolynomial.structureU_apply`, `OrthogonalPolynomial.structureU_zero`,
  `OrthogonalPolynomial.structureU_one`, `OrthogonalPolynomial.structureU_succ`,
  `OrthogonalPolynomial.isUnitLowerTriangular_structureU_transpose`,
  `OrthogonalPolynomial.choleskyS_transpose_eq_choleskySShift_transpose_mul_structureU_iff`,
  `OrthogonalPolynomial.matrixN_mul_choleskyS_transpose`:
  the banded unit-upper-triangular transition matrix `U_n`, its recursive block structure,
  invertibility via unit lower triangularity of `U_nᵀ`, and the matrix identities
  `S_nᵀ = S_{n,1}ᵀ U_n` and `N_{n+1} S_{n+1}ᵀ = S_{n,1}ᵀ N_{n+1}`.
* `OrthogonalPolynomial.secondStructure_poly_of_isClassicalSeq`,
  `OrthogonalPolynomial.secondStructure_matrix_of_isClassicalSeq`,
  `OrthogonalPolynomial.isPearsonEquation_of_secondStructure_matrix`,
  `OrthogonalPolynomial.isClassicalSeq_of_secondStructure_matrix`,
  `OrthogonalPolynomial.isClassicalSeq_iff_secondStructure_matrix`,
  `OrthogonalPolynomial.isClassicalSeq_iff_exists_structureU`,
  `OrthogonalPolynomial.isClassicalFunctional_iff_secondStructure_poly`:
  matrix and polynomial formulations of the second structure-relation characterization of classical
  sequences and classical moment functionals, including explicit recovery of the Pearson polynomials
  `φ = (ξ 2 / h 2) • P 2 + (κ 1 / h 1) • P 1 + (1 / h 0) • P 0` and `ψ = -(1 / h 1) • P 1`.
* `OrthogonalPolynomial.firstStructure_matrix_chebyshevUSeq`,
  `OrthogonalPolynomial.secondStructure_matrix_chebyshevUSeq`:
  concrete non-vacuity witnesses on the Chebyshev `U` classical moment sequence.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.12035v1`):
* Section 2, Theorem `\label{th:classical-char}` items 4 and 5 (lines 185–192):
  `isClassicalFunctional_iff_firstStructure_poly`,
  `isClassicalFunctional_iff_secondStructure_poly`.
* Section 5, Subsection *First structure relation*, Theorem `\label{th:firststructurerelation}`,
  and polynomial reformulation (lines 1503–1617):
  `firstStructure_poly_of_isClassicalSeq`, `firstStructure_matrix_of_isClassicalSeq`,
  `isClassicalSeq_of_firstStructure_matrix`, `isClassicalSeq_iff_firstStructure_matrix`,
  `isClassicalSeq_iff_firstStructure_matrix_of_two_le`,
  `isClassicalFunctional_iff_firstStructure_poly`.
* Section 5, Subsection *Second structure relation*, Theorem `\label{th;secondstructurerelation}`,
  and polynomial reformulation (lines 1622–1730):
  `structureU`, `structureU_zero`, `structureU_one`, `structureU_succ`,
  `isUnitLowerTriangular_structureU_transpose`,
  `choleskyS_transpose_eq_choleskySShift_transpose_mul_structureU_iff`,
  `matrixN_mul_choleskyS_transpose`, `secondStructure_poly_of_isClassicalSeq`,
  `secondStructure_matrix_of_isClassicalSeq`, `isPearsonEquation_of_secondStructure_matrix`,
  `isClassicalSeq_of_secondStructure_matrix`, `isClassicalSeq_iff_secondStructure_matrix`,
  `isClassicalSeq_iff_exists_structureU`, `isClassicalFunctional_iff_secondStructure_poly`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_12035

open PaperLib Polynomial
open scoped Matrix

namespace OrthogonalPolynomial

/-! ### Private Helpers -/

private theorem choleskyDiag_ne_zero_of_det {μ : ℕ → ℝ}
    (hdet : ∀ k : ℕ, (hankelMat μ k).det ≠ 0) (k : ℕ) : choleskyDiag μ k ≠ 0 := by
  cases k with
  | zero => simpa [choleskyDiag_zero, Matrix.det_unique] using hdet 0
  | succ m =>
    rw [choleskyDiag_succ]
    exact div_ne_zero (by simpa [hankelMat_def] using hdet (m + 1))
      (by simpa [hankelMat_def] using hdet m)

private theorem quadratic_ne_zero_of_abs_pos {a b c : ℝ} (hpos : |a| + |b| + |c| > 0) :
    (C a * X ^ 2 + C b * X + C c : ℝ[X]) ≠ 0 := by
  intro h0
  have h2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) h0
  have h1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0
  have h0' := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h2 h1 h0'
  norm_num at h2 h1 h0'; rw [h2, h1, h0'] at hpos; norm_num at hpos

private theorem abs_pos_of_quadratic_ne_zero {a b c : ℝ}
    (hφ : (C a * X ^ 2 + C b * X + C c : ℝ[X]) ≠ 0) : |a| + |b| + |c| > 0 := by
  by_contra hle; push Not at hle
  have ha : a = 0 := abs_eq_zero.mp (by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c])
  have hb : b = 0 := abs_eq_zero.mp (by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c])
  have hc : c = 0 := abs_eq_zero.mp (by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c])
  subst ha; subst hb; subst hc; exact hφ (by simp)

private theorem natDegree_quadratic_le_two (a b c : ℝ) :
    (C a * X ^ 2 + C b * X + C c : ℝ[X]).natDegree ≤ 2 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_C_mul_X_pow_le a 2)
    ((by simpa [pow_one] using Polynomial.natDegree_C_mul_X_pow_le b 1 :
      (C b * X : ℝ[X]).natDegree ≤ 1).trans (by omega)))

private theorem eq_quadratic_of_natDegree_le_two {φ : ℝ[X]} (hdeg : φ.natDegree ≤ 2) :
    φ = C (φ.coeff 2) * X ^ 2 + C (φ.coeff 1) * X + C (φ.coeff 0) := by
  have h := Polynomial.as_sum_range_C_mul_X_pow' φ (Nat.lt_succ_of_le hdeg)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [pow_zero, mul_one, pow_one] at h; linear_combination h

private theorem eq_zero_of_degree_lt_of_forall_orthogonal {u : ℝ[X] →ₗ[ℝ] ℝ} {P : ℕ → ℝ[X]}
    (hP : Polynomial.IsOrthogonalFamily u P) {n : ℕ} {w : ℝ[X]} (hdeg : w.degree < n)
    (horth : ∀ j < n, u (P j * w) = 0) : w = 0 := by
  by_contra hw0
  have hk_lt : w.natDegree < n := (Polynomial.natDegree_lt_iff_degree_lt hw0).mpr hdeg
  let k := w.natDegree
  have hc_ne : w.leadingCoeff / (P k).leadingCoeff ≠ 0 :=
    div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hw0) (hP.leadingCoeff_ne_zero k)
  let r := w - C (w.leadingCoeff / (P k).leadingCoeff) * P k
  have hr_deg : r.degree < k := by
    have hdeg1 : (C (w.leadingCoeff / (P k).leadingCoeff) * P k).degree = k := by
      rw [Polynomial.degree_C_mul hc_ne, hP.degree_eq k]
    have hdeg_w : w.degree = k := Polynomial.degree_eq_natDegree hw0
    have hlead : w.leadingCoeff =
        (C (w.leadingCoeff / (P k).leadingCoeff) * P k).leadingCoeff := by
      symm
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        div_mul_cancel₀ _ (hP.leadingCoeff_ne_zero k)]
    have hlt := Polynomial.degree_sub_lt_left (hdeg_w.trans hdeg1.symm) hw0 hlead
    rwa [hdeg_w] at hlt
  have hPk_w : u (P k * w) = 0 := horth k hk_lt
  have hw_eq : w = C (w.leadingCoeff / (P k).leadingCoeff) * P k + r := by dsimp [r]; ring
  rw [hw_eq, mul_add, map_add, hP.apply_mul_eq_zero_of_degree_lt hr_deg, add_zero,
    show P k * (C (w.leadingCoeff / (P k).leadingCoeff) * P k) =
      (w.leadingCoeff / (P k).leadingCoeff) • (P k ^ 2) by rw [smul_eq_C_mul, sq]; ring,
    map_smul, smul_eq_mul] at hPk_w
  exact mul_ne_zero hc_ne (hP.apply_sq_ne_zero k) hPk_w

private theorem choleskyPoly_one_eq (μ : ℕ → ℝ) :
    choleskyPoly μ 1 = X + C ((choleskyPoly μ 1).coeff 0) := by
  have hsum := Polynomial.as_sum_range_C_mul_X_pow' (choleskyPoly μ 1)
    (show (choleskyPoly μ 1).natDegree < 2 by rw [choleskyPoly_natDegree]; omega)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have hlead : (choleskyPoly μ 1).coeff 1 = 1 := by
    simpa [Polynomial.leadingCoeff, choleskyPoly_natDegree] using
      (choleskyPoly_monic μ 1).leadingCoeff
  rwa [hlead, C_1, pow_zero, mul_one, pow_one, one_mul, add_comm] at hsum

private theorem choleskyPoly_two_eq (μ : ℕ → ℝ) :
    choleskyPoly μ 2 =
      X ^ 2 + C ((choleskyPoly μ 2).coeff 1) * X + C ((choleskyPoly μ 2).coeff 0) := by
  have hsum := Polynomial.as_sum_range_C_mul_X_pow' (choleskyPoly μ 2)
    (show (choleskyPoly μ 2).natDegree < 3 by rw [choleskyPoly_natDegree]; omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have hlead : (choleskyPoly μ 2).coeff 2 = 1 := by
    simpa [Polynomial.leadingCoeff, choleskyPoly_natDegree] using
      (choleskyPoly_monic μ 2).leadingCoeff
  rw [hlead, C_1, one_mul, pow_zero, mul_one, pow_one] at hsum
  linear_combination hsum

private theorem degree_sub_lt_of_monic {p q : ℝ[X]} {n : ℕ}
    (hp : p.Monic) (hq : q.Monic) (hpn : p.natDegree = n) (hqn : q.natDegree = n) :
    (p - q).degree < n := by
  by_cases hsub : p - q = 0
  · rw [hsub, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
  · have hdegp : p.degree = n := by rw [Polynomial.degree_eq_natDegree hp.ne_zero, hpn]
    have hdegq : q.degree = n := by rw [Polynomial.degree_eq_natDegree hq.ne_zero, hqn]
    have hlt := Polynomial.degree_sub_lt_left (hdegp.trans hdegq.symm) hp.ne_zero
      (hp.leadingCoeff.trans hq.leadingCoeff.symm)
    rwa [hdegp] at hlt

private theorem vecToPoly_single {n : ℕ} (i : Fin (n + 1)) :
    vecToPoly (Pi.single i (1 : ℝ)) = X ^ (i : ℕ) := by
  rw [vecToPoly_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact (h (Finset.mem_univ i)).elim

private theorem vecMul_apply_eq_dotProduct_mulVec_single {m k : ℕ}
    (M : Matrix (Fin m) (Fin k) ℝ) (v : Fin m → ℝ) (j : Fin k) :
    (Matrix.vecMul v M) j = dotProduct v (M.mulVec (Pi.single j (1 : ℝ))) := by
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro r _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact (h (Finset.mem_univ j)).elim

private theorem sum_fin_ite_add_eq {n : ℕ} (d : ℕ) (j : Fin (n + 1)) (f : Fin (n + 1) → ℝ) :
    (∑ k : Fin (n + 1), if (k : ℕ) + d = (j : ℕ) then f k else 0) =
      if hj : d ≤ (j : ℕ) then f ⟨(j : ℕ) - d, by omega⟩ else 0 := by
  by_cases hj : d ≤ (j : ℕ)
  · rw [dite_eq_left hj, Finset.sum_eq_single ⟨(j : ℕ) - d, by omega⟩]
    · simp [Nat.sub_add_cancel hj]
    · intro k _ hne
      exact ite_eq_right fun h ↦ hne (Fin.ext (show (k : ℕ) = (j : ℕ) - d by omega))
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [dite_eq_right hj]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega)

private theorem choleskyPoly_shiftSeq_eq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0)
    (hrec : SatisfiesMomentRecurrence μ a b c d e) (j : ℕ) :
    choleskyPoly (shiftSeq a b c μ) j =
      ((1 : ℝ) / ((j : ℝ) + 1)) • (choleskyPoly μ (j + 1)).derivative := by
  rw [choleskyPoly_def, sCol_shiftSeq_eq hdet hrec j (Fin.last j), vecToPoly_sColShift,
    Fin.val_last]

private theorem vecToPoly_secondStructure_rhs (μ : ℕ → ℝ) (κ ξ : ℕ → ℝ) (n : ℕ)
    (j : Fin (n + 1)) :
    vecToPoly (sColShift μ n j +
        (if hj1 : 1 ≤ (j : ℕ) then κ j • sColShift μ n ⟨(j : ℕ) - 1, by omega⟩ else 0) +
        (if hj2 : 2 ≤ (j : ℕ) then ξ j • sColShift μ n ⟨(j : ℕ) - 2, by omega⟩ else 0)) =
      ((1 : ℝ) / ((j : ℝ) + 1)) • (choleskyPoly μ ((j : ℕ) + 1)).derivative +
        (if 1 ≤ (j : ℕ) then
            C (κ j) * (((1 : ℝ) / ((((j : ℕ) - 1 : ℕ) : ℝ) + 1)) •
              (choleskyPoly μ (((j : ℕ) - 1) + 1)).derivative)
          else 0) +
        (if 2 ≤ (j : ℕ) then
            C (ξ j) * (((1 : ℝ) / ((((j : ℕ) - 2 : ℕ) : ℝ) + 1)) •
              (choleskyPoly μ (((j : ℕ) - 2) + 1)).derivative)
          else 0) := by
  rw [vecToPoly_add, vecToPoly_add, vecToPoly_sColShift]
  congr 1
  · congr 1
    split_ifs with hj1
    · rw [vecToPoly_smul, vecToPoly_sColShift]
    · exact vecToPoly_zero n
  · split_ifs with hj2
    · rw [vecToPoly_smul, vecToPoly_sColShift]
    · exact vecToPoly_zero n

/-! ### 1. First Structure Relation -/

/-- **Forward polynomial first structure relation**: whenever every Hankel matrix `hankelMat μ n`
has nonzero determinant and `μ` satisfies `SatisfiesMomentRecurrence μ a b c d e`, there exist
real sequences `aSeq, bSeq, cSeq : ℕ → ℝ` with `∀ j, cSeq j ≠ 0` such that
`(C a * X ^ 2 + C b * X + C c) * Q_j = C (aSeq j) * P_{j+2} + C (bSeq j) * P_{j+1} +
  C (cSeq j) * P_j`, where `P_k = choleskyPoly μ k` and `Q_j = (1 / (j + 1)) • P_{j+1}'`. -/
theorem firstStructure_poly_of_isClassicalSeq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0)
    (hrec : SatisfiesMomentRecurrence μ a b c d e) :
    ∃ aSeq bSeq cSeq : ℕ → ℝ, (∀ j : ℕ, cSeq j ≠ 0) ∧
      ∀ j : ℕ,
        (C a * X ^ 2 + C b * X + C c) *
            (((1 : ℝ) / ((j : ℝ) + 1)) • (choleskyPoly μ (j + 1)).derivative) =
          C (aSeq j) * choleskyPoly μ (j + 2) +
            C (bSeq j) * choleskyPoly μ (j + 1) +
            C (cSeq j) * choleskyPoly μ j := by
  let u := Polynomial.momentFunctional μ
  let φ : ℝ[X] := C a * X ^ 2 + C b * X + C c
  let P := choleskyPoly μ
  let Q := choleskyPoly (shiftSeq a b c μ)
  have hQ_eq : ∀ j : ℕ, Q j = ((1 : ℝ) / ((j : ℝ) + 1)) • (choleskyPoly μ (j + 1)).derivative :=
    choleskyPoly_shiftSeq_eq hdet hrec
  have huQ : Polynomial.IsQuasiDefinite u := (isQuasiDefinite_momentFunctional_iff μ).mpr hdet
  have hvQ : Polynomial.IsQuasiDefinite (Polynomial.momentFunctional (shiftSeq a b c μ)) :=
    (isQuasiDefinite_momentFunctional_iff _).mpr (det_hankelMat_shiftSeq_ne_zero hdet hrec)
  have hP := isOrthogonalFamily_choleskyPoly μ huQ
  have hQ := isOrthogonalFamily_choleskyPoly (shiftSeq a b c μ) hvQ
  let aSeq : ℕ → ℝ := fun j ↦ u (P (j + 2) * (φ * Q j)) / choleskyDiag μ (j + 2)
  let bSeq : ℕ → ℝ := fun j ↦ u (P (j + 1) * (φ * Q j)) / choleskyDiag μ (j + 1)
  let cSeq : ℕ → ℝ := fun j ↦ choleskyDiagShift a d μ j / choleskyDiag μ j
  refine ⟨aSeq, bSeq, cSeq, fun j ↦ div_ne_zero
    (choleskyDiagShift_ne_zero (hrec.2.1 j) (choleskyDiag_ne_zero_of_det hdet (j + 1)))
    (choleskyDiag_ne_zero_of_det hdet j), fun j ↦ ?_⟩
  rw [← hQ_eq j]
  apply sub_eq_zero.mp
  let rhs : ℝ[X] := C (aSeq j) * P (j + 2) + C (bSeq j) * P (j + 1) + C (cSeq j) * P j
  have hdeg : (φ * Q j - rhs).degree < (j + 3 : ℕ) := by
    have hφd : φ.natDegree ≤ 2 := natDegree_quadratic_le_two a b c
    have hQd : (Q j).natDegree = j := choleskyPoly_natDegree _ j
    have h1 : (φ * Q j).natDegree ≤ j + 2 := Polynomial.natDegree_mul_le.trans (by omega)
    have h2 : rhs.natDegree ≤ j + 2 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_C_mul_le _ _).trans (by rw [choleskyPoly_natDegree]))
          ((Polynomial.natDegree_C_mul_le _ _).trans (by rw [choleskyPoly_natDegree]; omega))))
        ((Polynomial.natDegree_C_mul_le _ _).trans (by rw [choleskyPoly_natDegree]; omega)))
    exact Polynomial.degree_le_natDegree.trans_lt
      (Nat.cast_lt.mpr (Nat.lt_succ_of_le ((Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2))))
  refine eq_zero_of_degree_lt_of_forall_orthogonal hP.1 hdeg fun k hk ↦ ?_
  have hpair_rhs : u (P k * rhs) =
      aSeq j * (if k = j + 2 then choleskyDiag μ k else 0) +
        bSeq j * (if k = j + 1 then choleskyDiag μ k else 0) +
        cSeq j * (if k = j then choleskyDiag μ k else 0) := by
    have hexp : P k * rhs =
        aSeq j • (P k * P (j + 2)) + bSeq j • (P k * P (j + 1)) + cSeq j • (P k * P j) := by
      dsimp [rhs]; simp only [smul_eq_C_mul]; ring
    rw [hexp, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hP.2 k (j + 2), hP.2 k (j + 1), hP.2 k j]
  rw [mul_sub, map_sub, hpair_rhs]
  by_cases hk2 : k = j + 2
  · subst k
    simp only [ite_true, show j + 2 ≠ j + 1 by omega, show j + 2 ≠ j by omega, ite_false,
      mul_zero, add_zero, aSeq]
    rw [div_mul_cancel₀ _ (choleskyDiag_ne_zero_of_det hdet (j + 2)), sub_self]
  · by_cases hk1 : k = j + 1
    · subst k
      simp only [hk2, ite_false, ite_true, show j + 1 ≠ j by omega, mul_zero, zero_add, add_zero,
        bSeq]
      rw [div_mul_cancel₀ _ (choleskyDiag_ne_zero_of_det hdet (j + 1)), sub_self]
    · by_cases hk0 : k = j
      · subst k
        simp only [hk2, hk1, ite_false, ite_true, mul_zero, zero_add, cSeq]
        have hsub_deg : (P j - Q j).degree < (j : ℕ) :=
          degree_sub_lt_of_monic (choleskyPoly_monic μ j)
            (choleskyPoly_monic (shiftSeq a b c μ) j)
            (choleskyPoly_natDegree μ j) (choleskyPoly_natDegree _ j)
        have hshift_eq : u (P j * (φ * Q j)) = choleskyDiagShift a d μ j := by
          have hv_eval : u (P j * (φ * Q j)) =
              Polynomial.momentFunctional (shiftSeq a b c μ) (Q j * P j) := by
            rw [momentFunctional_shiftSeq, mulLeft_apply]; exact congrArg u (by ring)
          rw [hv_eval, show P j = Q j + (P j - Q j) by ring, mul_add, map_add,
            hQ.1.apply_mul_eq_zero_of_degree_lt hsub_deg, add_zero, hQ.2 j j, ite_eq_left rfl,
            choleskyDiag_shiftSeq_eq hdet hrec j]
        rw [hshift_eq, div_mul_cancel₀ _ (choleskyDiag_ne_zero_of_det hdet j), sub_self]
      · have hk_lt : k < j := by omega
        simp only [hk2, hk1, hk0, ite_false, mul_zero, add_zero, sub_zero]
        have hv_eval : u (P k * (φ * Q j)) =
            Polynomial.momentFunctional (shiftSeq a b c μ) (Q j * P k) := by
          rw [momentFunctional_shiftSeq, mulLeft_apply]; exact congrArg u (by ring)
        rw [hv_eval]
        exact hQ.1.apply_mul_eq_zero_of_degree_lt
          (by rw [hP.1.degree_eq k]; exact Nat.cast_lt.mpr hk_lt)

/-- **Forward matrix first structure relation**: whenever every Hankel matrix `hankelMat μ n` has
nonzero determinant and `μ` satisfies `SatisfiesMomentRecurrence μ a b c d e`, there exist real
sequences `aSeq, bSeq, cSeq : ℕ → ℝ` with `∀ j, cSeq j ≠ 0` such that
`(matrixPhi a b c n).mulVec (sColShift μ n j) = aSeq j • sCol μ (n + 2) j.succ.succ +
  bSeq j • sCol μ (n + 2) j.castSucc.succ + cSeq j • sCol μ (n + 2) j.castSucc.castSucc`
for all `n : ℕ` and `j : Fin (n + 1)`. -/
theorem firstStructure_matrix_of_isClassicalSeq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0)
    (hrec : SatisfiesMomentRecurrence μ a b c d e) :
    ∃ aSeq bSeq cSeq : ℕ → ℝ, (∀ j : ℕ, cSeq j ≠ 0) ∧
      ∀ (n : ℕ) (j : Fin (n + 1)),
        (matrixPhi a b c n).mulVec (sColShift μ n j) =
          aSeq j • sCol μ (n + 2) j.succ.succ +
            bSeq j • sCol μ (n + 2) j.castSucc.succ +
            cSeq j • sCol μ (n + 2) j.castSucc.castSucc := by
  obtain ⟨aSeq, bSeq, cSeq, hc, hpoly⟩ := firstStructure_poly_of_isClassicalSeq hdet hrec
  refine ⟨aSeq, bSeq, cSeq, hc, fun n j ↦ ?_⟩
  apply vecToPoly_injective (n + 2)
  rw [vecToPoly_matrixPhi_mulVec, vecToPoly_sColShift, vecToPoly_add, vecToPoly_add,
    vecToPoly_smul, vecToPoly_smul, vecToPoly_smul, vecToPoly_sCol, vecToPoly_sCol,
    vecToPoly_sCol, Fin.val_succ, Fin.val_succ, Fin.val_castSucc, Fin.val_castSucc]
  exact hpoly j

/-- **Converse matrix first structure relation**: if every Hankel matrix `hankelMat μ n` has
nonzero determinant, `|a| + |b| + |c| > 0`, `∀ j, cSeq j ≠ 0`, and the matrix first structure
relation holds for all `n : ℕ` and `j : Fin (n + 1)`, then `μ` is a classical sequence. -/
theorem isClassicalSeq_of_firstStructure_matrix {μ : ℕ → ℝ} {a b c : ℝ}
    {aSeq bSeq cSeq : ℕ → ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0) (hpos : |a| + |b| + |c| > 0)
    (hc : ∀ j : ℕ, cSeq j ≠ 0)
    (hrel : ∀ (n : ℕ) (j : Fin (n + 1)),
      (matrixPhi a b c n).mulVec (sColShift μ n j) =
        aSeq j • sCol μ (n + 2) j.succ.succ +
          bSeq j • sCol μ (n + 2) j.castSucc.succ +
          cSeq j • sCol μ (n + 2) j.castSucc.castSucc) :
    IsClassicalSeq μ := by
  let u := Polynomial.momentFunctional μ
  let φ : ℝ[X] := C a * X ^ 2 + C b * X + C c
  have huQ : Polynomial.IsQuasiDefinite u := (isQuasiDefinite_momentFunctional_iff μ).mpr hdet
  have hP := isOrthogonalFamily_choleskyPoly μ huQ
  have hh0 : choleskyDiag μ 0 ≠ 0 := choleskyDiag_ne_zero_of_det hdet 0
  have hh1 : choleskyDiag μ 1 ≠ 0 := choleskyDiag_ne_zero_of_det hdet 1
  let d : ℝ := -cSeq 0 * (choleskyDiag μ 0 / choleskyDiag μ 1)
  have hd_ne : d ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (hc 0)) (div_ne_zero hh0 hh1)
  let ψ : ℝ[X] := d • choleskyPoly μ 1
  have hpoly : ∀ j : ℕ,
      φ * (((1 : ℝ) / ((j : ℝ) + 1)) • (choleskyPoly μ (j + 1)).derivative) =
        C (aSeq j) * choleskyPoly μ (j + 2) +
          C (bSeq j) * choleskyPoly μ (j + 1) +
          C (cSeq j) * choleskyPoly μ j := fun j ↦ by
    simpa only [vecToPoly_matrixPhi_mulVec, vecToPoly_sColShift, vecToPoly_add, vecToPoly_smul,
      vecToPoly_sCol, Fin.val_succ, Fin.val_castSucc, Fin.val_last] using
      congrArg vecToPoly (hrel j (Fin.last j))
  have hdist : distDeriv (mulLeft φ u) = mulLeft ψ u := by
    refine LinearMap.ext fun p ↦ ?_
    have hp : p ∈ Submodule.span ℝ (Set.range (choleskyPoly μ)) := by
      rw [isOrthogonalFamily_span_eq_top hP.1]; trivial
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
      (fun r x _ hx ↦ by rw [map_smul, map_smul, hx]) hp
    rintro _ ⟨m, rfl⟩
    cases m with
    | zero =>
      rw [distDeriv_apply, mulLeft_apply, mulLeft_apply]
      dsimp [ψ]
      rw [smul_mul_assoc, map_smul, hP.1.apply_mul_eq_zero (show (1 : ℕ) ≠ 0 by omega), smul_zero,
        choleskyPoly_zero, Polynomial.derivative_one, mul_zero, map_zero, neg_zero]
    | succ j =>
      have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      have hmul : φ * (choleskyPoly μ (j + 1)).derivative =
          ((j : ℝ) + 1) • (C (aSeq j) * choleskyPoly μ (j + 2) +
            C (bSeq j) * choleskyPoly μ (j + 1) + C (cSeq j) * choleskyPoly μ j) := by
        rw [← hpoly j, mul_smul_comm, smul_smul, mul_one_div_cancel hj1, one_smul]
      have heval_c : ∀ (r : ℝ) (k : ℕ), u (C r * choleskyPoly μ k) =
          r * if k = 0 then choleskyDiag μ k else 0 := fun r k ↦ by
        have hk0 : u (choleskyPoly μ k) = if k = 0 then choleskyDiag μ k else 0 := by
          simpa [choleskyPoly_zero] using hP.2 k 0
        rw [← smul_eq_C_mul, map_smul, smul_eq_mul, hk0]
      have hu_eval : u (φ * (choleskyPoly μ (j + 1)).derivative) =
          if j = 0 then cSeq 0 * choleskyDiag μ 0 else 0 := by
        rw [hmul, map_smul, map_add, map_add, heval_c (aSeq j) (j + 2),
          heval_c (bSeq j) (j + 1), heval_c (cSeq j) j]
        cases j with
        | zero => simp
        | succ k => simp
      rw [distDeriv_apply, mulLeft_apply, hu_eval, mulLeft_apply]
      dsimp [ψ]
      rw [smul_mul_assoc, map_smul, smul_eq_mul, hP.2 1 (j + 1)]
      cases j with
      | zero => simp only [ite_true, d]; field_simp
      | succ k => simp
  have hψ_deg : ψ.natDegree = 1 := by
    dsimp [ψ]
    rw [smul_eq_C_mul, Polynomial.natDegree_C_mul hd_ne, choleskyPoly_natDegree]
  exact (isClassicalSeq_iff_isClassicalFunctional μ).mpr
    ⟨huQ, φ, ψ, quadratic_ne_zero_of_abs_pos hpos, natDegree_quadratic_le_two a b c, hψ_deg, hdist⟩

/-- **First structure-relation characterization of classical sequences** (`n : ℕ, j : Fin (n + 1)`
indexing): assuming every Hankel matrix `hankelMat μ n` has nonzero determinant, `μ` is classical
if and only if there exist `a, b, c` with `|a| + |b| + |c| > 0` and sequences `aSeq, bSeq, cSeq`
with `∀ j, cSeq j ≠ 0` satisfying
`(matrixPhi a b c n).mulVec (sColShift μ n j) = aSeq j • sCol μ (n + 2) j.succ.succ +
  bSeq j • sCol μ (n + 2) j.castSucc.succ + cSeq j • sCol μ (n + 2) j.castSucc.castSucc`. -/
theorem isClassicalSeq_iff_firstStructure_matrix {μ : ℕ → ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0) :
    IsClassicalSeq μ ↔
      ∃ a b c : ℝ, |a| + |b| + |c| > 0 ∧
        ∃ aSeq bSeq cSeq : ℕ → ℝ, (∀ j : ℕ, cSeq j ≠ 0) ∧
          ∀ (n : ℕ) (j : Fin (n + 1)),
            (matrixPhi a b c n).mulVec (sColShift μ n j) =
              aSeq j • sCol μ (n + 2) j.succ.succ +
                bSeq j • sCol μ (n + 2) j.castSucc.succ +
                cSeq j • sCol μ (n + 2) j.castSucc.castSucc := by
  constructor
  · intro hcls
    rcases hcls.1.2 with ⟨a, b, c, d, e, hrec⟩
    exact ⟨a, b, c, hrec.1, firstStructure_matrix_of_isClassicalSeq hdet hrec⟩
  · rintro ⟨a, b, c, hpos, aSeq, bSeq, cSeq, hc, hrel⟩
    exact isClassicalSeq_of_firstStructure_matrix hdet hpos hc hrel

/-- **First structure-relation characterization of classical sequences** (`n ≥ 2`, `0 ≤ j ≤ n - 2`
indexing): equivalent formulation indexed directly by `n ≥ 2` and `j ≤ n - 2`, matching
`Φ_{n-2} s_{n-2, j}^{(1)} = a_j s_{n, j+2} + b_j s_{n, j+1} + c_j s_{n, j}`. -/
theorem isClassicalSeq_iff_firstStructure_matrix_of_two_le {μ : ℕ → ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0) :
    IsClassicalSeq μ ↔
      ∃ a b c : ℝ, |a| + |b| + |c| > 0 ∧
        ∃ aSeq bSeq cSeq : ℕ → ℝ, (∀ j : ℕ, cSeq j ≠ 0) ∧
          ∀ (n : ℕ) (hn : 2 ≤ n) (j : ℕ) (hj : j ≤ n - 2),
            ((matrixPhi a b c (n - 2)).mulVec (sColShift μ (n - 2) ⟨j, by omega⟩)) ∘
                Fin.cast (by omega) =
              aSeq j • sCol μ n ⟨j + 2, by omega⟩ +
                bSeq j • sCol μ n ⟨j + 1, by omega⟩ +
                cSeq j • sCol μ n ⟨j, by omega⟩ := by
  rw [isClassicalSeq_iff_firstStructure_matrix hdet]
  refine exists_congr fun a ↦ exists_congr fun b ↦ exists_congr fun c ↦ and_congr_right fun _ ↦
    exists_congr fun aSeq ↦ exists_congr fun bSeq ↦ exists_congr fun cSeq ↦
      and_congr_right fun _ ↦ ⟨fun h n hn j hj ↦ ?_, fun h n j ↦ ?_⟩
  · rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
    exact h m ⟨j, by omega⟩
  · exact h (n + 2) (by omega) j (by omega)

/-- **Polynomial first structure-relation characterization of classical moment functionals**: for
any quasi-definite moment functional `u` with monic orthogonal polynomial sequence `P`, `u` is
classical if and only if there exist a nonzero polynomial `φ` with `natDegree φ ≤ 2` and real
sequences `a, b, c : ℕ → ℝ` with `c n ≠ 0` for `1 ≤ n` such that
`φ * (P n).derivative = C (a n) * P (n + 1) + C (b n) * P n + C (c n) * P (n - 1)` for all `1 ≤ n`.
-/
theorem isClassicalFunctional_iff_firstStructure_poly {u : ℝ[X] →ₗ[ℝ] ℝ} {P : ℕ → ℝ[X]}
    (hu : Polynomial.IsQuasiDefinite u) (hP : IsMonicOrthogonalFamily u P) :
    IsClassicalFunctional u ↔
      ∃ φ : ℝ[X], φ ≠ 0 ∧ φ.natDegree ≤ 2 ∧
        ∃ a b c : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → c n ≠ 0) ∧
          ∀ n : ℕ, 1 ≤ n →
            φ * (P n).derivative =
              C (a n) * P (n + 1) + C (b n) * P n + C (c n) * P (n - 1) := by
  let μ : ℕ → ℝ := fun n ↦ u (X ^ n)
  have hu_eq : u = Polynomial.momentFunctional μ := Polynomial.eq_momentFunctional u
  have hQ : Polynomial.IsQuasiDefinite (Polynomial.momentFunctional μ) := hu_eq ▸ hu
  have hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0 := (isQuasiDefinite_momentFunctional_iff μ).mp hQ
  have hP_eq : P = choleskyPoly μ :=
    hP.unique (hu_eq.symm ▸ ⟨(isOrthogonalFamily_choleskyPoly μ hQ).1, choleskyPoly_monic μ⟩)
  rw [hu_eq, ← isClassicalSeq_iff_isClassicalFunctional μ, hP_eq]
  constructor
  · intro hcls
    rcases hcls.1.2 with ⟨a, b, c, d, e, hrec⟩
    obtain ⟨aSeq, bSeq, cSeq, hc, hpoly⟩ := firstStructure_poly_of_isClassicalSeq hdet hrec
    refine ⟨C a * X ^ 2 + C b * X + C c, quadratic_ne_zero_of_abs_pos hrec.1,
      natDegree_quadratic_le_two a b c,
      fun n ↦ (n : ℝ) * aSeq (n - 1), fun n ↦ (n : ℝ) * bSeq (n - 1),
      fun n ↦ (n : ℝ) * cSeq (n - 1),
      fun n hn ↦ mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (hc (n - 1)), fun n hn ↦ ?_⟩
    rcases Nat.exists_eq_add_of_le' hn with ⟨j, rfl⟩
    have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hstep := congrArg (fun p : ℝ[X] ↦ ((j : ℝ) + 1) • p) (hpoly j)
    rw [mul_smul_comm, smul_smul, mul_one_div_cancel hj1, one_smul] at hstep
    rw [hstep]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, smul_add, smul_eq_C_mul, C_mul]
    ring
  · rintro ⟨φ, hφ0, hφdeg, a', b', c', hc', hpoly⟩
    have hφeq := eq_quadratic_of_natDegree_le_two hφdeg
    have hpos : |φ.coeff 2| + |φ.coeff 1| + |φ.coeff 0| > 0 :=
      abs_pos_of_quadratic_ne_zero (hφeq ▸ hφ0)
    refine isClassicalSeq_of_firstStructure_matrix hdet hpos
      (aSeq := fun j ↦ a' (j + 1) / ((j : ℝ) + 1)) (bSeq := fun j ↦ b' (j + 1) / ((j : ℝ) + 1))
      (cSeq := fun j ↦ c' (j + 1) / ((j : ℝ) + 1))
      (fun j ↦ div_ne_zero (hc' (j + 1) (by omega)) (by positivity)) fun n j ↦ ?_
    apply vecToPoly_injective (n + 2)
    rw [vecToPoly_matrixPhi_mulVec, vecToPoly_sColShift, vecToPoly_add, vecToPoly_add,
      vecToPoly_smul, vecToPoly_smul, vecToPoly_smul, vecToPoly_sCol, vecToPoly_sCol,
      vecToPoly_sCol, ← hφeq, mul_smul_comm, hpoly ((j : ℕ) + 1) (by omega), Nat.add_sub_cancel]
    simp only [Fin.val_succ, Fin.val_castSucc, smul_add, smul_eq_C_mul, div_eq_inv_mul, C_mul, C_1]
    ring

/-! ### 2. The Banded Matrix `structureU` and Second Structure Relation -/

/-- The `(n + 1) × (n + 1)` banded unit-upper-triangular matrix `U_n` attached to real sequences
`κ, ξ : ℕ → ℝ`, with `1` on the main diagonal, `κ j` at `(j - 1, j)` for `j ≥ 1`, `ξ j` at
`(j - 2, j)` for `j ≥ 2`, and `0` elsewhere. -/
def structureU (κ ξ : ℕ → ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = (j : ℕ) then 1
    else if (i : ℕ) + 1 = (j : ℕ) then κ j
    else if (i : ℕ) + 2 = (j : ℕ) then ξ j
    else 0

theorem structureU_def (κ ξ : ℕ → ℝ) (n : ℕ) :
    structureU κ ξ n = Matrix.of (fun (i j : Fin (n + 1)) ↦
      if (i : ℕ) = (j : ℕ) then 1
      else if (i : ℕ) + 1 = (j : ℕ) then κ j
      else if (i : ℕ) + 2 = (j : ℕ) then ξ j
      else 0) := rfl

@[simp, grind =]
theorem structureU_apply (κ ξ : ℕ → ℝ) (n : ℕ) (i j : Fin (n + 1)) :
    structureU κ ξ n i j =
      if (i : ℕ) = (j : ℕ) then 1
      else if (i : ℕ) + 1 = (j : ℕ) then κ j
      else if (i : ℕ) + 2 = (j : ℕ) then ξ j
      else 0 := rfl

/-- Base case `U_0 = 1`. -/
@[simp, grind =]
theorem structureU_zero (κ ξ : ℕ → ℝ) : structureU κ ξ 0 = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [structureU_apply]

/-- Base case `U_1 = [[1, κ 1], [0, 1]]`. -/
theorem structureU_one (κ ξ : ℕ → ℝ) :
    structureU κ ξ 1 = Matrix.of ![![1, κ 1], ![0, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [structureU_apply]

/-- Block recursive formula for `structureU κ ξ (n + 1)` bordered from `structureU κ ξ n` by a
zero bottom-left row and right column `[0, ..., 0, ξ (n + 1), κ (n + 1), 1]ᵀ`. -/
theorem structureU_succ (κ ξ : ℕ → ℝ) (n : ℕ) :
    structureU κ ξ (n + 1) = Matrix.of (fun (i j : Fin (n + 2)) ↦
      Fin.lastCases
        (Fin.lastCases 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases
          (if (i' : ℕ) = n then κ (n + 1)
            else if (i' : ℕ) + 1 = n then ξ (n + 1)
            else 0)
          (fun j' ↦ structureU κ ξ n i' j')
          j)
        i) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [structureU_apply]
  · simp only [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, structureU_apply,
      Fin.val_last, Fin.val_castSucc]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, structureU_apply,
      Fin.val_castSucc, Fin.val_last]
    rw [ite_eq_right (by omega)]
    by_cases h1 : (i' : ℕ) = n
    · simp [h1]
    · rw [ite_eq_right (show (i' : ℕ) + 1 ≠ n + 1 by omega), ite_eq_right h1]
      by_cases h2 : (i' : ℕ) + 1 = n
      · simp [h2, show (i' : ℕ) + 2 = n + 1 by omega]
      · simp [h2, show (i' : ℕ) + 2 ≠ n + 1 by omega]
  · simp [structureU_apply]

/-- The transpose `(structureU κ ξ n)ᵀ` is unit lower triangular. -/
theorem isUnitLowerTriangular_structureU_transpose (κ ξ : ℕ → ℝ) (n : ℕ) :
    (structureU κ ξ n)ᵀ.IsUnitLowerTriangular := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ by simp [Matrix.transpose_apply, structureU_apply]⟩
  have hij' : (i : ℕ) < (j : ℕ) := hij
  simp only [Matrix.transpose_apply, structureU_apply]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Equivalence between the matrix factorization `(choleskyS μ n)ᵀ = (choleskySShift μ n)ᵀ * U_n`
and the columnwise second structure relation for all `j : Fin (n + 1)`. -/
theorem choleskyS_transpose_eq_choleskySShift_transpose_mul_structureU_iff
    (μ : ℕ → ℝ) (κ ξ : ℕ → ℝ) (n : ℕ) :
    (choleskyS μ n)ᵀ = (choleskySShift μ n)ᵀ * structureU κ ξ n ↔
      ∀ j : Fin (n + 1),
        sCol μ n j =
          sColShift μ n j +
            (if hj1 : 1 ≤ (j : ℕ) then κ j • sColShift μ n ⟨(j : ℕ) - 1, by omega⟩ else 0) +
            (if hj2 : 2 ≤ (j : ℕ) then ξ j • sColShift μ n ⟨(j : ℕ) - 2, by omega⟩ else 0) := by
  have hcol : ∀ (i j : Fin (n + 1)),
      ((choleskySShift μ n)ᵀ * structureU κ ξ n) i j =
        sColShift μ n j i +
          (if hj1 : 1 ≤ (j : ℕ) then κ j * sColShift μ n ⟨(j : ℕ) - 1, by omega⟩ i else 0) +
          (if hj2 : 2 ≤ (j : ℕ) then ξ j * sColShift μ n ⟨(j : ℕ) - 2, by omega⟩ i else 0) := by
    intro i j
    rw [Matrix.mul_apply]
    have hsplit : ∀ k : Fin (n + 1),
        (choleskySShift μ n)ᵀ i k * structureU κ ξ n k j =
          (if (k : ℕ) = (j : ℕ) then sColShift μ n k i else 0) +
            (if (k : ℕ) + 1 = (j : ℕ) then κ j * sColShift μ n k i else 0) +
            (if (k : ℕ) + 2 = (j : ℕ) then ξ j * sColShift μ n k i else 0) := fun k ↦ by
      rw [Matrix.transpose_apply, choleskySShift_apply, structureU_apply]
      by_cases h0 : (k : ℕ) = (j : ℕ)
      · simp [h0]
      · by_cases h1 : (k : ℕ) + 1 = (j : ℕ)
        · simp [h0, h1, show (k : ℕ) + 2 ≠ (j : ℕ) by omega, mul_comm]
        · by_cases h2 : (k : ℕ) + 2 = (j : ℕ)
          · simp [h0, h1, h2, mul_comm]
          · simp [h0, h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hsum0 : (∑ k : Fin (n + 1), if (k : ℕ) = (j : ℕ) then sColShift μ n k i else 0) =
        sColShift μ n j i := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hne; exact ite_eq_right fun h ↦ hne (Fin.ext h)
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [hsum0, sum_fin_ite_add_eq 1 j (fun k ↦ κ j * sColShift μ n k i),
      sum_fin_ite_add_eq 2 j (fun k ↦ ξ j * sColShift μ n k i)]
  constructor
  · intro hmat j; ext i
    have hij := congrFun (congrFun hmat i) j
    rw [Matrix.transpose_apply, ← sCol_apply, hcol i j] at hij
    simpa [Pi.add_apply, apply_dite (fun f : Fin (n + 1) → ℝ ↦ f i), Pi.smul_apply,
      smul_eq_mul] using hij
  · intro hcols; ext i j
    have hij := congrFun (hcols j) i
    rw [Matrix.transpose_apply, ← sCol_apply, hcol i j]
    simpa [Pi.add_apply, apply_dite (fun f : Fin (n + 1) → ℝ ↦ f i), Pi.smul_apply,
      smul_eq_mul] using hij

/-- Matrix intertwining identity `N_{n+1} * S_{n+1}ᵀ = S_{n,1}ᵀ * N_{n+1}` relating the
differentiation matrix `matrixN`, `choleskyS`, and `choleskySShift`. -/
theorem matrixN_mul_choleskyS_transpose (μ : ℕ → ℝ) (n : ℕ) :
    matrixN (n + 1) * (choleskyS μ (n + 1))ᵀ = (choleskySShift μ n)ᵀ * matrixN (n + 1) := by
  ext i k
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · have hL : (matrixN (n + 1) * (choleskyS μ (n + 1))ᵀ) i 0 = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [Matrix.transpose_apply, ← sCol_apply, sCol_zero, Pi.single_apply]
      split_ifs with hr
      · subst hr; simp [matrixN_apply]
      · simp
    have hR : ((choleskySShift μ n)ᵀ * matrixN (n + 1)) i 0 = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun r _ ↦ by simp [matrixN_apply]
    rw [hL, hR]
  · have hL : (matrixN (n + 1) * (choleskyS μ (n + 1))ᵀ) i j.succ =
        ((j : ℝ) + 1) * sColShift μ n j i := by
      have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      have hmul : (matrixN (n + 1) * (choleskyS μ (n + 1))ᵀ) i j.succ =
          ((matrixN (n + 1)).mulVec (sCol μ (n + 1) j.succ)) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, sCol_apply]
      have hs := congrFun (sColShift_def μ n j) i
      simp only [Pi.smul_apply, smul_eq_mul] at hs
      rw [hmul, hs, ← mul_assoc, mul_one_div_cancel hj1, one_mul]
    have hR : ((choleskySShift μ n)ᵀ * matrixN (n + 1)) i j.succ =
        ((j : ℝ) + 1) * sColShift μ n j i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [Matrix.transpose_apply, choleskySShift_apply, matrixN_apply, mul_comm]
      · intro r _ hne
        have hne' : (j : ℕ) ≠ (r : ℕ) := fun h ↦ hne (Fin.ext h.symm)
        simp [matrixN_apply, hne']
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [hL, hR]

/-- **Forward polynomial second structure relation**: whenever every Hankel matrix `hankelMat μ n`
has nonzero determinant and `μ` satisfies `SatisfiesMomentRecurrence μ a b c d e`, there exist
real sequences `κ, ξ : ℕ → ℝ` such that
`P_j = Q_j + (if 1 ≤ j then C (κ j) * Q_{j-1} else 0) + (if 2 ≤ j then C (ξ j) * Q_{j-2} else 0)`
for all `j : ℕ`, where `P_k = choleskyPoly μ k` and `Q_k = (1 / (k + 1)) • P_{k+1}'`. -/
theorem secondStructure_poly_of_isClassicalSeq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0)
    (hrec : SatisfiesMomentRecurrence μ a b c d e) :
    ∃ κ ξ : ℕ → ℝ,
      ∀ j : ℕ,
        choleskyPoly μ j =
          ((1 : ℝ) / ((j : ℝ) + 1)) • (choleskyPoly μ (j + 1)).derivative +
            (if 1 ≤ j then
                C (κ j) * (((1 : ℝ) / (((j - 1 : ℕ) : ℝ) + 1)) •
                  (choleskyPoly μ ((j - 1) + 1)).derivative)
              else 0) +
            (if 2 ≤ j then
                C (ξ j) * (((1 : ℝ) / (((j - 2 : ℕ) : ℝ) + 1)) •
                  (choleskyPoly μ ((j - 2) + 1)).derivative)
              else 0) := by
  let u := Polynomial.momentFunctional μ
  let v := Polynomial.momentFunctional (shiftSeq a b c μ)
  let P := choleskyPoly μ
  let Q := choleskyPoly (shiftSeq a b c μ)
  have hQ_eq : ∀ k : ℕ, Q k = ((1 : ℝ) / ((k : ℝ) + 1)) • (choleskyPoly μ (k + 1)).derivative :=
    choleskyPoly_shiftSeq_eq hdet hrec
  have huQ : Polynomial.IsQuasiDefinite u := (isQuasiDefinite_momentFunctional_iff μ).mpr hdet
  have hvQ : Polynomial.IsQuasiDefinite v :=
    (isQuasiDefinite_momentFunctional_iff _).mpr (det_hankelMat_shiftSeq_ne_zero hdet hrec)
  have hP := isOrthogonalFamily_choleskyPoly μ huQ
  have hQ := isOrthogonalFamily_choleskyPoly (shiftSeq a b c μ) hvQ
  obtain ⟨aSeq, bSeq, cSeq, _, hfirst⟩ := firstStructure_poly_of_isClassicalSeq hdet hrec
  have hhQ_ne : ∀ k : ℕ, choleskyDiag (shiftSeq a b c μ) k ≠ 0 := fun k ↦ by
    rw [choleskyDiag_shiftSeq_eq hdet hrec k]
    exact choleskyDiagShift_ne_zero (hrec.2.1 k) (choleskyDiag_ne_zero_of_det hdet (k + 1))
  let κ : ℕ → ℝ := fun j ↦ v (Q (j - 1) * P j) / choleskyDiag (shiftSeq a b c μ) (j - 1)
  let ξ : ℕ → ℝ := fun j ↦ v (Q (j - 2) * P j) / choleskyDiag (shiftSeq a b c μ) (j - 2)
  refine ⟨κ, ξ, fun j ↦ ?_⟩
  simp_rw [← hQ_eq]
  apply sub_eq_zero.mp
  let rhs : ℝ[X] :=
    Q j + (if 1 ≤ j then C (κ j) * Q (j - 1) else 0) + (if 2 ≤ j then C (ξ j) * Q (j - 2) else 0)
  have hdeg : (P j - rhs).degree < (j : ℕ) := by
    rw [show P j - rhs = (P j - Q j) - (if 1 ≤ j then C (κ j) * Q (j - 1) else 0) -
        (if 2 ≤ j then C (ξ j) * Q (j - 2) else 0) by dsimp [rhs]; ring]
    have h0 : (P j - Q j).degree < (j : ℕ) :=
      degree_sub_lt_of_monic (choleskyPoly_monic μ j)
        (choleskyPoly_monic (shiftSeq a b c μ) j)
        (choleskyPoly_natDegree μ j) (choleskyPoly_natDegree _ j)
    have h1 : (if 1 ≤ j then C (κ j) * Q (j - 1) else 0).degree < (j : ℕ) := by
      split_ifs with hj1
      · exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr
          (((Polynomial.natDegree_C_mul_le _ _).trans (by rw [choleskyPoly_natDegree])).trans_lt
            (by omega)))
      · rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe j
    have h2 : (if 2 ≤ j then C (ξ j) * Q (j - 2) else 0).degree < (j : ℕ) := by
      split_ifs with hj2
      · exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr
          (((Polynomial.natDegree_C_mul_le _ _).trans (by rw [choleskyPoly_natDegree])).trans_lt
            (by omega)))
      · rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe j
    exact (Polynomial.degree_sub_le _ _).trans_lt
      (max_lt ((Polynomial.degree_sub_le _ _).trans_lt (max_lt h0 h1)) h2)
  refine eq_zero_of_degree_lt_of_forall_orthogonal hQ.1 hdeg fun k hk ↦ ?_
  rw [mul_sub, map_sub]
  have hrhs_eval : v (Q k * rhs) =
      (if 1 ≤ j then κ j * (if k = j - 1 then choleskyDiag (shiftSeq a b c μ) k else 0) else 0) +
      (if 2 ≤ j then ξ j * (if k = j - 2 then choleskyDiag (shiftSeq a b c μ) k else 0)
        else 0) := by
    dsimp [rhs]
    rw [mul_add, mul_add, map_add, map_add, hQ.2 k j, ite_eq_right hk.ne, zero_add]
    congr 1
    · by_cases hj1 : 1 ≤ j
      · rw [ite_eq_left hj1, ite_eq_left hj1,
          show Q k * (C (κ j) * Q (j - 1)) = κ j • (Q k * Q (j - 1)) by rw [smul_eq_C_mul]; ring,
          map_smul, smul_eq_mul, hQ.2 k (j - 1)]
      · simp [hj1]
    · by_cases hj2 : 2 ≤ j
      · rw [ite_eq_left hj2, ite_eq_left hj2,
          show Q k * (C (ξ j) * Q (j - 2)) = ξ j • (Q k * Q (j - 2)) by rw [smul_eq_C_mul]; ring,
          map_smul, smul_eq_mul, hQ.2 k (j - 2)]
      · simp [hj2]
  rw [hrhs_eval]
  by_cases hk1 : k = j - 1
  · have hj1 : 1 ≤ j := by omega
    subst k
    have h2term : (if 2 ≤ j then
        ξ j * (if j - 1 = j - 2 then choleskyDiag (shiftSeq a b c μ) (j - 1) else 0) else 0) =
        0 := by
      by_cases hj2 : 2 ≤ j
      · rw [ite_eq_left hj2, ite_eq_right (show j - 1 ≠ j - 2 by omega), mul_zero]
      · exact ite_eq_right hj2
    rw [ite_eq_left hj1, ite_eq_left rfl, h2term, add_zero]
    dsimp [κ]
    rw [div_mul_cancel₀ _ (hhQ_ne (j - 1)), sub_self]
  · by_cases hk2 : k = j - 2
    · have hj2 : 2 ≤ j := by omega
      subst k
      simp only [hj2, ite_true, hk1, ite_false, mul_zero, ite_self, zero_add, ξ]
      rw [div_mul_cancel₀ _ (hhQ_ne (j - 2)), sub_self]
    · simp only [hk1, hk2, ite_false, mul_zero, ite_self, add_zero, sub_zero]
      have hv_to_u : v (Q k * P j) =
          u ((C (aSeq k) * P (k + 2) + C (bSeq k) * P (k + 1) + C (cSeq k) * P k) * P j) := by
        rw [← hfirst k, ← hQ_eq k]
        dsimp [v, u]; rw [momentFunctional_shiftSeq, mulLeft_apply]; exact congrArg u (by ring)
      rw [hv_to_u, show (C (aSeq k) * P (k + 2) + C (bSeq k) * P (k + 1) + C (cSeq k) * P k) * P j =
          aSeq k • (P (k + 2) * P j) + bSeq k • (P (k + 1) * P j) + cSeq k • (P k * P j) by
        simp only [smul_eq_C_mul]; ring, map_add, map_add, map_smul, map_smul, map_smul,
        hP.1.apply_mul_eq_zero (by omega), hP.1.apply_mul_eq_zero (by omega),
        hP.1.apply_mul_eq_zero (by omega), smul_zero, smul_zero, smul_zero, add_zero, add_zero]

/-- **Forward matrix second structure relation**: whenever every Hankel matrix `hankelMat μ n` has
nonzero determinant and `μ` satisfies `SatisfiesMomentRecurrence μ a b c d e`, there exist real
sequences `κ, ξ : ℕ → ℝ` such that both the columnwise second structure relation and the matrix
factorization `(choleskyS μ n)ᵀ = (choleskySShift μ n)ᵀ * structureU κ ξ n` hold for all `n : ℕ`.
-/
theorem secondStructure_matrix_of_isClassicalSeq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0)
    (hrec : SatisfiesMomentRecurrence μ a b c d e) :
    ∃ κ ξ : ℕ → ℝ,
      (∀ (n : ℕ) (j : Fin (n + 1)),
        sCol μ n j =
          sColShift μ n j +
            (if hj1 : 1 ≤ (j : ℕ) then κ j • sColShift μ n ⟨(j : ℕ) - 1, by omega⟩ else 0) +
            (if hj2 : 2 ≤ (j : ℕ) then ξ j • sColShift μ n ⟨(j : ℕ) - 2, by omega⟩ else 0)) ∧
      ∀ n : ℕ, (choleskyS μ n)ᵀ = (choleskySShift μ n)ᵀ * structureU κ ξ n := by
  obtain ⟨κ, ξ, hpoly⟩ := secondStructure_poly_of_isClassicalSeq hdet hrec
  have hcol : ∀ (n : ℕ) (j : Fin (n + 1)),
      sCol μ n j =
        sColShift μ n j +
          (if hj1 : 1 ≤ (j : ℕ) then κ j • sColShift μ n ⟨(j : ℕ) - 1, by omega⟩ else 0) +
          (if hj2 : 2 ≤ (j : ℕ) then ξ j • sColShift μ n ⟨(j : ℕ) - 2, by omega⟩ else 0) := by
    intro n j
    apply vecToPoly_injective n
    rw [vecToPoly_sCol, vecToPoly_secondStructure_rhs]
    exact hpoly j
  exact ⟨κ, ξ, hcol, fun n ↦
    (choleskyS_transpose_eq_choleskySShift_transpose_mul_structureU_iff μ κ ξ n).mpr (hcol n)⟩

private theorem secondStructure_row_identity {μ : ℕ → ℝ} {κ ξ : ℕ → ℝ}
    (hdet : ∀ m : ℕ, (hankelMat μ m).det ≠ 0) (n : ℕ)
    (hU_eq : (choleskyS μ n)ᵀ = (choleskySShift μ n)ᵀ * structureU κ ξ n) :
    Matrix.vecMul ((choleskyDiag μ 1)⁻¹ • sCol μ (n + 1) ⟨1, by omega⟩) (hankelMat μ (n + 1)) =
      Matrix.vecMul (sCol μ n 0)
        (structureU κ ξ n * Matrix.diagonal (fun j : Fin (n + 1) ↦ (choleskyDiag μ j)⁻¹) *
          choleskyS μ n * hankelMat μ n * matrixN (n + 1)) := by
  let S := choleskyS μ n
  let S1 := choleskySShift μ n
  let U := structureU κ ξ n
  let G := hankelMat μ n
  let Hinv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.diagonal fun j : Fin (n + 1) ↦ (choleskyDiag μ j)⁻¹
  have hC : IsCholeskyFactorization G S (fun j : Fin (n + 1) ↦ choleskyDiag μ j) := by
    simpa [G, hankelMat_def] using
      isCholeskyFactorization_choleskyS μ n (fun m _ ↦ by simpa [hankelMat_def] using hdet m)
  have hHinv_mul : Hinv * (S * G * Sᵀ) = 1 := by
    rw [hC.mul_eq_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j; rw [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; exact inv_mul_cancel₀ (choleskyDiag_ne_zero_of_det hdet i)
    · rfl
  have hU_unit : IsUnit U.det := by
    rw [← Matrix.det_transpose]
    exact (isUnitLowerTriangular_structureU_transpose κ ξ n).isUnit_det
  have hLeftInv : U * Hinv * S * G * S1ᵀ = 1 := by
    have h1 : (U * Hinv * S * G * S1ᵀ) * U = U := by
      calc
        (U * Hinv * S * G * S1ᵀ) * U = U * (Hinv * (S * G * (S1ᵀ * U))) := by
          simp only [Matrix.mul_assoc]
        _ = U * (Hinv * (S * G * Sᵀ)) := by rw [← hU_eq]
        _ = U := by rw [hHinv_mul, Matrix.mul_one]
    calc
      U * Hinv * S * G * S1ᵀ = ((U * Hinv * S * G * S1ᵀ) * U) * U⁻¹ := by
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv U hU_unit, Matrix.mul_one]
      _ = 1 := by rw [h1, Matrix.mul_nonsing_inv U hU_unit]
  have hN_eq : U * Hinv * S * G * matrixN (n + 1) * (choleskyS μ (n + 1))ᵀ = matrixN (n + 1) := by
    calc
      U * Hinv * S * G * matrixN (n + 1) * (choleskyS μ (n + 1))ᵀ
          = U * Hinv * S * G * (matrixN (n + 1) * (choleskyS μ (n + 1))ᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = (U * Hinv * S * G * S1ᵀ) * matrixN (n + 1) := by
            rw [matrixN_mul_choleskyS_transpose]; dsimp only [S1]; simp only [Matrix.mul_assoc]
      _ = matrixN (n + 1) := by rw [hLeftInv, Matrix.one_mul]
  have hC1 : IsCholeskyFactorization (hankelMat μ (n + 1)) (choleskyS μ (n + 1))
      (fun j : Fin (n + 2) ↦ choleskyDiag μ j) := by
    simpa [hankelMat_def] using
      isCholeskyFactorization_choleskyS μ (n + 1)
        (fun m _ ↦ by simpa [hankelMat_def] using hdet m)
  let i1 : Fin (n + 2) := ⟨1, by omega⟩
  have hrow1 : Matrix.vecMul ((choleskyDiag μ 1)⁻¹ • sCol μ (n + 1) i1)
      (hankelMat μ (n + 1) * (choleskyS μ (n + 1))ᵀ) =
      Matrix.vecMul (sCol μ n 0) (matrixN (n + 1)) := by
    ext m
    have hL : Matrix.vecMul ((choleskyDiag μ 1)⁻¹ • sCol μ (n + 1) i1)
        (hankelMat μ (n + 1) * (choleskyS μ (n + 1))ᵀ) m = if (m : ℕ) = 1 then 1 else 0 := by
      rw [vecMul_apply_eq_dotProduct_mulVec_single, ← Matrix.mulVec_mulVec, smul_dotProduct,
        smul_eq_mul]
      have hcol_m : (choleskyS μ (n + 1))ᵀ.mulVec (Pi.single m (1 : ℝ)) = sCol μ (n + 1) m := by
        ext r; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sCol_apply]
        rw [Finset.sum_eq_single m]
        · simp
        · intro t _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact (h (Finset.mem_univ m)).elim
      rw [hcol_m, sCol_eq_row, sCol_eq_row, hC1.columns_orthogonal.2 i1 m]
      by_cases hm : (m : ℕ) = 1
      · rw [ite_eq_left (Fin.ext hm.symm : i1 = m), ite_eq_left hm]
        exact inv_mul_cancel₀ (choleskyDiag_ne_zero_of_det hdet 1)
      · rw [ite_eq_right (fun h : i1 = m ↦ hm (congrArg Fin.val h).symm), ite_eq_right hm,
          mul_zero]
    have hR : Matrix.vecMul (sCol μ n 0) (matrixN (n + 1)) m = if (m : ℕ) = 1 then 1 else 0 := by
      rw [sCol_zero, Matrix.vecMul, dotProduct, Finset.sum_eq_single 0]
      · simp only [Pi.single_eq_same, one_mul, matrixN_apply, Fin.val_zero, zero_add]
        split_ifs with hm <;> simp [hm]
      · intro r _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact (h (Finset.mem_univ 0)).elim
    rw [hL, hR]
  have hS1_unit : IsUnit ((choleskyS μ (n + 1))ᵀ).det := by
    rw [Matrix.det_transpose]
    exact (isUnitLowerTriangular_choleskyS μ (n + 1)).isUnit_det
  have hmul : Matrix.vecMul ((choleskyDiag μ 1)⁻¹ • sCol μ (n + 1) i1)
      (hankelMat μ (n + 1) * (choleskyS μ (n + 1))ᵀ) =
      Matrix.vecMul (sCol μ n 0)
        ((U * Hinv * S * G * matrixN (n + 1)) * (choleskyS μ (n + 1))ᵀ) := by
    rw [hrow1, hN_eq]
  have hcancel := congrArg (fun w ↦ Matrix.vecMul w ((choleskyS μ (n + 1))ᵀ)⁻¹) hmul
  simp only [Matrix.vecMul_vecMul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hS1_unit, Matrix.mul_one] at hcancel
  simpa only [Matrix.mul_assoc] using hcancel

private theorem vecMul_structureU_row_zero (μ : ℕ → ℝ) (κ ξ : ℕ → ℝ) (k : ℕ) :
    Matrix.vecMul (sCol μ (k + 2) 0)
      (structureU κ ξ (k + 2) *
        Matrix.diagonal (fun j : Fin (k + 3) ↦ (choleskyDiag μ j)⁻¹) *
        choleskyS μ (k + 2)) =
      (1 / choleskyDiag μ 0) • sCol μ (k + 2) 0 +
        (κ 1 / choleskyDiag μ 1) • sCol μ (k + 2) ⟨1, by omega⟩ +
        (ξ 2 / choleskyDiag μ 2) • sCol μ (k + 2) ⟨2, by omega⟩ := by
  let j1 : Fin (k + 3) := ⟨1, by omega⟩
  let j2 : Fin (k + 3) := ⟨2, by omega⟩
  have hrowU : Matrix.vecMul (sCol μ (k + 2) 0) (structureU κ ξ (k + 2)) =
      Pi.single (0 : Fin (k + 3)) (1 : ℝ) +
        κ 1 • Pi.single j1 (1 : ℝ) + ξ 2 • Pi.single j2 (1 : ℝ) := by
    ext r
    rw [sCol_zero, Matrix.vecMul, dotProduct, Finset.sum_eq_single (0 : Fin (k + 3))]
    · simp only [Pi.single_eq_same, one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        structureU_apply, Fin.val_zero, zero_add]
      by_cases hr0 : (r : ℕ) = 0
      · have hreq : r = 0 := Fin.ext hr0
        rw [hreq]; simp [j1, j2, Fin.ext_iff]
      · by_cases hr1 : (r : ℕ) = 1
        · have hreq : r = j1 := Fin.ext hr1
          rw [hreq]; simp [j1, j2, Fin.ext_iff]
        · by_cases hr2 : (r : ℕ) = 2
          · have hreq : r = j2 := Fin.ext hr2
            rw [hreq]; simp [j1, j2, Fin.ext_iff]
          · simp [j1, j2, hr0, hr2, Fin.ext_iff, Ne.symm hr0, Ne.symm hr1, Ne.symm hr2]
    · intro t _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ 0)).elim
  have hsingle_HS : ∀ j : Fin (k + 3),
      Matrix.vecMul (Pi.single j (1 : ℝ))
        (Matrix.diagonal (fun i : Fin (k + 3) ↦ (choleskyDiag μ i)⁻¹) * choleskyS μ (k + 2)) =
        (choleskyDiag μ j)⁻¹ • sCol μ (k + 2) j := fun j ↦ by
    ext r
    rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single j]
    · simp [Matrix.diagonal_mul, sCol_apply]
    · intro t _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ j)).elim
  rw [Matrix.mul_assoc, ← Matrix.vecMul_vecMul, hrowU, Matrix.add_vecMul, Matrix.add_vecMul,
    Matrix.smul_vecMul, Matrix.smul_vecMul, hsingle_HS 0, hsingle_HS j1, hsingle_HS j2,
    smul_smul, smul_smul]
  simp only [j1, j2, Fin.val_zero, div_eq_mul_inv, one_mul]

/-- **Explicit Pearson polynomials from the second structure relation**: whenever every Hankel
matrix `hankelMat μ n` has nonzero determinant and the second structure relation holds with
sequences `κ, ξ : ℕ → ℝ`, `Polynomial.momentFunctional μ` satisfies `IsPearsonEquation` with
`φ = (ξ 2 / choleskyDiag μ 2) • choleskyPoly μ 2 + (κ 1 / choleskyDiag μ 1) • choleskyPoly μ 1 +
  (1 / choleskyDiag μ 0) • choleskyPoly μ 0` and `ψ = -(1 / choleskyDiag μ 1) • choleskyPoly μ 1`.
-/
theorem isPearsonEquation_of_secondStructure_matrix {μ : ℕ → ℝ} {κ ξ : ℕ → ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0)
    (hrel : ∀ (n : ℕ) (j : Fin (n + 1)),
      sCol μ n j =
        sColShift μ n j +
          (if hj1 : 1 ≤ (j : ℕ) then κ j • sColShift μ n ⟨(j : ℕ) - 1, by omega⟩ else 0) +
          (if hj2 : 2 ≤ (j : ℕ) then ξ j • sColShift μ n ⟨(j : ℕ) - 2, by omega⟩ else 0)) :
    IsPearsonEquation (Polynomial.momentFunctional μ)
      ((ξ 2 / choleskyDiag μ 2) • choleskyPoly μ 2 +
        (κ 1 / choleskyDiag μ 1) • choleskyPoly μ 1 +
        (1 / choleskyDiag μ 0) • choleskyPoly μ 0)
      (-(1 / choleskyDiag μ 1) • choleskyPoly μ 1) := by
  let u := Polynomial.momentFunctional μ
  let φ : ℝ[X] :=
    (ξ 2 / choleskyDiag μ 2) • choleskyPoly μ 2 +
      (κ 1 / choleskyDiag μ 1) • choleskyPoly μ 1 +
      (1 / choleskyDiag μ 0) • choleskyPoly μ 0
  let ψ : ℝ[X] := -(1 / choleskyDiag μ 1) • choleskyPoly μ 1
  have huQ : Polynomial.IsQuasiDefinite u := (isQuasiDefinite_momentFunctional_iff μ).mpr hdet
  have hP := isOrthogonalFamily_choleskyPoly μ huQ
  have hh0 : choleskyDiag μ 0 ≠ 0 := choleskyDiag_ne_zero_of_det hdet 0
  have hh1 : choleskyDiag μ 1 ≠ 0 := choleskyDiag_ne_zero_of_det hdet 1
  have hφ_ne : φ ≠ 0 := by
    intro hφ0
    have h1 : u (choleskyPoly μ 0 * φ) = 1 := by
      dsimp [φ]
      rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, map_add, map_add,
        map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hP.2 0 2, hP.2 0 1, hP.2 0 0]
      simp only [OfNat.zero_ne_ofNat, zero_ne_one, ite_false, ite_true, mul_zero, zero_add]
      exact one_div_mul_cancel hh0
    rw [hφ0, mul_zero, map_zero] at h1
    exact zero_ne_one h1
  have hφ_deg : φ.natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_smul_le _ _).trans (by rw [choleskyPoly_natDegree]))
        ((Polynomial.natDegree_smul_le _ _).trans (by rw [choleskyPoly_natDegree]; omega))))
      ((Polynomial.natDegree_smul_le _ _).trans (by rw [choleskyPoly_natDegree]; omega)))
  have hψ_deg : ψ.natDegree = 1 := by
    dsimp [ψ]
    rw [smul_eq_C_mul, Polynomial.natDegree_C_mul (neg_ne_zero.mpr (one_div_ne_zero hh1)),
      choleskyPoly_natDegree]
  have hdist : distDeriv (mulLeft φ u) = mulLeft ψ u := by
    rw [Polynomial.linearMap_ext_X_pow]
    intro k
    have hU_eq : (choleskyS μ (k + 2))ᵀ =
        (choleskySShift μ (k + 2))ᵀ * structureU κ ξ (k + 2) :=
      (choleskyS_transpose_eq_choleskySShift_transpose_mul_structureU_iff μ κ ξ (k + 2)).mpr
        (hrel (k + 2))
    let ek : Fin (k + 4) := ⟨k, by omega⟩
    have hk_eq := congrFun (secondStructure_row_identity hdet (k + 2) hU_eq) ek
    have hLHS : Matrix.vecMul ((choleskyDiag μ 1)⁻¹ • sCol μ (k + 3) ⟨1, by omega⟩)
        (hankelMat μ (k + 3)) ek = -u (ψ * X ^ k) := by
      rw [vecMul_apply_eq_dotProduct_mulVec_single, hankelMat_def, ← momentFunctional_vecToPoly_mul,
        vecToPoly_smul, vecToPoly_sCol, vecToPoly_single]
      change u (C (choleskyDiag μ 1)⁻¹ * choleskyPoly μ 1 * X ^ k) =
        -u ((-(1 / choleskyDiag μ 1) • choleskyPoly μ 1) * X ^ k)
      rw [smul_eq_C_mul, map_neg, neg_mul, neg_mul, map_neg, neg_neg, one_div]
    let v : Fin (k + 3) → ℝ :=
      (1 / choleskyDiag μ 0) • sCol μ (k + 2) 0 +
        (κ 1 / choleskyDiag μ 1) • sCol μ (k + 2) ⟨1, by omega⟩ +
        (ξ 2 / choleskyDiag μ 2) • sCol μ (k + 2) ⟨2, by omega⟩
    have hv_poly : vecToPoly v = φ := by
      dsimp [v, φ]
      rw [vecToPoly_add, vecToPoly_add, vecToPoly_smul, vecToPoly_smul, vecToPoly_smul,
        vecToPoly_sCol, vecToPoly_sCol, vecToPoly_sCol]
      change C (1 / choleskyDiag μ 0) * choleskyPoly μ 0 +
          C (κ 1 / choleskyDiag μ 1) * choleskyPoly μ 1 +
          C (ξ 2 / choleskyDiag μ 2) * choleskyPoly μ 2 = _
      simp only [smul_eq_C_mul]; ring
    have hRHS : Matrix.vecMul (sCol μ (k + 2) 0)
        (structureU κ ξ (k + 2) * Matrix.diagonal (fun j : Fin (k + 3) ↦ (choleskyDiag μ j)⁻¹) *
          choleskyS μ (k + 2) * hankelMat μ (k + 2) * matrixN (k + 3)) ek =
        u (φ * (X ^ k).derivative) := by
      rw [show structureU κ ξ (k + 2) *
            Matrix.diagonal (fun j : Fin (k + 3) ↦ (choleskyDiag μ j)⁻¹) *
            choleskyS μ (k + 2) * hankelMat μ (k + 2) * matrixN (k + 3) =
          (structureU κ ξ (k + 2) *
            Matrix.diagonal (fun j : Fin (k + 3) ↦ (choleskyDiag μ j)⁻¹) *
            choleskyS μ (k + 2)) * (hankelMat μ (k + 2) * matrixN (k + 3)) by
        simp only [Matrix.mul_assoc], ← Matrix.vecMul_vecMul,
        vecMul_structureU_row_zero μ κ ξ k]
      change (Matrix.vecMul v (hankelMat μ (k + 2) * matrixN (k + 3))) ek =
        u (φ * (X ^ k).derivative)
      rw [vecMul_apply_eq_dotProduct_mulVec_single, ← Matrix.mulVec_mulVec, hankelMat_def,
        ← momentFunctional_vecToPoly_mul, hv_poly, vecToPoly_matrixN_mulVec, vecToPoly_single]
    rw [hLHS, hRHS] at hk_eq
    rw [distDeriv_apply, mulLeft_apply, mulLeft_apply]
    linarith
  exact ⟨hφ_ne, hφ_deg, hψ_deg, hdist⟩

/-- **Converse matrix second structure relation**: if every Hankel matrix `hankelMat μ n` has
nonzero determinant and the second structure relation holds with sequences `κ, ξ : ℕ → ℝ`, then
`μ` is a classical sequence. -/
theorem isClassicalSeq_of_secondStructure_matrix {μ : ℕ → ℝ} {κ ξ : ℕ → ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0)
    (hrel : ∀ (n : ℕ) (j : Fin (n + 1)),
      sCol μ n j =
        sColShift μ n j +
          (if hj1 : 1 ≤ (j : ℕ) then κ j • sColShift μ n ⟨(j : ℕ) - 1, by omega⟩ else 0) +
          (if hj2 : 2 ≤ (j : ℕ) then ξ j • sColShift μ n ⟨(j : ℕ) - 2, by omega⟩ else 0)) :
    IsClassicalSeq μ :=
  (isClassicalSeq_iff_isClassicalFunctional μ).mpr
    ⟨(isQuasiDefinite_momentFunctional_iff μ).mpr hdet, _, _,
      isPearsonEquation_of_secondStructure_matrix hdet hrel⟩

/-- **Second structure-relation characterization of classical sequences**: assuming every Hankel
matrix `hankelMat μ n` has nonzero determinant, `μ` is classical if and only if there exist real
sequences `κ, ξ : ℕ → ℝ` such that
`sCol μ n j = sColShift μ n j + κ j • sColShift μ n (j - 1) + ξ j • sColShift μ n (j - 2)`
(with out-of-range terms taken to be `0`) for all `n : ℕ` and `j : Fin (n + 1)`. -/
theorem isClassicalSeq_iff_secondStructure_matrix {μ : ℕ → ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0) :
    IsClassicalSeq μ ↔
      ∃ κ ξ : ℕ → ℝ,
        ∀ (n : ℕ) (j : Fin (n + 1)),
          sCol μ n j =
            sColShift μ n j +
              (if hj1 : 1 ≤ (j : ℕ) then κ j • sColShift μ n ⟨(j : ℕ) - 1, by omega⟩ else 0) +
              (if hj2 : 2 ≤ (j : ℕ) then ξ j • sColShift μ n ⟨(j : ℕ) - 2, by omega⟩ else 0) := by
  constructor
  · intro hcls
    rcases hcls.1.2 with ⟨a, b, c, d, e, hrec⟩
    obtain ⟨κ, ξ, hcol, _⟩ := secondStructure_matrix_of_isClassicalSeq hdet hrec
    exact ⟨κ, ξ, hcol⟩
  · rintro ⟨κ, ξ, hcol⟩
    exact isClassicalSeq_of_secondStructure_matrix hdet hcol

/-- **Matrix-factorization variant of the second structure-relation characterization**: assuming
every Hankel matrix `hankelMat μ n` has nonzero determinant, `μ` is classical if and only if there
exist real sequences `κ, ξ : ℕ → ℝ` such that `(choleskyS μ n)ᵀ = (choleskySShift μ n)ᵀ * U_n`
for all `n : ℕ`. -/
theorem isClassicalSeq_iff_exists_structureU {μ : ℕ → ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0) :
    IsClassicalSeq μ ↔
      ∃ κ ξ : ℕ → ℝ,
        ∀ n : ℕ, (choleskyS μ n)ᵀ = (choleskySShift μ n)ᵀ * structureU κ ξ n := by
  rw [isClassicalSeq_iff_secondStructure_matrix hdet]
  refine exists_congr fun κ ↦ exists_congr fun ξ ↦ ⟨fun h n ↦ ?_, fun h n ↦ ?_⟩
  · exact (choleskyS_transpose_eq_choleskySShift_transpose_mul_structureU_iff μ κ ξ n).mpr (h n)
  · exact (choleskyS_transpose_eq_choleskySShift_transpose_mul_structureU_iff μ κ ξ n).mp (h n)

/-- **Polynomial second structure-relation characterization of classical moment functionals**: for
any quasi-definite moment functional `u` with monic orthogonal polynomial sequence `P`, `u` is
classical if and only if there exist real sequences `α, β : ℕ → ℝ` such that for all `2 ≤ n`,
`P n = (1 / (n + 1)) • (P (n + 1))' + C (α n) * ((1 / n) • (P n)') +
  C (β n) * ((1 / (n - 1)) • (P (n - 1))')`. -/
theorem isClassicalFunctional_iff_secondStructure_poly {u : ℝ[X] →ₗ[ℝ] ℝ} {P : ℕ → ℝ[X]}
    (hu : Polynomial.IsQuasiDefinite u) (hP : IsMonicOrthogonalFamily u P) :
    IsClassicalFunctional u ↔
      ∃ α β : ℕ → ℝ, ∀ n : ℕ, 2 ≤ n →
        P n =
          ((1 : ℝ) / ((n : ℝ) + 1)) • (P (n + 1)).derivative +
            C (α n) * (((1 : ℝ) / (n : ℝ)) • (P n).derivative) +
            C (β n) * (((1 : ℝ) / ((n : ℝ) - 1)) • (P (n - 1)).derivative) := by
  let μ : ℕ → ℝ := fun n ↦ u (X ^ n)
  have hu_eq : u = Polynomial.momentFunctional μ := Polynomial.eq_momentFunctional u
  have hQ : Polynomial.IsQuasiDefinite (Polynomial.momentFunctional μ) := hu_eq ▸ hu
  have hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0 := (isQuasiDefinite_momentFunctional_iff μ).mp hQ
  have hP_eq : P = choleskyPoly μ :=
    hP.unique (hu_eq.symm ▸ ⟨(isOrthogonalFamily_choleskyPoly μ hQ).1, choleskyPoly_monic μ⟩)
  rw [hu_eq, ← isClassicalSeq_iff_isClassicalFunctional μ, hP_eq]
  constructor
  · intro hcls
    rcases hcls.1.2 with ⟨a, b, c, d, e, hrec⟩
    obtain ⟨κ, ξ, hpoly⟩ := secondStructure_poly_of_isClassicalSeq hdet hrec
    refine ⟨κ, ξ, fun n hn ↦ ?_⟩
    have hstep := hpoly n
    have hn1 : 1 ≤ n := by omega
    rw [ite_eq_left hn1, ite_eq_left hn, Nat.sub_add_cancel hn1] at hstep
    have hcast1 : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by rw [Nat.cast_sub hn1]; push_cast; ring
    have hcast2 : (((n - 2 : ℕ) : ℝ) + 1) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; push_cast; ring
    have hsub2 : n - 2 + 1 = n - 1 := by omega
    rwa [hcast1, hcast2, hsub2] at hstep
  · rintro ⟨α, β, hpoly⟩
    let c1 : ℝ := (choleskyPoly μ 1).coeff 0
    let c2 : ℝ := (choleskyPoly μ 2).coeff 1
    let κ : ℕ → ℝ := fun j ↦ if j = 1 then c1 - c2 / 2 else α j
    refine isClassicalSeq_of_secondStructure_matrix hdet (κ := κ) (ξ := β) fun n j ↦ ?_
    apply vecToPoly_injective n
    rw [vecToPoly_sCol, vecToPoly_secondStructure_rhs]
    rcases j with ⟨m, hm⟩
    dsimp only
    match m with
    | 0 =>
      simp only [show ¬ (1 : ℕ) ≤ 0 by omega, show ¬ (2 : ℕ) ≤ 0 by omega, ite_false, add_zero,
        choleskyPoly_zero, Nat.cast_zero, zero_add, div_one, one_smul]
      rw [choleskyPoly_one_eq, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_C, add_zero]
    | 1 =>
      simp only [le_refl, ite_true, show ¬ (2 : ℕ) ≤ 1 by omega, ite_false, add_zero,
        Nat.sub_self, zero_add, Nat.cast_zero, div_one, one_smul, Nat.cast_one, κ]
      have hP1 : choleskyPoly μ 1 = X + C c1 := choleskyPoly_one_eq μ
      have hP2 : choleskyPoly μ 2 = X ^ 2 + C c2 * X + C ((choleskyPoly μ 2).coeff 0) :=
        choleskyPoly_two_eq μ
      rw [hP1, hP2, Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_add,
        Polynomial.derivative_X_pow, Polynomial.derivative_C_mul_X, Polynomial.derivative_X,
        Polynomial.derivative_C, Polynomial.derivative_C, add_zero, add_zero]
      simp only [Nat.cast_ofNat, mul_one, smul_add, smul_eq_C_mul, map_sub, one_add_one_eq_two,
        div_eq_mul_inv, map_mul, map_ofNat, one_mul]
      have h2 : (C (2 : ℝ)⁻¹ * (2 : ℝ[X]) : ℝ[X]) = 1 := by
        rw [← map_ofNat C 2, ← C_mul, inv_mul_cancel₀ (by norm_num), C_1]
      linear_combination -X * h2
    | m' + 2 =>
      have hm2 : 2 ≤ m' + 2 := by omega
      have hm1 : 1 ≤ m' + 2 := by omega
      have hne1 : m' + 2 ≠ 1 := by omega
      simp only [hm1, hm2, ite_true, κ, hne1, ite_false, Nat.add_sub_cancel,
        show m' + 2 - 1 = m' + 1 by omega]
      have hcast1 : (((m' + 1 : ℕ) : ℝ) + 1) = ((m' + 2 : ℕ) : ℝ) := by push_cast; ring
      have hcast2 : ((m' : ℝ) + 1) = ((m' + 2 : ℕ) : ℝ) - 1 := by push_cast; ring
      rw [hcast1, hcast2]
      exact hpoly (m' + 2) hm2

/-! ### 3. Chebyshev U Non-Vacuity Witnesses -/

/-- Concrete intended-domain non-vacuity witness for the matrix first structure relation on the
classical Chebyshev `U` moment sequence (`a = -1, b = 0, c = 1`). -/
theorem firstStructure_matrix_chebyshevUSeq :
    ∃ aSeq bSeq cSeq : ℕ → ℝ, (∀ j : ℕ, cSeq j ≠ 0) ∧
      ∀ (n : ℕ) (j : Fin (n + 1)),
        (matrixPhi (-1) 0 1 n).mulVec (sColShift chebyshevUSeq n j) =
          aSeq j • sCol chebyshevUSeq (n + 2) j.succ.succ +
            bSeq j • sCol chebyshevUSeq (n + 2) j.castSucc.succ +
            cSeq j • sCol chebyshevUSeq (n + 2) j.castSucc.castSucc :=
  firstStructure_matrix_of_isClassicalSeq isClassicalSeq_chebyshevUSeq.2
    satisfiesMomentRecurrence_chebyshevUSeq

/-- Concrete intended-domain non-vacuity witness for the matrix second structure relation and
`structureU` factorization on the classical Chebyshev `U` moment sequence. -/
theorem secondStructure_matrix_chebyshevUSeq :
    ∃ κ ξ : ℕ → ℝ,
      (∀ (n : ℕ) (j : Fin (n + 1)),
        sCol chebyshevUSeq n j =
          sColShift chebyshevUSeq n j +
            (if hj1 : 1 ≤ (j : ℕ) then
                κ j • sColShift chebyshevUSeq n ⟨(j : ℕ) - 1, by omega⟩
              else 0) +
            (if hj2 : 2 ≤ (j : ℕ) then
                ξ j • sColShift chebyshevUSeq n ⟨(j : ℕ) - 2, by omega⟩
              else 0)) ∧
      ∀ n : ℕ, (choleskyS chebyshevUSeq n)ᵀ =
        (choleskySShift chebyshevUSeq n)ᵀ * structureU κ ξ n :=
  secondStructure_matrix_of_isClassicalSeq isClassicalSeq_chebyshevUSeq.2
    satisfiesMomentRecurrence_chebyshevUSeq

end OrthogonalPolynomial

end Papers.arxiv_2302_12035

end
