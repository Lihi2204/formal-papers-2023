module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Misael E. Marriaga, Guillermo Vera de Salas, Marta Latorre, Rubén Muñoz Alcázar, "On classical
orthogonal polynomials and the Cholesky factorization of a class of Hankel matrices",
arXiv:2302.12035 (v1), https://arxiv.org/abs/2302.12035. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2302_12035.Rodrigues
public import Papers.arxiv_2302_12035.StructureRelations

/-!
# Six-Way Characterization of Classical Moment Functionals and Sequences

This module completes the Section 2 polynomial characterizations (Bochner differential equation and
Hahn derivative MOPS characterization) and synthesizes all six equivalent conditions of the main
characterization theorem for classical moment functionals and their monic orthogonal polynomial
sequences (MOPS), together with the corresponding synthesis of Section 5 Cholesky-matrix
characterizations of classical sequences.

## Main declarations

* `OrthogonalPolynomial.isClassicalFunctional_iff_bochner_poly`:
  Bochner second-order differential equation characterization of classical moment functionals.
* `OrthogonalPolynomial.isClassicalFunctional_iff_hahn_poly`:
  Hahn derivative MOPS characterization of classical moment functionals.
* `OrthogonalPolynomial.classicalFunctional_tfae`:
  six-way `List.TFAE` equivalence between classicality of a quasi-definite moment functional,
  Bochner's differential equation, Hahn's derivative MOPS criterion, the first structure relation,
  the second structure relation, and the distributional Rodrigues formula.
* `OrthogonalPolynomial.classicalSeq_tfae`:
  six-way `List.TFAE` equivalence between classical moment sequences and the Section 5
  Cholesky-matrix characterizations (`matrixD` eigenvectors, `sColShift` orthogonality,
  `matrixPhi` first structure relation, `sCol` / `structureU` second structure relation, and
  iterated `matrixN` Rodrigues relation).
* `OrthogonalPolynomial.isClassicalFunctional_chebyshevU`,
  `OrthogonalPolynomial.classicalFunctional_tfae_chebyshevU_witness`:
  concrete intended-domain non-vacuity witnesses on the Chebyshev `U` functional and its Cholesky
  MOPS.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.12035v1`):
* Section 2, Theorem `\label{th:classical-char}` (lines 175–198):
  `isClassicalFunctional_iff_bochner_poly` (item 2),
  `isClassicalFunctional_iff_hahn_poly` (item 3), and `classicalFunctional_tfae` (items 1–6).
* Section 5:
  `classicalSeq_tfae`, unifying `\label{th:eighenvectors}`, and
  `\label{th:rodrigues}`.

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

private theorem quadratic_ne_zero_of_abs_pos {a b c : ℝ} (hpos : |a| + |b| + |c| > 0) :
    (C a * X ^ 2 + C b * X + C c : ℝ[X]) ≠ 0 := by
  intro h0
  have h2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) h0
  have h1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0
  have h0' := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h2 h1 h0'
  norm_num at h2 h1 h0'
  rw [h2, h1, h0'] at hpos
  norm_num at hpos

private theorem abs_pos_of_quadratic_ne_zero {a b c : ℝ}
    (hφ : (C a * X ^ 2 + C b * X + C c : ℝ[X]) ≠ 0) : |a| + |b| + |c| > 0 := by
  by_contra hle
  push Not at hle
  have ha : a = 0 := abs_eq_zero.mp (by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c])
  have hb : b = 0 := abs_eq_zero.mp (by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c])
  have hc : c = 0 := abs_eq_zero.mp (by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c])
  subst ha; subst hb; subst hc
  exact hφ (by simp)

private theorem eq_quadratic_of_natDegree_le_two {φ : ℝ[X]} (hdeg : φ.natDegree ≤ 2) :
    φ = C (φ.coeff 2) * X ^ 2 + C (φ.coeff 1) * X + C (φ.coeff 0) := by
  have h := Polynomial.as_sum_range_C_mul_X_pow' φ (Nat.lt_succ_of_le hdeg)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [pow_zero, mul_one, pow_one] at h
  linear_combination h

private theorem derivative_derivative_quadratic (a b c : ℝ) :
    (C a * X ^ 2 + C b * X + C c : ℝ[X]).derivative.derivative = C (2 * a) := by
  have h1 : (C a * X ^ 2 + C b * X + C c : ℝ[X]).derivative = C (2 * a) * X + C b := by
    rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_C_mul_X_sq,
      Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero, mul_comm a 2]
  rw [h1, Polynomial.derivative_add, Polynomial.derivative_C_mul_X, Polynomial.derivative_C,
    add_zero]

private theorem derivative_linear (d e : ℝ) : (C d * X + C e : ℝ[X]).derivative = C d := by
  rw [Polynomial.derivative_add, Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero]

/-! ### 1. Polynomial Bochner and Hahn Characterizations -/

/-- **Polynomial Bochner characterization of classical moment functionals**: for any quasi-definite
moment functional `u` with monic orthogonal polynomial sequence `P`, `u` is classical if and only
if there exist `φ ≠ 0` with `natDegree φ ≤ 2` and `ψ` with `natDegree ψ = 1` such that every `P n`
satisfies Bochner's differential equation
`φ * P_n'' + ψ * P_n' = n * ((n - 1) / 2 * φ'' + ψ') * P_n`. -/
theorem isClassicalFunctional_iff_bochner_poly {u : ℝ[X] →ₗ[ℝ] ℝ} {P : ℕ → ℝ[X]}
    (hu : Polynomial.IsQuasiDefinite u) (hP : IsMonicOrthogonalFamily u P) :
    IsClassicalFunctional u ↔
      ∃ φ ψ : ℝ[X], φ ≠ 0 ∧ φ.natDegree ≤ 2 ∧ ψ.natDegree = 1 ∧
        ∀ n : ℕ, bochnerOp φ ψ (P n) =
          (n : ℝ) • (((((n : ℝ) - 1) / 2) • φ.derivative.derivative + ψ.derivative) * P n) := by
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
    let φ : ℝ[X] := C a * X ^ 2 + C b * X + C c
    let ψ : ℝ[X] := C d * X + C e
    have hφ0 : φ ≠ 0 := quadratic_ne_zero_of_abs_pos hrec.1
    have hφdeg : φ.natDegree ≤ 2 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_C_mul_X_pow_le a 2)
          ((by simpa [pow_one] using Polynomial.natDegree_C_mul_X_pow_le b 1 :
            (C b * X : ℝ[X]).natDegree ≤ 1).trans (by omega))))
        (by simp))
    have hψdeg : ψ.natDegree = 1 :=
      Polynomial.natDegree_eq_one.mpr ⟨d, hrec.d_ne_zero, e, rfl⟩
    refine ⟨φ, ψ, hφ0, hφdeg, hψdeg, fun n ↦ ?_⟩
    have hboch := bochnerOp_choleskyPoly_of_isClassicalSeq hdet hrec n
    have hlam : (n : ℝ) • (((((n : ℝ) - 1) / 2) • φ.derivative.derivative + ψ.derivative) *
        choleskyPoly μ n) = ((n : ℝ) * (((n : ℝ) - 1) * a + d)) • choleskyPoly μ n := by
      have hcoef : C (n : ℝ) * (C (((n : ℝ) - 1) / 2) * C (2 * a) + C d) =
          C ((n : ℝ) * (((n : ℝ) - 1) * a + d)) := by
        rw [← C_mul, ← C_add, ← C_mul]
        congr 1
        ring
      rw [derivative_derivative_quadratic, derivative_linear]
      simp only [smul_eq_C_mul, ← mul_assoc, hcoef]
    rwa [hlam]
  · rintro ⟨φ, ψ, hφ0, hφdeg, hψdeg, hboch⟩
    let a := φ.coeff 2
    let b := φ.coeff 1
    let c := φ.coeff 0
    have hφeq : φ = C a * X ^ 2 + C b * X + C c := eq_quadratic_of_natDegree_le_two hφdeg
    obtain ⟨d, _, e, hψeq⟩ := Polynomial.natDegree_eq_one.mp hψdeg
    have hpos : |a| + |b| + |c| > 0 := abs_pos_of_quadratic_ne_zero (hφeq ▸ hφ0)
    refine (isClassicalSeq_of_matrixD_mulVec_sCol (d := d) (e := e)
      hdet hpos fun m j ↦ ?_).2
    apply vecToPoly_injective m
    rw [vecToPoly_matrixD_mulVec, vecToPoly_sCol, vecToPoly_smul, vecToPoly_sCol, ← hφeq, hψeq]
    have hstep := hboch j
    have hcoef : C ((j : ℕ) : ℝ) * (C ((((j : ℕ) : ℝ) - 1) / 2) * C (2 * a) + C d) =
        C (((j : ℕ) : ℝ) * ((((j : ℕ) : ℝ) - 1) * a + d)) := by
      rw [← C_mul, ← C_add, ← C_mul]
      congr 1
      ring
    rw [hφeq, ← hψeq, derivative_derivative_quadratic, derivative_linear] at hstep
    rw [← hφeq, hψeq] at hstep
    simp only [smul_eq_C_mul, ← mul_assoc, hcoef] at hstep
    simpa only [smul_eq_C_mul] using hstep

/-- **Polynomial Hahn characterization of classical moment functionals**: for any quasi-definite
moment functional `u` with monic orthogonal polynomial sequence `P`, `u` is classical if and only
if there exists a nonzero polynomial `φ` with `natDegree φ ≤ 2` such that
`n ↦ (1 / (n + 1)) • (P (n + 1))'` is the monic orthogonal polynomial sequence for `mulLeft φ u`. -/
theorem isClassicalFunctional_iff_hahn_poly {u : ℝ[X] →ₗ[ℝ] ℝ} {P : ℕ → ℝ[X]}
    (hu : Polynomial.IsQuasiDefinite u) (hP : IsMonicOrthogonalFamily u P) :
    IsClassicalFunctional u ↔
      ∃ φ : ℝ[X], φ ≠ 0 ∧ φ.natDegree ≤ 2 ∧
        IsMonicOrthogonalFamily (mulLeft φ u)
          (fun n ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • (P (n + 1)).derivative) := by
  let μ : ℕ → ℝ := fun n ↦ u (X ^ n)
  have hu_eq : u = Polynomial.momentFunctional μ := Polynomial.eq_momentFunctional u
  have hQ : Polynomial.IsQuasiDefinite (Polynomial.momentFunctional μ) := hu_eq ▸ hu
  have hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0 := (isQuasiDefinite_momentFunctional_iff μ).mp hQ
  have hP_eq : P = choleskyPoly μ :=
    hP.unique (hu_eq.symm ▸ ⟨(isOrthogonalFamily_choleskyPoly μ hQ).1, choleskyPoly_monic μ⟩)
  constructor
  · rintro ⟨_, φ, ψ, hpear⟩
    refine ⟨φ, hpear.1, hpear.2.1, ?_⟩
    have hmops := (isMonicOrthogonalFamily_iterDeriv_and_isClassicalFunctional hu hpear hP 1).1
    simpa [pow_one, Nat.ascFactorial_succ, Nat.ascFactorial_zero, Function.iterate_one] using hmops
  · rintro ⟨φ, hφ0, hφdeg, hmops⟩
    let a := φ.coeff 2
    let b := φ.coeff 1
    let c := φ.coeff 0
    have hφeq : φ = C a * X ^ 2 + C b * X + C c := eq_quadratic_of_natDegree_le_two hφdeg
    have hpos : |a| + |b| + |c| > 0 := abs_pos_of_quadratic_ne_zero (hφeq ▸ hφ0)
    have hcls : IsClassicalSeq μ := by
      refine isClassicalSeq_of_sColShift_orthogonal hdet hpos fun n i j hij ↦ ?_
      rw [hankelForm_def, hankelMat_def, ← momentFunctional_vecToPoly_mul,
        momentFunctional_shiftSeq, ← hφeq, ← hu_eq, vecToPoly_sColShift, vecToPoly_sColShift,
        ← hP_eq]
      exact hmops.1.apply_mul_eq_zero (Fin.val_ne_of_ne hij)
    exact hu_eq ▸ (isClassicalSeq_iff_isClassicalFunctional μ).mp hcls

/-! ### 2. Six-Way Equivalence Theorem -/

/-- **Main characterization of classical moment functionals**: for
any quasi-definite moment functional `u : ℝ[X] →ₗ[ℝ] ℝ` with monic orthogonal polynomial sequence
`P : ℕ → ℝ[X]`, the following six conditions are equivalent:
1. `u` is a classical moment functional (Pearson equation `D (φ u) = ψ u`);
2. (Bochner) `P_n` satisfies `φ P_n'' + ψ P_n' = n ((n - 1) / 2 * φ'' + ψ') P_n`;
3. (Hahn) `(P_{n+1}' / (n + 1))` is the MOPS for `mulLeft φ u` for some nonzero `φ` (`deg φ ≤ 2`);
4. (First structure relation) `φ P_n' = a_n P_{n+1} + b_n P_n + c_n P_{n-1}` (`n ≥ 1`, `c_n ≠ 0`);
5. (Second structure relation) `P_n = P_{n+1}' / (n + 1) + α_n P_n' / n + β_n P_{n-1}' / (n - 1)`
   (`n ≥ 2`);
6. (Rodrigues formula) `D^[n] (φ^n u) = k_n P_n u` (`n ≥ 0`, `k_n ≠ 0`). -/
theorem classicalFunctional_tfae {u : ℝ[X] →ₗ[ℝ] ℝ} {P : ℕ → ℝ[X]}
    (hu : Polynomial.IsQuasiDefinite u) (hP : IsMonicOrthogonalFamily u P) :
    List.TFAE
      [ IsClassicalFunctional u
      , ∃ φ ψ : ℝ[X], φ ≠ 0 ∧ φ.natDegree ≤ 2 ∧ ψ.natDegree = 1 ∧
          ∀ n : ℕ, bochnerOp φ ψ (P n) =
            (n : ℝ) • (((((n : ℝ) - 1) / 2) • φ.derivative.derivative + ψ.derivative) * P n)
      , ∃ φ : ℝ[X], φ ≠ 0 ∧ φ.natDegree ≤ 2 ∧
          IsMonicOrthogonalFamily (mulLeft φ u)
            (fun n ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • (P (n + 1)).derivative)
      , ∃ φ : ℝ[X], φ ≠ 0 ∧ φ.natDegree ≤ 2 ∧
          ∃ a b c : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → c n ≠ 0) ∧
            ∀ n : ℕ, 1 ≤ n →
              φ * (P n).derivative =
                C (a n) * P (n + 1) + C (b n) * P n + C (c n) * P (n - 1)
      , ∃ α β : ℕ → ℝ, ∀ n : ℕ, 2 ≤ n →
          P n =
            ((1 : ℝ) / ((n : ℝ) + 1)) • (P (n + 1)).derivative +
              C (α n) * (((1 : ℝ) / (n : ℝ)) • (P n).derivative) +
              C (β n) * (((1 : ℝ) / ((n : ℝ) - 1)) • (P (n - 1)).derivative)
      , ∃ φ : ℝ[X], φ ≠ 0 ∧ φ.natDegree ≤ 2 ∧
          ∃ k : ℕ → ℝ, (∀ n : ℕ, k n ≠ 0) ∧
            ∀ n : ℕ, distDeriv^[n] (mulLeft (φ ^ n) u) = k n • mulLeft (P n) u
      ] := by
  refine List.tfae_of_forall (b := IsClassicalFunctional u) fun p hp ↦ ?_
  rcases List.mem_cons.mp hp with rfl | hp
  · exact Iff.rfl
  rcases List.mem_cons.mp hp with rfl | hp
  · exact (isClassicalFunctional_iff_bochner_poly hu hP).symm
  rcases List.mem_cons.mp hp with rfl | hp
  · exact (isClassicalFunctional_iff_hahn_poly hu hP).symm
  rcases List.mem_cons.mp hp with rfl | hp
  · exact (isClassicalFunctional_iff_firstStructure_poly hu hP).symm
  rcases List.mem_cons.mp hp with rfl | hp
  · exact (isClassicalFunctional_iff_secondStructure_poly hu hP).symm
  rcases List.mem_singleton.mp hp with rfl
  exact (isClassicalFunctional_iff_rodrigues_poly hu hP).symm

/-- **Unified Section 5 Cholesky-matrix characterizations of classical moment sequences**: assuming
every Hankel matrix `hankelMat μ n` has nonzero determinant, the following six conditions are
equivalent:
1. `μ` is a classical sequence;
2. (Bochner eigenvectors) the columns `sCol μ n j` are eigenvectors of `matrixD a b c d e n`;
3. (Hahn orthogonality) the shifted columns `sColShift μ n j` form an orthogonal basis for
   `hankelForm (shiftSeq a b c μ) n`;
4. (First structure relation) `Φ_n *ᵥ s_{n,j}^{(1)}` expands in
   `{s_{n+2,j+2}, s_{n+2,j+1}, s_{n+2,j}}` with `c_j ≠ 0`;
5. (Second structure relation) `(choleskyS μ n)ᵀ = (choleskySShift μ n)ᵀ * structureU κ ξ n`;
6. (Rodrigues formula) `N_{n+k}ᵀ ⋯ N_{n+1}ᵀ G_n^{(k)} s_{n,0} = ϖ_k • G_{n+k} s_{n+k,k}`
   (`n ≥ 1`, `1 ≤ k ≤ n`, `ϖ_k ≠ 0`). -/
theorem classicalSeq_tfae {μ : ℕ → ℝ} (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0) :
    List.TFAE
      [ IsClassicalSeq μ
      , ∃ a b c d e : ℝ, |a| + |b| + |c| > 0 ∧ (∀ n : ℕ, (n : ℝ) * a + d ≠ 0) ∧
          ∀ (n : ℕ) (j : Fin (n + 1)),
            (matrixD a b c d e n).mulVec (sCol μ n j) =
              ((j : ℝ) * (((j : ℝ) - 1) * a + d)) • sCol μ n j
      , ∃ a b c : ℝ, |a| + |b| + |c| > 0 ∧
          (∀ (n : ℕ) (i j : Fin (n + 1)), i ≠ j →
            hankelForm (shiftSeq a b c μ) n (sColShift μ n i) (sColShift μ n j) = 0) ∧
          ∀ (n : ℕ) (j : Fin (n + 1)),
            hankelForm (shiftSeq a b c μ) n (sColShift μ n j) (sColShift μ n j) ≠ 0
      , ∃ a b c : ℝ, |a| + |b| + |c| > 0 ∧
          ∃ aSeq bSeq cSeq : ℕ → ℝ, (∀ j : ℕ, cSeq j ≠ 0) ∧
            ∀ (n : ℕ) (j : Fin (n + 1)),
              (matrixPhi a b c n).mulVec (sColShift μ n j) =
                aSeq j • sCol μ (n + 2) j.succ.succ +
                  bSeq j • sCol μ (n + 2) j.castSucc.succ +
                  cSeq j • sCol μ (n + 2) j.castSucc.castSucc
      , ∃ κ ξ : ℕ → ℝ,
          ∀ n : ℕ, (choleskyS μ n)ᵀ = (choleskySShift μ n)ᵀ * structureU κ ξ n
      , ∃ a b c : ℝ, |a| + |b| + |c| > 0 ∧
          ∃ ϖ : ℕ → ℝ, (∀ k : ℕ, 1 ≤ k → ϖ k ≠ 0) ∧
            ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k → k ≤ n →
              iterMatrixNTransposeMul n k
                  ((hankelMat (iterShiftSeq a b c k μ) n).mulVec (sCol μ n 0)) =
                ϖ k • ((hankelMat μ (n + k)).mulVec (sCol μ (n + k) ⟨k, by omega⟩))
      ] := by
  refine List.tfae_of_forall (b := IsClassicalSeq μ) fun p hp ↦ ?_
  rcases List.mem_cons.mp hp with rfl | hp
  · exact Iff.rfl
  rcases List.mem_cons.mp hp with rfl | hp
  · exact (isClassicalSeq_iff_matrixD_eigenvectors hdet).symm
  rcases List.mem_cons.mp hp with rfl | hp
  · exact (isClassicalSeq_iff_sColShift_orthogonal hdet).symm
  rcases List.mem_cons.mp hp with rfl | hp
  · exact (isClassicalSeq_iff_firstStructure_matrix hdet).symm
  rcases List.mem_cons.mp hp with rfl | hp
  · exact (isClassicalSeq_iff_exists_structureU hdet).symm
  rcases List.mem_singleton.mp hp with rfl
  exact (isClassicalSeq_iff_rodrigues_matrix hdet).symm

/-! ### 3. Concrete Non-Vacuity Witnesses on `chebyshevUSeq` -/

/-- The moment functional `Polynomial.momentFunctional chebyshevUSeq` is classical. -/
theorem isClassicalFunctional_chebyshevU :
    IsClassicalFunctional (Polynomial.momentFunctional chebyshevUSeq) :=
  (isClassicalSeq_iff_isClassicalFunctional chebyshevUSeq).mp isClassicalSeq_chebyshevUSeq

/-- Joint intended-domain non-vacuity witness for `classicalFunctional_tfae`: for
`u = Polynomial.momentFunctional chebyshevUSeq` and its Cholesky MOPS
`P = choleskyPoly chebyshevUSeq`, the hypotheses of `classicalFunctional_tfae` and all six
equivalent characterizations hold. -/
theorem classicalFunctional_tfae_chebyshevU_witness :
    let u := Polynomial.momentFunctional chebyshevUSeq
    let P := choleskyPoly chebyshevUSeq
    Polynomial.IsQuasiDefinite u ∧
      IsMonicOrthogonalFamily u P ∧
      IsClassicalFunctional u ∧
      (∃ φ ψ : ℝ[X], φ ≠ 0 ∧ φ.natDegree ≤ 2 ∧ ψ.natDegree = 1 ∧
        ∀ n : ℕ, bochnerOp φ ψ (P n) =
          (n : ℝ) • (((((n : ℝ) - 1) / 2) • φ.derivative.derivative + ψ.derivative) * P n)) ∧
      (∃ φ : ℝ[X], φ ≠ 0 ∧ φ.natDegree ≤ 2 ∧
        IsMonicOrthogonalFamily (mulLeft φ u)
          (fun n ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • (P (n + 1)).derivative)) ∧
      (∃ φ : ℝ[X], φ ≠ 0 ∧ φ.natDegree ≤ 2 ∧
        ∃ a b c : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → c n ≠ 0) ∧
          ∀ n : ℕ, 1 ≤ n →
            φ * (P n).derivative = C (a n) * P (n + 1) + C (b n) * P n + C (c n) * P (n - 1)) ∧
      (∃ α β : ℕ → ℝ, ∀ n : ℕ, 2 ≤ n →
        P n =
          ((1 : ℝ) / ((n : ℝ) + 1)) • (P (n + 1)).derivative +
            C (α n) * (((1 : ℝ) / (n : ℝ)) • (P n).derivative) +
            C (β n) * (((1 : ℝ) / ((n : ℝ) - 1)) • (P (n - 1)).derivative)) ∧
      (∃ φ : ℝ[X], φ ≠ 0 ∧ φ.natDegree ≤ 2 ∧
        ∃ k : ℕ → ℝ, (∀ n : ℕ, k n ≠ 0) ∧
          ∀ n : ℕ, distDeriv^[n] (mulLeft (φ ^ n) u) = k n • mulLeft (P n) u) := by
  intro u P
  have hu : Polynomial.IsQuasiDefinite u :=
    (isQuasiDefinite_momentFunctional_iff chebyshevUSeq).mpr isClassicalSeq_chebyshevUSeq.2
  have hP : IsMonicOrthogonalFamily u P :=
    ⟨(isOrthogonalFamily_choleskyPoly chebyshevUSeq hu).1, choleskyPoly_monic chebyshevUSeq⟩
  have hcls : IsClassicalFunctional u := isClassicalFunctional_chebyshevU
  have htfae := classicalFunctional_tfae hu hP
  exact ⟨hu, hP, hcls, (htfae.out 1 2).mp hcls, (htfae.out 1 3).mp hcls,
    (htfae.out 1 4).mp hcls, (htfae.out 1 5).mp hcls, (htfae.out 1 6).mp hcls⟩

end OrthogonalPolynomial

end Papers.arxiv_2302_12035

end
