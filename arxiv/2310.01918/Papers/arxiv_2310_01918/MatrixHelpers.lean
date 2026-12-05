module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiming Jiang, Johann A. Gagnon-Bartsch,
   Terence P. Speed, "Building A Theoretical Foundation for Combining Negative Controls and
   Replicates", arXiv:2310.01918 (v2), https://arxiv.org/abs/2310.01918. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Optimization.Conic.SymmFrobenius
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Spectral Norm, Frobenius Squared Norm, and Loewner Eigenvalue Helpers

This module provides reusable deterministic matrix norm (`l2_opNorm_mul_le`,
`l2_opNorm_transpose`, `l2_opNorm_transpose_mul_self`, `l2_opNorm_mul_transpose_self`),
Frobenius-squared norm (`frobNormSq`), Loewner order, Gram-eigenvalue comparison, and Weyl
perturbation (`lemma1_weyl`) helpers under `open scoped Matrix.Norms.L2Operator`.
-/

public section

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2310_01918

section MatrixNormHelpers

/-- The squared Frobenius (Euclidean) norm `‖A‖₂² = tr(Aᵀ A)` of a real matrix `A`.
Defined via trace so it coexists cleanly with `open scoped Matrix.Norms.L2Operator`. -/
def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  (Aᵀ * A).trace

theorem frobNormSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNormSq A = (Aᵀ * A).trace := by rfl

theorem frobNormSq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNormSq A = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  simp only [frobNormSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

theorem frobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem frobNormSq_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNormSq Aᵀ = frobNormSq A := by
  rw [frobNormSq_eq_sum_sq, frobNormSq_eq_sum_sq, Finset.sum_comm]
  simp [Matrix.transpose_apply]

theorem frobNormSq_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : frobNormSq A = (A * Aᵀ).trace := by
  rw [← frobNormSq_transpose, frobNormSq_def, Matrix.transpose_transpose]

theorem frobNormSq_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNormSq (-A) = frobNormSq A := by
  simp [frobNormSq_def]

theorem frobNormSq_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    frobNormSq (c • A) = c ^ 2 * frobNormSq A := by
  rw [frobNormSq_eq_sum_sq, frobNormSq_eq_sum_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_pow]

theorem frobNormSq_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobNormSq (A + B) ≤ 2 * frobNormSq A + 2 * frobNormSq B := by
  rw [frobNormSq_eq_sum_sq, frobNormSq_eq_sum_sq, frobNormSq_eq_sum_sq]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.add_apply]
  nlinarith [sq_nonneg (A i j - B i j)]

/-- Cauchy–Schwarz perturbation bound for squared Frobenius norm:
`|‖A + E‖₂² - ‖A‖₂²| ≤ 2 √(‖A‖₂²) √(‖E‖₂²) + ‖E‖₂²`. -/
theorem abs_frobNormSq_add_sub_le {m n : Type*} [Fintype m] [Fintype n]
    (A E : Matrix m n ℝ) :
    |frobNormSq (A + E) - frobNormSq A| ≤
      2 * Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq E) + frobNormSq E := by
  have hdiff : frobNormSq (A + E) - frobNormSq A =
      2 * (∑ i : m, ∑ j : n, A i j * E i j) + frobNormSq E := by
    rw [frobNormSq_eq_sum_sq, frobNormSq_eq_sum_sq, frobNormSq_eq_sum_sq]
    have hpt : ∀ i j, (A i j + E i j) ^ 2 = (A i j) ^ 2 + 2 * (A i j * E i j) + (E i j) ^ 2 :=
      fun _ _ ↦ by ring
    simp only [Matrix.add_apply, hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hdiff]
  have hcs_sq : (∑ i : m, ∑ j : n, A i j * E i j) ^ 2 ≤ frobNormSq A * frobNormSq E := by
    rw [frobNormSq_eq_sum_sq, frobNormSq_eq_sum_sq]
    have hprod : ∑ i : m, ∑ j : n, A i j * E i j =
        ∑ p : m × n, A p.1 p.2 * E p.1 p.2 :=
      (Fintype.sum_prod_type (fun p : m × n ↦ A p.1 p.2 * E p.1 p.2)).symm
    have hA : ∑ i : m, ∑ j : n, (A i j) ^ 2 = ∑ p : m × n, (A p.1 p.2) ^ 2 :=
      (Fintype.sum_prod_type (fun p : m × n ↦ (A p.1 p.2) ^ 2)).symm
    have hE : ∑ i : m, ∑ j : n, (E i j) ^ 2 = ∑ p : m × n, (E p.1 p.2) ^ 2 :=
      (Fintype.sum_prod_type (fun p : m × n ↦ (E p.1 p.2) ^ 2)).symm
    rw [hprod, hA, hE]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : m × n ↦ A p.1 p.2)
      (fun p : m × n ↦ E p.1 p.2)
  have hcs : |∑ i : m, ∑ j : n, A i j * E i j| ≤
      Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq E) := by
    rw [← Real.sqrt_mul (frobNormSq_nonneg A), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcs_sq
  have hE_nn : 0 ≤ frobNormSq E := frobNormSq_nonneg E
  exact (abs_add_le _ _).trans (by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hE_nn]
    linarith)

private lemma toEuclideanLin_coord {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := rfl

/-- Spectral norm is at most the square root of `frobNormSq`. -/
theorem l2_opNorm_le_sqrt_frobNormSq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ‖A‖ ≤ Real.sqrt (frobNormSq A) := by
  rw [← Matrix.spectralNorm_eq_l2OpNorm]
  refine (Matrix.spectralNorm_le_iff (Real.sqrt_nonneg _)).mpr fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (frobNormSq_nonneg A), frobNormSq_eq_sum_sq,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord : ‖(A.toEuclideanLin x) i‖ ^ 2 = (∑ j : n, A i j * x.ofLp j) ^ 2 := by
    rw [toEuclideanLin_coord, Real.norm_eq_abs, sq_abs]
    rfl
  rw [hcoord]
  simpa only [Real.norm_eq_abs, sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x.ofLp j)

/-- `frobNormSq A ≤ card m * ‖A‖ ^ 2`. -/
theorem frobNormSq_le_card_rows_mul_sq_l2_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    frobNormSq A ≤ (Fintype.card m : ℝ) * ‖A‖ ^ 2 := by
  classical
  rw [frobNormSq_eq_trace_mul_transpose]
  have htr : |(A * Aᵀ).trace| ≤ (Fintype.card m : ℝ) * ‖A * Aᵀ‖ := by
    simpa only [Real.norm_eq_abs] using Matrix.norm_trace_le_card_mul_l2_opNorm (A * Aᵀ)
  have hsq : ‖A * Aᵀ‖ = ‖A‖ ^ 2 := by
    rw [← Matrix.spectralNorm_eq_l2OpNorm, Matrix.spectralNorm_mul_transpose_self,
      Matrix.spectralNorm_eq_l2OpNorm]
  exact (le_abs_self _).trans (htr.trans_eq (by rw [hsq]))

/-- `frobNormSq A ≤ card n * ‖A‖ ^ 2`. -/
theorem frobNormSq_le_card_cols_mul_sq_l2_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    frobNormSq A ≤ (Fintype.card n : ℝ) * ‖A‖ ^ 2 := by
  classical
  rw [← frobNormSq_transpose]
  refine (frobNormSq_le_card_rows_mul_sq_l2_opNorm Aᵀ).trans_eq ?_
  rw [← Matrix.spectralNorm_eq_l2OpNorm, Matrix.spectralNorm_transpose,
    Matrix.spectralNorm_eq_l2OpNorm]

/-- Mixed spectral–Frobenius bound `frobNormSq (A * B) ≤ ‖A‖ ^ 2 * frobNormSq B`. -/
theorem frobNormSq_mul_le_sq_l2_opNorm_mul {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    frobNormSq (A * B) ≤ ‖A‖ ^ 2 * frobNormSq B := by
  rw [frobNormSq_eq_sum_sq, frobNormSq_eq_sum_sq, Finset.sum_comm,
    Finset.sum_comm (s := (Finset.univ : Finset n)), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 fun k ↦ B k j
  have hv : ‖v‖ ^ 2 = ∑ k : n, (B k j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v]
  have hAv : ‖A.toEuclideanLin v‖ ^ 2 = ∑ i : m, ((A * B) i j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖(A.toEuclideanLin v).ofLp i‖ ^ 2 = ((A * B) i j) ^ 2
    rw [toEuclideanLin_coord, Real.norm_eq_abs, sq_abs]
    rfl
  rw [← hv, ← hAv, ← mul_pow]
  have hle : ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
    simpa [Matrix.spectralNorm_eq_l2OpNorm] using Matrix.norm_toEuclideanLin_le_spectralNorm A v
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Submultiplicativity of the `L2Operator` spectral norm on rectangular real matrices. -/
theorem l2_opNorm_mul_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  simpa only [Matrix.spectralNorm_eq_l2OpNorm] using Matrix.spectralNorm_mul_le A B

/-- Transpose invariance of the `L2Operator` spectral norm on real matrices. -/
theorem l2_opNorm_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  simpa only [Matrix.spectralNorm_eq_l2OpNorm] using Matrix.spectralNorm_transpose A

/-- `C*`-identity `‖Aᵀ * A‖ = ‖A‖ ^ 2` for real matrices. -/
theorem l2_opNorm_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    ‖Aᵀ * A‖ = ‖A‖ ^ 2 := by
  simpa only [Matrix.spectralNorm_eq_l2OpNorm] using Matrix.spectralNorm_transpose_mul_self A

/-- `C*`-identity `‖A * Aᵀ‖ = ‖A‖ ^ 2` for real matrices. -/
theorem l2_opNorm_mul_transpose_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    ‖A * Aᵀ‖ = ‖A‖ ^ 2 := by
  simpa only [Matrix.spectralNorm_eq_l2OpNorm] using Matrix.spectralNorm_mul_transpose_self A

/-- Trace monotonicity for Loewner-ordered real symmetric matrices multiplied by a PSD matrix:
if `(A - B).PosSemidef` and `C.PosSemidef`, then `(B * C).trace ≤ (A * C).trace`. -/
theorem trace_mul_le_trace_mul_of_posSemidef_sub {n : Type*} [Fintype n]
    {A B C : Matrix n n ℝ} (hAB : (A - B).PosSemidef) (hC : C.PosSemidef) :
    (B * C).trace ≤ (A * C).trace := by
  classical
  have hnn : 0 ≤ ((A - B) * C).trace := hAB.trace_mul_nonneg hC
  rw [Matrix.sub_mul, Matrix.trace_sub] at hnn
  linarith

/-- Symmetric conjugation preserves positive semidefiniteness for real matrices:
if `A.PosSemidef`, then `(B * A * Bᵀ).PosSemidef`. -/
theorem posSemidef_mul_mul_transpose {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (B : Matrix m n ℝ) :
    (B * A * Bᵀ).PosSemidef := by
  let _ : Fintype m := Fintype.ofFinite m
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.mul_mul_conjTranspose_same B

/-- Symmetric congruence preserves positive semidefiniteness for real matrices:
if `A.PosSemidef`, then `(Bᵀ * A * B).PosSemidef`. -/
theorem posSemidef_transpose_mul_mul {m n : Type*} [Fintype m] [Finite n]
    {A : Matrix m m ℝ} (hA : A.PosSemidef) (B : Matrix m n ℝ) :
    (Bᵀ * A * B).PosSemidef := by
  let _ : Fintype n := Fintype.ofFinite n
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same B

/-- Every real Gram matrix `A * Aᵀ` is positive semidefinite. -/
theorem posSemidef_mul_transpose {m n : Type*} [Finite m] [Fintype n] (A : Matrix m n ℝ) :
    (A * Aᵀ).PosSemidef := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  simpa [Matrix.mul_one] using posSemidef_mul_mul_transpose (Matrix.PosSemidef.one (n := n)) A

/-- Every real Gram matrix `Aᵀ * A` is positive semidefinite. -/
theorem posSemidef_transpose_mul {m n : Type*} [Fintype m] [Finite n] (A : Matrix m n ℝ) :
    (Aᵀ * A).PosSemidef := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  simpa [Matrix.mul_one] using posSemidef_transpose_mul_mul (Matrix.PosSemidef.one (n := m)) A

/-- If `P` is a real symmetric idempotent (`Pᵀ = P` and `P * P = P`), then both `P` and `1 - P`
are positive semidefinite and have spectral norm at most `1`. -/
theorem isSymm_idempotent_posSemidef_and_norm_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP_symm : Pᵀ = P) (hP_idem : P * P = P) :
    P.PosSemidef ∧ (1 - P).PosSemidef ∧ ‖P‖ ≤ 1 ∧ ‖(1 : Matrix n n ℝ) - P‖ ≤ 1 := by
  have hP_psd : P.PosSemidef := by
    have hEq : P = Pᵀ * P := by rw [hP_symm, hP_idem]
    rw [hEq]; exact posSemidef_transpose_mul P
  have hQ_symm : (1 - P)ᵀ = 1 - P := by simp [hP_symm]
  have hQ_idem : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP_idem]
    abel
  have hQ_psd : (1 - P).PosSemidef := by
    have hEq : (1 : Matrix n n ℝ) - P = (1 - P)ᵀ * (1 - P) := by rw [hQ_symm, hQ_idem]
    rw [hEq]; exact posSemidef_transpose_mul (1 - P)
  have hnorm_of_idem : ∀ Q : Matrix n n ℝ, Qᵀ = Q → Q * Q = Q → ‖Q‖ ≤ 1 := fun Q hQs hQi ↦ by
    have hsq : ‖Q‖ ^ 2 = ‖Q‖ := by
      calc ‖Q‖ ^ 2 = ‖Qᵀ * Q‖ := (l2_opNorm_transpose_mul_self Q).symm
        _ = ‖Q * Q‖ := by rw [hQs]
        _ = ‖Q‖ := by rw [hQi]
    nlinarith [norm_nonneg Q]
  exact ⟨hP_psd, hQ_psd, hnorm_of_idem P hP_symm hP_idem, hnorm_of_idem (1 - P) hQ_symm hQ_idem⟩

/-- If `0 ≤ A` and `0 ≤ B - A` (i.e., `A.PosSemidef` and `(B - A).PosSemidef`), then
`‖A‖ ≤ ‖B‖`. -/
theorem l2_opNorm_le_of_posSemidef_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) :
    ‖A‖ ≤ ‖B‖ := by
  by_cases hne : Nonempty n
  · have hB : B.PosSemidef := by
      simpa [sub_add_cancel] using hBA.add hA
    rw [hA.l2_opNorm_eq_maxEigenvalue, hB.l2_opNorm_eq_maxEigenvalue]
    let i₀ : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    let v : n → ℝ := (hA.isHermitian.eigenvectorBasis (e i₀)).ofLp
    have hv_norm : v ⬝ᵥ v = 1 := by
      have h1 : ‖hA.isHermitian.eigenvectorBasis (e i₀)‖ ^ 2 = 1 := by
        rw [hA.isHermitian.eigenvectorBasis.norm_eq_one, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [dotProduct, Real.norm_eq_abs, sq] using h1
    have hAv : v ⬝ᵥ A *ᵥ v = hA.isHermitian.maxEigenvalue := by
      have hmul := hA.isHermitian.mulVec_eigenvectorBasis (e i₀)
      change A *ᵥ v = hA.isHermitian.eigenvalues (e i₀) • v at hmul
      rw [hmul, dotProduct_smul, smul_eq_mul, hv_norm, mul_one,
        hA.isHermitian.eigenvalues_apply_equivOfCardEq, Matrix.IsHermitian.maxEigenvalue_def]
    have hBv : v ⬝ᵥ B *ᵥ v ≤ hB.isHermitian.maxEigenvalue := by
      simpa [hv_norm] using hB.isHermitian.dotProduct_le_maxEigenvalue_mul v
    have hdiff : 0 ≤ v ⬝ᵥ (B - A) *ᵥ v := by
      simpa [star_trivial] using hBA.dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, dotProduct_sub] at hdiff
    linarith
  · have hA0 : A = 0 := by ext i; exact (hne ⟨i⟩).elim
    have hB0 : B = 0 := by ext i; exact (hne ⟨i⟩).elim
    simp [hA0, hB0]

/-- Quadratic-form lower bound `c * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x` implies `c ≤ hA.minEigenvalue`. -/
theorem le_minEigenvalue_of_forall_dotProduct {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {c : ℝ}
    (hc : ∀ x : n → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x) :
    c ≤ hA.minEigenvalue := by
  let i₀ : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let v : n → ℝ := (hA.eigenvectorBasis (e i₀)).ofLp
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 : ‖hA.eigenvectorBasis (e i₀)‖ ^ 2 = 1 := by
      rw [hA.eigenvectorBasis.norm_eq_one, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [dotProduct, Real.norm_eq_abs, sq] using h1
  have hAv : v ⬝ᵥ A *ᵥ v = hA.minEigenvalue := by
    have hmul := hA.mulVec_eigenvectorBasis (e i₀)
    change A *ᵥ v = hA.eigenvalues (e i₀) • v at hmul
    rw [hmul, dotProduct_smul, smul_eq_mul, hv_norm, mul_one,
      hA.eigenvalues_apply_equivOfCardEq, Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last]
  simpa [hv_norm, hAv] using hc v

/-- Quadratic-form upper bound `x ⬝ᵥ A *ᵥ x ≤ c * (x ⬝ᵥ x)` implies `hA.maxEigenvalue ≤ c`. -/
theorem maxEigenvalue_le_of_forall_dotProduct {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {c : ℝ}
    (hc : ∀ x : n → ℝ, x ⬝ᵥ A *ᵥ x ≤ c * (x ⬝ᵥ x)) :
    hA.maxEigenvalue ≤ c := by
  have h := le_minEigenvalue_of_forall_dotProduct hA.neg (c := -c) fun x ↦ by
    have hx := hc x
    rw [Matrix.neg_mulVec, dotProduct_neg]
    linarith
  rw [hA.minEigenvalue_neg] at h
  linarith

/-- Matrix Loewner lower bound `(A - c • 1).PosSemidef → c ≤ λ_min(A)`. -/
theorem le_minEigenvalue_of_posSemidef_sub_smul {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) {c : ℝ}
    (h : (A - c • (1 : Matrix n n ℝ)).PosSemidef) : c ≤ hA.minEigenvalue := by
  refine le_minEigenvalue_of_forall_dotProduct hA fun x ↦ ?_
  have hx := h.dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hx
  linarith

/-- Real scalar multiple of identity is Hermitian. -/
private lemma isHermitian_smul_one {n : Type*} [DecidableEq n] (c : ℝ) :
    (c • (1 : Matrix n n ℝ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]

/-- Matrix Loewner lower bound: `A - λ_min(A) • 1` is positive semidefinite. -/
theorem posSemidef_sub_minEigenvalue_smul_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (A - hA.minEigenvalue • (1 : Matrix n n ℝ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hA.sub (isHermitian_smul_one hA.minEigenvalue)) fun x ↦ ?_
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  linarith [hA.minEigenvalue_mul_dotProduct_le x]

/-- For symmetric `A`, `‖A‖ • 1 - A` is positive semidefinite. -/
theorem posSemidef_norm_smul_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (‖A‖ • (1 : Matrix n n ℝ) - A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((isHermitian_smul_one ‖A‖).sub hA) fun x ↦ ?_
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  by_cases hne : Nonempty n
  · have hmax : hA.maxEigenvalue ≤ ‖A‖ := by
      rw [hA.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
      exact (le_abs_self _).trans (le_max_right _ _)
    have hdot_nn : 0 ≤ x ⬝ᵥ x := by
      simpa [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    linarith [hA.dotProduct_le_maxEigenvalue_mul x,
      mul_le_mul_of_nonneg_right hmax hdot_nn]
  · have hx0 : x = 0 := funext fun i ↦ (hne ⟨i⟩).elim
    simp [hx0]

/-- For `B : Matrix (Fin m) (Fin k) ℝ` (`0 < k ≤ m`) and `i < k`, the `i`-th decreasing eigenvalue
of `B * Bᵀ` is bounded below by `λ_min(Bᵀ * B)`. -/
theorem minEigenvalue_transpose_mul_le_eigenvalues₀_mul_transpose {m k : ℕ} (hk : 0 < k)
    (B : Matrix (Fin m) (Fin k) ℝ) (i : Fin (Fintype.card (Fin m))) (hi : (i : ℕ) < k) :
    let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    (posSemidef_transpose_mul B).isHermitian.minEigenvalue ≤
      (posSemidef_mul_transpose B).isHermitian.eigenvalues₀ i := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set G := Bᵀ * B
  set H := B * Bᵀ
  have hG : G.PosSemidef := posSemidef_transpose_mul B
  have hH : H.PosSemidef := posSemidef_mul_transpose B
  set lam := hG.isHermitian.minEigenvalue
  by_cases hlam : lam ≤ 0
  · exact hlam.trans (hH.eigenvalues₀_nonneg i)
  push Not at hlam
  have hB_lb : ∀ u : EuclideanSpace ℝ (Fin k), lam * ‖u‖ ^ 2 ≤ ‖B.toEuclideanLin u‖ ^ 2 := by
    intro u
    have h1 : lam * (u.ofLp ⬝ᵥ u.ofLp) ≤ u.ofLp ⬝ᵥ G *ᵥ u.ofLp :=
      hG.isHermitian.minEigenvalue_mul_dotProduct_le u.ofLp
    have hu_sq : u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    have hBu_sq : u.ofLp ⬝ᵥ G *ᵥ u.ofLp = ‖B.toEuclideanLin u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hGmul : u.ofLp ⬝ᵥ (Bᵀ * B) *ᵥ u.ofLp = (B *ᵥ u.ofLp) ⬝ᵥ (B *ᵥ u.ofLp) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [show G = Bᵀ * B from rfl, hGmul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change (B *ᵥ u.ofLp) r * (B *ᵥ u.ofLp) r = ‖(B.toEuclideanLin u).ofLp r‖ ^ 2
      rw [toEuclideanLin_coord, Real.norm_eq_abs, sq_abs, sq]
    rw [hu_sq, hBu_sq] at h1
    exact h1
  have hB_inj : Function.Injective B.toEuclideanLin := by
    intro u₁ u₂ heq
    have h0 : B.toEuclideanLin (u₁ - u₂) = 0 := by rw [map_sub, heq, sub_self]
    have hle := hB_lb (u₁ - u₂)
    rw [h0, norm_zero, zero_pow two_ne_zero] at hle
    have hsq_le : ‖u₁ - u₂‖ ^ 2 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      exact (mul_pos hlam hpos).not_ge hle
    have hnorm0 : ‖u₁ - u₂‖ = 0 := by nlinarith [norm_nonneg (u₁ - u₂), sq_nonneg ‖u₁ - u₂‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH.isHermitian
  set b := hT.eigenvectorBasis (n := Fintype.card (Fin m)) finrank_euclideanSpace
  let L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] (Fin i.1 → ℝ) :=
    { toFun := fun u j ↦ @inner ℝ _ _ (b ⟨j.1, lt_trans j.2 i.2⟩) (B.toEuclideanLin u)
      map_add' := fun u v ↦ by
        funext j; simp only [Pi.add_apply, map_add, inner_add_right]
      map_smul' := fun c u ↦ by
        funext j; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_smul,
          inner_smul_right] }
  have hfin_dom : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := by
    simp [finrank_euclideanSpace]
  have hfin_cod : Module.finrank ℝ (Fin i.1 → ℝ) = i.1 := by simp
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hle : Module.finrank ℝ (LinearMap.range L) ≤ i.1 :=
      (Submodule.finrank_le _).trans_eq hfin_cod
    omega
  have hker_ne_bot : LinearMap.ker L ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos; exact lt_irrefl 0 hker_pos
  obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  set v : EuclideanSpace ℝ (Fin m) := B.toEuclideanLin u
  have hv_ne : v ≠ 0 := fun h0 ↦ hu_ne (hB_inj (by simpa [v] using h0))
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hcoeff_zero : ∀ j : Fin (Fintype.card (Fin m)), (j : ℕ) < i.1 → b.repr v j = 0 := by
    intro j hj
    rw [b.repr_apply_apply]
    have hL0 := congrFun (LinearMap.mem_ker.mp hu_ker) ⟨j.1, hj⟩
    simpa [L, v] using hL0
  have hHv_le : ⟪H.toEuclideanLin v, v⟫ ≤ hH.isHermitian.eigenvalues₀ i * ‖v‖ ^ 2 := by
    have hexp := hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace v
    simp only [RCLike.re_to_real] at hexp
    have hsum : ∑ j : Fin (Fintype.card (Fin m)), ‖b.repr v j‖ ^ 2 = ‖v‖ ^ 2 := by
      simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right v
    rw [hexp, ← hsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hlt : (j : ℕ) < i.1
    · rw [hcoeff_zero j hlt, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    · have hij : i ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hlt)
      exact mul_le_mul_of_nonneg_right (hH.isHermitian.eigenvalues₀_antitone hij) (sq_nonneg _)
  have hHv_ge : lam * ‖v‖ ^ 2 ≤ ⟪H.toEuclideanLin v, v⟫ := by
    have hHinner : ⟪H.toEuclideanLin v, v⟫ = ‖G.toEuclideanLin u‖ ^ 2 := by
      have h1 : ⟪H.toEuclideanLin v, v⟫ = ⟪Bᵀ.toEuclideanLin v, Bᵀ.toEuclideanLin v⟫ := by
        have hHT : H.toEuclideanLin v = B.toEuclideanLin (Bᵀ.toEuclideanLin v) := by
          ext r
          change (H *ᵥ v.ofLp) r = (B *ᵥ (Bᵀ *ᵥ v.ofLp)) r
          rw [Matrix.mulVec_mulVec]
        rw [hHT]
        have hBT : Bᵀ = Bᴴ := by ext r c; simp [Matrix.conjTranspose_apply]
        have hadj := LinearMap.adjoint_inner_right B.toEuclideanLin (Bᵀ.toEuclideanLin v) v
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← hBT] at hadj
        exact hadj.symm
      have h2 : Bᵀ.toEuclideanLin v = G.toEuclideanLin u := by
        ext r
        change (Bᵀ *ᵥ (B *ᵥ u.ofLp)) r = (G *ᵥ u.ofLp) r
        rw [Matrix.mulVec_mulVec]
      rw [h1, h2, real_inner_self_eq_norm_sq]
    have hGu_u : ⟪u, G.toEuclideanLin u⟫ = ‖v‖ ^ 2 := by
      have h1 : ⟪u, G.toEuclideanLin u⟫ = u.ofLp ⬝ᵥ G *ᵥ u.ofLp :=
        Matrix.inner_toEuclideanCLM G u u
      have hGmul : u.ofLp ⬝ᵥ (Bᵀ * B) *ᵥ u.ofLp = (B *ᵥ u.ofLp) ⬝ᵥ (B *ᵥ u.ofLp) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [h1, show G = Bᵀ * B from rfl, hGmul, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change (B *ᵥ u.ofLp) r * (B *ᵥ u.ofLp) r = ‖(B.toEuclideanLin u).ofLp r‖ ^ 2
      rw [toEuclideanLin_coord, Real.norm_eq_abs, sq_abs, sq]
    have hcs : ‖v‖ ^ 2 * ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖G.toEuclideanLin u‖ ^ 2 := by
      have hnn : 0 ≤ ⟪u, G.toEuclideanLin u⟫ := by rw [hGu_u]; positivity
      rw [← hGu_u, ← sq, ← mul_pow]
      exact pow_le_pow_left₀ hnn ((le_abs_self _).trans (abs_real_inner_le_norm u _)) 2
    have hmul_le : lam * (‖v‖ ^ 2 * ‖v‖ ^ 2) ≤ ‖v‖ ^ 2 * ‖G.toEuclideanLin u‖ ^ 2 := by
      calc lam * (‖v‖ ^ 2 * ‖v‖ ^ 2)
          ≤ lam * (‖u‖ ^ 2 * ‖G.toEuclideanLin u‖ ^ 2) := mul_le_mul_of_nonneg_left hcs hlam.le
        _ = (lam * ‖u‖ ^ 2) * ‖G.toEuclideanLin u‖ ^ 2 := by ring
        _ ≤ ‖v‖ ^ 2 * ‖G.toEuclideanLin u‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hB_lb u) (sq_nonneg _)
    rw [hHinner]
    nlinarith
  nlinarith

/-- For `A : Matrix (Fin m) (Fin k) ℝ` and positive definite `S : Matrix (Fin k) (Fin k) ℝ`
with `k > 0`: `λ_min(Aᵀ A) * λ_min(S) ≤ λ_min(S^{1/2} Aᵀ A S^{1/2})`. -/
theorem minEigenvalue_mul_le_minEigenvalue_sqrt_conj {m k : ℕ} (hk : 0 < k)
    (A : Matrix (Fin m) (Fin k) ℝ) {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) :
    let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    (posSemidef_transpose_mul A).isHermitian.minEigenvalue * hS.isHermitian.minEigenvalue ≤
      (posSemidef_mul_mul_transpose (posSemidef_transpose_mul A)
        (CFC.sqrt S)).isHermitian.minEigenvalue := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set R := CFC.sqrt S
  have hR_symm : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS.posDef_cfc_sqrt.isHermitian.eq]
  have hR_sq : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hAtA := posSemidef_transpose_mul A
  have hAtA_min_nn : 0 ≤ hAtA.isHermitian.minEigenvalue :=
    hAtA.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hAtA
  refine le_minEigenvalue_of_forall_dotProduct
    (posSemidef_mul_mul_transpose hAtA R).isHermitian fun x ↦ ?_
  have hquad : x ⬝ᵥ (R * (Aᵀ * A) * Rᵀ) *ᵥ x = (R *ᵥ x) ⬝ᵥ (Aᵀ * A) *ᵥ (R *ᵥ x) := by
    rw [hR_symm, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, show x ᵥ* R = R *ᵥ x by
        rw [← hR_symm, Matrix.vecMul_transpose, hR_symm]]
  have hRx_sq : (R *ᵥ x) ⬝ᵥ (R *ᵥ x) = x ⬝ᵥ S *ᵥ x := by
    calc (R *ᵥ x) ⬝ᵥ (R *ᵥ x) = (x ᵥ* R) ⬝ᵥ (R *ᵥ x) := by
          rw [show x ᵥ* R = R *ᵥ x by rw [← hR_symm, Matrix.vecMul_transpose, hR_symm]]
      _ = x ⬝ᵥ (R *ᵥ (R *ᵥ x)) := (Matrix.dotProduct_mulVec x R (R *ᵥ x)).symm
      _ = x ⬝ᵥ S *ᵥ x := by rw [Matrix.mulVec_mulVec, hR_sq]
  rw [hquad]
  calc hAtA.isHermitian.minEigenvalue * hS.isHermitian.minEigenvalue * (x ⬝ᵥ x)
      = hAtA.isHermitian.minEigenvalue * (hS.isHermitian.minEigenvalue * (x ⬝ᵥ x)) := by ring
    _ ≤ hAtA.isHermitian.minEigenvalue * (x ⬝ᵥ S *ᵥ x) :=
        mul_le_mul_of_nonneg_left (hS.isHermitian.minEigenvalue_mul_dotProduct_le x) hAtA_min_nn
    _ = hAtA.isHermitian.minEigenvalue * ((R *ᵥ x) ⬝ᵥ (R *ᵥ x)) := by rw [hRx_sq]
    _ ≤ (R *ᵥ x) ⬝ᵥ (Aᵀ * A) *ᵥ (R *ᵥ x) :=
        hAtA.isHermitian.minEigenvalue_mul_dotProduct_le (R *ᵥ x)

/-- For `A : Matrix (Fin m) (Fin k) ℝ` and positive definite `S : Matrix (Fin k) (Fin k) ℝ` with
`0 < m, 0 < k`, `λ_min(Aᵀ A) * λ_max(S) ≤ λ_max(A * S * Aᵀ)` (used in Theorem 1's lower
bound `‖W α‖ ≥ c √(λ_m n)`). -/
theorem minEigenvalue_mul_maxEigenvalue_le_maxEigenvalue_mul_mul_transpose {m k : ℕ}
    (hm : 0 < m) (hk : 0 < k) (A : Matrix (Fin m) (Fin k) ℝ) {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosDef) :
    let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    (posSemidef_transpose_mul A).isHermitian.minEigenvalue * hS.isHermitian.maxEigenvalue ≤
      (posSemidef_mul_mul_transpose hS.posSemidef A).isHermitian.maxEigenvalue := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set R := CFC.sqrt S
  have hR_symm : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS.posDef_cfc_sqrt.isHermitian.eq]
  have hR_sq : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hASA : (A * S * Aᵀ).PosSemidef := posSemidef_mul_mul_transpose hS.posSemidef A
  have hAR : A * S * Aᵀ = (A * R) * (A * R)ᵀ := by
    calc A * S * Aᵀ = A * (R * R) * Aᵀ := by rw [hR_sq]
      _ = (A * R) * (Rᵀ * Aᵀ) := by rw [hR_symm]; simp only [Matrix.mul_assoc]
      _ = (A * R) * (A * R)ᵀ := by rw [Matrix.transpose_mul]
  have hRA : (A * R)ᵀ * (A * R) = R * (Aᵀ * A) * Rᵀ := by
    rw [Matrix.transpose_mul, hR_symm]; simp only [Matrix.mul_assoc]
  have hnorm_eq : ‖A * S * Aᵀ‖ = ‖R * (Aᵀ * A) * Rᵀ‖ := by
    rw [hAR, l2_opNorm_mul_transpose_self, ← l2_opNorm_transpose_mul_self, hRA]
  have hRAR_psd : (R * (Aᵀ * A) * Rᵀ).PosSemidef :=
    posSemidef_mul_mul_transpose (posSemidef_transpose_mul A) R
  have hmax_eq : hASA.isHermitian.maxEigenvalue = hRAR_psd.isHermitian.maxEigenvalue := by
    rw [← hASA.l2_opNorm_eq_maxEigenvalue, hnorm_eq, hRAR_psd.l2_opNorm_eq_maxEigenvalue]
  change (posSemidef_transpose_mul A).isHermitian.minEigenvalue * hS.isHermitian.maxEigenvalue ≤
    hASA.isHermitian.maxEigenvalue
  rw [hmax_eq]
  let i₀ : Fin (Fintype.card (Fin k)) := ⟨0, Fintype.card_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))
  let v : Fin k → ℝ := (hS.isHermitian.eigenvectorBasis (e i₀)).ofLp
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 : ‖hS.isHermitian.eigenvectorBasis (e i₀)‖ ^ 2 = 1 := by
      rw [hS.isHermitian.eigenvectorBasis.norm_eq_one, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [dotProduct, Real.norm_eq_abs, sq] using h1
  have hSv : v ⬝ᵥ S *ᵥ v = hS.isHermitian.maxEigenvalue := by
    have hmul := hS.isHermitian.mulVec_eigenvectorBasis (e i₀)
    change S *ᵥ v = hS.isHermitian.eigenvalues (e i₀) • v at hmul
    rw [hmul, dotProduct_smul, smul_eq_mul, hv_norm, mul_one,
      hS.isHermitian.eigenvalues_apply_equivOfCardEq, Matrix.IsHermitian.maxEigenvalue_def]
  have hquad : v ⬝ᵥ (R * (Aᵀ * A) * Rᵀ) *ᵥ v = (R *ᵥ v) ⬝ᵥ (Aᵀ * A) *ᵥ (R *ᵥ v) := by
    rw [hR_symm, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, show v ᵥ* R = R *ᵥ v by
        rw [← hR_symm, Matrix.vecMul_transpose, hR_symm]]
  have hRv_sq : (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = hS.isHermitian.maxEigenvalue := by
    calc (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = (v ᵥ* R) ⬝ᵥ (R *ᵥ v) := by
          rw [show v ᵥ* R = R *ᵥ v by rw [← hR_symm, Matrix.vecMul_transpose, hR_symm]]
      _ = v ⬝ᵥ (R *ᵥ (R *ᵥ v)) := (Matrix.dotProduct_mulVec v R (R *ᵥ v)).symm
      _ = v ⬝ᵥ S *ᵥ v := by rw [Matrix.mulVec_mulVec, hR_sq]
      _ = hS.isHermitian.maxEigenvalue := hSv
  calc (posSemidef_transpose_mul A).isHermitian.minEigenvalue * hS.isHermitian.maxEigenvalue
      = (posSemidef_transpose_mul A).isHermitian.minEigenvalue * ((R *ᵥ v) ⬝ᵥ (R *ᵥ v)) := by
        rw [hRv_sq]
    _ ≤ (R *ᵥ v) ⬝ᵥ (Aᵀ * A) *ᵥ (R *ᵥ v) :=
        (posSemidef_transpose_mul A).isHermitian.minEigenvalue_mul_dotProduct_le (R *ᵥ v)
    _ = v ⬝ᵥ (R * (Aᵀ * A) * Rᵀ) *ᵥ v := hquad.symm
    _ ≤ hRAR_psd.isHermitian.maxEigenvalue * (v ⬝ᵥ v) :=
        hRAR_psd.isHermitian.dotProduct_le_maxEigenvalue_mul v
    _ = hRAR_psd.isHermitian.maxEigenvalue := by rw [hv_norm, mul_one]

/-- **Lemma 1 (Weyl's eigenvalue perturbation theorem, `aism.tex` Section 6)**:
for any symmetric real matrices `A, B` of size `m × m`,
`∀ i, |λ_i↓(A) - λ_i↓(B)| ≤ ‖A - B‖`. -/
theorem lemma1_weyl {m : Type*} [Fintype m] [DecidableEq m] {A B : Matrix m m ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin (Fintype.card m)) :
    |hA.eigenvalues₀ i - hB.eigenvalues₀ i| ≤ ‖A - B‖ :=
  hA.abs_eigenvalues₀_sub_le_norm hB i

end MatrixNormHelpers

end Papers.arxiv_2310_01918
