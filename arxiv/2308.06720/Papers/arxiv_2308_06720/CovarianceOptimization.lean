module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xintai Chen, Biqian Feng, Yongpeng Wu,
   Derrick Wing Kwan Ng, Robert Schober, "Joint Beamforming and Antenna Movement Design for
   Moveable Antenna Systems Based on Statistical CSI", arXiv:2308.06720 (v1),
   https://arxiv.org/abs/2308.06720v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2308_06720.CSSCA

/-!
# Closed-Form Transmit Covariance Water-Filling Optimization (Proposition 1 & Appendix)

This module formalizes Section III-B Proposition 1 (, eq. (19) ) and
the Appendix proof (eqs. (28)–(31), , ) of
`arXiv:2308.06720v1`, including the exact PSD-cone Frobenius projection characterization of
`[·]^+`, eigenbasis invariance, bisection multiplier uniqueness, and the formal counterexample
and sharp repair for inactive power budgets.

## Main declarations

* `Papers.arxiv_2308_06720.covEigenSurrogate`: spectral-domain covariance surrogate objective
  `f̄_Λ^t(X) = a_Q^t ‖X‖_F^2 + Re Tr(Λ_B^t X) + c_Q^t` (Appendix, eq. (28)).
* `Papers.arxiv_2308_06720.covQuadraticSurrogate_unitary_conj_eq_of_spectral`,
  `Papers.arxiv_2308_06720.covQuadraticSurrogate_unitary_conj_eq_covEigenSurrogate`: unitary
  change-of-variables equivalence `f̄_Q^t(U X U^H) = f̄_Λ^t(X)` for any unitary eigenmatrix `U`.
* `Papers.arxiv_2308_06720.covEigenSurrogate_le_diagonal`,
  `Papers.arxiv_2308_06720.covEigenSurrogate_lt_diagonal_of_offDiag_ne_zero`: off-diagonal
  elimination inequality reducing Problem (18) to diagonal Problem (29).
* `Papers.arxiv_2308_06720.covPartialLagrangian`,
  `Papers.arxiv_2308_06720.covPartialLagrangian_sub_waterFillingDiag_le`,
  `Papers.arxiv_2308_06720.covPartialLagrangian_le_waterFillingDiag`: partial Lagrangian of
  Appendix eq. (30) and its strong-concavity optimality over the non-negative orthant.
* `Papers.arxiv_2308_06720.waterFillingDiag`, `Papers.arxiv_2308_06720.waterFillingMatrix`,
  `Papers.arxiv_2308_06720.waterFillingMatrix_is_psd_proj`,
  `Papers.arxiv_2308_06720.optCovarianceMatrix`: closed-form water-filling solution, PSD-cone
  Frobenius projection property (`[·]^+`), and eigenbasis invariance
  `optCovarianceMatrix_eq_of_spectral`.
* `Papers.arxiv_2308_06720.exists_waterFilling_multiplier_eq_power`,
  `Papers.arxiv_2308_06720.waterFilling_multiplier_unique_of_pos`,
  `Papers.arxiv_2308_06720.exists_waterFilling_kkt_multiplier`,
  `Papers.arxiv_2308_06720.proposition_1_optCovarianceMatrix`,
  `Papers.arxiv_2308_06720.proposition_1_optCovarianceMatrix_kkt`: dual multiplier existence,
  bisection uniqueness, and strict global optimality for Problem (18).
* `Papers.arxiv_2308_06720.no_nonneg_multiplier_trace_eq_power_of_unconstrained_lt`,
  `Papers.arxiv_2308_06720.counterexample_proposition_1_inactive_power`: formal disproof and
  concrete `4 × 4` Hermitian eq. (12c) counterexample for the inactive power-budget regime.

## Source correspondence

* Section I, Notations (line 57): `waterFillingMatrix_is_psd_proj`.
* Section III-B, Proposition 1, eq. (19) (lines 243–254, , ):
  `waterFillingDiag`, `waterFillingMatrix`, `optCovarianceMatrix`,
  `exists_waterFilling_multiplier_eq_power`, `waterFilling_multiplier_unique_of_pos`,
  `optCovarianceMatrix_eq_of_spectral`, `proposition_1_optCovarianceMatrix`,
  `proposition_1_optCovarianceMatrix_kkt`.
* Appendix, eqs. (28)–(31) (lines 394–431, , ):
  `covEigenSurrogate`, `covQuadraticSurrogate_unitary_conj_eq_covEigenSurrogate`,
  `covEigenSurrogate_le_diagonal`, `covEigenSurrogate_lt_diagonal_of_offDiag_ne_zero`,
  `covDiagObjective`, `covPartialLagrangian`, `covPartialLagrangian_sub_waterFillingDiag_le`,
  `covDiagObjective_le_waterFillingDiag`, `exists_waterFilling_kkt_multiplier`.

## Formalization notes

In Proposition 1 (Section III-B, line 252), the auxiliary multiplier `u* ≥ 0` is stated to satisfy
`Tr(Λ̄_Q^t) = P`, whereas the Appendix proof (eq. (31), line 427) derives the Karush–Kuhn–Tucker
complementary slackness conditions `Tr(Λ_Q) ≤ P`, `u (Tr(Λ_Q) - P) = 0`, `u ≥ 0`. Because
`a_Q^t < 0`, the trace `u ↦ Tr([-1/(2 a_Q^t) (Λ_B^t - u I)]^+)` is non-increasing on `[0, ∞)`,
so an equality root `u* ≥ 0` with `Tr(Λ̄_Q^t) = P` exists if and only if the unconstrained
positive semidefinite optimum at `u = 0` satisfies `Tr([-1/(2 a_Q^t) Λ_B^t]^+) ≥ P`. When
`Tr([-1/(2 a_Q^t) Λ_B^t]^+) < P`, no `u* ≥ 0` satisfies `Tr(Λ̄_Q^t) = P`
(`no_nonneg_multiplier_trace_eq_power_of_unconstrained_lt`,
`counterexample_proposition_1_inactive_power`), and the unique global maximizer of Problem (18) is
given by the inactive-constraint KKT multiplier `u* = 0` (`proposition_1_optCovarianceMatrix_kkt`).
-/

public section

namespace Papers.arxiv_2308_06720

open Matrix Complex
open scoped Matrix.Norms.Frobenius ComplexOrder

noncomputable section

variable {n : Type*}

/-! ### Appendix eq. (28): Unitary Change of Variables and Off-Diagonal Elimination -/

private lemma trace_unitary_conj [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ).trace = X.trace := by
  rw [trace_mul_cycle, ← star_eq_conjTranspose, Unitary.coe_star_mul_self, one_mul]

/-- Unitary conjugation `(U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ` preserves the squared
Frobenius norm `‖X‖_F^2`. -/
theorem frobenius_norm_sq_unitary_conj [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    ‖(U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [← trace_re_conjTranspose_mul_self, ← trace_re_conjTranspose_mul_self X]
  congr 1
  have hUstar : ((U : Matrix n n ℂ)ᴴ : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := by
    rw [← star_eq_conjTranspose, Unitary.coe_star_mul_self]
  calc
    (((U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ)ᴴ *
        ((U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ)).trace
      = ((U : Matrix n n ℂ) * (Xᴴ * (((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) * X)) *
          (U : Matrix n n ℂ)ᴴ).trace := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
    _ = ((U : Matrix n n ℂ) * (Xᴴ * X) * (U : Matrix n n ℂ)ᴴ).trace := by
        rw [hUstar, one_mul]
    _ = (Xᴴ * X).trace := trace_unitary_conj U (Xᴴ * X)

/-- Unitary conjugation `(U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ` preserves positive
semidefiniteness. -/
theorem posSemidef_unitary_conj_iff [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ).PosSemidef ↔ X.PosSemidef := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h.conjTranspose_mul_mul_same (U : Matrix n n ℂ)
    have hU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
      rw [← star_eq_conjTranspose, Unitary.coe_star_mul_self]
    have h2 : (U : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ) *
        (U : Matrix n n ℂ) = X := by
      calc
        (U : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ) *
            (U : Matrix n n ℂ)
          = ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) * X *
              ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) := by
            simp only [mul_assoc]
        _ = X := by rw [hU, one_mul, mul_one]
    rwa [h2] at h1
  · simpa only [conjTranspose_conjTranspose] using
      h.conjTranspose_mul_mul_same (U : Matrix n n ℂ)ᴴ

/-- Eigenvalue-domain covariance surrogate objective
`f̄_Λ^t(X) = a_Q^t ‖X‖_F^2 + Re Tr(Λ_B^t X) + c_Q^t`
(Appendix, eq. (28), ). -/
def covEigenSurrogate [Fintype n] [DecidableEq n] (aQ : ℝ) (ΛB : n → ℝ) (cQ : ℝ)
    (X : Matrix n n ℂ) : ℝ :=
  aQ * ‖X‖ ^ 2 + (diagonal (fun i ↦ (ΛB i : ℂ)) * X).trace.re + cQ

lemma covEigenSurrogate_def [Fintype n] [DecidableEq n] (aQ : ℝ) (ΛB : n → ℝ) (cQ : ℝ)
    (X : Matrix n n ℂ) :
    covEigenSurrogate aQ ΛB cQ X =
      aQ * ‖X‖ ^ 2 + (diagonal (fun i ↦ (ΛB i : ℂ)) * X).trace.re + cQ := by
  rfl

/-- Unitary change of variables in Appendix eq. (28) for any unitary
diagonalization `BQ = U * diagonal ΛB * Uᴴ` of `BQ`. -/
theorem covQuadraticSurrogate_unitary_conj_eq_of_spectral [Fintype n] [DecidableEq n]
    (aQ : ℝ) {BQ : Matrix n n ℂ} {U : Matrix.unitaryGroup n ℂ} {ΛB : n → ℝ}
    (hspec : BQ = (U : Matrix n n ℂ) * diagonal (fun i ↦ (ΛB i : ℂ)) * (U : Matrix n n ℂ)ᴴ)
    (cQ : ℝ) (X : Matrix n n ℂ) :
    covQuadraticSurrogate aQ BQ cQ ((U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ) =
      covEigenSurrogate aQ ΛB cQ X := by
  rw [covQuadraticSurrogate_def, covEigenSurrogate_def, frobenius_norm_sq_unitary_conj U X]
  congr 2
  have hBQ_H : BQᴴ =
      (U : Matrix n n ℂ) * diagonal (fun i ↦ (ΛB i : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
    rw [hspec, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      diagonal_conjTranspose]
    have hdiag : (diagonal (star fun i ↦ (ΛB i : ℂ))) = diagonal fun i ↦ (ΛB i : ℂ) := by
      congr 1
      ext i
      simp
    rw [hdiag, mul_assoc]
  have hU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
    rw [← star_eq_conjTranspose, Unitary.coe_star_mul_self]
  have hmul :
      BQᴴ * ((U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ) =
        (U : Matrix n n ℂ) * (diagonal (fun i ↦ (ΛB i : ℂ)) * X) * (U : Matrix n n ℂ)ᴴ := by
    calc
      BQᴴ * ((U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ)
        = (U : Matrix n n ℂ) * (diagonal (fun i ↦ (ΛB i : ℂ)) *
            (((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) * X)) * (U : Matrix n n ℂ)ᴴ := by
          rw [hBQ_H]
          simp only [mul_assoc]
      _ = (U : Matrix n n ℂ) * (diagonal (fun i ↦ (ΛB i : ℂ)) * X) * (U : Matrix n n ℂ)ᴴ := by
          rw [hU, one_mul]
  rw [hmul, trace_unitary_conj]

/-- Unitary change of variables in Appendix eq. (28): expressing
`Q = U_B^t X (U_B^t)^H` where `U_B^t` is the unitary eigenmatrix of the Hermitian matrix `B_Q^t`
transforms `covQuadraticSurrogate aQ BQ cQ Q` into `covEigenSurrogate aQ hBQ.eigenvalues cQ X`. -/
theorem covQuadraticSurrogate_unitary_conj_eq_covEigenSurrogate [Fintype n] [DecidableEq n]
    (aQ : ℝ) {BQ : Matrix n n ℂ} (hBQ : BQ.IsHermitian) (cQ : ℝ) (X : Matrix n n ℂ) :
    covQuadraticSurrogate aQ BQ cQ
      ((hBQ.eigenvectorUnitary : Matrix n n ℂ) * X *
        (hBQ.eigenvectorUnitary : Matrix n n ℂ)ᴴ) =
      covEigenSurrogate aQ hBQ.eigenvalues cQ X := by
  have hspec : BQ =
      (hBQ.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun i ↦ (hBQ.eigenvalues i : ℂ)) *
        (hBQ.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    have hst := hBQ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at hst
    exact hst
  exact covQuadraticSurrogate_unitary_conj_eq_of_spectral aQ hspec cQ X

/-- Exact decomposition of the squared Frobenius norm of `X : Matrix n n ℂ` into its diagonal
part `diagonal (fun i ↦ X i i)` and off-diagonal entries. -/
theorem frobenius_norm_sq_eq_diag_add_offDiag [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    ‖X‖ ^ 2 = ‖diagonal (fun i ↦ X i i)‖ ^ 2 +
      ∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖X i j‖ ^ 2 := by
  simp_rw [frobenius_norm_sq]
  have hdiag : ∀ i : n,
      (∑ j : n, ‖diagonal (fun k ↦ X k k) i j‖ ^ 2) = ‖X i i‖ ^ 2 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [diagonal_apply_ne _ hji.symm]
    · simp
  have hrow : ∀ i : n,
      (∑ j : n, ‖X i j‖ ^ 2) =
        ‖X i i‖ ^ 2 + ∑ j ∈ Finset.univ.erase i, ‖X i j‖ ^ 2 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp_rw [hdiag, hrow, Finset.sum_add_distrib]

private lemma trace_diagonal_mul_diag [Fintype n] [DecidableEq n] (ΛB : n → ℝ) (X : Matrix n n ℂ) :
    (diagonal (fun i ↦ (ΛB i : ℂ)) * diagonal (fun i ↦ X i i)).trace =
      (diagonal (fun i ↦ (ΛB i : ℂ)) * X).trace := by
  simp [Matrix.trace, Matrix.diag_apply]

/-- Off-diagonal elimination inequality (Appendix, line 404): for `a_Q^t ≤ 0`, replacing `X` by
the diagonal matrix `Λ_Q = diagonal (fun i ↦ X i i)` with the same diagonal entries cannot
decrease the objective `f̄_Λ^t`, i.e., `f̄_Λ^t(Λ_Q) ≥ f̄_Λ^t(X)`. -/
theorem covEigenSurrogate_le_diagonal [Fintype n] [DecidableEq n]
    {aQ : ℝ} (haQ : aQ ≤ 0) (ΛB : n → ℝ) (cQ : ℝ) (X : Matrix n n ℂ) :
    covEigenSurrogate aQ ΛB cQ X ≤
      covEigenSurrogate aQ ΛB cQ (diagonal (fun i ↦ X i i)) := by
  unfold covEigenSurrogate
  rw [trace_diagonal_mul_diag, frobenius_norm_sq_eq_diag_add_offDiag X]
  have hoff : 0 ≤ ∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖X i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hmul : aQ * (∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖X i j‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg haQ hoff
  linarith

/-- Strict off-diagonal elimination inequality: for `a_Q^t < 0`, if `X` has any non-zero
off-diagonal entry `X i j ≠ 0` (`i ≠ j`), then `f̄_Λ^t(X) < f̄_Λ^t(diagonal (fun k ↦ X k k))`. -/
theorem covEigenSurrogate_lt_diagonal_of_offDiag_ne_zero [Fintype n] [DecidableEq n]
    {aQ : ℝ} (haQ : aQ < 0) (ΛB : n → ℝ) (cQ : ℝ) {X : Matrix n n ℂ}
    {i j : n} (hij : i ≠ j) (hne : X i j ≠ 0) :
    covEigenSurrogate aQ ΛB cQ X <
      covEigenSurrogate aQ ΛB cQ (diagonal (fun k ↦ X k k)) := by
  unfold covEigenSurrogate
  rw [trace_diagonal_mul_diag, frobenius_norm_sq_eq_diag_add_offDiag X]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hpos_ij : 0 < ‖X i j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hpos_row : 0 < ∑ k ∈ Finset.univ.erase i, ‖X i k‖ ^ 2 :=
    lt_of_lt_of_le hpos_ij
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖X i k‖) hj_mem)
  have hpos_all : 0 < ∑ r : n, ∑ k ∈ Finset.univ.erase r, ‖X r k‖ ^ 2 :=
    lt_of_lt_of_le hpos_row
      (Finset.single_le_sum
        (fun r _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg ‖X r k‖)
        (Finset.mem_univ i))
  have hmul : aQ * (∑ r : n, ∑ k ∈ Finset.univ.erase r, ‖X r k‖ ^ 2) < 0 :=
    mul_neg_of_neg_of_pos haQ hpos_all
  linarith

/-- If `X : Matrix n n ℂ` is positive semidefinite, then its diagonal entries are real and
non-negative (`X i i = ((X i i).re : ℂ)` and `0 ≤ (X i i).re`), and `diagonal (fun i ↦ X i i)`
is positive semidefinite with the same trace as `X`. -/
theorem posSemidef_diagonal_diag_of_posSemidef [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    (diagonal (fun i ↦ X i i)).PosSemidef ∧
      (∀ i : n, 0 ≤ (X i i).re ∧ X i i = ((X i i).re : ℂ)) ∧
      (diagonal (fun i ↦ X i i)).trace = X.trace := by
  have hdiag : ∀ i : n, 0 ≤ X i i := fun i ↦ hX.diag_nonneg
  refine ⟨PosSemidef.diagonal hdiag, fun i ↦ ?_, by simp [Matrix.trace]⟩
  have h1 := Complex.nonneg_iff.mp (hdiag i)
  exact ⟨h1.1, Complex.ext rfl h1.2.symm⟩

/-! ### Appendix eqs. (29)–(31) & Proposition 1: Partial Lagrangian and Water-Filling -/

/-- Real diagonal objective function
`f̄_Λ^t(diag(d)) = a_Q^t ∑_i d_i^2 + ∑_i Λ_{B,i}^t d_i + c_Q^t`
for Problem (29) (, Appendix, lines 405–412). -/
def covDiagObjective [Fintype n] (aQ : ℝ) (ΛB : n → ℝ) (cQ : ℝ) (d : n → ℝ) : ℝ :=
  aQ * (∑ i : n, d i ^ 2) + (∑ i : n, ΛB i * d i) + cQ

lemma covDiagObjective_def [Fintype n] (aQ : ℝ) (ΛB : n → ℝ) (cQ : ℝ) (d : n → ℝ) :
    covDiagObjective aQ ΛB cQ d = aQ * (∑ i : n, d i ^ 2) + (∑ i : n, ΛB i * d i) + cQ := by
  rfl

/-- Evaluating `covEigenSurrogate` on a real diagonal matrix `diagonal (fun i ↦ (d i : ℂ))`
yields `covDiagObjective aQ ΛB cQ d`. -/
theorem covEigenSurrogate_diagonal_ofReal [Fintype n] [DecidableEq n]
    (aQ : ℝ) (ΛB : n → ℝ) (cQ : ℝ) (d : n → ℝ) :
    covEigenSurrogate aQ ΛB cQ (diagonal (fun i ↦ (d i : ℂ))) =
      covDiagObjective aQ ΛB cQ d := by
  unfold covEigenSurrogate covDiagObjective
  have hnorm : ‖diagonal (fun i ↦ (d i : ℂ))‖ ^ 2 = ∑ i : n, d i ^ 2 := by
    rw [frobenius_norm_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [Complex.norm_real, sq_abs]
    · intro j _ hji
      simp [diagonal_apply_ne _ hji.symm]
    · simp
  have htr : (diagonal (fun i ↦ (ΛB i : ℂ)) * diagonal (fun i ↦ (d i : ℂ))).trace.re =
      ∑ i : n, ΛB i * d i := by
    simp [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  rw [hnorm, htr]

/-- Partial Lagrangian function of the diagonal Problem (29):
`L(Λ_Q, u) = a_Q^t ‖Λ_Q‖_F^2 + Tr(Λ_B^t Λ_Q) + c_Q^t - u (Tr(Λ_Q) - P)`
(Appendix, eq. (30), lines 414–421). -/
def covPartialLagrangian [Fintype n] (aQ : ℝ) (ΛB : n → ℝ) (cQ P : ℝ)
    (d : n → ℝ) (u : ℝ) : ℝ :=
  covDiagObjective aQ ΛB cQ d - u * ((∑ i : n, d i) - P)

lemma covPartialLagrangian_def [Fintype n] (aQ : ℝ) (ΛB : n → ℝ) (cQ P : ℝ)
    (d : n → ℝ) (u : ℝ) :
    covPartialLagrangian aQ ΛB cQ P d u =
      covDiagObjective aQ ΛB cQ d - u * ((∑ i : n, d i) - P) := by
  rfl

/-- Water-filling diagonal entries `Λ̄_{Q,i}^t = max(0, -1 / (2 a_Q^t) (Λ_{B,i}^t - u))`
(Proposition 1, line 252). -/
def waterFillingDiag (aQ : ℝ) (ΛB : n → ℝ) (u : ℝ) (i : n) : ℝ :=
  max 0 (-1 / (2 * aQ) * (ΛB i - u))

lemma waterFillingDiag_def (aQ : ℝ) (ΛB : n → ℝ) (u : ℝ) (i : n) :
    waterFillingDiag aQ ΛB u i = max 0 (-1 / (2 * aQ) * (ΛB i - u)) := by
  rfl

/-- Water-filling diagonal eigenvalue matrix `Λ̄_Q^t = [ -1 / (2 a_Q^t) (Λ_B^t - u I) ]^+`
(Proposition 1, line 252). -/
def waterFillingMatrix [DecidableEq n] (aQ : ℝ) (ΛB : n → ℝ) (u : ℝ) : Matrix n n ℂ :=
  diagonal (fun i ↦ (waterFillingDiag aQ ΛB u i : ℂ))

lemma waterFillingMatrix_def [DecidableEq n] (aQ : ℝ) (ΛB : n → ℝ) (u : ℝ) :
    waterFillingMatrix aQ ΛB u = diagonal (fun i ↦ (waterFillingDiag aQ ΛB u i : ℂ)) := by
  rfl

/-- Closed-form transmit covariance matrix `Q̄^t = U_B^t Λ̄_Q^t (U_B^t)^H`
(Proposition 1, eq. (19), ). -/
def optCovarianceMatrix [Fintype n] [DecidableEq n] (aQ : ℝ)
    {BQ : Matrix n n ℂ} (hBQ : BQ.IsHermitian) (u : ℝ) : Matrix n n ℂ :=
  (hBQ.eigenvectorUnitary : Matrix n n ℂ) * waterFillingMatrix aQ hBQ.eigenvalues u *
    (hBQ.eigenvectorUnitary : Matrix n n ℂ)ᴴ

lemma optCovarianceMatrix_def [Fintype n] [DecidableEq n] (aQ : ℝ)
    {BQ : Matrix n n ℂ} (hBQ : BQ.IsHermitian) (u : ℝ) :
    optCovarianceMatrix aQ hBQ u =
      (hBQ.eigenvectorUnitary : Matrix n n ℂ) * waterFillingMatrix aQ hBQ.eigenvalues u *
        (hBQ.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  rfl

@[simp]
theorem waterFillingDiag_nonneg (aQ : ℝ) (ΛB : n → ℝ) (u : ℝ) (i : n) :
    0 ≤ waterFillingDiag aQ ΛB u i :=
  le_max_left 0 _

/-- The water-filling diagonal matrix `waterFillingMatrix aQ ΛB u` is positive semidefinite. -/
theorem posSemidef_waterFillingMatrix [DecidableEq n] (aQ : ℝ) (ΛB : n → ℝ) (u : ℝ) :
    (waterFillingMatrix aQ ΛB u).PosSemidef := by
  refine PosSemidef.diagonal fun i ↦ ?_
  exact Complex.nonneg_iff.mpr ⟨by simp [waterFillingDiag_nonneg], by simp⟩

/-- The closed-form covariance matrix `optCovarianceMatrix aQ hBQ u` in eq. (19) is always
positive semidefinite. -/
theorem posSemidef_optCovarianceMatrix [Fintype n] [DecidableEq n] (aQ : ℝ)
    {BQ : Matrix n n ℂ} (hBQ : BQ.IsHermitian) (u : ℝ) :
    (optCovarianceMatrix aQ hBQ u).PosSemidef :=
  (posSemidef_unitary_conj_iff hBQ.eigenvectorUnitary _).mpr
    (posSemidef_waterFillingMatrix aQ hBQ.eigenvalues u)

@[simp]
theorem trace_re_waterFillingMatrix [Fintype n] [DecidableEq n] (aQ : ℝ) (ΛB : n → ℝ) (u : ℝ) :
    (waterFillingMatrix aQ ΛB u).trace.re = ∑ i : n, waterFillingDiag aQ ΛB u i := by
  simp [waterFillingMatrix, Matrix.trace, Complex.re_sum]

@[simp]
theorem trace_re_optCovarianceMatrix [Fintype n] [DecidableEq n] (aQ : ℝ)
    {BQ : Matrix n n ℂ} (hBQ : BQ.IsHermitian) (u : ℝ) :
    (optCovarianceMatrix aQ hBQ u).trace.re =
      ∑ i : n, waterFillingDiag aQ hBQ.eigenvalues u i := by
  unfold optCovarianceMatrix
  rw [trace_unitary_conj, trace_re_waterFillingMatrix]

/-- Validation of the positive semidefinite cone projection notation `[·]^+` (Section I, line 57;
Proposition 1, line 252): `waterFillingMatrix aQ ΛB u` is the unique Frobenius-norm projection of
the real diagonal matrix `D = diagonal (fun i ↦ (-1 / (2 * aQ) * (ΛB i - u) : ℂ))` onto the
positive semidefinite cone `{X : Matrix n n ℂ | X.PosSemidef}`. -/
theorem waterFillingMatrix_is_psd_proj [Fintype n] [DecidableEq n] (aQ : ℝ) (ΛB : n → ℝ) (u : ℝ)
    {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    let D : Matrix n n ℂ := diagonal (fun i ↦ (-1 / (2 * aQ) * (ΛB i - u) : ℂ))
    ‖waterFillingMatrix aQ ΛB u - D‖ ^ 2 + ‖X - waterFillingMatrix aQ ΛB u‖ ^ 2 ≤
      ‖X - D‖ ^ 2 := by
  dsimp only
  set D : Matrix n n ℂ := diagonal (fun i ↦ (-1 / (2 * aQ) * (ΛB i - u) : ℂ))
  set W : Matrix n n ℂ := waterFillingMatrix aQ ΛB u
  obtain ⟨_, hX_real, _⟩ := posSemidef_diagonal_diag_of_posSemidef hX
  simp_rw [frobenius_norm_sq, Matrix.sub_apply]
  have hentry : ∀ i j : n,
      ‖W i j - D i j‖ ^ 2 + ‖X i j - W i j‖ ^ 2 ≤ ‖X i j - D i j‖ ^ 2 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      set w : ℝ := -1 / (2 * aQ) * (ΛB i - u)
      set xi : ℝ := (X i i).re
      have hxi0 : 0 ≤ xi := (hX_real i).1
      have hXeq : X i i = (xi : ℂ) := (hX_real i).2
      have hWeq : W i i = ((max 0 w : ℝ) : ℂ) := by
        simp [W, waterFillingMatrix, waterFillingDiag, w]
      have hDeq : D i i = (w : ℂ) := by simp [D, w]
      rw [hXeq, hWeq, hDeq]
      have hnorm_sub : ∀ a b : ℝ, ‖(a : ℂ) - (b : ℂ)‖ ^ 2 = (a - b) ^ 2 := fun a b ↦ by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hnorm_sub, hnorm_sub, hnorm_sub]
      by_cases hw : 0 ≤ w
      · rw [max_eq_right hw]
        nlinarith
      · push Not at hw
        rw [max_eq_left (le_of_lt hw)]
        nlinarith
    · have hW0 : W i j = 0 := by simp [W, waterFillingMatrix, diagonal_apply_ne _ hij]
      have hD0 : D i j = 0 := by simp [D, diagonal_apply_ne _ hij]
      rw [hW0, hD0]
      simp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ hentry i j

/-- Componentwise KKT stationarity inequality for `waterFillingDiag`: for `aQ < 0` and any
`di ≥ 0`, setting `dBar := waterFillingDiag aQ ΛB u i`, we have
`(2 * aQ * dBar + ΛB i - u) * (di - dBar) ≤ 0`. -/
theorem waterFillingDiag_kkt_component_le {aQ : ℝ} (haQ : aQ < 0) (ΛB : n → ℝ) (u : ℝ)
    (i : n) {di : ℝ} (hdi : 0 ≤ di) :
    (2 * aQ * waterFillingDiag aQ ΛB u i + ΛB i - u) *
      (di - waterFillingDiag aQ ΛB u i) ≤ 0 := by
  unfold waterFillingDiag
  set w := -1 / (2 * aQ) * (ΛB i - u)
  have hw_eq : ΛB i - u = -2 * aQ * w := by
    dsimp [w]
    field_simp [ne_of_lt haQ]
  by_cases hw : 0 ≤ w
  · rw [max_eq_right hw]
    have h0 : 2 * aQ * w + ΛB i - u = 0 := by linarith [hw_eq]
    rw [h0, zero_mul]
  · push Not at hw
    rw [max_eq_left (le_of_lt hw)]
    have hneg : 2 * aQ * 0 + ΛB i - u < 0 := by nlinarith [hw_eq]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hneg) (by linarith)

/-- Strong concavity of the partial Lagrangian `covPartialLagrangian` (Appendix, eq. (30)) over
the non-negative orthant `d ≥ 0`: for `aQ < 0` and any multiplier `u : ℝ`,
`L(d, u) - L(waterFillingDiag aQ ΛB u, u) ≤ aQ * ∑ i, (d i - waterFillingDiag aQ ΛB u i) ^ 2`. -/
theorem covPartialLagrangian_sub_waterFillingDiag_le [Fintype n]
    {aQ : ℝ} (haQ : aQ < 0) (ΛB : n → ℝ) (cQ P u : ℝ)
    {d : n → ℝ} (hd_nonneg : ∀ i, 0 ≤ d i) :
    covPartialLagrangian aQ ΛB cQ P d u -
      covPartialLagrangian aQ ΛB cQ P (waterFillingDiag aQ ΛB u) u ≤
        aQ * ∑ i : n, (d i - waterFillingDiag aQ ΛB u i) ^ 2 := by
  let dBar := waterFillingDiag aQ ΛB u
  have hcomp : ∀ i : n,
      (aQ * d i ^ 2 + (ΛB i - u) * d i) - (aQ * dBar i ^ 2 + (ΛB i - u) * dBar i) ≤
        aQ * (d i - dBar i) ^ 2 := by
    intro i
    have hkkt := waterFillingDiag_kkt_component_le haQ ΛB u i (hd_nonneg i)
    have hid :
        (aQ * d i ^ 2 + (ΛB i - u) * d i) - (aQ * dBar i ^ 2 + (ΛB i - u) * dBar i) =
          (2 * aQ * dBar i + ΛB i - u) * (d i - dBar i) + aQ * (d i - dBar i) ^ 2 := by
      ring
    linarith
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcomp i
  have hL :
      (∑ i : n, ((aQ * d i ^ 2 + (ΛB i - u) * d i) -
          (aQ * dBar i ^ 2 + (ΛB i - u) * dBar i))) =
        covPartialLagrangian aQ ΛB cQ P d u -
          covPartialLagrangian aQ ΛB cQ P dBar u := by
    unfold covPartialLagrangian covDiagObjective
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hL, ← Finset.mul_sum] at hsum_le
  exact hsum_le

/-- `waterFillingDiag aQ ΛB u` globally maximizes the partial Lagrangian `covPartialLagrangian`
(Appendix, eq. (30)) over all non-negative diagonal vectors `d ≥ 0` when `aQ < 0`. -/
theorem covPartialLagrangian_le_waterFillingDiag [Fintype n]
    {aQ : ℝ} (haQ : aQ < 0) (ΛB : n → ℝ) (cQ P u : ℝ)
    {d : n → ℝ} (hd_nonneg : ∀ i, 0 ≤ d i) :
    covPartialLagrangian aQ ΛB cQ P d u ≤
      covPartialLagrangian aQ ΛB cQ P (waterFillingDiag aQ ΛB u) u := by
  have h1 := covPartialLagrangian_sub_waterFillingDiag_le haQ ΛB cQ P u hd_nonneg
  have h2 : aQ * (∑ i : n, (d i - waterFillingDiag aQ ΛB u i) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt haQ)
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  linarith

/-- Strong concavity KKT inequality for the diagonal Problem (29) (Appendix, eqs. (29)–(31)),
derived directly from the partial Lagrangian bound `covPartialLagrangian_sub_waterFillingDiag_le`
and complementary slackness `u * ((∑ i, waterFillingDiag aQ ΛB u i) - P) = 0`. -/
theorem covDiagObjective_sub_waterFillingDiag_le [Fintype n]
    {aQ : ℝ} (haQ : aQ < 0) (ΛB : n → ℝ) (cQ P : ℝ)
    {u : ℝ} (hu_nonneg : 0 ≤ u)
    (hu_comp : u * ((∑ i : n, waterFillingDiag aQ ΛB u i) - P) = 0)
    {d : n → ℝ} (hd_nonneg : ∀ i, 0 ≤ d i) (hd_sum : (∑ i : n, d i) ≤ P) :
    covDiagObjective aQ ΛB cQ d -
      covDiagObjective aQ ΛB cQ (waterFillingDiag aQ ΛB u) ≤
        aQ * ∑ i : n, (d i - waterFillingDiag aQ ΛB u i) ^ 2 := by
  have hlag := covPartialLagrangian_sub_waterFillingDiag_le haQ ΛB cQ P u hd_nonneg
  rw [covPartialLagrangian_def, covPartialLagrangian_def, hu_comp, sub_zero] at hlag
  have hu_le : u * ((∑ i : n, d i) - P) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hu_nonneg (by linarith)
  linarith

/-- Global optimality of `waterFillingDiag` for the diagonal Problem (29)
(, Appendix, eqs. (29)–(31)). -/
theorem covDiagObjective_le_waterFillingDiag [Fintype n]
    {aQ : ℝ} (haQ : aQ < 0) (ΛB : n → ℝ) (cQ P : ℝ)
    {u : ℝ} (hu_nonneg : 0 ≤ u)
    (hu_comp : u * ((∑ i : n, waterFillingDiag aQ ΛB u i) - P) = 0)
    {d : n → ℝ} (hd_nonneg : ∀ i, 0 ≤ d i) (hd_sum : (∑ i : n, d i) ≤ P) :
    covDiagObjective aQ ΛB cQ d ≤
      covDiagObjective aQ ΛB cQ (waterFillingDiag aQ ΛB u) := by
  have h1 := covDiagObjective_sub_waterFillingDiag_le haQ ΛB cQ P hu_nonneg hu_comp hd_nonneg hd_sum
  have h2 : aQ * (∑ i : n, (d i - waterFillingDiag aQ ΛB u i) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt haQ)
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  linarith

/-! ### Multiplier Existence, Bisection Uniqueness, and Proposition 1 -/

/-- For `aQ < 0`, the water-filling trace function `u ↦ ∑ i, waterFillingDiag aQ ΛB u i` is
antitone (non-increasing) in `u`. -/
theorem antitone_sum_waterFillingDiag [Fintype n] {aQ : ℝ} (haQ : aQ < 0) (ΛB : n → ℝ) :
    Antitone (fun u : ℝ ↦ ∑ i : n, waterFillingDiag aQ ΛB u i) := by
  intro u₁ u₂ hu
  refine Finset.sum_le_sum fun i _ ↦ ?_
  unfold waterFillingDiag
  refine max_le_max le_rfl ?_
  have hpos : 0 < -1 / (2 * aQ) := by
    rw [neg_div]
    exact neg_pos.mpr (one_div_neg.mpr (by linarith))
  nlinarith

/-- Continuity of the water-filling trace function `u ↦ ∑ i, waterFillingDiag aQ ΛB u i`. -/
theorem continuous_sum_waterFillingDiag [Fintype n] (aQ : ℝ) (ΛB : n → ℝ) :
    Continuous (fun u : ℝ ↦ ∑ i : n, waterFillingDiag aQ ΛB u i) := by
  suffices ∀ s : Finset n, Continuous (fun u : ℝ ↦ ∑ i ∈ s, waterFillingDiag aQ ΛB u i) from
    this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    refine Continuous.add ?_ ih
    unfold waterFillingDiag
    exact continuous_const.max (continuous_const.mul (continuous_const.sub continuous_id))

/-- At any multiplier `u ≥ ∑ i, |ΛB i|`, every water-filling channel is shut off and the total
water-filling trace is zero. -/
theorem sum_waterFillingDiag_eq_zero_of_ge [Fintype n] {aQ : ℝ} (haQ : aQ < 0)
    (ΛB : n → ℝ) {u : ℝ} (hu : (∑ i : n, |ΛB i|) ≤ u) :
    (∑ i : n, waterFillingDiag aQ ΛB u i) = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  unfold waterFillingDiag
  rw [max_eq_left_iff]
  have hi : ΛB i ≤ u := by
    calc
      ΛB i ≤ |ΛB i| := le_abs_self (ΛB i)
      _ ≤ ∑ j : n, |ΛB j| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (ΛB j)) (Finset.mem_univ i)
      _ ≤ u := hu
  have hpos : 0 < -1 / (2 * aQ) := by
    rw [neg_div]
    exact neg_pos.mpr (one_div_neg.mpr (by linarith))
  nlinarith

/-- Existence of the active-power water-filling multiplier `u* ≥ 0` in Proposition 1 (line 252):
when `0 ≤ P` and the unconstrained positive semidefinite optimum at `u = 0` has trace at least `P`
(`P ≤ ∑ i, waterFillingDiag aQ ΛB 0 i`), there exists `u* ≥ 0` such that
`∑ i, waterFillingDiag aQ ΛB u* i = P`. -/
theorem exists_waterFilling_multiplier_eq_power [Fintype n] {aQ : ℝ} (haQ : aQ < 0)
    (ΛB : n → ℝ) {P : ℝ} (hP_nonneg : 0 ≤ P)
    (hP_le : P ≤ ∑ i : n, waterFillingDiag aQ ΛB 0 i) :
    ∃ uStar : ℝ, 0 ≤ uStar ∧ (∑ i : n, waterFillingDiag aQ ΛB uStar i) = P := by
  let uMax := ∑ i : n, |ΛB i|
  have huMax_nonneg : 0 ≤ uMax := Finset.sum_nonneg fun i _ ↦ abs_nonneg (ΛB i)
  have hzero : (∑ i : n, waterFillingDiag aQ ΛB uMax i) = 0 :=
    sum_waterFillingDiag_eq_zero_of_ge haQ ΛB le_rfl
  have hcont : ContinuousOn (fun u : ℝ ↦ ∑ i : n, waterFillingDiag aQ ΛB u i)
      (Set.Icc 0 uMax) :=
    (continuous_sum_waterFillingDiag aQ ΛB).continuousOn
  have hmem : P ∈ Set.Icc (∑ i : n, waterFillingDiag aQ ΛB uMax i)
      (∑ i : n, waterFillingDiag aQ ΛB 0 i) := by
    rw [hzero]
    exact ⟨hP_nonneg, hP_le⟩
  obtain ⟨uStar, huStar_mem, huStar_eq⟩ := intermediate_value_Icc' huMax_nonneg hcont hmem
  exact ⟨uStar, huStar_mem.1, huStar_eq⟩

/-- Uniqueness of the active-power water-filling multiplier `u*` for `P > 0` (validating the
bisection method stated in Proposition 1, line 252): whenever `0 < P`, any two roots `u₁, u₂` of
`∑ i, waterFillingDiag aQ ΛB u i = P` must coincide. -/
theorem waterFilling_multiplier_unique_of_pos [Fintype n] {aQ : ℝ} (haQ : aQ < 0)
    (ΛB : n → ℝ) {P u₁ u₂ : ℝ} (hP : 0 < P)
    (hu₁ : (∑ i : n, waterFillingDiag aQ ΛB u₁ i) = P)
    (hu₂ : (∑ i : n, waterFillingDiag aQ ΛB u₂ i) = P) :
    u₁ = u₂ := by
  have hpos_coeff : 0 < -1 / (2 * aQ) := by
    rw [neg_div]
    exact neg_pos.mpr (one_div_neg.mpr (by linarith))
  have hstrict : ∀ a b : ℝ, a < b → (∑ i : n, waterFillingDiag aQ ΛB b i) = P →
      (∑ i : n, waterFillingDiag aQ ΛB b i) < ∑ i : n, waterFillingDiag aQ ΛB a i := by
    intro a b hab hb
    have hex : ∃ i : n, 0 < waterFillingDiag aQ ΛB b i := by
      by_contra hno
      push Not at hno
      have h0 : (∑ i : n, waterFillingDiag aQ ΛB b i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ le_antisymm (hno i) (waterFillingDiag_nonneg aQ ΛB b i)
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · unfold waterFillingDiag
      exact max_le_max le_rfl (by nlinarith)
    · unfold waterFillingDiag at hi₀ ⊢
      have hval : 0 < -1 / (2 * aQ) * (ΛB i₀ - b) := by
        by_contra hle
        push Not at hle
        rw [max_eq_left hle] at hi₀
        exact lt_irrefl 0 hi₀
      rw [max_eq_right (le_of_lt hval)]
      exact lt_of_lt_of_le (by nlinarith) (le_max_right 0 _)
  rcases lt_trichotomy u₁ u₂ with hlt | heq | hgt
  · have := hstrict u₁ u₂ hlt hu₂
    linarith
  · exact heq
  · have := hstrict u₂ u₁ hgt hu₁
    linarith

/-- Unconditional existence of a KKT water-filling multiplier `u* ≥ 0` for Appendix eq. (31):
for any `aQ < 0` and any power budget `P ≥ 0`, there always exists `u* ≥ 0` satisfying
`∑ i, waterFillingDiag aQ ΛB u* i ≤ P` and complementary slackness
`u* * ((∑ i, waterFillingDiag aQ ΛB u* i) - P) = 0`. -/
theorem exists_waterFilling_kkt_multiplier [Fintype n] {aQ : ℝ} (haQ : aQ < 0)
    (ΛB : n → ℝ) {P : ℝ} (hP_nonneg : 0 ≤ P) :
    ∃ uStar : ℝ, 0 ≤ uStar ∧
      (∑ i : n, waterFillingDiag aQ ΛB uStar i) ≤ P ∧
      uStar * ((∑ i : n, waterFillingDiag aQ ΛB uStar i) - P) = 0 := by
  by_cases hP : P ≤ ∑ i : n, waterFillingDiag aQ ΛB 0 i
  · obtain ⟨uStar, hu0, huEq⟩ := exists_waterFilling_multiplier_eq_power haQ ΛB hP_nonneg hP
    exact ⟨uStar, hu0, le_of_eq huEq, by rw [huEq, sub_self, mul_zero]⟩
  · push Not at hP
    exact ⟨0, le_rfl, le_of_lt hP, zero_mul _⟩

/-- Full matrix global optimality and uniqueness for Problem (18) given
any unitary diagonalization `BQ = U * diagonal ΛB * Uᴴ` and any KKT water-filling multiplier
`u* ≥ 0`: `Q̄ = U * waterFillingMatrix aQ ΛB u* * Uᴴ` is positive semidefinite, satisfies
`Re Tr(Q̄) ≤ P`, and uniquely maximizes `covQuadraticSurrogate aQ BQ cQ` over all `Q.PosSemidef`
with `Re Tr(Q) ≤ P`. -/
theorem spectral_waterFilling_is_unique_maximizer [Fintype n] [DecidableEq n]
    {aQ : ℝ} (haQ : aQ < 0) {BQ : Matrix n n ℂ}
    {U : Matrix.unitaryGroup n ℂ} {ΛB : n → ℝ}
    (hspec : BQ = (U : Matrix n n ℂ) * diagonal (fun i ↦ (ΛB i : ℂ)) * (U : Matrix n n ℂ)ᴴ)
    (cQ P : ℝ) {uStar : ℝ} (hu_nonneg : 0 ≤ uStar)
    (hu_le : (∑ i : n, waterFillingDiag aQ ΛB uStar i) ≤ P)
    (hu_comp : uStar * ((∑ i : n, waterFillingDiag aQ ΛB uStar i) - P) = 0) :
    let QBar := (U : Matrix n n ℂ) * waterFillingMatrix aQ ΛB uStar * (U : Matrix n n ℂ)ᴴ
    QBar.PosSemidef ∧
      QBar.trace.re ≤ P ∧
      (∀ Q : Matrix n n ℂ, Q.PosSemidef → Q.trace.re ≤ P →
        covQuadraticSurrogate aQ BQ cQ Q ≤ covQuadraticSurrogate aQ BQ cQ QBar) ∧
      (∀ Q : Matrix n n ℂ, Q.PosSemidef → Q.trace.re ≤ P →
        covQuadraticSurrogate aQ BQ cQ Q = covQuadraticSurrogate aQ BQ cQ QBar →
          Q = QBar) := by
  dsimp only
  let dBar := waterFillingDiag aQ ΛB uStar
  have hU_mul : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
    rw [← star_eq_conjTranspose, ← Unitary.coe_star, Unitary.coe_mul_star_self]
  have hconj_eq : ∀ Q : Matrix n n ℂ,
      Q = (U : Matrix n n ℂ) * ((U : Matrix n n ℂ)ᴴ * Q * (U : Matrix n n ℂ)) *
        (U : Matrix n n ℂ)ᴴ := fun Q ↦ by
    calc
      Q = 1 * Q * 1 := by simp
      _ = ((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ) * Q *
            ((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ) := by rw [hU_mul]
      _ = (U : Matrix n n ℂ) * ((U : Matrix n n ℂ)ᴴ * Q * (U : Matrix n n ℂ)) *
            (U : Matrix n n ℂ)ᴴ := by simp only [mul_assoc]
  refine ⟨(posSemidef_unitary_conj_iff U _).mpr (posSemidef_waterFillingMatrix aQ ΛB uStar),
    ?_, ?_, ?_⟩
  · rw [trace_unitary_conj, trace_re_waterFillingMatrix]
    exact hu_le
  · intro Q hQ hQ_tr
    let X := (U : Matrix n n ℂ)ᴴ * Q * (U : Matrix n n ℂ)
    have hQ_eq : Q = (U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ := hconj_eq Q
    have hX_psd : X.PosSemidef := by
      rw [← posSemidef_unitary_conj_iff U X, ← hQ_eq]
      exact hQ
    have hX_tr : X.trace.re ≤ P := by
      rw [← trace_unitary_conj U X, ← hQ_eq]
      exact hQ_tr
    obtain ⟨_, hX_diag_real, hX_diag_tr⟩ := posSemidef_diagonal_diag_of_posSemidef hX_psd
    let d : n → ℝ := fun i ↦ (X i i).re
    have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ (hX_diag_real i).1
    have hdiag_eq : diagonal (fun i ↦ X i i) = diagonal (fun i ↦ (d i : ℂ)) := by
      congr 1
      ext i
      exact (hX_diag_real i).2
    have hd_sum : (∑ i : n, d i) ≤ P := by
      have htr_d : (diagonal (fun i ↦ X i i)).trace.re = ∑ i : n, d i := by
        simp [d, Matrix.trace, Complex.re_sum]
      linarith [congrArg Complex.re hX_diag_tr]
    rw [hQ_eq, covQuadraticSurrogate_unitary_conj_eq_of_spectral aQ hspec cQ X,
      covQuadraticSurrogate_unitary_conj_eq_of_spectral aQ hspec cQ
        (waterFillingMatrix aQ ΛB uStar)]
    calc
      covEigenSurrogate aQ ΛB cQ X
        ≤ covEigenSurrogate aQ ΛB cQ (diagonal (fun i ↦ X i i)) :=
          covEigenSurrogate_le_diagonal (le_of_lt haQ) ΛB cQ X
      _ = covDiagObjective aQ ΛB cQ d := by
          rw [hdiag_eq, covEigenSurrogate_diagonal_ofReal]
      _ ≤ covDiagObjective aQ ΛB cQ dBar :=
          covDiagObjective_le_waterFillingDiag haQ ΛB cQ P hu_nonneg hu_comp hd_nonneg hd_sum
      _ = covEigenSurrogate aQ ΛB cQ (waterFillingMatrix aQ ΛB uStar) := by
          rw [← covEigenSurrogate_diagonal_ofReal]
          rfl
  · intro Q hQ hQ_tr hEq
    let X := (U : Matrix n n ℂ)ᴴ * Q * (U : Matrix n n ℂ)
    have hQ_eq : Q = (U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ := hconj_eq Q
    have hX_psd : X.PosSemidef := by
      rw [← posSemidef_unitary_conj_iff U X, ← hQ_eq]
      exact hQ
    have hX_tr : X.trace.re ≤ P := by
      rw [← trace_unitary_conj U X, ← hQ_eq]
      exact hQ_tr
    obtain ⟨_, hX_diag_real, hX_diag_tr⟩ := posSemidef_diagonal_diag_of_posSemidef hX_psd
    let d : n → ℝ := fun i ↦ (X i i).re
    have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ (hX_diag_real i).1
    have hdiag_eq : diagonal (fun i ↦ X i i) = diagonal (fun i ↦ (d i : ℂ)) := by
      congr 1
      ext i
      exact (hX_diag_real i).2
    have hd_sum : (∑ i : n, d i) ≤ P := by
      have htr_d : (diagonal (fun i ↦ X i i)).trace.re = ∑ i : n, d i := by
        simp [d, Matrix.trace, Complex.re_sum]
      linarith [congrArg Complex.re hX_diag_tr]
    have hEq' :
        covEigenSurrogate aQ ΛB cQ X =
          covEigenSurrogate aQ ΛB cQ (waterFillingMatrix aQ ΛB uStar) := by
      have h1 := hEq
      rw [hQ_eq, covQuadraticSurrogate_unitary_conj_eq_of_spectral aQ hspec cQ X,
        covQuadraticSurrogate_unitary_conj_eq_of_spectral aQ hspec cQ
          (waterFillingMatrix aQ ΛB uStar)] at h1
      exact h1
    have hle1 : covEigenSurrogate aQ ΛB cQ X ≤
        covEigenSurrogate aQ ΛB cQ (diagonal (fun i ↦ X i i)) :=
      covEigenSurrogate_le_diagonal (le_of_lt haQ) ΛB cQ X
    have hle2 : covDiagObjective aQ ΛB cQ d - covDiagObjective aQ ΛB cQ dBar ≤
        aQ * ∑ i : n, (d i - dBar i) ^ 2 :=
      covDiagObjective_sub_waterFillingDiag_le haQ ΛB cQ P hu_nonneg hu_comp hd_nonneg hd_sum
    have hdiag_val :
        covEigenSurrogate aQ ΛB cQ (diagonal (fun i ↦ X i i)) = covDiagObjective aQ ΛB cQ d := by
      rw [hdiag_eq, covEigenSurrogate_diagonal_ofReal]
    have hw_val :
        covEigenSurrogate aQ ΛB cQ (waterFillingMatrix aQ ΛB uStar) =
          covDiagObjective aQ ΛB cQ dBar :=
      covEigenSurrogate_diagonal_ofReal aQ ΛB cQ dBar
    have hsq_nonneg : 0 ≤ ∑ i : n, (d i - dBar i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hsq_zero : (∑ i : n, (d i - dBar i) ^ 2) = 0 := by
      by_contra hne
      have hpos : 0 < ∑ i : n, (d i - dBar i) ^ 2 :=
        lt_of_le_of_ne hsq_nonneg (Ne.symm hne)
      have hneg : aQ * (∑ i : n, (d i - dBar i) ^ 2) < 0 :=
        mul_neg_of_neg_of_pos haQ hpos
      linarith
    have hd_eq : ∀ i : n, d i = dBar i := by
      intro i
      have hi0 : (d i - dBar i) ^ 2 = 0 :=
        le_antisymm
          ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (d j - dBar j)) (Finset.mem_univ i)).trans
            (le_of_eq hsq_zero))
          (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp hi0]
    have hX_eq : X = waterFillingMatrix aQ ΛB uStar := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hxi : X i i = ((d i : ℝ) : ℂ) := (hX_diag_real i).2
        rw [hxi, hd_eq i]
        simp [waterFillingMatrix, dBar]
      · have hzero_ij : X i j = 0 := by
          by_contra hne_ij
          have hlt :=
            covEigenSurrogate_lt_diagonal_of_offDiag_ne_zero haQ ΛB cQ hij hne_ij
          have : covDiagObjective aQ ΛB cQ d = covDiagObjective aQ ΛB cQ dBar := by
            congr 1
            ext k
            exact hd_eq k
          linarith
        rw [hzero_ij, waterFillingMatrix, diagonal_apply_ne _ hij]
    rw [hQ_eq, hX_eq]

/-- Full matrix global optimality and uniqueness for Problem (18) given
any KKT water-filling multiplier `u* ≥ 0`: `Q̄^t = optCovarianceMatrix aQ hBQ u*` is positive
semidefinite, satisfies `Re Tr(Q̄^t) ≤ P`, and uniquely maximizes `covQuadraticSurrogate aQ BQ cQ`
over all `Q.PosSemidef` with `Re Tr(Q) ≤ P`. -/
theorem optCovarianceMatrix_is_unique_maximizer [Fintype n] [DecidableEq n]
    {aQ : ℝ} (haQ : aQ < 0) {BQ : Matrix n n ℂ} (hBQ : BQ.IsHermitian) (cQ P : ℝ)
    {uStar : ℝ} (hu_nonneg : 0 ≤ uStar)
    (hu_le : (∑ i : n, waterFillingDiag aQ hBQ.eigenvalues uStar i) ≤ P)
    (hu_comp : uStar * ((∑ i : n, waterFillingDiag aQ hBQ.eigenvalues uStar i) - P) = 0) :
    (optCovarianceMatrix aQ hBQ uStar).PosSemidef ∧
      (optCovarianceMatrix aQ hBQ uStar).trace.re ≤ P ∧
      (∀ Q : Matrix n n ℂ, Q.PosSemidef → Q.trace.re ≤ P →
        covQuadraticSurrogate aQ BQ cQ Q ≤
          covQuadraticSurrogate aQ BQ cQ (optCovarianceMatrix aQ hBQ uStar)) ∧
      (∀ Q : Matrix n n ℂ, Q.PosSemidef → Q.trace.re ≤ P →
        covQuadraticSurrogate aQ BQ cQ Q =
          covQuadraticSurrogate aQ BQ cQ (optCovarianceMatrix aQ hBQ uStar) →
          Q = optCovarianceMatrix aQ hBQ uStar) := by
  have hspec : BQ =
      (hBQ.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun i ↦ (hBQ.eigenvalues i : ℂ)) *
        (hBQ.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    have hst := hBQ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at hst
    exact hst
  exact spectral_waterFilling_is_unique_maximizer haQ hspec cQ P hu_nonneg hu_le hu_comp

/-- Eigenbasis invariance of Proposition 1 (eq. (19)): any unitary diagonalization
`BQ = U * diagonal ΛB * Uᴴ` with a KKT multiplier `u₁ ≥ 0` produces the exact same optimal
covariance matrix as `optCovarianceMatrix aQ hBQ u₂` for any KKT multiplier `u₂ ≥ 0`. -/
theorem optCovarianceMatrix_eq_of_spectral [Fintype n] [DecidableEq n]
    {aQ : ℝ} (haQ : aQ < 0) {BQ : Matrix n n ℂ} (hBQ : BQ.IsHermitian)
    {U : Matrix.unitaryGroup n ℂ} {ΛB : n → ℝ}
    (hspec : BQ = (U : Matrix n n ℂ) * diagonal (fun i ↦ (ΛB i : ℂ)) * (U : Matrix n n ℂ)ᴴ)
    {P u₁ u₂ : ℝ} (hu₁_nonneg : 0 ≤ u₁)
    (hu₁_le : (∑ i : n, waterFillingDiag aQ ΛB u₁ i) ≤ P)
    (hu₁_comp : u₁ * ((∑ i : n, waterFillingDiag aQ ΛB u₁ i) - P) = 0)
    (hu₂_nonneg : 0 ≤ u₂)
    (hu₂_le : (∑ i : n, waterFillingDiag aQ hBQ.eigenvalues u₂ i) ≤ P)
    (hu₂_comp : u₂ * ((∑ i : n, waterFillingDiag aQ hBQ.eigenvalues u₂ i) - P) = 0) :
    (U : Matrix n n ℂ) * waterFillingMatrix aQ ΛB u₁ * (U : Matrix n n ℂ)ᴴ =
      optCovarianceMatrix aQ hBQ u₂ := by
  obtain ⟨hpsd₁, htr₁, hmax₁, _⟩ :=
    spectral_waterFilling_is_unique_maximizer haQ hspec 0 P hu₁_nonneg hu₁_le hu₁_comp
  obtain ⟨hpsd₂, htr₂, hmax₂, huniq₂⟩ :=
    optCovarianceMatrix_is_unique_maximizer haQ hBQ 0 P hu₂_nonneg hu₂_le hu₂_comp
  have hle1 : covQuadraticSurrogate aQ BQ 0
      ((U : Matrix n n ℂ) * waterFillingMatrix aQ ΛB u₁ * (U : Matrix n n ℂ)ᴴ) ≤
      covQuadraticSurrogate aQ BQ 0 (optCovarianceMatrix aQ hBQ u₂) :=
    hmax₂ _ hpsd₁ htr₁
  have hle2 : covQuadraticSurrogate aQ BQ 0 (optCovarianceMatrix aQ hBQ u₂) ≤
      covQuadraticSurrogate aQ BQ 0
        ((U : Matrix n n ℂ) * waterFillingMatrix aQ ΛB u₁ * (U : Matrix n n ℂ)ᴴ) :=
    hmax₁ _ hpsd₂ htr₂
  exact huniq₂ _ hpsd₁ htr₁ (le_antisymm hle1 hle2)

/-- Proposition 1 (Section III-B, lines 243–254, , eq. (19) ) in the
active power-budget regime `P ≤ ∑ i, waterFillingDiag aQ hBQ.eigenvalues 0 i`: there exists an
auxiliary multiplier `u* ≥ 0` such that `Tr(Λ̄_Q^t) = P`, and `Q̄^t = U_B^t Λ̄_Q^t (U_B^t)^H` is
the unique global optimal solution of Problem (18). -/
theorem proposition_1_optCovarianceMatrix [Fintype n] [DecidableEq n]
    {aQ : ℝ} (haQ : aQ < 0) {BQ : Matrix n n ℂ} (hBQ : BQ.IsHermitian) (cQ : ℝ)
    {P : ℝ} (hP_nonneg : 0 ≤ P)
    (hP_active : P ≤ ∑ i : n, waterFillingDiag aQ hBQ.eigenvalues 0 i) :
    ∃ uStar : ℝ, 0 ≤ uStar ∧
      (waterFillingMatrix aQ hBQ.eigenvalues uStar).trace.re = P ∧
      (optCovarianceMatrix aQ hBQ uStar).PosSemidef ∧
      (optCovarianceMatrix aQ hBQ uStar).trace.re = P ∧
      (∀ Q : Matrix n n ℂ, Q.PosSemidef → Q.trace.re ≤ P →
        covQuadraticSurrogate aQ BQ cQ Q ≤
          covQuadraticSurrogate aQ BQ cQ (optCovarianceMatrix aQ hBQ uStar)) ∧
      (∀ Q : Matrix n n ℂ, Q.PosSemidef → Q.trace.re ≤ P →
        covQuadraticSurrogate aQ BQ cQ Q =
          covQuadraticSurrogate aQ BQ cQ (optCovarianceMatrix aQ hBQ uStar) →
          Q = optCovarianceMatrix aQ hBQ uStar) := by
  obtain ⟨uStar, hu0, huEq⟩ :=
    exists_waterFilling_multiplier_eq_power haQ hBQ.eigenvalues hP_nonneg hP_active
  have hcomp : uStar * ((∑ i : n, waterFillingDiag aQ hBQ.eigenvalues uStar i) - P) = 0 := by
    rw [huEq, sub_self, mul_zero]
  obtain ⟨hpsd, _, hmax, huniq⟩ :=
    optCovarianceMatrix_is_unique_maximizer haQ hBQ cQ P hu0 (le_of_eq huEq) hcomp
  refine ⟨uStar, hu0, ?_, hpsd, ?_, hmax, huniq⟩
  · rw [trace_re_waterFillingMatrix]
    exact huEq
  · rw [trace_re_optCovarianceMatrix]
    exact huEq

/-- Unconditional Proposition 1 & Appendix eq. (31) KKT theorem: for any `aQ < 0`, Hermitian
`BQ`, and power budget `P ≥ 0`, there exists `u* ≥ 0` satisfying the KKT conditions
`Tr(Λ̄_Q^t) ≤ P` and `u* (Tr(Λ̄_Q^t) - P) = 0` such that `Q̄^t = U_B^t Λ̄_Q^t (U_B^t)^H` is the
unique global optimal solution of Problem (18). -/
theorem proposition_1_optCovarianceMatrix_kkt [Fintype n] [DecidableEq n]
    {aQ : ℝ} (haQ : aQ < 0) {BQ : Matrix n n ℂ} (hBQ : BQ.IsHermitian) (cQ : ℝ)
    {P : ℝ} (hP_nonneg : 0 ≤ P) :
    ∃ uStar : ℝ, 0 ≤ uStar ∧
      (waterFillingMatrix aQ hBQ.eigenvalues uStar).trace.re ≤ P ∧
      uStar * ((waterFillingMatrix aQ hBQ.eigenvalues uStar).trace.re - P) = 0 ∧
      (optCovarianceMatrix aQ hBQ uStar).PosSemidef ∧
      (optCovarianceMatrix aQ hBQ uStar).trace.re ≤ P ∧
      (∀ Q : Matrix n n ℂ, Q.PosSemidef → Q.trace.re ≤ P →
        covQuadraticSurrogate aQ BQ cQ Q ≤
          covQuadraticSurrogate aQ BQ cQ (optCovarianceMatrix aQ hBQ uStar)) ∧
      (∀ Q : Matrix n n ℂ, Q.PosSemidef → Q.trace.re ≤ P →
        covQuadraticSurrogate aQ BQ cQ Q =
          covQuadraticSurrogate aQ BQ cQ (optCovarianceMatrix aQ hBQ uStar) →
          Q = optCovarianceMatrix aQ hBQ uStar) := by
  obtain ⟨uStar, hu0, huLe, huComp⟩ :=
    exists_waterFilling_kkt_multiplier haQ hBQ.eigenvalues hP_nonneg
  obtain ⟨hpsd, htrLe, hmax, huniq⟩ :=
    optCovarianceMatrix_is_unique_maximizer haQ hBQ cQ P hu0 huLe huComp
  refine ⟨uStar, hu0, ?_, ?_, hpsd, htrLe, hmax, huniq⟩
  · rw [trace_re_waterFillingMatrix]
    exact huLe
  · rw [trace_re_waterFillingMatrix]
    exact huComp

/-! ### Formalization Note: Inactive Power-Budget Counterexample for Proposition 1 -/

/-- When the unconstrained positive semidefinite optimum at `u = 0` has trace strictly less than
`P`, no non-negative multiplier `u* ≥ 0` can satisfy the equality `Tr(Λ̄_Q^t(u*)) = P` stated in
Proposition 1 (line 252), because `u ↦ Tr(Λ̄_Q^t(u))` is antitone on `[0, ∞)`. -/
theorem no_nonneg_multiplier_trace_eq_power_of_unconstrained_lt [Fintype n] [DecidableEq n]
    {aQ : ℝ} (haQ : aQ < 0) (ΛB : n → ℝ) {P : ℝ}
    (hP_gt : (∑ i : n, waterFillingDiag aQ ΛB 0 i) < P) :
    ¬ ∃ uStar : ℝ, 0 ≤ uStar ∧ (waterFillingMatrix aQ ΛB uStar).trace.re = P := by
  rintro ⟨uStar, hu0, huEq⟩
  rw [trace_re_waterFillingMatrix] at huEq
  have hle : (∑ i : n, waterFillingDiag aQ ΛB uStar i) ≤
      ∑ i : n, waterFillingDiag aQ ΛB 0 i :=
    antitone_sum_waterFillingDiag haQ ΛB hu0
  linarith

/-- Concrete 4-antenna (`Fin 4`, matching `N = 4` in Section V, line 370) Hermitian matrix
counterexample to the unconditional equality `Tr(Λ̄_Q^t) = P` with `u* ≥ 0` in Proposition 1
(line 252): taking the genuine eq. (12c) iteration `t = 0` with `ρ = 1 ∈ (0, 1]`, `τ = -1 < 0`,
initial surrogate `(0, 0, 0)`, iterate `Q^0 = 0`, positive semidefinite Hermitian gradient
`G = (1 / 2) • I_4`, and power budget `P = 2 > 0`, the resulting surrogate coefficients
`a_Q^0 = -1 < 0` and Hermitian `B_Q^0 = (1 / 2) • I_4` have unconstrained optimum trace
`∑ i, waterFillingDiag aQ hBQ.eigenvalues 0 i = 1 < 2 = P`, so no `u* ≥ 0` satisfies
`Tr(Λ̄_Q^0(u*)) = P` or `Tr(Q̄^0(u*)) = P`. -/
theorem counterexample_proposition_1_inactive_power :
    ∃ (ρ τ aQ P : ℝ) (BQ : Matrix (Fin 4) (Fin 4) ℂ) (hBQ : BQ.IsHermitian),
      0 < ρ ∧ ρ ≤ 1 ∧ τ < 0 ∧
      aQ = (1 - ρ) * 0 + ρ * τ ∧
      BQ = (1 - ρ) • (0 : Matrix (Fin 4) (Fin 4) ℂ) +
        ρ • (((1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) - (2 * τ) • 0) ∧
      aQ < 0 ∧ 0 < P ∧
      (∑ i : Fin 4, waterFillingDiag aQ hBQ.eigenvalues 0 i) = 1 ∧
      (¬ ∃ uStar : ℝ, 0 ≤ uStar ∧
        (waterFillingMatrix aQ hBQ.eigenvalues uStar).trace.re = P) ∧
      (¬ ∃ uStar : ℝ, 0 ≤ uStar ∧
        (optCovarianceMatrix aQ hBQ uStar).trace.re = P) := by
  let ρ : ℝ := 1
  let τ : ℝ := -1
  let aQ : ℝ := -1
  let P : ℝ := 2
  let BQ : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
  have hBQ : BQ.IsHermitian := by
    dsimp [BQ]
    exact isHermitian_one.smul (.all (1 / 2 : ℝ))
  have heig : ∀ i : Fin 4, hBQ.eigenvalues i = 1 / 2 := by
    intro i
    have hv := hBQ.mulVec_eigenvectorBasis i
    have hv_ne : (hBQ.eigenvectorBasis i : Fin 4 → ℂ) ≠ 0 := by
      intro h0
      have h1 := hBQ.eigenvectorBasis.orthonormal.1 i
      have hvec : hBQ.eigenvectorBasis i = 0 := by
        ext j
        exact congrFun h0 j
      rw [hvec, norm_zero] at h1
      norm_num at h1
    have hsmul : BQ *ᵥ (hBQ.eigenvectorBasis i : Fin 4 → ℂ) =
        (1 / 2 : ℝ) • (hBQ.eigenvectorBasis i : Fin 4 → ℂ) := by
      simp [BQ, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hsmul] at hv
    have hsub : ((1 / 2 : ℝ) - hBQ.eigenvalues i) •
        (hBQ.eigenvectorBasis i : Fin 4 → ℂ) = 0 := by
      rw [sub_smul, hv, sub_self]
    have hzero : (1 / 2 : ℝ) - hBQ.eigenvalues i = 0 :=
      (smul_eq_zero.mp hsub).resolve_right hv_ne
    linarith
  have hsum : (∑ i : Fin 4, waterFillingDiag aQ hBQ.eigenvalues 0 i) = 1 := by
    simp_rw [waterFillingDiag_def, heig]
    dsimp [aQ]
    norm_num
  have hno_wf : ¬ ∃ uStar : ℝ, 0 ≤ uStar ∧
      (waterFillingMatrix aQ hBQ.eigenvalues uStar).trace.re = P :=
    no_nonneg_multiplier_trace_eq_power_of_unconstrained_lt (by norm_num [aQ]) hBQ.eigenvalues
      (by dsimp [P]; linarith)
  have hno_opt : ¬ ∃ uStar : ℝ, 0 ≤ uStar ∧
      (optCovarianceMatrix aQ hBQ uStar).trace.re = P := by
    rintro ⟨uStar, hu0, huEq⟩
    rw [trace_re_optCovarianceMatrix, ← trace_re_waterFillingMatrix] at huEq
    exact hno_wf ⟨uStar, hu0, huEq⟩
  refine ⟨ρ, τ, aQ, P, BQ, hBQ, by norm_num [ρ], by norm_num [ρ], by norm_num [τ],
    by norm_num [ρ, τ, aQ], ?_, by norm_num [aQ], by norm_num [P], hsum, hno_wf, hno_opt⟩
  simp [ρ, BQ]

end

end Papers.arxiv_2308_06720
