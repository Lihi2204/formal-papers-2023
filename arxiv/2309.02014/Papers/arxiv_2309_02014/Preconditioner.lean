module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Frangella, Pratik Rathore, Shipu
   Zhao, Madeleine Udell, "PROMISE: Preconditioned Stochastic Optimization Methods by
   Incorporating Scalable Curvature Estimates", arXiv:2309.02014,
   https://arxiv.org/abs/2309.02014. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import Papers.arxiv_2309_02014.GLMModel
public import Papers.arxiv_2309_02014.NystromSketching

/-!
# Scalable Preconditioners: Woodbury Identities, Operation Counts, and Spectral Approximation

Woodbury inverse and matrix-vector product identities, arithmetic operation-count bounds
(`lemma:ssn_cost`, `lemma:nyssn_cost`, `lemma:sassn_cost`), and $\zeta$-spectral approximation
theory (`def:good_precond`) for Subsampled Newton (SSN), Nyström Subsampled Newton (NySSN), and
Sketch-and-Solve Subsampled Newton (SASSN) preconditioners, formalized from Zachary Frangella,
Pratik Rathore, Shipu Zhao, and Madeleine Udell, *PROMISE: Preconditioned Stochastic Optimization
Methods by Incorporating Scalable Curvature Estimates*, `arXiv:2309.02014` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2309_02014.inv_smul_posDef_real`,
  `Papers.arxiv_2309_02014.posDef_transpose_mul_self_add_smul_one`,
  `Papers.arxiv_2309_02014.posDef_self_mul_transpose_add_smul_one`: scalar-inverse identity and
  positive-definite regularized Gram and capacitance matrices.
* `Papers.arxiv_2309_02014.denseMulVecOpCount`,
  `Papers.arxiv_2309_02014.denseGramOpCount`,
  `Papers.arxiv_2309_02014.choleskyOpCount`,
  `Papers.arxiv_2309_02014.triSolveOpCount`,
  `Papers.arxiv_2309_02014.ssnBuildOpCount`,
  `Papers.arxiv_2309_02014.woodburyDenseApplyOpCount`,
  `Papers.arxiv_2309_02014.woodburySparseCoreOpCount`: arithmetic operation counts and upper
  bounds for Gram formation, Cholesky factorization, triangular solves, and Woodbury application.
* `Papers.arxiv_2309_02014.ssn_woodbury_inv`,
  `Papers.arxiv_2309_02014.ssn_woodbury_mulVec`,
  `Papers.arxiv_2309_02014.mulVecActiveMulCount`,
  `Papers.arxiv_2309_02014.ssn_row_sparse_mul_count_le`,
  `Papers.arxiv_2309_02014.ssn_cost_bounds`: SSN Woodbury formulas, row-sparse multiplication
  bounds, and full construction / dense-apply / sparse-apply complexity bounds (`lemma:ssn_cost`).
* `Papers.arxiv_2309_02014.nyssnPrecond`, `Papers.arxiv_2309_02014.isSymm_nyssnPrecond`,
  `Papers.arxiv_2309_02014.posDef_nyssnPrecond`,
  `Papers.arxiv_2309_02014.nyssn_woodbury_inv`,
  `Papers.arxiv_2309_02014.nyssn_woodbury_mulVec`,
  `Papers.arxiv_2309_02014.rank_le_of_transpose_mul_self_eq_one`,
  `Papers.arxiv_2309_02014.nyssnBuildOpCount`,
  `Papers.arxiv_2309_02014.nyssnApplyOpCount`,
  `Papers.arxiv_2309_02014.nyssn_cost_bounds`: factored NySSN preconditioner
  (`eq:nyssn_precond`), Woodbury inverse formulas, rank bound `r ≤ p`, and construction / apply
  complexity bounds (`lemma:nyssn_cost`).
* `Papers.arxiv_2309_02014.sassnPrecond`, `Papers.arxiv_2309_02014.isSymm_sassnPrecond`,
  `Papers.arxiv_2309_02014.posDef_sassnPrecond`,
  `Papers.arxiv_2309_02014.sassn_woodbury_inv`,
  `Papers.arxiv_2309_02014.sassn_woodbury_mulVec`,
  `Papers.arxiv_2309_02014.sassn_row_sparse_mul_count_le`,
  `Papers.arxiv_2309_02014.sassnBuildOpCount`,
  `Papers.arxiv_2309_02014.sassn_cost_bounds`: SASSN preconditioner
  (`eq:sassn_preconditioner`), Woodbury inverse formulas, SASSN-R row-sparse multiplication
  bounds, and construction / dense-apply / sparse-apply complexity bounds (`lemma:sassn_cost`).
* `Papers.arxiv_2309_02014.IsSpectralApprox`,
  `Papers.arxiv_2309_02014.IsSpectralApprox.posDef`,
  `Papers.arxiv_2309_02014.IsSpectralApprox.precond_loewner_bounds`,
  `Papers.arxiv_2309_02014.IsSpectralApprox.spectralCond_precond_le`,
  `Papers.arxiv_2309_02014.IsSpectralApprox.inv_bounds`,
  `Papers.arxiv_2309_02014.isSpectralApprox_shift_down`: $\zeta$-spectral approximation
  (`def:good_precond`), preconditioned condition number and Loewner inverse bounds, and
  regularization shift-down.
* `Papers.arxiv_2309_02014.exists_promise_preconditioner_witness_fin_two`: concrete `Fin 2`
  non-vacuity witness jointly verifying GLM Hessian positivity, SSN/NySSN/SASSN Woodbury inverses
  and operation-count bounds, Nyström Loewner domination, $\zeta$-spectral approximation
  shift-down, and preconditioned spectral condition number bounds.

## Source correspondence

Formalized from the compiled (`\preprintfalse`) JMLR revision of `arXiv:2309.02014`
(dated `2023-09-05`; distinct from the longer preprint `arXiv:2309.02014v2` cited in
`main.tex:131`):

* `preconditioners.tex` (compiled): `\label{lemma:ssn_cost}`
  (lines 161–172), `\label{eq:nyssn_precond}` (line 352), `\label{lemma:nyssn_cost}`
  (lines 362–365), `\label{eq:sassn_preconditioner}` (line 522), `\label{lemma:sassn_cost}`
  (lines 537–540), `\label{def:good_precond}` (line 660).
* `proofs_appendix.tex` (`\ifpreprint`-only proofs in Appendix A,
  disabled under `\preprintfalse`): regularization shift-down in the proofs of
  `\label{proposition:SSNPrecond}` and `\label{proposition:NysSSNPrecond}` (lines 170–179
  and 223–235).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2309_02014

/-! ### 1. Woodbury Inverse Identities and Row-Sparse Multiplication Bounds -/

section Woodbury

variable {n p b r : ℕ}

/-- Scalar-inverse identity `(c • P)⁻¹ = c⁻¹ • P⁻¹` for a real positive-definite matrix `P`
and `0 < c`. -/
theorem inv_smul_posDef_real {d : Type*} [Fintype d] [DecidableEq d]
    {P : Matrix d d ℝ} (hP : P.PosDef) {c : ℝ} (hc : 0 < c) : (c • P)⁻¹ = c⁻¹ • P⁻¹ := by
  apply inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  exact mul_nonsing_inv P ((isUnit_iff_isUnit_det P).mp hP.isUnit)

/-- Positive definiteness of a regularized Gram matrix `Xᵀ * X + ρ • 1` for `0 < ρ`. -/
theorem posDef_transpose_mul_self_add_smul_one (X : Matrix (Fin b) (Fin p) ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) : (Xᵀ * X + ρ • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef := by
  rw [add_comm]
  have hpsd : (Xᵀ * X).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
  exact ((PosDef.one (n := Fin p) (R := ℝ)).smul hρ).add_posSemidef hpsd

/-- Positive definiteness of the dual capacitance matrix `X * Xᵀ + ρ • 1` for `0 < ρ`. -/
theorem posDef_self_mul_transpose_add_smul_one (X : Matrix (Fin b) (Fin p) ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) : (X * Xᵀ + ρ • (1 : Matrix (Fin b) (Fin b) ℝ)).PosDef := by
  simpa only [transpose_transpose] using posDef_transpose_mul_self_add_smul_one Xᵀ hρ

/-- **SSN Woodbury inverse identity** (`lemma:ssn_cost`): for any `X : Matrix (Fin b) (Fin p) ℝ`
and `0 < ρ`, `(Xᵀ * X + ρ • 1)⁻¹ = ρ⁻¹ • (1 - Xᵀ * (X * Xᵀ + ρ • 1)⁻¹ * X)`. -/
theorem ssn_woodbury_inv (X : Matrix (Fin b) (Fin p) ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (Xᵀ * X + ρ • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ =
      ρ⁻¹ • (1 - Xᵀ * (X * Xᵀ + ρ • (1 : Matrix (Fin b) (Fin b) ℝ))⁻¹ * X) := by
  have hD : (ρ • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
    (PosDef.one (n := Fin p) (R := ℝ)).smul hρ
  have hDinv : (ρ • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ = ρ⁻¹ • 1 := by
    simpa using inv_smul_posDef_real (PosDef.one (n := Fin p) (R := ℝ)) hρ
  have hW := hD.woodbury_inv_one Xᵀ
  rw [transpose_transpose, add_comm (ρ • 1) (Xᵀ * X), hDinv] at hW
  have hcap :
      (1 : Matrix (Fin b) (Fin b) ℝ) + X * (ρ⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) * Xᵀ =
        ρ⁻¹ • (X * Xᵀ + ρ • 1) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_add, smul_smul,
      inv_mul_cancel₀ hρ.ne', one_smul, add_comm]
  have hcap_inv :
      (ρ⁻¹ • (X * Xᵀ + ρ • (1 : Matrix (Fin b) (Fin b) ℝ)))⁻¹ =
        ρ • (X * Xᵀ + ρ • 1)⁻¹ := by
    simpa [inv_inv] using
      inv_smul_posDef_real (posDef_self_mul_transpose_add_smul_one X hρ) (inv_pos.mpr hρ)
  rw [hW, hcap, hcap_inv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]
  congr 2; rw [mul_inv_cancel₀ hρ.ne', mul_one]

/-- **SSN Woodbury matrix-vector product formula** (`lemma:ssn_cost`, `alg:ssn_dir`). -/
theorem ssn_woodbury_mulVec (X : Matrix (Fin b) (Fin p) ℝ) {ρ : ℝ} (hρ : 0 < ρ) (v : Fin p → ℝ) :
    (Xᵀ * X + ρ • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ *ᵥ v =
      ρ⁻¹ • (v - Xᵀ *ᵥ ((X * Xᵀ + ρ • (1 : Matrix (Fin b) (Fin b) ℝ))⁻¹ *ᵥ (X *ᵥ v))) := by
  rw [ssn_woodbury_inv X hρ, smul_mulVec, sub_mulVec, one_mulVec, mulVec_mulVec, mulVec_mulVec]

/-- Number of nonzero coordinate multiplications `#{k : Fin p | M j k * v k ≠ 0}` across all
rows. -/
def mulVecActiveMulCount (M : Matrix (Fin b) (Fin p) ℝ) (v : Fin p → ℝ) : ℕ :=
  ∑ j : Fin b, (Finset.univ.filter fun k : Fin p ↦ M j k * v k ≠ 0).card

theorem mulVecActiveMulCount_def (M : Matrix (Fin b) (Fin p) ℝ) (v : Fin p → ℝ) :
    mulVecActiveMulCount M v =
      ∑ j : Fin b, (Finset.univ.filter fun k : Fin p ↦ M j k * v k ≠ 0).card := rfl

@[simp]
theorem mulVecActiveMulCount_zero_left (v : Fin p → ℝ) :
    mulVecActiveMulCount (0 : Matrix (Fin b) (Fin p) ℝ) v = 0 := by
  simp [mulVecActiveMulCount_def]

@[simp]
theorem mulVecActiveMulCount_zero_right (M : Matrix (Fin b) (Fin p) ℝ) :
    mulVecActiveMulCount M 0 = 0 := by
  simp [mulVecActiveMulCount_def]

private lemma row_mul_count_le_of_row_support {m q s : ℕ} (M : Matrix (Fin m) (Fin q) ℝ)
    (hM : ∀ i : Fin m, (Finset.univ.filter fun k : Fin q ↦ M i k ≠ 0).card ≤ s)
    (v : Fin q → ℝ) (u : Fin m → ℝ) :
    mulVecActiveMulCount M v ≤ m * s ∧
      (∑ i : Fin m, (Finset.univ.filter fun k : Fin q ↦ u i * M i k ≠ 0).card) ≤ m * s := by
  refine ⟨?_, ?_⟩
  · calc mulVecActiveMulCount M v
        ≤ ∑ i : Fin m, (Finset.univ.filter fun k : Fin q ↦ M i k ≠ 0).card :=
          Finset.sum_le_sum fun i _ ↦ Finset.card_le_card fun k hk ↦ by
            rw [Finset.mem_filter] at hk ⊢
            exact ⟨Finset.mem_univ k, fun h0 ↦ hk.2 (by simp [h0])⟩
      _ ≤ ∑ _i : Fin m, s := Finset.sum_le_sum fun i _ ↦ hM i
      _ = m * s := by simp
  · calc (∑ i : Fin m, (Finset.univ.filter fun k : Fin q ↦ u i * M i k ≠ 0).card)
        ≤ ∑ i : Fin m, (Finset.univ.filter fun k : Fin q ↦ M i k ≠ 0).card :=
          Finset.sum_le_sum fun i _ ↦ Finset.card_le_card fun k hk ↦ by
            rw [Finset.mem_filter] at hk ⊢
            exact ⟨Finset.mem_univ k, fun h0 ↦ hk.2 (by simp [h0])⟩
      _ ≤ ∑ _i : Fin m, s := Finset.sum_le_sum fun i _ ↦ hM i
      _ = m * s := by simp

/-- Exact sparse dot-product evaluation on the support of row `j`. -/
theorem mulVec_apply_eq_sum_row_support (M : Matrix (Fin b) (Fin p) ℝ) (v : Fin p → ℝ)
    (j : Fin b) :
    (M *ᵥ v) j = ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ M j k ≠ 0), M j k * v k := by
  rw [mulVec, dotProduct, Finset.sum_filter]
  exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : M j k = 0 <;> simp [hk]

/-- Exact sparse transpose matrix-vector evaluation: `Mᵀ *ᵥ u = ∑ j, u j • M j`. -/
theorem transpose_mulVec_eq_sum_smul_row (M : Matrix (Fin b) (Fin p) ℝ) (u : Fin b → ℝ) :
    Mᵀ *ᵥ u = ∑ j : Fin b, u j • M j := by
  ext k; simp [mulVec, dotProduct, transpose_apply, mul_comm]

/-- Left diagonal scaling `diagonal d * A.submatrix B id` preserves `s`-row-sparsity. -/
theorem row_support_diagonal_mul_submatrix_le {A : Matrix (Fin n) (Fin p) ℝ} {s : ℕ}
    (hs : ∀ i : Fin n, (Finset.univ.filter fun k : Fin p ↦ A i k ≠ 0).card ≤ s)
    (d : Fin b → ℝ) (B : Fin b → Fin n) (j : Fin b) :
    (Finset.univ.filter fun k : Fin p ↦ (diagonal d * A.submatrix B id) j k ≠ 0).card ≤
      s := by
  refine (Finset.card_le_card fun k hk ↦ ?_).trans (hs (B j))
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨Finset.mem_univ k, fun h0 ↦ hk.2 (by simp [diagonal_mul, h0])⟩

/-- **SSN row-sparse multiplication bound** (`lemma:ssn_cost`). -/
theorem ssn_row_sparse_mul_count_le {A : Matrix (Fin n) (Fin p) ℝ} {s : ℕ}
    (hs : ∀ i : Fin n, (Finset.univ.filter fun k : Fin p ↦ A i k ≠ 0).card ≤ s)
    (c : ℝ) (d : Fin b → ℝ) (B : Fin b → Fin n) (v : Fin p → ℝ) (u : Fin b → ℝ) :
    let X : Matrix (Fin b) (Fin p) ℝ := c • (diagonal d * A.submatrix B id)
    mulVecActiveMulCount X v ≤ b * s ∧
      (∑ j : Fin b, (Finset.univ.filter fun k : Fin p ↦ u j * X j k ≠ 0).card) ≤ b * s := by
  intro X; refine row_mul_count_le_of_row_support X (fun j ↦ ?_) v u
  refine (Finset.card_le_card fun k hk ↦ ?_).trans
    (row_support_diagonal_mul_submatrix_le hs d B j)
  rw [Finset.mem_filter] at hk ⊢; exact ⟨Finset.mem_univ k, fun h0 ↦ hk.2 (by simp [X, h0])⟩

/-- Factored NySSN preconditioner `U * diagonal Λ * Uᵀ + ρ • 1` (`eq:nyssn_precond`). -/
def nyssnPrecond (U : Matrix (Fin p) (Fin r) ℝ) (Λ : Fin r → ℝ) (ρ : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  U * diagonal Λ * Uᵀ + ρ • 1

theorem nyssnPrecond_def (U : Matrix (Fin p) (Fin r) ℝ) (Λ : Fin r → ℝ) (ρ : ℝ) :
    nyssnPrecond U Λ ρ = U * diagonal Λ * Uᵀ + ρ • 1 := rfl

@[simp]
theorem nyssnPrecond_zero_eigs (U : Matrix (Fin p) (Fin r) ℝ) (ρ : ℝ) :
    nyssnPrecond U 0 ρ = ρ • 1 := by
  simp [nyssnPrecond_def]

/-- Symmetry of `nyssnPrecond`. -/
theorem isSymm_nyssnPrecond (U : Matrix (Fin p) (Fin r) ℝ) (Λ : Fin r → ℝ) (ρ : ℝ) :
    (nyssnPrecond U Λ ρ).IsSymm := by
  rw [nyssnPrecond_def, IsSymm, transpose_add, transpose_smul, transpose_one, transpose_mul,
    transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

/-- Positive definiteness of `nyssnPrecond U Λ ρ` for `0 ≤ Λ j` and `0 < ρ`. -/
theorem posDef_nyssnPrecond (U : Matrix (Fin p) (Fin r) ℝ) {Λ : Fin r → ℝ} {ρ : ℝ}
    (hΛ : ∀ j : Fin r, 0 ≤ Λ j) (hρ : 0 < ρ) : (nyssnPrecond U Λ ρ).PosDef := by
  rw [nyssnPrecond_def, add_comm]
  have hpsd : (U * diagonal Λ * Uᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (PosSemidef.diagonal hΛ).mul_mul_conjTranspose_same U
  exact ((PosDef.one (n := Fin p) (R := ℝ)).smul hρ).add_posSemidef hpsd

/-- **NySSN Woodbury inverse identity** (`lemma:nyssn_cost`, display line 359). -/
theorem nyssn_woodbury_inv {U : Matrix (Fin p) (Fin r) ℝ} {Λ : Fin r → ℝ} {ρ : ℝ}
    (hU : Uᵀ * U = 1) (hΛ : ∀ j : Fin r, 0 ≤ Λ j) (hρ : 0 < ρ) :
    (nyssnPrecond U Λ ρ)⁻¹ = U * diagonal (fun j : Fin r ↦ (Λ j + ρ)⁻¹) * Uᵀ +
      ρ⁻¹ • ((1 : Matrix (Fin p) (Fin p) ℝ) - U * Uᵀ) := by
  apply inv_eq_right_inv
  have hUU_diag : ∀ d₁ d₂ : Fin r → ℝ,
      (U * diagonal d₁ * Uᵀ) * (U * diagonal d₂ * Uᵀ) = U * diagonal (d₁ * d₂) * Uᵀ := by
    intro d₁ d₂
    calc (U * diagonal d₁ * Uᵀ) * (U * diagonal d₂ * Uᵀ)
        = U * diagonal d₁ * (Uᵀ * U) * diagonal d₂ * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal d₁ * diagonal d₂) * Uᵀ := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (d₁ * d₂) * Uᵀ := by rw [diagonal_mul_diagonal]; rfl
  have hUU_sub : ∀ d : Fin r → ℝ,
      (U * diagonal d * Uᵀ) * ((1 : Matrix (Fin p) (Fin p) ℝ) - U * Uᵀ) = 0 := fun d ↦ by
    rw [Matrix.mul_sub, Matrix.mul_one]
    have h1 : (U * diagonal d * Uᵀ) * (U * Uᵀ) = U * diagonal d * (Uᵀ * U) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [h1, hU, Matrix.mul_one, sub_self]
  rw [nyssnPrecond_def, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hUU_diag,
    Matrix.mul_smul, hUU_sub, smul_zero, add_zero, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  have hcomb : U * diagonal (Λ * fun j ↦ (Λ j + ρ)⁻¹) * Uᵀ +
      ρ • (U * diagonal (fun j ↦ (Λ j + ρ)⁻¹) * Uᵀ) = U * Uᵀ := by
    have hsm : ρ • (U * diagonal (fun j ↦ (Λ j + ρ)⁻¹) * Uᵀ) =
        U * diagonal (fun j ↦ ρ * (Λ j + ρ)⁻¹) * Uᵀ := by
      have hd : ρ • diagonal (fun j : Fin r ↦ (Λ j + ρ)⁻¹) =
          diagonal (fun j : Fin r ↦ ρ * (Λ j + ρ)⁻¹) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [← hd, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsm, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
    have hdiag1 :
        (fun i : Fin r ↦ (Λ * fun j ↦ (Λ j + ρ)⁻¹) i + ρ * (Λ i + ρ)⁻¹) =
          fun _ ↦ 1 := by
      ext j; simp only [Pi.mul_apply]
      rw [← add_mul, mul_inv_cancel₀ (add_pos_of_nonneg_of_pos (hΛ j) hρ).ne']
    rw [hdiag1, diagonal_one, Matrix.mul_one]
  rw [← add_assoc, hcomb, add_sub_cancel]

/-- **NySSN Woodbury matrix-vector product formula** (`lemma:nyssn_cost`; `\ifpreprint`-only
`alg:nyssn_dir` in `preconditioners.tex:460–491`). -/
theorem nyssn_woodbury_mulVec {U : Matrix (Fin p) (Fin r) ℝ} {Λ : Fin r → ℝ} {ρ : ℝ}
    (hU : Uᵀ * U = 1) (hΛ : ∀ j : Fin r, 0 ≤ Λ j) (hρ : 0 < ρ) (v : Fin p → ℝ) :
    (nyssnPrecond U Λ ρ)⁻¹ *ᵥ v =
      U *ᵥ (diagonal (fun j : Fin r ↦ (Λ j + ρ)⁻¹) *ᵥ (Uᵀ *ᵥ v)) +
        ρ⁻¹ • (v - U *ᵥ (Uᵀ *ᵥ v)) := by
  rw [nyssn_woodbury_inv hU hΛ hρ, add_mulVec, smul_mulVec, sub_mulVec, one_mulVec,
    mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]

/-- Sketch-and-Solve Subsampled Newton (SASSN) preconditioner (`eq:sassn_preconditioner`). -/
def sassnPrecond (R : Matrix (Fin b) (Fin p) ℝ) (Ω : Matrix (Fin r) (Fin b) ℝ) (ρ : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Rᵀ * Ωᵀ * Ω * R + ρ • 1

theorem sassnPrecond_def (R : Matrix (Fin b) (Fin p) ℝ) (Ω : Matrix (Fin r) (Fin b) ℝ) (ρ : ℝ) :
    sassnPrecond R Ω ρ = Rᵀ * Ωᵀ * Ω * R + ρ • 1 := rfl

@[simp]
theorem sassnPrecond_zero_sketch (R : Matrix (Fin b) (Fin p) ℝ) (ρ : ℝ) :
    sassnPrecond R (0 : Matrix (Fin r) (Fin b) ℝ) ρ = ρ • 1 := by
  simp [sassnPrecond_def]

/-- Factored Gram form `sassnPrecond R Ω ρ = (Ω * R)ᵀ * (Ω * R) + ρ • 1`. -/
theorem sassnPrecond_eq_transpose_mul_self_add (R : Matrix (Fin b) (Fin p) ℝ)
    (Ω : Matrix (Fin r) (Fin b) ℝ) (ρ : ℝ) :
    sassnPrecond R Ω ρ = (Ω * R)ᵀ * (Ω * R) + ρ • 1 := by
  rw [sassnPrecond_def, transpose_mul]; simp only [Matrix.mul_assoc]

/-- Symmetry of `sassnPrecond`. -/
theorem isSymm_sassnPrecond (R : Matrix (Fin b) (Fin p) ℝ) (Ω : Matrix (Fin r) (Fin b) ℝ)
    (ρ : ℝ) : (sassnPrecond R Ω ρ).IsSymm := by
  rw [sassnPrecond_eq_transpose_mul_self_add, IsSymm, transpose_add, transpose_smul,
    transpose_one, transpose_mul, transpose_transpose]

/-- Positive definiteness of `sassnPrecond R Ω ρ` for `0 < ρ`. -/
theorem posDef_sassnPrecond (R : Matrix (Fin b) (Fin p) ℝ) (Ω : Matrix (Fin r) (Fin b) ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) : (sassnPrecond R Ω ρ).PosDef := by
  rw [sassnPrecond_eq_transpose_mul_self_add]
  exact posDef_transpose_mul_self_add_smul_one (Ω * R) hρ

/-- **SASSN Woodbury inverse identity** (`lemma:sassn_cost`, display line 534). -/
theorem sassn_woodbury_inv (R : Matrix (Fin b) (Fin p) ℝ) (Ω : Matrix (Fin r) (Fin b) ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (sassnPrecond R Ω ρ)⁻¹ = ρ⁻¹ • (1 - (Ω * R)ᵀ *
      ((Ω * R) * (Ω * R)ᵀ + ρ • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹ * (Ω * R)) := by
  rw [sassnPrecond_eq_transpose_mul_self_add]; exact ssn_woodbury_inv (Ω * R) hρ

/-- **SASSN Woodbury matrix-vector product formula** (`lemma:sassn_cost`, display line 534). -/
theorem sassn_woodbury_mulVec (R : Matrix (Fin b) (Fin p) ℝ) (Ω : Matrix (Fin r) (Fin b) ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (v : Fin p → ℝ) :
    (sassnPrecond R Ω ρ)⁻¹ *ᵥ v = ρ⁻¹ • (v - (Ω * R)ᵀ *ᵥ
      (((Ω * R) * (Ω * R)ᵀ + ρ • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹ *ᵥ ((Ω * R) *ᵥ v))) := by
  rw [sassnPrecond_eq_transpose_mul_self_add]; exact ssn_woodbury_mulVec (Ω * R) hρ v

/-- **SASSN-R row-sparse multiplication bound** (`lemma:sassn_cost`). -/
theorem sassn_row_sparse_mul_count_le {R : Matrix (Fin b) (Fin p) ℝ}
    {Ω : Matrix (Fin r) (Fin b) ℝ} {s q : ℕ}
    (hR : ∀ j : Fin b, (Finset.univ.filter fun k : Fin p ↦ R j k ≠ 0).card ≤ s)
    (hΩ : ∀ i : Fin r, (Finset.univ.filter fun j : Fin b ↦ Ω i j ≠ 0).card ≤ q)
    (v : Fin p → ℝ) (u : Fin r → ℝ) :
    (∀ i : Fin r, (Finset.univ.filter fun k : Fin p ↦ (Ω * R) i k ≠ 0).card ≤ q * s) ∧
      mulVecActiveMulCount (Ω * R) v ≤ r * (q * s) ∧
      (∑ i : Fin r, (Finset.univ.filter fun k : Fin p ↦ u i * (Ω * R) i k ≠ 0).card) ≤
        r * (q * s) := by
  have hΩR : ∀ i : Fin r, (Finset.univ.filter fun k : Fin p ↦ (Ω * R) i k ≠ 0).card ≤ q * s := by
    intro i
    set S_i := Finset.univ.filter fun j : Fin b ↦ Ω i j ≠ 0
    have hsub : (Finset.univ.filter fun k : Fin p ↦ (Ω * R) i k ≠ 0) ⊆
        S_i.biUnion (fun j ↦ Finset.univ.filter fun k : Fin p ↦ R j k ≠ 0) := by
      intro k hk; rw [Finset.mem_filter] at hk
      by_contra hnot; rw [Finset.mem_biUnion] at hnot; push Not at hnot
      refine hk.2 ((Matrix.mul_apply ..).trans (Finset.sum_eq_zero fun j _ ↦ ?_))
      by_cases hΩij : Ω i j = 0
      · simp [hΩij]
      · have hRjk : R j k = 0 := by
          by_contra hRne
          exact hnot j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hΩij⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hRne⟩)
        simp [hRjk]
    calc (Finset.univ.filter fun k : Fin p ↦ (Ω * R) i k ≠ 0).card
        ≤ ∑ j ∈ S_i, (Finset.univ.filter fun k : Fin p ↦ R j k ≠ 0).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ S_i, s := Finset.sum_le_sum fun j _ ↦ hR j
      _ = S_i.card * s := by simp
      _ ≤ q * s := Nat.mul_le_mul_right s (hΩ i)
  exact ⟨hΩR, row_mul_count_le_of_row_support (Ω * R) hΩR v u⟩

/-- Dense `m × n` matrix-vector multiplication flop count `2 * m * n`. -/
def denseMulVecOpCount (m n : ℕ) : ℕ := 2 * m * n

theorem denseMulVecOpCount_def (m n : ℕ) : denseMulVecOpCount m n = 2 * m * n := rfl

/-- Dense `m × k` times `k × n` matrix multiplication flop count `2 * m * k * n`. -/
def denseMatMulOpCount (m k n : ℕ) : ℕ := 2 * m * k * n

theorem denseMatMulOpCount_def (m k n : ℕ) : denseMatMulOpCount m k n = 2 * m * k * n := rfl

/-- Regularized Gram/capacitance formation `X * Xᵀ + ρ • 1` flop count for
`X : Matrix (Fin b) (Fin p) ℝ`. -/
def denseGramOpCount (b p : ℕ) : ℕ := 2 * b ^ 2 * p + b

theorem denseGramOpCount_def (b p : ℕ) : denseGramOpCount b p = 2 * b ^ 2 * p + b := rfl

/-- Lower-triangular Cholesky factorization flop count for a `b × b` SPD matrix. -/
def choleskyOpCount (b : ℕ) : ℕ :=
  ∑ j ∈ Finset.range b, (2 * j + 1 + (b - 1 - j) * (2 * j + 2))

theorem choleskyOpCount_def (b : ℕ) :
    choleskyOpCount b = ∑ j ∈ Finset.range b, (2 * j + 1 + (b - 1 - j) * (2 * j + 2)) := rfl

/-- Cubic upper bound `choleskyOpCount b ≤ 2 * b ^ 3` for all `b : ℕ`. -/
theorem choleskyOpCount_le (b : ℕ) : choleskyOpCount b ≤ 2 * b ^ 3 := by
  rw [choleskyOpCount_def]
  have hterm : ∀ j ∈ Finset.range b, 2 * j + 1 + (b - 1 - j) * (2 * j + 2) ≤ 2 * b ^ 2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h1 : (b - 1 - j) + 1 = b - j := by omega
    have h2 : (b - j) * (j + 1) ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  calc ∑ j ∈ Finset.range b, (2 * j + 1 + (b - 1 - j) * (2 * j + 2))
      ≤ ∑ _j ∈ Finset.range b, 2 * b ^ 2 := Finset.sum_le_sum hterm
    _ = b * (2 * b ^ 2) := by simp
    _ = 2 * b ^ 3 := by ring

/-- Forward/backward triangular solve flop count `∑ i < b, (2 * i + 1)` for a `b × b` triangle. -/
def triSolveOpCount (b : ℕ) : ℕ := ∑ i ∈ Finset.range b, (2 * i + 1)

theorem triSolveOpCount_def (b : ℕ) : triSolveOpCount b = ∑ i ∈ Finset.range b, (2 * i + 1) := rfl

/-- Exact quadratic triangular solve flop count `triSolveOpCount b = b ^ 2`. -/
@[simp]
theorem triSolveOpCount_eq_sq (b : ℕ) : triSolveOpCount b = b ^ 2 := by
  rw [triSolveOpCount_def]
  induction b with
  | zero => simp
  | succ b ih => rw [Finset.sum_range_succ, ih]; ring

/-- Total operation count to form `X` (`b × p`), capacitance `X * Xᵀ + ρ • 1`, and its Cholesky
factor (`lemma:ssn_cost`). -/
def ssnBuildOpCount (b p : ℕ) : ℕ := b * p + denseGramOpCount b p + choleskyOpCount b

theorem ssnBuildOpCount_def (b p : ℕ) :
    ssnBuildOpCount b p = b * p + denseGramOpCount b p + choleskyOpCount b := rfl

/-- Dense Woodbury application flop count for `P⁻¹ v = ρ⁻¹ (v - Xᵀ L⁻ᵀ L⁻¹ X v)` with
`X : Matrix (Fin b) (Fin p) ℝ`. -/
def woodburyDenseApplyOpCount (b p : ℕ) : ℕ :=
  denseMulVecOpCount b p + 2 * triSolveOpCount b + denseMulVecOpCount p b + 2 * p

theorem woodburyDenseApplyOpCount_def (b p : ℕ) :
    woodburyDenseApplyOpCount b p =
      denseMulVecOpCount b p + 2 * triSolveOpCount b + denseMulVecOpCount p b + 2 * p := rfl

/-- Sparse Woodbury core flop count (sparse `X *ᵥ v`, two `b × b` triangular solves, and sparse
`Xᵀ *ᵥ u`) for `X : Matrix (Fin b) (Fin p) ℝ`. -/
def woodburySparseCoreOpCount (X : Matrix (Fin b) (Fin p) ℝ) (v : Fin p → ℝ) (u : Fin b → ℝ) : ℕ :=
  2 * mulVecActiveMulCount X v + 2 * triSolveOpCount b +
    2 * (∑ j : Fin b, (Finset.univ.filter fun k : Fin p ↦ u j * X j k ≠ 0).card)

theorem woodburySparseCoreOpCount_def (X : Matrix (Fin b) (Fin p) ℝ)
    (v : Fin p → ℝ) (u : Fin b → ℝ) :
    woodburySparseCoreOpCount X v u =
      2 * mulVecActiveMulCount X v + 2 * triSolveOpCount b +
        2 * (∑ j : Fin b, (Finset.univ.filter fun k : Fin p ↦ u j * X j k ≠ 0).card) := rfl

/-- **SSN construction and application complexity bounds (`lemma:ssn_cost`)**:
for `b ≤ p`, forming the Cholesky factorization of `X Xᵀ + ρ I` costs `≤ 3 * (b ^ 2 * p + b ^ 3)`
(`≤ 6 * (b ^ 2 * p)`), dense Woodbury application `P⁻¹ *ᵥ v` costs `≤ 8 * (b * p)` (when
`1 ≤ b ≤ p`), and for `s`-row-sparse `A`, the sparse Woodbury core costs `≤ 4 * (b * s) + 2 * b ^ 2`
(`≤ 6 * (b * s)` when `b ≤ s`, plus `2 * p` for dense `v` or `≤ 10 * (b * s)` when `v` has
`≤ b * s` nonzeros). -/
theorem ssn_cost_bounds {A : Matrix (Fin n) (Fin p) ℝ} {s : ℕ}
    (hs : ∀ i : Fin n, (Finset.univ.filter fun k : Fin p ↦ A i k ≠ 0).card ≤ s)
    (hbp : b ≤ p) (c : ℝ) (d : Fin b → ℝ) (B : Fin b → Fin n)
    (v : Fin p → ℝ) (u : Fin b → ℝ) :
    let X : Matrix (Fin b) (Fin p) ℝ := c • (diagonal d * A.submatrix B id)
    ssnBuildOpCount b p ≤ 3 * (b ^ 2 * p + b ^ 3) ∧
      ssnBuildOpCount b p ≤ 6 * (b ^ 2 * p) ∧
      (1 ≤ b → woodburyDenseApplyOpCount b p ≤ 8 * (b * p)) ∧
      woodburySparseCoreOpCount X v u ≤ 4 * (b * s) + 2 * b ^ 2 ∧
      (b ≤ s → woodburySparseCoreOpCount X v u ≤ 6 * (b * s)) ∧
      (b ≤ s → (Finset.univ.filter fun k : Fin p ↦ v k ≠ 0).card ≤ b * s →
        woodburySparseCoreOpCount X v u +
          2 * ((Finset.univ.filter fun k : Fin p ↦ v k ≠ 0).card +
            (∑ j : Fin b, (Finset.univ.filter fun k : Fin p ↦ u j * X j k ≠ 0).card)) ≤
          10 * (b * s)) := by
  intro X
  have hb_sq : b ≤ b ^ 2 := by nlinarith
  have hb_cu : b ≤ b ^ 3 := by nlinarith
  have hbuild1 : ssnBuildOpCount b p ≤ 3 * (b ^ 2 * p + b ^ 3) := by
    rw [ssnBuildOpCount_def, denseGramOpCount_def]
    have hbp_le : b * p ≤ b ^ 2 * p := Nat.mul_le_mul_right p hb_sq
    have hchol := choleskyOpCount_le b
    have hassoc : 2 * b ^ 2 * p = 2 * (b ^ 2 * p) := by ring
    linarith
  have hb3_le : b ^ 3 ≤ b ^ 2 * p := by
    calc b ^ 3 = b ^ 2 * b := by ring
      _ ≤ b ^ 2 * p := Nat.mul_le_mul_left (b ^ 2) hbp
  have hbuild2 : ssnBuildOpCount b p ≤ 6 * (b ^ 2 * p) := by linarith
  have hdense : 1 ≤ b → woodburyDenseApplyOpCount b p ≤ 8 * (b * p) := by
    intro hb1
    rw [woodburyDenseApplyOpCount_def, denseMulVecOpCount_def, denseMulVecOpCount_def,
      triSolveOpCount_eq_sq]
    have h1 : b ^ 2 ≤ b * p := by
      calc b ^ 2 = b * b := by ring
        _ ≤ b * p := Nat.mul_le_mul_left b hbp
    have h2 : p ≤ b * p := by simpa using Nat.mul_le_mul_right p hb1
    have hassoc1 : 2 * b * p = 2 * (b * p) := by ring
    have hassoc2 : 2 * p * b = 2 * (b * p) := by ring
    linarith
  obtain ⟨hsp1, hsp2⟩ := ssn_row_sparse_mul_count_le hs c d B v u
  have hcore : woodburySparseCoreOpCount X v u ≤ 4 * (b * s) + 2 * b ^ 2 := by
    rw [woodburySparseCoreOpCount_def, triSolveOpCount_eq_sq]
    dsimp only [X] at hsp1 hsp2 ⊢
    linarith
  have hcore_bs : b ≤ s → woodburySparseCoreOpCount X v u ≤ 6 * (b * s) := by
    intro hbs
    have h1 : b ^ 2 ≤ b * s := by
      calc b ^ 2 = b * b := by ring
        _ ≤ b * s := Nat.mul_le_mul_left b hbs
    linarith
  have hfull_sp : b ≤ s → (Finset.univ.filter fun k : Fin p ↦ v k ≠ 0).card ≤ b * s →
      woodburySparseCoreOpCount X v u +
        2 * ((Finset.univ.filter fun k : Fin p ↦ v k ≠ 0).card +
          (∑ j : Fin b, (Finset.univ.filter fun k : Fin p ↦ u j * X j k ≠ 0).card)) ≤
        10 * (b * s) := by
    intro hbs hv
    have hc := hcore_bs hbs
    dsimp only [X] at hsp2 ⊢
    linarith
  exact ⟨hbuild1, hbuild2, hdense, hcore, hcore_bs, hfull_sp⟩

/-- Column-orthonormality `Uᵀ * U = 1` for `U : Matrix (Fin p) (Fin r) ℝ` implies `r ≤ p`. -/
theorem rank_le_of_transpose_mul_self_eq_one {U : Matrix (Fin p) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) : r ≤ p := by
  let P : Matrix (Fin p) (Fin p) ℝ := U * Uᵀ
  have hP_idem : P * P = P := by
    calc (U * Uᵀ) * (U * Uᵀ) = U * (Uᵀ * U) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [hU, Matrix.mul_one]
  have hdiag_le : ∀ i : Fin p, P i i ≤ 1 := by
    intro i
    have hnonneg : 0 ≤ P i i := by
      dsimp only [P]; rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun j _ ↦ by simpa [sq] using sq_nonneg (U i j)
    have hsq_le : (P i i) ^ 2 ≤ P i i := by
      have hidem_ii : (P * P) i i = P i i := congrFun (congrFun hP_idem i) i
      rw [Matrix.mul_apply] at hidem_ii
      have hterm : P i i * P i i ≤ ∑ k : Fin p, P i k * P k i :=
        Finset.single_le_sum (f := fun k : Fin p ↦ P i k * P k i)
          (fun k _ ↦ by
            have hsym : P k i = P i k := by
              dsimp only [P]; simp [Matrix.mul_apply, mul_comm]
            rw [hsym]; exact mul_self_nonneg _)
          (Finset.mem_univ i)
      rw [sq]; exact hterm.trans_eq hidem_ii
    nlinarith
  have htr_eq : Matrix.trace P = (r : ℝ) := by
    have htr_comm : Matrix.trace (U * Uᵀ) = Matrix.trace (Uᵀ * U) := Matrix.trace_mul_comm U Uᵀ
    simpa [P, hU, Matrix.trace_one, Fintype.card_fin] using htr_comm
  have htr_le : Matrix.trace P ≤ (p : ℝ) := by
    rw [Matrix.trace]
    calc ∑ i : Fin p, P i i ≤ ∑ _i : Fin p, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hdiag_le i
      _ = (p : ℝ) := by simp
  have hcast : (r : ℝ) ≤ (p : ℝ) := htr_eq ▸ htr_le
  exact_mod_cast hcast

/-- Stabilized randomized Nyström construction flop count (`alg:nyssn_upd` / `lemma:nyssn_cost`):
forming `X` (`b × p`), sketching `Y = Xᵀ (X Ω)`, QR + Cholesky + triangular solve + thin SVD of
size `p × r`. -/
def nyssnBuildOpCount (b p r : ℕ) : ℕ :=
  b * p + 2 * denseMatMulOpCount b p r + 2 * p * r ^ 2 + denseGramOpCount r p +
    choleskyOpCount r + p * triSolveOpCount r + (6 * p * r ^ 2 + 11 * r ^ 3)

theorem nyssnBuildOpCount_def (b p r : ℕ) :
    nyssnBuildOpCount b p r =
      b * p + 2 * denseMatMulOpCount b p r + 2 * p * r ^ 2 + denseGramOpCount r p +
        choleskyOpCount r + p * triSolveOpCount r + (6 * p * r ^ 2 + 11 * r ^ 3) := rfl

/-- NySSN Woodbury application flop count (`nyssn_woodbury_mulVec` / `alg:nyssn_dir`) for
`U : Matrix (Fin p) (Fin r) ℝ`. -/
def nyssnApplyOpCount (p r : ℕ) : ℕ :=
  denseMulVecOpCount r p + 3 * r + denseMulVecOpCount p r + 2 * p

theorem nyssnApplyOpCount_def (p r : ℕ) :
    nyssnApplyOpCount p r =
      denseMulVecOpCount r p + 3 * r + denseMulVecOpCount p r + 2 * p := rfl

/-- **NySSN construction and application complexity bounds (`lemma:nyssn_cost`)**:
given `U : Matrix (Fin p) (Fin r) ℝ` with `Uᵀ * U = 1` (hence `r ≤ p`), constructing the factored
preconditioner `U * diagonal Λ * Uᵀ + ρ • 1` costs `≤ 5 * (b * r * p) + 25 * (r ^ 2 * p)` (and
`≤ 30 * (b * r * p)` when `r ≤ b`), and computing `P⁻¹ *ᵥ v` costs `≤ 9 * (r * p)` (for
`1 ≤ r, 1 ≤ p`). -/
theorem nyssn_cost_bounds {U : Matrix (Fin p) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hr : 1 ≤ r) :
    r ≤ p ∧
      nyssnBuildOpCount b p r ≤ 5 * (b * r * p) + 25 * (r ^ 2 * p) ∧
      (r ≤ b → nyssnBuildOpCount b p r ≤ 30 * (b * r * p)) ∧
      nyssnApplyOpCount p r ≤ 9 * (r * p) := by
  have hrp : r ≤ p := rank_le_of_transpose_mul_self_eq_one hU
  have hp : 1 ≤ p := hr.trans hrp
  have hr3_le : r ^ 3 ≤ r ^ 2 * p := by
    calc r ^ 3 = r ^ 2 * r := by ring
      _ ≤ r ^ 2 * p := Nat.mul_le_mul_left (r ^ 2) hrp
  have hr_le_r2p : r ≤ r ^ 2 * p := by
    have h1 : r ≤ r ^ 2 := by nlinarith
    exact h1.trans (Nat.le_mul_of_pos_right _ hp)
  have hbp_le : b * p ≤ b * r * p := by
    calc b * p = b * 1 * p := by ring
      _ ≤ b * r * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left b hr)
  have hbuild1 : nyssnBuildOpCount b p r ≤ 5 * (b * r * p) + 25 * (r ^ 2 * p) := by
    rw [nyssnBuildOpCount_def, denseMatMulOpCount_def, denseGramOpCount_def, triSolveOpCount_eq_sq]
    have hchol := choleskyOpCount_le r
    have hcomm1 : 2 * p * r ^ 2 = 2 * (r ^ 2 * p) := by ring
    have hcomm2 : p * r ^ 2 = r ^ 2 * p := Nat.mul_comm p (r ^ 2)
    have hcomm3 : 6 * p * r ^ 2 = 6 * (r ^ 2 * p) := by ring
    have hcomm4 : 2 * (2 * b * p * r) = 4 * (b * r * p) := by ring
    have hcomm5 : 2 * r ^ 2 * p = 2 * (r ^ 2 * p) := by ring
    linarith
  have hbuild2 : r ≤ b → nyssnBuildOpCount b p r ≤ 30 * (b * r * p) := by
    intro hrb
    have hr2p_le : r ^ 2 * p ≤ b * r * p := by
      calc r ^ 2 * p = (r * r) * p := by ring
        _ ≤ (b * r) * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_right r hrb)
    linarith
  have happly : nyssnApplyOpCount p r ≤ 9 * (r * p) := by
    rw [nyssnApplyOpCount_def, denseMulVecOpCount_def, denseMulVecOpCount_def]
    have hr_le : r ≤ r * p := by simpa using Nat.mul_le_mul_left r hp
    have hp_le : p ≤ r * p := by simpa using Nat.mul_le_mul_right p hr
    have hcomm : 2 * p * r = 2 * (r * p) := by ring
    have hcomm2 : 2 * r * p = 2 * (r * p) := by ring
    linarith
  exact ⟨hrp, hbuild1, hbuild2, happly⟩

/-- SASSN preconditioner construction flop count (`lemma:sassn_cost`): forming `R` (`b × p`),
sketching `Ω * R` using `nnzΩ` nonzero entries of `Ω`, forming the `r × r` capacitance matrix
`(Ω * R) * (Ω * R)ᵀ + ρ • 1`, and Cholesky factorization. -/
def sassnBuildOpCount (b p r nnzΩ : ℕ) : ℕ :=
  b * p + 2 * nnzΩ * p + denseGramOpCount r p + choleskyOpCount r

theorem sassnBuildOpCount_def (b p r nnzΩ : ℕ) :
    sassnBuildOpCount b p r nnzΩ =
      b * p + 2 * nnzΩ * p + denseGramOpCount r p + choleskyOpCount r := rfl

/-- **SASSN construction and application complexity bounds (`lemma:sassn_cost`)**:
when `Ω : Matrix (Fin r) (Fin b) ℝ` has at most `nnzΩ ≤ q * b` nonzero entries (e.g., `O(1)`
nonzeros per column for LESS embeddings), constructing `sassnPrecond R Ω ρ` costs
`≤ (2 * q + 1) * (b * p) + 3 * (r ^ 2 * p) + 2 * r ^ 3`, dense Woodbury application costs
`≤ 8 * (r * p)` (`1 ≤ r ≤ p`), and for `s`-row-sparse `R` and `q`-row-sparse `Ω` (`SASSN-R`),
the sparse Woodbury core costs `≤ 4 * (r * (q * s)) + 2 * r ^ 2` (`≤ 6 * (r * (q * s))` when
`r ≤ q * s`, plus `2 * p` for dense `v` or `≤ 10 * (r * (q * s))` when `v` has `≤ r * (q * s)`
nonzeros). -/
theorem sassn_cost_bounds {R : Matrix (Fin b) (Fin p) ℝ} {Ω : Matrix (Fin r) (Fin b) ℝ}
    {s q nnzΩ : ℕ}
    (hR : ∀ j : Fin b, (Finset.univ.filter fun k : Fin p ↦ R j k ≠ 0).card ≤ s)
    (hΩ : ∀ i : Fin r, (Finset.univ.filter fun j : Fin b ↦ Ω i j ≠ 0).card ≤ q)
    (hnnz : nnzΩ ≤ q * b) (hrp : r ≤ p) (v : Fin p → ℝ) (u : Fin r → ℝ) :
    sassnBuildOpCount b p r nnzΩ ≤ (2 * q + 1) * (b * p) + 3 * (r ^ 2 * p) + 2 * r ^ 3 ∧
      (1 ≤ r → woodburyDenseApplyOpCount r p ≤ 8 * (r * p)) ∧
      woodburySparseCoreOpCount (Ω * R) v u ≤ 4 * (r * (q * s)) + 2 * r ^ 2 ∧
      (r ≤ q * s → woodburySparseCoreOpCount (Ω * R) v u ≤ 6 * (r * (q * s))) ∧
      (r ≤ q * s → (Finset.univ.filter fun k : Fin p ↦ v k ≠ 0).card ≤ r * (q * s) →
        woodburySparseCoreOpCount (Ω * R) v u +
          2 * ((Finset.univ.filter fun k : Fin p ↦ v k ≠ 0).card +
            (∑ i : Fin r, (Finset.univ.filter fun k : Fin p ↦ u i * (Ω * R) i k ≠ 0).card)) ≤
          10 * (r * (q * s))) := by
  have hr_le : r ≤ r ^ 2 * p := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hp1 : 1 ≤ p := hr1.trans hrp
      have h1 : r ≤ r ^ 2 := by nlinarith
      exact h1.trans (Nat.le_mul_of_pos_right _ hp1)
  have hbuild :
      sassnBuildOpCount b p r nnzΩ ≤ (2 * q + 1) * (b * p) + 3 * (r ^ 2 * p) + 2 * r ^ 3 := by
    rw [sassnBuildOpCount_def, denseGramOpCount_def]
    have h1 : 2 * nnzΩ * p ≤ 2 * (q * b) * p :=
      Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 hnnz)
    have h2 : b * p + 2 * (q * b) * p = (2 * q + 1) * (b * p) := by ring
    have hassoc : 2 * r ^ 2 * p = 2 * (r ^ 2 * p) := by ring
    have hchol := choleskyOpCount_le r
    linarith
  have hdense : 1 ≤ r → woodburyDenseApplyOpCount r p ≤ 8 * (r * p) := by
    intro hr1
    rw [woodburyDenseApplyOpCount_def, denseMulVecOpCount_def, denseMulVecOpCount_def,
      triSolveOpCount_eq_sq]
    have h1 : r ^ 2 ≤ r * p := by
      calc r ^ 2 = r * r := by ring
        _ ≤ r * p := Nat.mul_le_mul_left r hrp
    have h2 : p ≤ r * p := by simpa using Nat.mul_le_mul_right p hr1
    have hassoc1 : 2 * r * p = 2 * (r * p) := by ring
    have hassoc2 : 2 * p * r = 2 * (r * p) := by ring
    linarith
  obtain ⟨_, hsp1, hsp2⟩ := sassn_row_sparse_mul_count_le hR hΩ v u
  have hcore : woodburySparseCoreOpCount (Ω * R) v u ≤ 4 * (r * (q * s)) + 2 * r ^ 2 := by
    rw [woodburySparseCoreOpCount_def, triSolveOpCount_eq_sq]
    linarith
  have hcore_rqs : r ≤ q * s → woodburySparseCoreOpCount (Ω * R) v u ≤ 6 * (r * (q * s)) := by
    intro hrqs
    have h1 : r ^ 2 ≤ r * (q * s) := by
      calc r ^ 2 = r * r := by ring
        _ ≤ r * (q * s) := Nat.mul_le_mul_left r hrqs
    linarith
  have hfull_sp : r ≤ q * s →
      (Finset.univ.filter fun k : Fin p ↦ v k ≠ 0).card ≤ r * (q * s) →
      woodburySparseCoreOpCount (Ω * R) v u +
        2 * ((Finset.univ.filter fun k : Fin p ↦ v k ≠ 0).card +
          (∑ i : Fin r, (Finset.univ.filter fun k : Fin p ↦ u i * (Ω * R) i k ≠ 0).card)) ≤
        10 * (r * (q * s)) := by
    intro hrqs hv
    have hc := hcore_rqs hrqs
    linarith
  exact ⟨hbuild, hdense, hcore, hcore_rqs, hfull_sp⟩

end Woodbury

/-! ### 2. $\zeta$-Spectral Approximation (`def:good_precond`) -/

section SpectralApprox

variable {p : ℕ}

/-- **$\zeta$-spectral approximation** (`def:good_precond`): `0 < ζ < 1` and
`(1 - ζ) • P ≤ H ≤ (1 + ζ) • P` in the Loewner partial order. -/
def IsSpectralApprox (ζ : ℝ) (P H : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  0 < ζ ∧ ζ < 1 ∧ (1 - ζ) • P ≤ H ∧ H ≤ (1 + ζ) • P

theorem isSpectralApprox_def (ζ : ℝ) (P H : Matrix (Fin p) (Fin p) ℝ) :
    IsSpectralApprox ζ P H = (0 < ζ ∧ ζ < 1 ∧ (1 - ζ) • P ≤ H ∧ H ≤ (1 + ζ) • P) := rfl

@[simp]
theorem isSpectralApprox_iff {ζ : ℝ} {P H : Matrix (Fin p) (Fin p) ℝ} :
    IsSpectralApprox ζ P H ↔ 0 < ζ ∧ ζ < 1 ∧ (1 - ζ) • P ≤ H ∧ H ≤ (1 + ζ) • P := Iff.rfl

namespace IsSpectralApprox

/-- Strict positivity of the approximation parameter `ζ`. -/
theorem zeta_pos {ζ : ℝ} {P H : Matrix (Fin p) (Fin p) ℝ} (h : IsSpectralApprox ζ P H) :
    0 < ζ := h.1

/-- Strict upper bound `ζ < 1`. -/
theorem zeta_lt_one {ζ : ℝ} {P H : Matrix (Fin p) (Fin p) ℝ} (h : IsSpectralApprox ζ P H) :
    ζ < 1 := h.2.1

/-- Strict positivity `0 < 1 - ζ`. -/
theorem one_sub_pos {ζ : ℝ} {P H : Matrix (Fin p) (Fin p) ℝ} (h : IsSpectralApprox ζ P H) :
    0 < 1 - ζ := sub_pos.mpr h.zeta_lt_one

/-- Strict positivity `0 < 1 + ζ`. -/
theorem one_add_pos {ζ : ℝ} {P H : Matrix (Fin p) (Fin p) ℝ} (h : IsSpectralApprox ζ P H) :
    0 < 1 + ζ := by linarith [h.zeta_pos]

/-- Lower Loewner sandwich `(1 - ζ) • P ≤ H`. -/
theorem lower {ζ : ℝ} {P H : Matrix (Fin p) (Fin p) ℝ} (h : IsSpectralApprox ζ P H) :
    (1 - ζ) • P ≤ H := h.2.2.1

/-- Upper Loewner sandwich `H ≤ (1 + ζ) • P`. -/
theorem upper {ζ : ℝ} {P H : Matrix (Fin p) (Fin p) ℝ} (h : IsSpectralApprox ζ P H) :
    H ≤ (1 + ζ) • P := h.2.2.2

/-- Monotonicity of `IsSpectralApprox` in `ζ ≤ ζ'` (`ζ' < 1`) when `P` is PSD. -/
theorem mono {ζ ζ' : ℝ} {P H : Matrix (Fin p) (Fin p) ℝ} (h : IsSpectralApprox ζ P H)
    (hP : P.PosSemidef) (hζ : ζ ≤ ζ') (hζ'1 : ζ' < 1) : IsSpectralApprox ζ' P H := by
  refine ⟨h.zeta_pos.trans_le hζ, hζ'1, ?_, ?_⟩
  · refine le_trans ?_ h.lower; rw [Matrix.le_iff, ← sub_smul]; exact hP.smul (by linarith)
  · refine h.upper.trans ?_; rw [Matrix.le_iff, ← sub_smul]; exact hP.smul (by linarith)

/-- If `P` is positive definite and `IsSpectralApprox ζ P H`, then `H` is positive definite. -/
theorem posDef {ζ : ℝ} {P H : Matrix (Fin p) (Fin p) ℝ} (h : IsSpectralApprox ζ P H)
    (hP : P.PosDef) : H.PosDef := by
  rw [show H = (1 - ζ) • P + (H - (1 - ζ) • P) from (add_sub_cancel _ _).symm]
  exact (hP.smul h.one_sub_pos).add_posSemidef (Matrix.le_iff.mp h.lower)

private lemma inv_sqrt_conj_mono (P : Matrix (Fin p) (Fin p) ℝ) {A B : Matrix (Fin p) (Fin p) ℝ}
    (hAB : A ≤ B) :
    (CFC.sqrt P)⁻¹ * A * (CFC.sqrt P)⁻¹ ≤ (CFC.sqrt P)⁻¹ * B * (CFC.sqrt P)⁻¹ := by
  rw [Matrix.le_iff] at hAB ⊢; rw [← Matrix.sub_mul, ← Matrix.mul_sub]; exact hAB.inv_sqrt_conj P

/-- Preconditioned Loewner sandwich `(1 - ζ) • 1 ≤ P⁻¹/² * H * P⁻¹/² ≤ (1 + ζ) • 1`. -/
theorem precond_loewner_bounds {ζ : ℝ} {P H : Matrix (Fin p) (Fin p) ℝ}
    (h : IsSpectralApprox ζ P H) (hP : P.PosDef) :
    (1 - ζ) • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ (CFC.sqrt P)⁻¹ * H * (CFC.sqrt P)⁻¹ ∧
      (CFC.sqrt P)⁻¹ * H * (CFC.sqrt P)⁻¹ ≤ (1 + ζ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  have hid : (CFC.sqrt P)⁻¹ * P * (CFC.sqrt P)⁻¹ = 1 := by
    simpa using hP.inv_sqrt_mul_add_mul_inv_sqrt (0 : Matrix (Fin p) (Fin 0) ℝ) 0
  refine ⟨?_, ?_⟩
  · have hlo := inv_sqrt_conj_mono P h.lower; rwa [Matrix.mul_smul, Matrix.smul_mul, hid] at hlo
  · have hhi := inv_sqrt_conj_mono P h.upper; rwa [Matrix.mul_smul, Matrix.smul_mul, hid] at hhi

/-- **Preconditioned condition number bound** (`preconditioners.tex` display line 668):
`κ₂(P⁻¹/² * H * P⁻¹/²) ≤ (1 + ζ) / (1 - ζ)`. -/
theorem spectralCond_precond_le {ζ : ℝ} {P H : Matrix (Fin p) (Fin p) ℝ}
    (h : IsSpectralApprox ζ P H) (hP : P.PosDef) :
    (hP.inv_sqrt_conj (h.posDef hP)).spectralCond ≤ (1 + ζ) / (1 - ζ) := by
  have hM_pd := hP.inv_sqrt_conj (h.posDef hP)
  by_cases hp : Nonempty (Fin p)
  · obtain ⟨hlo, hhi⟩ := h.precond_loewner_bounds hP
    have hmin_ge : 1 - ζ ≤ hM_pd.isHermitian.isSymm.minEigenvalue :=
      hM_pd.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by
        have h1 := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg c
        rwa [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, sub_nonneg] at h1
    have hmax_le : hM_pd.isHermitian.isSymm.maxEigenvalue ≤ 1 + ζ :=
      hM_pd.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
        have h2 := (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg c
        rwa [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, sub_nonneg] at h2
    rw [PosDef.spectralCond_def]
    exact (div_le_div_of_nonneg_right hmax_le hM_pd.isSymm_minEigenvalue_pos.le).trans
      (div_le_div_of_nonneg_left h.one_add_pos.le h.one_sub_pos hmin_ge)
  · have _ : IsEmpty (Fin p) := not_nonempty_iff.mp hp
    have hmin0 : hM_pd.isHermitian.isSymm.minEigenvalue = 0 := by
      rw [IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty]
    rw [PosDef.spectralCond_def, hmin0, div_zero]
    exact div_nonneg h.one_add_pos.le h.one_sub_pos.le

/-- **Two-sided Loewner inverse bounds**: `(1 + ζ)⁻¹ • P⁻¹ ≤ H⁻¹ ≤ (1 - ζ)⁻¹ • P⁻¹`. -/
theorem inv_bounds {ζ : ℝ} {P H : Matrix (Fin p) (Fin p) ℝ} (h : IsSpectralApprox ζ P H)
    (hP : P.PosDef) : (1 + ζ)⁻¹ • P⁻¹ ≤ H⁻¹ ∧ H⁻¹ ≤ (1 - ζ)⁻¹ • P⁻¹ :=
  ⟨inv_smul_posDef_real hP h.one_add_pos ▸ (h.posDef hP).inv_le_inv h.upper,
   inv_smul_posDef_real hP h.one_sub_pos ▸ (hP.smul h.one_sub_pos).inv_le_inv h.lower⟩

end IsSpectralApprox

/-- **Regularization shift-down lemma** (`proofs_appendix.tex` lines 170–179 & 223–235):
if `0 < ν ≤ ρ`, `Hhat, H ≥ 0`, and `IsSpectralApprox ζ₀ (Hhat + ρ • 1) (H + ρ • 1)`, then
`IsSpectralApprox (1 - (1 - ζ₀) * (ν / ρ)) (Hhat + ρ • 1) (H + ν • 1)`. -/
theorem isSpectralApprox_shift_down {ζ₀ ν ρ : ℝ} {Hhat H : Matrix (Fin p) (Fin p) ℝ}
    (hHhat : Hhat.PosSemidef) (hH : H.PosSemidef) (hν : 0 < ν) (hνρ : ν ≤ ρ)
    (happrox : IsSpectralApprox ζ₀ (Hhat + ρ • 1) (H + ρ • 1)) :
    IsSpectralApprox (1 - (1 - ζ₀) * (ν / ρ)) (Hhat + ρ • 1) (H + ν • 1) := by
  have hρ : 0 < ρ := hν.trans_le hνρ
  have hratio_pos : 0 < ν / ρ := div_pos hν hρ
  have hratio_le_one : ν / ρ ≤ 1 := (div_le_one hρ).mpr hνρ
  have h1z0 : 0 < 1 - ζ₀ := happrox.one_sub_pos
  set ζ := 1 - (1 - ζ₀) * (ν / ρ)
  have hζ_ge_z0 : ζ₀ ≤ ζ := by
    dsimp only [ζ]; nlinarith [mul_le_of_le_one_right h1z0.le hratio_le_one]
  have hP_psd : (Hhat + ρ • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef :=
    hHhat.add (PosSemidef.one.smul hρ.le)
  refine ⟨happrox.zeta_pos.trans_le hζ_ge_z0,
    by dsimp only [ζ]; linarith [mul_pos h1z0 hratio_pos], ?_, ?_⟩
  · rw [show 1 - ζ = (ν / ρ) * (1 - ζ₀) by dsimp only [ζ]; ring, mul_smul]
    have hscaled : (ν / ρ) • ((1 - ζ₀) • (Hhat + ρ • 1)) ≤ (ν / ρ) • (H + ρ • 1) := by
      rw [Matrix.le_iff, ← smul_sub]; exact (Matrix.le_iff.mp happrox.lower).smul hratio_pos.le
    refine hscaled.trans ?_
    rw [smul_add, smul_smul, div_mul_cancel₀ ν hρ.ne', Matrix.le_iff]
    have hsub : H + ν • 1 - ((ν / ρ) • H + ν • 1) = (1 - ν / ρ) • H := by
      rw [add_sub_add_right_eq_sub, sub_smul, one_smul]
    rw [hsub]; exact hH.smul (sub_nonneg.mpr hratio_le_one)
  · have hstep1 : H + ν • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ H + ρ • 1 := by
      rw [Matrix.le_iff, add_sub_add_left_eq_sub, ← sub_smul]
      exact PosSemidef.one.smul (sub_nonneg.mpr hνρ)
    have hstep2 : (1 + ζ₀) • (Hhat + ρ • 1) ≤ (1 + ζ) • (Hhat + ρ • 1) := by
      rw [Matrix.le_iff, ← sub_smul]; exact hP_psd.smul (by linarith)
    exact (hstep1.trans happrox.upper).trans hstep2

end SpectralApprox

/-! ### 3. Concrete `Fin 2` Non-Vacuity Witness -/

section Witnesses

/-- **Concrete `Fin 2` witness** verifying GLM Hessian positivity, SSN/NySSN/SASSN Woodbury
inverses and operation-count bounds, Nyström Loewner domination, `ζ`-spectral approximation
shift-down, and preconditioned spectral condition number bound on
`A = diag(2, 1) : Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem exists_promise_preconditioner_witness_fin_two :
    Nontrivial (Fin 2) ∧
      let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
      let Ω : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
      (glmRegHessian A (fun _ _ ↦ 1) (1 / 2) 0).PosDef ∧
        (nyssnPrecond Ω ![4] 1).PosDef ∧
        (nyssnPrecond Ω ![4] 1)⁻¹ =
          Ω * diagonal ![(5 : ℝ)⁻¹] * Ωᵀ + (1 : ℝ)⁻¹ • (1 - Ω * Ωᵀ) ∧
        (let X : Matrix (Fin 2) (Fin 2) ℝ := A
         (Xᵀ * X + (1 : ℝ) • 1)⁻¹ =
           (1 : ℝ)⁻¹ • (1 - Xᵀ * (X * Xᵀ + (1 : ℝ) • 1)⁻¹ * X)) ∧
        (let R : Matrix (Fin 2) (Fin 2) ℝ := A
         let S : Matrix (Fin 1) (Fin 2) ℝ := Ωᵀ
         (sassnPrecond R S 1)⁻¹ =
           (1 : ℝ)⁻¹ •
             (1 - (S * R)ᵀ * ((S * R) * (S * R)ᵀ + (1 : ℝ) • 1)⁻¹ * (S * R))) ∧
        ssnBuildOpCount 2 2 ≤ 6 * (2 ^ 2 * 2) ∧
        woodburyDenseApplyOpCount 2 2 ≤ 8 * (2 * 2) ∧
        nyssnBuildOpCount 2 2 1 ≤ 30 * (2 * 1 * 2) ∧
        nyssnApplyOpCount 2 1 ≤ 9 * (1 * 2) ∧
        sassnBuildOpCount 2 2 1 1 ≤ (2 * 1 + 1) * (2 * 2) + 3 * (1 ^ 2 * 2) + 2 * 1 ^ 3 ∧
        nystromApprox (Aᵀ * A) Ω ≤ Aᵀ * A ∧
        IsSpectralApprox (3 / 4) (Aᵀ * A + (1 : ℝ) • 1) (Aᵀ * A + (1 / 2 : ℝ) • 1) ∧
        (∃ (hP : (Aᵀ * A + (1 : ℝ) • 1).PosDef)
           (hH : (Aᵀ * A + (1 / 2 : ℝ) • 1).PosDef),
           (hP.inv_sqrt_conj hH).spectralCond ≤ (1 + (3 / 4 : ℝ)) / (1 - 3 / 4)) := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  set A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  set Ω : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  have hreg_pd : (glmRegHessian A (fun _ _ ↦ 1) (1 / 2) 0).PosDef :=
    posDef_glmRegHessian (by norm_num) (fun _ ↦ zero_le_one)
  have hΩ_orth : Ωᵀ * Ω = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Ω, Matrix.mul_apply, Fin.sum_univ_two]
  have hny_pd : (nyssnPrecond Ω ![4] 1).PosDef :=
    posDef_nyssnPrecond Ω (fun j ↦ by fin_cases j; norm_num) one_pos
  have hny_inv : (nyssnPrecond Ω ![4] 1)⁻¹ =
      Ω * diagonal ![(5 : ℝ)⁻¹] * Ωᵀ + (1 : ℝ)⁻¹ • (1 - Ω * Ωᵀ) := by
    rw [nyssn_woodbury_inv hΩ_orth (fun j ↦ by fin_cases j; norm_num) one_pos]
    have hd : (fun j : Fin 1 ↦ ((![4] : Fin 1 → ℝ) j + 1)⁻¹) = ![(5 : ℝ)⁻¹] := by
      ext j; fin_cases j; norm_num
    rw [hd]
  have hssn_w : (Aᵀ * A + (1 : ℝ) • 1)⁻¹ =
      (1 : ℝ)⁻¹ • (1 - Aᵀ * (A * Aᵀ + (1 : ℝ) • 1)⁻¹ * A) := ssn_woodbury_inv A one_pos
  have hsassn_w : (sassnPrecond A Ωᵀ 1)⁻¹ =
      (1 : ℝ)⁻¹ • (1 - (Ωᵀ * A)ᵀ * ((Ωᵀ * A) * (Ωᵀ * A)ᵀ + (1 : ℝ) • 1)⁻¹ * (Ωᵀ * A)) :=
    sassn_woodbury_inv A Ωᵀ one_pos
  have hA_sp : ∀ i : Fin 2, (Finset.univ.filter fun k : Fin 2 ↦ A i k ≠ 0).card ≤ 1 := by
    intro i
    refine Finset.card_le_one_iff.mpr fun {a b} ha hb ↦ ?_
    rw [Finset.mem_filter] at ha hb
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [A]
  have hΩT_sp : ∀ i : Fin 1, (Finset.univ.filter fun j : Fin 2 ↦ Ωᵀ i j ≠ 0).card ≤ 1 := by
    intro i
    refine Finset.card_le_one_iff.mpr fun {a b} ha hb ↦ ?_
    rw [Finset.mem_filter] at ha hb
    fin_cases i; fin_cases a <;> fin_cases b <;> simp_all [Ω]
  obtain ⟨_, hssn_b, hssn_d, _, _, _⟩ :=
    ssn_cost_bounds hA_sp le_rfl 1 (fun _ ↦ 1) id (fun _ ↦ 1) (fun _ ↦ 1)
  obtain ⟨_, _, hny_b, hny_a⟩ := nyssn_cost_bounds (b := 2) hΩ_orth (by decide)
  obtain ⟨hsassn_b, _, _, _, _⟩ :=
    sassn_cost_bounds (nnzΩ := 1) hA_sp hΩT_sp (by decide) (by decide) (fun _ ↦ 1) (fun _ ↦ 1)
  have hgram_psd : (Aᵀ * A).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  have hnys_le : nystromApprox (Aᵀ * A) Ω ≤ Aᵀ * A := nystromApprox_le hgram_psd Ω
  have hbase_approx : IsSpectralApprox (1 / 2) (Aᵀ * A + (1 : ℝ) • 1) (Aᵀ * A + (1 : ℝ) • 1) := by
    have hP_psd : (Aᵀ * A + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
      hgram_psd.add (PosSemidef.one.smul zero_le_one)
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> rw [Matrix.le_iff]
    · have h1 : Aᵀ * A + (1 : ℝ) • 1 - (1 - 1 / 2 : ℝ) • (Aᵀ * A + (1 : ℝ) • 1) =
          (1 / 2 : ℝ) • (Aᵀ * A + (1 : ℝ) • 1) := by ext i j; simp; ring
      rw [h1]; exact hP_psd.smul (by norm_num)
    · have h2 : (1 + 1 / 2 : ℝ) • (Aᵀ * A + (1 : ℝ) • 1) - (Aᵀ * A + (1 : ℝ) • 1) =
          (1 / 2 : ℝ) • (Aᵀ * A + (1 : ℝ) • 1) := by ext i j; simp; ring
      rw [h2]; exact hP_psd.smul (by norm_num)
  have hshift : IsSpectralApprox (3 / 4) (Aᵀ * A + (1 : ℝ) • 1) (Aᵀ * A + (1 / 2 : ℝ) • 1) := by
    have h := isSpectralApprox_shift_down hgram_psd hgram_psd (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hbase_approx
    convert h using 1; norm_num
  have hP_pd : (Aᵀ * A + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    posDef_transpose_mul_self_add_smul_one A one_pos
  have hcond :
      ∃ (hP : (Aᵀ * A + (1 : ℝ) • 1).PosDef)
        (hH : (Aᵀ * A + (1 / 2 : ℝ) • 1).PosDef),
        (hP.inv_sqrt_conj hH).spectralCond ≤ (1 + (3 / 4 : ℝ)) / (1 - 3 / 4) :=
    ⟨hP_pd, hshift.posDef hP_pd, hshift.spectralCond_precond_le hP_pd⟩
  exact ⟨hreg_pd, hny_pd, hny_inv, hssn_w, hsassn_w, hssn_b, hssn_d (by decide),
    hny_b (by decide), hny_a, hsassn_b, hnys_le, hshift, hcond⟩

end Witnesses

end Papers.arxiv_2309_02014
