module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johann Bourhis, Adrien Merlini, and
Francesco P. Andriulli, "High-order quasi-Helmholtz Projectors: Definition, Analyses,
Algorithms", arXiv:2308.15331 (arXiv:2308.15331v1), https://arxiv.org/abs/2308.15331v1.
Original paper copyright (c) 2023 Johann Bourhis, Adrien Merlini, and Francesco P. Andriulli,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied.
See README.md. -/

public import Papers.arxiv_2308_15331.ProjectorAlgebra

/-!
# Complex EFIE Preconditioning and Implementation Cancellation Identities

Complex embedding of real quasi-Helmholtz projectors, scalar-potential annihilation identities
(`P_sol * Th = 0` and `Th * P_sol = 0`), discretized electric field integral equation (EFIE)
matrix, quasi-Helmholtz preconditioner `P` and its exact inverse, preconditioned system
equivalence, static-subtracted right-hand-side evaluation, solenoidal/non-solenoidal current
post-processing, and the cancellation-enforced 5-term expansion of `P * T * P` from
`arXiv:2308.15331v1`.

## Main declarations

- **Complex embedding & scalar cancellation**: `Papers.arxiv_2308_15331.realMatToComplex`,
  `Papers.arxiv_2308_15331.qhSolenoidalProj_complex_mul_th_eq_zero`,
  `Papers.arxiv_2308_15331.th_mul_qhSolenoidalProj_complex_eq_zero`,
  `Papers.arxiv_2308_15331.qhNonSolenoidalProj_complex_mul_th_eq_self`,
  `Papers.arxiv_2308_15331.th_mul_qhNonSolenoidalProj_complex_eq_self`,
  `Papers.arxiv_2308_15331.qhNonSolenoidalProj_complex_mul_th_mul_eq_self`.
- **Discretized EFIE & preconditioner**: `Papers.arxiv_2308_15331.efieMatrix`,
  `Papers.arxiv_2308_15331.qhPrecondMatrix`,
  `Papers.arxiv_2308_15331.qhPrecondInvMatrix`,
  `Papers.arxiv_2308_15331.qhPrecondMatrix_mul_inv`,
  `Papers.arxiv_2308_15331.qhPrecondInvMatrix_mul_self`,
  `Papers.arxiv_2308_15331.isUnit_qhPrecondMatrix`,
  `Papers.arxiv_2308_15331.inv_qhPrecondMatrix`,
  `Papers.arxiv_2308_15331.precond_system_iff`.
- **Implementation identities**: `Papers.arxiv_2308_15331.qhPrecondMatrix_mul_efieMatrix_mul_eq`,
  `Papers.arxiv_2308_15331.qhPrecondMatrix_mulVec_eq_of_sub_mem_ker`,
  `Papers.arxiv_2308_15331.qhSolCurrent`, `Papers.arxiv_2308_15331.qhNonSolCurrent`,
  `Papers.arxiv_2308_15331.qhSolCurrent_add_qhNonSolCurrent`,
  `Papers.arxiv_2308_15331.mulVec_qhSolCurrent_and_qhNonSolCurrent`.

## Source correspondence

- Section II (, Eq. `\eqref{system-EFIE}`):
  `Papers.arxiv_2308_15331.efieMatrix`, `Papers.arxiv_2308_15331.efieMatrix_def`.
- Section III-B & Section IV (,
  Eqs. `\eqref{cancellation}`–`\eqref{eq:stableeq}`, Eqs. (37)–(39)):
  `Papers.arxiv_2308_15331.realMatToComplex`,
  `Papers.arxiv_2308_15331.qhSolenoidalProj_complex_mul_th_eq_zero`,
  `Papers.arxiv_2308_15331.th_mul_qhSolenoidalProj_complex_eq_zero`,
  `Papers.arxiv_2308_15331.qhNonSolenoidalProj_complex_mul_th_eq_self`,
  `Papers.arxiv_2308_15331.th_mul_qhNonSolenoidalProj_complex_eq_self`,
  `Papers.arxiv_2308_15331.qhNonSolenoidalProj_complex_mul_th_mul_eq_self`,
  `Papers.arxiv_2308_15331.qhPrecondMatrix`, `Papers.arxiv_2308_15331.qhPrecondInvMatrix`,
  `Papers.arxiv_2308_15331.qhPrecondMatrix_mul_inv`,
  `Papers.arxiv_2308_15331.qhPrecondInvMatrix_mul_self`,
  `Papers.arxiv_2308_15331.isUnit_qhPrecondMatrix`,
  `Papers.arxiv_2308_15331.inv_qhPrecondMatrix`,
  `Papers.arxiv_2308_15331.precond_system_iff`,
  `Papers.arxiv_2308_15331.qhPrecondMatrix_mul_efieMatrix_mul_eq`,
  `Papers.arxiv_2308_15331.qhPrecondMatrix_mulVec_eq_of_sub_mem_ker`,
  `Papers.arxiv_2308_15331.qhSolCurrent`, `Papers.arxiv_2308_15331.qhNonSolCurrent`,
  `Papers.arxiv_2308_15331.qhSolCurrent_add_qhNonSolCurrent`,
  `Papers.arxiv_2308_15331.mulVec_qhSolCurrent_and_qhNonSolCurrent`.

## Formalization Notes

None.
-/

public section

open Matrix

namespace Papers.arxiv_2308_15331

section ComplexEFIEAlgebra
variable {I : Type*}

/-- Complex lift `M.map Complex.ofReal : Matrix I I ℂ` of `M : Matrix I I ℝ`. -/
def realMatToComplex (M : Matrix I I ℝ) : Matrix I I ℂ := M.map Complex.ofReal
/-- Definitional expansion of `realMatToComplex`. -/
theorem realMatToComplex_def (M : Matrix I I ℝ) :
    realMatToComplex M = M.map Complex.ofReal := by rfl
@[simp, grind =] theorem realMatToComplex_apply (M : Matrix I I ℝ) (i j : I) :
    realMatToComplex M i j = (M i j : ℂ) := by rfl
@[simp, grind =] theorem realMatToComplex_zero : realMatToComplex (0 : Matrix I I ℝ) = 0 := by
  ext i j; simp
@[simp, grind =] theorem realMatToComplex_one [DecidableEq I] :
    realMatToComplex (1 : Matrix I I ℝ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
@[simp, grind =] theorem conjTranspose_realMatToComplex (M : Matrix I I ℝ) :
    (realMatToComplex M)ᴴ = realMatToComplex Mᵀ := by ext i j; simp

/-- Additivity `realMatToComplex (A + B) = realMatToComplex A + realMatToComplex B`. -/
theorem realMatToComplex_add (A B : Matrix I I ℝ) :
    realMatToComplex (A + B) = realMatToComplex A + realMatToComplex B := by ext i j; simp
/-- Multiplicativity `realMatToComplex (A * B) = realMatToComplex A * realMatToComplex B`. -/
theorem realMatToComplex_mul [Fintype I] (A B : Matrix I I ℝ) :
    realMatToComplex (A * B) = realMatToComplex A * realMatToComplex B := by
  ext i j; simp [Matrix.mul_apply]

section ScalarPotentialCancellation
variable {J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- Left annihilation `P_sol * Th = 0` when `S.rangeProjector = A.rangeProjector`. -/
theorem qhSolenoidalProj_complex_mul_th_eq_zero [DecidableEq I] (S : Matrix I J ℝ)
    (A : Matrix I K ℝ) (Gb : Matrix K K ℂ) {Th : Matrix I I ℂ}
    (hTh : Th = A.map Complex.ofReal * Gb * Aᵀ.map Complex.ofReal)
    (hrange : S.rangeProjector = A.rangeProjector) :
    realMatToComplex (qhSolenoidalProj S) * Th = 0 := by
  have hPA : qhSolenoidalProj S * A = 0 := by
    rw [qhSolenoidalProj_eq_complRangeProjector, complRangeProjector_eq_one_sub, hrange,
      ← complRangeProjector_eq_one_sub, complRangeProjector_mul_eq_zero]
  have hmap : realMatToComplex (qhSolenoidalProj S) * A.map Complex.ofReal = 0 := by
    rw [show realMatToComplex (qhSolenoidalProj S) * A.map Complex.ofReal =
      (qhSolenoidalProj S * A).map Complex.ofReal by ext i k; simp [Matrix.mul_apply], hPA]
    ext i k; simp
  rw [hTh, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hmap, Matrix.zero_mul, Matrix.zero_mul]

/-- Right annihilation `Th * P_sol = 0` when `S.rangeProjector = A.rangeProjector`. -/
theorem th_mul_qhSolenoidalProj_complex_eq_zero [DecidableEq I] (S : Matrix I J ℝ)
    (A : Matrix I K ℝ) (Gb : Matrix K K ℂ) {Th : Matrix I I ℂ}
    (hTh : Th = A.map Complex.ofReal * Gb * Aᵀ.map Complex.ofReal)
    (hrange : S.rangeProjector = A.rangeProjector) :
    Th * realMatToComplex (qhSolenoidalProj S) = 0 := by
  have hAP : Aᵀ * qhSolenoidalProj S = 0 := by
    rw [qhSolenoidalProj_eq_complRangeProjector, complRangeProjector_eq_one_sub, hrange,
      ← complRangeProjector_eq_one_sub, transpose_mul_complRangeProjector]
  have hmap : Aᵀ.map Complex.ofReal * realMatToComplex (qhSolenoidalProj S) = 0 := by
    rw [show Aᵀ.map Complex.ofReal * realMatToComplex (qhSolenoidalProj S) =
      (Aᵀ * qhSolenoidalProj S).map Complex.ofReal by ext k i; simp [Matrix.mul_apply], hAP]
    ext k i; simp
  rw [hTh, Matrix.mul_assoc, hmap, Matrix.mul_zero]

/-- Left preservation `P_nsol * Th = Th` of `Th = A_ℂ * Gb * A_ℂᵀ`. -/
theorem qhNonSolenoidalProj_complex_mul_th_eq_self (S : Matrix I J ℝ) (A : Matrix I K ℝ)
    (Gb : Matrix K K ℂ) {Th : Matrix I I ℂ}
    (hTh : Th = A.map Complex.ofReal * Gb * Aᵀ.map Complex.ofReal)
    (hrange : S.rangeProjector = A.rangeProjector) :
    realMatToComplex (qhNonSolenoidalProj S) * Th = Th := by
  classical
  rw [eq_sub_of_add_eq (by rw [← realMatToComplex_add, qhNonSolenoidalProj_add_qhSolenoidalProj,
    realMatToComplex_one] : realMatToComplex (qhNonSolenoidalProj S) + _ = 1),
    Matrix.sub_mul, Matrix.one_mul, qhSolenoidalProj_complex_mul_th_eq_zero S A Gb hTh hrange,
    sub_zero]

/-- Right preservation `Th * P_nsol = Th` of `Th = A_ℂ * Gb * A_ℂᵀ`. -/
theorem th_mul_qhNonSolenoidalProj_complex_eq_self (S : Matrix I J ℝ) (A : Matrix I K ℝ)
    (Gb : Matrix K K ℂ) {Th : Matrix I I ℂ}
    (hTh : Th = A.map Complex.ofReal * Gb * Aᵀ.map Complex.ofReal)
    (hrange : S.rangeProjector = A.rangeProjector) :
    Th * realMatToComplex (qhNonSolenoidalProj S) = Th := by
  classical
  rw [eq_sub_of_add_eq (by rw [← realMatToComplex_add, qhNonSolenoidalProj_add_qhSolenoidalProj,
    realMatToComplex_one] : realMatToComplex (qhNonSolenoidalProj S) + _ = 1),
    Matrix.mul_sub, Matrix.mul_one, th_mul_qhSolenoidalProj_complex_eq_zero S A Gb hTh hrange,
    sub_zero]

/-- Two-sided preservation `P_nsol * Th * P_nsol = Th` of `Th = A_ℂ * Gb * A_ℂᵀ`. -/
theorem qhNonSolenoidalProj_complex_mul_th_mul_eq_self (S : Matrix I J ℝ) (A : Matrix I K ℝ)
    (Gb : Matrix K K ℂ) {Th : Matrix I I ℂ}
    (hTh : Th = A.map Complex.ofReal * Gb * Aᵀ.map Complex.ofReal)
    (hrange : S.rangeProjector = A.rangeProjector) :
    realMatToComplex (qhNonSolenoidalProj S) * Th *
      realMatToComplex (qhNonSolenoidalProj S) = Th := by
  rw [qhNonSolenoidalProj_complex_mul_th_eq_self S A Gb hTh hrange,
    th_mul_qhNonSolenoidalProj_complex_eq_self S A Gb hTh hrange]

end ScalarPotentialCancellation

/-- Discretized EFIE matrix `(i k) • Ts + (1 / (i k)) • Th` at wavenumber `k : ℝ`. -/
noncomputable def efieMatrix (k : ℝ) (Ts Th : Matrix I I ℂ) : Matrix I I ℂ :=
  (Complex.I * (k : ℂ)) • Ts + (1 / (Complex.I * (k : ℂ))) • Th
/-- Definitional expansion of `efieMatrix`. -/
theorem efieMatrix_def (k : ℝ) (Ts Th : Matrix I I ℂ) :
    efieMatrix k Ts Th = (Complex.I * (k : ℂ)) • Ts + (1 / (Complex.I * (k : ℂ))) • Th := by rfl
/-- Quasi-Helmholtz preconditioning matrix `(i √(k / C)) • P_nsol + √(C / k) • P_sol`. -/
noncomputable def qhPrecondMatrix (k C : ℝ) (P_nsol P_sol : Matrix I I ℂ) : Matrix I I ℂ :=
  (Complex.I * (Real.sqrt (k / C) : ℂ)) • P_nsol + (Real.sqrt (C / k) : ℂ) • P_sol
/-- Definitional expansion of `qhPrecondMatrix`. -/
theorem qhPrecondMatrix_def (k C : ℝ) (P_nsol P_sol : Matrix I I ℂ) :
    qhPrecondMatrix k C P_nsol P_sol =
      (Complex.I * (Real.sqrt (k / C) : ℂ)) • P_nsol + (Real.sqrt (C / k) : ℂ) • P_sol := by rfl
/-- Explicit inverse `(-i √(C / k)) • P_nsol + √(k / C) • P_sol` of `qhPrecondMatrix`. -/
noncomputable def qhPrecondInvMatrix (k C : ℝ) (P_nsol P_sol : Matrix I I ℂ) : Matrix I I ℂ :=
  (-Complex.I * (Real.sqrt (C / k) : ℂ)) • P_nsol + (Real.sqrt (k / C) : ℂ) • P_sol
/-- Definitional expansion of `qhPrecondInvMatrix`. -/
theorem qhPrecondInvMatrix_def (k C : ℝ) (P_nsol P_sol : Matrix I I ℂ) :
    qhPrecondInvMatrix k C P_nsol P_sol =
      (-Complex.I * (Real.sqrt (C / k) : ℂ)) • P_nsol + (Real.sqrt (k / C) : ℂ) • P_sol := by rfl
/-- Solenoidal current post-processing component `√(C / k) • (P_sol *ᵥ y)`. -/
noncomputable def qhSolCurrent [Fintype I] (k C : ℝ) (P_sol : Matrix I I ℂ) (y : I → ℂ) : I → ℂ :=
  (Real.sqrt (C / k) : ℂ) • (P_sol *ᵥ y)
/-- Definitional expansion of `qhSolCurrent`. -/
theorem qhSolCurrent_def [Fintype I] (k C : ℝ) (P_sol : Matrix I I ℂ) (y : I → ℂ) :
    qhSolCurrent k C P_sol y = (Real.sqrt (C / k) : ℂ) • (P_sol *ᵥ y) := by rfl
/-- Non-solenoidal current post-processing component `(i √(k / C)) • (P_nsol *ᵥ y)`. -/
noncomputable def qhNonSolCurrent [Fintype I] (k C : ℝ) (P_nsol : Matrix I I ℂ) (y : I → ℂ) :
    I → ℂ := (Complex.I * (Real.sqrt (k / C) : ℂ)) • (P_nsol *ᵥ y)
/-- Definitional expansion of `qhNonSolCurrent`. -/
theorem qhNonSolCurrent_def [Fintype I] (k C : ℝ) (P_nsol : Matrix I I ℂ) (y : I → ℂ) :
    qhNonSolCurrent k C P_nsol y = (Complex.I * (Real.sqrt (k / C) : ℂ)) • (P_nsol *ᵥ y) := by rfl

section PrecondCurrentIdentities
variable [Fintype I]

/-- Static-subtracted RHS identity when `P_sol *ᵥ (e - e_sub) = 0`. -/
theorem qhPrecondMatrix_mulVec_eq_of_sub_mem_ker (k C : ℝ) (P_nsol P_sol : Matrix I I ℂ)
    {e e_sub : I → ℂ} (hsub : P_sol *ᵥ (e - e_sub) = 0) :
    qhPrecondMatrix k C P_nsol P_sol *ᵥ e =
      (Complex.I * (Real.sqrt (k / C) : ℂ)) • (P_nsol *ᵥ e) +
        (Real.sqrt (C / k) : ℂ) • (P_sol *ᵥ e_sub) := by
  rw [qhPrecondMatrix_def, add_mulVec, smul_mulVec, smul_mulVec,
    sub_eq_zero.mp (by rwa [← mulVec_sub] : P_sol *ᵥ e - P_sol *ᵥ e_sub = 0)]

/-- Current splitting `qhSolCurrent + qhNonSolCurrent = qhPrecondMatrix k C P_nsol P_sol *ᵥ y`. -/
theorem qhSolCurrent_add_qhNonSolCurrent (k C : ℝ) (P_nsol P_sol : Matrix I I ℂ) (y : I → ℂ) :
    qhSolCurrent k C P_sol y + qhNonSolCurrent k C P_nsol y =
      qhPrecondMatrix k C P_nsol P_sol *ᵥ y := by
  rw [qhPrecondMatrix_def, add_mulVec, smul_mulVec, smul_mulVec, qhSolCurrent_def,
    qhNonSolCurrent_def, add_comm]

/-- Projector invariance and mutual annihilation of `qhSolCurrent` and `qhNonSolCurrent`. -/
theorem mulVec_qhSolCurrent_and_qhNonSolCurrent (k C : ℝ) {P_nsol P_sol : Matrix I I ℂ}
    (hnsol_idem : P_nsol * P_nsol = P_nsol) (hsol_idem : P_sol * P_sol = P_sol)
    (horth₁ : P_nsol * P_sol = 0) (horth₂ : P_sol * P_nsol = 0) (y : I → ℂ) :
    P_nsol *ᵥ qhSolCurrent k C P_sol y = 0 ∧
      P_sol *ᵥ qhSolCurrent k C P_sol y = qhSolCurrent k C P_sol y ∧
      P_sol *ᵥ qhNonSolCurrent k C P_nsol y = 0 ∧
      P_nsol *ᵥ qhNonSolCurrent k C P_nsol y = qhNonSolCurrent k C P_nsol y :=
  ⟨by rw [qhSolCurrent_def, mulVec_smul, mulVec_mulVec, horth₁, zero_mulVec, smul_zero],
    by rw [qhSolCurrent_def, mulVec_smul, mulVec_mulVec, hsol_idem],
    by rw [qhNonSolCurrent_def, mulVec_smul, mulVec_mulVec, horth₂, zero_mulVec, smul_zero],
    by rw [qhNonSolCurrent_def, mulVec_smul, mulVec_mulVec, hnsol_idem]⟩

end PrecondCurrentIdentities

section PrecondAlgebra
variable [Fintype I] [DecidableEq I]

private lemma sqrt_div_mul_sqrt_div {k C : ℝ} (hk : 0 < k) (hC : 0 < C) :
    Real.sqrt (k / C) * Real.sqrt (C / k) = 1 := by
  rw [← Real.sqrt_mul (div_nonneg hk.le hC.le)]
  have hmul : k / C * (C / k) = 1 := by have := hk.ne'; have := hC.ne'; field_simp
  rw [hmul, Real.sqrt_one]

section InverseAndSystem
variable {k C : ℝ} (hk : 0 < k) (hC : 0 < C) {P_nsol P_sol : Matrix I I ℂ}
  (hpart : P_nsol + P_sol = 1) (hnsol_idem : P_nsol * P_nsol = P_nsol)
  (hsol_idem : P_sol * P_sol = P_sol) (horth₁ : P_nsol * P_sol = 0) (horth₂ : P_sol * P_nsol = 0)
include hk hC hpart hnsol_idem hsol_idem horth₁ horth₂

/-- Right-inverse law `P * P_inv = 1` for `qhPrecondMatrix` and `qhPrecondInvMatrix`. -/
theorem qhPrecondMatrix_mul_inv :
    qhPrecondMatrix k C P_nsol P_sol * qhPrecondInvMatrix k C P_nsol P_sol = 1 := by
  have hsq : ((Real.sqrt (k / C) : ℂ) * (Real.sqrt (C / k) : ℂ)) = 1 := by
    rw [← Complex.ofReal_mul, sqrt_div_mul_sqrt_div hk hC, Complex.ofReal_one]
  have hc₁ : (Complex.I * (Real.sqrt (k / C) : ℂ)) * (-Complex.I * (Real.sqrt (C / k) : ℂ)) = 1 :=
    calc (Complex.I * (Real.sqrt (k / C) : ℂ)) * (-Complex.I * (Real.sqrt (C / k) : ℂ))
        = (-Complex.I ^ 2) * ((Real.sqrt (k / C) : ℂ) * (Real.sqrt (C / k) : ℂ)) := by ring
      _ = 1 := by rw [Complex.I_sq, hsq]; ring
  rw [qhPrecondMatrix_def, qhPrecondInvMatrix_def, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [smul_mul_smul_comm, hnsol_idem, hsol_idem, horth₁, horth₂, smul_zero, add_zero,
    zero_add, hc₁, mul_comm (Real.sqrt (C / k) : ℂ), hsq, one_smul, hpart]

/-- Left-inverse law `P_inv * P = 1` for `qhPrecondInvMatrix` and `qhPrecondMatrix`. -/
theorem qhPrecondInvMatrix_mul_self :
    qhPrecondInvMatrix k C P_nsol P_sol * qhPrecondMatrix k C P_nsol P_sol = 1 :=
  _root_.mul_eq_one_comm.mp
    (qhPrecondMatrix_mul_inv hk hC hpart hnsol_idem hsol_idem horth₁ horth₂)

/-- Invertibility `IsUnit (qhPrecondMatrix k C P_nsol P_sol)` for `0 < k` and `0 < C`. -/
theorem isUnit_qhPrecondMatrix : IsUnit (qhPrecondMatrix k C P_nsol P_sol) :=
  ⟨⟨_, _, qhPrecondMatrix_mul_inv hk hC hpart hnsol_idem hsol_idem horth₁ horth₂,
    qhPrecondInvMatrix_mul_self hk hC hpart hnsol_idem hsol_idem horth₁ horth₂⟩, rfl⟩

/-- Explicit matrix inverse of `qhPrecondMatrix k C P_nsol P_sol`. -/
theorem inv_qhPrecondMatrix :
    (qhPrecondMatrix k C P_nsol P_sol)⁻¹ = qhPrecondInvMatrix k C P_nsol P_sol :=
  Matrix.inv_eq_right_inv
    (qhPrecondMatrix_mul_inv hk hC hpart hnsol_idem hsol_idem horth₁ horth₂)

/-- Equivalence `(P * T * P) *ᵥ y = P *ᵥ e ∧ j = P *ᵥ y ↔ T *ᵥ j = e ∧ y = P_inv *ᵥ j`. -/
theorem precond_system_iff (T : Matrix I I ℂ) (e j y : I → ℂ) :
    let P := qhPrecondMatrix k C P_nsol P_sol
    let P_inv := qhPrecondInvMatrix k C P_nsol P_sol
    ((P * T * P) *ᵥ y = P *ᵥ e ∧ j = P *ᵥ y) ↔ (T *ᵥ j = e ∧ y = P_inv *ᵥ j) := by
  intro P P_inv
  have hPP := qhPrecondMatrix_mul_inv hk hC hpart hnsol_idem hsol_idem horth₁ horth₂
  have hP'P := qhPrecondInvMatrix_mul_self hk hC hpart hnsol_idem hsol_idem horth₁ horth₂
  refine ⟨fun ⟨hsys, hj⟩ ↦ ?_, fun ⟨hTj, hy⟩ ↦ ?_⟩
  · subst hj; refine ⟨?_, by rw [mulVec_mulVec, hP'P, one_mulVec]⟩
    calc T *ᵥ (P *ᵥ y) = (P_inv * P) *ᵥ (T *ᵥ (P *ᵥ y)) := by rw [hP'P, one_mulVec]
      _ = P_inv *ᵥ ((P * T * P) *ᵥ y) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = (P_inv * P) *ᵥ e := by rw [hsys, mulVec_mulVec]
      _ = e := by rw [hP'P, one_mulVec]
  · subst hy; have hj : P *ᵥ (P_inv *ᵥ j) = j := by rw [mulVec_mulVec, hPP, one_mulVec]
    refine ⟨?_, hj.symm⟩
    calc (P * T * P) *ᵥ (P_inv *ᵥ j) = (P * T * (P * P_inv)) *ᵥ j := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = P *ᵥ (T *ᵥ j) := by rw [hPP, Matrix.mul_one, ← mulVec_mulVec]
      _ = P *ᵥ e := by rw [hTj]

end InverseAndSystem

/-- Cancellation-enforced 5-term expansion of `P * efieMatrix k Ts Th * P`. -/
theorem qhPrecondMatrix_mul_efieMatrix_mul_eq {k C : ℝ} (hk : 0 < k) (hC : 0 < C)
    {P_nsol P_sol Ts Th : Matrix I I ℂ} (hpart : P_nsol + P_sol = 1)
    (hTh_left : P_sol * Th = 0) (hTh_right : Th * P_sol = 0) :
    let P := qhPrecondMatrix k C P_nsol P_sol
    P * efieMatrix k Ts Th * P =
      (Complex.I * (C : ℂ)) • (P_sol * Ts * P_sol) + (Complex.I / (C : ℂ)) • Th -
        (k : ℂ) • (P_sol * Ts * P_nsol) - (k : ℂ) • (P_nsol * Ts * P_sol) -
        (Complex.I * (k : ℂ) ^ 2 / (C : ℂ)) • (P_nsol * Ts * P_nsol) := by
  intro P
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
  set u : ℂ := (Real.sqrt (k / C) : ℂ)
  set v : ℂ := (Real.sqrt (C / k) : ℂ)
  have huv : u * v = 1 := by
    dsimp only [u, v]; rw [← Complex.ofReal_mul, sqrt_div_mul_sqrt_div hk hC, Complex.ofReal_one]
  have hu2 : u * u = (k : ℂ) / (C : ℂ) := by
    dsimp only [u]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg hk.le hC.le),
      Complex.ofReal_div]
  have hv2 : v * v = (C : ℂ) / (k : ℂ) := by
    dsimp only [v]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg hC.le hk.le),
      Complex.ofReal_div]
  have hTh_l : P_nsol * Th = Th := by
    rw [eq_sub_of_add_eq hpart, Matrix.sub_mul, Matrix.one_mul, hTh_left, sub_zero]
  have hTh_r : Th * P_nsol = Th := by
    rw [eq_sub_of_add_eq hpart, Matrix.mul_sub, Matrix.mul_one, hTh_right, sub_zero]
  have hPThP : P * ((1 / (Complex.I * (k : ℂ))) • Th) * P = (Complex.I / (C : ℂ)) • Th := by
    dsimp only [P]; rw [qhPrecondMatrix_def]; change ((Complex.I * u) • P_nsol + v • P_sol) * _ *
      ((Complex.I * u) • P_nsol + v • P_sol) = _
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hTh_l, hTh_r, hTh_left, hTh_right, smul_zero, add_zero]
    congr 1; rw [show Complex.I * u * (1 / (Complex.I * (k : ℂ)) * (Complex.I * u)) =
      1 / (Complex.I * (k : ℂ)) * (Complex.I ^ 2 * (u * u)) by ring, Complex.I_sq, hu2]
    field_simp; rw [Complex.I_sq]
  have hPTsP : P * ((Complex.I * (k : ℂ)) • Ts) * P =
      (Complex.I * (C : ℂ)) • (P_sol * Ts * P_sol) - (k : ℂ) • (P_sol * Ts * P_nsol) -
        (k : ℂ) • (P_nsol * Ts * P_sol) -
        (Complex.I * (k : ℂ) ^ 2 / (C : ℂ)) • (P_nsol * Ts * P_nsol) := by
    dsimp only [P]; rw [qhPrecondMatrix_def]; change ((Complex.I * u) • P_nsol + v • P_sol) * _ *
      ((Complex.I * u) • P_nsol + v • P_sol) = _
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_smul]
    have c1 : Complex.I * u * (Complex.I * (k : ℂ) * (Complex.I * u)) =
        -(Complex.I * (k : ℂ) ^ 2 / (C : ℂ)) := by
      calc Complex.I * u * (Complex.I * (k : ℂ) * (Complex.I * u))
          = Complex.I ^ 2 * Complex.I * (k : ℂ) * (u * u) := by ring
        _ = -(Complex.I * (k : ℂ) ^ 2 / (C : ℂ)) := by rw [Complex.I_sq, hu2]; ring
    have c2 : Complex.I * u * (Complex.I * (k : ℂ) * v) = -(k : ℂ) := by
      calc Complex.I * u * (Complex.I * (k : ℂ) * v) = Complex.I ^ 2 * (k : ℂ) * (u * v) := by ring
        _ = -(k : ℂ) := by rw [Complex.I_sq, huv]; ring
    have c3 : v * (Complex.I * (k : ℂ) * (Complex.I * u)) = -(k : ℂ) := by
      calc v * (Complex.I * (k : ℂ) * (Complex.I * u))
          = Complex.I ^ 2 * (k : ℂ) * (u * v) := by ring
        _ = -(k : ℂ) := by rw [Complex.I_sq, huv]; ring
    have c4 : v * (Complex.I * (k : ℂ) * v) = Complex.I * (C : ℂ) := by
      calc v * (Complex.I * (k : ℂ) * v) = Complex.I * (k : ℂ) * (v * v) := by ring
        _ = Complex.I * (C : ℂ) := by rw [hv2]; field_simp
    rw [c1, c2, c3, c4, neg_smul, neg_smul, neg_smul]; abel
  rw [efieMatrix_def, Matrix.mul_add, Matrix.add_mul, hPTsP, hPThP]; abel

end PrecondAlgebra
end ComplexEFIEAlgebra

end Papers.arxiv_2308_15331
