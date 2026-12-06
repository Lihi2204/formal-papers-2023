module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Viktor Linders, Mark Carpenter, and
Jan Nordström, "A superconvergent stencil-adaptive SBP-SAT finite difference scheme",
arXiv:2307.14034 (v1), https://arxiv.org/abs/2307.14034. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.SummationByParts.Operator
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Stability of Stencil-Adaptive SBP-SAT Schemes

Formalization of the general SPD-norm, diagonal-norm, and consistent summation-by-parts (SBP)
framework, the one-dimensional linear advection model, periodic multi-block SBP-SAT conservation and
energy stability estimates, transmission conditions across norm shifts, and piecewise-adaptive
stability results.

## Main declarations

- `Papers.arxiv_2307_14034`:
  - `IsSBPOperator`, `sbpDiffMatrix`, `mul_sbpDiffMatrix`, `mulVec_sbpDiffMatrix`,
    `IsSBPOperator.dotProduct_mulVec_add_symm`, `IsSBPOperator.two_mul_dotProduct_mulVec`,
    `pNormSq`, `pNormSq_nonneg`, `pNormSq_eq_zero_iff`, `hasDerivAt_pNormSq`,
    `pNormSq_diagonal_eq_weightedNormSq`, `IsDiagSBPOperator`, `isDiagSBPOperator_iff`,
    `IsDiagSBPOperator.isFSBPOperator_bot`, `isDiagSBPOperator_iff_isFSBPOperator_bot`,
    `IsConsistentSBPOperator`, `IsConsistentSBPOperator.q_mulVec_one`,
    `IsConsistentSBPOperator.q_mulVec_grid`, `IsConsistentSBPOperator.isFSBPOperator_affine`,
    `isConsistentSBPOperator_diagonal_iff_isFSBPOperator_affine`.
  - `IsAdvectionSolution`, `isAdvectionSolution_sub`, `periodic_sub_of_periodic`,
    `advectionTestProfile`, `advectionTestSol`, `periodic_advectionTestProfile`,
    `contDiff_advectionTestProfile`, `isAdvectionSolution_advectionTestSol`.
  - `prevBlock`, `nextBlock`, `nextBlockEquiv`, `sum_nextBlock`, `sum_prevBlock`, `sbpSatRHS`,
    `sbpSatRHS_one`, `totalDiscreteMassSBP`, `totalDiscreteEnergy`,
    `sum_one_dotProduct_sbpSatRHS`, `hasDerivAt_totalDiscreteMassSBP`,
    `hasDerivAt_totalDiscreteMassSBP_sbpSat`, `sum_two_mul_dotProduct_sbpSatRHS`,
    `hasDerivAt_totalDiscreteEnergy_sbpSat`, `deriv_totalDiscreteEnergy_sbpSat_nonpos`,
    `totalDiscreteEnergy_le_of_sbpSat`.
  - `pNormSq_le_iff_posSemidef_sub`, `totalDiscreteEnergy_le_iff_posSemidef_sub`,
    `totalDiscreteEnergy_le_of_sbpSat_shift`, `IsConsistentSBPOperator.one_dotProduct_mulVec_one`,
    `consistent_sub_one_dotProduct_one_eq_zero`, `consistent_diag_posSemidef_sub_iff_eq`,
    `consistent_diag_energy_retained_iff_eq`,
    `consistent_diag_totalDiscreteEnergy_retained_iff_eq`, `sharpnessGrid`, `sharpnessQ`,
    `sharpnessP`, `sharpnessPStar`, `isConsistentSBPOperator_sharpnessP`,
    `isConsistentSBPOperator_sharpnessPStar`, `sharpnessP_not_isDiag`, `sharpnessPStar_not_isDiag`,
    `sharpnessP_ne_sharpnessPStar`, `posSemidef_sharpnessP_sub_sharpnessPStar`,
    `one_dotProduct_sharpnessP_sub_sharpnessPStar`,
    `totalDiscreteEnergy_le_of_piecewise_sbpSat`, `lundquistTransmission`,
    `isUnit_one_add_inv_mul_diagonal`, `lundquistTransmission_diagonal_apply`,
    `pNormSq_lundquistTransmission_sub`, `pNormSq_lundquistTransmission_le`.

## Source correspondence

- `arXiv_version.tex` (`arXiv:2307.14034v1`):
  - **Section 1 (lines 81–88)**: `IsSBPOperator`, `sbpDiffMatrix`, `mul_sbpDiffMatrix`,
    `mulVec_sbpDiffMatrix`, `IsSBPOperator.two_mul_dotProduct_mulVec`, `IsDiagSBPOperator`,
    `IsConsistentSBPOperator`.
  - **Section 2 (Eq. (1), lines 99–105)**: `IsAdvectionSolution`,
    `isAdvectionSolution_sub`, `periodic_sub_of_periodic`.
  - **Section 2 (lines 109–120)**: `prevBlock`, `nextBlock`,
    `nextBlockEquiv`, `sbpSatRHS`, `sbpSatRHS_one`, `totalDiscreteMassSBP`,
    `totalDiscreteEnergy`, `sum_one_dotProduct_sbpSatRHS`,
    `hasDerivAt_totalDiscreteMassSBP_sbpSat`, `sum_two_mul_dotProduct_sbpSatRHS`,
    `hasDerivAt_totalDiscreteEnergy_sbpSat`, `deriv_totalDiscreteEnergy_sbpSat_nonpos`,
    `totalDiscreteEnergy_le_of_sbpSat`.
  - **Section 2 (Eq. (3), lines 121–127)**: `pNormSq_le_iff_posSemidef_sub`,
    `totalDiscreteEnergy_le_iff_posSemidef_sub`, `totalDiscreteEnergy_le_of_sbpSat_shift`.
  - **Section 2 (Proposition 1, lines 130–145)**:
    `IsConsistentSBPOperator.one_dotProduct_mulVec_one`,
    `consistent_sub_one_dotProduct_one_eq_zero`, `consistent_diag_posSemidef_sub_iff_eq`,
    `consistent_diag_energy_retained_iff_eq`,
    `consistent_diag_totalDiscreteEnergy_retained_iff_eq`, and the two-node non-diagonal
    sharpness witnesses `sharpnessP`, `sharpnessPStar`.
  - **Section 2 (line 147)**: `totalDiscreteEnergy_le_of_piecewise_sbpSat`.
  - **Section 2 (line 149)**: `lundquistTransmission`, `isUnit_one_add_inv_mul_diagonal`,
    `lundquistTransmission_diagonal_apply`, `pNormSq_lundquistTransmission_sub`,
    `pNormSq_lundquistTransmission_le`.
  - **Section 4 (line 213)**: `advectionTestProfile`, `advectionTestSol`,
    `periodic_advectionTestProfile`, `contDiff_advectionTestProfile`,
    `isAdvectionSolution_advectionTestSol`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_14034

open NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### Private Matrix and Summation Helpers -/

private lemma mulVec_nonsing_inv_cancel {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hP : IsUnit P) (v : Fin (N + 1) → ℝ) : P *ᵥ (P⁻¹ *ᵥ v) = v := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hdet, Matrix.one_mulVec]

private lemma nonsing_inv_mulVec_cancel {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hP : IsUnit P) (v : Fin (N + 1) → ℝ) : P⁻¹ *ᵥ (P *ᵥ v) = v := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hdet, Matrix.one_mulVec]

private lemma sbpBoundaryOp_bilinear_succ {N : ℕ} (u v : Fin (N + 1) → ℝ) :
    u ⬝ᵥ (sbpBoundaryOp (N + 1) *ᵥ v) =
      u (Fin.last N) * v (Fin.last N) - u 0 * v 0 := by
  rw [sbpBoundaryOp_dotProduct_mulVec, boundary_bilinear_eq (Nat.succ_pos N)]
  have hlast : (⟨N + 1 - 1, by omega⟩ : Fin (N + 1)) = Fin.last N :=
    Fin.ext (Nat.add_sub_cancel N 1)
  have hzero : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = 0 := rfl
  rw [hlast, hzero]

/-! ### 1. General SPD-Norm, Diagonal-Norm, and Consistent SBP Operators -/

section GeneralSBP

/-- Predicate asserting that `(P, Q)` is a summation-by-parts (SBP) operator on `N + 1` nodes
(`1 ≤ N`, `P` symmetric positive-definite, and `Q + Qᵀ = Rᵀ B R`). -/
@[expose, nolint defsWithUnderscore]
def IsSBPOperator {N : ℕ} (P Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Prop :=
  1 ≤ N ∧ P.PosDef ∧ Q + Qᵀ = sbpBoundaryOp (N + 1)

theorem isSBPOperator_def {N : ℕ} (P Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsSBPOperator P Q = (1 ≤ N ∧ P.PosDef ∧ Q + Qᵀ = sbpBoundaryOp (N + 1)) := by rfl

@[simp, grind =]
theorem isSBPOperator_iff {N : ℕ} (P Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsSBPOperator P Q ↔ 1 ≤ N ∧ P.PosDef ∧ Q + Qᵀ = sbpBoundaryOp (N + 1) := Iff.rfl

namespace IsSBPOperator

variable {N : ℕ} {P Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}

/-- An SBP operator has at least two nodes (`1 ≤ N`). -/
theorem one_le (h : IsSBPOperator P Q) : 1 ≤ N := h.1

/-- An SBP operator has `2 ≤ N + 1` nodes. -/
theorem two_le (h : IsSBPOperator P Q) : 2 ≤ N + 1 := Nat.succ_le_succ h.1

/-- The norm matrix `P` of an SBP operator is positive definite. -/
theorem posDef (h : IsSBPOperator P Q) : P.PosDef := h.2.1

/-- The norm matrix `P` of an SBP operator is symmetric. -/
theorem isSymm (h : IsSBPOperator P Q) : P.IsSymm := h.2.1.isHermitian.isSymm

/-- The norm matrix `P` of an SBP operator is invertible. -/
theorem isUnit (h : IsSBPOperator P Q) : IsUnit P := h.2.1.isUnit

/-- The stiffness matrix `Q` satisfies the summation-by-parts identity `Q + Qᵀ = Rᵀ B R`. -/
theorem sbp_eq (h : IsSBPOperator P Q) : Q + Qᵀ = sbpBoundaryOp (N + 1) := h.2.2

end IsSBPOperator

/-- Differentiation matrix `D = P⁻¹ Q` associated with norm matrix `P` and stiffness matrix `Q`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sbpDiffMatrix {N : ℕ}
    (P Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  P⁻¹ * Q

theorem sbpDiffMatrix_def {N : ℕ} (P Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    sbpDiffMatrix P Q = P⁻¹ * Q := by rfl

/-- When `P` is positive definite, multiplying `sbpDiffMatrix P Q` on the left by `P` recovers `Q`.
-/
theorem mul_sbpDiffMatrix {N : ℕ} {P Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hP : P.PosDef) :
    P * sbpDiffMatrix P Q = Q := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  rw [sbpDiffMatrix_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hdet, Matrix.one_mul]

/-- When `P` is positive definite, `P *ᵥ (sbpDiffMatrix P Q *ᵥ u) = Q *ᵥ u`. -/
theorem mulVec_sbpDiffMatrix {N : ℕ} {P Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hP : P.PosDef)
    (u : Fin (N + 1) → ℝ) : P *ᵥ (sbpDiffMatrix P Q *ᵥ u) = Q *ᵥ u := by
  rw [Matrix.mulVec_mulVec, mul_sbpDiffMatrix hP]

/-- Bilinear integration-by-parts identity for any SBP operator:
`u ⬝ᵥ (Q *ᵥ v) + v ⬝ᵥ (Q *ᵥ u) = u (Fin.last N) * v (Fin.last N) - u 0 * v 0`. -/
theorem IsSBPOperator.dotProduct_mulVec_add_symm {N : ℕ}
    {P Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (h : IsSBPOperator P Q)
    (u v : Fin (N + 1) → ℝ) :
    u ⬝ᵥ (Q *ᵥ v) + v ⬝ᵥ (Q *ᵥ u) = u (Fin.last N) * v (Fin.last N) - u 0 * v 0 := by
  have hswap : v ⬝ᵥ (Q *ᵥ u) = u ⬝ᵥ (Qᵀ *ᵥ v) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hswap, ← dotProduct_add, ← Matrix.add_mulVec, h.sbp_eq, sbpBoundaryOp_bilinear_succ]

/-- Volume quadratic identity for any SBP operator:
`2 * (u ⬝ᵥ (Q *ᵥ u)) = (u (Fin.last N)) ^ 2 - (u 0) ^ 2`. -/
theorem IsSBPOperator.two_mul_dotProduct_mulVec {N : ℕ}
    {P Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (h : IsSBPOperator P Q)
    (u : Fin (N + 1) → ℝ) :
    2 * (u ⬝ᵥ (Q *ᵥ u)) = (u (Fin.last N)) ^ 2 - (u 0) ^ 2 := by
  have hbil := h.dotProduct_mulVec_add_symm u u
  linarith

/-- Squared discrete `P`-norm `‖v‖_P^2 = vᵀ P v`. -/
@[nolint defsWithUnderscore]
def pNormSq {N : ℕ} (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (v : Fin (N + 1) → ℝ) : ℝ :=
  v ⬝ᵥ (P *ᵥ v)

theorem pNormSq_def {N : ℕ} (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (v : Fin (N + 1) → ℝ) :
    pNormSq P v = v ⬝ᵥ (P *ᵥ v) := by rfl

@[simp, grind =]
theorem pNormSq_zero {N : ℕ} (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : pNormSq P 0 = 0 := by
  simp [pNormSq_def]

@[simp, grind =]
theorem pNormSq_neg {N : ℕ} (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (v : Fin (N + 1) → ℝ) :
    pNormSq P (-v) = pNormSq P v := by
  simp [pNormSq_def, Matrix.mulVec_neg]

/-- Scaling property `‖c • v‖_P^2 = c^2 * ‖v‖_P^2`. -/
theorem pNormSq_smul {N : ℕ} (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (c : ℝ)
    (v : Fin (N + 1) → ℝ) : pNormSq P (c • v) = c ^ 2 * pNormSq P v := by
  simp only [pNormSq_def, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- Non-negativity of `pNormSq` for a positive semidefinite matrix `P`. -/
theorem pNormSq_nonneg_of_posSemidef {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hP : P.PosSemidef) (v : Fin (N + 1) → ℝ) : 0 ≤ pNormSq P v := by
  simpa only [pNormSq_def, star_trivial] using hP.dotProduct_mulVec_nonneg v

/-- Non-negativity of `pNormSq` for a positive definite matrix `P`. -/
theorem pNormSq_nonneg {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hP : P.PosDef)
    (v : Fin (N + 1) → ℝ) : 0 ≤ pNormSq P v :=
  pNormSq_nonneg_of_posSemidef hP.posSemidef v

/-- Strict positivity of `pNormSq` on nonzero vectors when `P` is positive definite. -/
theorem pNormSq_pos {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hP : P.PosDef)
    {v : Fin (N + 1) → ℝ} (hv : v ≠ 0) : 0 < pNormSq P v := by
  simpa only [pNormSq_def, star_trivial] using hP.dotProduct_mulVec_pos hv

/-- Definiteness of `pNormSq` when `P` is positive definite: `‖v‖_P^2 = 0 ↔ v = 0`. -/
theorem pNormSq_eq_zero_iff {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hP : P.PosDef)
    (v : Fin (N + 1) → ℝ) : pNormSq P v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    by_contra hne
    exact (pNormSq_pos hP hne).ne' hv
  · rintro rfl
    exact pNormSq_zero P

/-- Time-derivative chain rule for `pNormSq P (u τ)` when `P` is symmetric. -/
theorem hasDerivAt_pNormSq {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hP : P.IsSymm)
    {u : ℝ → Fin (N + 1) → ℝ} {u' : Fin (N + 1) → ℝ} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun τ ↦ u τ i) (u' i) t) :
    HasDerivAt (fun τ ↦ pNormSq P (u τ)) (2 * (u t ⬝ᵥ (P *ᵥ u'))) t := by
  have hsum :
      (fun τ ↦ pNormSq P (u τ)) =
        fun τ ↦ ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), P i j * (u τ i * u τ j) := by
    ext τ
    simp only [pNormSq_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  have hterm : ∀ i j : Fin (N + 1),
      HasDerivAt (fun τ ↦ P i j * (u τ i * u τ j))
        (P i j * (u' i * u t j + u t i * u' j)) t := fun i j ↦
    ((hu i).mul (hu j)).const_mul (P i j)
  have hderiv := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm i j
  have hval :
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), P i j * (u' i * u t j + u t i * u' j) =
        2 * (u t ⬝ᵥ (P *ᵥ u')) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hswap :
        ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), P i j * (u' i * u t j) =
          ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), P i j * (u t i * u' j) := by
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hP.apply j i]
      ring
    rw [hswap, ← two_mul]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rwa [hval] at hderiv

/-- Compatibility of `pNormSq` on diagonal matrices with `weightedNormSq`. -/
@[simp, grind =]
theorem pNormSq_diagonal_eq_weightedNormSq {N : ℕ} (p v : Fin (N + 1) → ℝ) :
    pNormSq (Matrix.diagonal p) v = weightedNormSq p v := by
  rw [pNormSq_def, ← weightedInner_eq_dotProduct, weightedNormSq_def]

/-- Predicate asserting that `(p, Q)` is a diagonal-norm SBP operator on `N + 1` nodes. -/
@[expose, nolint defsWithUnderscore]
def IsDiagSBPOperator {N : ℕ} (p : Fin (N + 1) → ℝ)
    (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Prop :=
  IsSBPOperator (Matrix.diagonal p) Q

theorem isDiagSBPOperator_def {N : ℕ} (p : Fin (N + 1) → ℝ)
    (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsDiagSBPOperator p Q = IsSBPOperator (Matrix.diagonal p) Q := by rfl

@[simp, grind =]
theorem isDiagSBPOperator_iff {N : ℕ} (p : Fin (N + 1) → ℝ)
    (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsDiagSBPOperator p Q ↔ 1 ≤ N ∧ (∀ i, 0 < p i) ∧ Q + Qᵀ = sbpBoundaryOp (N + 1) := by
  rw [isDiagSBPOperator_def, isSBPOperator_iff, Matrix.posDef_diagonal_iff]

/-- Every diagonal-norm SBP operator induces a trivial-space (`⊥`) FSBP operator on any grid `x`.
-/
theorem IsDiagSBPOperator.isFSBPOperator_bot {N : ℕ} {p : Fin (N + 1) → ℝ}
    {Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (h : IsDiagSBPOperator p Q)
    (x : Fin (N + 1) → ℝ) :
    IsFSBPOperator ⊥ x p (sbpDiffMatrix (Matrix.diagonal p) Q) := by
  rw [isDiagSBPOperator_iff] at h
  have hdiagPos : (Matrix.diagonal p).PosDef := Matrix.posDef_diagonal_iff.mpr h.2.1
  have hstiff : stiffnessMatrix p (sbpDiffMatrix (Matrix.diagonal p) Q) = Q := by
    rw [stiffnessMatrix_def, mul_sbpDiffMatrix hdiagPos]
  rw [isFSBPOperator_iff, hstiff]
  refine ⟨?_, h.2.1, h.2.2⟩
  intro u hu
  rw [Submodule.mem_bot] at hu
  subst hu
  ext i
  simp [nodalDeriv_apply]

/-- For `1 ≤ N`, `IsDiagSBPOperator p Q` is equivalent to `IsFSBPOperator ⊥ x p (P⁻¹ Q)`. -/
theorem isDiagSBPOperator_iff_isFSBPOperator_bot {N : ℕ} (hN : 1 ≤ N) (x p : Fin (N + 1) → ℝ)
    (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsDiagSBPOperator p Q ↔ IsFSBPOperator ⊥ x p (sbpDiffMatrix (Matrix.diagonal p) Q) := by
  constructor
  · intro h
    exact h.isFSBPOperator_bot x
  · intro h
    rw [isFSBPOperator_iff] at h
    have hdiagPos : (Matrix.diagonal p).PosDef := Matrix.posDef_diagonal_iff.mpr h.2.1
    have hstiff : stiffnessMatrix p (sbpDiffMatrix (Matrix.diagonal p) Q) = Q := by
      rw [stiffnessMatrix_def, mul_sbpDiffMatrix hdiagPos]
    rw [hstiff] at h
    exact (isDiagSBPOperator_iff p Q).mpr ⟨hN, h.2.1, h.2.2⟩

/-- Predicate asserting that `(P, Q)` is a consistent SBP operator on grid `x`, i.e., it is an SBP
operator satisfying `D 1 = 0` and `D x = 1` where `D = P⁻¹ Q`. -/
@[expose, nolint defsWithUnderscore]
def IsConsistentSBPOperator {N : ℕ} (x : Fin (N + 1) → ℝ)
    (P Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Prop :=
  IsSBPOperator P Q ∧ sbpDiffMatrix P Q *ᵥ 1 = 0 ∧ sbpDiffMatrix P Q *ᵥ x = 1

theorem isConsistentSBPOperator_def {N : ℕ} (x : Fin (N + 1) → ℝ)
    (P Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsConsistentSBPOperator x P Q =
      (IsSBPOperator P Q ∧ sbpDiffMatrix P Q *ᵥ 1 = 0 ∧ sbpDiffMatrix P Q *ᵥ x = 1) := by rfl

@[simp, grind =]
theorem isConsistentSBPOperator_iff {N : ℕ} (x : Fin (N + 1) → ℝ)
    (P Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsConsistentSBPOperator x P Q ↔
      IsSBPOperator P Q ∧ sbpDiffMatrix P Q *ᵥ 1 = 0 ∧ sbpDiffMatrix P Q *ᵥ x = 1 := Iff.rfl

namespace IsConsistentSBPOperator

variable {N : ℕ} {x : Fin (N + 1) → ℝ} {P Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}

/-- Underlying SBP operator property of a consistent SBP operator. -/
theorem sbp (h : IsConsistentSBPOperator x P Q) : IsSBPOperator P Q := h.1

/-- Exact differentiation of constants: `D 1 = 0`. -/
theorem diff_mulVec_one (h : IsConsistentSBPOperator x P Q) : sbpDiffMatrix P Q *ᵥ 1 = 0 := h.2.1

/-- Exact differentiation of the grid coordinate vector: `D x = 1`. -/
theorem diff_mulVec_grid (h : IsConsistentSBPOperator x P Q) : sbpDiffMatrix P Q *ᵥ x = 1 := h.2.2

/-- The stiffness matrix annihilates constants: `Q 1 = 0`. -/
theorem q_mulVec_one (h : IsConsistentSBPOperator x P Q) : Q *ᵥ 1 = 0 := by
  rw [← mulVec_sbpDiffMatrix h.sbp.posDef 1, h.diff_mulVec_one, Matrix.mulVec_zero]

/-- The stiffness matrix maps the grid vector to the quadrature weight row sums: `Q x = P 1`. -/
theorem q_mulVec_grid (h : IsConsistentSBPOperator x P Q) : Q *ᵥ x = P *ᵥ 1 := by
  rw [← mulVec_sbpDiffMatrix h.sbp.posDef x, h.diff_mulVec_grid]

/-- Every diagonal-norm consistent SBP operator on `x` is an FSBP operator exact on the affine
polynomial subspace `span {1, id}`. -/
theorem isFSBPOperator_affine {p : Fin (N + 1) → ℝ}
    (h : IsConsistentSBPOperator x (Matrix.diagonal p) Q) :
    IsFSBPOperator (Submodule.span ℝ {(1 : ℝ → ℝ), id}) x p
      (sbpDiffMatrix (Matrix.diagonal p) Q) := by
  have hdiag : IsDiagSBPOperator p Q := h.sbp
  have hbot := hdiag.isFSBPOperator_bot x
  rw [isFSBPOperator_iff] at hbot ⊢
  refine ⟨?_, hbot.2.1, hbot.2.2⟩
  intro u hu
  have hboth :
      Differentiable ℝ u ∧
        sbpDiffMatrix (Matrix.diagonal p) Q *ᵥ nodalEval x u = nodalDeriv x u := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · intro v hv
      rcases Set.mem_insert_iff.mp hv with rfl | hv'
      · refine ⟨differentiable_const (1 : ℝ), ?_⟩
        rw [nodalEval_one, nodalDeriv_one, h.diff_mulVec_one]
      · rcases Set.mem_singleton_iff.mp hv' with rfl
        refine ⟨differentiable_id, ?_⟩
        have hx : nodalEval x id = x := rfl
        have hdx : nodalDeriv x id = 1 := by
          ext i
          simp [nodalDeriv_apply]
        rw [hx, hdx, h.diff_mulVec_grid]
    · refine ⟨differentiable_const (0 : ℝ), ?_⟩
      ext i
      simp [nodalDeriv_apply]
    · intro v w _ _ hv hw
      refine ⟨hv.1.add hw.1, ?_⟩
      rw [nodalEval_add, Matrix.mulVec_add, hv.2, hw.2]
      ext i
      simp only [Pi.add_apply, nodalDeriv_apply]
      exact (deriv_add (hv.1 (x i)) (hw.1 (x i))).symm
    · intro c v _ hv
      refine ⟨hv.1.const_smul c, ?_⟩
      rw [nodalEval_smul, Matrix.mulVec_smul, hv.2]
      ext i
      simp only [Pi.smul_apply, nodalDeriv_apply, smul_eq_mul]
      exact (deriv_const_mul c (hv.1 (x i))).symm
  exact hboth.2

end IsConsistentSBPOperator

/-- For `1 ≤ N`, diagonal-norm consistent SBP operators on `x` coincide with FSBP operators exact
on the affine subspace `span {1, id}`. -/
theorem isConsistentSBPOperator_diagonal_iff_isFSBPOperator_affine {N : ℕ} (hN : 1 ≤ N)
    (x p : Fin (N + 1) → ℝ) (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsConsistentSBPOperator x (Matrix.diagonal p) Q ↔
      IsFSBPOperator (Submodule.span ℝ {(1 : ℝ → ℝ), id}) x p
        (sbpDiffMatrix (Matrix.diagonal p) Q) := by
  constructor
  · intro h
    exact h.isFSBPOperator_affine
  · intro h
    have hbot : IsFSBPOperator ⊥ x p (sbpDiffMatrix (Matrix.diagonal p) Q) := h.mono bot_le
    have hsbp : IsSBPOperator (Matrix.diagonal p) Q :=
      (isDiagSBPOperator_iff_isFSBPOperator_bot hN x p Q).mpr hbot
    rw [isConsistentSBPOperator_iff]
    refine ⟨hsbp, ?_, ?_⟩
    · have h1 : (1 : ℝ → ℝ) ∈ Submodule.span ℝ {(1 : ℝ → ℝ), id} :=
        Submodule.subset_span (Set.mem_insert _ _)
      simpa [nodalEval_one, nodalDeriv_one] using h.exact h1
    · have hid : id ∈ Submodule.span ℝ {(1 : ℝ → ℝ), id} :=
        Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hdx : nodalDeriv x id = 1 := by
        ext i
        simp [nodalDeriv_apply]
      have hx : nodalEval x id = x := rfl
      simpa [hx, hdx] using h.exact hid

end GeneralSBP

/-! ### 2. 1D Linear Advection PDE and Exact Test Wave -/

section LinearAdvection

/-- Classical solution predicate for the 1D linear advection equation `u_t + u_x = 0` on
`Ω × (0, T]` with initial condition `u(x, 0) = u₀(x)` on `Ω`. -/
@[expose, nolint defsWithUnderscore]
def IsAdvectionSolution (u : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (Ω : Set ℝ) (T : ℝ) : Prop :=
  (∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
    DifferentiableAt ℝ (fun τ ↦ u x τ) t ∧
    DifferentiableAt ℝ (fun ξ ↦ u ξ t) x ∧
    deriv (fun τ ↦ u x τ) t + deriv (fun ξ ↦ u ξ t) x = 0) ∧
  (∀ x ∈ Ω, u x 0 = u₀ x)

theorem isAdvectionSolution_def (u : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (Ω : Set ℝ) (T : ℝ) :
    IsAdvectionSolution u u₀ Ω T =
      ((∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
        DifferentiableAt ℝ (fun τ ↦ u x τ) t ∧
        DifferentiableAt ℝ (fun ξ ↦ u ξ t) x ∧
        deriv (fun τ ↦ u x τ) t + deriv (fun ξ ↦ u ξ t) x = 0) ∧
      (∀ x ∈ Ω, u x 0 = u₀ x)) := by rfl

@[simp, grind =]
theorem isAdvectionSolution_iff (u : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (Ω : Set ℝ) (T : ℝ) :
    IsAdvectionSolution u u₀ Ω T ↔
      (∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
        DifferentiableAt ℝ (fun τ ↦ u x τ) t ∧
        DifferentiableAt ℝ (fun ξ ↦ u ξ t) x ∧
        deriv (fun τ ↦ u x τ) t + deriv (fun ξ ↦ u ξ t) x = 0) ∧
      (∀ x ∈ Ω, u x 0 = u₀ x) := Iff.rfl

/-- For any differentiable initial profile `u₀`, the traveling wave `u(x, t) = u₀(x - t)` solves
the linear advection equation globally on `ℝ` for every time horizon `T`. -/
theorem isAdvectionSolution_sub {u₀ : ℝ → ℝ} (hu₀ : Differentiable ℝ u₀) (T : ℝ) :
    IsAdvectionSolution (fun x t ↦ u₀ (x - t)) u₀ Set.univ T := by
  rw [isAdvectionSolution_iff]
  refine ⟨?_, fun x _ ↦ by simp⟩
  intro x _ t _
  have hdt : HasDerivAt (fun τ ↦ u₀ (x - τ)) (deriv u₀ (x - t) * (-1)) t := by
    have hsub : HasDerivAt (fun τ ↦ x - τ) (-1) t := (hasDerivAt_id t).const_sub x
    exact (hu₀ (x - t)).hasDerivAt.comp t hsub
  have hdx : HasDerivAt (fun ξ ↦ u₀ (ξ - t)) (deriv u₀ (x - t) * 1) x := by
    have hsub : HasDerivAt (fun ξ ↦ ξ - t) 1 x := (hasDerivAt_id x).sub_const t
    exact (hu₀ (x - t)).hasDerivAt.comp x hsub
  refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
  rw [hdt.deriv, hdx.deriv]
  ring

/-- Spatial shifting preserves periodicity: if `u₀` is `L`-periodic, then `x ↦ u₀(x - t)` is
`L`-periodic for every `t`. -/
theorem periodic_sub_of_periodic {u₀ : ℝ → ℝ} {L : ℝ} (hper : Function.Periodic u₀ L) (t : ℝ) :
    Function.Periodic (fun x ↦ u₀ (x - t)) L := by
  intro x
  simp only [add_sub_right_comm]
  exact hper (x - t)

/-- Smooth `1`-periodic test initial profile `u₀(x) = sin(2πx) + cos(4πx) / 2`. -/
@[nolint defsWithUnderscore]
noncomputable def advectionTestProfile (x : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * x) + Real.cos (4 * Real.pi * x) / 2

theorem advectionTestProfile_def (x : ℝ) :
    advectionTestProfile x = Real.sin (2 * Real.pi * x) + Real.cos (4 * Real.pi * x) / 2 := by rfl

/-- Exact traveling-wave test solution `u(x, t) = advectionTestProfile (x - t)`. -/
@[nolint defsWithUnderscore]
noncomputable def advectionTestSol (x t : ℝ) : ℝ :=
  advectionTestProfile (x - t)

theorem advectionTestSol_def (x t : ℝ) :
    advectionTestSol x t = advectionTestProfile (x - t) := by rfl

@[simp, grind =]
theorem advectionTestSol_apply (x t : ℝ) :
    advectionTestSol x t = advectionTestProfile (x - t) := by rfl

/-- The test profile `advectionTestProfile` is `1`-periodic. -/
theorem periodic_advectionTestProfile : Function.Periodic advectionTestProfile 1 := by
  intro x
  rw [advectionTestProfile_def, advectionTestProfile_def]
  have hsin : Real.sin (2 * Real.pi * (x + 1)) = Real.sin (2 * Real.pi * x) := by
    have harg : 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi := by ring
    rw [harg, Real.sin_add_two_pi]
  have hcos : Real.cos (4 * Real.pi * (x + 1)) = Real.cos (4 * Real.pi * x) := by
    have harg : 4 * Real.pi * (x + 1) = (4 * Real.pi * x + 2 * Real.pi) + 2 * Real.pi := by ring
    rw [harg, Real.cos_add_two_pi, Real.cos_add_two_pi]
  rw [hsin, hcos]

/-- The test profile `advectionTestProfile` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_advectionTestProfile : ContDiff ℝ ⊤ advectionTestProfile := by
  rw [show advectionTestProfile =
      fun x ↦ Real.sin (2 * Real.pi * x) + Real.cos (4 * Real.pi * x) / 2 from
    funext advectionTestProfile_def]
  exact ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).add
    ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const 2))

/-- The traveling wave `advectionTestSol` solves the 1D linear advection PDE globally on `ℝ` for
every horizon `T`. -/
theorem isAdvectionSolution_advectionTestSol (T : ℝ) :
    IsAdvectionSolution advectionTestSol advectionTestProfile Set.univ T := by
  have hdiff : Differentiable ℝ advectionTestProfile :=
    contDiff_advectionTestProfile.differentiable (by simp)
  have hsub : advectionTestSol = fun x t ↦ advectionTestProfile (x - t) := rfl
  rw [hsub]
  exact isAdvectionSolution_sub hdiff T

end LinearAdvection

/-! ### 3. Periodic Multi-Block SBP-SAT Semi-Discretization, Conservation, and Energy Estimate -/

section PeriodicSBPSAT

/-- Cyclic predecessor block index `(k - 1) mod K` on `Fin K` (`[NeZero K]`). -/
@[nolint defsWithUnderscore]
def prevBlock {K : ℕ} [NeZero K] (k : Fin K) : Fin K :=
  ⟨if k.1 = 0 then K - 1 else k.1 - 1, by
    have hK : 0 < K := NeZero.pos K
    split_ifs <;> omega⟩

theorem prevBlock_def {K : ℕ} [NeZero K] (k : Fin K) :
    prevBlock k = ⟨if k.1 = 0 then K - 1 else k.1 - 1, by
      have hK : 0 < K := NeZero.pos K
      split_ifs <;> omega⟩ := by rfl

/-- Cyclic successor block index `(k + 1) mod K` on `Fin K` (`[NeZero K]`). -/
@[nolint defsWithUnderscore]
def nextBlock {K : ℕ} [NeZero K] (k : Fin K) : Fin K :=
  ⟨if k.1 + 1 = K then 0 else k.1 + 1, by
    have hK : 0 < K := NeZero.pos K
    split_ifs <;> omega⟩

theorem nextBlock_def {K : ℕ} [NeZero K] (k : Fin K) :
    nextBlock k = ⟨if k.1 + 1 = K then 0 else k.1 + 1, by
      have hK : 0 < K := NeZero.pos K
      split_ifs <;> omega⟩ := by rfl

@[simp, grind =]
theorem nextBlock_prevBlock {K : ℕ} [NeZero K] (k : Fin K) : nextBlock (prevBlock k) = k := by
  have hk : k.1 < K := k.2
  apply Fin.ext
  by_cases hk0 : k.1 = 0 <;> simp only [nextBlock_def, prevBlock_def, hk0, ↓reduceIte]
  · have hK : K - 1 + 1 = K := by omega
    simp [hK]
  · have hlt : k.1 - 1 + 1 ≠ K := by omega
    simp [hlt]; omega

@[simp, grind =]
theorem prevBlock_nextBlock {K : ℕ} [NeZero K] (k : Fin K) : prevBlock (nextBlock k) = k := by
  have hk : k.1 < K := k.2
  apply Fin.ext
  by_cases hlast : k.1 + 1 = K <;> simp [prevBlock_def, nextBlock_def, hlast]; omega

/-- Cyclic shift permutation `k ↦ nextBlock k` on `Fin K` with inverse `prevBlock`. -/
@[nolint defsWithUnderscore]
def nextBlockEquiv (K : ℕ) [NeZero K] : Fin K ≃ Fin K where
  toFun := nextBlock
  invFun := prevBlock
  left_inv := prevBlock_nextBlock
  right_inv := nextBlock_prevBlock

@[simp, grind =]
theorem nextBlockEquiv_apply {K : ℕ} [NeZero K] (k : Fin K) :
    nextBlockEquiv K k = nextBlock k := by rfl

@[simp, grind =]
theorem nextBlockEquiv_symm_apply {K : ℕ} [NeZero K] (k : Fin K) :
    (nextBlockEquiv K).symm k = prevBlock k := by rfl

/-- Cyclic reindexing of sums by `nextBlock`. -/
theorem sum_nextBlock {K : ℕ} [NeZero K] (f : Fin K → ℝ) :
    ∑ k : Fin K, f (nextBlock k) = ∑ k : Fin K, f k :=
  Equiv.sum_comp (nextBlockEquiv K) f

/-- Cyclic reindexing of sums by `prevBlock`. -/
theorem sum_prevBlock {K : ℕ} [NeZero K] (f : Fin K → ℝ) :
    ∑ k : Fin K, f (prevBlock k) = ∑ k : Fin K, f k :=
  Equiv.sum_comp (nextBlockEquiv K).symm f

/-- Right-hand side of the periodic `K`-block SBP-SAT semi-discretization of the 1D linear
advection equation with interface parameter `θ`:
`-D_k u^(k) - ((1 + θ)/2) P_k⁻¹ (u_0^(k) - u_N^(k-1)) e_0 +
  ((1 - θ)/2) P_k⁻¹ (u_N^(k) - u_0^(k+1)) e_N`. -/
@[nolint defsWithUnderscore]
noncomputable def sbpSatRHS {K N : ℕ} [NeZero K]
    (P Q : Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (θ : ℝ)
    (u : Fin K → Fin (N + 1) → ℝ) (k : Fin K) : Fin (N + 1) → ℝ :=
  -(sbpDiffMatrix (P k) (Q k) *ᵥ u k) -
    ((1 + θ) / 2) • ((P k)⁻¹ *ᵥ ((u k 0 - u (prevBlock k) (Fin.last N)) • Pi.single 0 1)) +
    ((1 - θ) / 2) • ((P k)⁻¹ *ᵥ ((u k (Fin.last N) - u (nextBlock k) 0) • Pi.single (Fin.last N) 1))

theorem sbpSatRHS_def {K N : ℕ} [NeZero K]
    (P Q : Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (θ : ℝ)
    (u : Fin K → Fin (N + 1) → ℝ) (k : Fin K) :
    sbpSatRHS P Q θ u k =
      -(sbpDiffMatrix (P k) (Q k) *ᵥ u k) -
        ((1 + θ) / 2) • ((P k)⁻¹ *ᵥ ((u k 0 - u (prevBlock k) (Fin.last N)) • Pi.single 0 1)) +
        ((1 - θ) / 2) • ((P k)⁻¹ *ᵥ
          ((u k (Fin.last N) - u (nextBlock k) 0) • Pi.single (Fin.last N) 1)) := by rfl

/-- Upwind simplification of `sbpSatRHS` at `θ = 1`. -/
theorem sbpSatRHS_one {K N : ℕ} [NeZero K]
    (P Q : Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : Fin K → Fin (N + 1) → ℝ) (k : Fin K) :
    sbpSatRHS P Q 1 u k =
      -(sbpDiffMatrix (P k) (Q k) *ᵥ u k) -
        ((P k)⁻¹ *ᵥ ((u k 0 - u (prevBlock k) (Fin.last N)) • Pi.single 0 1)) := by
  rw [sbpSatRHS_def]
  have h1 : (1 + (1 : ℝ)) / 2 = 1 := by norm_num
  have h2 : (1 - (1 : ℝ)) / 2 = 0 := by norm_num
  rw [h1, h2, one_smul, zero_smul, add_zero]

/-- Total discrete mass `∑ k, 1ᵀ P_k u^(k)` across all `K` blocks for general norm matrices `P_k`.
-/
@[nolint defsWithUnderscore]
def totalDiscreteMassSBP {K N : ℕ} (P : Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : Fin K → Fin (N + 1) → ℝ) : ℝ :=
  ∑ k : Fin K, (1 : Fin (N + 1) → ℝ) ⬝ᵥ (P k *ᵥ u k)

theorem totalDiscreteMassSBP_def {K N : ℕ} (P : Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : Fin K → Fin (N + 1) → ℝ) :
    totalDiscreteMassSBP P u = ∑ k : Fin K, (1 : Fin (N + 1) → ℝ) ⬝ᵥ (P k *ᵥ u k) := by rfl

/-- Total discrete energy `∑ k, ‖u^(k)‖_{P_k}^2` across all `K` blocks. -/
@[nolint defsWithUnderscore]
def totalDiscreteEnergy {K N : ℕ} (P : Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : Fin K → Fin (N + 1) → ℝ) : ℝ :=
  ∑ k : Fin K, pNormSq (P k) (u k)

theorem totalDiscreteEnergy_def {K N : ℕ} (P : Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : Fin K → Fin (N + 1) → ℝ) :
    totalDiscreteEnergy P u = ∑ k : Fin K, pNormSq (P k) (u k) := by rfl

/-- Non-negativity of `totalDiscreteEnergy` when each `P_k` is positive definite. -/
theorem totalDiscreteEnergy_nonneg {K N : ℕ} {P : Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hP : ∀ k, (P k).PosDef) (u : Fin K → Fin (N + 1) → ℝ) :
    0 ≤ totalDiscreteEnergy P u :=
  Finset.sum_nonneg fun k _ ↦ pNormSq_nonneg (hP k) (u k)

/-- Definiteness of `totalDiscreteEnergy` when each `P_k` is positive definite:
`totalDiscreteEnergy P u = 0 ↔ u = 0`. -/
theorem totalDiscreteEnergy_eq_zero_iff {K N : ℕ}
    {P : Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hP : ∀ k, (P k).PosDef)
    (u : Fin K → Fin (N + 1) → ℝ) :
    totalDiscreteEnergy P u = 0 ↔ u = 0 := by
  rw [totalDiscreteEnergy_def, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ pNormSq_nonneg (hP k) _]
  constructor
  · intro h
    ext k i
    have hk := (pNormSq_eq_zero_iff (hP k) (u k)).mp (h k (Finset.mem_univ k))
    simp [hk]
  · intro h k _
    subst h
    exact pNormSq_zero (P k)

/-- Diagonal specialization of `totalDiscreteEnergy` in terms of `weightedNormSq`. -/
theorem totalDiscreteEnergy_diagonal {K N : ℕ} (p : Fin K → Fin (N + 1) → ℝ)
    (u : Fin K → Fin (N + 1) → ℝ) :
    totalDiscreteEnergy (fun k ↦ Matrix.diagonal (p k)) u =
      ∑ k : Fin K, weightedNormSq (p k) (u k) := by
  rw [totalDiscreteEnergy_def]
  refine Finset.sum_congr rfl fun k _ ↦ pNormSq_diagonal_eq_weightedNormSq (p k) (u k)

private lemma mulVec_sbpSatRHS {K N : ℕ} [NeZero K]
    {P Q : Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hSBP : ∀ k, IsSBPOperator (P k) (Q k)) (θ : ℝ)
    (u : Fin K → Fin (N + 1) → ℝ) (k : Fin K) :
    P k *ᵥ sbpSatRHS P Q θ u k =
      -(Q k *ᵥ u k) -
        ((1 + θ) / 2) • ((u k 0 - u (prevBlock k) (Fin.last N)) • Pi.single 0 1) +
        ((1 - θ) / 2) • ((u k (Fin.last N) - u (nextBlock k) 0) • Pi.single (Fin.last N) 1) := by
  simp only [sbpSatRHS_def, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_neg,
    Matrix.mulVec_smul, mulVec_sbpDiffMatrix (hSBP k).posDef,
    mulVec_nonsing_inv_cancel (hSBP k).isUnit]

/-- Algebraic conservation identity for the periodic multi-block SBP-SAT semi-discretization:
when every block operator satisfies `IsSBPOperator (P k) (Q k)` and `D_k 1 = 0`, the weighted sum
`∑ k, 1ᵀ P_k sbpSatRHS` vanishes identically for all `θ` and `u`. -/
theorem sum_one_dotProduct_sbpSatRHS {K N : ℕ} [NeZero K]
    {P Q : Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hSBP : ∀ k, IsSBPOperator (P k) (Q k))
    (hOne : ∀ k, sbpDiffMatrix (P k) (Q k) *ᵥ 1 = 0)
    (θ : ℝ) (u : Fin K → Fin (N + 1) → ℝ) :
    ∑ k : Fin K, (1 : Fin (N + 1) → ℝ) ⬝ᵥ (P k *ᵥ sbpSatRHS P Q θ u k) = 0 := by
  have hQ1 : ∀ k, Q k *ᵥ 1 = 0 := fun k ↦ by
    rw [← mulVec_sbpDiffMatrix (hSBP k).posDef 1, hOne k, Matrix.mulVec_zero]
  have hvol : ∀ k, (1 : Fin (N + 1) → ℝ) ⬝ᵥ (Q k *ᵥ u k) =
      u k (Fin.last N) - u k 0 := fun k ↦ by
    have hbil := (hSBP k).dotProduct_mulVec_add_symm (1 : Fin (N + 1) → ℝ) (u k)
    rw [hQ1 k, dotProduct_zero, add_zero] at hbil
    simpa only [Pi.one_apply, one_mul] using hbil
  have hterm : ∀ k : Fin K,
      (1 : Fin (N + 1) → ℝ) ⬝ᵥ (P k *ᵥ sbpSatRHS P Q θ u k) =
        ((1 - θ) / 2 * u k 0 - (1 - θ) / 2 * u (nextBlock k) 0) +
          ((1 + θ) / 2 * u (prevBlock k) (Fin.last N) - (1 + θ) / 2 * u k (Fin.last N)) := by
    intro k
    rw [mulVec_sbpSatRHS hSBP, dotProduct_add, dotProduct_sub, dotProduct_neg, hvol k,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      dotProduct_single, dotProduct_single]
    simp only [Pi.one_apply, mul_one, smul_eq_mul]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_nextBlock (fun k ↦ u k 0), sum_prevBlock (fun k ↦ u k (Fin.last N))]
  ring

/-- Time-derivative chain rule for `totalDiscreteMassSBP`. -/
theorem hasDerivAt_totalDiscreteMassSBP {K N : ℕ}
    {P : Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {u : ℝ → Fin K → Fin (N + 1) → ℝ} {u' : Fin K → Fin (N + 1) → ℝ} {t : ℝ}
    (hu : ∀ k i, HasDerivAt (fun τ ↦ u τ k i) (u' k i) t) :
    HasDerivAt (fun τ ↦ totalDiscreteMassSBP P (u τ))
      (∑ k : Fin K, (1 : Fin (N + 1) → ℝ) ⬝ᵥ (P k *ᵥ u' k)) t := by
  have hfn :
      (fun τ ↦ totalDiscreteMassSBP P (u τ)) =
        fun τ ↦ ∑ k : Fin K, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), P k i j * u τ k j := by
    ext τ
    simp only [totalDiscreteMassSBP_def, dotProduct, Matrix.mulVec, Pi.one_apply, one_mul]
  rw [hfn]
  have hderiv := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hu k j).const_mul (P k i j)
  simpa only [dotProduct, Matrix.mulVec, Pi.one_apply, one_mul] using hderiv

/-- Semi-discrete mass conservation along any solution of the periodic multi-block SBP-SAT ODE:
`d/dt (∑ k, 1ᵀ P_k u^(k)) = 0`. -/
theorem hasDerivAt_totalDiscreteMassSBP_sbpSat {K N : ℕ} [NeZero K]
    {P Q : Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {θ : ℝ} {u : ℝ → Fin K → Fin (N + 1) → ℝ} {t : ℝ}
    (hSBP : ∀ k, IsSBPOperator (P k) (Q k))
    (hOne : ∀ k, sbpDiffMatrix (P k) (Q k) *ᵥ 1 = 0)
    (hode : ∀ k i, HasDerivAt (fun τ ↦ u τ k i) (sbpSatRHS P Q θ (u t) k i) t) :
    HasDerivAt (fun τ ↦ totalDiscreteMassSBP P (u τ)) 0 t := by
  rw [← sum_one_dotProduct_sbpSatRHS hSBP hOne θ (u t)]
  exact hasDerivAt_totalDiscreteMassSBP hode

/-- Discrete energy identity for the periodic multi-block SBP-SAT right-hand side, requiring only
the SBP property `IsSBPOperator (P k) (Q k)` (without consistency):
`∑ k, 2 * (u_k ⬝ᵥ P_k sbpSatRHS) = -θ * ∑ k, (u_0^(k) - u_N^(k-1)) ^ 2`. -/
theorem sum_two_mul_dotProduct_sbpSatRHS {K N : ℕ} [NeZero K]
    {P Q : Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hSBP : ∀ k, IsSBPOperator (P k) (Q k))
    (θ : ℝ) (u : Fin K → Fin (N + 1) → ℝ) :
    ∑ k : Fin K, 2 * (u k ⬝ᵥ (P k *ᵥ sbpSatRHS P Q θ u k)) =
      -θ * ∑ k : Fin K, (u k 0 - u (prevBlock k) (Fin.last N)) ^ 2 := by
  let leftPart : Fin K → ℝ := fun k ↦
    u k 0 ^ 2 - (1 + θ) * ((u k 0 - u (prevBlock k) (Fin.last N)) * u k 0)
  let rightPart : Fin K → ℝ := fun k ↦
    -(u k (Fin.last N) ^ 2) +
      (1 - θ) * ((u k (Fin.last N) - u (nextBlock k) 0) * u k (Fin.last N))
  have hterm : ∀ k : Fin K,
      2 * (u k ⬝ᵥ (P k *ᵥ sbpSatRHS P Q θ u k)) = leftPart k + rightPart k := by
    intro k
    rw [mulVec_sbpSatRHS hSBP, dotProduct_add, dotProduct_sub, dotProduct_neg,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      dotProduct_single, dotProduct_single]
    have hvol := (hSBP k).two_mul_dotProduct_mulVec (u k)
    simp only [mul_one, smul_eq_mul, leftPart, rightPart]
    linarith
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [← sum_prevBlock rightPart, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [leftPart, rightPart, nextBlock_prevBlock]
  ring

/-- Time-derivative identity for total discrete energy along a solution of the periodic multi-block
SBP-SAT ODE. -/
theorem hasDerivAt_totalDiscreteEnergy_sbpSat {K N : ℕ} [NeZero K]
    {P Q : Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {θ : ℝ} {u : ℝ → Fin K → Fin (N + 1) → ℝ} {t : ℝ}
    (hSBP : ∀ k, IsSBPOperator (P k) (Q k))
    (hode : ∀ k i, HasDerivAt (fun τ ↦ u τ k i) (sbpSatRHS P Q θ (u t) k i) t) :
    HasDerivAt (fun τ ↦ totalDiscreteEnergy P (u τ))
      (-θ * ∑ k : Fin K, (u t k 0 - u t (prevBlock k) (Fin.last N)) ^ 2) t := by
  have hsum :
      (fun τ ↦ totalDiscreteEnergy P (u τ)) = fun τ ↦ ∑ k : Fin K, pNormSq (P k) (u τ k) := rfl
  rw [hsum, ← sum_two_mul_dotProduct_sbpSatRHS hSBP θ (u t)]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
    hasDerivAt_pNormSq (hSBP k).isSymm (hode k)

/-- Non-positivity of the energy time derivative when `θ ≥ 0`. -/
theorem deriv_totalDiscreteEnergy_sbpSat_nonpos {K N : ℕ} [NeZero K]
    {P Q : Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {θ : ℝ} {u : ℝ → Fin K → Fin (N + 1) → ℝ} {t : ℝ}
    (hθ : 0 ≤ θ) (hSBP : ∀ k, IsSBPOperator (P k) (Q k))
    (hode : ∀ k i, HasDerivAt (fun τ ↦ u τ k i) (sbpSatRHS P Q θ (u t) k i) t) :
    deriv (fun τ ↦ totalDiscreteEnergy P (u τ)) t ≤ 0 := by
  rw [(hasDerivAt_totalDiscreteEnergy_sbpSat hSBP hode).deriv]
  have hsq : 0 ≤ ∑ k : Fin K, (u t k 0 - u t (prevBlock k) (Fin.last N)) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  nlinarith

private lemma continuousOn_sum_univ {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ i, ContinuousOn (f i) s) : ContinuousOn (fun τ ↦ ∑ i : ι, f i τ) s := by
  classical
  have hgen : ∀ t : Finset ι, ContinuousOn (fun τ ↦ ∑ i ∈ t, f i τ) s := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simpa using continuousOn_const (c := (0 : ℝ))
    | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact hgen Finset.univ

private lemma continuousOn_totalDiscreteEnergy {K N : ℕ}
    (P : Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    {u : ℝ → Fin K → Fin (N + 1) → ℝ} {s : Set ℝ} (hcont : ContinuousOn u s) :
    ContinuousOn (fun τ ↦ totalDiscreteEnergy P (u τ)) s := by
  have hcoord : ∀ k i, ContinuousOn (fun τ ↦ u τ k i) s := fun k i ↦
    (continuous_apply i).comp_continuousOn ((continuous_apply k).comp_continuousOn hcont)
  have hfn :
      (fun τ ↦ totalDiscreteEnergy P (u τ)) =
        fun τ ↦ ∑ k : Fin K, ∑ i : Fin (N + 1), u τ k i *
          ∑ j : Fin (N + 1), P k i j * u τ k j := by
    ext τ
    simp only [totalDiscreteEnergy_def, pNormSq_def, dotProduct, Matrix.mulVec]
  rw [hfn]
  refine continuousOn_sum_univ fun k ↦ continuousOn_sum_univ fun i ↦ (hcoord k i).mul ?_
  exact continuousOn_sum_univ fun j ↦ continuousOn_const.mul (hcoord k j)

/-- Integrated discrete energy stability on `[t₀, t₁]`: for `t₀ ≤ t₁` and `0 ≤ θ`, any trajectory
continuous on `[t₀, t₁]` and solving the periodic multi-block SBP-SAT ODE on `(t₀, t₁)` satisfies
`totalDiscreteEnergy P (u t₁) ≤ totalDiscreteEnergy P (u t₀)`. -/
theorem totalDiscreteEnergy_le_of_sbpSat {K N : ℕ} [NeZero K]
    {P Q : Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {θ t₀ t₁ : ℝ} {u : ℝ → Fin K → Fin (N + 1) → ℝ}
    (ht : t₀ ≤ t₁) (hθ : 0 ≤ θ) (hSBP : ∀ k, IsSBPOperator (P k) (Q k))
    (hcont : ContinuousOn u (Set.Icc t₀ t₁))
    (hode : ∀ t ∈ Set.Ioo t₀ t₁, ∀ k i,
      HasDerivAt (fun τ ↦ u τ k i) (sbpSatRHS P Q θ (u t) k i) t) :
    totalDiscreteEnergy P (u t₁) ≤ totalDiscreteEnergy P (u t₀) := by
  have hEcont := continuousOn_totalDiscreteEnergy P hcont
  have hEdiff : DifferentiableOn ℝ (fun τ ↦ totalDiscreteEnergy P (u τ))
      (interior (Set.Icc t₀ t₁)) := fun t htmem ↦ by
    rw [interior_Icc] at htmem
    exact (hasDerivAt_totalDiscreteEnergy_sbpSat hSBP
      (hode t htmem)).differentiableAt.differentiableWithinAt
  have hEderiv : ∀ t ∈ interior (Set.Icc t₀ t₁),
      deriv (fun τ ↦ totalDiscreteEnergy P (u τ)) t ≤ 0 := fun t htmem ↦ by
    rw [interior_Icc] at htmem
    exact deriv_totalDiscreteEnergy_sbpSat_nonpos hθ hSBP (hode t htmem)
  have hanti : AntitoneOn (fun τ ↦ totalDiscreteEnergy P (u τ)) (Set.Icc t₀ t₁) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁) hEcont hEdiff hEderiv
  exact hanti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht

end PeriodicSBPSAT

/-! ### 4. Transmission Problem, Consistent Diagonal Rigidity, Adaptive Stability, and Coupling -/

section TransmissionAndStability

/-- Single-block transmission PSD characterization: for symmetric matrices `P` and `PStar`,
`‖v‖_{PStar}^2 ≤ ‖v‖_P^2` for all `v` if and only if `P - PStar` is positive semidefinite. -/
theorem pNormSq_le_iff_posSemidef_sub {N : ℕ}
    {P PStar : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hP : P.IsSymm) (hPStar : PStar.IsSymm) :
    (∀ v : Fin (N + 1) → ℝ, pNormSq PStar v ≤ pNormSq P v) ↔ (P - PStar).PosSemidef := by
  have hSymm : (P - PStar).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    exact hP.sub hPStar
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun h ↦ ⟨hSymm, fun v ↦ ?_⟩, fun h v ↦ ?_⟩
  · have hle := h v
    simp only [pNormSq_def] at hle
    simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using hle
  · have hle := h.2 v
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hle
    simpa only [pNormSq_def] using hle

/-- Multi-block transmission PSD characterization: for blockwise symmetric matrices `P k` and
`PStar k`, `totalDiscreteEnergy PStar u ≤ totalDiscreteEnergy P u` for all `u` if and only if
`(P k - PStar k).PosSemidef` for every block `k`. -/
theorem totalDiscreteEnergy_le_iff_posSemidef_sub {K N : ℕ}
    {P PStar : Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hP : ∀ k, (P k).IsSymm) (hPStar : ∀ k, (PStar k).IsSymm) :
    (∀ u : Fin K → Fin (N + 1) → ℝ, totalDiscreteEnergy PStar u ≤ totalDiscreteEnergy P u) ↔
      ∀ k : Fin K, (P k - PStar k).PosSemidef := by
  constructor
  · intro h k
    rw [← pNormSq_le_iff_posSemidef_sub (hP k) (hPStar k)]
    intro v
    classical
    let u : Fin K → Fin (N + 1) → ℝ := fun j ↦ if j = k then v else 0
    have hu := h u
    have heval : ∀ (M : Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ),
        totalDiscreteEnergy M u = pNormSq (M k) v := fun M ↦ by
      rw [totalDiscreteEnergy_def, Finset.sum_eq_single k]
      · simp [u]
      · intro j _ hjk
        simp [u, hjk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rwa [heval PStar, heval P] at hu
  · intro h k
    exact Finset.sum_le_sum fun j _ ↦
      (pNormSq_le_iff_posSemidef_sub (hP j) (hPStar j)).mpr (h j) (k j)

/-- Two-regime ODE stability across an operator shift at `tStar`: if `P_k - P_k^* ≥ 0` on every
block, `u^* (t^*) = u (t^*)`, and `θ ≥ 0`, then
`totalDiscreteEnergy PStar (uStar T) ≤ totalDiscreteEnergy P (u t₀)`. -/
theorem totalDiscreteEnergy_le_of_sbpSat_shift {K N : ℕ} [NeZero K]
    {P Q PStar QStar : Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {θ t₀ tStar T : ℝ} {u uStar : ℝ → Fin K → Fin (N + 1) → ℝ}
    (ht0 : t₀ ≤ tStar) (ht1 : tStar ≤ T) (hθ : 0 ≤ θ)
    (hSBP : ∀ k, IsSBPOperator (P k) (Q k))
    (hSBPStar : ∀ k, IsSBPOperator (PStar k) (QStar k))
    (hPSD : ∀ k, (P k - PStar k).PosSemidef)
    (huEq : uStar tStar = u tStar)
    (hcont : ContinuousOn u (Set.Icc t₀ tStar))
    (hode : ∀ t ∈ Set.Ioo t₀ tStar, ∀ k i,
      HasDerivAt (fun τ ↦ u τ k i) (sbpSatRHS P Q θ (u t) k i) t)
    (hcontStar : ContinuousOn uStar (Set.Icc tStar T))
    (hodeStar : ∀ t ∈ Set.Ioo tStar T, ∀ k i,
      HasDerivAt (fun τ ↦ uStar τ k i) (sbpSatRHS PStar QStar θ (uStar t) k i) t) :
    totalDiscreteEnergy PStar (uStar T) ≤ totalDiscreteEnergy P (u t₀) := by
  have h1 := totalDiscreteEnergy_le_of_sbpSat ht1 hθ hSBPStar hcontStar hodeStar
  have h2 : totalDiscreteEnergy PStar (u tStar) ≤ totalDiscreteEnergy P (u tStar) :=
    (totalDiscreteEnergy_le_iff_posSemidef_sub
      (fun k ↦ (hSBP k).isSymm) (fun k ↦ (hSBPStar k).isSymm)).mpr hPSD (u tStar)
  have h3 := totalDiscreteEnergy_le_of_sbpSat ht0 hθ hSBP hcont hode
  rw [huEq] at h1
  exact h1.trans (h2.trans h3)

/-- Quadrature weight-sum identity for any consistent SBP operator `(P, Q)` on grid `x`:
`1ᵀ P 1 = x (Fin.last N) - x 0`. -/
theorem IsConsistentSBPOperator.one_dotProduct_mulVec_one {N : ℕ} {x : Fin (N + 1) → ℝ}
    {P Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (h : IsConsistentSBPOperator x P Q) :
    (1 : Fin (N + 1) → ℝ) ⬝ᵥ (P *ᵥ 1) = x (Fin.last N) - x 0 := by
  rw [← h.q_mulVec_grid]
  have hbil := h.sbp.dotProduct_mulVec_add_symm (1 : Fin (N + 1) → ℝ) x
  rw [h.q_mulVec_one, dotProduct_zero, add_zero] at hbil
  simpa only [Pi.one_apply, one_mul] using hbil

/-- For any two consistent SBP operators `(P, Q)` and `(PStar, QStar)` on the same grid `x`,
`1ᵀ (P - PStar) 1 = 0`. -/
theorem consistent_sub_one_dotProduct_one_eq_zero {N : ℕ} {x : Fin (N + 1) → ℝ}
    {P Q PStar QStar : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (h : IsConsistentSBPOperator x P Q) (hStar : IsConsistentSBPOperator x PStar QStar) :
    (1 : Fin (N + 1) → ℝ) ⬝ᵥ ((P - PStar) *ᵥ 1) = 0 := by
  rw [Matrix.sub_mulVec, dotProduct_sub, h.one_dotProduct_mulVec_one,
    hStar.one_dotProduct_mulVec_one, sub_self]

/-- Diagonal-norm rigidity under consistent SBP operator shifts: given two diagonal-norm consistent
SBP operators on the same grid `x`, `P - PStar` is positive semidefinite if and only if
`P = PStar`. -/
theorem consistent_diag_posSemidef_sub_iff_eq {N : ℕ} {x p pStar : Fin (N + 1) → ℝ}
    {Q QStar : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (h : IsConsistentSBPOperator x (Matrix.diagonal p) Q)
    (hStar : IsConsistentSBPOperator x (Matrix.diagonal pStar) QStar) :
    (Matrix.diagonal p - Matrix.diagonal pStar).PosSemidef ↔
      Matrix.diagonal p = Matrix.diagonal pStar := by
  constructor
  · intro hpsd
    have hdiag : Matrix.diagonal p - Matrix.diagonal pStar = Matrix.diagonal (p - pStar) := by
      ext i j
      simp [Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [hdiag, Matrix.posSemidef_diagonal_iff] at hpsd
    have hsum0 := consistent_sub_one_dotProduct_one_eq_zero h hStar
    rw [hdiag] at hsum0
    have hsum : ∑ i : Fin (N + 1), (p i - pStar i) = 0 := by
      simpa [dotProduct, Matrix.mulVec_diagonal] using hsum0
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hpsd i).mp hsum
    have hp : p = pStar := by
      ext i
      exact sub_eq_zero.mp (hzero i (Finset.mem_univ i))
    rw [hp]
  · intro heq
    rw [heq, sub_self]
    exact Matrix.PosSemidef.zero

/-- Single-block energy-retention rigidity for diagonal-norm consistent SBP operators: the energy
estimate is preserved for every vector across a shift on the same grid if and only if
`diag(p) = diag(pStar)`. -/
theorem consistent_diag_energy_retained_iff_eq {N : ℕ} {x p pStar : Fin (N + 1) → ℝ}
    {Q QStar : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (h : IsConsistentSBPOperator x (Matrix.diagonal p) Q)
    (hStar : IsConsistentSBPOperator x (Matrix.diagonal pStar) QStar) :
    (∀ v : Fin (N + 1) → ℝ, pNormSq (Matrix.diagonal pStar) v ≤ pNormSq (Matrix.diagonal p) v) ↔
      Matrix.diagonal p = Matrix.diagonal pStar :=
  (pNormSq_le_iff_posSemidef_sub (h.sbp.isSymm) (hStar.sbp.isSymm)).trans
    (consistent_diag_posSemidef_sub_iff_eq h hStar)

/-- Multi-block energy-retention rigidity for diagonal-norm consistent SBP operators: total discrete
energy is preserved for every multi-block state across a shift on the same grid family if and only
if `diag(p k) = diag(pStar k)` for all blocks `k`. -/
theorem consistent_diag_totalDiscreteEnergy_retained_iff_eq {K N : ℕ}
    {x p pStar : Fin K → Fin (N + 1) → ℝ}
    {Q QStar : Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (h : ∀ k, IsConsistentSBPOperator (x k) (Matrix.diagonal (p k)) (Q k))
    (hStar : ∀ k, IsConsistentSBPOperator (x k) (Matrix.diagonal (pStar k)) (QStar k)) :
    (∀ u : Fin K → Fin (N + 1) → ℝ,
      totalDiscreteEnergy (fun k ↦ Matrix.diagonal (pStar k)) u ≤
        totalDiscreteEnergy (fun k ↦ Matrix.diagonal (p k)) u) ↔
      ∀ k, Matrix.diagonal (p k) = Matrix.diagonal (pStar k) := by
  rw [totalDiscreteEnergy_le_iff_posSemidef_sub (fun k ↦ (h k).sbp.isSymm)
    (fun k ↦ (hStar k).sbp.isSymm)]
  exact forall_congr' fun k ↦ consistent_diag_posSemidef_sub_iff_eq (h k) (hStar k)

/-- Two-node grid `![0, 1]` on `[0, 1]` for the non-diagonal sharpness witness. -/
@[nolint defsWithUnderscore]
def sharpnessGrid : Fin 2 → ℝ := ![0, 1]

theorem sharpnessGrid_def : sharpnessGrid = ![0, 1] := by rfl

/-- Two-node stiffness matrix `Q = [[-1/2, 1/2], [-1/2, 1/2]]` on `[0, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def sharpnessQ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-(2⁻¹ : ℝ), 2⁻¹], ![-(2⁻¹ : ℝ), 2⁻¹]]

theorem sharpnessQ_def :
    sharpnessQ = Matrix.of ![![-(2⁻¹ : ℝ), 2⁻¹], ![-(2⁻¹ : ℝ), 2⁻¹]] := by rfl

/-- First non-diagonal SPD norm matrix `P = [[1, -1/2], [-1/2, 1]]` on `[0, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def sharpnessP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), -(2⁻¹ : ℝ)], ![-(2⁻¹ : ℝ), 1]]

theorem sharpnessP_def :
    sharpnessP = Matrix.of ![![(1 : ℝ), -(2⁻¹ : ℝ)], ![-(2⁻¹ : ℝ), 1]] := by rfl

/-- Second non-diagonal SPD norm matrix `PStar = [[3/4, -1/4], [-1/4, 3/4]]` on `[0, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def sharpnessPStar : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(3 / 4 : ℝ), -(4⁻¹ : ℝ)], ![-(4⁻¹ : ℝ), 3 / 4]]

theorem sharpnessPStar_def :
    sharpnessPStar = Matrix.of ![![(3 / 4 : ℝ), -(4⁻¹ : ℝ)], ![-(4⁻¹ : ℝ), 3 / 4]] := by rfl

private lemma posDef_symm2x2 {a b : ℝ} (hsum : 0 < a + b) (hdiff : 0 < a - b) :
    (Matrix.of ![![a, b], ![b, a]]).PosDef := by
  have hSymm : (Matrix.of ![![a, b], ![b, a]]).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun v hv ↦ ?_
  have hquad :
      star v ⬝ᵥ (Matrix.of ![![a, b], ![b, a]] *ᵥ v) =
        (a + b) / 2 * (v 0 + v 1) ^ 2 + (a - b) / 2 * (v 0 - v 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [hquad]
  by_cases h0 : v 0 + v 1 = 0
  · have hv01 : v 0 - v 1 ≠ 0 := fun h1 ↦
      hv (funext fun i ↦ by fin_cases i <;> simp <;> linarith)
    have hpos : 0 < (a - b) / 2 * (v 0 - v 1) ^ 2 :=
      mul_pos (half_pos hdiff) (sq_pos_of_ne_zero hv01)
    nlinarith [sq_nonneg (v 0 + v 1)]
  · have hpos : 0 < (a + b) / 2 * (v 0 + v 1) ^ 2 :=
      mul_pos (half_pos hsum) (sq_pos_of_ne_zero h0)
    have hnonneg : 0 ≤ (a - b) / 2 * (v 0 - v 1) ^ 2 :=
      mul_nonneg (half_pos hdiff).le (sq_nonneg _)
    linarith

private lemma isConsistent_of_sharpness {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P.PosDef) (hPone : P *ᵥ 1 = ![2⁻¹, 2⁻¹]) :
    IsConsistentSBPOperator sharpnessGrid P sharpnessQ := by
  have hSBP : IsSBPOperator P sharpnessQ := by
    refine ⟨le_rfl, hP, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sharpnessQ_def, sbpBoundaryOp_apply_of_two_le (N := 2) le_rfl] <;> norm_num
  have hQ1 : sharpnessQ *ᵥ 1 = 0 := by
    ext i
    fin_cases i <;> simp [sharpnessQ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hQx : sharpnessQ *ᵥ sharpnessGrid = P *ᵥ 1 := by
    rw [hPone]
    ext i
    fin_cases i <;>
      simp [sharpnessQ_def, sharpnessGrid_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hSBP, ?_, ?_⟩
  · rw [sbpDiffMatrix_def, ← Matrix.mulVec_mulVec, hQ1, Matrix.mulVec_zero]
  · rw [sbpDiffMatrix_def, ← Matrix.mulVec_mulVec, hQx, nonsing_inv_mulVec_cancel hP.isUnit]

/-- Sharpness witness: `(sharpnessP, sharpnessQ)` is a consistent SBP operator on `[0, 1]`. -/
theorem isConsistentSBPOperator_sharpnessP :
    IsConsistentSBPOperator sharpnessGrid sharpnessP sharpnessQ := by
  have hPos : sharpnessP.PosDef := by
    rw [sharpnessP_def]
    exact posDef_symm2x2 (by norm_num) (by norm_num)
  have hPone : sharpnessP *ᵥ 1 = ![2⁻¹, 2⁻¹] := by
    ext i
    fin_cases i <;> simp [sharpnessP_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  exact isConsistent_of_sharpness hPos hPone

/-- Sharpness witness: `(sharpnessPStar, sharpnessQ)` is a consistent SBP operator on `[0, 1]`. -/
theorem isConsistentSBPOperator_sharpnessPStar :
    IsConsistentSBPOperator sharpnessGrid sharpnessPStar sharpnessQ := by
  have hPos : sharpnessPStar.PosDef := by
    rw [sharpnessPStar_def]
    exact posDef_symm2x2 (by norm_num) (by norm_num)
  have hPone : sharpnessPStar *ᵥ 1 = ![2⁻¹, 2⁻¹] := by
    ext i
    fin_cases i <;>
      simp [sharpnessPStar_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  exact isConsistent_of_sharpness hPos hPone

/-- `sharpnessP` is not diagonal. -/
theorem sharpnessP_not_isDiag : ¬ sharpnessP.IsDiag := by
  intro h
  have h01 := h (show (0 : Fin 2) ≠ 1 by decide)
  simp [sharpnessP_def] at h01

/-- `sharpnessPStar` is not diagonal. -/
theorem sharpnessPStar_not_isDiag : ¬ sharpnessPStar.IsDiag := by
  intro h
  have h01 := h (show (0 : Fin 2) ≠ 1 by decide)
  simp [sharpnessPStar_def] at h01

/-- `sharpnessP` and `sharpnessPStar` are distinct norm matrices. -/
theorem sharpnessP_ne_sharpnessPStar : sharpnessP ≠ sharpnessPStar := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [sharpnessP_def, sharpnessPStar_def] at h00
  norm_num at h00

/-- Without the diagonal-norm assumption, `sharpnessP - sharpnessPStar` is positive semidefinite
despite `sharpnessP ≠ sharpnessPStar`. -/
theorem posSemidef_sharpnessP_sub_sharpnessPStar : (sharpnessP - sharpnessPStar).PosSemidef := by
  have hSymm : (sharpnessP - sharpnessPStar).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    exact isConsistentSBPOperator_sharpnessP.sbp.isSymm.sub
      isConsistentSBPOperator_sharpnessPStar.sbp.isSymm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hSymm fun v ↦ ?_
  have hquad : star v ⬝ᵥ ((sharpnessP - sharpnessPStar) *ᵥ v) = 4⁻¹ * (v 0 - v 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply,
      sharpnessP_def, sharpnessPStar_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [hquad]
  positivity

/-- The difference `sharpnessP - sharpnessPStar` has zero total weight `1ᵀ (P - PStar) 1 = 0`. -/
theorem one_dotProduct_sharpnessP_sub_sharpnessPStar :
    (1 : Fin 2 → ℝ) ⬝ᵥ ((sharpnessP - sharpnessPStar) *ᵥ 1) = 0 :=
  consistent_sub_one_dotProduct_one_eq_zero isConsistentSBPOperator_sharpnessP
    isConsistentSBPOperator_sharpnessPStar

private lemma monotone_of_castSucc_le_succ {M : ℕ} {t : Fin (M + 1) → ℝ}
    (ht : ∀ m : Fin M, t m.castSucc ≤ t m.succ) : Monotone t := by
  intro i j hij
  induction M with
  | zero =>
    have : i = j := Fin.ext (by omega)
    subst this
    exact le_rfl
  | succ M ih =>
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
      · exact ih (t := fun k ↦ t k.castSucc) (fun m ↦ ht m.castSucc)
          (Fin.castSucc_le_castSucc_iff.mp hij)
      · exact absurd hij (not_le_of_gt (Fin.castSucc_lt_last j'))
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
      · have hle : i' ≤ Fin.last M := Fin.le_last i'
        have hstep := ih (t := fun k ↦ t k.castSucc) (fun m ↦ ht m.castSucc) hle
        exact hstep.trans (by simpa [Fin.succ_last] using ht (Fin.last M))
      · exact le_rfl

/-- Multi-shift piecewise-adaptive stability with constant norm matrices `P`: along any
non-decreasing shift schedule `t 0 ≤ t 1 ≤ ⋯ ≤ t M` and time-varying (possibly inconsistent)
stiffness matrices `Q m k` satisfying `IsSBPOperator (P k) (Q m k)` on each subinterval
`(t_m, t_{m+1})`, any continuous piecewise trajectory solving `sbpSatRHS P (Q m) θ` on each open
subinterval satisfies `totalDiscreteEnergy P (u (t M)) ≤ totalDiscreteEnergy P (u (t 0))`. -/
theorem totalDiscreteEnergy_le_of_piecewise_sbpSat {K N : ℕ} [NeZero K]
    (M : ℕ) {t : Fin (M + 1) → ℝ}
    {P : Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {Q : Fin M → Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {θ : ℝ} {u : ℝ → Fin K → Fin (N + 1) → ℝ}
    (ht : ∀ m : Fin M, t m.castSucc ≤ t m.succ) (hθ : 0 ≤ θ)
    (hSBP : ∀ m k, IsSBPOperator (P k) (Q m k))
    (hcont : ContinuousOn u (Set.Icc (t 0) (t (Fin.last M))))
    (hode : ∀ m : Fin M, ∀ τ ∈ Set.Ioo (t m.castSucc) (t m.succ), ∀ k i,
      HasDerivAt (fun s ↦ u s k i) (sbpSatRHS P (Q m) θ (u τ) k i) τ) :
    totalDiscreteEnergy P (u (t (Fin.last M))) ≤ totalDiscreteEnergy P (u (t 0)) := by
  induction M with
  | zero =>
    have h0 : Fin.last 0 = (0 : Fin 1) := rfl
    rw [h0]
  | succ M ih =>
    let t' : Fin (M + 1) → ℝ := fun j ↦ t j.castSucc
    let Q' : Fin M → Fin K → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun m ↦ Q m.castSucc
    have hmono : Monotone t := monotone_of_castSucc_le_succ ht
    have ht' : ∀ m : Fin M, t' m.castSucc ≤ t' m.succ := fun m ↦ ht m.castSucc
    have ht0_le_mid : t 0 ≤ t (Fin.last M).castSucc := hmono (Fin.zero_le _)
    have hmid_le_last : t (Fin.last M).castSucc ≤ t (Fin.last (M + 1)) := by
      simpa [Fin.succ_last] using ht (Fin.last M)
    have hsub1 : Set.Icc (t' 0) (t' (Fin.last M)) ⊆ Set.Icc (t 0) (t (Fin.last (M + 1))) := by
      intro τ hτ
      have h0 : t' 0 = t 0 := by simp [t']
      rw [h0] at hτ
      exact ⟨hτ.1, hτ.2.trans hmid_le_last⟩
    have hsub2 : Set.Icc (t (Fin.last M).castSucc) (t (Fin.last (M + 1))) ⊆
        Set.Icc (t 0) (t (Fin.last (M + 1))) := fun τ hτ ↦
      ⟨ht0_le_mid.trans hτ.1, hτ.2⟩
    have hprev :
        totalDiscreteEnergy P (u (t' (Fin.last M))) ≤ totalDiscreteEnergy P (u (t' 0)) :=
      ih ht' (fun m k ↦ hSBP m.castSucc k) (hcont.mono hsub1) fun m τ hτ k i ↦
        hode m.castSucc τ hτ k i
    have hlast :
        totalDiscreteEnergy P (u (t (Fin.last (M + 1)))) ≤
          totalDiscreteEnergy P (u (t (Fin.last M).castSucc)) := by
      refine totalDiscreteEnergy_le_of_sbpSat hmid_le_last hθ (hSBP (Fin.last M))
        (hcont.mono hsub2) fun τ hτ k i ↦ ?_
      have hτ' : τ ∈ Set.Ioo (t (Fin.last M).castSucc) (t (Fin.last M).succ) := by
        simpa [Fin.succ_last] using hτ
      exact hode (Fin.last M) τ hτ' k i
    have ht0' : t' 0 = t 0 := by simp [t']
    rw [ht0'] at hprev
    exact hlast.trans hprev

/-- Lundquist–Nordström transmission map `2 (I + P⁻¹ PStar)⁻¹ u` across a norm change
`P ↦ PStar`. -/
@[nolint defsWithUnderscore]
noncomputable def lundquistTransmission {N : ℕ}
    (P PStar : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (u : Fin (N + 1) → ℝ) :
    Fin (N + 1) → ℝ :=
  (2 : ℝ) • ((1 + P⁻¹ * PStar)⁻¹ *ᵥ u)

theorem lundquistTransmission_def {N : ℕ}
    (P PStar : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (u : Fin (N + 1) → ℝ) :
    lundquistTransmission P PStar u = (2 : ℝ) • ((1 + P⁻¹ * PStar)⁻¹ *ᵥ u) := by rfl

private lemma inv_diagonal_of_ne_zero {N : ℕ} {d : Fin (N + 1) → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  exact mul_inv_cancel₀ (hd i)

private lemma one_add_inv_mul_diagonal_eq {N : ℕ} {p pStar : Fin (N + 1) → ℝ}
    (hp : ∀ i, 0 < p i) :
    1 + (Matrix.diagonal p)⁻¹ * Matrix.diagonal pStar =
      Matrix.diagonal (fun i ↦ (p i + pStar i) / p i) := by
  rw [inv_diagonal_of_ne_zero (fun i ↦ (hp i).ne'), Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one, Matrix.diagonal_add]
  congr 1
  ext i
  field_simp [(hp i).ne']

/-- Invertibility of `I + P⁻¹ PStar` for strictly positive diagonal norm matrices. -/
theorem isUnit_one_add_inv_mul_diagonal {N : ℕ} {p pStar : Fin (N + 1) → ℝ}
    (hp : ∀ i, 0 < p i) (hpStar : ∀ i, 0 < pStar i) :
    IsUnit (1 + (Matrix.diagonal p)⁻¹ * Matrix.diagonal pStar) := by
  rw [one_add_inv_mul_diagonal_eq hp, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro i
  exact isUnit_iff_ne_zero.mpr (div_pos (add_pos (hp i) (hpStar i)) (hp i)).ne'

/-- Componentwise formula for the Lundquist–Nordström transmission map with positive diagonal
weights: `2 p_i / (p_i + p_i^*) * u_i`. -/
theorem lundquistTransmission_diagonal_apply {N : ℕ} {p pStar : Fin (N + 1) → ℝ}
    (hp : ∀ i, 0 < p i) (hpStar : ∀ i, 0 < pStar i) (u : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    lundquistTransmission (Matrix.diagonal p) (Matrix.diagonal pStar) u i =
      2 * p i / (p i + pStar i) * u i := by
  have hden : ∀ j, (p j + pStar j) / p j ≠ 0 := fun j ↦
    (div_pos (add_pos (hp j) (hpStar j)) (hp j)).ne'
  rw [lundquistTransmission_def, one_add_inv_mul_diagonal_eq hp, inv_diagonal_of_ne_zero hden]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
  have hsum_ne : p i + pStar i ≠ 0 := (add_pos (hp i) (hpStar i)).ne'
  have hpi : p i ≠ 0 := (hp i).ne'
  field_simp [hsum_ne, hpi]

/-- Exact energy difference identity under the Lundquist–Nordström transmission map for positive
diagonal weights:
`‖u*‖_{PStar}^2 - ‖u‖_P^2 = - ∑ i, p_i ((p_i - p_i^*) / (p_i + p_i^*))^2 u_i^2`. -/
theorem pNormSq_lundquistTransmission_sub {N : ℕ} {p pStar : Fin (N + 1) → ℝ}
    (hp : ∀ i, 0 < p i) (hpStar : ∀ i, 0 < pStar i) (u : Fin (N + 1) → ℝ) :
    pNormSq (Matrix.diagonal pStar)
        (lundquistTransmission (Matrix.diagonal p) (Matrix.diagonal pStar) u) -
      pNormSq (Matrix.diagonal p) u =
      -∑ i : Fin (N + 1), p i * ((p i - pStar i) / (p i + pStar i)) ^ 2 * (u i) ^ 2 := by
  simp only [pNormSq_def, dotProduct, Matrix.mulVec_diagonal]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lundquistTransmission_diagonal_apply hp hpStar u i]
  have hden : p i + pStar i ≠ 0 := (add_pos (hp i) (hpStar i)).ne'
  field_simp [hden]
  ring

/-- Non-expansion of discrete energy under the Lundquist–Nordström transmission map for arbitrary
positive diagonal weights `p, pStar` (without requiring `P - PStar ≥ 0`). -/
theorem pNormSq_lundquistTransmission_le {N : ℕ} {p pStar : Fin (N + 1) → ℝ}
    (hp : ∀ i, 0 < p i) (hpStar : ∀ i, 0 < pStar i) (u : Fin (N + 1) → ℝ) :
    pNormSq (Matrix.diagonal pStar)
        (lundquistTransmission (Matrix.diagonal p) (Matrix.diagonal pStar) u) ≤
      pNormSq (Matrix.diagonal p) u := by
  rw [← sub_nonpos, pNormSq_lundquistTransmission_sub hp hpStar u, neg_nonpos]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (hp i).le (sq_nonneg _)) (sq_nonneg _)

end TransmissionAndStability

end Papers.arxiv_2307_14034
