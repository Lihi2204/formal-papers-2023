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

public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# High-Order Quasi-Helmholtz Projectors, Star Matrices, and Invariance

Orthogonal Moore–Penrose quasi-Helmholtz projectors, abstract high-order Star matrices from
injective charge-space testing operators, explicit nodal and $L^2(\Gamma)$ integral testing
realizations, solenoidal nullspace and rank-nullity characterizations, discrete Loop–Star
completeness, right-equivalence across injective charge-space operators (Proposition 1), and
projector invariance across all high-order Star matrix choices (Corollary 1) from
`arXiv:2308.15331v1`.

## Main declarations

- **Quasi-Helmholtz projectors**:
  `Papers.arxiv_2308_15331.mul_pinv_transpose_mul_self_mul_transpose`,
  `Papers.arxiv_2308_15331.qhNonSolenoidalProj`,
  `Papers.arxiv_2308_15331.qhSolenoidalProj`,
  `Papers.arxiv_2308_15331.qhNonSolenoidalProj_eq_rangeProjector`,
  `Papers.arxiv_2308_15331.qhSolenoidalProj_eq_complRangeProjector`.
- **Abstract Star matrix & charge testing**: `Papers.arxiv_2308_15331.abstractStarMatrix`,
  `Papers.arxiv_2308_15331.pointEvalTestingOperator`,
  `Papers.arxiv_2308_15331.integralTestingOperator`,
  `Papers.arxiv_2308_15331.transpose_abstractStarMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_2308_15331.rank_abstractStarMatrix`,
  `Papers.arxiv_2308_15331.finrank_ker_transpose_abstractStarMatrix`,
  `Papers.arxiv_2308_15331.gwpBasisCard`, `Papers.arxiv_2308_15331.cellPolyCard`,
  `Papers.arxiv_2308_15331.exists_loop_star_decomposition_of_solenoidal_mem_range`,
  `Papers.arxiv_2308_15331.rank_fromCols_abstractStarMatrix_eq_card`.
- **Basis factorization & invariance**: `Papers.arxiv_2308_15331.divCoeffMatrix`,
  `Papers.arxiv_2308_15331.operatorBasisMatrix`,
  `Papers.arxiv_2308_15331.exists_isUnit_abstractStarMatrix_eq_mul`,
  `Papers.arxiv_2308_15331.qhNonSolenoidalProj_abstractStarMatrix_eq`,
  `Papers.arxiv_2308_15331.qhSolenoidalProj_abstractStarMatrix_eq`.

## Source correspondence

- Section II (, Eqs. `\eqref{numGWPs}`, (6), `\eqref{eq:sigmadef}`):
  `Papers.arxiv_2308_15331.gwpBasisCard`, `Papers.arxiv_2308_15331.cellPolyCard`,
  `Papers.arxiv_2308_15331.two_mul_cellPolyCard`,
  `Papers.arxiv_2308_15331.pointEvalTestingOperator`,
  `Papers.arxiv_2308_15331.injective_pointEvalTestingOperator`.
- Section III-A (, Eqs. `\eqref{eq:dishelmholtz}`–`\eqref{eq:basisexpansion}`,
  Proposition 1, Corollary 1):
  `Papers.arxiv_2308_15331.apply_eq_zero_iff_of_injective`,
  `Papers.arxiv_2308_15331.abstractStarMatrix`,
  `Papers.arxiv_2308_15331.transpose_abstractStarMatrix_mulVec`,
  `Papers.arxiv_2308_15331.transpose_abstractStarMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_2308_15331.transpose_abstractStarMatrix_mul_eq_zero`,
  `Papers.arxiv_2308_15331.transpose_abstractStarMatrix_mul_loops_and_cycles_eq_zero`,
  `Papers.arxiv_2308_15331.rank_abstractStarMatrix`,
  `Papers.arxiv_2308_15331.rank_transpose_abstractStarMatrix`,
  `Papers.arxiv_2308_15331.finrank_ker_transpose_abstractStarMatrix`,
  `Papers.arxiv_2308_15331.rank_abstractStarMatrix_gwp`,
  `Papers.arxiv_2308_15331.finrank_ker_transpose_abstractStarMatrix_gwp`,
  `Papers.arxiv_2308_15331.exists_loop_star_decomposition_of_solenoidal_mem_range`,
  `Papers.arxiv_2308_15331.rank_fromCols_abstractStarMatrix_eq_card`,
  `Papers.arxiv_2308_15331.mul_pinv_transpose_mul_self_mul_transpose`,
  `Papers.arxiv_2308_15331.qhNonSolenoidalProj`,
  `Papers.arxiv_2308_15331.qhSolenoidalProj`,
  `Papers.arxiv_2308_15331.qhNonSolenoidalProj_eq_rangeProjector`,
  `Papers.arxiv_2308_15331.qhSolenoidalProj_eq_complRangeProjector`,
  `Papers.arxiv_2308_15331.qhNonSolenoidalProj_mul_qhSolenoidalProj`,
  `Papers.arxiv_2308_15331.qhSolenoidalProj_mul_qhNonSolenoidalProj`,
  `Papers.arxiv_2308_15331.qhSolenoidalProj_mulVec_eq_self_iff`,
  `Papers.arxiv_2308_15331.qhNonSolenoidalProj_mulVec_eq_zero_iff`,
  `Papers.arxiv_2308_15331.exists_mulVec_eq_iff_qhNonSolenoidalProj_mulVec_eq`,
  `Papers.arxiv_2308_15331.exists_mulVec_eq_iff_qhSolenoidalProj_mulVec_eq_zero`,
  `Papers.arxiv_2308_15331.divCoeffMatrix`,
  `Papers.arxiv_2308_15331.operatorBasisMatrix`,
  `Papers.arxiv_2308_15331.sum_divCoeffMatrix_smul_basis`,
  `Papers.arxiv_2308_15331.abstractStarMatrix_eq_divCoeffMatrix_mul_operatorBasisMatrix`,
  `Papers.arxiv_2308_15331.injective_iff_vecMul_operatorBasisMatrix_injective`,
  `Papers.arxiv_2308_15331.injective_iff_mulVec_transpose_operatorBasisMatrix_injective`,
  `Papers.arxiv_2308_15331.isUnit_operatorBasisMatrix`,
  `Papers.arxiv_2308_15331.isUnit_inv_operatorBasisMatrix_mul`,
  `Papers.arxiv_2308_15331.abstractStarMatrix_eq_mul_inv_operatorBasisMatrix_mul`,
  `Papers.arxiv_2308_15331.exists_isUnit_abstractStarMatrix_eq_mul`,
  `Papers.arxiv_2308_15331.qhNonSolenoidalProj_mul_of_isUnit`,
  `Papers.arxiv_2308_15331.qhSolenoidalProj_mul_of_isUnit`,
  `Papers.arxiv_2308_15331.qhNonSolenoidalProj_abstractStarMatrix_eq_rangeProjector`,
  `Papers.arxiv_2308_15331.qhSolenoidalProj_abstractStarMatrix_eq_complRangeProjector`,
  `Papers.arxiv_2308_15331.qhNonSolenoidalProj_abstractStarMatrix_eq`,
  `Papers.arxiv_2308_15331.qhSolenoidalProj_abstractStarMatrix_eq`.
- Section III-B:
  `Papers.arxiv_2308_15331.integralTestingOperator`,
  `Papers.arxiv_2308_15331.transpose_abstractStarMatrix_integralTestingOperator_apply`,
  `Papers.arxiv_2308_15331.injective_integralTestingOperator`.

## Formalization Notes

None.
-/

public section

open Filter Matrix MeasureTheory
open scoped ComplexOrder Topology

namespace Papers.arxiv_2308_15331

/-! ### Section 1: Moore–Penrose Normal-Equation Range Projector and Quasi-Helmholtz Projectors -/

section RealProjectors
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Normal-equation Moore–Penrose range-projector formula
`X * (Xᵀ * X).pinv * Xᵀ = X.rangeProjector`. -/
theorem mul_pinv_transpose_mul_self_mul_transpose (X : Matrix I J ℝ) :
    X * (Xᵀ * X).pinv * Xᵀ = X.rangeProjector := by
  set H : Matrix J J ℝ := Xᵀ * X
  have hHX : H * X.pinv = Xᵀ := by
    simpa only [H, conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_mul_self_mul_pinv X
  have hXH : X.pinvᵀ * H = X := by
    simpa only [H, transpose_mul, transpose_transpose, Matrix.mul_assoc] using
      congrArg Matrix.transpose hHX
  have hHHH : H * H.pinv * H = H := (Matrix.isMoorePenroseInverse_pinv H).isInnerInverse
  calc X * H.pinv * Xᵀ = (X.pinvᵀ * H) * H.pinv * (H * X.pinv) := by rw [hXH, hHX]
    _ = X.pinvᵀ * (H * H.pinv * H) * X.pinv := by simp only [Matrix.mul_assoc]
    _ = (X.pinvᵀ * H) * X.pinv := by rw [hHHH, Matrix.mul_assoc]
    _ = X.rangeProjector := by rw [hXH, X.rangeProjector_def]

/-- Non-solenoidal (Star) quasi-Helmholtz projector `S * (Sᵀ * S).pinv * Sᵀ : Matrix I I ℝ`. -/
noncomputable def qhNonSolenoidalProj (S : Matrix I J ℝ) : Matrix I I ℝ := S * (Sᵀ * S).pinv * Sᵀ
/-- Definitional expansion of `qhNonSolenoidalProj`. -/
theorem qhNonSolenoidalProj_def (S : Matrix I J ℝ) :
    qhNonSolenoidalProj S = S * (Sᵀ * S).pinv * Sᵀ := by rfl
/-- Solenoidal (Loop/Cycle) quasi-Helmholtz projector `1 - qhNonSolenoidalProj S : Matrix I I ℝ`. -/
noncomputable def qhSolenoidalProj [DecidableEq I] (S : Matrix I J ℝ) : Matrix I I ℝ :=
  1 - qhNonSolenoidalProj S
/-- Definitional expansion of `qhSolenoidalProj`. -/
theorem qhSolenoidalProj_def [DecidableEq I] (S : Matrix I J ℝ) :
    qhSolenoidalProj S = 1 - qhNonSolenoidalProj S := by rfl
/-- Identification of `qhNonSolenoidalProj S` with `S.rangeProjector`. -/
theorem qhNonSolenoidalProj_eq_rangeProjector (S : Matrix I J ℝ) :
    qhNonSolenoidalProj S = S.rangeProjector := mul_pinv_transpose_mul_self_mul_transpose S
/-- Identification of `qhSolenoidalProj S` with `S.complRangeProjector`. -/
theorem qhSolenoidalProj_eq_complRangeProjector [DecidableEq I] (S : Matrix I J ℝ) :
    qhSolenoidalProj S = S.complRangeProjector := by
  rw [qhSolenoidalProj_def, qhNonSolenoidalProj_eq_rangeProjector, S.complRangeProjector_eq_one_sub]

@[simp, grind =] theorem qhNonSolenoidalProj_zero : qhNonSolenoidalProj (0 : Matrix I J ℝ) = 0 := by
  rw [qhNonSolenoidalProj_eq_rangeProjector, rangeProjector_zero]
@[simp, grind =] theorem qhSolenoidalProj_zero [DecidableEq I] :
    qhSolenoidalProj (0 : Matrix I J ℝ) = 1 := by
  rw [qhSolenoidalProj_eq_complRangeProjector, complRangeProjector_zero]
/-- Symmetry of `qhNonSolenoidalProj S`. -/
theorem isSymm_qhNonSolenoidalProj (S : Matrix I J ℝ) : (qhNonSolenoidalProj S).IsSymm :=
  (qhNonSolenoidalProj_eq_rangeProjector S).symm ▸ isSymm_rangeProjector S
@[simp, grind =] theorem transpose_qhNonSolenoidalProj (S : Matrix I J ℝ) :
    (qhNonSolenoidalProj S)ᵀ = qhNonSolenoidalProj S := (isSymm_qhNonSolenoidalProj S).eq
/-- Symmetry of `qhSolenoidalProj S`. -/
theorem isSymm_qhSolenoidalProj [DecidableEq I] (S : Matrix I J ℝ) :
    (qhSolenoidalProj S).IsSymm :=
  (qhSolenoidalProj_eq_complRangeProjector S).symm ▸ isSymm_complRangeProjector S
@[simp, grind =] theorem transpose_qhSolenoidalProj [DecidableEq I] (S : Matrix I J ℝ) :
    (qhSolenoidalProj S)ᵀ = qhSolenoidalProj S := (isSymm_qhSolenoidalProj S).eq
@[simp, grind =] theorem qhNonSolenoidalProj_mul_self (S : Matrix I J ℝ) :
    qhNonSolenoidalProj S * qhNonSolenoidalProj S = qhNonSolenoidalProj S := by
  rw [qhNonSolenoidalProj_eq_rangeProjector, rangeProjector_mul_self]
@[simp, grind =] theorem qhSolenoidalProj_mul_self [DecidableEq I] (S : Matrix I J ℝ) :
    qhSolenoidalProj S * qhSolenoidalProj S = qhSolenoidalProj S := by
  rw [qhSolenoidalProj_eq_complRangeProjector, complRangeProjector_mul_self]
/-- Positive semidefiniteness of `qhNonSolenoidalProj S`. -/
theorem posSemidef_qhNonSolenoidalProj (S : Matrix I J ℝ) : (qhNonSolenoidalProj S).PosSemidef :=
  (qhNonSolenoidalProj_eq_rangeProjector S).symm ▸ posSemidef_rangeProjector S
/-- Positive semidefiniteness of `qhSolenoidalProj S`. -/
theorem posSemidef_qhSolenoidalProj [DecidableEq I] (S : Matrix I J ℝ) :
    (qhSolenoidalProj S).PosSemidef :=
  (qhSolenoidalProj_eq_complRangeProjector S).symm ▸ posSemidef_complRangeProjector S
@[simp, grind =] theorem qhNonSolenoidalProj_add_qhSolenoidalProj [DecidableEq I]
    (S : Matrix I J ℝ) : qhNonSolenoidalProj S + qhSolenoidalProj S = 1 := by
  rw [qhNonSolenoidalProj_eq_rangeProjector, qhSolenoidalProj_eq_complRangeProjector,
    rangeProjector_add_complRangeProjector]
@[simp, grind =] theorem qhSolenoidalProj_add_qhNonSolenoidalProj [DecidableEq I]
    (S : Matrix I J ℝ) : qhSolenoidalProj S + qhNonSolenoidalProj S = 1 := by
  rw [qhSolenoidalProj_eq_complRangeProjector, qhNonSolenoidalProj_eq_rangeProjector,
    complRangeProjector_add_rangeProjector]
/-- Mutual orthogonality `qhNonSolenoidalProj S * qhSolenoidalProj S = 0`. -/
@[simp, grind =] theorem qhNonSolenoidalProj_mul_qhSolenoidalProj [DecidableEq I]
    (S : Matrix I J ℝ) : qhNonSolenoidalProj S * qhSolenoidalProj S = 0 := by
  rw [qhNonSolenoidalProj_eq_rangeProjector, qhSolenoidalProj_eq_complRangeProjector,
    rangeProjector_mul_complRangeProjector]
/-- Mutual orthogonality `qhSolenoidalProj S * qhNonSolenoidalProj S = 0`. -/
@[simp, grind =] theorem qhSolenoidalProj_mul_qhNonSolenoidalProj [DecidableEq I]
    (S : Matrix I J ℝ) : qhSolenoidalProj S * qhNonSolenoidalProj S = 0 := by
  rw [qhSolenoidalProj_eq_complRangeProjector, qhNonSolenoidalProj_eq_rangeProjector,
    complRangeProjector_mul_rangeProjector]
@[simp, grind =] theorem qhNonSolenoidalProj_mul_eq_self (S : Matrix I J ℝ) :
    qhNonSolenoidalProj S * S = S := by
  rw [qhNonSolenoidalProj_eq_rangeProjector, rangeProjector_mul_eq_self]
@[simp, grind =] theorem transpose_mul_qhNonSolenoidalProj (S : Matrix I J ℝ) :
    Sᵀ * qhNonSolenoidalProj S = Sᵀ := by
  simpa only [transpose_mul, transpose_qhNonSolenoidalProj] using
    congrArg Matrix.transpose (qhNonSolenoidalProj_mul_eq_self S)
@[simp, grind =] theorem qhSolenoidalProj_mul_eq_zero [DecidableEq I] (S : Matrix I J ℝ) :
    qhSolenoidalProj S * S = 0 := by
  rw [qhSolenoidalProj_eq_complRangeProjector, complRangeProjector_mul_eq_zero]
@[simp, grind =] theorem transpose_mul_qhSolenoidalProj [DecidableEq I] (S : Matrix I J ℝ) :
    Sᵀ * qhSolenoidalProj S = 0 := by
  rw [qhSolenoidalProj_eq_complRangeProjector, transpose_mul_complRangeProjector]

/-- Kernel characterization `qhNonSolenoidalProj S *ᵥ j = 0 ↔ Sᵀ *ᵥ j = 0`. -/
theorem qhNonSolenoidalProj_mulVec_eq_zero_iff (S : Matrix I J ℝ) (j : I → ℝ) :
    qhNonSolenoidalProj S *ᵥ j = 0 ↔ Sᵀ *ᵥ j = 0 :=
  ⟨fun hj ↦ by rw [← transpose_mul_qhNonSolenoidalProj S, ← mulVec_mulVec, hj, mulVec_zero],
    fun hj ↦ by rw [qhNonSolenoidalProj_def, ← mulVec_mulVec, hj, mulVec_zero]⟩
/-- Fixed-point characterization `qhSolenoidalProj S *ᵥ j = j ↔ Sᵀ *ᵥ j = 0`. -/
theorem qhSolenoidalProj_mulVec_eq_self_iff [DecidableEq I] (S : Matrix I J ℝ) (j : I → ℝ) :
    qhSolenoidalProj S *ᵥ j = j ↔ Sᵀ *ᵥ j = 0 := by
  rw [qhSolenoidalProj_def, sub_mulVec, one_mulVec, sub_eq_self,
    qhNonSolenoidalProj_mulVec_eq_zero_iff]
/-- Column-space characterization `(∃ s, S *ᵥ s = j) ↔ qhNonSolenoidalProj S *ᵥ j = j`. -/
theorem exists_mulVec_eq_iff_qhNonSolenoidalProj_mulVec_eq (S : Matrix I J ℝ) (j : I → ℝ) :
    (∃ s : J → ℝ, S *ᵥ s = j) ↔ qhNonSolenoidalProj S *ᵥ j = j :=
  ⟨fun ⟨s, hs⟩ ↦ by rw [← hs, mulVec_mulVec, qhNonSolenoidalProj_mul_eq_self],
    fun hj ↦ ⟨((Sᵀ * S).pinv * Sᵀ) *ᵥ j,
      by rwa [mulVec_mulVec, ← Matrix.mul_assoc, ← qhNonSolenoidalProj_def]⟩⟩
/-- Complementary range characterization `(∃ s, S *ᵥ s = j) ↔ qhSolenoidalProj S *ᵥ j = 0`. -/
theorem exists_mulVec_eq_iff_qhSolenoidalProj_mulVec_eq_zero [DecidableEq I] (S : Matrix I J ℝ)
    (j : I → ℝ) : (∃ s : J → ℝ, S *ᵥ s = j) ↔ qhSolenoidalProj S *ᵥ j = 0 := by
  rw [exists_mulVec_eq_iff_qhNonSolenoidalProj_mulVec_eq, qhSolenoidalProj_def, sub_mulVec,
    one_mulVec, sub_eq_zero, eq_comm]
/-- Invariance of `qhNonSolenoidalProj` under right multiplication by an invertible matrix `M`. -/
theorem qhNonSolenoidalProj_mul_of_isUnit [DecidableEq J] (S : Matrix I J ℝ) {M : Matrix J J ℝ}
    (hM : IsUnit M) : qhNonSolenoidalProj (S * M) = qhNonSolenoidalProj S := by
  rw [qhNonSolenoidalProj_eq_rangeProjector, qhNonSolenoidalProj_eq_rangeProjector,
    rangeProjector_eq_of_isUnit_right S hM]
/-- Invariance of `qhSolenoidalProj` under right multiplication by an invertible matrix `M`. -/
theorem qhSolenoidalProj_mul_of_isUnit [DecidableEq I] [DecidableEq J] (S : Matrix I J ℝ)
    {M : Matrix J J ℝ} (hM : IsUnit M) : qhSolenoidalProj (S * M) = qhSolenoidalProj S := by
  rw [qhSolenoidalProj_def, qhSolenoidalProj_def, qhNonSolenoidalProj_mul_of_isUnit S hM]

end RealProjectors

/-! ### Section 2: Abstract High-Order Star Matrix, Charge Testing, Nullspace, and Rank -/

section AbstractStarMatrix
variable {P I J : Type*} [AddCommGroup P] [Module ℝ P]

/-- For an injective linear map `L : P →ₗ[ℝ] (J → ℝ)`, `L q = 0 ↔ q = 0`. -/
theorem apply_eq_zero_iff_of_injective {L : P →ₗ[ℝ] (J → ℝ)} (hL : Function.Injective L) (q : P) :
    L q = 0 ↔ q = 0 := map_eq_zero_iff L hL

/-- Abstract high-order Star matrix `Matrix.of fun i j ↦ L (divPsi i) j` for `divPsi : I → P`. -/
def abstractStarMatrix (divPsi : I → P) (L : P →ₗ[ℝ] (J → ℝ)) : Matrix I J ℝ :=
  Matrix.of fun i j ↦ L (divPsi i) j
/-- Definitional expansion of `abstractStarMatrix`. -/
theorem abstractStarMatrix_def (divPsi : I → P) (L : P →ₗ[ℝ] (J → ℝ)) :
    abstractStarMatrix divPsi L = Matrix.of fun i j ↦ L (divPsi i) j := by rfl
@[simp, grind =] theorem abstractStarMatrix_apply (divPsi : I → P) (L : P →ₗ[ℝ] (J → ℝ)) (i : I)
    (j : J) : abstractStarMatrix divPsi L i j = L (divPsi i) j := by rfl

section ChargeTestingRealizations
variable {Ω : Type*}

/-- Interpolatory point-evaluation operator `q ↦ (m ↦ q.1 (pts m))` on `Q ≤ (Ω → ℝ)`. -/
def pointEvalTestingOperator (pts : J → Ω) (Q : Submodule ℝ (Ω → ℝ)) : Q →ₗ[ℝ] (J → ℝ) where
  toFun q m := q.1 (pts m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Definitional expansion of `pointEvalTestingOperator`. -/
theorem pointEvalTestingOperator_def (pts : J → Ω) (Q : Submodule ℝ (Ω → ℝ)) (q : Q) :
    pointEvalTestingOperator pts Q q = fun m ↦ q.1 (pts m) := by rfl
@[simp, grind =] theorem pointEvalTestingOperator_apply (pts : J → Ω) (Q : Submodule ℝ (Ω → ℝ))
    (q : Q) (m : J) : pointEvalTestingOperator pts Q q m = q.1 (pts m) := by rfl

/-- Injectivity of `pointEvalTestingOperator pts Q` when `pts` is unisolvent on `Q`. -/
theorem injective_pointEvalTestingOperator (pts : J → Ω) (Q : Submodule ℝ (Ω → ℝ))
    (hpts : ∀ q : Q, (∀ m : J, q.1 (pts m) = 0) → q = 0) :
    Function.Injective (pointEvalTestingOperator pts Q) :=
  (injective_iff_map_eq_zero _).mpr fun q hq ↦ hpts q fun m ↦ congrFun hq m

/-- Integral charge-testing operator `q ↦ (m ↦ ∫ r, σ m r * q.1 r ∂μ)` on `Q ≤ (Ω → ℝ)`. -/
noncomputable def integralTestingOperator [MeasurableSpace Ω] (μ : Measure Ω)
    (σ : J → Ω → ℝ) (Q : Submodule ℝ (Ω → ℝ))
    (hint : ∀ (m : J) (q : Q), Integrable (fun r ↦ σ m r * q.1 r) μ) :
    Q →ₗ[ℝ] (J → ℝ) where
  toFun q m := ∫ r, σ m r * q.1 r ∂μ
  map_add' q₁ q₂ := funext fun m ↦ by
    have h1 := hint m q₁
    have h2 := hint m q₂
    simpa only [Submodule.coe_add, Pi.add_apply, mul_add] using integral_add h1 h2
  map_smul' c q := funext fun m ↦ by
    have hmul : (fun r ↦ σ m r * ((c • q : Q).1 r)) = fun r ↦ c * (σ m r * q.1 r) := by
      ext r; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
    simp only [hmul, integral_const_mul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
/-- Definitional expansion of `integralTestingOperator`. -/
theorem integralTestingOperator_def [MeasurableSpace Ω] (μ : Measure Ω)
    (σ : J → Ω → ℝ) (Q : Submodule ℝ (Ω → ℝ))
    (hint : ∀ (m : J) (q : Q), Integrable (fun r ↦ σ m r * q.1 r) μ) (q : Q) :
    integralTestingOperator μ σ Q hint q = fun m ↦ ∫ r, σ m r * q.1 r ∂μ := by rfl
@[simp, grind =] theorem integralTestingOperator_apply [MeasurableSpace Ω] (μ : Measure Ω)
    (σ : J → Ω → ℝ) (Q : Submodule ℝ (Ω → ℝ))
    (hint : ∀ (m : J) (q : Q), Integrable (fun r ↦ σ m r * q.1 r) μ) (q : Q) (m : J) :
    integralTestingOperator μ σ Q hint q m = ∫ r, σ m r * q.1 r ∂μ := by rfl

/-- Explicit entry formula `(Σ_p)ᵀ m n = ∫ r, σ m r * (divPsi n).1 r ∂μ` for integral testing. -/
theorem transpose_abstractStarMatrix_integralTestingOperator_apply [MeasurableSpace Ω]
    (μ : Measure Ω) (σ : J → Ω → ℝ) (Q : Submodule ℝ (Ω → ℝ))
    (hint : ∀ (m : J) (q : Q), Integrable (fun r ↦ σ m r * q.1 r) μ)
    (divPsi : I → Q) (m : J) (n : I) :
    (abstractStarMatrix divPsi (integralTestingOperator μ σ Q hint))ᵀ m n =
      ∫ r, σ m r * (divPsi n).1 r ∂μ := by
  rw [transpose_apply, abstractStarMatrix_apply, integralTestingOperator_apply]

/-- Injectivity of `integralTestingOperator` when testing against `σ` separates elements of `Q`. -/
theorem injective_integralTestingOperator [MeasurableSpace Ω] (μ : Measure Ω)
    (σ : J → Ω → ℝ) (Q : Submodule ℝ (Ω → ℝ))
    (hint : ∀ (m : J) (q : Q), Integrable (fun r ↦ σ m r * q.1 r) μ)
    (hsep : ∀ q : Q, (∀ m : J, ∫ r, σ m r * q.1 r ∂μ = 0) → q = 0) :
    Function.Injective (integralTestingOperator μ σ Q hint) :=
  (injective_iff_map_eq_zero _).mpr fun q hq ↦ hsep q fun m ↦ congrFun hq m

end ChargeTestingRealizations

section FintypeRow
variable [Fintype I]

/-- Action `(abstractStarMatrix divPsi L)ᵀ *ᵥ j = L (∑ i, j i • divPsi i)` on `j : I → ℝ`. -/
@[simp, grind =] theorem transpose_abstractStarMatrix_mulVec (divPsi : I → P) (L : P →ₗ[ℝ] (J → ℝ))
    (j : I → ℝ) : (abstractStarMatrix divPsi L)ᵀ *ᵥ j = L (∑ i : I, j i • divPsi i) := by
  ext m; simp only [mulVec, dotProduct, transpose_apply, abstractStarMatrix_apply, map_sum,
    map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Solenoidal nullspace equivalence for `(abstractStarMatrix divPsi L)ᵀ *ᵥ j = 0`. -/
theorem transpose_abstractStarMatrix_mulVec_eq_zero_iff (divPsi : I → P)
    {L : P →ₗ[ℝ] (J → ℝ)} (hL : Function.Injective L) (j : I → ℝ) :
    (abstractStarMatrix divPsi L)ᵀ *ᵥ j = 0 ↔ ∑ i : I, j i • divPsi i = 0 := by
  rw [transpose_abstractStarMatrix_mulVec, apply_eq_zero_iff_of_injective hL]

/-- Orthogonality `(abstractStarMatrix divPsi L)ᵀ * Λ = 0` for solenoidal columns. -/
theorem transpose_abstractStarMatrix_mul_eq_zero {K : Type*} (divPsi : I → P)
    (L : P →ₗ[ℝ] (J → ℝ)) {Λ : Matrix I K ℝ} (hΛ : ∀ k : K, ∑ i : I, Λ i k • divPsi i = 0) :
    (abstractStarMatrix divPsi L)ᵀ * Λ = 0 := by
  ext m k; simpa only [Matrix.mul_apply, mulVec, dotProduct, hΛ k, map_zero, Pi.zero_apply,
    Matrix.zero_apply] using congrFun (transpose_abstractStarMatrix_mulVec divPsi L (Λ · k)) m

/-- Orthogonality `(abstractStarMatrix divPsi L)ᵀ * Λ = 0` and `* H = 0` for loop/cycle matrices. -/
theorem transpose_abstractStarMatrix_mul_loops_and_cycles_eq_zero {K₁ K₂ : Type*}
    (divPsi : I → P) (L : P →ₗ[ℝ] (J → ℝ)) {Λ : Matrix I K₁ ℝ} {H : Matrix I K₂ ℝ}
    (hΛ : ∀ k : K₁, ∑ i : I, Λ i k • divPsi i = 0)
    (hH : ∀ k : K₂, ∑ i : I, H i k • divPsi i = 0) :
    (abstractStarMatrix divPsi L)ᵀ * Λ = 0 ∧ (abstractStarMatrix divPsi L)ᵀ * H = 0 :=
  ⟨transpose_abstractStarMatrix_mul_eq_zero divPsi L hΛ,
    transpose_abstractStarMatrix_mul_eq_zero divPsi L hH⟩

private def divLinComb (divPsi : I → P) : (I → ℝ) →ₗ[ℝ] P where
  toFun j := ∑ i : I, j i • divPsi i
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
    RingHom.id_apply]

private lemma range_divLinComb (divPsi : I → P) :
    LinearMap.range (divLinComb divPsi) = Submodule.span ℝ (Set.range divPsi) := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (j i) (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i₀, rfl⟩
    refine ⟨(Pi.single i₀ (1 : ℝ) : I → ℝ), ?_⟩
    change ∑ i : I, (Pi.single i₀ (1 : ℝ) : I → ℝ) i • divPsi i = divPsi i₀
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
      (fun h ↦ False.elim (h (Finset.mem_univ i₀))), Pi.single_eq_same, one_smul]

private lemma finrank_range_transpose_abstractStarMatrix (divPsi : I → P)
    {L : P →ₗ[ℝ] (J → ℝ)} (hL : Function.Injective L) :
    Module.finrank ℝ (LinearMap.range (abstractStarMatrix divPsi L)ᵀ.mulVecLin) =
      Module.finrank ℝ (Submodule.span ℝ (Set.range divPsi)) := by
  let S : Submodule ℝ P := Submodule.span ℝ (Set.range divPsi)
  let R : Submodule ℝ (J → ℝ) := LinearMap.range (abstractStarMatrix divPsi L)ᵀ.mulVecLin
  have hmem : ∀ p ∈ S, L p ∈ R := fun p hp ↦ by
    change p ∈ Submodule.span ℝ (Set.range divPsi) at hp; rw [← range_divLinComb] at hp
    obtain ⟨j, rfl⟩ := hp
    exact ⟨j, by rw [mulVecLin_apply, transpose_abstractStarMatrix_mulVec]; rfl⟩
  let f : S →ₗ[ℝ] R := L.restrict (p := S) (q := R) hmem
  have hf_bij : Function.Bijective f := by
    refine ⟨fun x y hxy ↦ Subtype.ext (hL (congrArg Subtype.val hxy)), fun ⟨y, ⟨j, hj⟩⟩ ↦ ?_⟩
    have hjS : divLinComb divPsi j ∈ S := by
      change divLinComb divPsi j ∈ Submodule.span ℝ (Set.range divPsi)
      rw [← range_divLinComb]; exact ⟨j, rfl⟩
    refine ⟨⟨divLinComb divPsi j, hjS⟩, Subtype.ext ?_⟩
    change L (divLinComb divPsi j) = y
    rw [← hj, mulVecLin_apply, transpose_abstractStarMatrix_mulVec]; rfl
  exact (LinearEquiv.ofBijective f hf_bij).finrank_eq.symm

/-- Nullspace dimension formula for `(abstractStarMatrix divPsi L)ᵀ` when `L` is injective. -/
theorem finrank_ker_transpose_abstractStarMatrix (divPsi : I → P)
    {L : P →ₗ[ℝ] (J → ℝ)} (hL : Function.Injective L) :
    Module.finrank ℝ (LinearMap.ker (abstractStarMatrix divPsi L)ᵀ.mulVecLin) =
      Fintype.card I - Module.finrank ℝ (Submodule.span ℝ (Set.range divPsi)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (abstractStarMatrix divPsi L)ᵀ.mulVecLin
  rw [finrank_range_transpose_abstractStarMatrix divPsi hL, Module.finrank_fintype_fun_eq_card] at h
  omega

end FintypeRow

/-- Rank formula `(abstractStarMatrix divPsi L).rank = finrank ℝ (span ℝ (range divPsi))`. -/
theorem rank_abstractStarMatrix [Finite I] [Fintype J] (divPsi : I → P) {L : P →ₗ[ℝ] (J → ℝ)}
    (hL : Function.Injective L) :
    (abstractStarMatrix divPsi L).rank =
      Module.finrank ℝ (Submodule.span ℝ (Set.range divPsi)) := by
  have := Fintype.ofFinite I
  rw [← Matrix.rank_transpose, Matrix.rank, finrank_range_transpose_abstractStarMatrix divPsi hL]

/-- Number `N_p = (p + 1) * E_int + p * (p + 1) * C` of `p`-th order GWP basis functions. -/
def gwpBasisCard (p E_int C : ℕ) : ℕ := (p + 1) * E_int + p * (p + 1) * C
/-- Definitional expansion of `gwpBasisCard`. -/
theorem gwpBasisCard_def (p E_int C : ℕ) :
    gwpBasisCard p E_int C = (p + 1) * E_int + p * (p + 1) * C := by rfl
/-- Dimension `M_p = ((p + 1) * (p + 2) / 2) * C` of cell-wise polynomials of degree `≤ p`. -/
def cellPolyCard (p C : ℕ) : ℕ := (p + 1) * (p + 2) / 2 * C
/-- Definitional expansion of `cellPolyCard`. -/
theorem cellPolyCard_def (p C : ℕ) :
    cellPolyCard p C = (p + 1) * (p + 2) / 2 * C := by rfl

/-- Exact divisibility identity `2 * cellPolyCard p C = (p + 1) * (p + 2) * C`. -/
theorem two_mul_cellPolyCard (p C : ℕ) : 2 * cellPolyCard p C = (p + 1) * (p + 2) * C := by
  have hdvd : 2 ∣ (p + 1) * (p + 2) := by
    rcases Nat.even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact dvd_mul_of_dvd_right ⟨k + 1, by ring⟩ _
    · exact dvd_mul_of_dvd_left ⟨k + 1, by ring⟩ _
  rw [cellPolyCard_def, ← Nat.mul_assoc, Nat.mul_div_cancel' hdvd]

/-- GWP rank formula `(abstractStarMatrix divPsi L).rank = M_p - N_bodies`. -/
theorem rank_abstractStarMatrix_gwp [Finite I] [Fintype J] (divPsi : I → P)
    {L : P →ₗ[ℝ] (J → ℝ)} (hL : Function.Injective L) (p C N_bodies : ℕ)
    (hdiv_dim : Module.finrank ℝ (Submodule.span ℝ (Set.range divPsi)) =
      cellPolyCard p C - N_bodies) :
    (abstractStarMatrix divPsi L).rank = cellPolyCard p C - N_bodies := by
  rw [rank_abstractStarMatrix divPsi hL, hdiv_dim]

/-- GWP solenoidal nullspace dimension `N_p - M_p + N_bodies` of
`(abstractStarMatrix divPsi L)ᵀ`. -/
theorem finrank_ker_transpose_abstractStarMatrix_gwp [Fintype I] (divPsi : I → P)
    {L : P →ₗ[ℝ] (J → ℝ)} (hL : Function.Injective L) (p E_int C N_bodies : ℕ)
    (hcard : Fintype.card I = gwpBasisCard p E_int C)
    (hdiv_dim : Module.finrank ℝ (Submodule.span ℝ (Set.range divPsi)) =
      cellPolyCard p C - N_bodies)
    (hbodies : N_bodies ≤ cellPolyCard p C)
    (hsub : cellPolyCard p C ≤ gwpBasisCard p E_int C) :
    Module.finrank ℝ (LinearMap.ker (abstractStarMatrix divPsi L)ᵀ.mulVecLin) =
      gwpBasisCard p E_int C - cellPolyCard p C + N_bodies := by
  rw [finrank_ker_transpose_abstractStarMatrix divPsi hL, hcard, hdiv_dim]
  omega

section FintypeRowCol
variable [Fintype I] [Fintype J]

/-- Transpose rank equality for `abstractStarMatrix divPsi L`. -/
theorem rank_transpose_abstractStarMatrix (divPsi : I → P) (L : P →ₗ[ℝ] (J → ℝ)) :
    (abstractStarMatrix divPsi L)ᵀ.rank = (abstractStarMatrix divPsi L).rank :=
  Matrix.rank_transpose _

/-- Discrete quasi-Helmholtz Loop–Star decomposition `j = Σ_p *ᵥ s + Λ *ᵥ l + H *ᵥ h`. -/
theorem exists_loop_star_decomposition_of_solenoidal_mem_range {K₁ K₂ : Type*}
    [Fintype K₁] [Fintype K₂] (divPsi : I → P) {L : P →ₗ[ℝ] (J → ℝ)}
    (hL : Function.Injective L) {Λ : Matrix I K₁ ℝ} {H : Matrix I K₂ ℝ}
    (hSol : ∀ j : I → ℝ, ∑ i : I, j i • divPsi i = 0 →
      j ∈ LinearMap.range (Matrix.fromCols Λ H).mulVecLin) (j : I → ℝ) :
    ∃ (s : J → ℝ) (l : K₁ → ℝ) (h : K₂ → ℝ),
      j = abstractStarMatrix divPsi L *ᵥ s + Λ *ᵥ l + H *ᵥ h := by
  classical
  set S : Matrix I J ℝ := abstractStarMatrix divPsi L
  let s : J → ℝ := ((Sᵀ * S).pinv * Sᵀ) *ᵥ j
  have hs : S *ᵥ s = qhNonSolenoidalProj S *ᵥ j := by
    dsimp only [s]; rw [mulVec_mulVec, ← Matrix.mul_assoc, ← qhNonSolenoidalProj_def]
  let j_sol : I → ℝ := qhSolenoidalProj S *ᵥ j
  have hjsol_div : ∑ i : I, j_sol i • divPsi i = 0 := by
    refine (transpose_abstractStarMatrix_mulVec_eq_zero_iff divPsi hL j_sol).mp ?_
    dsimp only [j_sol]; rw [mulVec_mulVec, transpose_mul_qhSolenoidalProj, zero_mulVec]
  obtain ⟨lh, hlh⟩ := hSol j_sol hjsol_div
  have hlh_mul : Λ *ᵥ (lh ∘ Sum.inl) + H *ᵥ (lh ∘ Sum.inr) = j_sol :=
    (fromCols_mulVec Λ H lh).symm.trans hlh
  refine ⟨s, lh ∘ Sum.inl, lh ∘ Sum.inr, ?_⟩
  calc j = (qhNonSolenoidalProj S + qhSolenoidalProj S) *ᵥ j := by
          rw [qhNonSolenoidalProj_add_qhSolenoidalProj, one_mulVec]
    _ = qhNonSolenoidalProj S *ᵥ j + j_sol := add_mulVec _ _ j
    _ = S *ᵥ s + Λ *ᵥ (lh ∘ Sum.inl) + H *ᵥ (lh ∘ Sum.inr) := by rw [← hs, ← hlh_mul, ← add_assoc]

/-- Full-rank completeness of `[Σ_p, Λ_p, H_p]` (`rank = Fintype.card I`). -/
theorem rank_fromCols_abstractStarMatrix_eq_card {K₁ K₂ : Type*}
    [Fintype K₁] [Fintype K₂] (divPsi : I → P) {L : P →ₗ[ℝ] (J → ℝ)}
    (hL : Function.Injective L) {Λ : Matrix I K₁ ℝ} {H : Matrix I K₂ ℝ}
    (hSol : ∀ j : I → ℝ, ∑ i : I, j i • divPsi i = 0 →
      j ∈ LinearMap.range (Matrix.fromCols Λ H).mulVecLin) :
    (Matrix.fromCols (abstractStarMatrix divPsi L) (Matrix.fromCols Λ H)).rank =
      Fintype.card I := by
  set M := Matrix.fromCols (abstractStarMatrix divPsi L) (Matrix.fromCols Λ H)
  have htop : LinearMap.range M.mulVecLin = ⊤ := by
    rw [eq_top_iff]; intro j _
    obtain ⟨s, l, h, hj⟩ := exists_loop_star_decomposition_of_solenoidal_mem_range divPsi hL hSol j
    refine ⟨Sum.elim s (Sum.elim l h), ?_⟩
    rw [mulVecLin_apply, fromCols_mulVec, fromCols_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, ← add_assoc, ← hj]
  rw [Matrix.rank, htop, finrank_top, Module.finrank_fintype_fun_eq_card]

end FintypeRowCol

/-! ### Section 3: Charge-Space Basis Factorization and Projector Invariance -/

section BasisFactorization
variable {B : Type*}

/-- Divergence basis-expansion coefficient matrix `Matrix.of fun i k ↦ b.repr (divPsi i) k`. -/
noncomputable def divCoeffMatrix (b : Module.Basis B ℝ P) (divPsi : I → P) : Matrix I B ℝ :=
  Matrix.of fun i k ↦ b.repr (divPsi i) k
/-- Definitional expansion of `divCoeffMatrix`. -/
theorem divCoeffMatrix_def (b : Module.Basis B ℝ P) (divPsi : I → P) :
    divCoeffMatrix b divPsi = Matrix.of fun i k ↦ b.repr (divPsi i) k := by rfl
@[simp, grind =] theorem divCoeffMatrix_apply (b : Module.Basis B ℝ P) (divPsi : I → P) (i : I)
    (k : B) : divCoeffMatrix b divPsi i k = b.repr (divPsi i) k := by rfl

/-- Operator basis matrix `(operatorBasisMatrix b L) k j = L (b k) j`. -/
noncomputable def operatorBasisMatrix (b : Module.Basis B ℝ P) (L : P →ₗ[ℝ] (J → ℝ)) :
    Matrix B J ℝ := Matrix.of fun k j ↦ L (b k) j
/-- Definitional expansion of `operatorBasisMatrix`. -/
theorem operatorBasisMatrix_def (b : Module.Basis B ℝ P) (L : P →ₗ[ℝ] (J → ℝ)) :
    operatorBasisMatrix b L = Matrix.of fun k j ↦ L (b k) j := by rfl
@[simp, grind =] theorem operatorBasisMatrix_apply (b : Module.Basis B ℝ P) (L : P →ₗ[ℝ] (J → ℝ))
    (k : B) (j : J) : operatorBasisMatrix b L k j = L (b k) j := by rfl

section FintypeBasis
variable [Fintype B]

/-- Basis expansion `∑ k, divCoeffMatrix b divPsi i k • b k = divPsi i`. -/
theorem sum_divCoeffMatrix_smul_basis (b : Module.Basis B ℝ P) (divPsi : I → P) (i : I) :
    ∑ k : B, divCoeffMatrix b divPsi i k • b k = divPsi i := b.sum_repr (divPsi i)

/-- Basis factorization of `abstractStarMatrix divPsi L`. -/
theorem abstractStarMatrix_eq_divCoeffMatrix_mul_operatorBasisMatrix (b : Module.Basis B ℝ P)
    (divPsi : I → P) (L : P →ₗ[ℝ] (J → ℝ)) :
    abstractStarMatrix divPsi L = divCoeffMatrix b divPsi * operatorBasisMatrix b L := by
  ext i j
  rw [abstractStarMatrix_apply, Matrix.mul_apply, ← sum_divCoeffMatrix_smul_basis b divPsi i]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    operatorBasisMatrix_apply, divCoeffMatrix_apply]

private lemma vecMul_operatorBasisMatrix_eq (b : Module.Basis B ℝ P) (L : P →ₗ[ℝ] (J → ℝ))
    (x : B → ℝ) : x ᵥ* operatorBasisMatrix b L = L (b.equivFun.symm x) := by
  ext j; rw [Module.Basis.equivFun_symm_apply, map_sum, Finset.sum_apply]
  simp only [vecMul, dotProduct, operatorBasisMatrix_apply, map_smul, Pi.smul_apply, smul_eq_mul]

/-- `L` is injective if and only if `(operatorBasisMatrix b L).vecMul` is injective. -/
theorem injective_iff_vecMul_operatorBasisMatrix_injective (b : Module.Basis B ℝ P)
    (L : P →ₗ[ℝ] (J → ℝ)) :
    Function.Injective L ↔ Function.Injective (operatorBasisMatrix b L).vecMul := by
  rw [show (operatorBasisMatrix b L).vecMul = L ∘ b.equivFun.symm from
    funext (vecMul_operatorBasisMatrix_eq b L)]
  exact ⟨fun hL ↦ hL.comp b.equivFun.symm.injective,
    fun hcomp _ _ hp ↦ b.equivFun.injective (hcomp (by simpa using hp))⟩

/-- `L` is injective if and only if `(operatorBasisMatrix b L)ᵀ.mulVec` is injective. -/
theorem injective_iff_mulVec_transpose_operatorBasisMatrix_injective (b : Module.Basis B ℝ P)
    (L : P →ₗ[ℝ] (J → ℝ)) :
    Function.Injective L ↔ Function.Injective (operatorBasisMatrix b L)ᵀ.mulVec := by
  rw [show (operatorBasisMatrix b L)ᵀ.mulVec = (operatorBasisMatrix b L).vecMul by
    ext x j; simp only [mulVec, vecMul, dotProduct, transpose_apply, mul_comm]]
  exact injective_iff_vecMul_operatorBasisMatrix_injective b L

/-- Range-projector reduction of `qhNonSolenoidalProj (abstractStarMatrix divPsi L)`. -/
theorem qhNonSolenoidalProj_abstractStarMatrix_eq_rangeProjector [Fintype I] [Fintype J]
    (b : Module.Basis B ℝ P) (divPsi : I → P) {L : P →ₗ[ℝ] (J → ℝ)} (hL : Function.Injective L) :
    qhNonSolenoidalProj (abstractStarMatrix divPsi L) =
      (divCoeffMatrix b divPsi).rangeProjector := by
  rw [qhNonSolenoidalProj_eq_rangeProjector,
    abstractStarMatrix_eq_divCoeffMatrix_mul_operatorBasisMatrix b divPsi L,
    rangeProjector_mul_eq_of_vecMul_injective _
      ((injective_iff_vecMul_operatorBasisMatrix_injective b L).mp hL)]

/-- Complementary range-projector reduction of `qhSolenoidalProj (abstractStarMatrix divPsi L)`. -/
theorem qhSolenoidalProj_abstractStarMatrix_eq_complRangeProjector [Fintype I] [DecidableEq I]
    [Fintype J] (b : Module.Basis B ℝ P) (divPsi : I → P) {L : P →ₗ[ℝ] (J → ℝ)}
    (hL : Function.Injective L) :
    qhSolenoidalProj (abstractStarMatrix divPsi L) =
      (divCoeffMatrix b divPsi).complRangeProjector := by
  rw [qhSolenoidalProj_def, qhNonSolenoidalProj_abstractStarMatrix_eq_rangeProjector b divPsi hL,
    complRangeProjector_eq_one_sub]

end FintypeBasis

section SquareBasis
variable [Fintype J] [DecidableEq J]

/-- Square-case invertibility `IsUnit (operatorBasisMatrix b L)` for `b : Module.Basis J ℝ P`. -/
theorem isUnit_operatorBasisMatrix (b : Module.Basis J ℝ P) {L : P →ₗ[ℝ] (J → ℝ)}
    (hL : Function.Injective L) : IsUnit (operatorBasisMatrix b L) := by
  have hrank : (operatorBasisMatrix b L).rank = Fintype.card J :=
    (rank_eq_card_iff_vecMul_injective _).mpr
      ((injective_iff_vecMul_operatorBasisMatrix_injective b L).mp hL)
  exact (mulVec_injective_iff_isUnit (A := operatorBasisMatrix b L)).mp
    ((rank_eq_card_iff_mulVec_injective _).mp hrank)

/-- Invertibility of `(operatorBasisMatrix b L)⁻¹ * operatorBasisMatrix b L'` for injective maps. -/
theorem isUnit_inv_operatorBasisMatrix_mul (b : Module.Basis J ℝ P) {L L' : P →ₗ[ℝ] (J → ℝ)}
    (hL : Function.Injective L) (hL' : Function.Injective L') :
    IsUnit ((operatorBasisMatrix b L)⁻¹ * operatorBasisMatrix b L') :=
  ((isUnit_nonsing_inv_iff (A := operatorBasisMatrix b L)).mpr
    (isUnit_operatorBasisMatrix b hL)).mul (isUnit_operatorBasisMatrix b hL')

/-- Square-case transition formula via `(operatorBasisMatrix b L)⁻¹ * operatorBasisMatrix b L'`. -/
theorem abstractStarMatrix_eq_mul_inv_operatorBasisMatrix_mul (b : Module.Basis J ℝ P)
    (divPsi : I → P) {L : P →ₗ[ℝ] (J → ℝ)} (hL : Function.Injective L) (L' : P →ₗ[ℝ] (J → ℝ)) :
    abstractStarMatrix divPsi L' =
      abstractStarMatrix divPsi L * ((operatorBasisMatrix b L)⁻¹ * operatorBasisMatrix b L') := by
  have hdet := (isUnit_iff_isUnit_det _).mp (isUnit_operatorBasisMatrix b hL)
  rw [abstractStarMatrix_eq_divCoeffMatrix_mul_operatorBasisMatrix b divPsi L',
    abstractStarMatrix_eq_divCoeffMatrix_mul_operatorBasisMatrix b divPsi L,
    ← Matrix.mul_assoc, Matrix.mul_assoc (divCoeffMatrix b divPsi), mul_nonsing_inv _ hdet,
    Matrix.mul_one]

end SquareBasis

/-- Right-equivalence of Star matrices: for injective `L, L' : P →ₗ[ℝ] (J → ℝ)`, some invertible
`M : Matrix J J ℝ` satisfies `abstractStarMatrix divPsi L' = abstractStarMatrix divPsi L * M`. -/
theorem exists_isUnit_abstractStarMatrix_eq_mul [Fintype J] [DecidableEq J] (divPsi : I → P)
    {L L' : P →ₗ[ℝ] (J → ℝ)} (hL : Function.Injective L) (hL' : Function.Injective L') :
    ∃ M : Matrix J J ℝ,
      IsUnit M ∧ abstractStarMatrix divPsi L' = abstractStarMatrix divPsi L * M := by
  let U₁ : Submodule ℝ (J → ℝ) := LinearMap.range L
  let U₂ : Submodule ℝ (J → ℝ) := LinearMap.range L'
  let e_r : U₁ ≃ₗ[ℝ] U₂ :=
    (LinearEquiv.ofInjective L hL).symm.trans (LinearEquiv.ofInjective L' hL')
  obtain ⟨W₁, hC₁⟩ := Submodule.exists_isCompl U₁
  obtain ⟨W₂, hC₂⟩ := Submodule.exists_isCompl U₂
  have h₁ : Module.finrank ℝ U₁ + Module.finrank ℝ W₁ = Module.finrank ℝ (J → ℝ) := by
    rw [← Module.finrank_prod, (Submodule.prodEquivOfIsCompl U₁ W₁ hC₁).finrank_eq]
  have h₂ : Module.finrank ℝ U₂ + Module.finrank ℝ W₂ = Module.finrank ℝ (J → ℝ) := by
    rw [← Module.finrank_prod, (Submodule.prodEquivOfIsCompl U₂ W₂ hC₂).finrank_eq]
  let e_c : W₁ ≃ₗ[ℝ] W₂ := LinearEquiv.ofFinrankEq W₁ W₂ (by have := e_r.finrank_eq; omega)
  let e : (J → ℝ) ≃ₗ[ℝ] (J → ℝ) := (Submodule.prodEquivOfIsCompl U₁ W₁ hC₁).symm.trans
    ((e_r.prodCongr e_c).trans (Submodule.prodEquivOfIsCompl U₂ W₂ hC₂))
  have heL : ∀ p : P, e (L p) = L' p := fun p ↦ by
    let u₁ : U₁ := ⟨L p, LinearMap.mem_range_self L p⟩
    let u₂ : U₂ := ⟨L' p, LinearMap.mem_range_self L' p⟩
    have hsymm : (Submodule.prodEquivOfIsCompl U₁ W₁ hC₁).symm (L p) = (u₁, 0) :=
      (Submodule.prodEquivOfIsCompl U₁ W₁ hC₁).symm_apply_eq.mpr (add_zero (L p)).symm
    have her : e_r u₁ = u₂ := by
      have h0 : LinearEquiv.ofInjective L hL p = u₁ := rfl
      change LinearEquiv.ofInjective L' hL' ((LinearEquiv.ofInjective L hL).symm u₁) = u₂
      rw [← h0, LinearEquiv.symm_apply_apply]; rfl
    change (Submodule.prodEquivOfIsCompl U₂ W₂ hC₂)
      ((e_r.prodCongr e_c) ((Submodule.prodEquivOfIsCompl U₁ W₁ hC₁).symm (L p))) = L' p
    rw [hsymm, show (e_r.prodCongr e_c) (u₁, 0) = (u₂, 0) from Prod.ext her e_c.map_zero]
    exact add_zero (L' p)
  let N : Matrix J J ℝ := LinearMap.toMatrix' e.toLinearMap
  let N' : Matrix J J ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hNN : N * N' = 1 := by
    dsimp only [N, N']; rw [← LinearMap.toMatrix'_comp, e.comp_symm, LinearMap.toMatrix'_id]
  have hN'N : N' * N = 1 := by
    dsimp only [N, N']; rw [← LinearMap.toMatrix'_comp, e.symm_comp, LinearMap.toMatrix'_id]
  refine ⟨Nᵀ, ⟨⟨Nᵀ, N'ᵀ,
    by simpa only [transpose_mul, transpose_one] using congrArg Matrix.transpose hN'N,
    by simpa only [transpose_mul, transpose_one] using congrArg Matrix.transpose hNN⟩, rfl⟩, ?_⟩
  ext i j; rw [abstractStarMatrix_apply,
    ← (LinearMap.toMatrix'_mulVec e.toLinearMap (L (divPsi i))).trans (heL (divPsi i))]
  dsimp only [N]
  simp only [mulVec, dotProduct, Matrix.mul_apply, abstractStarMatrix_apply, transpose_apply,
    mul_comm]

/-- Invariance of `qhNonSolenoidalProj (abstractStarMatrix divPsi L)` across injective operators. -/
theorem qhNonSolenoidalProj_abstractStarMatrix_eq {J₁ J₂ : Type*} [Fintype I] [Fintype J₁]
    [Fintype J₂] (divPsi : I → P) {L₁ : P →ₗ[ℝ] (J₁ → ℝ)} {L₂ : P →ₗ[ℝ] (J₂ → ℝ)}
    (hL₁ : Function.Injective L₁) (hL₂ : Function.Injective L₂) :
    qhNonSolenoidalProj (abstractStarMatrix divPsi L₁) =
      qhNonSolenoidalProj (abstractStarMatrix divPsi L₂) := by
  have : FiniteDimensional ℝ P := Module.Finite.of_injective L₁ hL₁
  let b := Module.finBasis ℝ P
  rw [qhNonSolenoidalProj_abstractStarMatrix_eq_rangeProjector b divPsi hL₁,
    qhNonSolenoidalProj_abstractStarMatrix_eq_rangeProjector b divPsi hL₂]

/-- Invariance of `qhSolenoidalProj (abstractStarMatrix divPsi L)` across injective operators. -/
theorem qhSolenoidalProj_abstractStarMatrix_eq {J₁ J₂ : Type*} [Fintype I] [DecidableEq I]
    [Fintype J₁] [Fintype J₂] (divPsi : I → P) {L₁ : P →ₗ[ℝ] (J₁ → ℝ)}
    {L₂ : P →ₗ[ℝ] (J₂ → ℝ)} (hL₁ : Function.Injective L₁) (hL₂ : Function.Injective L₂) :
    qhSolenoidalProj (abstractStarMatrix divPsi L₁) =
      qhSolenoidalProj (abstractStarMatrix divPsi L₂) := by
  rw [qhSolenoidalProj_def, qhSolenoidalProj_def,
    qhNonSolenoidalProj_abstractStarMatrix_eq divPsi hL₁ hL₂]

end BasisFactorization
end AbstractStarMatrix

end Papers.arxiv_2308_15331
