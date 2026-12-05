module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Cros, Pierre-Olivier Amblard,
   Christophe Prieur, Jean-François Da Rocha, "Optimality of Split Covariance Intersection
   Fusion", arXiv:2307.14741, https://arxiv.org/abs/2307.14741. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Matrix Order, Square-Root, Woodbury, and Calculus Helpers

Reusable real matrix Loewner order, positive-definite square-root congruence, Woodbury matrix
inversion, rank-one outer-product correlation bounds, and matrix differential calculus helpers
used across the formalization of Split Covariance Intersection optimality (`arXiv:2307.14741`).

## Main declarations

- **Symmetric congruence & Loewner order**: `le_iff_dotProduct_mulVec_of_isSymm`,
  `le_congruence_transpose`, `le_congruence_of_isSymm`, `posDef_symm_mul_mul_of_isUnit`,
  `posSemidef_symm_mul_posDef_mul`, `posSemidef_mul_symm_mul_symm_mul`,
  `mulVec_eq_of_le_of_dotProduct_eq`, `dotProduct_mulVec_smul_add_smul`,
  `exists_pos_smul_one_le_of_posDef`, `exists_pos_le_smul_one_of_posDef`,
  `posDef_of_posDef_le`.
- **Split-pencil parallel sums**: `mul_add_smul_inv_mul_eq`, `mul_add_smul_inv_mul_comm`,
  `posDef_mul_add_smul_inv_mul`, `posDef_inv_mul_add_mul_inv`.
- **Square roots, rank-one outer products, and block Schur bounds**:
  `exists_posDef_mul_self_eq`, `inv_mul_inv_of_mul_self_eq`,
  `transpose_mul_smul_vecMulVec`, `smul_vecMulVec_transpose_mul_le_one`,
  `posSemidef_fromBlocks_of_mul_self`, `posSemidef_fromBlocks_iff_mul_inv_transpose_le`,
  `isCompact_setOf_fromBlocks_posSemidef`.
- **Woodbury identities**: `woodbury_add`, `woodbury_sub`.
- **Matrix calculus & convexity**: `isOpen_setOf_posDef_of_continuous_isSymm`,
  `exists_pos_Ioo_posDef_affine`, `exists_pos_Ioo_posDef_split_pencils`,
  `hasDerivAt_matrix_const`, `hasDerivAt_matrix_neg`, `hasDerivAt_matrix_add`,
  `hasDerivAt_matrix_sub`, `hasDerivAt_matrix_smul`, `hasDerivAt_matrix_mul`,
  `hasDerivAt_dotProduct_mulVec_of_isSymm`, `hasDerivAt_const_dotProduct_mulVec`,
  `hasDerivAt_matrix_trace`, `contDiff_matrix_adjugate`, `contDiffAt_matrix_inv`,
  `contDiffOn_matrix_inv`, `contDiffOn_matrix_mul`, `hasDerivAt_matrix_inv`,
  `hasDerivAt_affine_inv`, `hasDerivAt_affine_one_sub_inv`, `hasDerivAt_smul_affine_inv`,
  `hasDerivAt_one_sub_smul_affine_inv`, `hasDerivAt_affine_inv_mul_mul_affine_inv`,
  `hasDerivAt_affine_one_sub_inv_mul_mul_affine_one_sub_inv`, `hasDerivAt_matrix_inv_second`,
  `strictConcaveOn_Icc_of_hasDerivAt2_neg`, `convexOn_Icc_of_hasDerivAt2_nonneg`,
  `tendsto_sub_taylor2_div_sq_zero`.

## Source correspondence

Supports the matrix-analytic steps in `cros_optimality_2023.tex` (`arXiv:2307.14741`),
Sections 4–7 and Appendices A.2–A.5:
- Split-pencil parallel sum and second-derivative concavity (`mul_add_smul_inv_mul_eq`,
  `posDef_inv_mul_add_mul_inv`).
- Square-root block correlation bound and rank-one outer-product construction
  (`smul_vecMulVec_transpose_mul_le_one`, `posSemidef_fromBlocks_of_mul_self`,
  `exists_posDef_mul_self_eq`, `inv_mul_inv_of_mul_self_eq`).
- Woodbury formula for optimal precision (`woodbury_sub`).
- Compactness of admissible cross-covariances (`isCompact_setOf_fromBlocks_posSemidef`).
- Differentiation of precision and covariance bounds on an open neighborhood of `[0, 1]`
  (`hasDerivAt_smul_affine_inv`, `hasDerivAt_affine_inv_mul_mul_affine_inv`,
  `hasDerivAt_matrix_inv_second`, `tendsto_sub_taylor2_div_sq_zero`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix Topology
open scoped MatrixOrder

namespace Papers.arxiv_2307_14741

section LoewnerOrder

section NoTypeclasses

/-- Any real matrix dominating a positive-definite matrix in the Loewner order is positive
definite. -/
theorem posDef_of_posDef_le {ι : Type*} {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hAB : A ≤ B) : B.PosDef := by
  have h := hA.add_posSemidef (Matrix.le_iff.mp hAB)
  simpa only [add_sub_cancel] using h

end NoTypeclasses

section FintypeOnly

variable {ι κ : Type*} [Fintype ι]

/-- For symmetric real matrices, Loewner ordering `A ≤ B` holds if and only if the quadratic
form of `A` is pointwise bounded by that of `B`. -/
theorem le_iff_dotProduct_mulVec_of_isSymm {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    A ≤ B ↔ ∀ x : ι → ℝ, x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, h⟩ x ↦ ?_, fun h ↦ ⟨Matrix.isHermitian_iff_isSymm.mpr (hB.sub hA), fun x ↦ ?_⟩⟩
  · have hx := h x
    simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using hx
  · simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using h x

/-- Congruence by an arbitrary rectangular real matrix preserves the Loewner order. -/
theorem le_congruence_transpose [Finite κ] {A B : Matrix ι ι ℝ}
    (hAB : A ≤ B) (C : Matrix ι κ ℝ) :
    Cᵀ * A * C ≤ Cᵀ * B * C := by
  rw [Matrix.le_iff] at hAB ⊢
  have hsub : Cᵀ * B * C - Cᵀ * A * C = Cᴴ * (B - A) * C := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  exact hAB.conjTranspose_mul_mul_same C

/-- Congruence by a symmetric square real matrix preserves the Loewner order. -/
theorem le_congruence_of_isSymm {A B C : Matrix ι ι ℝ}
    (hAB : A ≤ B) (hC : C.IsSymm) :
    C * A * C ≤ C * B * C := by
  simpa only [hC.eq] using le_congruence_transpose hAB C

/-- Congruence of a positive-definite matrix by an arbitrary symmetric matrix is positive
semidefinite. -/
theorem posSemidef_symm_mul_posDef_mul {A C : Matrix ι ι ℝ}
    (hA : A.PosDef) (hC : C.IsSymm) :
    (C * A * C).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hC.eq] using
    hA.posSemidef.conjTranspose_mul_mul_same C

/-- The five-fold symmetric product `M * N * M * N * M` is positive semidefinite whenever `M` is
positive definite and `N` is symmetric. -/
theorem posSemidef_mul_symm_mul_symm_mul {M N : Matrix ι ι ℝ}
    (hM : M.PosDef) (hN : N.IsSymm) :
    (M * N * M * N * M).PosSemidef := by
  have hM' : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have hfac : M * N * M * N * M = (N * M)ᴴ * M * (N * M) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hM'.eq, hN.eq]
    simp only [Matrix.mul_assoc]
  rw [hfac]
  exact hM.posSemidef.conjTranspose_mul_mul_same (N * M)

/-- A Loewner-bounded matrix whose quadratic form agrees with the upper bound at `x` acts
identically to the upper bound on `x`. -/
theorem mulVec_eq_of_le_of_dotProduct_eq {A B : Matrix ι ι ℝ}
    (hAB : A ≤ B) {x : ι → ℝ} (hx : x ⬝ᵥ A *ᵥ x = x ⬝ᵥ B *ᵥ x) :
    A *ᵥ x = B *ᵥ x := by
  have hpsd : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hzero : star x ⬝ᵥ (B - A) *ᵥ x = 0 := by
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hx, sub_self]
  have hmul : (B - A) *ᵥ x = 0 := hpsd.dotProduct_mulVec_zero_iff.mp hzero
  rw [Matrix.sub_mulVec, sub_eq_zero] at hmul
  exact hmul.symm

/-- Bilinear expansion of a symmetric quadratic form on a linear combination `a • z + b • y`. -/
theorem dotProduct_mulVec_smul_add_smul {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (a b : ℝ) (z y : ι → ℝ) :
    (a • z + b • y) ⬝ᵥ M *ᵥ (a • z + b • y) =
      a ^ 2 * (z ⬝ᵥ M *ᵥ z) + 2 * a * b * (y ⬝ᵥ M *ᵥ z) + b ^ 2 * (y ⬝ᵥ M *ᵥ y) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
    add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    hM.dotProduct_mulVec_comm (x := z) (y := y)]
  simp only [smul_eq_mul]
  ring

end FintypeOnly

section FiniteAndDecidable

variable {ι : Type*} [Finite ι] [DecidableEq ι]

/-- Every positive-definite real matrix dominates a positive scalar multiple of the identity in the
Loewner order. -/
theorem exists_pos_smul_one_le_of_posDef {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    ∃ c : ℝ, 0 < c ∧ c • (1 : Matrix ι ι ℝ) ≤ P := by
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨1, one_pos, ?_⟩
    rw [Matrix.le_iff]
    exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hP.isHermitian.sub (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])))
      fun x ↦ by simp [Subsingleton.elim x 0]
  · let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hP.isHermitian.eigenvalues
    have hc : 0 < c := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hP.eigenvalues_pos i
    refine ⟨c, hc, ?_⟩
    have hdiag : diagonal (fun _ : ι ↦ c) ≤ diagonal hP.isHermitian.eigenvalues := by
      rw [Matrix.le_iff, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
      intro i
      exact sub_nonneg.mpr (Finset.inf'_le hP.isHermitian.eigenvalues (Finset.mem_univ i))
    have hspec : P = (hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) *
        diagonal hP.isHermitian.eigenvalues *
        (hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hP.isHermitian.spectral_theorem
    have hunit : (hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) *
        (c • (1 : Matrix ι ι ℝ)) *
        (hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ = c • 1 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Matrix.star_eq_conjTranspose,
        ← Unitary.coe_star, Unitary.coe_mul_star_self]
    have hdiagConst : diagonal (fun _ : ι ↦ c) = c • (1 : Matrix ι ι ℝ) := by
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    have hcong := le_congruence_transpose hdiag
      (hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hspec hunit hcong
    simp only [Matrix.transpose_transpose] at hcong
    rw [hdiagConst, hunit, ← hspec] at hcong
    exact hcong

/-- Every positive-definite real matrix is dominated by a positive scalar multiple of the identity
in the Loewner order. -/
theorem exists_pos_le_smul_one_of_posDef {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    ∃ C : ℝ, 0 < C ∧ P ≤ C • (1 : Matrix ι ι ℝ) := by
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨1, one_pos, ?_⟩
    rw [Matrix.le_iff]
    exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])).sub hP.isHermitian)
      fun x ↦ by simp [Subsingleton.elim x 0]
  · let C : ℝ := Finset.univ.sup' Finset.univ_nonempty hP.isHermitian.eigenvalues
    have hC : 0 < C := by
      obtain ⟨i⟩ := hι
      exact (hP.eigenvalues_pos i).trans_le
        (Finset.le_sup' hP.isHermitian.eigenvalues (Finset.mem_univ i))
    refine ⟨C, hC, ?_⟩
    have hdiag : diagonal hP.isHermitian.eigenvalues ≤ diagonal (fun _ : ι ↦ C) := by
      rw [Matrix.le_iff, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
      intro i
      exact sub_nonneg.mpr (Finset.le_sup' hP.isHermitian.eigenvalues (Finset.mem_univ i))
    have hspec : P = (hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) *
        diagonal hP.isHermitian.eigenvalues *
        (hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hP.isHermitian.spectral_theorem
    have hunit : (hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) *
        (C • (1 : Matrix ι ι ℝ)) *
        (hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ = C • 1 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Matrix.star_eq_conjTranspose,
        ← Unitary.coe_star, Unitary.coe_mul_star_self]
    have hdiagConst : diagonal (fun _ : ι ↦ C) = C • (1 : Matrix ι ι ℝ) := by
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    have hcong := le_congruence_transpose hdiag
      (hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hspec hunit hcong
    simp only [Matrix.transpose_transpose] at hcong
    rw [hdiagConst, hunit, ← hspec] at hcong
    exact hcong

end FiniteAndDecidable

/-- Congruence of a positive-definite real matrix by an invertible symmetric matrix is positive
definite. -/
theorem posDef_symm_mul_mul_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A C : Matrix ι ι ℝ} (hA : A.PosDef) (hC : C.IsSymm) (hCu : IsUnit C) :
    (C * A * C).PosDef := by
  have hinj : Function.Injective C.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hCu
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hC.eq] using
    hA.conjTranspose_mul_mul_same hinj

end LoewnerOrder

section SplitPencilParallelSum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Parallel-sum identity for a scaled positive-definite pencil: for `P, Q > 0` and `w ≥ 0`,
`P * (P + w • Q)⁻¹ * Q = (Q⁻¹ + w • P⁻¹)⁻¹`. -/
theorem mul_add_smul_inv_mul_eq {P Q : Matrix ι ι ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) {w : ℝ} (hw : 0 ≤ w) :
    P * (P + w • Q)⁻¹ * Q = (Q⁻¹ + w • P⁻¹)⁻¹ := by
  have hPQ : (P + w • Q).PosDef := hP.add_posSemidef (hQ.posSemidef.smul hw)
  let _ : Invertible P := hP.isUnit.invertible
  let _ : Invertible Q := hQ.isUnit.invertible
  let _ : Invertible (P + w • Q) := hPQ.isUnit.invertible
  symm
  apply Matrix.inv_eq_right_inv
  calc (Q⁻¹ + w • P⁻¹) * (P * (P + w • Q)⁻¹ * Q)
      = ((Q⁻¹ + w • P⁻¹) * P) * (P + w • Q)⁻¹ * Q := by simp only [Matrix.mul_assoc]
    _ = (Q⁻¹ * P + w • (1 : Matrix ι ι ℝ)) * (P + w • Q)⁻¹ * Q := by
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.inv_mul_of_invertible]
    _ = (Q⁻¹ * (P + w • Q)) * (P + w • Q)⁻¹ * Q := by
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.inv_mul_of_invertible]
    _ = Q⁻¹ * ((P + w • Q) * (P + w • Q)⁻¹) * Q := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.inv_mul_of_invertible]

/-- Commutation of the split-pencil parallel product for `P, Q > 0` and `w ≥ 0`:
`Q * (P + w • Q)⁻¹ * P = P * (P + w • Q)⁻¹ * Q`. -/
theorem mul_add_smul_inv_mul_comm {P Q : Matrix ι ι ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) {w : ℝ} (hw : 0 ≤ w) :
    Q * (P + w • Q)⁻¹ * P = P * (P + w • Q)⁻¹ * Q := by
  have hPQ : (P + w • Q).PosDef := hP.add_posSemidef (hQ.posSemidef.smul hw)
  have hP' : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hQ' : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
  have hPQinv' : (P + w • Q)⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hPQ.inv.isHermitian
  have hsym : (Q⁻¹ + w • P⁻¹)⁻¹.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp
      (hQ.inv.add_posSemidef (hP.inv.posSemidef.smul hw)).inv.isHermitian
  calc Q * (P + w • Q)⁻¹ * P
      = Qᵀ * (P + w • Q)⁻¹ᵀ * Pᵀ := by rw [hQ'.eq, hPQinv'.eq, hP'.eq]
    _ = (P * (P + w • Q)⁻¹ * Q)ᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (Q⁻¹ + w • P⁻¹)⁻¹ᵀ := by rw [mul_add_smul_inv_mul_eq hP hQ hw]
    _ = P * (P + w • Q)⁻¹ * Q := by rw [hsym.eq, ← mul_add_smul_inv_mul_eq hP hQ hw]

/-- Positivity of `P * (P + w • Q)⁻¹ * Q` for `P, Q > 0` and `w ≥ 0`. -/
theorem posDef_mul_add_smul_inv_mul {P Q : Matrix ι ι ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) {w : ℝ} (hw : 0 ≤ w) :
    (P * (P + w • Q)⁻¹ * Q).PosDef := by
  rw [mul_add_smul_inv_mul_eq hP hQ hw]
  exact (hQ.inv.add_posSemidef (hP.inv.posSemidef.smul hw)).inv

/-- Positivity of the second-derivative sandwich
`A * (Q * A * P + P * A * Q) * A` for `A = (P + w • Q)⁻¹` with `P, Q > 0` and `w ≥ 0`. -/
theorem posDef_inv_mul_add_mul_inv {P Q : Matrix ι ι ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) {w : ℝ} (hw : 0 ≤ w) :
    let A := (P + w • Q)⁻¹
    (A * (Q * A * P + P * A * Q) * A).PosDef := by
  intro A
  have hA : A.PosDef := (hP.add_posSemidef (hQ.posSemidef.smul hw)).inv
  have hAsymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hmid : (Q * A * P + P * A * Q).PosDef := by
    rw [mul_add_smul_inv_mul_comm hP hQ hw, ← two_smul ℝ (P * A * Q)]
    exact (posDef_mul_add_smul_inv_mul hP hQ hw).smul two_pos
  exact posDef_symm_mul_mul_of_isUnit hmid hAsymm hA.isUnit

end SplitPencilParallelSum

section SqrtAndBlockSchur

section NoDecidableEq

variable {ι : Type*} [Fintype ι]

/-- Positive-definite square-root existence: every positive-definite real matrix `P` admits a
positive-definite square root `S` satisfying `S * S = P`. -/
theorem exists_posDef_mul_self_eq {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    ∃ S : Matrix ι ι ℝ, S.PosDef ∧ S * S = P := by
  classical
  open scoped Matrix.Norms.L2Operator in
  refine ⟨CFC.sqrt P, ?_, CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg⟩
  have hpsd : (CFC.sqrt P).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg P)
  exact hpsd.posDef_iff_isUnit.mpr (hP.isStrictlyPositive.isUnit_cfcSqrt P)

/-- Outer-product Gram formula: `(c • vecMulVec u v)ᵀ * (c • vecMulVec u v)` equals
`(c ^ 2 * (u ⬝ᵥ u)) • vecMulVec v v`. -/
theorem transpose_mul_smul_vecMulVec (c : ℝ) (u v : ι → ℝ) :
    (c • vecMulVec u v)ᵀ * (c • vecMulVec u v) = (c ^ 2 * (u ⬝ᵥ u)) • vecMulVec v v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, vecMulVec_apply,
    smul_eq_mul, dotProduct]
  calc ∑ k, (c * (u k * v i)) * (c * (u k * v j))
      = ∑ k, (c ^ 2 * (u k * u k)) * (v i * v j) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ = (c ^ 2 * ∑ k, u k * u k) * (v i * v j) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]

end NoDecidableEq

section FiniteOnly

open scoped Matrix.Norms.Elementwise

variable {ι : Type*} [Finite ι]

/-- Compactness of the admissible block-semidefinite cross-covariance slice
`{P_AB | (fromBlocks P_A P_AB P_ABᵀ P_B).PosSemidef}` for arbitrary real matrices `P_A, P_B`. -/
theorem isCompact_setOf_fromBlocks_posSemidef (P_A P_B : Matrix ι ι ℝ) :
    IsCompact {P_AB : Matrix ι ι ℝ | (fromBlocks P_A P_AB P_ABᵀ P_B).PosSemidef} := by
  have := Fintype.ofFinite ι
  classical
  let S : Set (Matrix ι ι ℝ) :=
    {P_AB : Matrix ι ι ℝ | (fromBlocks P_A P_AB P_ABᵀ P_B).PosSemidef}
  have hcont : Continuous (fun P_AB : Matrix ι ι ℝ ↦ fromBlocks P_A P_AB P_ABᵀ P_B) := by
    apply continuous_matrix
    rintro (i | i) (j | j)
    · simpa using continuous_const
    · simpa using (continuous_id.matrix_elem i j)
    · simpa using (continuous_id.matrix_elem j i)
    · simpa using continuous_const
  have hclosed : IsClosed S := isClosed_setOfPred_posSemidef.preimage hcont
  let M : ℝ := ‖P_A‖ + ‖P_B‖
  have hM : 0 ≤ M := add_nonneg (norm_nonneg P_A) (norm_nonneg P_B)
  have hbd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix ι ι ℝ)]
    refine ⟨M, fun P_AB hP_AB ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff hM]
    intro i j
    have hns := Matrix.PosSemidef.normSq_le hP_AB (Sum.inl i) (Sum.inr j)
    have hAii : ‖P_A i i‖ ≤ M :=
      (Matrix.norm_apply_le_norm P_A).trans (le_add_of_nonneg_right (norm_nonneg P_B))
    have hBjj : ‖P_B j j‖ ≤ M :=
      (Matrix.norm_apply_le_norm P_B).trans (le_add_of_nonneg_left (norm_nonneg P_A))
    have hreA : RCLike.re (P_A i i) ≤ M := (Real.norm_eq_abs _ ▸ le_abs_self _).trans hAii
    have hreB : RCLike.re (P_B j j) ≤ M := (Real.norm_eq_abs _ ▸ le_abs_self _).trans hBjj
    have hsq : ‖P_AB i j‖ ^ 2 ≤ M ^ 2 := by
      have h0A : 0 ≤ RCLike.re (P_A i i) := by
        have := hP_AB.diag_nonneg (i := Sum.inl i)
        simpa using this
      have h0B : 0 ≤ RCLike.re (P_B j j) := by
        have := hP_AB.diag_nonneg (i := Sum.inr j)
        simpa using this
      calc ‖P_AB i j‖ ^ 2 = RCLike.normSq (P_AB i j) := by simp [RCLike.normSq_eq_def']
        _ ≤ RCLike.re (P_A i i) * RCLike.re (P_B j j) := by simpa using hns
        _ ≤ M * M := mul_le_mul hreA hreB h0B hM
        _ = M ^ 2 := (sq M).symm
    exact le_of_sq_le_sq hsq hM
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbd

end FiniteOnly

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multiplying the inverse of any positive-definite square root `S` (`S * S = P`) by itself
recovers `P⁻¹`. -/
theorem inv_mul_inv_of_mul_self_eq {S P : Matrix ι ι ℝ} (hS : S.PosDef) (hSP : S * S = P) :
    S⁻¹ * S⁻¹ = P⁻¹ := by
  let _ : Invertible S := hS.isUnit.invertible
  symm
  apply Matrix.inv_eq_right_inv
  calc P * (S⁻¹ * S⁻¹) = (S * S) * (S⁻¹ * S⁻¹) := by rw [← hSP]
    _ = S * (S * S⁻¹) * S⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by simp only [Matrix.mul_inv_of_invertible, Matrix.mul_one]

/-- Block Schur correlation admissibility: given any positive-definite square roots `S_A, S_B` of
`P_A, P_B` (`S_A * S_A = P_A`, `S_B * S_B = P_B`) and `Ωᵀ * Ω ≤ 1`, the block matrix
`fromBlocks P_A (S_A * Ω * S_B) (S_A * Ω * S_B)ᵀ P_B` is positive semidefinite. -/
theorem posSemidef_fromBlocks_of_mul_self {P_A P_B S_A S_B Ω : Matrix ι ι ℝ}
    (hSA : S_A.PosDef) (hSB : S_B.PosDef)
    (hA : S_A * S_A = P_A) (hB : S_B * S_B = P_B) (hΩ : Ωᵀ * Ω ≤ 1) :
    (fromBlocks P_A (S_A * Ω * S_B) (S_A * Ω * S_B)ᵀ P_B).PosSemidef := by
  have hunitBlock : (fromBlocks (1 : Matrix ι ι ℝ) Ω Ωᴴ 1).PosSemidef := by
    rw [(Matrix.PosDef.one (n := ι) (R := ℝ)).posSemidef_fromBlocks_iff_quadOverLin_le]
    simpa only [Matrix.quadOverLin_one_right, Matrix.conjTranspose_eq_transpose_of_trivial] using hΩ
  let D : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks S_A 0 0 S_B
  have hDA : S_A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hSA.isHermitian
  have hDB : S_B.IsSymm := Matrix.isHermitian_iff_isSymm.mp hSB.isHermitian
  have hD : Dᴴ = D := by
    change Dᵀ = D
    exact (hDA.fromBlocks rfl hDB).eq
  have hmul : D * fromBlocks (1 : Matrix ι ι ℝ) Ω Ωᴴ 1 * Dᴴ =
      fromBlocks P_A (S_A * Ω * S_B) (S_A * Ω * S_B)ᵀ P_B := by
    rw [hD]
    simp only [D, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, hA, hB]
    congr 1
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, hDA.eq, hDB.eq, Matrix.mul_assoc]
  rw [← hmul]
  exact hunitBlock.mul_mul_conjTranspose_same D

/-- Rank-one outer-product contraction bound: if `(u ⬝ᵥ u) * (v ⬝ᵥ v) ≤ c ^ 2` with `c ≠ 0`,
then `Ωᵀ * Ω ≤ 1` for `Ω = c⁻¹ • vecMulVec u v`. -/
theorem smul_vecMulVec_transpose_mul_le_one {u v : ι → ℝ} {c : ℝ} (hc : c ≠ 0)
    (huv : (u ⬝ᵥ u) * (v ⬝ᵥ v) ≤ c ^ 2) :
    (c⁻¹ • vecMulVec u v)ᵀ * (c⁻¹ • vecMulVec u v) ≤ (1 : Matrix ι ι ℝ) := by
  have hsym : ((1 : Matrix ι ι ℝ) -
      (c⁻¹ • vecMulVec u v)ᵀ * (c⁻¹ • vecMulVec u v)).IsSymm :=
    Matrix.isSymm_one.sub (Matrix.isSymm_transpose_mul_self _)
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsym, fun y ↦ ?_⟩
  rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg,
    transpose_mul_smul_vecMulVec, Matrix.smul_mulVec]
  have hvec : (vecMulVec v v *ᵥ y) = (v ⬝ᵥ y) • v := by
    ext i
    simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum, mul_comm]
  rw [hvec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, inv_pow,
    dotProduct_comm y v]
  have hcs : (v ⬝ᵥ y) ^ 2 ≤ (v ⬝ᵥ v) * (y ⬝ᵥ y) := by
    simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v y
  have hu0 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hmul : (c ^ 2)⁻¹ * (u ⬝ᵥ u) * (v ⬝ᵥ y * (v ⬝ᵥ y)) ≤
      (c ^ 2)⁻¹ * ((u ⬝ᵥ u) * (v ⬝ᵥ v)) * (y ⬝ᵥ y) := by
    have h1 : (u ⬝ᵥ u) * (v ⬝ᵥ y) ^ 2 ≤ (u ⬝ᵥ u) * ((v ⬝ᵥ v) * (y ⬝ᵥ y)) :=
      mul_le_mul_of_nonneg_left hcs hu0
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc2.le)
    simpa only [pow_two, mul_assoc] using h2
  have hle1 : (c ^ 2)⁻¹ * ((u ⬝ᵥ u) * (v ⬝ᵥ v)) ≤ 1 := by
    rw [inv_mul_le_one₀ hc2]
    exact huv
  have hy0 : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)
  have hbound : (c ^ 2)⁻¹ * ((u ⬝ᵥ u) * (v ⬝ᵥ v)) * (y ⬝ᵥ y) ≤ y ⬝ᵥ y := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1 hy0
  exact hmul.trans hbound

/-- Bottom-right block Schur complement characterization: for `P_B > 0`,
`fromBlocks P_A P_AB P_ABᵀ P_B` is positive semidefinite iff `P_AB * P_B⁻¹ * P_ABᵀ ≤ P_A`. -/
theorem posSemidef_fromBlocks_iff_mul_inv_transpose_le {P_A P_B P_AB : Matrix ι ι ℝ}
    (hPB : P_B.PosDef) :
    (fromBlocks P_A P_AB P_ABᵀ P_B).PosSemidef ↔ P_AB * P_B⁻¹ * P_ABᵀ ≤ P_A := by
  have hswap : (fromBlocks P_A P_AB P_ABᵀ P_B).submatrix (Equiv.sumComm ι ι) (Equiv.sumComm ι ι) =
      fromBlocks P_B P_ABᵀ P_AB P_A := by
    ext (i | i) (j | j) <;> rfl
  rw [← Matrix.posSemidef_submatrix_equiv (Equiv.sumComm ι ι), hswap]
  have hiff := hPB.posSemidef_fromBlocks_iff_quadOverLin_le P_ABᵀ P_A
  simpa only [Matrix.quadOverLin_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose] using hiff

end SqrtAndBlockSchur

section Woodbury

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Woodbury matrix inversion identity for an additive low-rank update `A + U * C * V`. -/
theorem woodbury_add {A : Matrix m m ℝ} {C : Matrix n n ℝ} (U : Matrix m n ℝ) (V : Matrix n m ℝ)
    (hA : IsUnit A) (hC : IsUnit C) (hD : IsUnit (C⁻¹ + V * A⁻¹ * U)) :
    (A + U * C * V)⁻¹ = A⁻¹ - A⁻¹ * U * (C⁻¹ + V * A⁻¹ * U)⁻¹ * V * A⁻¹ := by
  let _ : Invertible A := hA.invertible
  let _ : Invertible C := hC.invertible
  let D := C⁻¹ + V * A⁻¹ * U
  let _ : Invertible D := hD.invertible
  apply Matrix.inv_eq_right_inv
  have hDsub : D - V * A⁻¹ * U = C⁻¹ := add_sub_cancel_right C⁻¹ (V * A⁻¹ * U)
  have hmid : C - D⁻¹ - C * (V * A⁻¹ * U) * D⁻¹ = (C * (D - V * A⁻¹ * U) - 1) * D⁻¹ := by
    calc C - D⁻¹ - C * (V * A⁻¹ * U) * D⁻¹
        = C * (D * D⁻¹) - 1 * D⁻¹ - C * (V * A⁻¹ * U) * D⁻¹ := by
          rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.one_mul]
      _ = C * (D * D⁻¹) - C * (V * A⁻¹ * U) * D⁻¹ - 1 * D⁻¹ := sub_right_comm _ _ _
      _ = (C * (D - V * A⁻¹ * U) - 1) * D⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  calc (A + U * C * V) * (A⁻¹ - A⁻¹ * U * D⁻¹ * V * A⁻¹)
      = (A * A⁻¹ - A * (A⁻¹ * U * D⁻¹ * V * A⁻¹)) +
          ((U * C * V) * A⁻¹ - (U * C * V) * (A⁻¹ * U * D⁻¹ * V * A⁻¹)) := by
          rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
    _ = (1 - U * D⁻¹ * V * A⁻¹) +
          (U * C * V * A⁻¹ - U * C * (V * A⁻¹ * U) * D⁻¹ * V * A⁻¹) := by
          simp only [Matrix.mul_inv_of_invertible, Matrix.mul_assoc,
            Matrix.mul_inv_cancel_left_of_invertible]
    _ = 1 + U * (C - D⁻¹ - C * (V * A⁻¹ * U) * D⁻¹) * V * A⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          abel
    _ = 1 + U * ((C * (D - V * A⁻¹ * U) - 1) * D⁻¹) * V * A⁻¹ := by rw [hmid]
    _ = 1 := by
          rw [hDsub, Matrix.mul_inv_of_invertible, sub_self, Matrix.zero_mul, Matrix.mul_zero,
            Matrix.zero_mul, Matrix.zero_mul, add_zero]

/-- Woodbury matrix inversion identity for a subtractive update `A - U * C * V`. -/
theorem woodbury_sub {A : Matrix m m ℝ} {C : Matrix n n ℝ} (U : Matrix m n ℝ) (V : Matrix n m ℝ)
    (hA : IsUnit A) (hC : IsUnit C) (hD : IsUnit (C⁻¹ - V * A⁻¹ * U)) :
    (A - U * C * V)⁻¹ = A⁻¹ + A⁻¹ * U * (C⁻¹ - V * A⁻¹ * U)⁻¹ * V * A⁻¹ := by
  have hD' : IsUnit (C⁻¹ + V * A⁻¹ * (-U)) := by
    simpa only [Matrix.mul_neg, ← sub_eq_add_neg] using hD
  have hw := woodbury_add (-U) V hA hC hD'
  have hlhs : A + (-U) * C * V = A - U * C * V := by
    simp only [Matrix.neg_mul, ← sub_eq_add_neg]
  have hD_eq : C⁻¹ + V * A⁻¹ * (-U) = C⁻¹ - V * A⁻¹ * U := by
    rw [Matrix.mul_neg, sub_eq_add_neg]
  have hrhs : A⁻¹ - A⁻¹ * (-U) * (C⁻¹ + V * A⁻¹ * (-U))⁻¹ * V * A⁻¹ =
      A⁻¹ + A⁻¹ * U * (C⁻¹ - V * A⁻¹ * U)⁻¹ * V * A⁻¹ := by
    rw [hD_eq, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add]
  rwa [hlhs, hrhs] at hw

end Woodbury

section MatrixCalculus

section OpenAndLinear

variable {ι : Type*} [Finite ι]

/-- For any continuous family of symmetric real matrices `M : ℝ → Matrix ι ι ℝ`, the set of
parameters where `M t` is positive definite is open. -/
theorem isOpen_setOf_posDef_of_continuous_isSymm {M : ℝ → Matrix ι ι ℝ}
    (hcont : Continuous M) (hsymm : ∀ t, (M t).IsSymm) :
    IsOpen {t : ℝ | (M t).PosDef} := by
  have := Fintype.ofFinite ι
  have hopen := (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := ι) (𝕜 := ℝ)).preimage hcont
  convert hopen using 1
  ext t
  rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, h⟩ x hx ↦ ?_,
      fun h ↦ ⟨Matrix.isHermitian_iff_isSymm.mpr (hsymm t), fun x hx ↦ ?_⟩⟩
  · simpa only [RCLike.re_to_real, star_trivial] using h hx
  · simpa only [RCLike.re_to_real, star_trivial] using h x hx

/-- An affine pencil `P + w • Q` with `P > 0` and `Q ≥ 0` stays positive definite on an open
interval `(-ε, 1 + ε)` strictly containing `[0, 1]`. -/
theorem exists_pos_Ioo_posDef_affine {P Q : Matrix ι ι ℝ}
    (hP : P.PosDef) (hQ : Q.PosSemidef) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ Set.Ioo (-ε) (1 + ε), (P + w • Q).PosDef := by
  have hPs : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hQs : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
  have hcont : Continuous (fun w : ℝ ↦ P + w • Q) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hsymm : ∀ w : ℝ, (P + w • Q).IsSymm := fun w ↦ hPs.add (hQs.smul w)
  have hopen : IsOpen {w : ℝ | (P + w • Q).PosDef} :=
    isOpen_setOf_posDef_of_continuous_isSymm hcont hsymm
  have h0 : (0 : ℝ) ∈ {w : ℝ | (P + w • Q).PosDef} := by simpa using hP
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  refine ⟨ε, hε, fun w hw ↦ ?_⟩
  rcases le_or_gt w 0 with hw0 | hw0
  · exact hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ⟨hw.1, hw0.trans_lt hε⟩)
  · exact hP.add_posSemidef (hQ.smul hw0.le)

/-- Both split-covariance affine pencils `P_A + w • Q_A` and `P_B + (1 - w) • Q_B` stay positive
definite on a common open interval `(-ε, 1 + ε)` around `[0, 1]`. -/
theorem exists_pos_Ioo_posDef_split_pencils {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosSemidef) (hPB : P_B.PosDef) (hQB : Q_B.PosSemidef) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ Set.Ioo (-ε) (1 + ε),
      (P_A + w • Q_A).PosDef ∧ (P_B + (1 - w) • Q_B).PosDef := by
  obtain ⟨ε₁, hε₁, hA⟩ := exists_pos_Ioo_posDef_affine hPA hQA
  obtain ⟨ε₂, hε₂, hB⟩ := exists_pos_Ioo_posDef_affine hPB hQB
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun w hw ↦ ⟨hA w ?_, hB (1 - w) ?_⟩⟩
  · constructor <;> linarith [hw.1, hw.2, min_le_left ε₁ ε₂]
  · constructor <;> linarith [hw.1, hw.2, min_le_right ε₁ ε₂]

end OpenAndLinear

/-- Constant rule for 1D derivatives of matrix-valued functions. -/
theorem hasDerivAt_matrix_const {m n : Type*} [Finite m] [Finite n]
    (C : Matrix m n ℝ) (t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ C) 0 t := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hasDerivAt_const t (C i j)

/-- Negation rule for 1D derivatives of matrix-valued functions. -/
theorem hasDerivAt_matrix_neg {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ -f s) (-f') t := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) j).neg

/-- Addition rule for 1D derivatives of matrix-valued functions. -/
theorem hasDerivAt_matrix_add {m n : Type*} [Finite m] [Finite n]
    {f g : ℝ → Matrix m n ℝ} {f' g' : Matrix m n ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s + g s) (f' + g') t := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) j).add
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hg i) j)

/-- Subtraction rule for 1D derivatives of matrix-valued functions. -/
theorem hasDerivAt_matrix_sub {m n : Type*} [Finite m] [Finite n]
    {f g : ℝ → Matrix m n ℝ} {f' g' : Matrix m n ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s - g s) (f' - g') t := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) j).sub
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hg i) j)

/-- Scalar-multiplication product rule for 1D derivatives of matrix-valued functions. -/
theorem hasDerivAt_matrix_smul {m n : Type*} [Finite m] [Finite n]
    {c : ℝ → ℝ} {f : ℝ → Matrix m n ℝ} {c' : ℝ} {f' : Matrix m n ℝ} {t : ℝ}
    (hc : HasDerivAt c c' t) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ c s • f s) (c' • f t + c t • f') t := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hfij : HasDerivAt (fun s ↦ f s i j) (f' i j) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) j
  simpa only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] using hc.fun_mul hfij

/-- Product rule for the 1D derivative of a matrix product. -/
theorem hasDerivAt_matrix_mul {m n p : Type*} [Finite m] [Fintype n] [Finite p]
    {f : ℝ → Matrix m n ℝ} {g : ℝ → Matrix n p ℝ}
    {f' : Matrix m n ℝ} {g' : Matrix n p ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite p
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hfij : ∀ k, HasDerivAt (fun s ↦ f s i k) (f' i k) t := fun k ↦
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) k
  have hgkj : ∀ k, HasDerivAt (fun s ↦ g s k j) (g' k j) t := fun k ↦
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hg k) j
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun k _ ↦ (hfij k).fun_mul (hgkj k))
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum

/-- Derivative of the quadratic form `s ↦ x s ⬝ᵥ M s *ᵥ x s` at a symmetric point `M t`. -/
theorem hasDerivAt_dotProduct_mulVec_of_isSymm {ι : Type*} [Fintype ι]
    {M : ℝ → Matrix ι ι ℝ} {x : ℝ → ι → ℝ} {M' : Matrix ι ι ℝ} {x' : ι → ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hx : HasDerivAt x x' t) (hsymm : (M t).IsSymm) :
    HasDerivAt (fun s ↦ x s ⬝ᵥ M s *ᵥ x s)
      (2 * (x t ⬝ᵥ M t *ᵥ x') + x t ⬝ᵥ M' *ᵥ x t) t := by
  have hxi : ∀ i, HasDerivAt (fun s ↦ x s i) (x' i) t := fun i ↦ hasDerivAt_pi.mp hx i
  have hMij : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t := fun i j ↦
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j
  have hsum : HasDerivAt
      (fun s ↦ ∑ i : ι, x s i * ∑ j : ι, M s i j * x s j)
      (∑ i : ι, (x' i * ∑ j : ι, M t i j * x t j +
        x t i * ∑ j : ι, (M' i j * x t j + M t i j * x' j))) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    refine (hxi i).fun_mul ?_
    exact HasDerivAt.fun_sum fun j _ ↦ (hMij i j).fun_mul (hxi j)
  refine hsum.congr_deriv ?_
  have hcomm : x' ⬝ᵥ M t *ᵥ x t = x t ⬝ᵥ M t *ᵥ x' := hsymm.dotProduct_mulVec_comm
  simp only [dotProduct, Matrix.mulVec, mul_add, Finset.sum_add_distrib] at hcomm ⊢
  linarith

/-- Derivative of a fixed vector's quadratic form `s ↦ x ⬝ᵥ M s *ᵥ x`. -/
theorem hasDerivAt_const_dotProduct_mulVec {ι : Type*} [Fintype ι]
    {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {t : ℝ}
    (x : ι → ℝ) (hM : HasDerivAt M M' t) :
    HasDerivAt (fun s ↦ x ⬝ᵥ M s *ᵥ x) (x ⬝ᵥ M' *ᵥ x) t := by
  have hMij : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t := fun i j ↦
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j
  have hsum : HasDerivAt
      (fun s ↦ ∑ i : ι, x i * ∑ j : ι, M s i j * x j)
      (∑ i : ι, x i * ∑ j : ι, M' i j * x j) t :=
    HasDerivAt.fun_sum fun i _ ↦
      (HasDerivAt.fun_sum fun j _ ↦ (hMij i j).mul_const (x j)).const_mul (x i)
  simpa only [dotProduct, Matrix.mulVec] using hsum

/-- Derivative of `s ↦ (M s).trace`. -/
theorem hasDerivAt_matrix_trace {ι : Type*} [Fintype ι]
    {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {t : ℝ} (hM : HasDerivAt M M' t) :
    HasDerivAt (fun s ↦ (M s).trace) M'.trace t := by
  have hdiag : ∀ i, HasDerivAt (fun s ↦ M s i i) (M' i i) t := fun i ↦
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) i
  simpa only [Matrix.trace, Matrix.diag_apply] using HasDerivAt.fun_sum fun i _ ↦ hdiag i

section ContDiffElementwise

open scoped ContDiff Matrix.Norms.Elementwise

/-- Matrix multiplication preserves `ContDiffOn` in the elementwise norm. -/
theorem contDiffOn_matrix_mul {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix m n ℝ} {g : E → Matrix n p ℝ} {s : Set E} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ k f s) (hg : ContDiffOn ℝ k g s) :
    ContDiffOn ℝ k (fun x ↦ f x * g x) s := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  simp only [Matrix.mul_apply]
  refine ContDiffOn.sum fun r _ ↦ ?_
  exact ((contDiffOn_pi.mp (contDiffOn_pi.mp hf i)) r).mul
    ((contDiffOn_pi.mp (contDiffOn_pi.mp hg r)) j)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The adjugate map on real square matrices is smooth (`C^∞`) in the elementwise norm. -/
theorem contDiff_matrix_adjugate :
    ContDiff ℝ ⊤ (adjugate : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp_rw [Matrix.adjugate_apply]
  refine ContDiff.matrix_det fun r c ↦ ?_
  simp only [Matrix.updateRow_apply]
  by_cases hr : r = j
  · subst hr
    simp only [↓reduceIte]
    exact contDiff_const
  · simp only [hr, ↓reduceIte]
    let p₁ : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) := ContinuousLinearMap.proj r
    let p₂ : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj c
    exact (p₂.comp p₁).contDiff

/-- Matrix inversion is smooth (`C^∞`) at every invertible real matrix in the elementwise norm. -/
theorem contDiffAt_matrix_inv {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) :
    ContDiffAt ℝ ⊤ (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) A := by
  have hinv_eq : (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) =
      fun M ↦ M.det⁻¹ • M.adjugate := by
    ext M i j
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv_eq]
  have hdet : ContDiff ℝ ⊤ (Matrix.det : Matrix ι ι ℝ → ℝ) := by
    refine ContDiff.matrix_det fun r c ↦ ?_
    let p₁ : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) := ContinuousLinearMap.proj r
    let p₂ : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj c
    exact (p₂.comp p₁).contDiff
  exact ((contDiffAt_inv ℝ hA).comp A hdet.contDiffAt).smul contDiff_matrix_adjugate.contDiffAt

/-- Matrix inversion preserves `ContDiffOn` on any set where `f x` has nonzero determinant. -/
theorem contDiffOn_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix ι ι ℝ} {s : Set E} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ k f s) (hdet : ∀ x ∈ s, (f x).det ≠ 0) :
    ContDiffOn ℝ k (fun x ↦ (f x)⁻¹) s := fun x hx ↦
  ((contDiffAt_matrix_inv (hdet x hx)).of_le (le_top : k ≤ ⊤)).comp_contDiffWithinAt x (hf x hx)

end ContDiffElementwise

section InvAndPencils

private lemma hasDerivAt_const_add_smul {ι : Type*} [Finite ι] {P Q : Matrix ι ι ℝ} {w : ℝ} :
    HasDerivAt (fun t : ℝ ↦ P + t • Q) Q w := by
  have := Fintype.ofFinite ι
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have h := (((hasDerivAt_id w).mul_const (Q i j)).const_add (P i j))
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul, id_eq] using h

private lemma hasDerivAt_const_add_one_sub_smul {ι : Type*} [Finite ι]
    {P Q : Matrix ι ι ℝ} {w : ℝ} :
    HasDerivAt (fun t : ℝ ↦ P + (1 - t) • Q) (-Q) w := by
  have := Fintype.ofFinite ι
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have h := ((((hasDerivAt_id w).const_sub 1).mul_const (Q i j)).const_add (P i j))
  simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
    neg_one_mul, id_eq] using h

private lemma continuousAt_of_hasDerivAt_matrix {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    ContinuousAt f t := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  exact continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) j).continuousAt

private lemma eq_of_hasDerivAt_matrix {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℝ} {f' g' : Matrix m n ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt f g' t) : f' = g' := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  ext i j
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) j).unique
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hg i) j)

private lemma hasDerivAt_matrix_congr_of_eventuallyEq {m n : Type*} [Finite m] [Finite n]
    {f g : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hfg : g =ᶠ[𝓝 t] f) : HasDerivAt g f' t := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) j).congr_of_eventuallyEq
    (hfg.mono fun s hs ↦ congrFun (congrFun hs i) j)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Derivative of `s ↦ (f s)⁻¹` at `t` when `HasDerivAt f f' t` and `(f t).det ≠ 0`. -/
theorem hasDerivAt_matrix_inv {f : ℝ → Matrix ι ι ℝ} {f' : Matrix ι ι ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hdet : (f t).det ≠ 0) :
    HasDerivAt (fun s ↦ (f s)⁻¹) (-((f t)⁻¹ * f' * (f t)⁻¹)) t := by
  have hdiff : DifferentiableAt ℝ (fun s ↦ (f s)⁻¹) t := by
    open scoped Matrix.Norms.Elementwise in
    have hdiffInv : DifferentiableAt ℝ (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) (f t) :=
      (contDiffAt_matrix_inv hdet).differentiableAt (by simp)
    have hft : DifferentiableAt ℝ f t := by
      have hf_e : HasDerivAt f f' t := by convert hf
      exact hf_e.differentiableAt
    exact hdiffInv.comp t hft
  have hpi : ∀ i j, DifferentiableAt ℝ (fun s ↦ (f s)⁻¹ i j) t := fun i j ↦
    (differentiableAt_pi.mp (differentiableAt_pi.mp hdiff i)) j
  let D : Matrix ι ι ℝ := fun i j ↦ deriv (fun s ↦ (f s)⁻¹ i j) t
  have hD : HasDerivAt (fun s ↦ (f s)⁻¹) D t :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ (hpi i j).hasDerivAt
  have hmul : HasDerivAt (fun s ↦ f s * (f s)⁻¹) (f' * (f t)⁻¹ + f t * D) t :=
    hasDerivAt_matrix_mul hf hD
  have hdetCont : ContinuousAt (fun s ↦ (f s).det) t :=
    (continuous_id.matrix_det.continuousAt).comp (continuousAt_of_hasDerivAt_matrix hf)
  have hevDet : ∀ᶠ s in 𝓝 t, (f s).det ≠ 0 := hdetCont.eventually_ne hdet
  have hevOne : (fun s ↦ f s * (f s)⁻¹) =ᶠ[𝓝 t] fun _ ↦ (1 : Matrix ι ι ℝ) := by
    filter_upwards [hevDet] with s hs
    exact Matrix.mul_nonsing_inv (f s) (isUnit_iff_ne_zero.mpr hs)
  have hmulZero : HasDerivAt (fun s ↦ f s * (f s)⁻¹) 0 t :=
    hasDerivAt_matrix_congr_of_eventuallyEq (hasDerivAt_matrix_const 1 t) hevOne
  have hzero : f' * (f t)⁻¹ + f t * D = 0 := eq_of_hasDerivAt_matrix hmul hmulZero
  have hD_eq : D = -((f t)⁻¹ * f' * (f t)⁻¹) := by
    have hmul' := congrArg ((f t)⁻¹ * ·) hzero
    rw [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul (f t) (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul] at hmul'
    exact eq_neg_of_add_eq_zero_right hmul'
  rwa [← hD_eq]

/-- Derivative of `t ↦ (P + t • Q)⁻¹` at `w` when `(P + w • Q).det ≠ 0`. -/
theorem hasDerivAt_affine_inv {P Q : Matrix ι ι ℝ} {w : ℝ} (hdet : (P + w • Q).det ≠ 0) :
    HasDerivAt (fun t ↦ (P + t • Q)⁻¹) (-((P + w • Q)⁻¹ * Q * (P + w • Q)⁻¹)) w :=
  hasDerivAt_matrix_inv hasDerivAt_const_add_smul hdet

/-- Derivative of `t ↦ (P + (1 - t) • Q)⁻¹` at `w` when `(P + (1 - w) • Q).det ≠ 0`. -/
theorem hasDerivAt_affine_one_sub_inv {P Q : Matrix ι ι ℝ} {w : ℝ}
    (hdet : (P + (1 - w) • Q).det ≠ 0) :
    HasDerivAt (fun t ↦ (P + (1 - t) • Q)⁻¹)
      ((P + (1 - w) • Q)⁻¹ * Q * (P + (1 - w) • Q)⁻¹) w := by
  simpa only [Matrix.mul_neg, Matrix.neg_mul, neg_neg] using
    hasDerivAt_matrix_inv hasDerivAt_const_add_one_sub_smul hdet

/-- Derivative of `t ↦ t • (P + t • Q)⁻¹` at `w` equals `A * P * A` for `A = (P + w • Q)⁻¹`. -/
theorem hasDerivAt_smul_affine_inv {P Q : Matrix ι ι ℝ} {w : ℝ} (hdet : (P + w • Q).det ≠ 0) :
    let A := (P + w • Q)⁻¹
    HasDerivAt (fun t ↦ t • (P + t • Q)⁻¹) (A * P * A) w := by
  intro A
  have hinv := hasDerivAt_affine_inv hdet
  have hprod := hasDerivAt_matrix_smul (hasDerivAt_id w) hinv
  have hleft : A * (P + w • Q) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hderiv : (1 : ℝ) • A + w • (-(A * Q * A)) = A * P * A := by
    calc (1 : ℝ) • A + w • (-(A * Q * A))
        = A * (P + w • Q) * A + -(w • (A * Q * A)) := by
          rw [one_smul, hleft, Matrix.one_mul, smul_neg]
      _ = A * P * A + w • (A * Q * A) + -(w • (A * Q * A)) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = A * P * A := add_neg_cancel_right _ _
  simpa only [id_eq] using hderiv ▸ hprod

/-- Derivative of `t ↦ (1 - t) • (P + (1 - t) • Q)⁻¹` at `w` equals `-(B * P * B)` for
`B = (P + (1 - w) • Q)⁻¹`. -/
theorem hasDerivAt_one_sub_smul_affine_inv {P Q : Matrix ι ι ℝ} {w : ℝ}
    (hdet : (P + (1 - w) • Q).det ≠ 0) :
    let B := (P + (1 - w) • Q)⁻¹
    HasDerivAt (fun t ↦ (1 - t) • (P + (1 - t) • Q)⁻¹) (-(B * P * B)) w := by
  intro B
  have hinv := hasDerivAt_affine_one_sub_inv hdet
  have hprod := hasDerivAt_matrix_smul ((hasDerivAt_id w).const_sub 1) hinv
  have hleft : B * (P + (1 - w) • Q) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hderiv : (-1 : ℝ) • B + (1 - w) • (B * Q * B) = -(B * P * B) := by
    calc (-1 : ℝ) • B + (1 - w) • (B * Q * B)
        = -(B * (P + (1 - w) • Q) * B) + (1 - w) • (B * Q * B) := by
          rw [neg_one_smul, hleft, Matrix.one_mul]
      _ = -(B * P * B + (1 - w) • (B * Q * B)) + (1 - w) • (B * Q * B) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = -(B * P * B) := by abel
  simpa only [id_eq] using hderiv ▸ hprod

/-- Derivative of `t ↦ (P + t • Q)⁻¹ * P * (P + t • Q)⁻¹` at `w`. -/
theorem hasDerivAt_affine_inv_mul_mul_affine_inv {P Q : Matrix ι ι ℝ} {w : ℝ}
    (hdet : (P + w • Q).det ≠ 0) :
    let A := (P + w • Q)⁻¹
    HasDerivAt (fun t ↦ (P + t • Q)⁻¹ * P * (P + t • Q)⁻¹)
      (-(A * (Q * A * P + P * A * Q) * A)) w := by
  intro A
  have hinv := hasDerivAt_affine_inv hdet
  have hL : HasDerivAt (fun t ↦ (P + t • Q)⁻¹ * P) ((-(A * Q * A)) * P) w := by
    have hm := hasDerivAt_matrix_mul hinv (hasDerivAt_matrix_const P w)
    rwa [Matrix.mul_zero, add_zero] at hm
  have hfull := hasDerivAt_matrix_mul hL hinv
  have hderiv : (-(A * Q * A)) * P * A + A * P * (-(A * Q * A)) =
      -(A * (Q * A * P + P * A * Q) * A) := by
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  exact hderiv ▸ hfull

/-- Derivative of `t ↦ (P + (1 - t) • Q)⁻¹ * P * (P + (1 - t) • Q)⁻¹` at `w`. -/
theorem hasDerivAt_affine_one_sub_inv_mul_mul_affine_one_sub_inv {P Q : Matrix ι ι ℝ} {w : ℝ}
    (hdet : (P + (1 - w) • Q).det ≠ 0) :
    let B := (P + (1 - w) • Q)⁻¹
    HasDerivAt (fun t ↦ (P + (1 - t) • Q)⁻¹ * P * (P + (1 - t) • Q)⁻¹)
      (B * (Q * B * P + P * B * Q) * B) w := by
  intro B
  have hinv := hasDerivAt_affine_one_sub_inv hdet
  have hL : HasDerivAt (fun t ↦ (P + (1 - t) • Q)⁻¹ * P) ((B * Q * B) * P) w := by
    have hm := hasDerivAt_matrix_mul hinv (hasDerivAt_matrix_const P w)
    rwa [Matrix.mul_zero, add_zero] at hm
  have hfull := hasDerivAt_matrix_mul hL hinv
  have hderiv : B * Q * B * P * B + B * P * (B * Q * B) =
      B * (Q * B * P + P * B * Q) * B := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  exact hderiv ▸ hfull

/-- Second derivative of `t ↦ -((H t)⁻¹ * H' t * (H t)⁻¹)` at `t` when `H` is invertible and
`H'` is differentiable at `t`. -/
theorem hasDerivAt_matrix_inv_second {H : ℝ → Matrix ι ι ℝ} {H' : ℝ → Matrix ι ι ℝ}
    {H'' : Matrix ι ι ℝ} {t : ℝ} (hH : HasDerivAt H (H' t) t)
    (hH' : HasDerivAt H' H'' t) (hdet : (H t).det ≠ 0) :
    let B := fun s ↦ (H s)⁻¹
    HasDerivAt (fun s ↦ -(B s * H' s * B s))
      (2 • (B t * H' t * B t * H' t * B t) - B t * H'' * B t) t := by
  intro B
  have hB : HasDerivAt B (-(B t * H' t * B t)) t := hasDerivAt_matrix_inv hH hdet
  have hBH : HasDerivAt (fun s ↦ B s * H' s) (-(B t * H' t * B t) * H' t + B t * H'') t :=
    hasDerivAt_matrix_mul hB hH'
  have hBHB := hasDerivAt_matrix_neg (hasDerivAt_matrix_mul hBH hB)
  have hderiv : -((-(B t * H' t * B t) * H' t + B t * H'') * B t +
      B t * H' t * -(B t * H' t * B t)) =
      2 • (B t * H' t * B t * H' t * B t) - B t * H'' * B t := by
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_assoc, two_smul]
    abel
  exact hderiv ▸ hBHB

end InvAndPencils

/-- Strict concavity on a closed interval `[a, b]` from negative second derivative via explicit
`HasDerivAt` witnesses on `(a, b)`. -/
theorem strictConcaveOn_Icc_of_hasDerivAt2_neg {a b : ℝ}
    {f f' f'' : ℝ → ℝ} (hcont : ContinuousOn f (Set.Icc a b))
    (hf' : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Set.Ioo a b, HasDerivAt f' (f'' x) x)
    (hneg : ∀ x ∈ Set.Ioo a b, f'' x < 0) :
    StrictConcaveOn ℝ (Set.Icc a b) f := by
  refine strictConcaveOn_of_deriv2_neg (convex_Icc a b) hcont fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have heq : Set.EqOn (deriv f) f' (Set.Ioo a b) :=
    deriv_eqOn isOpen_Ioo fun y hy ↦ (hf' y hy).hasDerivWithinAt
  have hev : deriv f =ᶠ[𝓝 x] f' := heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)
  change deriv (deriv f) x < 0
  rw [hev.deriv_eq, (hf'' x hx).deriv]
  exact hneg x hx

/-- Convexity on a closed interval `[a, b]` from nonnegative second derivative via explicit
`HasDerivAt` witnesses on `(a, b)`. -/
theorem convexOn_Icc_of_hasDerivAt2_nonneg {a b : ℝ}
    {f f' f'' : ℝ → ℝ} (hcont : ContinuousOn f (Set.Icc a b))
    (hf' : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Set.Ioo a b, HasDerivAt f' (f'' x) x)
    (hnonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ f'' x) :
    ConvexOn ℝ (Set.Icc a b) f := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := f') (f'' := f'')
    (convex_Icc a b) hcont ?_ ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hf' x hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hf'' x hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact hnonneg x hx

/-- Second-order Peano Taylor expansion at `0`: if `f` has derivative `f'` on `ball 0 r` (`r > 0`)
and `f'` has derivative `b` at `0`, then `(f t - (f 0 + t * f' 0 + (t ^ 2 / 2) * b)) / t ^ 2 → 0`
as `t → 0`. -/
theorem tendsto_sub_taylor2_div_sq_zero {r : ℝ} (hr : 0 < r) {f f' : ℝ → ℝ} {b : ℝ}
    (hf' : ∀ t ∈ Metric.ball 0 r, HasDerivAt f (f' t) t) (hf'' : HasDerivAt f' b 0) :
    Tendsto (fun t : ℝ ↦ (f t - (f 0 + t * f' 0 + (t ^ 2 / 2) * b)) / t ^ 2)
      (𝓝 0) (𝓝 0) := by
  let R : ℝ → ℝ := fun t ↦ f t - (f 0 + t * f' 0 + (t ^ 2 / 2) * b)
  let R' : ℝ → ℝ := fun t ↦ f' t - f' 0 - t * b
  have hR0 : R 0 = 0 := by simp [R]
  have hRderiv : ∀ t ∈ Metric.ball 0 r, HasDerivAt R (R' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ s * f' 0) (f' 0) t :=
      ((hasDerivAt_id t).mul_const (f' 0)).congr_deriv (one_mul _)
    have h2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * b) (t * b) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
        ((hasDerivAt_id t).fun_pow 2).congr_deriv (by simp)
      exact ((hsq.div_const 2).mul_const b).congr_deriv (by ring)
    have hpoly : HasDerivAt (fun s : ℝ ↦ f 0 + s * f' 0 + (s ^ 2 / 2) * b)
        (f' 0 + t * b) t := (h1.const_add (f 0)).add h2
    exact ((hf' t ht).sub hpoly).congr_deriv (by simp [R']; ring)
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hslope⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hf'') ε hε
  refine ⟨min δ r, lt_min hδ hr, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ht ⊢
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [hε]
  have htr : |t| < r := ht.trans_le (min_le_right δ r)
  have htδ : |t| < δ := ht.trans_le (min_le_left δ r)
  have hslope_est : ∀ c : ℝ, 0 < |c| → |c| < |t| → |R' c| ≤ |c| * ε := by
    intro c hc0 hct
    have hcne : c ≠ 0 := abs_pos.mp hc0
    have hcd : dist c 0 < δ := by
      rw [Real.dist_eq, sub_zero]
      exact hct.trans htδ
    have hcs := hslope hcne hcd
    rw [Real.dist_eq, slope_def_field, sub_zero] at hcs
    have hcalc : R' c = c * ((f' c - f' 0) / c - b) := by
      simp only [R']
      field_simp [hcne]
    rw [hcalc, abs_mul]
    exact mul_le_mul_of_nonneg_left hcs.le (abs_nonneg c)
  rcases lt_or_gt_of_ne ht0 with htneg | htpos
  · have hsub : Set.Icc t 0 ⊆ Metric.ball 0 r := fun s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨(abs_lt.mp htr).1.trans_le hs.1, hs.2.trans_lt hr⟩
    have hcont : ContinuousOn R (Set.Icc t 0) := fun s hs ↦
      (hRderiv s (hsub hs)).continuousAt.continuousWithinAt
    have hderiv : ∀ s ∈ Set.Ioo t 0, HasDerivAt R (R' s) s := fun s hs ↦
      hRderiv s (hsub ⟨hs.1.le, hs.2.le⟩)
    obtain ⟨c, hc, hslopeEq⟩ := exists_hasDerivAt_eq_slope R R' htneg hcont hderiv
    rw [hR0, zero_sub, zero_sub] at hslopeEq
    have hc0 : 0 < |c| := abs_pos.mpr hc.2.ne
    have hct : |c| < |t| := by
      rw [abs_of_neg hc.2, abs_of_neg htneg]
      exact neg_lt_neg hc.1
    have hReq : R t = t * R' c := by
      have hne : -t ≠ 0 := neg_ne_zero.mpr ht0
      have h := (eq_div_iff hne).mp hslopeEq
      linarith
    change |R t / t ^ 2| < ε
    rw [hReq, abs_div, abs_mul, abs_pow]
    calc |t| * |R' c| / |t| ^ 2
        ≤ |t| * (|c| * ε) / |t| ^ 2 := by
          gcongr
          exact hslope_est c hc0 hct
      _ < |t| * (|t| * ε) / |t| ^ 2 := by
          have hpos : 0 < |t| := abs_pos.mpr ht0
          gcongr
      _ = ε := by
          have hne : |t| ≠ 0 := abs_ne_zero.mpr ht0
          field_simp [hne]
  · have hsub : Set.Icc 0 t ⊆ Metric.ball 0 r := fun s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨(neg_lt_zero.mpr hr).trans_le hs.1, hs.2.trans_lt (abs_lt.mp htr).2⟩
    have hcont : ContinuousOn R (Set.Icc 0 t) := fun s hs ↦
      (hRderiv s (hsub hs)).continuousAt.continuousWithinAt
    have hderiv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt R (R' s) s := fun s hs ↦
      hRderiv s (hsub ⟨hs.1.le, hs.2.le⟩)
    obtain ⟨c, hc, hslopeEq⟩ := exists_hasDerivAt_eq_slope R R' htpos hcont hderiv
    rw [hR0, sub_zero, sub_zero] at hslopeEq
    have hc0 : 0 < |c| := abs_pos.mpr hc.1.ne'
    have hct : |c| < |t| := by
      rw [abs_of_pos hc.1, abs_of_pos htpos]
      exact hc.2
    have hReq : R t = t * R' c := by
      have h := (eq_div_iff ht0).mp hslopeEq
      linarith
    change |R t / t ^ 2| < ε
    rw [hReq, abs_div, abs_mul, abs_pow]
    calc |t| * |R' c| / |t| ^ 2
        ≤ |t| * (|c| * ε) / |t| ^ 2 := by
          gcongr
          exact hslope_est c hc0 hct
      _ < |t| * (|t| * ε) / |t| ^ 2 := by
          have hpos : 0 < |t| := abs_pos.mpr ht0
          gcongr
      _ = ε := by
          have hne : |t| ≠ 0 := abs_ne_zero.mpr ht0
          field_simp [hne]

end MatrixCalculus

end Papers.arxiv_2307_14741
