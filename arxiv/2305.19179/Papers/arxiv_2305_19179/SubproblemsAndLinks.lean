module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damien Scieur, "Adaptive Quasi-Newton and
   Anderson Acceleration Framework with Explicit Global (Accelerated) Convergence Rates",
   arXiv:2305.19179 (v1), https://arxiv.org/abs/2305.19179. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19179.Defs
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Solving the Subproblems and Links to Broyden / Anderson Acceleration

Formalization of the subproblem solvers (Type I spectral preconditioning and bisection norm bounds;
Type II second-order cone program reformulation) and the quadratic specialization linking
Algorithms 2 and 3 to multisecant Broyden quasi-Newton and Anderson acceleration methods for
Damien Scieur, *Adaptive Quasi-Newton and Anderson Acceleration Framework with Explicit Global
(Accelerated) Convergence Rates* (`arXiv:2305.19179v1`), under standard Lean axioms.

## Source correspondence

`solvingsubproblem.tex` and `link_existing_methods.tex`:
* `\label{prop:equivalence_type1_subproblem}`, `\label{eq:subproblem_type_1_plain}`,
  `\label{eq:subproblem_type_1_preco}`: `posDef_transpose_mul_self_of_isUnit`, `gramSqrt`,
  `isSymm_gramSqrt`, `gramSqrt_mul_self`, `isUnit_gramSqrt`, `precondHessian`,
  `isSymm_precondHessian`, `isHermitian_precondHessian`, `equivalence_type1_subproblem`,
  `equivalence_type1_subproblem_canonical`, `norm_diagonal_add_smul_inv_le`,
  `norm_diagonal_add_smul_inv_antitone`.
* `\label{eq:subproblem_type_2}`, `\label{eq:socp}`: `isSymm_svdProj`, `svdProj_mul_self`,
  `one_sub_svdProj_mul_compactSVD`, `norm_sq_add_toEuclideanLin_compactSVD`, `socp_termA_iff`,
  `socp_termB_le`, `socp_termB_eq`, `norm_toEuclideanLin_compactSVD`, `socp_termC_iff`,
  `socp_termC_lorentz_iff`, `type2Model_le_iff_socp`.
* `\label{eq:broyden_type_1}`, `\label{eq:broyden_type_2}`, `\label{eq:multisecant_qn_formula}`,
  `\label{sec:link}`: `multisecantHessian`, `multisecantInvHessian`, `multisecantHessian_mul_dir`,
  `multisecantInvHessian_mul_gradDiff`, `woodburyPseudoInv`, `woodburyPseudoInv_mul_gradDiff`,
  `multisecantHessian_mul_woodbury`, `woodbury_mul_multisecantHessian`,
  `woodburyPseudoInv_smul_one`, `quadObj`, `hasGradientAt_quadObj`, `gradient_quadObj`,
  `hessianOperator_quadObj`, `hasLipschitzHessian_zero_quadObj`, `gradDiffMatrix_quadObj`,
  `isSymm_transpose_mul_gradDiffMatrix_quadObj`, `type1Matrix_quadObj_zero`,
  `gradient_type1Model_zero_eq_zero_iff`, `isMinOn_type2Model_zero_iff`,
  `broyden_type1_pseudoInvLeft_eq`, `type1_quad_eq_broyden`, `type2_quad_eq_broyden`.

## Source notes

* `solvingsubproblem.tex:19,25,47` writes `r = \|\alpha\|` and `r \ge -\lambda_{\min}(H)` instead
  of the preconditioned bound; `equivalence_type1_subproblem` states the exact equivalence
  (see `Errata.lean` for counterexamples).
* `link_existing_methods.tex:84,125` writes `(A^T A)^{-1} A` instead of `(A^T A)^{-1} A^T`, and
  lines `206,213,219` write `M / 6` instead of `M / 2` in `\nabla(\|D_t \alpha\|^3 / 6)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_19179

open Matrix InnerProductSpace
open scoped Matrix.Norms.L2Operator RealInnerProductSpace MatrixOrder

/-! ### 1. Type I Subproblem Spectral Preconditioning and Bisection Bounds -/

section Type1Subproblem

/-- `Dᵀ * D` is Hermitian for any real matrix `D`. -/
theorem isHermitian_transpose_mul_self {d N : ℕ} (D : Matrix (Fin d) (Fin N) ℝ) :
    (Dᵀ * D).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose]

private lemma isHermitian_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq]

/-- Columns of `IsHermitian.eigenvectorUnitary` for a real matrix satisfy `Uᵀ * U = 1`. -/
theorem eigenvectorUnitary_transpose_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ * hA.eigenvectorUnitary = 1 := by
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self hA.eigenvectorUnitary

/-- Rows of `IsHermitian.eigenvectorUnitary` for a real matrix satisfy `U * Uᵀ = 1`. -/
theorem eigenvectorUnitary_mul_transpose_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_mul_star_self hA.eigenvectorUnitary

/-- Spectral theorem for real Hermitian matrices in transpose form: `A = U * diagonal Λ * Uᵀ`. -/
theorem spectral_theorem_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
    Function.id_comp] using hspec

private lemma posSemidef_transpose_mul_self {d N : ℕ} (D : Matrix (Fin d) (Fin N) ℝ) :
    (Dᵀ * D).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_transpose_mul_self D)
    fun x ↦ ?_
  simp only [star_trivial, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- If `Dᵀ * D` is invertible, then `Dᵀ * D` is positive definite. -/
theorem posDef_transpose_mul_self_of_isUnit {d N : ℕ} {D : Matrix (Fin d) (Fin N) ℝ}
    (hD : IsUnit (Dᵀ * D)) : (Dᵀ * D).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_transpose_mul_self D) fun x hx ↦ ?_
  have hDDx : (Dᵀ * D) *ᵥ x ≠ 0 := fun h0 ↦
    hx ((Matrix.mulVec_injective_of_isUnit hD).eq_iff' (Matrix.mulVec_zero _) |>.mp h0)
  have hDx : D *ᵥ x ≠ 0 := fun h0 ↦ hDDx (by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero])
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hDx
  simp only [star_trivial, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- Symmetric positive-semidefinite Gram square root `(Dᵀ * D)^(1/2)` via `CFC.sqrt`. -/
def gramSqrt {d N : ℕ} (D : Matrix (Fin d) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  CFC.sqrt (Dᵀ * D)

/-- Definitional expansion of `gramSqrt` in terms of `CFC.sqrt`. -/
theorem gramSqrt_def {d N : ℕ} (D : Matrix (Fin d) (Fin N) ℝ) :
    gramSqrt D = CFC.sqrt (Dᵀ * D) := rfl

/-- `gramSqrt D` is positive semidefinite for any matrix `D`. -/
theorem posSemidef_gramSqrt {d N : ℕ} (D : Matrix (Fin d) (Fin N) ℝ) :
    (gramSqrt D).PosSemidef := by
  rw [gramSqrt_def]
  exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Dᵀ * D))

/-- `gramSqrt D` is symmetric for any matrix `D`. -/
theorem isSymm_gramSqrt {d N : ℕ} (D : Matrix (Fin d) (Fin N) ℝ) : (gramSqrt D).IsSymm := by
  have hH := (posSemidef_gramSqrt D).isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hH

/-- Squaring `gramSqrt D` recovers `Dᵀ * D` for any matrix `D`. -/
theorem gramSqrt_mul_self {d N : ℕ} (D : Matrix (Fin d) (Fin N) ℝ) :
    gramSqrt D * gramSqrt D = Dᵀ * D := by
  have h := (posSemidef_transpose_mul_self D).sqrt_mul_transpose_sqrt
  rw [← gramSqrt_def, (isSymm_gramSqrt D).eq] at h
  exact h

/-- Whenever `Dᵀ * D` is invertible, `gramSqrt D` is invertible. -/
theorem isUnit_gramSqrt {d N : ℕ} {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D)) :
    IsUnit (gramSqrt D) := by
  have hdet : IsUnit (gramSqrt D * gramSqrt D).det := by
    rw [gramSqrt_mul_self]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hD
  rw [Matrix.det_mul] at hdet
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hdet)

/-- Conjugating a symmetric matrix `H` by the inverse of a symmetric matrix `S` is symmetric. -/
theorem isSymm_inv_mul_mul_inv {n : ℕ} {S H : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (hH : H.IsSymm) : (S⁻¹ * H * S⁻¹).IsSymm := by
  have hSinv : (S⁻¹)ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS.eq]
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hSinv, hH.eq, Matrix.mul_assoc]

/-- Preconditioned subspace Hessian `(gramSqrt D)⁻¹ * H * (gramSqrt D)⁻¹`. -/
def precondHessian {d N : ℕ} (D : Matrix (Fin d) (Fin N) ℝ) (H : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (gramSqrt D)⁻¹ * H * (gramSqrt D)⁻¹

/-- Definitional expansion of `precondHessian`. -/
theorem precondHessian_def {d N : ℕ} (D : Matrix (Fin d) (Fin N) ℝ)
    (H : Matrix (Fin N) (Fin N) ℝ) :
    precondHessian D H = (gramSqrt D)⁻¹ * H * (gramSqrt D)⁻¹ := rfl

/-- When `H` is symmetric, `precondHessian D H` is symmetric. -/
theorem isSymm_precondHessian {d N : ℕ} (D : Matrix (Fin d) (Fin N) ℝ)
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsSymm) : (precondHessian D H).IsSymm :=
  isSymm_inv_mul_mul_inv (isSymm_gramSqrt D) hH

/-- When `H` is symmetric, `precondHessian D H` is Hermitian. -/
theorem isHermitian_precondHessian {d N : ℕ} (D : Matrix (Fin d) (Fin N) ℝ)
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsSymm) : (precondHessian D H).IsHermitian :=
  isHermitian_of_isSymm (isSymm_precondHessian D hH)

/-- **Equivalence of plain and preconditioned Type I subproblems**
(`\label{prop:equivalence_type1_subproblem}`): given any symmetric invertible square root `S` of
`Dᵀ * D` and orthogonal diagonalization `S⁻¹ * H * S⁻¹ = V * diagonal Λ * Vᵀ`, under
`α_tilde = (Vᵀ * S).toEuclideanLin α`, `(H + (M * r / 2) • (Dᵀ * D)) α = -Dᵀ g` is equivalent to
`(diagonal Λ + (M * r / 2) • 1) α_tilde = -(Vᵀ * S⁻¹ * Dᵀ) g`, with `‖α_tilde‖ = ‖D α‖` and
`α = (S⁻¹ * V).toEuclideanLin α_tilde`. -/
theorem equivalence_type1_subproblem {d N : ℕ}
    {D : Matrix (Fin d) (Fin N) ℝ} {H S V : Matrix (Fin N) (Fin N) ℝ} {Λ : Fin N → ℝ}
    (hS_symm : S.IsSymm) (hS_unit : IsUnit S) (hSS : S * S = Dᵀ * D)
    (hVtV : Vᵀ * V = 1) (hVVt : V * Vᵀ = 1)
    (hH : S⁻¹ * H * S⁻¹ = V * Matrix.diagonal Λ * Vᵀ)
    (g : EuclideanSpace ℝ (Fin d)) (M r : ℝ) (α : EuclideanSpace ℝ (Fin N)) :
    ((H + (M * r / 2) • (Dᵀ * D)).toEuclideanLin α = -(Dᵀ.toEuclideanLin g) ↔
      (Matrix.diagonal Λ + (M * r / 2) • (1 : Matrix (Fin N) (Fin N) ℝ)).toEuclideanLin
        ((Vᵀ * S).toEuclideanLin α) = -(Vᵀ * S⁻¹ * Dᵀ).toEuclideanLin g) ∧
    ‖(Vᵀ * S).toEuclideanLin α‖ = ‖D.toEuclideanLin α‖ ∧
    α = (S⁻¹ * V).toEuclideanLin ((Vᵀ * S).toEuclideanLin α) := by
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSdet
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSdet
  have hLinv : (Vᵀ * S⁻¹) * (S * V) = 1 := by
    rw [Matrix.mul_assoc Vᵀ, ← Matrix.mul_assoc S⁻¹, hSinvS, Matrix.one_mul, hVtV]
  have hRinv : (S * V) * (Vᵀ * S⁻¹) = 1 := by
    rw [Matrix.mul_assoc S, ← Matrix.mul_assoc V, hVVt, Matrix.one_mul, hSSinv]
  have hRecov : (S⁻¹ * V) * (Vᵀ * S) = 1 := by
    rw [Matrix.mul_assoc S⁻¹, ← Matrix.mul_assoc V, hVVt, Matrix.one_mul, hSinvS]
  set c : ℝ := M * r / 2
  have hHeq : H = S * V * Matrix.diagonal Λ * (Vᵀ * S) := by
    calc
      H = (S * S⁻¹) * H * (S⁻¹ * S) := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]
      _ = S * (S⁻¹ * H * S⁻¹) * S := by simp only [Matrix.mul_assoc]
      _ = S * V * Matrix.diagonal Λ * (Vᵀ * S) := by rw [hH]; simp only [Matrix.mul_assoc]
  have hDDeq : Dᵀ * D = S * V * (1 : Matrix (Fin N) (Fin N) ℝ) * (Vᵀ * S) := by
    rw [← hSS]; nth_rw 1 [← Matrix.mul_one S, ← hVVt]; simp only [Matrix.mul_assoc, Matrix.mul_one]
  have hMat : H + c • (Dᵀ * D) =
      (S * V) * ((Matrix.diagonal Λ + c • (1 : Matrix (Fin N) (Fin N) ℝ)) * (Vᵀ * S)) := by
    nth_rw 1 [hHeq, hDDeq]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hlhs
      rw [hMat, ← toEuclideanLin_mul_apply (S * V)] at hlhs
      have happ := congrArg (Vᵀ * S⁻¹).toEuclideanLin hlhs
      rw [toEuclideanLin_mul_apply (Vᵀ * S⁻¹) (S * V), hLinv, toEuclideanLin_one_apply, map_neg,
        toEuclideanLin_mul_apply (Vᵀ * S⁻¹) Dᵀ] at happ
      rwa [toEuclideanLin_mul_apply (Matrix.diagonal Λ + c • 1) (Vᵀ * S)]
    · intro hrhs
      rw [toEuclideanLin_mul_apply (Matrix.diagonal Λ + c • 1) (Vᵀ * S)] at hrhs
      have happ := congrArg (S * V).toEuclideanLin hrhs
      rw [map_neg, toEuclideanLin_mul_apply (S * V) (Vᵀ * S⁻¹ * Dᵀ),
        ← Matrix.mul_assoc (S * V) (Vᵀ * S⁻¹) Dᵀ, hRinv, Matrix.one_mul] at happ
      rwa [hMat, ← toEuclideanLin_mul_apply (S * V)]
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hGram : (Vᵀ * S)ᵀ * (Vᵀ * S) = Dᵀ * D := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc Sᵀ,
        ← Matrix.mul_assoc V, hVVt, Matrix.one_mul, hS_symm.eq, hSS]
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, toEuclideanLin_mul_apply, hGram,
      ← toEuclideanLin_mul_apply, ← inner_toEuclideanLin_left, real_inner_self_eq_norm_sq]
  · rw [toEuclideanLin_mul_apply, hRecov, toEuclideanLin_one_apply]

/-- Canonical instantiation of `equivalence_type1_subproblem` using `gramSqrt D` and the
orthogonal spectral decomposition of `precondHessian D H = (gramSqrt D)⁻¹ * H * (gramSqrt D)⁻¹`. -/
theorem equivalence_type1_subproblem_canonical {d N : ℕ}
    {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D))
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsSymm)
    (g : EuclideanSpace ℝ (Fin d)) (M r : ℝ) (α : EuclideanSpace ℝ (Fin N)) :
    let S := gramSqrt D
    let hPre := isHermitian_precondHessian D hH
    let V : Matrix (Fin N) (Fin N) ℝ := hPre.eigenvectorUnitary
    let Λ := hPre.eigenvalues
    ((H + (M * r / 2) • (Dᵀ * D)).toEuclideanLin α = -(Dᵀ.toEuclideanLin g) ↔
      (Matrix.diagonal Λ + (M * r / 2) • (1 : Matrix (Fin N) (Fin N) ℝ)).toEuclideanLin
        ((Vᵀ * S).toEuclideanLin α) = -(Vᵀ * S⁻¹ * Dᵀ).toEuclideanLin g) ∧
    ‖(Vᵀ * S).toEuclideanLin α‖ = ‖D.toEuclideanLin α‖ ∧
    α = (S⁻¹ * V).toEuclideanLin ((Vᵀ * S).toEuclideanLin α) := by
  intro S hPre V Λ
  have hspec : S⁻¹ * H * S⁻¹ = V * Matrix.diagonal Λ * Vᵀ := by
    simpa only [S, V, Λ, precondHessian_def] using spectral_theorem_real hPre
  exact equivalence_type1_subproblem (isSymm_gramSqrt D) (isUnit_gramSqrt hD)
    (gramSqrt_mul_self D) (eigenvectorUnitary_transpose_mul_self hPre)
    (eigenvectorUnitary_mul_transpose_self hPre) hspec g M r α

private lemma diagonal_add_smul_one {N : ℕ} (Λ : Fin N → ℝ) (c : ℝ) :
    Matrix.diagonal Λ + c • (1 : Matrix (Fin N) (Fin N) ℝ) =
      Matrix.diagonal fun i ↦ Λ i + c := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma inv_diagonal_of_ne_zero {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun i ↦ (d i)⁻¹ := by
  have hdet : IsUnit (Matrix.diagonal d).det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i)
  have hmul : Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, hd]
  calc
    (Matrix.diagonal d)⁻¹ = (Matrix.diagonal d)⁻¹ *
        (Matrix.diagonal d * Matrix.diagonal fun i ↦ (d i)⁻¹) := by rw [hmul, Matrix.mul_one]
    _ = Matrix.diagonal fun i ↦ (d i)⁻¹ := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

private lemma norm_sq_diagonal_inv_toEuclideanLin {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, d i ≠ 0)
    (b : EuclideanSpace ℝ (Fin N)) :
    ‖(Matrix.diagonal d)⁻¹.toEuclideanLin b‖ ^ 2 = ∑ i : Fin N, ((d i)⁻¹ * b i) ^ 2 := by
  rw [inv_diagonal_of_ne_zero hd, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Uniform norm bound for the Type I bisection step (`solvingsubproblem.tex:47-51`): if
`0 < μ` and `μ ≤ Λ i + M * r / 2` for every `i`, then
`‖(diagonal Λ + (M * r / 2) • 1)⁻¹ b‖ ≤ ‖b‖ / μ`. -/
theorem norm_diagonal_add_smul_inv_le {N : ℕ} (Λ : Fin N → ℝ) (M r μ : ℝ)
    (hμ : 0 < μ) (hbound : ∀ i, μ ≤ Λ i + M * r / 2) (b : EuclideanSpace ℝ (Fin N)) :
    ‖(Matrix.diagonal Λ + (M * r / 2) • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.toEuclideanLin b‖ ≤
      ‖b‖ / μ := by
  rw [diagonal_add_smul_one]
  have hd_pos : ∀ i, 0 < Λ i + M * r / 2 := fun i ↦ hμ.trans_le (hbound i)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_diagonal_inv_toEuclideanLin (fun i ↦ (hd_pos i).ne')]
  have hsum_le : ∑ i : Fin N, ((Λ i + M * r / 2)⁻¹ * b i) ^ 2 ≤
      ∑ i : Fin N, (μ⁻¹ * b i) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr (hd_pos i).le)
      ((inv_le_inv₀ (hd_pos i) hμ).mpr (hbound i)) 2) (sq_nonneg _)
  have hb : ‖b‖ ^ 2 = ∑ i : Fin N, (b i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Real.norm_eq_abs, sq_abs]
  calc
    ∑ i : Fin N, ((Λ i + M * r / 2)⁻¹ * b i) ^ 2 ≤ ∑ i : Fin N, (μ⁻¹ * b i) ^ 2 := hsum_le
    _ = (μ⁻¹) ^ 2 * ‖b‖ ^ 2 := by
      rw [hb, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (‖b‖ / μ) ^ 2 := by rw [div_eq_mul_inv]; ring

/-- Antitonicity of the bisection solution norm (`solvingsubproblem.tex:51`): for `0 ≤ M`,
increasing `r₁ ≤ r₂` decreases `‖(diagonal Λ + (M * r / 2) • 1)⁻¹ b‖` whenever all diagonal
entries are positive at `r₁`. -/
theorem norm_diagonal_add_smul_inv_antitone {N : ℕ} (Λ : Fin N → ℝ) {M r₁ r₂ : ℝ}
    (hM : 0 ≤ M) (hr : r₁ ≤ r₂) (hpos : ∀ i, 0 < Λ i + M * r₁ / 2)
    (b : EuclideanSpace ℝ (Fin N)) :
    ‖(Matrix.diagonal Λ + (M * r₂ / 2) • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.toEuclideanLin b‖ ≤
      ‖(Matrix.diagonal Λ + (M * r₁ / 2) • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.toEuclideanLin b‖ := by
  rw [diagonal_add_smul_one, diagonal_add_smul_one]
  have hle : ∀ i, Λ i + M * r₁ / 2 ≤ Λ i + M * r₂ / 2 := fun i ↦ by
    linarith [mul_le_mul_of_nonneg_left hr hM]
  have hpos₂ : ∀ i, 0 < Λ i + M * r₂ / 2 := fun i ↦ (hpos i).trans_le (hle i)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_diagonal_inv_toEuclideanLin (fun i ↦ (hpos₂ i).ne'),
    norm_sq_diagonal_inv_toEuclideanLin (fun i ↦ (hpos i).ne')]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr (hpos₂ i).le)
    ((inv_le_inv₀ (hpos₂ i) (hpos i)).mpr (hle i)) 2) (sq_nonneg _)

end Type1Subproblem

/-! ### 2. Type II Subproblem SOCP Reformulation -/

section Type2SOCP

/-- For a matrix `U`, `U * Uᵀ` is symmetric. -/
theorem isSymm_svdProj {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) : (U * Uᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- For `U` with orthonormal columns (`Uᵀ * U = 1`), `U * Uᵀ` is idempotent. -/
theorem svdProj_mul_self {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
  rw [Matrix.mul_assoc U, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]

/-- Residual projection `(1 - U_G * U_Gᵀ) * G` vanishes for a compact SVD of `G`. -/
theorem one_sub_svdProj_mul_compactSVD {d N rG : ℕ} {G : Matrix (Fin d) (Fin N) ℝ}
    {svdG : Matrix.CompactSVD d N rG} (hsvdG : svdG.IsCompactSVD G) :
    (1 - svdG.U * svdG.Uᵀ) * G = 0 := by
  obtain ⟨hU, -, -, hG⟩ := (Matrix.CompactSVD.isCompactSVD_iff svdG G).mp hsvdG
  rw [hG, Matrix.CompactSVD.eval_def, Matrix.sub_mul, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc svdG.Uᵀ, hU, Matrix.one_mul, sub_self]

private lemma norm_sq_toEuclideanLin_of_isOrthonormalCols {d r : ℕ}
    {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) (w : EuclideanSpace ℝ (Fin r)) :
    ‖U.toEuclideanLin w‖ ^ 2 = ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, toEuclideanLin_mul_apply, hU,
    toEuclideanLin_one_apply, real_inner_self_eq_norm_sq]

/-- Pythagorean decomposition of `‖g + G α‖²` along a compact SVD of `G`
(`solvingsubproblem.tex:112-119`). -/
theorem norm_sq_add_toEuclideanLin_compactSVD {d N rG : ℕ} {G : Matrix (Fin d) (Fin N) ℝ}
    {svdG : Matrix.CompactSVD d N rG} (hsvdG : svdG.IsCompactSVD G)
    (g : EuclideanSpace ℝ (Fin d)) (α : EuclideanSpace ℝ (Fin N)) :
    ‖g + G.toEuclideanLin α‖ ^ 2 =
      ‖svdG.Uᵀ.toEuclideanLin g + (Matrix.diagonal svdG.s * svdG.Vᵀ).toEuclideanLin α‖ ^ 2 +
        ‖(1 - svdG.U * svdG.Uᵀ).toEuclideanLin g‖ ^ 2 := by
  obtain ⟨hU, -, -, hG⟩ := (Matrix.CompactSVD.isCompactSVD_iff svdG G).mp hsvdG
  set P : Matrix (Fin d) (Fin d) ℝ := svdG.U * svdG.Uᵀ
  set u : EuclideanSpace ℝ (Fin rG) :=
    svdG.Uᵀ.toEuclideanLin g + (Matrix.diagonal svdG.s * svdG.Vᵀ).toEuclideanLin α
  have hGa : G.toEuclideanLin α =
      svdG.U.toEuclideanLin ((Matrix.diagonal svdG.s * svdG.Vᵀ).toEuclideanLin α) := by
    rw [hG, Matrix.CompactSVD.eval_def, Matrix.mul_assoc, toEuclideanLin_mul_apply]
  have hdecomp : g + G.toEuclideanLin α = svdG.U.toEuclideanLin u + (1 - P).toEuclideanLin g := by
    have hsplit : g = P.toEuclideanLin g + (1 - P).toEuclideanLin g := by
      rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, add_sub_cancel]
    have hPg : P.toEuclideanLin g = svdG.U.toEuclideanLin (svdG.Uᵀ.toEuclideanLin g) :=
      (toEuclideanLin_mul_apply svdG.U svdG.Uᵀ g).symm
    calc
      g + G.toEuclideanLin α
          = (P.toEuclideanLin g + G.toEuclideanLin α) + (1 - P).toEuclideanLin g := by
        nth_rw 1 [hsplit]; abel
      _ = svdG.U.toEuclideanLin u + (1 - P).toEuclideanLin g := by rw [hPg, hGa, ← map_add]
  have horth : ⟪svdG.U.toEuclideanLin u, (1 - P).toEuclideanLin g⟫_ℝ = 0 := by
    have hUres : svdG.Uᵀ * (1 - P) = 0 := by
      simp only [P, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul,
        sub_self]
    rw [inner_toEuclideanLin_left, toEuclideanLin_mul_apply, hUres, map_zero,
      LinearMap.zero_apply, inner_zero_right]
  calc
    ‖g + G.toEuclideanLin α‖ ^ 2
        = ‖svdG.U.toEuclideanLin u + (1 - P).toEuclideanLin g‖ ^ 2 := by rw [hdecomp]
    _ = ‖svdG.U.toEuclideanLin u‖ ^ 2 + ‖(1 - P).toEuclideanLin g‖ ^ 2 := by
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    _ = ‖u‖ ^ 2 + ‖(1 - P).toEuclideanLin g‖ ^ 2 := by
      rw [norm_sq_toEuclideanLin_of_isOrthonormalCols hU]

/-- **Type II SOCP Term (a)** (`solvingsubproblem.tex:112-125`):
`‖g + G α‖ ≤ t₁` is equivalent to Lorentz second-order cone membership of
`(t₁, (U_Gᵀ g + Σ_G V_Gᵀ α, ‖(I - P_G) g‖))`. -/
theorem socp_termA_iff {d N rG : ℕ} {G : Matrix (Fin d) (Fin N) ℝ}
    {svdG : Matrix.CompactSVD d N rG} (hsvdG : svdG.IsCompactSVD G)
    (g : EuclideanSpace ℝ (Fin d)) (α : EuclideanSpace ℝ (Fin N)) (t₁ : ℝ) :
    ‖g + G.toEuclideanLin α‖ ≤ t₁ ↔
      WithLp.toLp 2 (t₁, WithLp.toLp 2
        (svdG.Uᵀ.toEuclideanLin g + (Matrix.diagonal svdG.s * svdG.Vᵀ).toEuclideanLin α,
          ‖(1 - svdG.U * svdG.Uᵀ).toEuclideanLin g‖)) ∈
        ProperCone.secondOrderCone (WithLp 2 (EuclideanSpace ℝ (Fin rG) × ℝ)) := by
  rw [ProperCone.mem_secondOrderCone_iff]
  simp only [WithLp.toLp_snd, WithLp.toLp_fst]
  have hnorm :
      ‖WithLp.toLp 2
          (svdG.Uᵀ.toEuclideanLin g + (Matrix.diagonal svdG.s * svdG.Vᵀ).toEuclideanLin α,
            ‖(1 - svdG.U * svdG.Uᵀ).toEuclideanLin g‖)‖ =
        ‖g + G.toEuclideanLin α‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
    exact (norm_sq_add_toEuclideanLin_compactSVD hsvdG g α).symm
  rw [hnorm]

/-- **Type II SOCP Term (b) upper bound** (`solvingsubproblem.tex:127-131`): for `ε ≥ 0` and
any nonnegative splitting `α = α_pos - α_neg`, `∑ |α_i| ε_i ≤ ∑ (α_pos_i + α_neg_i) ε_i`. -/
theorem socp_termB_le {N : ℕ} {ε α α_pos α_neg : EuclideanSpace ℝ (Fin N)}
    (hε : ∀ i, 0 ≤ ε i) (hpos : ∀ i, 0 ≤ α_pos i) (hneg : ∀ i, 0 ≤ α_neg i)
    (hdiff : α = α_pos - α_neg) :
    ∑ i : Fin N, |α i| * ε i ≤ ∑ i : Fin N, (α_pos i + α_neg i) * ε i := by
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hε i)
  have hαi : α i = α_pos i - α_neg i := by simp [hdiff]
  rw [hαi]
  exact (abs_sub (α_pos i) (α_neg i)).trans_eq
    (by rw [abs_of_nonneg (hpos i), abs_of_nonneg (hneg i)])

/-- **Type II SOCP Term (b) exact splitting** (`solvingsubproblem.tex:127-131`):
choosing `α_pos_i = max (α_i) 0` and `α_neg_i = max (-α_i) 0` yields nonnegative vectors with
`α = α_pos - α_neg` and `∑ |α_i| ε_i = ∑ (α_pos_i + α_neg_i) ε_i`. -/
theorem socp_termB_eq {N : ℕ} (ε α : EuclideanSpace ℝ (Fin N)) :
    let α_pos : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ max (α i) 0
    let α_neg : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ max (-α i) 0
    (∀ i, 0 ≤ α_pos i) ∧ (∀ i, 0 ≤ α_neg i) ∧ α = α_pos - α_neg ∧
      ∑ i : Fin N, |α i| * ε i = ∑ i : Fin N, (α_pos i + α_neg i) * ε i := by
  intro α_pos α_neg
  refine ⟨fun i ↦ le_max_right _ _, fun i ↦ le_max_right _ _, ?_, ?_⟩
  · ext i; change α i = max (α i) 0 - max (-α i) 0
    rcases le_total (α i) 0 with hi | hi
    · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_sub, neg_neg]
    · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    change |α i| * ε i = (max (α i) 0 + max (-α i) 0) * ε i
    rcases le_total (α i) 0 with hi | hi
    · rw [abs_of_nonpos hi, max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_add]
    · rw [abs_of_nonneg hi, max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), add_zero]

/-- Compact SVD preserves the Euclidean norm of `D α`: `‖D α‖ = ‖(Σ_D * V_Dᵀ) α‖`. -/
theorem norm_toEuclideanLin_compactSVD {d N rD : ℕ} {D : Matrix (Fin d) (Fin N) ℝ}
    {svdD : Matrix.CompactSVD d N rD} (hsvdD : svdD.IsCompactSVD D)
    (α : EuclideanSpace ℝ (Fin N)) :
    ‖D.toEuclideanLin α‖ = ‖(Matrix.diagonal svdD.s * svdD.Vᵀ).toEuclideanLin α‖ := by
  obtain ⟨hU, -, -, hD⟩ := (Matrix.CompactSVD.isCompactSVD_iff svdD D).mp hsvdD
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hD, Matrix.CompactSVD.eval_def, Matrix.mul_assoc, ← toEuclideanLin_mul_apply]
  exact norm_sq_toEuclideanLin_of_isOrthonormalCols hU _

/-- **Type II SOCP Term (c), rotated cone form** (`solvingsubproblem.tex:133-137`):
`0 ≤ t₂ ∧ ‖D α‖² ≤ t₂` is equivalent to membership of `((t₂, 1/2), Σ_D V_Dᵀ α)` in the
rotated second-order cone. -/
theorem socp_termC_iff {d N rD : ℕ} {D : Matrix (Fin d) (Fin N) ℝ}
    {svdD : Matrix.CompactSVD d N rD} (hsvdD : svdD.IsCompactSVD D)
    (α : EuclideanSpace ℝ (Fin N)) (t₂ : ℝ) :
    (0 ≤ t₂ ∧ ‖D.toEuclideanLin α‖ ^ 2 ≤ t₂) ↔
      WithLp.toLp 2 (WithLp.toLp 2 (t₂, (1 : ℝ) / 2),
        (Matrix.diagonal svdD.s * svdD.Vᵀ).toEuclideanLin α) ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin rD)) := by
  rw [ProperCone.mem_rotatedSecondOrderCone_iff]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_toEuclideanLin_compactSVD hsvdD α]
  have hmul : 2 * t₂ * ((1 : ℝ) / 2) = t₂ := by ring
  rw [hmul]
  exact ⟨fun ⟨ht, hle⟩ ↦ ⟨ht, by norm_num, hle⟩, fun ⟨ht, _, hle⟩ ↦ ⟨ht, hle⟩⟩

/-- **Type II SOCP Term (c), Lorentz cone form** (`solvingsubproblem.tex:139-194`):
via `ProperCone.rotatedSecondOrderEquiv`, `0 ≤ t₂ ∧ ‖D α‖² ≤ t₂` is equivalent to membership
in `ProperCone.secondOrderCone`. -/
theorem socp_termC_lorentz_iff {d N rD : ℕ} {D : Matrix (Fin d) (Fin N) ℝ}
    {svdD : Matrix.CompactSVD d N rD} (hsvdD : svdD.IsCompactSVD D)
    (α : EuclideanSpace ℝ (Fin N)) (t₂ : ℝ) :
    (0 ≤ t₂ ∧ ‖D.toEuclideanLin α‖ ^ 2 ≤ t₂) ↔
      ProperCone.rotatedSecondOrderEquiv (EuclideanSpace ℝ (Fin rD))
        (WithLp.toLp 2 (WithLp.toLp 2 (t₂, (1 : ℝ) / 2),
          (Matrix.diagonal svdD.s * svdD.Vᵀ).toEuclideanLin α)) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin rD))) := by
  rw [ProperCone.rotatedSecondOrderEquiv_mem_secondOrderCone_iff, socp_termC_iff hsvdD]

/-- **Complete Type II SOCP Equivalence** (`\label{eq:socp}`, `solvingsubproblem.tex:196-263`):
for `0 ≤ M`, `0 ≤ ε`, and compact SVDs of `G` and `D`, `type2Model f D G ε M x α ≤ z` holds iff
there exist `(t₁, t₂, α_pos, α_neg)` satisfying the linear and Lorentz second-order cone
constraints with objective value at most `z`. -/
theorem type2Model_le_iff_socp {d N rG rD : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {D G : Matrix (Fin d) (Fin N) ℝ}
    {svdG : Matrix.CompactSVD d N rG} (hsvdG : svdG.IsCompactSVD G)
    {svdD : Matrix.CompactSVD d N rD} (hsvdD : svdD.IsCompactSVD D)
    {ε : EuclideanSpace ℝ (Fin N)} (hε : ∀ i, 0 ≤ ε i)
    {M : ℝ} (hM : 0 ≤ M) (x : EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin N)) (z : ℝ) :
    type2Model f D G ε M x α ≤ z ↔
      ∃ (t₁ t₂ : ℝ) (α_pos α_neg : EuclideanSpace ℝ (Fin N)),
        (∀ i, 0 ≤ α_pos i) ∧ (∀ i, 0 ≤ α_neg i) ∧ α = α_pos - α_neg ∧
        WithLp.toLp 2 (t₁, WithLp.toLp 2
          (svdG.Uᵀ.toEuclideanLin (gradient f x) +
            (Matrix.diagonal svdG.s * svdG.Vᵀ).toEuclideanLin α,
            ‖(1 - svdG.U * svdG.Uᵀ).toEuclideanLin (gradient f x)‖)) ∈
          ProperCone.secondOrderCone (WithLp 2 (EuclideanSpace ℝ (Fin rG) × ℝ)) ∧
        ProperCone.rotatedSecondOrderEquiv (EuclideanSpace ℝ (Fin rD))
          (WithLp.toLp 2 (WithLp.toLp 2 (t₂, (1 : ℝ) / 2),
            (Matrix.diagonal svdD.s * svdD.Vᵀ).toEuclideanLin α)) ∈
          ProperCone.secondOrderCone (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin rD))) ∧
        t₁ + (M / 2) * ((∑ i : Fin N, (α_pos i + α_neg i) * ε i) + t₂) ≤ z := by
  constructor
  · intro hz
    have hsplit := socp_termB_eq ε α; dsimp only at hsplit
    rcases hsplit with ⟨hpos, hneg, hdiff, hsum⟩
    refine ⟨‖gradient f x + G.toEuclideanLin α‖, ‖D.toEuclideanLin α‖ ^ 2,
      WithLp.toLp 2 (fun i ↦ max (α i) 0), WithLp.toLp 2 (fun i ↦ max (-α i) 0),
      hpos, hneg, hdiff,
      (socp_termA_iff hsvdG (gradient f x) α _).mp le_rfl,
      (socp_termC_lorentz_iff hsvdD α _).mp ⟨sq_nonneg _, le_rfl⟩, ?_⟩
    rw [← hsum]; simpa only [type2Model_def] using hz
  · rintro ⟨t₁, t₂, α_pos, α_neg, hpos, hneg, hdiff, hcA, hcC, hobj⟩
    have ht₁ := (socp_termA_iff hsvdG (gradient f x) α t₁).mpr hcA
    have ht₂ := ((socp_termC_lorentz_iff hsvdD α t₂).mpr hcC).2
    have htermB := socp_termB_le hε hpos hneg hdiff
    have hM2 : 0 ≤ M / 2 := by positivity
    rw [type2Model_def]
    exact (add_le_add ht₁ (mul_le_mul_of_nonneg_left (add_le_add htermB ht₂) hM2)).trans hobj

end Type2SOCP

/-! ### 3. Quadratic Specialization and Links to Broyden and Anderson Acceleration -/

section QuadraticAndLinks

/-- Quadratic objective function `x ↦ f₀ + ⟪g₀, x⟫ + (1 / 2) * ⟪x, Q x⟫`. -/
def quadObj {d : ℕ} (f₀ : ℝ) (g₀ : EuclideanSpace ℝ (Fin d)) (Q : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f₀ + ⟪g₀, x⟫_ℝ + ((1 : ℝ) / 2) * ⟪x, Q.toEuclideanLin x⟫_ℝ

/-- Definitional expansion of `quadObj`. -/
theorem quadObj_def {d : ℕ} (f₀ : ℝ) (g₀ : EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadObj f₀ g₀ Q x = f₀ + ⟪g₀, x⟫_ℝ + ((1 : ℝ) / 2) * ⟪x, Q.toEuclideanLin x⟫_ℝ := rfl

/-- Evaluation formula for `quadObj`. -/
@[simp, grind =]
theorem quadObj_apply {d : ℕ} (f₀ : ℝ) (g₀ : EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadObj f₀ g₀ Q x = f₀ + ⟪g₀, x⟫_ℝ + ((1 : ℝ) / 2) * ⟪x, Q.toEuclideanLin x⟫_ℝ := rfl

private lemma hasGradientAt_quad_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f₀ : ℝ) (g₀ : E) (T : E →L[ℝ] E)
    (hT : (T : E →ₗ[ℝ] E).IsSymmetric) (x : E) :
    HasGradientAt (fun y : E ↦ f₀ + ⟪g₀, y⟫_ℝ + ((1 : ℝ) / 2) * ⟪y, T y⟫_ℝ) (g₀ + T x) x := by
  rw [hasGradientAt_iff_tendsto]
  have hdiff : ∀ x' : E,
      f₀ + ⟪g₀, x'⟫_ℝ + ((1 : ℝ) / 2) * ⟪x', T x'⟫_ℝ -
        (f₀ + ⟪g₀, x⟫_ℝ + ((1 : ℝ) / 2) * ⟪x, T x⟫_ℝ) - ⟪g₀ + T x, x' - x⟫_ℝ =
        ((1 : ℝ) / 2) * ⟪x' - x, T (x' - x)⟫_ℝ := fun x' ↦ by
    have hsym : ⟪x, T x'⟫_ℝ = ⟪T x, x'⟫_ℝ := (hT x x').symm
    simp only [map_sub, inner_add_left, inner_sub_left, inner_sub_right, hsym]
    rw [real_inner_comm x' (T x), real_inner_comm (T x) x]
    ring
  have hle : ∀ x' : E,
      ‖x' - x‖⁻¹ *
        ‖f₀ + ⟪g₀, x'⟫_ℝ + ((1 : ℝ) / 2) * ⟪x', T x'⟫_ℝ -
          (f₀ + ⟪g₀, x⟫_ℝ + ((1 : ℝ) / 2) * ⟪x, T x⟫_ℝ) - ⟪g₀ + T x, x' - x⟫_ℝ‖ ≤
        ((1 : ℝ) / 2) * ‖T‖ * ‖x' - x‖ := fun x' ↦ by
    rw [hdiff x', norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs]
    by_cases hx : x' = x
    · simp [hx]
    · have hn : 0 < ‖x' - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
      have h1 : |⟪x' - x, T (x' - x)⟫_ℝ| ≤ ‖T‖ * ‖x' - x‖ ^ 2 := by
        have hcs := (abs_real_inner_le_norm (x' - x) (T (x' - x))).trans
          (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _))
        linarith [show ‖x' - x‖ * (‖T‖ * ‖x' - x‖) = ‖T‖ * ‖x' - x‖ ^ 2 by ring]
      calc
        ‖x' - x‖⁻¹ * (((1 : ℝ) / 2) * |⟪x' - x, T (x' - x)⟫_ℝ|)
            ≤ ‖x' - x‖⁻¹ * (((1 : ℝ) / 2) * (‖T‖ * ‖x' - x‖ ^ 2)) := by gcongr
        _ = ((1 : ℝ) / 2) * ‖T‖ * ‖x' - x‖ := by field_simp [hn.ne']
  have htend : Filter.Tendsto (fun x' : E ↦ ((1 : ℝ) / 2) * ‖T‖ * ‖x' - x‖)
      (nhds x) (nhds 0) := by
    have h0 : ((1 : ℝ) / 2) * ‖T‖ * ‖x - x‖ = 0 := by simp
    rw [← h0]; exact ((continuous_id.sub continuous_const).norm.const_mul _).continuousAt
  exact squeeze_zero (fun _ ↦ by positivity) hle htend

/-- Fréchet gradient of `quadObj f₀ g₀ Q` when `Q` is symmetric. -/
theorem hasGradientAt_quadObj {d : ℕ} (f₀ : ℝ) (g₀ : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (quadObj f₀ g₀ Q) (g₀ + Q.toEuclideanLin x) x := by
  have hT : ((Matrix.toEuclideanCLM (𝕜 := ℝ) Q :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))).IsSymmetric := fun u v ↦ by
    simp only [ContinuousLinearMap.coe_coe, Matrix.toEuclideanCLM_apply]
    exact isSymmetric_toEuclideanLin_of_isSymm hQ u v
  have hfun : quadObj f₀ g₀ Q = fun y ↦
      f₀ + ⟪g₀, y⟫_ℝ + ((1 : ℝ) / 2) * ⟪y, (Matrix.toEuclideanCLM (𝕜 := ℝ) Q) y⟫_ℝ := by
    ext y; simp only [quadObj_apply, Matrix.toEuclideanCLM_apply]
  rw [hfun]
  exact hasGradientAt_quad_aux f₀ g₀ (Matrix.toEuclideanCLM (𝕜 := ℝ) Q) hT x

/-- Gradient of `quadObj f₀ g₀ Q` when `Q` is symmetric: `∇f(x) = g₀ + Q x`. -/
theorem gradient_quadObj {d : ℕ} (f₀ : ℝ) (g₀ : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (quadObj f₀ g₀ Q) x = g₀ + Q.toEuclideanLin x :=
  (hasGradientAt_quadObj f₀ g₀ hQ x).gradient

/-- Hessian operator of `quadObj f₀ g₀ Q` when `Q` is symmetric: `∇²f(x) = Q`. -/
theorem hessianOperator_quadObj {d : ℕ} (f₀ : ℝ) (g₀ : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.hessianOperator (quadObj f₀ g₀ Q) x = Matrix.toEuclideanCLM (𝕜 := ℝ) Q := by
  rw [← TauCeti.fderiv_gradient]
  have hgrad : gradient (quadObj f₀ g₀ Q) = fun y ↦ g₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) Q y := by
    ext y i; simp [gradient_quadObj f₀ g₀ hQ y]
  rw [hgrad]
  exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) Q).hasFDerivAt.const_add g₀).fderiv

/-- Every quadratic objective `quadObj f₀ g₀ Q` with symmetric `Q` has `0`-Lipschitz Hessian
(`link_existing_methods.tex:201, 222`). -/
theorem hasLipschitzHessian_zero_quadObj {d : ℕ} (f₀ : ℝ) (g₀ : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) :
    TauCeti.HasLipschitzHessian 0 (quadObj f₀ g₀ Q) := by
  rw [TauCeti.hasLipschitzHessian_iff]
  refine ⟨le_rfl, fun x ↦ (hasGradientAt_quadObj f₀ g₀ hQ x).differentiableAt, ?_, fun x y ↦ ?_⟩
  · have hgrad : gradient (quadObj f₀ g₀ Q) = fun y ↦ g₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) Q y := by
      ext y i; simp [gradient_quadObj f₀ g₀ hQ y]
    rw [hgrad]
    exact fun x ↦ ((Matrix.toEuclideanCLM (𝕜 := ℝ) Q).differentiableAt).const_add g₀
  · rw [hessianOperator_quadObj f₀ g₀ hQ x, hessianOperator_quadObj f₀ g₀ hQ y, sub_self,
      norm_zero, zero_mul]

/-- For a symmetric quadratic `quadObj f₀ g₀ Q`, the gradient-difference matrix satisfies
`G = Q * D` (`link_existing_methods.tex:222`). -/
theorem gradDiffMatrix_quadObj {d N : ℕ} (f₀ : ℝ) (g₀ : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) :
    gradDiffMatrix (quadObj f₀ g₀ Q) y z = Q * dirMatrix y z := by
  ext k i
  rw [gradDiffMatrix_apply, Matrix.mul_apply, gradient_quadObj f₀ g₀ hQ (y i),
    gradient_quadObj f₀ g₀ hQ (z i)]
  have hsub : (g₀ + Q.toEuclideanLin (y i)) - (g₀ + Q.toEuclideanLin (z i)) =
      Q.toEuclideanLin (y i - z i) := by rw [map_sub]; abel
  rw [hsub]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_sub, Pi.sub_apply,
    dirMatrix_apply, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ mul_div_assoc _ _ _

/-- For a symmetric quadratic `quadObj f₀ g₀ Q`, `Dᵀ * G` is symmetric
(`link_existing_methods.tex:222`). -/
theorem isSymm_transpose_mul_gradDiffMatrix_quadObj {d N : ℕ} (f₀ : ℝ)
    (g₀ : EuclideanSpace ℝ (Fin d)) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) :
    ((dirMatrix y z)ᵀ * gradDiffMatrix (quadObj f₀ g₀ Q) y z).IsSymm := by
  rw [gradDiffMatrix_quadObj f₀ g₀ hQ y z, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hQ.eq, Matrix.mul_assoc]

/-- For a symmetric quadratic `quadObj f₀ g₀ Q`, setting `M = 0` simplifies `type1Matrix D G ε 0`
to `Dᵀ * G` (`link_existing_methods.tex:222`). -/
theorem type1Matrix_quadObj_zero {d N : ℕ} (f₀ : ℝ) (g₀ : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) (ε : EuclideanSpace ℝ (Fin N)) :
    type1Matrix (dirMatrix y z) (gradDiffMatrix (quadObj f₀ g₀ Q) y z) ε 0 =
      (dirMatrix y z)ᵀ * gradDiffMatrix (quadObj f₀ g₀ Q) y z := by
  have hsym := isSymm_transpose_mul_gradDiffMatrix_quadObj f₀ g₀ hQ y z
  have hGT : (gradDiffMatrix (quadObj f₀ g₀ Q) y z)ᵀ * dirMatrix y z =
      (dirMatrix y z)ᵀ * gradDiffMatrix (quadObj f₀ g₀ Q) y z := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using hsym.eq
  rw [type1Matrix_def, zero_mul, zero_mul, zero_smul, add_zero, hGT, ← two_smul ℝ, smul_smul]
  norm_num

/-- At `M = 0`, the gradient of `type1Model f D G ε 0 x` vanishes at `α` if and only if
`(type1Matrix D G ε 0) α = -Dᵀ (∇f x)`. -/
theorem gradient_type1Model_zero_eq_zero_iff {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (D G : Matrix (Fin d) (Fin N) ℝ) (ε : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin d)) (α : EuclideanSpace ℝ (Fin N)) :
    gradient (type1Model f D G ε 0 x) α = 0 ↔
      (type1Matrix D G ε 0).toEuclideanLin α = -(Dᵀ.toEuclideanLin (gradient f x)) := by
  have hfun : type1Model f D G ε 0 x =
      quadObj (f x) (Dᵀ.toEuclideanLin (gradient f x)) (type1Matrix D G ε 0) := by
    ext β
    have h1 : ⟪gradient f x, D.toEuclideanLin β⟫_ℝ = ⟪Dᵀ.toEuclideanLin (gradient f x), β⟫_ℝ := by
      rw [real_inner_comm, inner_toEuclideanLin_left, real_inner_comm]
    rw [type1Model_def, quadObj_apply, h1]
    ring
  rw [hfun, gradient_quadObj _ _ (isSymm_type1Matrix D G ε 0) α, add_eq_zero_iff_eq_neg']

/-- At `M = 0`, `α` minimizes `type2Model f D G ε 0 x` globally if and only if
`(Gᵀ * G) α = -Gᵀ (∇f x)`. -/
theorem isMinOn_type2Model_zero_iff {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (D G : Matrix (Fin d) (Fin N) ℝ) (ε : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin d)) (α : EuclideanSpace ℝ (Fin N)) :
    IsMinOn (type2Model f D G ε 0 x) Set.univ α ↔
      (Gᵀ * G).toEuclideanLin α = -(Gᵀ.toEuclideanLin (gradient f x)) := by
  have hfun : ∀ β, type2Model f D G ε 0 x β = ‖gradient f x + G.toEuclideanLin β‖ := fun β ↦ by
    rw [type2Model_def, zero_div, zero_mul, add_zero]
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
    hfun]
  constructor
  · intro hmin
    have hinner : ∀ v : EuclideanSpace ℝ (Fin N),
        ⟪gradient f x + G.toEuclideanLin α, G.toEuclideanLin v⟫_ℝ = 0 := by
      intro v
      have hquad : ∀ t : ℝ, 0 ≤ 2 * t * ⟪gradient f x + G.toEuclideanLin α, G.toEuclideanLin v⟫_ℝ +
          t ^ 2 * ‖G.toEuclideanLin v‖ ^ 2 := fun t ↦ by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) (hmin (α + t • v)) 2
        have hlin : gradient f x + G.toEuclideanLin (α + t • v) =
            (gradient f x + G.toEuclideanLin α) + t • G.toEuclideanLin v := by
          rw [map_add, map_smul]; abel
        have hexp : ‖(gradient f x + G.toEuclideanLin α) + t • G.toEuclideanLin v‖ ^ 2 =
            ‖gradient f x + G.toEuclideanLin α‖ ^ 2 +
              2 * t * ⟪gradient f x + G.toEuclideanLin α, G.toEuclideanLin v⟫_ℝ +
              t ^ 2 * ‖G.toEuclideanLin v‖ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            real_inner_smul_right]; ring
        rw [hlin, hexp] at hsq; linarith
      by_contra hne
      set c := ⟪gradient f x + G.toEuclideanLin α, G.toEuclideanLin v⟫_ℝ
      rcases eq_or_ne ‖G.toEuclideanLin v‖ 0 with hv0 | hv0
      · rcases lt_trichotomy c 0 with hc | hc0 | hc
        · have h1 := hquad 1; rw [hv0] at h1; linarith
        · exact hne hc0
        · have h1 := hquad (-1); rw [hv0] at h1; linarith
      · set t := -c / ‖G.toEuclideanLin v‖ ^ 2
        have hvpos : 0 < ‖G.toEuclideanLin v‖ ^ 2 :=
          sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0))
        have ht := hquad t
        have halg : 2 * t * c + t ^ 2 * ‖G.toEuclideanLin v‖ ^ 2 =
            -(c ^ 2 / ‖G.toEuclideanLin v‖ ^ 2) := by dsimp [t]; field_simp [hvpos.ne']; ring
        rw [halg] at ht
        linarith [div_pos (sq_pos_of_ne_zero hne) hvpos]
    have hzero : Gᵀ.toEuclideanLin (gradient f x + G.toEuclideanLin α) = 0 := by
      refine ext_inner_right ℝ fun v ↦ ?_
      have hadj : ⟪Gᵀ.toEuclideanLin (gradient f x + G.toEuclideanLin α), v⟫_ℝ =
          ⟪gradient f x + G.toEuclideanLin α, G.toEuclideanLin v⟫_ℝ := by
        simpa only [Matrix.transpose_transpose] using
          inner_toEuclideanLin_left Gᵀ (gradient f x + G.toEuclideanLin α) v
      rw [hadj, inner_zero_left]; exact hinner v
    rwa [map_add, toEuclideanLin_mul_apply, add_eq_zero_iff_eq_neg'] at hzero
  · intro heq β
    have hsub : Gᵀ.toEuclideanLin (gradient f x + G.toEuclideanLin α) = 0 := by
      rw [map_add, toEuclideanLin_mul_apply, heq, add_neg_cancel]
    have horth : ⟪gradient f x + G.toEuclideanLin α, G.toEuclideanLin (β - α)⟫_ℝ = 0 := by
      rw [real_inner_comm, inner_toEuclideanLin_left G (β - α), hsub, inner_zero_right]
    have hdecomp : gradient f x + G.toEuclideanLin β =
        (gradient f x + G.toEuclideanLin α) + G.toEuclideanLin (β - α) := by rw [map_sub]; abel
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hdecomp, norm_add_sq_real (gradient f x + G.toEuclideanLin α), horth]
    linarith [sq_nonneg ‖G.toEuclideanLin (β - α)‖]

private lemma broyden_step_of_linear_eq {d N : ℕ}
    (D G B : Matrix (Fin d) (Fin N) ℝ) {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUnit A)
    (x v : EuclideanSpace ℝ (Fin d)) {α : EuclideanSpace ℝ (Fin N)}
    (hα : A.toEuclideanLin α = -(Bᵀ.toEuclideanLin v)) (h : ℝ) :
    x + D.toEuclideanLin α = x - (D * A⁻¹ * Bᵀ).toEuclideanLin v ∧
    x - h • v + (D - h • G).toEuclideanLin α =
      x - (D * A⁻¹ * Bᵀ +
        h • ((1 : Matrix (Fin d) (Fin d) ℝ) - G * A⁻¹ * Bᵀ)).toEuclideanLin v := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hα_eq : α = -(A⁻¹ * Bᵀ).toEuclideanLin v := by
    have happ := congrArg A⁻¹.toEuclideanLin hα
    rwa [toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul A hAdet, toEuclideanLin_one_apply,
      map_neg, toEuclideanLin_mul_apply] at happ
  have hDα : D.toEuclideanLin α = -((D * A⁻¹ * Bᵀ).toEuclideanLin v) := by
    rw [hα_eq, map_neg, toEuclideanLin_mul_apply, Matrix.mul_assoc D]
  have hGα : G.toEuclideanLin α = -((G * A⁻¹ * Bᵀ).toEuclideanLin v) := by
    rw [hα_eq, map_neg, toEuclideanLin_mul_apply, Matrix.mul_assoc G]
  refine ⟨by rw [hDα, sub_eq_add_neg], ?_⟩
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hDα, hGα, map_add, map_smul,
    map_sub, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    toEuclideanLin_one_apply]
  module

/-- Equivalence between the pseudoinverse Broyden Type I formula `\eqref{eq:broyden_type_1}` and
`(Dᵀ * G)⁻¹ * Dᵀ` (`link_existing_methods.tex:128, 142`). -/
theorem broyden_type1_pseudoInvLeft_eq {d N : ℕ} {D G : Matrix (Fin d) (Fin N) ℝ}
    (hDD : IsUnit (Dᵀ * D)) (hDG : IsUnit (Dᵀ * G)) (h : ℝ) :
    D * (pseudoInvLeft D * G)⁻¹ * pseudoInvLeft D +
        h • ((1 : Matrix (Fin d) (Fin d) ℝ) - G * (pseudoInvLeft D * G)⁻¹ * pseudoInvLeft D) =
      D * (Dᵀ * G)⁻¹ * Dᵀ +
        h • ((1 : Matrix (Fin d) (Fin d) ℝ) - G * (Dᵀ * G)⁻¹ * Dᵀ) := by
  have hDDdet : IsUnit (Dᵀ * D).det := (Matrix.isUnit_iff_isUnit_det _).mp hDD
  have hDGdet : IsUnit (Dᵀ * G).det := (Matrix.isUnit_iff_isUnit_det _).mp hDG
  have hXdet : IsUnit (pseudoInvLeft D * G).det := by
    rw [pseudoInvLeft_def, Matrix.mul_assoc]
    exact (Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.isUnit_nonsing_inv_iff.mpr hDD).mul hDG)
  have hprod : (pseudoInvLeft D * G) * ((Dᵀ * G)⁻¹ * (Dᵀ * D)) = 1 := by
    calc
      (pseudoInvLeft D * G) * ((Dᵀ * G)⁻¹ * (Dᵀ * D))
          = (Dᵀ * D)⁻¹ * ((Dᵀ * G) * (Dᵀ * G)⁻¹) * (Dᵀ * D) := by
            rw [pseudoInvLeft_def]; simp only [Matrix.mul_assoc]
      _ = (Dᵀ * D)⁻¹ * (Dᵀ * D) := by rw [Matrix.mul_nonsing_inv _ hDGdet, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul _ hDDdet
  have hXinv : (pseudoInvLeft D * G)⁻¹ = (Dᵀ * G)⁻¹ * (Dᵀ * D) := by
    calc
      (pseudoInvLeft D * G)⁻¹
          = (pseudoInvLeft D * G)⁻¹ * ((pseudoInvLeft D * G) * ((Dᵀ * G)⁻¹ * (Dᵀ * D))) := by
            rw [hprod, Matrix.mul_one]
      _ = (Dᵀ * G)⁻¹ * (Dᵀ * D) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hXdet, Matrix.one_mul]
  have hcore : (pseudoInvLeft D * G)⁻¹ * pseudoInvLeft D = (Dᵀ * G)⁻¹ * Dᵀ := by
    rw [hXinv, pseudoInvLeft_def, Matrix.mul_assoc, ← Matrix.mul_assoc (Dᵀ * D),
      Matrix.mul_nonsing_inv _ hDDdet, Matrix.one_mul]
  rw [Matrix.mul_assoc D, Matrix.mul_assoc G, hcore, ← Matrix.mul_assoc D, ← Matrix.mul_assoc G]

/-- **Broyden Type I / Anderson Type I link** (`\eqref{eq:broyden_type_1}`, `sec:link`):
when `Dᵀ * G` is invertible and `(Dᵀ * G) α = -Dᵀ (∇f x)` (the `M = 0` stationarity condition of
`type1Model`), `x + D α` equals the Broyden Type I step `x - (D * (Dᵀ * G)⁻¹ * Dᵀ) (∇f x)`
(`B₀⁻¹ = 0`), and with mixing step `h : ℝ`, `x - h • ∇f x + (D - h • G) α` equals the Broyden
Type I step with `B₀⁻¹ = h • 1`. -/
theorem type1_quad_eq_broyden {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {D G : Matrix (Fin d) (Fin N) ℝ} (hDG : IsUnit (Dᵀ * G))
    (x : EuclideanSpace ℝ (Fin d)) {α : EuclideanSpace ℝ (Fin N)}
    (hα : (Dᵀ * G).toEuclideanLin α = -(Dᵀ.toEuclideanLin (gradient f x))) (h : ℝ) :
    x + D.toEuclideanLin α =
      x - (D * (Dᵀ * G)⁻¹ * Dᵀ).toEuclideanLin (gradient f x) ∧
    x - h • gradient f x + (D - h • G).toEuclideanLin α =
      x - (D * (Dᵀ * G)⁻¹ * Dᵀ +
        h • ((1 : Matrix (Fin d) (Fin d) ℝ) - G * (Dᵀ * G)⁻¹ * Dᵀ)).toEuclideanLin
        (gradient f x) :=
  broyden_step_of_linear_eq D G D hDG x (gradient f x) hα h

/-- **Broyden Type II / Anderson Type II link** (`\eqref{eq:broyden_type_2}`, `sec:link`):
when `Gᵀ * G` is invertible and `(Gᵀ * G) α = -Gᵀ (∇f x)` (the `M = 0` minimality condition of
`type2Model`), `x + D α` equals the Broyden Type II step `x - (D * (Gᵀ * G)⁻¹ * Gᵀ) (∇f x)`
(`H₀ = 0`), and with mixing step `h : ℝ`, `x - h • ∇f x + (D - h • G) α` equals the Broyden
Type II step with `H₀ = h • 1`. -/
theorem type2_quad_eq_broyden {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {D G : Matrix (Fin d) (Fin N) ℝ} (hGG : IsUnit (Gᵀ * G))
    (x : EuclideanSpace ℝ (Fin d)) {α : EuclideanSpace ℝ (Fin N)}
    (hα : (Gᵀ * G).toEuclideanLin α = -(Gᵀ.toEuclideanLin (gradient f x))) (h : ℝ) :
    x + D.toEuclideanLin α =
      x - (D * (Gᵀ * G)⁻¹ * Gᵀ).toEuclideanLin (gradient f x) ∧
    x - h • gradient f x + (D - h • G).toEuclideanLin α =
      x - (D * (Gᵀ * G)⁻¹ * Gᵀ +
        h • ((1 : Matrix (Fin d) (Fin d) ℝ) - G * (Gᵀ * G)⁻¹ * Gᵀ)).toEuclideanLin
        (gradient f x) :=
  broyden_step_of_linear_eq D G G hGG x (gradient f x) hα h

end QuadraticAndLinks

section MultisecantAndWoodbury

/-- Multisecant Hessian approximation `B_t = G D_† + B₀ (1 - D D_†)`
(`\label{eq:multisecant_qn_formula}`, `link_existing_methods.tex:84`). -/
def multisecantHessian {d N : ℕ} (D G : Matrix (Fin d) (Fin N) ℝ)
    (B₀ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  G * pseudoInvLeft D + B₀ * (1 - gramProj D)

/-- Definitional unfolding of `multisecantHessian`. -/
theorem multisecantHessian_def {d N : ℕ} (D G : Matrix (Fin d) (Fin N) ℝ)
    (B₀ : Matrix (Fin d) (Fin d) ℝ) :
    multisecantHessian D G B₀ = G * pseudoInvLeft D + B₀ * (1 - gramProj D) := rfl

/-- Multisecant inverse Hessian approximation `H_t = D G_† + H₀ (1 - G G_†)` with respect to
a generalized left pseudoinverse `G_†` (`\label{eq:multisecant_qn_formula}`,
`link_existing_methods.tex:84`). -/
def multisecantInvHessian {d N : ℕ} (D G : Matrix (Fin d) (Fin N) ℝ)
    (G_dag : Matrix (Fin N) (Fin d) ℝ) (H₀ : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  D * G_dag + H₀ * (1 - G * G_dag)

/-- Definitional unfolding of `multisecantInvHessian`. -/
theorem multisecantInvHessian_def {d N : ℕ} (D G : Matrix (Fin d) (Fin N) ℝ)
    (G_dag : Matrix (Fin N) (Fin d) ℝ) (H₀ : Matrix (Fin d) (Fin d) ℝ) :
    multisecantInvHessian D G G_dag H₀ = D * G_dag + H₀ * (1 - G * G_dag) := rfl

/-- Multisecant secant equation `B_t D = G` (`link_existing_methods.tex:78`) whenever `Dᵀ * D`
is invertible. -/
theorem multisecantHessian_mul_dir {d N : ℕ} {D G : Matrix (Fin d) (Fin N) ℝ}
    (hD : IsUnit (Dᵀ * D)) (B₀ : Matrix (Fin d) (Fin d) ℝ) :
    multisecantHessian D G B₀ * D = G := by
  rw [multisecantHessian_def, Matrix.add_mul, Matrix.mul_assoc G, pseudoInvLeft_mul_self hD,
    Matrix.mul_one, Matrix.mul_assoc B₀, one_sub_gramProj_mul_right hD, Matrix.mul_zero, add_zero]

/-- Inverse multisecant secant equation `H_t G = D` (`link_existing_methods.tex:78`) whenever
`G_dag * G = 1`. -/
theorem multisecantInvHessian_mul_gradDiff {d N : ℕ} (D : Matrix (Fin d) (Fin N) ℝ)
    {G : Matrix (Fin d) (Fin N) ℝ} {G_dag : Matrix (Fin N) (Fin d) ℝ}
    (hG : G_dag * G = 1) (H₀ : Matrix (Fin d) (Fin d) ℝ) :
    multisecantInvHessian D G G_dag H₀ * G = D := by
  rw [multisecantInvHessian_def, Matrix.add_mul, Matrix.mul_assoc D, hG, Matrix.mul_one,
    Matrix.mul_assoc H₀, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc G, hG, Matrix.mul_one,
    sub_self, Matrix.mul_zero, add_zero]

/-- Woodbury-induced left pseudoinverse `(D_† B₀⁻¹ G)⁻¹ D_† B₀⁻¹`
(`link_existing_methods.tex:97`). -/
def woodburyPseudoInv {d N : ℕ} (D_dag : Matrix (Fin N) (Fin d) ℝ)
    (B₀inv : Matrix (Fin d) (Fin d) ℝ) (G : Matrix (Fin d) (Fin N) ℝ) :
    Matrix (Fin N) (Fin d) ℝ :=
  (D_dag * B₀inv * G)⁻¹ * (D_dag * B₀inv)

/-- Definitional unfolding of `woodburyPseudoInv`. -/
theorem woodburyPseudoInv_def {d N : ℕ} (D_dag : Matrix (Fin N) (Fin d) ℝ)
    (B₀inv : Matrix (Fin d) (Fin d) ℝ) (G : Matrix (Fin d) (Fin N) ℝ) :
    woodburyPseudoInv D_dag B₀inv G = (D_dag * B₀inv * G)⁻¹ * (D_dag * B₀inv) := rfl

/-- `woodburyPseudoInv D_dag B₀inv G` is a left inverse of `G` whenever `D_dag * B₀inv * G`
is invertible. -/
theorem woodburyPseudoInv_mul_gradDiff {d N : ℕ} (D_dag : Matrix (Fin N) (Fin d) ℝ)
    (B₀inv : Matrix (Fin d) (Fin d) ℝ) {G : Matrix (Fin d) (Fin N) ℝ}
    (hA : IsUnit (D_dag * B₀inv * G)) :
    woodburyPseudoInv D_dag B₀inv G * G = 1 := by
  have hAdet : IsUnit (D_dag * B₀inv * G).det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  rw [woodburyPseudoInv_def, Matrix.mul_assoc _ (D_dag * B₀inv) G,
    Matrix.nonsing_inv_mul _ hAdet]

/-- When `B₀⁻¹ = c • 1` (`c ≠ 0`) and `D_† * G` is invertible,
`woodburyPseudoInv (pseudoInvLeft D) (c • 1) G` equals `(D_† * G)⁻¹ * D_†`, matching
`\eqref{eq:broyden_type_1}` (`link_existing_methods.tex:125, 128`). -/
theorem woodburyPseudoInv_smul_one {d N : ℕ} {D G : Matrix (Fin d) (Fin N) ℝ}
    (hDG : IsUnit (pseudoInvLeft D * G)) {c : ℝ} (hc : c ≠ 0) :
    woodburyPseudoInv (pseudoInvLeft D) (c • (1 : Matrix (Fin d) (Fin d) ℝ)) G =
      (pseudoInvLeft D * G)⁻¹ * pseudoInvLeft D := by
  have hdet : IsUnit (pseudoInvLeft D * G).det := (Matrix.isUnit_iff_isUnit_det _).mp hDG
  have hprod : pseudoInvLeft D * (c • (1 : Matrix (Fin d) (Fin d) ℝ)) * G =
      c • (pseudoInvLeft D * G) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hinv : (c • (pseudoInvLeft D * G))⁻¹ = c⁻¹ • (pseudoInvLeft D * G)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ hdet]
  rw [woodburyPseudoInv_def, hprod, hinv, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **Woodbury inverse identity for multisecant updates** (`link_existing_methods.tex:92, 97`):
with `H₀ = B₀⁻¹` and `G_† = woodburyPseudoInv (pseudoInvLeft D) B₀⁻¹ G`, the product
`B_t * H_t` equals `1`. -/
theorem multisecantHessian_mul_woodbury {d N : ℕ} {D G : Matrix (Fin d) (Fin N) ℝ}
    {B₀ : Matrix (Fin d) (Fin d) ℝ} (hB₀ : IsUnit B₀) (hD : IsUnit (Dᵀ * D))
    (hA : IsUnit (pseudoInvLeft D * B₀⁻¹ * G)) :
    multisecantHessian D G B₀ *
        multisecantInvHessian D G (woodburyPseudoInv (pseudoInvLeft D) B₀⁻¹ G) B₀⁻¹ = 1 := by
  set D_dag := pseudoInvLeft D
  set G_dag := woodburyPseudoInv D_dag B₀⁻¹ G
  have hBdet : IsUnit B₀.det := (Matrix.isUnit_iff_isUnit_det B₀).mp hB₀
  have hAdet : IsUnit (D_dag * B₀⁻¹ * G).det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hBBinv : B₀ * B₀⁻¹ = 1 := Matrix.mul_nonsing_inv B₀ hBdet
  have hDD : D_dag * D = 1 := pseudoInvLeft_mul_self hD
  have hresD : (1 - gramProj D) * D = 0 := one_sub_gramProj_mul_right hD
  have hAG : (D_dag * B₀⁻¹ * G) * G_dag = D_dag * B₀⁻¹ := by
    rw [show G_dag = woodburyPseudoInv D_dag B₀⁻¹ G from rfl, woodburyPseudoInv_def,
      ← Matrix.mul_assoc (D_dag * B₀⁻¹ * G), Matrix.mul_nonsing_inv _ hAdet, Matrix.one_mul]
  have htail : (G - B₀ * D) * (D_dag * B₀⁻¹) * (1 - G * G_dag) = 0 := by
    calc (G - B₀ * D) * (D_dag * B₀⁻¹) * (1 - G * G_dag)
        = (G - B₀ * D) * (D_dag * B₀⁻¹ - (D_dag * B₀⁻¹ * G) * G_dag) := by
          rw [Matrix.mul_assoc (G - B₀ * D), Matrix.mul_sub (D_dag * B₀⁻¹), Matrix.mul_one,
            ← Matrix.mul_assoc (D_dag * B₀⁻¹) G G_dag]
      _ = (G - B₀ * D) * (0 : Matrix (Fin N) (Fin d) ℝ) := by rw [hAG, sub_self]
      _ = 0 := Matrix.mul_zero _
  have hgram : gramProj D = D * D_dag := gramProj_eq_mul_pseudoInvLeft D
  have hmid : G * D_dag * B₀⁻¹ + B₀ * (1 - gramProj D) * B₀⁻¹ =
      1 + (G - B₀ * D) * (D_dag * B₀⁻¹) := by
    rw [hgram, Matrix.mul_sub B₀, Matrix.mul_one, Matrix.sub_mul _ _ B₀⁻¹, hBBinv,
      Matrix.sub_mul G (B₀ * D)]
    simp only [Matrix.mul_assoc]
    abel
  calc
    multisecantHessian D G B₀ * multisecantInvHessian D G G_dag B₀⁻¹
        = G * (D_dag * D) * G_dag + G * D_dag * B₀⁻¹ * (1 - G * G_dag) +
            B₀ * ((1 - gramProj D) * D) * G_dag +
            B₀ * (1 - gramProj D) * B₀⁻¹ * (1 - G * G_dag) := by
          rw [multisecantHessian_def, multisecantInvHessian_def]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
          abel
    _ = G * G_dag + (G * D_dag * B₀⁻¹ + B₀ * (1 - gramProj D) * B₀⁻¹) * (1 - G * G_dag) := by
          rw [hDD, Matrix.mul_one, hresD, Matrix.mul_zero, Matrix.zero_mul, add_zero,
            Matrix.add_mul, add_assoc]
    _ = G * G_dag + (1 + (G - B₀ * D) * (D_dag * B₀⁻¹)) * (1 - G * G_dag) := by
          rw [hmid]
    _ = G * G_dag + (1 - G * G_dag) + (G - B₀ * D) * (D_dag * B₀⁻¹) * (1 - G * G_dag) := by
          rw [Matrix.add_mul, Matrix.one_mul, add_assoc]
    _ = 1 := by rw [add_sub_cancel, htail, add_zero]

/-- Two-sided Woodbury inverse identity (`H_t * B_t = 1`, `link_existing_methods.tex:92, 97`). -/
theorem woodbury_mul_multisecantHessian {d N : ℕ} {D G : Matrix (Fin d) (Fin N) ℝ}
    {B₀ : Matrix (Fin d) (Fin d) ℝ} (hB₀ : IsUnit B₀) (hD : IsUnit (Dᵀ * D))
    (hA : IsUnit (pseudoInvLeft D * B₀⁻¹ * G)) :
    multisecantInvHessian D G (woodburyPseudoInv (pseudoInvLeft D) B₀⁻¹ G) B₀⁻¹ *
        multisecantHessian D G B₀ = 1 :=
  mul_eq_one_comm.mp (multisecantHessian_mul_woodbury hB₀ hD hA)

end MultisecantAndWoodbury

end Papers.arxiv_2305_19179
