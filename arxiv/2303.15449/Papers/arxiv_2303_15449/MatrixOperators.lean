module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Edelman, Ekin Akyurek, Yuyang Wang,
   "Backpropagation through Back Substitution with a Backslash", arXiv:2303.15449 (v2),
   https://arxiv.org/abs/2303.15449. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Matrix.Frobenius
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Linear Operators on Matrix Spaces

This module formalizes the linear-operator calculus on finite-dimensional real matrix spaces
equipped with the Frobenius inner product `⟪X, Y⟫_ℝ = (Xᵀ * Y).trace` from Section 4 of
Edelman, Akyürek, and Wang, *Backpropagation through Back Substitution with a Backslash*
(`arXiv:2303.15449v2`), under standard Lean axioms.

## Main Definitions

* `Papers.arxiv_2303_15449.leftMulOp` — left multiplication `X ↦ B * X`.
* `Papers.arxiv_2303_15449.rightMulOp` — right multiplication `X ↦ X * A`.
* `Papers.arxiv_2303_15449.kroneckerOp` — the Kronecker operator `X ↦ B * X * Aᵀ`.
* `Papers.arxiv_2303_15449.hadamardOp` — entrywise Hadamard multiplication `X ↦ M ⊙ X`.
* `Papers.arxiv_2303_15449.transposeDotOp` — the transpose-dot functional
  `X ↦ (Gᵀ * X).trace = ⟪G, X⟫_ℝ`, defined via `Matrix.frobeniusTraceFunctional`.
* `Papers.arxiv_2303_15449.frobeniusAdjoint` — the Frobenius Hilbert-space adjoint
  `Lᵀ : Matrix p q ℝ →L[ℝ] Matrix m n ℝ` with respect to `Matrix.frobeniusInnerProductSpace`.

## Main Results

* Real Frobenius inner-product trace and Hadamard-norm identities on
  `Matrix.frobeniusInnerProductSpace` (`frobenius_inner_eq_trace`, `frobenius_norm_hadamard_le`).
* Dense matrix representations under column-stacking vectorization `Matrix.vec` for all five
  operators (`vec_kroneckerOp`, `vec_leftMulOp`, `vec_rightMulOp`, `vec_hadamardOp`, and
  `transposeDotOp_eq_vec_dotProduct`).
* Explicit Frobenius operator adjoints (`adjoint_leftMulOp`, `adjoint_rightMulOp`,
  `adjoint_hadamardOp`, and `adjoint_kroneckerOp`).
* The transpose-dot reversal identity `transposeDotOp_adjoint_eq_comp`:
  `transposeDotOp (frobeniusAdjoint L G) = (transposeDotOp G).comp L` for every continuous linear
  operator `L` between real matrix spaces, together with specializations for each matrix operator
  and the equivalence `hasGradientAt_iff_hasFDerivAt_transposeDotOp` with Mathlib's
  `HasGradientAt`.
-/

public section

namespace Papers.arxiv_2303_15449

open scoped Matrix Matrix.Norms.Frobenius Kronecker InnerProductSpace

section FrobeniusInner

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Trace formula for the real Frobenius inner product: `⟪A, B⟫_ℝ = (Aᵀ * B).trace`. -/
theorem frobenius_inner_eq_trace (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

/-- The Frobenius norm is submultiplicative with respect to the Hadamard (entrywise) product. -/
theorem frobenius_norm_hadamard_le (M X : Matrix m n ℝ) : ‖M ⊙ X‖ ≤ ‖M‖ * ‖X‖ := by
  have hnormSq (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j * A i j := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  have hsq : ‖M ⊙ X‖ ^ 2 ≤ (‖M‖ * ‖X‖) ^ 2 := by
    rw [mul_pow, hnormSq, hnormSq, hnormSq]
    have hsum :
        ∑ i : m, ∑ j : n, (M ⊙ X) i j * (M ⊙ X) i j ≤
          ∑ i : m, ∑ j : n, (M i j * M i j) * (∑ i' : m, ∑ j' : n, X i' j' * X i' j') := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have hterm : X i j * X i j ≤ ∑ i' : m, ∑ j' : n, X i' j' * X i' j' :=
        (Finset.single_le_sum (fun j' _ ↦ mul_self_nonneg (X i j')) (Finset.mem_univ j)).trans
          (Finset.single_le_sum
            (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ mul_self_nonneg (X i' j'))
            (Finset.mem_univ i))
      rw [show (M ⊙ X) i j * (M ⊙ X) i j = (M i j * M i j) * (X i j * X i j) by
        simp only [Matrix.hadamard_apply]; ring]
      exact mul_le_mul_of_nonneg_left hterm (mul_self_nonneg (M i j))
    simpa only [Finset.sum_mul] using hsum
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

end FrobeniusInner

section Definitions

variable {m n m₁ n₁ m₂ p q : Type*}
variable [Fintype m] [Fintype n] [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype p] [Fintype q]

private def leftMulLM (B : Matrix m₁ m ℝ) : Matrix m n ℝ →ₗ[ℝ] Matrix m₁ n ℝ where
  toFun X := B * X
  map_add' X Y := Matrix.mul_add B X Y
  map_smul' c X := by simp only [RingHom.id_apply, Matrix.mul_smul]

/-- Left multiplication by `B` as a continuous linear map under the Frobenius norm. -/
noncomputable def _root_.Matrix.frobeniusMulCLM {m n m₁ : Type*}
    [Fintype m] [Fintype n] [Fintype m₁] (B : Matrix m₁ m ℝ) :
    Matrix m n ℝ →L[ℝ] Matrix m₁ n ℝ :=
  (leftMulLM (n := n) B).mkContinuous ‖B‖ fun X ↦ Matrix.frobenius_norm_mul B X

private def frobeniusTraceLM (G : Matrix m n ℝ) : Matrix m n ℝ →ₗ[ℝ] ℝ where
  toFun X := (Gᵀ * X).trace
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.trace_add]
  map_smul' c X := by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.trace_smul]

/-- The Frobenius trace functional `X ↦ (Gᵀ * X).trace` as a continuous linear functional. -/
noncomputable def _root_.Matrix.frobeniusTraceFunctional {m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix m n ℝ) : StrongDual ℝ (Matrix m n ℝ) :=
  (frobeniusTraceLM G).mkContinuous ‖G‖ fun X ↦ by
    change ‖(Gᵀ * X).trace‖ ≤ ‖G‖ * ‖X‖
    have h : (Gᵀ * X).trace = ⟪G, X⟫_ℝ := (frobenius_inner_eq_trace G X).symm
    rw [h]
    exact abs_real_inner_le_norm G X

private theorem _root_.Matrix.frobeniusTraceFunctional_apply_eq_sum {m n : Type*}
    [Fintype m] [Fintype n] (G X : Matrix m n ℝ) :
    Matrix.frobeniusTraceFunctional G X = ∑ i : m, ∑ j : n, G i j * X i j := by
  change (Gᵀ * X).trace = _
  rw [← frobenius_inner_eq_trace, Matrix.frobenius_real_inner_eq_sum_mul]

/-- Left matrix multiplication as a continuous linear operator `X ↦ B * X`. -/
noncomputable def leftMulOp (B : Matrix m₁ m ℝ) : Matrix m n ℝ →L[ℝ] Matrix m₁ n ℝ :=
  Matrix.frobeniusMulCLM B

/-- Definitional expansion of `leftMulOp`. -/
theorem leftMulOp_def (B : Matrix m₁ m ℝ) :
    leftMulOp (n := n) B = Matrix.frobeniusMulCLM B := by rfl

/-- Evaluation of `leftMulOp B` at a matrix `X`. -/
@[simp] theorem leftMulOp_apply (B : Matrix m₁ m ℝ) (X : Matrix m n ℝ) :
    leftMulOp B X = B * X := by rfl

private def rightMulLM (A : Matrix n n₁ ℝ) : Matrix m n ℝ →ₗ[ℝ] Matrix m n₁ ℝ where
  toFun X := X * A
  map_add' X Y := Matrix.add_mul X Y A
  map_smul' c X := by simp only [RingHom.id_apply, Matrix.smul_mul]

/-- Right matrix multiplication as a continuous linear operator `X ↦ X * A`. -/
noncomputable def rightMulOp (A : Matrix n n₁ ℝ) : Matrix m n ℝ →L[ℝ] Matrix m n₁ ℝ :=
  (rightMulLM (m := m) A).mkContinuous ‖A‖ fun X ↦ by
    simpa only [rightMulLM, LinearMap.coe_mk, AddHom.coe_mk, mul_comm ‖A‖ ‖X‖] using
      Matrix.frobenius_norm_mul X A

/-- Definitional characterization of `rightMulOp` as the continuous linear map `X ↦ X * A`. -/
theorem rightMulOp_def (A : Matrix n n₁ ℝ) :
    (rightMulOp (m := m) A : Matrix m n ℝ → Matrix m n₁ ℝ) = fun X ↦ X * A := by rfl

/-- Evaluation of `rightMulOp A` at a matrix `X`. -/
@[simp] theorem rightMulOp_apply (A : Matrix n n₁ ℝ) (X : Matrix m n ℝ) :
    rightMulOp A X = X * A := by rfl

/-- The Kronecker operator on real matrices sending `X ↦ B * X * Aᵀ`. -/
noncomputable def kroneckerOp (A : Matrix n₁ n ℝ) (B : Matrix m₁ m ℝ) :
    Matrix m n ℝ →L[ℝ] Matrix m₁ n₁ ℝ :=
  (rightMulOp Aᵀ).comp (leftMulOp B)

/-- Definitional expansion of `kroneckerOp` as `rightMulOp Aᵀ ∘L leftMulOp B`. -/
theorem kroneckerOp_def (A : Matrix n₁ n ℝ) (B : Matrix m₁ m ℝ) :
    kroneckerOp A B = (rightMulOp Aᵀ).comp (leftMulOp B) := by rfl

/-- Evaluation of the Kronecker operator `kroneckerOp A B` at a matrix `X`. -/
@[simp] theorem kroneckerOp_apply (A : Matrix n₁ n ℝ) (B : Matrix m₁ m ℝ) (X : Matrix m n ℝ) :
    kroneckerOp A B X = B * X * Aᵀ := by rfl

private def hadamardLM (M : Matrix m n ℝ) : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ where
  toFun X := M ⊙ X
  map_add' X Y := Matrix.hadamard_add M X Y
  map_smul' c X := by simp only [RingHom.id_apply, Matrix.hadamard_smul]

/-- Entrywise Hadamard multiplication as a continuous linear operator `X ↦ M ⊙ X`. -/
noncomputable def hadamardOp (M : Matrix m n ℝ) : Matrix m n ℝ →L[ℝ] Matrix m n ℝ :=
  (hadamardLM M).mkContinuous ‖M‖ fun X ↦ frobenius_norm_hadamard_le M X

/-- Definitional characterization of `hadamardOp` as the continuous linear map `X ↦ M ⊙ X`. -/
theorem hadamardOp_def (M : Matrix m n ℝ) :
    (hadamardOp M : Matrix m n ℝ → Matrix m n ℝ) = fun X ↦ M ⊙ X := by rfl

/-- Evaluation of `hadamardOp M` at a matrix `X`. -/
@[simp] theorem hadamardOp_apply (M X : Matrix m n ℝ) : hadamardOp M X = M ⊙ X := by rfl

/-- The transpose-dot linear functional `X ↦ (Gᵀ * X).trace` on real matrices, reusing the
canonical Frobenius Riesz functional `Matrix.frobeniusTraceFunctional`. -/
noncomputable def transposeDotOp (G : Matrix m n ℝ) : StrongDual ℝ (Matrix m n ℝ) :=
  Matrix.frobeniusTraceFunctional G

/-- Definitional equality identifying `transposeDotOp` with `Matrix.frobeniusTraceFunctional`. -/
theorem transposeDotOp_def (G : Matrix m n ℝ) :
    transposeDotOp G = Matrix.frobeniusTraceFunctional G := by rfl

/-- Evaluation of `transposeDotOp G` at `X` as the trace `(Gᵀ * X).trace`. -/
@[simp] theorem transposeDotOp_apply (G X : Matrix m n ℝ) :
    transposeDotOp G X = (Gᵀ * X).trace := by rfl

/-- Evaluation of `transposeDotOp G` as the double sum of entrywise products. -/
theorem transposeDotOp_apply_eq_sum (G X : Matrix m n ℝ) :
    transposeDotOp G X = ∑ i : m, ∑ j : n, G i j * X i j :=
  Matrix.frobeniusTraceFunctional_apply_eq_sum G X

/-- Evaluation of `transposeDotOp G` as the real Frobenius inner product `⟪G, X⟫_ℝ`. -/
theorem transposeDotOp_apply_eq_inner (G X : Matrix m n ℝ) :
    transposeDotOp G X = ⟪G, X⟫_ℝ := by
  rw [transposeDotOp_apply_eq_sum, Matrix.frobenius_real_inner_eq_sum_mul]

/-- Pointwise agreement between `transposeDotOp G` and the Hilbert-space Riesz dual
`InnerProductSpace.toDual ℝ (Matrix m n ℝ) G`. -/
theorem transposeDotOp_apply_eq_toDual (G X : Matrix m n ℝ) :
    transposeDotOp G X = InnerProductSpace.toDual ℝ (Matrix m n ℝ) G X := by
  rw [transposeDotOp_apply_eq_inner, InnerProductSpace.toDual_apply_apply]

/-- The map `G ↦ transposeDotOp G` is injective. -/
theorem transposeDotOp_injective : Function.Injective (transposeDotOp (m := m) (n := n)) := by
  intro G₁ G₂ h
  refine ext_inner_right ℝ fun X ↦ ?_
  rw [← transposeDotOp_apply_eq_inner, ← transposeDotOp_apply_eq_inner, h]

/-- Two transpose-dot functionals coincide if and only if their underlying matrices are equal. -/
@[simp] theorem transposeDotOp_inj {G₁ G₂ : Matrix m n ℝ} :
    transposeDotOp G₁ = transposeDotOp G₂ ↔ G₁ = G₂ :=
  transposeDotOp_injective.eq_iff

/-- The transpose-dot functional of the zero matrix is zero. -/
@[simp] theorem transposeDotOp_zero : transposeDotOp (0 : Matrix m n ℝ) = 0 := by ext X; simp

/-- The transpose-dot functional is additive in its defining matrix. -/
theorem transposeDotOp_add (G₁ G₂ : Matrix m n ℝ) :
    transposeDotOp (G₁ + G₂) = transposeDotOp G₁ + transposeDotOp G₂ := by
  ext X; simp [Matrix.add_mul, Matrix.trace_add]

/-- The transpose-dot functional is homogeneous in its defining matrix. -/
theorem transposeDotOp_smul (c : ℝ) (G : Matrix m n ℝ) :
    transposeDotOp (c • G) = c • transposeDotOp G := by
  ext X; simp [Matrix.smul_mul, Matrix.trace_smul]

end Definitions

section Algebra

variable {m n m₁ n₁ m₂ p q : Type*}
variable [Fintype m] [Fintype n] [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype p] [Fintype q]

/-- Composition of two Kronecker operators satisfies the mixed-product identity. -/
theorem kroneckerOp_comp_kroneckerOp (A₂ : Matrix q n₁ ℝ) (B₂ : Matrix p m₁ ℝ)
    (A₁ : Matrix n₁ n ℝ) (B₁ : Matrix m₁ m ℝ) :
    (kroneckerOp A₂ B₂).comp (kroneckerOp A₁ B₁) = kroneckerOp (A₂ * A₁) (B₂ * B₁) := by
  ext X i j; simp [Matrix.mul_assoc, Matrix.transpose_mul]

/-- Left multiplication is a special case of the Kronecker operator with identity on the right. -/
theorem leftMulOp_eq_kroneckerOp [DecidableEq n] (B : Matrix m₁ m ℝ) :
    leftMulOp (n := n) B = kroneckerOp (1 : Matrix n n ℝ) B := by ext X i j; simp

/-- Left multiplication by the identity matrix is the identity operator. -/
@[simp] theorem leftMulOp_one [DecidableEq m] :
    leftMulOp (n := n) (1 : Matrix m m ℝ) = ContinuousLinearMap.id ℝ (Matrix m n ℝ) := by
  ext X i j; simp

/-- Left multiplication preserves matrix multiplication covariantly. -/
theorem leftMulOp_mul (B₁ : Matrix m₂ m₁ ℝ) (B₂ : Matrix m₁ m ℝ) :
    leftMulOp (n := n) (B₁ * B₂) = (leftMulOp B₁).comp (leftMulOp B₂) := by
  ext X i j; simp [Matrix.mul_assoc]

/-- Left multiplication by zero is the zero operator. -/
@[simp] theorem leftMulOp_zero : leftMulOp (n := n) (0 : Matrix m₁ m ℝ) = 0 := by ext X i j; simp

/-- Left multiplication is additive in the multiplier matrix. -/
theorem leftMulOp_add (B₁ B₂ : Matrix m₁ m ℝ) :
    leftMulOp (n := n) (B₁ + B₂) = leftMulOp B₁ + leftMulOp B₂ := by
  ext X i j; simp [Matrix.add_mul]

/-- Left multiplication is homogeneous in the multiplier matrix. -/
theorem leftMulOp_smul (c : ℝ) (B : Matrix m₁ m ℝ) :
    leftMulOp (n := n) (c • B) = c • leftMulOp B := by ext X i j; simp [Matrix.smul_mul]

/-- Right multiplication is a special case of the Kronecker operator with identity on the left. -/
theorem rightMulOp_eq_kroneckerOp [DecidableEq m] (A : Matrix n n₁ ℝ) :
    rightMulOp (m := m) A = kroneckerOp Aᵀ (1 : Matrix m m ℝ) := by ext X i j; simp

/-- Right multiplication by the identity matrix is the identity operator. -/
@[simp] theorem rightMulOp_one [DecidableEq n] :
    rightMulOp (m := m) (1 : Matrix n n ℝ) = ContinuousLinearMap.id ℝ (Matrix m n ℝ) := by
  ext X i j; simp

/-- Right multiplication reverses composition order: `(A * B)_R = B_R ∘ A_R`. -/
theorem rightMulOp_mul (A : Matrix n p ℝ) (B : Matrix p n₁ ℝ) :
    rightMulOp (m := m) (A * B) = (rightMulOp B).comp (rightMulOp A) := by
  ext X i j; simp [Matrix.mul_assoc]

/-- Right multiplication by zero is the zero operator. -/
@[simp] theorem rightMulOp_zero : rightMulOp (m := m) (0 : Matrix n n₁ ℝ) = 0 := by
  ext X i j; simp

/-- Right multiplication is additive in the multiplier matrix. -/
theorem rightMulOp_add (A₁ A₂ : Matrix n n₁ ℝ) :
    rightMulOp (m := m) (A₁ + A₂) = rightMulOp A₁ + rightMulOp A₂ := by
  ext X i j; simp [Matrix.mul_add]

/-- Right multiplication is homogeneous in the multiplier matrix. -/
theorem rightMulOp_smul (c : ℝ) (A : Matrix n n₁ ℝ) :
    rightMulOp (m := m) (c • A) = c • rightMulOp A := by ext X i j; simp [Matrix.mul_smul]

/-- Left and right matrix multiplication operators commute under composition. -/
theorem leftMulOp_comp_rightMulOp (B : Matrix m₁ m ℝ) (A : Matrix n n₁ ℝ) :
    (leftMulOp B).comp (rightMulOp A) = (rightMulOp A).comp (leftMulOp B) := by
  ext X i j; simp [Matrix.mul_assoc]

/-- Hadamard multiplication by zero is the zero operator. -/
@[simp] theorem hadamardOp_zero : hadamardOp (0 : Matrix m n ℝ) = 0 := by ext X i j; simp

/-- Hadamard multiplication is additive in the multiplier matrix. -/
theorem hadamardOp_add (M N : Matrix m n ℝ) :
    hadamardOp (M + N) = hadamardOp M + hadamardOp N := by ext X i j; simp [add_mul]

/-- Hadamard multiplication is homogeneous in the multiplier matrix. -/
theorem hadamardOp_smul (c : ℝ) (M : Matrix m n ℝ) :
    hadamardOp (c • M) = c • hadamardOp M := by ext X i j; simp [mul_assoc]

/-- Composition of Hadamard multiplication operators corresponds to the Hadamard product of their
defining matrices. -/
theorem hadamardOp_comm_comp (M N : Matrix m n ℝ) :
    (hadamardOp M).comp (hadamardOp N) = hadamardOp (M ⊙ N) := by ext X i j; simp [mul_assoc]

end Algebra

section DenseRepresentations

variable {m n m₁ n₁ : Type*}
variable [Fintype m] [Fintype n] [Fintype m₁] [Fintype n₁]

/-- Column-stacked vectorization of the Kronecker operator `X ↦ B * X * Aᵀ` equals multiplication
by the Kronecker product matrix `A ⊗ₖ B`. -/
theorem vec_kroneckerOp (A : Matrix n₁ n ℝ) (B : Matrix m₁ m ℝ) (X : Matrix m n ℝ) :
    Matrix.vec (kroneckerOp A B X) = (A ⊗ₖ B) *ᵥ Matrix.vec X := by
  rw [kroneckerOp_apply, Matrix.kronecker_mulVec_vec]

/-- Column-stacked vectorization of left multiplication `X ↦ B * X` equals multiplication by
`1 ⊗ₖ B`. -/
theorem vec_leftMulOp [DecidableEq n] (B : Matrix m₁ m ℝ) (X : Matrix m n ℝ) :
    Matrix.vec (leftMulOp B X) = ((1 : Matrix n n ℝ) ⊗ₖ B) *ᵥ Matrix.vec X := by
  rw [leftMulOp_apply, Matrix.vec_mul_eq_mulVec]

/-- Column-stacked vectorization of right multiplication `X ↦ X * A` equals multiplication by
`Aᵀ ⊗ₖ 1`. -/
theorem vec_rightMulOp [DecidableEq m] (A : Matrix n n₁ ℝ) (X : Matrix m n ℝ) :
    Matrix.vec (rightMulOp A X) = (Aᵀ ⊗ₖ (1 : Matrix m m ℝ)) *ᵥ Matrix.vec X := by
  rw [rightMulOp_eq_kroneckerOp, vec_kroneckerOp]

/-- Column-stacked vectorization of Hadamard multiplication `X ↦ M ⊙ X` equals multiplication by
the diagonal matrix `Matrix.diagonal (Matrix.vec M)`. -/
theorem vec_hadamardOp [DecidableEq m] [DecidableEq n] (M X : Matrix m n ℝ) :
    Matrix.vec (hadamardOp M X) = Matrix.diagonal (Matrix.vec M) *ᵥ Matrix.vec X := by
  ext ⟨j, i⟩; simp [Matrix.mulVec_diagonal]

/-- Dense row-vector representation of the transpose-dot functional `G^{T_•}` via `Matrix.vec`. -/
theorem transposeDotOp_eq_vec_dotProduct (G X : Matrix m n ℝ) :
    transposeDotOp G X = Matrix.vec G ⬝ᵥ Matrix.vec X := by
  rw [transposeDotOp_apply, Matrix.vec_dotProduct_vec]

end DenseRepresentations

section Adjoints

variable {m n m₁ n₁ p q r s : Type*}
variable [Fintype m] [Fintype n] [Fintype m₁] [Fintype n₁]
variable [Fintype p] [Fintype q] [Fintype r] [Fintype s]

private theorem module_eq_of_smul_eq {R M : Type*} [Semiring R] [AddCommMonoid M]
    (m₁ m₂ : Module R M) (h : ∀ (c : R) (x : M), m₁.smul c x = m₂.smul c x) :
    m₁ = m₂ := by
  cases m₁; cases m₂; congr 1; ext c x; exact h c x

private theorem frobenius_smul_eq (c : ℝ) (A : Matrix m n ℝ) :
    @HSMul.hSMul ℝ (Matrix m n ℝ) (Matrix m n ℝ)
      (@instHSMul ℝ (Matrix m n ℝ)
        Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul) c A = c • A := by
  refine ext_inner_right ℝ fun B ↦ ?_
  rw [Matrix.frobenius_inner_smul_left]
  simpa only [conj_trivial] using
    @real_inner_smul_left (Matrix m n ℝ) Matrix.frobeniusSeminormedAddCommGroup
      Matrix.frobeniusInnerProductSpace A B c

/-- Equality between the `Module ℝ (Matrix m n ℝ)` underlying `Matrix.frobeniusInnerProductSpace`
and the standard entrywise `Matrix.module`. -/
theorem frobenius_module_eq :
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := m) (n := n)).toNormedSpace.toModule =
      Matrix.module :=
  module_eq_of_smul_eq _ _ frobenius_smul_eq

private noncomputable def transportCLM {E F : Type*}
    [TopologicalSpace E] [AddCommMonoid E] [TopologicalSpace F] [AddCommMonoid F]
    {mE₁ mE₂ : Module ℝ E} {mF₁ mF₂ : Module ℝ F} (hE : mE₁ = mE₂) (hF : mF₁ = mF₂)
    (L : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E _ _ F _ _ mE₁ mF₁) :
    @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E _ _ F _ _ mE₂ mF₂ := by
  subst hE; subst hF; exact L

private theorem transportCLM_apply {E F : Type*}
    [TopologicalSpace E] [AddCommMonoid E] [TopologicalSpace F] [AddCommMonoid F]
    {mE₁ mE₂ : Module ℝ E} {mF₁ mF₂ : Module ℝ F} (hE : mE₁ = mE₂) (hF : mF₁ = mF₂)
    (L : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E _ _ F _ _ mE₁ mF₁) (x : E) :
    transportCLM hE hF L x = L x := by
  subst hE; subst hF; rfl

/-- The Frobenius Hilbert-space adjoint of a continuous linear operator
`L : Matrix m n ℝ →L[ℝ] Matrix p q ℝ` with respect to `Matrix.frobeniusInnerProductSpace`,
constructed from `ContinuousLinearMap.adjoint` and uniquely characterized by
`⟪frobeniusAdjoint L Y, X⟫_ℝ = ⟪Y, L X⟫_ℝ`. -/
noncomputable def frobeniusAdjoint (L : Matrix m n ℝ →L[ℝ] Matrix p q ℝ) :
    Matrix p q ℝ →L[ℝ] Matrix m n ℝ :=
  transportCLM frobenius_module_eq frobenius_module_eq
    (ContinuousLinearMap.adjoint
      (transportCLM frobenius_module_eq.symm frobenius_module_eq.symm L))

/-- Definitional inner-product adjointness on the left for `frobeniusAdjoint`. -/
theorem frobeniusAdjoint_inner_left (L : Matrix m n ℝ →L[ℝ] Matrix p q ℝ)
    (X : Matrix m n ℝ) (Y : Matrix p q ℝ) :
    ⟪frobeniusAdjoint L Y, X⟫_ℝ = ⟪Y, L X⟫_ℝ :=
  (congrArg (⟪·, X⟫_ℝ) (transportCLM_apply frobenius_module_eq frobenius_module_eq _ Y)).trans <|
    (ContinuousLinearMap.adjoint_inner_left
      (transportCLM frobenius_module_eq.symm frobenius_module_eq.symm L) X Y).trans <|
    congrArg (⟪Y, ·⟫_ℝ) (transportCLM_apply frobenius_module_eq.symm frobenius_module_eq.symm L X)

/-- Definitional inner-product adjointness on the right for `frobeniusAdjoint`. -/
theorem frobeniusAdjoint_inner_right (L : Matrix m n ℝ →L[ℝ] Matrix p q ℝ)
    (X : Matrix m n ℝ) (Y : Matrix p q ℝ) :
    ⟪X, frobeniusAdjoint L Y⟫_ℝ = ⟪L X, Y⟫_ℝ :=
  (congrArg (⟪X, ·⟫_ℝ) (transportCLM_apply frobenius_module_eq frobenius_module_eq _ Y)).trans <|
    (ContinuousLinearMap.adjoint_inner_right
      (transportCLM frobenius_module_eq.symm frobenius_module_eq.symm L) X Y).trans <|
    congrArg (⟪·, Y⟫_ℝ) (transportCLM_apply frobenius_module_eq.symm frobenius_module_eq.symm L X)

/-- Uniqueness characterization of `frobeniusAdjoint`. -/
theorem eq_frobeniusAdjoint_iff (L' : Matrix p q ℝ →L[ℝ] Matrix m n ℝ)
    (L : Matrix m n ℝ →L[ℝ] Matrix p q ℝ) :
    L' = frobeniusAdjoint L ↔ ∀ X Y, ⟪L' Y, X⟫_ℝ = ⟪Y, L X⟫_ℝ := by
  constructor
  · rintro rfl X Y; exact frobeniusAdjoint_inner_left L X Y
  · intro h
    ext Y : 1
    refine ext_inner_right ℝ fun X ↦ ?_
    rw [h X Y, frobeniusAdjoint_inner_left]

/-- Contravariance of `frobeniusAdjoint` under operator composition. -/
theorem frobeniusAdjoint_comp (L₂ : Matrix p q ℝ →L[ℝ] Matrix r s ℝ)
    (L₁ : Matrix m n ℝ →L[ℝ] Matrix p q ℝ) :
    frobeniusAdjoint (L₂.comp L₁) = (frobeniusAdjoint L₁).comp (frobeniusAdjoint L₂) := by
  refine ((eq_frobeniusAdjoint_iff _ _).2 fun X Z ↦ ?_).symm
  rw [ContinuousLinearMap.comp_apply, frobeniusAdjoint_inner_left, frobeniusAdjoint_inner_left,
    ContinuousLinearMap.comp_apply]

/-- The Frobenius adjoint of the identity operator is the identity operator. -/
@[simp] theorem frobeniusAdjoint_id :
    frobeniusAdjoint (ContinuousLinearMap.id ℝ (Matrix m n ℝ)) =
      ContinuousLinearMap.id ℝ (Matrix m n ℝ) := by
  refine ((eq_frobeniusAdjoint_iff _ _).2 fun X Y ↦ rfl).symm

/-- The Frobenius adjoint is involutive. -/
@[simp] theorem frobeniusAdjoint_frobeniusAdjoint (L : Matrix m n ℝ →L[ℝ] Matrix p q ℝ) :
    frobeniusAdjoint (frobeniusAdjoint L) = L := by
  refine ((eq_frobeniusAdjoint_iff _ _).2 fun Y X ↦ ?_).symm
  exact (frobeniusAdjoint_inner_right L X Y).symm

/-- Frobenius inner-product adjoint identity for left matrix multiplication:
`⟪X, A * Y⟫_ℝ = ⟪Aᵀ * X, Y⟫_ℝ`. -/
theorem frobenius_inner_leftMul (X : Matrix m₁ n ℝ) (A : Matrix m₁ m ℝ) (Y : Matrix m n ℝ) :
    ⟪X, A * Y⟫_ℝ = ⟪Aᵀ * X, Y⟫_ℝ := by
  rw [frobenius_inner_eq_trace, frobenius_inner_eq_trace, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- The Frobenius operator adjoint of left multiplication by `A` is left multiplication by
`Aᵀ`. -/
theorem adjoint_leftMulOp (A : Matrix m₁ m ℝ) :
    frobeniusAdjoint (leftMulOp (n := n) A) = leftMulOp Aᵀ :=
  ((eq_frobeniusAdjoint_iff (leftMulOp (n := n) Aᵀ) (leftMulOp A)).2
    fun Y X ↦ (frobenius_inner_leftMul X A Y).symm).symm

/-- Frobenius inner-product adjoint identity for right matrix multiplication:
`⟪X, Y * B⟫_ℝ = ⟪X * Bᵀ, Y⟫_ℝ`. -/
theorem frobenius_inner_rightMul (X : Matrix m n₁ ℝ) (Y : Matrix m n ℝ) (B : Matrix n n₁ ℝ) :
    ⟪X, Y * B⟫_ℝ = ⟪X * Bᵀ, Y⟫_ℝ := by
  rw [frobenius_inner_eq_trace, frobenius_inner_eq_trace, Matrix.transpose_mul,
    Matrix.transpose_transpose, ← Matrix.mul_assoc, Matrix.trace_mul_comm (Xᵀ * Y) B,
    Matrix.mul_assoc]

/-- The Frobenius operator adjoint of right multiplication by `B` is right multiplication by
`Bᵀ`. -/
theorem adjoint_rightMulOp (B : Matrix n n₁ ℝ) :
    frobeniusAdjoint (rightMulOp (m := m) B) = rightMulOp Bᵀ :=
  ((eq_frobeniusAdjoint_iff (rightMulOp (m := m) Bᵀ) (rightMulOp B)).2
    fun Y X ↦ (frobenius_inner_rightMul X Y B).symm).symm

/-- Frobenius inner-product symmetry for Hadamard multiplication:
`⟪X, M ⊙ Y⟫_ℝ = ⟪M ⊙ X, Y⟫_ℝ`. -/
theorem frobenius_inner_hadamard (X M Y : Matrix m n ℝ) : ⟪X, M ⊙ Y⟫_ℝ = ⟪M ⊙ X, Y⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.hadamard_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The Frobenius operator adjoint of Hadamard multiplication by `M` is itself. -/
theorem adjoint_hadamardOp (M : Matrix m n ℝ) :
    frobeniusAdjoint (hadamardOp M) = hadamardOp M :=
  ((eq_frobeniusAdjoint_iff (hadamardOp M) (hadamardOp M)).2
    fun Y X ↦ (frobenius_inner_hadamard X M Y).symm).symm

/-- Frobenius inner-product adjoint identity for the Kronecker operator:
`⟪X, B * Y * Aᵀ⟫_ℝ = ⟪Bᵀ * X * A, Y⟫_ℝ`. -/
theorem frobenius_inner_kronecker (X : Matrix m₁ n₁ ℝ) (A : Matrix n₁ n ℝ)
    (B : Matrix m₁ m ℝ) (Y : Matrix m n ℝ) :
    ⟪X, B * Y * Aᵀ⟫_ℝ = ⟪Bᵀ * X * A, Y⟫_ℝ := by
  rw [frobenius_inner_rightMul, Matrix.transpose_transpose, frobenius_inner_leftMul,
    Matrix.mul_assoc]

/-- The Frobenius operator adjoint of `kroneckerOp A B` is `kroneckerOp Aᵀ Bᵀ`. -/
theorem adjoint_kroneckerOp (A : Matrix n₁ n ℝ) (B : Matrix m₁ m ℝ) :
    frobeniusAdjoint (kroneckerOp A B) = kroneckerOp Aᵀ Bᵀ :=
  ((eq_frobeniusAdjoint_iff (kroneckerOp Aᵀ Bᵀ) (kroneckerOp A B)).2 fun Y X ↦ by
    have h1 : kroneckerOp Aᵀ Bᵀ X = Bᵀ * X * A := by
      rw [kroneckerOp_apply, Matrix.transpose_transpose]
    have h2 : kroneckerOp A B Y = B * Y * Aᵀ := kroneckerOp_apply A B Y
    change ⟪kroneckerOp Aᵀ Bᵀ X, Y⟫_ℝ = ⟪X, kroneckerOp A B Y⟫_ℝ
    rw [h1, h2]
    exact (frobenius_inner_kronecker X A B Y).symm).symm

end Adjoints

section TransposeDotReversal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- General Hilbert-space version of the transpose-dot reversal identity: pulling back a Riesz
dual functional along a continuous linear operator applies its adjoint to the dualizing vector. -/
theorem toDual_adjoint_eq_comp (L : E →L[ℝ] F) (g : F) :
    InnerProductSpace.toDual ℝ E (ContinuousLinearMap.adjoint L g) =
      (InnerProductSpace.toDual ℝ F g).comp L := by
  ext x; simp [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]

variable {m n p q r s : Type*}
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] [Fintype s]

/-- Transpose-dot reversal identity: for any continuous linear operator `L` between real matrix
spaces and any matrix `G` in the codomain,
`transposeDotOp (frobeniusAdjoint L G) = (transposeDotOp G).comp L`. -/
theorem transposeDotOp_adjoint_eq_comp (L : Matrix m n ℝ →L[ℝ] Matrix p q ℝ)
    (G : Matrix p q ℝ) :
    transposeDotOp (frobeniusAdjoint L G) = (transposeDotOp G).comp L := by
  ext X
  rw [ContinuousLinearMap.comp_apply, transposeDotOp_apply_eq_inner,
    transposeDotOp_apply_eq_inner]
  exact frobeniusAdjoint_inner_left L X G

/-- Chained transpose-dot reversal identity for a composition of two matrix linear operators. -/
theorem transposeDotOp_adjoint_comp (L₂ : Matrix p q ℝ →L[ℝ] Matrix r s ℝ)
    (L₁ : Matrix m n ℝ →L[ℝ] Matrix p q ℝ) (G : Matrix r s ℝ) :
    transposeDotOp (frobeniusAdjoint L₁ (frobeniusAdjoint L₂ G)) =
      (transposeDotOp G).comp (L₂.comp L₁) := by
  rw [transposeDotOp_adjoint_eq_comp, transposeDotOp_adjoint_eq_comp,
    ContinuousLinearMap.comp_assoc]

/-- Specialization of the transpose-dot reversal identity to left multiplication `leftMulOp A`. -/
theorem transposeDotOp_adjoint_leftMulOp (A : Matrix p m ℝ) (G : Matrix p n ℝ) :
    transposeDotOp (frobeniusAdjoint (leftMulOp (n := n) A) G) =
      (transposeDotOp G).comp (leftMulOp A) :=
  transposeDotOp_adjoint_eq_comp (leftMulOp A) G

/-- Explicit matrix form of transpose-dot reversal for left multiplication:
`(Aᵀ * G)^{T_•} = G^{T_•} ∘ A_L`. -/
theorem transposeDotOp_leftMul_transpose (A : Matrix p m ℝ) (G : Matrix p n ℝ) :
    transposeDotOp (Aᵀ * G) = (transposeDotOp G).comp (leftMulOp A) := by
  have h : frobeniusAdjoint (leftMulOp (n := n) A) G = Aᵀ * G :=
    congrArg (fun T ↦ T G) (adjoint_leftMulOp (n := n) A)
  rw [← h]; exact transposeDotOp_adjoint_eq_comp (leftMulOp A) G

/-- Pullback of `transposeDotOp G` along `leftMulOp A`. -/
@[simp] theorem transposeDotOp_comp_leftMulOp (A : Matrix p m ℝ) (G : Matrix p n ℝ) :
    (transposeDotOp G).comp (leftMulOp A) = transposeDotOp (Aᵀ * G) :=
  (transposeDotOp_leftMul_transpose A G).symm

/-- Pullback of `transposeDotOp G` along `rightMulOp B`. -/
@[simp] theorem transposeDotOp_comp_rightMulOp (B : Matrix n q ℝ) (G : Matrix m q ℝ) :
    (transposeDotOp G).comp (rightMulOp B) = transposeDotOp (G * Bᵀ) := by
  have h : frobeniusAdjoint (rightMulOp (m := m) B) G = G * Bᵀ :=
    congrArg (fun T ↦ T G) (adjoint_rightMulOp (m := m) B)
  rw [← h, transposeDotOp_adjoint_eq_comp]

/-- Pullback of `transposeDotOp G` along `hadamardOp M`. -/
@[simp] theorem transposeDotOp_comp_hadamardOp (M G : Matrix m n ℝ) :
    (transposeDotOp G).comp (hadamardOp M) = transposeDotOp (M ⊙ G) := by
  have h : frobeniusAdjoint (hadamardOp M) G = M ⊙ G :=
    congrArg (fun T ↦ T G) (adjoint_hadamardOp M)
  rw [← h, transposeDotOp_adjoint_eq_comp]

/-- Pullback of `transposeDotOp G` along `kroneckerOp A B`. -/
@[simp] theorem transposeDotOp_comp_kroneckerOp (A : Matrix q n ℝ) (B : Matrix p m ℝ)
    (G : Matrix p q ℝ) :
    (transposeDotOp G).comp (kroneckerOp A B) = transposeDotOp (Bᵀ * G * A) := by
  have h1 : frobeniusAdjoint (kroneckerOp A B) G = kroneckerOp Aᵀ Bᵀ G :=
    congrArg (fun T ↦ T G) (adjoint_kroneckerOp A B)
  have h2 : kroneckerOp Aᵀ Bᵀ G = Bᵀ * G * A := by
    rw [kroneckerOp_apply, Matrix.transpose_transpose]
  rw [← h2, ← h1, transposeDotOp_adjoint_eq_comp]

/-- Characterization of the Frobenius gradient `HasGradientAt f G X` of a scalar function on real
matrices as having Fréchet derivative `transposeDotOp G`. -/
theorem hasGradientAt_iff_hasFDerivAt_transposeDotOp {f : Matrix m n ℝ → ℝ}
    {G X : Matrix m n ℝ} :
    HasGradientAt f G X ↔ HasFDerivAt f (transposeDotOp G) X := by
  rw [hasGradientAt_iff_isLittleO]
  simp_rw [← transposeDotOp_apply_eq_inner G]
  exact (@hasFDerivAt_iff_isLittleO ℝ _ (Matrix m n ℝ) Matrix.frobeniusSeminormedAddCommGroup
    Matrix.frobeniusNormedSpace ℝ _ _ f (transposeDotOp G) X).symm

/-- Matrix chain rule for gradients: if `φ` has Fréchet derivative `L` at `X` and `f` has gradient
`G` at `φ X`, then `f ∘ φ` has gradient `frobeniusAdjoint L G` at `X`. -/
theorem HasGradientAt.comp_hasFDerivAt_matrix {f : Matrix p q ℝ → ℝ}
    {φ : Matrix m n ℝ → Matrix p q ℝ} {G : Matrix p q ℝ}
    {L : Matrix m n ℝ →L[ℝ] Matrix p q ℝ} {X : Matrix m n ℝ}
    (hf : HasGradientAt f G (φ X)) (hφ : HasFDerivAt φ L X) :
    HasGradientAt (f ∘ φ) (frobeniusAdjoint L G) X := by
  rw [hasGradientAt_iff_hasFDerivAt_transposeDotOp] at hf ⊢
  rw [transposeDotOp_adjoint_eq_comp]
  exact hf.comp X hφ

end TransposeDotReversal

end Papers.arxiv_2303_15449
