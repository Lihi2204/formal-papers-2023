module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleni Zavrakli, Andrew Parnell, and
   Subhrakanti Dey, "Output Feedback Reinforcement Learning with Parameter Optimisation for
   Temperature Control in a Material Extrusion Additive Manufacturing system",
   arXiv:2310.03599 (v1), https://arxiv.org/abs/2310.03599. Original paper copyright (c) 2023
   Eleni Zavrakli, Andrew Parnell, and Subhrakanti Dey, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_03599.TrackingProblem
public import Papers.arxiv_2310_03599.StateReconstruction
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Data-Driven Output-Feedback LQT Control via Input-Output Lifted Q-Kernels and RLS

This module formalizes under standard Lean axioms the action-value Q-function kernel,
input-output history lifting, model-free optimal output-feedback control law, Kronecker-product
Bellman vectorization, and Regularized Least Squares (RLS) policy evaluation from Section 4 of
Eleni Zavrakli, Andrew Parnell, and Subhrakanti Dey, *Output Feedback Reinforcement Learning
with Parameter Optimisation for Temperature Control in a Material Extrusion Additive Manufacturing
system* (`arXiv:2310.03599v1`):

1. **Augmented state-action Q-kernel and Bellman quadratic form** (`\eqref{quad_form_aug}`,
   `main.tex:323–330`): `augStateAction`, `augTrackingWeight`, `qKernelMatrix`, the stage-cost
   equivalence `augTrackingWeight_quad_eq_lqtStateStageCost`, the Bellman right-hand-side quadratic
   identity `augStateAction_quad_eq_bellmanRhs`, symmetry `isSymm_qKernelMatrix`, and positive
   definiteness `posDef_qKernelMatrix_actionBlock` of `R + γ • (B₁ᵀ * P * B₁)`.
2. **Input-output history-action lifting and lifted Q-kernel** (`\eqref{final_quad_form}`,
   `\eqref{kernel}`, `main.tex:331–368, 376–387`): `ioHistoryActionVec`, `ioLiftingMatrix`,
   `ioKernelMatrix`, the pullback quadratic identity `quadForm_ioKernelMatrix`, and the exact
   trajectory Q-function equivalence `ioHistoryActionVec_quad_eq` under observability and horizon
   `Fintype.card n ≤ N ≤ t`.
3. **Block decomposition of `\bar{H}` and optimal output-feedback controller**
   (`\eqref{optimal_control_func}`, `main.tex:358–375`): `ioKernelUU`, `ioKernelUUbar`,
   `ioKernelUYbar`, `ioKernelUR`, `ioOptimalControl`, variational quadratic minimization
   `quadForm_ioOptimalControl_le`, and exact equivalence `ioOptimalControl_eq_stateFeedback` with
   the model-based augmented state-feedback gain `-(R + γ B₁ᵀ P B₁)⁻¹ (γ B₁ᵀ P T) X(t)`.
4. **Column-stacking vectorization and Kronecker product identity** (`\eqref{bellman_output}`,
   `\eqref{pe_step}`, `main.tex:390–401`): `vecMatrix`, `kroneckerSelfRow`, the Kronecker-product
   row bridge `kroneckerSelfRow_eq_rowVec_kronecker`, the vectorization identity
   `quadForm_eq_kroneckerSelfRow_dotProduct_vecMatrix`, and the vectorized Bellman equation
   `bellman_ioHistoryActionVec_kronecker`.
5. **Regularized Least Squares (RLS) policy evaluation** (`\label{alg_data_driven}`,
   `main.tex:419–445`): `rlsRegressorMatrix`, `rlsDesignMatrix`, `rlsRhsVec`, `rlsRegMatrix`,
   `rlsEstimate`, positive semidefiniteness `posSemidef_rlsDesignMatrix`, positive definiteness
   `posDef_rlsRegMatrix` and invertibility `isUnit_rlsRegMatrix` for `0 < μ`, normal equations
   `rlsRegMatrix_mulVec_rlsEstimate`, and variational ridge-regression optimality
   `rlsObjective_rlsEstimate_le`.

## Main declarations

- `Papers.arxiv_2310_03599.augStateAction`, `Papers.arxiv_2310_03599.augTrackingWeight`,
  `Papers.arxiv_2310_03599.qKernelMatrix`,
  `Papers.arxiv_2310_03599.augTrackingWeight_quad_eq_lqtStateStageCost`,
  `Papers.arxiv_2310_03599.augStateAction_quad_eq_bellmanRhs`,
  `Papers.arxiv_2310_03599.posDef_qKernelMatrix_actionBlock`.
- `Papers.arxiv_2310_03599.ioHistoryActionVec`, `Papers.arxiv_2310_03599.ioLiftingMatrix`,
  `Papers.arxiv_2310_03599.ioKernelMatrix`, `Papers.arxiv_2310_03599.quadForm_ioKernelMatrix`,
  `Papers.arxiv_2310_03599.ioHistoryActionVec_quad_eq`.
- `Papers.arxiv_2310_03599.ioKernelUU`, `Papers.arxiv_2310_03599.ioKernelUUbar`,
  `Papers.arxiv_2310_03599.ioKernelUYbar`, `Papers.arxiv_2310_03599.ioKernelUR`,
  `Papers.arxiv_2310_03599.ioOptimalControl`,
  `Papers.arxiv_2310_03599.quadForm_ioOptimalControl_le`,
  `Papers.arxiv_2310_03599.ioOptimalControl_eq_stateFeedback`.
- `Papers.arxiv_2310_03599.vecMatrix`, `Papers.arxiv_2310_03599.kroneckerSelfRow`,
  `Papers.arxiv_2310_03599.kroneckerSelfRow_eq_rowVec_kronecker`,
  `Papers.arxiv_2310_03599.quadForm_eq_kroneckerSelfRow_dotProduct_vecMatrix`,
  `Papers.arxiv_2310_03599.bellman_ioHistoryActionVec_kronecker`.
- `Papers.arxiv_2310_03599.rlsRegressorMatrix`, `Papers.arxiv_2310_03599.rlsDesignMatrix`,
  `Papers.arxiv_2310_03599.rlsRhsVec`, `Papers.arxiv_2310_03599.rlsRegMatrix`,
  `Papers.arxiv_2310_03599.rlsEstimate`,
  `Papers.arxiv_2310_03599.posSemidef_rlsDesignMatrix`,
  `Papers.arxiv_2310_03599.posDef_rlsRegMatrix`,
  `Papers.arxiv_2310_03599.isUnit_rlsRegMatrix`,
  `Papers.arxiv_2310_03599.rlsRegMatrix_mulVec_rlsEstimate`,
  `Papers.arxiv_2310_03599.rlsObjective_rlsEstimate_le`.

## Source correspondence

Corresponds to Section 4 (`\label{section_data_driven}`, `main.tex:323–446`) of
`main.tex` (`arXiv:2310.03599v1`):
- `\label{quad_form_aug}` (`main.tex:323–330`): `augStateAction`, `augTrackingWeight`,
  `qKernelMatrix`, `augTrackingWeight_quad_eq_lqtStateStageCost`,
  `augStateAction_quad_eq_bellmanRhs`, `posDef_qKernelMatrix_actionBlock`.
- `\label{final_quad_form}` and `\label{kernel}` (`main.tex:331–368, 376–387`):
  `ioHistoryActionVec`, `ioLiftingMatrix`, `ioKernelMatrix`, `quadForm_ioKernelMatrix`,
  `ioHistoryActionVec_quad_eq`.
- `\label{optimal_control_func}` (`main.tex:358–375`): `ioKernelUU`, `ioKernelUUbar`,
  `ioKernelUYbar`, `ioKernelUR`, `ioOptimalControl`, `quadForm_ioOptimalControl_le`,
  `ioOptimalControl_eq_stateFeedback`.
- `\label{bellman_output}` and `\label{pe_step}` (`main.tex:390–401`): `vecMatrix`,
  `kroneckerSelfRow`, `kroneckerSelfRow_eq_rowVec_kronecker`,
  `quadForm_eq_kroneckerSelfRow_dotProduct_vecMatrix`,
  `bellman_ioHistoryActionVec_kronecker`.
- `\label{alg_data_driven}` (`main.tex:419–445`): `rlsRegressorMatrix`, `rlsDesignMatrix`,
  `rlsRhsVec`, `rlsRegMatrix`, `rlsEstimate`, `posSemidef_rlsDesignMatrix`,
  `posDef_rlsRegMatrix`, `isUnit_rlsRegMatrix`, `rlsRegMatrix_mulVec_rlsEstimate`,
  `rlsObjective_rlsEstimate_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_03599

open Matrix

/-! ### 1. Augmented state-action vector and Q-function kernel matrix -/

section AugmentedQKernel

/-- Augmented state-action vector `Z = [X; u]` stacking an augmented state `X : α → ℝ` and a
control action `u : m → ℝ`. -/
def augStateAction {α m : Type*} (X : α → ℝ) (u : m → ℝ) : α ⊕ m → ℝ :=
  Sum.elim X u

/-- Definitional unfolding of `augStateAction`. -/
theorem augStateAction_def {α m : Type*} (X : α → ℝ) (u : m → ℝ) :
    augStateAction X u = Sum.elim X u := rfl

@[simp, grind =]
lemma augStateAction_inl {α m : Type*} (X : α → ℝ) (u : m → ℝ) (i : α) :
    augStateAction X u (Sum.inl i) = X i := rfl

@[simp, grind =]
lemma augStateAction_inr {α m : Type*} (X : α → ℝ) (u : m → ℝ) (j : m) :
    augStateAction X u (Sum.inr j) = u j := rfl

/-- Augmented tracking state weight matrix
`Q₁ = [[Cᵀ Q C, -Cᵀ Q], [-Q C, Q]]` on `n ⊕ p`. -/
def augTrackingWeight {n p : Type*} [Fintype p]
    (C : Matrix p n ℝ) (Q : Matrix p p ℝ) : Matrix (n ⊕ p) (n ⊕ p) ℝ :=
  Matrix.fromBlocks (Cᵀ * Q * C) (-Cᵀ * Q) (-Q * C) Q

/-- Definitional unfolding of `augTrackingWeight`. -/
theorem augTrackingWeight_def {n p : Type*} [Fintype p]
    (C : Matrix p n ℝ) (Q : Matrix p p ℝ) :
    augTrackingWeight C Q = Matrix.fromBlocks (Cᵀ * Q * C) (-Cᵀ * Q) (-Q * C) Q := rfl

/-- Equivalence between the augmented state-action stage cost `Xᵀ Q₁ X + uᵀ R u` with
`X = [x; r]` and `lqtStateStageCost C Q R x r u`. -/
theorem augTrackingWeight_quad_eq_lqtStateStageCost {n m p : Type*}
    [Fintype n] [Fintype m] [Fintype p]
    (C : Matrix p n ℝ) (Q : Matrix p p ℝ) (R : Matrix m m ℝ)
    (x : n → ℝ) (r : p → ℝ) (u : m → ℝ) :
    Sum.elim x r ⬝ᵥ (augTrackingWeight C Q *ᵥ Sum.elim x r) + u ⬝ᵥ (R *ᵥ u) =
      lqtStateStageCost C Q R x r u := by
  rw [augTrackingWeight_def, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, lqtStateStageCost_def]
  congr 1
  have h1 :
      (∑ i : n, x i * (((Cᵀ * Q * C) *ᵥ x + (-Cᵀ * Q) *ᵥ r) i)) =
        (C *ᵥ x) ⬝ᵥ (Q *ᵥ (C *ᵥ x)) - (C *ᵥ x) ⬝ᵥ (Q *ᵥ r) := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    change x ⬝ᵥ ((Cᵀ * Q * C) *ᵥ x) + x ⬝ᵥ ((-Cᵀ * Q) *ᵥ r) = _
    have h1a : x ⬝ᵥ ((Cᵀ * Q * C) *ᵥ x) = (C *ᵥ x) ⬝ᵥ (Q *ᵥ (C *ᵥ x)) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have h1b : x ⬝ᵥ ((-Cᵀ * Q) *ᵥ r) = -((C *ᵥ x) ⬝ᵥ (Q *ᵥ r)) := by
      rw [Matrix.neg_mul, Matrix.neg_mulVec, dotProduct_neg, ← mulVec_mulVec,
        dotProduct_mulVec, vecMul_transpose]
    rw [h1a, h1b, sub_eq_add_neg]
  have h2 :
      (∑ j : p, r j * (((-Q * C) *ᵥ x + Q *ᵥ r) j)) =
        -(r ⬝ᵥ (Q *ᵥ (C *ᵥ x))) + r ⬝ᵥ (Q *ᵥ r) := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    change r ⬝ᵥ ((-Q * C) *ᵥ x) + r ⬝ᵥ (Q *ᵥ r) = _
    have hneg : (-Q * C) *ᵥ x = -(Q *ᵥ (C *ᵥ x)) := by
      rw [Matrix.neg_mul, Matrix.neg_mulVec, mulVec_mulVec]
    rw [hneg, dotProduct_neg]
  rw [h1, h2]
  simp only [dotProduct, mulVec_sub, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Action-value quadratic kernel matrix
`H = [[Q₁ + γ Tᵀ P T, γ Tᵀ P B₁], [γ B₁ᵀ P T, R + γ B₁ᵀ P B₁]]` on `α ⊕ m`. -/
def qKernelMatrix {α m : Type*} [Fintype α]
    (T : Matrix α α ℝ) (B₁ : Matrix α m ℝ) (Q₁ : Matrix α α ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (P : Matrix α α ℝ) : Matrix (α ⊕ m) (α ⊕ m) ℝ :=
  Matrix.fromBlocks
    (Q₁ + γ • (Tᵀ * P * T))
    (γ • (Tᵀ * P * B₁))
    (γ • (B₁ᵀ * P * T))
    (R + γ • (B₁ᵀ * P * B₁))

/-- Definitional unfolding of `qKernelMatrix`. -/
theorem qKernelMatrix_def {α m : Type*} [Fintype α]
    (T : Matrix α α ℝ) (B₁ : Matrix α m ℝ) (Q₁ : Matrix α α ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (P : Matrix α α ℝ) :
    qKernelMatrix T B₁ Q₁ R γ P =
      Matrix.fromBlocks
        (Q₁ + γ • (Tᵀ * P * T))
        (γ • (Tᵀ * P * B₁))
        (γ • (B₁ᵀ * P * T))
        (R + γ • (B₁ᵀ * P * B₁)) := rfl

@[simp, grind =]
lemma qKernelMatrix_inl_inl {α m : Type*} [Fintype α]
    (T : Matrix α α ℝ) (B₁ : Matrix α m ℝ) (Q₁ : Matrix α α ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (P : Matrix α α ℝ) (i j : α) :
    qKernelMatrix T B₁ Q₁ R γ P (Sum.inl i) (Sum.inl j) =
      (Q₁ + γ • (Tᵀ * P * T)) i j := rfl

@[simp, grind =]
lemma qKernelMatrix_inl_inr {α m : Type*} [Fintype α]
    (T : Matrix α α ℝ) (B₁ : Matrix α m ℝ) (Q₁ : Matrix α α ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (P : Matrix α α ℝ) (i : α) (j : m) :
    qKernelMatrix T B₁ Q₁ R γ P (Sum.inl i) (Sum.inr j) =
      (γ • (Tᵀ * P * B₁)) i j := rfl

@[simp, grind =]
lemma qKernelMatrix_inr_inl {α m : Type*} [Fintype α]
    (T : Matrix α α ℝ) (B₁ : Matrix α m ℝ) (Q₁ : Matrix α α ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (P : Matrix α α ℝ) (i : m) (j : α) :
    qKernelMatrix T B₁ Q₁ R γ P (Sum.inr i) (Sum.inl j) =
      (γ • (B₁ᵀ * P * T)) i j := rfl

@[simp, grind =]
lemma qKernelMatrix_inr_inr {α m : Type*} [Fintype α]
    (T : Matrix α α ℝ) (B₁ : Matrix α m ℝ) (Q₁ : Matrix α α ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (P : Matrix α α ℝ) (i j : m) :
    qKernelMatrix T B₁ Q₁ R γ P (Sum.inr i) (Sum.inr j) =
      (R + γ • (B₁ᵀ * P * B₁)) i j := rfl

/-- **Augmented Q-function quadratic form identity** (`\eqref{quad_form_aug}`): for `Z = [X; u]`
and `H = qKernelMatrix T B₁ Q₁ R γ P`,
`Zᵀ H Z = Xᵀ Q₁ X + uᵀ R u + γ (T X + B₁ u)ᵀ P (T X + B₁ u)`. -/
theorem augStateAction_quad_eq_bellmanRhs {α m : Type*} [Fintype α] [Fintype m]
    (T : Matrix α α ℝ) (B₁ : Matrix α m ℝ) (Q₁ : Matrix α α ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (P : Matrix α α ℝ) (X : α → ℝ) (u : m → ℝ) :
    augStateAction X u ⬝ᵥ (qKernelMatrix T B₁ Q₁ R γ P *ᵥ augStateAction X u) =
      X ⬝ᵥ (Q₁ *ᵥ X) + u ⬝ᵥ (R *ᵥ u) +
        γ * ((T *ᵥ X + B₁ *ᵥ u) ⬝ᵥ (P *ᵥ (T *ᵥ X + B₁ *ᵥ u))) := by
  rw [augStateAction_def, qKernelMatrix_def, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_mulVec,
    smul_mulVec]
  change X ⬝ᵥ (Q₁ *ᵥ X) + X ⬝ᵥ (γ • ((Tᵀ * P * T) *ᵥ X)) + X ⬝ᵥ (γ • ((Tᵀ * P * B₁) *ᵥ u)) +
      (u ⬝ᵥ (γ • ((B₁ᵀ * P * T) *ᵥ X)) + (u ⬝ᵥ (R *ᵥ u) + u ⬝ᵥ (γ • ((B₁ᵀ * P * B₁) *ᵥ u)))) = _
  simp only [dotProduct_smul, smul_eq_mul]
  have hTT : X ⬝ᵥ ((Tᵀ * P * T) *ᵥ X) = (T *ᵥ X) ⬝ᵥ (P *ᵥ (T *ᵥ X)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hTB : X ⬝ᵥ ((Tᵀ * P * B₁) *ᵥ u) = (T *ᵥ X) ⬝ᵥ (P *ᵥ (B₁ *ᵥ u)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hBT : u ⬝ᵥ ((B₁ᵀ * P * T) *ᵥ X) = (B₁ *ᵥ u) ⬝ᵥ (P *ᵥ (T *ᵥ X)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hBB : u ⬝ᵥ ((B₁ᵀ * P * B₁) *ᵥ u) = (B₁ *ᵥ u) ⬝ᵥ (P *ᵥ (B₁ *ᵥ u)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [hTT, hTB, hBT, hBB]
  simp only [dotProduct, Pi.add_apply, mulVec_add, add_mul, mul_add, Finset.sum_add_distrib]
  ring

/-- Symmetry of `qKernelMatrix T B₁ Q₁ R γ P` whenever `Q₁`, `R`, and `P` are symmetric. -/
theorem isSymm_qKernelMatrix {α m : Type*} [Fintype α]
    {T : Matrix α α ℝ} {B₁ : Matrix α m ℝ} {Q₁ : Matrix α α ℝ}
    {R : Matrix m m ℝ} (γ : ℝ) {P : Matrix α α ℝ}
    (hQ₁ : Q₁.IsSymm) (hR : R.IsSymm) (hP : P.IsSymm) :
    (qKernelMatrix T B₁ Q₁ R γ P).IsSymm := by
  rw [qKernelMatrix_def, Matrix.IsSymm, fromBlocks_transpose]
  congr 1 <;> simp [Matrix.mul_assoc, hQ₁.eq, hR.eq, hP.eq]

/-- Positive definiteness of the action-action block `R + γ • (B₁ᵀ * P * B₁)` when `R` is
positive definite, `0 ≤ γ`, and `P` is positive semidefinite. -/
theorem posDef_qKernelMatrix_actionBlock {α m : Type*} [Fintype α] [Finite m]
    (B₁ : Matrix α m ℝ) {R : Matrix m m ℝ} {γ : ℝ} {P : Matrix α α ℝ}
    (hR : R.PosDef) (hγ : 0 ≤ γ) (hP : P.PosSemidef) :
    (R + γ • (B₁ᵀ * P * B₁)).PosDef := by
  have hBPB : (B₁ᵀ * P * B₁).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hP.conjTranspose_mul_mul_same B₁
  exact hR.add_posSemidef (hBPB.smul hγ)

end AugmentedQKernel

/-! ### 2. Input-output history-action lifting and lifted Q-kernel matrix -/

section LiftedIOKernel

/-- Stacked input-output history-action vector
`\bar{Z}(t) = [\bar{u}(t - 1, t - N); \bar{y}(t - 1, t - N); r(t - N); u(t)]`. -/
def ioHistoryActionVec {m p : Type*}
    (u : ℕ → m → ℝ) (y : ℕ → p → ℝ) (r : ℕ → p → ℝ) (N t : ℕ) :
    (((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m → ℝ :=
  Sum.elim (ioHistoryVec u y r N t) (u t)

/-- Definitional unfolding of `ioHistoryActionVec`. -/
theorem ioHistoryActionVec_def {m p : Type*}
    (u : ℕ → m → ℝ) (y : ℕ → p → ℝ) (r : ℕ → p → ℝ) (N t : ℕ) :
    ioHistoryActionVec u y r N t = Sum.elim (ioHistoryVec u y r N t) (u t) := rfl

@[simp, grind =]
lemma ioHistoryActionVec_inl {m p : Type*}
    (u : ℕ → m → ℝ) (y : ℕ → p → ℝ) (r : ℕ → p → ℝ) (N t : ℕ)
    (q : ((Fin N × m) ⊕ (Fin N × p)) ⊕ p) :
    ioHistoryActionVec u y r N t (Sum.inl q) = ioHistoryVec u y r N t q := rfl

@[simp, grind =]
lemma ioHistoryActionVec_inr {m p : Type*}
    (u : ℕ → m → ℝ) (y : ℕ → p → ℝ) (r : ℕ → p → ℝ) (N t : ℕ) (j : m) :
    ioHistoryActionVec u y r N t (Sum.inr j) = u t j := rfl

/-- Block-diagonal state-action lifting matrix `diag(M, I_m) = [[M, 0], [0, 1]]` mapping
`[\bar{u}; \bar{y}; r; u]` to `[M [\bar{u}; \bar{y}; r]; u]`. -/
def ioLiftingMatrix {α β m : Type*} [DecidableEq m] (M : Matrix α β ℝ) :
    Matrix (α ⊕ m) (β ⊕ m) ℝ :=
  Matrix.fromBlocks M 0 0 (1 : Matrix m m ℝ)

/-- Definitional unfolding of `ioLiftingMatrix`. -/
theorem ioLiftingMatrix_def {α β m : Type*} [DecidableEq m] (M : Matrix α β ℝ) :
    ioLiftingMatrix (m := m) M = Matrix.fromBlocks M 0 0 (1 : Matrix m m ℝ) := rfl

@[simp, grind =]
lemma ioLiftingMatrix_inl_inl {α β m : Type*} [DecidableEq m] (M : Matrix α β ℝ) (i : α) (j : β) :
    ioLiftingMatrix (m := m) M (Sum.inl i) (Sum.inl j) = M i j := rfl

@[simp, grind =]
lemma ioLiftingMatrix_inl_inr {α β m : Type*} [DecidableEq m] (M : Matrix α β ℝ) (i : α) (j : m) :
    ioLiftingMatrix M (Sum.inl i) (Sum.inr j) = 0 := rfl

@[simp, grind =]
lemma ioLiftingMatrix_inr_inl {α β m : Type*} [DecidableEq m] (M : Matrix α β ℝ) (i : m) (j : β) :
    ioLiftingMatrix M (Sum.inr i) (Sum.inl j) = 0 := rfl

@[simp, grind =]
lemma ioLiftingMatrix_inr_inr {α β m : Type*} [DecidableEq m] (M : Matrix α β ℝ) (i j : m) :
    ioLiftingMatrix M (Sum.inr i) (Sum.inr j) = (1 : Matrix m m ℝ) i j := rfl

/-- Action of `ioLiftingMatrix M` on a partitioned vector `Sum.elim z u`. -/
theorem ioLiftingMatrix_mulVec_sumElim {α β m : Type*} [Fintype β] [Fintype m] [DecidableEq m]
    (M : Matrix α β ℝ) (z : β → ℝ) (u : m → ℝ) :
    ioLiftingMatrix M *ᵥ Sum.elim z u = augStateAction (M *ᵥ z) u := by
  ext i
  cases i with
  | inl a => simp [ioLiftingMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  | inr b =>
    simp [ioLiftingMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- Action of `ioLiftingMatrix M` on `ioHistoryActionVec u y r N t`. -/
theorem ioLiftingMatrix_mulVec_ioHistoryActionVec {α m p : Type*}
    [Fintype m] [DecidableEq m] [Fintype p] {N : ℕ}
    (M : Matrix α (((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ℝ)
    (u : ℕ → m → ℝ) (y : ℕ → p → ℝ) (r : ℕ → p → ℝ) (t : ℕ) :
    ioLiftingMatrix M *ᵥ ioHistoryActionVec u y r N t =
      augStateAction (M *ᵥ ioHistoryVec u y r N t) (u t) :=
  ioLiftingMatrix_mulVec_sumElim M (ioHistoryVec u y r N t) (u t)

/-- Lifted input-output Q-function kernel matrix
`\bar{H} = diag(M, I_m)ᵀ H diag(M, I_m)` (`\eqref{kernel}`). -/
def ioKernelMatrix {α β m : Type*} [Fintype α] [Fintype m] [DecidableEq m]
    (M : Matrix α β ℝ) (H : Matrix (α ⊕ m) (α ⊕ m) ℝ) : Matrix (β ⊕ m) (β ⊕ m) ℝ :=
  (ioLiftingMatrix M)ᵀ * H * ioLiftingMatrix M

/-- Definitional unfolding of `ioKernelMatrix`. -/
theorem ioKernelMatrix_def {α β m : Type*} [Fintype α] [Fintype m] [DecidableEq m]
    (M : Matrix α β ℝ) (H : Matrix (α ⊕ m) (α ⊕ m) ℝ) :
    ioKernelMatrix M H = (ioLiftingMatrix M)ᵀ * H * ioLiftingMatrix M := rfl

/-- Pullback identity for the quadratic form of `ioKernelMatrix M H`:
`[z; u]ᵀ \bar{H} [z; u] = [M z; u]ᵀ H [M z; u]`. -/
theorem quadForm_ioKernelMatrix {α β m : Type*}
    [Fintype α] [Fintype β] [Fintype m] [DecidableEq m]
    (M : Matrix α β ℝ) (H : Matrix (α ⊕ m) (α ⊕ m) ℝ) (z : β → ℝ) (u : m → ℝ) :
    Sum.elim z u ⬝ᵥ (ioKernelMatrix M H *ᵥ Sum.elim z u) =
      augStateAction (M *ᵥ z) u ⬝ᵥ (H *ᵥ augStateAction (M *ᵥ z) u) := by
  rw [ioKernelMatrix_def, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose, ioLiftingMatrix_mulVec_sumElim]

/-- **Exact input-output Q-function equivalence** (`\eqref{final_quad_form}`): when `(A, C)` is
observable, `Fintype.card n ≤ N`, and `N ≤ t`, the lifted quadratic form
`\bar{Z}(t)ᵀ \bar{H} \bar{Z}(t)` along the trajectory equals `Z(t)ᵀ H Z(t)`. -/
theorem ioHistoryActionVec_quad_eq {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} (B : Matrix n m ℝ) {C : Matrix p n ℝ} (F : Matrix p p ℝ)
    (H : Matrix ((n ⊕ p) ⊕ m) ((n ⊕ p) ⊕ m) ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (r₀ : p → ℝ) {N t : ℕ}
    (hobs : IsObservable A C) (hN : Fintype.card n ≤ N) (ht : N ≤ t) :
    ioHistoryActionVec u
        (fun s ↦ C *ᵥ controlTrajectory A B x₀ u s)
        (fun s ↦ (F ^ s) *ᵥ r₀) N t ⬝ᵥ
      (ioKernelMatrix (ioStateReconstructionMatrix A B C F N) H *ᵥ
        ioHistoryActionVec u
          (fun s ↦ C *ᵥ controlTrajectory A B x₀ u s)
          (fun s ↦ (F ^ s) *ᵥ r₀) N t) =
    augStateAction (Sum.elim (controlTrajectory A B x₀ u t) ((F ^ t) *ᵥ r₀)) (u t) ⬝ᵥ
      (H *ᵥ
        augStateAction (Sum.elim (controlTrajectory A B x₀ u t) ((F ^ t) *ᵥ r₀)) (u t)) := by
  rw [ioHistoryActionVec_def, quadForm_ioKernelMatrix,
    ← augState_eq_ioStateReconstructionMatrix_mulVec B F x₀ u r₀ hobs hN ht]

end LiftedIOKernel

/-! ### 3. Block components of `\bar{H}` and optimal input-output control law -/

section OptimalIOControl

/-- Action-action block `H_{uu} : Matrix m m ℝ` of `\bar{H}`. -/
def ioKernelUU {m p : Type*} {N : ℕ}
    (Hbar : Matrix ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m)
      ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m) ℝ) : Matrix m m ℝ :=
  Hbar.submatrix Sum.inr Sum.inr

/-- Definitional unfolding of `ioKernelUU`. -/
theorem ioKernelUU_def {m p : Type*} {N : ℕ}
    (Hbar : Matrix ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m)
      ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m) ℝ) :
    ioKernelUU Hbar = Hbar.submatrix Sum.inr Sum.inr := rfl

@[simp, grind =]
lemma ioKernelUU_apply {m p : Type*} {N : ℕ}
    (Hbar : Matrix ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m)
      ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m) ℝ) (i j : m) :
    ioKernelUU Hbar i j = Hbar (Sum.inr i) (Sum.inr j) := rfl

/-- Action-past-input cross block `H_{u\bar{u}} : Matrix m (Fin N × m) ℝ` of `\bar{H}`. -/
def ioKernelUUbar {m p : Type*} {N : ℕ}
    (Hbar : Matrix ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m)
      ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m) ℝ) : Matrix m (Fin N × m) ℝ :=
  Hbar.submatrix Sum.inr (fun q ↦ Sum.inl (Sum.inl (Sum.inl q)))

/-- Definitional unfolding of `ioKernelUUbar`. -/
theorem ioKernelUUbar_def {m p : Type*} {N : ℕ}
    (Hbar : Matrix ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m)
      ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m) ℝ) :
    ioKernelUUbar Hbar =
      Hbar.submatrix Sum.inr (fun q ↦ Sum.inl (Sum.inl (Sum.inl q))) := rfl

@[simp, grind =]
lemma ioKernelUUbar_apply {m p : Type*} {N : ℕ}
    (Hbar : Matrix ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m)
      ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m) ℝ) (i : m) (q : Fin N × m) :
    ioKernelUUbar Hbar i q = Hbar (Sum.inr i) (Sum.inl (Sum.inl (Sum.inl q))) := rfl

/-- Action-past-output cross block `H_{u\bar{y}} : Matrix m (Fin N × p) ℝ` of `\bar{H}`. -/
def ioKernelUYbar {m p : Type*} {N : ℕ}
    (Hbar : Matrix ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m)
      ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m) ℝ) : Matrix m (Fin N × p) ℝ :=
  Hbar.submatrix Sum.inr (fun q ↦ Sum.inl (Sum.inl (Sum.inr q)))

/-- Definitional unfolding of `ioKernelUYbar`. -/
theorem ioKernelUYbar_def {m p : Type*} {N : ℕ}
    (Hbar : Matrix ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m)
      ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m) ℝ) :
    ioKernelUYbar Hbar =
      Hbar.submatrix Sum.inr (fun q ↦ Sum.inl (Sum.inl (Sum.inr q))) := rfl

@[simp, grind =]
lemma ioKernelUYbar_apply {m p : Type*} {N : ℕ}
    (Hbar : Matrix ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m)
      ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m) ℝ) (i : m) (q : Fin N × p) :
    ioKernelUYbar Hbar i q = Hbar (Sum.inr i) (Sum.inl (Sum.inl (Sum.inr q))) := rfl

/-- Action-reference cross block `H_{ur} : Matrix m p ℝ` of `\bar{H}`. -/
def ioKernelUR {m p : Type*} {N : ℕ}
    (Hbar : Matrix ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m)
      ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m) ℝ) : Matrix m p ℝ :=
  Hbar.submatrix Sum.inr (fun j ↦ Sum.inl (Sum.inr j))

/-- Definitional unfolding of `ioKernelUR`. -/
theorem ioKernelUR_def {m p : Type*} {N : ℕ}
    (Hbar : Matrix ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m)
      ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m) ℝ) :
    ioKernelUR Hbar = Hbar.submatrix Sum.inr (fun j ↦ Sum.inl (Sum.inr j)) := rfl

@[simp, grind =]
lemma ioKernelUR_apply {m p : Type*} {N : ℕ}
    (Hbar : Matrix ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m)
      ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m) ℝ) (i : m) (j : p) :
    ioKernelUR Hbar i j = Hbar (Sum.inr i) (Sum.inl (Sum.inr j)) := rfl

/-- Optimal input-output feedback control law (`\eqref{optimal_control_func}`):
`u*(t) = -H_{uu}⁻¹ (H_{u\bar{u}} \bar{u}(t - 1, t - N) + H_{u\bar{y}} \bar{y}(t - 1, t - N) +
H_{ur} r(t - N))`. -/
noncomputable def ioOptimalControl {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] {N : ℕ}
    (Hbar : Matrix ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m)
      ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m) ℝ)
    (u : ℕ → m → ℝ) (y : ℕ → p → ℝ) (r : ℕ → p → ℝ) (t : ℕ) : m → ℝ :=
  -((ioKernelUU Hbar)⁻¹ *ᵥ
    (ioKernelUUbar Hbar *ᵥ pastSignalStack u N t +
      ioKernelUYbar Hbar *ᵥ pastSignalStack y N t +
      ioKernelUR Hbar *ᵥ r (t - N)))

/-- Definitional unfolding of `ioOptimalControl`. -/
theorem ioOptimalControl_def {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] {N : ℕ}
    (Hbar : Matrix ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m)
      ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m) ℝ)
    (u : ℕ → m → ℝ) (y : ℕ → p → ℝ) (r : ℕ → p → ℝ) (t : ℕ) :
    ioOptimalControl Hbar u y r t =
      -((ioKernelUU Hbar)⁻¹ *ᵥ
        (ioKernelUUbar Hbar *ᵥ pastSignalStack u N t +
          ioKernelUYbar Hbar *ᵥ pastSignalStack y N t +
          ioKernelUR Hbar *ᵥ r (t - N))) := rfl

/-- Variational optimality of `ioOptimalControl` (`\eqref{optimal_control_func}`): when `\bar{H}`
is symmetric and its action-action block `H_{uu}` is positive definite, `u* = ioOptimalControl`
minimizes the quadratic action-value form `u' ↦ [z; u']ᵀ \bar{H} [z; u']` over all `u' : m → ℝ`. -/
theorem quadForm_ioOptimalControl_le {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m]
    {N : ℕ}
    {Hbar : Matrix ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m)
      ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m) ℝ}
    (hsymm : Hbar.IsSymm) (hpos : (ioKernelUU Hbar).PosDef)
    (u : ℕ → m → ℝ) (y : ℕ → p → ℝ) (r : ℕ → p → ℝ) (t : ℕ) (u' : m → ℝ) :
    let z := ioHistoryVec u y r N t
    let uStar := ioOptimalControl Hbar u y r t
    Sum.elim z uStar ⬝ᵥ (Hbar *ᵥ Sum.elim z uStar) ≤ Sum.elim z u' ⬝ᵥ (Hbar *ᵥ Sum.elim z u') := by
  intro z uStar
  let Huu := ioKernelUU Hbar
  let Huz : Matrix m (((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ℝ := Hbar.submatrix Sum.inr Sum.inl
  let Hzz : Matrix (((Fin N × m) ⊕ (Fin N × p)) ⊕ p)
      (((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ℝ := Hbar.submatrix Sum.inl Sum.inl
  have hHuz_mul : Huz *ᵥ z =
      ioKernelUUbar Hbar *ᵥ pastSignalStack u N t +
        ioKernelUYbar Hbar *ᵥ pastSignalStack y N t +
        ioKernelUR Hbar *ᵥ r (t - N) := by
    ext i
    simp only [Huz, z, ioHistoryVec_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      submatrix_apply, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, ioKernelUUbar_apply,
      ioKernelUYbar_apply, ioKernelUR_apply]
  have hunit : IsUnit Huu.det := (Matrix.isUnit_iff_isUnit_det Huu).mp hpos.isUnit
  have huStar_eq : Huu *ᵥ uStar = -(Huz *ᵥ z) := by
    simp only [uStar, ioOptimalControl_def, Huu, hHuz_mul, mulVec_neg, mulVec_mulVec]
    rw [Matrix.mul_nonsing_inv (A := Huu) hunit, one_mulVec]
  have hquad : ∀ v : m → ℝ,
      Sum.elim z v ⬝ᵥ (Hbar *ᵥ Sum.elim z v) =
        z ⬝ᵥ (Hzz *ᵥ z) + 2 * (v ⬝ᵥ (Huz *ᵥ z)) + v ⬝ᵥ (Huu *ᵥ v) := by
    intro v
    let Z := ((Fin N × m) ⊕ (Fin N × p)) ⊕ p
    have hL : ∀ i : Z, (Hbar *ᵥ Sum.elim z v) (Sum.inl i) =
        (Hzz *ᵥ z) i + ∑ j : m, Hbar (Sum.inl i) (Sum.inr j) * v j := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Hzz, submatrix_apply]
    have hR : ∀ j : m, (Hbar *ᵥ Sum.elim z v) (Sum.inr j) =
        (Huz *ᵥ z) j + (Huu *ᵥ v) j := fun j ↦ by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Huz, Huu, submatrix_apply, ioKernelUU_apply]
    have hcross :
        (∑ i : Z, z i * ∑ j : m, Hbar (Sum.inl i) (Sum.inr j) * v j) =
          v ⬝ᵥ (Huz *ᵥ z) := by
      simp only [dotProduct, Matrix.mulVec, Huz, submatrix_apply, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : Hbar (Sum.inl i) (Sum.inr j) = Hbar (Sum.inr j) (Sum.inl i) := by
        simpa using congrFun (congrFun hsymm.eq (Sum.inr j)) (Sum.inl i)
      rw [hij]
      ring
    rw [dotProduct, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, hL, hR, mul_add, Finset.sum_add_distrib]
    change z ⬝ᵥ (Hzz *ᵥ z) +
        (∑ i : Z, z i * ∑ j : m, Hbar (Sum.inl i) (Sum.inr j) * v j) +
        (v ⬝ᵥ (Huz *ᵥ z) + v ⬝ᵥ (Huu *ᵥ v)) = _
    rw [hcross]
    ring
  have hdiff :
      Sum.elim z u' ⬝ᵥ (Hbar *ᵥ Sum.elim z u') - Sum.elim z uStar ⬝ᵥ (Hbar *ᵥ Sum.elim z uStar) =
        (u' - uStar) ⬝ᵥ (Huu *ᵥ (u' - uStar)) := by
    rw [hquad u', hquad uStar]
    have hsym_Huu : ∀ a b : m → ℝ, a ⬝ᵥ (Huu *ᵥ b) = b ⬝ᵥ (Huu *ᵥ a) := by
      intro a b
      have hHuu_symm : Huu.IsSymm := hsymm.submatrix Sum.inr
      calc
        a ⬝ᵥ (Huu *ᵥ b) = a ⬝ᵥ (Huuᵀ *ᵥ b) := by rw [hHuu_symm.eq]
        _ = (a ᵥ* Huuᵀ) ⬝ᵥ b := by rw [dotProduct_mulVec]
        _ = (Huu *ᵥ a) ⬝ᵥ b := by rw [vecMul_transpose]
        _ = b ⬝ᵥ (Huu *ᵥ a) := dotProduct_comm _ _
    have hlin1 : (u' - uStar) ⬝ᵥ (Huu *ᵥ (u' - uStar)) =
        u' ⬝ᵥ (Huu *ᵥ u') - u' ⬝ᵥ (Huu *ᵥ uStar) -
          uStar ⬝ᵥ (Huu *ᵥ u') + uStar ⬝ᵥ (Huu *ᵥ uStar) := by
      simp only [sub_dotProduct, mulVec_sub, dotProduct_sub]
      ring
    rw [hlin1, hsym_Huu uStar u', huStar_eq, dotProduct_neg, dotProduct_neg]
    ring
  have hnonneg : 0 ≤ (u' - uStar) ⬝ᵥ (Huu *ᵥ (u' - uStar)) := by
    simpa only [star_trivial] using hpos.posSemidef.dotProduct_mulVec_nonneg (u' - uStar)
  linarith

private lemma ioKernelUU_ioKernelMatrix {α β m : Type*}
    [Fintype α] [Fintype m] [DecidableEq m]
    (M : Matrix α β ℝ) (H : Matrix (α ⊕ m) (α ⊕ m) ℝ) :
    (ioKernelMatrix M H).submatrix Sum.inr Sum.inr = H.submatrix Sum.inr Sum.inr := by
  classical
  ext i j
  simp only [submatrix_apply, ioKernelMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type,
    transpose_apply, ioLiftingMatrix_inl_inr, ioLiftingMatrix_inr_inr, zero_mul, mul_zero,
    Finset.sum_const_zero, zero_add, Matrix.one_apply, ite_mul, one_mul, mul_ite, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma ioKernelCross_ioKernelMatrix {α m p : Type*}
    [Fintype α] [Fintype m] [DecidableEq m] [Fintype p] {N : ℕ}
    (M : Matrix α (((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ℝ)
    (H : Matrix (α ⊕ m) (α ⊕ m) ℝ)
    (u : ℕ → m → ℝ) (y : ℕ → p → ℝ) (r : ℕ → p → ℝ) (t : ℕ) :
    ioKernelUUbar (ioKernelMatrix M H) *ᵥ pastSignalStack u N t +
        ioKernelUYbar (ioKernelMatrix M H) *ᵥ pastSignalStack y N t +
        ioKernelUR (ioKernelMatrix M H) *ᵥ r (t - N) =
      H.submatrix Sum.inr Sum.inl *ᵥ (M *ᵥ ioHistoryVec u y r N t) := by
  classical
  ext i
  let v := ioHistoryVec u y r N t
  have hL : ioLiftingMatrix M *ᵥ Sum.elim v (0 : m → ℝ) = Sum.elim (M *ᵥ v) 0 := by
    simpa [augStateAction_def] using ioLiftingMatrix_mulVec_sumElim M v 0
  have h1 :
      (ioKernelUUbar (ioKernelMatrix M H) *ᵥ pastSignalStack u N t +
          ioKernelUYbar (ioKernelMatrix M H) *ᵥ pastSignalStack y N t +
          ioKernelUR (ioKernelMatrix M H) *ᵥ r (t - N)) i =
        (ioKernelMatrix M H *ᵥ Sum.elim v 0) (Sum.inr i) := by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ioKernelUUbar_apply,
      ioKernelUYbar_apply, ioKernelUR_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, v, ioHistoryVec_inl_inl,
      ioHistoryVec_inl_inr, ioHistoryVec_inr]
  have h2 :
      (ioKernelMatrix M H *ᵥ Sum.elim v 0) (Sum.inr i) =
        (H.submatrix Sum.inr Sum.inl *ᵥ (M *ᵥ v)) i := by
    rw [ioKernelMatrix_def, ← mulVec_mulVec, ← mulVec_mulVec, hL]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, transpose_apply,
      ioLiftingMatrix_inl_inr, ioLiftingMatrix_inr_inr, Matrix.one_apply]
  exact h1.trans h2

/-- **Equivalence of model-free input-output control and model-based augmented state feedback**
(`\eqref{optimal_control_func}`): when `\bar{H}` is the lifted kernel of
`qKernelMatrix T B₁ Q₁ R γ P` along `M = ioStateReconstructionMatrix A B C F N`, `(A, C)` is
observable, `Fintype.card n ≤ N`, and `N ≤ t`, `ioOptimalControl` equals
`-(R + γ B₁ᵀ P B₁)⁻¹ (γ B₁ᵀ P T) [x(t); r(t)]`. -/
theorem ioOptimalControl_eq_stateFeedback {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} (B : Matrix n m ℝ) {C : Matrix p n ℝ} (F : Matrix p p ℝ)
    (Q₁ : Matrix (n ⊕ p) (n ⊕ p) ℝ) (R : Matrix m m ℝ) (γ : ℝ)
    (P : Matrix (n ⊕ p) (n ⊕ p) ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (r₀ : p → ℝ) {N t : ℕ}
    (hobs : IsObservable A C) (hN : Fintype.card n ≤ N) (ht : N ≤ t) :
    let T : Matrix (n ⊕ p) (n ⊕ p) ℝ := Matrix.fromBlocks A 0 0 F
    let B₁ : Matrix (n ⊕ p) m ℝ := Matrix.fromRows B 0
    let Hbar := ioKernelMatrix (ioStateReconstructionMatrix A B C F N)
      (qKernelMatrix T B₁ Q₁ R γ P)
    ioOptimalControl Hbar u
        (fun s ↦ C *ᵥ controlTrajectory A B x₀ u s)
        (fun s ↦ (F ^ s) *ᵥ r₀) t =
      -(((R + γ • (B₁ᵀ * P * B₁))⁻¹ * (γ • (B₁ᵀ * P * T))) *ᵥ
        Sum.elim (controlTrajectory A B x₀ u t) ((F ^ t) *ᵥ r₀)) := by
  intro T B₁ Hbar
  rw [ioOptimalControl_def]
  have hHuu : ioKernelUU Hbar = R + γ • (B₁ᵀ * P * B₁) := by
    rw [ioKernelUU_def, ioKernelUU_ioKernelMatrix]
    ext i j
    rfl
  have hcross := ioKernelCross_ioKernelMatrix
    (ioStateReconstructionMatrix A B C F N) (qKernelMatrix T B₁ Q₁ R γ P)
    u (fun s ↦ C *ᵥ controlTrajectory A B x₀ u s) (fun s ↦ (F ^ s) *ᵥ r₀) t
  have hHuz : (qKernelMatrix T B₁ Q₁ R γ P).submatrix Sum.inr Sum.inl = γ • (B₁ᵀ * P * T) := by
    ext i j
    rfl
  rw [hHuu, hcross, hHuz,
    ← augState_eq_ioStateReconstructionMatrix_mulVec B F x₀ u r₀ hobs hN ht, mulVec_mulVec]

end OptimalIOControl

/-! ### 4. Column-stacking vectorization and Kronecker product identity -/

section KroneckerVectorization

/-- Column-stacking vectorization `vec(H) : (κ × ι) → ℝ` of `H : Matrix ι κ ℝ`, placing entry
`H i j` at `(j, i)`. -/
def vecMatrix {ι κ : Type*} (H : Matrix ι κ ℝ) : (κ × ι) → ℝ :=
  fun p ↦ H p.2 p.1

/-- Definitional unfolding of `vecMatrix`. -/
theorem vecMatrix_def {ι κ : Type*} (H : Matrix ι κ ℝ) :
    vecMatrix H = fun p ↦ H p.2 p.1 := rfl

@[simp, grind =]
lemma vecMatrix_apply {ι κ : Type*} (H : Matrix ι κ ℝ) (p : κ × ι) :
    vecMatrix H p = H p.2 p.1 := rfl

/-- Kronecker self-row vector `zᵀ ⊗ zᵀ : (ι × ι) → ℝ` sending `(j, i)` to `z j * z i`. -/
def kroneckerSelfRow {ι : Type*} (z : ι → ℝ) : (ι × ι) → ℝ :=
  fun p ↦ z p.1 * z p.2

/-- Definitional unfolding of `kroneckerSelfRow`. -/
theorem kroneckerSelfRow_def {ι : Type*} (z : ι → ℝ) :
    kroneckerSelfRow z = fun p ↦ z p.1 * z p.2 := rfl

@[simp, grind =]
lemma kroneckerSelfRow_apply {ι : Type*} (z : ι → ℝ) (p : ι × ι) :
    kroneckerSelfRow z p = z p.1 * z p.2 := rfl

/-- Bridge between `kroneckerSelfRow z` and Mathlib's Kronecker product `Matrix.kronecker` of row
vectors `zᵀ ⊗ₖ zᵀ`. -/
theorem kroneckerSelfRow_eq_rowVec_kronecker {ι : Type*} (z : ι → ℝ) :
    kroneckerSelfRow z =
      (Matrix.kronecker
        (Matrix.of (fun (_ : Unit) (j : ι) ↦ z j))
        (Matrix.of (fun (_ : Unit) (j : ι) ↦ z j))) ((), ()) := by
  ext ⟨j, i⟩
  simp [kroneckerSelfRow_apply]

/-- **Kronecker product vectorization identity** (`\eqref{pe_step}`):
`zᵀ H z = (zᵀ ⊗ zᵀ) vec(H)` for every matrix `H : Matrix ι ι ℝ` and vector `z : ι → ℝ`. -/
theorem quadForm_eq_kroneckerSelfRow_dotProduct_vecMatrix {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℝ) (z : ι → ℝ) :
    z ⬝ᵥ (H *ᵥ z) = kroneckerSelfRow z ⬝ᵥ vecMatrix H := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, kroneckerSelfRow_apply,
    vecMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Vectorized input-output Bellman equation** (`\eqref{bellman_output}`, `\eqref{pe_step}`):
rewriting the quadratic Bellman equation in `\bar{Z}(t)` linearly in `vec(\bar{H})`. -/
theorem bellman_ioHistoryActionVec_kronecker {m p : Type*} [Fintype m] [Fintype p] {N : ℕ}
    (Hbar : Matrix ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m)
      ((((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ⊕ m) ℝ)
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (γ : ℝ)
    (u : ℕ → m → ℝ) (y : ℕ → p → ℝ) (r : ℕ → p → ℝ) (t : ℕ)
    (hbellman :
      ioHistoryActionVec u y r N t ⬝ᵥ (Hbar *ᵥ ioHistoryActionVec u y r N t) =
        lqtStageCost Q R (y t) (r t) (u t) +
          γ * (ioHistoryActionVec u y r N (t + 1) ⬝ᵥ
            (Hbar *ᵥ ioHistoryActionVec u y r N (t + 1)))) :
    kroneckerSelfRow (ioHistoryActionVec u y r N t) ⬝ᵥ vecMatrix Hbar =
      lqtStageCost Q R (y t) (r t) (u t) +
        γ * (kroneckerSelfRow (ioHistoryActionVec u y r N (t + 1)) ⬝ᵥ vecMatrix Hbar) := by
  rw [← quadForm_eq_kroneckerSelfRow_dotProduct_vecMatrix,
    ← quadForm_eq_kroneckerSelfRow_dotProduct_vecMatrix]
  exact hbellman

end KroneckerVectorization

/-! ### 5. Algorithm 2: Regularized Least Squares (RLS) policy evaluation -/

section RLSPolicyEvaluation

/-- Data regressor matrix `\Phi` stacking Kronecker rows `K_Z(s) = z(s)ᵀ ⊗ z(s)ᵀ` across
samples `s : idx`. -/
def rlsRegressorMatrix {idx ι : Type*} (Zs : idx → ι → ℝ) : Matrix idx (ι × ι) ℝ :=
  Matrix.of fun s p ↦ kroneckerSelfRow (Zs s) p

/-- Definitional unfolding of `rlsRegressorMatrix`. -/
theorem rlsRegressorMatrix_def {idx ι : Type*} (Zs : idx → ι → ℝ) :
    rlsRegressorMatrix Zs = Matrix.of fun s p ↦ kroneckerSelfRow (Zs s) p := rfl

@[simp, grind =]
lemma rlsRegressorMatrix_apply {idx ι : Type*} (Zs : idx → ι → ℝ) (s : idx) (p : ι × ι) :
    rlsRegressorMatrix Zs s p = kroneckerSelfRow (Zs s) p := rfl

/-- Unregularized RLS normal-equation design matrix `L = \sum_s K_Z(s)ᵀ K_Z(s) = \Phiᵀ \Phi`
(`Algorithm 2`, Step 6). -/
def rlsDesignMatrix {idx ι : Type*} [Fintype idx] (Zs : idx → ι → ℝ) :
    Matrix (ι × ι) (ι × ι) ℝ :=
  (rlsRegressorMatrix Zs)ᵀ * rlsRegressorMatrix Zs

/-- Definitional unfolding of `rlsDesignMatrix`. -/
theorem rlsDesignMatrix_def {idx ι : Type*} [Fintype idx] (Zs : idx → ι → ℝ) :
    rlsDesignMatrix Zs = (rlsRegressorMatrix Zs)ᵀ * rlsRegressorMatrix Zs := rfl

@[simp, grind =]
lemma rlsDesignMatrix_apply {idx ι : Type*} [Fintype idx] (Zs : idx → ι → ℝ)
    (p q : ι × ι) :
    rlsDesignMatrix Zs p q =
      ∑ s : idx, kroneckerSelfRow (Zs s) p * kroneckerSelfRow (Zs s) q := by
  simp [rlsDesignMatrix_def, Matrix.mul_apply]

/-- RLS right-hand-side target vector `R = \sum_s K_Z(s)ᵀ c(s) = \Phiᵀ c`
(`Algorithm 2`, Step 6). -/
def rlsRhsVec {idx ι : Type*} [Fintype idx] (Zs : idx → ι → ℝ) (cs : idx → ℝ) :
    (ι × ι) → ℝ :=
  (rlsRegressorMatrix Zs)ᵀ *ᵥ cs

/-- Definitional unfolding of `rlsRhsVec`. -/
theorem rlsRhsVec_def {idx ι : Type*} [Fintype idx] (Zs : idx → ι → ℝ) (cs : idx → ℝ) :
    rlsRhsVec Zs cs = (rlsRegressorMatrix Zs)ᵀ *ᵥ cs := rfl

@[simp, grind =]
lemma rlsRhsVec_apply {idx ι : Type*} [Fintype idx] (Zs : idx → ι → ℝ) (cs : idx → ℝ)
    (p : ι × ι) :
    rlsRhsVec Zs cs p = ∑ s : idx, kroneckerSelfRow (Zs s) p * cs s := by
  simp [rlsRhsVec_def, Matrix.mulVec, dotProduct]

/-- Regularized RLS design matrix `L_r = L + \mu I` (`Algorithm 2`, Step 7). -/
def rlsRegMatrix {idx ι : Type*} [Fintype idx] [DecidableEq ι]
    (Zs : idx → ι → ℝ) (μ : ℝ) : Matrix (ι × ι) (ι × ι) ℝ :=
  rlsDesignMatrix Zs + μ • (1 : Matrix (ι × ι) (ι × ι) ℝ)

/-- Definitional unfolding of `rlsRegMatrix`. -/
theorem rlsRegMatrix_def {idx ι : Type*} [Fintype idx] [DecidableEq ι]
    (Zs : idx → ι → ℝ) (μ : ℝ) :
    rlsRegMatrix Zs μ = rlsDesignMatrix Zs + μ • (1 : Matrix (ι × ι) (ι × ι) ℝ) := rfl

/-- Regularized Least Squares parameter estimate `vec(H^{i+1}) = L_r⁻¹ R`
(`Algorithm 2`, Step 8). -/
noncomputable def rlsEstimate {idx ι : Type*} [Fintype idx] [Fintype ι] [DecidableEq ι]
    (Zs : idx → ι → ℝ) (cs : idx → ℝ) (μ : ℝ) : (ι × ι) → ℝ :=
  (rlsRegMatrix Zs μ)⁻¹ *ᵥ rlsRhsVec Zs cs

/-- Definitional unfolding of `rlsEstimate`. -/
theorem rlsEstimate_def {idx ι : Type*} [Fintype idx] [Fintype ι] [DecidableEq ι]
    (Zs : idx → ι → ℝ) (cs : idx → ℝ) (μ : ℝ) :
    rlsEstimate Zs cs μ = (rlsRegMatrix Zs μ)⁻¹ *ᵥ rlsRhsVec Zs cs := rfl

/-- The unregularized design matrix `L = \Phiᵀ \Phi` is positive semidefinite for every dataset
`Zs`. -/
theorem posSemidef_rlsDesignMatrix {idx ι : Type*} [Fintype idx] [Finite ι]
    (Zs : idx → ι → ℝ) :
    (rlsDesignMatrix Zs).PosSemidef := by
  rw [rlsDesignMatrix_def]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (rlsRegressorMatrix Zs)

/-- For every strictly positive regularization parameter `0 < \mu`, the regularized matrix
`L_r = L + \mu I` is positive definite. -/
theorem posDef_rlsRegMatrix {idx ι : Type*} [Fintype idx] [Finite ι] [DecidableEq ι]
    (Zs : idx → ι → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    (rlsRegMatrix Zs μ).PosDef := by
  have := Fintype.ofFinite ι
  rw [rlsRegMatrix_def, add_comm]
  exact (Matrix.PosDef.one.smul hμ).add_posSemidef (posSemidef_rlsDesignMatrix Zs)

/-- For every strictly positive regularization parameter `0 < \mu`, the regularized matrix
`L_r = L + \mu I` is invertible (`IsUnit`). -/
theorem isUnit_rlsRegMatrix {idx ι : Type*} [Fintype idx] [Fintype ι] [DecidableEq ι]
    (Zs : idx → ι → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    IsUnit (rlsRegMatrix Zs μ) :=
  (posDef_rlsRegMatrix Zs hμ).isUnit

/-- Normal equation `(L + \mu I) \theta^* = R` satisfied by `rlsEstimate Zs cs \mu` whenever
`0 < \mu`. -/
theorem rlsRegMatrix_mulVec_rlsEstimate {idx ι : Type*} [Fintype idx] [Fintype ι] [DecidableEq ι]
    (Zs : idx → ι → ℝ) (cs : idx → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    rlsRegMatrix Zs μ *ᵥ rlsEstimate Zs cs μ = rlsRhsVec Zs cs := by
  have hunit : IsUnit (rlsRegMatrix Zs μ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_rlsRegMatrix Zs hμ)
  rw [rlsEstimate_def, mulVec_mulVec, Matrix.mul_nonsing_inv (A := rlsRegMatrix Zs μ) hunit,
    one_mulVec]

/-- Ridge-regression least-squares objective
`J_\mu(\theta) = \sum_s (K_Z(s) \theta - c(s))^2 + \mu \thetaᵀ \theta` minimized by
`rlsEstimate Zs cs \mu`. -/
def rlsObjective {idx ι : Type*} [Fintype idx] [Fintype ι]
    (Zs : idx → ι → ℝ) (cs : idx → ℝ) (μ : ℝ) (θ : (ι × ι) → ℝ) : ℝ :=
  ∑ s : idx, (kroneckerSelfRow (Zs s) ⬝ᵥ θ - cs s) ^ 2 + μ * (θ ⬝ᵥ θ)

/-- Definitional unfolding of `rlsObjective`. -/
theorem rlsObjective_def {idx ι : Type*} [Fintype idx] [Fintype ι]
    (Zs : idx → ι → ℝ) (cs : idx → ℝ) (μ : ℝ) (θ : (ι × ι) → ℝ) :
    rlsObjective Zs cs μ θ =
      ∑ s : idx, (kroneckerSelfRow (Zs s) ⬝ᵥ θ - cs s) ^ 2 + μ * (θ ⬝ᵥ θ) := rfl

private lemma dotProduct_rlsDesignMatrix_mulVec {idx ι : Type*} [Fintype idx] [Fintype ι]
    (Zs : idx → ι → ℝ) (w v : (ι × ι) → ℝ) :
    w ⬝ᵥ (rlsDesignMatrix Zs *ᵥ v) =
      ∑ s : idx, (kroneckerSelfRow (Zs s) ⬝ᵥ w) * (kroneckerSelfRow (Zs s) ⬝ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, rlsDesignMatrix_apply]
  have hstep : ∀ p : ι × ι,
      w p * ∑ q : ι × ι,
          (∑ s : idx, kroneckerSelfRow (Zs s) p * kroneckerSelfRow (Zs s) q) * v q =
        ∑ s : idx, ∑ q : ι × ι,
          (kroneckerSelfRow (Zs s) p * w p) * (kroneckerSelfRow (Zs s) q * v q) := by
    intro p
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  simp_rw [hstep]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_mul_sum]

private lemma dotProduct_rlsRhsVec {idx ι : Type*} [Fintype idx] [Fintype ι]
    (Zs : idx → ι → ℝ) (cs : idx → ℝ) (w : (ι × ι) → ℝ) :
    w ⬝ᵥ rlsRhsVec Zs cs = ∑ s : idx, cs s * (kroneckerSelfRow (Zs s) ⬝ᵥ w) := by
  simp only [dotProduct, rlsRhsVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  ring

private lemma dotProduct_rlsRegMatrix_mulVec {idx ι : Type*} [Fintype idx] [Fintype ι]
    [DecidableEq ι] (Zs : idx → ι → ℝ) (μ : ℝ) (w v : (ι × ι) → ℝ) :
    w ⬝ᵥ (rlsRegMatrix Zs μ *ᵥ v) =
      (∑ s : idx, (kroneckerSelfRow (Zs s) ⬝ᵥ w) * (kroneckerSelfRow (Zs s) ⬝ᵥ v)) +
        μ * (w ⬝ᵥ v) := by
  rw [rlsRegMatrix_def, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, dotProduct_rlsDesignMatrix_mulVec]

/-- **Variational ridge-regression optimality of `rlsEstimate`** (`Algorithm 2`, Steps 6–8):
for `0 < \mu`, `\theta^* = rlsEstimate Zs cs \mu` globally minimizes `rlsObjective Zs cs \mu`
over all `\theta : (ι × ι) → ℝ`. -/
theorem rlsObjective_rlsEstimate_le {idx ι : Type*} [Fintype idx] [Fintype ι] [DecidableEq ι]
    (Zs : idx → ι → ℝ) (cs : idx → ℝ) {μ : ℝ} (hμ : 0 < μ) (θ : (ι × ι) → ℝ) :
    rlsObjective Zs cs μ (rlsEstimate Zs cs μ) ≤ rlsObjective Zs cs μ θ := by
  set θStar := rlsEstimate Zs cs μ
  set δ := θ - θStar
  have hθ : θ = θStar + δ := by
    ext p
    simp [δ]
  have hcross :
      (∑ s : idx, (kroneckerSelfRow (Zs s) ⬝ᵥ θStar - cs s) * (kroneckerSelfRow (Zs s) ⬝ᵥ δ)) +
        μ * (δ ⬝ᵥ θStar) = 0 := by
    have hnorm : δ ⬝ᵥ (rlsRegMatrix Zs μ *ᵥ θStar) = δ ⬝ᵥ rlsRhsVec Zs cs :=
      congrArg (dotProduct δ) (rlsRegMatrix_mulVec_rlsEstimate Zs cs hμ)
    rw [dotProduct_rlsRegMatrix_mulVec, dotProduct_rlsRhsVec] at hnorm
    have hcomm : ∀ s : idx,
        (kroneckerSelfRow (Zs s) ⬝ᵥ δ) * (kroneckerSelfRow (Zs s) ⬝ᵥ θStar) =
          (kroneckerSelfRow (Zs s) ⬝ᵥ θStar) * (kroneckerSelfRow (Zs s) ⬝ᵥ δ) :=
      fun s ↦ mul_comm _ _
    simp_rw [hcomm] at hnorm
    simp only [sub_mul, Finset.sum_sub_distrib]
    linarith
  have hexpand :
      rlsObjective Zs cs μ θ =
        rlsObjective Zs cs μ θStar + δ ⬝ᵥ (rlsRegMatrix Zs μ *ᵥ δ) := by
    rw [hθ, rlsObjective_def, rlsObjective_def, dotProduct_rlsRegMatrix_mulVec]
    have hsq :
        (∑ s : idx, (kroneckerSelfRow (Zs s) ⬝ᵥ (θStar + δ) - cs s) ^ 2) =
          (∑ s : idx, (kroneckerSelfRow (Zs s) ⬝ᵥ θStar - cs s) ^ 2) +
            2 * (∑ s : idx, (kroneckerSelfRow (Zs s) ⬝ᵥ θStar - cs s) *
              (kroneckerSelfRow (Zs s) ⬝ᵥ δ)) +
            ∑ s : idx, (kroneckerSelfRow (Zs s) ⬝ᵥ δ) ^ 2 := by
      simp only [dotProduct_add]
      have hterm : ∀ s : idx,
          (kroneckerSelfRow (Zs s) ⬝ᵥ θStar + kroneckerSelfRow (Zs s) ⬝ᵥ δ - cs s) ^ 2 =
            (kroneckerSelfRow (Zs s) ⬝ᵥ θStar - cs s) ^ 2 +
              2 * ((kroneckerSelfRow (Zs s) ⬝ᵥ θStar - cs s) *
                (kroneckerSelfRow (Zs s) ⬝ᵥ δ)) +
              (kroneckerSelfRow (Zs s) ⬝ᵥ δ) ^ 2 := fun s ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.mul_sum]
    have hnorm_sq : (θStar + δ) ⬝ᵥ (θStar + δ) =
        θStar ⬝ᵥ θStar + 2 * (δ ⬝ᵥ θStar) + δ ⬝ᵥ δ := by
      simp only [dotProduct_add, add_dotProduct, dotProduct_comm θStar δ]
      ring
    rw [hsq, hnorm_sq]
    simp only [sq]
    linarith
  have hnonneg : 0 ≤ δ ⬝ᵥ (rlsRegMatrix Zs μ *ᵥ δ) := by
    simpa only [star_trivial] using
      (posDef_rlsRegMatrix Zs hμ).posSemidef.dotProduct_mulVec_nonneg δ
  linarith

end RLSPolicyEvaluation

end Papers.arxiv_2310_03599
