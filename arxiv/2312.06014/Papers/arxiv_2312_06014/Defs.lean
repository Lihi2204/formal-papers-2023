module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Rantzer, "Linear Quadratic Dual
   Control", arXiv:2312.06014v2, https://arxiv.org/abs/2312.06014v2. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions and Riccati Equivalences for Linear Quadratic Dual Control

Core definitions, block Schur-complement identities, standard and Q-function discrete-time
algebraic Riccati equations, the stabilizable cost-bounded model class $\mathcal{M}_\beta$,
empirical covariance recursions, and the data-driven Riccati equation formalized from
Anders Rantzer, *Linear Quadratic Dual Control* (`arXiv:2312.06014v2`).

## Main declarations

- `Papers.arxiv_2312_06014.quadForm`: weighted quadratic form $|x|_A^2 = x^\top A x$.
- `Papers.arxiv_2312_06014.blockGainVec`, `schurComplementBlock`, `blockQuadGain`,
  `optimalBlockGain`, `posDef_toBlocks₂₂_of_one_le`: block-matrix Schur complement, positive
  definiteness of the input block, and quadratic minimization over feedback gains.
- `Papers.arxiv_2312_06014.IsStandardDARE`, `IsQRiccatiSol`: standard discrete-time Riccati
  equation in $P$ (`eqn:RicP`) and Q-function Riccati equation in $Q$ (`eqn:Ric`), with their
  equivalence and uniqueness theorems.
- `Papers.arxiv_2312_06014.InModelClass`: the model set $\mathcal{M}_\beta$ of pairs $(A, B)$
  admitting a Q-Riccati solution $I \preceq Q \preceq \beta^2 I$.
- `Papers.arxiv_2312_06014.empCov`, `empCrossCov`, `empDistCov`: empirical state-input and
  disturbance covariance matrices (`eqn:Sigt`, `eqn:hatSigt`, `eqn:tildeSigt`).
- `Papers.arxiv_2312_06014.IsDataDrivenRiccatiSol`: the data-driven Riccati equation
  (`eqn:Bellmantau`) and its algebraic equivalence with the certainty-equivalence Riccati
  equation.

## Source correspondence

- `main.tex` Section 2 (`Notation`, lines 65–72): `quadForm`, `schurComplementBlock`,
  `schurComplementBlock_le_blockQuadGain`, `blockQuadGain_optimalBlockGain_eq`.
- `main.tex` Section 3 (`A Data-driven Riccati Equation`, lines 73–135): `IsStandardDARE`,
  `IsQRiccatiSol`, `isQRiccatiSol_of_isStandardDARE`, `isStandardDARE_of_isQRiccatiSol`, `empCov`,
  `empCrossCov`, `IsDataDrivenRiccatiSol`, `isDataDrivenRiccatiSol_iff_isQRiccatiSol`.
- `main.tex` Section 4 (`Problem formulation`, lines 136–207): `empCov_succ`, `empCrossCov_succ`,
  `InModelClass`, `empDistCov`, `empDistCov_eq_sub`.
-/

@[expose] public section

namespace Papers.arxiv_2312_06014

open Matrix
open scoped Matrix MatrixOrder InnerProductSpace

attribute [local instance] Matrix.instL2OpNormedAddCommGroup

/-! ### Private Matrix Positivity and Block Helpers -/

section PrivateMatrixHelpers

private lemma posSemidef_of_isSymm_of_forall_dotProduct_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma isSymm_of_one_le {n : Type*} [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : (1 : Matrix n n ℝ) ≤ Q) : Q.IsSymm := by
  have hpsd : (Q - 1).IsSymm := (Matrix.le_iff.mp hQ).isHermitian.isSymm
  rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, sub_eq_iff_eq_add] at hpsd
  rw [Matrix.IsSymm, hpsd, sub_add_cancel]

private lemma posSemidef_of_one_le {n : Type*} [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : (1 : Matrix n n ℝ) ≤ Q) : Q.PosSemidef := by
  have h := Matrix.PosSemidef.add (Matrix.PosDef.posSemidef Matrix.PosDef.one)
    (Matrix.le_iff.mp hQ)
  rwa [add_sub_cancel] at h

private lemma toBlocks₁₁_fromBlocks' {n m : Type*} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) :
    Matrix.toBlocks₁₁ (Matrix.fromBlocks A B C D) = A := by
  ext i j; simp [Matrix.toBlocks₁₁, Matrix.fromBlocks]

private lemma toBlocks₁₂_fromBlocks' {n m : Type*} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) :
    Matrix.toBlocks₁₂ (Matrix.fromBlocks A B C D) = B := by
  ext i j; simp [Matrix.toBlocks₁₂, Matrix.fromBlocks]

private lemma toBlocks₂₁_fromBlocks' {n m : Type*} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) :
    Matrix.toBlocks₂₁ (Matrix.fromBlocks A B C D) = C := by
  ext i j; simp [Matrix.toBlocks₂₁, Matrix.fromBlocks]

private lemma toBlocks₂₂_fromBlocks' {n m : Type*} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) :
    Matrix.toBlocks₂₂ (Matrix.fromBlocks A B C D) = D := by
  ext i j; simp [Matrix.toBlocks₂₂, Matrix.fromBlocks]

end PrivateMatrixHelpers

/-! ### Weighted Quadratic Forms and Loewner Order Helpers -/

section QuadForm
variable {n : Type*} [Fintype n]

/-- The matrix-weighted quadratic form $|x|_A^2 = x^\top A x$ on `n → ℝ`. -/
def quadForm (A : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ (A *ᵥ x)

/-- Definitional expansion of `quadForm`. -/
theorem quadForm_def (A : Matrix n n ℝ) (x : n → ℝ) :
    quadForm A x = x ⬝ᵥ (A *ᵥ x) := rfl

/-- Evaluation of `quadForm` as a dot product. -/
@[simp, grind =]
lemma quadForm_apply (A : Matrix n n ℝ) (x : n → ℝ) :
    quadForm A x = x ⬝ᵥ (A *ᵥ x) := rfl

/-- Nonnegativity of $|x|_A^2$ for positive semidefinite $A$. -/
theorem quadForm_nonneg {A : Matrix n n ℝ} (hA : A.PosSemidef) (x : n → ℝ) :
    0 ≤ quadForm A x := by
  simpa only [quadForm_def, star_trivial] using hA.dotProduct_mulVec_nonneg x

/-- Monotonicity of $|x|_A^2$ with respect to the Loewner order $A \preceq B$. -/
theorem quadForm_le_of_le {A B : Matrix n n ℝ} (hAB : A ≤ B) (x : n → ℝ) :
    quadForm A x ≤ quadForm B x := by
  have hdiff : 0 ≤ quadForm (B - A) x := quadForm_nonneg (Matrix.le_iff.mp hAB) x
  rw [quadForm_def, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hdiff
  exact hdiff

/-- Evaluation of `quadForm` at a scalar multiple of the identity matrix. -/
theorem quadForm_smul_one [DecidableEq n] (c : ℝ) (x : n → ℝ) :
    quadForm (c • (1 : Matrix n n ℝ)) x = c * (x ⬝ᵥ x) := by
  rw [quadForm_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

/-- If $x^\top A x \le x^\top B x$ for all $x$ and $A, B$ are symmetric, then $A \preceq B$. -/
theorem le_of_isSymm_of_forall_quadForm_le {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (h : ∀ x : n → ℝ, quadForm A x ≤ quadForm B x) :
    A ≤ B := by
  rw [Matrix.le_iff]
  refine posSemidef_of_isSymm_of_forall_dotProduct_nonneg (hB.sub hA) fun x ↦ ?_
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  exact h x

/-- Congruence $M^\top A M \preceq M^\top B M$ preserves the Loewner order $A \preceq B$. -/
theorem transpose_mul_mul_le_transpose_mul_mul {m : Type*} [Finite m]
    {A B : Matrix n n ℝ} (hAB : A ≤ B) (M : Matrix n m ℝ) :
    Mᵀ * A * M ≤ Mᵀ * B * M := by
  rw [Matrix.le_iff] at hAB ⊢
  have heq : Mᵀ * B * M - Mᵀ * A * M = Mᵀ * (B - A) * M := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [heq]
  exact posSemidef_transpose_mul_mul M hAB

/-- A positive semidefinite matrix $M$ satisfies $M \preceq \|M\| I$ in the Loewner order. -/
theorem le_norm_smul_one_of_posSemidef [DecidableEq n] {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    M ≤ ‖M‖ • (1 : Matrix n n ℝ) := by
  refine le_of_isSymm_of_forall_quadForm_le hM.isHermitian.isSymm
    (Matrix.isSymm_one.smul ‖M‖) fun x ↦ ?_
  rw [quadForm_smul_one, quadForm_def]
  let xe : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have h1 : x ⬝ᵥ (M *ᵥ x) = ⟪xe, M.toEuclideanLin xe⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have h2 : ⟪xe, M.toEuclideanLin xe⟫_ℝ ≤ ‖xe‖ * ‖M.toEuclideanLin xe‖ :=
    real_inner_le_norm xe (M.toEuclideanLin xe)
  have h3 : ‖M.toEuclideanLin xe‖ ≤ ‖M‖ * ‖xe‖ :=
    Matrix.l2_opNorm_mulVec M xe
  have h4 : ‖xe‖ * ‖xe‖ = x ⬝ᵥ x := by
    rw [← real_inner_self_eq_norm_mul_norm, EuclideanSpace.inner_eq_star_dotProduct]
    simp [xe]
  calc x ⬝ᵥ (M *ᵥ x) = ⟪xe, M.toEuclideanLin xe⟫_ℝ := h1
    _ ≤ ‖xe‖ * ‖M.toEuclideanLin xe‖ := h2
    _ ≤ ‖xe‖ * (‖M‖ * ‖xe‖) := mul_le_mul_of_nonneg_left h3 (norm_nonneg xe)
    _ = ‖M‖ * (‖xe‖ * ‖xe‖) := by ring
    _ = ‖M‖ * (x ⬝ᵥ x) := by rw [h4]

end QuadForm

/-! ### Block Matrix Schur Complement and Gain Minimization -/

section BlockGainDefs

/-- The stacked state-feedback matrix
$\begin{bmatrix} I \\ K \end{bmatrix} \in \mathbb{R}^{(n+m)\times n}$. -/
def blockGainVec {n m : Type*} [DecidableEq n] (K : Matrix m n ℝ) : Matrix (n ⊕ m) n ℝ :=
  Matrix.fromRows 1 K

/-- Definitional formula for `blockGainVec`. -/
theorem blockGainVec_def {n m : Type*} [DecidableEq n] (K : Matrix m n ℝ) :
    blockGainVec K = Matrix.fromRows 1 K := rfl

/-- The quadratic matrix form
$\begin{bmatrix} I \\ K \end{bmatrix}^\top Q \begin{bmatrix} I \\ K \end{bmatrix}$. -/
def blockQuadGain {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (Q : Matrix (n ⊕ m) (n ⊕ m) ℝ) (K : Matrix m n ℝ) : Matrix n n ℝ :=
  (blockGainVec K)ᵀ * Q * blockGainVec K

/-- Definitional formula for `blockQuadGain`. -/
theorem blockQuadGain_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (Q : Matrix (n ⊕ m) (n ⊕ m) ℝ) (K : Matrix m n ℝ) :
    blockQuadGain Q K = (blockGainVec K)ᵀ * Q * blockGainVec K := rfl

/-- The Schur complement $Q^{xx} - Q^{xu} (Q^{uu})^{-1} Q^{ux}$ of the lower-right block of $Q$. -/
noncomputable def schurComplementBlock {n m : Type*} [Fintype m] [DecidableEq m]
    (Q : Matrix (n ⊕ m) (n ⊕ m) ℝ) : Matrix n n ℝ :=
  Matrix.toBlocks₁₁ Q - Matrix.toBlocks₁₂ Q * (Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₁ Q

/-- Definitional formula for `schurComplementBlock`. -/
theorem schurComplementBlock_def {n m : Type*} [Fintype m] [DecidableEq m]
    (Q : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    schurComplementBlock Q =
      Matrix.toBlocks₁₁ Q - Matrix.toBlocks₁₂ Q * (Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₁ Q :=
  rfl

/-- The minimizing feedback gain $K^\star(Q) = -(Q^{uu})^{-1} Q^{ux}$. -/
noncomputable def optimalBlockGain {n m : Type*} [Fintype m] [DecidableEq m]
    (Q : Matrix (n ⊕ m) (n ⊕ m) ℝ) : Matrix m n ℝ :=
  -((Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₁ Q)

/-- Definitional formula for `optimalBlockGain`. -/
theorem optimalBlockGain_def {n m : Type*} [Fintype m] [DecidableEq m]
    (Q : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    optimalBlockGain Q = -((Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₁ Q) := rfl

end BlockGainDefs

section BlockSchur
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

/-- Expansion of $\begin{bmatrix} I \\ K \end{bmatrix}^\top Q \begin{bmatrix} I \\ K \end{bmatrix}$
into its four $n \times n$, $n \times m$, $m \times n$, and $m \times m$ blocks. -/
theorem blockQuadGain_eq_blocks (Q : Matrix (n ⊕ m) (n ⊕ m) ℝ) (K : Matrix m n ℝ) :
    blockQuadGain Q K =
      Matrix.toBlocks₁₁ Q + Matrix.toBlocks₁₂ Q * K +
        Kᵀ * Matrix.toBlocks₂₁ Q + Kᵀ * Matrix.toBlocks₂₂ Q * K := by
  rw [blockQuadGain_def, blockGainVec_def, ← Matrix.fromBlocks_toBlocks Q,
    Matrix.transpose_fromRows, Matrix.transpose_one, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows]
  simp only [Matrix.one_mul, Matrix.mul_one, toBlocks₁₁_fromBlocks',
    toBlocks₁₂_fromBlocks', toBlocks₂₁_fromBlocks', toBlocks₂₂_fromBlocks', Matrix.add_mul]
  abel

/-- Completion-of-squares identity for
$\begin{bmatrix} I \\ K \end{bmatrix}^\top Q \begin{bmatrix} I \\ K \end{bmatrix}$
when $Q$ is symmetric and $Q^{uu}$ is positive definite. -/
theorem blockQuadGain_eq_schurComplement_add [DecidableEq m]
    {Q : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hQ : Q.IsSymm) (hQuu : (Matrix.toBlocks₂₂ Q).PosDef) (K : Matrix m n ℝ) :
    blockQuadGain Q K =
      schurComplementBlock Q +
        (K - optimalBlockGain Q)ᵀ * Matrix.toBlocks₂₂ Q * (K - optimalBlockGain Q) := by
  have hQ12 : (Matrix.toBlocks₁₂ Q)ᵀ = Matrix.toBlocks₂₁ Q := by
    ext i j
    exact hQ.apply (Sum.inr i) (Sum.inl j)
  have hQuu_symm : (Matrix.toBlocks₂₂ Q).IsSymm := hQuu.isHermitian.isSymm
  have hQuu_inv_symm : (Matrix.toBlocks₂₂ Q)⁻¹.IsSymm := hQuu_symm.inv
  have hunit : IsUnit (Matrix.toBlocks₂₂ Q).det := isUnit_iff_ne_zero.mpr hQuu.det_pos.ne'
  have hmul_inv : Matrix.toBlocks₂₂ Q * (Matrix.toBlocks₂₂ Q)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hunit
  have hinv_mul : (Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₂ Q = 1 :=
    Matrix.nonsing_inv_mul _ hunit
  rw [blockQuadGain_eq_blocks, schurComplementBlock_def, optimalBlockGain_def]
  have htr : ((Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₁ Q)ᵀ =
      Matrix.toBlocks₁₂ Q * (Matrix.toBlocks₂₂ Q)⁻¹ := by
    rw [Matrix.transpose_mul, hQuu_inv_symm.eq, ← hQ12, Matrix.transpose_transpose]
  rw [sub_neg_eq_add, Matrix.transpose_add, htr, Matrix.add_mul, Matrix.mul_add]
  have h2 : (Kᵀ * Matrix.toBlocks₂₂ Q + Matrix.toBlocks₁₂ Q * (Matrix.toBlocks₂₂ Q)⁻¹ *
      Matrix.toBlocks₂₂ Q) * ((Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₁ Q) =
      Kᵀ * Matrix.toBlocks₂₂ Q * ((Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₁ Q) +
      Matrix.toBlocks₁₂ Q * (Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₂ Q *
        ((Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₁ Q) :=
    Matrix.add_mul _ _ _
  rw [h2]
  have hc1 : Matrix.toBlocks₁₂ Q * (Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₂ Q * K =
      Matrix.toBlocks₁₂ Q * K := by
    calc Matrix.toBlocks₁₂ Q * (Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₂ Q * K
        = Matrix.toBlocks₁₂ Q * ((Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₂ Q) * K := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.toBlocks₁₂ Q * K := by rw [hinv_mul, Matrix.mul_one]
  have hc2 : Kᵀ * Matrix.toBlocks₂₂ Q * ((Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₁ Q) =
      Kᵀ * Matrix.toBlocks₂₁ Q := by
    calc Kᵀ * Matrix.toBlocks₂₂ Q * ((Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₁ Q)
        = Kᵀ * (Matrix.toBlocks₂₂ Q * (Matrix.toBlocks₂₂ Q)⁻¹) * Matrix.toBlocks₂₁ Q := by
          simp only [Matrix.mul_assoc]
      _ = Kᵀ * Matrix.toBlocks₂₁ Q := by rw [hmul_inv, Matrix.mul_one]
  have hc3 : Matrix.toBlocks₁₂ Q * (Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₂ Q *
      ((Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₁ Q) =
      Matrix.toBlocks₁₂ Q * (Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₁ Q := by
    calc Matrix.toBlocks₁₂ Q * (Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₂ Q *
            ((Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₁ Q)
        = Matrix.toBlocks₁₂ Q * ((Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₂ Q) *
            ((Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₁ Q) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.toBlocks₁₂ Q * (Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₁ Q := by
          rw [hinv_mul, Matrix.mul_one, Matrix.mul_assoc]
  have h1 : (Kᵀ * Matrix.toBlocks₂₂ Q + Matrix.toBlocks₁₂ Q * (Matrix.toBlocks₂₂ Q)⁻¹ *
      Matrix.toBlocks₂₂ Q) * K =
      Kᵀ * Matrix.toBlocks₂₂ Q * K +
      Matrix.toBlocks₁₂ Q * (Matrix.toBlocks₂₂ Q)⁻¹ * Matrix.toBlocks₂₂ Q * K :=
    Matrix.add_mul _ _ _
  rw [h1, hc1, hc2, hc3]
  abel

/-- Loewner lower bound:
$Q^{xx} - Q^{xu}(Q^{uu})^{-1}Q^{ux} \preceq
\begin{bmatrix} I \\ K \end{bmatrix}^\top Q \begin{bmatrix} I \\ K \end{bmatrix}$
for every $K$. -/
theorem schurComplementBlock_le_blockQuadGain [DecidableEq m]
    {Q : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hQ : Q.IsSymm) (hQuu : (Matrix.toBlocks₂₂ Q).PosDef) (K : Matrix m n ℝ) :
    schurComplementBlock Q ≤ blockQuadGain Q K := by
  rw [blockQuadGain_eq_schurComplement_add hQ hQuu K, Matrix.le_iff, add_sub_cancel_left]
  exact posSemidef_transpose_mul_mul (K - optimalBlockGain Q)
    (Matrix.PosDef.posSemidef hQuu)

/-- Exact attainment of the Schur complement at the minimizing gain
$K^\star(Q) = -(Q^{uu})^{-1}Q^{ux}$. -/
theorem blockQuadGain_optimalBlockGain_eq [DecidableEq m]
    {Q : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hQ : Q.IsSymm) (hQuu : (Matrix.toBlocks₂₂ Q).PosDef) :
    blockQuadGain Q (optimalBlockGain Q) = schurComplementBlock Q := by
  rw [blockQuadGain_eq_schurComplement_add hQ hQuu (optimalBlockGain Q), sub_self,
    Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul, add_zero]

end BlockSchur

section BlockBounds
variable {n m : Type*} [Finite n] [Finite m] [DecidableEq n] [DecidableEq m]

/-- If $Q \succeq I$, then its lower-right block $Q^{uu}$ satisfies $Q^{uu} \succeq I$. -/
theorem one_le_toBlocks₂₂_of_one_le {Q : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hQ : 1 ≤ Q) :
    (1 : Matrix m m ℝ) ≤ Matrix.toBlocks₂₂ Q := by
  have : Fintype n := Fintype.ofFinite n
  have : Fintype m := Fintype.ofFinite m
  have hQ_psd : (Q - 1).PosSemidef := Matrix.le_iff.mp hQ
  have hsub : (Matrix.toBlocks₂₂ Q - 1 : Matrix m m ℝ).PosSemidef := by
    have hcongr := posSemidef_transpose_mul_mul
      (Matrix.fromRows (0 : Matrix n m ℝ) (1 : Matrix m m ℝ)) hQ_psd
    have heq : (Matrix.fromRows (0 : Matrix n m ℝ) (1 : Matrix m m ℝ))ᵀ * (Q - 1) *
        Matrix.fromRows (0 : Matrix n m ℝ) (1 : Matrix m m ℝ) = Matrix.toBlocks₂₂ Q - 1 := by
      ext i j
      simp [Matrix.mul_apply, Matrix.toBlocks₂₂, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, Matrix.one_apply, Fintype.sum_sum_type]
    rwa [heq] at hcongr
  exact Matrix.le_iff.mpr hsub

/-- If $Q \succeq I$, then $Q^{uu} \succ 0$. -/
theorem posDef_toBlocks₂₂_of_one_le {Q : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hQ : 1 ≤ Q) :
    (Matrix.toBlocks₂₂ Q).PosDef :=
  Matrix.posDef_of_posDef_of_posSemidef_sub Matrix.PosDef.one
    (Matrix.le_iff.mp (one_le_toBlocks₂₂_of_one_le hQ))

/-- If $Q \preceq c \cdot I$, then its upper-left block satisfies $Q^{xx} \preceq c \cdot I$. -/
theorem toBlocks₁₁_le_smul_one_of_le {Q : Matrix (n ⊕ m) (n ⊕ m) ℝ} {c : ℝ}
    (hQ : Q ≤ c • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)) :
    Matrix.toBlocks₁₁ Q ≤ c • (1 : Matrix n n ℝ) := by
  have : Fintype n := Fintype.ofFinite n
  have : Fintype m := Fintype.ofFinite m
  have hQ_psd : (c • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) - Q).PosSemidef := Matrix.le_iff.mp hQ
  have hsub : (c • (1 : Matrix n n ℝ) - Matrix.toBlocks₁₁ Q).PosSemidef := by
    have hcongr := posSemidef_transpose_mul_mul (blockGainVec (0 : Matrix m n ℝ)) hQ_psd
    have heq : (blockGainVec (0 : Matrix m n ℝ))ᵀ * (c • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) - Q) *
        blockGainVec (0 : Matrix m n ℝ) = c • (1 : Matrix n n ℝ) - Matrix.toBlocks₁₁ Q := by
      ext i j
      simp [blockGainVec, Matrix.mul_apply, Matrix.toBlocks₁₁, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, Matrix.one_apply, Fintype.sum_sum_type]
    rwa [heq] at hcongr
  exact Matrix.le_iff.mpr hsub

end BlockBounds

section SchurComplementBounds
variable {n m : Type*} [Finite n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- When $1 \le Q \le c I$, the Schur complement satisfies
$1 \le \mathrm{schurComplementBlock}(Q) \le c I$. -/
theorem one_le_schurComplementBlock_le
    {Q : Matrix (n ⊕ m) (n ⊕ m) ℝ} {c : ℝ}
    (hQ1 : 1 ≤ Q) (hQc : Q ≤ c • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)) :
    (1 : Matrix n n ℝ) ≤ schurComplementBlock Q ∧
      schurComplementBlock Q ≤ c • (1 : Matrix n n ℝ) := by
  have : Fintype n := Fintype.ofFinite n
  have hQ_symm : Q.IsSymm := isSymm_of_one_le hQ1
  have hQuu : (Matrix.toBlocks₂₂ Q).PosDef := posDef_toBlocks₂₂_of_one_le hQ1
  refine ⟨?_, ?_⟩
  · rw [← blockQuadGain_optimalBlockGain_eq hQ_symm hQuu, blockQuadGain_def]
    have h1 : (blockGainVec (optimalBlockGain Q))ᵀ * (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) *
        blockGainVec (optimalBlockGain Q) ≤
        (blockGainVec (optimalBlockGain Q))ᵀ * Q * blockGainVec (optimalBlockGain Q) :=
      transpose_mul_mul_le_transpose_mul_mul hQ1 (blockGainVec (optimalBlockGain Q))
    have h2 : (1 : Matrix n n ℝ) ≤ (blockGainVec (optimalBlockGain Q))ᵀ *
        (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) * blockGainVec (optimalBlockGain Q) := by
      rw [Matrix.mul_one, blockGainVec_def, Matrix.transpose_fromRows, Matrix.transpose_one,
        Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.le_iff, add_sub_cancel_left]
      have hpsd := posSemidef_transpose_mul_mul (optimalBlockGain Q)
        (Matrix.PosDef.posSemidef Matrix.PosDef.one)
      simpa using hpsd
    exact h2.trans h1
  · calc schurComplementBlock Q ≤ blockQuadGain Q (0 : Matrix m n ℝ) :=
          schurComplementBlock_le_blockQuadGain hQ_symm hQuu 0
      _ = Matrix.toBlocks₁₁ Q := by
          rw [blockQuadGain_eq_blocks]
          simp
      _ ≤ c • (1 : Matrix n n ℝ) := toBlocks₁₁_le_smul_one_of_le hQc

end SchurComplementBounds

/-! ### Standard Riccati Equation, Q-Riccati Equation, and Model Class $\mathcal{M}_\beta$ -/

section RiccatiEquations
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The standard discrete-time algebraic Riccati equation (`eqn:RicP`):
$P = I + A^\top P A - A^\top P B (I + B^\top P B)^{-1} B^\top P A$. -/
def IsStandardDARE (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : Matrix n n ℝ) : Prop :=
  Matrix.riccatiStep A B 1 1 P = P

/-- Definitional unfolding of `IsStandardDARE`. -/
theorem isStandardDARE_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : Matrix n n ℝ) :
    IsStandardDARE A B P = (Matrix.riccatiStep A B 1 1 P = P) := rfl

/-- The Q-function Riccati equation (`eqn:Ric`):
$Q - I = \begin{bmatrix} A & B \end{bmatrix}^\top
\min_K \left(\begin{bmatrix} I \\ K \end{bmatrix}^\top Q \begin{bmatrix} I \\ K \end{bmatrix}\right)
\begin{bmatrix} A & B \end{bmatrix}$. -/
def IsQRiccatiSol (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix (n ⊕ m) (n ⊕ m) ℝ) : Prop :=
  (Matrix.fromCols A B)ᵀ * schurComplementBlock Q * Matrix.fromCols A B = Q - 1

/-- Definitional unfolding of `IsQRiccatiSol`. -/
theorem isQRiccatiSol_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    IsQRiccatiSol A B Q =
      ((Matrix.fromCols A B)ᵀ * schurComplementBlock Q * Matrix.fromCols A B = Q - 1) := rfl

/-- Lift of a cost matrix $P$ to
$Q(P) = I + \begin{bmatrix} A & B \end{bmatrix}^\top P \begin{bmatrix} A & B \end{bmatrix}$. -/
def liftToQ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : Matrix n n ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  1 + (Matrix.fromCols A B)ᵀ * P * Matrix.fromCols A B

omit [Fintype m] in
/-- Definitional formula for `liftToQ`. -/
theorem liftToQ_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : Matrix n n ℝ) :
    liftToQ A B P = 1 + (Matrix.fromCols A B)ᵀ * P * Matrix.fromCols A B := rfl

omit [Fintype m] in
/-- Block decomposition of `liftToQ A B P`. -/
theorem liftToQ_eq_fromBlocks (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : Matrix n n ℝ) :
    liftToQ A B P =
      Matrix.fromBlocks (1 + Aᵀ * P * A) (Aᵀ * P * B) (Bᵀ * P * A) (1 + Bᵀ * P * B) := by
  rw [liftToQ_def, Matrix.transpose_fromCols]
  ext (i | i) (j | j) <;>
    simp [Matrix.mul_apply, Matrix.fromBlocks, Matrix.one_apply, Matrix.mul_assoc, add_comm]

/-- The Schur complement of `liftToQ A B P` equals `Matrix.riccatiStep A B 1 1 P`. -/
theorem schurComplementBlock_liftToQ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : Matrix n n ℝ) :
    schurComplementBlock (liftToQ A B P) = Matrix.riccatiStep A B 1 1 P := by
  rw [schurComplementBlock_def, liftToQ_eq_fromBlocks, Matrix.riccatiStep_def,
    Matrix.lqrControlHessian_def, toBlocks₁₁_fromBlocks', toBlocks₁₂_fromBlocks',
    toBlocks₂₁_fromBlocks', toBlocks₂₂_fromBlocks']

/-- The optimal gain of `liftToQ A B P` equals `-Matrix.lqrGain A B 1 P`. -/
theorem optimalBlockGain_liftToQ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : Matrix n n ℝ) :
    optimalBlockGain (liftToQ A B P) = -Matrix.lqrGain A B 1 P := by
  rw [optimalBlockGain_def, liftToQ_eq_fromBlocks, Matrix.lqrGain_def, Matrix.lqrControlHessian_def,
    toBlocks₂₁_fromBlocks', toBlocks₂₂_fromBlocks']

/-- Any solution $P$ to `IsStandardDARE A B P` lifts to a solution `liftToQ A B P` of
`IsQRiccatiSol A B`. -/
theorem isQRiccatiSol_liftToQ_of_isStandardDARE {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {P : Matrix n n ℝ} (hP : IsStandardDARE A B P) :
    IsQRiccatiSol A B (liftToQ A B P) := by
  rw [isQRiccatiSol_def, schurComplementBlock_liftToQ, hP, liftToQ_def, add_sub_cancel_left]

/-- Any solution $Q$ to `IsQRiccatiSol A B Q` satisfies
$Q = \mathrm{liftToQ}\ A\ B\ (\mathrm{schurComplementBlock}\ Q)$, and
$P = \mathrm{schurComplementBlock}\ Q$ solves `IsStandardDARE A B P`. -/
theorem isStandardDARE_schurComplementBlock_of_isQRiccatiSol {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hQ : IsQRiccatiSol A B Q) :
    Q = liftToQ A B (schurComplementBlock Q) ∧ IsStandardDARE A B (schurComplementBlock Q) := by
  have hQeq : Q = liftToQ A B (schurComplementBlock Q) := by
    rw [liftToQ_def, hQ, add_sub_cancel]
  refine ⟨hQeq, ?_⟩
  rw [isStandardDARE_def, ← schurComplementBlock_liftToQ, ← hQeq]

/-- Any positive semidefinite solution $P$ to `IsStandardDARE A B P` yields a Schur-stable
closed-loop matrix $A + B K^\star = A - B \cdot \mathrm{lqrGain}\ A\ B\ 1\ P$, so
`Matrix.IsStabilizingDARE A B 1 1 P` holds. -/
theorem isStabilizingDARE_of_isStandardDARE {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {P : Matrix n n ℝ} (hP_psd : P.PosSemidef) (hP : IsStandardDARE A B P) :
    Matrix.IsStabilizingDARE A B 1 1 P := by
  rw [Matrix.isStabilizingDARE_iff]
  refine ⟨hP_psd, hP, ?_⟩
  have hstein := Matrix.steinLinearMap_of_dare Matrix.PosSemidef.one Matrix.PosDef.one hP_psd hP
  have hdet : Matrix.IsDetectable (A - B * Matrix.lqrGain A B 1 P) (1 : Matrix n n ℝ) := by
    rw [Matrix.isDetectable_iff]
    refine ⟨A - B * Matrix.lqrGain A B 1 P, ?_⟩
    rw [Matrix.mul_one, sub_self]
    exact Matrix.isSchurStable_zero
  have hstein_sub : (Matrix.steinLinearMap (A - B * Matrix.lqrGain A B 1 P) P -
      (1 : Matrix n n ℝ)ᵀ * 1).PosSemidef := by
    rw [hstein, Matrix.transpose_one, Matrix.one_mul, add_sub_cancel_left]
    exact posSemidef_transpose_mul_mul (Matrix.lqrGain A B 1 P) Matrix.PosSemidef.one
  exact Matrix.isSchurStable_of_posSemidef_steinLinearMap_sub_of_isDetectable
    hP_psd hstein_sub hdet

/-- Uniqueness of positive semidefinite solutions to `IsStandardDARE A B P`. -/
theorem eq_of_isStandardDARE {A : Matrix n n ℝ} {B : Matrix n m ℝ} {P₁ P₂ : Matrix n n ℝ}
    (hP₁_psd : P₁.PosSemidef) (hP₂_psd : P₂.PosSemidef)
    (hP₁ : IsStandardDARE A B P₁) (hP₂ : IsStandardDARE A B P₂) :
    P₁ = P₂ :=
  Matrix.eq_of_isStabilizingDARE Matrix.PosSemidef.one Matrix.PosDef.one
    (isStabilizingDARE_of_isStandardDARE hP₁_psd hP₁)
    (isStabilizingDARE_of_isStandardDARE hP₂_psd hP₂)

/-- Uniqueness of solutions $Q \succeq I$ to `IsQRiccatiSol A B Q`. -/
theorem eq_of_isQRiccatiSol {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q₁ Q₂ : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hQ₁_ge : 1 ≤ Q₁) (hQ₂_ge : 1 ≤ Q₂)
    (hQ₁ : IsQRiccatiSol A B Q₁) (hQ₂ : IsQRiccatiSol A B Q₂) :
    Q₁ = Q₂ := by
  obtain ⟨hQ₁_lift, hP₁⟩ := isStandardDARE_schurComplementBlock_of_isQRiccatiSol hQ₁
  obtain ⟨hQ₂_lift, hP₂⟩ := isStandardDARE_schurComplementBlock_of_isQRiccatiSol hQ₂
  have hQ₁_psd : Q₁.PosSemidef := posSemidef_of_one_le hQ₁_ge
  have hQ₂_psd : Q₂.PosSemidef := posSemidef_of_one_le hQ₂_ge
  have hP₁_psd : (schurComplementBlock Q₁).PosSemidef := posSemidef_of_one_le
    (one_le_schurComplementBlock_le hQ₁_ge (le_norm_smul_one_of_posSemidef hQ₁_psd)).1
  have hP₂_psd : (schurComplementBlock Q₂).PosSemidef := posSemidef_of_one_le
    (one_le_schurComplementBlock_le hQ₂_ge (le_norm_smul_one_of_posSemidef hQ₂_psd)).1
  rw [hQ₁_lift, hQ₂_lift, eq_of_isStandardDARE hP₁_psd hP₂_psd hP₁ hP₂]

/-- The stabilizable cost-bounded model set $\mathcal{M}_\beta$ (`main.tex` Section 4,
lines 156–157): pairs $(A, B)$ with $\beta > 1$ for which `IsQRiccatiSol A B Q` admits a solution
$I \preceq Q \preceq \beta^2 I$. -/
def InModelClass (beta : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Prop :=
  1 < beta ∧ ∃ Q : Matrix (n ⊕ m) (n ⊕ m) ℝ,
    1 ≤ Q ∧ Q ≤ (beta ^ 2) • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) ∧ IsQRiccatiSol A B Q

/-- Definitional unfolding of `InModelClass`. -/
theorem inModelClass_def (beta : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    InModelClass beta A B =
      (1 < beta ∧ ∃ Q : Matrix (n ⊕ m) (n ⊕ m) ℝ,
        1 ≤ Q ∧ Q ≤ (beta ^ 2) • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) ∧ IsQRiccatiSol A B Q) :=
  rfl

/-- If $(A, B) \in \mathcal{M}_\beta$ and $P \succeq 0$ solves `IsStandardDARE A B P`, then
$1 \preceq P \preceq \beta^2 I$ and $Q = \mathrm{liftToQ}\ A\ B\ P$ satisfies
$1 \preceq Q \preceq \beta^2 I$. -/
theorem dare_bounds_of_inModelClass {beta : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {P : Matrix n n ℝ} (hAB : InModelClass beta A B) (hP_psd : P.PosSemidef)
    (hP : IsStandardDARE A B P) :
    (1 : Matrix n n ℝ) ≤ P ∧ P ≤ (beta ^ 2) • (1 : Matrix n n ℝ) ∧
      (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) ≤ liftToQ A B P ∧
      liftToQ A B P ≤ (beta ^ 2) • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) := by
  obtain ⟨_, Q, hQ1, hQb, hQric⟩ := hAB
  obtain ⟨hQ_lift, hP_schur⟩ := isStandardDARE_schurComplementBlock_of_isQRiccatiSol hQric
  have hbounds := one_le_schurComplementBlock_le hQ1 hQb
  have hP_schur_psd : (schurComplementBlock Q).PosSemidef := posSemidef_of_one_le hbounds.1
  have hPe : P = schurComplementBlock Q := eq_of_isStandardDARE hP_psd hP_schur_psd hP hP_schur
  have hP1 : (1 : Matrix n n ℝ) ≤ P := hPe ▸ hbounds.1
  have hPb : P ≤ (beta ^ 2) • (1 : Matrix n n ℝ) := hPe ▸ hbounds.2
  refine ⟨hP1, hPb, ?_, ?_⟩
  · rw [hPe, ← hQ_lift]; exact hQ1
  · rw [hPe, ← hQ_lift]; exact hQb

end RiccatiEquations

/-! ### Empirical Covariances and Data-Driven Riccati Equation -/

section OuterProd

/-- Stacked state-input vector
$\begin{bmatrix} x \\ u \end{bmatrix} \in \mathbb{R}^{n \oplus m}$. -/
def stateInputVec {n m : Type*} (x : n → ℝ) (u : m → ℝ) : n ⊕ m → ℝ :=
  Sum.elim x u

/-- Rank-one outer product $v w^\top$ of column vector $v$ and row vector $w^\top$. -/
def outerProd {p q : Type*} (v : p → ℝ) (w : q → ℝ) : Matrix p q ℝ :=
  Matrix.of fun i j ↦ v i * w j

/-- Entrywise evaluation of `outerProd`. -/
@[simp, grind =]
lemma outerProd_apply {p q : Type*} (v : p → ℝ) (w : q → ℝ) (i : p) (j : q) :
    outerProd v w i j = v i * w j := rfl

/-- Linearity of `outerProd` in the left vector. -/
theorem outerProd_add_left {p q : Type*} (v₁ v₂ : p → ℝ) (w : q → ℝ) :
    outerProd (v₁ + v₂) w = outerProd v₁ w + outerProd v₂ w := by
  ext i j; simp [add_mul]

/-- Scalar multiplication of `outerProd` in the left vector. -/
theorem outerProd_smul_left {p q : Type*} (c : ℝ) (v : p → ℝ) (w : q → ℝ) :
    outerProd (c • v) w = c • outerProd v w := by
  ext i j; simp [mul_assoc]

/-- Left multiplication of `outerProd v w` by a matrix $M$: $M (v w^\top) = (M v) w^\top$. -/
theorem mul_outerProd {r p q : Type*} [Fintype p] (M : Matrix r p ℝ) (v : p → ℝ) (w : q → ℝ) :
    M * outerProd v w = outerProd (M *ᵥ v) w := by
  ext i j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

end OuterProd

section EmpCovDef
variable {n m : Type*}

/-- The empirical state-input covariance matrix $\Sigma_t$ (`eqn:Sigt`):
$\Sigma_t = \sum_{k=0}^{t-1} \lambda^{t-1-k} \begin{bmatrix} x_k \\ u_k \end{bmatrix}
\begin{bmatrix} x_k \\ u_k \end{bmatrix}^\top + \lambda^t \Sigma_0$. -/
def empCov (lam : ℝ) (Sigma0 : Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  (∑ k ∈ Finset.range t, (lam ^ (t - 1 - k)) •
    outerProd (stateInputVec (x k) (u k)) (stateInputVec (x k) (u k))) +
    (lam ^ t) • Sigma0

/-- Initial condition $\Sigma_0$ of `empCov`. -/
@[simp]
theorem empCov_zero (lam : ℝ) (Sigma0 : Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) :
    empCov lam Sigma0 x u 0 = Sigma0 := by
  simp [empCov]

/-- Recursive update $\Sigma_{t+1} = \lambda \Sigma_t +
\begin{bmatrix} x_t \\ u_t \end{bmatrix}\begin{bmatrix} x_t \\ u_t \end{bmatrix}^\top$
(`eqn:controller`). -/
theorem empCov_succ (lam : ℝ) (Sigma0 : Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    empCov lam Sigma0 x u (t + 1) =
      lam • empCov lam Sigma0 x u t +
        outerProd (stateInputVec (x t) (u t)) (stateInputVec (x t) (u t)) := by
  simp only [empCov, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul,
    smul_add, Finset.smul_sum]
  have hsum :
      (∑ k ∈ Finset.range t, lam • lam ^ (t - 1 - k) •
        outerProd (stateInputVec (x k) (u k)) (stateInputVec (x k) (u k))) =
      ∑ k ∈ Finset.range t, lam ^ (t - k) •
        outerProd (stateInputVec (x k) (u k)) (stateInputVec (x k) (u k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : 1 ≤ t - k := Nat.le_sub_of_add_le (by linarith [Finset.mem_range.mp hk])
    rw [smul_smul, ← pow_succ', Nat.sub_sub, Nat.add_comm 1 k, ← Nat.sub_sub,
      Nat.sub_add_cancel hk_le]
  rw [hsum, smul_smul, ← pow_succ']
  abel

/-- Positive definiteness of $\Sigma_t$ for all $t$ when $\Sigma_0 \succ 0$ and $\lambda > 0$. -/
theorem posDef_empCov [Finite n] [Finite m] {lam : ℝ} (hlam : 0 < lam)
    {Sigma0 : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hSigma0 : Sigma0.PosDef)
    (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    (empCov lam Sigma0 x u t).PosDef := by
  have : Fintype n := Fintype.ofFinite n
  have : Fintype m := Fintype.ofFinite m
  induction t with
  | zero => simpa using hSigma0
  | succ t ih =>
    rw [empCov_succ]
    have h1 : (lam • empCov lam Sigma0 x u t).PosDef := ih.smul hlam
    have h2 : (outerProd (stateInputVec (x t) (u t)) (stateInputVec (x t) (u t))).PosSemidef := by
      refine posSemidef_of_isSymm_of_forall_dotProduct_nonneg ?_ fun v ↦ ?_
      · ext i j; simp [outerProd, mul_comm]
      · have hdot : v ⬝ᵥ (outerProd (stateInputVec (x t) (u t))
            (stateInputVec (x t) (u t)) *ᵥ v) =
            (v ⬝ᵥ stateInputVec (x t) (u t)) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, outerProd_apply, sq, Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hdot]
        exact sq_nonneg _
    exact h1.add_posSemidef h2

/-- The empirical cross-covariance matrix $\hat\Sigma_t$ (`eqn:hatSigt`):
$\hat\Sigma_t = \sum_{k=0}^{t-1} \lambda^{t-1-k} x_{k+1}
\begin{bmatrix} x_k \\ u_k \end{bmatrix}^\top$. -/
def empCrossCov (lam : ℝ) (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    Matrix n (n ⊕ m) ℝ :=
  ∑ k ∈ Finset.range t, (lam ^ (t - 1 - k)) •
    outerProd (x (k + 1)) (stateInputVec (x k) (u k))

/-- Definitional formula for `empCrossCov`. -/
theorem empCrossCov_def (lam : ℝ) (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    empCrossCov lam x u t =
      ∑ k ∈ Finset.range t, (lam ^ (t - 1 - k)) •
        outerProd (x (k + 1)) (stateInputVec (x k) (u k)) :=
  rfl

/-- Initial condition $\hat\Sigma_0 = 0$ of `empCrossCov`. -/
@[simp]
theorem empCrossCov_zero (lam : ℝ) (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) :
    empCrossCov lam x u 0 = 0 := by
  simp [empCrossCov]

/-- Recursive update $\hat\Sigma_{t+1} = \lambda \hat\Sigma_t +
x_{t+1}\begin{bmatrix} x_t \\ u_t \end{bmatrix}^\top$ (`eqn:controller`). -/
theorem empCrossCov_succ (lam : ℝ) (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    empCrossCov lam x u (t + 1) =
      lam • empCrossCov lam x u t + outerProd (x (t + 1)) (stateInputVec (x t) (u t)) := by
  simp only [empCrossCov, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
    one_smul, Finset.smul_sum]
  have hsum :
      (∑ k ∈ Finset.range t, lam • lam ^ (t - 1 - k) •
        outerProd (x (k + 1)) (stateInputVec (x k) (u k))) =
      ∑ k ∈ Finset.range t, lam ^ (t - k) •
        outerProd (x (k + 1)) (stateInputVec (x k) (u k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : 1 ≤ t - k := Nat.le_sub_of_add_le (by linarith [Finset.mem_range.mp hk])
    rw [smul_smul, ← pow_succ', Nat.sub_sub, Nat.add_comm 1 k, ← Nat.sub_sub,
      Nat.sub_add_cancel hk_le]
  rw [hsum, add_comm]

/-- The disturbance-state-input correlation matrix
$\begin{bmatrix} \Sigma_t^{wx} & \Sigma_t^{wu} \end{bmatrix}$ (`eqn:tildeSigt`):
$\Sigma_t^w = \sum_{k=0}^{t-1} \lambda^{t-1-k} w_k
\begin{bmatrix} x_k \\ u_k \end{bmatrix}^\top -
\lambda^t \begin{bmatrix} A & B \end{bmatrix} \Sigma_0$. -/
def empDistCov [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (lam : ℝ)
    (Sigma0 : Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) (t : ℕ) :
    Matrix n (n ⊕ m) ℝ :=
  (∑ k ∈ Finset.range t, (lam ^ (t - 1 - k)) •
    outerProd (w k) (stateInputVec (x k) (u k))) -
    (lam ^ t) • (Matrix.fromCols A B * Sigma0)

/-- Fundamental identity
$\Sigma_t^w = \hat\Sigma_t - \begin{bmatrix} A & B \end{bmatrix} \Sigma_t$
(`main.tex` line 165) along any trajectory $x_{k+1} = A x_k + B u_k + w_k$. -/
theorem empDistCov_eq_sub [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (lam : ℝ)
    (Sigma0 : Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ)
    (hdyn : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k + w k) (t : ℕ) :
    empDistCov A B lam Sigma0 x u w t =
      empCrossCov lam x u t - Matrix.fromCols A B * empCov lam Sigma0 x u t := by
  have hstep : ∀ k, Matrix.fromCols A B *ᵥ stateInputVec (x k) (u k) = A *ᵥ x k + B *ᵥ u k := by
    intro k
    ext i
    simp [Matrix.mulVec, dotProduct, stateInputVec, Fintype.sum_sum_type, Matrix.fromCols]
  rw [empDistCov, empCrossCov, empCov, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sum]
  have hsum :
      (∑ k ∈ Finset.range t, (lam ^ (t - 1 - k)) •
        outerProd (x (k + 1)) (stateInputVec (x k) (u k))) -
      (∑ k ∈ Finset.range t, Matrix.fromCols A B * ((lam ^ (t - 1 - k)) •
        outerProd (stateInputVec (x k) (u k)) (stateInputVec (x k) (u k)))) =
      ∑ k ∈ Finset.range t, (lam ^ (t - 1 - k)) •
        outerProd (w k) (stateInputVec (x k) (u k)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_smul, mul_outerProd, ← smul_sub]
    have hwk : x (k + 1) - Matrix.fromCols A B *ᵥ stateInputVec (x k) (u k) = w k := by
      rw [hstep k, hdyn k]
      abel
    have hsub : outerProd (x (k + 1)) (stateInputVec (x k) (u k)) -
        outerProd (Matrix.fromCols A B *ᵥ stateInputVec (x k) (u k))
          (stateInputVec (x k) (u k)) =
        outerProd (x (k + 1) - Matrix.fromCols A B *ᵥ stateInputVec (x k) (u k))
          (stateInputVec (x k) (u k)) := by
      ext i j
      simp [sub_mul]
    rw [hsub, hwk]
  rw [← hsum]
  abel

end EmpCovDef

section DataDrivenRiccatiEq
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The data-driven Riccati equation (`eqn:Bellmantau`):
$\Sigma_t (Q_t - I) \Sigma_t = \hat\Sigma_t^\top
\min_K \left(\begin{bmatrix} I \\ K \end{bmatrix}^\top
Q_t \begin{bmatrix} I \\ K \end{bmatrix}\right)
\hat\Sigma_t$. -/
def IsDataDrivenRiccatiSol (Sigma : Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (hatSigma : Matrix n (n ⊕ m) ℝ) (Q : Matrix (n ⊕ m) (n ⊕ m) ℝ) : Prop :=
  Sigma * (Q - 1) * Sigma = hatSigmaᵀ * schurComplementBlock Q * hatSigma

/-- Definitional unfolding of `IsDataDrivenRiccatiSol`. -/
theorem isDataDrivenRiccatiSol_def (Sigma : Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (hatSigma : Matrix n (n ⊕ m) ℝ) (Q : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    IsDataDrivenRiccatiSol Sigma hatSigma Q =
      (Sigma * (Q - 1) * Sigma = hatSigmaᵀ * schurComplementBlock Q * hatSigma) := rfl

/-- When $\Sigma_t \succ 0$, `IsDataDrivenRiccatiSol Sigma hatSigma Q` is algebraically
equivalent to `IsQRiccatiSol Ahat Bhat Q` where
$\begin{bmatrix} \hat A & \hat B \end{bmatrix} = \hat\Sigma \Sigma^{-1}$
(`main.tex` lines 129–133). -/
theorem isDataDrivenRiccatiSol_iff_isQRiccatiSol {Sigma : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hSigma : Sigma.PosDef) (hatSigma : Matrix n (n ⊕ m) ℝ) (Q : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    IsDataDrivenRiccatiSol Sigma hatSigma Q ↔
      IsQRiccatiSol (Matrix.toCols₁ (hatSigma * Sigma⁻¹))
        (Matrix.toCols₂ (hatSigma * Sigma⁻¹)) Q := by
  have hunit : IsUnit Sigma.det := isUnit_iff_ne_zero.mpr hSigma.det_pos.ne'
  have hSigma_symm : Sigma.IsSymm := hSigma.isHermitian.isSymm
  have hSigma_inv_symm : Sigma⁻¹.IsSymm := hSigma_symm.inv
  have hcols : Matrix.fromCols (Matrix.toCols₁ (hatSigma * Sigma⁻¹))
      (Matrix.toCols₂ (hatSigma * Sigma⁻¹)) = hatSigma * Sigma⁻¹ :=
    Matrix.fromCols_toCols (hatSigma * Sigma⁻¹)
  rw [isDataDrivenRiccatiSol_def, isQRiccatiSol_def, hcols]
  constructor
  · intro h
    have hmul := congrArg (fun M ↦ Sigma⁻¹ * M * Sigma⁻¹) h
    have hlhs : Sigma⁻¹ * (Sigma * (Q - 1) * Sigma) * Sigma⁻¹ = Q - 1 := by
      calc Sigma⁻¹ * (Sigma * (Q - 1) * Sigma) * Sigma⁻¹
          = (Sigma⁻¹ * Sigma) * (Q - 1) * (Sigma * Sigma⁻¹) := by simp only [Matrix.mul_assoc]
        _ = Q - 1 := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_nonsing_inv _ hunit,
            Matrix.one_mul, Matrix.mul_one]
    have hrhs : Sigma⁻¹ * (hatSigmaᵀ * schurComplementBlock Q * hatSigma) * Sigma⁻¹ =
        (hatSigma * Sigma⁻¹)ᵀ * schurComplementBlock Q * (hatSigma * Sigma⁻¹) := by
      rw [Matrix.transpose_mul, hSigma_inv_symm.eq]
      simp only [Matrix.mul_assoc]
    rw [hlhs, hrhs] at hmul
    exact hmul.symm
  · intro h
    have hmul := congrArg (fun M ↦ Sigma * M * Sigma) h
    have hlhs : Sigma * ((hatSigma * Sigma⁻¹)ᵀ * schurComplementBlock Q *
        (hatSigma * Sigma⁻¹)) * Sigma =
        hatSigmaᵀ * schurComplementBlock Q * hatSigma := by
      rw [Matrix.transpose_mul, hSigma_inv_symm.eq]
      calc Sigma * (Sigma⁻¹ * hatSigmaᵀ * schurComplementBlock Q * (hatSigma * Sigma⁻¹)) * Sigma
          = (Sigma * Sigma⁻¹) * hatSigmaᵀ * schurComplementBlock Q * hatSigma *
              (Sigma⁻¹ * Sigma) := by simp only [Matrix.mul_assoc]
        _ = hatSigmaᵀ * schurComplementBlock Q * hatSigma := by
          rw [Matrix.mul_nonsing_inv _ hunit, Matrix.nonsing_inv_mul _ hunit,
            Matrix.one_mul, Matrix.mul_one]
    rw [hlhs] at hmul
    exact hmul.symm

end DataDrivenRiccatiEq

end Papers.arxiv_2312_06014
