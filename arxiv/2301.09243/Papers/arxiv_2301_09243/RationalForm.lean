module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuhira Nagano, "On Riemann type relations
   for theta functions on bounded symmetric domains of type I", arXiv:2301.09243,
   https://arxiv.org/abs/2301.09243, DOI: https://doi.org/10.1016/j.laa.2023.05.003. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2301_09243.RiemannRelation

import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Rational-Matrix Theta Functions as Homogeneous Polynomials

This module formalizes Section 1.3 (`\label{ThmQ}`, lines 633–732) of Nagano (`arXiv:2301.09243`),
proving that for any imaginary quadratic field $K = \mathbb{Q}(\sqrt{-d})$ ($d > 0$ squarefree)
and any positive-definite symmetric rational matrix $P \in \mathrm{Mat}(h, h; \mathbb{Q})$, the
matrix-characteristic theta series $\Theta^P\begin{bmatrix} A_0 \\ B_0 \end{bmatrix}(W)$ is a
homogeneous polynomial of degree $h$ in column-vector theta functions
$\Theta\begin{bmatrix} a \\ b \end{bmatrix}(\lambda_j W)$ ($\lambda_j \in \mathbb{Q}_{> 0}$):

1. **Rational Schur-complement block elimination and congruent diagonalization**:
   `schurTopLeft`, `schurTopRight`, `schurTrailing`, `schurElimMat`, `schurInvMat`, `schurGL`,
   `schurScalar`, and `schurDiagMat` implement Nagano's inductive block elimination
   $M^T P M = \mathrm{diag}(\lambda_1, P_1)$ and $K^T \mathrm{diag}(\lambda_1, P_1) K = P$
   ($K = M^{-1} \in \mathrm{GL}_{h+1}(\mathbb{Q})$, $\lambda_1 = \mu_1 - R P_1^{-1} R^T > 0$),
   yielding `exists_gl_rat_transpose_mul_diagonal_mul`
   ($T^T \mathrm{diag}(\lambda_1, \dots, \lambda_h) T = P$ for $T \in \mathrm{GL}_h(\mathbb{Q})$).
2. **Inductive theta reduction and Theorem 1.2**:
   `hermitianThetaChar_schur_step` combines `liftRatGL`, `hermitianThetaChar_riemannRel_repaired`,
   `hermitianThetaChar_reindex_fromBlocks`, and `hermitianThetaChar_fin_one_smul`.
   `hermitianThetaChar_ratPosDef_eq_mvPolynomial_complex` proves Theorem 1.2 in full generality
   over $\mathbb{C}$ using `MvPolynomial (Fin m) ℂ` and `MvPolynomial.IsHomogeneous`, while
   `hermitianThetaChar_ratPosDef_zero_left_eq_mvPolynomial_rat` proves that when $A_0 = 0$ (for
   arbitrary $B_0$), the homogeneous polynomial has coefficients strictly in $\mathbb{Q}$.
3. **Cyclotomic phase when $A_0 \ne 0$**:
   `not_rat_phase_general_left_char` exhibits at $d = 1, g = 1, h = 2$,
   $P = \begin{pmatrix} 1 & 1/3 \\ 1/3 & 1 \end{pmatrix}$, $A_0 = (1/3, 0)$ the nontrivial $G_2$
   character phase $\exp(-2\pi i / 9) \notin \mathbb{R}$, clarifying why $A_0 = 0$ yields
   rational polynomial coefficients whereas general $A_0 \in \mathrm{Mat}(g, h; K)$ introduces
   cyclotomic coefficients in $\mathbb{C}$.

## Main declarations

* `schurTopLeft`, `schurTopRight`, `schurTrailing`, `schurTopLeft_pos`,
  `schurTrailing_isSymm`, `schurTrailing_posDef`, `isUnit_schurTrailing_det`
* `schurElimMat`, `schurInvMat`, `schurGL`, `schurScalar`, `schurDiagMat`,
  `schurElimMat_transpose_mul_mul`, `schurInvMat_transpose_mul_mul`, `schurScalar_pos`,
  `exists_gl_rat_transpose_mul_diagonal_mul`
* `liftRatGL`, `hermitianThetaChar_schur_step`, `hermitianThetaChar_ratPosDef_eq_sum_prod`
* `hermitianThetaChar_ratPosDef_eq_mvPolynomial_complex`,
  `hermitianThetaChar_ratPosDef_zero_left_eq_mvPolynomial_rat`,
  `not_rat_phase_general_left_char`

## Source correspondence

* Block decomposition, Schur complement, and congruence identities (`\label{MPMS}`,
  lines 655–694): `schurTopLeft`, `schurTopRight`, `schurTrailing`, `schurElimMat`,
  `schurInvMat`, `schurGL`, `schurScalar`, `schurDiagMat`,
  `schurElimMat_transpose_mul_mul`, `schurInvMat_transpose_mul_mul`, `schurScalar_pos`.
* Inductive theta step (lines 695–710): `hermitianThetaChar_schur_step`.
* Theorem 1.2 (`\label{ThmQ}`, lines 640–652):
  `hermitianThetaChar_ratPosDef_eq_mvPolynomial_complex`,
  `hermitianThetaChar_ratPosDef_zero_left_eq_mvPolynomial_rat`,
  `not_rat_phase_general_left_char`.

## Formalization Notes

* **Erratum 3 (`\label{ThmQ}`, lines 640–652, 696–710)**: Theorem 1.2 states that for any
  $A_0, B_0 \in \mathrm{Mat}(g, h; K)$, $\Theta^P\begin{bmatrix} A_0 \\ B_0 \end{bmatrix}(W)$ is a
  homogeneous polynomial of degree $h$ over $\mathbb{Q}$ in $\Theta\begin{bmatrix} a \\ b
  \end{bmatrix}(\lambda_j W)$. In Theorem 1.1, however, each summand
  carries the character phase $\exp(-2\pi i\,\mathrm{Re}\,\mathrm{Tr}(A_{0,\mathbb{C}}^H
  \widetilde{B}_{\mathbb{C}}))$, which is a root of unity in $\mathbb{C} \setminus \mathbb{R}$
  when $A_0 \ne 0$ (e.g. $\exp(-2\pi i / 9)$ at $d = 1, g = 1, h = 2, P = [[1, 1/3], [1/3, 1]],
  A_0 = (1/3, 0)$, proved in `not_rat_phase_general_left_char`). Thus the polynomial has
  coefficients in $\mathbb{C}$ in general (`hermitianThetaChar_ratPosDef_eq_mvPolynomial_complex`),
  and coefficients strictly in $\mathbb{Q}$ whenever $A_0 = 0$
  (`hermitianThetaChar_ratPosDef_zero_left_eq_mvPolynomial_rat`).
-/

public section

open Complex Matrix NumberField Polynomial
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2301_09243

open scoped Papers.arxiv_2301_09243

/-! ### 1. Rational Schur-Complement Decomposition and Congruent Diagonalization -/

section SchurComplement

/-- Top-left scalar entry $\mu_1 = P_{0,0}$ of a rational $(h + 1) \times (h + 1)$ matrix. -/
def schurTopLeft {h : ℕ} (P : Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ) : ℚ := P 0 0

/-- Top-right row block $R \in \mathrm{Mat}(1, h; \mathbb{Q})$ of a rational
$(h + 1) \times (h + 1)$ matrix. -/
def schurTopRight {h : ℕ} (P : Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ) : Matrix (Fin 1) (Fin h) ℚ :=
  Matrix.of fun _ j ↦ P 0 j.succ

/-- Trailing principal $h \times h$ submatrix $P_1 \in \mathrm{Mat}(h, h; \mathbb{Q})$ of a rational
$(h + 1) \times (h + 1)$ matrix. -/
def schurTrailing {h : ℕ} (P : Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ) : Matrix (Fin h) (Fin h) ℚ :=
  P.submatrix Fin.succ Fin.succ

/-- If $P_{\mathbb{R}}$ is positive definite, then $\mu_1 = P_{0,0} > 0$. -/
theorem schurTopLeft_pos {h : ℕ} {P : Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ}
    (hPos : (P.map (algebraMap ℚ ℝ)).PosDef) : 0 < schurTopLeft P := by
  have h0 : (0 : ℝ) < ((schurTopLeft P : ℚ) : ℝ) := hPos.diag_pos
  exact Rat.cast_pos.mp h0

/-- If $P$ is symmetric, then its trailing principal $h \times h$ block $P_1$ is symmetric. -/
theorem schurTrailing_isSymm {h : ℕ} {P : Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ}
    (hSymm : P.IsSymm) : (schurTrailing P).IsSymm :=
  hSymm.submatrix Fin.succ

/-- If $P_{\mathbb{R}}$ is positive definite, then its trailing $h \times h$ block
$P_{1,\mathbb{R}}$ is positive definite. -/
theorem schurTrailing_posDef {h : ℕ} {P : Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ}
    (hPos : (P.map (algebraMap ℚ ℝ)).PosDef) :
    ((schurTrailing P).map (algebraMap ℚ ℝ)).PosDef := by
  have heq : (schurTrailing P).map (algebraMap ℚ ℝ) =
      (P.map (algebraMap ℚ ℝ)).submatrix Fin.succ Fin.succ := rfl
  rw [heq]
  exact hPos.submatrix (Fin.succ_injective h)

/-- If $P_{\mathbb{R}}$ is positive definite, then $\det P_1$ is a unit in $\mathbb{Q}$. -/
theorem isUnit_schurTrailing_det {h : ℕ} {P : Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ}
    (hPos : (P.map (algebraMap ℚ ℝ)).PosDef) : IsUnit (schurTrailing P).det := by
  have hdet_pos : 0 < ((algebraMap ℚ ℝ).mapMatrix (schurTrailing P)).det :=
    (schurTrailing_posDef hPos).det_pos
  rw [← RingHom.map_det] at hdet_pos
  change 0 < ((schurTrailing P).det : ℝ) at hdet_pos
  rw [Rat.cast_pos] at hdet_pos
  exact isUnit_iff_ne_zero.mpr hdet_pos.ne'

private def oneSumFinEquiv (h : ℕ) : Fin 1 ⊕ Fin h ≃ Fin (h + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 h))

private lemma oneSumFinEquiv_inl_zero (h : ℕ) :
    oneSumFinEquiv h (Sum.inl 0) = 0 := rfl

private lemma oneSumFinEquiv_inr_eq_succ {h : ℕ} (j : Fin h) :
    oneSumFinEquiv h (Sum.inr j) = j.succ :=
  Fin.ext (Nat.add_comm 1 j.val)

private lemma oneSumFinEquiv_symm_zero (h : ℕ) :
    (oneSumFinEquiv h).symm 0 = Sum.inl 0 :=
  (oneSumFinEquiv h).injective rfl

private lemma eq_reindex_fromBlocks_of_isSymm {h : ℕ}
    {P : Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ} (hSymm : P.IsSymm) :
    P = (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ schurTopLeft P)
      (schurTopRight P) (schurTopRight P)ᵀ (schurTrailing P)).reindex
      (oneSumFinEquiv h) (oneSumFinEquiv h) := by
  ext r s
  obtain ⟨r', rfl⟩ := (oneSumFinEquiv h).surjective r
  obtain ⟨s', rfl⟩ := (oneSumFinEquiv h).surjective s
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases r' with i₁ | i₂ <;> rcases s' with j₁ | j₂
  · rw [Fin.eq_zero i₁, Fin.eq_zero j₁]
    simp [oneSumFinEquiv_inl_zero, schurTopLeft]
  · rw [Fin.eq_zero i₁]
    simp [oneSumFinEquiv_inl_zero, oneSumFinEquiv_inr_eq_succ, schurTopRight]
  · rw [Fin.eq_zero j₁]
    simp [oneSumFinEquiv_inl_zero, oneSumFinEquiv_inr_eq_succ, schurTopRight, hSymm.apply]
  · simp [oneSumFinEquiv_inr_eq_succ, schurTrailing]

/-- Lower block-triangular Schur elimination matrix
$$M = \begin{pmatrix} 1 & 0 \\ -P_1^{-1} R^T & I_h \end{pmatrix}
\in \mathrm{Mat}(h+1, h+1; \mathbb{Q}).$$ -/
noncomputable def schurElimMat {h : ℕ} (P : Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ) :
    Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ :=
  (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℚ) 0
    (-(schurTrailing P)⁻¹ * (schurTopRight P)ᵀ) (1 : Matrix (Fin h) (Fin h) ℚ)).reindex
    (oneSumFinEquiv h) (oneSumFinEquiv h)

/-- Inverse Schur elimination matrix
$$K = M^{-1} = \begin{pmatrix} 1 & 0 \\ P_1^{-1} R^T & I_h \end{pmatrix}
\in \mathrm{Mat}(h+1, h+1; \mathbb{Q}).$$ -/
noncomputable def schurInvMat {h : ℕ} (P : Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ) :
    Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ :=
  (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℚ) 0
    ((schurTrailing P)⁻¹ * (schurTopRight P)ᵀ) (1 : Matrix (Fin h) (Fin h) ℚ)).reindex
    (oneSumFinEquiv h) (oneSumFinEquiv h)

private lemma reindex_mul_reindex {m n k : Type*} [Fintype n]
    {m' n' k' : Type*} [Fintype n'] {α : Type*} [NonUnitalNonAssocSemiring α]
    (e₁ : m ≃ m') (e₂ : n ≃ n') (e₃ : k ≃ k')
    (A : Matrix m n α) (B : Matrix n k α) :
    A.reindex e₁ e₂ * B.reindex e₂ e₃ = (A * B).reindex e₁ e₃ := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact e₂.symm.sum_comp fun x ↦ A (e₁.symm i) x * B x (e₃.symm j)

private lemma reindex_transpose {m n α : Type*} (e₁ : m ≃ n) (e₂ : m ≃ n)
    (A : Matrix m m α) : (A.reindex e₁ e₂)ᵀ = Aᵀ.reindex e₂ e₁ := rfl

/-- `schurElimMat P * schurInvMat P = 1`. -/
theorem schurElimMat_mul_schurInvMat {h : ℕ} (P : Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ) :
    schurElimMat P * schurInvMat P = 1 := by
  unfold schurElimMat schurInvMat
  rw [reindex_mul_reindex, Matrix.fromBlocks_multiply]
  simp

/-- `schurInvMat P * schurElimMat P = 1`. -/
theorem schurInvMat_mul_schurElimMat {h : ℕ} (P : Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ) :
    schurInvMat P * schurElimMat P = 1 := by
  unfold schurElimMat schurInvMat
  rw [reindex_mul_reindex, Matrix.fromBlocks_multiply]
  simp

/-- The rational invertible matrix $K = M^{-1} \in \mathrm{GL}_{h+1}(\mathbb{Q})$. -/
noncomputable def schurGL {h : ℕ} (P : Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ) :
    GL (Fin (h + 1)) ℚ where
  val := schurInvMat P
  inv := schurElimMat P
  val_inv := schurInvMat_mul_schurElimMat P
  inv_val := schurElimMat_mul_schurInvMat P

@[simp] theorem schurGL_val {h : ℕ} (P : Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ) :
    (schurGL P).val = schurInvMat P := by
  unfold schurGL; rfl

theorem schurGL_inv_val {h : ℕ} (P : Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ) :
    (schurGL P)⁻¹.val = schurElimMat P := by
  unfold schurGL; rfl

/-- Schur complement scalar $\lambda_1 = \mu_1 - R P_1^{-1} R^T \in \mathbb{Q}$. -/
noncomputable def schurScalar {h : ℕ} (P : Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ) : ℚ :=
  schurTopLeft P - (schurTopRight P * (schurTrailing P)⁻¹ * (schurTopRight P)ᵀ) 0 0

/-- Block-diagonal Schur complement matrix $S = \mathrm{diag}(\lambda_1, P_1)$. -/
noncomputable def schurDiagMat {h : ℕ} (P : Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ) :
    Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ :=
  (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ schurScalar P) 0 0 (schurTrailing P)).reindex
    (oneSumFinEquiv h) (oneSumFinEquiv h)

/-- Nagano's congruence identity:
$$M^T P M = \begin{pmatrix} \mu_1 - R P_1^{-1} R^T & 0 \\ 0 & P_1 \end{pmatrix} = S.$$ -/
theorem schurElimMat_transpose_mul_mul {h : ℕ}
    {P : Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ} (hSymm : P.IsSymm)
    (hPos : (P.map (algebraMap ℚ ℝ)).PosDef) :
    (schurElimMat P)ᵀ * P * schurElimMat P = schurDiagMat P := by
  rw [show (schurElimMat P)ᵀ * P * schurElimMat P =
      (schurElimMat P)ᵀ *
        ((Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ schurTopLeft P)
          (schurTopRight P) (schurTopRight P)ᵀ (schurTrailing P)).reindex
          (oneSumFinEquiv h) (oneSumFinEquiv h)) *
        schurElimMat P by rw [← eq_reindex_fromBlocks_of_isSymm hSymm]]
  unfold schurElimMat schurDiagMat
  set P₁ := schurTrailing P
  set R := schurTopRight P
  set μ₁ := schurTopLeft P
  have hdet : IsUnit P₁.det := isUnit_schurTrailing_det hPos
  have hP₁_inv_mul : P₁⁻¹ * P₁ = 1 := Matrix.nonsing_inv_mul P₁ hdet
  have hP₁_mul_inv : P₁ * P₁⁻¹ = 1 := Matrix.mul_nonsing_inv P₁ hdet
  have hP₁_inv_symm : (P₁⁻¹)ᵀ = P₁⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (schurTrailing_isSymm hSymm).eq]
  rw [reindex_transpose, Matrix.fromBlocks_transpose, reindex_mul_reindex, reindex_mul_reindex,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  have h12 : R + -(R * (P₁⁻¹)ᵀ * P₁) = 0 := by
    rw [hP₁_inv_symm, Matrix.mul_assoc, hP₁_inv_mul, Matrix.mul_one, add_neg_cancel]
  have h21 : Rᵀ + -(P₁ * (P₁⁻¹ * Rᵀ)) = 0 := by
    rw [← Matrix.mul_assoc, hP₁_mul_inv, Matrix.one_mul, add_neg_cancel]
  have h11 : (Matrix.of fun _ _ : Fin 1 ↦ μ₁) + -(R * (P₁⁻¹)ᵀ * Rᵀ) +
      -((0 : Matrix (Fin 1) (Fin h) ℚ) * (P₁⁻¹ * Rᵀ)) =
      Matrix.of fun _ _ : Fin 1 ↦ schurScalar P := by
    rw [Matrix.zero_mul, neg_zero, add_zero, hP₁_inv_symm]
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp [schurScalar, μ₁, R, P₁, sub_eq_add_neg]
  simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.one_mul, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.mul_one, zero_add, Matrix.transpose_mul,
    Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.mul_neg, Matrix.neg_mul]
  rw [h12, h21, h11]

/-- Inverse congruence identity: $K^T S K = P$. -/
theorem schurInvMat_transpose_mul_mul {h : ℕ}
    {P : Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ} (hSymm : P.IsSymm)
    (hPos : (P.map (algebraMap ℚ ℝ)).PosDef) :
    (schurInvMat P)ᵀ * schurDiagMat P * schurInvMat P = P := by
  have h1 : (schurInvMat P)ᵀ * (schurElimMat P)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, schurElimMat_mul_schurInvMat, Matrix.transpose_one]
  calc (schurInvMat P)ᵀ * schurDiagMat P * schurInvMat P
      = (schurInvMat P)ᵀ * ((schurElimMat P)ᵀ * P * schurElimMat P) * schurInvMat P := by
        rw [schurElimMat_transpose_mul_mul hSymm hPos]
    _ = ((schurInvMat P)ᵀ * (schurElimMat P)ᵀ) * P * (schurElimMat P * schurInvMat P) := by
        simp only [Matrix.mul_assoc]
    _ = P := by
        rw [h1, schurElimMat_mul_schurInvMat, Matrix.one_mul, Matrix.mul_one]

/-- Positivity of the Schur complement scalar $\lambda_1 = \mu_1 - R P_1^{-1} R^T > 0$. -/
theorem schurScalar_pos {h : ℕ} {P : Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ}
    (hSymm : P.IsSymm) (hPos : (P.map (algebraMap ℚ ℝ)).PosDef) :
    0 < schurScalar P := by
  let Mℝ : Matrix (Fin (h + 1)) (Fin (h + 1)) ℝ :=
    (schurElimMat P).map (algebraMap ℚ ℝ)
  let Pℝ : Matrix (Fin (h + 1)) (Fin (h + 1)) ℝ := P.map (algebraMap ℚ ℝ)
  let Sℝ : Matrix (Fin (h + 1)) (Fin (h + 1)) ℝ :=
    (schurDiagMat P).map (algebraMap ℚ ℝ)
  have hcong : Mℝᵀ * Pℝ * Mℝ = Sℝ := by
    have h := congrArg (fun X ↦ X.map (algebraMap ℚ ℝ))
      (schurElimMat_transpose_mul_mul hSymm hPos)
    simpa [Mℝ, Pℝ, Sℝ, Matrix.map_mul, Matrix.transpose_map] using h
  let e₀ : Fin (h + 1) → ℝ := Pi.single 0 1
  have hMe₀ : Mℝ *ᵥ e₀ ≠ 0 := by
    intro h0
    have hval := congrFun h0 0
    simp [Mℝ, e₀, schurElimMat, oneSumFinEquiv_symm_zero] at hval
  have hpos_quad : 0 < star (Mℝ *ᵥ e₀) ⬝ᵥ (Pℝ *ᵥ (Mℝ *ᵥ e₀)) :=
    hPos.dotProduct_mulVec_pos hMe₀
  have hquad_eq : star (Mℝ *ᵥ e₀) ⬝ᵥ (Pℝ *ᵥ (Mℝ *ᵥ e₀)) = (schurScalar P : ℝ) := by
    have hstar : star (Mℝ *ᵥ e₀) = e₀ ᵥ* Mℝᵀ := by
      ext j
      simp [mulVec, vecMul, dotProduct_comm]
    calc star (Mℝ *ᵥ e₀) ⬝ᵥ (Pℝ *ᵥ (Mℝ *ᵥ e₀))
        = (e₀ ᵥ* Mℝᵀ) ⬝ᵥ (Pℝ *ᵥ (Mℝ *ᵥ e₀)) := by rw [hstar]
      _ = e₀ ⬝ᵥ (Mℝᵀ *ᵥ (Pℝ *ᵥ (Mℝ *ᵥ e₀))) := by rw [← Matrix.dotProduct_mulVec]
      _ = e₀ ⬝ᵥ ((Mℝᵀ * Pℝ * Mℝ) *ᵥ e₀) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = e₀ ⬝ᵥ (Sℝ *ᵥ e₀) := by rw [hcong]
      _ = (schurScalar P : ℝ) := by simp [Sℝ, e₀, schurDiagMat, oneSumFinEquiv_symm_zero]
  rw [hquad_eq] at hpos_quad
  exact Rat.cast_pos.mp hpos_quad

private def consDiagGL {h : ℕ} (T₁ : GL (Fin h) ℚ) : GL (Fin (h + 1)) ℚ where
  val := (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℚ) 0 0 T₁.val).reindex
    (oneSumFinEquiv h) (oneSumFinEquiv h)
  inv := (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℚ) 0 0 T₁⁻¹.val).reindex
    (oneSumFinEquiv h) (oneSumFinEquiv h)
  val_inv := by
    rw [reindex_mul_reindex, Matrix.fromBlocks_multiply]
    simp
  inv_val := by
    rw [reindex_mul_reindex, Matrix.fromBlocks_multiply]
    simp

private lemma consDiagGL_transpose_mul_diagonal_mul {h : ℕ} (c : ℚ) (lam₁ : Fin h → ℚ)
    (T₁ : GL (Fin h) ℚ) :
    (consDiagGL T₁).valᵀ * Matrix.diagonal (Fin.cons c lam₁) * (consDiagGL T₁).val =
      (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ c) 0 0
        (T₁.valᵀ * Matrix.diagonal lam₁ * T₁.val)).reindex
        (oneSumFinEquiv h) (oneSumFinEquiv h) := by
  have hdiag : Matrix.diagonal (Fin.cons c lam₁) =
      (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ c) 0 0
        (Matrix.diagonal lam₁)).reindex (oneSumFinEquiv h) (oneSumFinEquiv h) := by
    ext r s
    obtain ⟨r', rfl⟩ := (oneSumFinEquiv h).surjective r
    obtain ⟨s', rfl⟩ := (oneSumFinEquiv h).surjective s
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases r' with i₁ | i₂ <;> rcases s' with j₁ | j₂
    · rw [Fin.eq_zero i₁, Fin.eq_zero j₁]
      simp [oneSumFinEquiv_inl_zero]
    · rw [Fin.eq_zero i₁]
      simp only [Fin.isValue, ne_eq, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, not_false_eq_true,
        diagonal_apply_ne, fromBlocks_apply₁₂, Matrix.zero_apply]
    · rw [Fin.eq_zero j₁]
      simp [oneSumFinEquiv_inl_zero, oneSumFinEquiv_inr_eq_succ, Matrix.diagonal,
        Fin.succ_ne_zero]
    · simp [oneSumFinEquiv_inr_eq_succ, Matrix.diagonal]
  rw [hdiag]
  dsimp only [consDiagGL]
  rw [reindex_transpose, Matrix.fromBlocks_transpose, reindex_mul_reindex, reindex_mul_reindex,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

/-- **Rational congruent diagonalization**: every positive-definite symmetric rational matrix
$P \in \mathrm{Mat}(h, h; \mathbb{Q})$ satisfies $T^T \mathrm{diag}(\lambda_1, \dots, \lambda_h)
T = P$ for some $T \in \mathrm{GL}_h(\mathbb{Q})$ and positive rational weights
$\lambda_1, \dots, \lambda_h > 0$. -/
theorem exists_gl_rat_transpose_mul_diagonal_mul :
    ∀ {h : ℕ} {P : Matrix (Fin h) (Fin h) ℚ},
      P.IsSymm → (P.map (algebraMap ℚ ℝ)).PosDef →
      ∃ (T : GL (Fin h) ℚ) (lam : Fin h → ℚ),
        (∀ j, 0 < lam j) ∧ T.valᵀ * Matrix.diagonal lam * T.val = P
  | 0, P, _, _ => by
    refine ⟨1, Fin.elim0, fun j ↦ Fin.elim0 j, ?_⟩
    ext i _
    exact Fin.elim0 i
  | h + 1, P, hSymm, hPos => by
    obtain ⟨T₁, lam₁, hlam₁, hT₁⟩ :=
      exists_gl_rat_transpose_mul_diagonal_mul (schurTrailing_isSymm hSymm)
        (schurTrailing_posDef hPos)
    refine ⟨consDiagGL T₁ * schurGL P, Fin.cons (schurScalar P) lam₁, ?_, ?_⟩
    · intro j
      refine Fin.cases (schurScalar_pos hSymm hPos) hlam₁ j
    · have hmul : (consDiagGL T₁ * schurGL P).val = (consDiagGL T₁).val * (schurGL P).val := rfl
      rw [hmul, Matrix.transpose_mul]
      calc (schurGL P).valᵀ * (consDiagGL T₁).valᵀ *
            Matrix.diagonal (Fin.cons (schurScalar P) lam₁) *
            ((consDiagGL T₁).val * (schurGL P).val)
          = (schurGL P).valᵀ * ((consDiagGL T₁).valᵀ *
              Matrix.diagonal (Fin.cons (schurScalar P) lam₁) *
              (consDiagGL T₁).val) * (schurGL P).val := by
            simp only [Matrix.mul_assoc]
        _ = (schurInvMat P)ᵀ * schurDiagMat P * schurInvMat P := by
            rw [consDiagGL_transpose_mul_diagonal_mul, hT₁, schurGL_val]
            rfl
        _ = P := schurInvMat_transpose_mul_mul hSymm hPos

end SchurComplement

/-! ### 2. Lifting to `ImagQuadField d` and Inductive Theta Reduction -/

section ThetaSchurInduction

/-- Lift an invertible rational matrix $T \in \mathrm{GL}_h(\mathbb{Q})$ to
$\mathrm{GL}_h(K)$ via the canonical inclusion $\mathbb{Q} \hookrightarrow K$. -/
def liftRatGL (d : ℕ) [NeZero d] {h : ℕ} (T : GL (Fin h) ℚ) :
    GL (Fin h) (ImagQuadField d) where
  val := T.val.map (algebraMap ℚ (ImagQuadField d))
  inv := T⁻¹.val.map (algebraMap ℚ (ImagQuadField d))
  val_inv := by
    rw [← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one (algebraMap ℚ (ImagQuadField d)) (map_zero _) (map_one _)]
  inv_val := by
    rw [← Matrix.map_mul, Units.inv_mul,
      Matrix.map_one (algebraMap ℚ (ImagQuadField d)) (map_zero _) (map_one _)]

@[simp] theorem liftRatGL_val (d : ℕ) [NeZero d] {h : ℕ} (T : GL (Fin h) ℚ) :
    (liftRatGL d T).val = T.val.map (algebraMap ℚ (ImagQuadField d)) := by
  unfold liftRatGL; rfl

theorem liftRatGL_inv_val (d : ℕ) [NeZero d] {h : ℕ} (T : GL (Fin h) ℚ) :
    (liftRatGL d T)⁻¹.val = T⁻¹.val.map (algebraMap ℚ (ImagQuadField d)) := by
  unfold liftRatGL; rfl

/-- Complexifying `liftRatGL d T` agrees with entrywise coercion
$\mathbb{Q} \hookrightarrow \mathbb{C}$. -/
theorem mapImagQuadComplex_liftRatGL_val (d : ℕ) [NeZero d] {h : ℕ} (T : GL (Fin h) ℚ) :
    mapImagQuadComplex d (liftRatGL d T).val = T.val.map (algebraMap ℚ ℂ) := by
  ext i j
  simp only [mapImagQuadComplex_apply, liftRatGL_val, Matrix.map_apply]
  exact (imagQuadToComplex d).commutes (T.val i j)

/-- Conjugate transpose of a rational matrix lifted to `ImagQuadField d` equals its transpose. -/
theorem conjTranspose_liftRatGL_val (d : ℕ) [NeZero d] {h : ℕ} (T : GL (Fin h) ℚ) :
    ((liftRatGL d T).val)ᴴ = T.valᵀ.map (algebraMap ℚ (ImagQuadField d)) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [liftRatGL_val, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.transpose_apply]
  exact QuadraticAlgebra.ext (by simp) (by simp)

private theorem conjTranspose_map_rat_complex {m n : Type*} (A : Matrix m n ℚ) :
    (A.map (algebraMap ℚ ℂ))ᴴ = Aᵀ.map (algebraMap ℚ ℂ) := by
  refine Matrix.ext fun i j ↦ ?_
  simp

private lemma posDef_map_rat_complex {h : ℕ} {P : Matrix (Fin h) (Fin h) ℚ}
    (hPos : (P.map (algebraMap ℚ ℝ)).PosDef) :
    (P.map (algebraMap ℚ ℂ)).PosDef := by
  let Pℝ : Matrix (Fin h) (Fin h) ℝ := P.map (algebraMap ℚ ℝ)
  have hHerm : (P.map (algebraMap ℚ ℂ)).IsHermitian := by
    ext i j
    have hij : P j i = P i j := Rat.cast_injective (hPos.1.apply i j)
    simp [hij]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x hx ↦ ?_⟩
  let xRe : Fin h → ℝ := fun i ↦ (x i).re
  let xIm : Fin h → ℝ := fun i ↦ (x i).im
  have hquad : star x ⬝ᵥ (P.map (algebraMap ℚ ℂ)) *ᵥ x =
      ((star xRe ⬝ᵥ Pℝ *ᵥ xRe + star xIm ⬝ᵥ Pℝ *ᵥ xIm : ℝ) : ℂ) := by
    have hre : (star x ⬝ᵥ (P.map (algebraMap ℚ ℂ)) *ᵥ x).re =
        star xRe ⬝ᵥ Pℝ *ᵥ xRe + star xIm ⬝ᵥ Pℝ *ᵥ xIm := by
      simp [dotProduct, mulVec, Complex.re_sum, Finset.mul_sum, Finset.sum_add_distrib,
        xRe, xIm, Pℝ]
    have him : (star x ⬝ᵥ (P.map (algebraMap ℚ ℂ)) *ᵥ x).im = 0 := by
      have hself : star (star x ⬝ᵥ (P.map (algebraMap ℚ ℂ)) *ᵥ x) =
          star x ⬝ᵥ (P.map (algebraMap ℚ ℂ)) *ᵥ x := by
        conv_lhs => rw [star_dotProduct, star_star, star_mulVec, hHerm.eq]
        exact (Matrix.dotProduct_mulVec (star x) (P.map (algebraMap ℚ ℂ)) x).symm
      exact Complex.conj_eq_iff_im.mp hself
    exact Complex.ext (by simp [hre]) (by simp [him])
  rw [hquad]
  refine RCLike.ofReal_pos.mpr ?_
  by_cases hre0 : xRe = 0
  · have him0 : xIm ≠ 0 := fun him0 ↦ hx (funext fun i ↦
      Complex.ext (congrFun hre0 i) (congrFun him0 i))
    rw [hre0, star_zero, zero_dotProduct]
    exact add_pos_of_nonneg_of_pos le_rfl (hPos.dotProduct_mulVec_pos him0)
  · exact add_pos_of_pos_of_nonneg (hPos.dotProduct_mulVec_pos hre0)
      (hPos.posSemidef.dotProduct_mulVec_nonneg _)

private lemma posDef_fromBlocks_zero {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℂ} (hA : A.PosDef) {D : Matrix n n ℂ} (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.isHermitian_fromBlocks_iff, hA.1, hD.1], fun x hx ↦ ?_⟩
  have hsum : star x ⬝ᵥ (Matrix.fromBlocks A 0 0 D) *ᵥ x =
      star (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) +
      star (x ∘ Sum.inr) ⬝ᵥ D *ᵥ (x ∘ Sum.inr) := by
    simp [dotProduct, mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  rw [hsum]
  by_cases h1 : x ∘ Sum.inl = 0
  · have h2 : x ∘ Sum.inr ≠ 0 := fun h2 ↦ hx (funext fun s ↦ by
      rcases s with i | j
      · exact congrFun h1 i
      · exact congrFun h2 j)
    rw [h1, star_zero, zero_dotProduct, zero_add]
    exact hD.dotProduct_mulVec_pos h2
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h1)
      (hD.posSemidef.dotProduct_mulVec_nonneg _)

private lemma posDef_schurDiagMat_complex {h : ℕ}
    {P : Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ} (hSymm : P.IsSymm)
    (hPos : (P.map (algebraMap ℚ ℝ)).PosDef) :
    ((schurDiagMat P).map (algebraMap ℚ ℂ)).PosDef := by
  have h1 : (Matrix.of fun _ _ : Fin 1 ↦ ((schurScalar P : ℚ) : ℂ)).PosDef := by
    have heq : (Matrix.of fun _ _ : Fin 1 ↦ ((schurScalar P : ℚ) : ℂ)) =
        ((schurScalar P : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp
    rw [heq]
    exact Matrix.PosDef.one.smul
      (RCLike.ofReal_pos.mpr (Rat.cast_pos.mpr (schurScalar_pos hSymm hPos)))
  have h2 : ((schurTrailing P).map (algebraMap ℚ ℂ)).PosDef :=
    posDef_map_rat_complex (schurTrailing_posDef hPos)
  have hS : (schurDiagMat P).map (algebraMap ℚ ℂ) =
      (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ ((schurScalar P : ℚ) : ℂ)) 0 0
        ((schurTrailing P).map (algebraMap ℚ ℂ))).reindex
        (oneSumFinEquiv h) (oneSumFinEquiv h) := by
    ext r s
    simp only [Matrix.map_apply, schurDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply,
      oneSumFinEquiv, Equiv.symm_trans_apply]
    rcases finSumFinEquiv.symm ((finCongr (Nat.add_comm 1 h)).symm r) with i₁ | i₂ <;>
      rcases finSumFinEquiv.symm ((finCongr (Nat.add_comm 1 h)).symm s) with j₁ | j₂ <;>
      simp
  rw [hS]
  exact (posDef_fromBlocks_zero h1 h2).submatrix (oneSumFinEquiv h).symm.injective

private lemma hermitianThetaChar_reindex_cols (d : ℕ) [NeZero d] {g m n : ℕ}
    (e : Fin m ≃ Fin n) (P : Matrix (Fin m) (Fin m) ℂ)
    (A₀ B₀ : Matrix (Fin g) (Fin m) (ImagQuadField d))
    (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianThetaChar d (P.reindex e e) (A₀.submatrix id e.symm)
      (B₀.submatrix id e.symm) W =
    hermitianThetaChar d P A₀ B₀ W := by
  let eMat : Matrix (Fin g) (Fin m) (𝓞 (ImagQuadField d)) ≃
      Matrix (Fin g) (Fin n) (𝓞 (ImagQuadField d)) :=
    { toFun := fun N ↦ N.submatrix id e.symm
      invFun := fun N ↦ N.submatrix id e
      left_inv := fun N ↦ Matrix.ext fun i j ↦ by simp
      right_inv := fun N ↦ Matrix.ext fun i j ↦ by simp }
  rw [hermitianThetaChar_def, hermitianThetaChar_def, ← eMat.tsum_eq]
  refine tsum_congr fun N ↦ ?_
  rw [hermitianThetaCharTerm_def, hermitianThetaCharTerm_def]
  dsimp only
  congr 1
  set X : Matrix (Fin g) (Fin m) ℂ :=
    mapImagQuadComplex d (N.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) + A₀)
  set Bℂ : Matrix (Fin g) (Fin m) ℂ := mapImagQuadComplex d B₀
  have hX' : mapImagQuadComplex d
      ((eMat N).map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) +
        A₀.submatrix id e.symm) = X.submatrix id e.symm :=
    Matrix.ext fun i j ↦ by simp [X, eMat]
  have hB' : mapImagQuadComplex d (B₀.submatrix id e.symm) = Bℂ.submatrix id e.symm :=
    Matrix.ext fun i j ↦ by simp [Bℂ]
  rw [hX', hB']
  have htr1 :
      Matrix.trace ((X.submatrix id e.symm)ᴴ * W * X.submatrix id e.symm * P.reindex e e) =
      Matrix.trace (Xᴴ * W * X * P) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, id_eq, Matrix.reindex_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Equiv.symm_apply_apply]
  have htr2 : Matrix.trace ((X.submatrix id e.symm)ᴴ * Bℂ.submatrix id e.symm) =
      Matrix.trace (Xᴴ * Bℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, id_eq]
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
  rw [htr1, htr2]

private lemma hermitianThetaChar_schurDiagMat (d : ℕ) [NeZero d] {g h : ℕ}
    {P : Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ} (hSymm : P.IsSymm)
    (hPos : (P.map (algebraMap ℚ ℝ)).PosDef)
    (X Y : Matrix (Fin g) (Fin (h + 1)) (ImagQuadField d))
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    hermitianThetaChar d ((schurDiagMat P).map (algebraMap ℚ ℂ)) X Y W =
      hermitianThetaVec d (fun i ↦ X i 0) (fun i ↦ Y i 0) ((schurScalar P : ℂ) • W) *
        hermitianThetaChar d ((schurTrailing P).map (algebraMap ℚ ℂ))
          (X.submatrix id Fin.succ) (Y.submatrix id Fin.succ) W := by
  let lam₁ := schurScalar P
  let P₁ := schurTrailing P
  have h1 : (Matrix.of fun _ _ : Fin 1 ↦ ((lam₁ : ℚ) : ℂ)).PosDef := by
    have heq : (Matrix.of fun _ _ : Fin 1 ↦ ((lam₁ : ℚ) : ℂ)) =
        ((lam₁ : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp
    rw [heq]
    exact Matrix.PosDef.one.smul
      (RCLike.ofReal_pos.mpr (Rat.cast_pos.mpr (schurScalar_pos hSymm hPos)))
  have h2 : (P₁.map (algebraMap ℚ ℂ)).PosDef :=
    posDef_map_rat_complex (schurTrailing_posDef hPos)
  let e1h : Fin (1 + h) ≃ Fin (h + 1) := finCongr (Nat.add_comm 1 h)
  have hS : (schurDiagMat P).map (algebraMap ℚ ℂ) =
      ((Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ ((lam₁ : ℚ) : ℂ)) 0 0
        (P₁.map (algebraMap ℚ ℂ))).reindex finSumFinEquiv finSumFinEquiv).reindex e1h e1h := by
    ext r s
    simp only [Matrix.map_apply, schurDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply,
      oneSumFinEquiv, Equiv.symm_trans_apply, lam₁, P₁]
    rcases finSumFinEquiv.symm ((finCongr (Nat.add_comm 1 h)).symm r) with i₁ | i₂ <;>
      rcases finSumFinEquiv.symm ((finCongr (Nat.add_comm 1 h)).symm s) with j₁ | j₂ <;>
      simp
  have hX_id : (X.submatrix id e1h).submatrix id e1h.symm = X :=
    Matrix.ext fun i j ↦ by simp
  have hY_id : (Y.submatrix id e1h).submatrix id e1h.symm = Y :=
    Matrix.ext fun i j ↦ by simp
  have hleft : (Matrix.of fun _ _ : Fin 1 ↦ ((lam₁ : ℚ) : ℂ)) =
      (lam₁ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp
  have hsub1 : (X.submatrix id e1h).submatrix id (Fin.castAdd h) =
      Matrix.of fun (i : Fin g) (_ : Fin 1) ↦ X i 0 := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Fin.eq_zero j]
    rfl
  have hsub2 : (Y.submatrix id e1h).submatrix id (Fin.castAdd h) =
      Matrix.of fun (i : Fin g) (_ : Fin 1) ↦ Y i 0 := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Fin.eq_zero j]
    rfl
  have hsucc1 : (X.submatrix id e1h).submatrix id (Fin.natAdd 1) =
      X.submatrix id Fin.succ := by
    refine Matrix.ext fun i j ↦ ?_
    dsimp only [Matrix.submatrix_apply, id_eq, e1h, finCongr_apply]
    exact congrArg (X i) (Fin.ext (Nat.add_comm (1 : ℕ) j.val))
  have hsucc2 : (Y.submatrix id e1h).submatrix id (Fin.natAdd 1) =
      Y.submatrix id Fin.succ := by
    refine Matrix.ext fun i j ↦ ?_
    dsimp only [Matrix.submatrix_apply, id_eq, e1h, finCongr_apply]
    exact congrArg (Y i) (Fin.ext (Nat.add_comm (1 : ℕ) j.val))
  calc hermitianThetaChar d ((schurDiagMat P).map (algebraMap ℚ ℂ)) X Y W
      = hermitianThetaChar d ((schurDiagMat P).map (algebraMap ℚ ℂ))
          ((X.submatrix id e1h).submatrix id e1h.symm)
          ((Y.submatrix id e1h).submatrix id e1h.symm) W := by
        rw [hX_id, hY_id]
    _ = _ := by
        rw [hS, hermitianThetaChar_reindex_cols d e1h _ (X.submatrix id e1h) (Y.submatrix id e1h) W,
          hermitianThetaChar_reindex_fromBlocks d h1 h2 _ _ hW, hleft,
          hermitianThetaChar_fin_one_smul, hsub1, hsub2, hsucc1, hsucc2]
        rfl

/-- **Single-step Schur theta reduction**: expresses
$\Theta^P\begin{bmatrix} A_0 \\ B_0 \end{bmatrix}(W)$ as a finite linear combination of products
$\Theta\begin{bmatrix} a \\ b \end{bmatrix}(\lambda_1 W) \cdot
\Theta^{P_1}\begin{bmatrix} A_1 \\ B_1 \end{bmatrix}(W)$ using Theorem 1.1
(`hermitianThetaChar_riemannRel_repaired`) and block-diagonal factorization. -/
theorem hermitianThetaChar_schur_step (d : ℕ) [NeZero d] (hsf : Squarefree d) {g h : ℕ}
    {P : Matrix (Fin (h + 1)) (Fin (h + 1)) ℚ} (hSymm : P.IsSymm)
    (hPos : (P.map (algebraMap ℚ ℝ)).PosDef)
    (A₀ B₀ : Matrix (Fin g) (Fin (h + 1)) (ImagQuadField d))
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    let T := liftRatGL d (schurGL P)
    let A₁ := A₀ * (T.val)ᴴ
    let B₁ := B₀ * T⁻¹.val
    let P₁ := schurTrailing P
    let lam₁ := schurScalar P
    hermitianThetaChar d (P.map (algebraMap ℚ ℂ)) A₀ B₀ W =
      ((Fintype.card (thetaGroupG2 d g (h + 1) T) : ℂ))⁻¹ *
        ∑ B : thetaGroupG2 d g (h + 1) T, ∑ A : thetaGroupG1 d g (h + 1) T,
          Quotient.liftOn' B
            (fun B' ↦ Quotient.liftOn' A
              (fun A' ↦
                Complex.exp (-2 * ↑Real.pi * Complex.I *
                    ↑(Matrix.trace ((mapImagQuadComplex d A₁)ᴴ *
                      mapImagQuadComplex d (tildeMat d B'.1))).re) *
                  hermitianThetaVec d (fun i ↦ (A₁ + A'.1) i 0)
                    (fun i ↦ (B₁ + tildeMat d B'.1) i 0) ((lam₁ : ℂ) • W) *
                  hermitianThetaChar d (P₁.map (algebraMap ℚ ℂ))
                    ((A₁ + A'.1).submatrix id Fin.succ)
                    ((B₁ + tildeMat d B'.1).submatrix id Fin.succ) W)
              (fun A₁' A₂' hA ↦ by
                have hrel := riemannSummand_tilde_wellDef_left A₁ B₁
                  ((schurDiagMat P).map (algebraMap ℚ ℂ)) W T B' A₁' A₂' hA
                rw [hermitianThetaChar_schurDiagMat d hSymm hPos _ _ hW,
                  hermitianThetaChar_schurDiagMat d hSymm hPos _ _ hW,
                  ← mul_assoc, ← mul_assoc] at hrel
                dsimp only [lam₁, P₁]
                exact hrel))
            (fun B₁' B₂' hB ↦ thetaGroupG1_liftOn_congr A fun A' ↦ by
              have hrel := riemannSummand_tilde_wellDef_right hsf A₁ B₁
                ((schurDiagMat P).map (algebraMap ℚ ℂ)) W T A' B₁' B₂' hB
              rw [hermitianThetaChar_schurDiagMat d hSymm hPos _ _ hW,
                hermitianThetaChar_schurDiagMat d hSymm hPos _ _ hW,
                ← mul_assoc, ← mul_assoc] at hrel
              dsimp only [lam₁, P₁]
              exact hrel) := by
  dsimp only
  set T := liftRatGL d (schurGL P)
  set A₁ := A₀ * (T.val)ᴴ
  set B₁ := B₀ * T⁻¹.val
  have hQ : (mapImagQuadComplex d T.val)ᴴ *
      ((schurDiagMat P).map (algebraMap ℚ ℂ)) * mapImagQuadComplex d T.val =
      P.map (algebraMap ℚ ℂ) := by
    rw [mapImagQuadComplex_liftRatGL_val, conjTranspose_map_rat_complex, ← Matrix.map_mul,
      ← Matrix.map_mul, schurGL_val, schurInvMat_transpose_mul_mul hSymm hPos]
  have hA₁ : A₁ * (T⁻¹.val)ᴴ = A₀ := by
    dsimp only [A₁]
    rw [Matrix.mul_assoc, ← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one,
      Matrix.mul_one]
  have hB₁ : B₁ * T.val = B₀ := by
    dsimp only [B₁]
    rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have hrel := hermitianThetaChar_riemannRel_repaired hsf A₁ B₁ T
    (posDef_schurDiagMat_complex hSymm hPos) hW
  dsimp only at hrel
  rw [hQ, hA₁, hB₁] at hrel
  rw [hrel]
  congr 1
  refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun A _ ↦ ?_
  refine Quotient.inductionOn' B fun B' ↦ Quotient.inductionOn' A fun A' ↦ ?_
  simp only [Quotient.liftOn'_mk'', hermitianThetaChar_schurDiagMat d hSymm hPos _ _ hW, mul_assoc]
  dsimp only [A₁, B₁, T]

/-- **Finite product expansion for rational positive-definite $P$**: combining rational
congruent diagonalization (`exists_gl_rat_transpose_mul_diagonal_mul`),
`hermitianThetaChar_riemannRel_repaired`, and `hermitianThetaChar_diagonal_rat` expresses
$\Theta^P\begin{bmatrix} A_0 \\ B_0 \end{bmatrix}(W)$ as a finite linear combination of $h$-fold
products $\prod_{j=1}^h \Theta\begin{bmatrix} a_j \\ b_j \end{bmatrix}(\lambda_j W)$, with
rational coefficients whenever $A_0 = 0$. -/
theorem hermitianThetaChar_ratPosDef_eq_sum_prod (d : ℕ) [NeZero d] (hsf : Squarefree d) {g h : ℕ}
    {P : Matrix (Fin h) (Fin h) ℚ} (hSymm : P.IsSymm)
    (hPos : (P.map (algebraMap ℚ ℝ)).PosDef)
    (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d)) :
    ∃ (n : ℕ) (lam : Fin h → ℚ) (_ : ∀ j, 0 < lam j)
      (coeff : Fin n → ℂ) (coeffQ : Fin n → ℚ)
      (aVec bVec : Fin n → Fin h → Fin g → ImagQuadField d),
      (A₀ = 0 → ∀ r, coeff r = (coeffQ r : ℂ)) ∧
      ∀ {W : Matrix (Fin g) (Fin g) ℂ}, W.IsHermitianUpperHalf →
        hermitianThetaChar d (P.map (algebraMap ℚ ℂ)) A₀ B₀ W =
          ∑ r : Fin n, coeff r *
            ∏ j : Fin h, hermitianThetaVec d (aVec r j) (bVec r j) ((lam j : ℂ) • W) := by
  obtain ⟨T₀, lam, hlam, hT₀⟩ := exists_gl_rat_transpose_mul_diagonal_mul hSymm hPos
  let T := liftRatGL d T₀
  let A₁ := A₀ * (T.val)ᴴ
  let B₁ := B₀ * T⁻¹.val
  let ι := thetaGroupG2 d g h T × thetaGroupG1 d g h T
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let cG2 : ℚ := ((Fintype.card (thetaGroupG2 d g h T) : ℚ))⁻¹
  refine ⟨Fintype.card ι, lam, hlam,
    fun r ↦ (cG2 : ℂ) *
      Complex.exp (-2 * ↑Real.pi * Complex.I *
        ↑(Matrix.trace ((mapImagQuadComplex d A₁)ᴴ *
          mapImagQuadComplex d (tildeMat d (Quotient.out (e r).1).1))).re),
    fun _ ↦ cG2,
    fun r j i ↦ (A₁ + (Quotient.out (e r).2).1) i j,
    fun r j i ↦ (B₁ + tildeMat d (Quotient.out (e r).1).1) i j, ?_, ?_⟩
  · intro hA₀ r
    have hA₁0 : A₁ = 0 := by simp [A₁, hA₀]
    have hmap0 : mapImagQuadComplex d (0 : Matrix (Fin g) (Fin h) (ImagQuadField d)) = 0 :=
      Matrix.ext fun _ _ ↦ by simp
    simp [hA₁0, hmap0]
  · intro W hW
    have hQ : (mapImagQuadComplex d T.val)ᴴ *
        ((Matrix.diagonal lam).map (algebraMap ℚ ℂ)) * mapImagQuadComplex d T.val =
        P.map (algebraMap ℚ ℂ) := by
      rw [mapImagQuadComplex_liftRatGL_val, conjTranspose_map_rat_complex, ← Matrix.map_mul,
        ← Matrix.map_mul, hT₀]
    have hdiag_pos : ((Matrix.diagonal lam).map (algebraMap ℚ ℂ)).PosDef := by
      have heq : (Matrix.diagonal lam).map (algebraMap ℚ ℂ) =
          Matrix.diagonal fun j ↦ ((lam j : ℝ) : ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
      rw [heq]
      exact Matrix.PosDef.diagonal fun j ↦ by exact_mod_cast Rat.cast_pos.mpr (hlam j)
    have hA₁ : A₁ * (T⁻¹.val)ᴴ = A₀ := by
      dsimp only [A₁]
      rw [Matrix.mul_assoc, ← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one,
        Matrix.mul_one]
    have hB₁ : B₁ * T.val = B₀ := by
      dsimp only [B₁]
      rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    have hrel := hermitianThetaChar_riemannRel_repaired hsf A₁ B₁ T hdiag_pos hW
    change hermitianThetaChar d ((mapImagQuadComplex d T.val)ᴴ *
        ((Matrix.diagonal lam).map (algebraMap ℚ ℂ)) * mapImagQuadComplex d T.val)
      (A₁ * (T⁻¹.val)ᴴ) (B₁ * T.val) W = _ at hrel
    rw [hQ, hA₁, hB₁] at hrel
    have hrhs :
        (∑ r : Fin (Fintype.card ι),
          ((cG2 : ℂ) *
            Complex.exp (-2 * ↑Real.pi * Complex.I *
              ↑(Matrix.trace ((mapImagQuadComplex d A₁)ᴴ *
                mapImagQuadComplex d (tildeMat d (Quotient.out (e r).1).1))).re)) *
          ∏ j : Fin h,
            hermitianThetaVec d (fun i ↦ (A₁ + (Quotient.out (e r).2).1) i j)
              (fun i ↦ (B₁ + tildeMat d (Quotient.out (e r).1).1) i j) ((lam j : ℂ) • W)) =
        ∑ B : thetaGroupG2 d g h T, ∑ A : thetaGroupG1 d g h T,
          ((cG2 : ℂ) *
            Complex.exp (-2 * ↑Real.pi * Complex.I *
              ↑(Matrix.trace ((mapImagQuadComplex d A₁)ᴴ *
                mapImagQuadComplex d (tildeMat d (Quotient.out B).1))).re)) *
          ∏ j : Fin h,
            hermitianThetaVec d (fun i ↦ (A₁ + (Quotient.out A).1) i j)
              (fun i ↦ (B₁ + tildeMat d (Quotient.out B).1) i j) ((lam j : ℂ) • W) := by
      rw [Equiv.sum_comp e (fun p : ι ↦
        ((cG2 : ℂ) *
          Complex.exp (-2 * ↑Real.pi * Complex.I *
            ↑(Matrix.trace ((mapImagQuadComplex d A₁)ᴴ *
              mapImagQuadComplex d (tildeMat d (Quotient.out p.1).1))).re)) *
        ∏ j : Fin h,
          hermitianThetaVec d (fun i ↦ (A₁ + (Quotient.out p.2).1) i j)
            (fun i ↦ (B₁ + tildeMat d (Quotient.out p.1).1) i j) ((lam j : ℂ) • W)),
        Fintype.sum_prod_type]
    rw [hrel, Finset.mul_sum, hrhs]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun A _ ↦ ?_
    have hB_eq : B = Quotient.mk'' (Quotient.out B) := (Quotient.out_eq' B).symm
    have hA_eq : A = Quotient.mk'' (Quotient.out A) := (Quotient.out_eq' A).symm
    conv_lhs => rw [hB_eq, hA_eq]
    simp only [Quotient.liftOn'_mk'']
    have hdiag_eq : (Matrix.diagonal lam).map (algebraMap ℚ ℂ) =
        Matrix.diagonal fun j ↦ (lam j : ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
    rw [hdiag_eq, hermitianThetaChar_diagonal_rat d hlam _ _ hW]
    simp [cG2, mul_assoc]

end ThetaSchurInduction

/-! ### 3. Theorem 1.2: Homogeneous `MvPolynomial` Representation -/

section TheoremOneTwo

private lemma isHomogeneous_sum_C_mul_prod_X {R : Type*} [CommSemiring R] {n h : ℕ}
    (coeff : Fin n → R) :
    (∑ r : Fin n, MvPolynomial.C (coeff r) *
      ∏ j : Fin h, MvPolynomial.X (finProdFinEquiv (r, j))).IsHomogeneous h := by
  refine MvPolynomial.IsHomogeneous.sum Finset.univ _ h fun r _ ↦ ?_
  have hprod : (∏ j : Fin h,
      (MvPolynomial.X (finProdFinEquiv (r, j)) : MvPolynomial (Fin (n * h)) R)).IsHomogeneous
      (∑ _ : Fin h, 1) :=
    MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun j _ ↦ MvPolynomial.isHomogeneous_X R _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hprod
  exact hprod.C_mul (coeff r)

/-- **Theorem 1.2 (`\label{ThmQ}`, general characteristics over $\mathbb{C}$)**: for any
positive squarefree $d$, positive-definite symmetric rational matrix
$P \in \mathrm{Mat}(h, h; \mathbb{Q})$, and characteristics $A_0, B_0 \in \mathrm{Mat}(g, h; K)$,
there exist positive rational weights $\lambda_1, \dots, \lambda_h > 0$, column characteristics
$a_k, b_k \in K^g$, and a homogeneous multivariate polynomial $F \in \mathbb{C}[X_1, \dots, X_m]$
of degree $h$ expressing $\Theta^P\begin{bmatrix} A_0 \\ B_0 \end{bmatrix}(W)$ for all
$W \in \mathbb{H}_{\mathrm{I}}^{(g)}$. -/
theorem hermitianThetaChar_ratPosDef_eq_mvPolynomial_complex (d : ℕ) [NeZero d]
    (hsf : Squarefree d) {g h : ℕ}
    {P : Matrix (Fin h) (Fin h) ℚ} (hSymm : P.IsSymm)
    (hPos : (P.map (algebraMap ℚ ℝ)).PosDef)
    (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d)) :
    ∃ (m : ℕ) (lam : Fin h → ℚ) (_ : ∀ j, 0 < lam j)
      (idx : Fin m → Fin h) (a b : Fin m → Fin g → ImagQuadField d)
      (F : MvPolynomial (Fin m) ℂ),
      F.IsHomogeneous h ∧
      ∀ {W : Matrix (Fin g) (Fin g) ℂ}, W.IsHermitianUpperHalf →
        hermitianThetaChar d (P.map (algebraMap ℚ ℂ)) A₀ B₀ W =
          MvPolynomial.eval
            (fun k ↦ hermitianThetaVec d (a k) (b k) ((lam (idx k) : ℂ) • W)) F := by
  obtain ⟨n, lam, hlam, coeff, _, aVec, bVec, _, hsum⟩ :=
    hermitianThetaChar_ratPosDef_eq_sum_prod d hsf hSymm hPos A₀ B₀
  refine ⟨n * h, lam, hlam,
    fun k ↦ (finProdFinEquiv.symm k).2,
    fun k ↦ aVec (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,
    fun k ↦ bVec (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,
    ∑ r : Fin n, MvPolynomial.C (coeff r) *
      ∏ j : Fin h, MvPolynomial.X (finProdFinEquiv (r, j)),
    isHomogeneous_sum_C_mul_prod_X coeff, fun hW ↦ ?_⟩
  rw [hsum hW, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [MvPolynomial.eval_X]
  simp

/-- **Theorem 1.2 (`\label{ThmQ}`, zero left characteristic over $\mathbb{Q}$)**: when $A_0 = 0$
and $B_0 \in \mathrm{Mat}(g, h; K)$ is arbitrary, the homogeneous polynomial $F$ of degree $h$
expressing $\Theta^P\begin{bmatrix} 0 \\ B_0 \end{bmatrix}(W)$ has coefficients strictly in
$\mathbb{Q}$. -/
theorem hermitianThetaChar_ratPosDef_zero_left_eq_mvPolynomial_rat (d : ℕ) [NeZero d]
    (hsf : Squarefree d) {g h : ℕ}
    {P : Matrix (Fin h) (Fin h) ℚ} (hSymm : P.IsSymm)
    (hPos : (P.map (algebraMap ℚ ℝ)).PosDef)
    (B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d)) :
    ∃ (m : ℕ) (lam : Fin h → ℚ) (_ : ∀ j, 0 < lam j)
      (idx : Fin m → Fin h) (a b : Fin m → Fin g → ImagQuadField d)
      (F : MvPolynomial (Fin m) ℚ),
      F.IsHomogeneous h ∧
      ∀ {W : Matrix (Fin g) (Fin g) ℂ}, W.IsHermitianUpperHalf →
        hermitianThetaChar d (P.map (algebraMap ℚ ℂ)) 0 B₀ W =
          MvPolynomial.eval
            (fun k ↦ hermitianThetaVec d (a k) (b k) ((lam (idx k) : ℂ) • W))
            (F.map (algebraMap ℚ ℂ)) := by
  obtain ⟨n, lam, hlam, coeff, coeffQ, aVec, bVec, hrat, hsum⟩ :=
    hermitianThetaChar_ratPosDef_eq_sum_prod d hsf hSymm hPos 0 B₀
  refine ⟨n * h, lam, hlam,
    fun k ↦ (finProdFinEquiv.symm k).2,
    fun k ↦ aVec (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,
    fun k ↦ bVec (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,
    ∑ r : Fin n, MvPolynomial.C (coeffQ r) *
      ∏ j : Fin h, MvPolynomial.X (finProdFinEquiv (r, j)),
    isHomogeneous_sum_C_mul_prod_X coeffQ, fun hW ↦ ?_⟩
  rw [hsum hW, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.eval_C, map_prod, map_prod,
    hrat rfl r]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [MvPolynomial.map_X, MvPolynomial.eval_X]
  simp

end TheoremOneTwo

/-! ### 4. Non-Real Cyclotomic Character Phase for General $A_0 \ne 0$ -/

section PhaseCounterexample

/-- At $d = 1, g = 1, h = 2$, $P = \begin{pmatrix} 1 & 1/3 \\ 1/3 & 1 \end{pmatrix}$, and
$A_0 = (1/3, 0)$, the nontrivial $G_2$ element $B' = (0, -\omega) T^{-1}$ carries the character
phase $\exp(-2\pi i / 9)$, whose imaginary part $-\sin(2\pi / 9)$ is strictly negative, so the
coefficient does not lie in $\mathbb{R}$ (and hence not in $\mathbb{Q}$). -/
theorem not_rat_phase_general_left_char :
    let P : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1 / 3; 1 / 3, 1]
    let A₀ : Matrix (Fin 1) (Fin 2) (ImagQuadField 1) := !![(1 / 3 : ImagQuadField 1), 0]
    let T : GL (Fin 2) (ImagQuadField 1) := liftRatGL 1 (schurGL P)
    let B' : Matrix (Fin 1) (Fin 2) (ImagQuadField 1) :=
      !![0, -(QuadraticAlgebra.omega : ImagQuadField 1)] * T⁻¹.val
    B' ∈ rightMulIntMatAddSubgroup 1 1 2 T⁻¹.val ∧
    B' ∉ intMatAddSubgroup 1 1 2 ∧
    (Matrix.trace ((mapImagQuadComplex 1 A₀)ᴴ *
      mapImagQuadComplex 1 (tildeMat 1 B'))).re = (1 / 9 : ℚ) ∧
    (Complex.exp (-2 * ↑Real.pi * Complex.I *
      ↑(Matrix.trace ((mapImagQuadComplex 1 A₀)ᴴ *
        mapImagQuadComplex 1 (tildeMat 1 B'))).re)).im ≠ 0 ∧
    Complex.exp (-2 * ↑Real.pi * Complex.I * ((1 / 9 : ℚ) : ℂ)) ∉
      Set.range (Complex.ofReal : ℝ → ℂ) := by
  dsimp only
  set P : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1 / 3; 1 / 3, 1]
  set A₀ : Matrix (Fin 1) (Fin 2) (ImagQuadField 1) := !![(1 / 3 : ImagQuadField 1), 0]
  set T : GL (Fin 2) (ImagQuadField 1) := liftRatGL 1 (schurGL P)
  set N₀ : Matrix (Fin 1) (Fin 2) (ImagQuadField 1) :=
    !![0, -(QuadraticAlgebra.omega : ImagQuadField 1)]
  set B' : Matrix (Fin 1) (Fin 2) (ImagQuadField 1) := N₀ * T⁻¹.val
  have hω_int : IsIntegral ℤ (QuadraticAlgebra.omega : ImagQuadField 1) :=
    ⟨X ^ 2 + C 1, monic_X_pow_add_C 1 two_ne_zero,
      by ext <;> simp [sq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]⟩
  have hN₀_mem : N₀ ∈ intMatAddSubgroup 1 1 2 := by
    rw [mem_intMatAddSubgroup_iff]
    intro i j
    fin_cases i; fin_cases j <;> simp [N₀, isIntegral_zero, hω_int.neg]
  have hB'_mem : B' ∈ rightMulIntMatAddSubgroup 1 1 2 T⁻¹.val :=
    mem_rightMulIntMatAddSubgroup_iff.mpr ⟨N₀, hN₀_mem, rfl⟩
  have hP₁_inv : (schurTrailing P)⁻¹ = 1 := by
    have hP₁ : schurTrailing P = 1 := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [schurTrailing, P]
    rw [hP₁, inv_one]
  have hTinv_entry : T⁻¹.val 1 0 = (⟨-1 / 3, 0⟩ : ImagQuadField 1) := by
    simp only [T, liftRatGL_inv_val, schurGL_inv_val, schurElimMat, Matrix.map_apply]
    have hsym1 : (oneSumFinEquiv 1).symm (1 : Fin 2) = Sum.inr 0 := rfl
    have hsym0 : (oneSumFinEquiv 1).symm (0 : Fin 2) = Sum.inl 0 := rfl
    change algebraMap ℚ (ImagQuadField 1)
      ((Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℚ) (0 : Matrix (Fin 1) (Fin 1) ℚ)
        (-(schurTrailing P)⁻¹ * (schurTopRight P)ᵀ) (1 : Matrix (Fin 1) (Fin 1) ℚ))
        ((oneSumFinEquiv 1).symm 1) ((oneSumFinEquiv 1).symm 0)) = _
    rw [hsym1, hsym0, Matrix.fromBlocks_apply₂₁, hP₁_inv]
    have hent : ((-(1 : Matrix (Fin 1) (Fin 1) ℚ) * (schurTopRight P)ᵀ) 0 0 : ℚ) = -1 / 3 := by
      simp only [neg_mul, one_mul, Matrix.neg_apply, Matrix.transpose_apply, schurTopRight,
        Matrix.of_apply, P, Matrix.cons_val_zero]
      norm_num
    rw [hent]; rfl
  have hB'_00 : B' 0 0 = (⟨0, 1 / 3⟩ : ImagQuadField 1) := by
    simp only [B', Matrix.mul_apply, Fin.sum_univ_two, N₀, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, zero_add, hTinv_entry]
    refine QuadraticAlgebra.ext (by simp) (by simp; norm_num)
  have hB'_01 : B' 0 1 = (⟨0, -1⟩ : ImagQuadField 1) := by
    have hTinv_11 : T⁻¹.val 1 1 = 1 := by
      simp only [T, liftRatGL_inv_val, schurGL_inv_val, schurElimMat, Matrix.map_apply]
      have hsym1 : (oneSumFinEquiv 1).symm (1 : Fin 2) = Sum.inr 0 := rfl
      change algebraMap ℚ (ImagQuadField 1)
        ((Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℚ) (0 : Matrix (Fin 1) (Fin 1) ℚ)
          (-(schurTrailing P)⁻¹ * (schurTopRight P)ᵀ) (1 : Matrix (Fin 1) (Fin 1) ℚ))
          ((oneSumFinEquiv 1).symm 1) ((oneSumFinEquiv 1).symm 1)) = _
      rw [hsym1, Matrix.fromBlocks_apply₂₂]; simp
    simp only [B', Matrix.mul_apply, Fin.sum_univ_two, N₀, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, zero_add, hTinv_11, mul_one]
    refine QuadraticAlgebra.ext ?_ ?_ <;> simp
  have hB'_not_mem : B' ∉ intMatAddSubgroup 1 1 2 := by
    intro hmem
    have hint : IsIntegral ℤ (B' 0 0) := mem_intMatAddSubgroup_iff.mp hmem 0 0
    have hsq_eq : (B' 0 0) ^ 2 = algebraMap ℚ (ImagQuadField 1) (-1 / 9) := by
      rw [hB'_00, sq]
      change (⟨0, 1 / 3⟩ * ⟨0, 1 / 3⟩ : ImagQuadField 1) = (⟨-1 / 9, 0⟩ : ImagQuadField 1)
      refine QuadraticAlgebra.ext (by simp; norm_num) (by simp)
    have hsq : IsIntegral ℤ (algebraMap ℚ (ImagQuadField 1) (-1 / 9)) := hsq_eq ▸ hint.pow 2
    have hq : IsIntegral ℤ (-1 / 9 : ℚ) := isIntegral_algebraMap_iff.mp hsq
    obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
    simp only [eq_intCast] at hk
    have h9 : 9 * k = -1 := by exact_mod_cast (by linarith : (9 : ℚ) * k = -1)
    omega
  have htilde : tildeMat 1 B' = !![(⟨1 / 3, 0⟩ : ImagQuadField 1), ⟨-1, 0⟩] := by
    rw [tildeMat_def, hatMat_of_mod_four_ne_one (by decide : (-(1 : ℤ)) % 4 ≠ 1)]
    have hinv_ω : (QuadraticAlgebra.omega : ImagQuadField 1)⁻¹ = ⟨0, -1⟩ :=
      inv_eq_of_mul_eq_one_right (QuadraticAlgebra.ext (by simp) (by simp))
    apply Matrix.ext; intro i j
    fin_cases i; fin_cases j
    · change (QuadraticAlgebra.omega : ImagQuadField 1)⁻¹ * B' 0 0 = ⟨1 / 3, 0⟩
      rw [hinv_ω, hB'_00]
      refine QuadraticAlgebra.ext ?_ ?_ <;> simp
    · change (QuadraticAlgebra.omega : ImagQuadField 1)⁻¹ * B' 0 1 = ⟨-1, 0⟩
      rw [hinv_ω, hB'_01]
      refine QuadraticAlgebra.ext ?_ ?_ <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hA₀_00 : A₀ 0 0 = (⟨1 / 3, 0⟩ : ImagQuadField 1) := by
    change (1 / 3 : ImagQuadField 1) = (⟨1 / 3, 0⟩ : ImagQuadField 1)
    apply mul_right_cancel₀ (three_ne_zero : (3 : ImagQuadField 1) ≠ 0)
    rw [div_mul_cancel₀ _ three_ne_zero]
    refine QuadraticAlgebra.ext ?_ ?_ <;>
      simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_ofNat,
        QuadraticAlgebra.im_ofNat]
  have htr : (Matrix.trace ((mapImagQuadComplex 1 A₀)ᴴ *
      mapImagQuadComplex 1 (tildeMat 1 B'))).re = (1 / 9 : ℚ) := by
    rw [mapImagQuadComplex_def, mapImagQuadComplex_def,
      re_trace_conjTranspose_mul_map_imagQuadToComplex, htilde]
    have hA₀_01 : A₀ 0 1 = 0 := rfl
    have htilde_00 : (!![(⟨1 / 3, 0⟩ : ImagQuadField 1), ⟨-1, 0⟩] :
        Matrix (Fin 1) (Fin 2) (ImagQuadField 1)) 0 0 = ⟨1 / 3, 0⟩ := rfl
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_two,
      hA₀_01, star_zero, zero_mul, add_zero]
    rw [hA₀_00, htilde_00]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
    norm_num
  have hphase_im :
      (Complex.exp (-2 * ↑Real.pi * Complex.I * ((1 / 9 : ℚ) : ℂ))).im ≠ 0 := by
    have harg : -2 * (Real.pi : ℂ) * Complex.I * ((1 / 9 : ℚ) : ℂ) =
        ((-(2 * Real.pi / 9) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    have hsin : 0 < Real.sin (2 * Real.pi / 9) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  refine ⟨hB'_mem, hB'_not_mem, htr, ?_, ?_⟩
  · rw [htr]; exact hphase_im
  · rintro ⟨x, hx⟩
    exact hphase_im (by rw [← hx, Complex.ofReal_im])

end PhaseCounterexample

end Papers.arxiv_2301_09243

end
