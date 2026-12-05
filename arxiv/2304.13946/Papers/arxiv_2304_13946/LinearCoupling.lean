module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Niklas Kolbe, Siegfried
   Müller, "A central scheme for coupled hyperbolic systems", arXiv:2304.13946,
   https://arxiv.org/abs/2304.13946v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13946.RiemannSolverWellPosedness

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Linear Coupling Conditions and Kirchhoff Coupling

Formalizes Section 3.3 of Herty, Kolbe, and Müller
(`arXiv:2304.13946v1`):

- **Affine linear coupling conditions and explicit Riemann solver (`\label{prop:linearrs}`,
  `\eqref{eq:linearcoupling}`–`\eqref{eq:linearcouplinginu}`)**: truncated block eigenvector
  matrices $\tilde{R}^-, \tilde{R}^+$, solvability and uniqueness of $(B_R \tilde{R}^- - B_L
  \tilde{R}^+) \Sigma = P + B_L Q_0^+ - B_R Q_0^-$, block Schur-complement inverse
  (`\label{rmk:linearblockmatrices}`, `\eqref{eq:luinverse}`, repaired $(2,1)$ block
  $-S^{-1} B^{21} (B^{11})^{-1}$, invertibility from $B^{11}$ and $S$, and explicit
  counterexample to the printed formula), and consistency characterization
  `\eqref{eq:linearcouplinginu}`.
- **Kirchhoff coupling conditions (`\label{ex:KirchhoffCoupling}`,
  `\eqref{eq:kirchhoffcouplingcondition}`–`\eqref{eq:couplingdata}`)**: equivalence between
  $S_1 Q_R - S_2 Q_L = 0$ and $Q_R - Q_L = 0$ for $A_1 = A_2 = A$, explicit coupling state
  formulas `\eqref{eq:couplingdata}`, non-consistency with the flux-only Kirchhoff condition
  $F_1(U^-) - F_2(U^+) = 0$, and augmented consistency.

## Main declarations

- `Papers.arxiv_2304_13946.prodToVec`, `Papers.arxiv_2304_13946.applyBlockMatrix`,
  `Papers.arxiv_2304_13946.truncatedRightEigMinus`,
  `Papers.arxiv_2304_13946.truncatedRightEigPlus`,
  `Papers.arxiv_2304_13946.affineLinearCoupling`,
  `Papers.arxiv_2304_13946.linearCouplingSystemMatrix`,
  `Papers.arxiv_2304_13946.affineLinearRiemannSolver`,
  `Papers.arxiv_2304_13946.affineLinearRiemannSolver_isHalfRiemannSolution`,
  `Papers.arxiv_2304_13946.affineLinearRiemannSolver_isRiemannSolverOn`,
  `Papers.arxiv_2304_13946.affineLinearRiemannSolver_unique_iff`
- `Papers.arxiv_2304_13946.blockSchurComplement`, `Papers.arxiv_2304_13946.blockSchurInv`,
  `Papers.arxiv_2304_13946.invertibleFromBlocksOfSchur`,
  `Papers.arxiv_2304_13946.remark2_printed_formula_counterexample`,
  `Papers.arxiv_2304_13946.isConsistentCoupling_affineLinear_iff`,
  `Papers.arxiv_2304_13946.affineLinearCoupling_consistent_with_projected`
- `Papers.arxiv_2304_13946.kirchhoffCoupling`,
  `Papers.arxiv_2304_13946.kirchhoffRiemannSolver`,
  `Papers.arxiv_2304_13946.kirchhoff_couplingData_eq`,
  `Papers.arxiv_2304_13946.kirchhoff_not_consistent_with_flux_only`,
  `Papers.arxiv_2304_13946.kirchhoff_consistent_with_augmented`

## Source correspondence

- `system-coupling.tex`:
  - Section 3.3:
    `\eqref{eq:linearcoupling}`–`\eqref{eq:couplingdata}`, and `\label{ex:KirchhoffCoupling}`.

## Formalization notes

See `Papers/arxiv_2304_13946/README.md` (Section 3.3, Remark 2, `\eqref{eq:luinverse}`).
-/

@[expose] public section

namespace Papers.arxiv_2304_13946

open scoped Matrix

/-! ### 1. Block-Matrix Action and Affine Linear Coupling Conditions (Section 3.3) -/

section LinearCoupling

variable {n : ℕ}

/-- Canonical Euclidean identification of a state pair $(U, V) \in \mathbb{R}^n \times \mathbb{R}^n$
with a vector in $\mathbb{R}^{n+n}$. -/
noncomputable def prodToVec
    (Q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + n)) :=
  WithLp.toLp 2 (Sum.elim Q.1.ofLp Q.2.ofLp ∘ finSumFinEquiv.symm)

@[simp, grind =]
theorem prodToVec_eq_zero_iff
    (Q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    prodToVec Q = 0 ↔ Q = 0 := by
  constructor
  · intro h
    ext1 <;> ext j
    · have hj := congrFun (congrArg WithLp.ofLp h)
        (finSumFinEquiv (Sum.inl j : Fin n ⊕ Fin n))
      have hidx : finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j : Fin n ⊕ Fin n)) = Sum.inl j :=
        finSumFinEquiv.symm_apply_apply _
      simp only [prodToVec, PiLp.toLp_apply, Function.comp_apply, hidx, Sum.elim_inl,
        PiLp.zero_apply] at hj
      exact hj
    · have hj := congrFun (congrArg WithLp.ofLp h)
        (finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin n))
      have hidx : finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin n)) = Sum.inr j :=
        finSumFinEquiv.symm_apply_apply _
      simp only [prodToVec, PiLp.toLp_apply, Function.comp_apply, hidx, Sum.elim_inr,
        PiLp.zero_apply] at hj
      exact hj
  · rintro rfl
    ext k
    simp only [prodToVec, PiLp.toLp_apply, Function.comp_apply, Prod.fst_zero, Prod.snd_zero,
      PiLp.zero_apply]
    rcases finSumFinEquiv.symm k with j | j <;> rfl

/-- Action of a $2 \times 2$ block matrix
$M \in \mathbb{R}^{(n \oplus n) \times (n \oplus n)}$ on a state vector
$Q = (U, V) \in \mathbb{R}^n \times \mathbb{R}^n$. -/
noncomputable def applyBlockMatrix
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (Q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (WithLp.toLp 2 (M.toBlocks₁₁ *ᵥ Q.1.ofLp + M.toBlocks₁₂ *ᵥ Q.2.ofLp),
   WithLp.toLp 2 (M.toBlocks₂₁ *ᵥ Q.1.ofLp + M.toBlocks₂₂ *ᵥ Q.2.ofLp))

@[simp, grind =]
theorem applyBlockMatrix_one
    (Q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    applyBlockMatrix 1 Q = Q := by
  ext1 <;> ext j <;>
    simp [applyBlockMatrix, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.one_apply, Matrix.mulVec, dotProduct]

theorem applyBlockMatrix_mul
    (M₁ M₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (Q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    applyBlockMatrix (M₁ * M₂) Q = applyBlockMatrix M₁ (applyBlockMatrix M₂ Q) := by
  have h1 := Matrix.fromBlocks_toBlocks M₁
  have h2 := Matrix.fromBlocks_toBlocks M₂
  rw [← h1, ← h2, Matrix.fromBlocks_multiply]
  ext1 <;>
    simp [applyBlockMatrix, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂,
      Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec] <;>
    abel

theorem applyBlockMatrix_add
    (M₁ M₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (Q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    applyBlockMatrix (M₁ + M₂) Q = applyBlockMatrix M₁ Q + applyBlockMatrix M₂ Q := by
  ext1 <;> ext j <;>
    simp [applyBlockMatrix, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.mulVec, dotProduct,
      Finset.sum_add_distrib, add_mul] <;> ring

theorem applyBlockMatrix_sub
    (M₁ M₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (Q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    applyBlockMatrix (M₁ - M₂) Q = applyBlockMatrix M₁ Q - applyBlockMatrix M₂ Q := by
  ext1 <;> ext j <;>
    simp [applyBlockMatrix, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.mulVec, dotProduct,
      Finset.sum_sub_distrib, sub_mul] <;> ring

theorem applyBlockMatrix_map_add
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (Q₁ Q₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    applyBlockMatrix M (Q₁ + Q₂) = applyBlockMatrix M Q₁ + applyBlockMatrix M Q₂ := by
  ext1 <;> ext j <;>
    simp [applyBlockMatrix, Matrix.mulVec, dotProduct,
      Finset.sum_add_distrib, mul_add] <;> ring

theorem applyBlockMatrix_map_sub
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (Q₁ Q₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    applyBlockMatrix M (Q₁ - Q₂) = applyBlockMatrix M Q₁ - applyBlockMatrix M Q₂ := by
  ext1 <;> ext j <;>
    simp [applyBlockMatrix, Matrix.mulVec, dotProduct,
      Finset.sum_sub_distrib, mul_sub] <;> ring

theorem applyBlockMatrix_eq_iff_of_invertible
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) [Invertible M]
    (Q R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    applyBlockMatrix M Q = R ↔ Q = applyBlockMatrix (⅟M) R := by
  constructor
  · rintro rfl
    rw [← applyBlockMatrix_mul, invOf_mul_self, applyBlockMatrix_one]
  · rintro rfl
    rw [← applyBlockMatrix_mul, mul_invOf_self, applyBlockMatrix_one]

/-- Truncated negative-speed eigenvector matrix
$\tilde{R}^- = \begin{pmatrix} -(\sqrt{A_1})^{-1} & 0 \\ I & 0 \end{pmatrix}$
(`\eqref{eq:truncatedR}`). -/
noncomputable def truncatedRightEigMinus (a₁ : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (-relaxationInvSqrtMatrix a₁) 0 1 0

theorem truncatedRightEigMinus_def (a₁ : Fin n → ℝ) :
    truncatedRightEigMinus a₁ =
      Matrix.fromBlocks (-relaxationInvSqrtMatrix a₁) 0 1 0 := rfl

/-- Truncated positive-speed eigenvector matrix
$\tilde{R}^+ = \begin{pmatrix} 0 & (\sqrt{A_2})^{-1} \\ 0 & I \end{pmatrix}$
(`\eqref{eq:truncatedR}`). -/
noncomputable def truncatedRightEigPlus (a₂ : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 (relaxationInvSqrtMatrix a₂) 0 1

theorem truncatedRightEigPlus_def (a₂ : Fin n → ℝ) :
    truncatedRightEigPlus a₂ =
      Matrix.fromBlocks 0 (relaxationInvSqrtMatrix a₂) 0 1 := rfl

/-- Action of $\tilde{R}^-$ on $\Sigma = (\Sigma^-, \Sigma^+)$:
$Q_0^- + \tilde{R}^- \Sigma = Q_R(\Sigma^-; Q_0^-)$. -/
theorem laxStateMinus_eq_add_truncatedRightEigMinus (a₁ : Fin n → ℝ)
    (Q₀Minus : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (σ : WaveParam n) :
    laxStateMinus a₁ Q₀Minus σ.1 =
      Q₀Minus + applyBlockMatrix (truncatedRightEigMinus a₁) σ := by
  ext1 <;> ext j <;>
    simp [laxStateMinus_def, applyBlockMatrix, truncatedRightEigMinus,
      relaxationInvSqrtMatrix_def, mulDiagVec_def, Matrix.mulVec, dotProduct,
      Matrix.diagonal, sub_eq_add_neg]

/-- Action of $\tilde{R}^+$ on $\Sigma = (\Sigma^-, \Sigma^+)$:
$Q_0^+ + \tilde{R}^+ \Sigma = Q_L(\Sigma^+; Q_0^+)$. -/
theorem laxStatePlus_eq_add_truncatedRightEigPlus (a₂ : Fin n → ℝ)
    (Q₀Plus : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (σ : WaveParam n) :
    laxStatePlus a₂ Q₀Plus σ.2 =
      Q₀Plus + applyBlockMatrix (truncatedRightEigPlus a₂) σ := by
  ext1 <;> ext j <;>
    simp [laxStatePlus_def, applyBlockMatrix, truncatedRightEigPlus,
      relaxationInvSqrtMatrix_def, mulDiagVec_def, Matrix.mulVec, dotProduct, Matrix.diagonal]

/-- Affine linear relaxation coupling function
$\Psi_Q[Q_R, Q_L] = B_R Q_R - B_L Q_L - P$ (`\eqref{eq:linearcoupling}`). -/
noncomputable def affineLinearCoupling
    (BR BL : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (P QR QL : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  applyBlockMatrix BR QR - applyBlockMatrix BL QL - P

theorem affineLinearCoupling_def
    (BR BL : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (P QR QL : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    affineLinearCoupling BR BL P QR QL =
      applyBlockMatrix BR QR - applyBlockMatrix BL QL - P := rfl

/-- System matrix $B = B_R \tilde{R}^- - B_L \tilde{R}^+$ governing linear Riemann solvers
(`\eqref{eq:sigmaexplicit}`). -/
noncomputable def linearCouplingSystemMatrix (a₁ a₂ : Fin n → ℝ)
    (BR BL : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  BR * truncatedRightEigMinus a₁ - BL * truncatedRightEigPlus a₂

theorem linearCouplingSystemMatrix_def (a₁ a₂ : Fin n → ℝ)
    (BR BL : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    linearCouplingSystemMatrix a₁ a₂ BR BL =
      BR * truncatedRightEigMinus a₁ - BL * truncatedRightEigPlus a₂ := rfl

/-- Parametrized evaluation of the affine linear coupling function:
$\tilde{\Psi}_Q(\Sigma; Q_0) = (B_R \tilde{R}^- - B_L \tilde{R}^+)\Sigma -
(P + B_L Q_0^+ - B_R Q_0^-)$. -/
theorem affineLinearCoupling_param_eq (a₁ a₂ : Fin n → ℝ)
    (BR BL : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (P : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (Q₀ : StatePair n) (σ : WaveParam n) :
    affineLinearCoupling BR BL P (laxStateMinus a₁ Q₀.1 σ.1) (laxStatePlus a₂ Q₀.2 σ.2) =
      applyBlockMatrix (linearCouplingSystemMatrix a₁ a₂ BR BL) σ -
        (P + applyBlockMatrix BL Q₀.2 - applyBlockMatrix BR Q₀.1) := by
  rw [affineLinearCoupling, laxStateMinus_eq_add_truncatedRightEigMinus,
    laxStatePlus_eq_add_truncatedRightEigPlus, linearCouplingSystemMatrix,
    applyBlockMatrix_map_add, applyBlockMatrix_map_add,
    applyBlockMatrix_sub, applyBlockMatrix_mul, applyBlockMatrix_mul]
  abel

/-- Explicit wave-strength vector
$\Sigma = (B_R \tilde{R}^- - B_L \tilde{R}^+)^{-1}(P + B_L Q_0^+ - B_R Q_0^-)$
(`\eqref{eq:sigmaexplicit}`). -/
noncomputable def affineLinearWaveParam (a₁ a₂ : Fin n → ℝ)
    (BR BL : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    [Invertible (linearCouplingSystemMatrix a₁ a₂ BR BL)]
    (P : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (Q₀ : StatePair n) : WaveParam n :=
  applyBlockMatrix (⅟(linearCouplingSystemMatrix a₁ a₂ BR BL))
    (P + applyBlockMatrix BL Q₀.2 - applyBlockMatrix BR Q₀.1)

/-- Explicit affine-linear Riemann solver
$\mathcal{RS}(Q_0^-, Q_0^+) = (Q_0^- + \tilde{R}^- \Sigma, Q_0^+ + \tilde{R}^+ \Sigma)$
(`\eqref{eq:affinelinearrsoutput}`). -/
noncomputable def affineLinearRiemannSolver (a₁ a₂ : Fin n → ℝ)
    (BR BL : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    [Invertible (linearCouplingSystemMatrix a₁ a₂ BR BL)]
    (P : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (Q₀ : StatePair n) : StatePair n :=
  laxStatePair a₁ a₂ Q₀ (affineLinearWaveParam a₁ a₂ BR BL P Q₀)

/-- **`\label{prop:linearrs}`, `\eqref{eq:affinelinearrsoutput}`,
`\eqref{eq:sigmaexplicit}`**:
When $B = B_R \tilde{R}^- - B_L \tilde{R}^+$ is invertible, $\Sigma = B^{-1}(P + B_L Q_0^+ -
B_R Q_0^-)$ is the unique solution of $B\Sigma = P + B_L Q_0^+ - B_R Q_0^-$, and
`affineLinearRiemannSolver` produces a coupled half-Riemann solution for every $Q_0$. -/
theorem affineLinearRiemannSolver_isHalfRiemannSolution (a₁ a₂ : Fin n → ℝ)
    (BR BL : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    [Invertible (linearCouplingSystemMatrix a₁ a₂ BR BL)]
    (P : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (Q₀ : StatePair n) :
    IsHalfRiemannSolution a₁ a₂ (fun QR QL ↦ prodToVec (affineLinearCoupling BR BL P QR QL))
      Q₀.1 Q₀.2
      (affineLinearRiemannSolver a₁ a₂ BR BL P Q₀).1
      (affineLinearRiemannSolver a₁ a₂ BR BL P Q₀).2 := by
  dsimp only [affineLinearRiemannSolver]
  rw [laxStatePair_def]
  refine ⟨⟨(affineLinearWaveParam a₁ a₂ BR BL P Q₀).1, rfl⟩,
    ⟨(affineLinearWaveParam a₁ a₂ BR BL P Q₀).2, rfl⟩, ?_⟩
  rw [prodToVec_eq_zero_iff, affineLinearCoupling_param_eq, affineLinearWaveParam,
    ← applyBlockMatrix_mul, mul_invOf_self, applyBlockMatrix_one, sub_self]

/-- **`\label{prop:linearrs}`, solver form**:
when $B = B_R \tilde{R}^- - B_L \tilde{R}^+$ is invertible, `affineLinearRiemannSolver` is a
global Riemann solver on `Set.univ` for the affine linear coupling condition. -/
theorem affineLinearRiemannSolver_isRiemannSolverOn (a₁ a₂ : Fin n → ℝ)
    (BR BL : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    [Invertible (linearCouplingSystemMatrix a₁ a₂ BR BL)]
    (P : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    IsRiemannSolverOn a₁ a₂
      (fun QR QL ↦ prodToVec (affineLinearCoupling BR BL P QR QL))
      Set.univ (affineLinearRiemannSolver a₁ a₂ BR BL P) :=
  fun Q₀ _ ↦ affineLinearRiemannSolver_isHalfRiemannSolution a₁ a₂ BR BL P Q₀

/-- Uniqueness of the linear half-Riemann solution. -/
theorem affineLinearRiemannSolver_unique_iff (a₁ a₂ : Fin n → ℝ)
    (BR BL : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    [Invertible (linearCouplingSystemMatrix a₁ a₂ BR BL)]
    (P : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (Q₀ : StatePair n) (QR QL : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    IsHalfRiemannSolution a₁ a₂
        (fun QR' QL' ↦ prodToVec (affineLinearCoupling BR BL P QR' QL')) Q₀.1 Q₀.2 QR QL ↔
      (QR, QL) = affineLinearRiemannSolver a₁ a₂ BR BL P Q₀ := by
  constructor
  · rintro ⟨⟨σ₁, rfl⟩, ⟨σ₂, rfl⟩, hpsi⟩
    rw [prodToVec_eq_zero_iff] at hpsi
    have hlin : applyBlockMatrix (linearCouplingSystemMatrix a₁ a₂ BR BL) (σ₁, σ₂) =
        P + applyBlockMatrix BL Q₀.2 - applyBlockMatrix BR Q₀.1 := by
      have h1 := affineLinearCoupling_param_eq a₁ a₂ BR BL P Q₀ (σ₁, σ₂)
      rw [hpsi] at h1
      exact sub_eq_zero.mp h1.symm
    have hσ : (σ₁, σ₂) = affineLinearWaveParam a₁ a₂ BR BL P Q₀ :=
      (applyBlockMatrix_eq_iff_of_invertible _ _ _).mp hlin
    exact congrArg (laxStatePair a₁ a₂ Q₀) hσ
  · rintro h
    have h1 : QR = (affineLinearRiemannSolver a₁ a₂ BR BL P Q₀).1 := congrArg Prod.fst h
    have h2 : QL = (affineLinearRiemannSolver a₁ a₂ BR BL P Q₀).2 := congrArg Prod.snd h
    rw [h1, h2]
    exact affineLinearRiemannSolver_isHalfRiemannSolution a₁ a₂ BR BL P Q₀

/-- Block expansion of $B = B_R \tilde{R}^- - B_L \tilde{R}^+$. -/
theorem linearCouplingSystemMatrix_eq_fromBlocks (a₁ a₂ : Fin n → ℝ)
    (BR BL : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    linearCouplingSystemMatrix a₁ a₂ BR BL =
      Matrix.fromBlocks
        (BR.toBlocks₁₂ - BR.toBlocks₁₁ * relaxationInvSqrtMatrix a₁)
        (-BL.toBlocks₁₂ - BL.toBlocks₁₁ * relaxationInvSqrtMatrix a₂)
        (BR.toBlocks₂₂ - BR.toBlocks₂₁ * relaxationInvSqrtMatrix a₁)
        (-BL.toBlocks₂₂ - BL.toBlocks₂₁ * relaxationInvSqrtMatrix a₂) := by
  have hR := Matrix.fromBlocks_toBlocks BR
  have hL := Matrix.fromBlocks_toBlocks BL
  rw [linearCouplingSystemMatrix, ← hR, ← hL, truncatedRightEigMinus, truncatedRightEigPlus,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [sub_eq_add_neg, add_comm]

/-- Schur complement $S = B^{22} - B^{21} (B^{11})^{-1} B^{12}$.
-/
noncomputable def blockSchurComplement
    (B₁₁ B₁₂ B₂₁ B₂₂ : Matrix (Fin n) (Fin n) ℝ) [Invertible B₁₁] :
    Matrix (Fin n) (Fin n) ℝ :=
  B₂₂ - B₂₁ * ⅟B₁₁ * B₁₂

/-- **`\label{rmk:linearblockmatrices}`, repaired `\eqref{eq:luinverse}`**:
Block-matrix inverse using the Schur complement $S = B^{22} - B^{21} (B^{11})^{-1} B^{12}$,
with $(2,1)$ block $-S^{-1} B^{21} (B^{11})^{-1}$. -/
noncomputable def blockSchurInv
    (B₁₁ B₁₂ B₂₁ : Matrix (Fin n) (Fin n) ℝ) [Invertible B₁₁]
    (S : Matrix (Fin n) (Fin n) ℝ) [Invertible S] :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (⅟B₁₁ * (1 + B₁₂ * ⅟S * B₂₁ * ⅟B₁₁))
    (-(⅟B₁₁ * B₁₂ * ⅟S))
    (-(⅟S * B₂₁ * ⅟B₁₁))
    (⅟S)

/-- Right inverse identity $B \cdot B^{-1} = I_{2n}$ for `blockSchurInv`
(`\label{rmk:linearblockmatrices}`, repaired `\eqref{eq:luinverse}`). -/
theorem fromBlocks_mul_blockSchurInv
    (B₁₁ B₁₂ B₂₁ B₂₂ : Matrix (Fin n) (Fin n) ℝ) [Invertible B₁₁]
    [Invertible (blockSchurComplement B₁₁ B₁₂ B₂₁ B₂₂)] :
    Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ *
      blockSchurInv B₁₁ B₁₂ B₂₁ (blockSchurComplement B₁₁ B₁₂ B₂₁ B₂₂) = 1 := by
  generalize hS_def : blockSchurComplement B₁₁ B₁₂ B₂₁ B₂₂ = S at *
  have hS : B₂₂ = S + B₂₁ * ⅟B₁₁ * B₁₂ := by
    rw [← hS_def, blockSchurComplement, sub_add_cancel]
  have h11 : B₁₁ * (⅟B₁₁ * (1 + B₁₂ * ⅟S * B₂₁ * ⅟B₁₁)) + B₁₂ * -(⅟S * B₂₁ * ⅟B₁₁) = 1 := by
    calc
      B₁₁ * (⅟B₁₁ * (1 + B₁₂ * ⅟S * B₂₁ * ⅟B₁₁)) + B₁₂ * -(⅟S * B₂₁ * ⅟B₁₁)
        = (B₁₁ * ⅟B₁₁) * (1 + B₁₂ * ⅟S * B₂₁ * ⅟B₁₁) - B₁₂ * ⅟S * B₂₁ * ⅟B₁₁ := by
          simp only [Matrix.mul_assoc, Matrix.mul_neg, sub_eq_add_neg]
      _ = 1 := by
          rw [mul_invOf_self, Matrix.one_mul]
          noncomm_ring
  have h12 : B₁₁ * -(⅟B₁₁ * B₁₂ * ⅟S) + B₁₂ * ⅟S = 0 := by
    calc
      B₁₁ * -(⅟B₁₁ * B₁₂ * ⅟S) + B₁₂ * ⅟S
        = -((B₁₁ * ⅟B₁₁) * (B₁₂ * ⅟S)) + B₁₂ * ⅟S := by
          simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = 0 := by
          rw [mul_invOf_self, Matrix.one_mul, neg_add_cancel]
  have h21 : B₂₁ * (⅟B₁₁ * (1 + B₁₂ * ⅟S * B₂₁ * ⅟B₁₁)) + B₂₂ * -(⅟S * B₂₁ * ⅟B₁₁) = 0 := by
    rw [hS]
    calc
      B₂₁ * (⅟B₁₁ * (1 + B₁₂ * ⅟S * B₂₁ * ⅟B₁₁)) +
          (S + B₂₁ * ⅟B₁₁ * B₁₂) * -(⅟S * B₂₁ * ⅟B₁₁)
        = B₂₁ * (⅟B₁₁ * (1 + B₁₂ * ⅟S * B₂₁ * ⅟B₁₁)) -
            (S * ⅟S) * (B₂₁ * ⅟B₁₁) - B₂₁ * ⅟B₁₁ * B₁₂ * ⅟S * B₂₁ * ⅟B₁₁ := by
          simp only [Matrix.mul_neg, Matrix.add_mul, Matrix.mul_assoc, sub_eq_add_neg]
          noncomm_ring
      _ = 0 := by
          rw [mul_invOf_self, Matrix.one_mul]
          noncomm_ring
  have h22 : B₂₁ * -(⅟B₁₁ * B₁₂ * ⅟S) + B₂₂ * ⅟S = 1 := by
    rw [hS]
    calc
      B₂₁ * -(⅟B₁₁ * B₁₂ * ⅟S) + (S + B₂₁ * ⅟B₁₁ * B₁₂) * ⅟S
        = -(B₂₁ * ⅟B₁₁ * B₁₂ * ⅟S) + S * ⅟S + B₂₁ * ⅟B₁₁ * B₁₂ * ⅟S := by
          simp only [Matrix.mul_neg, Matrix.add_mul, Matrix.mul_assoc]
          abel
      _ = 1 := by
          rw [mul_invOf_self]
          abel
  rw [blockSchurInv, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  ext (i | i) (j | j)
  · simp only [Matrix.fromBlocks_apply₁₁, h11]
  · simp only [Matrix.fromBlocks_apply₁₂, h12]
  · simp only [Matrix.fromBlocks_apply₂₁, h21]
  · simp only [Matrix.fromBlocks_apply₂₂, h22]

/-- Left inverse identity $B^{-1} \cdot B = I_{2n}$ for `blockSchurInv`
(`\label{rmk:linearblockmatrices}`, repaired `\eqref{eq:luinverse}`). -/
theorem blockSchurInv_mul_fromBlocks
    (B₁₁ B₁₂ B₂₁ B₂₂ : Matrix (Fin n) (Fin n) ℝ) [Invertible B₁₁]
    [Invertible (blockSchurComplement B₁₁ B₁₂ B₂₁ B₂₂)] :
    blockSchurInv B₁₁ B₁₂ B₂₁ (blockSchurComplement B₁₁ B₁₂ B₂₁ B₂₂) *
      Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ = 1 := by
  generalize hS_def : blockSchurComplement B₁₁ B₁₂ B₂₁ B₂₂ = S at *
  have hS : B₂₂ = S + B₂₁ * ⅟B₁₁ * B₁₂ := by
    rw [← hS_def, blockSchurComplement, sub_add_cancel]
  have h11 : ⅟B₁₁ * (1 + B₁₂ * ⅟S * B₂₁ * ⅟B₁₁) * B₁₁ + -(⅟B₁₁ * B₁₂ * ⅟S) * B₂₁ = 1 := by
    calc
      ⅟B₁₁ * (1 + B₁₂ * ⅟S * B₂₁ * ⅟B₁₁) * B₁₁ + -(⅟B₁₁ * B₁₂ * ⅟S) * B₂₁
        = ⅟B₁₁ * B₁₁ + ⅟B₁₁ * B₁₂ * ⅟S * B₂₁ * (⅟B₁₁ * B₁₁) -
            ⅟B₁₁ * B₁₂ * ⅟S * B₂₁ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc,
            sub_eq_add_neg]
          noncomm_ring
      _ = 1 := by
          rw [invOf_mul_self, Matrix.mul_one]
          noncomm_ring
  have h12 : ⅟B₁₁ * (1 + B₁₂ * ⅟S * B₂₁ * ⅟B₁₁) * B₁₂ + -(⅟B₁₁ * B₁₂ * ⅟S) * B₂₂ = 0 := by
    rw [hS]
    calc
      ⅟B₁₁ * (1 + B₁₂ * ⅟S * B₂₁ * ⅟B₁₁) * B₁₂ +
          -(⅟B₁₁ * B₁₂ * ⅟S) * (S + B₂₁ * ⅟B₁₁ * B₁₂)
        = ⅟B₁₁ * (1 + B₁₂ * ⅟S * B₂₁ * ⅟B₁₁) * B₁₂ -
            ⅟B₁₁ * B₁₂ * (⅟S * S) - ⅟B₁₁ * B₁₂ * ⅟S * B₂₁ * ⅟B₁₁ * B₁₂ := by
          simp only [Matrix.neg_mul, Matrix.mul_add, Matrix.mul_assoc, sub_eq_add_neg]
          noncomm_ring
      _ = 0 := by
          rw [invOf_mul_self, Matrix.mul_one]
          noncomm_ring
  have h21 : -(⅟S * B₂₁ * ⅟B₁₁) * B₁₁ + ⅟S * B₂₁ = 0 := by
    calc
      -(⅟S * B₂₁ * ⅟B₁₁) * B₁₁ + ⅟S * B₂₁
        = -(⅟S * B₂₁ * (⅟B₁₁ * B₁₁)) + ⅟S * B₂₁ := by
          simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = 0 := by
          rw [invOf_mul_self, Matrix.mul_one, neg_add_cancel]
  have h22 : -(⅟S * B₂₁ * ⅟B₁₁) * B₁₂ + ⅟S * B₂₂ = 1 := by
    rw [hS]
    calc
      -(⅟S * B₂₁ * ⅟B₁₁) * B₁₂ + ⅟S * (S + B₂₁ * ⅟B₁₁ * B₁₂)
        = -(⅟S * B₂₁ * ⅟B₁₁ * B₁₂) + ⅟S * S + ⅟S * B₂₁ * ⅟B₁₁ * B₁₂ := by
          simp only [Matrix.neg_mul, Matrix.mul_add, Matrix.mul_assoc]
          abel
      _ = 1 := by
          rw [invOf_mul_self]
          abel
  rw [blockSchurInv, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  ext (i | i) (j | j)
  · simp only [Matrix.fromBlocks_apply₁₁, h11]
  · simp only [Matrix.fromBlocks_apply₁₂, h12]
  · simp only [Matrix.fromBlocks_apply₂₁, h21]
  · simp only [Matrix.fromBlocks_apply₂₂, h22]

/-- Invertibility of a $2 \times 2$ block matrix from invertibility of $B^{11}$ and the Schur
complement $S = B^{22} - B^{21} (B^{11})^{-1} B^{12}$. -/
@[instance_reducible]
noncomputable def invertibleFromBlocksOfSchur
    (B₁₁ B₁₂ B₂₁ B₂₂ : Matrix (Fin n) (Fin n) ℝ) [Invertible B₁₁]
    [hS : Invertible (blockSchurComplement B₁₁ B₁₂ B₂₁ B₂₂)] :
    Invertible (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂) := by
  let _ : Invertible (B₂₂ - B₂₁ * ⅟B₁₁ * B₁₂) := hS
  exact Matrix.fromBlocks₁₁Invertible B₁₁ B₁₂ B₂₁ B₂₂

/-- Unit-invertibility of a $2 \times 2$ block matrix from invertibility of $B^{11}$ and the
Schur complement. -/
theorem isUnit_fromBlocks_of_schur
    (B₁₁ B₁₂ B₂₁ B₂₂ : Matrix (Fin n) (Fin n) ℝ) [Invertible B₁₁]
    [hS : Invertible (blockSchurComplement B₁₁ B₁₂ B₂₁ B₂₂)] :
    IsUnit (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂) := by
  let _ : Invertible (B₂₂ - B₂₁ * ⅟B₁₁ * B₁₂) := hS
  exact (Matrix.isUnit_fromBlocks_iff_of_invertible₁₁ (A := B₁₁) (B := B₁₂) (C := B₂₁)
    (D := B₂₂)).mpr (isUnit_of_invertible (B₂₂ - B₂₁ * ⅟B₁₁ * B₁₂))

/-- Invertibility of the linear-coupling system matrix $B = B_R \tilde{R}^- - B_L \tilde{R}^+$
from its block Schur complement. -/
@[instance_reducible]
noncomputable def invertibleLinearCouplingSystemMatrixOfSchur
    (a₁ a₂ : Fin n → ℝ) (BR BL : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    [Invertible (BR.toBlocks₁₂ - BR.toBlocks₁₁ * relaxationInvSqrtMatrix a₁)]
    [Invertible (blockSchurComplement
      (BR.toBlocks₁₂ - BR.toBlocks₁₁ * relaxationInvSqrtMatrix a₁)
      (-BL.toBlocks₁₂ - BL.toBlocks₁₁ * relaxationInvSqrtMatrix a₂)
      (BR.toBlocks₂₂ - BR.toBlocks₂₁ * relaxationInvSqrtMatrix a₁)
      (-BL.toBlocks₂₂ - BL.toBlocks₂₁ * relaxationInvSqrtMatrix a₂))] :
    Invertible (linearCouplingSystemMatrix a₁ a₂ BR BL) := by
  rw [linearCouplingSystemMatrix_eq_fromBlocks]
  exact invertibleFromBlocksOfSchur _ _ _ _

/-- **Counterexample to printed Schur inverse formula (`\label{rmk:linearblockmatrices}`,
`\eqref{eq:luinverse}`)**:
For $n = 1$, $a_1 = a_2 = 1$, $B_R = \begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$, and
$B_L = \begin{pmatrix} 0 & 0 \\ 0 & -2 \end{pmatrix}$, the system matrix is
$B = \begin{pmatrix} 1 & 0 \\ 1 & 2 \end{pmatrix}$ with $B^{11} = 1$ and $S = 2$ invertible;
the formula printed in `\eqref{eq:luinverse}` has $(2,1)$ block $-S B^{21} (B^{11})^{-1} = -2$
instead of $-S^{-1} B^{21} (B^{11})^{-1} = -1/2$, so $B \cdot M_{\mathrm{printed}} \neq I_2$,
whereas $B \cdot M_{\mathrm{repaired}} = I_2$. -/
theorem remark2_printed_formula_counterexample :
    let a : Fin 1 → ℝ := fun _ ↦ 1
    let BR : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks 0 1 0 1
    let BL : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks 0 0 0 (-2)
    let B₁₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B₁₂ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B₂₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B₂₂ : Matrix (Fin 1) (Fin 1) ℝ := 2
    let S : Matrix (Fin 1) (Fin 1) ℝ := B₂₂ - B₂₁ * 1 * B₁₂
    let B := Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂
    let Mprinted := Matrix.fromBlocks
      (1 * (1 + B₁₂ * ((1 / 2 : ℝ) • 1) * B₂₁ * 1))
      (-(1 * B₁₂ * ((1 / 2 : ℝ) • 1)))
      (-(S * B₂₁ * 1))
      ((1 / 2 : ℝ) • 1)
    let Mrepaired := Matrix.fromBlocks
      (1 * (1 + B₁₂ * ((1 / 2 : ℝ) • 1) * B₂₁ * 1))
      (-(1 * B₁₂ * ((1 / 2 : ℝ) • 1)))
      (-(((1 / 2 : ℝ) • 1) * B₂₁ * 1))
      ((1 / 2 : ℝ) • 1)
    linearCouplingSystemMatrix a a BR BL = B ∧
      IsUnit B₁₁ ∧ IsUnit S ∧ B * Mprinted ≠ 1 ∧ B * Mrepaired = 1 := by
  dsimp only
  refine ⟨?_, isUnit_one, ?_, ?_, ?_⟩
  · rw [linearCouplingSystemMatrix_eq_fromBlocks]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [relaxationInvSqrtMatrix_def, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
        Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
  · refine ⟨⟨2, (1 / 2 : ℝ) • 1, ?_, ?_⟩, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.ofNat_apply]
  · intro heq
    have h21 := congrFun (congrFun heq (Sum.inr 0)) (Sum.inl 0)
    simp [Matrix.mul_apply, Matrix.ofNat_apply] at h21
    norm_num at h21
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.ofNat_apply]

/-- Consistency characterization (`\eqref{eq:linearcouplinginu}`) for affine linear
coupling conditions. -/
theorem isConsistentCoupling_affineLinear_iff {m : ℕ}
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (psiU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (BR BL : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (P : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    IsConsistentCoupling F₁ F₂ psiU
        (fun QR QL ↦ prodToVec (affineLinearCoupling BR BL P QR QL)) ↔
      ∀ UMinus UPlus : EuclideanSpace ℝ (Fin n),
        psiU UMinus UPlus = 0 ↔
          applyBlockMatrix BR (UMinus, F₁ UMinus) -
            applyBlockMatrix BL (UPlus, F₂ UPlus) - P = 0 := by
  simp [isConsistentCoupling_iff, affineLinearCoupling]

/-- Consistency (`\eqref{eq:linearcouplinginu}`) of the affine linear relaxation
coupling $\Psi_Q[Q_R, Q_L] = B_R Q_R - B_L Q_L - P$ with the projected conservation-law
coupling $\Psi_U[U_R, U_L] = B_R (U_R, F_1(U_R)) - B_L (U_L, F_2(U_L)) - P$. -/
theorem affineLinearCoupling_consistent_with_projected
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (BR BL : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (P : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    IsConsistentCoupling F₁ F₂
      (fun UM UP ↦ prodToVec
        (applyBlockMatrix BR (UM, F₁ UM) - applyBlockMatrix BL (UP, F₂ UP) - P))
      (fun QR QL ↦ prodToVec (affineLinearCoupling BR BL P QR QL)) := by
  rw [isConsistentCoupling_affineLinear_iff]
  intro UM UP
  rw [prodToVec_eq_zero_iff]

/-! ### 2. Kirchhoff Coupling Conditions (Example 1) -/

/-- Kirchhoff flux-continuity coupling function
$\Psi_Q^K[Q_R, Q_L] = S_1 Q_R - S_2 Q_L$ (`\eqref{eq:kirchhoffcouplingcondition}`). -/
noncomputable def kirchhoffCoupling (a₁ a₂ : Fin n → ℝ)
    (QR QL : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  applyBlockMatrix (relaxationSystemMatrix a₁) QR -
    applyBlockMatrix (relaxationSystemMatrix a₂) QL

/-- Simplified Kirchhoff state-continuity coupling function
$\Psi_Q^K[Q_R, Q_L] = Q_R - Q_L$ (`\eqref{eq:couplingconditionsimplified}`). -/
def kirchhoffSimpleCoupling
    (QR QL : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  QR - QL

/-- When $A_1 = A_2 = A$ with $a_j > 0$, $S$ is invertible so $S Q_R - S Q_L = 0 \iff
Q_R - Q_L = 0$ (`\eqref{eq:couplingconditionsimplified}`). -/
theorem kirchhoffCoupling_eq_zero_iff {a : Fin n → ℝ} (ha : ∀ j, 0 < a j)
    (QR QL : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    kirchhoffCoupling a a QR QL = 0 ↔ kirchhoffSimpleCoupling QR QL = 0 := by
  rw [kirchhoffCoupling, ← applyBlockMatrix_map_sub, kirchhoffSimpleCoupling]
  constructor
  · intro h
    ext1 <;> ext j
    · have hj := congrFun (congrArg WithLp.ofLp (congrArg Prod.snd h)) j
      simp [applyBlockMatrix, relaxationSystemMatrix_def, relaxationDiagMatrix_def,
        Matrix.mulVec, dotProduct, Matrix.diagonal] at hj
      exact hj.resolve_left (ha j).ne'
    · have hj := congrFun (congrArg WithLp.ofLp (congrArg Prod.fst h)) j
      simpa [applyBlockMatrix, relaxationSystemMatrix_def] using hj
  · intro h
    rw [h]
    ext1 <;> ext j <;> simp [applyBlockMatrix]

/-- Explicit Kirchhoff negative-speed wave strength $\Sigma^- = -L^-(Q_0^- - Q_0^+)$. -/
noncomputable def kirchhoffSigmaMinus (a : Fin n → ℝ)
    (Q₀ : StatePair n) : EuclideanSpace ℝ (Fin n) :=
  -(charVarMinus a Q₀.1 - charVarMinus a Q₀.2)

/-- Explicit Kirchhoff positive-speed wave strength $\Sigma^+ = L^+(Q_0^- - Q_0^+)$. -/
noncomputable def kirchhoffSigmaPlus (a : Fin n → ℝ)
    (Q₀ : StatePair n) : EuclideanSpace ℝ (Fin n) :=
  charVarPlus a Q₀.1 - charVarPlus a Q₀.2

/-- Explicit Kirchhoff Riemann solver. -/
noncomputable def kirchhoffRiemannSolver (a : Fin n → ℝ) (Q₀ : StatePair n) : StatePair n :=
  laxStatePair a a Q₀ (kirchhoffSigmaMinus a Q₀, kirchhoffSigmaPlus a Q₀)

/-- **`\label{ex:KirchhoffCoupling}`, `\eqref{eq:couplingdata}`**:
For $A_1 = A_2 = A$ ($a_j > 0$), `kirchhoffRiemannSolver` yields the explicit interface state
$U_R = U_L = \frac{1}{2}(U_0^- + U_0^+) + \frac{1}{2}(\sqrt{A})^{-1}(V_0^- - V_0^+)$ and
$V_R = V_L = \frac{1}{2}(V_0^- + V_0^+) + \frac{1}{2}\sqrt{A}(U_0^- - U_0^+)$, and solves the
coupled half-Riemann problem for `kirchhoffSimpleCoupling` (and `kirchhoffCoupling`). -/
theorem kirchhoff_couplingData_eq {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) (Q₀ : StatePair n) :
    (kirchhoffRiemannSolver a Q₀).1 =
      ((1 / 2 : ℝ) • (Q₀.1.1 + Q₀.2.1) +
        (1 / 2 : ℝ) • mulDiagVec (fun j ↦ (Real.sqrt (a j))⁻¹) (Q₀.1.2 - Q₀.2.2),
       (1 / 2 : ℝ) • (Q₀.1.2 + Q₀.2.2) +
        (1 / 2 : ℝ) • mulDiagVec (fun j ↦ Real.sqrt (a j)) (Q₀.1.1 - Q₀.2.1)) ∧
    (kirchhoffRiemannSolver a Q₀).2 = (kirchhoffRiemannSolver a Q₀).1 ∧
    IsHalfRiemannSolution a a (fun QR QL ↦ prodToVec (kirchhoffSimpleCoupling QR QL))
      Q₀.1 Q₀.2 (kirchhoffRiemannSolver a Q₀).1 (kirchhoffRiemannSolver a Q₀).2 := by
  have h1 : (kirchhoffRiemannSolver a Q₀).1 =
      ((1 / 2 : ℝ) • (Q₀.1.1 + Q₀.2.1) +
        (1 / 2 : ℝ) • mulDiagVec (fun j ↦ (Real.sqrt (a j))⁻¹) (Q₀.1.2 - Q₀.2.2),
       (1 / 2 : ℝ) • (Q₀.1.2 + Q₀.2.2) +
        (1 / 2 : ℝ) • mulDiagVec (fun j ↦ Real.sqrt (a j)) (Q₀.1.1 - Q₀.2.1)) := by
    ext1 <;> ext j
    · simp only [kirchhoffRiemannSolver, laxStatePair_def, laxStateMinus_def,
        kirchhoffSigmaMinus, charVarMinus_def, mulDiagVec_apply, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
      have hsq : Real.sqrt (a j) * (Real.sqrt (a j))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (ha j))
      calc
        Q₀.1.1 j - (Real.sqrt (a j))⁻¹ * -((1 / 2) * (Q₀.1.2 j - Real.sqrt (a j) * Q₀.1.1 j) -
            (1 / 2) * (Q₀.2.2 j - Real.sqrt (a j) * Q₀.2.1 j))
          = Q₀.1.1 j - (1 / 2) * (Real.sqrt (a j) * (Real.sqrt (a j))⁻¹) * Q₀.1.1 j +
              (1 / 2) * (Real.sqrt (a j) * (Real.sqrt (a j))⁻¹) * Q₀.2.1 j +
              (1 / 2) * ((Real.sqrt (a j))⁻¹ * (Q₀.1.2 j - Q₀.2.2 j)) := by ring
        _ = (1 / 2) * (Q₀.1.1 j + Q₀.2.1 j) +
              (1 / 2) * ((Real.sqrt (a j))⁻¹ * (Q₀.1.2 j - Q₀.2.2 j)) := by
          rw [hsq]; ring
    · simp only [kirchhoffRiemannSolver, laxStatePair_def, laxStateMinus_def,
        kirchhoffSigmaMinus, charVarMinus_def, mulDiagVec_apply, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
      ring
  have h2 : (kirchhoffRiemannSolver a Q₀).2 = (kirchhoffRiemannSolver a Q₀).1 := by
    rw [h1]
    ext1 <;> ext j
    · simp only [kirchhoffRiemannSolver, laxStatePair_def, laxStatePlus_def,
        kirchhoffSigmaPlus, charVarPlus_def, mulDiagVec_apply, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      have hsq : Real.sqrt (a j) * (Real.sqrt (a j))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (ha j))
      calc
        Q₀.2.1 j + (Real.sqrt (a j))⁻¹ * ((1 / 2) * (Q₀.1.2 j + Real.sqrt (a j) * Q₀.1.1 j) -
            (1 / 2) * (Q₀.2.2 j + Real.sqrt (a j) * Q₀.2.1 j))
          = Q₀.2.1 j - (1 / 2) * (Real.sqrt (a j) * (Real.sqrt (a j))⁻¹) * Q₀.2.1 j +
              (1 / 2) * (Real.sqrt (a j) * (Real.sqrt (a j))⁻¹) * Q₀.1.1 j +
              (1 / 2) * ((Real.sqrt (a j))⁻¹ * (Q₀.1.2 j - Q₀.2.2 j)) := by ring
        _ = (1 / 2) * (Q₀.1.1 j + Q₀.2.1 j) +
              (1 / 2) * ((Real.sqrt (a j))⁻¹ * (Q₀.1.2 j - Q₀.2.2 j)) := by
          rw [hsq]; ring
    · simp only [kirchhoffRiemannSolver, laxStatePair_def, laxStatePlus_def,
        kirchhoffSigmaPlus, charVarPlus_def, mulDiagVec_apply, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
  refine ⟨h1, h2, ⟨kirchhoffSigmaMinus a Q₀, rfl⟩, ⟨kirchhoffSigmaPlus a Q₀, rfl⟩, ?_⟩
  rw [prodToVec_eq_zero_iff, kirchhoffSimpleCoupling, h2, sub_self]

/-- In general, Kirchhoff relaxation coupling
$Q_R - Q_L = 0$ (and $S Q_R - S Q_L = 0$) is NOT consistent with the flux-only Kirchhoff
condition $F_1(U^-) - F_2(U^+) = 0$ whenever distinct states $U^- \neq U^+$ share equal fluxes
$F_1(U^-) = F_2(U^+)$. -/
theorem kirchhoff_not_consistent_with_flux_only
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hex : ∃ UM UP : EuclideanSpace ℝ (Fin n), UM ≠ UP ∧ F₁ UM = F₂ UP) :
    ¬ IsConsistentCoupling F₁ F₂ (fun U₁ U₂ ↦ F₁ U₁ - F₂ U₂)
        (fun QR QL ↦ prodToVec (kirchhoffSimpleCoupling QR QL)) ∧
      ∀ {a : Fin n → ℝ}, (∀ j, 0 < a j) →
        ¬ IsConsistentCoupling F₁ F₂ (fun U₁ U₂ ↦ F₁ U₁ - F₂ U₂)
          (fun QR QL ↦ prodToVec (kirchhoffCoupling a a QR QL)) := by
  rcases hex with ⟨UM, UP, hne, hF⟩
  have hsimple : ¬ IsConsistentCoupling F₁ F₂ (fun U₁ U₂ ↦ F₁ U₁ - F₂ U₂)
      (fun QR QL ↦ prodToVec (kirchhoffSimpleCoupling QR QL)) := by
    intro hcons
    have hiff := (hcons UM UP).mp (sub_eq_zero.mpr hF)
    rw [prodToVec_eq_zero_iff, kirchhoffSimpleCoupling, sub_eq_zero] at hiff
    exact hne (congrArg Prod.fst hiff)
  refine ⟨hsimple, fun ha hcons ↦ hsimple (fun U₁ U₂ ↦ ?_)⟩
  rw [hcons U₁ U₂, prodToVec_eq_zero_iff, prodToVec_eq_zero_iff]
  exact kirchhoffCoupling_eq_zero_iff ha _ _

/-- Concrete non-vacuity witness for `kirchhoff_not_consistent_with_flux_only` when $0 < n$
and $F_1 = F_2 = 0$. -/
theorem kirchhoff_not_consistent_with_flux_only_of_pos (hn : 0 < n) :
    let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun _ ↦ 0
    ¬ IsConsistentCoupling F F (fun U₁ U₂ ↦ F U₁ - F U₂)
      (fun QR QL ↦ prodToVec (kirchhoffSimpleCoupling QR QL)) := by
  dsimp only
  refine (kirchhoff_not_consistent_with_flux_only _ _ ⟨0, WithLp.toLp 2 (fun _ ↦ 1), ?_, rfl⟩).1
  intro h
  have h0 := congrFun (congrArg WithLp.ofLp h) ⟨0, hn⟩
  norm_num at h0

/-- Simplified Kirchhoff coupling $Q_R - Q_L = 0$ is consistent
with the augmented conservation-law coupling $(U^- - U^+, F_1(U^-) - F_2(U^+)) = 0$. -/
theorem kirchhoff_consistent_with_augmented
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsConsistentCoupling F₁ F₂
      (fun UM UP ↦ prodToVec (UM - UP, F₁ UM - F₂ UP))
      (fun QR QL ↦ prodToVec (kirchhoffSimpleCoupling QR QL)) := by
  intro UM UP
  simp [kirchhoffSimpleCoupling, sub_eq_zero]

end LinearCoupling

end Papers.arxiv_2304_13946
