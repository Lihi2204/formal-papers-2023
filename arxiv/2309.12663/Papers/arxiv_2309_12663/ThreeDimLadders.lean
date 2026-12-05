module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishnu Aryampilly, Muthukumar Balasundaram,
   Aamir Rashid, "Quantization of Length in Spaces with Position-Dependent Noncommutativity",
   arXiv:2309.12663 (v1), https://arxiv.org/abs/2309.12663, DOI:
   https://doi.org/10.1142/S021988782450244X. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.PiolaNullLagrangian
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2309_12663.GeneralAlgebra

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Ladder Operators and Commutator Algebra

Formalizes Section 3 of Aryampilly, Balasundaram, and Rashid (2023),
*Quantization of Length in Spaces with Position-Dependent Noncommutativity* (`arXiv:2309.12663v1`).

## Main declarations

* `Papers.arxiv_2309_12663.thetaMatrix3`: the 3D antisymmetric noncommutativity matrix
  with entries $\theta^{12} = \theta^{13} = \theta^{23} = \theta$.
* `Papers.arxiv_2309_12663.sigmaConst`, `Papers.arxiv_2309_12663.rhoConst`,
  `Papers.arxiv_2309_12663.alphaMinusVec`, `Papers.arxiv_2309_12663.alphaPlusVec`,
  `Papers.arxiv_2309_12663.betaVec`, `Papers.arxiv_2309_12663.ladderMatrix`:
  the explicit 3D eigenvectors and transformation matrix $U$ satisfying $U^\dagger U = 3 I_3$.
* `Papers.arxiv_2309_12663.charpoly_two_I_thetaMatrix3`: characteristic polynomial
  $\lambda^3 - 12\theta^2 \lambda$ showing the eigenvalues are $\pm 2\sqrt{3}\theta$ and $0$.
* `Papers.arxiv_2309_12663.Has3DPositionDepCommutator`,
  `Papers.arxiv_2309_12663.lengthSq3`, `Papers.arxiv_2309_12663.aMinusOp`,
  `Papers.arxiv_2309_12663.aPlusOp`, `Papers.arxiv_2309_12663.bOp`:
  the 3D length-square and ladder operators.
* `Papers.arxiv_2309_12663.comm_lengthSq3_aMinusOp`,
  `Papers.arxiv_2309_12663.comm_lengthSq3_aPlusOp`,
  `Papers.arxiv_2309_12663.comm_lengthSq3_bOp`,
  `Papers.arxiv_2309_12663.comm_aMinusOp_aPlusOp`,
  `Papers.arxiv_2309_12663.comm_bOp_aPlusOp`,
  `Papers.arxiv_2309_12663.comm_bOp_aMinusOp`,
  `Papers.arxiv_2309_12663.comm_numberOp_aPlusOp`,
  `Papers.arxiv_2309_12663.comm_numberOp_aMinusOp`,
  `Papers.arxiv_2309_12663.lengthSq3_eq_ladder`,
  `Papers.arxiv_2309_12663.comm_lengthSq3_numberOp`:
  the full 3D commutation relations and ladder representation of $\hat{L}^2$.

## Source correspondence

* Equations `(commutator2)` through `(lensq-op1)` and unnumbered Eq. after `(lensq-op1)` of
  `Quantization_of_length.tex`.

## Formalization Notes

* Equation `(eigen)` (`2i\theta^k{}_m \alpha_k = \lambda\alpha_m`) writes the summation index in
  the transposed position relative to Section 2 `(U-eigeneqn)` (`2i\theta_\mu{}^\rho U^\sigma{}_\rho
  = \lambda U^\sigma{}_\mu`), while the text assigns $\lambda = -2\sqrt{3}\theta$ to
  $\hat{a}_-$; see `Papers.arxiv_2309_12663.Errata`.
* Line 182 of the source writes `(\rho\sigma, -\rho\sigma^*\rho)` with a missing comma before
  the third component; equation `(185)` immediately confirms the intended 3-tuple is
  `(\rho\sigma, -\rho\sigma^*, \rho)`.
* Equation `(aaa+commutator)` writes `\sqrt{3}(3\theta + B\hat{b} + \sqrt{3}B)\hat{a}_+`
  with `\sqrt{3}B` in place of `\sqrt{3}B^2`; `comm_numberOp_aPlusOp` proves the repaired
  identity and `Papers.arxiv_2309_12663.Errata` records the counterexample.
-/

public section

namespace Papers.arxiv_2309_12663

open scoped ComplexConjugate Matrix

section ThreeDimConstants

/-- The 3D canonical noncommutativity matrix with
$\theta^{12} = \theta^{13} = \theta^{23} = \theta$. -/
def thetaMatrix3 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => θ
    | 0, 2 => θ
    | 1, 2 => θ
    | 1, 0 => -θ
    | 2, 0 => -θ
    | 2, 1 => -θ
    | _, _ => 0

lemma thetaMatrix3_def (θ : ℝ) :
    thetaMatrix3 θ = Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => θ
      | 0, 2 => θ
      | 1, 2 => θ
      | 1, 0 => -θ
      | 2, 0 => -θ
      | 2, 1 => -θ
      | _, _ => 0 := by
  unfold thetaMatrix3; rfl

@[simp]
lemma thetaMatrix3_apply_01 (θ : ℝ) : thetaMatrix3 θ 0 1 = θ := by
  rw [thetaMatrix3_def]; rfl

@[simp]
lemma thetaMatrix3_apply_02 (θ : ℝ) : thetaMatrix3 θ 0 2 = θ := by
  rw [thetaMatrix3_def]; rfl

@[simp]
lemma thetaMatrix3_apply_12 (θ : ℝ) : thetaMatrix3 θ 1 2 = θ := by
  rw [thetaMatrix3_def]; rfl

@[simp]
lemma thetaMatrix3_apply_10 (θ : ℝ) : thetaMatrix3 θ 1 0 = -θ := by
  rw [thetaMatrix3_def]; rfl

@[simp]
lemma thetaMatrix3_apply_20 (θ : ℝ) : thetaMatrix3 θ 2 0 = -θ := by
  rw [thetaMatrix3_def]; rfl

@[simp]
lemma thetaMatrix3_apply_21 (θ : ℝ) : thetaMatrix3 θ 2 1 = -θ := by
  rw [thetaMatrix3_def]; rfl

@[simp]
lemma thetaMatrix3_apply_diag (θ : ℝ) (i : Fin 3) : thetaMatrix3 θ i i = 0 := by
  rw [thetaMatrix3_def]
  fin_cases i <;> rfl

lemma thetaMatrix3_antisymm (θ : ℝ) : (thetaMatrix3 θ)ᵀ = -thetaMatrix3 θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `Matrix.leviCivita3` is completely antisymmetric in the sense of `IsCompletelyAntisym`. -/
lemma leviCivita3_isCompletelyAntisym : IsCompletelyAntisym Matrix.leviCivita3 := by
  rw [isCompletelyAntisym_def]
  exact ⟨fun μ ν ρ ↦ Matrix.leviCivita3_swap_left ν μ ρ,
    fun μ ν ρ ↦ Matrix.leviCivita3_swap_right μ ρ ν⟩

/-- Scaling `Matrix.leviCivita3` by a real constant `B` preserves complete antisymmetry. -/
lemma scale_leviCivita3_isCompletelyAntisym (B : ℝ) :
    IsCompletelyAntisym (fun i j k ↦ B * Matrix.leviCivita3 i j k) := by
  rw [isCompletelyAntisym_def]
  refine ⟨fun μ ν ρ ↦ ?_, fun μ ν ρ ↦ ?_⟩
  · rw [Matrix.leviCivita3_swap_left ν μ ρ]; ring
  · rw [Matrix.leviCivita3_swap_right μ ρ ν]; ring

/-- The primitive cube root of unity $\sigma = -e^{i\pi/3} = -\frac{1}{2} - i\frac{\sqrt{3}}{2}$.
-/
noncomputable def sigmaConst : ℂ :=
  -Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ))

lemma sigmaConst_def : sigmaConst = -Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) := by
  unfold sigmaConst; rfl

lemma sigmaConst_eq :
    sigmaConst = -((1 / 2 : ℝ) : ℂ) - ((√3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [sigmaConst_def, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

lemma star_sigmaConst_eq :
    star sigmaConst = -((1 / 2 : ℝ) : ℂ) + ((√3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [sigmaConst_eq, Complex.star_def, map_sub, map_neg, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma ofReal_sqrt3_sq : ((√3 : ℂ) ^ 2) = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

lemma sigmaConst_mul_star : sigmaConst * star sigmaConst = 1 := by
  rw [star_sigmaConst_eq, sigmaConst_eq]
  push_cast
  calc
    (-((1 : ℂ) / 2) - (√3 : ℂ) / 2 * Complex.I) *
        (-((1 : ℂ) / 2) + (√3 : ℂ) / 2 * Complex.I)
        = 1 / 4 - ((√3 : ℂ) ^ 2 / 4) * Complex.I ^ 2 := by ring
    _ = 1 / 4 - (3 / 4 : ℂ) * (-1) := by rw [ofReal_sqrt3_sq, Complex.I_sq]
    _ = 1 := by norm_num

lemma star_sigmaConst_mul : star sigmaConst * sigmaConst = 1 := by
  rw [mul_comm, sigmaConst_mul_star]

lemma sigmaConst_sq : sigmaConst ^ 2 = star sigmaConst := by
  rw [star_sigmaConst_eq, sigmaConst_eq]
  push_cast
  calc
    (-((1 : ℂ) / 2) - (√3 : ℂ) / 2 * Complex.I) ^ 2
        = 1 / 4 + ((√3 : ℂ) ^ 2 / 4) * Complex.I ^ 2 + (√3 : ℂ) / 2 * Complex.I := by ring
    _ = 1 / 4 + (3 / 4 : ℂ) * (-1) + (√3 : ℂ) / 2 * Complex.I := by
          rw [ofReal_sqrt3_sq, Complex.I_sq]
    _ = -((1 : ℂ) / 2) + (√3 : ℂ) / 2 * Complex.I := by ring

lemma one_add_sigmaConst_add_star : 1 + sigmaConst + star sigmaConst = 0 := by
  rw [star_sigmaConst_eq, sigmaConst_eq]
  push_cast
  ring

lemma sigmaConst_sub_star :
    sigmaConst - star sigmaConst = -((√3 : ℝ) : ℂ) * Complex.I := by
  rw [star_sigmaConst_eq, sigmaConst_eq]
  push_cast
  ring

/-- The unit-modulus phase factor $\rho = e^{i\delta_1}$. -/
noncomputable def rhoConst (δ₁ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (δ₁ : ℂ))

lemma rhoConst_def (δ₁ : ℝ) : rhoConst δ₁ = Complex.exp (Complex.I * (δ₁ : ℂ)) := by
  unfold rhoConst; rfl

lemma rhoConst_eq (δ₁ : ℝ) :
    rhoConst δ₁ = (Real.cos δ₁ : ℂ) + (Real.sin δ₁ : ℂ) * Complex.I := by
  rw [rhoConst_def, mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

lemma star_rhoConst_eq (δ₁ : ℝ) :
    star (rhoConst δ₁) = (Real.cos δ₁ : ℂ) - (Real.sin δ₁ : ℂ) * Complex.I := by
  rw [rhoConst_eq, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I]
  ring

lemma rhoConst_mul_star (δ₁ : ℝ) : rhoConst δ₁ * star (rhoConst δ₁) = 1 := by
  rw [star_rhoConst_eq, rhoConst_eq]
  calc
    ((Real.cos δ₁ : ℂ) + (Real.sin δ₁ : ℂ) * Complex.I) *
        ((Real.cos δ₁ : ℂ) - (Real.sin δ₁ : ℂ) * Complex.I)
        = (Real.cos δ₁ : ℂ) ^ 2 - (Real.sin δ₁ : ℂ) ^ 2 * Complex.I ^ 2 := by ring
    _ = ((Real.cos δ₁ ^ 2 + Real.sin δ₁ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.I_sq]; push_cast; ring
    _ = 1 := by rw [Real.cos_sq_add_sin_sq]; norm_num

lemma star_rhoConst_mul (δ₁ : ℝ) : star (rhoConst δ₁) * rhoConst δ₁ = 1 := by
  rw [mul_comm, rhoConst_mul_star]

lemma rhoConst_ne_zero (δ₁ : ℝ) : rhoConst δ₁ ≠ 0 := by
  intro h
  have h1 := rhoConst_mul_star δ₁
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- The lowering eigenvector $\alpha_- = \rho (\sigma, -\sigma^*, 1)$. -/
noncomputable def alphaMinusVec (δ₁ : ℝ) : Fin 3 → ℂ :=
  ![rhoConst δ₁ * sigmaConst, -rhoConst δ₁ * star sigmaConst, rhoConst δ₁]

lemma alphaMinusVec_def (δ₁ : ℝ) :
    alphaMinusVec δ₁ =
      ![rhoConst δ₁ * sigmaConst, -rhoConst δ₁ * star sigmaConst, rhoConst δ₁] := by
  unfold alphaMinusVec; rfl

@[simp]
lemma alphaMinusVec_0 (δ₁ : ℝ) : alphaMinusVec δ₁ 0 = rhoConst δ₁ * sigmaConst := by
  rw [alphaMinusVec_def]; rfl

@[simp]
lemma alphaMinusVec_1 (δ₁ : ℝ) : alphaMinusVec δ₁ 1 = -rhoConst δ₁ * star sigmaConst := by
  rw [alphaMinusVec_def]; rfl

@[simp]
lemma alphaMinusVec_2 (δ₁ : ℝ) : alphaMinusVec δ₁ 2 = rhoConst δ₁ := by
  rw [alphaMinusVec_def]; rfl

/-- The raising eigenvector $\alpha_+ = \alpha_-^* = \rho^* (\sigma^*, -\sigma, 1)$. -/
noncomputable def alphaPlusVec (δ₁ : ℝ) : Fin 3 → ℂ :=
  fun i ↦ star (alphaMinusVec δ₁ i)

lemma alphaPlusVec_def (δ₁ : ℝ) :
    alphaPlusVec δ₁ = fun i ↦ star (alphaMinusVec δ₁ i) := by
  unfold alphaPlusVec; rfl

@[simp]
lemma alphaPlusVec_apply (δ₁ : ℝ) (i : Fin 3) :
    alphaPlusVec δ₁ i = star (alphaMinusVec δ₁ i) := by
  rw [alphaPlusVec_def]

/-- The real normal direction $\beta = (1, -1, 1)$. -/
def betaVecReal : Fin 3 → ℝ :=
  ![1, -1, 1]

lemma betaVecReal_def : betaVecReal = ![1, -1, 1] := by
  unfold betaVecReal; rfl

@[simp]
lemma betaVecReal_0 : betaVecReal 0 = 1 := by rw [betaVecReal_def]; rfl

@[simp]
lemma betaVecReal_1 : betaVecReal 1 = -1 := by rw [betaVecReal_def]; rfl

@[simp]
lemma betaVecReal_2 : betaVecReal 2 = 1 := by rw [betaVecReal_def]; rfl

/-- The complex normal eigenvector $\beta = (1, -1, 1) \in \mathbb{C}^3$. -/
def betaVec : Fin 3 → ℂ :=
  fun i ↦ (betaVecReal i : ℂ)

lemma betaVec_def : betaVec = fun i ↦ (betaVecReal i : ℂ) := by
  unfold betaVec; rfl

@[simp]
lemma betaVec_apply (i : Fin 3) : betaVec i = (betaVecReal i : ℂ) := by
  rw [betaVec_def]

/-- The $3 \times 3$ ladder transformation matrix `U` with rows
`alphaMinusVec δ₁`, `alphaPlusVec δ₁`, and `betaVec`. -/
noncomputable def ladderMatrix (δ₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun r c ↦
    match r with
    | 0 => alphaMinusVec δ₁ c
    | 1 => alphaPlusVec δ₁ c
    | 2 => betaVec c

lemma ladderMatrix_def (δ₁ : ℝ) :
    ladderMatrix δ₁ = Matrix.of fun r c ↦
      match r with
      | 0 => alphaMinusVec δ₁ c
      | 1 => alphaPlusVec δ₁ c
      | 2 => betaVec c := by
  unfold ladderMatrix; rfl

@[simp]
lemma ladderMatrix_row_0 (δ₁ : ℝ) (c : Fin 3) : ladderMatrix δ₁ 0 c = alphaMinusVec δ₁ c := by
  rw [ladderMatrix_def]; rfl

@[simp]
lemma ladderMatrix_row_1 (δ₁ : ℝ) (c : Fin 3) : ladderMatrix δ₁ 1 c = alphaPlusVec δ₁ c := by
  rw [ladderMatrix_def]; rfl

@[simp]
lemma ladderMatrix_row_2 (δ₁ : ℝ) (c : Fin 3) : ladderMatrix δ₁ 2 c = betaVec c := by
  rw [ladderMatrix_def]; rfl

end ThreeDimConstants

section ThreeDimEigenAndOrthogonality

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The lowering vector `alphaMinusVec δ₁` satisfies the Section 2 matrix eigenvalue equation
$2i \sum_\rho \theta_{\mu\rho} \alpha_{-,\rho} = -2\sqrt{3}\theta \alpha_{-,\mu}$. -/
theorem thetaMatrix3_eigen_alphaMinus (θ δ₁ : ℝ) (μ : Fin 3) :
    2 * Complex.I * ∑ ρ : Fin 3, (thetaMatrix3 θ μ ρ : ℂ) * alphaMinusVec δ₁ ρ =
      ((-2 * √3 * θ : ℝ) : ℂ) * alphaMinusVec δ₁ μ := by
  revert μ
  refine fin3_cases ?_ ?_ ?_ <;>
    rw [Fin.sum_univ_three] <;>
    simp only [thetaMatrix3_apply_diag, thetaMatrix3_apply_01, thetaMatrix3_apply_02,
      thetaMatrix3_apply_12, thetaMatrix3_apply_10, thetaMatrix3_apply_20, thetaMatrix3_apply_21,
      alphaMinusVec_0, alphaMinusVec_1, alphaMinusVec_2, Complex.ofReal_zero, Complex.ofReal_neg,
      zero_mul, zero_add, add_zero] <;>
    rw [star_sigmaConst_eq, sigmaConst_eq] <;>
    push_cast <;>
    ring_nf <;>
    simp only [Complex.I_sq, ofReal_sqrt3_sq] <;>
    ring

/-- The raising vector `alphaPlusVec δ₁` satisfies the matrix eigenvalue equation with
eigenvalue $+2\sqrt{3}\theta$. -/
theorem thetaMatrix3_eigen_alphaPlus (θ δ₁ : ℝ) (μ : Fin 3) :
    2 * Complex.I * ∑ ρ : Fin 3, (thetaMatrix3 θ μ ρ : ℂ) * alphaPlusVec δ₁ ρ =
      ((2 * √3 * θ : ℝ) : ℂ) * alphaPlusVec δ₁ μ := by
  revert μ
  refine fin3_cases ?_ ?_ ?_ <;>
    rw [Fin.sum_univ_three] <;>
    simp only [thetaMatrix3_apply_diag, thetaMatrix3_apply_01, thetaMatrix3_apply_02,
      thetaMatrix3_apply_12, thetaMatrix3_apply_10, thetaMatrix3_apply_20, thetaMatrix3_apply_21,
      alphaPlusVec_apply, alphaMinusVec_0, alphaMinusVec_1, alphaMinusVec_2, star_mul, star_neg,
      star_star, Complex.ofReal_zero, Complex.ofReal_neg, zero_mul, zero_add, add_zero] <;>
    rw [star_sigmaConst_eq, sigmaConst_eq] <;>
    push_cast <;>
    ring_nf <;>
    simp only [Complex.I_sq, ofReal_sqrt3_sq] <;>
    ring

/-- The real vector `betaVecReal = (1, -1, 1)` lies in the kernel of `thetaMatrix3 θ`. -/
theorem thetaMatrix3_mul_betaVecReal (θ : ℝ) (μ : Fin 3) :
    ∑ ρ : Fin 3, thetaMatrix3 θ μ ρ * betaVecReal ρ = 0 := by
  rw [Fin.sum_univ_three]
  fin_cases μ <;> simp

/-- The complex vector `betaVec` satisfies the matrix eigenvalue equation with eigenvalue `0`. -/
theorem thetaMatrix3_eigen_beta (θ : ℝ) (μ : Fin 3) :
    2 * Complex.I * ∑ ρ : Fin 3, (thetaMatrix3 θ μ ρ : ℂ) * betaVec ρ = 0 := by
  rw [Fin.sum_univ_three]
  fin_cases μ <;> simp

/-- Characteristic polynomial of $2i \Theta$:
$\det(X I_3 - 2i\Theta) = X(X - 2\sqrt{3}\theta)(X + 2\sqrt{3}\theta)$. -/
theorem charpoly_two_I_thetaMatrix3 (θ : ℝ) :
    ((2 * Complex.I) • (thetaMatrix3 θ).map Complex.ofReal).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C ((2 * √3 * θ : ℝ) : ℂ)) *
        (Polynomial.X + Polynomial.C ((2 * √3 * θ : ℝ) : ℂ)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.map_apply,
    Matrix.smul_apply, smul_eq_mul, thetaMatrix3_apply_diag, Complex.ofReal_zero, mul_zero,
    thetaMatrix3_apply_01, thetaMatrix3_apply_02, thetaMatrix3_apply_12,
    thetaMatrix3_apply_10, thetaMatrix3_apply_20, thetaMatrix3_apply_21, Complex.ofReal_neg,
    Fin.reduceEq, ite_true, ite_false, map_zero, sub_zero, zero_sub]
  have hroot : ((2 * √3 * θ : ℝ) : ℂ) ^ 2 = 12 * (θ : ℂ) ^ 2 := by
    push_cast
    calc
      (2 * (√3 : ℂ) * (θ : ℂ)) ^ 2 = 4 * ((√3 : ℂ) ^ 2) * (θ : ℂ) ^ 2 := by ring
      _ = 12 * (θ : ℂ) ^ 2 := by rw [ofReal_sqrt3_sq]; ring
  have hI : (2 * Complex.I * (θ : ℂ)) ^ 2 = -4 * (θ : ℂ) ^ 2 := by
    calc
      (2 * Complex.I * (θ : ℂ)) ^ 2 = 4 * Complex.I ^ 2 * (θ : ℂ) ^ 2 := by ring
      _ = -4 * (θ : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  have hI_neg : (2 * Complex.I * -(θ : ℂ)) = -(2 * Complex.I * (θ : ℂ)) := by ring
  rw [hI_neg]
  simp only [map_neg]
  have hpoly : 3 * Polynomial.C ((2 * Complex.I * (θ : ℂ)) ^ 2) =
      -Polynomial.C (((2 * √3 * θ : ℝ) : ℂ) ^ 2) := by
    rw [hI, hroot, ← Polynomial.C_ofNat, ← Polynomial.C_mul, ← Polynomial.C_neg]
    congr 1
    ring
  calc
    Polynomial.X * Polynomial.X * Polynomial.X -
        Polynomial.X * (-Polynomial.C (2 * Complex.I * (θ : ℂ))) *
          (- -Polynomial.C (2 * Complex.I * (θ : ℂ))) -
        (-Polynomial.C (2 * Complex.I * (θ : ℂ))) *
          (- -Polynomial.C (2 * Complex.I * (θ : ℂ))) * Polynomial.X +
        (-Polynomial.C (2 * Complex.I * (θ : ℂ))) *
          (-Polynomial.C (2 * Complex.I * (θ : ℂ))) *
          (- -Polynomial.C (2 * Complex.I * (θ : ℂ))) +
        (-Polynomial.C (2 * Complex.I * (θ : ℂ))) *
          (- -Polynomial.C (2 * Complex.I * (θ : ℂ))) *
          (- -Polynomial.C (2 * Complex.I * (θ : ℂ))) -
        (-Polynomial.C (2 * Complex.I * (θ : ℂ))) * Polynomial.X *
          (- -Polynomial.C (2 * Complex.I * (θ : ℂ)))
        = Polynomial.X ^ 3 +
            3 * Polynomial.C ((2 * Complex.I * (θ : ℂ)) ^ 2) * Polynomial.X := by
          simp only [neg_neg, map_mul, map_pow, map_ofNat]
          ring
    _ = Polynomial.X ^ 3 - Polynomial.C (((2 * √3 * θ : ℝ) : ℂ) ^ 2) * Polynomial.X := by
          rw [hpoly]
          ring
    _ = Polynomial.X * (Polynomial.X - Polynomial.C ((2 * √3 * θ : ℝ) : ℂ)) *
          (Polynomial.X + Polynomial.C ((2 * √3 * θ : ℝ) : ℂ)) := by
          rw [Polynomial.C_pow]
          ring

/-- Orthogonality property $\alpha_- \cdot \alpha_- = 0$ (unnumbered relation in Section 3). -/
theorem dotProduct_alphaMinus_self (δ₁ : ℝ) :
    alphaMinusVec δ₁ ⬝ᵥ alphaMinusVec δ₁ = 0 := by
  rw [dotProduct, Fin.sum_univ_three]
  simp only [alphaMinusVec_0, alphaMinusVec_1, alphaMinusVec_2]
  have h :
      (rhoConst δ₁ * sigmaConst) * (rhoConst δ₁ * sigmaConst) +
          (-rhoConst δ₁ * star sigmaConst) * (-rhoConst δ₁ * star sigmaConst) +
          rhoConst δ₁ * rhoConst δ₁ =
        rhoConst δ₁ ^ 2 * (sigmaConst ^ 2 + (star sigmaConst) ^ 2 + 1) := by ring
  rw [h, sigmaConst_sq]
  have hstar : (star sigmaConst) ^ 2 = sigmaConst := by
    calc
      (star sigmaConst) ^ 2 = (sigmaConst ^ 2) ^ 2 := by rw [sigmaConst_sq]
      _ = sigmaConst * (sigmaConst ^ 2 * sigmaConst) := by ring
      _ = sigmaConst * (star sigmaConst * sigmaConst) := by rw [sigmaConst_sq]
      _ = sigmaConst := by rw [star_sigmaConst_mul, mul_one]
  rw [hstar]
  have hsum : star sigmaConst + sigmaConst + 1 = 0 := by
    calc
      star sigmaConst + sigmaConst + 1 = 1 + sigmaConst + star sigmaConst := by ring
      _ = 0 := one_add_sigmaConst_add_star
  rw [hsum, mul_zero]

/-- Orthogonality property $\alpha_- \cdot \beta = 0$. -/
theorem dotProduct_alphaMinus_beta (δ₁ : ℝ) :
    alphaMinusVec δ₁ ⬝ᵥ betaVec = 0 := by
  rw [dotProduct, Fin.sum_univ_three]
  simp only [alphaMinusVec_0, alphaMinusVec_1, alphaMinusVec_2, betaVec_apply, betaVecReal_0,
    betaVecReal_1, betaVecReal_2, Complex.ofReal_one, Complex.ofReal_neg]
  have h :
      rhoConst δ₁ * sigmaConst * 1 + -rhoConst δ₁ * star sigmaConst * -1 + rhoConst δ₁ * 1 =
        rhoConst δ₁ * (1 + sigmaConst + star sigmaConst) := by ring
  rw [h, one_add_sigmaConst_add_star, mul_zero]

/-- Orthogonality property $\alpha_+ \cdot \beta = 0$. -/
theorem dotProduct_alphaPlus_beta (δ₁ : ℝ) :
    alphaPlusVec δ₁ ⬝ᵥ betaVec = 0 := by
  rw [dotProduct, Fin.sum_univ_three]
  simp only [alphaPlusVec_apply, alphaMinusVec_0, alphaMinusVec_1, alphaMinusVec_2,
    betaVec_apply, betaVecReal_0, betaVecReal_1, betaVecReal_2, Complex.ofReal_one,
    Complex.ofReal_neg, star_mul, star_neg, star_star]
  have h :
      star sigmaConst * star (rhoConst δ₁) * 1 + sigmaConst * -star (rhoConst δ₁) * -1 +
          star (rhoConst δ₁) * 1 =
        star (rhoConst δ₁) * (1 + sigmaConst + star sigmaConst) := by ring
  rw [h, one_add_sigmaConst_add_star, mul_zero]

/-- The ladder transformation matrix satisfies $U U^\dagger = 3 I_3$. -/
theorem ladderMatrix_mul_conjTranspose (δ₁ : ℝ) :
    ladderMatrix δ₁ * (ladderMatrix δ₁)ᴴ = (3 : ℂ) • 1 := by
  have h01 : alphaMinusVec δ₁ ⬝ᵥ alphaMinusVec δ₁ = 0 := dotProduct_alphaMinus_self δ₁
  have h02 : alphaMinusVec δ₁ ⬝ᵥ betaVec = 0 := dotProduct_alphaMinus_beta δ₁
  have h12 : alphaPlusVec δ₁ ⬝ᵥ betaVec = 0 := dotProduct_alphaPlus_beta δ₁
  ext i j
  revert i j
  refine fin3_cases (fin3_cases ?_ ?_ ?_) (fin3_cases ?_ ?_ ?_) (fin3_cases ?_ ?_ ?_) <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_three, ladderMatrix_row_0, ladderMatrix_row_1, ladderMatrix_row_2,
      Fin.reduceEq, ↓reduceIte, mul_one, mul_zero]
  · simp only [alphaMinusVec_0, alphaMinusVec_1, alphaMinusVec_2, star_mul, star_neg, star_star]
    calc
      rhoConst δ₁ * sigmaConst * (star sigmaConst * star (rhoConst δ₁)) +
          -rhoConst δ₁ * star sigmaConst * (sigmaConst * -star (rhoConst δ₁)) +
          rhoConst δ₁ * star (rhoConst δ₁)
          = (rhoConst δ₁ * star (rhoConst δ₁)) * (sigmaConst * star sigmaConst) +
              (rhoConst δ₁ * star (rhoConst δ₁)) * (star sigmaConst * sigmaConst) +
              (rhoConst δ₁ * star (rhoConst δ₁)) := by ring
      _ = 3 := by rw [rhoConst_mul_star, sigmaConst_mul_star, star_sigmaConst_mul]; norm_num
  · simpa only [dotProduct, Fin.sum_univ_three, alphaPlusVec_apply, star_star] using h01
  · simpa only [dotProduct, Fin.sum_univ_three, betaVec_apply, Complex.star_def,
      Complex.conj_ofReal] using h02
  · have h01' := congrArg star h01
    simpa only [dotProduct, Fin.sum_univ_three, alphaPlusVec_apply, star_add, star_mul,
      star_zero] using h01'
  · simp only [alphaPlusVec_apply, alphaMinusVec_0, alphaMinusVec_1, alphaMinusVec_2,
      star_mul, star_neg, star_star]
    calc
      star sigmaConst * star (rhoConst δ₁) * (rhoConst δ₁ * sigmaConst) +
          sigmaConst * -star (rhoConst δ₁) * (-rhoConst δ₁ * star sigmaConst) +
          star (rhoConst δ₁) * rhoConst δ₁
          = (star (rhoConst δ₁) * rhoConst δ₁) * (star sigmaConst * sigmaConst) +
              (star (rhoConst δ₁) * rhoConst δ₁) * (sigmaConst * star sigmaConst) +
              (star (rhoConst δ₁) * rhoConst δ₁) := by ring
      _ = 3 := by rw [star_rhoConst_mul, sigmaConst_mul_star, star_sigmaConst_mul]; norm_num
  · simpa only [dotProduct, Fin.sum_univ_three, betaVec_apply, Complex.star_def,
      Complex.conj_ofReal] using h12
  · have h02' := congrArg star h02
    simpa only [dotProduct, Fin.sum_univ_three, star_add, star_mul, star_zero,
      betaVec_apply, Complex.star_def, Complex.conj_ofReal] using h02'
  · have h12' := congrArg star h12
    simpa only [dotProduct, Fin.sum_univ_three, star_add, star_mul, star_zero,
      betaVec_apply, Complex.star_def, Complex.conj_ofReal] using h12'
  · simp [betaVec_apply]; norm_num

/-- The ladder transformation matrix satisfies $U^\dagger U = 3 I_3$ ($\gamma = 3$ in Eq. (12)).
-/
theorem ladderMatrix_conjTranspose_mul (δ₁ : ℝ) :
    (ladderMatrix δ₁)ᴴ * ladderMatrix δ₁ = (3 : ℂ) • 1 := by
  have h1 : ladderMatrix δ₁ * ((1 / 3 : ℂ) • (ladderMatrix δ₁)ᴴ) = 1 := by
    rw [Matrix.mul_smul, ladderMatrix_mul_conjTranspose, smul_smul]
    norm_num
  have h2 : ((1 / 3 : ℂ) • (ladderMatrix δ₁)ᴴ) * ladderMatrix δ₁ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 3))).mp h1
  rw [Matrix.smul_mul] at h2
  have h3 := congrArg ((3 : ℂ) • ·) h2
  rwa [smul_smul, show (3 : ℂ) * (1 / 3 : ℂ) = 1 by norm_num, one_smul] at h3

end ThreeDimEigenAndOrthogonality

section ThreeDimOperators

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The 3D position-dependent noncommutative commutation relation
$[\hat{x}^i, \hat{x}^j] = i(\theta^{ij} + B \varepsilon^{ijk} \hat{x}^k)$ (Eq. (145)). -/
def Has3DPositionDepCommutator (θ B : ℝ) (x : Fin 3 → A) : Prop :=
  HasPositionDepCommutator (1 : Matrix (Fin 3) (Fin 3) ℝ) (thetaMatrix3 θ)
    (fun i j k ↦ B * Matrix.leviCivita3 i j k) x

lemma has3DPositionDepCommutator_def (θ B : ℝ) (x : Fin 3 → A) :
    Has3DPositionDepCommutator θ B x ↔
      ∀ i j : Fin 3, ⁅x i, x j⁆ =
        Complex.I • ((thetaMatrix3 θ i j : ℂ) • (1 : A) +
          ∑ k : Fin 3, ((B * Matrix.leviCivita3 i j k : ℝ) : ℂ) • x k) := by
  unfold Has3DPositionDepCommutator
  rw [hasPositionDepCommutator_def]
  simp only [lowerThird_one]

/-- The 3D Euclidean length-square operator $\hat{L}^2 = \sum_{i=1}^3 (\hat{x}^i)^2$. -/
def lengthSq3 (x : Fin 3 → A) : A :=
  lengthSqOp (1 : Matrix (Fin 3) (Fin 3) ℝ) x

lemma lengthSq3_def (x : Fin 3 → A) : lengthSq3 x = ∑ i : Fin 3, x i * x i := by
  unfold lengthSq3
  rw [lengthSqOp_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.one_apply]

/-- The 3D lowering operator $\hat{a}_- = \rho(\sigma \hat{x}^1 - \sigma^* \hat{x}^2 + \hat{x}^3)$.
-/
noncomputable def aMinusOp (δ₁ : ℝ) (x : Fin 3 → A) : A :=
  linearOpTransform (ladderMatrix δ₁) x 0

lemma aMinusOp_def (δ₁ : ℝ) (x : Fin 3 → A) :
    aMinusOp δ₁ x = ∑ i : Fin 3, alphaMinusVec δ₁ i • x i := by
  unfold aMinusOp
  rw [linearOpTransform_def]
  simp

/-- The 3D raising operator $\hat{a}_+ = \rho^*(\sigma^* \hat{x}^1 - \sigma \hat{x}^2 + \hat{x}^3)$.
-/
noncomputable def aPlusOp (δ₁ : ℝ) (x : Fin 3 → A) : A :=
  linearOpTransform (ladderMatrix δ₁) x 1

lemma aPlusOp_def (δ₁ : ℝ) (x : Fin 3 → A) :
    aPlusOp δ₁ x = ∑ i : Fin 3, alphaPlusVec δ₁ i • x i := by
  unfold aPlusOp
  rw [linearOpTransform_def]
  simp

/-- The normal-direction operator $\hat{b} = \hat{x}^1 - \hat{x}^2 + \hat{x}^3$. -/
def bOp (x : Fin 3 → A) : A :=
  x 0 - x 1 + x 2

omit [Algebra ℂ A] in
lemma bOp_def (x : Fin 3 → A) : bOp x = x 0 - x 1 + x 2 := by
  unfold bOp; rfl

lemma bOp_eq_linearOpTransform (δ₁ : ℝ) (x : Fin 3 → A) :
    bOp x = linearOpTransform (ladderMatrix δ₁) x 2 := by
  rw [bOp_def, linearOpTransform_def, Fin.sum_univ_three]
  simp only [ladderMatrix_row_2, betaVec_apply, betaVecReal_0, betaVecReal_1, betaVecReal_2,
    Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_smul]
  abel

omit [Algebra ℂ A] in
private lemma bracket_add_left (a b c : A) : ⁅a + b, c⁆ = ⁅a, c⁆ + ⁅b, c⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

omit [Algebra ℂ A] in
private lemma bracket_add_right (a b c : A) : ⁅a, b + c⁆ = ⁅a, b⁆ + ⁅a, c⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

private lemma bracket_smul_left' (c : ℂ) (a b : A) : ⁅c • a, b⁆ = c • ⁅a, b⁆ := by
  simp only [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

private lemma bracket_smul_right' (c : ℂ) (a b : A) : ⁅a, c • b⁆ = c • ⁅a, b⁆ := by
  simp only [Ring.lie_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]

omit [Algebra ℂ A] in
private lemma bracket_mul_left' (a b c : A) :
    ⁅a * b, c⁆ = a * ⁅b, c⁆ + ⁅a, c⁆ * b := by
  simp only [Ring.lie_def]; noncomm_ring

/-- General bilinear commutator formula for two linear combinations of the 3D coordinate operators.
-/
theorem bracket_linear_fin3 {θ B : ℝ} {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x) (u v : Fin 3 → ℂ) :
    ⁅∑ i : Fin 3, u i • x i, ∑ j : Fin 3, v j • x j⁆ =
      (Complex.I * (θ : ℂ) *
          ((u 0 * v 1 - u 1 * v 0) + (u 0 * v 2 - u 2 * v 0) + (u 1 * v 2 - u 2 * v 1))) •
          (1 : A) +
        (Complex.I * (B : ℂ) * (u 1 * v 2 - u 2 * v 1)) • x 0 +
        (Complex.I * (B : ℂ) * (u 2 * v 0 - u 0 * v 2)) • x 1 +
        (Complex.I * (B : ℂ) * (u 0 * v 1 - u 1 * v 0)) • x 2 := by
  have hc := (has3DPositionDepCommutator_def θ B x).mp hcomm
  have hc01 : ⁅x 0, x 1⁆ = (Complex.I * (θ : ℂ)) • (1 : A) + (Complex.I * (B : ℂ)) • x 2 := by
    rw [hc 0 1, Fin.sum_univ_three]
    simp [Matrix.leviCivita3_def, -Complex.coe_smul, smul_smul]
  have hc02 : ⁅x 0, x 2⁆ = (Complex.I * (θ : ℂ)) • (1 : A) - (Complex.I * (B : ℂ)) • x 1 := by
    rw [hc 0 2, Fin.sum_univ_three]
    simp [Matrix.leviCivita3_def, -Complex.coe_smul, smul_smul, sub_eq_add_neg]
  have hc12 : ⁅x 1, x 2⁆ = (Complex.I * (θ : ℂ)) • (1 : A) + (Complex.I * (B : ℂ)) • x 0 := by
    rw [hc 1 2, Fin.sum_univ_three]
    simp [Matrix.leviCivita3_def, -Complex.coe_smul, smul_smul]
  have hc10 : ⁅x 1, x 0⁆ = -⁅x 0, x 1⁆ := by simp only [Ring.lie_def]; abel
  have hc20 : ⁅x 2, x 0⁆ = -⁅x 0, x 2⁆ := by simp only [Ring.lie_def]; abel
  have hc21 : ⁅x 2, x 1⁆ = -⁅x 1, x 2⁆ := by simp only [Ring.lie_def]; abel
  have hself : ∀ i : Fin 3, ⁅x i, x i⁆ = 0 := fun i ↦ by simp only [Ring.lie_def, sub_self]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [bracket_add_left, bracket_add_right, bracket_smul_left', bracket_smul_right',
    hself, smul_zero, add_zero, zero_add, hc10, hc20, hc21, hc01, hc02, hc12]
  module

/-- Equation `(len-sq-apm)` ($-$): $[\hat{L}^2, \hat{a}_-] = -2\sqrt{3}\theta \hat{a}_-$. -/
theorem comm_lengthSq3_aMinusOp {θ B : ℝ} {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) :
    ⁅lengthSq3 x, aMinusOp δ₁ x⁆ = ((-2 * √3 * θ : ℝ) : ℂ) • aMinusOp δ₁ x := by
  unfold lengthSq3 aMinusOp
  refine comm_lengthSqOp_of_eigenvector Matrix.isSymm_one
    (scale_leviCivita3_isCompletelyAntisym B) hcomm (ladderMatrix δ₁) 0 _ fun μ ↦ ?_
  simpa using thetaMatrix3_eigen_alphaMinus θ δ₁ μ

/-- Equation `(len-sq-apm)` ($+$): $[\hat{L}^2, \hat{a}_+] = +2\sqrt{3}\theta \hat{a}_+$. -/
theorem comm_lengthSq3_aPlusOp {θ B : ℝ} {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) :
    ⁅lengthSq3 x, aPlusOp δ₁ x⁆ = ((2 * √3 * θ : ℝ) : ℂ) • aPlusOp δ₁ x := by
  unfold lengthSq3 aPlusOp
  refine comm_lengthSqOp_of_eigenvector Matrix.isSymm_one
    (scale_leviCivita3_isCompletelyAntisym B) hcomm (ladderMatrix δ₁) 1 _ fun μ ↦ ?_
  simpa using thetaMatrix3_eigen_alphaPlus θ δ₁ μ

/-- Equation `(len-sq-b)`: $[\hat{L}^2, \hat{b}] = 0$. -/
theorem comm_lengthSq3_bOp {θ B : ℝ} {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x) :
    ⁅lengthSq3 x, bOp x⁆ = 0 := by
  unfold lengthSq3
  rw [bOp_eq_linearOpTransform 0]
  have h := comm_lengthSqOp_of_eigenvector Matrix.isSymm_one
    (scale_leviCivita3_isCompletelyAntisym B) hcomm (ladderMatrix 0) 2 0 fun μ ↦ by
      simpa using thetaMatrix3_eigen_beta θ μ
  simpa only [zero_smul] using h

/-- Equation `(aa-commutator)`:
$[\hat{a}_-, \hat{a}_+] = \sqrt{3}(3\theta \cdot 1 + B \hat{b})$. -/
theorem comm_aMinusOp_aPlusOp {θ B : ℝ} {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) :
    ⁅aMinusOp δ₁ x, aPlusOp δ₁ x⁆ =
      (√3 : ℂ) • (((3 * θ : ℝ) : ℂ) • (1 : A) + (B : ℂ) • bOp x) := by
  rw [aMinusOp_def, aPlusOp_def, bracket_linear_fin3 hcomm]
  have h12 :
      alphaMinusVec δ₁ 1 * alphaPlusVec δ₁ 2 - alphaMinusVec δ₁ 2 * alphaPlusVec δ₁ 1 =
        -(Complex.I * (√3 : ℂ)) := by
    simp only [alphaMinusVec_1, alphaMinusVec_2, alphaPlusVec_apply, star_mul, star_neg,
      star_star]
    calc
      -rhoConst δ₁ * star sigmaConst * star (rhoConst δ₁) -
          rhoConst δ₁ * (sigmaConst * -star (rhoConst δ₁))
          = (rhoConst δ₁ * star (rhoConst δ₁)) * (sigmaConst - star sigmaConst) := by ring
      _ = -(Complex.I * (√3 : ℂ)) := by
            rw [rhoConst_mul_star, one_mul, sigmaConst_sub_star]; ring
  have h20 :
      alphaMinusVec δ₁ 2 * alphaPlusVec δ₁ 0 - alphaMinusVec δ₁ 0 * alphaPlusVec δ₁ 2 =
        Complex.I * (√3 : ℂ) := by
    simp only [alphaMinusVec_0, alphaMinusVec_2, alphaPlusVec_apply, star_mul]
    calc
      rhoConst δ₁ * (star sigmaConst * star (rhoConst δ₁)) -
          rhoConst δ₁ * sigmaConst * star (rhoConst δ₁)
          = -(rhoConst δ₁ * star (rhoConst δ₁)) * (sigmaConst - star sigmaConst) := by ring
      _ = Complex.I * (√3 : ℂ) := by
            rw [rhoConst_mul_star, neg_one_mul, sigmaConst_sub_star]; ring
  have h01 :
      alphaMinusVec δ₁ 0 * alphaPlusVec δ₁ 1 - alphaMinusVec δ₁ 1 * alphaPlusVec δ₁ 0 =
        -(Complex.I * (√3 : ℂ)) := by
    simp only [alphaMinusVec_0, alphaMinusVec_1, alphaPlusVec_apply, star_mul, star_neg,
      star_star]
    calc
      rhoConst δ₁ * sigmaConst * (sigmaConst * -star (rhoConst δ₁)) -
          -rhoConst δ₁ * star sigmaConst * (star sigmaConst * star (rhoConst δ₁))
          = (rhoConst δ₁ * star (rhoConst δ₁)) * ((star sigmaConst) ^ 2 - sigmaConst ^ 2) := by
            ring
      _ = sigmaConst - star sigmaConst := by
            rw [rhoConst_mul_star, one_mul, sigmaConst_sq]
            have hstar2 : (star sigmaConst) ^ 2 = sigmaConst := by
              calc
                (star sigmaConst) ^ 2 = (sigmaConst ^ 2) ^ 2 := by rw [sigmaConst_sq]
                _ = sigmaConst * (sigmaConst ^ 2 * sigmaConst) := by ring
                _ = sigmaConst * (star sigmaConst * sigmaConst) := by rw [sigmaConst_sq]
                _ = sigmaConst := by rw [star_sigmaConst_mul, mul_one]
            rw [hstar2]
      _ = -(Complex.I * (√3 : ℂ)) := by rw [sigmaConst_sub_star]; ring
  have h02 :
      alphaMinusVec δ₁ 0 * alphaPlusVec δ₁ 2 - alphaMinusVec δ₁ 2 * alphaPlusVec δ₁ 0 =
        -(Complex.I * (√3 : ℂ)) := by
    calc
      alphaMinusVec δ₁ 0 * alphaPlusVec δ₁ 2 - alphaMinusVec δ₁ 2 * alphaPlusVec δ₁ 0
          = -(alphaMinusVec δ₁ 2 * alphaPlusVec δ₁ 0 - alphaMinusVec δ₁ 0 * alphaPlusVec δ₁ 2) := by
            ring
      _ = -(Complex.I * (√3 : ℂ)) := by rw [h20]
  rw [h01, h02, h12, h20, bOp_def]
  have hc1 :
      Complex.I * (θ : ℂ) * (-(Complex.I * (√3 : ℂ)) + -(Complex.I * (√3 : ℂ)) +
        -(Complex.I * (√3 : ℂ))) = (√3 : ℂ) * ((3 * θ : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hc0 : Complex.I * (B : ℂ) * -(Complex.I * (√3 : ℂ)) = (√3 : ℂ) * (B : ℂ) := by
    ring_nf; rw [Complex.I_sq]; ring
  have hc2 : Complex.I * (B : ℂ) * (Complex.I * (√3 : ℂ)) = -((√3 : ℂ) * (B : ℂ)) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [hc1, hc0, hc2]
  module

/-- Equation `(ab-commutator)` ($-$): $[\hat{b}, \hat{a}_-] = \sqrt{3} B \hat{a}_-$. -/
theorem comm_bOp_aMinusOp {θ B : ℝ} {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) :
    ⁅bOp x, aMinusOp δ₁ x⁆ = ((√3 * B : ℝ) : ℂ) • aMinusOp δ₁ x := by
  rw [bOp_eq_linearOpTransform δ₁ x, linearOpTransform_def, aMinusOp_def,
    bracket_linear_fin3 hcomm]
  simp only [ladderMatrix_row_2, betaVec_apply, betaVecReal_0, betaVecReal_1, betaVecReal_2,
    Complex.ofReal_one, Complex.ofReal_neg, alphaMinusVec_0, alphaMinusVec_1, alphaMinusVec_2]
  have htheta :
      (1 * (-rhoConst δ₁ * star sigmaConst) - -1 * (rhoConst δ₁ * sigmaConst)) +
          (1 * rhoConst δ₁ - 1 * (rhoConst δ₁ * sigmaConst)) +
          (-1 * rhoConst δ₁ - 1 * (-rhoConst δ₁ * star sigmaConst)) = 0 := by ring
  have h0 :
      Complex.I * (B : ℂ) * (-1 * rhoConst δ₁ - 1 * (-rhoConst δ₁ * star sigmaConst)) =
        ((√3 * B : ℝ) : ℂ) * (rhoConst δ₁ * sigmaConst) := by
    rw [star_sigmaConst_eq, sigmaConst_eq]
    push_cast
    ring_nf
    simp only [Complex.I_sq, ofReal_sqrt3_sq]
    ring
  have h1 :
      Complex.I * (B : ℂ) * (1 * (rhoConst δ₁ * sigmaConst) - 1 * rhoConst δ₁) =
        ((√3 * B : ℝ) : ℂ) * (-rhoConst δ₁ * star sigmaConst) := by
    rw [star_sigmaConst_eq, sigmaConst_eq]
    push_cast
    ring_nf
    simp only [Complex.I_sq, ofReal_sqrt3_sq]
    ring
  have h2 :
      Complex.I * (B : ℂ) *
          (1 * (-rhoConst δ₁ * star sigmaConst) - -1 * (rhoConst δ₁ * sigmaConst)) =
        ((√3 * B : ℝ) : ℂ) * rhoConst δ₁ := by
    rw [star_sigmaConst_eq, sigmaConst_eq]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [htheta, mul_zero, zero_smul, zero_add, h0, h1, h2, Fin.sum_univ_three]
  simp only [alphaMinusVec_0, alphaMinusVec_1, alphaMinusVec_2]
  module

/-- Equation `(ab-commutator)` ($+$): $[\hat{b}, \hat{a}_+] = -\sqrt{3} B \hat{a}_+$. -/
theorem comm_bOp_aPlusOp {θ B : ℝ} {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) :
    ⁅bOp x, aPlusOp δ₁ x⁆ = -((√3 * B : ℝ) : ℂ) • aPlusOp δ₁ x := by
  rw [bOp_eq_linearOpTransform δ₁ x, linearOpTransform_def, aPlusOp_def,
    bracket_linear_fin3 hcomm]
  simp only [ladderMatrix_row_2, betaVec_apply, betaVecReal_0, betaVecReal_1, betaVecReal_2,
    Complex.ofReal_one, Complex.ofReal_neg, alphaPlusVec_apply, alphaMinusVec_0,
    alphaMinusVec_1, alphaMinusVec_2, star_mul, star_neg, star_star]
  have htheta :
      (1 * (sigmaConst * -star (rhoConst δ₁)) - -1 * (star sigmaConst * star (rhoConst δ₁))) +
          (1 * star (rhoConst δ₁) - 1 * (star sigmaConst * star (rhoConst δ₁))) +
          (-1 * star (rhoConst δ₁) - 1 * (sigmaConst * -star (rhoConst δ₁))) = 0 := by ring
  have h0 :
      Complex.I * (B : ℂ) * (-1 * star (rhoConst δ₁) - 1 * (sigmaConst * -star (rhoConst δ₁))) =
        -((√3 * B : ℝ) : ℂ) * (star sigmaConst * star (rhoConst δ₁)) := by
    rw [star_sigmaConst_eq, sigmaConst_eq]
    push_cast
    ring_nf
    simp only [Complex.I_sq, ofReal_sqrt3_sq]
    ring
  have h1 :
      Complex.I * (B : ℂ) *
          (1 * (star sigmaConst * star (rhoConst δ₁)) - 1 * star (rhoConst δ₁)) =
        -((√3 * B : ℝ) : ℂ) * (sigmaConst * -star (rhoConst δ₁)) := by
    rw [star_sigmaConst_eq, sigmaConst_eq]
    push_cast
    ring_nf
    simp only [Complex.I_sq, ofReal_sqrt3_sq]
    ring
  have h2 :
      Complex.I * (B : ℂ) *
          (1 * (sigmaConst * -star (rhoConst δ₁)) - -1 * (star sigmaConst * star (rhoConst δ₁))) =
        -((√3 * B : ℝ) : ℂ) * star (rhoConst δ₁) := by
    rw [star_sigmaConst_eq, sigmaConst_eq]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [htheta, mul_zero, zero_smul, zero_add, h0, h1, h2, Fin.sum_univ_three]
  simp only [alphaMinusVec_0, alphaMinusVec_1, alphaMinusVec_2, star_mul, star_neg, star_star]
  module

/-- Repaired Equation `(aaa+commutator)` (source writes `\sqrt{3} B` instead of `\sqrt{3} B^2`):
$[\hat{a}_+ \hat{a}_-, \hat{a}_+] =
  \sqrt{3}(3\theta \cdot 1 + B \hat{b} + \sqrt{3} B^2 \cdot 1)\hat{a}_+$. -/
theorem comm_numberOp_aPlusOp {θ B : ℝ} {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) :
    ⁅aPlusOp δ₁ x * aMinusOp δ₁ x, aPlusOp δ₁ x⁆ =
      ((√3 : ℂ) • (((3 * θ : ℝ) : ℂ) • (1 : A) + (B : ℂ) • bOp x +
        ((√3 * B ^ 2 : ℝ) : ℂ) • (1 : A))) * aPlusOp δ₁ x := by
  have hself : ⁅aPlusOp δ₁ x, aPlusOp δ₁ x⁆ = 0 := by simp only [Ring.lie_def, sub_self]
  rw [bracket_mul_left', hself, zero_mul, add_zero, comm_aMinusOp_aPlusOp hcomm δ₁]
  have hba : aPlusOp δ₁ x * bOp x = (bOp x + ((√3 * B : ℝ) : ℂ) • (1 : A)) * aPlusOp δ₁ x := by
    have hb := comm_bOp_aPlusOp hcomm δ₁
    rw [Ring.lie_def] at hb
    calc
      aPlusOp δ₁ x * bOp x = bOp x * aPlusOp δ₁ x - (bOp x * aPlusOp δ₁ x - aPlusOp δ₁ x * bOp x) :=
        by abel
      _ = bOp x * aPlusOp δ₁ x - (-((√3 * B : ℝ) : ℂ) • aPlusOp δ₁ x) := by rw [hb]
      _ = (bOp x + ((√3 * B : ℝ) : ℂ) • (1 : A)) * aPlusOp δ₁ x := by
            rw [add_mul, Algebra.smul_mul_assoc, one_mul, neg_smul, sub_neg_eq_add]
  simp only [smul_add, mul_add, Algebra.mul_smul_comm, mul_one, hba]
  simp only [add_mul, Algebra.smul_mul_assoc, one_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  module

/-- Equation `(aaa-commutator)`:
$[\hat{a}_+ \hat{a}_-, \hat{a}_-] = -\sqrt{3}(3\theta \cdot 1 + B \hat{b}) \hat{a}_-$. -/
theorem comm_numberOp_aMinusOp {θ B : ℝ} {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) :
    ⁅aPlusOp δ₁ x * aMinusOp δ₁ x, aMinusOp δ₁ x⁆ =
      -((√3 : ℂ) • (((3 * θ : ℝ) : ℂ) • (1 : A) + (B : ℂ) • bOp x) * aMinusOp δ₁ x) := by
  have hself : ⁅aMinusOp δ₁ x, aMinusOp δ₁ x⁆ = 0 := by simp only [Ring.lie_def, sub_self]
  have hcomm' : ⁅aPlusOp δ₁ x, aMinusOp δ₁ x⁆ = -⁅aMinusOp δ₁ x, aPlusOp δ₁ x⁆ := by
    simp only [Ring.lie_def]; abel
  rw [bracket_mul_left', hself, mul_zero, zero_add, hcomm', comm_aMinusOp_aPlusOp hcomm δ₁,
    neg_mul]

/-- Algebraic quadratic identity
$3 \hat{L}^2 = \hat{a}_+ \hat{a}_- + \hat{a}_- \hat{a}_+ + \hat{b}^2$. -/
theorem three_mul_lengthSq3_eq {x : Fin 3 → A} (δ₁ : ℝ) :
    (3 : ℂ) • lengthSq3 x =
      aPlusOp δ₁ x * aMinusOp δ₁ x + aMinusOp δ₁ x * aPlusOp δ₁ x + bOp x * bOp x := by
  have hmul : ∀ u v : Fin 3 → ℂ,
      (∑ i : Fin 3, u i • x i) * (∑ j : Fin 3, v j • x j) =
        ∑ i : Fin 3, ∑ j : Fin 3, (u i * v j) • (x i * x j) := by
    intro u v
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have h1 :
      aPlusOp δ₁ x * aMinusOp δ₁ x + aMinusOp δ₁ x * aPlusOp δ₁ x + bOp x * bOp x =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (alphaPlusVec δ₁ i * alphaMinusVec δ₁ j + alphaMinusVec δ₁ i * alphaPlusVec δ₁ j +
            betaVec i * betaVec j) • (x i * x j) := by
    rw [aPlusOp_def, aMinusOp_def, bOp_eq_linearOpTransform δ₁ x, linearOpTransform_def]
    simp only [ladderMatrix_row_2, hmul, ← Finset.sum_add_distrib, ← add_smul]
  have hU := ladderMatrix_conjTranspose_mul δ₁
  have hentry : ∀ i j : Fin 3,
      alphaPlusVec δ₁ i * alphaMinusVec δ₁ j + alphaMinusVec δ₁ i * alphaPlusVec δ₁ j +
          betaVec i * betaVec j =
        if i = j then (3 : ℂ) else 0 := by
    intro i j
    have h := congrFun (congrFun hU i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_three, ladderMatrix_row_0, ladderMatrix_row_1, ladderMatrix_row_2,
      alphaPlusVec_apply, star_star, betaVec_apply] at h
    have hconj : star (betaVecReal i : ℂ) = (betaVecReal i : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [hconj] at h
    calc
      alphaPlusVec δ₁ i * alphaMinusVec δ₁ j + alphaMinusVec δ₁ i * alphaPlusVec δ₁ j +
          betaVec i * betaVec j
          = star (alphaMinusVec δ₁ i) * alphaMinusVec δ₁ j +
              alphaMinusVec δ₁ i * star (alphaMinusVec δ₁ j) +
              (betaVecReal i : ℂ) * (betaVecReal j : ℂ) := by
            simp only [alphaPlusVec_apply, betaVec_apply]
      _ = if i = j then 3 else 0 := by
            simpa only [mul_ite, mul_one, mul_zero] using h
  rw [h1]
  simp_rw [hentry]
  rw [lengthSq3_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Equation `(lensq-op1)`:
$\hat{L}^2 = \frac{1}{3}[2\hat{a}_+\hat{a}_- + \sqrt{3}(3\theta \cdot 1 + B\hat{b}) + \hat{b}^2]$.
-/
theorem lengthSq3_eq_ladder {θ B : ℝ} {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) :
    lengthSq3 x =
      (1 / 3 : ℂ) • ((2 : ℂ) • (aPlusOp δ₁ x * aMinusOp δ₁ x) +
        (√3 : ℂ) • (((3 * θ : ℝ) : ℂ) • (1 : A) + (B : ℂ) • bOp x) + bOp x * bOp x) := by
  have h3 := three_mul_lengthSq3_eq (x := x) δ₁
  have hcom := comm_aMinusOp_aPlusOp hcomm δ₁
  rw [Ring.lie_def] at hcom
  have hswap : aMinusOp δ₁ x * aPlusOp δ₁ x =
      aPlusOp δ₁ x * aMinusOp δ₁ x +
        (√3 : ℂ) • (((3 * θ : ℝ) : ℂ) • (1 : A) + (B : ℂ) • bOp x) := by
    calc
      aMinusOp δ₁ x * aPlusOp δ₁ x
          = aPlusOp δ₁ x * aMinusOp δ₁ x +
              (aMinusOp δ₁ x * aPlusOp δ₁ x - aPlusOp δ₁ x * aMinusOp δ₁ x) := by abel
      _ = aPlusOp δ₁ x * aMinusOp δ₁ x +
            (√3 : ℂ) • (((3 * θ : ℝ) : ℂ) • (1 : A) + (B : ℂ) • bOp x) := by rw [hcom]
  rw [hswap, ← add_assoc, ← two_smul ℂ (aPlusOp δ₁ x * aMinusOp δ₁ x)] at h3
  have hdiv := congrArg ((1 / 3 : ℂ) • ·) h3
  rwa [smul_smul, show (1 / 3 : ℂ) * (3 : ℂ) = 1 by norm_num, one_smul] at hdiv

/-- Unnumbered commutator after `(lensq-op1)`: $[\hat{L}^2, \hat{a}_+ \hat{a}_-] = 0$. -/
theorem comm_lengthSq3_numberOp {θ B : ℝ} {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) :
    ⁅lengthSq3 x, aPlusOp δ₁ x * aMinusOp δ₁ x⁆ = 0 := by
  have hm := comm_lengthSq3_aMinusOp hcomm δ₁
  have hp := comm_lengthSq3_aPlusOp hcomm δ₁
  rw [Ring.lie_def] at hm hp ⊢
  calc
    lengthSq3 x * (aPlusOp δ₁ x * aMinusOp δ₁ x) -
        aPlusOp δ₁ x * aMinusOp δ₁ x * lengthSq3 x
        = (lengthSq3 x * aPlusOp δ₁ x - aPlusOp δ₁ x * lengthSq3 x) * aMinusOp δ₁ x +
            aPlusOp δ₁ x * (lengthSq3 x * aMinusOp δ₁ x - aMinusOp δ₁ x * lengthSq3 x) := by
          noncomm_ring
    _ = (((2 * √3 * θ : ℝ) : ℂ) • aPlusOp δ₁ x) * aMinusOp δ₁ x +
          aPlusOp δ₁ x * (((-2 * √3 * θ : ℝ) : ℂ) • aMinusOp δ₁ x) := by rw [hp, hm]
    _ = (((2 * √3 * θ : ℝ) : ℂ) + ((-2 * √3 * θ : ℝ) : ℂ)) •
          (aPlusOp δ₁ x * aMinusOp δ₁ x) := by
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← add_smul]
    _ = 0 := by
          rw [← Complex.ofReal_add]
          simp

/-- Inverting $U$: expressing each coordinate $\hat{x}^i$ as a linear combination of
$\hat{a}_-$, $\hat{a}_+$, and $\hat{b}$. -/
theorem coord_eq_ladder_linear (x : Fin 3 → A) (δ₁ : ℝ) (i : Fin 3) :
    x i = (1 / 3 : ℂ) •
      (star (alphaMinusVec δ₁ i) • aMinusOp δ₁ x +
        star (alphaPlusVec δ₁ i) • aPlusOp δ₁ x +
        betaVec i • bOp x) := by
  rw [aMinusOp_def, aPlusOp_def, bOp_eq_linearOpTransform δ₁ x, linearOpTransform_def]
  simp only [ladderMatrix_row_2, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
  have hU := ladderMatrix_conjTranspose_mul δ₁
  have hentry : ∀ j : Fin 3,
      star (alphaMinusVec δ₁ i) * alphaMinusVec δ₁ j +
          star (alphaPlusVec δ₁ i) * alphaPlusVec δ₁ j +
          betaVec i * betaVec j =
        if i = j then (3 : ℂ) else 0 := by
    intro j
    have h := congrFun (congrFun hU i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_three, ladderMatrix_row_0, ladderMatrix_row_1, ladderMatrix_row_2,
      alphaPlusVec_apply, star_star, betaVec_apply] at h
    have hconj : star (betaVecReal i : ℂ) = (betaVecReal i : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [hconj] at h
    simpa only [alphaPlusVec_apply, star_star, betaVec_apply, add_assoc, mul_ite, mul_one,
      mul_zero] using h
  simp_rw [hentry]
  simp

end ThreeDimOperators

section ThreeDimStarOperators

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- For self-adjoint coordinates, $\hat{a}_-^* = \hat{a}_+$. -/
theorem star_aMinusOp {x : Fin 3 → A} (hx : ∀ i, IsSelfAdjoint (x i)) (δ₁ : ℝ) :
    star (aMinusOp δ₁ x) = aPlusOp δ₁ x := by
  rw [aMinusOp_def, aPlusOp_def, star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_smul, (hx i).star_eq, alphaPlusVec_apply]

/-- For self-adjoint coordinates, $\hat{a}_+^* = \hat{a}_-$. -/
theorem star_aPlusOp {x : Fin 3 → A} (hx : ∀ i, IsSelfAdjoint (x i)) (δ₁ : ℝ) :
    star (aPlusOp δ₁ x) = aMinusOp δ₁ x := by
  rw [← star_aMinusOp hx δ₁, star_star]

omit [Algebra ℂ A] [StarModule ℂ A] in
/-- For self-adjoint coordinates, $\hat{b}$ is self-adjoint. -/
theorem isSelfAdjoint_bOp {x : Fin 3 → A} (hx : ∀ i, IsSelfAdjoint (x i)) :
    IsSelfAdjoint (bOp x) := by
  rw [IsSelfAdjoint, bOp_def, star_add, star_sub, (hx 0).star_eq, (hx 1).star_eq, (hx 2).star_eq]

/-- For self-adjoint coordinates, $\hat{L}^2$ is self-adjoint. -/
theorem isSelfAdjoint_lengthSq3 {x : Fin 3 → A} (hx : ∀ i, IsSelfAdjoint (x i)) :
    IsSelfAdjoint (lengthSq3 x) :=
  isSelfAdjoint_lengthSqOp Matrix.isSymm_one hx

end ThreeDimStarOperators

end Papers.arxiv_2309_12663
