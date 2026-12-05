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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2309_12663.DegeneracyAndShift

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Bounded Self-Adjoint Hilbert-Space Realizations

Constructs explicit $(m + 1)$-dimensional bounded self-adjoint realizations of the 3D
position-dependent noncommutative coordinate algebra on `EuclideanSpace ℂ (Fin (m + 1))` for
all $m \in \mathbb{N}$, $B \ne 0$, $\theta \in \mathbb{R}$, and $\delta_1 \in \mathbb{R}$,
establishing joint non-vacuity of the operator hypotheses across Sections 2–5 and realizing the
degenerate multiplets $|8, 2, n\rangle$ and $|9, 3, 6\rangle$ explicitly.

## Main declarations

* `Papers.arxiv_2309_12663.has3DPositionDepCommutator_of_ladders`: converse algebraic bridge
  showing the ladder commutator relations imply `Has3DPositionDepCommutator θ B x`.
* `Papers.arxiv_2309_12663.spinCoeff`, `Papers.arxiv_2309_12663.spinBDiag`,
  `Papers.arxiv_2309_12663.spinAPlusMat`, `Papers.arxiv_2309_12663.spinAMinusMat`,
  `Papers.arxiv_2309_12663.spinBMat`, `Papers.arxiv_2309_12663.spinCoordMat`:
  explicit $(m + 1) \times (m + 1)$ Hermitian coordinate and ladder matrices.
* `Papers.arxiv_2309_12663.spinCoordCLM`: bounded self-adjoint coordinate operators on
  `EuclideanSpace ℂ (Fin (m + 1))`.
* `Papers.arxiv_2309_12663.isSelfAdjoint_spinCoordCLM`,
  `Papers.arxiv_2309_12663.has3DPositionDepCommutator_spinCoordCLM`,
  `Papers.arxiv_2309_12663.linearIndependent_spinCoordCLM`:
  self-adjointness, exact position-dependent commutation relations for all $m \in \mathbb{N}$,
  and $\mathbb{C}$-linear independence of $\{1, \hat{x}^1, \hat{x}^2, \hat{x}^3\}$ for $m \ge 1$.
* `Papers.arxiv_2309_12663.spinState`,
  `Papers.arxiv_2309_12663.spinCoordCLM_ladderChain`,
  `Papers.arxiv_2309_12663.spinCoordCLM_degeneracy_8_2_and_9_3`,
  `Papers.arxiv_2309_12663.spinCoordCLM_joint_nonvacuity`:
  orthonormal basis realization of arbitrary multiplets $|\tilde{n}, \bar{n}, n\rangle$,
  concrete witness of the common degeneracy between $|8, 2, 5\rangle$ and $|9, 3, 6\rangle$, and
  joint realization of all operator hypotheses.

## Source correspondence

* Realization of Eqs. `(commutator2)`, `(aa-commutator)`, `(ab-commutator)`,
  `(h1)`–`(len-sq-final)`, `(k-final)`, and Section 5 examples $|8, 2, n\rangle$ and
  $|9, 3, 6\rangle$ of `Quantization_of_length.tex`.

## Formalization Notes

None (uses the repaired ladder equations from `ThreeDimLadders`).
-/

public section

namespace Papers.arxiv_2309_12663

open scoped ComplexConjugate InnerProductSpace Matrix

section LadderToCoordinateBridge

variable {A : Type*} [Ring A] [Algebra ℂ A]

omit [Algebra ℂ A] in
private lemma bracket_add_left'' (a b c : A) : ⁅a + b, c⁆ = ⁅a, c⁆ + ⁅b, c⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]
  abel

omit [Algebra ℂ A] in
private lemma bracket_add_right'' (a b c : A) : ⁅a, b + c⁆ = ⁅a, b⁆ + ⁅a, c⁆ := by
  simp only [Ring.lie_def, mul_add, add_mul]
  abel

private lemma bracket_smul_left3 (c : ℂ) (a b : A) : ⁅c • a, b⁆ = c • ⁅a, b⁆ := by
  simp only [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

private lemma bracket_smul_right3 (c : ℂ) (a b : A) : ⁅a, c • b⁆ = c • ⁅a, b⁆ := by
  simp only [Ring.lie_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]

private lemma bracket_ladder_combo (am ap b : A) (u₁ u₂ u₃ v₁ v₂ v₃ : ℂ) :
    ⁅u₁ • am + u₂ • ap + u₃ • b, v₁ • am + v₂ • ap + v₃ • b⁆ =
      (u₁ * v₂ - u₂ * v₁) • ⁅am, ap⁆ +
      (u₃ * v₁ - u₁ * v₃) • ⁅b, am⁆ +
      (u₃ * v₂ - u₂ * v₃) • ⁅b, ap⁆ := by
  have hmm : ⁅am, am⁆ = 0 := by simp only [Ring.lie_def, sub_self]
  have hpp : ⁅ap, ap⁆ = 0 := by simp only [Ring.lie_def, sub_self]
  have hbb : ⁅b, b⁆ = 0 := by simp only [Ring.lie_def, sub_self]
  have hpm : ⁅ap, am⁆ = -⁅am, ap⁆ := by simp only [Ring.lie_def]; abel
  have hmb : ⁅am, b⁆ = -⁅b, am⁆ := by simp only [Ring.lie_def]; abel
  have hpb : ⁅ap, b⁆ = -⁅b, ap⁆ := by simp only [Ring.lie_def]; abel
  simp only [bracket_add_left'', bracket_add_right'', bracket_smul_left3, bracket_smul_right3,
    hmm, hpp, hbb, hpm, hmb, hpb, smul_zero, add_zero, zero_add]
  module

private lemma ofReal_sqrt3_sq' : ((√3 : ℂ) ^ 2) = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private lemma combo4_eq {x0 x1 x2 x3 : A} {a0 a1 a2 a3 b0 b1 b2 b3 : ℂ}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) :
    a0 • x0 + a1 • x1 + a2 • x2 + a3 • x3 = b0 • x0 + b1 • x1 + b2 • x2 + b3 • x3 := by
  rw [h0, h1, h2, h3]

private lemma complex_I_pow_three : Complex.I ^ 3 = -Complex.I := by
  calc
    Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
    _ = -1 * Complex.I := by rw [Complex.I_sq]
    _ = -Complex.I := by ring

private lemma ofReal_sqrt3_pow_three : ((√3 : ℂ) ^ 3) = 3 * (√3 : ℂ) := by
  calc
    (√3 : ℂ) ^ 3 = (√3 : ℂ) ^ 2 * (√3 : ℂ) := by ring
    _ = 3 * (√3 : ℂ) := by rw [ofReal_sqrt3_sq']

private lemma bracket_of_ladders_expanded {θ B : ℝ} {x : Fin 3 → A} (δ₁ : ℝ)
    (haa : ⁅aMinusOp δ₁ x, aPlusOp δ₁ x⁆ =
      (√3 : ℂ) • (((3 * θ : ℝ) : ℂ) • (1 : A) + (B : ℂ) • bOp x))
    (hbm : ⁅bOp x, aMinusOp δ₁ x⁆ = ((√3 * B : ℝ) : ℂ) • aMinusOp δ₁ x)
    (hbp : ⁅bOp x, aPlusOp δ₁ x⁆ = -((√3 * B : ℝ) : ℂ) • aPlusOp δ₁ x) (i j : Fin 3) :
    ⁅x i, x j⁆ =
      ((1 / 9 : ℂ) * (star (alphaMinusVec δ₁ i) * star (alphaPlusVec δ₁ j) -
        star (alphaPlusVec δ₁ i) * star (alphaMinusVec δ₁ j)) *
        (√3 : ℂ) * ((3 * θ : ℝ) : ℂ)) • (1 : A) +
      ((1 / 9 : ℂ) * ((star (alphaMinusVec δ₁ i) * star (alphaPlusVec δ₁ j) -
        star (alphaPlusVec δ₁ i) * star (alphaMinusVec δ₁ j)) * (√3 : ℂ) * (B : ℂ) +
        (betaVec i * star (alphaMinusVec δ₁ j) - star (alphaMinusVec δ₁ i) * betaVec j) *
          ((√3 * B : ℝ) : ℂ) * alphaMinusVec δ₁ 0 -
        (betaVec i * star (alphaPlusVec δ₁ j) - star (alphaPlusVec δ₁ i) * betaVec j) *
          ((√3 * B : ℝ) : ℂ) * alphaPlusVec δ₁ 0)) • x 0 +
      ((1 / 9 : ℂ) * (-(star (alphaMinusVec δ₁ i) * star (alphaPlusVec δ₁ j) -
        star (alphaPlusVec δ₁ i) * star (alphaMinusVec δ₁ j)) * (√3 : ℂ) * (B : ℂ) +
        (betaVec i * star (alphaMinusVec δ₁ j) - star (alphaMinusVec δ₁ i) * betaVec j) *
          ((√3 * B : ℝ) : ℂ) * alphaMinusVec δ₁ 1 -
        (betaVec i * star (alphaPlusVec δ₁ j) - star (alphaPlusVec δ₁ i) * betaVec j) *
          ((√3 * B : ℝ) : ℂ) * alphaPlusVec δ₁ 1)) • x 1 +
      ((1 / 9 : ℂ) * ((star (alphaMinusVec δ₁ i) * star (alphaPlusVec δ₁ j) -
        star (alphaPlusVec δ₁ i) * star (alphaMinusVec δ₁ j)) * (√3 : ℂ) * (B : ℂ) +
        (betaVec i * star (alphaMinusVec δ₁ j) - star (alphaMinusVec δ₁ i) * betaVec j) *
          ((√3 * B : ℝ) : ℂ) * alphaMinusVec δ₁ 2 -
        (betaVec i * star (alphaPlusVec δ₁ j) - star (alphaPlusVec δ₁ i) * betaVec j) *
          ((√3 * B : ℝ) : ℂ) * alphaPlusVec δ₁ 2)) • x 2 := by
  conv_lhs =>
    rw [coord_eq_ladder_linear x δ₁ i, coord_eq_ladder_linear x δ₁ j, bracket_smul_left3,
      bracket_smul_right3, bracket_ladder_combo, haa, hbm, hbp, aMinusOp_def, aPlusOp_def,
      bOp_def, Fin.sum_univ_three, Fin.sum_univ_three]
  module

private lemma bracket_01_of_ladders {θ B : ℝ} {x : Fin 3 → A} (δ₁ : ℝ)
    (haa : ⁅aMinusOp δ₁ x, aPlusOp δ₁ x⁆ =
      (√3 : ℂ) • (((3 * θ : ℝ) : ℂ) • (1 : A) + (B : ℂ) • bOp x))
    (hbm : ⁅bOp x, aMinusOp δ₁ x⁆ = ((√3 * B : ℝ) : ℂ) • aMinusOp δ₁ x)
    (hbp : ⁅bOp x, aPlusOp δ₁ x⁆ = -((√3 * B : ℝ) : ℂ) • aPlusOp δ₁ x) :
    ⁅x 0, x 1⁆ = (Complex.I * (θ : ℂ)) • (1 : A) + (Complex.I * (B : ℂ)) • x 2 := by
  rw [bracket_of_ladders_expanded δ₁ haa hbm hbp 0 1]
  simp only [alphaPlusVec_apply, alphaMinusVec_0, alphaMinusVec_1, alphaMinusVec_2,
    betaVec_apply, betaVecReal_0, betaVecReal_1, star_mul, star_neg, star_star,
    Complex.ofReal_one, Complex.ofReal_neg]
  rw [show (Complex.I * (θ : ℂ)) • (1 : A) + (Complex.I * (B : ℂ)) • x 2 =
    (Complex.I * (θ : ℂ)) • (1 : A) + (0 : ℂ) • x 0 + (0 : ℂ) • x 1 +
      (Complex.I * (B : ℂ)) • x 2 by simp]
  apply combo4_eq
  · rw [star_sigmaConst_eq, sigmaConst_eq, star_rhoConst_eq, rhoConst_eq]
    push_cast
    ring_nf
    simp only [complex_I_pow_three, ofReal_sqrt3_sq', Complex.sin_sq]
    ring
  · rw [star_sigmaConst_eq, sigmaConst_eq, star_rhoConst_eq, rhoConst_eq]
    push_cast
    ring_nf
  · rw [star_sigmaConst_eq, sigmaConst_eq, star_rhoConst_eq, rhoConst_eq]
    push_cast
    ring_nf
  · rw [star_sigmaConst_eq, sigmaConst_eq, star_rhoConst_eq, rhoConst_eq]
    push_cast
    ring_nf
    simp only [complex_I_pow_three, ofReal_sqrt3_sq', Complex.sin_sq]
    ring

private lemma bracket_02_of_ladders {θ B : ℝ} {x : Fin 3 → A} (δ₁ : ℝ)
    (haa : ⁅aMinusOp δ₁ x, aPlusOp δ₁ x⁆ =
      (√3 : ℂ) • (((3 * θ : ℝ) : ℂ) • (1 : A) + (B : ℂ) • bOp x))
    (hbm : ⁅bOp x, aMinusOp δ₁ x⁆ = ((√3 * B : ℝ) : ℂ) • aMinusOp δ₁ x)
    (hbp : ⁅bOp x, aPlusOp δ₁ x⁆ = -((√3 * B : ℝ) : ℂ) • aPlusOp δ₁ x) :
    ⁅x 0, x 2⁆ = (Complex.I * (θ : ℂ)) • (1 : A) - (Complex.I * (B : ℂ)) • x 1 := by
  rw [bracket_of_ladders_expanded δ₁ haa hbm hbp 0 2]
  simp only [alphaPlusVec_apply, alphaMinusVec_0, alphaMinusVec_1, alphaMinusVec_2,
    betaVec_apply, betaVecReal_0, betaVecReal_2, star_mul, star_neg, star_star,
    Complex.ofReal_one]
  rw [show (Complex.I * (θ : ℂ)) • (1 : A) - (Complex.I * (B : ℂ)) • x 1 =
    (Complex.I * (θ : ℂ)) • (1 : A) + (0 : ℂ) • x 0 + (-(Complex.I * (B : ℂ))) • x 1 +
      (0 : ℂ) • x 2 by simp [sub_eq_add_neg]]
  apply combo4_eq
  · rw [star_sigmaConst_eq, sigmaConst_eq, star_rhoConst_eq, rhoConst_eq]
    push_cast
    ring_nf
    simp only [complex_I_pow_three, ofReal_sqrt3_sq', Complex.sin_sq]
    ring
  · rw [star_sigmaConst_eq, sigmaConst_eq, star_rhoConst_eq, rhoConst_eq]
    push_cast
    ring_nf
  · rw [star_sigmaConst_eq, sigmaConst_eq, star_rhoConst_eq, rhoConst_eq]
    push_cast
    ring_nf
    simp only [complex_I_pow_three, ofReal_sqrt3_sq', Complex.sin_sq]
    ring
  · rw [star_sigmaConst_eq, sigmaConst_eq, star_rhoConst_eq, rhoConst_eq]
    push_cast
    ring_nf

private lemma bracket_12_of_ladders {θ B : ℝ} {x : Fin 3 → A} (δ₁ : ℝ)
    (haa : ⁅aMinusOp δ₁ x, aPlusOp δ₁ x⁆ =
      (√3 : ℂ) • (((3 * θ : ℝ) : ℂ) • (1 : A) + (B : ℂ) • bOp x))
    (hbm : ⁅bOp x, aMinusOp δ₁ x⁆ = ((√3 * B : ℝ) : ℂ) • aMinusOp δ₁ x)
    (hbp : ⁅bOp x, aPlusOp δ₁ x⁆ = -((√3 * B : ℝ) : ℂ) • aPlusOp δ₁ x) :
    ⁅x 1, x 2⁆ = (Complex.I * (θ : ℂ)) • (1 : A) + (Complex.I * (B : ℂ)) • x 0 := by
  rw [bracket_of_ladders_expanded δ₁ haa hbm hbp 1 2]
  simp only [alphaPlusVec_apply, alphaMinusVec_0, alphaMinusVec_1, alphaMinusVec_2,
    betaVec_apply, betaVecReal_1, betaVecReal_2, star_mul, star_neg, star_star,
    Complex.ofReal_one, Complex.ofReal_neg]
  rw [show (Complex.I * (θ : ℂ)) • (1 : A) + (Complex.I * (B : ℂ)) • x 0 =
    (Complex.I * (θ : ℂ)) • (1 : A) + (Complex.I * (B : ℂ)) • x 0 + (0 : ℂ) • x 1 +
      (0 : ℂ) • x 2 by simp]
  apply combo4_eq
  · rw [star_sigmaConst_eq, sigmaConst_eq, star_rhoConst_eq, rhoConst_eq]
    push_cast
    ring_nf
    simp only [complex_I_pow_three, ofReal_sqrt3_sq', Complex.sin_sq]
    ring
  · rw [star_sigmaConst_eq, sigmaConst_eq, star_rhoConst_eq, rhoConst_eq]
    push_cast
    ring_nf
    simp only [complex_I_pow_three, ofReal_sqrt3_sq', Complex.sin_sq]
    ring
  · rw [star_sigmaConst_eq, sigmaConst_eq, star_rhoConst_eq, rhoConst_eq]
    push_cast
    ring_nf
  · rw [star_sigmaConst_eq, sigmaConst_eq, star_rhoConst_eq, rhoConst_eq]
    push_cast
    ring_nf

private lemma fin3_cases'' {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) :
    P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Converse algebraic bridge: if `x : Fin 3 → A` satisfies the 3D ladder commutator algebra
`(aa-commutator)` and `(ab-commutator)` for some phase `δ₁ : ℝ`, then `x` satisfies
`Has3DPositionDepCommutator θ B x`. -/
theorem has3DPositionDepCommutator_of_ladders {θ B : ℝ} {x : Fin 3 → A} (δ₁ : ℝ)
    (haa : ⁅aMinusOp δ₁ x, aPlusOp δ₁ x⁆ =
      (√3 : ℂ) • (((3 * θ : ℝ) : ℂ) • (1 : A) + (B : ℂ) • bOp x))
    (hbm : ⁅bOp x, aMinusOp δ₁ x⁆ = ((√3 * B : ℝ) : ℂ) • aMinusOp δ₁ x)
    (hbp : ⁅bOp x, aPlusOp δ₁ x⁆ = -((√3 * B : ℝ) : ℂ) • aPlusOp δ₁ x) :
    Has3DPositionDepCommutator θ B x := by
  rw [has3DPositionDepCommutator_def]
  have hc01 := bracket_01_of_ladders δ₁ haa hbm hbp
  have hc02 := bracket_02_of_ladders δ₁ haa hbm hbp
  have hc12 := bracket_12_of_ladders δ₁ haa hbm hbp
  have hskew : ∀ a b : A, ⁅a, b⁆ = -⁅b, a⁆ := fun a b ↦ by simp only [Ring.lie_def]; abel
  have hself : ∀ a : A, ⁅a, a⁆ = 0 := fun a ↦ by simp only [Ring.lie_def, sub_self]
  intro i j
  revert i j
  refine fin3_cases'' (fin3_cases'' ?_ ?_ ?_) (fin3_cases'' ?_ ?_ ?_) (fin3_cases'' ?_ ?_ ?_)
  · rw [hself, thetaMatrix3_apply_diag, Fin.sum_univ_three]
    simp
  · rw [hc01, thetaMatrix3_apply_01, Fin.sum_univ_three]
    simp [Matrix.leviCivita3_def, -Complex.coe_smul, smul_smul, smul_add]
  · rw [hc02, thetaMatrix3_apply_02, Fin.sum_univ_three]
    simp [Matrix.leviCivita3_def, -Complex.coe_smul, smul_smul, smul_add, sub_eq_add_neg]
  · rw [hskew (x 1), hc01, thetaMatrix3_apply_10, Fin.sum_univ_three]
    simp [Matrix.leviCivita3_def, -Complex.coe_smul, smul_smul, smul_add]
    module
  · rw [hself, thetaMatrix3_apply_diag, Fin.sum_univ_three]
    simp
  · rw [hc12, thetaMatrix3_apply_12, Fin.sum_univ_three]
    simp [Matrix.leviCivita3_def, -Complex.coe_smul, smul_smul, smul_add]
  · rw [hskew (x 2), hc02, thetaMatrix3_apply_20, Fin.sum_univ_three]
    simp [Matrix.leviCivita3_def, -Complex.coe_smul, smul_smul, smul_add, sub_eq_add_neg]
    module
  · rw [hskew (x 2), hc12, thetaMatrix3_apply_21, Fin.sum_univ_three]
    simp [Matrix.leviCivita3_def, -Complex.coe_smul, smul_smul, smul_add]
    module
  · rw [hself, thetaMatrix3_apply_diag, Fin.sum_univ_three]
    simp

end LadderToCoordinateBridge

section SpinMatrices

/-- Ladder norm coefficient $c_k = \sqrt{\frac{3}{2} B^2 k (m + 1 - k)}$ for the
$(m + 1)$-dimensional realization. -/
noncomputable def spinCoeff (m : ℕ) (B : ℝ) (k : ℕ) : ℝ :=
  √((3 / 2 : ℝ) * B ^ 2 * (k : ℝ) * ((m + 1 - k : ℕ) : ℝ))

lemma spinCoeff_def (m : ℕ) (B : ℝ) (k : ℕ) :
    spinCoeff m B k = √((3 / 2 : ℝ) * B ^ 2 * (k : ℝ) * ((m + 1 - k : ℕ) : ℝ)) := by
  unfold spinCoeff; rfl

@[simp]
lemma spinCoeff_zero (m : ℕ) (B : ℝ) : spinCoeff m B 0 = 0 := by
  simp [spinCoeff_def]

lemma spinCoeff_of_le {m k : ℕ} (B : ℝ) (hk : m + 1 ≤ k) : spinCoeff m B k = 0 := by
  rw [spinCoeff_def, Nat.sub_eq_zero_of_le hk]
  simp

lemma spinCoeff_sq (m : ℕ) (B : ℝ) (k : ℕ) :
    spinCoeff m B k ^ 2 = (3 / 2 : ℝ) * B ^ 2 * (k : ℝ) * ((m + 1 - k : ℕ) : ℝ) := by
  rw [spinCoeff_def]
  exact Real.sq_sqrt (by positivity)

lemma spinCoeff_ne_zero {m k : ℕ} {B : ℝ} (hB : B ≠ 0) (hk1 : 1 ≤ k) (hk2 : k ≤ m) :
    spinCoeff m B k ≠ 0 := by
  rw [spinCoeff_def, ne_eq, Real.sqrt_eq_zero (by positivity)]
  have h1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h2 : (0 : ℝ) < ((m + 1 - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1 - k)
  positivity

/-- Diagonal $\hat{b}$-eigenvalue $(\frac{m}{2} - k)\sqrt{3} B - \frac{3\theta}{B}$ on basis
index `k`. -/
noncomputable def spinBDiag (m : ℕ) (θ B : ℝ) (k : ℕ) : ℝ :=
  ((m : ℝ) / 2 - (k : ℝ)) * √3 * B - 3 * θ / B

lemma spinBDiag_def (m : ℕ) (θ B : ℝ) (k : ℕ) :
    spinBDiag m θ B k = ((m : ℝ) / 2 - (k : ℝ)) * √3 * B - 3 * θ / B := by
  unfold spinBDiag; rfl

lemma spinBDiag_sub_succ (m : ℕ) (θ B : ℝ) (k : ℕ) :
    spinBDiag m θ B k - spinBDiag m θ B (k + 1) = √3 * B := by
  rw [spinBDiag_def, spinBDiag_def]
  push_cast
  ring

/-- Explicit $(m + 1) \times (m + 1)$ raising matrix $\hat{a}_+$. -/
noncomputable def spinAPlusMat (m : ℕ) (B : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) + 1 then (spinCoeff m B i : ℂ) else 0

lemma spinAPlusMat_def (m : ℕ) (B : ℝ) :
    spinAPlusMat m B =
      Matrix.of fun (i j : Fin (m + 1)) ↦
        if (i : ℕ) = (j : ℕ) + 1 then (spinCoeff m B i : ℂ) else 0 := by
  unfold spinAPlusMat; rfl

@[simp]
lemma spinAPlusMat_apply (m : ℕ) (B : ℝ) (i j : Fin (m + 1)) :
    spinAPlusMat m B i j = if (i : ℕ) = (j : ℕ) + 1 then (spinCoeff m B i : ℂ) else 0 := by
  rw [spinAPlusMat_def]; rfl

/-- Explicit $(m + 1) \times (m + 1)$ lowering matrix $\hat{a}_- = (\hat{a}_+)^\dagger$. -/
noncomputable def spinAMinusMat (m : ℕ) (B : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  (spinAPlusMat m B)ᴴ

lemma spinAMinusMat_def (m : ℕ) (B : ℝ) : spinAMinusMat m B = (spinAPlusMat m B)ᴴ := by
  unfold spinAMinusMat; rfl

@[simp]
lemma spinAMinusMat_apply (m : ℕ) (B : ℝ) (i j : Fin (m + 1)) :
    spinAMinusMat m B i j = if (j : ℕ) = (i : ℕ) + 1 then (spinCoeff m B j : ℂ) else 0 := by
  rw [spinAMinusMat_def, Matrix.conjTranspose_apply, spinAPlusMat_apply]
  split_ifs <;> simp

/-- Explicit $(m + 1) \times (m + 1)$ diagonal matrix $\hat{b}$. -/
noncomputable def spinBMat (m : ℕ) (θ B : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.diagonal fun k : Fin (m + 1) ↦ (spinBDiag m θ B k : ℂ)

lemma spinBMat_def (m : ℕ) (θ B : ℝ) :
    spinBMat m θ B = Matrix.diagonal fun k : Fin (m + 1) ↦ (spinBDiag m θ B k : ℂ) := by
  unfold spinBMat; rfl

theorem spinBMat_isHermitian (m : ℕ) (θ B : ℝ) : (spinBMat m θ B).IsHermitian := by
  rw [spinBMat_def]
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Matrix commutator $[\hat{b}, \hat{a}_+] = -\sqrt{3} B \hat{a}_+$. -/
theorem comm_spinBMat_spinAPlusMat (m : ℕ) (θ B : ℝ) :
    ⁅spinBMat m θ B, spinAPlusMat m B⁆ = -((√3 * B : ℝ) : ℂ) • spinAPlusMat m B := by
  ext i j
  rw [Ring.lie_def, Matrix.sub_apply, spinBMat_def, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul, spinAPlusMat_apply]
  split_ifs with h
  · have hdiff : (spinBDiag m θ B i : ℂ) - (spinBDiag m θ B j : ℂ) = -((√3 * B : ℝ) : ℂ) := by
      have hr : spinBDiag m θ B j - spinBDiag m θ B i = √3 * B := by
        rw [h]; exact spinBDiag_sub_succ m θ B j
      exact_mod_cast (by linarith : spinBDiag m θ B i - spinBDiag m θ B j = -(√3 * B))
    calc
      (spinBDiag m θ B i : ℂ) * (spinCoeff m B i : ℂ) -
          (spinCoeff m B i : ℂ) * (spinBDiag m θ B j : ℂ)
          = ((spinBDiag m θ B i : ℂ) - (spinBDiag m θ B j : ℂ)) * (spinCoeff m B i : ℂ) := by
            ring
      _ = -((√3 * B : ℝ) : ℂ) * (spinCoeff m B i : ℂ) := by rw [hdiff]
  · simp

/-- Matrix commutator $[\hat{b}, \hat{a}_-] = \sqrt{3} B \hat{a}_-$. -/
theorem comm_spinBMat_spinAMinusMat (m : ℕ) (θ B : ℝ) :
    ⁅spinBMat m θ B, spinAMinusMat m B⁆ = ((√3 * B : ℝ) : ℂ) • spinAMinusMat m B := by
  ext i j
  rw [Ring.lie_def, Matrix.sub_apply, spinBMat_def, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul, spinAMinusMat_apply]
  split_ifs with h
  · have hdiff : (spinBDiag m θ B i : ℂ) - (spinBDiag m θ B j : ℂ) = ((√3 * B : ℝ) : ℂ) := by
      have hr : spinBDiag m θ B i - spinBDiag m θ B j = √3 * B := by
        rw [h]; exact spinBDiag_sub_succ m θ B i
      exact_mod_cast hr
    calc
      (spinBDiag m θ B i : ℂ) * (spinCoeff m B j : ℂ) -
          (spinCoeff m B j : ℂ) * (spinBDiag m θ B j : ℂ)
          = ((spinBDiag m θ B i : ℂ) - (spinBDiag m θ B j : ℂ)) * (spinCoeff m B j : ℂ) := by
            ring
      _ = ((√3 * B : ℝ) : ℂ) * (spinCoeff m B j : ℂ) := by rw [hdiff]
  · simp

private lemma spinAMinusMat_mul_spinAPlusMat_apply (m : ℕ) (B : ℝ) (i j : Fin (m + 1)) :
    (spinAMinusMat m B * spinAPlusMat m B) i j =
      if i = j then ((spinCoeff m B ((i : ℕ) + 1) ^ 2 : ℝ) : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hij
  · subst hij
    by_cases hlt : (i : ℕ) + 1 < m + 1
    · let k₀ : Fin (m + 1) := ⟨(i : ℕ) + 1, hlt⟩
      rw [Finset.sum_eq_single k₀]
      · simp [k₀, sq]
      · intro k _ hk
        have hne : (k : ℕ) ≠ (i : ℕ) + 1 := fun heq ↦ hk (Fin.ext heq)
        simp [hne]
      · intro hk; exact absurd (Finset.mem_univ k₀) hk
    · have him : (i : ℕ) = m := by omega
      have hsum0 : ∑ k : Fin (m + 1), spinAMinusMat m B i k * spinAPlusMat m B k i = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : (k : ℕ) ≠ (i : ℕ) + 1 := by omega
        simp [hne]
      rw [hsum0, him, spinCoeff_of_le B le_rfl]
      simp
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : ¬ ((k : ℕ) = (i : ℕ) + 1 ∧ (k : ℕ) = (j : ℕ) + 1) := by
      rintro ⟨h1, h2⟩
      exact hij (Fin.ext (by omega))
    simp only [spinAMinusMat_apply, spinAPlusMat_apply]
    split_ifs with h1 h2
    · exact absurd ⟨h1, h2⟩ hne
    · simp
    · simp
    · simp

private lemma spinAPlusMat_mul_spinAMinusMat_apply (m : ℕ) (B : ℝ) (i j : Fin (m + 1)) :
    (spinAPlusMat m B * spinAMinusMat m B) i j =
      if i = j then ((spinCoeff m B i ^ 2 : ℝ) : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hij
  · subst hij
    by_cases hpos : 0 < (i : ℕ)
    · let k₀ : Fin (m + 1) := ⟨(i : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · have hsucc : (i : ℕ) = (k₀ : ℕ) + 1 := by simp [k₀]; omega
        simp [hsucc, sq]
      · intro k _ hk
        have hne : (i : ℕ) ≠ (k : ℕ) + 1 := fun heq ↦ hk (Fin.ext (by simp [k₀]; omega))
        simp [hne]
      · intro hk; exact absurd (Finset.mem_univ k₀) hk
    · have hi0 : (i : ℕ) = 0 := by omega
      have hsum0 : ∑ k : Fin (m + 1), spinAPlusMat m B i k * spinAMinusMat m B k i = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : (i : ℕ) ≠ (k : ℕ) + 1 := by omega
        simp [hne]
      rw [hsum0, hi0, spinCoeff_zero]
      simp
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : ¬ ((i : ℕ) = (k : ℕ) + 1 ∧ (j : ℕ) = (k : ℕ) + 1) := by
      rintro ⟨h1, h2⟩
      exact hij (Fin.ext (by omega))
    simp only [spinAPlusMat_apply, spinAMinusMat_apply]
    split_ifs with h1 h2
    · exact absurd ⟨h1, h2⟩ hne
    · simp
    · simp
    · simp

/-- Matrix commutator $[\hat{a}_-, \hat{a}_+] = \sqrt{3}(3\theta \cdot 1 + B \hat{b})$
for all $m \in \mathbb{N}$, $\theta \in \mathbb{R}$, and $B \ne 0$. -/
theorem comm_spinAMinusMat_spinAPlusMat (m : ℕ) (θ : ℝ) {B : ℝ} (hB : B ≠ 0) :
    ⁅spinAMinusMat m B, spinAPlusMat m B⁆ =
      (√3 : ℂ) • (((3 * θ : ℝ) : ℂ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) +
        (B : ℂ) • spinBMat m θ B) := by
  ext i j
  rw [Ring.lie_def, Matrix.sub_apply, spinAMinusMat_mul_spinAPlusMat_apply,
    spinAPlusMat_mul_spinAMinusMat_apply, spinBMat_def, Matrix.smul_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  split_ifs with hij
  · subst hij
    have hr :
        spinCoeff m B ((i : ℕ) + 1) ^ 2 - spinCoeff m B i ^ 2 =
          √3 * (3 * θ + B * spinBDiag m θ B i) := by
      rw [spinCoeff_sq, spinCoeff_sq, spinBDiag_def]
      have hm1 : ((m + 1 - ((i : ℕ) + 1) : ℕ) : ℝ) = (m : ℝ) - (i : ℝ) := by
        have : m + 1 - ((i : ℕ) + 1) = m - (i : ℕ) := by omega
        rw [this, Nat.cast_sub (Nat.lt_succ_iff.mp i.isLt)]
      have hm0 : ((m + 1 - (i : ℕ) : ℕ) : ℝ) = (m : ℝ) + 1 - (i : ℝ) := by
        rw [Nat.cast_sub (Nat.le_of_lt i.isLt)]
        push_cast
        ring
      rw [hm1, hm0]
      have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
      push_cast
      field_simp
      ring_nf
      rw [h3]
      ring
    have hc :
        ((√3 * (3 * θ + B * spinBDiag m θ B i) : ℝ) : ℂ) =
          (√3 : ℂ) * (((3 * θ : ℝ) : ℂ) * 1 + (B : ℂ) * (spinBDiag m θ B i : ℂ)) := by
      push_cast
      ring
    rw [← Complex.ofReal_sub, ← hc]
    exact congrArg Complex.ofReal hr
  · simp

/-- Explicit $(m + 1) \times (m + 1)$ Hermitian coordinate matrices $\hat{x}^i$ obtained by
inverting the 3D ladder matrix $U$. -/
noncomputable def spinCoordMat (m : ℕ) (θ B δ₁ : ℝ) :
    Fin 3 → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  fun i ↦ (1 / 3 : ℂ) •
    (star (alphaMinusVec δ₁ i) • spinAMinusMat m B +
      star (alphaPlusVec δ₁ i) • spinAPlusMat m B +
      betaVec i • spinBMat m θ B)

lemma spinCoordMat_def (m : ℕ) (θ B δ₁ : ℝ) (i : Fin 3) :
    spinCoordMat m θ B δ₁ i =
      (1 / 3 : ℂ) •
        (star (alphaMinusVec δ₁ i) • spinAMinusMat m B +
          star (alphaPlusVec δ₁ i) • spinAPlusMat m B +
          betaVec i • spinBMat m θ B) := by
  unfold spinCoordMat; rfl

theorem spinCoordMat_isHermitian (m : ℕ) (θ B δ₁ : ℝ) (i : Fin 3) :
    (spinCoordMat m θ B δ₁ i).IsHermitian := by
  rw [Matrix.IsHermitian, spinCoordMat_def, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul]
  have ham : (spinAMinusMat m B)ᴴ = spinAPlusMat m B := by
    rw [spinAMinusMat_def, Matrix.conjTranspose_conjTranspose]
  have hap : (spinAPlusMat m B)ᴴ = spinAMinusMat m B := by
    rw [spinAMinusMat_def]
  have hb : (spinBMat m θ B)ᴴ = spinBMat m θ B := (spinBMat_isHermitian m θ B).eq
  have h13 : star (1 / 3 : ℂ) = (1 / 3 : ℂ) := by norm_num
  have hcm : star (star (alphaMinusVec δ₁ i)) = star (alphaPlusVec δ₁ i) := by
    rw [alphaPlusVec_apply, star_star]
  have hcp : star (star (alphaPlusVec δ₁ i)) = star (alphaMinusVec δ₁ i) := by
    rw [alphaPlusVec_apply, star_star]
  have hcb : star (betaVec i) = betaVec i := by
    rw [betaVec_apply, Complex.star_def, Complex.conj_ofReal]
  rw [ham, hap, hb, h13, hcm, hcp, hcb]
  congr 1
  abel

private lemma ladderMatrix_row_dot_star (δ₁ : ℝ) :
    ((∑ i : Fin 3, alphaMinusVec δ₁ i * star (alphaMinusVec δ₁ i)) = 3 ∧
      (∑ i : Fin 3, alphaMinusVec δ₁ i * star (alphaPlusVec δ₁ i)) = 0 ∧
      (∑ i : Fin 3, alphaMinusVec δ₁ i * betaVec i) = 0) ∧
    ((∑ i : Fin 3, alphaPlusVec δ₁ i * star (alphaMinusVec δ₁ i)) = 0 ∧
      (∑ i : Fin 3, alphaPlusVec δ₁ i * star (alphaPlusVec δ₁ i)) = 3 ∧
      (∑ i : Fin 3, alphaPlusVec δ₁ i * betaVec i) = 0) ∧
    ((∑ i : Fin 3, betaVec i * star (alphaMinusVec δ₁ i)) = 0 ∧
      (∑ i : Fin 3, betaVec i * star (alphaPlusVec δ₁ i)) = 0 ∧
      (∑ i : Fin 3, betaVec i * betaVec i) = 3) := by
  have hU := ladderMatrix_mul_conjTranspose δ₁
  have hentry : ∀ r s : Fin 3,
      ∑ i : Fin 3, ladderMatrix δ₁ r i * star (ladderMatrix δ₁ s i) =
        if r = s then (3 : ℂ) else 0 := by
    intro r s
    have h := congrFun (congrFun hU r) s
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] using h
  have h00 := hentry 0 0
  have h01 := hentry 0 1
  have h02 := hentry 0 2
  have h10 := hentry 1 0
  have h11 := hentry 1 1
  have h12 := hentry 1 2
  have h20 := hentry 2 0
  have h21 := hentry 2 1
  have h22 := hentry 2 2
  have hcb : ∀ i : Fin 3, star (betaVec i) = betaVec i := fun i ↦ by
    rw [betaVec_apply, Complex.star_def, Complex.conj_ofReal]
  simp only [ladderMatrix_row_0, ladderMatrix_row_1, ladderMatrix_row_2, hcb, ↓reduceIte,
    Fin.reduceEq] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  exact ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩⟩

@[simp]
lemma aMinusOp_spinCoordMat (m : ℕ) (θ B δ₁ : ℝ) :
    aMinusOp δ₁ (spinCoordMat m θ B δ₁) = spinAMinusMat m B := by
  rw [aMinusOp_def]
  simp_rw [spinCoordMat_def, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
  have hd := (ladderMatrix_row_dot_star δ₁).1
  have h1 : (∑ i : Fin 3, alphaMinusVec δ₁ i * ((1 / 3 : ℂ) * star (alphaMinusVec δ₁ i))) = 1 := by
    calc
      ∑ i : Fin 3, alphaMinusVec δ₁ i * ((1 / 3 : ℂ) * star (alphaMinusVec δ₁ i))
          = (1 / 3 : ℂ) * ∑ i : Fin 3, alphaMinusVec δ₁ i * star (alphaMinusVec δ₁ i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = 1 := by rw [hd.1]; norm_num
  have h2 : (∑ i : Fin 3, alphaMinusVec δ₁ i * ((1 / 3 : ℂ) * star (alphaPlusVec δ₁ i))) = 0 := by
    calc
      ∑ i : Fin 3, alphaMinusVec δ₁ i * ((1 / 3 : ℂ) * star (alphaPlusVec δ₁ i))
          = (1 / 3 : ℂ) * ∑ i : Fin 3, alphaMinusVec δ₁ i * star (alphaPlusVec δ₁ i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = 0 := by rw [hd.2.1, mul_zero]
  have h3 : (∑ i : Fin 3, alphaMinusVec δ₁ i * ((1 / 3 : ℂ) * betaVec i)) = 0 := by
    calc
      ∑ i : Fin 3, alphaMinusVec δ₁ i * ((1 / 3 : ℂ) * betaVec i)
          = (1 / 3 : ℂ) * ∑ i : Fin 3, alphaMinusVec δ₁ i * betaVec i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = 0 := by rw [hd.2.2, mul_zero]
  rw [h1, h2, h3, one_smul, zero_smul, zero_smul, add_zero, add_zero]

@[simp]
lemma aPlusOp_spinCoordMat (m : ℕ) (θ B δ₁ : ℝ) :
    aPlusOp δ₁ (spinCoordMat m θ B δ₁) = spinAPlusMat m B := by
  rw [aPlusOp_def]
  simp_rw [spinCoordMat_def, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
  have hd := (ladderMatrix_row_dot_star δ₁).2.1
  have h1 : (∑ i : Fin 3, alphaPlusVec δ₁ i * ((1 / 3 : ℂ) * star (alphaMinusVec δ₁ i))) = 0 := by
    calc
      ∑ i : Fin 3, alphaPlusVec δ₁ i * ((1 / 3 : ℂ) * star (alphaMinusVec δ₁ i))
          = (1 / 3 : ℂ) * ∑ i : Fin 3, alphaPlusVec δ₁ i * star (alphaMinusVec δ₁ i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = 0 := by rw [hd.1, mul_zero]
  have h2 : (∑ i : Fin 3, alphaPlusVec δ₁ i * ((1 / 3 : ℂ) * star (alphaPlusVec δ₁ i))) = 1 := by
    calc
      ∑ i : Fin 3, alphaPlusVec δ₁ i * ((1 / 3 : ℂ) * star (alphaPlusVec δ₁ i))
          = (1 / 3 : ℂ) * ∑ i : Fin 3, alphaPlusVec δ₁ i * star (alphaPlusVec δ₁ i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = 1 := by rw [hd.2.1]; norm_num
  have h3 : (∑ i : Fin 3, alphaPlusVec δ₁ i * ((1 / 3 : ℂ) * betaVec i)) = 0 := by
    calc
      ∑ i : Fin 3, alphaPlusVec δ₁ i * ((1 / 3 : ℂ) * betaVec i)
          = (1 / 3 : ℂ) * ∑ i : Fin 3, alphaPlusVec δ₁ i * betaVec i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = 0 := by rw [hd.2.2, mul_zero]
  rw [h1, h2, h3, zero_smul, one_smul, zero_smul, zero_add, add_zero]

@[simp]
lemma bOp_spinCoordMat (m : ℕ) (θ B δ₁ : ℝ) :
    bOp (spinCoordMat m θ B δ₁) = spinBMat m θ B := by
  rw [bOp_eq_linearOpTransform δ₁, linearOpTransform_def]
  simp only [ladderMatrix_row_2, spinCoordMat_def, smul_add, smul_smul, Finset.sum_add_distrib,
    ← Finset.sum_smul]
  have hd := (ladderMatrix_row_dot_star δ₁).2.2
  have h1 : (∑ i : Fin 3, betaVec i * ((1 / 3 : ℂ) * star (alphaMinusVec δ₁ i))) = 0 := by
    calc
      ∑ i : Fin 3, betaVec i * ((1 / 3 : ℂ) * star (alphaMinusVec δ₁ i))
          = (1 / 3 : ℂ) * ∑ i : Fin 3, betaVec i * star (alphaMinusVec δ₁ i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = 0 := by rw [hd.1, mul_zero]
  have h2 : (∑ i : Fin 3, betaVec i * ((1 / 3 : ℂ) * star (alphaPlusVec δ₁ i))) = 0 := by
    calc
      ∑ i : Fin 3, betaVec i * ((1 / 3 : ℂ) * star (alphaPlusVec δ₁ i))
          = (1 / 3 : ℂ) * ∑ i : Fin 3, betaVec i * star (alphaPlusVec δ₁ i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = 0 := by rw [hd.2.1, mul_zero]
  have h3 : (∑ i : Fin 3, betaVec i * ((1 / 3 : ℂ) * betaVec i)) = 1 := by
    calc
      ∑ i : Fin 3, betaVec i * ((1 / 3 : ℂ) * betaVec i)
          = (1 / 3 : ℂ) * ∑ i : Fin 3, betaVec i * betaVec i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = 1 := by rw [hd.2.2]; norm_num
  rw [h1, h2, h3, zero_smul, zero_smul, one_smul, zero_add, zero_add]

/-- The explicit $(m + 1) \times (m + 1)$ coordinate matrices satisfy
`Has3DPositionDepCommutator θ B` for all $m \in \mathbb{N}$, $\theta \in \mathbb{R}$,
$\delta_1 \in \mathbb{R}$, and $B \ne 0$. -/
theorem has3DPositionDepCommutator_spinCoordMat (m : ℕ) (θ : ℝ) {B : ℝ} (hB : B ≠ 0)
    (δ₁ : ℝ) : Has3DPositionDepCommutator θ B (spinCoordMat m θ B δ₁) := by
  refine has3DPositionDepCommutator_of_ladders δ₁ ?_ ?_ ?_
  · rw [aMinusOp_spinCoordMat, aPlusOp_spinCoordMat, bOp_spinCoordMat]
    exact comm_spinAMinusMat_spinAPlusMat m θ hB
  · rw [bOp_spinCoordMat, aMinusOp_spinCoordMat]
    exact comm_spinBMat_spinAMinusMat m θ B
  · rw [bOp_spinCoordMat, aPlusOp_spinCoordMat]
    exact comm_spinBMat_spinAPlusMat m θ B

/-- For $m \ge 1$ and $B \ne 0$, the identity matrix and the three coordinate matrices
`spinCoordMat m θ B δ₁ i` are $\mathbb{C}$-linearly independent. -/
theorem linearIndependent_spinCoordMat {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) {B : ℝ} (hB : B ≠ 0)
    (δ₁ : ℝ) :
    LinearIndependent ℂ ![(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ),
      spinCoordMat m θ B δ₁ 0, spinCoordMat m θ B δ₁ 1, spinCoordMat m θ B δ₁ 2] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_four] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  let v : Fin 3 → ℂ := ![g 1, g 2, g 3]
  let cm : ℂ := (1 / 3 : ℂ) * ∑ i : Fin 3, v i * star (alphaMinusVec δ₁ i)
  let cp : ℂ := (1 / 3 : ℂ) * ∑ i : Fin 3, v i * star (alphaPlusVec δ₁ i)
  let cb : ℂ := (1 / 3 : ℂ) * ∑ i : Fin 3, v i * betaVec i
  have hsum :
      g 1 • spinCoordMat m θ B δ₁ 0 + g 2 • spinCoordMat m θ B δ₁ 1 +
          g 3 • spinCoordMat m θ B δ₁ 2 =
        cm • spinAMinusMat m B + cp • spinAPlusMat m B + cb • spinBMat m θ B := by
    ext r s
    simp only [spinCoordMat_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      cm, cp, cb]
    ring
  have hg' :
      g 0 • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) +
          (cm • spinAMinusMat m B + cp • spinAPlusMat m B + cb • spinBMat m θ B) = 0 := by
    rw [← hsum]
    calc
      g 0 • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) +
          (g 1 • spinCoordMat m θ B δ₁ 0 + g 2 • spinCoordMat m θ B δ₁ 1 +
            g 3 • spinCoordMat m θ B δ₁ 2)
          = g 0 • 1 + g 1 • spinCoordMat m θ B δ₁ 0 + g 2 • spinCoordMat m θ B δ₁ 1 +
              g 3 • spinCoordMat m θ B δ₁ 2 := by abel
      _ = 0 := hg
  let i₀ : Fin (m + 1) := ⟨0, by omega⟩
  let i₁ : Fin (m + 1) := ⟨1, by omega⟩
  have hc_pos : spinCoeff m B 1 ≠ 0 := spinCoeff_ne_zero hB le_rfl hm
  have h10 := congrFun (congrFun hg' i₁) i₀
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, spinAMinusMat_apply,
    spinAPlusMat_apply, spinBMat_def, Matrix.diagonal_apply, Matrix.zero_apply, smul_eq_mul,
    i₀, i₁, Fin.mk.injEq] at h10
  have hcp0 : cp = 0 := by
    have : cp * (spinCoeff m B 1 : ℂ) = 0 := by simpa using h10
    exact (mul_eq_zero.mp this).resolve_right (Complex.ofReal_ne_zero.mpr hc_pos)
  have h01 := congrFun (congrFun hg' i₀) i₁
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, spinAMinusMat_apply,
    spinAPlusMat_apply, spinBMat_def, Matrix.diagonal_apply, Matrix.zero_apply, smul_eq_mul,
    i₀, i₁, Fin.mk.injEq] at h01
  have hcm0 : cm = 0 := by
    have : cm * (spinCoeff m B 1 : ℂ) = 0 := by simpa using h01
    exact (mul_eq_zero.mp this).resolve_right (Complex.ofReal_ne_zero.mpr hc_pos)
  have h00 := congrFun (congrFun hg' i₀) i₀
  have h11 := congrFun (congrFun hg' i₁) i₁
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, spinAMinusMat_apply,
    spinAPlusMat_apply, spinBMat_def, Matrix.diagonal_apply, Matrix.zero_apply, smul_eq_mul,
    i₀, i₁, ↓reduceIte, mul_one, hcm0, hcp0, zero_mul, add_zero, zero_add] at h00 h11
  have hdiff : cb * ((spinBDiag m θ B 0 : ℂ) - (spinBDiag m θ B 1 : ℂ)) = 0 := by
    calc
      cb * ((spinBDiag m θ B 0 : ℂ) - (spinBDiag m θ B 1 : ℂ))
          = (g 0 + cb * (spinBDiag m θ B 0 : ℂ)) - (g 0 + cb * (spinBDiag m θ B 1 : ℂ)) := by
            ring
      _ = 0 := by rw [h00, h11, sub_self]
  have hstep : (spinBDiag m θ B 0 : ℂ) - (spinBDiag m θ B 1 : ℂ) = ((√3 * B : ℝ) : ℂ) := by
    exact_mod_cast spinBDiag_sub_succ m θ B 0
  have hsqnz : ((√3 * B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hcb0 : cb = 0 := (mul_eq_zero.mp (by rwa [hstep] at hdiff)).resolve_right hsqnz
  have hg0 : g 0 = 0 := by
    rw [hcb0, zero_mul, add_zero] at h00
    exact h00
  have hvU : v ᵥ* (ladderMatrix δ₁)ᴴ = 0 := by
    ext k
    rw [Matrix.vecMul_eq_sum]
    fin_cases k
    · simpa [cm, Matrix.conjTranspose_apply, smul_eq_mul] using hcm0
    · simpa [cp, Matrix.conjTranspose_apply, smul_eq_mul] using hcp0
    · have hconj : ∀ i : Fin 3, star (betaVec i) = betaVec i := fun i ↦ by
        rw [betaVec_apply, Complex.star_def, Complex.conj_ofReal]
      simpa [cb, Matrix.conjTranspose_apply, smul_eq_mul, hconj] using hcb0
  have hv0 : (3 : ℂ) • v = 0 := by
    have hmul := congrArg (· ᵥ* ladderMatrix δ₁) hvU
    rw [Matrix.vecMul_vecMul, ladderMatrix_conjTranspose_mul, Matrix.zero_vecMul] at hmul
    simpa [Matrix.vecMul_smul, Matrix.vecMul_one] using hmul
  have hvzero : v = 0 := by
    have := congrArg ((1 / 3 : ℂ) • ·) hv0
    rwa [smul_smul, show (1 / 3 : ℂ) * (3 : ℂ) = 1 by norm_num, one_smul, smul_zero] at this
  have h1 : g 1 = 0 := congrFun hvzero 0
  have h2 : g 2 = 0 := congrFun hvzero 1
  have h3 : g 3 = 0 := congrFun hvzero 2
  intro k
  fin_cases k <;> assumption

end SpinMatrices

section BoundedHilbertRealization

/-- Bounded self-adjoint coordinate operators on `EuclideanSpace ℂ (Fin (m + 1))` realizing
the 3D position-dependent noncommutative algebra. -/
noncomputable def spinCoordCLM (m : ℕ) (θ B δ₁ : ℝ) :
    Fin 3 → (EuclideanSpace ℂ (Fin (m + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (m + 1))) :=
  fun i ↦ Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℂ) (spinCoordMat m θ B δ₁ i)

lemma spinCoordCLM_def (m : ℕ) (θ B δ₁ : ℝ) (i : Fin 3) :
    spinCoordCLM m θ B δ₁ i =
      Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℂ) (spinCoordMat m θ B δ₁ i) := by
  unfold spinCoordCLM; rfl

/-- Each bounded operator `spinCoordCLM m θ B δ₁ i` is self-adjoint on
`EuclideanSpace ℂ (Fin (m + 1))`. -/
theorem isSelfAdjoint_spinCoordCLM (m : ℕ) (θ B δ₁ : ℝ) (i : Fin 3) :
    IsSelfAdjoint (spinCoordCLM m θ B δ₁ i) := by
  rw [spinCoordCLM_def, IsSelfAdjoint, ← map_star]
  exact congrArg (Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℂ))
    (spinCoordMat_isHermitian m θ B δ₁ i).star_eq

/-- Forgetting continuity, each underlying linear endomorphism of `spinCoordCLM m θ B δ₁ i` is
symmetric on `EuclideanSpace ℂ (Fin (m + 1))`. -/
theorem isSymmetric_spinCoordCLM (m : ℕ) (θ B δ₁ : ℝ) (i : Fin 3) :
    ((spinCoordCLM m θ B δ₁ i : EuclideanSpace ℂ (Fin (m + 1)) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin (m + 1)))).IsSymmetric :=
  isSymmetric_toLinearMap_of_isSelfAdjoint (isSelfAdjoint_spinCoordCLM m θ B δ₁) i

/-- The bounded operators `spinCoordCLM m θ B δ₁` satisfy `Has3DPositionDepCommutator θ B` for
every $m \in \mathbb{N}$, $\theta \in \mathbb{R}$, $\delta_1 \in \mathbb{R}$, and $B \ne 0$. -/
theorem has3DPositionDepCommutator_spinCoordCLM (m : ℕ) (θ : ℝ) {B : ℝ} (hB : B ≠ 0)
    (δ₁ : ℝ) : Has3DPositionDepCommutator θ B (spinCoordCLM m θ B δ₁) := by
  have hmat := (has3DPositionDepCommutator_def θ B (spinCoordMat m θ B δ₁)).mp
    (has3DPositionDepCommutator_spinCoordMat m θ hB δ₁)
  rw [has3DPositionDepCommutator_def]
  intro i j
  have h := congrArg (Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℂ)) (hmat i j)
  simpa only [Ring.lie_def, map_sub, map_mul, map_smul, map_add, map_sum, map_one,
    ← spinCoordCLM_def] using h

/-- Underlying `Module.End ℂ` operators satisfy `Has3DPositionDepCommutator θ B`. -/
theorem has3DPositionDepCommutator_spinCoordCLM_lm (m : ℕ) (θ : ℝ) {B : ℝ} (hB : B ≠ 0)
    (δ₁ : ℝ) :
    Has3DPositionDepCommutator θ B (fun i ↦ (spinCoordCLM m θ B δ₁ i :
      EuclideanSpace ℂ (Fin (m + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (m + 1)))) :=
  has3DPositionDepCommutator_toLinearMap (has3DPositionDepCommutator_spinCoordCLM m θ hB δ₁)

/-- For $m \ge 1$ and $B \ne 0$, $\{1, \hat{x}^1, \hat{x}^2, \hat{x}^3\}$ are
$\mathbb{C}$-linearly independent in `Module.End ℂ (EuclideanSpace ℂ (Fin (m + 1)))`. -/
theorem linearIndependent_spinCoordCLM {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) {B : ℝ} (hB : B ≠ 0)
    (δ₁ : ℝ) :
    LinearIndependent ℂ ![(1 : EuclideanSpace ℂ (Fin (m + 1)) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (m + 1))),
      (spinCoordCLM m θ B δ₁ 0 : _ →ₗ[ℂ] _),
      (spinCoordCLM m θ B δ₁ 1 : _ →ₗ[ℂ] _),
      (spinCoordCLM m θ B δ₁ 2 : _ →ₗ[ℂ] _)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hclm : ∑ r : Fin 4, g r • ![(1 : EuclideanSpace ℂ (Fin (m + 1)) →L[ℂ] _),
      spinCoordCLM m θ B δ₁ 0, spinCoordCLM m θ B δ₁ 1, spinCoordCLM m θ B δ₁ 2] r = 0 := by
    apply ContinuousLinearMap.coe_injective
    simpa [Fin.sum_univ_four] using hg
  have hmat : ∑ r : Fin 4, g r • ![(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ),
      spinCoordMat m θ B δ₁ 0, spinCoordMat m θ B δ₁ 1, spinCoordMat m θ B δ₁ 2] r = 0 := by
    have h0 : Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℂ) (0 : _) = 0 := map_zero _
    have h1 : Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℂ) (1 : _) = 1 := map_one _
    have hadd : ∀ A B,
        Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℂ) (A + B) =
          Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℂ) A +
            Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℂ) B :=
      fun A B ↦ map_add _ A B
    have hsmul : ∀ (c : ℂ) A,
        Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℂ) (c • A) =
          c • Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℂ) A :=
      fun c A ↦ map_smul _ c A
    apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℂ))
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hadd, hsmul, h1, h0, ← spinCoordCLM_def]
    simpa only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] using hclm
  exact Fintype.linearIndependent_iff.mp (linearIndependent_spinCoordMat hm θ hB δ₁) g hmat

private lemma aMinusOp_spinCoordCLM_eq (m : ℕ) (θ B δ₁ : ℝ)
    (v : EuclideanSpace ℂ (Fin (m + 1))) :
    aMinusOp δ₁ (fun i ↦ (spinCoordCLM m θ B δ₁ i : _ →ₗ[ℂ] _)) v =
      Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℂ) (spinAMinusMat m B) v := by
  rw [aMinusOp_def]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    spinCoordCLM_def]
  rw [← aMinusOp_spinCoordMat m θ B δ₁, aMinusOp_def, map_sum]
  simp only [sum_apply, map_smul, smul_apply]

private lemma aPlusOp_spinCoordCLM_eq (m : ℕ) (θ B δ₁ : ℝ)
    (v : EuclideanSpace ℂ (Fin (m + 1))) :
    aPlusOp δ₁ (fun i ↦ (spinCoordCLM m θ B δ₁ i : _ →ₗ[ℂ] _)) v =
      Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℂ) (spinAPlusMat m B) v := by
  rw [aPlusOp_def]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    spinCoordCLM_def]
  rw [← aPlusOp_spinCoordMat m θ B δ₁, aPlusOp_def, map_sum]
  simp only [sum_apply, map_smul, smul_apply]

private lemma bOp_spinCoordCLM_eq (m : ℕ) (θ B δ₁ : ℝ)
    (v : EuclideanSpace ℂ (Fin (m + 1))) :
    bOp (fun i ↦ (spinCoordCLM m θ B δ₁ i : _ →ₗ[ℂ] _)) v =
      Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℂ) (spinBMat m θ B) v := by
  rw [bOp_def]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, ContinuousLinearMap.coe_coe,
    spinCoordCLM_def]
  rw [← bOp_spinCoordMat m θ B δ₁, bOp_def, map_add, map_sub]
  rfl

private lemma spinAPlusMat_mulVec_single (m : ℕ) (B : ℝ) (j : Fin (m + 1)) :
    spinAPlusMat m B *ᵥ Pi.single j (1 : ℂ) =
      if h : (j : ℕ) < m then
        (spinCoeff m B ((j : ℕ) + 1) : ℂ) • Pi.single ⟨(j : ℕ) + 1, by omega⟩ (1 : ℂ)
      else 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, spinAPlusMat_apply]
  by_cases hlt : (j : ℕ) < m
  · simp only [hlt, dite_true, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hi : (i : ℕ) = (j : ℕ) + 1
    · have hij : i = ⟨(j : ℕ) + 1, by omega⟩ := Fin.ext hi
      simp only [eq_true hij, ↓reduceIte, mul_one, hi]
    · have hij : i ≠ ⟨(j : ℕ) + 1, by omega⟩ := fun heq ↦ hi (congrArg Fin.val heq)
      simp only [eq_false hi, eq_false hij, ↓reduceIte, mul_zero]
  · have hi : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
    simp [hlt, hi]

private lemma spinAMinusMat_mulVec_single (m : ℕ) (B : ℝ) (j : Fin (m + 1)) :
    spinAMinusMat m B *ᵥ Pi.single j (1 : ℂ) =
      if h : 0 < (j : ℕ) then
        (spinCoeff m B j : ℂ) • Pi.single ⟨(j : ℕ) - 1, by omega⟩ (1 : ℂ)
      else 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, spinAMinusMat_apply]
  by_cases hpos : 0 < (j : ℕ)
  · simp only [hpos, dite_true, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hi : (j : ℕ) = (i : ℕ) + 1
    · have hij : i = ⟨(j : ℕ) - 1, by omega⟩ := Fin.ext (by simp; omega)
      simp only [eq_true hi, eq_true hij, ↓reduceIte, mul_one]
    · have hij : i ≠ ⟨(j : ℕ) - 1, by omega⟩ :=
        fun heq ↦ hi (by have := congrArg Fin.val heq; simp at this; omega)
      simp only [eq_false hi, eq_false hij, ↓reduceIte, mul_zero]
  · have hi : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
    simp [hpos, hi]

private lemma spinBMat_mulVec_single (m : ℕ) (θ B : ℝ) (j : Fin (m + 1)) :
    spinBMat m θ B *ᵥ Pi.single j (1 : ℂ) =
      (spinBDiag m θ B j : ℂ) • Pi.single j (1 : ℂ) := by
  ext i
  by_cases hij : i = j <;>
    simp [spinBMat_def, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, hij]

/-- Norm of the standard basis vector `EuclideanSpace.single k (1 : ℂ)` is `1`. -/
lemma norm_euclideanSpace_single_one {m : ℕ} (k : Fin (m + 1)) :
    ‖EuclideanSpace.single k (1 : ℂ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin (m + 1))).1 k

/-- Orthonormal basis states indexing a multiplet $|\tilde{n}, \bar{n}, n\rangle$ with
$\tilde{n} - \bar{n} = m$ inside `EuclideanSpace ℂ (Fin (m + 1))`. -/
noncomputable def spinState (m : ℕ) (nBar : ℤ) (n : ℤ) :
    EuclideanSpace ℂ (Fin (m + 1)) :=
  if h : nBar ≤ n ∧ n ≤ nBar + (m : ℤ) then
    EuclideanSpace.single ⟨(n - nBar).toNat, by omega⟩ (1 : ℂ)
  else
    EuclideanSpace.single 0 (1 : ℂ)

lemma spinState_def (m : ℕ) (nBar n : ℤ) :
    spinState m nBar n =
      if h : nBar ≤ n ∧ n ≤ nBar + (m : ℤ) then
        EuclideanSpace.single ⟨(n - nBar).toNat, by omega⟩ (1 : ℂ)
      else
        EuclideanSpace.single 0 (1 : ℂ) := by
  unfold spinState; rfl

lemma spinState_of_mem {m : ℕ} {nBar n : ℤ} (h1 : nBar ≤ n) (h2 : n ≤ nBar + (m : ℤ)) :
    spinState m nBar n = EuclideanSpace.single ⟨(n - nBar).toNat, by omega⟩ (1 : ℂ) := by
  simp only [spinState_def, h1, h2, and_self, dite_true]

lemma norm_spinState (m : ℕ) (nBar n : ℤ) : ‖spinState m nBar n‖ = 1 := by
  rw [spinState_def]
  split_ifs
  · exact norm_euclideanSpace_single_one _
  · exact norm_euclideanSpace_single_one _

private lemma toEuclideanCLM_single {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (j : Fin (m + 1)) :
    Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℂ) A (EuclideanSpace.single j (1 : ℂ)) =
      WithLp.toLp 2 (A *ᵥ Pi.single j (1 : ℂ)) := by
  have hsingle : EuclideanSpace.single j (1 : ℂ) = WithLp.toLp 2 (Pi.single j (1 : ℂ)) := rfl
  rw [hsingle, Matrix.toEuclideanCLM_toLp]

private lemma toLp_smul_single {m : ℕ} (c : ℂ) (k : Fin (m + 1)) :
    WithLp.toLp 2 (c • Pi.single k (1 : ℂ)) = c • EuclideanSpace.single k (1 : ℂ) := rfl

private lemma toLp_zero {m : ℕ} :
    WithLp.toLp 2 (0 : Fin (m + 1) → ℂ) = (0 : EuclideanSpace ℂ (Fin (m + 1))) := rfl

/-- Complete ladder-chain and spectral realization on `EuclideanSpace ℂ (Fin (m + 1))` for any
multiplet $\bar{n} \le \tilde{n}$ with $\tilde{n} - \bar{n} = m$ and $B \ne 0$:
`spinState m nBar n` realizes `(h1)`, `(h2)`, `(g(n))`, `(len-sq-final)`, and `(k-final)`. -/
theorem spinCoordCLM_ladderChain (m : ℕ) {nBar nTilde : ℤ} (hm : nTilde - nBar = (m : ℤ))
    (θ : ℝ) {B : ℝ} (hB : B ≠ 0) (δ₁ : ℝ) :
    let x := fun i ↦ (spinCoordCLM m θ B δ₁ i :
      EuclideanSpace ℂ (Fin (m + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (m + 1)))
    let h1 : ℤ → ℂ := fun n ↦
      if nBar ≤ n ∧ n ≤ nTilde then (spinCoeff m B (n - nBar).toNat : ℂ) else 0
    let h2 : ℤ → ℂ := fun n ↦
      if nBar ≤ n ∧ n ≤ nTilde then (spinCoeff m B ((n - nBar).toNat + 1) : ℂ) else 0
    let g : ℤ → ℝ := fun n ↦ spinBDiag m θ B (n - nBar).toNat
    (∀ n, nBar ≤ n → n ≤ nTilde →
      aMinusOp δ₁ x (spinState m nBar n) = h1 n • spinState m nBar (n - 1)) ∧
    (∀ n, nBar ≤ n → n ≤ nTilde →
      aPlusOp δ₁ x (spinState m nBar n) = h2 n • spinState m nBar (n + 1)) ∧
    (∀ n, nBar ≤ n → n ≤ nTilde →
      bOp x (spinState m nBar n) = (g n : ℂ) • spinState m nBar n) ∧
    (∀ n, nBar ≤ n → n ≤ nTilde →
      lengthSq3 x (spinState m nBar n) =
        (lengthSqEigval θ B nTilde nBar n : ℂ) • spinState m nBar n) ∧
    (∀ n, nBar ≤ n → n ≤ nTilde →
      degeneracyOp θ B x (spinState m nBar n) =
        (degeneracyOpEigval θ B nTilde nBar : ℂ) • spinState m nBar n) := by
  intro x h1 h2 g
  have hle : nBar ≤ nTilde := by omega
  have hbound : nTilde = nBar + (m : ℤ) := by omega
  have hs1 : ∀ n, nBar ≤ n → n ≤ nTilde →
      aMinusOp δ₁ x (spinState m nBar n) = h1 n • spinState m nBar (n - 1) := by
    intro n hn1 hn2
    rw [spinState_of_mem hn1 (by omega), aMinusOp_spinCoordCLM_eq, toEuclideanCLM_single,
      spinAMinusMat_mulVec_single]
    simp only [h1, hn1, hn2, and_self, ite_true]
    by_cases hgt : nBar < n
    · have hpos : 0 < (n - nBar).toNat := by omega
      simp only [hpos, dite_true, toLp_smul_single]
      rw [spinState_of_mem (by omega) (by omega)]
      congr 2
      exact Fin.ext (by simp; omega)
    · have heq : n = nBar := by omega
      subst heq
      simp
  have hs2 : ∀ n, nBar ≤ n → n ≤ nTilde →
      aPlusOp δ₁ x (spinState m nBar n) = h2 n • spinState m nBar (n + 1) := by
    intro n hn1 hn2
    rw [spinState_of_mem hn1 (by omega), aPlusOp_spinCoordCLM_eq, toEuclideanCLM_single,
      spinAPlusMat_mulVec_single]
    simp only [h2, hn1, hn2, and_self, ite_true]
    by_cases hlt : n < nTilde
    · have hm' : (n - nBar).toNat < m := by omega
      simp only [hm', dite_true, toLp_smul_single]
      rw [spinState_of_mem (by omega) (by omega)]
      congr 2
      exact Fin.ext (by simp; omega)
    · have heq : n = nTilde := by omega
      subst heq
      have hnot : ¬ ((n - nBar).toNat < m) := by omega
      simp only [hnot, dite_false, toLp_zero]
      rw [show (n - nBar).toNat + 1 = m + 1 by omega, spinCoeff_of_le B le_rfl]
      simp
  have hsb : ∀ n, nBar ≤ n → n ≤ nTilde →
      bOp x (spinState m nBar n) = (g n : ℂ) • spinState m nBar n := by
    intro n hn1 hn2
    rw [spinState_of_mem hn1 (by omega), bOp_spinCoordCLM_eq, toEuclideanCLM_single,
      spinBMat_mulVec_single, toLp_smul_single]
  have hh2 : ∀ n, nBar ≤ n → n < nTilde → h2 n ≠ 0 := by
    intro n hn1 hn2
    simp only [h2, hn1, le_of_lt hn2, and_self, ite_true, ne_eq, Complex.ofReal_eq_zero]
    exact spinCoeff_ne_zero hB (by omega) (by omega)
  have hbot : h1 nBar = 0 := by simp [h1]
  have htop : h2 nTilde = 0 := by
    simp only [h2, hle, le_rfl, and_self, ite_true]
    rw [show (nTilde - nBar).toNat + 1 = m + 1 by omega, spinCoeff_of_le B le_rfl]
    simp
  have hx_symm := isSymmetric_spinCoordCLM m θ B δ₁
  have hcomm := has3DPositionDepCommutator_spinCoordCLM_lm m θ hB δ₁
  have hL := (lengthSq3_state_eq hB hx_symm hcomm δ₁ (norm_spinState m nBar) hle hs1 hs2
    hsb hh2 hbot htop).2
  have hK := degeneracyOp_state_eq hB hx_symm hcomm δ₁ (norm_spinState m nBar) hle hs1 hs2
    hsb hh2 hbot htop
  exact ⟨hs1, hs2, hsb, hL, hK⟩

/-- Explicit concrete witness for Section 5 examples on `EuclideanSpace ℂ (Fin 7)`: both
$|8, 2, n\rangle$ and $|9, 3, 6\rangle$ are realized by `spinCoordCLM 6 θ B δ₁`, with
$|8, 2, 5\rangle = |9, 3, 6\rangle = \mathrm{single}\,3\,1$ sharing the same $\hat{K}$-eigenvalue
$12 B^2 + \sqrt{3}\theta$ and $\hat{L}^2$-eigenvalue. -/
theorem spinCoordCLM_degeneracy_8_2_and_9_3 (θ : ℝ) {B : ℝ} (hB : B ≠ 0) (δ₁ : ℝ) :
    let x := fun i ↦ (spinCoordCLM 6 θ B δ₁ i :
      EuclideanSpace ℂ (Fin 7) →ₗ[ℂ] EuclideanSpace ℂ (Fin 7))
    (∀ n : ℤ, 2 ≤ n → n ≤ 8 →
      degeneracyOp θ B x (spinState 6 2 n) = ((12 * B ^ 2 + √3 * θ : ℝ) : ℂ) • spinState 6 2 n) ∧
    (spinState 6 2 5 = (EuclideanSpace.single 3 (1 : ℂ) : EuclideanSpace ℂ (Fin 7))) ∧
    (spinState 6 3 6 = (EuclideanSpace.single 3 (1 : ℂ) : EuclideanSpace ℂ (Fin 7))) ∧
    (lengthSq3 x (EuclideanSpace.single 3 (1 : ℂ)) =
      (lengthSqEigval θ B 8 2 5 : ℂ) • (EuclideanSpace.single 3 (1 : ℂ) :
        EuclideanSpace ℂ (Fin 7))) ∧
    (lengthSq3 x (EuclideanSpace.single 3 (1 : ℂ)) =
      (lengthSqEigval θ B 9 3 6 : ℂ) • (EuclideanSpace.single 3 (1 : ℂ) :
        EuclideanSpace ℂ (Fin 7))) := by
  intro x
  have hc1 := spinCoordCLM_ladderChain 6 (nBar := 2) (nTilde := 8) rfl θ hB δ₁
  have hc2 := spinCoordCLM_ladderChain 6 (nBar := 3) (nTilde := 9) rfl θ hB δ₁
  have hs82 : spinState 6 2 5 = (EuclideanSpace.single 3 (1 : ℂ) : EuclideanSpace ℂ (Fin 7)) := by
    rw [spinState_of_mem (by omega) (by omega)]
    rfl
  have hs93 : spinState 6 3 6 = (EuclideanSpace.single 3 (1 : ℂ) : EuclideanSpace ℂ (Fin 7)) := by
    rw [spinState_of_mem (by omega) (by omega)]
    rfl
  refine ⟨fun n hn1 hn2 ↦ ?_, hs82, hs93, ?_, ?_⟩
  · have hK := hc1.2.2.2.2 n hn1 hn2
    rwa [degeneracyOpEigval_8_2] at hK
  · have hL := hc1.2.2.2.1 5 (by omega) (by omega)
    simpa only [hs82] using hL
  · have hL := hc2.2.2.2.1 6 (by omega) (by omega)
    simpa only [hs93] using hL

/-- Joint non-vacuity check: for every $m \ge 1$, $\theta \ne 0$, $B \ne 0$, and $\delta_1$, the
bounded realization `spinCoordCLM m θ B δ₁` on `EuclideanSpace ℂ (Fin (m + 1))` simultaneously
satisfies all operator, linear-independence, shifted-coordinate failure, and spectral-quantization
hypotheses of Sections 2–5. -/
theorem spinCoordCLM_joint_nonvacuity {m : ℕ} (hm : 1 ≤ m) {θ B : ℝ} (hθ : θ ≠ 0) (hB : B ≠ 0)
    (δ₁ : ℝ) :
    let x := spinCoordCLM m θ B δ₁
    let x_lm := fun i ↦ (x i : EuclideanSpace ℂ (Fin (m + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (m + 1)))
    (∀ i, IsSelfAdjoint (x i)) ∧
    Has3DPositionDepCommutator θ B x ∧
    (∀ i, (x_lm i).IsSymmetric) ∧
    Has3DPositionDepCommutator θ B x_lm ∧
    LinearIndependent ℂ ![(1 : EuclideanSpace ℂ (Fin (m + 1)) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin (m + 1))), x_lm 0, x_lm 1, x_lm 2] ∧
    (⁅lengthSq3 x_lm, yPlusOp θ B x_lm⁆ ≠ 0 ∧
      ¬ ∃ lam : ℂ, ⁅lengthSq3 x_lm, yPlusOp θ B x_lm⁆ = lam • yPlusOp θ B x_lm) ∧
    (⁅lengthSq3 x_lm, yMinusOp θ B x_lm⁆ ≠ 0 ∧
      ¬ ∃ lam : ℂ, ⁅lengthSq3 x_lm, yMinusOp θ B x_lm⁆ = lam • yMinusOp θ B x_lm) ∧
    (∀ k : Fin (m + 1),
      lengthSq3 x_lm (EuclideanSpace.single k (1 : ℂ)) =
        (lengthSqEigval θ B m 0 k : ℂ) • EuclideanSpace.single k (1 : ℂ)) := by
  intro x x_lm
  have hcomm_lm := has3DPositionDepCommutator_spinCoordCLM_lm m θ hB δ₁
  have hlin := linearIndependent_spinCoordCLM hm θ hB δ₁
  have hc := spinCoordCLM_ladderChain m (nBar := 0) (nTilde := (m : ℤ)) (by ring) θ hB δ₁
  refine ⟨isSelfAdjoint_spinCoordCLM m θ B δ₁, has3DPositionDepCommutator_spinCoordCLM m θ hB δ₁,
    isSymmetric_spinCoordCLM m θ B δ₁, hcomm_lm, hlin,
    yPlusOp_not_comm_and_not_ladder hθ hcomm_lm hlin,
    yMinusOp_not_comm_and_not_ladder hθ hcomm_lm hlin, fun k ↦ ?_⟩
  have hL := hc.2.2.2.1 (k : ℤ) (by omega) (by omega)
  have hs : spinState m 0 (k : ℤ) =
      (EuclideanSpace.single k (1 : ℂ) : EuclideanSpace ℂ (Fin (m + 1))) := by
    rw [spinState_of_mem (by omega) (by omega)]
    congr 1
  simpa [hs] using hL

end BoundedHilbertRealization

end Papers.arxiv_2309_12663
